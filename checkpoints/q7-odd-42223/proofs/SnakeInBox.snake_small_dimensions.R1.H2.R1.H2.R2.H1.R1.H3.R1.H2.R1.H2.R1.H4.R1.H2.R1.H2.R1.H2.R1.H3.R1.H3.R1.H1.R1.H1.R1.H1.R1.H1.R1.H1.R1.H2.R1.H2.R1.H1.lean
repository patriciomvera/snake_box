import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472020 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499043) (lf 13490495621) (lf 1908913)) (node (node (lf 647215) (lf 12214460470) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 53331750395977) (lf 3211535)) (node (node (lf 10330320810210796666888) (lf 15301640278) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187603) (lf 53332690001951) (lf 3522875)) (node (lf 1318945) (lf 104466222637226) (lf 15638257865) (lf 3424627))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 57729796874249) (lf 8523833403)) (node (node (lf 10805715081) (lf 126456320278586) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486564) (lf 14564237461) (lf 3473689)) (node (node (lf 7969822190145161576596) (lf 139653412798566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 12986944727638820388896) (lf 3457353)) (node (lf 88521357631641) (lf 139101174472885) (lf 1925227) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 876621) (lf 17114833145)) (node (node (lf 29139004465157) (lf 1695811) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 15101272217) (lf 3309863)) (node (lf 51129237069845) (lf 855785096552431766) (lf 130307766132933) (lf 3227993)) (node (lf 8265006124671624741008) (lf 105015911309487) (lf 15906726117) (lf 12886007872))) (node (node (node (lf 7379382255801213173892) (lf 102266661453876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716168335497) (lf 14832738501) (lf 3195139)) (node (node (lf 30238247673875) (lf 139651399532616) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 68725987057741) (lf 3244337)) (node (lf 8117414157133615890572) (lf 136901614280873) (lf 130857454854342) (lf 3457381)) (node (lf 29140078338083) (lf 12953575601) (lf 69826438324327) (lf 92369177608216)))) (node (node (node (node (lf 10872733828) (lf 100066027552796) (lf 10872733828) (lf 10872733828)) (lf 95119098552453) (lf 1026932878649892996) (lf 811059)) (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (lf 59926403915789) (lf 12396644407632502292496) (lf 3326223)) (node (node (lf 10330573015638421438472) (lf 17046683734) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3959840803) (lf 105784551419033653416149022) (lf 3440961)) (node (lf 53328528793625) (lf 104466155389082) (lf 128108608430249) (lf 3187075))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 99135754527527676485877768) (lf 208915598884972)) (node (node (lf 14027071633) (lf 12885450816) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488437388) (lf 1540282755513507862) (lf 3244315)) (node (lf 1269787) (lf 1499191) (lf 7181475939) (lf 3244363)) (node (lf 123705863954585) (lf 139100905971885) (lf 7449960491) (lf 10200743943))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 12175328519692063703106) (lf 17114800321)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 136904298930377) (lf 3424553)) (node (lf 10478164982626875817996) (lf 101717107974297) (lf 129757741613220) (lf 3277151)) (node (lf 2885984291) (lf 140200551866527) (lf 130307900350637) (lf 1106006))) (node (node (node (lf 24740957921293) (lf 13893009460) (lf 24740957921293) (lf 24740957921293)) (lf 8560118005452542083208) (lf 15906480269) (lf 3285391)) (node (node (lf 47832447000599) (lf 15034081376) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 12839366271999406604316) (lf 3424565)) (node (lf 2080595991) (lf 136902151184537) (lf 1071984270166769830) (lf 3424615)) (node (lf 24741763391493) (lf 7121298999747529801888) (lf 16040943847) (lf 102264782405656)))) (node (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (lf 125905424130181) (lf 98531217785703672605851654) (lf 16711884985)) (node (node (lf 927837191354318982) (lf 105565599039546) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786243596) (lf 15101206729) (lf 3227925)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 169328347856916) (lf 53332690051153) (lf 3547567)) (node (lf 35736342732817) (lf 103916399665325) (lf 136904835899593) (lf 3416479))) (node (node (node (lf 319495) (lf 109962437656616) (lf 319495) (lf 319495)) (lf 88858040197222780681601030) (lf 128106595131529) (lf 16980353213)) (node (node (lf 1812127763) (lf 12885606464) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 1777753) (lf 3490077)) (node (lf 50031738724379) (lf 170427993604118) (lf 59930162520101) (lf 3178833)) (node (lf 123705863938201) (lf 9298023808194401697948) (lf 68726792478821) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 11543429164) (lf 92918464454789) (lf 92918464454789)) (lf 57727112241161) (lf 1679437) (lf 2072801)) (node (node (lf 12147957909) (lf 13422420040) (lf 12147957909) (lf 12147957909)) (lf 35737416605737) (lf 1117015867454455960) (lf 3244331)) (node (lf 86322065875085) (lf 136902151184567) (lf 61029808365639) (lf 3440993)) (node (lf 11208532131) (lf 9371810785588483047582) (lf 15906676909) (lf 15435874311))) (node (node (node (lf 95117487743109) (lf 126455917625396) (lf 95117487743109) (lf 95117487743109)) (lf 32438747504683) (lf 647239) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 15436734566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879686289) (lf 14832738461) (lf 3359031)) (node (lf 10805829787) (lf 9150449853405433495704) (lf 57731273498665) (lf 3309933)) (node (lf 55528088969221) (lf 1613893) (lf 140203773485287) (lf 10201194520)))) (node (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 44535120453701) (lf 8389615707)) (node (node (lf 3288604689) (lf 13893058618) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 1777861) (lf 3277079)) (node (node (lf 119307817394313) (lf 138553766936676) (lf 119307817394313) (lf 119307817394313)) (lf 103916265447589) (lf 12986944728738600517712) (lf 3342663)) (node (lf 53328528744465) (lf 139100906021037) (lf 16712016041) (lf 3539325))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 8560262138234951729288) (lf 210015244730478)) (node (node (lf 29139004465171) (lf 16644571200) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 53332287234073) (lf 3522851)) (node (lf 102815008792731) (lf 855785096552431766) (lf 13134568226422340206628) (lf 3424599)) (node (lf 123705863905425) (lf 106115691405471) (lf 68726792429613) (lf 12214255623))) (node (node (node (lf 110511187435657) (lf 16644407340) (lf 110511187435657) (lf 110511187435657)) (lf 10920940888539839889416) (lf 5167947789) (lf 16711950529)) (node (node (lf 12147925125) (lf 125357748158536) (lf 12147925125) (lf 12147925125)) (lf 11215841098488869093392) (lf 1810525) (lf 3457325)) (node (lf 6936696433977169445004) (lf 106115288703145) (lf 13208364209916567371814) (lf 3539297)) (node (lf 1351717) (lf 21475368992) (lf 139104127590605) (lf 16912539772))) (node (node (node (lf 918820095555379332) (lf 102266795671606) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082665643) (lf 1695943) (lf 3547567)) (node (node (lf 100066162565254) (lf 16913129596) (lf 100066162565254) (lf 100066162565254)) (lf 12953460881) (lf 53332690034775) (lf 3506487)) (node (lf 12819095707) (lf 1414197357163462682) (lf 136904835916005) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 11953832472922519257092) (lf 1941737) (lf 125354526933016))))) (node (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 125905692565667) (lf 15369609413) (lf 1071986469257216176)) (node (node (lf 9961593105864873607174) (lf 13893025846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 44535388905489) (lf 3244303)) (node (node (lf 10330573015638421454868) (lf 15435874390) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3959873587) (lf 69825498701855) (lf 3350935)) (node (lf 35736342749213) (lf 104466222637210) (lf 15638257833) (lf 3539315))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855876) (lf 99135754527527676485877828) (lf 2072701)) (node (node (lf 11879456905) (lf 16644522042) (lf 11879456905) (lf 11879456905)) (lf 8707655931444491223180) (lf 120960776175764) (lf 3490073)) (node (node (lf 7969822186296669536392) (lf 16913465468) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 15101304993) (lf 3490121)) (node (lf 106113677910173) (lf 106115557073053) (lf 7449976939) (lf 3473791))) (node (node (node (lf 40134925950981) (lf 139649252048936) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 745551) (lf 2089213)) (node (node (lf 10182728842672787832836) (lf 704579) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452263) (lf 16711885001) (lf 3326247)) (node (lf 51129505521685) (lf 104465886920854) (lf 129757943210180) (lf 3244381)) (node (lf 8265006124671490523280) (lf 105015911309471) (lf 16980484331) (lf 13422362631))) (node (node (node (lf 7379454313395251101828) (lf 105565196386356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 13758931085) (lf 3227907)) (node (node (lf 47830433718291) (lf 704591) (lf 47830433718291) (lf 47830433718291)) (lf 11879702697) (lf 53332555702301) (lf 3309873)) (node (lf 2214846491) (lf 136901614280857) (lf 130857454854310) (lf 3539301)) (node (lf 55528357404707) (lf 12953575585) (lf 69826438291503) (lf 94568200896536)))) (node (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 1630279) (lf 203417839222834)) (node (node (lf 1302663) (lf 16644489270) (lf 1302663) (lf 1302663)) (lf 11068532859376786292772) (lf 123709085556937) (lf 3490065)) (node (node (lf 84122774184073) (lf 125359358771296) (lf 84122774184073) (lf 84122774184073)) (lf 3959840787) (lf 139653010940110) (lf 3473729)) (node (lf 53330676293663) (lf 106115557187765) (lf 16712016101) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 102265856147496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 114912455614661) (lf 208915598884956)) (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 1540279456911376406) (lf 3277083)) (node (lf 17044376608787) (lf 170427993702438) (lf 6778806307) (lf 3260747)) (node (lf 123708011454623) (lf 139100905971869) (lf 15906726059) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 1695949) (lf 2089185)) (node (node (lf 10537345173) (lf 2031683) (lf 10537345173) (lf 10537345173)) (lf 26941189365801) (lf 123709622395033) (lf 3457321)) (node (lf 10478164982626875768844) (lf 136901614297269) (lf 1062977070777794724) (lf 3318163)) (node (lf 2886000675) (lf 140200551833775) (lf 139104127639725) (lf 15033171975))) (node (node (node (lf 42333143965709) (lf 12080300084) (lf 42333143965709) (lf 42333143965709)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 3293443)) (node (node (lf 47832446984211) (lf 15301640271) (lf 47832446984211) (lf 47832446984211)) (lf 11879686313) (lf 15101305037) (lf 3473717)) (node (lf 6375596059) (lf 136901614182553) (lf 130857387475110) (lf 3457383)) (node (lf 55528357437477) (lf 565315) (lf 17114718443) (lf 105563317338136)))) (node (node (node (node (lf 2483200005) (lf 10469629980) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 113263121064070) (lf 136904768684216)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 14027399313) (lf 3277077)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 1387137825643986964) (lf 53332690051105) (lf 3178821)) (node (lf 53328528777233) (lf 103916399665309) (lf 136904835899561) (lf 3441021))) (node (node (node (lf 581639) (lf 11274936360) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 128107668971721) (lf 139104060407996)) (node (node (lf 10109040946669330530323) (lf 123158187999296) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3154468903) (lf 53332287348809) (lf 3522845)) (node (lf 50029859659795) (lf 1396146124410372118) (lf 59930430971941) (lf 3244369)) (node (lf 106113677893777) (lf 9298023808194401632412) (lf 59930565189677) (lf 11543830572))) (node (node (node (lf 92919001325701) (lf 123156845821996) (lf 92919001325701) (lf 92919001325701)) (lf 10920688686960707141640) (lf 6241787981) (lf 2072769)) (node (node (lf 99516339626117) (lf 13893173320) (lf 99516339626117) (lf 99516339626117)) (lf 26941055115281) (lf 6376104027) (lf 3309867)) (node (lf 121506572230805) (lf 101717107875993) (lf 61029808365607) (lf 3473761)) (node (lf 11476967587) (lf 1581121) (lf 16980484301) (lf 2031623))) (node (node (node (lf 95118293082253) (lf 16644472884) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 778319) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 2031695) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751733905) (lf 16980353181) (lf 3408183)) (node (lf 10805829783) (lf 9150449853405299277976) (lf 57731273269289) (lf 3211631)) (node (lf 29140078338053) (lf 55530505183301) (lf 1958125) (lf 13892780056)))) (node (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 6641602578041397330052) (lf 57729259987013) (lf 8389615675)) (node (node (lf 5436219409) (lf 12482953274) (lf 5436219409) (lf 5436219409)) (lf 103915728511117) (lf 1810581) (lf 3375385)) (node (node (lf 119309428072601) (lf 139653278580836) (lf 119309428072601) (lf 119309428072601)) (lf 101716973625493) (lf 12986944728738600517664) (lf 3375433)) (node (lf 53330676293657) (lf 139100906021021) (lf 15638012073) (lf 3359103))) (node (node (node (lf 1630343) (lf 125355600674856) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 8560262142083443769480) (lf 210015244730462)) (node (node (lf 15944596496389) (lf 138551351017536) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 1549291054346977352) (lf 3178789)) (node (lf 10604478619) (lf 104465954168998) (lf 13134550210374361710628) (lf 3473751)) (node (lf 123708011454609) (lf 106115691372719) (lf 59930162339885) (lf 12214919222))) (node (node (node (lf 110512261177481) (lf 138550008840236) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929608) (lf 7315628109) (lf 1843393)) (node (node (lf 810733705035423876) (lf 126457259802696) (lf 810733705035423876) (lf 810733705035423876)) (lf 97318524526761) (lf 68725987057755) (lf 3522861)) (node (lf 8117288054694580748428) (lf 106115288703129) (lf 13208337187768711561254) (lf 3375461)) (node (lf 24741763391523) (lf 175926222913568) (lf 130307497500845) (lf 17046683655))) (node (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 1827023) (lf 3383707)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 69825498701915) (lf 3522871)) (node (lf 14966579355) (lf 1414197357163397146) (lf 128108608659657) (lf 3482023)) (node (lf 95119098552483) (lf 13758963909) (lf 1941713) (lf 126454038577176))))) (node (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (lf 125906229436579) (lf 13758931077) (lf 1007715)) (node (node (lf 1302673) (lf 12214517814) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 53331750395921) (lf 3260687)) (node (node (lf 10330573011789929414664) (lf 2031702) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3691405347) (lf 69825364451415) (lf 3375425)) (node (lf 53328528793629) (lf 855787295844155546) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 99135164195684672269221896) (lf 68727732019293)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486540) (lf 52232641372183) (lf 3522841)) (node (node (lf 7969822190145161576584) (lf 17047683198) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 8302034753247350751392) (lf 3539273)) (node (lf 123705863954589) (lf 139101174472877) (lf 7315742819) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 98967589650476) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707362447494) (lf 876623) (lf 2089209)) (node (node (lf 10182836931262867980292) (lf 15033172035) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040583343) (lf 14564270233) (lf 3375401)) (node (lf 51129237020685) (lf 106115288719541) (lf 129757943210148) (lf 3277149)) (node (lf 1335331) (lf 140200551866551) (lf 15906726061) (lf 1695879))) (node (node (node (lf 7379454317793767399558) (lf 109963242962996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8560118009301034123428) (lf 15906611405) (lf 3252619)) (node (node (lf 30238650343447) (lf 1695830) (lf 30238650343447) (lf 30238650343447)) (lf 12953460911) (lf 68725987057693) (lf 3375413)) (node (lf 2214846487) (lf 106115288604825) (lf 1071984270166769830) (lf 3359079)) (node (lf 55528894275619) (lf 12953559225) (lf 13503516619794991923246) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 56630687899719) (lf 16712016089)) (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 11068532859376786292748) (lf 14027432137) (lf 3490067)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 123160269275294) (lf 3506497)) (node (lf 35736342732825) (lf 106115557187757) (lf 15638241481) (lf 3375485))) (node (node (node (lf 73735) (lf 105564391079976) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 110514274869385) (lf 1711436586065690716)) (node (node (lf 1543675923) (lf 12885549120) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 12617996333166656798742) (lf 3326235)) (node (lf 32437673631771) (lf 170427993702422) (lf 7181492323) (lf 3293515)) (node (lf 88521223381137) (lf 139100905906333) (lf 130857723322538) (lf 10469212167))) (node (node (node (lf 79791760605864921497911300) (lf 109962706092076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727112241189) (lf 1925327) (lf 2089153)) (node (node (lf 99516071190661) (lf 16912449603) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622125) (lf 136904298930329) (lf 3522857)) (node (lf 88521223397517) (lf 106115288719529) (lf 1892455) (lf 3375457)) (node (lf 3422904355) (lf 140200551833759) (lf 16980484325) (lf 15033491552))) (node (node (node (lf 24740957888517) (lf 123157382692916) (lf 24740957888517) (lf 24740957888517)) (lf 8560118009301034107016) (lf 1695823) (lf 3326211)) (node (node (lf 47832447049751) (lf 15302516836) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 15101304989) (lf 3506485)) (node (lf 6375596055) (lf 7084382990303170461848) (lf 1908841) (lf 3506535)) (node (lf 29139809902597) (lf 581699) (lf 17114718439) (lf 10201096216)))) (node (node (node (node (lf 4630683653) (lf 13892812828) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 126457663250566) (lf 8523849851)) (node (node (lf 2214731785) (lf 109963645616186) (lf 2214731785) (lf 2214731785)) (lf 103915728511147) (lf 15101206673) (lf 3211543)) (node (node (lf 119309428007061) (lf 126459138850916) (lf 119309428007061) (lf 119309428007061)) (lf 1387137825643986964) (lf 53332690018337) (lf 3227973)) (node (lf 53330676293661) (lf 139100906021045) (lf 128108474212521) (lf 3473789))) (node (node (node (lf 1122439) (lf 13892911144) (lf 1122439) (lf 1122439)) (lf 88859811120685952352403462) (lf 8560262142083443769540) (lf 2089087)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 53332287348761) (lf 3522847)) (node (lf 10404368998033204142098) (lf 105015777091735) (lf 59930162274341) (lf 3359063)) (node (lf 123705863938193) (lf 106115691405495) (lf 68726792478765) (lf 12080021511))) (node (node (node (lf 110511187370117) (lf 125355869110316) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331929636) (lf 7315529805) (lf 2040033)) (node (node (lf 10537312389) (lf 13422477384) (lf 10537312389) (lf 10537312389)) (lf 35737416605713) (lf 6241869851) (lf 3391789)) (node (lf 121506572230797) (lf 136901614297257) (lf 61029808136231) (lf 3490145)) (node (lf 11476983971) (lf 175926222913568) (lf 16980484269) (lf 2031751))) (node (node (node (lf 95118293049477) (lf 138550545711156) (lf 95118293049477) (lf 95118293049477)) (lf 10994736874783114616866) (lf 909391) (lf 3482023)) (node (node (lf 100615985504407) (lf 2031823) (lf 100615985504407) (lf 100615985504407)) (lf 12953460905) (lf 1135030266232406172) (lf 3424567)) (node (lf 12819112095) (lf 1531963) (lf 57731139051561) (lf 3285391)) (node (lf 55528894341157) (lf 55530236715013) (lf 1958121) (lf 10201251864)))) (node (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855906) (lf 44535120453641) (lf 8523833451)) (node (node (lf 82209907429036952849055752) (lf 123157785346106) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739076749) (lf 1613973) (lf 3408153)) (node (node (lf 6789122479188201341064) (lf 16644882534) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 12986944728738600452128) (lf 3408201)) (node (lf 53330676293649) (lf 106115557138605) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 8560262142083443753096) (lf 210015244632158)) (node (node (lf 29139004497941) (lf 139650862661696) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 15101272265) (lf 3211559)) (node (lf 12483543195) (lf 104465954168982) (lf 13134568224772871192612) (lf 3490135)) (node (lf 8265006124671624773784) (lf 106115691372703) (lf 68726792233005) (lf 12482723847))) (node (node (node (lf 110512261243017) (lf 139649520484396) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331913224) (lf 7315496973) (lf 1144052860462039232)) (node (node (lf 1237015) (lf 16644636744) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 53332555816989) (lf 3178801)) (node (lf 8117414157133615939732) (lf 136902151184565) (lf 13208364209916567142438) (lf 3391845)) (node (lf 29139809902627) (lf 175926222913568) (lf 9298226494919463764140) (lf 17046757502))) (node (node (node (lf 647185) (lf 12214362166) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 1958095) (lf 3178761)) (node (node (lf 13745439023113) (lf 17047347326) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 53332690034719) (lf 3359035)) (node (lf 12819095703) (lf 11585104749883086422042) (lf 128108608659625) (lf 3359091)) (node (lf 99517145063587) (lf 125907840344261) (lf 1941681) (lf 16644243480))))) (node (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 15369543813) (lf 1007667)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 53331750363153) (lf 3293455)) (node (node (lf 10330573015638421454856) (lf 16912449622) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3691405331) (lf 69825364418591) (lf 3408193)) (node (lf 35736342749209) (lf 103366643761306) (lf 136904835915945) (lf 3449251))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 99135754527523827993837576) (lf 1711436586065690716)) (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (lf 8707709974640019669132) (lf 1540282755513507910) (lf 3195163)) (node (node (lf 7969822190145161560200) (lf 139654889193596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 6913040483) (lf 3195211)) (node (lf 106113677910169) (lf 103915996946589) (lf 7315742763) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 876635) (lf 17114800353)) (node (node (lf 86321931657349) (lf 15301640259) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715651750) (lf 16711884953) (lf 3408169)) (node (lf 10478164982626875818004) (lf 101717107974313) (lf 127558718357668) (lf 3342685)) (node (lf 2617548835) (lf 140200551866543) (lf 139104127639781) (lf 704519))) (node (node (node (lf 1155085) (lf 12080242740) (lf 1155085) (lf 1155085)) (lf 8560081976655523119240) (lf 14832738445) (lf 3260675)) (node (node (lf 47830836387863) (lf 15033172047) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 68725718491165) (lf 3391797)) (node (lf 6375612447) (lf 136902151184553) (lf 127558852591782) (lf 3408231)) (node (lf 29140078370853) (lf 12953559201) (lf 13503584176538449985582) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 98530627489893313900199942) (lf 16712016057)) (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 11068532857727317475340) (lf 14027432081) (lf 3178773)) (node (node (lf 119307817394327) (lf 16644833376) (lf 119307817394327) (lf 119307817394327)) (lf 169328347856932) (lf 1843297) (lf 3522881)) (node (lf 53328528777241) (lf 106115557187741) (lf 15638241449) (lf 3391869))) (node (node (node (lf 188423) (lf 11274838056) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 119311039013063) (lf 208915598770268)) (node (node (lf 1812111379) (lf 13893107776) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 1540282755446259734) (lf 3391773)) (node (lf 32437539397651) (lf 1396146124410372118) (lf 1876069) (lf 3342667)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 1941613) (lf 11274616839))) (node (node (node (lf 84122371432581) (lf 13892943916) (lf 84122371432581) (lf 84122371432581)) (lf 57727649128487) (lf 15705161932) (lf 2072825)) (node (node (lf 10268876933) (lf 17046683715) (lf 10268876933) (lf 10268876933)) (lf 35737416622121) (lf 136903761928345) (lf 3195179)) (node (lf 121506840682651) (lf 106115288719513) (lf 61029942616135) (lf 3408225)) (node (lf 87650737709102135901454371) (lf 9371810785588751483038) (lf 15906676941) (lf 15301640199))) (node (node (node (lf 86321394720901) (lf 125356405981236) (lf 86321394720901) (lf 86321394720901)) (lf 1400875) (lf 663631) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 15435874383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460909) (lf 16980353229) (lf 3522869)) (node (lf 10551960966121102983190) (lf 9150449853405433594024) (lf 57731273498697) (lf 3539303)) (node (lf 55528894308389) (lf 811075) (lf 16040911023) (lf 109961363914776)))) (node (node (node (node (lf 4630814725) (lf 10469687324) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 1646665) (lf 8389615723)) (node (node (lf 5435957257) (lf 12482895930) (lf 5435957257) (lf 5435957257)) (lf 103915460059301) (lf 1810649) (lf 3227927)) (node (node (lf 101715631349897) (lf 16644866148) (lf 101715631349897) (lf 101715631349897)) (lf 169328347742228) (lf 53332555800609) (lf 3227975)) (node (lf 35736342700049) (lf 103916399599773) (lf 16712016073) (lf 3506557))) (node (node (node (lf 1237127) (lf 11274993704) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 8560226109437932765320) (lf 1720444884832075870)) (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 48934106505241) (lf 3178785)) (node (lf 10404369013426501148690) (lf 105015642742935) (lf 13134568226422340206660) (lf 3408215)) (node (lf 106113677861009) (lf 106115691405487) (lf 68726792429645) (lf 12080701492))) (node (node (node (lf 92919001391241) (lf 126455380754476) (lf 92919001391241) (lf 92919001391241)) (lf 89464347790445215167578120) (lf 7315497029) (lf 2040001)) (node (node (lf 12147990677) (lf 123158724870216) (lf 12147990677) (lf 12147990677)) (lf 35737416572945) (lf 6376087579) (lf 3440941)) (node (lf 121508719763613) (lf 136901614297241) (lf 13208364209916567371846) (lf 3514795)) (node (lf 93469629776035) (lf 21475369008) (lf 15906480301) (lf 16912449543))) (node (node (node (lf 112711552966797) (lf 139650057355316) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318601250) (lf 1712335) (lf 3514795)) (node (node (lf 86871620378758) (lf 16912449615) (lf 86871620378758) (lf 86871620378758)) (lf 11879653521) (lf 1826911) (lf 3473719)) (node (lf 10671579287) (lf 1414197357163462698) (lf 15638257893) (lf 3309935)) (node (lf 55528894275589) (lf 55530505150469) (lf 1958065) (lf 123155503644696)))) (node (node (node (node (lf 13221568645) (lf 16644276252) (lf 13221568645) (lf 13221568645)) (lf 8412526037914533249156) (lf 44535120437257) (lf 8523833435)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (lf 6936768500368374268044) (lf 14832836805) (lf 3424537)) (node (node (lf 7969714099905612644488) (lf 138553901154406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 12986944728738332016672) (lf 3424585)) (node (lf 87046200935750735069642768) (lf 106115557138589) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 16644374568) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 647245) (lf 140203706269886)) (node (node (lf 29138736029701) (lf 13422362691) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 16711950553) (lf 3227943)) (node (lf 1286173) (lf 101167352037526) (lf 13134568226422339960868) (lf 3539287)) (node (lf 8265006124671624773776) (lf 140200686117047) (lf 13429720636300764741676) (lf 12885426183))) (node (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 14832771277) (lf 3162371)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 11879702701) (lf 68725718605853) (lf 3211569)) (node (lf 8117414155484147122316) (lf 101716973658265) (lf 13208364209366475784230) (lf 3424613)) (node (lf 55528088969251) (lf 175926222913568) (lf 1957999) (lf 85772107743256))) (node (node (node (lf 647199) (lf 109963377180726) (lf 647199) (lf 647199)) (lf 129205167038635) (lf 1712209) (lf 3162383)) (node (node (lf 18143619768329) (lf 15033172054) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 69825498701911) (lf 3391803)) (node (lf 8191210140627843104918) (lf 105015911211163) (lf 16712016103) (lf 3391859)) (node (lf 125905424130211) (lf 15369576645) (lf 1908945) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a626e84f90a35 0x24ae07685010951 0xcaa496c20d0011 0x8bc2ac892f8c12) (w 0x24ce1b086129263 0x24d62c1823b04d5 0x242496c1fd1259 0xa920dac1b5034a)) (q (w 0x1b7249bc39706fe 0x20c16c867f0f12 0x24e63c886e68dbb 0x19b249dc6f10659) (w 0x18a2336c0010cde 0x19cc374493d8c36 0x198c3c28728927f 0x1c3a4a0c0010892))) (q (q (w 0xbec188470f8cf2 0x25162e9844e9287 0x1d824a3c2fd061d 0x252e37589498ef6) (w 0x198e00086650cc5 0x20c330878b0d01 0x4bc09686658002 0x1b60a5814700da)) (q (w 0x1bc20a3c7870e11 0x253638286f18f3a 0xb4411783d50656 0x1d963ce8764929f) (w 0x254610982010011 0x1e3a4a9c0d1064a 0x255e38389558f22 0xf624acc7910e0d)))) (q (q (q (w 0xbf4188495b92ae 0x257e49f879292bb 0xc3a4b0c19b07b1 0x15c135496383de) (w 0x17442a2496585ee 0x174410a854492cf 0x19c43bf860a92d3 0x25ae2c589668eff)) (q (w 0x6ae0d581bb0121 0x2aa0ddc1f5061d 0x25be0d6896d80e6 0x146a4b8c1e7061d) (w 0x19bc344497389ca 0x1cc154466f8106 0x25d61c983268d13 0x41a4bbc0d7064d))) (q (q (w 0x1df43054979807a 0x6e4048497b8cf6 0x25fe068832492fb 0x1e324c0c1ff0011) (w 0x182c315877d0f3a 0x260e2d786288efb 0x261637387910d39 0xf624c3c6790ddd)) (q (w 0x86400449898302 0x1e74382498b840a 0x263e0cd83dc931b 0x1ce22ecc5d9089d) (w 0x264e3d089918f0e 0x1bd24cac23b0acd 0x265e3d086f58f0e 0x146a2e3c5c70bb1))))) (q (q (q (q (w 0x1cd425445d989fe 0x1e1c3d049998cf6 0x24b4190499b8ed2 0x267e3ce879a933b) (w 0x15224d0c98b0649 0x164c2a249a3880e 0x1bee33c86fa934b 0x1e6a3b4c7870ed1)) (q (w 0x269e31c898d931a 0x15224d4c2150641 0x1c1c1ef449d893a 0x1e3c3c8874e9357) (w 0x184a4d6c51b0f1f 0x26c61b189af898e 0xf7a3aac7570ea9 0x12642a349b392ae))) (q (q (w 0xcfc0be80f6936b 0x1e2c39349b78676 0x26e604184490d02 0xc9a4ddc6f10d89) (w 0x267c3a649bd9316 0x27064c683da937f 0x18e24e1c9a707ad 0xd7c41f45538aa6)) (q (w 0xd7c41649c586c6 0x1e1c3af49c786b6 0x27263e080088ebf 0x22e24e5c3ff0a85) (w 0x10ea4e6c36b06ca 0x256435749cf8922 0x27461ff854692b3 0x82c2a349d38b2a)))) (q (q (q (w 0x1b3a4eac3ff0b2a 0x1ecc00446cf8f16 0x275e49c87068f67 0x212a4ecc7b70011) (w 0x224edc2eb05ea 0x1e4436a49dd8faa 0x1a9e3c586a693bf 0x13940a549e18d2a)) (q (w 0x19ce339875093c7 0x184a4f2c58d13a1 0x171422749e7899e 0x27ae0fe832093d3) (w 0x9b413581d10441 0x1d763c8875c93db 0x1b624f7c2e10121 0x27c63ca86d98ef6))) (q (q (w 0x10ea359c6790d65 0xce24f9c47708f2 0x8dc19f49f58776 0x27e60ba809093ef) (w 0x8dc19c49fb8572 0x27d611c89f493fb 0x184a4ffc3b90121 0x1dec3ca4a018986)) (q (w 0xa444f886289407 0x9b40e8800893e3 0x186c3154a0584d6 0xb8e1718090940f) (w 0x282630a85b90c51 0xc92338c6711355 0x19c43734a0b925a 0x9a2506c3170ce3)))))) (q (q (q (q (q (w 0xbac1364a0f8476 0x17342a24a11840e 0x1abe3c886ae9427 0xc9a4acc9590295) (w 0x285e1d48a158402 0x24250cc5c3089d 0x9ec1504a1b857e 0x287e11c8090943b)) (q (w 0x28862ce83671401 0x288e13581d104d9 0x1e32512c5270a75 0x16745004a27933e) (w 0x28662e98a189453 0x2672515c0d71415 0xffc251499d86c2 0x8e41e08338945b))) (q (q (w 0x28c61e38380945f 0x286a519c3c50679 0x5c41c1838702ea 0x28d613783889437) (w 0x27fa51bc4ff0c75 0xf0c19e49ff876e 0x28ee0fd82629473 0x28f61e383c90121)) (q (w 0x1ac251fc20f0649 0xf041c046778cee 0x290618183788d63 0x1ac2521c7270891) (w 0xf0c1c146b184f2 0x1ac40488a458272 0x291e303862a8d63 0x292643981ef122d)))) (q (q (q (w 0x14ec4a5c94b061d 0x18ea525c6050c0e 0x18841bb4a4d8c0e 0x6f404281c2949f) (w 0x70e3c38792837b 0xbf418a895f0c51 0x294e30a862894a3 0x162620a85890825)) (q (w 0x24252ac78b0cc1 0x24215dc0a70576 0x10e2172c2f905ca 0x150a52bc0550802) (w 0x1bc43c64a598b82 0x1e6c3ce86e494b7 0x29762f485628f37 0x158252fc0f50121))) (q (q (w 0x101c2a34a618bd2 0x15ec4e84a638422 0x197c3c4868e94cb 0x242347c0010186) (w 0x141114a67814e 0x1e7439a421d843a 0x66c4d986288447 0x8bc2b982588e6b)) (q (w 0x270e30389c294d3 0x14e4535c6050c51 0xbc018832e94db 0x18a44ab83d694df) (w 0x3a44844a718c36 0x29d6117832a94e7 0x25c24bec1a912f9 0x51c34f4a7785fa))))) (q (q (q (q (w 0x1a8e3ab86a294f3 0x1caa53dc0770551 0x1d14334c4490cd2 0x1d160f4825c8e57) (w 0x42253ec4030a91 0xdda53fc18f0096 0x6341ec4a8184de 0x1ca639484489507)) (q (w 0xf740a3c1470d91 0x96a543c25d150b 0xc0c1178a751376 0x2a2e2bb85449513) (w 0xcea546c7870d91 0xc0c4a74a8f8476 0x19d633a86ca929f 0x19ee33d80e91275))) (q (q (w 0xc8a365c7051212 0x3441914a9181ae 0x2a564c281089527 0x1a92340c6810105) (w 0xaa442e46798cf2 0x1a7e3c3869e8d4b 0x1d8253fc4b914fd 0x280e31387619406)) (q (w 0x2a5e17682dd0121 0xcb254cc40d0ab5 0x8dc4db4a9b81d2 0x2a7e1d38320953b) (w 0x1992550c225067d 0xc3a551c0e501c2 0x253454d4aa585f6 0x14e21eac30307aa)))) (q (q (q (w 0x18243168aa78ec2 0xe7c18f4aa98c0e 0x16bc2dc86a49557 0xcf416089f88d4b) (w 0x121c21449f9867e 0x13b425e84a2955b 0x9861308342955f 0xcf2558c1170679)) (q (w 0x2a6c484426184c2 0x12d44844ab38606 0x2ade3278924956b 0xcf255cc2fb065d) (w 0x2aee17d888f06aa 0x2af608489850621 0x45c55fc5970c25 0x2422561c4cf1583))) (q (q (w 0x223c0c0880107aa 0x133c08b861287ab 0x253c490858507aa 0x210c44782d10302) (w 0x7ac51a828a87ab 0x151c48d494f8b72 0x1c1c3c886d5129e 0x7400f859707be)) (q (w 0x6043ee8ac100be 0x249c0b881750142 0x229c42182d1156e 0xf7a1eac85d07aa) (w 0x3a436ac10714f2 0x12c426789091002 0x60401e888f07aa 0xf56421885d05a2))))))) (q (q (q (q (q (q (w 0xd0a4a7c34b0679 0x1e1c3648253044a 0x79c16883df0e12 0x21741ea894f10ee) (w 0x5d40b98181007a 0x148c25143d59086 0x1b262e8854a8a47 0x23f42e285d7089d)) (q (w 0xb243388946946b 0x55c1c182a9114e 0x5c40ba81810946 0x1b2448d81ef146a) (w 0xf4c29181bd0b2e 0x7400f80190986 0x2843ee805f0036 0x5d44a7887707aa))) (q (q (w 0x5cc558884302e6 0x130c55f401982ea 0x148e1c8832682af 0x19540de83a7064d) (w 0x6c00e815706da 0xf5400c8ac300be 0x661e980a10fba 0x1a6a1eac3931339)) (q (w 0x3a425a81070cf6 0xf5443b82fb1212 0x60401e81a51226 0x5d43ee8261111e) (w 0x6402e880102e6 0x1a745398100834b 0x2f418886e70f22 0x60401e887705f6)))) (q (q (q (w 0x6f426489331046 0x5d4130888f034a 0x174400859d07a6 0xf620d2c1730032) (w 0x223c18183d58d96 0x25341ec44c9929e 0xf5233dca9b0ce3 0x229c26488771576)) (q (w 0x20040b98175034a 0x6960c0801900ba 0x694130c261111d 0x660ba81730032) (w 0x69618889850201 0x1f740508a2100bd 0xf5600c88bd034e 0xbec05e8ab51579))) (q (q (w 0xf9c18f44c9807a 0x74264887706ba 0x208c0c083d50036 0x2340d589130346) (w 0x69c40087dd11fa 0xcf20d5c019117a 0x22f40d5888f06a2 0x660ba81730032)) (q (w 0x24920d5c72f0891 0xd6418f40198032 0xf9e272862a87ab 0x1c3c1ec44c98c36) (w 0x1b2e2cc86128d93 0x1b9e08b8119124a 0x29a42ad87650d89 0x2424447840d045e))))) (q (q (q (q (w 0x90c0f785270682 0x162c2bf891b1242 0x15b442188e10fba 0x7419288770c26) (w 0x45c3738063000a 0xf43ee81190226 0x5d40b9808d0142 0x24ea046c9250032)) (q (w 0x3a4083869b0f3a 0x19455d82610302 0x200405087dd02e6 0x5d400c8925011a) (w 0xc92089c909007a 0x74089887706c2 0x23403080650036 0x249400c80a10fba))) (q (q (w 0x2361b0831e80cb 0x2422089c4b31211 0x244c0d48801096e 0x6447080650226) (w 0x1961a689f48033 0x1c6a089c6730e71 0x108c25381178446 0x9862f685608233)) (q (w 0x9aa339c0dd0955 0x1e1438a46e780ba 0x1e2432f80008e2b 0x1cc0d681608e5f) (w 0x24ee30a863a8e73 0xc524a7c4f9094d 0x16c135498585fa 0x9ec14f499d85ee)))) (q (q (q (w 0x70c31549f583f6 0x1ba618881c38dd2 0x2aa510c58d0a85 0xf340484a3580ae) (w 0xbcc4f743cb8796 0x27be17d8970879b 0x2ac61de83bb0121 0x70a55ac5df0c71)) (q (w 0x153c25341c38c2a 0xcec07a8a1e9577 0x11e42b44a1f867a 0x1bbc188456988fa) (w 0x1ba2377c71105f6 0x25b2374c61505f6 0x13fc44d496d8926 0x29d2560c89d114e))) (q (q (w 0x6cc4b64ac385f6 0x1dd43424ac585de 0x2b1e30a862a8d0b 0x1ade33f87890d6d) (w 0x106628c8419094d 0x9aa35bc6b70105 0x14144dc4ac9844a 0x7bc3fc4acb8a0e)) (q (w 0x9fc1c04acd8fc2 0xce2568c397159f 0x198a569c0370072 0x119c1524ad58016) (w 0x1e2c3b9446788ca 0x1c9e22485e50e4e 0x25b256bc27d03ad 0x9ec1c0496d80b2)))))) (q (q (q (q (q (w 0xbc416f809095b3 0x197c3c486ba85bf 0x27ea32fc00103f2 0x1e7437e49fb814e) (w 0x1c0638887008dfb 0x2b6e3cc879d86f2 0x96256ec27d0541 0x1e443cf4adf845e)) (q (w 0x1441314ae18dfe 0x1986330800095c7 0xc0417f81ed0cc5 0x452a869495cb) (w 0x1a16342808294ab 0x142a0a9c1530275 0x11ec286450b88f6 0x90601c824088f7))) (q (q (w 0x912121c0390485 0xdc07c42458072 0x3de01b80f681f3 0x17a030c03500c1) (w 0xd4031405f806a 0xaee23e82ba80c7 0x3c2286c3c50c7d 0xbc07940f1805e)) (q (w 0x1226237848881e7 0x1042207c033081d 0xb402644118066 0xfe61f583f8809b) (w 0x1792284c4730a11 0x11d42f345e588ea 0x8ce01882328bcf 0x8c2077c02f01dd)))) (q (q (q (w 0xc411a42318062 0x2b9e181832c846b 0x267252bc4c514ad 0x23c50d499d8b36) (w 0x1c9e23a8726811f 0x287a50dc02f1545 0x12cc20c4a1f86a6 0x199e33380008833)) (q (w 0x20a000c66b0001 0x19fc041466b8d06 0x20e34380828cff 0x2ca04ec68b0139) (w 0x1ad40b740b38d1a 0x73e35c81ce82df 0x182a224c72d0891 0x1e0c30546838f02))) (q (q (w 0x1a1e3bd87208c17 0x1c8a345c77b0ed5 0x1d5c39e468d8eae 0x2763ab809c8d6b) (w 0x1bfa059c7570165 0x1e1c38f46b98f22 0x1a0e3c386828dff 0x1b3236dc7110db5)) (q (w 0x1c440b746cd8e22 0x73e38881ce82df 0x198233fc7890cfd 0x1e2c52146618f16) (w 0x1c5e3c287168e23 0x1a5a348c7850d21 0x1e1435f46978f0a 0x1c7e3c287408d7f))))) (q (q (q (q (w 0x2333c7750ccd 0x1d2c04140018e96 0x11263a584488107 0x1b0a356c7030d59) (w 0xfb420746c38e06 0x10461f68410881f 0x1042207c471081d 0x1f14004441188e2)) (q (w 0x104e23c84128e07 0x162220ac4790829 0x1ec4004458988f2 0x1c8e3ee80088e43) (w 0x22396c7c90011 0x1f64004473d8f56 0x1d2e3e680088e83 0x2942045c08b011d))) (q (q (w 0xe5c358408f8c36 0x22bc13f844e8d63 0x1dae4f482a48eaf 0x1aec39485b703f1) (w 0x1e20fcc72f0cc6 0xbec1954079804a 0x1dd617d832c8d77 0x27fc04881390709)) (q (w 0x19b4295897a8ef7 0x1dea3c0c4fb0356 0xb761c682dd05da 0x198a176c0510155) (w 0x11aa3bdc2ff0602 0x122e1fd848b09d6 0xe341bf83e10549 0x1e1649c86f28f07)))) (q (q (q (w 0x1e1e17d87750622 0x1e26173836507d1 0xfa454b80f50679 0x1e2e1da838d069e) (w 0x9ec0fd823703ad 0x1eae2f885ac8f23 0x3e23d8c3970d11 0x17c42b040f982ee)) (q (w 0xc0c115832a8f93 0x290e0f5825c93d3 0x27603484870139 0xcba528ca790211) (w 0x76c12c4aa3845e 0x1ad42554ae9844e 0x2bb61138a1a95d7 0x2bb2577c2710cc9))) (q (q (w 0xb441eb4aed8456 0x4369827495e3 0xc8257ac5a915e7 0x1ddc2f24af78402) (w 0x24e44b84af98106 0x34c4ee4afb8e0e 0x2bfe4cb863895fb 0xa42580c84f1289)) (q (w 0x26e2034c2d300d2 0x156a581c4fb0a06 0x2c1e1178b058a4e 0x2c2611785711609) (w 0x2c2e24384811605 0x18dc586c993094d 0x2c4651b8884961f 0x184a589c34b0641)))))))) (q (q (q (q (q (q (q (w 0x15e42a24b158696 0x2c663108a36962f 0x206258dc2c10485 0x3da58ec19b031a) (w 0x2c7e19d833f02fa 0xcfc05a80dd0209 0x96c0ec8225064a 0x7ac29c410584ba)) (q (w 0x2c8e434844e9643 0x14e2592c75d0e39 0xf7a593c5270ae2 0x79c5064b298492) (w 0x102c2ef85609657 0x2cbe4eb83d8965b 0xf5a598c0e30cc5 0x2cbc4ae4b3393ae))) (q (q (w 0x2cde457844e966b 0x237259cc9d7061d 0xff45104b3b8096 0x2cf6100874087fb) (w 0x1e8259fc213063d 0x177c2b14b418d06 0x1884281863a9687 0x2d161f7897a8a07)) (q (w 0x2d1e23a84730c6d 0x18ea5a4c1670c75 0x3ca5a5c62102da 0x13fc0794a5594aa) (w 0x2d3616783d681e7 0x9725a7c18707b1 0x147a5a8c03f002e 0xc8a5a9c46f08e6)))) (q (q (q (w 0xb40834b55868a 0x34c39e4b57805e 0x954007825a96b3 0x2d760ca83d896b7) (w 0x14e21a2c3450641 0x37419e4b5f83be 0x2516476894496c3 0x25125b1c5d3166d)) (q (w 0x23e422749458b9a 0x2d9e2ef85ac96cb 0x96a185c30b0cc5 0x9725b4c25d038e) (w 0x19aa5b5c03f03e2 0x2bb41964b6d832e 0x89c12a4aed8656 0xfc3a24b6f83b6))) (q (q (w 0x2ac23a2cb6f0cc6 0x88c25546898d12 0x231c3e789b896df 0x14ac5af4b7191d6) (w 0x2dce0b4837896bf 0x214a395c72b09d1 0xf7a5bac819074e 0x26e25bbc2d7032e)) (q (w 0x26e25bcc7cb118a 0x1dc25bdc7db119e 0x29d22dfc5bf0892 0xc2c1bb47718606) (w 0x2df62d189b88617 0x158a344c68907d1 0x2e062c08b7f847a 0x198a5c1c6cf0d01))))) (q (q (q (q (w 0x9625c2c7290a56 0xac43934235846a 0x58e0b18378970f 0x2e2615b82b104a9) (w 0x2e2e184852b0efd 0x2e3636787730bc9 0x146a0b1c16307b1 0x24ea5c7c16502da)) (q (w 0xb4439a4b9189ee 0x2de64738b789727 0xc8c01382011391 0x1e4a5cac34b1626) (w 0x265c54d4b978dfe 0x2e525ccc3031632 0xd2c1924b95874e 0x2e7635a86f89737))) (q (q (w 0x169c09a86ad0355 0x2c4356c37706f2 0xb0c1204b9f86f2 0x2e862b385610483) (w 0x281a5d1c5b91641 0x7641294ba592be 0x2d419f8b9b044a 0x41c08480dd174f)) (q (w 0x2cb431b4ba98696 0x2cb6111899f094e 0x18da5d5c95f061d 0x1e543144bad89fe) (w 0x2e8c2dc8baf9292 0x129c08b84289763 0x26ce4d9862e822f 0x129a5d9c0d10a45)))) (q (q (q (w 0x156c5dac76d0d6a 0x2e742534bb7845e 0x15cc5db860914ea 0x1be435a84a8973b) (w 0xc1418386608df3 0x39c0718664976f 0x2eee14081d69773 0x10a4164847f0c05)) (q (w 0xd2419f4bbd84ba 0xcf411f8a5e977f 0x297e1a78ab10676 0x4225e0c6070c71) (w 0x1bda5e1c03f0176 0x8bc53a855d0d16 0x103c38b87288def 0x1c2e345870a881f))) (q (q (w 0x2f1610383910641 0xc4a171c2f705c5 0x3c5284bc783ee 0x3e05f8a0d07be) (w 0x2f125e4c48d08d5 0x255c3144bcb86c2 0x24ce2ce8932979b 0x1e4a5e7c18b07b1)) (q (w 0x163c5094bd18d06 0x12c2b98a869427 0x80c10b800897a7 0x1d4e343875297ab) (w 0x18c61a586310645 0x2e725ebc6b50ed9 0x267c51b4bd9881a 0x2f760c7810297b7)))))) (q (q (q (q (q (w 0x27425efc3471539 0x25ec3724be1840a 0xcac3c2830e97c7 0x7bc3c2c22f05f6) (w 0x2f9e5da855697cb 0x14ec213824b0ab5 0x1cec3ae86870d16 0xbec4b1424b8e6e)) (q (w 0x2fae4eb831097d3 0x129a5f6c94d0ee9 0x2fc63a68bef8446 0x92e2b785270495) (w 0x12d44b089990e09 0x2c9e0f78b269333 0x150a5f9c0bd14fd 0x12d42544bf58932))) (q (q (w 0xc8a5fcc0e917ef 0x187c4dc4bfb8192 0x2ffe0ce83de97fb 0x1c6a600c3f50ef5) (w 0x18745fe4c038eca 0x2254259889a97fb 0x2fae5f58960980b 0xd125ebcbd70959)) (q (w 0x256c5294c07873a 0x302e2c585469813 0x2ef2606c9930959 0x162c2ab85d10bbe) (w 0xb44451852d1092 0x1a1c4a78b511372 0x1a8411187650cea 0x5c084889f0d36)))) (q (q (q (w 0x39c5dc801507ea 0x1ef444988970336 0x121c240840d0966 0x8a4116841f0ae6) (w 0x228c1ab833e8d0f 0x8bc43c82250fd2 0xd2c19f484981ba 0x42405f88a310c2)) (q (w 0x1a1c21387250cf2 0x21240cd804b1772 0x1ef4449889701ba 0x15cc243840d0966) (w 0x21e4114822d044a 0x2dbc38d4687845e 0x2126606893a8f7b 0x76429c87610c5d))) (q (q (w 0xd8c4f348939736 0x2d4626c862a912f 0x195444e84b51135 0x22725dec3570fd2) (w 0x8541924c0f8caa 0x165c6024c1181a2 0x2ef432a889d0c26 0x1a1c28c4bbd8962)) (q (w 0x1e5c1118755095a 0x103430a862b0f1a 0x128c1f8824a8d0f 0x139440580cb094e) (w 0x2ed42ad868709b2 0x20ac44f840d0a4e 0x22444538ac1112a 0x19142cb85990b16))))) (q (q (q (q (w 0x2ef432788a50cae 0xd5c309856d113a 0x1e3c28c46879136 0x15fc450480b8c4e) (w 0x1a1e1ab86130d0e 0x1a1a5dac0ad01dd 0x266c2ae4687898e 0x1a1e32a86868abb)) (q (w 0xc3a4cdca2714a5 0x2ef638386071272 0xa0a602c18f12e5 0x9a2141c29f0b56) (w 0x41a00dc01b004e 0x22422d5c3d914f2 0x2b0449d4c138cae 0x1b243d38645114e))) (q (q (w 0x1a1c3f4819b0a1e 0x24ea343c64f114a 0x1a1c6094c15933e 0x26b64d6862a8d0f) (w 0x2b9618b8ae50621 0x24ea609c645114d 0x1b243d34c178f4e 0x306e60a878c9833)) (q (w 0x303a60acc150e09 0xc0433046878d0e 0x307634081ed03ba 0x7bc29f8a4b175d) (w 0x30863bd897a983f 0x2ec2611c5b10e51 0x2dc1884c258a4e 0x1a0433586610ef6)))) (q (q (q (w 0x30a605f877a984f 0xc5a615c317061e 0x2f40c68a95952a 0x140427c89b8985b) (w 0x30c65f88518985f 0x2e72619c9550e6d 0x103444e8ac10966 0x1a1c43c86550c6a)) (q (w 0xb5c5ff4b9d9826 0x30d62bf861297ff 0x2e765ce88a1098e 0x226a61bc19d1371) (w 0x21e25cec7e9173a 0x1c1437886870d76 0x2c5c2f985629873 0x21e4112822f1142))) (q (q (w 0x227c61c81d90d0e 0x1c1c49c8be9061e 0xf5c343887905f6 0x18ac289893a913f) (w 0x1bd44aa87a10a27 0x144a450c6150de6 0x1b9449f899f0f26 0x22841958249061e)) (q (w 0xc3a450c61505f6 0x24e461cc32b0492 0xf6438287070de2 0x191444e88a71142) (w 0xbec307889f0caa 0xda41b1889110c2 0x21e432788a5173a 0x1ca244fc7e90d0e))))))) (q (q (q (q (q (q (w 0x18ac314845b09b6 0x30ee30c862a973b 0x13642514c3d89b6 0x184a620c3f1187f) (w 0x131c3654c438b26 0x2a7a623c36b188b 0x30cc3154c49840e 0x108a619c619129e)) (q (w 0x20aa592c537164a 0x227e3f4889f188e 0x1fa42ce836b13cd 0x2252625c89f112a) (w 0x1fa41b4889f13ce 0x279e44f88950b2e 0x128a626c4db0c5d 0x2bfc35d4c4f8196))) (q (q (w 0x159c2b082250bbe 0x1bec61c83d695ff 0x30e617d870f130e 0x1e9c44d8a37181d) (w 0x225444b88611872 0x312c41587e9113e 0x224432788a50c2a 0x21e432288a713ce)) (q (w 0x134c2df49e78d0e 0x2fa44b8845b0bc2 0x18a431586391276 0x1bcc3cc87a71272) (w 0x185417d86bb1872 0x165c4f34c0f845e 0x18a244ac89f112a 0xe9c4bb489f8c0e)))) (q (q (q (w 0x96c4dd833093cf 0x18e44cb83309377 0x18ec4df851a9897 0x41c33c87a6937f) (w 0x2fda628c19b146e 0x2b0451b87a50d6a 0x21e444a80e9113a 0x229430a86350d0e)) (q (w 0x226c60986550c9e 0x21e6387873e8d0f 0x264430a87a10c75 0xcbc304855a912b) (w 0x1cfc39d86fb0d16 0x3a425b840d0956 0x8ac11386649137 0x2fde283893a9583))) (q (q (w 0x1caa609c98d12c1 0x18e4269845b0b46 0x1e84529862b1276 0x1bcc37a80bd12aa) (w 0x18540748a9b0f0e 0x2b24197478785f6 0x185c2da86289593 0x31560f08c2698a7)) (q (w 0x2a6a62bca270c71 0x10342534c598c0e 0x25c04a851e98b7 0x25e2bb8260812b) (w 0x242130c5d11395 0xbac53d4c5d8346 0x31760d98c5c98bf 0x25a2141c2830551))))) (q (q (q (q (w 0x7bc29f4c618aee 0x31962bb854298c7 0x14ea633c1e50cc5 0xc42634c30f0c12) (w 0xabc2ac4c6b8172 0x1a1c45145598562 0x48c0b982e29147 0xd4c11d826b024e)) (q (w 0x49c0b9812298db 0x31be2f6856282e7 0xfe2507c353141d 0xc3a389c72f0e26) (w 0x227e0fa85b9113e 0x18a426f84e71845 0x181c17f8a470cc6 0xc5c18780b90182))) (q (q (w 0x30ee26f8c3a9847 0xd02638caa71411 0x2ac4048834181ea 0xb861b282f305c2) (w 0x146a179c5291709 0x18a226ec4dd09f6 0xc4a5c2c6170b62 0xc4e0f78301016e)) (q (w 0x75a639c2050641 0x422160c2bf0582 0x286263ac04b0972 0x5c45334a1991ea) (w 0x171e47a85c694cf 0x13fc5f38605161d 0x184a5f3c40d0966 0xa40044c778b0e)))) (q (q (q (w 0x205640a844e98f3 0x8ec63dc5870acd 0xf9e30a83e698fb 0x26da63fc4e51359) (w 0x159c01d8413099e 0x26de2c386130476 0x320613280a304d1 0x320e4cf85051275)) (q (w 0x18aa642c23d067d 0x321e1818a7514b6 0x322605f80410211 0x31d207bc17701ed) (w 0x16c13641778336 0x32364aa8a089917 0x22ca647c3a7063d 0xe41354c918cae))) (q (q (w 0x195c4e44c93806a 0x16c42db81aa992b 0x326632288bc992f 0x193c45d4c9b8cae) (w 0xe7c5aa4c9d8cae 0x236106808c993f 0x232650c3930645 0x834391408d81a6)) (q (w 0x186c3434ca383fa 0x329e106873c994b 0x18e2654c21104d9 0x72c1184cab8bc6) (w 0x32be59688b6995b 0xba4028820904d9 0x99400e826a9963 0x2bae575876c9967)))))) (q (q (q (q (q (w 0x18ba65ac6050ab6 0x151a3c7c5210f1e 0x35c1924cb78942 0x32ee06c80089973) (w 0x32f601b8039067d 0x1e3a652cca50c51 0xc523c7c4e5032a 0x2f5c2ab4cbf83ea)) (q (w 0x3292660c40d01d2 0x185431b4ca58726 0xcfc0be833a8c6f 0x225644a84a682fb) (w 0x2502661c4ff094d 0x2a42662c3f307ea 0x2e145ce4cc7874e 0x15bc2938a989993))) (q (q (w 0x44e08984ac9533 0x1482665c4870a3d 0x992666c487033a 0x17de11d85650bee) (w 0x1e7a582c56f1609 0xf0419d4c8d991a 0x1841344ccf8472 0xec20940619902)) (q (w 0x104e2be856684d3 0x12a22bec0a908d5 0x13ec2074c8189fe 0x7ec4ee440f89fe) (w 0x2b8a668ccb304ca 0x2c644824ae38412 0x335606a89dc99a7 0x2772209c23b0825)))) (q (q (q (w 0x1a2266bc1ff0422 0x12cc48246898746 0x11ac0a7813a99b3 0xa4c14c83830156) (w 0x1c4014801d052e 0x149c2b785388527 0xa660058722852f 0x226a66dc8fd089d)) (q (w 0x7dc29d489b8ae6 0x257c3174cdd87ea 0x226e117889a99bf 0x1aea643c61b190d) (w 0x12d45ee4ce18ce2 0x640df4bdd81d2 0x338e006868e8033 0xc92672c75b0a75))) (q (q (w 0x6040904ce7841a 0x1bec3054ce981ba 0x90a676ca9b19d7 0x1d43914cef83aa) (w 0x2b72678c39702c2 0xec20a4add8406 0x162601d8588882b 0x113a03cc46300f1)) (q (w 0x3245ac4cf391ea 0x31962e68c6496b3 0x22a648c6551921 0x1754580408b810a) (w 0xff62e783fc9603 0x31da4dbc355136d 0xba45714c7786aa 0x2b762e48adc95c7))))) (q (q (q (q (w 0x2a7262fc5d718bd 0x28400c4a9d800e 0x27e665e89f88033 0x2dea04ec1930139) (w 0xfac3894b7b91f6 0x103e239840e8e27 0x2b2a581c4731605 0xbc5dc4acb88e6)) (q (w 0x2b060188ac09773 0x2c2a617c473185d 0x12dc6604b0b88e6 0x33161f58cc49983) (w 0x31b24ccc4ff1331 0x11cc3c04c6d8b06 0xe401d85648f03 0x2f7e0038bde8073))) (q (q (w 0x1e02207c3ed081d 0x15c08e4781968a 0x17a42d64cf586ca 0x2d9267bc27f0b8a) (w 0x2d0a67cc5d70b8a 0xb3c50d4b43844a 0x96c18281f105ae 0x1b3453a833114d2)) (q (w 0x33ee117804b0df6 0x29d2521c5751485 0x1bec3d08cfd949a 0x15c42ad876f0ed2) (w 0x1d023b4c527045e 0x67a67fc9eb011a 0x17045b2419f8d6e 0x77433146b78b9e)))) (q (q (q (w 0x3246504b6583da 0x75c15f83ce9a03 0x26fa15fc17d0676 0x13940ca84ff0966) (w 0x340e4d383d8937f 0xc5c1878c291991 0x26e2682c93912aa 0x294c31585b709b6)) (q (w 0x18ba683c615170a 0x2582684c5b709c2 0x7bc0fc4c15982a 0x343613c829e9a17) (w 0x222a687c5c10a89 0xd744454d118cae 0x345604187769a27 0x345e0cc8045020d))) (q (q (w 0x1ca268cc0750551 0x1e4c5044d1b8b7a 0x347e18b8d1d927e 0x279a690c77b1739) (w 0xedc1c24d23842a 0x3496060877a876f 0x24e44aa8a470621 0x2ab60248aac9a4f)) (q (w 0x243a694c6451235 0x34b64928d2b8c96 0x34be1eb89d717d1 0x10f2267c4cf04d1) (w 0x341a10dc21b003a 0x2c444434d31969a 0x34ce2ed844e9623 0x212269ac20113cd))))))))) (q (q (q (q (q (q (q (q (w 0x1f8427f840d01d2 0x20dc4208829107a 0x1daa424c8391062 0x305269bc2a50bae) (w 0xa742d64d3989fe 0x1ac41e882c1058a 0x27fc51e838702f2 0xe5c03b8073089e)) (q (w 0x34da14ec27b000e 0xa7614e827b072e 0xe1a160c5c91a65 0x28da51ec27b072e) (w 0x5e416f4d338c2a 0xa76003829d147a 0x176e10185db14f9 0xa761cb829d15b1))) (q (q (w 0x47c093833501f1 0x27ec15c80910146 0x13b429240a382f2 0xae6278846a81f3) (w 0x95e15b82b104ad 0x29b219acb33062d 0x1bac49f89490f26 0x29b63788330947b)) (q (w 0x250a53eca790201 0xd844f54d3b93ae 0xf5c4ab8a089a7b 0x5f466780909a7f) (w 0x350e50082689a83 0x2c9a4d2c1ff1349 0x30226a2c1ef1296 0x1fcc47488fd0336)))) (q (q (q (w 0x351e1b586550c8a 0x15fc2b04d4984ca 0x11e423e88f51a97 0x2ebe5d78b269a9b) (w 0x23d26a7c35d0641 0x255c5294d518cae 0xd54132495787ae 0xb440f3828a9aa7)) (q (w 0x65427289b29aab 0x356632788f49aaf 0x14e22b4c5830ad1 0x261c4a3494b9296) (w 0x35761a383209ab7 0x1c4416682d50d01 0x23d42fe8d489abf 0x3544457858f0b5e))) (q (q (w 0x23e4226844b0bba 0x358610887029a93 0x35642ee8d4903fe 0x35826a4c44d0896) (w 0x7c2a34d5983a2 0x1aec44182370e06 0x1e343788d5904da 0x8942d78a530bfa)) (q (w 0x177432288fd0b32 0x7e226844b0c46 0x302c19284a11885 0x177400f8869041e) (w 0x351c226844b0c46 0x7e2d78657115e 0x7c621c64f11f1 0x7e41a88f51a92))))) (q (q (q (q (w 0x1a0a6a3c0ad065d 0x294c293879305f6 0x7ec38146838c2a 0x1c0e1aa8d531966) (w 0x23c438186831105 0x166432288fd0ad2 0x2c64472456985d6 0x23a45e586839132)) (q (w 0x1c0e32288fd0caa 0x23945148a9911a5 0x220c11d835511e2 0x1d9437882250d76) (w 0x21a42b48a530f1a 0x294c3c6899f0e06 0x23b447a864511fa 0x7c2e885d519f2))) (q (q (w 0x1a0a00fc5af106a 0x2d7440a45698722 0x7bc4a388a3072e 0x195c457856910d2) (w 0x1e644cf870f130e 0x11342258a530f1a 0x1a0e30a8bae8ad3 0x15a62b4865511d1)) (q (w 0x15a4381c64511f9 0x1c0a2b4ccf90b5e 0x254458948158d06 0x1da444147c58f8a) (w 0x195447484ff0f8a 0x205443488e5081a 0x100402f47038e06 0x11dc261843513e6)))) (q (q (q (w 0x165c44b84790112 0x2054434870311a6 0x7bc12c4089848e 0x2262d780888e07) (w 0x15a40448d4b11e1 0x11e423e85d519f2 0xbf44bd4089803e 0x193c2ee44798c42)) (q (w 0x1134225852f0112 0x112e16889568113 0x23f22b4c879094d 0x195c45786450896) (w 0x195c45745dd909e 0x17442ee86b68f8b 0x113404488ed128a 0x7e47a801f0b5e))) (q (q (w 0xcaa044c0d7193d 0x81c1ea444d8606 0x20561048d188bbb 0x25d2427c22f0661) (w 0xb444c7487981ae 0x23b610a85229133 0xc8a4a2c3950645 0x79c18b49758692)) (q (w 0x2ebe5da84a893e7 0x16fa5dac3490649 0x2f6c3824c9f8bc2 0x103427f889497b7) (w 0x131c309857f11e2 0x23942598d390fe6 0x191447e865511d2 0x55c4694cf991ea)))))) (q (q (q (q (q (w 0x23d462188f519f2 0x263a3e2c8f50f8a 0x23a46a888af17b6 0x193c47c86150caa) (w 0x180c164864511fa 0x11f447a87c50c1e 0x7e472801f08ee 0x191447c8c0f11f9)) (q (w 0x22bc460846d0c9e 0xd8c43488351aa2 0xd5c6a688f11106 0x1f1400f87f306d6) (w 0x2bec1eb401f91ea 0x2dc5b2446d9386 0x11f61d58bfa88ef 0x2682307c0c91555))) (q (q (w 0x25d23e2c0d106c6 0x349418b47f38192 0xd3c0d783e8906b 0x220e1ad8a9290d3) (w 0x312457c2c90551 0x1992062c6670d26 0x8ec2b54665838e 0x1a4e08582628ccf)) (q (w 0x22460c2250899 0xcea469c32503fa 0x19b438c48e5869a 0x1fce1d587f28e33) (w 0x184a474c0e916dd 0x13fc37c48f186aa 0x23d62ea86328df3 0x23f649188f990b2)))) (q (q (q (w 0x268628d84530a3d 0x270e40f84f31245 0xc3a555cb3907bd 0xd5451441c38386) (w 0x2f6e53180609673 0x2162277c4ef19e5 0x16dc3954c4399a2 0x34661f884a299f3)) (q (w 0x128a227c01f089d 0x582692c0d5080a 0x1dc14f8467004e 0x3526101872288cf) (w 0x2420dac01f0369 0x7c4ff4091803e 0x1ac600f86b093ff 0xb924bec01f12f9))) (q (q (w 0x7c4fc42e5803e 0xb7e00f82de93f3 0xf2a50fc01f143d 0x7c4fd43cb803e) (w 0x2ac600f8ab093f7 0x1daa3c5c01f0f15 0x7c16e476b803e 0x2a5e00f8a9685bb)) (q (w 0x297a171c01f05c5 0x7c62e4a5f803e 0x31b600f8c6c98bb 0x299a170c01f05c1) (w 0x7c14e4a67803e 0x1a2600f8688853b 0x34da051c01f0145 0x7c1604d37803e))))) (q (q (q (q (w 0xf3600f83cc8583 0x315200fc01f1a81 0x100c2274c5583e6 0x128a6a5c4a31a83) (w 0x12dc4814d4d89e2 0x169c2df4d5191b6 0x35864c389709ab3 0x2c026b1c64f124d)) (q (w 0x171c4e54b018b86 0x170c5b14d658af6 0x359e11e8b1e96c7 0x34926b4ca3d061d) (w 0x33cc4ee8d2589e2 0x226b5c29d15a2 0x35042a34d6d8802 0x35c622d85be9adf))) (q (q (w 0x159a2f8c5f10ad5 0x16242b14d738b06 0x35843cc45638ad6 0x1ce639c86b09ac3) (w 0x35d61d68af110b1 0x49a6bbc357135d 0x13c0934d79835a 0x6fe04381be9af7)) (q (w 0xf2e65e83cb143d 0x27726bec23d0acd 0xe5c39c4d7f853a 0xbc40d6896c8e73) (w 0x36062798c4e92db 0x2b8c1748a3b13b9 0xf2e1a983ca9477 0x24d2571c353067d)))) (q (q (q (w 0x31c4ee4d8385c6 0x361e057868e9b0b 0x33ca6c4c1ad0121 0x33ca6c5c5cf0b82) (w 0x363642c85d70b8a 0x69e0db81a70121 0x363e20382170a91 0x2772553caa70c51)) (q (w 0x8ec1704d91804e 0x364e23f842285c3 0x365642d83a31041 0x10da6cbc2130011) (w 0xc826ccc01d0052 0x36464f583231b22 0x2e7a6cdc57f1629 0x8344ee4b7396e6))) (q (q (w 0x84c3914b9f83fa 0x6b44fc4d9d8402 0xd0a6d0c11b1b3f 0x24211fc23f0782) (w 0x2caa11fc23f148a 0x32144ee4a4585a2 0x10c3bd4b2b818e 0x16e43048d688087)) (q (w 0xb442364c859762 0xa742b588590bbe 0x125c0b0446d847a 0x368411f806f1b47) (w 0x19c4f8406f8faa 0x101c2a4802b0b5e 0x79c2ba8c84847f 0x8fc0118da293e3))))))) (q (q (q (q (q (q (w 0xb440f389f1122e 0x216403a8da2847f 0x1bc0878111047e 0x1be30a846d13ba) (w 0x169c26d84e10b7d 0xddc5038a5303de 0x1c044aa8af1061e 0x1e9c3cf870f130e)) (q (w 0x1bc45182fd1632 0x185426288dd04d2 0x1be48288cb11e6 0x13cc11fca190c65) (w 0x243c03789231433 0x21cc45c883f124a 0x4540868b2a80df 0x185463f406f80de))) (q (q (w 0x24e45268970822b 0x2cae3828707133e 0x36860ca82d107be 0x1d5428d84d911f9) (w 0x36826d1c3d90e1a 0x263458c4da189fe 0x228c6d3cb5d1b4b 0x4546d08da29b53)) (q (w 0x12c4037881f032a 0x13fc43988b9107e 0x1be4878925120a 0x25544b88c531a41) (w 0x2c57887071272 0x248c42c89dd0c2a 0x23cc1cd839708da 0x1ab2005c7d31196)))) (q (q (q (w 0x294c05784db09c2 0xde4491895d140e 0x1c044aa8d7502c6 0x1e9c3cf870f130e) (w 0x228c31082fd1632 0x4fc26282690016 0x241443988cb11e6 0x21641cc8da88017)) (q (w 0x65408a89231b42 0x13fc037800b103e 0x22e4492883f120a 0x2e2588873121e) (w 0x6044aa8b5102c1 0x185469983d90f3e 0x43e0878d9e80df 0x2e22236c9d7128d))) (q (q (w 0x2d463938b4d028e 0x2a5c4c1950229 0x133c63d400b898e 0x8ec6b944cf8476) (w 0x1314690c26918f7 0x18544df400b8016 0x81410c89dc937f 0x368650489171b3f)) (q (w 0x216458c879f12aa 0xc9448283a71146 0x24941a48a911a02 0x1fcc49180c9121e) (w 0x27726d5c00b098e 0x270458c4dad819a 0xe5442c88a305a2 0x26fc49149c18752))))) (q (q (q (q (w 0xc8c48289c11b5f 0x20fc1a488dd01a2 0x36ac40f8195124a 0x2c263890f1172) (w 0x2e7c1924dab898a 0x133c5df810d1b63 0x2c1a48dab0476 0x13e02780088017)) (q (w 0x2c62267cb010c65 0x2c644524b01933e 0x20d418748a5920e 0xfb466188c2906b) (w 0x20d26d9c2231b57 0x6443354db596ca 0x2d8c3194db78306 0x36e60568b6496c7))) (q (q (w 0x1a3a665c1931995 0x2e0c13a4dbb815a 0x185427f89069707 0x20126dec6390c7a) (w 0xf5c1ec82d1032a 0xb441ef4dbf8722 0x370e69988369b83 0x13fc63fc19518fd)) (q (w 0xb444294dc58c2a 0x3726109874a9b8f 0x113a162c2c50ac5 0xeb447a4dcb8b86) (w 0x20426e7c4f31b9b 0xf5a6e8c81d081a 0x2d340b1819f0132 0x374e31082fd07b2)))) (q (q (q (w 0x37026eac5cd0c65 0x13fc62d4c37986e 0x9726ebc90711be 0x26e40f782d7012a) (w 0x25631b85e10b7e 0xf5c1ec82d7033d 0xaf615e8cee9bb3 0xf5a677c3810676)) (q (w 0x2412595c2d11656 0xe6c50c4ddb898e 0x5726efc4c71bbb 0x188c4e18d750196) (w 0x60409484c7027e 0x1c3c38083d906f2 0x188417e8b190f4e 0x377e6ed8ddf1146))) (q (q (w 0x368a6f0c4c7103d 0x368e31188590732 0x654168856907bd 0x2c626f1c4ff0ad3) (w 0x37964518c199832 0x13fc2068de31b46 0x12c448e88dd120a 0x37842638195098a)) (q (w 0x20fa6d1c00b1bbe 0x24926d1cda3098e 0x368e6d18ddf898e 0xb7c69b827f19e5) (w 0x5640b0813909e2 0xa741cb89dd00ea 0x2cac42c4de38faa 0x13fc08d8de79bc6)))))) (q (q (q (q (q (w 0x37a60658905107e 0x20fc6f4810f1bcd 0x43e065890509fe 0x25c412e80431739) (w 0x1cdc4c386cd12aa 0xb4425381e70e7e 0x12b2021c4ff0c2a 0x251c4ae8b9d1b72)) (q (w 0x1e944c389550d6a 0x228c58c87a70f3e 0x17845c4881f021e 0x24145f384ff081a) (w 0x248c46e86150ae6 0x232c3e9891d107e 0x43e26284b111e6 0x1d544dc84810a31))) (q (q (w 0x30cc3cb818b033a 0x185427f8ac7135a 0x43e263810e9b73 0x2c6e19f8b1b0679) (w 0x2c6d1810f1bbd 0x43c2638872821f 0x368e5f18946821f 0x43e08784c7121d)) (q (w 0x43c6efc4c71171 0x6544e08974821f 0x1fcc4828de101a2 0x228c5868b189bcf) (w 0x25ca6f4c4ff0726 0x37a46f0819517e2 0x2374068840d12ea 0x13fc48e8923098a)))) (q (q (q (w 0x2c2588de7120a 0x200a5f8c4c7021e 0xe541c988411712 0x10345868b191056) (w 0x20dc418897509fe 0x43c25884c501a2 0x243c0058bf1107a 0x131c4928ddf098e)) (q (w 0x32ac2f08b02821f 0x6846c449758c72 0x15c0d6811c97e3 0x17f42fc8c929b13) (w 0xe6c51c86330122 0x32c6c484f3145e 0xd4c19e4a2f86a6 0x4d44f080ee9473))) (q (q (w 0x12b44a780b102d2 0x1e9438086b506f2 0x188458c82fd0f4e 0x3ec09f8a2f1146) (w 0x13fc08784b10652 0x654364873e81df 0x13fc0b4c40d094e 0x7840f9866293c3)) (q (w 0x4ac16c8141062a 0x26e439486e302de 0xf6c30e85e30892 0x1c3c31d8a4d0c7a) (w 0x332c28d89a1130e 0x1cfc111874d09ba 0x65427f840d095a 0x5be550855a8257))))) (q (q (q (q (w 0x15bc30185cd122d 0xb2423f816f0ada 0x1a2c3a683db0a3e 0x1cfc39d82230e1e) (w 0x18f466186050bbe 0x65427f840d0c76 0xabc2af416f86a6 0x1034586816e8abf)) (q (w 0x3bc6f0816f89fe 0x2374206810f0962 0x376c005891d098a 0x248c5868d3281df) (w 0x237420684b101de 0x13fc005891d098a 0x1e8409540ef9bb6 0x103427f84ad1322))) (q (q (w 0x377449d89228257 0x2c64451812b103e 0x37425689910f42 0x376c20684ff01de) (w 0x1f4c48e84c511ba 0x12c443988f31196 0x22e408782470016 0x3be27f88b08017)) (q (w 0x267c111893b1bad 0x28be0688db08dc7 0x2e005810f06a6 0x43e0fe820d1391) (w 0x8c2649c0130d1d 0x243a35ec6610d7a 0x8e4131400b8016 0x5d40df83ce9b63)))) (q (q (q (w 0x2e263800a837f 0x98c16d82e90121 0x2b42554dd783f6 0x2e00589249bbf) (w 0x379e38887730bcd 0x2a601cc03084d 0x11b41ec400b898e 0x145628a83d888db)) (q (w 0x216a6f4c2d70cd5 0x338a6f5c80507ce 0xc5c17f8301005a 0xb440f3897104ba) (w 0x338e4d08728805b 0x6741ef809b0a3d 0x37b64aa83e68137 0xffc48b8a491449))) (q (q (w 0x237426c84a307e2 0x65427f89e10a36 0xffc2e38a20944b 0xbfc22b87128b8f) (w 0xc3c29d80b90182 0x29242938b27062e 0x336446e85c7122e 0x241443987d3144a)) (q (w 0x23742e38916944b 0x171e51285730ae2 0x171a512c58d1395 0x1c3449c875d0eaa) (w 0x207c0ca83d90e0e 0x20fc00585c79bba 0x30dc2df4def8692 0x2b1c31484e109b6)))))))) (q (q (q (q (q (q (q (w 0x30de5e78b4d0c2a 0x12ba6f7cdef0cb9 0x1b346f8c02d0a9e 0x1e343cc8223130e) (w 0x37cc5048c369be7 0x18dc2f08de310b2 0x20fc3e988cb11e6 0x37ce40f887309fe)) (q (w 0xffc46e840d095d 0x149c2b8853a895f 0xfc425789171492 0x1ad456384d90946) (w 0x1e7c3d2875d12aa 0x37c442c44af89fe 0x378c1118939151a 0x37cc38287070e12))) (q (q (w 0x21cc41f88cb103e 0x29226f1c4ff0c6e 0xf0c0a983171baa 0x1c1c56c83871272) (w 0x216413d83d90732 0x54e43980b5148a 0xc5c18882d71839 0x32ac5e783df183b)) (q (w 0x1e644cf870f130e 0x248c30a83e70f1a 0x207c4ee819502a6 0x37bc05a80cb019e) (w 0x20fc3e988cb11e6 0x23e26f7c34910e6 0x1e9c3878af11aea 0x207c4e189051632)))) (q (q (q (w 0x267c6694df18c46 0x37ce5ae870519a7 0x2dca6f8c8a31be2 0x135427085171712) (w 0xf641bc8a070c52 0x12bc387870112aa 0x13fc58c87a70f3e 0x2c6f88923120a)) (q (w 0xbf431088cb11e6 0x37d61a488731146 0x37ce0658df3103d 0x20fc6f788a31bea) (w 0xe541904def9172 0xffc2e68a209beb 0x20fc4a285c69bef 0x378a2e3c00b1bde))) (q (q (w 0x3ec09080dd095e 0x2aec0164de3907e 0x267c49c8a8d0c6e 0x1c1438387090446) (w 0x232c35888591b82 0xb609f84ff0faa 0x245a55dc7d50d61 0x28246fcc5af144a)) (q (w 0x3704383895514a6 0x336446e8abb10b2 0x378c0c081ad005a 0x20fc48280fb027e) (w 0x256c1f3402d90e6 0xb440f8abb832a 0x185427f89ac805b 0x163421a4de389ca))))) (q (q (q (q (w 0x15c45d14dfb87fe 0x37ec48b8dfd8a4e 0x1d7c3aa851d08fe 0x18ba6ffc7930f2e) (w 0x23746ff8a091bf2 0x6542728de319b2 0x34041c8881f10b2 0x171c491802d0646)) (q (w 0x105441f890509fe 0xb66f7854d0016 0xf7c5a68bcf1839 0x349c3cc8707130e) (w 0x54c49184e507ce 0x21cc40f89dd032a 0x23cc46587d3107e 0x2d406880cb019e))) (q (q (w 0x2bc4428402d805a 0x48406e84ae82a7 0xf646f881811246 0x241458c87a70e1e) (w 0x207a257c8a30016 0x171e3f989c1032a 0x21641d384c9103d 0xc942e389231b42)) (q (w 0x1e7c4aa84af0646 0x37cc45189051632 0x37bc016883f1146 0x268449489b8805b) (w 0x30762728d26895f 0xf62016c02d1171 0x31aa6d0cb4d1b6e 0x3684635cdb50602)))) (q (q (q (w 0x378e2738b789b6b 0x113a016c02d121d 0x28946f7c3fd0b82 0x23244778db49be3) (w 0x37ce4c3870f0fa2 0x21aa6fcc79907cd 0x37e2430c8611632 0xc5a6f9c91f1be6)) (q (w 0x79c5788df993ae 0xe5c5678cf29bff 0x34cc4c6806e9c03 0xa741cb89dd00ea) (w 0x241427f8b2b10b2 0x1be0658ddd1246 0xde40ee81ed1b0d 0x261c380830f12ba))) (q (q (w 0xbf44828b190f4e 0x4fc03788a30c42 0x21cc3e988cb01f6 0x359425988dc80df) (w 0xc3c3948a491342 0x28dc526861d0c3e 0x13fc43988cb11e6 0x1f4c4658d6598d6)) (q (w 0x1c1c49c8705133e 0x6541ec870d0eaa 0x36d26c3c90510e6 0x1e646dac70f130e) (w 0x248a701c3e71bbb 0x1bc40f8e031b0e 0x1f4c46588f310e6 0xb6016891d107e)))))) (q (q (q (q (q (w 0x34419185c70cb9 0x20fc0168349120a 0x37bc4e5402d9172 0x171e10c874a80df) (w 0x10ea016c02d121d 0x2934187465d8926 0x1c14383899f1272 0x2d0458c4d8787b2)) (q (w 0xb26f7c62105fa 0x35e40484e058c9e 0xa941548279003a 0x1cb458d807501ea) (w 0x2144065829d072e 0x185470189f1102e 0x1f1c461890111aa 0x2c6e65e890711c6))) (q (q (w 0x36e442a84d90e71 0x10342f085e30086 0x231c46c84b317ce 0x246448a88eb0f9e) (w 0x6b405540438196 0x12cc2068c0c8e73 0x216c42b884d1a66 0x13c358485589fe)) (q (w 0x361c6748854809f 0x2f5a606c4ff1656 0x2f5e54c84b3081a 0x30360f783571819) (w 0xa74358804f12dd 0x15b40658043181a 0x10e1ab8cbd135e 0x1f3c4638e031035)))) (q (q (q (w 0x27c24b7c91911d6 0x208440888050c2a 0x35e60ca8d86981b 0x2c9a606c1ef181a) (w 0x1d343d08bcf012a 0x264438786cd0eba 0x129c39f87370446 0x178c6dc84db09c2)) (q (w 0x37442598be70bc2 0x1eb4409880f1022 0x35e427f8821103a 0x25bc0f78c0d050a) (w 0x15b458d84ff0086 0x24ea021c357135e 0x1b940ce899f12ea 0x7bc2db894708da))) (q (q (w 0x1f1c46189011a8a 0xbf431089071206 0x294c2d38c36812b 0x246447587cf118e) (w 0x1c044aa837712c6 0x1e9c3cf870f130e 0x188417e80951632 0x1ce2021c0430d0e)) (q (w 0x2764358804f00ea 0x218204ac7b7053a 0x31fc4038095161a 0x12cc2068bb1108a) (w 0x2194293861509fe 0x21c443a886b10de 0xd5c4d7856d0086 0x1dfc66e877a8087))))) (q (q (q (q (w 0x1ca425387370eba 0x178c6dc84db09c2 0x12cc5f3840d0bc2 0x20c430a84ff0a4e) (w 0x210441b883d1076 0x20cc41787af104e 0x18042ff85f90086 0x38142bf858b02ae)) (q (w 0xd5c00589af0ada 0x188c64e4043805a 0x17fe021802d012b 0xa740d6804f024d) (w 0x212a027c3570d62 0x1eb645d87399762 0xf9a027c0cb009d 0x1f04027880d1836))) (q (q (w 0x1f3e45d88b109fe 0xbf430a8b411a65 0x22c43d687cf1122 0x162c45b88b50a4e) (w 0x18544d7856d0afe 0x20b443185ff1176 0xb41ab800b0086 0x49c21880628087)) (q (w 0xcec1e781bf010e 0xa400481d102fa 0x18c44a283250946 0xd5c65e8b1501a2) (w 0x2c02180638fe6 0x309442841bf805a 0x241c41b89031202 0x89406e8bbe879f)))) (q (q (q (w 0x2a6425984ad0863 0x247c48c88df081a 0x103425984a68bff 0x1eb648a88d90c63) (w 0x215c42a84311531 0x17fc3d68a09109a 0x1e8c4aa86b50d16 0x13fc58c879f0f4a)) (q (w 0xe9c3438621079e 0xc8c58a856d1a02 0xf3a218c35701a2 0x2f5a1e7c9070c2a) (w 0x15a22ffc0dd044a 0x208442d840d0966 0x13fc420891f11be 0x88c3a689728ad3))) (q (q (w 0x206c3d684b3032a 0x309440247ad91b2 0x21323e7c803103a 0x12cc41888db184a) (w 0x18543d687cf18fe 0xf3c27f84310ad2 0x3092218cb150ada 0x327445b88b50c2a)) (q (w 0x2544218884b105a 0x162c2cb80d1064a 0x32f42b681bf1b36 0xd5c0058043162a) (w 0x18144a54043805a 0xbf46d141bf8c0e 0x1f34027889d0863 0x149c43681ef0c2a))))))) (q (q (q (q (q (q (w 0x1eb661086e48ad3 0x308c5c285b70e52 0x1e6414b8cdd1876 0x15a440c8db50ec6) (w 0x7bc642852710a6 0x2c309858b1216 0x2314473802d06ae 0x21b445986150f96)) (q (w 0x20e42b98e051222 0x10c48688d70086 0xb41ab800b157e 0x1f3e1688d3e8ad3) (w 0x24fc37e87091ba5 0x15a23f9c9470dca 0xb41ab800b186a 0x2ec44a988528ad3))) (q (q (w 0x24342c5890b0a4e 0x15a458a8d9b0ada 0x1f3470289110c2a 0xb41ab80431072) (w 0x10e2c7802d8016 0x298c5098cbd1301 0x245c016804306a6 0x4ac06e816e8087)) (q (w 0x247446e881f19b2 0x91c47988cb0fa6 0x5be05489f88257 0x13fc0fa8bef19c9) (w 0x149c66c856f081a 0x247446e890510b2 0x2c6c083f11b9e 0x24122b4c04310e6)))) (q (q (q (w 0xb443985690256 0x15a606789dc8257 0x1741a989f70246 0x19762cd865c901f) (w 0x242409cdef1145 0x204c65e8ccf0cba 0x2414293880f01ea 0x4ac02e8415123a)) (q (w 0x2c01683530086 0x11fc2cd843a8087 0x10e02188728257 0x10e221dc1ff04c5) (w 0x197602e83ff0b2a 0x166c1718a571409 0xb14048480f80ba 0x3d41a98d8300ae))) (q (q (w 0xd4c19d823b15c6 0x10c1a98cbd0476 0x27e2021c8b9005a 0x32c1a981211b12) (w 0x201c5c48874858b 0x203e40788dc9027 0x1e9435a84ad081a 0x24466788a31632)) (q (w 0x13fc3ea8353035a 0x206e16280f501ba 0x12b441dc9931a65 0x49c02e88dd081a) (w 0x32c27f83531036 0x206e49182c501ba 0x3d440d84b3101d 0x203e3ea8353058a))))) (q (q (q (q (w 0x237428e805d0255 0x2e243cb84b30eaa 0x207c0ca83e709ca 0x105448284ff101e) (w 0x49a095c923123a 0x9a4216826b0576 0x128c2b18d730b12 0xf9c26c881f0196)) (q (w 0x28dc3cf8955158e 0x8ec571890501ea 0x1f5449186150256 0x10c01683530016) (w 0xd4c622890f1172 0xd4c6224043805a 0xc9401b892c8257 0x234a01bc0d10246))) (q (q (w 0xdc029803501a2 0x2c016804306a6 0xde30d8430805b 0x2172021c02d1249) (w 0x229c303804f13e2 0x7bc3ee8947061e 0xd5c4d7858b1236 0x2ab4617404f90ee)) (q (w 0x1a342db85b1095a 0x1b943768a3d0446 0x15b446787db009e 0x244155812301ba) (w 0x49c0d687dd02e6 0x246c0f784b30196 0x21dc1ab89af0b16 0x244c206864f124e)))) (q (q (q (w 0x2382155c00b005a 0xb41ab82ab02ae 0xb3c2db8de68557 0x28f44a78557170a) (w 0x1d9433a879304ba 0x24fc29381ef0446 0x13c48d86e50dd6 0x103432789270b16)) (q (w 0x23ec46788e10966 0x26bc2b68913117a 0xd5c48482ab007a 0x21dc02189210016) (w 0x2c55f802d1086 0x1e32027c04306ae 0x1b9212ecc2316de 0x48c06e825d16de))) (q (q (w 0x1c1c1ec412383de 0x30bc25642ab9a4e 0x28f411185b70b62 0xb3c06e825d0dca) (w 0x64543812105ae 0xaac05a8123007a 0x246c49381ef09ca 0x12cc206858b0c9e)) (q (w 0x233c3ed88e11212 0x26bc2b6800b11f6 0x244c0ca892106ae 0x55c01688bd1046) (w 0x10c1ab8843009e 0x26bc2bf802d10ee 0x208a00cc04306ae 0x1d7c2728793194a)))))) (q (q (q (q (q (w 0x149c2dc85391126 0x30d44a8892110ba 0x18c2b6891b124e 0x76449289af0f8a) (w 0xd2406883250646 0x244c3ee800b0032 0x71c347400b805a 0x311402140198026)) (q (w 0x2d6a005c00b06a6 0x1c82016c68505ae 0x33f2021c219040a 0x1c14027c6f1133e) (w 0x48e115872680c7 0x177c10cc2250ac9 0xcb40758ac084bb 0x30e43d342bb8656))) (q (q (w 0x1a640168660885b 0x5b42f180f10d2a 0x213c4988305060e 0x1bc41178a75009e) (w 0x744120402d8eca 0x2372078c5670ac2 0x158e48e82418ae6 0x1c9a1e8c17507a1)) (q (w 0x2bc22c4c63d0c3a 0x1c64208469595f6 0xbc37c8a6e8d33 0x9601284088e33) (w 0x18cc0b084691b95 0x131c08d836f0756 0x214208dc4f30196 0x21ac17d869511ea)))) (q (q (q (w 0x13fc59588f886df 0x35d21b7c36f10e6 0x376c1cd88a31b4a 0x131c44584f306de) (w 0xeac548436f8016 0x10241b7883e8813 0x46e263800b0236 0x248c1b7c42d1a65)) (q (w 0x222c4398ddb098e 0x131c4454409898e 0x148c1098d7e885b 0x341a234c0cb098e) (w 0x203e4f483d705ae 0x245c40784691145 0x2bc4495885918c2 0x1c3c37d89550d6a))) (q (q (w 0x24743d3879f0f4a 0x23744918bd91a66 0x13fc47988cb0fa6 0x12c4204842d1bb6) (w 0x46c41f84c7098a 0x131c45c84c70016 0xcc208dc4c7121e 0xf72204c02f0062)) (q (w 0x28da216c2d70322 0x36ac26e89a10b12 0x1cfc3ac87a70456 0x2f640ca8c3919c2) (w 0x2374482887309fe 0x375424f8c6488d3 0x2bc424b88fc893f 0x7c412b44978c46))))) (q (q (q (q (w 0x268415d841d17fa 0x293431e8ccb0a3e 0x1d544958cc3146e 0x1bc4111899f151a) (w 0x125c38287090e1a 0x270424f89170aea 0x13fc47988cb0fa6 0x2f6448e84b1032a)) (q (w 0x12c4234890509fe 0x46c6f0888b11ba 0x95e00584c7098a 0x95c4828daf11b9) (w 0x46c26284c71bc2 0x2a6208dc4c7107e 0x46c45c4257845e 0x46e263890f098e))) (q (q (w 0x277215dc213064d 0x125e50b84698426 0x287224fcd3b07b1 0xd8c65045898402) (w 0x1c643e3480f8192 0x3241b181208e33 0x21564d38af09037 0x18ea449cc39182d)) (q (w 0x2276310844d132e 0x247c469c3631869 0x33459f48d990ea 0x4ee0bc813a91b7) (w 0x18aa0bcc6f90ee9 0x245645d884b1ac2 0x1a5440f8dcf10b1 0x24ae005888b05f6)))) (q (q (q (w 0x232c4828d651239 0x1c1c018822f1272 0xf6467087590f4e 0xc3449581951872) (w 0x222a495c00b1116 0x24ac41f494b8016 0x248c1b789049257 0x2c495883f1116)) (q (w 0x34424b8bb286df 0x24ae1d58a18892f 0x125e578849710b1 0x1c9c3bc84850cdd) (w 0x3b411584858bca 0x168430f832d0656 0x28dc31e8a4d0a3a 0x8fc4cf84d909de))) (q (q (w 0x1c1438686f10eaa 0x1f4c46588f3092e 0x207c0ca89c109fe 0x228c24b80631256) (w 0x13fc495881f1b4e 0x252c1b7890510e6 0xadc2aa848480c7 0x18e031883e890b)) (q (w 0x11a64f38d3508d1 0x207a24bcaf110b2 0x1e9c387849716ba 0x248c48288731a66) (w 0x18e1b78063107e 0x2c421b7c5911395 0x18a24bc705133e 0x4ec1c345558c9e)))))))))) (q (q (q (q (w 0x1c140a9413b8702 0x29d444e86f109fe 0x1ea0a9c303045e 0x228442d407b88c6) (w 0x24ae57883d707b2 0x22244a9c5a11a81 0x136c68384a30b7e 0x18a416b84d909c2)) (q (w 0xf5c5e78b4d0c56 0x1e7c595870f12aa 0x185469984ff0f4e 0x21f4440888d110a) (w 0x28c3b549738f72 0x113c13f8381070e 0x32c0048d2500ea 0x24ac3ec829d072e))) (q (q (w 0xf5c45083d88ed7 0x4d422382749143 0x2b435586d31257 0x20c3ba837706f2) (w 0x1bec38083170d0a 0x89c124819d130e 0xf641eb8bcf0f4e 0x2294310889d169a)) (q (w 0x241c3b584ff0d0e 0x2bc445087d711ee 0x2d123b5c2fb027e 0x36ea4bac8cd0c2a) (w 0xbec187894303da 0x1aec11389751303 0x1bc449c84090eea 0xbec3b587050e0e)))) (q (w 0x46c00580fb12e6 0x32c09f855500c6 0x349413f844e8ed7 0xa741cb80090702) (w 0x12e7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(5,1144037463540818073),(7,26598766346968594762637317),(12,163419873577596614360759943174),(13,8560118005452541960325),(15,56524071293054690715107462),(18,1026932878649893005),(22,37728311696774038557440643815903342010556739682310),(27,563003833450930212),(28,130857454854279),(33,1031423831745798184),(38,9740205152083120300036),(39,15237582618667923202089),(47,756688309946753156),(48,574464631308560197744541761668),(49,5152346125293940041131348605018177),(50,869295345141883030),(52,90673421170501635002310673),(54,25942680003081725013854013281011702741382419578886),(55,15571132617),(60,108312365498509),(61,887303694256808068),(65,14942214005766452543494),(68,106115154485405),(69,103366643687583),(70,9187325324954447356037),(71,4612172439626294001684),(72,95668115996806),(74,16980582464),(75,140203236565190),(77,106397278479195388294733841),(78,1062181872851422762905601449992),(81,65289041712648488947449990),(89,15827531609519291531283),(98,163423802475829895813851561988),(119,864760953953837120),(120,8560329690579020873893),(121,688333048816540419273290604562),(123,10403119255),(124,8302034751047790231709),(130,402940849146660120630203632305690672046088),(135,864790645600198720),(137,13023824702788266934294),(138,38388006895683750492110877),(139,257519941175138855090450382856),(140,257519941175138855090450382916),(141,76775054664260658004172927),(145,2251609940124593074092594436579367),(149,136901479964825),(157,103366643761308),(163,2629929),(169,425889760709409743127706001449),(171,16711753912),(177,96725650673923516201844767),(180,255044968012298241844965810205),(183,941353489472430230),(185,7969822189595405746312),(187,84628386370172851560062996),(188,38386973837479375605768214),(190,101167352037535),(207,1947304454500553425822304321011718),(210,16020111928430140967780360),(211,869290396399902854),(213,15053020595190753755202),(218,1013405584475791494),(221,1387164214124494893),(222,1008911880453062808),(223,4538385488073688784932),(225,4686035995256739479588),(231,130869835760325128897200163),(252,11419197076555677939049360733958707010131013451780),(268,1071984270166769703),(269,38551993393280761172110226224818987170),(270,1026919682631073957),(273,3383639),(280,10846928735012546469922),(281,10847144907794660253730),(282,49187399129987718660760320031118868488),(287,139104865714364),(288,1117002665797935145),(289,1035923583082487970),(290,1035927981531660455),(293,849258000516264605075458523177),(299,108202661339699891323461673),(302,1044962120431427623),(304,127558718398637),(308,1638599),(321,465521676315952699018382164108),(329,34564086254850299881791036889486205061),(331,13134568225872584187940),(332,139648849395717),(334,102815948365981),(341,4612100385330790924308),(348,8707800064226497896588),(349,846776247359012997),(350,126455314186407),(351,628931575259332240216985731235),(352,15906676909),(354,7969817691493604991126),(366,58337570675921678262050950),(367,97318390186118),(368,69822587350213336656715910),(369,97318121750662),(370,106114751643782),(374,62870636635070970534658181),(377,2048768509300306193827614299308036),(389,8052894075869057111319084940705796),(393,11363649242107258019859),(410,292763116058738708),(416,7010591510957521100953),(418,869298094457921700),(439,136905037226185),(475,7121289991997915218074),(485,1148518521636069520),(486,869292046204256390),(487,623991301446949508841667887190),(488,9371810785588483047585),(490,7121289988698977632404),(499,1711437685778554909),(508,1459208065542299652),(510,15369609417),(516,20804198407),(519,38387305919409498479984711),(520,179227241021511),(521,1040457421293019305),(522,1884359),(524,871613154393576503571420618821),(534,1441187617638162449),(536,549493034568818724),(541,69217792367483099658084488),(548,14942340130748496445506),(549,4686036004053637767209),(550,170428262178854),(551,1917132),(563,507612242114560930430376452229),(564,136351589965981),(566,292766414929166368),(571,982944340424155119391864954886),(572,1860056471669530677),(573,15034212510),(574,1139511872942481561),(578,151102985151457413157963559779218539921414),(580,1513262256791060496),(581,1062973220876525708),(587,11843818601702145081398),(590,129757741351061),(591,292764215905878036),(599,263407354616386067684144206338408100441627688632975366),(612,1711436584387567645),(615,139102986403884),(622,106390158035981287140098077),(631,139104865829085),(641,1720444883153936415),(644,12913153249393756520478),(645,17047486687),(646,1148548761762881719),(649,115466435870718985784533025),(650,1441205213448577089),(657,842272647731773588),(681,14093884496543895805991),(682,5152358504694332894934097596260417),(684,13208337187768711389231),(686,14130701413602044723238),(687,108202919603130169624502319),(689,1117019164847710249),(692,136350314733717),(702,71334740848001240066564236),(708,71333560175307484032245923),(725,3246919708542524112904),(735,269902968788186869195566759980),(739,8449617691592382234720),(748,106390158035981836896362528),(749,125907840114851),(750,7121289988699246108820),(754,1648378493627318318),(755,1648386740300103726),(760,1148547113099509926),(763,70126220825224439517225124),(767,413517613871491660146807595081),(773,237502699683890),(775,7121271974300132548761),(792,12618036870511575359561),(795,1720444885033402462),(814,8449581673792694198425),(815,2028404381750012634529708617285636),(816,14499438098204019703812),(817,14647012050793696116740),(818,12961311711839042777250506621497425924),(819,1071983718196240553),(820,14794766178158820032578),(821,14610172612439680614406),(822,15089733908562725355524),(823,15089787958356128956422),(824,20871389216),(825,1540314091594899526),(826,3481897),(827,3514653),(828,3547417),(829,3210026233041166532633),(831,14351918195407746891782),(832,14462598659850004201478),(833,38388006945228295068098601),(834,14794640053176776130566),(835,16711630906),(836,39216140836325772330354567397378334854),(837,3481959),(838,3514697),(839,163418362088262686699541282820),(840,3252501),(841,455615133428830169468759105685),(842,292763116193030185),(843,3252503),(844,252561531298705554139634515972),(847,3449113),(849,3514649),(850,5152197557981082816339049771278437),(851,3219739),(854,3501383072076922303766703468594704344324210706),(855,3416349),(856,6899906537417474179206),(857,3547421),(858,3514711),(859,138554371776636),(860,3416379),(861,170427993727014),(862,1338772745269375909803418336673796),(863,3252519),(865,3350823),(868,29058670624),(869,136903694680233),(870,3547433),(871,3219755),(874,26598766324441800062976008),(876,3481901),(877,3547437),(878,193133457167108237248782532614),(881,1022614642155629471972538957912),(883,70125113957525223174881433),(884,4686035995256873721876),(887,238047958835220),(888,3383607),(890,3449143),(891,33249297426078882108686377),(892,11474446824332237398038),(893,3547447),(894,3383611),(895,3449161),(896,3547451),(897,89464348029142592689324040),(901,2941249),(903,3547457),(904,14499618272979467206722),(905,22972247214591635689095172),(906,3252549),(907,3252551),(908,4685909892268284067847),(911,3252569),(912,92369849450536),(913,139648849444990),(915,33551602663466231138893870),(916,14610298737421724516418),(917,262472305979671133941301526556),(918,10872717398),(919,14351864145614343290884),(922,37783433354953237272592409),(924,3894648533058068229153477546737705),(926,89070643478552),(928,138549337817212),(930,540417582215828345356596821566431277760518),(933,123156175028320),(937,2892105),(938,3514721),(939,7527136376017900625984),(942,3416421),(943,3449189),(944,3121509),(946,3383655),(948,38387195256958904573550633),(949,345764107070194095733534212489836287664169),(952,1396172513293557801),(954,170427993726998),(957,14647012061241271173124),(958,563017030208028722),(959,229256362475570),(960,4605276767211846636697727248446603419751333892),(961,71333744660765917970653324),(962,463901001746030628),(963,2576175533691013244447009859346457),(964,58337681405925716353351833),(965,58337570702943275355152518),(967,37782916796574630708518941),(968,842273747243442339),(973,3137845),(974,1950125712820551706),(981,1148547663124029610),(982,983017785213604111409704124420),(984,71333523232275341860118673),(985,94568872706092),(990,1481732661755559958),(994,1121522213444591750),(996,1148547113166889158),(999,4686036000205347069993),(1017,172879394713975057553417917618655452135430),(1029,309521886043776935682948923472),(1031,1121499123700441241),(1033,5111612925687156558599777856004148),(1034,71333560125763489614766213),(1037,75263602079690012673384598),(1050,119997251088368065554128902),(1053,1544804499565846615),(1060,41875347376091280486870056019251888168),(1063,1396172513025007638),(1066,4686022494354267283497),(1072,14094150240809358467124),(1076,58337681405931214381228185),(1084,102816485245085),(1089,106115490029721),(1097,38388006882157006476976169),(1098,4686035996358600220742),(1099,1121523864054440089),(1100,11806353092075116109849),(1101,3800421132487614603289),(1102,572008833682432038),(1103,14020912673430744506413),(1104,792320013149539043740798591017),(1105,1523770),(1106,14094447481683300024417),(1111,8707709974639616819249),(1120,170435509968951),(1129,1121523315305259161),(1132,76171514087131985837080628),(1133,6936804533563640979589),(1138,869299193969451174),(1140,15237406969484752117785),(1142,1031427131153162388),(1144,1121523865061089449),(1146,139102986404013),(1148,1139547059932069932),(1150,1117013666484420652),(1162,5111642641083618196209661878091817),(1172,106389051204313617468227613),(1173,49519462596400129421570241552852410386),(1174,99517145063558),(1175,170430946533414),(1176,108210298332288151586267177),(1177,1121515067961417897),(1178,8523224525002375504008),(1179,584365431650461100515561529484),(1180,3416373),(1181,210015244755038),(1182,208915598770235),(1183,3449141),(1184,2150158270771006118228631549427716),(1185,169328482099220),(1186,1139513522411446420),(1187,169328750534692),(1188,3481957),(1189,9372063005310228570166),(1190,2629943),(1191,12618009845614873600070),(1192,99517413499014),(1193,15369543787),(1194,3416445),(1195,572025879401078832),(1196,11843224044081382588428),(1197,25569009696),(1198,169328750534676),(1199,3121461),(1200,175928370536473),(1201,1387164214124494889),(1202,8560118005452541993105),(1203,127558718169252),(1204,127558718234797),(1205,136904567005348),(1206,905318643394617489),(1207,5111731767930927968618614777880617),(1208,1387137825644060713),(1209,7969849226587675009158),(1210,1860125193092489266),(1211,103366241058973),(1212,10330793722806957973526),(1213,227057339220018),(1214,1013405584475758726),(1215,101167217803417),(1216,51176616612942526218332428241134084102),(1217,208923115102330),(1218,1387141124380196884),(1219,3547445),(1220,21476155457),(1221,125906229436550),(1222,3137857),(1223,1441205211434975257),(1224,3449175),(1225,3137879),(1226,1044962120432017577),(1227,3137847),(1228,4685909891719199137814),(1229,210565000568940),(1230,905324691513983121),(1231,3383679),(1232,12986944728738331992096),(1233,129757741351045),(1234,1121526064956645539),(1235,176480140083310),(1236,1031427681110368429),(1237,228702781046816),(1238,37783433305411993916342304),(1239,136904768422041),(1240,136904768397465),(1241,4612172457769041264672),(1242,127558718529700),(1243,136904701305001),(1244,2150158270771006118235229424582662),(1245,31434100668023791245508616),(1246,1031427680908771462),(1247,38388006895679901195051037),(1248,42041865872275713523969234800908509216),(1249,136354273919004),(1250,101716973527080),(1251,833265447134036008),(1252,105563988983872),(1253,129757943210185),(1254,101716168220736),(1255,8560302678878136615048),(1256,127558718398628),(1257,125907571646628),(1258,125907571679401),(1259,2629941),(1261,97318120980524),(1262,16644325508),(1263,3416365),(1264,314467903397406381426143141917),(1265,85838345315523856779345932),(1266,15369576612),(1267,99517413490845),(1268,1396148323769245737),(1269,846777897163497635),(1270,4706083584322330994628697533776004),(1271,1387138925357015081),(1272,37783433323414844936134697),(1273,1387137825308483604),(1274,56826413396899792099238028),(1275,828762948092846230),(1277,105015240040582),(1278,7010591510957722460310),(1279,869299743993495686),(1280,136904768561336),(1281,1607853794636169308),(1283,208915598639163),(1284,1711437685778587693),(1285,828761848581095558),(1286,2398315446753187594260),(1287,70126220757662197494259848),(1288,8560118012050081652872),(1290,846776247359135892),(1291,1139510223138218132),(1293,1582191373794443236556237485244420),(1295,7010586999660439797894),(1296,129757741654212),(1297,8560118009301034098824),(1298,15839568073),(1299,3137917),(1300,136902688047273),(1301,828761848581169286),(1302,1031445275444060308),(1303,1116993874805727385),(1304,1148521271623278762),(1305,1148520721666203798),(1306,62870636635070971071570060),(1307,1720444884831969367),(1308,855784545856987286),(1309,74960189997141789355679880),(1311,1031425481885687956),(1312,1414197357163503642),(1313,89464237222574612355031048),(1314,2398315445104255696916),(1315,208915598639155),(1316,1117018063993380901),(1317,4538367472023697268772),(1318,210015244501043),(1319,1414200105942532138),(1320,11843206029682604670984),(1321,208915733127276),(1322,1744450650320982405170890815881220),(1324,129208187396292),(1325,3121463),(1326,129208187412646),(1327,8523265057397478129798),(1328,129208187412678),(1329,127558718136453),(1330,127008962584740),(1331,797232802361991302),(1332,89464311009554755215458312),(1333,208915598770275),(1334,227052842434582),(1335,170427993702407),(1336,563009331411771440),(1337,1143983578275848215),(1338,1396172513025081385),(1339,1387141124380270633),(1340,2629913),(1341,71334187369106840803901597),(1342,11842953824254979899400),(1343,84628386370159656615223316),(1344,1414224299426275378),(1345,175926222757913),(1346,163281839194144),(1347,31434469602905265302405128),(1348,31435871605002160516177928),(1349,129757876101284),(1350,3449129),(1351,1040435979876753577),(1352,103366442524829),(1353,103366442524825),(1354,26598323548540835505274888),(1355,869292046472691846),(1356,13208332683068834390054),(1357,1396163716932059161),(1358,828762948092846232),(1359,828761848849662109),(1360,101167351906343),(1361,11437445226701466705942),(1362,169328482099236),(1363,37783433354957087979618340),(1364,37782916828106975730884644),(1365,2398315447853504561184),(1366,812120101421584147896101838865),(1367,1013420430231576724),(1368,869299743725060230),(1369,11438125309278466531353),(1370,210022760964218),(1371,17047724158),(1372,1396146124611698710),(1373,572025878662881309),(1374,26598323611591230288461832),(1375,136903694819512),(1377,1396172513025105961),(1378,7416460407477615337608),(1379,208915733127260),(1380,6288121436927327965241196398657558),(1381,2576128491667288936085706539925510),(1382,8412471985915394564120),(1383,1058450378654703789),(1384,1058450378587480221),(1385,104465954168967),(1386,14647313809561989824518),(1387,1058441031329284259),(1388,855787295844180131),(1389,1715938532197285914),(1390,8671001142324062691491),(1391,89464348038150891455676424),(1392,3137851),(1394,119997251088368065889599494),(1395,170428262178838),(1396,89464347821972611783745544),(1397,1616840650576674838),(1398,6287740115727451741438544630120452),(1399,106179065807071620372715647736749119029252),(1400,175926222889001),(1401,2150098839976533167854894152990724),(1402,2251510887994791519974630409420804),(1403,846777897163530403),(1404,274854729019061305799199555590),(1406,1116992224263118997),(1407,70126220825193099341258805),(1408,1860056471602651195),(1409,2576128492272046993798200480104454),(1410,13208332683067894841382),(1411,108202698242202934377373737),(1412,13208332683067693391913),(1413,2576128492272047016320048250077190),(1415,38387896273766103391068230),(1416,14094321378694710378550),(1417,1121499673590669476),(1418,1121523865061089461),(1419,1121526065091354788),(1420,1720444883154165819),(1422,1008892082800304153),(1423,101167352037528),(1424,107598382910851810972770345),(1425,128656552132660),(1426,2190757759251544668352068463411268),(1427,13134568225872584024105),(1428,11806208963692498034720),(1429,4685896368824883978281),(1430,1022608598670229541841816715351),(1431,20737171488),(1432,982950687764291910316884803588),(1433,20737171504),(1434,292766414929133588),(1435,128656552230976),(1436,136902688039081),(1437,1117002661502328841),(1438,9297974259800997920892),(1441,127558851878951),(1442,227057338966066),(1443,210015244730447),(1444,1720444884831445023),(1445,1720444880603570199),(1446,175926222905385),(1447,175926222774297),(1448,18445188634456053914120774720644522020),(1449,1585320401054588960),(1450,869298094457921684),(1451,1261056276323049479),(1452,815240603533221912),(1454,175928370536477),(1455,13134568226422339739683),(1456,104465954168855),(1457,1139531664890232896),(1458,119988322805682997972582406),(1459,129758144053359),(1460,10920940892388331905032),(1461,89464348029139843910148101),(1462,980472087565787576298069237766),(1463,1860035030454681622),(1464,564532698138107373520033136656),(1465,427414925790639929659021419506189495140375),(1466,8264992624863697272860),(1467,1441187617638129681),(1468,554629177676250378731163729936),(1469,628911625031406149845175746576),(1470,18445249447015289697669830032568221702),(1471,1071984270166646947),(1472,1071983718397567139),(1473,2150128550537476016981492537360390),(1474,208915598762085),(1475,33551602663466231138893873),(1477,1878068121601269795),(1478,1346637318593495086),(1479,12986944727638819987479),(1480,210021687222397),(1481,309521886043776919736875819033),(1482,75262716644993219815514176),(1483,3121481),(1484,4685909891718796730393),(1485,1121496924677243028),(1486,980563363679120083354257047618),(1487,136351589933221),(1488,8560329690579020873890),(1489,107599010100150317097525289),(1490,169882935853115),(1491,49186486619650446055040655561557450760),(1492,402940850465016744866971733904069310488584),(1493,209460522270756),(1494,14093884496544365551703),(1495,6937272407523717736166418748211221),(1497,842272647731773593),(1498,824258248618221716),(1499,14499438109751106387972),(1500,1764762774112797123438590556241924),(1501,1058448727910678691),(1502,176479871082532),(1504,210015244632115),(1505,84628054184646193965113349),(1506,842274297536159913),(1507,11363649242107861958661),(1508,8707854107422362206348),(1509,1121499123700572329),(1510,176480005865580),(1511,175928370536479),(1512,209465153175602),(1513,255037713387289228518418022425),(1514,125905692565638),(1515,255046177048825342514161827862),(1517,574473396611115769808576348312),(1518,84628386433217747979804692),(1519,824258248953847960),(1520,1044961021121700003),(1521,169882734575666),(1522,463926290647785513),(1523,38387453524891685003911241),(1524,1387164214258737193),(1525,3578961113415845879828),(1526,176475307679766),(1527,1860038329056813126),(1528,783714856385847430),(1529,84628386370166254490329113),(1530,129757943210201),(1531,1720444885033213983),(1532,12618009847264073670681),(1533,846777897163399321),(1535,1441205211434917905),(1536,982954919263072627079889969158),(1537,108504929629537204097810440),(1538,106390084249006641569308697),(1539,869295345544568996),(1540,572025879401078816),(1541,136904567193764),(1543,2576175535806301333335538858893353),(1544,1031425481885720729),(1545,210562986811417),(1546,4686035998008270135321),(1548,4685909891719199416352),(1550,15385147560757058314260),(1551,37782916828106974120288297),(1553,63144577091456966753701091441725644806),(1554,37783433336942139713888297),(1555,419240837358325359305714266051415610802180),(1556,119988322805688494725439494),(1557,119997251088368065554096134),(1558,26598766346961997491544072),(1559,2150175607069896720337866078683142),(1560,29319919527920164951162950),(1561,37782510945688660766023750),(1562,136904701575352),(1563,4237577170254507194884530585462283204624195590),(1564,1950094376470749225),(1565,208915598630941),(1566,208915598680155),(1567,118760410349661),(1568,118757188673605),(1569,74961960934116309865906220),(1570,136901547073689),(1571,16711491737),(1572,828761848849703069),(1573,4686022494353596137494),(1574,1711436585126076507),(1575,990910678431932569),(1576,2576168106353045921089010054381576),(1577,208915598762029),(1578,419240837358325359306120125948983995662342),(1579,209465488916590),(1580,1396183510288883737),(1581,12618036868861905264713),(1582,869290396399935622),(1583,7564011842069960360093),(1584,127008962420909),(1585,107598382910851808959569961),(1587,982954919004746136508650536964),(1588,107605761608481292780216356),(1589,119997251088368065889673222),(1590,571993586896374400416123781254),(1591,140203303690406),(1592,314474552895314696800511041572),(1593,1031427681110368419),(1594,84628386370159656816549908),(1595,1121523315305275561),(1596,108312969625734),(1597,127006882062505),(1598,1121523314097316009),(1599,37783433305411993647718429),(1600,12618144956902229598230),(1601,1860056473481732183),(1603,4612149939770501816361),(1604,84628054328772927114387461),(1605,70125113957525223174865041),(1606,1724948484660699181),(1607,6789217065776431997076),(1608,16710893632),(1609,163419269004006342603915280390),(1610,136900070375488),(1611,123315045777658493968957506),(1612,136902083592256),(1613,16711139392),(1614,16711123008),(1615,21103746050453606911587153450528948268),(1617,1144013822497169534),(1619,6678482553740465471512),(1620,70126146975193350909526149),(1621,1720444884832018479),(1622,10846928735012747804711),(1623,68626101276831692108021158116906950720),(1624,8560118007651766509701),(1625,8560118009301034123397),(1626,304564685535939171768556896278),(1627,1044961022195302549),(1628,101167217803421),(1629,99516675170438),(1630,12349530247),(1631,11363649242107862163476),(1632,2231322579063310946032723608133657),(1633,12618144956902229598278),(1634,2150185509078721673959301611405318),(1635,101167217877149),(1636,980563363679120080605477978178),(1637,106389051217824415410790417),(1638,106389051208817216156344337),(1639,842274297670394025),(1640,74961960934116310134366374),(1641,1860122994069479483),(1642,136350314766485),(1643,136354811158693),(1644,136345952133193),(1645,139653681873022),(1646,107598235323386771469148165),(1647,169882935984220),(1648,292764215905927200),(1649,65803925462006429344747210160036397088),(1651,828761848581095557),(1652,7969822186296534376471),(1653,170982246203442),(1654,4501446954581060108313),(1655,69520245237368733807599784),(1656,5152276789468475225108085965226110),(1657,16644915404),(1658,58336906516562834594365585),(1659,129208119943341),(1660,20771398479259925793837829633383874588),(1661,589386341560348899265717274439046419259417),(1663,623997042368907202778656645244),(1665,572024230267854880),(1666,567611759686263561220191520715571594469382),(1667,517250301749810843667535316035428029693958),(1668,1711436584656314445),(1669,93546062451159088094922321490890741448934485527674884),(1670,56826413396900891879309452),(1671,129208187396260),(1672,12953501750),(1673,869296445123371062),(1674,13540261456164526620678),(1675,84628386437713650757320721),(1676,120960775782469),(1677,980486294067751773994257760301),(1678,1391682112235282477),(1679,38388006913675606127575060),(1680,127007016280233),(1681,125906229502109),(1682,118761014403205),(1683,1878069770264682516),(1684,136904499511396),(1685,17114792032),(1686,16644030560),(1687,3726535067105235435561),(1688,34714232178724922839074593154772590066843644985350),(1689,1720444885033295959),(1690,99517413482653),(1691,846773498580123788),(1692,4686035998007800373273),(1694,1121499673456353443),(1695,4686036000205347094573),(1696,15705350341),(1697,136904768544952),(1699,11437229051169768382483),(1700,9371977408877949911166),(1701,1053968221651796116),(1702,972890232608497812),(1703,1121502422705283236),(1704,1035937872303824921),(1705,75264192384516367532212388),(1706,90673421260580225223573545),(1707,4612172460517820334109),(1708,269901155030468521481902325803),(1709,238048227270692),(1710,846777347407683748),(1711,17614096554156082120668578286408024070),(1713,139654687867004),(1715,1040432681274597528),(1716,37782916828106973113630756),(1717,9150557942545605042333),(1718,110514140364934),(1719,128658431582372),(1720,269902968788200386591652855852),(1723,136904768413849),(1725,65288783381669163501232261),(1726,1044962120432017571),(1728,1139529466135158937),(1729,69822255308815611099938950),(1730,1116981778567078037),(1731,4685896368824883904544),(1733,16644940005),(1734,16644939820),(1735,129757741424773),(1736,1116996074030407849),(1737,99139628415845147576156228),(1738,9298028311789867204636),(1739,815246651384152198),(1740,8560226109437932511365),(1742,1144013822765604990),(1743,136354811256997),(1744,119695462409371970223448070),(1747,4685909891719199416349),(1748,6862760805904782204957),(1750,1116992224263086229),(1752,55617340003333672759754888),(1753,1860056471602659395),(1754,1072079650509884784176798081030),(1755,119686534126683053747314694),(1758,1720513604644356193),(1759,792338753787517688032287793193),(1760,1441187617906696224),(1761,14094069146878873444392),(1762,38388006895680451890389021),(1763,8264916016938707460137),(1764,8264956591673263276128),(1766,139102986281117),(1767,16979959965),(1770,139103590645948),(1771,455614226734465457947457683590),(1772,53171067135856878346886160816244195334),(1773,14563876950),(1774,943333886424205235587289161734),(1775,12617969311017995509779),(1776,119307481849884),(1777,37220919445650406879780707440288571408),(1778,6862760805904782204960),(1780,980472087565801094244515168262),(1781,114857250797107827549413420),(1782,1878070871991263261),(1784,1876169),(1785,5111736710925450567201575506616349),(1786,1139513522411446436),(1787,16980418761),(1788,176475173322772),(1789,1031443075883933894),(1790,13134644787066249257001),(1791,292763115857453076),(1792,9150503899350076596381),(1793,21104029974469940051260169932947824646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472020,get4 s2472020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22044468e031011 0x20824ecc7b910fa 0x2c5a450cb5d1142 0x7644c08df30ba2) (w 0xc3c4b78deb12ea 0x2fa41138ac312e2 0x255420487750d76 0x1c1438386f11272)) (q (w 0xbec03180fb1142 0x2c2aa876b13b2 0x304468388888ed7 0x2f3c5a6884705ae) (w 0x1c3c4aa8af107ae 0xd8c58887a70f3e 0x2204446885f0c2a 0x315a450c7b910fa))) (q (q (w 0x1854643862b0bca 0x8bc44e868692df 0x21d446c84ff101e 0x30fc3134975920e) (w 0x24dc14f85af0052 0x113c13f83870146 0x25cc0048d2500ea 0x28e14e83970196)) (q (w 0x34cc3cf89550f6e 0x1854407886b108a 0x21144698856870f 0x3ac495415382a6) (w 0x89c573837706f2 0x1a9c36786fb0e02 0x13fc34087a7113a 0x21ac3da886710c2)))) (q (q (q (w 0xd8c66342278606 0x2f3c16b8153044e 0xe1c3438b4d07ae 0x25d430a813f15e2) (w 0x15543b5800b1142 0x240a0a9c11b00c6 0x1a1c1818a75186a 0x34cc4358363101e)) (q (w 0x54c38286f1133e 0x46c00588a112ea 0x54e3b5855500c6 0x65430a849707b1) (w 0xc8a113c88d1012 0xd8c34383879b7e 0x21d44108da701a2 0x33a41ec4497920e))) (q (q (w 0x1e9c34386fb15ce 0x3441b18d33070e 0x125c5ae8807102e 0x236427f804e870f) (w 0x2aec40b4497920e 0x1c144cf84971a66 0x1dac0a98227070e 0x1554031811b0016)) (q (w 0x71c0758c9282a7 0xc3c3ba86bb1286 0x1ebc417882705f6 0x3740c0881a844f) (w 0x203c3438ae707b2 0x1c3c4c386fb044e 0x4fc41b8d330f4e 0x2104031811b01f6))))) (q (q (q (q (w 0x2c0a988290aaa 0x1c144cf8dc280c7 0x2104031880316ba 0x4ea031c1530aaa) (w 0x18c45c415384f6 0x2b0a1c3c64f044f 0x245224bcd33132e 0x128c2a184d90ba2)) (q (w 0x22dc24b88b08aab 0x125e45d800b10f6 0x2032353c0b50dd1 0x22ec06586a709ca) (w 0x20b41c384968d4f 0x149c39c449780c6 0x1f142b688b512a2 0x22ec3e083251362))) (q (q (w 0x18c2367c36301a2 0x218a318c7a50d6a 0x20b445b84970d9e 0xe1c45d8615044e) (w 0x74458b449780c6 0x101c00485c114ba 0x1f042bc85551a82 0x1b3e3728be88aab)) (q (w 0x22d4367899f0c75 0x185445884ff0aaa 0x218c35388bb05f6 0x2c43d8c3506c6) (w 0x20b41138387092e 0x2fea031c11b00c6 0x243a113c81916ea 0x1c9a1c3c64f00c6)))) (q (q (q (w 0x31ac49f8709169a 0x116c26987290e56 0x294c56386390b46 0x224c61c87990f4e) (w 0xe1c4888615181e 0x221c3e588c511ce 0x18c45988390016 0x2b1c5c28de2892f)) (q (w 0x1c3c4aa8b4d085a 0x1dbc3b385050a0e 0x155620682570ed2 0x22cc2aa8abf11ad) (w 0x15cc12a45559222 0xc9451281d911ae 0x1c2448585af151a 0xb445788d3f0896))) (q (q (w 0x242a353c22f01a2 0x214c1138c110aaa 0x23fc61a890d0d4e 0xe1c488890f06c6) (w 0x20e4459849710da 0x2c08d8063110e 0x1dec0f0830e80c7 0x89e16d8d0c8237)) (q (w 0xe1e0f081f30d1d 0x125e23a84730c79 0x15564a3879b1631 0x12ba23ec35f08f9) (w 0x18f4665861d056e 0x1c344cf8755146e 0x6545ae8ce10e0a 0x1c3c28a893a895f)))))) (q (q (q (q (q (w 0x14563c68799133e 0x62353c9c311f1 0x270c11f4019815a 0x13fc25746cf8c46) (w 0x1bba257c17901da 0x7cc0f087a70d1e 0x228c42c8b190aaa 0x3ac367839b075a)) (q (w 0x23742578de102f2 0x23cc4658ddb098a 0x252c25882fb0e32 0x15c03d43ad81f6) (w 0x4a408f815b00a6 0x1c041ec83790302 0x188458c87a70e1e 0x373c11f839b1146))) (q (q (w 0x207c4e180cb1b02 0x1874242407b8c46 0x330c31e89290a3e 0x88c4cf8755146e) (w 0x2d7467087050e1a 0x3b406e807b032a 0x232c48284ff02f2 0xbec031871911e6)) (q (w 0x250a03dc3ad1296 0x6635d87750032 0x245c45181f50aa9 0x8fc1ff88590736) (w 0x207c4e18d811b9e 0x1ac0a4411f8c46 0x1aa4394813709c6 0x30433086630d02)))) (q (q (q (w 0xadc6c38943038e 0x3ac076861d0c3e 0x24e43ba8a370c7a 0x1c1c378899f0d5e) (w 0x369c5ae8ce10e0a 0x12cc46e811f032a 0x232c3e9890509fe 0x252c1d6807b11e6)) (q (w 0x2412035c8730c9e 0x251423e881f1b52 0x1ac068806306be 0x64552406b8c9e) (w 0x34cc3d389870df6 0x1f4c49189051576 0x21cc07d888b1196 0x18a00cc06b0016))) (q (q (w 0x28ba00cc019188e 0x16644d8406b86be 0x18c00c806b80d6 0x1ee68e81ba8033) (w 0x18c45c89cd1889 0x153420a40198032 0x56e12e8638823f 0x267c4bd85530d75)) (q (w 0x293a1d6c2fb0de2 0x18541d6447d95c2 0x18c623890e890b 0x16e460440198032) (w 0xf7c6358de889c7 0x19922a9c70f130e 0xf6435d8099055e 0x170c66d461d87ae))))) (q (q (q (q (w 0x24922e1c6330ba6 0x1c8a2e9c64f0032 0x13cc2e140cd819a 0x262c53245c38756) (w 0x18f61678b7a8c67 0x4c3ba80ad0c39 0x6ec2dc8cde8c3b 0x19966af83d68cc3)) (q (w 0x323a31ec2d70c79 0x208a367cd9d0192 0x1c8a374c6cf16ba 0x16bc2c58543080e) (w 0x2b455146ef853a 0x246a38cc2fb16ca 0x1ce642e86ef8dde 0x2f3c3b4c63d07ad))) (q (q (w 0x2fa449f87090ed7 0x1ce42db8c471086 0x18bc45386170c32 0x22f44898a070c56) (w 0x33c239cc927111e 0x182a3d7c29d1312 0x210c31e8c390b4a 0x186c1eb8629188e)) (q (w 0xbec5e787af114e 0x1d4686463d8196 0x33c439183d113f6 0x1f7414e839712e6) (w 0x1dd45b9862887a3 0x7641e888a70c36 0x1bc437e8939154a 0x136c31e87050e0e)))) (q (q (q (w 0x32c39c84d909c2 0x244c47d88cf027e 0x22f417d8925098e 0x174c493800b111e) (w 0x210a1e8c01910ba 0x18f617d8c470d2a 0x1bba332cbcf0cc9 0x2c5c49046ef8b6e)) (q (w 0x2fa40ec87191236 0x1bc449c8d27154a 0x1ca43b587050e0e 0x1c6647d88cf0fb6) (w 0x14740b586a9026d 0x1d540a48c6b0172 0x1c3435789391a4e 0x208c0ca8b5d0e0e))) (q (q (w 0x1c6422a845d0dde 0x18642d78c471086 0x18ac31788a70c2e 0x217446787db140e) (w 0x4de45e888f0c7a 0x4dc27283d11045 0x223c45e89130c7a 0x6449289270016)) (q (w 0x30e43cc41378ba6 0x24946238843026e 0x2c00c888f117a 0x1ba45d1885c826f) (w 0x1dbc3b3870f0eba 0x248448d852704ae 0x15b448487c511c2 0xd8c4d88abf186a))))))) (q (q (q (q (q (q (w 0x311c421813710ee 0x174c4938925098e 0x1f7448988bd111e 0x18ea005c00b0032) (w 0x1ca200cc61f09f6 0x8ec6a941498b46 0x167447842578b0e 0x172c13f82a087a3)) (q (w 0x1476074817888bb 0x172e4a1861d1549 0x1ec22e9c68b0d41 0x16fa30ec6b105e2) (w 0x2faa30fc1ef03ce 0x18f60fc877b016e 0xc8a350c59912cd 0xd8419146e98696))) (q (q (w 0xeac69e8b588ddf 0x329a38cc3ab0dde 0xb44521473983fa 0x1ebe1a38d908ed7) (w 0x98a3d8c2af0db9 0x1d2a3dac17d05c6 0x2bf2046cd3d011a 0x264c52647b7853a)) (q (w 0xabc1588c4a8fbb 0x20be1c889a89037 0xc8419180271679 0xe4c67f48a1874e) (w 0x21643db881e91a7 0x23663aa8b528f6f 0x2b9a47cc2050a89 0x1c1437886fd16e6)))) (q (q (q (w 0x11345a18638922b 0x113a495c6f1133e 0x2c741ec49458b8a 0x84c10087209297) (w 0x8343d94721904a 0x1c840fec20703fa 0x15c0dc8126841b 0x2c82390cad3143e)) (q (w 0x10a3d9c5270ae2 0xe4c4014043841e 0x2e7c41f482b9056 0x259e2db8aca92a3) (w 0x24124b9c573107d 0x166c4e749758a0a 0x64416a83da9303 0x26260ec8b9a87b7))) (q (q (w 0x265e109820113b9 0x2c124d4c3af02c1 0x49a4e6c7651542 0x42c6c149cf80ae) (w 0x8ec3ea833f02fa 0x6e00d80608217 0x166c1718c8b0121 0x18411c826480c3)) (q (w 0x1b524ecc59b05c6 0xb24fcc197008e 0x27ee4278b07094a 0x2d341ec81671bb1) (w 0xddc6ac8a52940b 0x8341904a138c2a 0x96a412c825074e 0x224c4404a198096))))) (q (q (q (q (w 0xddc0e58232943b 0x1134124853e945f 0x1e343c986f10ebe 0x92630a862914e2) (w 0x18e449d84d70e4d 0x1bf44cf89e906f2 0x27a618186150de2 0x267c3878a051275)) (q (w 0x41251ec78d0f32 0x2db2082c69f151a 0x4143844a4d830e 0x295e6018b06820b) (w 0x12a2550c2130a45 0x8ac1118aa39596 0x27e438285bd0b6a 0xb4457889571376))) (q (q (w 0x21424abc0e90096 0x19b464b496992d2 0x16dc2d88b869377 0x1e840ad833093f3) (w 0x56e39f89910df6 0x1e9c21384a51275 0xc1411947258e4a 0x1bc435f8a9b0662)) (q (w 0x206c16a878d0cd6 0x3a430a8d3f1412 0x11d42398b0e8467 0x1d7c29d430588e2) (w 0x70c31586090f26 0x1c14502481b8c2a 0x28762398a1c940b 0x2ddc5a685070cd5)))) (q (q (q (w 0x1e644cf870f1276 0x65c36e4abf8f1a 0x2b061ec83d7030e 0x18e416b816d15f1) (w 0x1aec1158d2f0c76 0x2b0e5f486e50de2 0x8c253cca791505 0x19cc4e642318d7e)) (q (w 0x205a339c40d0446 0x30224e6c8511892 0x8ce2dc8233030e 0x164c1b0820f17b5) (w 0x296e52d8ae695a7 0x216445187b711d9 0x1d44ee4ae390e6 0x9e41634af982c2))) (q (q (w 0x2bee1808310858f 0x1ada012c4630049 0xd6c30744638b9a 0x17761ce85dc8b9b) (w 0x2a42307c1b719e9 0x15dc13046b7873e 0x16261c8858884c3 0x375a22ec39908b9)) (q (w 0xd844694afd800e 0x17de2c185f691a7 0x7a583c29d19e1 0xfbc179401f997a) (w 0x42e1a9810a85e7 0x1ed2586c4cb1a41 0xd4c39047b5997a 0x2c4626d8c328e43)))))) (q (q (q (q (q (w 0xa4a58dc4b518a1 0x15d467d4293810a 0x1884517844c9643 0x361457c4a2f8606) (w 0xcb259fc29d167b 0x5945a48b418c0e 0x2f0454d4165833e 0x21620cfc6f1133e)) (q (w 0x2d0e439883f148a 0x29d444e86f11409 0x1de2502c303045e 0x16a451785e50d86) (w 0x11345278639056e 0xc0c37886fd133e 0xcc018855a8d87 0x1de627f86308067))) (q (q (w 0x18aa517c5711849 0x15c4293853b0ec2 0x2d666468b188ec3 0x150a5adc45b0d59) (w 0x15842f985e91a82 0x2dee6cf832496db 0x18a5c4c64f0ffd 0x1fe25d8c6350982)) (q (w 0x1de46994a3f947e 0x1fdc0ab87ef0fea 0x31843fc47798caa 0x2f3c5ff87e31a0e) (w 0x1c3c4aa8af1169a 0x1fd469987a70f3e 0x19543fb87790ff6 0x2e243f887ed0f52)))) (q (q (q (w 0x1f8c5048a3e8ef3 0x255406b86ef074e 0x34cc4df879f0fbe 0x1fdc26187ef0fea) (w 0x1ce46fa49bf897e 0x1ce46d387e88e73 0x26fc3ff87190fbe 0x1f8425f87f70fea)) (q (w 0x1b2c3f047198ef2 0x1b2e3fe87190ef2 0xf4c38cc6550015 0x1de636587398c6a) (w 0x1ffe2db84d31371 0x1f3c42c89970649 0x26fe3bc86cb01a2 0x3444df8b7b122d))) (q (q (w 0x20fa4dfc6cb0ef2 0x26fc06887d51416 0x248a4dfc6cb0ef2 0x1de400589bf0ca2) (w 0x1b2e31a83d30d96 0x25545ff8bcf1a61 0x1de63d3879f0e1e 0x1de44dfcd330fe9)) (q (w 0x1fdc3f887ed0f52 0x1c144cf89be947f 0xffc2b987ee937f 0x2a342a18d33005a) (w 0x1c1438485af133e 0x1fb43d48af10896 0x8544b5402d8fe2 0x1fdc3fd802d0fc6))))) (q (q (q (q (w 0x26fc578402d8b16 0x1fe40168c610fc6 0x1f8432a87f7147e 0xd2c1b187e706c2) (w 0xc9a016c3631712 0x33ac53a49bf932e 0x137c4b74a3f8a4e 0x1ddc2db85b11372)) (q (w 0x24bc4bd496f8106 0x9243c6824f0de2 0x228c181896f0c52 0x128c4cb83f11766) (w 0x34447987d31196 0xf5c3e788590c2a 0xf640c18b4d085a 0x17942b889fa8493))) (q (q (w 0x267c366893b0c72 0x1e642d086f10eca 0x13ac5638cf30f1a 0x20c3bb824909b2) (w 0xf642168b4d0306 0x2c47987d31196 0xd7c5d886351116 0x1ff41a489c507a6)) (q (w 0x92630a86cb005a 0x228c1818a3f13d1 0x18a422d89971766 0x1c1c4aa8b850c56) (w 0x185446582490e0a 0xd2444587cf10b2 0x1b2c01687fd138a 0xe9c69a8b3c8493)))) (q (q (q (w 0x92440f81b109da 0x2c4e287cf10b2 0xf4c365802d0ffa 0xb0c12242498c6a) (w 0x9161408bbb0b5a 0xc0c13e8b670ded 0x103412288a30766 0x23e4545856d123a)) (q (w 0xc9c00488dd0b82 0x241420383ff1a82 0x3443ea84a31b3e 0x25d439342459116) (w 0x16f41958a750456 0x24ec31c862f148e 0x1c1c378899f12aa 0x18544658af10e0a))) (q (q (w 0x247464388a28457 0x8ac42c8c6111da 0x13642758cf30b42 0x1944491813f048a) (w 0x2ec431a888b0016 0x2472115c0d107a6 0xe4c54588a3140a 0x367c6a089770b82)) (q (w 0x8ac40f84ed0946 0x19444918249122e 0x222c5d8800b0a1e 0x3441a4835f138a) (w 0xb43fe87d311e6 0xb631a83d30d96 0x62c38789551a61 0x361c3d3879f033a)))))))) (q (q (q (q (q (q (q (w 0x2ebc572422b9276 0x2f3c5a6866b0d2e 0x1c3c4c386b517fe 0x224c49d87a70f4a) (w 0x12c43f887ed0f52 0x12fc3fb87f509fe 0x1cf2122cb890fca 0x15f40e0424981aa)) (q (w 0x58439e8139080a 0x175c278807702be 0xb0e14e8249072e 0x91c3fc8acd0455) (w 0x1ea43f687f109fe 0x162c115c7f50fee 0x1f9412286130caa 0x13ae2d7836e8693))) (q (q (w 0x1784382878d186d 0x13fc2598be70dc6 0x1fc43f687a90fea 0x1fdc2b984170c46) (w 0x1954115852f0ff6 0x10542fd8dfa8afb 0x8ac2be87ef06de 0x1954115457d8caa)) (q (w 0x9242f48d4a8457 0x15e41348d7d0ac2 0x17a413485608493 0x15e412484f1089e) (w 0x380c3ef84170456 0x1fb43f886550fee 0x1c3c578422b8f52 0x113a365c7990493)))) (q (q (q (w 0x1f3c3f18cf70586 0x1fe456685550fd2 0x380c3ef824707a6 0x1fdc3d487ed0fe2) (w 0x1fbc2c287f500de 0xdb432a857d0456 0x91c3f283d30692 0x341a037cb89048a)) (q (w 0x1e342f18bcf0136 0x2fbc5f387050e9a 0x1fb43d4840d0ade 0x130c3f784b10fe2) (w 0x12fc3fb87f509fe 0x26c63e87fa8137 0x172a04dc4c304d2 0x1e9c38789870df6))) (q (q (w 0x1f9c0bc8d3301da 0x1f943f887ed0f52 0x164c531873c8457 0xd5404d8a9d0ff2) (w 0x12c403787e10456 0x2e2425f87f70fea 0x9162cc88f08137 0x19543fb42c38fc2)) (q (w 0x1c3c28b83d88693 0x34cc28a87a7158e 0xb0c1a487f50456 0xb45c4809b00de) (w 0x26e266800a80df 0x1bc45c28ac30ee9 0x30e437287990f4e 0x10b2115c61517d2))))) (q (q (q (q (w 0x16dc49f8acb0e12 0x2e14611893b1956 0x1d8c3cc87a7164e 0x1ba161c6151b6a) (w 0x33c6bd406f8e72 0x16dc5c28b508693 0x1e9c5298c3b0c72 0x7bc30a8db50f32)) (q (w 0xbf42938bd0899b 0x2a646558cac8a2b 0x1bf43b2899f06ee 0x14ec05a8d188a2f) (w 0x15563ad86e5130a 0x7e4097879d0c15 0x1d6c66e855503ca 0x30ec39486bf0a2e))) (q (q (w 0x2e1450482fd0a4e 0x2b1c26c8a530b6e 0x1ca228ac6150a2a 0x188421842318462) (w 0xb4416b8b828a2f 0x15f64eb8aa48aab 0xc3a2aec55d0c71 0x1d9449c855b0c12)) (q (w 0x79c12a86c50d8e 0x176c22745cb85a2 0x350425180cf0012 0x13ae2758a528c17) (w 0x14c1348d7d13b9 0x1f540858b0d18da 0x2cfa35fc91d0b06 0xa7442c46c7872e)))) (q (q (q (w 0x1dec3bf87068def 0x314c143872907ae 0x283c20a473983e6 0x132e265805d1302) (w 0x1aec04c82af02c9 0x1bcc3cf83d707b2 0x1a3c18b41658e0e 0xbfc18089871b6a)) (q (w 0x206c0e1879907ea 0x241239ec575158e 0x21cc46584cd0586 0x15d447987d3005a) (w 0x228a161c06f11ba 0x207c3f981b10d8e 0x1cf442c84d90586 0x23cc3e988cb13e2))) (q (q (w 0xf4c3fe81370a1e 0x248c30a88730c6a 0xb4037883f11ba 0x1c2457885be8587) (w 0x168c3948c6b127e 0x18ac61d863908b6 0x36d43cc87a714a6 0x141459544cd8c2a)) (q (w 0x28c2d088590e56 0x116c201890519e6 0x228c529862b0946 0x1fcc51e80cb09da) (w 0xb0c48b84cd103e 0x23cc3e988cb107e 0x4dc260850f0faa 0x21cc3fe863507a6)))))) (q (q (q (q (q (w 0x1bc4918615005a 0x16c464187288147 0xfcc1fa8aa90ef6 0x2b1c40d81c30f1a) (w 0x20d40a482968587 0x1d944c3875f0aae 0x149c3c687990f26 0x130439041498ade)) (q (w 0x1b1e06784a28807 0xf5c1ec80991595 0x267c384893b1956 0x2e1461186e5127e) (w 0xb0c26f84e70292 0x1afc30a856f081a 0x23cc3e988cb120a 0x1ff431a83d3026e))) (q (q (w 0x2374491802d10e6 0x52603789170146 0x5b4161c1911371 0x18e41ec8b85056e) (w 0x1e4c35d87751276 0x139c378899f0e12 0x70c372893f09be 0x52444582fb154a)) (q (w 0x23cc3e988cb122e 0x248c30a802d10e6 0x275c1ed414980de 0x16a45098acb130a) (w 0x24ec31c8cab0282 0x1bf44cf837906ee 0x139c61d82fd0c2a 0x20d46db43db940e)))) (q (q (q (w 0x1c3c4c38cab07b2 0x1cf63c68799133e 0x8dc0ff869313f9 0x33c19a89dd0592) (w 0x4dc2018353016a 0xb2421d440387a6 0x2d4067833513ba 0x15c0928127066e)) (q (w 0xf0c1e0897d0122 0xf4c09b84c10faa 0xf6c372433586a6 0x100c19a88a3128e) (w 0x9a4209891d0e7a 0x23cc3e988cb120a 0xb443987fd0c6a 0x28c03789230c2a))) (q (q (w 0xb0a0a4c1490a5e 0x294c15b816d0b46 0x1dd449d863907b2 0x267c38487930d76) (w 0x24fc26f84e70de2 0xbec55281c30dca 0x1f4c46581491116 0x1854016887311e6)) (q (w 0x26a20a4c06f1246 0xafc0ff81fb004a 0x14c02b89dd003e 0xb143908127066e) (w 0x32c25181b106a6 0x21cc09b84ed0982 0x2a9449c8164803f 0x52440f801f1116))))) (q (q (q (q (w 0x143c47987d30146 0x18d41e987fd026e 0x28e016806f10e6 0x26e449d816707b1) (w 0x24fc3848b4d085a 0x116c2668b851846 0x1e9c529862b1876 0x1f4c4658db50f32)) (q (w 0x248c30a887311e6 0x526016806f107e 0x245c4ee87cf0ded 0x228c55783ff0802) (w 0x52440f87f30196 0x143c47987d3107e 0x18d41e987fd026e 0xb403788731246))) (q (q (w 0x42c63641498146 0x13043ea8981082a 0x21cc31a83d3026e 0x1bc3fe805d005a) (w 0x2df2051c0a30292 0x60c61d84e7056e 0x18e41ec8a530322 0x1c243c981650d76)) (q (w 0x24fc49c86f1133e 0xbec55281c30dca 0x248c30a80a31116 0x143c47987d31196) (w 0x18d41e987fd026e 0x28e016806f10e6 0x28a085c4070d8d 0x18d41e981370ca2)))) (q (q (q (w 0x1bc3fe802d10e6 0x2b1c6ee881e8147 0x1f4c46584d909da 0xf4c3fe813711e6) (w 0x1bc43989230c6a 0x42c4ee4149805a 0x177c112855c8217 0x182c13e85ad03ae)) (q (w 0x24742b18905081a 0x42c42c85d11516 0x20fc52481e70292 0xf4c09b84c10faa) (w 0x28c0ec87fd0c6a 0x248c30a802d10e6 0x2772085c06f11ba 0x1f544be812700a6))) (q (q (w 0xd4c3c88569199e 0x50c1ec41498982 0x1b9438281651286 0x18541d6877d0efe) (w 0x23cc3e9852705f6 0x52444589230a1e 0x42c48b81f510b2 0x18d41e981370146)) (q (w 0x1bc01687fd10e6 0x21cc1348afe82cf 0xb444589230c2a 0x2474037810b0b06) (w 0x1ff409b814902ce 0x7d442c863507a6 0xb443980a3122e 0x14520a4c06f0216))))))) (q (q (q (q (q (q (w 0x1afc482881f0ade 0x1f4c4658329003e 0xf4c09b84c111e6 0x1ff401688730c6a) (w 0x42c12388dd1246 0x524451806f122e 0x50c3bf8164803f 0xf64529862b0a62)) (q (w 0x1b94382878d12ba 0x1b0a0a1c2fd0c2a 0x7c4458143090a 0x1f4c48b81491146) (w 0xf4c09b850f11e6 0x21cc05187fd0c6a 0x1bc4918615005a 0x35ba00fc10b048e))) (q (q (w 0x7c2c781439a1e 0x7e05181d90216 0x26426982b11371 0x24ec31c8b490b6e) (w 0x294c3158b8507ae 0x1bd44aa87050f42 0x1aec67086f30de2 0x99c26582251116)) (q (w 0x216402e859b05d6 0x245c52481f5107e 0x4dc47987d31196 0x76431a83d30ffa) (w 0x185401688730146 0x279400f806f1246 0x194405181d9003e 0x1bc43987fd026e)))) (q (q (q (w 0x7e31a83d3005a 0x2e6c05a8a790211 0xcc2016c01f031a 0x3a4378819f04ba) (w 0x2662dc8c7080df 0x2c6a051c5b91725 0x13ec4fc410b81d2 0x30546048a870c72)) (q (w 0x5260cd86150ef2 0x302407084fb1375 0x3860cd85ab182a 0x15d41f985b7183d) (w 0x88c28284a682cb 0xbfc180878d198a 0x7bc40d81c3158e 0x134c44a41678aea))) (q (q (w 0x16c420681670e56 0x5940258c2d0d06 0x1eb4615416783de 0x1b045a6823482db) (w 0x1e64000870f0d9a 0x2b1c17f830107ea 0x15d40f781c31036 0x14a40b687428003)) (q (w 0x8aa0b6c72b09d2 0x3f42554183981e 0x1db44c386b5062e 0x9ac1128a990ede) (w 0x1e3207ec40d007a 0x2cc20c8cac70ce6 0x2a646d081070452 0x1e643b2870f0cf2))))) (q (q (q (q (w 0x1d8456383f50f1a 0x63425b804b0c2a 0x1784565893a8363 0x75e3b2899f0aae) (w 0x41c12c82291771 0x75c34d86c51786 0xb3c16b81b109ce 0x15c4293818d150e)) (q (w 0x6c620684b70096 0x2c920ebc4d3094d 0x8ae1f985b708a6 0x75c2ab85e10e55) (w 0x16aa11ac2230eca 0x2aec47f425d831a 0x2d5a15fc1b104d7 0x149c15f80330ba6))) (q (q (w 0x23fa15fc18d0ae2 0x239a161c4b9096e 0xb1623a88e317ce 0xfac46284e50ec1) (w 0xb141618615057e 0xd2c66342bf8ae2 0xcd643583cf102e 0x20645ba834b1521)) (q (w 0xcd469c83ad90da 0x153412382bf066b 0xafe30a8a2f0ae2 0x12d463f8cc71021) (w 0x235c46a834b09fe 0x195415f8865109a 0x2a6215fc615145e 0x1e643b2870f1652)))) (q (q (q (w 0x38c25543db8f1a 0x16dc394824b0cc6 0x18a45c28c3b0a6a 0x77c0f8818d07b6) (w 0x21aa125c40d096e 0x23141254403805a 0x100c1ed83e70f96 0x12c0ec8615031a)) (q (w 0x15c4162801f0586 0x15341238655066a 0xafc30a8a2f0ae2 0x369c46a42c5803e) (w 0xe4440888d71146 0x213458989e70caa 0xafc0ec82c510ca 0xafe30a8a2f003e))) (q (q (w 0xb16534814707b1 0x21f43dc81b11109 0x63402582c51102 0xcac18386628363) (w 0x1c1461d86f10e52 0xf643cc85b70b62 0x1f1c590822f1812 0x77c0f8818d110a)) (q (w 0x1ee412543358362 0x6c430a83351136 0x238c66088808363 0x295a125c47508e6) (w 0xfac461887d096e 0xcd6025857107da 0x2e143158cab0ffd 0x61c0cb804f052e)))))) (q (q (q (q (q (w 0x1b143b187990f4e 0x1f1c5348b21058a 0x92c0258615110a 0x13e19a85270ae2) (w 0xe9c69a8d9712ed 0x217c3dd88471012 0x22bc54442c59136 0x1cb445185af00ea)) (q (w 0x7643cc85230c52 0x2c8406b83a71a6a 0xf3c4428817009e 0xcd40d882c510d6) (w 0x149c2a682470496 0x12c30a8a2f0ae2 0x259c49d41b1803e 0x2e14125cb77169a))) (q (q (w 0x255438287a10c52 0x213c37986f10dea 0x1f0c43f88d501d2 0x185415f81b1117e) (w 0x195413541b1803e 0xf640a38258857f 0x51e1a5833f044a 0x195443684ff1025)) (q (w 0x51c06e825c858b 0xcd60c685750096 0xcd41e7c1d90059 0x12c15f84b7058a) (w 0x214215fc01f027e 0xd2c54883a70f9e 0x2062162c86b102e 0x34e45ba43359a72)))) (q (q (q (w 0xcd400f8a910f9e 0xcd61a5801f0caa 0x19541edcd3910d9 0x100e2eb861c87db) (w 0x7c162833507d9 0x52447f42bf857e 0x972162c8e30f8e 0xcd66e2888701d2)) (q (w 0x3714462442d858a 0x38447f443b9186 0x38644288e30f8e 0x10b40f881df066a) (w 0x12c32a82c30876 0x52448643358aea 0x5263e888ef1192 0x28c4238d351741))) (q (q (w 0x91c30a88871012 0x2e142db8aa2885b 0x1e340cb8b4d0c52 0x16ac0ad87cb0e0a) (w 0x10b4074810b00de 0xb0c30a82c507da 0x12c2ba81490afe 0x21f408588c48293)) (q (w 0x34e4443415b9186 0x20645ba897687db 0x3841f6810b10da 0x7640f581f103be) (w 0x1954161815b0292 0x12c30a8269066a 0x3860d8801f057e 0x235c3bc8d3311a9))))) (q (q (q (q (w 0x234445f87c30caa 0x1c3c4a540e181c2 0xb20a4ca090f32 0x214c1038a11007a) (w 0xb0c41c85990292 0x2aec1a5813f003e 0x21ac6e2886c805b 0xb600f82c3005a)) (q (w 0x6c604c80d71311 0x205a0f8c3ad1032 0xd2c41b89cd0362 0x15bc29381f11a72) (w 0x7c61ed886a8363 0x7c32a802d0362 0x240c6e2890c805b 0x20e46e288368363))) (q (q (w 0x215a0d8c1b1136e 0xe4c1d388a316b2 0x207448683551522 0xafe41e88711206) (w 0x28244158b010f19 0x20dc40188251522 0x7c41a589b71072 0x195416181b1057e)) (q (w 0xb6070801f005a 0x19540d8cd3911ad 0xb601688d5003e 0x10341ec8b6f0e09) (w 0x20dc41484b701d2 0x284215fc8390336 0x3a42d58853007a 0x9ac6e2888709c6)))) (q (q (q (w 0xcd61b0818d0b32 0x35c42883a70ddd 0x2321edc81709c6 0xfb640c84e316ea) (w 0xfb2216c3931521 0x28221edc3db1a72 0x2dd407488a314b6 0x23447f88870726)) (q (w 0xcd41ed8b1d0336 0x3a44cc408d803e 0x21ac42f886d066b 0xb0c15f808d07db) (w 0x12d404642bf803e 0x20c443288d511ae 0xafe00f8655057e 0x10ee41c8d39106d))) (q (q (w 0x2342588c351aa1 0x195421d83ed06c2 0xb4070801f057e 0x147c3a98428805b) (w 0xafe4c98bf881c3 0x240432a8d391215 0x316a242c01f08a7 0xb424244cb8446)) (q (w 0x3741e78146805b 0x15d402584b71332 0x2a1a1e7c01f0336 0x216c0ec84df85a2) (w 0x208406b88a11736 0x15d40258907079e 0x7c0cd834b11be 0x246443a86551222))))))))) (q (q (q (q (q (q (q (q (w 0x9425143cf805a 0x42c37c8c58804b 0x223407486551222 0x241c25b804b079e) (w 0x42e01688df003e 0x12dc4db8169123d 0x22920b4c01f09fe 0x5a441088d31826)) (q (w 0x237c00f86551222 0x21d40858841120e 0x2664488410b805a 0x42c44680e90caa) (w 0xb6016801f120e 0x63405e8df907b1 0x23fc0b3890c8217 0xb0c3e588c511ce))) (q (q (w 0x11ac24786b082d3 0x175c201821f0052 0xa7426c844f00ee 0x214c40c800115a2) (w 0xc343e588c50f9a 0x18544f88329048e 0x2b2c4aa8b84879f 0x2a1c6c38707059e)) (q (w 0x1d2a201c1ef07b2 0x604201451581aa 0x24403a809302c2 0xe5c1e183c10e96) (w 0x1f342ba8165079e 0x136430a89f110a6 0x1f2c19488c50002 0x2cb21e7c8190a2a)))) (q (q (q (w 0x14a4372872b09a6 0xf3c4518517128e 0x59c000857f1afa 0x231447388ff02d2) (w 0x59419486150f96 0x12c0f782c3185a 0x36cc6824167803e 0x1c143838473005e)) (q (w 0x66c4b08c150b56 0x7c02582c302ce 0x23520b3c1ef0c2a 0x19540b381698362) (w 0x59e134802d003e 0x1a7c3bd87091b41 0x24e4615866a8363 0x1c1c28385e305ae))) (q (q (w 0xf646c38d03150e 0x120c30f43cf8c2a 0x294c21485e10a0a 0x18e431d8cab184e) (w 0x267c49c89550dfe 0x1c14383870901ce 0x12dc02583d90b56 0x10342b981dd03da)) (q (w 0x59c22944038c2a 0x60c43f4167803e 0x114e50e88bf0f86 0x15d4025804f0589) (w 0xb163c38886809f 0x56c02784839a72 0x7bc229804b0caa 0x1e1a027ca1d0c2a))))) (q (q (q (q (w 0x231c48088891a72 0x7c0b38a1d009e 0xc040fc404f805a 0xc445298b851876) (w 0xf64383893912aa 0x7dc0fa818d017a 0xc14471415b83ca 0xc16383896082cf)) (q (w 0x18543e388ff1a0a 0x1ccc0cb848888a7 0x3f461583d90852 0xbac37287050e36) (w 0x2641158853046a 0x149c206856f0322 0x3f669c87cb0216 0x166407e89951219))) (q (q (w 0x114c69c883906aa 0x3f630a82c302ce 0x3f44618d391189 0x66c46c40fd803e) (w 0x18545a388e70f4a 0x33245c2863c82cf 0x1c1c27d895514a6 0x1f1c47f8961182a)) (q (w 0x7dc0fa86151186 0x1c3c560419183ca 0x2a642ae876f0bc6 0x2434112840d0ade) (w 0x166417585f71aa6 0x1f2c41c885306aa 0x7d40b381911a72 0x7c16180fd03b2)))) (q (q (q (w 0x7c32a81690c2a 0x3f60278269005a 0xfbc43e82fb19d9 0x230c0c884528457) (w 0x64411584828323 0x5a430a82c302ce 0xb400f80fd0caa 0x30aa027c485009e)) (q (w 0xb543cc866b130e 0x3540b040fd9412 0x7bc0cd8d8682d3 0x64648384ff1232) (w 0x13c00f86551222 0x2f424f422b805a 0x17fc48f4235831a 0xcf6547833d0676))) (q (q (w 0x7643718257123d 0xb8c4b08d870e0a 0x241c27f833d0786 0x12e40cd87d906aa) (w 0x258219ec8df1222 0x147448343ef8afa 0x12e448c833d111a 0x4d219ec8df1222)) (q (w 0xde431d850309f6 0x198c37e899f0d52 0x2dc05f870503ca 0x2cd41ec846d017a) (w 0xcf4451862105fa 0x210432a89110336 0x246446687d70456 0xb600f802d009e)))))) (q (q (q (q (q (w 0x2af408481ed0361 0x13e0c680bd185a 0x30ac5b280b715c9 0x2c4c63985c68363) (w 0x21b440c834b0726 0x1ca42b987448457 0x116c26988d51186 0x112c1838a4701d2)) (q (w 0x255453a884f0bc2 0x10243848a8d0e0e 0x1c144cf84970de2 0x2d6a19ec2d107ae) (w 0x281c0b584d7016e 0xde449d895d14a6 0x1bf44cf893912aa 0xbf430a87050e0e))) (q (q (w 0x63405e8b3482d7 0x112e1a5842c8813 0xd2c4178dc71751 0x120e46b886d0096) (w 0x23542d18cab1615 0x34cc31785211206 0x18e449d84e51b66 0x20e2242c615133e)) (q (w 0x1d545ab84850906 0x1c344aa869f151a 0xf6438287070e12 0x121669c88168907) (w 0x12c458e84830456 0x127e69c886a892f 0x125c09f844b0456 0x18540c68d02892f)))) (q (q (q (w 0x1214225849e8a0f 0x15842ef85070456 0x121613484970af2 0x125e2d1852d0aad) (w 0x15cc0258403079d 0x294c22b84888807 0x1a343c984270852 0x1cc40d886ed127e)) (q (w 0x61c0258a4d0cfe 0x8b42ae449f832e 0x15cc201849f0bc6 0x235c47f890d081a) (w 0x59c30a87cb118a 0x6c42f08b9c8807 0x267c49c89550c72 0x230c3e387050e0e))) (q (q (w 0x100c69c89611206 0x2932201c1670c2a 0x1f2c46285158362 0x261c4b08b4d07b2) (w 0x177c31c87a70e1e 0x10ec20185790ac2 0x12c430a848502ce 0x3c44da448584d2)) (q (w 0x226c48645178af2 0x147646b88ff110e 0x1d94498833d12d1 0x258460a87050de2) (w 0x162c46a89030ae6 0xcf628e888510d6 0x121428e8d39090a 0x145c25880fb1092))))) (q (q (q (q (w 0x10ea2aec269090a 0x121428b855d0806 0x302a242c2690962 0x1c940a383f103b2) (w 0x2a0c2d5870f01ba 0x2bc22aec04b031a 0x15741d682d1020a 0x2434025834b0ae6)) (q (w 0x100c46b886d11fe 0x3740ec8146820b 0x12c05a85ab1736 0x235443581770ae6) (w 0x1c2427f869f1206 0x4140cd8961182a 0x21541d641058806 0x51c4d38960828f))) (q (q (w 0x231423b8a4c828f 0xf644ae89470f96 0x1c3c4c38961169a 0x51c0b386390f4e) (w 0x15e42b085df0a0e 0x10ec1348615020a 0x22143b88902820b 0x305438284ff0de2)) (q (w 0x266a0a3c51d12c2 0x177c58b86390b5e 0x51c2bc856101e2 0x121445181050876) (w 0xb400f84b104d2 0x120a1d6c6550c2a 0x235c11582c3031a 0x21ac22588168457)))) (q (q (q (w 0x11de2c58b148897 0x121616184b511a9 0x28dc432863110e1 0x120c225847709fe) (w 0x1854115819b090a 0xb0c24288d68457 0xb0c201822a8587 0x112e2bc8b6c8457)) (q (w 0x9a4225822b0875 0x3ec19e88488457 0x212428e8d390586 0x212420182c301f6) (w 0x2c5a19ec2c301f6 0x15e42b080f10be6 0x8ac134833d01e3 0x41616181048457))) (q (q (w 0x18543828b4502d5 0x51a0b5c40905fa 0x414134843b01e2 0x7c1d6822b1146) (w 0x150a078c655005a 0x298c3a541058b9e 0x83c65b8b9a828f 0x22115c59311e2)) (q (w 0x2a7465e833d94c6 0xeb62c9835501f6 0xd8419083931295 0x29b43824403841e) (w 0x21b45698403044a 0x23fc44380e90f0e 0xb0c0b380fb118a 0x13fc15f8a368807))))))) (q (q (q (q (q (q (w 0xafe30a885f10d6 0x2dc33185a31739 0x2fac00981c70c72 0x3024670899f12aa) (w 0x1c1438382fb07de 0x258444288c30f8e 0x10260cd86151a72 0x1a7c23bc70912c1)) (q (w 0x17f4136803d0212 0xd8419280b50a8a 0x66c20482bf041e 0x164c16181670806) (w 0x164c0a343ad875a 0x5ac4cf8860828f 0x59c0a389610e0a 0x23c454e84b10456))) (q (q (w 0xeb42c980fb06aa 0x2a0c65c8818828f 0x1bc410783610e0a 0xc0c3c38a9b10da) (w 0x100e46288ff110e 0x1bc444288c115a5 0x102438284ff057e 0x59c2018961182a)) (q (w 0x228c0a380fb0586 0x7c32a80f1075a 0x1c144b040f1805a 0x13fc46f84b90dc6) (w 0x118c2a14147920e 0x51c225891e82cf 0x1954016891104d2 0x1222016c01f01e2)))) (q (q (q (w 0x207a078c67f0e62 0x21640a3c18d08d2 0x38c6628724875b 0x15d41ec85ab0e1e) (w 0xeb4201c4b70096 0x28bc47987d3003e 0x178454c82290c2a 0x10342ba87650aae)) (q (w 0x267c49d85050a4e 0x241446e8923122e 0x127c1e74229805a 0x32ac11488731492) (w 0x15d430a88f3133e 0x232c00f84b70096 0x143c482840d0fa6 0xb446e8923122e))) (q (q (w 0xb3c16b80f08453 0xf3e08383dd01ce 0x61c0cb8b4d01e1 0x109c21483f3079e) (w 0x8a434d87050e36 0x143c47987d3081a 0x241425b804b0aea 0xb446e8917003e)) (q (w 0x109c5cb862881e3 0x2d42114c3f30b6e 0x8a45c28a530a6a 0x1c3c25289550e4a) (w 0x232c1ec85ab0e0e 0x7c25b804b0aea 0x24ec28286150c72 0x265c4bb4229920a))))) (q (q (q (q (w 0x263411443cf903e 0x7c3e783ad07b2 0x16c41fa8c1e8453 0x18e42828b5102da) (w 0x5942ba86151276 0x13e25b804b009e 0xf640b2cb4d0a29 0x13c3d3870f130e)) (q (w 0x8a44398a490002 0x1f4c465832901e2 0x143c491891711e6 0x241446e801f0096) (w 0x265c18f4001805a 0x21641c8825d0f6e 0x1e1c439801f0f9e 0x41b8888b01d2))) (q (q (w 0x3ec1e98905096e 0x245c49188f31196 0x7c41f804b0a1e 0x137a000c02d11ba) (w 0xfcc118404f83d6 0xa5c2f0853703c6 0x149c2b78cab1532 0x3c4333891c81e3)) (q (w 0x24ec31c85050bbe 0x1e4c3b2899f0ebe 0x21642dc8a090f1a 0x232c4828269178a) (w 0x248c30a88dd11e6 0xd1c1948247005a 0x5b66158a4c81e3 0x78e62f820913b9)))) (q (q (q (w 0xe5c568829d19e6 0x8c60fa80988453 0x1ca20adc15b0215 0x1d7461582970b6e) (w 0x1c1c28285e11272 0x18541ec8d871a06 0xa741cb81e284bb 0x1cc17689dc83c7)) (q (w 0xf0c1e08091092a 0xbac3ea81e31c02 0x317c70041e3853a 0x6d412e83c103b2) (w 0x21641cb81e30302 0x1f54293856f0462 0x91c482815b103e 0x7c46587d311e6))) (q (q (w 0x3f44cf8bf684bb 0x7d469f878d059a 0x17bc0da43dd9412 0x1f542c181e30aca) (w 0x24741ee88590476 0x9a40ad881f04ba 0x23cc3e988cb120a 0x21cc123892311ba)) (q (w 0x3c600f802d01e2 0xb3407e870f169d 0x28240fa8d3f0f32 0xb4078891681fb) (w 0x7644bb40f18002 0x1e4c3af85b9052e 0x111c28441e39412 0x1d240f182330bca)))))) (q (q (q (q (q (w 0x24ec31c83930eee 0x267c40f80830d0a 0x6340c38197059a 0x28242718d3f0f1a) (w 0x7c30a88f30fa6 0x16bc17585888107 0xc9c06c8c0913ba 0x21641038391075a)) (q (w 0x143c49189170106 0x20e00f888b048e 0x20c43987871209 0x7c00080f11116) (w 0x248c46e88f31196 0x100a000c50f005a 0x2e1456384d31716 0x1c1c4cf89551276))) (q (q (w 0x241430a83d90e0a 0x51c47987d3003e 0x14ac2aa83768107 0x1b9421885b10dfa) (w 0x2d3c5a683d71ad2 0x29240b582fd128e 0x185447987d310e6 0x3c648b8575003e)) (q (w 0x245c3e7808310b1 0x228c41f80f1003e 0xb446e89230002 0xf642db89148107) (w 0x3c618186151812 0xc9406c8a9d13b9 0x28ac1d94147840e 0xf4c1a381471b22)))) (q (q (q (w 0x20c3ea801f01f6 0x18e20a3c02d0002 0x1b7415882ad08fa 0xf645a783d7032e) (w 0x5ac17e80fd03c7 0x232c00f814710e6 0x245c30a88f30fa6 0xb449180011146)) (q (w 0x33e2041c083048e 0x2b1c541893b09ae 0x1e841bc8b8514a6 0x1bd435c89550e0a) (w 0x51e30a86f30de2 0x51c119ca9b1209 0x20c445825d8606 0x7c28780011146))) (q (q (w 0x245c49188f31196 0x34e44824001805a 0x243c491801f0107 0x243a000c02d0002) (w 0x2dc3c040838106 0x1c140fb85b70b62 0xfbc6048c1517d6 0x66c30a82fb07b2)) (q (w 0xe4c6cf8976855b 0x15b410c85628767 0x8660ed8b6904a6 0x94e2de85b50355) (w 0x5140d585a90519 0x19b4129862f09ce 0x2f0c36a810901c6 0x207a0a2c2d1031a))))) (q (q (q (q (w 0x177c10c81450766 0x2a3449d86390a0a 0x267c4ef89550d3e 0x2bc438287070e12) (w 0x23cc3e988cb05a2 0x12c00089230c2a 0x7c48284b704d2 0xf62146c02d11ba)) (q (w 0x23b40c680b514a2 0x4146885915c6 0x12dc18683750096 0xb446e801f120a) (w 0x19b41298a52851b 0xc0428280bf12aa 0x2cac6ff870705fe 0x2be21bacaf10d2a))) (q (q (w 0x2d821d9c29d072e 0x6040da85ab0782 0x216414e8cd50766 0x34e448784ed06ea) (w 0x23cc3e988cb096e 0x241400f804b0faa 0xdcc43984cd103e 0x232c07d83d3051a)) (q (w 0x248c46e88f30fa6 0xb441f80010a5e 0x116c395428d803e 0xf765298ac718a6) (w 0x14142ef8219028a 0x2a3458c893b0c72 0x267c4ef89550d3e 0x2bc438287070e12)))) (q (q (q (w 0x19b20a2c61505a2 0x6ac1bd8379039a 0x2b1c22d85a30282 0x424282861514a6) (w 0x1a7c49d86391786 0x38c37e899f12aa 0x16ac38287070e12 0x1f4c465818d1506)) (q (w 0x12dc025861511e6 0x116c5654109803e 0x18e45038a530b52 0x267c3c98a4f1276) (w 0x6c4372893f0dfa 0xf645bb8b4d149a 0x348c439816b05fa 0x51442c8109103e))) (q (q (w 0x232c4828269096e 0x430a88f30fa6 0x237400f883f0096 0xb4491828d1146) (w 0x2b1c0eb83dc8213 0x94a0a0c73f0f32 0x163c00d414589b6 0xc9406c89dd046e)) (q (w 0x7c07d820f068e 0x6e000802d0212 0x30ec27386090e71 0x2554693831114a6) (w 0x42c1ec87071272 0x73630a818d017a 0xb343358c551855 0xf641eb8187032e)))))))) (q (q (q (q (q (w 0x7340a0870f130e 0x139c64f41419a72 0x349c31c8a531876 0x1c14383899f12aa) (w 0x18540c680bd07b2 0x14142f08d70839b 0x24ec31c8a53158e 0x1c14383899f12aa)) (q (w 0x32ac36e42198c2a 0x168c2af86dc851b 0x116c0eb872b0b4a 0x1ad43458a53158e) (w 0x1e7c3d287a312aa 0xf5c0c38197051a 0x5040e6821907b2 0x232c00d88731a72))) (q (q (w 0x248c30a88f30fa6 0x7c25b82470a5e 0x9a4209891d081a 0x241446e80010212) (w 0x3644ee401b805a 0x1bc2b689568213 0x50625b8af10e0a 0x50442c8215153d)) (q (w 0x16ac48e818d103e 0x20fc1b8804b1136 0x12dc3e980fb07a6 0x3a44cc878710e6) (w 0x248c47988cb1116 0x103448e4141803e 0x1be25b88e900de 0x294c2d78d410a95)))) (q (q (q (w 0x163c687806f0f1a 0x26643c38873041e 0x7c47988cb01d2 0x237448282690282) (w 0x6c44589230002 0x107c29d4001805a 0x147c07182f30842 0x252408189a109ba)) (q (w 0x1bb437586a30eaa 0x2f454a83170082 0x193c000401b89fe 0x10605e8a94805b) (w 0x1be1688a851485 0x251a0a0c19b1831 0x29846a0418783de 0x75e3288000839b))) (q (q (w 0x180c56783c305bd 0x222c07085df08fe 0x167c44d840d17ce 0x12c25b87d5123a) (w 0x245c46e883f0aea 0x17542778cf709fe 0x188c027885911fa 0x237448b85750096)) (q (w 0x7c0cd89051382 0x20fc0eb890f0002 0x1bc35340e1805a 0x270407088a31b4e) (w 0x12c48b89050c46 0x66c00088dd107e 0x7c01681d7121e 0xe6c02788fc80df))))) (q (w 0x11b440f89c31146 0x1bc4398a49185a 0x15d40eb890f0336 0x4311883f0096) (w 0x237400f8905096e 0x37c02d122e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138551887913025),(5,139653010686105),(7,26598766346968594762637317),(12,210015244525659),(13,11601795565990749347750930040525125964235660271622),(15,8523358232),(18,8412706208290255831181),(22,136902620471361),(25,1612345848116297735),(27,563003833450930212),(28,130857454854279),(32,26598323548540835773751304),(33,125906229436456),(38,9740205152083120300036),(39,31435797845041965414219784),(47,756688309946753156),(48,60755311621173496046141574),(49,9371954901325375021183),(50,869295345141883030),(52,90673421170501635002310673),(53,12148088985),(54,25942680003081725013854013281011702741382419578886),(55,1026930677478580289),(60,108312365498509),(61,4686036000204541804589),(65,9150593936703846096921),(68,106115154485405),(69,103366643687583),(70,41376765079221608947093463761710415937),(71,4612172439626294001684),(72,95668115996806),(74,16980582464),(75,140203236565190),(76,38388006927212796845596708),(77,1144051209113960601),(78,1062181872851422762905601449992),(81,309521885785522502704942096409),(89,15827531609519291531283),(98,163423802475829895813851561988),(102,9371761230047717007486),(119,864760953953837120),(120,172884213632017101502287249298222984986652),(121,688333048816540419273290604562),(123,10403119255),(124,8302034751047790231709),(126,21104029984373460365543212132409221126),(130,127558718431428),(132,136351589875861),(133,292763115253375001),(135,864790645600198720),(137,13023824702788266934294),(138,38388006895683750492110877),(139,257519941175138855090450382856),(140,257519941175138855090450382916),(141,983017480915911197967628943364),(143,1630311),(145,2251609940124593074092594436579367),(149,136901479964825),(155,1144037463540572213),(157,103366643761308),(160,4685909891719199416345),(161,15571132580),(162,1010196855010560369844457848877),(163,423332368479631827449412469491050016555033),(164,554644290392851333897968263193),(169,846779545894019228),(171,16711753912),(173,172884213631987387314529993785947828985862),(177,96725650673923516201844767),(178,53175367006693155433501265334951419910),(179,127558718357628),(180,8117414157133615825029),(181,794795893228024235897945235481),(182,51176860029096078122890630906662559750),(183,941353489472430230),(185,7969822189595405746312),(187,84628386370172851560062996),(188,38386973837479375605768214),(190,101167352037535),(193,21104029984373460365543213232457850886),(195,1387164214527172649),(200,5111731759166105082419719130390553),(207,15237582622515744137241),(210,16020111928430140967780360),(211,869290396399902854),(213,15053020595190753755202),(216,119997251088368065889640454),(218,1013405584475791494),(221,1387164214124494893),(222,1008911880453062808),(223,4538385488073688784932),(225,4686035995256739479588),(230,1044962122512515269),(231,130869835760325128897200163),(235,123708480938049),(241,435582533627881428711455666236789306368006),(248,67706487298311645737418777),(252,11419197076555677939049360733958707010131013451780),(254,99517145063468),(262,99516875636776),(269,38551993393280761172110226224818987170),(270,1026919682631073957),(273,3383639),(275,56826413392396192471875724),(276,9150440847305086410909),(277,1121522213579038889),(280,38388006927212796845662253),(281,1396252227618095129),(282,292764215905853465),(287,139104865714364),(288,1117002665797935145),(289,1035923583082487970),(290,136903694672041),(292,238048629858345),(293,34896919883391285866131620460880856232834891980806),(297,123315045777652445849600045),(299,9187518980838405775524),(302,337581212015555334656642068418244427309081),(304,127008962584749),(308,1638599),(309,8264713370899803807773),(321,465521676315952699018382164108),(329,4219248810406530747288944932692101),(331,13134568225872584187940),(332,139648849395717),(334,102815948365981),(341,4612100385330790924308),(342,2576175535202539395293927914545158),(348,8707800064226497896588),(349,846776247359012997),(350,126455314186407),(351,55012766192358041550487577),(352,15906676909),(353,123158724812825),(354,37222075595000061497840021278869069849),(355,71938096872088344611627174),(366,58337570675921678262050950),(367,97318390186118),(368,69822587350213336656715910),(369,97318121750662),(370,106114751643782),(374,62870636635070970534658181),(386,228704928669721),(389,8052894075869057111319084940705796),(393,11363649242107258019859),(410,4685909891719199383577),(414,1044961018974060678),(416,7010591510957521100953),(418,869298094457921700),(420,7969822190145161535621),(439,136905037226185),(442,172884213348033652863406607853435895357446),(451,1338770269086955154129675729649670),(470,9150400247829572624409),(473,74961518225767689847283860),(475,7121289991997915218074),(485,1148518521636069520),(486,869292046204256390),(487,1116996073829015580),(488,1121515067961434281),(490,7121289988698977632404),(493,338958459508671287636200134549299699875865),(499,1711437685778554909),(502,67706561323979820337889305),(508,1459208065542299652),(510,15369609417),(516,450648562306774095016136974361),(519,38387305919409498479984711),(520,179227241021511),(521,1040457421293019305),(522,1884359),(524,871613154393576503571420618821),(534,102816686710941),(541,67706044576453876708081689),(548,14942340130748496445506),(550,170428262178854),(551,1917132),(553,304914104791145239141843557068221339435033),(558,9335110950025614958756),(563,507612242114560930430376452229),(566,292766414929166368),(571,230903951925273),(572,1860056471669530677),(573,15034212510),(581,1062973220876525708),(587,13208359707966274592838),(590,129757741351061),(599,1416229364288332610021645656919887367909908486),(612,1711436584387567645),(613,15237474527328661594185),(615,139102986403884),(625,4686036000205347069984),(629,14020647018234045784189),(631,139104865829085),(641,1720444883153936415),(645,17047486687),(646,1148548761762881719),(649,115466435870718985784533025),(651,75264155698216344906809512),(657,842272647731773588),(681,589382020818824303714407374620712511971334),(682,17613853133046236291952358486117171206),(684,13208337187768711389231),(692,136350314733717),(708,8707705475438841536675),(735,269902968788186869195566759980),(737,1144053405721010302),(741,257522660594051107315461201958),(742,869294244891959449),(748,106390158035981836896362528),(749,125907840114851),(750,869294245496037524),(755,1648386740300103726),(760,1148547113099509926),(775,7121204404911619604625),(783,2211045117290069552543043246432293),(792,14130669884555758592073),(793,1040457421494329478),(795,1720444885033402462),(814,8449581673792694198425),(815,2028404381750012634529708617285636),(816,4612140932570844381229),(817,14647012050793696116740),(818,53171270007002193323556708665327460358),(820,14794766178158820032578),(821,14610172612439680614406),(822,15089733908562725355524),(823,15089787958356128956422),(824,20871389216),(826,3481897),(827,3514653),(828,3547417),(829,3210026233041166532633),(832,14462598659850004201478),(835,16711630906),(836,39216140836325772330354567397378334854),(837,3481959),(839,163418362088262686699541282820),(840,3252501),(842,292763116193030185),(843,3252503),(844,252561531298705554139634515972),(847,3449113),(848,1121522212907851940),(849,3514649),(850,5152197557981082816339049771278437),(854,3501383072076922303766703468594704344324210706),(855,3416349),(856,6899906537417474179206),(857,3547421),(858,3514711),(859,106115221594269),(860,3416379),(861,170427993727014),(862,1338772745269375909803418336673796),(868,29058670624),(869,209461327536169),(870,3547433),(871,76773578762594728556044414),(874,26598766324441800062976008),(876,3481901),(877,3547437),(878,193133457167108237248782532614),(883,70125113957525223174881433),(884,1121499673590669460),(888,3383607),(890,3449143),(892,11474446824332237398038),(893,3547447),(894,3383611),(895,3449161),(896,3547451),(897,89464348029142592689324040),(901,2941249),(903,3547457),(904,14499618272979467206722),(905,22972247214591635689095172),(906,3252549),(907,3252551),(908,139654688407705),(911,3252569),(913,139648849444990),(915,33551602663466231138893870),(916,14610298737421724516418),(917,262472305979671133941301526556),(919,14351864145614343290884),(922,37783433354953237272592409),(928,138549337817212),(937,2892105),(938,3514721),(939,7527136376017900625984),(942,3416421),(943,3449189),(944,309521885859327508243240263716),(946,3383655),(948,6490999984793565941812966862430238),(949,89464237222583958203867144),(952,1396172513293557801),(954,170427993726998),(956,63639366473738049954723609782111248390),(957,14647012061241271173124),(958,563017030208028722),(959,229256362475570),(961,71333744660765917970653324),(962,463901001746030628),(964,58337681405925716353351833),(965,58337570702943275355152518),(967,37782916796574630708518941),(973,3137845),(981,1148547663124029610),(983,1116996073963298985),(984,193133457093303246005679030278),(985,13134568225872583958569),(986,6789226070776797757576),(987,9150427333206057779228),(990,1481732661755559958),(994,1121522213444591750),(996,1148547113166889158),(999,4686036000205347069993),(1006,188574767759411),(1029,309521886043776935682948923472),(1031,1121499123700441241),(1034,71333560125763489614766213),(1053,1544804499565846615),(1063,1396172513025007638),(1076,58337681405931214381228185),(1084,102816485245085),(1089,106115490029721),(1099,1121523864054440089),(1100,11806353092075116109849),(1101,3800421132487614603289),(1102,572008833682432038),(1103,14020912673430744506413),(1105,1523770),(1133,6936804533563640979589),(1138,869299193969451174),(1140,15237406969484752117785),(1144,1121523865061089449),(1146,139102986404013),(1150,1117013666484420652),(1172,106389051204313617468227613),(1173,124830151204862004619075639),(1174,99517145063558),(1177,1121515067961417897),(1178,8523224525002375504008),(1179,584365431650461100515561529484),(1180,3416373),(1181,210015244755038),(1182,208915598770235),(1183,3449141),(1184,2150158270771006118228631549427716),(1185,169328482099220),(1186,15906472109),(1187,169328750534692),(1188,3481957),(1190,2629943),(1191,12618009845614873600070),(1192,136351589900328),(1193,15369543787),(1194,3416445),(1196,11843224044081382588428),(1197,25569009696),(1198,169328750534676),(1199,3121461),(1200,175928370536473),(1201,1387164214124494889),(1202,8560118005452541993105),(1205,136904567005348),(1206,905318643394617489),(1208,1387137825644060713),(1209,1116985073611890761),(1212,10330793722806957973526),(1213,227057339220018),(1215,101167217803417),(1217,208923115102330),(1218,1387141124380196884),(1219,3547445),(1221,125906229436550),(1223,1441205211434975257),(1224,3449175),(1227,136351589965989),(1230,905324691513983121),(1231,3383679),(1233,129757741351045),(1234,1121526064956645539),(1237,228702781046816),(1238,37783433305411993916342304),(1239,136904768422041),(1240,136904768397465),(1241,4612172457769041264672),(1242,127558718529700),(1244,2150158270771006118235229424582662),(1246,1031427680908771462),(1247,1116996073829015700),(1249,136354273919004),(1250,101716973527080),(1251,833265447134036008),(1252,105563988983872),(1253,129757943210185),(1255,65288783422205408773832849),(1256,127558718398628),(1257,125907571646628),(1258,125907571679401),(1259,2629941),(1260,60755311661705892692476038),(1261,97318120980524),(1262,16644325508),(1263,3416365),(1264,314467903397406381426143141917),(1265,85838345315523856779345932),(1267,99517413490845),(1269,846777897163497635),(1270,4706083584322330994628697533776004),(1271,1387138925357015081),(1273,1387137825308483604),(1274,56826413396899792099238028),(1275,828762948092846230),(1279,869299743993495686),(1280,136904768561336),(1281,1607853794636169308),(1283,208915598639163),(1284,1711437685778587693),(1285,828761848581095558),(1286,2398315446753187594260),(1290,846776247359135892),(1291,1139510223138218132),(1292,89464347903039054343880729),(1293,1582191373794443236556237485244420),(1295,7010586999660439797894),(1296,129757741654212),(1297,8560118009301034098824),(1298,15839568073),(1299,3137917),(1300,136902688047273),(1301,828761848581169286),(1302,1031445275444060308),(1303,4612235514213554298921),(1304,1148521271623278762),(1305,1148520721666203798),(1306,62870636635070971071570060),(1307,1720444884831969367),(1308,855784545856987286),(1309,74960189997141789355679880),(1311,4501469480275778355241),(1312,1414197357163503642),(1314,2398315445104255696916),(1315,208915598639155),(1316,1117018063993380901),(1317,4538367472023697268772),(1319,1414200105942532138),(1321,208915733127276),(1322,1744450650320982405170890815881220),(1324,129208187396292),(1326,129208187412646),(1327,8523265057397478129798),(1328,129208187412678),(1329,127558718136453),(1330,127008962584740),(1331,797232802361991302),(1333,208915598770275),(1335,170427993702407),(1336,563009331411771440),(1337,1143983578275848215),(1339,1387141124380270633),(1341,71334187369106840803901597),(1342,11842953824254979899400),(1343,84628386370159656615223316),(1344,1414224299426275378),(1345,175926222757913),(1347,31434469602905265302405128),(1350,3449129),(1351,1040435979876753577),(1353,103366442524825),(1354,26598323548540835505274888),(1355,869292046472691846),(1356,13208332683068834390054),(1357,1396163716932059161),(1358,828762948092846232),(1360,842272647731642501),(1362,169328482099236),(1363,37783433354957087979618340),(1364,37782916828106975730884644),(1365,2398315447853504561184),(1366,812120101421584147896101838865),(1367,1013420430231576724),(1368,869299743725060230),(1369,11438125309278466531353),(1370,210022760964218),(1371,17047724158),(1372,1396146124611698710),(1373,572025878662881309),(1374,26598323611591230288461832),(1375,65804513703886879115604305705980600326),(1378,7416460407477615337608),(1379,208915733127260),(1380,6288121436927327965241196398657558),(1381,2576128491667288936085706539925510),(1383,1058450378654703789),(1384,1058450378587480221),(1386,14647313809561989824518),(1387,1058441031329284259),(1388,855787295844180131),(1389,1715938532197285914),(1390,8671001142324062691491),(1391,89464348038150891455676424),(1392,3137851),(1395,170428262178838),(1396,89464347821972611783745544),(1397,1616840650576674838),(1398,6287740115727451741438544630120452),(1399,106179065807071620372715647736749119029252),(1400,175926222889001),(1401,2150098839976533167854894152990724),(1402,2251510887994791519974630409420804),(1403,846777897163530403),(1405,169328347611155),(1406,55616971036922052972101768),(1409,2576128492272046993798200480104454),(1410,13208332683067894841382),(1411,628940037776913478527738871934),(1412,13208332683067693391913),(1415,38387896273766103391068230),(1416,4612122917624928198726),(1417,1121499673590669476),(1418,1121523865061089461),(1420,1720444883154165819),(1423,101167352037528),(1425,128656552132660),(1430,1022608598670229541841816715351),(1431,20737171488),(1433,20737171504),(1434,292766414929133588),(1435,128656552230976),(1436,136902688039081),(1437,1117002661502328841),(1438,614084757342382404476081512601),(1440,170432557146134),(1441,74960042418685043517161492),(1442,227057338966066),(1443,210015244730447),(1445,1720444880603570199),(1446,175926222905385),(1447,175926222774297),(1449,1585320401054588960),(1450,869298094457921684),(1451,1261056276323049479),(1454,175928370536477),(1455,13134568226422339739683),(1457,1139531664890232896),(1459,129758144053359),(1460,10920940892388331905032),(1461,89464348029139843910148101),(1463,1860035030454681622),(1464,564532698138107373520033136656),(1465,427414925790639929659021419506189495140375),(1467,1441187617638129681),(1468,554629177676250378731163729936),(1471,1071984270166646947),(1472,1071983718397567139),(1474,208915598762085),(1475,33551602663466231138893873),(1478,1346637318593495086),(1479,12986944727638819987479),(1480,210021687222397),(1482,75262716644993219815514176),(1484,4685909891718796730393),(1485,1121496924677243028),(1486,980563363679120083354257047618),(1487,136351589933221),(1489,107599010100150317097525289),(1490,169882935853115),(1491,49186486619650446055040655561557450760),(1493,209460522270756),(1494,14093884496544365551703),(1497,842272647731773593),(1498,824258248618221716),(1499,14499438109751106387972),(1500,1764762774112797123438590556241924),(1502,176479871082532),(1505,84628054184646193965113349),(1507,11363649242107861958661),(1508,8707854107422362206348),(1509,1121499123700572329),(1510,176480005865580),(1511,175928370536479),(1513,255037713387289228518418022425),(1514,125905692565638),(1515,255046177048825342514161827862),(1518,84628386433217747979804692),(1519,824258248953847960),(1520,1044961021121700003),(1521,169882734575666),(1522,463926290647785513),(1523,38387453524891685003911241),(1524,1387164214258737193),(1526,176475307679766),(1527,1860038329056813126),(1528,783714856385847430),(1529,84628386370166254490329113),(1530,129757943210201),(1532,12618009847264073670681),(1535,1441205211434917905),(1536,982954919263072627079889969158),(1538,106390084249006641569308697),(1539,869295345544568996),(1540,572025879401078816),(1541,136904567193764),(1546,4686035998008270135321),(1550,15385147560757058314260),(1553,63144577091456966753701091441725644806),(1555,419240837358325359305714266051415610802180),(1556,119988322805688494725439494),(1557,119997251088368065554096134),(1559,2150175607069896720337866078683142),(1560,29319919527920164951162950),(1562,136904701575352),(1565,208915598630941),(1566,208915598680155),(1568,118757188673605),(1569,74961960934116309865906220),(1571,16711491737),(1574,1711436585126076507),(1575,990910678431932569),(1577,208915598762029),(1582,869290396399935622),(1583,7564011842069960360093),(1585,107598382910851808959569961),(1587,982954919004746136508650536964),(1588,107605761608481292780216356),(1591,140203303690406),(1594,84628386370159656816549908),(1595,1121523315305275561),(1596,108312969625734),(1597,127006882062505),(1600,12618144956902229598230),(1604,84628054328772927114387461),(1608,16710893632),(1610,136900070375488),(1612,136902083592256),(1613,16711139392),(1614,16711123008),(1617,1144013822497169534),(1620,70126146975193350909526149),(1621,1720444884832018479),(1623,68626101276831692108021158116906950720),(1624,8560118007651766509701),(1625,8560118009301034123397),(1626,304564685535939171768556896278),(1629,99516675170438),(1631,11363649242107862163476),(1636,980563363679120080605477978178),(1638,106389051208817216156344337),(1639,842274297670394025),(1640,74961960934116310134366374),(1641,1860122994069479483),(1642,136350314766485),(1643,136354811158693),(1644,136345952133193),(1645,139653681873022),(1646,107598235323386771469148165),(1648,292764215905927200),(1649,65803925462006429344747210160036397088),(1651,828761848581095557),(1655,69520245237368733807599784),(1657,16644915404),(1659,129208119943341),(1668,1711436584656314445),(1669,93546062451159088094922321490890741448934485527674884),(1671,129208187396260),(1672,12953501750),(1673,869296445123371062),(1674,13540261456164526620678),(1675,84628386437713650757320721),(1677,980486294067751773994257760301),(1679,38388006913675606127575060),(1682,118761014403205),(1683,1878069770264682516),(1684,136904499511396),(1685,17114792032),(1686,16644030560),(1687,3726535067105235435561),(1689,1720444885033295959),(1690,99517413482653),(1691,846773498580123788),(1692,4686035998007800373273),(1696,15705350341),(1697,136904768544952),(1699,11437229051169768382483),(1700,9371977408877949911166),(1702,972890232608497812),(1703,1121502422705283236),(1706,90673421260580225223573545),(1707,4612172460517820334109),(1709,238048227270692),(1710,846777347407683748),(1713,139654687867004),(1715,1040432681274597528),(1716,37782916828106973113630756),(1717,9150557942545605042333),(1718,110514140364934),(1723,136904768413849),(1730,1116981778567078037),(1731,4685896368824883904544),(1733,16644940005),(1734,16644939820),(1735,129757741424773),(1737,99139628415845147576156228),(1738,9298028311789867204636),(1739,815246651384152198),(1740,8560226109437932511365),(1743,136354811256997),(1747,4685909891719199416349),(1750,1116992224263086229),(1752,55617340003333672759754888),(1758,1720513604644356193),(1760,1441187617906696224),(1762,38388006895680451890389021),(1764,8264956591673263276128),(1766,139102986281117),(1770,139103590645948),(1773,14563876950),(1775,12617969311017995509779),(1778,6862760805904782204960),(1782,1878070871991263261),(1784,1876169),(1786,1139513522411446436),(1787,16980418761),(1789,1031443075883933894),(1790,13134644787066249257001),(1793,21104029974469940051260169932947824646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2772070cb9f10f1 0xd1c50580d917be 0x1f745fc42158faa 0x3a410cc6f91536) (w 0x13fc00f87af1116 0x228c6d3881e851b 0x243c14683950756 0x241425b800103ae)) (q (w 0x1bc01688dd003e 0x207c0fa801a851b 0x1f4c1cc839b10b2 0x361a179c4b711e6) (w 0x76400d43dd83ea 0xbac27789c308ba 0xbcc1ee885911fa 0x23cc3e980010c46))) (q (q (w 0x1bc48b88dd096e 0x7c0cd828d10e6 0x24140eb890f09fe 0x243c0cd8de5005a) (w 0xb4482801f03ae 0x1be5f786e48037 0x2d0c20989e11239 0x207c25780bd1116)) (q (w 0xe541cc839b10e6 0x23cc3e988cb0002 0x237448284b704d2 0x243c00f819b0036) (w 0x2d72146c02d03ae 0x146c3ac82f38e1e 0xa346ea84d91386 0x75c487819b09fe)))) (q (q (q (w 0x241425b80010c46 0x6c01688dd003e 0x504328890e8037 0x7c482801b1146) (w 0x2012000c02d0002 0x211200dc3930722 0x6e00d8807072e 0x14ec0ef82750615)) (q (w 0x16444e8402d87f2 0x77e0d88abe83af 0x228c181814715cd 0x1f3c4298391051b) (w 0x239c485888701d2 0xc2e00f88ff118a 0x18540518abb1009 0xfbe69c890087bb))) (q (q (w 0xf761c9839107b9 0x230c44284fb01e1 0x50460a8abb11c6 0x66c1f783dd1146) (w 0x2c5400f843b0616 0x432a85970986 0x228c6e2801a8617 0x21ac00f8141096a)) (q (w 0x21bc413886d0146 0x195400f86150616 0x223419a89068037 0x21d44888b150617) (w 0x195426185970036 0x2de200dc01f0002 0x294c5c284d50b6e 0x2d3c37e879306f2))))) (q (q (q (q (w 0x1b9449f8b77169a 0xbf40c3816b0386 0x214c40c83971146 0x242c0f783750216) (w 0x23fc3e588c511ce 0xdd630a801f1072 0x21447018397102d 0x34e447188c30f8e)) (q (w 0x28c0f7846d1146 0xf7600f819b0c2a 0xfba1f9c9d71b81 0x10ec00f837507ba) (w 0xdc4514375803e 0x6c32a837487bb 0x241c27f8d8686eb 0x246400f819b03de))) (q (q (w 0x6c1ba89111082 0x17ec2a1401b8caa 0x2c8a1bac3ff1bf6 0x2c542a183fd0b82) (w 0x100e1ff84c30b22 0xdd401d86330829 0x195400f840307da 0x4261801b0b22)) (q (w 0x1f2c46281de8807 0x1e644c3883911fe 0x18543c6899f168e 0x1e64387896103bf) (w 0x400f840309d6 0x59a201c01b0caa 0x100c00083ff0b22 0x524429401b8036)))) (q (q (q (w 0x3a41468bcb0726 0x2314473890b110e 0x52600f865511fe 0xf6c04684b504d5) (w 0x19540a4819b07de 0x167426188f1003e 0xb12046c0010036 0x52647f88c511ce)) (q (w 0x34e43e382ad1109 0x2341f6814907de 0x130c478801f0caa 0x236000801b0b3a) (w 0x5243cc819b0d91 0x23449983ed09d6 0x130c478801f0caa 0x236000801b0b3a))) (q (q (w 0x244426188f10615 0x7c00d859d011a 0x2c5200dc6550002 0x193c00d408d8b2e) (w 0x26f406c805e8037 0x10e421a8035014a 0x48a01ac59107fe 0x67c4aa83311876)) (q (w 0x1c1c2db85b10de2 0x6341ec8c090e0a 0xec319412381d2 0x221c69c88848077) (w 0x103c5844167803e 0x1c142f085b70eca 0x30544b08dbd1812 0x23fc48187790336)))))) (q (q (q (q (q (w 0x7c47188c30f8e 0x294a0cfc001082e 0x1c143d08b850496 0x1bcc37886f512aa) (w 0x1f2c462890d109e 0x59c0cf80e9066a 0xfbc485419f803e 0x7c21d819f0497)) (q (w 0x9ae1858910833f 0x105401a801f033e 0x23400f801b01f6 0x6e00084c30caa) (w 0xa3469a8dc910f1 0x48c3e7881910a6 0x2314473890b01d2 0x365a01ac01f11fe))) (q (q (w 0x177c69a88790072 0x3c46de88171146 0x214427d87791576 0x305447188c30f8e) (w 0x66c19a83ef0146 0x153400f8167006a 0xec1ba40358c2a 0x7c01a843a8073)) (q (w 0x161401c801f04d6 0x130c32a808d0036 0x7c400f401b8002 0x238c4618452806b) (w 0x261c0b240399a72 0x24ec6c387a70e1e 0x2b1c2db872b09a6 0x239c0ef8a53170a)))) (q (q (q (w 0x7bc08587cb118a 0x92c00f81ef0072 0x195400d801f006a 0xd632a801f0876) (w 0x29402f801d13a1 0x761ff8439086a 0x17442fd8b810435 0x29942a1836d0be6)) (q (w 0xffc00e84151a86 0xd401cc4c30b22 0x7c07d80010036 0xe40c8403587a6) (w 0xf4c00f80fb0002 0x2444420801b10ea 0x6e3278655006a 0xd626185910039))) (q (q (w 0xe600d8b390001 0x6a01dc4ff0431 0x6e00084c31266 0x223442f88810811) (w 0x524436408d910e 0x11cc60a40a59222 0x5e2078c2bf0812 0x241c43a80e9096a)) (q (w 0x6c052808d01e2 0x193c01c801f0caa 0x3a425a803a8037 0xe9c3db89be8073) (w 0x277201dc81f10b2 0x99406c808d846e 0x2962cd82eb064a 0x13dc40f849101f1))))) (q (q (q (q (w 0x138c49d8181031a 0x7c504878d133e 0x6c4918001097a 0x32ec4cb852281e3) (w 0x180421e40f98faa 0xbc4153805f00f2 0x1624002820104f6 0x294c24885af01f2)) (q (w 0x4fc1ec870712aa 0xe4401d83ad0f5e 0x425e801f01f6 0x6c07888591246) (w 0x149c655802c800b 0x15b42c08b6b123a 0x18543e98001082e 0x1d74382899f0dfa))) (q (q (w 0x1ca438a8709151a 0x2e1461d84490da6 0x2b1c27388cb11e6 0x7c541870712aa) (w 0xb201dc01b1246 0x149c2b88cab16d6 0x18543e98001082e 0x1d74382899f0dfa)) (q (w 0x1ca438a8709151a 0x2e1461d84490da6 0x2b1c27388cb11e6 0x7c541870712aa) (w 0x33ca02fc01b1246 0xa5414d848b0b5a 0x16bc248803b0c06 0x177c383895514a6)))) (q (q (q (w 0x2a0c382899f0c72 0x228c00f83a7103e 0x18540788859000a 0xee000801b1246) (w 0x2d2c01f80bb0201 0x149c2b8866f005a 0xec1588b8705ae 0x6ac38a86d30c72)) (q (w 0x2e1427387290892 0x255434f8ac71876 0x1c2437e899f0eba 0x63454187050e0e) (w 0x105c00f83a7103e 0x185447987d31196 0x216400288a30002 0xee00d892301e2))) (q (q (w 0x24097830915a9 0x2e0415a837b06ee 0x1f543e9891d0e4e 0x232c47987290bbe) (w 0x2b2c25d8bc2807f 0x17c49d802d05ae 0xfc29385711956 0x112438a871f0da6)) (q (w 0x30ec5c284e70e52 0x255434f8639158e 0x1c2437e899f0eba 0x63454187050e0e) (w 0x1f4c4658417003e 0x4287861511e6 0x248c07880051146 0x216401d83cf0036))))))) (q (q (q (q (q (q (w 0x292002c01b01e2 0x1441f8347040e 0x245c07888590002 0x265c19040058036) (w 0x974451402d8722 0xf4c1238371005a 0x23cc465801f01f6 0x3c442c850f1246)) (q (w 0x180a016c01b1116 0x166c175899f156a 0xf642d787050922 0x279c40f818d1812) (w 0x14016883f040e 0x185400f80f110b2 0x6c49189170002 0x33540da83b2800b))) (q (q (w 0x1f546b5829d0782 0x2e44292402d89da 0x11b43728181133e 0x13b401688a3030e) (w 0x2924085881f0922 0x3f442c8001097a 0x245c491800510e6 0x7c46587d311e6)) (q (w 0xbf40f1403b8036 0x207c01688a302d6 0x12f430a803b02b6 0x21cc07e88590002) (w 0x23cc48b8923000a 0x6c00f88cb0fa6 0x33546b68aae805b 0x1ec201dc7d5053a)))) (q (q (q (w 0xf5c5a786bb032e 0x228c0b5814707b2 0x8d40c1881f0076 0x2164016888b05f6) (w 0x245c002887301fa 0x1f4c4658001003e 0x143c00d892311e6 0x294c2d78a20800b)) (q (w 0x141ff801b1246 0x367c532402d8002 0x12f42488dfb082a 0xee00d80050002) (w 0xf5c0ec82b102d9 0x261c2a3863907b2 0x1e642c6899f0e1e 0x1f4c465802d0f1a))) (q (q (w 0xffc491861511e6 0x6c00f8001000a 0x1401d8872800b 0x34cc48240058036) (w 0xee1038370805b 0xb201fc0391209 0x14041402d933e 0x1600d8923003e)) (q (w 0x1202fc0e91209 0x50448240798ca2 0x7c1ca80839146 0x29600d890f000a) (w 0x2414078c4b50bb1 0x1c343aa823f09b2 0x1ebc41f82d107be 0x7c0c68005014a))))) (q (q (q (q (w 0x4ea052c01b121e 0x13bc041885904fe 0x29442c83a911ea 0x243c00f813f000a) (w 0x7d408540838036 0x141cc8859014b 0x63405e8b351146 0x1e40418873003e)) (q (w 0x7a07cc01b122e 0x1e40418873014a 0x1172052c01b122e 0xf0c08582df03b2) (w 0x216447e84ef159e 0x2cd445180f9014a 0x1e40418873017a 0x188c3ea801f031a))) (q (q (w 0x14f2041c01b000a 0x7d423640a58c12 0xeac1cd88731146 0x243c00f819b000a) (w 0x207c48b823f0036 0x1431180831386 0x216207cc01b00f2 0x207c4e180f91b9a)) (q (w 0x14311801b0106 0x600080051bee 0x1638286f10465 0x7c03c803f121d) (w 0x600d80011116 0x293a00dc11b0cc5 0x23da00fc30904e6 0x18ba03ccb470c2a)))) (q (q (q (w 0x34c15d40838b7a 0xc9c01d832281a7 0x3e665183208077 0x18a207ec2071ab9) (w 0xf1419d410192b6 0x48e02d84368237 0x2da412d822d1771 0x144104802a8283)) (q (w 0x51e160854880a3 0xf620a4c1f718cd 0x1914695415b97da 0x1600283d882cb) (w 0x78455281f3184d 0x7d414b4167954a 0x20fa0b6c5b902d7 0x66c00240e181c2))) (q (q (w 0x1607088a30606 0x94c4a084e11365 0x198c3368b9d0c32 0x314c0f081f3016e) (w 0x24e44aa8aa51286 0x3860cd898f0e0e 0x394383893902cd 0xb34338832d07b2)) (q (w 0x21cc17d80e105aa 0x21644458923000a 0x66c3e988f31196 0x6a002c64502ca) (w 0x1ca4070c311016e 0x136c303861701cb 0x1cd4007893909c2 0x3920b3c7071366)))))) (q (q (q (q (q (w 0x18a4317860709c2 0x5e630c80e598a6 0x120c1c1f51549 0xd1c51540058c86) (w 0x107402641918faa 0x1d5425681070a3e 0x1e643cb82230cf2 0x18a2026c4b50f1a)) (q (w 0x140433e804d02f2 0x7845dc8c270e5e 0xc4418780bf016e 0x66c3038100809b) (w 0x5e4597804c82f3 0x1360cd82d5059a 0x66c0268167131d 0x136c4d6404d896a))) (q (q (w 0xc3c61586070e52 0xa1c6178b2f0336 0x12d40cd82d5059a 0x3820b3c5bd0b6a) (w 0x18645ce40e18ef6 0x255407081798e52 0x263c00787071272 0x1342da85bd02ce)) (q (w 0x21cc0cd8905096a 0x23cc46589230322 0x2164695883f0fa6 0x2dbc3ad4005800a) (w 0x191432180048323 0x25545a08628800b 0xf6438287070de2 0x67e1798798832f)))) (q (q (q (w 0x6d669584e50c5e 0x6d42d7858f0a89 0x77e40f8923041e 0x24fc0f0c70916b9) (w 0x2f40f8c94303c7 0x222c0ef88731a56 0x24120efc005103e 0x6d440f4219896a)) (q (w 0x245c42c85b9000a 0x190c322892303be 0x6d4322883e836b 0x281c4af895c836b) (w 0x349c0b389aa83bf 0x2f40c684e5009a 0x4166a08104809b 0x854439804d1a59))) (q (q (w 0x6d431a80fb1246 0x20fc46588f30fa6 0x2414002881f10b2 0x1322002c6450c86) (w 0x2f44a1404d833e 0x6d61e2822882cf 0x2bc26a80bf03f1 0x281c31481c90b4e)) (q (w 0xddc1bc895d128e 0x1c1c37e893912aa 0xbf430d83d90e0a 0x2f427282aa83f3) (w 0x72c1598af2842b 0x2ec317832b0b4e 0x2bc4f3881f09ca 0x186c181837906ee))))) (q (q (q (q (w 0xa1405a85231146 0x40a10dc8cb0fa6 0x86c48280e9096a 0x255434f864b121e) (w 0x1c1c38486f10dfa 0x248c10383d90e0a 0x17c0ad421b9116 0x20fc002821b10e6)) (q (w 0x66c696405f9116 0x29f202fc05f0c6a 0x37457e8a83007a 0x277411b89f702fa) (w 0x207c05a80d9031a 0xd1c10389e7064a 0x6d410a881e840f 0x243c0cd81f91146))) (q (q (w 0x17c10388730c96 0x1f4c00282851246 0x190c41f88cb11e6 0x251440a40058c8a) (w 0x127202fc20918be 0xb341eb41b58582 0x3840f98c2a83f3 0x11d468a85e681c3)) (q (w 0x86e1a38ce6840f 0x1814383875d0a79 0x7ac2dc80a31132 0x22442dc893c8453) (w 0x8ce45a88bb1096 0x22c211ac23715f9 0x1fac3aa818f01e2 0x13941f3800b0f2e)))) (q (q (q (w 0x3c645e8c910caa 0x22ac27f841b094d 0x23c40ab84b11162 0x21ec04c853d06aa) (w 0x1d7c0dd8aa50c12 0x1e643c98223130e 0x16e450481f50f1a 0x8fe2cc8a63116a)) (q (w 0x2cda125c5751745 0x96e2a185c10b9e 0x314c5ce425d8b16 0xa1e06a89c884d7) (w 0xa2a146c6551171 0x1a403682710596 0x18b43cc86b30db6 0x22e2036c5b90c36))) (q (q (w 0x1394036428b993a 0x4ec4488b631176 0xa34459818f0936 0x2d43df88ad1152) (w 0x35c40680d10fd6 0x22d44e481c5105a 0x80418e81d31096 0x43c01389c9040a)) (q (w 0x7fc4e4406d83b2 0x8162c588b8821f 0xff44e585c1166d 0x18542894205840a) (w 0x24fc3c986e5133e 0x1bb43518c751932 0x1b443181d9062e 0x19544594295816a)))))))) (q (q (q (q (q (q (q (w 0xa5641687eb052a 0x22ac14a86450e31 0x22e432788bb040a 0x3272087c027021e) (w 0x27240fd884b1a3e 0x218c01380b503b2 0x43c45a8c9b00da 0x326c45c42059172)) (q (w 0xa2e311828a852b 0xa5e1bb82b50c71 0x66409a80b10349 0x9d4337837d008a) (w 0x11240d586ab0da6 0xa5c28184db0cd2 0x22ca022c61505fa 0x116c02240b1851a))) (q (q (w 0x2c45638b85011e 0x24fc37e899f0f26 0x1fac44889850dca 0x22a409f80cb053a) (w 0x20b405a87bf115a 0x11645d81c5050a 0x11406d828d00c5 0x87c14a86350516)) (q (w 0x9c0ec8205043a 0x1b4431810f116a 0x18e01380da808b 0x113a047c29d050d) (w 0x29418740b187f6 0x1e643c989870ebe 0xf7a052c5b91412 0x9e41db40db832a)))) (q (q (q (w 0xa92087c39718ba 0x6ea09ac27f05ba 0x125c2df41a585fa 0x816314862b08b6) (w 0x8762e085cf089d 0x326a143c4ff0959 0xa2e32a800b0c6a 0x1e32146c0391161)) (q (w 0x2645048527195e 0x212c64d861509fe 0x7442ba89c90426 0x262c58f882d116a) (w 0x130c50588b31156 0xd2c14587c1097e 0x18342588b9b03b2 0x1e344cf8d328133))) (q (q (w 0x1142508c0a852b 0x11404c88b0808b 0xd2c2c58613193a 0x282414a88b0808b) (w 0x324464e8045116a 0x193c1d7884b1936 0x22c45cc887a808b 0xa2c3f580450133)) (q (w 0x1164488c9b1922 0x1faa145c0991121 0x324432a800b0132 0xa6e4488c9b0c8a) (w 0xd5454e823f1391 0x2c4c03686e8847f 0x3ec11f886300db 0x345c05b80f2847f))))) (q (q (q (q (w 0x22ac25c8c750c76 0x1a5c4dc819909d6 0xa5c119826b18a6 0x267c35187930a06) (w 0x24fc27084db0dfa 0xbf40e186e50dda 0x1b443181e714ee 0x22b4454823f105a)) (q (w 0x327430a8c910f7e 0x193c448884b1936 0x11614d8329008a 0x972036c2951411) (w 0x2d9a079c58b039a 0x2c3c4e485c10502 0x162c12d84071a82 0x8ce0c78114839b))) (q (q (w 0x3cc45b840d0399 0x9a427f806d116a 0x327430a88ab1162 0x11464d8c911096) (w 0x1954322800b0fd6 0x3ce1ff825c808b 0x1e4c3af87b3195d 0x22d42dc8a090f1a)) (q (w 0x165c30a84ff01e6 0x22c426183d1105a 0x32444258c9d008a 0x12d445840459936) (w 0x3244022800b0fd6 0x6ea022c6550c8a 0xa3443d40f392be 0x1fac64d8c91008a)))) (q (q (q (w 0x11632a86450016 0x171415282f10d61 0x7363e08b370eae 0x184423580f702dd) (w 0x34942eb816102be 0x1d40e6840509e2 0xa741cb808f1392 0x1c0a047c6450016)) (q (w 0x25ac5f788b50d8a 0x7442b9840d0096 0x2c7c45b882d044a 0x1fac4e48d67153a) (w 0x2fc63340f79162 0x1e344ae830f1992 0x22d20b7c2fd0dca 0x7360ec81ef12d6))) (q (q (w 0x2eb42df85270e4d 0x294c4bd88b10b4a 0x1bf44cf8793052e 0x138426d86e5127e) (w 0x20b40e681c3061e 0x185445688a9048a 0x23c44882fd050a 0x326c0228b9510c6)) (q (w 0x8fe64e86551922 0x2cb45d68551116d 0x88c4cf897b094e 0xbf430a830f0dca) (w 0x38c0b7424589fe 0x8942068bd717de 0x95c65988b5116e 0x73441689db14c6)))))) (q (q (q (q (q (w 0x13fc07b824503b2 0x183426188b11156 0x224411f84b10c22 0x22a45ca8863011e) (w 0x1fac30a87bf115a 0x11414286450016 0x327432a8c911936 0x23c078880c811f)) (q (w 0x350a047c645193a 0x162c4ea803506da 0x22dc28b8c34806b 0xdb46a188b11136) (w 0x2c3f5887b105a 0x269419e40f79156 0x162c2e8803501ee 0xc34322800b0f82))) (q (q (w 0xe5c02f89c8806b 0x276c078880d053a 0x1141428645193a 0x267c077863a80bf) (w 0x17c4168be90dca 0x1fac30a80991122 0x22d443d86450016 0x326c022808f006a)) (q (w 0xd664e86551922 0xe4469a80d31391 0x17c1c8815280bf 0x272406c82ba80bf) (w 0x218c145839100be 0x11464d8c91006a 0x191400587eb011e 0x15cc50c400b8caa)))) (q (q (q (w 0x129c2888428806b 0x2f72022c7370e3a 0x188431c405f817a 0x6fc3048aa6811f) (w 0x2c45c40999ad2 0x3be002890881a7 0x18e405681c715e9 0x4c573844d149e)) (q (w 0x2bc57940f1852e 0xde431c85a90392 0x3de14b8013149e 0x1be0fa806f0629) (w 0x54e6998ded0f3d 0x2bba0b7c5b91405 0xde4527812d025e 0x5bc6fe412f8c42))) (q (q (w 0x76c0f4894082df 0x7266ef868e837f 0x1a620e6c0b715f5 0x38e25484a701c6) (w 0x18a211fc1491855 0x24820a2c62b028a 0x1d40b442458c8a 0x95e5c6827482d3)) (q (w 0x22da122c0010489 0x91648e82450cae 0x96e2dc82d11365 0x10212ec93f08ed) (w 0x9aa13ac4b90096 0x534152426b81c2 0x43e62e810f04f2 0xc5a140c0531951))))) (q (q (q (q (w 0x52439442859852 0xa36262865c8517 0x29207bc62101ed 0x14c43bf40a583ea) (w 0xa6e05f8bc6852b 0x912155c04b15bd 0x15dc12242ad8afe 0xace49a82448563)) (q (w 0x91215ac5ed0489 0x159c12242bb8ac2 0xb062b58244857f 0x912121c54d0485) (w 0x161c12242c58af6 0xb7e2c1824485bb 0x912178c5790489 0x17a4122423b8476))) (q (q (w 0x8f611e824485e7 0x912184ca650489 0x1eac122430b8f92 0xc765bf82448623) (w 0x912190cb810489 0x25c122432d94be 0xcc652e8244812f 0x91219accf70489)) (q (w 0x31dc122426184c2 0xaf62a682bc8677 0x91219ec5f10489 0xb84122436d951e) (w 0xdc62a68cee85c3 0x9121bacc7b0489 0x2984122437b8826 0xe56495824486fb)))) (q (q (q (w 0x1c8a122cc6f0489 0xc64a86450002 0x9aa001c7d5000e 0xc00440078c2a) (w 0x166c24981228013 0x18640f28d0a8247 0x18ac317830f0536 0x2e140e6889f148e)) (q (w 0xe66688887a8537 0xae2017c02f14a9 0xa4c04842b9880a 0x119c154893704f2) (w 0x1d409c814f152e 0xc1cb845f08ca 0x2460018090829f 0x1ac2149c00313fd))) (q (q (w 0xc172439b8006 0xeb60018a1e85cb 0x1e2a1d7c0031561 0xc54b43b38006) (w 0xb8e00182e2876f 0x2f52196c0030659 0xc62e43c18006 0xf6e001892c879f)) (q (w 0x1a221f6c00314cd 0xc1e643ef8006 0xff600187c4879b 0x69a201c0031975) (w 0xc17041a78006 0x10260018a0a85c3 0x2762207c0031379 0xc03044138006))))))) (q (q (q (q (q (q (w 0x10560018c7880c3 0x262a20dc00317e1 0xc09a441d8006 0xe001810e826b) (w 0x4ea087c4ff0465 0xcfa09dc27b053a 0x178c58742338476 0x2ad418e441f8c42)) (q (w 0x109e32289128843 0xf32218c0f50121 0xd061b283e10682 0x10d61b68057075d) (w 0x69c0db83bb0759 0x15c1d783ac8777 0x7e00f812e875b 0x109a097c2c51395))) (q (q (w 0xb1632b88b30002 0x41a213c41d1369 0xd8c54944398d36 0xb16162890e8877) (w 0xa32223c3650dcd 0x117c21e428d823e 0xebc1b6444988c2 0xdb611d834d133a)) (q (w 0xcb2225c4c50879 0x344204444d836e 0xe2c191445386b6 0x6de0db89ce8647) (w 0xf2a22ec3470649 0x2b6c503445f80ae 0x5840ac84d90252 0x3c2230c2fd0c36)))) (q (q (q (w 0x1e3437886fd133e 0x186c50381df0386 0x10d415940f185fa 0x10d617483ca8567) (w 0x118e17482db0121 0xdc21f7c5f907dd 0xd6c46d4371878a 0x11a606c8aa088cf)) (q (w 0x16fa020c1ef0081 0x4e40af428b8516 0x2c1c00481c100ea 0x251a236c397053a) (w 0x2054004447d84ba 0x217414e839705d6 0x338a241c5af0b72 0x88c4aa874d18a6))) (q (q (w 0x39c28084ad0e6e 0x2c4412e80e10cd6 0xb3425c819b081a 0x23ec162890905aa) (w 0x39e46787db1002 0x9ac30c8d1b01c9 0x24e44aa80e118a6 0x39c4c7800f0e0e)) (q (w 0x66c46787db11f6 0x3e40082c50972 0x38624084e10a41 0x76442186a11235) (w 0x5e461581b1047e 0x233c3ed88fb058a 0x20040e6885d124a 0x39609b80d30002))))) (q (q (q (q (w 0x7641058bd31085 0x3945c2891b12d6 0x24e44aa875501c2 0x66c4c787070e1a) (w 0x3c42e82c50972 0x409b8801124a 0x85c6a440e781a6 0x24944b580d30002)) (q (w 0x26212ec0d30002 0x97448d856f0b62 0x409b800f10ba 0x16c408042cd81a6) (w 0x246a242c6170336 0xb340ec848512d6 0x2494007885d058a 0x34c00081371002))) (q (q (w 0x8560cd8214859b 0x73420689390089 0x333426d89411212 0x233c3ed88fb008e) (w 0x1160cd84b901c2 0x11e2ac870b12c1 0x2dc09980b30dd9 0x198c38881cd01be)) (q (w 0x1b7437086df0ef6 0x23ec070804505b2 0x12e40cd88cf0fb6 0xa6c27080e4808b) (w 0x1d643a7898712aa 0x7940fb8047008a 0x246c2b7852703de 0x23ec16281d912d6)))) (q (q (q (w 0x3c42e88cf0fb6 0x409b8801124a 0x11616680e701a6 0x854411848307b9) (w 0x200404c82c51086 0x11e09b80d30002 0x13c4235848f08d9 0x34dc014827f089e)) (q (w 0xe5c00480750d4a 0x208c45180b5053a 0x12c13a847d152a 0x149c04c85af008e) (w 0xb1425c819b0ade 0x4dc400800f10ba 0x39c16480d30002 0x217412e891b008a))) (q (q (w 0x34c0008137001e 0x34c00089251ac6 0x20040cd8196801f 0x34c0008137058a) (w 0x4dc000880114e6 0x15c404c404581a6 0x114447404783de 0x2494261884307a2)) (q (w 0x11c022c0d30002 0x3c470864f124e 0x2ce0698001124a 0xc1449c895501c9) (w 0x416281371002 0x16c42db85b901a6 0x193c49380b301bf 0x2ce0698001124a)))))) (q (q (q (q (q (w 0x29641b785cf19b5 0x165c059891b07fe 0x4492800f11c2 0x2adc493400f81a6) (w 0x8fa059c0d30002 0xbc408240e7839a 0x2e14072413399b6 0x1bcc49c89550376)) (q (w 0x223c17d80e9065e 0x114415f8375044a 0x2cc099891b19b6 0x2004492800f055a) (w 0x39609b80d30002 0x39413480df0089 0x2cc099891b048e 0x44848925001e))) (q (q (w 0x2d46a6404581a6 0xf40208a951046 0x130c058848d087a 0x87a020c1ef19b6) (w 0x1dc53d848f0572 0xb24236829d072e 0x2d445185af10ba 0x2640278a8709e2)) (q (w 0x15d44118a9508fa 0x10447082750096 0x12d4022884303de 0x246c66d819b1212) (w 0x200418680b30266 0x3c15682c5026e 0x1060698001124a 0x98448d81ef08f9)))) (q (q (q (w 0xdf419a88a304d2 0x1160008925055a 0x2554187860704d5 0x79c6e087071272) (w 0x1f6c47d804510ba 0x4400819b119e 0xcec670888e808b 0x89430880451086)) (q (w 0xab41be83311a86 0x66c00780b30082 0x34c0008801124a 0x111a007c2c5026e) (w 0x15cc08b404185ea 0x11cc238846f0096 0x23ec00088ac808b 0x13e47986470cb2))) (q (q (w 0x3a059c65711e5 0x2ce02780b30c8a 0x22b206fc04f0589 0x3960cd88fb0c92) (w 0x1d343d08b5300f2 0x13c16282231322 0x3a4119888080f3 0xb0c03c84ad01ba)) (q (w 0x11cc2388a0111c6 0x45e311804f05ba 0x10941f885f30a85 0x4ce025847108de) (w 0x1d4431b80e516a5 0x11d438d86ff133e 0x13e02782c508e6 0x3a04bc269012d))))) (q (q (q (q (w 0xb12007c6430ca2 0x12fc16240e5897a 0x6ee26082c4826f 0xb12119c6550589) (w 0x13b4162425d8cb6 0xa6e24a82c484d7 0xb120d4c1a90589 0x143c28541b98372)) (q (w 0xb0e287847a8573 0x13420dec50f0379 0x143c27a42c58a1e 0x70628781c0859b) (w 0x6da007c653001d 0x166c02041b786ca 0xace1b282b28083 0xaaa16cc0310d79))) (q (q (w 0xb3c2aa42ab8ae6 0xa5e310829685bb 0x23ea099c4b90265 0x22b447980010c82) (w 0x11c45f742f18ca6 0x55c479432f88e6 0x3a40898b528677 0xd2c45688810336)) (q (w 0x219c239847106ba 0x37c25a88f30166 0xcee471833b0227 0xcec3f8836302ad) (w 0xcee47980b310ce 0x15b408c8c411861 0x11bc26380d11362 0x2cc433847308e2)))) (q (q (q (w 0x234447184b311e6 0xab21aec0df0676 0x23cc2cc8833008a 0xcec46888e30966) (w 0xdbe1ae87f101be 0x3fc5a9832f0e99 0x23dc027846f0852 0xd743f88079095a)) (q (w 0x238c25988f305e2 0x11c406f833b11a2 0x15bc47540ff88e6 0x219c47b81170456) (w 0x12b407488810166 0x12cc47982f100f2 0x1fc4239847101be 0x4cc15d407991c6))) (q (q (w 0x20cc022857516e2 0xdbc02780ff00f2 0x12cc1ae87f10226 0x1fc03e88e304d2) (w 0x1114221843f0102 0x23cc06f82f111ee 0x90a022c33b11a2 0x11450d404f83a2)) (q (w 0x1f6022872880f3 0x19ba03fc0450d01 0x1140d54081808a 0x37e02287108167) (w 0x26e207fc0450b7d 0x1145764113808a 0x4ce02286ac822f 0x309a0d5c04516e5))))))))) (q (q (q (q (q (q (q (q (w 0x1145ce422b808a 0xbc60228c228487 0x154a197c0451991 0x11430f433b808a) (w 0xdbe022866486bb 0x250216ec04505b9 0x1141294375808a 0x506022814084a7)) (q (w 0x8120dfc045037d 0x1140034205808a 0x5160228144800f 0xa2a00fc045003d) (w 0x1140bc428b808a 0xfe438a807c808b 0xab46fe884282f3 0x1e4c3af89b10b32))) (q (q (w 0x16e430d862907a3 0x18ba1eec64f124e 0x203c41184e507a2 0xf7449388a70b72) (w 0xf4648d82330c9e 0xf7609380590659 0x1096068841d0649 0x17042d681d30829)) (q (w 0x74e1798d0f14b2 0x14f20e1c4e50385 0x24fc4a4879314d6 0xdda214caa50dd6) (w 0x1e21aec35d0b4e 0x2ba40f482cb05a6 0x8bc02582ab006a 0x1e613482ba806b)))) (q (q (q (w 0xe020bdc17b0585 0x253457842ab8526 0x31c39142bb8ee2 0x5c00a8316818f) (w 0x1c143788ab2802b 0x10f66518df4802f 0x5e41180171505 0x3e2107c20f1a1d)) (q (w 0x229a1d0c3590742 0x3e421e83ab002e 0x20041d088bd111e 0xd84492401780d6) (w 0x22f200bc927002e 0x20040c6818f04ba 0xd8420440f980d6 0x3e441180d7124a))) (q (q (w 0xe86181867a81f3 0x1a7c08180b50811 0x238425b80f90e12 0x242407483611452) (w 0xeae0358801111e 0x2ec01e8bb71591 0x1a7c37a8103020e 0x18bc4948252807b)) (q (w 0x139401e87930ea2 0x20403f85990466 0x2d3c1ef82c905aa 0x208c42e83ab03f2) (w 0xe84453842d1796 0x238448484b701d2 0x1f6c49283611452 0x3e400b888f119e))))) (q (q (q (q (w 0x249200bc06b1002 0x5e00b88bd0cae 0x117406c8a9d0e45 0x328c00b834700d6) (w 0x3c2e18876802f 0x2ee0fa8098807b 0xe9c69a81690e45 0x208c1b186ce81f3)) (q (w 0x40e0cd81951002 0x1c8c1b182130649 0x8044bf40cd819a 0x3e2066c363019a) (w 0x20040c6882304d6 0x3360c08103019a 0x49a07cc4f119b5 0x16e405d4103834e))) (q (q (w 0x31a460080448177 0x24e43ae8955061e 0x2022083c0990b62 0x49a0fcc85f0d6e) (w 0x113a129c05d098a 0x71c55c42d588ca 0xeae07584a8838f 0x108e22b84550845)) (q (w 0xaca216c2111345 0x10b400442b385c2 0xce4088826285c3 0xb82216c3530682) (w 0x241454c89171306 0x2bac1e6826d0c1a 0x10345b7878d196a 0x9b42b6860d120a)))) (q (q (q (w 0x248a170c4b1079a 0x2374170843d8ca6 0x4441e6826d0c1a 0x8dc51c80dd01ea) (w 0xacc1a9842d044a 0x18342b4860e8223 0x98c1368237066e 0x4441d783e100ae)) (q (w 0x98a088c4c506a6 0x98e1a98341075a 0xd4c0db84310241 0x33c0044121834e) (w 0x8e40888121046e 0xebc19c40cf84c6 0x33c1a9825f00ae 0x4744fb85688223))) (q (q (w 0xd4c03281a70222 0x69c0888125098e 0xb62032c35300ca 0x155c2f1806f0602) (w 0x2f5c3ae868b19ba 0x15b439b873b0a4e 0x13fc1438859122e 0x7140fd81ff1446)) (q (w 0x2774492840d10e6 0x232c4828cd912a2 0x3741a98329048e 0x2d403280f5079a) (w 0x195c15980cf004e 0x9741a981270c9a 0x131c037c3ad0776 0x1d740b6843c8223)))))) (q (q (q (q (q (w 0x1034090c2870e6e 0x6ec123895110e6 0x12c44828cd7122e 0x1bc159806501ba) (w 0x444067820910b2 0x5b63268924824f 0x2492093c111024e 0x7ec42c864d0242)) (q (w 0x245c0dd812713ba 0x2544206887319ae 0x1bc2588111120a 0xacc123806501ba) (w 0x7440204065819e 0xd4c1dd82528083 0x15a2037c06511ba 0x19446e806f0082))) (q (q (w 0xbb2020c657019e 0x6ec09240238046 0x251c07b895c80cb 0x33e16d8db080df) (w 0xa0207bcddf070d 0x26bc48241118b1e 0x1664482412186a6 0xa6c05541218242)) (q (w 0x4c40968112824b 0x101c108802a824f 0x48c0148060825b 0x48e09588728053) (w 0x1c8a092c0710249 0xba409241318c8a 0xd4c04282350012 0x2ac1f88d92824b)))) (q (q (q (w 0x4344ee807100a2 0xd4c042823505d2 0x4c44ee40518962 0x24411a80cf0412) (w 0x4032835301ea 0x22032c353024a 0x24411a80cf0412 0xd4c03281b90352)) (q (w 0x84c100800880cb 0x2e6c1e8885d0157 0xb02086c3fd01a2 0x28ec1e5412584d2) (w 0x10cc1a44131846e 0xba40388cb1146a 0x449283cb06a6 0x1420d3c0411172))) (q (q (w 0x15a408e80dd0f7a 0x32c42b680530692 0x3364090840d06a6 0x24941e5805300ca) (w 0x237402088b90002 0xd4c1e58a3b0476 0x10445c8001124a 0x27740d389dd00a6)) (q (w 0xd4c22f813080a3 0x10445c8001124a 0xec2028c051023b 0xf2c03882830c86) (w 0x14c10480cf0836 0x15a421a821b06a6 0x10445c8001124a 0x1432028c051023a))))) (q (q (q (q (w 0x32c45eb84f70bea 0xf2c06e82250476 0x144519811b00ca 0x449283530242) (w 0x237402980411172 0x4b403883ca80a3 0x47400089250ad2 0x245c02980411172)) (q (w 0x1c4048405180a2 0x15a420081730056 0x8240678051098a 0xd4c08e89dd00a6) (w 0x23408d4051907e 0x22e4000892506a6 0x124c6cc40538082 0x103466c84aa80cb))) (q (q (w 0x1c654c876d0d6a 0x34b40388111122d 0xbdc08f802911ba 0x37407a82250476) (w 0x333c08d80530796 0x249409083531466 0xa602088b90002 0x15c17b8cd704d9)) (q (w 0x449283530796 0x14e2c780411172 0x24941a989650795 0x1c602088b90002) (w 0x23645c80011a59 0x6440b540cf8082 0x190c4914111881a 0x254409181110b72)))) (q (q (q (w 0xcfc02b80dd0f6a 0x14c48b88590796 0x48402880cf19b2 0x10445c8001124a) (w 0x73a02bc83f06a6 0x377c059866d04e6 0x337418a85bb0b66 0x149c0fa82fd02d6)) (q (w 0x1dbc4c3856f081a 0x1db435a87670eba 0x15a420441119532 0x444439811b86a6) (w 0x2a643b686b5129e 0x103402b8225046e 0x228c3e988cb19b2 0x484029891710b2))) (q (q (w 0x20fc02880cf0052 0x1c411b811a8053 0x20fc01488dd0b36 0x24403289ec80af) (w 0x1862cd82e300c2 0x15c03080850795 0x1742cd80710472 0x47c029802911ba)) (q (w 0x22e4000892506a6 0xa6028883f0082 0xa411d82df00e1 0x144924029907e) (w 0xdec11040418002 0x9946598a9d04d2 0x22e41a6836d05ea 0x8ec01487fd0082))))))) (q (q (q (q (q (q (w 0x992028c83f05be 0xd1c0be82e312a2 0x20fc16f823b00a2 0x22e41a68cd080a3) (w 0xb7c02882eb0082 0x20fc11d80290ffa 0x1ff402088b880a3 0x42422e40418052)) (q (w 0x20fc17a804080a7 0x20fc0148bde80af 0x14e4a8883f00a6 0x2492030c4b504b9) (w 0x18da032c3bf00da 0x88c4cf84ad0a9e 0x13fc1188a530f1a 0x3740b685b90a4e))) (q (q (w 0x18412e80650672 0x2414439834d0ffa 0x163c66b826480c3 0x1860308917069a) (w 0x1e32032c4b5021d 0x228c4928a0719a6 0xefc26c825d00e3 0x7ec1f740cf876a)) (q (w 0x1cc0b08cd519a2 0x139440f83a30366 0x97442c834d00e2 0xebc1df83b5019e) (w 0x144014806111ca 0x14c41f804100ae 0x248c007887280c3 0x8c2030c05300c2)))) (q (q (q (w 0x19448240718ade 0x1cc23088a2819f 0x33541f483af076a 0x2164067881f079e) (w 0x1c629388dd00e2 0x124c0118ac50441 0xef41d7841300b6 0x8e1a683cf07d2)) (q (w 0x1c401180cf103d 0xd3412e800f1246 0x245c49282370472 0x11e43c6402390e6) (w 0xe8c45188591412 0x249202dc527071e 0x249402d881f019e 0x3c491405b84ba))) (q (q (w 0x245c011805b00e3 0x298c4ee402390e6 0x8dc3fe80230b1e 0x14402b804100c2) (w 0x104326883f0052 0x4241ea402380a6 0x20fc1ac89eb12a2 0x7e181801e8053)) (q (w 0x195c42e80011095 0x2802020c8590c8a 0x16440eb840f0632 0x14e0c68bc280a3) (w 0x8aa02bc49b099d 0xc1c6a3405b96ee 0x34009825880c3 0x185c30c807c801b))))) (q (q (q (q (w 0x16a40e582568213 0xc0c0478297149e 0x43e16284a2811f 0xd6c06880590205) (w 0x446011888a8207 0x25604a86531171 0x46e11e83210249 0x327400086451ac5)) (q (w 0x1dcc27e80de823b 0xadc58185e7040e 0x149c0198b050aae 0x62c0ce807e8067) (w 0x4861d2804080ff 0x218c000864510ed 0xbbc02041238cae 0x4b65c28112824b))) (q (q (w 0x21ca041c4e10105 0x82c02041318246 0x3a425a86d482d7 0x15b4122416d8336) (w 0x10e20b9c225045e 0x3a425a819b11d2 0x62e5d2894682fb 0x1020c8c2d51459)) (q (w 0xcc46a0419d8406 0x8bc1128d8b0a86 0x13840d541a78ada 0x281c49e8ae70353) (w 0x1bf437882fb0c2a 0x6ae49f87930dca 0x1ea0dbc2fb0385 0x1c448b81b985f6)))) (q (q (q (w 0x1c60b98925034e 0x6ee3c686150729 0x974313802d0f19 0xb630a80011172) (w 0xe2c50481bb1145 0x22e444180011172 0xe412e41bb8002 0x241449280011172)) (q (w 0x194c49181bb0ffa 0x15b4117807110e6 0x5cc49280011172 0x1732038c1a7122e) (w 0x24145cc87fd132e 0x22e4451825d103e 0x267c04741bb8002 0x23e264878d0dfa))) (q (q (w 0x251c07884db0355 0x70c0dd88728387 0x8bc01888a3011e 0x1c402088cb049a) (w 0x22e4329892304ba 0xc60b989250002 0x23e14e816913b9 0xf3c1f185f3058d)) (q (w 0x207c04780038006 0x97417784d909ca 0x6ee1c686531246 0xe1c682ef0005) (w 0x72e19a85d719e5 0x9c5e4814f02b1 0x1dc14e89dd082a 0x33cc177838d14f6)))))) (q (q (q (q (q (w 0x22e419a80030396 0x844ee40038002 0x864cb85890552 0x194c49185af0059) (w 0x148a013c0011172 0x9c1c689970042 0x6dc43981bb05de 0x1040188003103e)) (q (w 0x8bc2ba88dd00e2 0x9743298923044a 0x69c48b80011172 0xe1268173124a) (w 0x15b44d840218cae 0x31c07c8b06804f 0x2a92016c041053a 0x200401381231666))) (q (q (w 0x934010800b0002 0x9e0018173049e 0xc648d80011169 0x4205817d1211) (w 0x8940058233057e 0xc0b982510ada 0x70a001c027045e 0x840014027836e)) (q (w 0x8617c86028007 0xaaa038c2610081 0x31e0d983cf04f2 0x3e628d84cb0e99) (w 0x3e20b9c5d10081 0x113a07cc4e5032a 0x13841ae4105820a 0x69e1d4804082fb)))) (q (q (q (w 0x3600680610d1d 0x1020ddc35b0849 0x101c0044147828e 0x73e14f80408397) (w 0x9d20fdc2790081 0x1cfc255418f831e 0x80e1ce804083ff 0x102103c3a70081)) (q (w 0xe8c020420b872e 0x86e17580408423 0x10210bc2170081 0x80402042138426) (w 0x82610480408403 0x102110c3910081 0x171402042318bae 0x8de49b8040846b))) (q (q (w 0x10211cc2a90081 0x1dc020423b8542 0x8f6152804080ef 0x102126c2a30081) (w 0xb9c020424f854e 0x95e13d804084a3 0x10203ac0750081 0x9f4020425f8b92)) (q (w 0x98e13f804084c3 0x102039c0730081 0x285c02042658736 0x9ce291804084db) (w 0x10213acad10081 0x27d40204279959e 0x9f61d9804084f7 0x10213fc7830081))))) (q (q (q (q (w 0x1e240204281876e 0xa1e5d980408507 0x10214bc3c10081 0x176c020429b980e) (w 0xa8656c8040853f 0x102151cadd0081 0x177402042a59a6e 0xa7614e8040854f)) (q (w 0x102154c96d0081 0x265c02042ab92d6 0xade59e80408567 0x10207ec0fd0081) (w 0xec0204227844e 0xafe50a80408077 0x102160cad70081 0x53c0204135826a))) (q (q (w 0x5a60b48040829f 0x102162c3350081 0x6d402042c795ee 0xb562318040836b) (w 0x10209dc13b0081 0x119c02042d988d2 0xb866c7804085b7 0x102066c0cd0081)) (q (w 0x23c02040ab8156 0x1060638040811f 0x31e16c813b0011 0xafc19382130011) (w 0x31e11080c685c7 0x654272895916b9 0xba606b82e285cf 0x36606c8213064d)))) (q (q (q (w 0x69c06c826d0011 0x223a02bc1a700ae 0x24244518b130742 0x200406680c70156) (w 0x33632280010876 0x81c411804d0465 0x249c06682211146 0x15e322800100ae)) (q (w 0x15c00582031a9d 0x43444740578156 0x343a06cc001019b 0x9842d6410d8b1e) (w 0xaf4027824c8427 0x93605e8c1c809f 0x112130c17317e9 0x7bc01b426d8cc6))) (q (q (w 0x24e41ae8946806f 0x25ea15ec2fd0e0e 0x138426d80b30a5a 0x2d345ff8a070102) (w 0x24fc3848793179e 0x251c30d82fd0dca 0xbae0ce82aa8167 0x149c49380370245)) (q (w 0x2c018800101b2 0xde32286570c9e 0x106206ccbe3061d 0x2384484840d0066) (w 0xd5c32288cf02ae 0x2ffc06c86250067 0x88c3b287550e12 0xc3c37286ed127e)))))))) (q (q (q (q (q (q (w 0x16c42b881ef0a4e 0x249c64d80470b6e 0xca176c6450c9e 0x1d94387875517fe) (w 0x1e343cc87970446 0x16dc2d885710c56 0x193c4938c9b008e 0x208a019c6070c8a)) (q (w 0xcc26c84e5189e 0x195c04d83f105da 0xce322864f124e 0x208c1ba829d0531) (w 0x139426d82ff0602 0xcc525876101b2 0x11c05d85b10b6e 0x233c3ed864f124e))) (q (q (w 0x7bc2b885270c8a 0x223c48d80370d0e 0x33409140338c8a 0x2a019c6450066) (w 0xcc00080378cae 0x223c09588428067 0xcc322800b0002 0x35dc44740338cae)) (q (w 0xab432b800b0002 0xce11986450066 0x48a023c621147d 0x186c5f28a2f00ae) (w 0xddc5e782dc819b 0x1bf438485b10a56 0x1b9449f809901b2 0x48c5f481ef1a5e)))) (q (q (q (w 0x186c06682ad1362 0x191400087db0606 0x60401640cd8aea 0x2f941ec8823058a) (w 0x2fa449f870916ba 0xb649385750176 0xb409183d100ad 0x210c49380cd0d0e)) (q (w 0x2c018800111c2 0x191411986570c9e 0x30f43b4402d8066 0x8cc5c28bcf1a12) (w 0x1c243c986450002 0x3c4938be9127e 0x442188970246 0x195c2cb800b0062))) (q (q (w 0x311c0198645005a 0x72c0b98542805b 0xdac421869505d6 0x223c1b1812305f6) (w 0x195c005800106ae 0xce322802d0b16 0x195c019809b0c25 0xb6322802d0b16)) (q (w 0x2a344478ba718e9 0x1c240b680dd0d3e 0x12c44c82d10daa 0x66c00080171086) (w 0x38400d807c8067 0x73461e8c531912 0x24e44aa869f0eaa 0x26e38387090e1a))))) (q (q (q (q (w 0x1f6c019812312c2 0x24240ab88e1119e 0x193c49386130962 0x2004119819b0b16) (w 0x984322802d0002 0x48a019c58b0c26 0x233c3ed801701ce 0xc4000802d1002)) (q (w 0x33632283d30066 0x1dac02b81b10245 0x2a3406688430096 0x1f6c38387091272) (w 0x55c4708801119e 0xcc0188001005a 0x8ca066c64507a6 0x4016880112c2))) (q (q (w 0x422066c0cd0c8a 0x255406cc32f1a12 0x233c08e89610e0e 0xc4000802d1002) (w 0x8cc32283d30066 0x79c0c74033819a 0xce0198036819b 0x1a01bc4ff0995)) (q (w 0x1cfc39b898712aa 0x255411f80d8800f 0x66c0ad40e79272 0x16e40cb411d9002) (w 0x3a408e812300ae 0x440089270336 0x2dc073411d8016 0x66c4c78a0d0e0e)))) (q (q (q (w 0x24e418980e68257 0xd2c4218123060a 0x1f6c08e888f06aa 0x44938801119e) (w 0x9d4227411d8016 0x24e40e680e682af 0xcc08e890881cf 0x1914000803d005a)) (q (w 0x47611986570016 0x191401689611001 0x8cc32b800b0002 0xaac10b800882b7) (w 0x195c08e803105d6 0x5f449e41818c8a 0xbf430d8947140e 0x314c303824282fb))) (q (q (w 0x1f6c0d8818112e2 0x8cc0168801119e 0x401e89270246 0x24e432286570016) (w 0x6060ad870712aa 0x26c07481c70cbd 0x75c47084b91212 0x2a944a181d9017e)) (q (w 0x6044218355111e 0x1c1c3788939039a 0xcc091815b0e0a 0x20040cd88cf0fb6) (w 0x401e8927005a 0x47401882330016 0x242201ec6450cae 0x144470804b02da)))))) (q (q (q (q (q (w 0x35c42182d1111e 0xf400b80570696 0x2004019811d0062 0x2c322802d0002) (w 0x45a00bc2330cae 0x12e4025809d00a6 0x1c14378870d05a2 0x255452387090d3e)) (q (w 0xf627288990e0e 0x2384028831b03ad 0x18bc2dc8031007a 0x139444c870712aa) (w 0xd2c4478057119e 0x20040198d630002 0x5c4118233005a 0x191432b800b0002))) (q (q (w 0x193c10a89268063 0x208c40081230466 0x19140058001002e 0xc601686570062) (w 0x1bb4351805f01dd 0xd54091888f02ce 0x208c018884306c2 0x2c0008801002e)) (q (w 0xb401982330cae 0xbcc6a0400b8c8a 0x6740a340178a86 0xc6005881e805b) (w 0xada019c44d04f9 0x8d409a403d853a 0x1d40ac814f089e 0xa7401e8d8513ba)))) (q (q (q (w 0x2c3fe88a3035e 0x14e0c48112807b 0x41202fc0d105c5 0x36204dc2b103a6) (w 0x8bc00640ef8292 0x2d3c02d400d9286 0x251c0f681dd169a 0x40e043810280b7)) (q (w 0xc2082c00b1249 0x35c018411785d2 0x4760ca8a4481af 0xc2091c1731449) (w 0x1bc435d4135853a 0x84401841478f1a 0x32e06580308293 0x34a0a7c4810225))) (q (q (w 0x10c192415b8002 0x59e20e89d08087 0x20fa081c1030659 0xa4c1c2416d8016) (w 0x63e00088b88303 0x25c20cbc209044d 0x8240e741b187e6 0x181c5e641c785aa)) (q (w 0x49a0e5c1b107be 0x49e1bb837904e2 0x73e29485b30a71 0x236005825d0119) (w 0x73418b80bf0035 0xd3c1a4832c8037 0x13c403b8bc883a7 0x826000810483af))))) (q (q (q (w 0x82081c4c50205 0xaa41d740218926 0x89e108812510d2 0x2c46e8575122d) (w 0x1e211fc21d0467 0x23c4514017802e 0x1f4c46581c30422 0x5a03cc1b70062)) (q (w 0x15b40058241047e 0x97c17040178466 0x1e402088a2811f 0x232c0988a490386) (w 0xc4108888b0fa6 0x1e610480948083 0x3632097cd8b025d 0x70e491891700da))) (q (w 0x38c3cc89870029 0x29400382ff0c52 0x2412003c13100f6 0x41400b812f0386) (w 0x71c00b00f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,57728051781671),(2,140192094945305),(3,9039805100238830115005110419324430198410159820815348787257350),(4,1327236),(5,249),(6,28320028940958422243748148667468539146599051493382),(7,2072629),(10,169329421623301),(11,13422633001),(12,210015244525659),(13,983017480915911197967696207878),(14,70126147119322284827148440),(15,52174774864003530644472306519202906116),(16,8781713156154645291153),(17,16644497448),(18,8412706208290255831181),(19,21104029974466313015501873017417662470),(20,1116998823077912616),(22,125907236053036),(23,212945636025510547506212257796),(24,1277980),(25,7121285486197787639852),(26,49183545469678380495379195807093956631),(27,124826276812129278353924169),(28,572010484828921881),(29,614076294861685644913328422956),(30,7121289975497388032024),(31,1116962533086257177),(32,2765602778694114005232379588493966957615587356),(33,1031425481885515816),(34,119697676230352541602906178),(35,38387195256939662113390633),(38,563003284097818653),(39,584360897698986167643012915244),(40,1121522214786998420),(41,17614238560733868625125095324390653958),(43,16711589932),(45,6491133664182408696024939721072646),(47,103366240968748),(48,1396146123604926483),(49,810738653106208917),(50,4686035998007800078361),(52,90673421170501635002310673),(53,12148088985),(54,4686036000207494897709),(55,63477006237954729585472879627537317894),(56,125907571097644),(57,86321394720812),(58,86321126219820),(59,112710479093804),(60,2081021),(61,4686036000204541804589),(62,1783483732595408962),(63,14462684238689358585862),(64,1841997538375368710),(65,1711436584387715117),(68,106115154485405),(69,103366643687583),(70,96),(71,129207985283116),(72,11678236816),(74,2072640),(75,140203102109798),(76,4612172464368526991396),(77,1876070),(78,1062181872851422762905601449992),(81,309521885785522502704942096409),(82,4686036000205548462125),(85,12148056108),(88,15705120965),(89,20771276762508803931905537695642058758),(93,563007134804385837),(98,163423802475829895813851561988),(99,12550840364),(101,10268876828),(102,29319144589005041095122969),(103,9150157086438600187929),(105,1572928),(107,12147925020),(108,14611532742962621194306),(109,1441205211434975261),(111,1769972933713297474),(112,106390084249003342296588320),(113,9372013400287345385513),(114,14564270176),(115,1032479775422549294768204226566),(119,7707625164926412017055081531850758),(120,2576175532481312576006844515188742),(121,1715926986922541101),(123,3813547222798667113799067780396969226167033862),(124,2535556245424471101235251376562205),(126,846777347407683628),(127,32947139744651717296799788),(128,563017030878896160),(129,7416460412976784154726),(130,2080894),(131,567611759321180188354387697640571591229446),(132,1783494180170465346),(133,292763115253375001),(134,129207985578148),(135,74961518284327128849875041),(136,16643440680),(137,262470491963644309505084358662),(138,38388006895683750492110877),(139,103366240075804),(140,257519941175138855090450382916),(141,130854165962854),(142,29318849441099861742297108),(143,1630311),(144,139101174472748),(145,15369576492),(146,12953460780),(147,427414925729758034899561697378964888223750),(149,20771236197689596628537665454260559878),(150,63140865351075051992524335525820235782),(151,136354811420774),(152,1474612),(153,427414925790639929054189543287254180659218),(154,102815276302364),(155,16711884896),(157,103366643703852),(160,3300651863962746514136990435403236947538280452),(161,15571132580),(162,123324453689205225219964973),(163,209460656513062),(164,106115556016156),(167,17614238560735380040744109782501294086),(169,572025878663061533),(171,918838790138863660),(173,1572991),(177,96725650673923516201844767),(178,2089056),(179,127558718398645),(180,8117414157133615767596),(181,125905424130092),(182,1376296),(183,37783433332437439970910249),(185,15906676780),(187,84628386370172851560062996),(188,32039854976034099578814468),(189,14966546529),(190,63144699239007897298174871853750198313),(192,7121289991997579542672),(193,1387164214258737197),(195,1387164214527172649),(197,563000534916046884),(199,16644571263),(200,8744810659159710703764),(203,56826413392393991502209068),(206,125905155678252),(207,209463475183645),(210,1387164214527172653),(211,139100905971756),(212,3501387157625706261008083017349793301026537495),(213,51344007512726368946235315768919498780),(216,2398315447853303275552),(218,125905088454700),(219,38388006895662307666591773),(220,4686036000204676046893),(221,125907034874009),(222,864779649611399265),(223,2150158270166174178968100162125830),(224,7084274890716094791777),(227,56825786176067840299278380),(228,465520901220540419164224213318597483741188),(229,309517653216790110466289770528),(230,169328347652115),(231,13134563722822712401956),(233,65289115526649130328825958),(235,8707786551228592529452),(239,563000534916046868),(240,230903951925277),(241,169881056583709),(248,3578961114515558866964),(252,7121271974842505527324),(253,102816082649132),(254,99517145063468),(255,1945603423374721046),(256,99516876611628),(257,106115557138476),(258,517288683208241128711558074111705192349740),(259,103915996815404),(260,2080833),(261,103916399468588),(262,99516875636776),(263,1058473471150301353),(264,106115556941868),(265,1071986469458173996),(266,4612122903328927752217),(267,125905155432492),(268,136345952133145),(269,11879653420),(270,1941733),(272,103916399665196),(273,3383639),(275,7416460412975173541932),(276,309515538777264968922904731673),(277,51176616607988650182734148460234194948),(280,15906480172),(281,125357748199465),(282,15906725932),(283,584365431650461091719334166572),(284,8707709976288884260908),(285,8707709976289287110700),(286,8707709976289286914092),(288,1117002665797935145),(289,119697676230361338300080194),(290,140203303157862),(292,238048629858345),(293,107599010086637867270250537),(294,15385147560757058314265),(295,8707709972990349377580),(296,106114751733804),(297,7416419872882147139732),(299,102815814148140),(301,37782658519626953905217568),(302,1581152),(305,129205167022124),(306,842273746169495596),(308,1638599),(309,14832345184),(310,63140865363456568005562457277992058884),(313,842272647127662636),(316,1058450378654703660),(317,56826413396897592673140780),(318,7121285486198257819692),(319,71333744660765916762570796),(320,106114751643692),(321,58337681405923516726059052),(322,983017480915911201266231091206),(323,842272647127703596),(325,18112881600839644942529369742768226310),(326,1031434826929086567),(329,106115691405456),(330,15385134056558467366949),(331,15369281580),(333,869295345544495148),(334,102815277228076),(335,125907840032812),(336,855787295844098092),(337,8671001142324062609452),(338,846773498378551340),(339,869294245227429932),(344,15638241382),(345,136351589900332),(346,17114718310),(348,17047478369),(349,3800322045599231090729),(350,53341642309575612159751906578292711465),(351,846776246687924268),(352,1058437182904361004),(353,14966571105),(354,129205166456876),(355,846777897163448364),(358,1135028615823720545),(364,102816484991020),(365,7121289988697903636524),(367,15637749862),(368,129757741097004),(369,103366240927788),(370,12953460894),(371,4612122903327317065740),(376,7708078258234492957876059268947974),(377,16040943718),(388,125907571605606),(389,1148547113166618726),(392,1148547663123529830),(393,11363649242107258019859),(398,1071984266945257574),(401,869297544769216660),(406,869295343665283174),(413,71945804071840637702660987189910020102),(414,1148547110884655206),(418,869298094457921700),(439,6490633545776634918179284158095366),(440,77075957818478622349262951),(442,262470491963644302907209203716),(446,129208187142246),(460,12214337590),(469,12617996333166656675859),(471,106115691372688),(493,12148088997),(494,4381498184622013556914801528176742),(499,1711437685778554909),(502,97318457319579),(508,1459208065542299652),(513,12148031637),(516,101167217844372),(520,179227241021511),(522,13221798050),(524,871613154393576503571420618821),(527,314467903286725916983684456495),(528,115460975886695637946679398),(529,99135939067030405934293062),(531,127558718529717),(532,37782916814578032423903268),(541,136901815607449),(542,16644579452),(548,8560284664479895593096),(549,8560226109437798195336),(551,1917132),(553,106115020169369),(571,230903951925273),(572,1860056471669530677),(612,1711436584387567645),(615,139102986403884),(641,1720444883153936415),(646,1148548761762881719),(692,136350314733717),(741,257522660594051107315461201958),(775,7121204404911619604625),(792,14130669884555758592073),(816,4612140932570844381229),(826,3481897),(827,3514653),(828,3547417),(835,16711630906),(839,163418362088262686699541282820),(840,3252501),(842,292763116193030185),(847,3449113),(849,3514649),(855,3416349),(858,3514711),(860,3416379),(869,209461327536169),(870,3547433),(874,26598766324441800062976008),(876,3481901),(877,3547437),(888,3383607),(892,11474446824332237398038),(893,3547447),(894,3383611),(896,3547451),(903,3547457),(905,22972247214591635689095172),(906,3252549),(907,3252551),(928,138549337817212),(937,2892105),(938,3514721),(942,3416421),(943,3449189),(954,170427993726998),(957,14647012061241271173124),(958,563017030208028722),(962,463901001746030628),(967,37782916796574630708518941),(973,3137845),(1029,309521886043776935682948923472),(1053,1544804499565846615),(1089,106115490029721),(1100,11806353092075116109849),(1101,3800421132487614603289),(1102,572008833682432038),(1103,14020912673430744506413),(1105,1523770),(1172,106389051204313617468227613),(1180,3416373),(1182,208915598770235),(1183,3449141),(1185,169328482099220),(1187,169328750534692),(1193,15369543787),(1194,3416445),(1198,169328750534676),(1200,175928370536473),(1201,1387164214124494889),(1209,1116985073611890761),(1212,10330793722806957973526),(1215,101167217803417),(1219,3547445),(1223,1441205211434975257),(1231,3383679),(1238,37783433305411993916342304),(1241,4612172457769041264672),(1250,101716973527080),(1251,833265447134036008),(1257,125907571646628),(1262,16644325508),(1263,3416365),(1265,85838345315523856779345932),(1271,1387138925357015081),(1273,1387137825308483604),(1280,136904768561336),(1283,208915598639163),(1284,1711437685778587693),(1298,15839568073),(1299,3137917),(1304,1148521271623278762),(1307,1720444884831969367),(1312,1414197357163503642),(1314,2398315445104255696916),(1315,208915598639155),(1316,1117018063993380901),(1317,4538367472023697268772),(1321,208915733127276),(1324,129208187396292),(1335,170427993702407),(1336,563009331411771440),(1343,84628386370159656615223316),(1344,1414224299426275378),(1345,175926222757913),(1347,31434469602905265302405128),(1350,3449129),(1354,26598323548540835505274888),(1362,169328482099236),(1364,37782916828106975730884644),(1365,2398315447853504561184),(1366,812120101421584147896101838865),(1372,1396146124611698710),(1374,26598323611591230288461832),(1379,208915733127260),(1392,3137851),(1416,4612122917624928198726),(1420,1720444883154165819),(1431,20737171488),(1437,1117002661502328841),(1442,227057338966066),(1446,175926222905385),(1447,175926222774297),(1450,869298094457921684),(1451,1261056276323049479),(1454,175928370536477),(1455,13134568226422339739683),(1467,1441187617638129681),(1474,208915598762085),(1479,12986944727638819987479),(1484,4685909891718796730393),(1487,136351589933221),(1493,209460522270756),(1494,14093884496544365551703),(1498,824258248618221716),(1502,176479871082532),(1508,8707854107422362206348),(1511,175928370536479),(1520,1044961021121700003),(1523,38387453524891685003911241),(1524,1387164214258737193),(1529,84628386370166254490329113),(1535,1441205211434917905),(1538,106390084249006641569308697),(1560,29319919527920164951162950),(1566,208915598680155),(1569,74961960934116309865906220),(1574,1711436585126076507),(1577,208915598762029),(1585,107598382910851808959569961),(1594,84628386370159656816549908),(1600,12618144956902229598230),(1631,11363649242107862163476),(1642,136350314766485),(1643,136354811158693),(1644,136345952133193),(1648,292764215905927200),(1657,16644915404),(1668,1711436584656314445),(1673,869296445123371062),(1683,1878069770264682516),(1684,136904499511396),(1689,1720444885033295959),(1696,15705350341),(1706,90673421260580225223573545),(1707,4612172460517820334109),(1709,238048227270692),(1733,16644940005),(1734,16644939820),(1738,9298028311789867204636),(1743,136354811256997),(1750,1116992224263086229),(1773,14563876950),(1775,12617969311017995509779),(1784,1876169),(1790,13134644787066249257001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18543e988cb000d 0x1e2dc84b509fe 0x1c04480391115 0x245c20b80650062) (w 0x5c10488b9025e 0x241408280791246 0x1c5c06c40078016 0x232c20b84a70822)) (q (w 0x12d427f812f122e 0xfec0eb40399076 0xc7466a84a280cb 0x2e6428c888b09b2) (w 0x228c217842b08fe 0xbcc162837d0c06 0x3014018806519e6 0xe2032c4b509fe))) (q (q (w 0x494032874f12aa 0x4142b68905000e 0x248c10488b9002e 0x38c00587fd00f2) (w 0xf9401e8030800f 0x222c001889d036e 0xd6c1a781311492 0x414104800b1172)) (q (w 0xc44e403981f6 0x89c108888b007a 0x2c45c8017020a 0xcb2001c0fb0412) (w 0x2fa42ef888b0042 0x1e644cf8987175a 0xc01883e70f1a 0x13fc00386150ada)))) (q (q (q (w 0x82445c8105120a 0x5c03889171b1a 0xe00580791246 0x80c16d82c70011) (w 0x1c401c80030262 0x1e449182091172 0x5c48284ff000e 0x228a001c1050016)) (q (w 0x1b448240078646 0x41400580791246 0x5c09789170006 0x2892001c08d0016) (w 0x47c21b40219b16 0x15c401089168073 0xe00b800b0006 0x654451825b050d))) (q (q (w 0x23400bc4e5009a 0x245c192835b1172 0x9140e88be101a2 0x1122010c0030ada) (w 0x128c00482cd00aa 0x188c0b28017082a 0x13140b38917027e 0x15b400180211b5a)) (q (w 0x5c32688b8802f 0xb3c08940178006 0x584018402187ae 0x1566d68324807b) (w 0xc4451804d1245 0x1961038221034e 0xacc02a820112fd 0x15c400b823280ab))))) (q (q (q (q (w 0x17c032808c802f 0x15602a835b1172 0x222a02fca711171 0x61a032c1311286) (w 0x1934082406d965e 0x1e6005891680e3 0x2d12044c0bd13e5 0x41206cc61b05fa)) (q (w 0x98c2d640e382ca 0x4fe0fd8a30825f 0xc20b0c3930061 0xabc03f41678416) (w 0x25a03fca6f0656 0xe6f880030482 0x267c37e82fd00dd 0x30405c837480df))) (q (q (w 0x342461e8020812f 0x2e60b480088043 0x4120d3c00b1195 0x2c3fe41b78c86) (w 0x746118844e8387 0x248a0ebc4990a91 0x48c46e42018016 0x1b463a8899122e)) (q (w 0x1a8c384808d0336 0x144ae86ed127e 0x48e05a8001020a 0x24fc0468709131d) (w 0x228c14e82d113e6 0x408280050246 0x42a046ccd5016a 0x414002830d1492)))) (q (q (q (w 0x18c2a5410b8002 0x1a745f988dd0b1a 0xc3408e824d02e6 0x4082800501f6) (w 0x2d404680310216 0x2c000810502ca 0x865e7802080c7 0x85c48b808d970a)) (q (w 0x263c5bb82c90472 0x41400287090f26 0x192091c7d30002 0x3634091893f06e2) (w 0x82c14e800900ea 0x291445182150062 0x2c1b981a70336 0x4140028247061a))) (q (q (w 0x1961e980fb0002 0x23740ec83091491 0x1a7c49f8c75062e 0x40828005061a) (w 0x2c03284770336 0x196000810502ca 0x1dea091c00101c5 0x1a7c0d3824316ae)) (q (w 0x1c2430385b512aa 0x22640d881cb0e0e 0x4082800505a2 0x11ac0ab41658336) (w 0x2ef40804209846e 0x76410485af12c2 0x70405080a90056 0x5a40af83ed0116)))))) (q (q (q (q (q (w 0x3ec1e9800900ea 0x82c09f829d0336 0x41445180bd0062 0x128c25881650002) (w 0x19405f812300c6 0x1c1c4aa8a468057 0x7644c78aab0117 0x8d411e824f0592)) (q (w 0xa74131800900ea 0x113c26c819b0416 0x22c0d840a189e2 0xac26c80a11132) (w 0x2f401881230336 0x41400288a300ca 0x2c3e9402b8002 0x1c3c4c3805b00cb))) (q (q (w 0x143c6879901b2 0xaf2045c001020a 0x1438286fd01b2 0x30f430d8001020a) (w 0x22c50384e1127a 0x4fe015896101b3 0x116c27484d506f1 0x1bf43c98a07127a)) (q (w 0x204372893f0e8e 0x4dc46587d300b6 0x18c018826b0946 0x2ddc09f861b05fa) (w 0x4140028b4d169e 0x2af202dc02b0002 0x12c409b80e51676 0x6340ef84d90946)))) (q (q (q (w 0x40828005017a 0x4fc01582fd00c6 0x29242d781d6817b 0x4dc4a3893d03b2) (w 0x1c1c251893912aa 0x2f4018805b04d6 0x40828005061a 0xae09f802b00c6)) (q (w 0x150418881d50011 0x16e203833d0616 0xf144b080d91145 0x8040918001020a) (w 0x55c202800880c7 0x34a448b40bd853a 0x414002822901b3 0x80401583f10002))) (q (q (w 0x406c40e58246 0x39405e88a300da 0x4082800500c6 0x6f40cd82010056) (w 0x36609183d301f6 0x24fc2d887930041 0x39c5f484290e0e 0x69c00587d31116)) (q (w 0x4082800503de 0x804091802b07e2 0x24c06c80790043 0x48c1e980fb0382) (w 0x366100802b1a82 0x5cc02782970581 0x228c2f5850c809f 0x16c02781b105fa))))) (q (q (q (q (w 0x91c00482690586 0x414091819b000a 0xac1ff84070002 0x8bc670404f8402) (w 0x17042f586030562 0x48c0cd80051116 0x13c0058001020a 0x2a404f80a7010e)) (q (w 0x48c1e980fb0382 0x1b4451404f81b2 0x8a40108063017a 0x704049804f00f2) (w 0xfc40008105000a 0x6f40cd82010056 0x13e09183d301f6 0x228c16b82650041))) (q (q (w 0x69c032806d0256 0x41400281ef0452 0x80401583f10002 0xf4c07d81bd0336) (w 0x8602780850246 0x16e10582630709 0x181c3bd89550485 0x29140d88707017e)) (q (w 0x16840cd80051132 0x408281231a82 0x8403c8065034e 0x3fa031c2010056) (w 0x30f4503893d09c2 0x18c02d88a30116 0x1e46a085a1034e 0x13c0ba81710042)))) (q (q (q (w 0xac07d83d3037a 0x3fa010c2010246 0x138449e8c3d0a5e 0x48c100808b140e) (w 0x4140368004809f 0x16e091819b0002 0x1e40d38953009d 0x13e100802b00b6)) (q (w 0x82c14e80a10171 0x48c100804f1146 0x19413640218042 0x16f42da8955034e) (w 0x1c1c05f80b705fe 0x226452281b10396 0x4082800505a2 0x13e091819b0402))) (q (q (w 0x2c46e83ff0215 0xc4126869d17e6 0xac091804f0042 0x408280050402) (w 0x8600588dc800b 0x152002c00f0009 0x4846ca402b80ae 0x1560058d8c809f)) (q (w 0x5e202dc58f041d 0x15c01d406387d6 0x1b625980f88077 0xd2023c303008d) (w 0xf1408240358ae6 0x21e15a8104810b 0x412045c5eb0209 0xf1c08240938792))))))) (q (q (q (q (q (q (w 0x28631f8104813f 0xc2053c6350571 0x4e401840a9829a 0x2f60aa80308173) (w 0xc206cc1510061 0x1dc01840e589e2 0x326064803080ef 0xc2073c39f0061)) (q (w 0x13cc01840f9871e 0x42e0d78030820b 0xc2090c1ad0061 0x35401841238366) (w 0x1d603a803081ab 0xc2039c0730061 0x684018412b8346 0x4e61038030826f))) (q (q (w 0xc209fc15d0061 0x2e40bf403182b2 0x214050414d8786 0x4f609e80308143) (w 0x12602482d30139 0x7e00f83f7024d 0xb8a04ec161064d 0x1d02093c0d70272)) (q (w 0x9401e41518542 0x1d41498150804b 0xe02027c04f00e6 0x3d40a6415183f6) (w 0x536039809081eb 0x2e60b380b90705 0x2e204fc09f02a1 0x1dc01e40938126)))) (q (q (q (w 0x21413c40b981ca 0x2440b3809e82a3 0xf2090c121026e 0x24e049809f029a) (w 0x27e09880050385 0x1e2093c1270261 0x271c18f4017802e 0x35c01d41378192)) (q (w 0x2e7c193403b8272 0xec09c80fc829b 0x15c01587fc8077 0x4e668981f881fb) (w 0x1c243c98bff0119 0x222a046cbe9127e 0x19404681558016 0x33ca046c131034e))) (q (q (w 0x4840a881578172 0x227a0a8c0cb02ce 0x1b5c36c893f0f2a 0x5ec1c4826f1aaa) (w 0x16e42b880870142 0x21407180790176 0x7bc0f182f0810f 0x2c0438151033e)) (q (w 0x1e403281a701c6 0x2ffc5a6812c810f 0x1bf4384879302c6 0x1b9449f84e109b6) (w 0xbf430d81870316 0x69c03280871146 0x38c03c813103de 0x38c03c808d013e))))) (q (q (q (q (w 0x44031408781a6 0x1d74148824b0a7a 0x18141b7870713be 0x314c3148c4d1a12) (w 0x1b2c2dc81eb05a2 0x58421d88cb0fa6 0x23616885b91aae 0x234451800b00bd)) (q (w 0x1e407e82d10b72 0x70c04380d301c6 0x21e005890480bf 0x17e0b6805f0401) (w 0xfe2046c005024d 0xa4412587150022 0x13844ef875d0212 0x18144d981a70e0e))) (q (q (w 0x7ac2dc88990452 0x1e404680a305a2 0x17c06980e30336 0x1e643878a82811b) (w 0x31c45184c9013f 0x28600280e30262 0x28416885b91aad 0x38c03c80d3011a)) (q (w 0x248a02fc20100be 0x5b2046c87500ae 0x484049405f80be 0x17e0db805e8127) (w 0x2860b380cb0125 0x69c34780ad0ee9 0x2c123811100ca 0x2d74051c0fd0262)))) (q (q (q (w 0x1c3c4c38943018f 0x18bc3c687990de2 0x2c12381110213 0x3f409881e503ee) (w 0x228c0b380928243 0x139406584d9127a 0x261c05189428127 0x24c3c687990de2)) (q (w 0x91c08881c309ca 0x4c40f281f70016 0x794084809381fa 0x91c088809903ee) (w 0x28e07e81310016 0x1fe1eb807f07b1 0x41c084c7070de6 0x49e61e80df05f6))) (q (q (w 0x76411c807513b9 0x69c09a8167024e 0x16c42d7811100ca 0x49e50388a30b6e) (w 0x25a096c70716b9 0x4b4693810703ca 0x1940d38c3d024e 0x31a093c5b70b62)) (q (w 0x2a944a181f703ca 0x1e64378870f130e 0x86c09380c78f1a 0x4c400582470222) (w 0x422093c0a301fa 0xa54083412d81be 0x189409685b705f6 0x1940d3812709b6)))))) (q (q (q (q (q (w 0x2c123811105f6 0x16dc2d880fd0262 0x22c09741078146 0x49e05080e519e6) (w 0x19dc060801113c5 0xc3c52586ed00c6 0x2ae407580868023 0x25c1128d270de6)) (q (w 0x7640f2828b04ce 0x228c09381950022 0x86c5038c3d0c56 0x44417d8065034e) (w 0x16c42d7800b048e 0x842cd805d0b6e 0x91c08881c3018e 0x28c07e81310016))) (q (q (w 0x2bc1454011820e 0x1ae455289431482 0x37c45181091272 0x139426d86250142) (w 0x16c42db801109b2 0x1940d381c30146 0x2c123811105f6 0x2eaa008c0fd0262)) (q (w 0x44417d862f0242 0x3f4098800b048e 0x1e4c5c2812c80bb 0x24c187893f1272) (w 0x69c02e84e109b6 0x2c123811105f6 0x1fa02ec0fd0262 0x1c243c98c3d01be)))) (q (q (q (w 0xc3c372893f0de2 0x1742d885b70a66 0x44409882fb0022 0x2c12380fd034e) (w 0x176272862e8023 0x17c071801100f1 0xb9a008c20101a6 0x2405a827b00ce)) (q (w 0x228c11082d904e6 0x4c40fe803b009a 0x17c10d800501f6 0x234069801101c6) (w 0x6dc0698011000a 0x136c5c2836e8023 0x1984384879309c2 0x4c40c182fb127e))) (q (q (w 0x271406484088077 0x248c12381110076 0x17c00581a700ca 0x1e4071801101a6) (w 0x18e30d8100809b 0x18c45181610299 0x1340e1819b01ae 0x248c08885b90076)) (q (w 0x34c00581a700ca 0x17c12380e300f2 0x442026c1b70022 0x69c03289230076) (w 0x1e40db82470016 0xee008805f01c6 0xee01d806b00bd 0x248c2dc809f00b9))))) (q (q (q (q (w 0x1e401d800b0386 0x6dc02680e30022 0x32c129401181a6 0x1c4008403b8216) (w 0x13607388828023 0x4da02fccd911b9 0x4c2031c3d301ce 0xc3409c400f801e)) (q (w 0xd941b4883e80cf 0x1fe039813c80d7 0x1ac3f083670ff9 0x236293877c80d7) (w 0xe12049c0d513b9 0x83403140978152 0x1f8406b82a680c7 0x15c014406380c6))) (q (q (w 0x2ac14d40298406 0x440008094813f 0xbec03d8078812b 0x804008800b0222) (w 0x802050c131012a 0x4400080d30ca6 0xd3c26283dc8147 0x2412054c0cb0216)) (q (w 0x46a057c4b11902 0x74c4ee84210bea 0x32fc34780ad015e 0x318c5af860907ea) (w 0x2a401082330496 0x406980fb0216 0x18542dc8065034e 0x37f43c6899f0446)))) (q (q (q (w 0x27bc0aa87930ebe 0x445048799130e 0xb2c13b40a980f2 0x110422c8291051e) (w 0xbfc00a85750e26 0x29405d81a50da2 0x70c189801b00f6 0x1e644c386db0152)) (q (w 0x1940d380111412 0x97403c85b903ea 0x284008800101a6 0x280200ac1310146) (w 0x2c00a401b86a2 0x4c40dc8110802b 0x1ee00880a300f2 0x34c0b784e504b9))) (q (q (w 0x4430a80790002 0x1e407983e68143 0xfc422540a58022 0x15b411980590926) (w 0x1824554832d0a7a 0x27bc3fe8155014a 0x1e4c4c3875f0112 0x34c1f384e50f32)) (q (w 0x16e40fa80110002 0x1ec12e80a100f2 0x34c09880150146 0x5600580110002) (w 0x44000804d01a5 0x114c0b6404d802a 0x4400080d3002a 0x4400f807880b3)))))))) (q (q (q (q (q (q (q (w 0x2aa40e780d1000e 0x7ac00b80690a7e 0xd6c03281a700b2 0x2c00080d3002a) (w 0x1b6c3c686fd0b72 0x18ac3c9875f0f32 0x4403c84e50c2a 0x1e02680950402)) (q (w 0x8448284ff0831 0x5c0b7853f0206 0x1c088815503d6 0x1e5c111875f0eaa) (w 0x1394315878d0f26 0x25410085b90c2a 0x5403c800b009a 0x1e008800101a6))) (q (q (w 0x35c5aa803f02a9 0x4069801501ce 0x4400580070386 0x406780108003) (w 0x2c00381c30146 0x2c0c780108003 0x6000800784ba 0x20fc035803b0ff9)) (q (w 0x5e37c8332802b 0x277200fc0d50e81 0xee01e80750276 0x1c000800b0081) (w 0xb14679403d8022 0xf400580e5007f 0x4c40f780271146 0x80403c800101fa)))) (q (q (q (w 0x1940aa8011000e 0x13616f8c42807b 0x24f461e8d090265 0x3b430782931146) (w 0x134112801701ba 0x1c044aa86b50756 0x34cc3d3879f0f4a 0x185403c84ff0966)) (q (w 0x237417d80070022 0x42c14182510016 0x241400080cb0292 0x8040058015107e) (w 0x4031813100d6 0xf601e81550386 0x4140008149099d 0x1fa01ec03d009b))) (q (q (w 0x4941f483af077a 0xd3c065803300b3 0x70c00081490216 0x1d410f4033807a) (w 0x98c09d823b054a 0x228c01eccf300aa 0x91c5248027024a 0x52406580b90016)) (q (w 0x4409880010216 0x9fc0184063800e 0x524149807300aa 0x232034c0cb0216) (w 0x1e417d80110c2a 0xde45708b1880d7 0x4fc01281291bb6 0x1a4451806b09b2))))) (q (q (q (q (w 0x18c00a883f0506 0x194098861505f6 0x4407e820102aa 0x42c0008149000e) (w 0x70c01980cb0016 0x32c02c4015809a 0x524085834f04fa 0x560e180150002)) (q (w 0x9c072803f1145 0x444587d30082 0x7bc18680070022 0x25c11e402580f2) (w 0xa04149809103f6 0xce0a4812b0246 0x2772012c00b0049 0x52415f805705b2))) (q (q (w 0x45c098403f81ae 0x960008149004a 0x10407281250079 0x40a480070022) (w 0x9c451800b048e 0x1c008800100ca 0xe6403c81ef061a 0x11c451403d87a6)) (q (w 0xf40988067007e 0x40088079004a 0xf65cc8906804b 0x3ba012c0250401) (w 0x6ac03781cd0f1a 0x228c01380f109b6 0x1cc05e8180804f 0x55c11a8263047a)))) (q (q (q (w 0xee09281490076 0x24c01d80550065 0x194013803b826a 0x9401481310016) (w 0x4403c8001002a 0x9e1e98399000e 0xee41bf81c70011 0x9ec1b383e90062)) (q (w 0xa600082510292 0x48c04881970e81 0x9ec00f80290256 0x41288149009e) (w 0x7c01e8686803f 0x9c44689231082 0x540038011004a 0x7c0058022803f))) (q (q (w 0x4427f8086804b 0xa144b14027800e 0x1dc5e4402983de 0x402a8cf30162) (w 0x1e6c01440318466 0x1e42d8807d0c76 0x138426d80110c2a 0x356c3d3403d800e)) (q (w 0xc4162863b1146 0x4c40f780270036 0x1e42b68233013e 0x9400886150002) (w 0xf200dc4d9003e 0x6c04c8065004e 0x27c09881ef002a 0x1e40128001003e)))))) (q (q (q (q (q (w 0xe1406c823c8037 0x55c092809304ae 0x2c013c0330292 0x524018c3b504f2) (w 0x228c00080550002 0xce09881ef0316 0x1e400f8001013e 0x9a00dc01b004a)) (q (w 0x9e0a483b504f2 0xa437284790021 0x228a014c07900fa 0x16bc2d880290062) (w 0x6c29380150292 0x138426d8079004a 0x7c04f8131000e 0x15c404c80650002))) (q (q (w 0x27c09881ef0036 0x1e40128001003e 0x1e4012809f0066 0x134100801f0002) (w 0x2b40624001834e 0x44000815a802b 0x1c51b89048003 0x1e344cf800b0022)) (q (w 0x4003861507ce 0x10f40ad40018022 0x600580110002 0x37c400040078a5e) (w 0x6e0dd80008023 0x200fc09b0001 0x165400040258b22 0xc61ff80008053)))) (q (q (q (w 0x2019c58f0001 0x1524000403d8a96 0x1062a28000807f 0x2023c4070001) (w 0x1704000404d8b1a 0x15e00380fe809f 0x202cc29f0001 0x350400040638546)) (q (w 0x19e512800080cb 0x2034cd9f0001 0x1c102401d803a 0xb60168000800f) (w 0x2035c1b50001 0xa34000406f94b2 0x1de213800080eb 0x203cc9d30001))) (q (q (w 0x50c000405b80b6 0x146028800080f7 0x203eccd70001 0x674000407f8322) (w 0x23617080008113 0x2048c21d0001 0x10c000409382d6 0x25608680008087)) (q (w 0x204bcbe10001 0x23c00040038006 0x113c118803e8003 0x1445c403f80ca) (w 0x35408740058ffa 0x7440464047808e 0x1a41a240018002 0x1f403c408d81ce))))) (q (q (q (q (w 0x6000800880f3 0x1fa016c031005a 0x1314065806700de 0xb92037c04d0062) (w 0xed405383e901ea 0x23e1a780710216 0x30f201cc9790071 0x10200cc019144e)) (q (w 0x1f403d40418126 0x2b1c0d48a5280f7 0x1e9c3cf870112aa 0x18542598a37002e) (w 0x1ea00bc9050032 0x5c45140198066 0x4446e88cb0076 0x79c3c2401785f6))) (q (q (w 0x20fc1178017003e 0x6449181311116 0x8bc0a34017803e 0x4c4445883f07ce) (w 0x7c00c80171246 0x91c01140178ca6 0x18c6794019802e 0x11c004402380b2)) (q (w 0x6244c3822a8013 0x1e6400981dd090e 0x77c0c58c31135a 0x8c00484d9140e) (w 0x241420684ff083e 0x49401381491146 0x185446587d300aa 0x4446e84b91246)))) (q (q (q (w 0x7c19481110ffa 0x93434e8bf28027 0x1ff446e81110026 0x4c419480111246) (w 0x8b40404013802e 0x19d43c98259028a 0x1bac49f81990312 0x7c0f38317152a)) (q (w 0x46424083748047 0x43c00483f1038a 0x14a004c01f081a 0x30c44d68481090e) (w 0x178c2f0800909b2 0x103427f8be71622 0x2d405b80bf120a 0x12e402589730046))) (q (q (w 0x1ff446e81110c2a 0x443e988cb1246 0x7c00c80170652 0x237406681108013) (w 0x4c400980090ffa 0x2600b83290022 0x1e9c11e87011501 0xebc17e8d3300e6)) (q (w 0x52401d83e91146 0x1854482834f0216 0x53a009c055024a 0x30c45888193030a) (w 0x178400984e5022a 0x103427f8be70bc6 0x2374482897319b2 0x4c43e988cb1246))))))) (q (q (q (q (q (q (w 0x23a009c01f0022 0xdc00f402381f2 0x44c3188502804f 0x1034013871b155a) (w 0x2f9c2f085e309fe 0x12044054027803e 0x9a01bc5bd09c2 0x13fc01b840d1622)) (q (w 0x8a013c01f0c2a 0x336401388a302a6 0x2374088890512e6 0x4c3e988cb1246) (w 0x5c19480110012 0x26007801f0032 0xf2007c0330081 0x254009c09100ca))) (q (q (w 0x1c200cc1d9002f 0x26005825d0012 0x5a011c89b010d 0x5b4019800907b6) (w 0x70c00880210046 0xc92008c155003e 0x241ad80d100d2 0x1ff2008c00b0022)) (q (w 0x24008808d019e 0x2400d800b087a 0x460348bb48013 0x2612e800900e1) (w 0x35c04e401782b6 0x8600480d28037 0x4c2006c00d003d 0x16004800b000a)))) (q (q (q (w 0x8e01880290079 0x84a00ec0770039 0x154000803f0116 0x600b80050156) (w 0x13408f80790039 0x4a013c01f000a 0x141ed805b0066 0x7a400a81768027)) (q (w 0x2a1c36a869f03b6 0xb4444c804b0e12 0x2374009816d12e6 0x66c000830d004e) (w 0x8400288cb0fa6 0x19e401c4015803e 0x1743c7879908fe 0x4442d7892301d2))) (q (q (w 0x91c1ed8023036e 0xc400a819b002e 0x84002804d120a 0x13408f801d003e) (w 0xba00ec01f000a 0xd45c78141015a 0x2a343aa804914fe 0x1c340ed81e90d3e)) (q (w 0x226436a8a870e12 0x4168819b09ca 0x600f804b0042 0x44918017036d) (w 0x2374009816d12e6 0x7c4658015003a 0x25c20140018016 0x160028051004a))))) (q (q (q (q (w 0x2352009c2190001 0x12e425a8013000a 0x5c07181c30002 0x22e2002c0fb0003) (w 0x3c0b640138012 0x377c061400f80aa 0x24e4552894303e6 0x1a4438287070446)) (q (w 0x314c588804506de 0x250a00ac083000a 0x88c4c38aa501ee 0x103400a878d0f32) (w 0x232c08888dd120a 0x3c03781310fa6 0x400f80050026 0x24fc00c830e801f))) (q (q (w 0x44401982fb03c2 0x4c007813102da 0x5b403a805e801f 0x3e00f8001001e) (w 0x228c11781511115 0x1c302861b0ab6 0x400188cb02b6 0x32003c009003e)) (q (w 0x222c006caa503ba 0x1b340be88a302a2 0x1dbc4c386fb0e02 0x232c3e9815b000e) (w 0x2400080050006 0x36002800c800f 0x25740f681dd0391 0x222c0a888a30166)))) (q (q (q (w 0x88c4c386cd001a 0x1c3c687990de2 0x56c482840d1622 0x22e400188cb0fa6) (w 0x7c002802d11ba 0x382002c0090002 0x185c02b84230ea6 0x13940ca805d0c56)) (q (w 0xcec16780da800f 0x140400387990e1e 0x2414036840d09f2 0xb446e8005032a) (w 0x22e400188cb0fa6 0x7fa002c009003e 0x8941a1824901ba 0x2374482840d0b96))) (q (q (w 0x228c17d888b010a 0x22e4001869505fa 0x1e004801f02b6 0x1314006c04f00fd) (w 0x4c4002800700ce 0x19a002c001001e 0x14258805f001a 0x4c40f88110800b)) (q (w 0x1aa003c0091172 0x15a4003811d0112 0x2d406581311172 0x160048001000a) (w 0x34441f835f0085 0x1a400d40078002 0x22e400382bb1146 0x24000801f0056)))))) (q (q (q (w 0x3e0088000801b 0x24140df84b31251 0x19c0a588dd00c2 0x16bc2da85bd0512) (w 0x2a343aa805d04aa 0x1c3437886af12aa 0x65438287070e12 0x8bc00680db09ca)) (q (w 0xc168800f1116 0xac3e988cb000e 0x7c00280d11172 0x6da000c0090002) (w 0x2c000892302b6 0x56c07140018012 0x90002 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h56 h58 h59 h60 h64 h73 h105 h107 h109 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472020 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z895,(R u106 Z1753 106),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u7 Z316 7),Z4039,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1067,Z2022,Z3384⟩,⟨⟨(R Z567 u28 28),(R Z4141 u107 107),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1245 57),Z2389,Z3596⟩,⟨Z758,(R (R Z1495 u89 89) u125 125),(R u120 Z2679 120),Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,Z1837,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z365 71),Z4060,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1124,(R u106 Z2158 106),Z3436⟩,⟨⟨Z595,Z4161,Z595,Z595⟩,(R (R Z1336 u89 89) u122 122),(R Z2461 u64 64),Z3656⟩,⟨Z785,Z1539,Z2700,Z3883⟩⟩,⟨⟨⟨Z156,Z3997,Z156,Z156⟩,Z964,(R u37 Z1876 37),(R u128 Z3291 128)⟩,⟨⟨Z457,Z4082,Z457,Z457⟩,(R u71 Z1172 71),(R u106 Z2262 106),Z3505⟩,⟨Z659,(R Z1392 u123 123),Z2579,Z3727⟩,⟨Z809,Z1590,(R u120 Z2780 120),Z3910⟩⟩,⟨⟨⟨Z189,Z4018,Z189,Z189⟩,Z1004,(R u101 Z1936 101),Z3319⟩,⟨⟨Z496,Z4113,Z496,Z496⟩,Z1213,Z2343,Z3547⟩,⟨Z704,Z1435,(R (R Z2641 u113 113) u123 123),Z3780⟩,⟨Z869,(R u128 Z1641 128),Z2817,Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3963,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z902,(R Z1761 u97 97),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z322 71),Z4044,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1095,(R Z2035 u56 56),Z3390⟩,⟨⟨(R Z572 u28 28),(R Z4146 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1253 57),Z2404,Z3616⟩,⟨Z765,(R (R Z1499 u89 89) u125 125),Z2683,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z1843,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4065,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1128,(R (R Z2193 u41 41) u59 59),Z3445⟩,⟨Z599,Z1341,(R u57 Z2493 57),Z3665⟩,⟨Z791,Z1544,(R u37 Z2716 37),Z3895⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,Z971,(R u37 (R Z1888 u5 5) 37),(R u128 Z3297 128)⟩,⟨⟨Z478,Z4093,Z478,Z478⟩,Z1182,Z2266,Z3510⟩,⟨(R Z676 u30 30),Z1423,(R (R Z2592 u113 113) u122 122),Z3754⟩,⟨(R u1 Z817 1),Z1595,Z2786,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z261,Z4024,Z261,Z261⟩,Z1020,(R u101 Z1941 101),Z3324⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,Z1220,(R Z2351 u42 42),Z3566⟩,⟨(R u7 Z716 7),Z1439,(R Z2645 u123 123),Z3787⟩,⟨Z876,Z1653,(R u120 Z2833 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3968,(R u1 Z42 1),(R u1 Z42 1)⟩,Z906,Z1788,(R u128 Z3097 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4050,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1102 u30 30),(R u120 Z2054 120),Z3415⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2437,Z3620⟩,⟨Z772,Z1531,Z2687,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z938,Z1860,(R u128 Z3200 128)⟩,⟨⟨(R u1 Z398 1),(R Z4071 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),Z2223,Z3456⟩,⟨Z609,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2548,Z3689⟩,⟨Z797,Z1549,Z2758,Z3900⟩⟩,⟨⟨⟨Z179,(R Z4009 u107 107),Z179,Z179⟩,Z980,Z1905,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u106 Z482 106),Z4103,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1193,(R Z2274 u107 107),Z3521⟩,⟨Z683,Z1427,Z2606,Z3760⟩,⟨(R u65 Z840 65),Z1604,(R u120 Z2792 120),Z3929⟩⟩,⟨⟨⟨Z285,Z4029,Z285,Z285⟩,Z1025,(R u37 (R u7 Z1971 7) 37),Z3331⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,(R u120 Z1224 120),(R u106 Z2373 106),Z3572⟩,⟨(R u71 Z733 71),Z1445,Z2651,Z3816⟩,⟨Z880,Z1712,Z2843,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,Z1819,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z342 7),Z4055,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,(R u106 (R u105 Z2145 105) 106),Z3427⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1325,(R Z2456 u64 64),Z3651⟩,⟨Z776,Z1535,(R u120 Z2691 120),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z948,Z1868,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z446,(R Z4076 u60 60),Z446,Z446⟩,(R u71 Z1163 71),Z2241,Z3486⟩,⟨Z628,(R Z1388 u89 89),(R Z2563 u58 58),Z3719⟩,⟨Z802,Z1582,Z2771,Z3905⟩⟩,⟨⟨⟨Z185,(R Z4014 u60 60),Z185,Z185⟩,(R Z994 u28 28),(R u37 Z1912 37),(R u128 Z3309 128)⟩,⟨⟨(R u106 Z486 106),Z4108,(R u106 Z486 106),(R u106 Z486 106)⟩,(R Z1205 u56 56),Z2329,Z3531⟩,⟨Z699,Z1431,(R Z2616 u59 59),Z3764⟩,⟨Z864,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2796,Z3936⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4034,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1051,(R u101 (R u71 Z1997 71) 101),Z3339⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4129,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u120 Z1228 120),Z2383,Z3578⟩,⟨(R u71 Z745 71),(R (R Z1470 u30 30) u31 31),Z2675,Z3825⟩,⟨Z887,(R Z1734 u42 42),(R u128 (R u120 Z2896 120) 128),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,(R u106 Z1755 106),(R u120 Z2908 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4040,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),Z2024,Z3385⟩,⟨⟨(R Z569 u28 28),(R Z4142 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1248 57),Z2392,Z3613⟩,⟨Z761,(R (R Z1496 u89 89) u125 125),(R u120 Z2680 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,(R u65 Z67 65),(R u65 Z67 65)⟩,Z916,Z1839,Z3158⟩,⟨⟨(R u71 Z366 71),(R Z4062 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1125,(R (R u106 Z2169 106) u122 122),Z3437⟩,⟨⟨Z596,(R Z4165 u60 60),Z596,Z596⟩,(R (R Z1337 u89 89) u122 122),(R u128 Z2477 128),Z3658⟩,⟨Z787,Z1540,(R u37 Z2703 37),Z3884⟩⟩,⟨⟨⟨Z157,Z3998,Z157,Z157⟩,Z966,(R u37 Z1879 37),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R Z462 u42 42),(R Z4087 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1174 71),(R u106 Z2263 106),Z3506⟩,⟨Z665,(R (R Z1393 u89 89) u123 123),(R (R Z2588 u113 113) u122 122),Z3745⟩,⟨Z810,Z1591,(R u120 Z2781 120),Z3915⟩⟩,⟨⟨⟨Z190,Z4019,Z190,Z190⟩,Z1017,(R u101 Z1938 101),Z3321⟩,⟨⟨Z497,(R Z4116 u107 107),Z497,Z497⟩,(R u120 Z1215 120),Z2344,Z3550⟩,⟨(R u7 Z707 7),Z1436,(R (R Z2642 u113 113) u123 123),Z3783⟩,⟨Z871,(R u128 Z1642 128),Z2824,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z903,Z1765,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z327 71),(R Z4047 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1098 u30 30),Z2048,Z3397⟩,⟨⟨Z574,Z4147,Z574,Z574⟩,(R u57 Z1254 57),(R (R Z2429 u107 107) u109 109),Z3617⟩,⟨Z768,Z1527,(R u120 Z2684 120),Z3868⟩⟩,⟨⟨⟨Z87,Z3983,Z87,Z87⟩,Z922,Z1845,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z386,Z4067,Z386,Z386⟩,Z1129,(R (R Z2194 u41 41) u59 59),Z3446⟩,⟨Z600,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u57 Z2497 57),Z3666⟩,⟨Z794,Z1545,(R u101 Z2736 101),Z3896⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,Z973,(R u101 Z1889 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u106 Z479 106),(R Z4097 u60 60),(R u106 Z479 106),(R u106 Z479 106)⟩,Z1183,Z2267,Z3512⟩,⟨(R Z678 u30 30),Z1424,(R Z2593 u122 122),Z3756⟩,⟨(R u1 Z823 1),Z1597,Z2788,Z3925⟩⟩,⟨⟨⟨Z262,(R Z4026 u107 107),Z262,Z262⟩,Z1021,Z1957,Z3325⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,(R u120 Z1221 120),(R u106 Z2366 106),Z3568⟩,⟨(R u7 Z720 7),Z1440,(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z877,(R u37 (R u1 Z1666 1) 37),(R u120 Z2834 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3969,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,(R (R Z1813 u97 97) u107 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,Z1103,(R u120 Z2056 120),Z3417⟩,⟨⟨Z583,Z4152,Z583,Z583⟩,(R (R Z1312 u28 28) u58 58),Z2439,Z3632⟩,⟨Z773,Z1532,Z2688,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,Z1861,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z410 u41 41),Z4072,(R Z410 u41 41),(R Z410 u41 41)⟩,(R u7 Z1141 7),Z2228,Z3458⟩,⟨Z612,(R (R Z1367 u31 31) u59 59),Z2554,Z3691⟩,⟨Z798,Z1550,Z2760,Z3902⟩⟩,⟨⟨⟨Z181,Z4010,Z181,Z181⟩,(R Z991 u28 28),(R u37 Z1907 37),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z483,Z4104,Z483,Z483⟩,Z1194,(R u37 Z2278 37),Z3524⟩,⟨Z685,Z1428,Z2607,Z3761⟩,⟨(R u65 Z843 65),Z1606,(R u120 Z2793 120),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z287,(R Z4031 u60 60),Z287,Z287⟩,Z1028,(R u37 (R u7 Z1973 7) 37),Z3333⟩,⟨⟨Z519,(R Z4126 u60 60),Z519,Z519⟩,Z1225,(R u106 Z2374 106),Z3574⟩,⟨(R u71 Z736 71),Z1446,Z2657,Z3820⟩,⟨Z881,Z1724,(R u128 (R u120 Z2887 120) 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,Z911,Z1821,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z344 7),(R Z4057 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1116,(R u106 (R u105 Z2150 105) 106),Z3432⟩,⟨⟨Z591,Z4157,Z591,Z591⟩,Z1328,(R Z2458 u64 64),Z3652⟩,⟨Z777,Z1536,(R u120 Z2692 120),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,Z1869,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z451,Z4077,Z451,Z451⟩,(R u71 Z1165 71),(R (R Z2244 u42 42) u60 60),Z3488⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R Z1389 u89 89) u123 123),(R Z2565 u58 58),Z3721⟩,⟨Z804,Z1584,Z2772,Z3906⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,(R Z995 u28 28),(R u37 Z1913 37),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z487 u73 73),Z4109,(R Z487 u73 73),(R Z487 u73 73)⟩,Z1209,Z2332,Z3534⟩,⟨Z700,Z1432,(R Z2618 u59 59),Z3775⟩,⟨Z865,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2798,Z3937⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,(R u101 (R u71 Z1999 71) 101),Z3341⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R u57 Z1239 57),Z2385,Z3579⟩,⟨(R u71 Z746 71),(R (R Z1471 u30 30) u31 31),Z2676,Z3830⟩,⟨Z891,(R u106 Z1749 106),(R u128 (R u120 Z2899 120) 128),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3961,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,(R u106 Z1756 106),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z320 71),(R Z4042 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,Z2026,Z3386⟩,⟨⟨(R Z570 u28 28),(R (R Z4144 u60 60) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1250 57),Z2394,Z3614⟩,⟨Z762,(R Z1497 u125 125),Z2681,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z1840,Z3166⟩,⟨⟨(R u71 Z367 71),Z4063,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1126,Z2188,Z3439⟩,⟨⟨Z597,(R Z4166 u60 60),Z597,Z597⟩,(R (R Z1338 u89 89) u122 122),Z2483,Z3660⟩,⟨Z788,Z1541,(R u37 Z2706 37),Z3885⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z968,(R u37 Z1880 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R Z465 u42 42),Z4089,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u71 Z1175 71),(R u106 Z2264 106),Z3508⟩,⟨Z670,Z1421,(R (R Z2589 u113 113) u122 122),Z3746⟩,⟨Z811,Z1592,(R u120 Z2783 120),Z3920⟩⟩,⟨⟨⟨Z192,Z4022,Z192,Z192⟩,Z1018,(R u101 Z1939 101),Z3322⟩,⟨⟨Z499,(R Z4117 u107 107),Z499,Z499⟩,(R u120 Z1217 120),Z2345,Z3563⟩,⟨(R u7 Z710 7),Z1437,(R Z2643 u113 113),Z3784⟩,⟨Z873,(R u128 Z1645 128),(R Z2829 u56 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,Z1773,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1100 u30 30),(R u120 Z2049 120),Z3408⟩,⟨⟨Z576,Z4148,Z576,Z576⟩,Z1288,(R (R Z2430 u107 107) u109 109),Z3618⟩,⟨Z770,Z1528,(R u120 Z2685 120),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3984,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,Z1848,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u1 Z389 1),Z4068,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),(R Z2195 u59 59),Z3449⟩,⟨Z602,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u57 Z2499 57),Z3668⟩,⟨Z795,Z1546,(R (R Z2748 u113 113) u125 125),Z3897⟩⟩,⟨⟨⟨Z164,Z4005,Z164,Z164⟩,Z974,(R u101 Z1896 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z480,Z4099,Z480,Z480⟩,Z1184,Z2268,Z3515⟩,⟨Z680,Z1425,Z2594,Z3758⟩,⟨(R u1 Z828 1),Z1598,(R u120 Z2790 120),Z3926⟩⟩,⟨⟨⟨Z264,Z4027,Z264,Z264⟩,Z1022,Z1958,Z3327⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,Z1222,(R u106 Z2368 106),Z3569⟩,⟨(R u7 Z723 7),Z1441,Z2647,Z3791⟩,⟨Z878,(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,(R (R Z1817 u97 97) u107 107),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z339 7),Z4053,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1104,(R u120 Z2057 120),Z3424⟩,⟨⟨Z588,Z4153,Z588,Z588⟩,(R (R Z1313 u30 30) u58 58),Z2442,Z3635⟩,⟨Z774,Z1533,Z2689,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z943,Z1865,Z3211⟩,⟨⟨Z440,Z4073,Z440,Z440⟩,(R u7 Z1145 7),Z2230,Z3467⟩,⟨(R Z621 u5 5),Z1373,Z2560,Z3716⟩,⟨Z799,Z1580,Z2762,Z3903⟩⟩,⟨⟨⟨Z182,Z4011,Z182,Z182⟩,(R Z992 u28 28),(R u37 Z1908 37),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R u106 Z484 106),(R Z4106 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1196,(R u37 Z2285 37),Z3528⟩,⟨Z687,Z1429,Z2613,Z3762⟩,⟨(R u65 Z849 65),(R (R (R Z1627 u28 28) u30 30) u31 31),(R u120 Z2794 120),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z290,Z4032,Z290,Z290⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z3335⟩,⟨⟨Z525,(R Z4127 u60 60),Z525,Z525⟩,(R u120 Z1226 120),(R Z2379 u109 109),Z3575⟩,⟨(R u71 Z739 71),Z1447,Z2663,Z3823⟩,⟨Z882,Z1728,(R u128 (R u120 Z2890 120) 128),(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,Z912,Z1825,(R u57 Z3116 57)⟩,⟨⟨Z360,Z4058,Z360,Z360⟩,Z1121,(R u106 (R u105 Z2152 105) 106),Z3433⟩,⟨⟨Z593,(R Z4159 u60 60),Z593,Z593⟩,Z1331,(R Z2459 u64 64),Z3653⟩,⟨Z778,Z1537,Z2693,Z3881⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z958,Z1870,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z452,Z4078,Z452,Z452⟩,(R u71 Z1167 71),(R u106 Z2260 106),Z3500⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R Z1390 u89 89) u123 123),(R Z2566 u58 58),Z3722⟩,⟨Z807,Z1585,Z2773,Z3907⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R Z996 u28 28),(R u37 Z1915 37),(R u128 Z3313 128)⟩,⟨⟨Z493,(R Z4111 u60 60),Z493,Z493⟩,Z1210,Z2333,Z3545⟩,⟨Z701,Z1433,(R Z2619 u59 59),Z3776⟩,⟨Z866,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2804,Z3938⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4036,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1056,(R u101 (R u71 Z2000 71) 101),Z3351⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R u57 Z1242 57),Z2386,Z3589⟩,⟨(R u71 Z748 71),(R Z1472 u30 30),Z2677,Z3833⟩,⟨Z892,Z1750,(R u128 (R u120 Z2900 120) 128),(R Z3957 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u106 Z1758 106),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,Z2029,Z3388⟩,⟨⟨(R Z571 u28 28),(R Z4145 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1251 57),Z2401,Z3615⟩,⟨Z764,(R (R Z1498 u89 89) u125 125),Z2682,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,Z1842,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1127,(R (R Z2191 u41 41) u59 59),Z3443⟩,⟨⟨Z598,Z4167,Z598,Z598⟩,(R (R Z1339 u89 89) u122 122),(R u57 Z2490 57),Z3663⟩,⟨Z790,Z1543,(R u37 Z2710 37),Z3886⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,Z970,(R u37 Z1885 37),(R u128 Z3296 128)⟩,⟨⟨Z477,Z4091,Z477,Z477⟩,Z1177,(R u106 Z2265 106),Z3509⟩,⟨(R Z675 u30 30),Z1422,(R (R Z2591 u113 113) u122 122),Z3749⟩,⟨(R u1 Z814 1),Z1594,Z2784,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z247,Z4023,Z247,Z247⟩,Z1019,(R u101 Z1940 101),Z3323⟩,⟨⟨Z500,Z4118,Z500,Z500⟩,Z1219,Z2349,Z3564⟩,⟨(R u7 Z714 7),Z1438,(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨Z875,(R u128 Z1648 128),(R Z2830 u56 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3966,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,Z1787,(R u128 Z3096 128)⟩,⟨⟨(R u71 Z331 71),Z4049,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1101 u30 30),(R u120 Z2053 120),Z3412⟩,⟨⟨Z579,(R Z4150 u60 60),Z579,Z579⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2435,Z3619⟩,⟨Z771,Z1529,(R u120 Z2686 120),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,Z1849,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4069,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),(R (R Z2196 u41 41) u59 59),Z3452⟩,⟨Z605,(R (R Z1365 u28 28) u59 59),Z2541,Z3670⟩,⟨Z796,Z1548,Z2753,Z3899⟩⟩,⟨⟨⟨Z178,Z4007,Z178,Z178⟩,Z977,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u106 Z481 106),Z4101,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1187,Z2269,Z3519⟩,⟨Z682,Z1426,Z2600,Z3759⟩,⟨Z833,Z1603,(R u120 Z2791 120),Z3927⟩⟩,⟨⟨⟨Z284,Z4028,Z284,Z284⟩,Z1023,(R u37 (R u7 Z1962 7) 37),Z3328⟩,⟨⟨Z514,Z4122,Z514,Z514⟩,(R u120 Z1223 120),(R u106 Z2372 106),Z3570⟩,⟨(R Z728 u31 31),Z1442,Z2650,Z3792⟩,⟨Z879,(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3972 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1818,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z341 7),Z4054,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1107,(R u106 (R u105 Z2144 105) 106),Z3425⟩,⟨⟨Z589,(R Z4155 u60 60),Z589,Z589⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2448,Z3645⟩,⟨Z775,Z1534,(R u120 Z2690 120),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,Z1867,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z443,Z4074,Z443,Z443⟩,(R u7 Z1148 7),Z2232,Z3469⟩,⟨(R Z625 u5 5),Z1384,(R Z2562 u58 58),Z3718⟩,⟨Z801,Z1581,Z2770,Z3904⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z993,(R u37 Z1911 37),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u106 Z485 106),Z4107,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1199,(R u37 Z2291 37),Z3530⟩,⟨Z694,Z1430,(R Z2615 u59 59),Z3763⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u120 Z2795 120),Z3935⟩⟩,⟨⟨⟨Z293,Z4033,Z293,Z293⟩,(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),Z3337⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4128,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R u120 Z1227 120),Z2382,Z3577⟩,⟨(R u71 Z742 71),(R (R Z1469 u30 30) u31 31),(R u120 Z2674 120),Z3824⟩,⟨Z884,Z1731,(R u128 (R u120 Z2894 120) 128),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3977 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z914,Z1831,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z362 71),Z4059,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1123,(R u106 Z2154 106),Z3434⟩,⟨⟨Z594,Z4160,Z594,Z594⟩,(R Z1335 u89 89),(R Z2460 u64 64),Z3654⟩,⟨Z780,Z1538,Z2697,Z3882⟩⟩,⟨⟨⟨Z155,(R Z3996 u60 60),Z155,Z155⟩,Z961,(R u37 Z1873 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z454,Z4079,Z454,Z454⟩,(R u71 Z1169 71),(R u106 Z2261 106),Z3501⟩,⟨Z652,(R (R Z1391 u89 89) u123 123),(R Z2567 u58 58),Z3724⟩,⟨Z808,Z1586,(R Z2776 u56 56),Z3909⟩⟩,⟨⟨⟨Z188,Z4017,Z188,Z188⟩,Z999,(R u101 Z1933 101),Z3317⟩,⟨⟨Z494,Z4112,Z494,Z494⟩,(R u120 Z1212 120),Z2339,Z3546⟩,⟨Z703,Z1434,(R Z2620 u59 59),Z3778⟩,⟨Z868,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2806,Z3939⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4038,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1058,Z2011,Z3382⟩,⟨⟨Z551,(R Z4140 u107 107),Z551,Z551⟩,(R u57 Z1244 57),Z2388,Z3591⟩,⟨Z754,Z1487,(R u120 Z2678 120),Z3835⟩,⟨Z894,(R u106 Z1752 106),(R u128 (R u120 Z2902 120) 128),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
