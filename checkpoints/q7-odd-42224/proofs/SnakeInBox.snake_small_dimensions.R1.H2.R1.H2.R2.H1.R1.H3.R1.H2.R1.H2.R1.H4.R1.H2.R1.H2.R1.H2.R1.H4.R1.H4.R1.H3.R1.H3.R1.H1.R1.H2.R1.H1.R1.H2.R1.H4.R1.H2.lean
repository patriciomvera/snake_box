import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2292494 : Store4 := (node (node (node (node (node (lf 1204357) (lf 29140413874196) (lf 131407143297191) (lf 117661971955796)) (node (lf 99516339658901) (lf 35738356162593) (lf 62129856946225) (lf 99516339658901)) (node (lf 10671579287) (lf 132506252353681) (lf 140754603065534) (lf 10671579287)) (node (lf 128104447402149) (lf 139103322218715) (lf 109961363914776) (lf 128104447402149))) (node (node (lf 110510650499205) (lf 104465886920854) (lf 7584161833) (lf 138553901154406)) (node (lf 963857191877664914) (lf 117111747322053) (lf 9445818463007429755056) (lf 963857191877664914)) (node (lf 123705863954585) (lf 990910679573102740) (lf 1157564758318907584) (lf 123705863954585)) (node (lf 11879669925) (lf 9298154428528259072156) (lf 131951865233436) (lf 11879669925))) (node (node (lf 112710479093893) (lf 12819194011) (lf 16040943787) (lf 112710479093893)) (node (lf 119309428007061) (lf 7969930299079227113608) (lf 1040503) (lf 119309428007061)) (node (lf 11476983971) (lf 119311441764505) (lf 3227973) (lf 11476983971)) (node (lf 16040452267) (lf 53332690051105) (lf 109963242962996) (lf 16040452267))) (node (node (lf 10403094675) (lf 17114341567) (lf 69826572574827) (lf 10403094675)) (node (lf 51131384602653) (lf 14832738501) (lf 68727664902236) (lf 51131384602653)) (node (lf 127005338443943) (lf 122060556427418) (lf 1474612) (lf 127005338443943)) (node (lf 11879653521) (lf 843875) (lf 139650191573046) (lf 11879653521)))) (node (node (node (lf 10000343173) (lf 101167217803412) (lf 127558852591782) (lf 138552693194836)) (node (lf 117110136316053) (lf 35738154827808) (lf 508967238012370992) (lf 117110136316053)) (node (lf 14966579351) (lf 5839167571) (lf 141304359002353) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 139103053766813) (lf 131951596797976) (lf 6789194545579406164104))) (node (node (lf 92919001391241) (lf 106115288719529) (lf 7584161865) (lf 139654889193596)) (node (lf 262169) (lf 112163609419908) (lf 974899) (lf 262169)) (node (lf 123705863938201) (lf 7919558738) (lf 3227925) (lf 123705863938201)) (node (lf 15906250893) (lf 123710025195735) (lf 100066832859176) (lf 15906250893))) (node (node (lf 1433759) (lf 12752076954) (lf 8389501035) (lf 1433759)) (node (lf 7969714099905612644488) (lf 8560262142083443753096) (lf 8523800679) (lf 7969714099905612644488)) (node (lf 160532187643941) (lf 123709622493385) (lf 3260747) (lf 160532187643941)) (node (lf 8781505959783715651750) (lf 53332622835744) (lf 126455917625396) (lf 8781505959783715651750))) (node (node (lf 29139004497941) (lf 140200686117039) (lf 140203907735787) (lf 29139004497941)) (node (lf 121506572230797) (lf 8707854109071898083468) (lf 16980484317) (lf 121506572230797)) (node (lf 127005875364007) (lf 68725718605909) (lf 1736788) (lf 127005875364007)) (node (lf 16174686353) (lf 7315431461) (lf 123158187999296) (lf 16174686353)))) (node (node (node (lf 11074117765) (lf 7919296562) (lf 860263) (lf 131955757547606)) (node (lf 7822230218758660702340) (lf 1153027620231119008) (lf 132507192107217) (lf 7822230218758660702340)) (node (lf 53328528777241) (lf 51132995510293) (lf 141304358904001) (lf 53328528777241)) (node (lf 8560118009301034123400) (lf 139103322218701) (lf 98966515908636) (lf 8560118009301034123400))) (node (node (lf 756688309946753156) (lf 106115288703129) (lf 132506789404873) (lf 756688309946753156)) (node (lf 119307280507029) (lf 15436677319) (lf 811091) (lf 119307280507029)) (node (lf 106113677861009) (lf 122060287959238) (lf 3260715) (lf 106113677861009)) (node (lf 129754184630412) (lf 140202833862815) (lf 117659019165736) (lf 129754184630412))) (node (node (lf 10805715081) (lf 68723839311901) (lf 139104396091627) (lf 10805715081)) (node (lf 7969822190145161560200) (lf 1925339) (lf 7986798647) (lf 7969822190145161560200)) (node (lf 12148088997) (lf 1008925627905638600) (lf 3211615) (lf 12148088997)) (node (lf 167133284139057) (lf 123709890961617) (lf 105565330604086) (lf 167133284139057))) (node (node (lf 1243022086335823893) (lf 17114325175) (lf 140203907735727) (lf 1243022086335823893)) (node (lf 990879889489084564) (lf 1513271053890756684) (lf 69826438225983) (lf 990879889489084564)) (node (lf 1035927981531652258) (lf 68725987057741) (lf 1966192) (lf 1035927981531652258)) (node (lf 132504104607889) (lf 59380607778852) (lf 139650862661696) (lf 132504104607889)))) (node (node (node (lf 13221798021) (lf 855785096552431766) (lf 7047274569) (lf 131956428636256)) (node (lf 118208171548823) (lf 5167980613) (lf 9445818464107210014896) (lf 118208171548823)) (node (lf 88521357631641) (lf 50583239688212) (lf 141304224555201) (lf 88521357631641)) (node (lf 15772016811) (lf 121510330736797) (lf 116558702215196) (lf 15772016811))) (node (node (lf 112709673787525) (lf 864792845495992472) (lf 128108541313192) (lf 112709673787525)) (node (lf 119307280507017) (lf 6979977289) (lf 2072789) (lf 119307280507017)) (node (lf 7084274890716363292816) (lf 999917878962077846) (lf 3244349) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 1008928926708973726) (lf 138549740404776) (lf 12819243183))) (node (node (lf 14027071633) (lf 69823350956087) (lf 16980517101) (lf 14027071633)) (node (lf 10671579283) (lf 7315628109) (lf 8389615707) (lf 10671579283)) (node (lf 810740302977712260) (lf 6241869907) (lf 3219847) (lf 810740302977712260)) (node (lf 106114751783081) (lf 9445746397716005191840) (lf 123157516910646) (lf 106114751783081))) (node (node (lf 117108257235091) (lf 140200551833759) (lf 1144046262788374702) (lf 117108257235091)) (node (lf 10805829787) (lf 132505178579089) (lf 572024230268092478) (lf 10805829787)) (node (lf 6979715113) (lf 68725718491165) (lf 92369177608216) (lf 6979715113)) (node (lf 29140480991253) (lf 64878166204514) (lf 126457259802696) (lf 29140480991253))))) (node (node (node (node (lf 1335429) (lf 32988905898004) (lf 130857454854342) (lf 123159530176596)) (node (lf 117108525703317) (lf 35738289143856) (lf 62129722499121) (lf 117108525703317)) (node (lf 12819095707) (lf 1080987069898653896) (lf 140754602934462) (lf 12819095707)) (node (lf 97318121824393) (lf 123709890977949) (lf 116558433779736) (lf 97318121824393))) (node (node (lf 92919001325701) (lf 106115288719541) (lf 860233) (lf 139653412798566)) (node (lf 1253401) (lf 112713432342661) (lf 1007735) (lf 1253401)) (node (lf 123708011454623) (lf 1761367) (lf 1157563658807279808) (lf 123708011454623)) (node (lf 15906201765) (lf 1826911) (lf 138548935098396) (lf 15906201765))) (node (node (lf 13758603405) (lf 12752076954) (lf 130857723322538) (lf 13758603405)) (node (lf 119309428072601) (lf 8560226109437932765320) (lf 974951) (lf 119309428072601)) (node (lf 93469629776035) (lf 123709622509769) (lf 3162443) (lf 93469629776035)) (node (lf 12819226791) (lf 53332689952801) (lf 116560312827956) (lf 12819226791))) (node (node (lf 10403111059) (lf 106115691372719) (lf 69826572574823) (lf 10403111059)) (node (lf 121506840682651) (lf 13758931085) (lf 68727664902204) (lf 121506840682651)) (node (lf 127005875314855) (lf 1810525) (lf 1490998) (lf 127005875314855)) (node (lf 16174686377) (lf 876643) (lf 109964048269376) (lf 16174686377)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 130857387475110) (lf 139652204838996)) (node (lf 99516339626117) (lf 141300197744817) (lf 508966138500743216) (lf 99516339626117)) (node (lf 14966841503) (lf 6107603027) (lf 141304359002337) (lf 14966841503)) (node (lf 8560118009301034123428) (lf 123709890928845) (lf 138548666662936) (lf 8560118009301034123428))) (node (node (lf 110511187435657) (lf 106115288719513) (lf 7584161833) (lf 110511187435657)) (node (lf 2147688468) (lf 116561924366468) (lf 1007715) (lf 2147688468)) (node (lf 106113677893777) (lf 7919616087) (lf 3326229) (lf 106113677893777)) (node (lf 15906152589) (lf 140202833862875) (lf 105564391079976) (lf 15906152589))) (node (node (lf 11678236816) (lf 1392794) (lf 8389533805) (lf 11678236816)) (node (lf 7969822190145161576596) (lf 181426532859980) (lf 8523800663) (lf 7969822190145161576596)) (node (lf 11342749859) (lf 123709622493337) (lf 3342667) (lf 11342749859)) (node (lf 1450033) (lf 53332488618016) (lf 131953475846196) (lf 1450033))) (node (node (lf 46731190542357) (lf 140200686117023) (lf 132507192090799) (lf 46731190542357)) (node (lf 121506840682637) (lf 1712209) (lf 140754468831452) (lf 121506840682637)) (node (lf 819750800968704162) (lf 68725718605853) (lf 1753174) (lf 819750800968704162)) (node (lf 106114751733905) (lf 59380608024644) (lf 126456722931776) (lf 106114751733905)))) (node (node (node (lf 13221601413) (lf 7919353911) (lf 7047274569) (lf 138552827412566)) (node (lf 100615582834835) (lf 1153027620231053472) (lf 132507192107185) (lf 100615582834835)) (node (lf 53330676293661) (lf 50583239802948) (lf 141304358772929) (lf 53330676293661)) (node (lf 8560118009301034107016) (lf 123709890863261) (lf 100066027552796) (lf 8560118009301034107016))) (node (node (lf 900803498022609028) (lf 101716973658265) (lf 132506789404841) (lf 900803498022609028)) (node (lf 88520954929289) (lf 15436792007) (lf 811059) (lf 88520954929289)) (node (lf 123705863905425) (lf 999917878962077846) (lf 3211569) (lf 123705863905425)) (node (lf 129753781928076) (lf 140202699612375) (lf 123156577386536) (lf 129753781928076))) (node (node (lf 11879456905) (lf 68723570810909) (lf 16175177963) (lf 11879456905)) (node (lf 10671595675) (lf 15705260236) (lf 7986667575) (lf 10671595675)) (node (lf 11342749829) (lf 1008925627905638552) (lf 3211631) (lf 11342749829)) (node (lf 11879702697) (lf 123709890896033) (lf 109963377180726) (lf 11879702697))) (node (node (lf 1243039678521868309) (lf 17114325167) (lf 140203773485287) (lf 1243039678521868309)) (node (lf 990879889489084556) (lf 132505178579145) (lf 572024230805094494) (lf 990879889489084556)) (node (lf 1384489) (lf 68725987057693) (lf 2064508) (lf 1384489)) (node (lf 8855301943827497287824) (lf 1892455) (lf 116561655005256) (lf 8855301943827497287824)))) (node (node (node (lf 7231862348606289805445) (lf 104465954168998) (lf 7047274537) (lf 138553498501216)) (node (lf 118209782161559) (lf 5704851525) (lf 8892402629997261095088) (lf 118209782161559)) (node (lf 106113677910173) (lf 14832836821) (lf 141303419248833) (lf 106113677910173)) (node (lf 1400995) (lf 139103053717661) (lf 117658213859356) (lf 1400995))) (node (node (lf 10537279629) (lf 833265998702641304) (lf 7449976939) (lf 10537279629)) (node (lf 119309428007063) (lf 57179973951556) (lf 2072757) (lf 119309428007063)) (node (lf 8265006124671624773776) (lf 122060220711062) (lf 3277117) (lf 8265006124671624773776)) (node (lf 16040468655) (lf 1144037465621479582) (lf 139649252048936) (lf 16040468655))) (node (node (lf 14027202705) (lf 12953575607) (lf 16175177933) (lf 14027202705)) (node (lf 981871590655615122) (lf 14027432133) (lf 8523833451) (lf 981871590655615122)) (node (lf 100616656707747) (lf 14967087323) (lf 1245208) (lf 100616656707747)) (node (lf 132503030849705) (lf 9445746397716005126304) (lf 126456051843126) (lf 132503030849705))) (node (node (lf 99516339626131) (lf 9371810785588483047582) (lf 1144046262788341934) (lf 99516339626131)) (node (lf 10805829783) (lf 132506252353737) (lf 572022031244836926) (lf 10805829783)) (node (lf 57177826205732) (lf 105180088500219139439820828) (lf 98966247473176) (lf 57177826205732)) (node (lf 33538661720085) (lf 64878568865895) (lf 131954818023496) (lf 33538661720085))))) (node (node (node (node (lf 1335443) (lf 12416622741) (lf 130857454854310) (lf 126458065109076)) (node (lf 99516071190661) (lf 35738289143840) (lf 508967238281003088) (lf 99516071190661)) (node (lf 14966579355) (lf 1008921229187940496) (lf 1153061708313116862) (lf 14966579355)) (node (lf 97318121808009) (lf 139103053766869) (lf 117657945423896) (lf 97318121808009))) (node (node (lf 110511187370117) (lf 101717107974313) (lf 860201) (lf 138554572243056)) (node (lf 2147688468) (lf 117111478853765) (lf 974947) (lf 2147688468)) (node (lf 88521223381137) (lf 64877494984786) (lf 3187075) (lf 88521223381137)) (node (lf 15906201741) (lf 69825498701911) (lf 139648446742556) (lf 15906201741))) (node (node (lf 1302673) (lf 1556650) (lf 1941613) (lf 1302673)) (node (lf 119309428007049) (lf 8560262138234951729288) (lf 974935) (lf 119309428007049)) (node (lf 1351717) (lf 123709622509721) (lf 3195211) (lf 1351717)) (node (lf 16040452263) (lf 53332622934096) (lf 117659824472116) (lf 16040452263))) (node (node (lf 84672462880915) (lf 106115691372703) (lf 1648379043718709350) (lf 84672462880915)) (node (lf 86322065875085) (lf 15906611405) (lf 68727664771132) (lf 86322065875085)) (node (lf 100617059360931) (lf 53332555817045) (lf 1572928) (lf 100617059360931)) (node (lf 12953460881) (lf 7315677221) (lf 116561118134336) (lf 12953460881)))) (node (node (node (lf 13221568645) (lf 64875347238962) (lf 1908841) (lf 123159664394326)) (node (lf 117108525670533) (lf 869299194036617376) (lf 132507192107241) (lf 117108525670533)) (node (lf 1318945) (lf 1744981) (lf 141304359002305) (lf 1318945)) (node (lf 8560081976655523119240) (lf 139103322218709) (lf 139648178307096) (lf 8560081976655523119240))) (node (node (lf 110512261177481) (lf 101717107875993) (lf 62129453998121) (lf 110512261177481)) (node (lf 84122774184073) (lf 127008023060679) (lf 1007699) (lf 84122774184073)) (node (lf 123705863938193) (lf 122610110881943) (lf 3277089) (lf 123705863938193)) (node (lf 96768433094796) (lf 140202833862871) (lf 109962437656616) (lf 96768433094796))) (node (node (lf 9731940489) (lf 35738221977629) (lf 68727060930637) (lf 9731940489)) (node (lf 7969822186296669536392) (lf 1794253) (lf 8523800631) (lf 7969822186296669536392)) (node (lf 99517145063587) (lf 119311307448473) (lf 3178833) (lf 99517145063587)) (node (lf 62126769446953) (lf 123710025212113) (lf 138550545711156) (lf 62126769446953))) (node (node (lf 46732801155093) (lf 12819292335) (lf 140203907735783) (lf 46732801155093)) (node (lf 121506572181645) (lf 62128917192777) (lf 2089087) (lf 121506572181645)) (node (lf 1035923583082487970) (lf 68725987057749) (lf 1835104) (lf 1035923583082487970)) (node (lf 132504104607913) (lf 59380608024612) (lf 131954281152576) (lf 132504104607913)))) (node (node (node (lf 11074183301) (lf 105015777091735) (lf 7047274537) (lf 139652339056726)) (node (lf 118207768879251) (lf 1153027619828400288) (lf 132507192074417) (lf 118207768879251)) (node (lf 53330676293657) (lf 50583239802900) (lf 141304224686305) (lf 53330676293657)) (node (lf 2441259) (lf 139103322218653) (lf 105563585773596) (lf 2441259))) (node (node (lf 86321394720901) (lf 106115288604825) (lf 128108608430249) (lf 86321394720901)) (node (lf 101715631349911) (lf 57179973951556) (lf 679987) (lf 101715631349911)) (node (lf 123708011454617) (lf 122060287959190) (lf 3260721) (lf 123708011454617)) (node (lf 129754184581260) (lf 140202699612319) (lf 126455112319016) (lf 129754184581260))) (node (node (lf 14026940553) (lf 1423172670715232284) (lf 16980484331) (lf 14026940553)) (node (lf 10537361555) (lf 7315529805) (lf 8523849851) (lf 10537361555)) (node (lf 99517145063557) (lf 1794139) (lf 3285391) (lf 99517145063557)) (node (lf 12953460911) (lf 9445746397716005191888) (lf 116560447045686) (lf 12953460911))) (node (node (lf 86321931657363) (lf 17114325151) (lf 140203773452463) (lf 86321931657363)) (node (lf 990878240020267148) (lf 132506252353741) (lf 572024230805094462) (lf 990878240020267148)) (node (lf 57177826205732) (lf 68725718556749) (lf 2080894) (lf 57177826205732)) (node (lf 3691421747) (lf 531485236149411938) (lf 117661166649416) (lf 3691421747)))) (node (node (node (lf 84122371432581) (lf 104465954168982) (lf 925801) (lf 139653010145376)) (node (lf 118209782145171) (lf 5704884293) (lf 9445818464107209818288) (lf 118209782145171)) (node (lf 123705863954589) (lf 14564368533) (lf 1157564759124345056) (lf 123705863954589)) (node (lf 15771984035) (lf 139103053652125) (lf 123155772080156) (lf 15771984035))) (node (node (lf 112710479126669) (lf 864792845495894168) (lf 4501501009324950700074) (lf 112710479126669)) (node (lf 119307817394325) (lf 119310502125705) (lf 1745077) (lf 119307817394325)) (node (lf 11208532131) (lf 123709622509781) (lf 3326269) (lf 11208532131)) (node (lf 11745452199) (lf 1144036915530088606) (lf 100067638165556) (lf 11745452199))) (node (node (lf 7674638256168252833928) (lf 12953575599) (lf 16980484301) (lf 7674638256168252833928)) (node (lf 1286173) (lf 14832771277) (lf 8523833435) (lf 1286173)) (node (lf 127004935774371) (lf 14832853147) (lf 1277980) (lf 127004935774371)) (node (lf 132504104607919) (lf 9445746397715736690848) (lf 131953610063926) (lf 132504104607919))) (node (node (lf 117108525670547) (lf 1581121) (lf 1974385) (lf 117108525670547)) (node (lf 12819112095) (lf 123709085524113) (lf 141304358756543) (lf 12819112095)) (node (lf 97318121824421) (lf 105181121531399715726917660) (lf 100065759117336) (lf 97318121824421)) (node (lf 32988906012708) (lf 131407277777095) (lf 138551887888456) (lf 32988906012708))))) (node (node (node (node (lf 10872832132) (lf 12148056213) (lf 1071984270166769830) (lf 131955623329876)) (node (lf 117108257235077) (lf 35738289045536) (lf 508967238281003056) (lf 117108257235077)) (node (lf 12819095703) (lf 1080978823225868432) (lf 140203706269886) (lf 12819095703)) (node (lf 128105521160357) (lf 121510733455517) (lf 126454038577176) (lf 128105521160357))) (node (node (lf 110512261111941) (lf 101717107974297) (lf 7047028777) (lf 139654083887216)) (node (lf 204820) (lf 116561924391109) (lf 974931) (lf 204820)) (node (lf 106113677893785) (lf 64877494984786) (lf 3285391) (lf 106113677893785)) (node (lf 15906250917) (lf 1576312652513886294) (lf 98967321215016) (lf 15906250917))) (node (node (lf 1433745) (lf 1556634) (lf 7584194667) (lf 1433745)) (node (lf 6789122479188201341064) (lf 8560262142083443769480) (lf 974903) (lf 6789122479188201341064)) (node (lf 3557105701) (lf 119311441666201) (lf 3244363) (lf 3557105701)) (node (lf 16040583343) (lf 53332622934048) (lf 123157382692916) (lf 16040583343))) (node (node (lf 1220629) (lf 140200686117047) (lf 132507192090855) (lf 1220629)) (node (lf 121506572230805) (lf 14832738445) (lf 68726725247036) (lf 121506572230805)) (node (lf 127005875298467) (lf 68725987057755) (lf 1638472) (lf 127005875298467)) (node (lf 16174817457) (lf 7315726373) (lf 117660629778496) (lf 16174817457)))) (node (node (node (lf 10000375941) (lf 64875347238962) (lf 7584161895) (lf 126458199326806)) (node (lf 117110136348821) (lf 1153027620231119024) (lf 141303419363565) (lf 117110136348821)) (node (lf 35736342732825) (lf 46734814781461) (lf 141304358904033) (lf 35736342732825)) (node (lf 8560118005452542083208) (lf 123709890928797) (lf 92369446043676) (lf 8560118005452542083208))) (node (node (lf 110512261243017) (lf 106115288703145) (lf 7047028777) (lf 110512261243017)) (node (lf 101715094462613) (lf 14362935495) (lf 1007667) (lf 101715094462613)) (node (lf 123708011454621) (lf 122609976533143) (lf 3227941) (lf 123708011454621)) (node (lf 129754184630436) (lf 123710025162911) (lf 116559507521576) (lf 129754184630436))) (node (node (lf 10805715085) (lf 68723839311925) (lf 8389501005) (lf 10805715085)) (node (lf 7969822190145161576584) (lf 1925325) (lf 7986798679) (lf 7969822190145161576584)) (node (lf 12148056227) (lf 123709622395033) (lf 3277149) (lf 12148056227)) (node (lf 167133284016168) (lf 123710025212065) (lf 139650057355316) (lf 167133284016168))) (node (node (lf 46732801187861) (lf 12819292319) (lf 132507192058031) (lf 46732801187861)) (node (lf 720662262378037388) (lf 1513271052884082760) (lf 69827243663455) (lf 720662262378037388)) (node (lf 1035927981531660455) (lf 53332555767837) (lf 1884262) (lf 1035927981531660455)) (node (lf 132503030800529) (lf 57181181870116) (lf 138551351017536) (lf 132503030800529)))) (node (node (node (lf 13221666949) (lf 105015642742935) (lf 62129454243881) (lf 126458870415456)) (node (lf 100615985504407) (lf 1613893) (lf 9445818464107210014928) (lf 100615985504407)) (node (lf 1297089471455658008) (lf 46734747664404) (lf 141304224686273) (lf 1297089471455658008)) (node (lf 1433771) (lf 139103053717709) (lf 109961632350236) (lf 1433771))) (node (node (lf 9731940485) (lf 864792845495992488) (lf 132506789159081) (lf 9731940485)) (node (lf 119307817394327) (lf 6979919940) (lf 549504032302579762) (lf 119307817394327)) (node (lf 123708011454609) (lf 118761685827734) (lf 3326257) (lf 123708011454609)) (node (lf 11879702695) (lf 140202699579551) (lf 131952670539816) (lf 11879702695))) (node (node (lf 11879587985) (lf 1564735) (lf 139104396091597) (lf 11879587985)) (node (lf 14698127515) (lf 6241755205) (lf 8389615723) (lf 14698127515)) (node (lf 12148056197) (lf 6376104027) (lf 3252619) (lf 12148056197)) (node (lf 16174686383) (lf 8302034753247350751392) (lf 117659958689846) (lf 16174686383))) (node (node (lf 99516071190675) (lf 140200551833775) (lf 1144046262788374758) (lf 99516071190675)) (node (lf 990879889489035404) (lf 123709085556881) (lf 572024230804963390) (lf 990879889489035404)) (node (lf 6979657764) (lf 68725718556701) (lf 85772107743256) (lf 6979657764)) (node (lf 1482805) (lf 531485236149411938) (lf 123158724870216) (lf 1482805)))) (node (node (node (lf 92918464454789) (lf 101167352037526) (lf 7584161865) (lf 131956831289446)) (node (lf 118209782210711) (lf 1459212463857270853) (lf 9445818464106941382832) (lf 118209782210711)) (node (lf 106113677910169) (lf 14832804037) (lf 1157564759124345024) (lf 106113677910169)) (node (lf 1925291) (lf 9298167940976811344076) (lf 126454307012636) (lf 1925291))) (node (node (lf 10537246853) (lf 864792845361676440) (lf 16040960235) (lf 10537246853)) (node (lf 101715094446217) (lf 8560262142083443769540) (lf 16913170612) (lf 101715094446217)) (node (lf 11476967587) (lf 119311441764553) (lf 3350935) (lf 11476967587)) (node (lf 12819226795) (lf 1843297) (lf 105565196386356) (lf 12819226795))) (node (node (lf 10134659219) (lf 12953575583) (lf 1957999) (lf 10134659219)) (node (lf 33537319477269) (lf 15906513101) (lf 2072701) (lf 33537319477269)) (node (lf 100617059377319) (lf 14967070875) (lf 1376296) (lf 100617059377319)) (node (lf 12953460905) (lf 9445746396616225063072) (lf 138550679928886) (lf 12953460905))) (node (node (lf 86321931657349) (lf 35738356260897) (lf 62129856946257) (lf 86321931657349)) (node (lf 14966595743) (lf 132505178546321) (lf 140754603065566) (lf 14966595743)) (node (lf 92919941079177) (lf 123709890978005) (lf 105563317338136) (lf 92919941079177)) (node (lf 32988906012692) (lf 131407277777063) (lf 139651399532616) (lf 32988906012692))))))
set_option maxRecDepth 524288 in
private def p2292494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14da295c53f0a5514be2ab852e8a53155c29445598ab21b023c9c22d0f251da621b8768854b0d3415246f788aa1bda403c4110dbd19ee114867a8ed710cc3b5480584e2141a328c1bd0ca1018607380609007118c39b48018e8e13923ffc513075a0f623fec2530ff70ddc3ba42c5855a0b123fcc16103911fde00f81888feb118c27a419d833a06ba3f9c45f07ed1fc61b684e08fdf0a6c1f8468188560fb202bc0570d011fb61b684e48fd7027410e47e987da1f9e25982008f870db43e1874a8fcb0784025479986da1e643a5465381aa091a0ebc1e903ae012a2aac1970489154e0cd82448a8b00ac3294465874613da165c2cb08ca15142ac85528a6b0d3c17d83d68a5b14d42aa852c8fc7027c10e47e1845608723efc2e505ce06c23eec25309c91f6e12d828c8667026c19947d9805e03423ebc4690a011f5626a84e08fa7051c2bc47d180da07fa3e7c06d0ecd1f36036863a8f970984122430f861e0c4a3e4c51108da12623e3c45f09091efe3df81b08f8712b43e14339855a0ce23e2c4d50f87112c27047c1828a11140da47bf888a1382391c4c10e451bce0fa86f28f7b0d7412347bb898a131c2eb465385fe194a3dcc03b01dd1ede22d849c8f6b07dc3d9c4df0dc91ec612b82928f5f10c4236849e8f5b01bc18a47ab828e1b7a3d4c10d05250e8606e83a08f4f07d432347a580da0c523d1c06d0e591e8615683308f3f067c122479d828e08023cdc10700c91e6625684e0861f12c418783ee8f2f025419a479581360cd23c9c21d0436025c3514791893e12843c7c2e5087e0b4a3c6c2570f17117c27a470d89821c323c4c26504c6012a3c3c4c70bb51e16037872c8cf307ac33c427984ee09e402547838136033a3c0c02900b91dfe272877d895a0c4a3bdc30906511de6176848a8eef1b3c0fe477589aa13923b9c3a306691dc60a5819b03591dbe0cd81428edb0354078476b82c211bc202476983de00b40c847678d9e07fa3b2c4d509ed1d8e01d87628da71b343698763824a03da2a0c5570a811d8627384e103f61be23afc46d080519f6114867c8ebb077c147475b80de1d063a081fe8eb30dcc2724757845e08223aac24f0be1152e2a582ca8ea7051c210817a81fb07d410840f981f203f41234751849e07f233fc21f043a070c33f42bd866a0af419d474f80da02aa3a6c29b062d0b1601782c48e970db418a4749855a100a3a3c4ad06291d160a386388e3f0a6c38f474384021d0625a83148e7f0e8c19d473d89a6083a121c0d304851cee09586848e7307940ea804a8e6f0f841fa473580ce07fa399c06904011bee22e86fa8e63058c10d428982260a22397c36f06291cb618483148e5701ac387472985da0f2a393c36306311c9604e821e8e47131c2f045478a8e0b2a390c3630e291c7e1f083ea8e3b026c19b471b822a029238cc06f0e2f0dbc38a4677853619da38ac29b06311c4e04d821c8e23095c10d470f822202aa386c4c30c451c2e04d822d04391c2602180f68e0f01b418b470580da0802381c1ed09411c0605981888dff056c10d45498a9e149e16585270a911bf61f083f88df7010c0da46f989560fb237bc19f036519660908658857310b417682b88deb026c10f46f389a20832378c25b048d0186030835d01b51bbe22584e28ddb03fc02b804a8133026419a46eb88a2125a374c46708051b9e086828483b7076c02542a5804a0a94162454382c61012160c0c9065e0b020eec1f103ba012a0ddc0570376012a292c5250a860b2a372c30d097d1b8e04d86908dc3118c1d284f88dbf0f841f646dd856610d415746db89aa138a0e0c43f08f2071c0e082448db304141af83ba8daf0c2419344fb83fe12d418b44f989f6128c27c46d5895212bc27b46d380761b32368c1df0d751b3e25784e48d9b1afc365c04b0d93034c13782468d7f065c35f46c783860642347c22f0d1d1b16156833a8d87035403246c18a8a0b2a35fc26d048918d613986348d7b0eb428146bb8296062235cc36d06311ade0cd824a8d6b09bc10e468584ba1a12359c3a509ed1a76123824b01fa1a72358c1d300951abe138821c8d5b065c13982448d57057c13682188d530bec1a783de8d4f064409e81928d4b096c10e46a382be012a350c24f0b151a7e0cd81ae8d3b06fc025469b849a080a34cc1e308b2128234bc15103c6064a34ac163031d1a4e23685008d230ab419b468f83be05440c9468d82b6087a345c2670a011a261f0841107dd1a1e31c85d48d0b097c025467d82be19f2341c15b04311a060dc867f81fa012a33ec263043119ee0ec815f032119e60ec804a85570b1c16282db055519de18483168ceb09442734673855a1022338c1df03c617b2337c34d00f20332336c233046a16fa335c2fb058d19a617d83de8a6315542984667846208cc2d54665897612f430446638436087c08380a08cc30dbc08983c68cbf106c0ba465d82c6102232dc37709c91966099804a8caf034c123465586e60f1a329c03b00b919460a081708c9f079c149464d824604dc025464b828a07f2324c2710a05191e0a381fc8c8b0454142464386020f6a320c03b036918fe0fa820e8c7b09c42e9463b83ea07fa31cc1f5040118de11a82948c6b09d40254633825a04740254631829a0554003462f8866058c0c8462d85360c4a315c4b30419) (ReplayFast.packedGroup 6 0x25aa417c5cb0b8220bc2d34985930a0a1a4c3c24f0505261608a82830d4215ea0d5c19b12ee010c01d82d30d0a18d412581030d9a09ec46c81c70356110a4c1c19b0296209412588d912ff040c0254415837225fa207c40f082a108430f440f8b6e103c2da4981833623640d6897f901a09ea4bec97d0b5a16dc20f83f092fb25f421084270bf525f61f885cb049e080a1f8c44b07e125ee2f685e3105e16aa4bcc4a309c525de06b86b692eb14ec12a4973912a235c1f6897180ce0514104496f85b60c824b6c49f05be12624b5c941036125a621184b1853612c24b3c0d701e5259622884ea92c70a6c15d4961807e06d24afc151041125762a5853d04a9256e1c982d292b30e641c382d292af065c0d6495581ae091a4a9c12b006a03da4a8c45105a5253e03b81290ed9253625781fc9297113c1b884e692930eb41a283d8928f053c4a2c157000d250e0a5876e9283116c2ab493f833e114c233844291fb035c1b04489883a122243dc24d05111eae11488fc882f105c3d546e3868e1b8a3fbc4d910f51c7e0f087f68827104c38f48f98a2223e245dc431117524f628b8830927703dc078803f127303540034937828205b249ac1cd02e920de1f08413106d24ce0cf824a92630bac1e5492f888a139a496c38b05a51f3e1b6824f0f9d068622a84ea81c700dc0008019001606840d1824700ba0ba407180da9257096c10d47f782a61fda494c1630ce710d43394927811a01f4003492582be09b410d4923873a13aa490c06b0e2d247e04e833a923b035407a491b88261bf2451c8d5114524662568324922f087c083821a922b042c19d49138b1615ec127857e92231b6419d490f89aa13ca486c2710a01242e0af8277043524260f0801f120f054c0c9490583c21902481c163043d028603180a091fb096c10e821b02be23f40f5804b02021bc2480c36f078d220e26a87f488ff0db41d284d509c20f1423f888291ff112c36d48fd83760a32478c463099623c229bc5370a9523ee14681c9037523e613484710a0123de22588f587c2103c1f648f388961fc2478c3e1081e0fda477c02f032523b601681928143040405048eb8756140a3eec4d506e61f72474c167043d239e0658009019d1f9e21387e691cb0004002815880a7062c029818e85a30b44220824b00c6036a471c06f00d2160a3f2c1b90fc92386129824d0bdd237e26a875891bb093c46dc1cd050523660df81c3028519a61a48668833b114c0ce48d78e8e138246ac4d70892138a258c31709620faa469c2ed07892346049866e919f026c1a08336919b112c273476786e6094c0348766914b0a6c1bb877e86d70dac45248cb888a23261b184ea8eef0dcc1298776918f11d413485008eb709341b7875a8d2b08b434a4887855a221a462c22d012e033a461c22d0c5d13ee14d84fa9183058c116821a8d27142434948bf8966191a34cc5150d3122f60fe84b307dd06ee09581ba9177119c3a448b983da08bc0c548b788ce10120ddc11b009503ee1338291051e03ec0dd48a19142138a45ac3ad0a1e13fa459c46d09fe042c28048b180d61cb2457c1f503f922b60f18498915701b43a544b5896a0ca2454c44b090d229e1b388a589b21392451c4e509c60b641b38546914312ac1f547ab88961eaa07dc0fb0439227e44a83ea8fcf0a6c3f3489d828e0fc244dc1cd0ea522660a381749007103c2648802912f103c401489589561382449c167044122463fa83f589560fd2387c0690e1d21060a38840885b0bb42168488911f07ac14a47e780da1f9a266c6530aa6001a107c4cd041d076e0f781da841f07d412c820e8fcf051c3f3814707dd223617d82c891170dfc1d583d89113089c10f47b783d20be43db4887875a0cc23ebc2710fad221612c84cd09ed220e26583a509e522060f3829490ff0fac258831290fb01ac08780aa90f70da42724879909e164a348c09d0d2121de12b850490eb17dc156860c88d711ac24e487386e61662438c4b107f121be23484fe887b0db43ba419587c611840ca843c83a307440bc454988c213d21bdc54906f521b622684e090d708442b1486984ce1af2433c25705092196111884b852a212c148486380860ba2430c03f000d217e11182670435217622f844290b711741694859898a1b5a42bc1cb0525215622e845505a5214e26385bc8a9f051c3f4437d8a9e0df2428c07b109f022c003454f862a0b5c18b437d8a4e153c1be455181c20c521d3c551074d21360ab82088f8f11143e3484b84ca0772424c463099213ca223c44707c60fb2423c489078613e2422c049008a07ca421c2950522099439c483f907e0cda420c3e1082a0fb2177c2ef0a4a153241fc09f07760cc241ec06b0e5d20ee0e1816c90730a5c1f7483785360fba359c4cb0d651fd626487f4906b105437e483385d6122a418c45909d520be216817a905b0734143482b87460f1a414c4730805209e21285b2904b00ec0d6482388e6110a410c3df09fa0f5a40fc19b0296056c0a1481d84b608ac1468739012e087240dc1df046a0a3240cc79f05a5205e01582ff00b9205606b86f09027034c1378248902309c4122480f803e0172406c1d503ca090e34282430095202e27384e306d60de426b854690130d7412546c1828e163a2abc45305a514fe0cf82d28a7b14fc29e45378a7e)) (q (ReplayFast.packedGroup 6 0x20fe0a288f6905f095c0cd814311b205bc40889928f7f1cec46e88830b9d1cee0a385c88c4709f44cc88dd0b910ef61ed83df07460ef43b283430c16188c20985fe85d30734210817883e706e4225842103ea122c41084df0356066c06e873b05d206b40a181b703e50ba60a2814f05d2173a39dc6870916011c022827b0aa51be64c0855283eb07d40a381b90d0e07d44c486f9082f093c45785dd049e112c20b84e28df3122c0d381b90c971ed42f241f58916208434381ab037216ac2d481f5049e066c12282570c9606b40e582828d6f093c21e42e985d2154a343c19b02ce050c0a781b909be069c25f463982ce224c057821a8917122c12d85528917066c0d581a70372208440681ad029e122c2d787b50b4d122e343848b033606ac0d381b9101a06b40a78145036211143e5827d01ba18e42e185cf08421cec36d836906ea095429d84470a4d18e631c87b50ba91a1e2458977033620340d581ad029e25ac0a2899e8917066c0d5897703722084406896b0d0e122c03380f706c61efa343c7cb0956135431385bb084211ea2f0c48b000625dc0cd880d104206ac0d6814f034e1f2c0dc84df000a1adc07b80670122207434384d50b9e16ec3a285e08d0f122c0d38003000a066c0d5880d035a053c4bb81b909be1adc07b8091103a019c0a281b1088a1a1c3f887b50b8d1a1e34385c28d6f1f7c1cf448b837609742a9446187c6237220ac19b035606c44bb82d30aa6208c20a44178842112c37c43f185ca03ca106c4b3094a08321e1c847050d06e60dc89890ae106e64bb819b035606e41e143e384ae154a0dcc3e30856072c0dc814502f50f8e0dc814b0abd06e64bb819b035606e40d943c3836206e642a8572834f12e42b98977033606ac20b88210abe12f40d3896b0aa622640a1814503621114212825707e606e42e5831d09aa130439d876509ea11ec44e835707c60b5c165431d8b96095c31388110c7e17720dcc977033606ac20b88210abe12f40d3896b0aa622640a181450362111421284b901ba06e417485cf0f9624d42df42e984ae13b426082e90a3e16fc3ea81cd050e0d8c245810d0eca0bac1e183a307b6171a174c4c109aa095c13e87d50db609543b284f50a760d5c23083f105ae149a0dcc19b0356105c410855f034e154c44c8143028a06c42228425037226843ea83630aca1a1409580f700ce0804259847a8373105c41081ab0abe066c2a98899028605140d381b1088a109412b81b911ba15920dcc7cb04b61a142f0812b0e7606e431c42a18e8a13840dcc06706c603da0d3c19b082e22640a18553104206ac2af84b9097a25dc0e5880d034e015c0dc86b70206012c0eb805b12fe109412b82a101ee0d8c1cc82e910460b4a174c2e9063a198e4c385ca863b112c3ea89870b9d0ba62f887c50bd90a860818143028a0014033808300c20c7441182d305d20a5c150897d12f50c7611f806704f6147c331831d07be20fc156882f0fd2080c225824f0bd925fe2a981b90356015c35b81030096016c0eb819b082e22640a181a7101a072c12b88210abe12e425e8977000a17bc312842512fe204428f8629050e267407b8083047e2614331861b067a0f7a4cec38f0732186c169885d108d25fe25c819b0aa606ac02b86b70206105c4bb84bd0b9a22640a181a7028a10542ef88230c720b4c033839901ed22662a98257082e20840d5855f097a066c09e8167035a072c44c897e8c7f131c31f4899884a22624bfc5bd0427131c109482d849e17420d5c1ab0aa520860ae8942882f105c2a947e58ee21ac60f086b088f706c40d68445028a0fb220bc1ab0972105c3f2847b12ee066c25e8821036206b44b58445028a20b412d87cb0a3a0e3c07b8067133a25fc2ef88f70bb925fe31c85cb11ee1732410c47b033606ac25c80570372203435b81031312012c02d85230a3e0e3c410831d01ed1f960d5877103c206e44bf86b688f706ac35b810308f61f943b8447b897a06ac25c819b08f605140d681cb101a262e12b898b0b4e16e44c385aa9317051c2b049838b6e051c2e5447b897a06ac25c84170d6e2624081819b04ae260c22281b10396203423d86250b96261c2f6447b92ee066c0d584bd0d6e262422281b1020606e4025805b081e095c22585cd0c420f8437983ef0bbe0a5c408847b08860b4c1cc82e8930712e44168739130520b612b882d04e2262c4c8c5b711ea16d24c5c98b132226542f6499193220d8c07b8067133a23d44cfc5cb0c7217724cec5c90c72176a4c5c98b0b7120b64cb882d1337266c403861e933726642e488dd0bd52666441899e9307103c25c825b0d0a0a5411d80830ec60d8c39d882d8c4a23d4310473b8df2138220bc977033606ac25e8057130606b44b581450e76043412b899b04e2105c2d385b90b5620b42d44417933a105c2e585ed0bba20b612788ae882f26644ce882d082d266e08682571335268612786da9337265c4ce899b0c4e267e2f888dd0b9d26762f7882d0c49266e4cb85711106266641685ea932f16e42db88f70b690f5e1c783d6932b17ac20bc4170b7d262e2f78625039a262a4c9c5b70b76220c2da49919322264c4ca85b9039a18924cac24f09cd264e2e581cd0b4d26464c5898f930e169c4c6c65f0b91262e2dc865f0c4126260cd82450496040c0d5897703ae) (q (ReplayFast.packedGroup 6 0xe36252882e847f12a41c685ab0df216bc0368985071a08fc47d84c50b62131c2d485b90f43142c33446f9847e23ec262838d0b62130c2da86f90dda16da37cc38d0b5612e437c85b8871b08fc47d838d0f4217943e5c06d014d1e8626285e7075a130c2f5833d06620ab42f1842f014e019c0348595071e1f2c15b471b86861e82334c2710d790e363ab838d049e25da1c6c89b098a130c11f88fb11ea0e3433486210c261894376c46d116919a62618669098a12e438d438d91ea1314261838d0c1218843098349110d0e36261838d0cd30eb427f84b913010e3626284c30c021eec307861106920e3434982fb0cd209dc3d786ed07a92606302846d0c0d23d6285850f0c4908fe11f88f51301261612781fe9303180c03687990b6523d611f88f50bca1d5c2d5497f8e9617ba47ac23f022a23d43a785ae91eb08fc4bf88f50eae18224bfc23f12fe130c3ab860492ff23ec263823f0eae175413886931136181a3cec5d50b320cb61ce83890a7e204211fc55f097223ec05181f7047e129425484c3098a131c4bf85ef0bd6179c2e88147084a1e6403381fd07de0fb414b844b0bda09c43ce846d043a141c196832092ff12e4254897b0c3625f6127864692f7045405449778952191a3afc4310ebd258613886929257115c179849691f713042ba48f78eae182a47ac7cf0ad12386254884481f703ec34548dd8c3a0e542d2489989461bba441c46d080921163e886088eb3128c3ac48418c42093c2f5483f894e0db4316482d905a177a417c14708960fb2409c5a90eae1752406c6d906691f9647085a3049e16523aac7550c511f2e14b8320801b054c0c6800d00120c823dfc1cb0325016e02a805b03211e761298595070e0e6449f82d28f3312a43ce4771870623f23abc14709521c1238dc5f50fce1802290c52109d51c1e310893f0c491be6251824f0ddd0e5e30489590b450e161c2839705a51b7e14d87068daf08a4495403380660622226c08b007e03d21bcc44d06f2139a352c44b1341198e09a82908cbf0e9436b462382220f1a2a8c0df0aa111de01f807f01ed11860a0816a87e30d8c1f844218126087a20bc39509d51056036871a881f0354329821500c90fc608683da87c70db41dec29b0efd0a860a98960848705443ab41f38456072604d86a48357051c0bb4175873a0e24169416f922e050e492804a817f0244343819b035605d405f824504ae09d40a1816f0122208424581a78abe0ba42b240bf81221a1c24588210356066c05f847d034e053c0d688450df1069e23e809103ea20840f985a6817f02440fa86870916066c0d581750ac2053c0d9845b0bba189c2f68259042502460cd81ab02ea02fc409814307c602420a1c1d708b606c2048c1ab033602fc40987e5102205d416781b909be069c4bb84770122050c0a781ad0366072c22282e505be147c15081c90c0e187c31384c909aa1fc430c83bd021a0a1a0e4c1c90c161c34143810d01ee0ef403387990c39072626a87f50c0a1c3414387f1021a0ef430b414389be07244cb8143088a06c40e58243054317ac2f888830bd9090e3118662839305144c181ad05421efc36f414389be265c0a186230c3e21042e5409184b602420a1c5eb133217b205fc175059e06e40cd81ab028620343e58771036206b43ef844508b605140a7847701221a1409580f700ce02fc20785dc817f26443a285cb11ea1722048c19b035620340d6814f027a05d40d882df0fbe069c001800511f6072412181bb00ba03dc05f8090828705d40dc819b0356050c2a9841700ae10540a587e50366034c1f844158aa606ac0cd81b902ea050c20b81cb04ae16ac20a845b0366053c4c385a6882f066c3b881b108b6105641785b68543075c4c9414382860a842a94143828605d40dc819b035606c40d6845b028a053c2f684170b950a860a1817302ea066c0d581cb00ae0a8420a81b305ca116c07b861f0102260c32f44158396095c0dc8145029e105432f85ea882b05cc4c742a180ae072c0a18175034e000c0cd81ab000a0a840d98145029e0244210831d81de034c0eb42a184ae116c0b7c2130bb9050e0b9819b03560a840a781ad028606dc0b742a1833606ac15081b90dbe05cc0e684df13160912150c1b9132a0734230898c82eb06e40cd81ab0aa6092c12b80d302ea06cc0d88145029e072c40681d705420c7421084151329108632f861e882b23744c6431d82ea066c12580d30d0e1052150c19b0496034c0d581750362075c0d9814f0fca154c0dc85b7105e07d42d341758356066c12580d30fca06e40ba831d054216ac406848b035a20fc2da42a18356066c150814f035a20340ba8564854306ac0cd8175063a108415086df828a06b440681470b7d0a8618e817503720a842df81f513290a8618e84450356066c2a981b9101a122c12d82a10d09103e47b85da854304ac47a847b0bb6172425582a0863b05d44bb82d308a611140d5819b0496034c3f285ed101a122c0d6840f0c3e051436f417592ee0b4c22984450356066c12580d30fca154c13e88990b6e25ec212831d029e06b40e58174863b066c12b81b90b960c740fa84ed133525ee0cd81ab12ee0b4c12580d30fca114c0a281ad1132072c2db8179884a05e244cc1ab0336092c06987e511270ba42af484781020822417c5b5105e) (ReplayFast.packedGroup 6 0x9de00684c30972188400f88990c3d01563e88604801b007c254800d00aa131c3e885d48143142c27f4055801a1c8c00f81a30946131c3dd84b90bbe1bbc37685dc801b007c050838d001a12a402a846d04ee211202ac1a300aa22d44708277894612a40ff86ef00da181a02ac4c504ed00361c680a1047e058c00f81a30952101c1d6833d066a0cc404e809f082a11b4006889900a900360d1823f095207fc034800d0b45105611f838d003e058c0508407034612a445a841500ab07fc03480550b41105600f80a1071a08fc0b18407113208fc0d184a903fe01a402a85a2880f131411f84a30f4a184a1fec40b0dba10121ebc43308da101a1c6c0a1003e130431484c1098a185411f81630ce617fc254842303fa25e417bc3e9056d0286050827105ed09de254827685ef13140d1850b003e12a435e84b904ef1f4430040a18982007c25484b90fa2182a00fc01f0142130c3c340a1803e1c3440981a309861e84420401f803e0284263882c8143007c39181a3047e028c28584c7014217441d6824d09fe164c2398395082e117447e82d2803f068c11f84c101460e343aa80a104e21f941d6850708e611d431987e5099a1b34123803f003e078406b82f700b901561d6833d0662058c19a809d013e0034283827704f2085431981e10e3e0f5c00380550d7500361c7847507fa012c31981e107ae003402a8007029606321c6c1a3047e1304051838d0a1619a4050438d877e17c412685a511ba2084366812d03c200ec07980d701aa001c0a9880f0dee0bde17b82d2834708fc47d84c3098e068c20a85db04520e34245c50d01f510560d184c711f608fc20a87330bb110560d184c7091608fc25385430baa105445585de882b122c263823f11f6068c2a185d504c2143446384c70f76129c28183b70cf2012c149812b107a164a0d1c4c70986122c47d823f0952068c30b860300da07fc2ec85e9049a093c2ce861b04e2194c41082470f3e10520d1c1a309521f4424585688347131c261848b11f608fc0d186050bd6176c42087cf049a167c0dc82710f3e194c1238415800e1b3406b815303c21bec16941a38346122c11c806d094e10544bf42398bca093c30441a3898e122c47d823f014607dc25380a109fa1eac11c85d10baa09342c986df0c6a00ec0f08821086a0ab401688291212064c0ba81a3000d1eae27e827111f513f6263848b047e028c0fb84a709fa08e42e885d5049a164c4108653000e1eac36fc6df0ba51b161ce82d289fb23ec051823f0142122c0b184fd0ce6129c20a86df0bc513f62f2824d0b3220444108653048e001c06b86cd02a614fc0f0845d0c81068e48e80d50496017c0d186c509fa13aa3d5c153086a009c4848193031e06dc32b804a89171f9c261823f0916131c2ed88fb11060e363d5838c910708fc11482670a1a1d72409c4c3098a183a3f3c48b098e1f9c40985d88fcf131c24588fb047e1f9c3b388130b2620e641c808d03be054c01f81ad033e065c4ac81bb01ed20e613088210ca6001a409c543047d1f9e263842b047e23ec245873382c61b5e13382290435150e0b186d6891723ec11f84c3098a131c24585430bd6179c2e881631252178c39985e90846131c2e884df0bda148c22582ed090a117c4864543898615bc263856311f61f9c236823f0866150a3f3c48b049e128c4bd86ef0c311e9637786110e6710cc441448b89161c1625c85ee865f10cc2368407070a0cbc40240a1898a130c050448b92f6122a326c41d084617ea245c4b90c3510ae25c85de870b09c411042b9861a0e141cb40a18f76183c0b18271048e0284110423f898208fc15c85bb098a131c2d885a904ce10ac28986bc8857130415c823f0b6619343b3858f085616bc2dd84c70b52099c26185b50f3e194c40a86f101a6122c35f800705a6012c345c08d0732254a215c2b90b6610ac326c2b9098216ec11f84c70b52099c26285b1098616d425385b90a1a20bc28183b305a612e42d787a508ba232215cc23f05721a2c38285130c9a130c26387b50e66099c3dd85db0baa0eb41bf8757925a11cc27f464d847e0ae438285130eae099c13484c70f760eb432683d9067a204a3abc23f05721c14399c5130d7a13142b547058572130425481470eae1c141c787330b491d5e26088f68e0b13042628615067a10940a384a904021294033883906411be628986f8807b00f407b468b857208fc3ab8513098a131c34584c70a261c141d684b90d7a099c13582690baa1f9c326804b0ba60bf447cc34307b91c1626284a9028e12e438286008eaf13042548629028e12e4382860a8df3098435e468b8bbe21a4309442b80da129c3a542b98eae0ae21c6c9870c410ae647d82b9071a16640348798871b08fc2618605098e17544438607085612940a3838d07da1824222850d09d6248c345838908e60b4a15cc4c3057223e437c89878c2e1d9c2cf48f9857223ec26384c3047e1be42ed8267084a0e3430f851111f206ec32746f991f6131c37c8563047e221c2b84981898a1eec44386108df31be415c48f588e6102a15cc8fb098e130c11f84b90c36177c31088870c4a0ae43cc80690b45221e288846d0d150ae62128147098a184c11f84c70bbe099c252879900ce0fbc44382b90bf9221e14b80dd067e0c843cf8396905f11cc34546f98856)))) (q (q (ReplayFast.packedGroup 6 0x342bc87330b6103ee01e85bb098e06ec3dd85a903f603ec2ee851108da07b421987c912da1e942ab40fb898e06ec2dd87bb001a15f401e85a9039207ec2ec80fb0bbe128c3e8844b09c620e41c641fb898e06ec07d882d0bb216ec3dd800d0afa00f42d481c90ba6177c25184a9107e1bbc2ea85dd068211b421981e303fa1d6427181450b2611143c8849a837716ec0fd81630dae07ec0ba823f013606ec407423f83f6058c0ba80fb0b760034251858b07361bbc197858883f705d407d803d001a15e42dc81fb03e616aa0fdc24f007a00342bc84a309521b8c2d6842303fa0bdc27140fb81f6131c2dd87bb007a16a411f85dd001a15f40e485d303f6176211fc46d0866142445981db12da1e944a8849883f7108c26382ed0972258c2ea41c9868e0ab40178435058a20a416382db05a60ecc19841bb84e216ea07dc5bb04e203ec0ba809b007a16ec40786930b6e16cc20e86e30b5a0bb415a829b02f712e42d7417581f616ec13884c5007a16c40b1822d0b76203c37f8093000e1c7c36f40fb801a156a02ac2ed057500f607d803d02f616ec02a8513098e00343dd857d0bbe0eb41a281350ffe1ed42ea888b0ead03ee0bd85bb04ce003426280550a2603ec115866281f7144c13386bd0b09015602a84c70ac5015602a817b0b76099c07d809b0fc103ee262803d0c26128c07d817b0b761bbc4c040fb80aa13140bd803d0456072430982530b36049c40e4055801a16ec0bd84c70afa00f42c580550946221c377858880ab099c1298577102a17843cf865305a6001c36687b50d16160a01ec0fb0b7605ec28688c702e6131c252803d00aa10940a384b90baa1e640378593080e0fb42e98445055a13ac0ba882308c223d202ac22b091500f607d85bb02f6143446384c7001a15f4133882f0a0601541db82d30972012c3cc806711c615dc0dd839d007903ee2dd817b0a1a131400687bb0b0a08ac07d417b847e07ec0bd800d0afe0d1c2f183410fc6179211fc9770b76131c2ff823f0fca20b413888110f3e091c26686cd01a6035c00e803f00fe0b4c3b182dd05c2038c00d423f83f605ec2ff83470682131c11f85d50fc6174a11fc14703f605ec2ff8347068216ec11f89610d7508fe212893483f713142f384a903f616ec2548647001a13142c285e70f7609342cd82710f3e091c3cc80d700ce1b34169839d0ec505ee2dd84c7098a17fc0bd823f0bce10542e8423f8bfe16ec26384a90c7a08fc1748646882b0eb43ca42e9905a026c391423f898a12a40fdc97d0c2507d62dd850b098e09340fa83ad09fe11cc23a87a10b2605d432c83d883eb142c26287bb0b360e540d08271082e23ac42d417b8bfe16ec26384c5095208fc2f385d10136051c0bd81fd0ba21f9413881f50ca6189c003417b828e12a40fe823f028e12e42f2817b080e178a0bdc23f0bd2051c21285ff098a179c26385d1013616ec25282ad06720e8c3af85ed0f3207ec1f68311078a120c0bd423f898e10ac31e823f0bb220b43aa423f8c7a10ac11f85ff02e616ec26284a301361c8c17488270c361bbc0a386190dba0a6c2fb88750ebd0ba618682e90ea21e1c20a463d885608fc2ff81730b76131c0fb863d046e051c3cc806700de164c20385d30ce618d41228247032e1e76069804a8ea305cc2dd81f709520ab40fe875f130518f62dd84c70dc610940a384070c7a1a4c49a85fa8b4301fc30a442b8bfe16ec26384a90856168432346c586c61b4a2d0c24f049a08e441687e5010609c43cf83970da510ae4bb84df098e168421585d48b4317fc12685bb11361b144b085a08d8b131c25c879d0f32019c369423f8bfe16ec26284a90f76051c11f86010f32019c037859b03fa093c30982710f3e091c36980d70d8908fe0a384c5095208fc3a88612847f051c3dd84c5095207f4126823f0b351d563c385de8e471f9413884cd0c4f1b3403f801d0c2b049406445ff82e600343e9800d098e15f42bf85bb095207f41cd82710d26226c2c445bb8b761304006858d098a18540f987228b77130441e8627098200342c684c50c2a1c8c04d85bb098212a40a385ff0eaa07f22ffc4c1028e00342c687230972182c3cc806f0b4a101c2ff86fb8df61b3241ec4c10be200342c684c50c2a1c8c04d889b0b77150c2dd480f845a058c10c47ed83e212823f3c131023e012a3f1c147080d1f462e9883f0ba91f3e01580d08f5710cc45647a5876613fa3c8c083120a0c141cc896e862f049402541fb894e129418b81fb07dd1e1e25187ec885b117c216462f83b618ba399c09b068a0eb419a46fb83d2151609285448df3012c13c87e28dbf09e43c946dd894a0fba35dc607080e17ea339c02b0ce51a86015804a8ce70494068442d839a10b2334c82d0bbe22642ee4543845a240a27ec02311ce033402b8015031110ee21d82ca880f1294203442780ea001a20ac4a50c1217f40a384078536109c1f7439b8d4215fa13bc1250d9908fe041839b0da5068e22e839d0a4101561d98502801b068c00684c3098e0154289823f102621a42ed423f847e003402a81a30df209da1c6c2530b2509de39987ba80ab003411f87230a861c3200fc2670a050036254801f001a130c02a800d0986131c2ed81a30e1a204c1d6823f067a0cc419a82b1013e09dc287843705f6076c1ea837f0f21) (ReplayFast.packedGroup 6 0x19ce252860e8a6f1a8c10c41c98a6e073a07dc30d006a03040e4822d01f6019c1a8809b043a095c15886cb0e9a13be25684650675056e27783f681f70304116830d06a2026c10e821f02b600d415880fb0392001c01180c70cfe015c02786890ce61b2e2e0875b0b2d1a262e4875b0b3d19ce14d86890f82104a0e4c30d06a2026c11681c90c2301d42cec07f087b087c0ad800683930c341a882b10387026c116821d043e07240e180c70052245402540c1818215d20ddc4bd0bc903062b280c1006a06ec33984bb0c3610f43ba83770b3a0204362443d8c3609442ce80910c2103062ff80c085ef12f41d286090d9609441b1859901021b4a060c1bb01820bdc25e860085ef06ec01a82f685770f0414240c18cbe03040dd8035057610f417b8612857706ec113803505ee184c128859b0102024415d42f7844e026c1a38889043a0ac40e1893705ed1b6636c824a8dff10f41b686ca8dc7075c0da46dd843e20ec10e448b837a24da0ddc5650ada03040dd848b0fca15d420786d706821a4a36bc5990fba18220ddc1bb0ac11b2e3b2827f078d06ee2ba81bb0d250ede3ba8363076d06ee060809b06821b2c3058609047206ea365c57501821adc2b940c18182159235dc11901dd1ace04d86928d1717fc31440c18182026c25c868a818315b4060857482eb030c0ba40c181821a4e2ff856a8d17101c2b446298b8a166c3ad86008c3b067c22145e181aa1ee402540c18182087c01a821d038624dc1a382b105ef244412540c38442050412240c1806a0d1c158834101820cec2ae83a302260f1c1b785688183030401a83470562030c364833b0db20eec1c480f082eb08840ba8244806b00d42f081631112024c3188163111202e404d82f68bc315942f086290b3a187401a84bb0c36135412884e506ee19ce25e86028c5315d431485e1006a12ec25e86638cc619cc1288599094a166a339c6630eea10f443946638c26197c30446298bc200d4113809b043a095c331861d0b4a044c1428251097618a2331c0350136089c474834706821784331859d0c0612ec30d866984a21fea331c4bb044e189c10481450c7a16e42d785ad0b1e09441f1463d884a05da313c077010a001a2f0c5e1006a059c308c081044e0aee10482bb128917fe1d2832a8bc300d44448093044e02042eec9470411176e1b787848bb316dc2f3403582de00d22ddc1130b671c44142416f845a058c10f89430b6605ba2dbc3a50b6b24640b187110d6516ce049871f000d16c625c85e489d3051c3a14035806a1592266c65f0bcd00d62b68035069a15a4254c347080d12961d288588347091c06b879f08560b4c23e81a288571bec30844078ef615aa01ac035080e10ac245c5cf090717342c8846186e610b61288774885715d42ae84158fba15ca207c75b087a168a203c035017615821cbc4b90b8502ee05d831b897215a2062c24d0972166205dc75b0ab900d62b080bb006a031418d860a818b03141cb831b86360ede04186d2872f0d44304809b03771dd40f98363017e0b6c15d817b90c203da062c0dd07e608e4127834101060aec0dc85fd0c26001c1d2803f018a1d8c07b80b7037503161b1839711a61c1a05dc03502f602ec062809b071b12e41a840c591d20b6c0fd86c9018902ee36480c1017607ec062c4b90be6012c3b18389073a0b4c29f893f08aa110c2168606806b15d418683510136101c01a830d06a2026c0f9838d018a0eda01ac30d06a2026c0f98035080f030403a807f078723a40034035817e026c01a80c7054e0074026893901dd00d62078007061a0a9c01a823f01ee05141b18389073a13a4169893f033e1e7c32681b10886095c0e5845f07860e6c2fd43b7817e0edc21e8572876f0c3415d835101360edc1f6c5a7049e16e21dbc30d07da170400385cd085e0db415380350ec60edc07743ed861a093c2fe8007085e0a9c01f876301de0d8c1dbc35d073e0b8400d814507370a6c1878714871b0c341a8809b0392087c10e80c702d2059c13782bb00960cbe00e800685ef1a5421a82e9897a0d42165c2cb09e5072605b81c885b701d403f80068577024c361423f824a08fa153c1fb0d9508fe00e803501ee006c1ce82a683f705a40fac26d044107ce06181c9824a19fa0ddc0c30cfd03ee04e80650db2247a01ec09d101a019200fc00b00320b0a006c01f098600f430b870d001a161c40984c70e66176a01ec01f1026130c26385db001a161c0f9801f1026130c26385db001a161c04d870d007a08b4357403d8986007c2f58813098e176c006858701361c342da803d0c3e03ec302879900de167c4088989070a05d60cb816c81f7007c26185b503ee1cec263800d0b0e1c3440984a9068212e417481fc807b007c26185b5039a204c26385db001a161c04d870d10f6167c1c280910d9a011c0b6401f898e00342dd803d01f6007c3dd857d0b520eb41a281c90dda17740ba82350a2604d43ff83dd05ba223c1834175898e007c2e885bb0f7600342be80fb068a0eb4254847d02ea1754334850b014207d40ff847500de19642c98395129105d600f84c70972177c4168898803f06ec0b18175003e026c116821e803f16ec07d8175075a007c376800d03f6162200fc513003d07ee00681fb0b160e6c44c41fb81f605d43d085ba837703ec01e85bb098a)) (q (ReplayFast.packedGroup 6 0x4411685b481cf00d40088091045a04fc0b183fd122e086c0e3804b0052049431780d1038211e4290844101ce092a09fc163045a026c392880f0d1a13f40034091897202440b6813e8123004401a8090834719cc3024091845a2494364804b0052049404882db01a102be116805100ea02ba061c02f086e076c15286a7000d02ee20883a5064902be116809b0b3a0142044c09300ea0332008c0110ad900f6113809b00a223a431340118aca004401e80af044e01dc0408085011212ec06180bb0cc5030e2cf86050952188205dc09b078502be008803d017602bc0618083010e01e42d1856f0b22001c12787750c72095c15d81c2818702bc06186cb0b31030e05f82da817712e405d801101861a2a09fc6890c09030e03f807503e61a1c16d40bb8972137c00880bb0b8604fc06185988177026c01a81a3017606f20d1c4df0022030e03f80750372001a008c55f006a004411380510976030c06e811302ca0e9437086550cc9059606e861304a20802061c22700a212ec061865f05ee12f425d859902ca1822061c2270976166c30984d5097a0824300814506da1fc4212839b089610ac2fa4011802200d405785ff018502be20a80ae818704fc2e2809b01860e5a09fc75b063500462ff855d006a004409f85c4802300f401a81a309be00440fa41a383461adc3098601049e0eda0d1c035027d05d645f83ee816b034c35d4011827e183c25c84df0d0e05d404980b5042a1b3400381a3002208fa0bac6bf0d0e1b240ba80070bc20494153417580020a9c0ba85a0827f1b2404d813f03f6012c09280c9009a2034077403d807a15b20b2c6c50ee900f601e83f3006a1a4c04d821f0dba0cd40b289370db1080630988df0b3507d613b80cb01a2024c0bac6cd03720cba028c09b019a032c028867e818b1f9446f403d807a1592057c4610b9900f611385610abe00f41f980af03ea0804033817507e607d40624175883607fc25983f8815f1acc057817504031f942ae88df0ae5070e3b282850226168a0bac0af006a00f434983f30d7e05d412b826f066e0ac435080c9021a031414240af87e602ba09fc1c3027e05d2057c6c9006a024435f804b024a03242f0832e807b089c01e80af0b7e16ac03382e90b2a0dbc27440af844e00f4057830d006a0804174865f0b22030c3144201807a02bc1f980350eb6197c18a859b02ea1d6c0338257066a0e8c36a86c104010c5601e82e987e607d604882da83e70244003403d807a07cc04d84a50bcd07ce01e83f302ea089c2df803504ae07cc2ca806f06de176c18a85e7095a119419a41f387e600d409f81c3099904fe137826d00961a8430a403d894a00f42b54011848e035c122813f000e004407b839d103106f62c880c38ee6198201ec03d044e20d42d3403d807a1bf43ad841b0b1d00f60f9803d07e6026c061416d87c210441fc40c3809209bc11080c302d900f601a83f3038606f401281f5007a026c17486a0837b07d401a803d0136032408c8125009606f4174c00702ca236411041bd809609b411081b7037a00fc0d641f5806a0fcc0e1803d01360ba401281f5000e04f4137822083eb009404d81f50d410ba61f981c3007a026c064810d0232049402581f500320b241758773079107d6003816503e907ce20686fc83870ac438e4035806a15d20ddc3a50dfd03ee2e2824d0b35030603b80b9810a10f201ac0350ad902c640f8006806b02e405880350136179c1d28327037500d605880b9018200d42f382e9069a179418480fb00ce0204397859481f70d342f2802f074a08b4063810d01f624042ca40fb845a00bc0f94035806a03041168341068e08742f282b10bc6095c07d859506de13bc31640b1817203040e18093016208b4216c6310411070e05c86ab0182070c35a83a5069a1804017822d03e6166c1b784bb085a184a35ac02f069a08b40f986b509761b84304859905ee237a370c6610dfe168a35ac6010cc2166a0f9c08103e6031a355c0b905d2070e060822d006a0d1c10e82b10e7e095c0e14351897618820e1c4bb0eca15ca07dc081038502e601a80b901f60e8c1d285e701360d1c158833a81f702e407d809b0656179a193c8590bcd03ee05c85bf006a17ac193859501f6179c1a885e5069a178c341c419064b21c419243518bb6179a07dc34101f61792193c0b901820c9c38885e4864f02e42df80350bd60304116830d01f6179c1a8802f0a8a095c341821902be0e340038075064d151611686e10bda1aac35a81db0a8a012a07dc0c10e3e03ea1c6c02300fe0c9e38680c70232012a07dc035068e0ac406084ef0e0e16541b787ac817303ec39d86b3017203ec060803505620c9c1a88751074a1ccc30985c50106093c3ba83c1050a095c1c64711845a020c38686ab071a09bc025438d845a1c3435a8536864f1c1c39140b981f6030411680350e22026c0498097016e02e41c6834d0c0218141d28327095a13dc42482570c0e10dc0ed81930d4e001c3c98011102d1d46195856a8e2303ec388873b869a15a2399c3a50e4615aa388c0fb01821c441c687238682170c2cc8113049a0a1438fc2570e151c4601a82b101821c1c1c6470d805204940634707845a1a3416d81c28d6f171435b86128d97164435b85a28d471aac025431782320c5a254c25106de1dd207dc4a901f5) (q (ReplayFast.packedGroup 6 0xaae01782aa86fb108c3f740b989a202e213fc43504fd0bde16e82df09d5038e02280e2842b135410a42ab897a0aaa174c4a709dd0b8e11382e88183089c06041bb899206ea162c22705ed09fe1a382c481fb003407e421d899e246a106c2510eb1004e171801284030b6c21641b1883a018c044855b112606c412684bb02de06ec2e441b180c602242ad8893045a0a0c0e580ad00de080c0ff8145095e1fd435f84dd0ade09bc0b1804b00520622026c04d036106f6329855308ee001a0d1c38110310596003807f0da50226044825709ba224a056c4bb0ac1027e04f804a812301ac05240638ae615c43528561099a018c05680a700ce02440aac22512bd018e26680ad0ac219a412c8257047e13b413e88ff04fe018c2c98151017e25541228653032e067c0d184a880c7089410e824700c602944a38164815b1334276827d0a3e12cc056841d047e19a426a84f508be05542c88129017e0b6c216836307060e4c27082d3088a18720aac4d5047e19a43b283a30fea08cc22587d506c605541db820d05360df41a7802f07b20f0c086859f050e054421a87be82ab08cc0aa40ad899a12cc20e86690aee15ec11f84d50fea13d42c3845f040202fc2be885108961f541b1820d0536160421a840502c218cc05681bc8967133412b82590cd208fc25983b689bb156c38584068967080411682e90b2204a44aa881f0f3e0b6c25942e985ee0ba44a34201840215ea1dbc57d0b7a08cc1db421589b61374256821489d3168c05f879f0576106c1c98708899b224c2b844a9800e00fc254417b817e0204094894f02f512ce4ad842c895318cc1f7427786ea09da252c1cd1151083610683ea89070e4422e84ea88ff007402e4479923a010c05d4465848203ba230c2510b220c7605f812905b610b41c1839307fa0b4c003819f007e0c744b542bb8b4601ec15d443d8492065c31980f2885b02fc49d442b81aa0ff4078441b92aa0b4a207c03b0d390ff61c1839301750fee04d877b0c250fbe169839301ed0f26188820286a310dc0ed88ed009503361a7802f06a2033404d82b2878704a404080d087830acc1a843b789aa0544423832f0b250c9601480d082b712ac0ad8324872f135427a40cb869e196406580d1012e1a820aac23f018213540aa81630f160ff20aac4d5065e05542cf40c1868a026c060805086fb05542cb4351886e19aa197c2510cb50c9e12888a4862b002400b888c85ef0ba41048085043609140a0800685d3024c10e423f847e15b215dc84f0b450aa62ef82250b710a9e25d858a8347068c43c423f89da09f411f42a5832e25aa100c151044a15dc100820884f711242704277889e138211fc01112f6156a10ac37d0e8d080605f885083f7115c27541f5897615ea0f9c541053d074e22a819f035d070e1c489668383093c2b941bd8bc205ea008c0110ae906ee2318890837303f42b141a38336154c12588d9020609ea0b2c06704110556040895e8297104439b414388460e6a09fc14b000d03ee0e9895681cf01e40de40db848a092c08180da818b021442640c388a2216a05dc0d512660b4a05cc41b07f502c60a7869e815f12ec2df403d807a169a056c0d301e1004e00982a8802315940568011011102b600880918426158a038c5470a5201c2044c2590ac500f625d85b8806b08b404d80af00a100462ba8091097a02242f48011045a024401a80ad007a1762056c0890bd2004401a85eb015a00bc15880bb0e3a179a056c035002208b404880c3011217ac2f480b90566179c1d286830bc602c447885ec811300440448029012208b401a80ad00ee024c33f80ca815b00440448091004608b4003868d015a10b2044c091002208b401a80c3097a022406284350c621a52062c22d02c6086c061803d097a031430185f70c1a18c40c4805701a2019c33b40c5845a058c01e821b018612f42db86010bea18c40c4805701a2019c04087170b3502260448035002208b404880c301720acc05880c50c32225c30b40c58ad6031407388970c0d039e47881bb09761892058c22d086e02c41558155032502e6116809b01720142062c6050c3e11fc1a84089856200d438e80890c061dec3064089806a0044158871d01120242061c07701260332058c22d03b607bc04b867f118902260d180b1074a022448d85970cc217ca058c0890b3612ec0b24089845a0204044842c812302442b640af8cde021c0584091802208b401a809101ce03ec2f785bf015e03142ca40af8bd61354008822d006a02bc15985e7074a06e43418093012e178c32f85e50186070a073c091002200d4073813f045a16dc0b186130b8a093c3ba85b30782243c22f83fc81cf024407381430bfe184c2cd87dd0b89050e04880e7002208b401a81c103e6025c0fa8029028507d60f98097010608b40688125028507ce041822d01961c3433f41c18bfe1adc30040e7802208b401a809b00a21c74057868d056200bc0e084830fca103c36b4091802208b401a809101ce03ee09f85d881cf004407380fb0bcd070e42485ec838319bc0dec087000d03ee1d280fa837308b41d286830bc600bc0678125023214dc12b854481f721642d840e7845a00d404d871d015e0ac42ca802f019e043425c83350bca0e8c480409181ce024401a8011027e06e40b1822d01f616ec2cd41b9874a) (ReplayFast.packedGroup 6 0x41c025823d0602165c14d828507e21dfa18ec4130bf90b2e165833a8483043c12042cb87860cd2155c23f0b8d0a9626982aa8503143c17d83ad11f109b63e6859284730eb43b88239116906f606a83fd0379027604e838484830224142423f8112191211ec6330c860e0c060823988d20b4a100c3a310b1074e262877a839f168c1c9861a836708f42ee416f92f615b20adc24f0ac1030631983930c8502ae3198955000e022c1f740898152095c086810f022a15744aa8245033e15b416983930086068c07b4063811215cc055816f00c60a14087810d0eea0d8c0d940ab811215cc0b78063050a043c086828303961dd436d8363088a029c2ae806701ee03c406a80b110c1018e0e986690182074c0b7877506c6073c06081d302de1dd41b1825709820224031823f0156019c036859112aa056c021881883a702242b941cf821a06ce053806700da05e62168590818305ec26080890182096412b806302de08fc054810d09d21b6c22281790347019c053417982a2078c0bc82090c8208942c9417982a208240d78225048e065c3ce85928183130411f808902f6095c054810d09d205bc3ba83630502029c03381790b1e25543cf80f700860b4a044c4bb098208fc04480c102f7043c054416f90fa05bc25d855d0982018c0b7823f02f6114c22d81b3017e0aec169838301ae068a0d9c1b301ae0b4a0d9c4450faa0d8c05f81cf02dd05ee260816f047e05ec1c1839307fa02fc1698947000e067c01f81b282f702fc260806302de05ec05f81cf898208fc2268007037b01ec48e840f0855068e07a840f01e105ee06980d5000e00fc0ab86e282df130411f808902de093403580df0b96145422c883109060d8c1c082d30e8e067c122878d088505be260823f01121b94060c7cb0182172a0adc42d01ea047431980d703ae0a9206fc25101bd053e0268568818314540ad404d809a03041094117805e10dc119869681bf09342e6404d809a158a066c4bb0b9501362ad804d0182053c08b80df02de1454066855c82df01bc12684fb02f6159a070c06f0d35037e28a81a301c212ec2d380df0b820bec12040df8b4e145414d80df039605bc41885c907220e0441b83b705a5038628a80e1034712ec0adc0cd0b2103860b9851501ba12ec22c848309d6056c137838103ae0b4c0cf81d311ca036a06fc283050e037c070831882f70bec1a7851505060a140e5810d0d520f741c083a309f2117c061849c822f02242b8404d82f6156c26080630182053c1df804d0346045c2d185b9025208b405f82db0856001c01183fb018d045e044824f05060a140e7852d022d068e0d1831d0b45068e212824f07821dd2026c561009a156a0bdc6690ae503062b4814f0182022412b857102b714544188483034503060a7827d01820d8c0bd860909aa056c2e1823909c9056e12c817b02b617520bdc14f018209640de85df04b2095c334817b0b2506f60de814f01820d8c0ad85730982018c3ba824f08c106f60a780c104ae160c100857702f70e4c065414f898208fa060c0c104ae09f420b817b029e0e9c0de87e4829f05ec06084170ad2096412b814f0bbe19a4165414f8982018c2b98257029e0cbc334826d084a1bec2c7426d8cd2095c0a787750f3e0f042c78129017e2554169804304da03dc15184268783051c1e48174865f135419783c0882f13042c180630b16095c3348577019602fc021826d0546001c06a843c840319a42c540c184fa05ec0608913074e08043f243a78b9a09441e040c182f6096412b80c10afa17542de85df0ffa0b2e2c981bd825206f2060c5690ab615cc26082570112135446a877504ee0da43bd84c109aa0efc0608559074e0b2a0bac14702e9030606086fc87831644100c129017e0802060c411084a108c2fc88c10b59013611380c1009905ee12c815b0afa17542ef866902f6164a0adc25702b60b8c2c1415b82b60c8c260840682b7095c2ad8227078203042c28613044e056a1e0c2270e250ede0a281d285b31b6c3ba82d906ae10ea18ac03b08ca2092159c08d01ed0aae25a873c84db0bd422d8862848310dc34c42078032001a0a7c34f045a00bc38587310781033622c841681971e7c20d408587320e1c05d404d819a130403182ab0c42130411f82e304de09b40eb8659009602140a28207029e055c06580070bfa024c032837d018e0904222804c810b082403b8085000e059c3b742ab819a056e33484c1047e0aac26082b3047e056c2ae42b380ee02140038167029e1dba155c2ab0b3d03362c584c1047e19a42bb80bf10a208240ab86c90d9a1afc003812d0bc103062ad84b3098208fc03180cd076e130411f82b30182101a159c58f055702040adc129041210ac4a340cd87e6130426a85b901820acc30980cd0bfa10640ad40cd819a0d3c21b831505550ede06e84c100c608fc1978411076d12ce2608834876f1304171825704da09bc27b865903ae0e8c1db82090196051441b85fc876f019c03b8085000e066c05880db088a202425885350bf9022604487cb0ac212ec1db44a9844a1cc223bc22512050f0e1a182b0876f11f40ddc4c100c506c604e86c28113130404482130ac608fc23e80630112156c0d88893083a06ec40f86bf07860e5436483b6878705bc2cf43b780960b6c3b141b188fa06c2071c2cd01c5))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc09184ee8a8304dc0f88292853f0a7c2a085468507143c0e581d705060ec443b454d86de1d0a25bc1370f110c2628c84ea823f047c25b428786120a1a17ac2f507160f522a2c3d900b20f522a1c3ad10dd14de17d84a08a3b130427944ef8096077420f849e83e7112c0f944cb846a13ba08fc22b023d122e26585fe864b08d41924095868e0252154c131091502a611482a8808f011c05440118a2e00421dfc3bf0a390d4e1df835282770efc09d439f877e0e7a291c3bf0a450c161df830486070efc18143bb877e0eea1dcc3bf07710f761ee856c87b70f6c2b643d987b215b21eac3d50ad90f7e1ef856c826704cc2b64137826e15b208ec11d0ad90486090856c8247048c2b643a9875215b21c1c3830ad90e061c0856c86ff0dfc2b64135826a15b219ec33d0ad90d161a2856c86870d0c2b6434f869e15b21e9c3d30ad90f461e8856c86030c042b642fd85fa15b217dc2fb0ad90f3e1e7856c879b0f342b643af875e15b21d8c3b10ad90eae1d5856c875b0eb42b642f585ea15b21c5c38b0ad90e4e1c9856c87230e442b6450f8a1e15b21c7c38f0ad904a6094856c825b04b42b64395872a15b228dc51b0ad90d2e1a5856c8a2b14542b6450b8a1615b2289c5130ad904be097856c8a3314642b64349869215b2284c4170dd500462848515002112260e68488865f145c0f6832e8a6b12e40a7452d855a0fda292c36d0789004600680110ab615b44bd8564835b112c0d684e08a43112c0a380aa89f3112c33a40c584620312277c7e702be1c0433e44e986ee233226ec22d01261aba269c43711dd05360a6815d081e22e21bcc16710bd07ce20e84e309560fac273837910160ddc0f9432582620c92237c16304521da43c4846e897f0ddc273411f897e047c0ee4287850e15441414095855a0252268c3ef09fd110e20b8442806b00d415888ce899f23243a144c98d0a091a25fc4b7051e098c3f344b78456212a25ac235051619e4259c097043112a6116846e831f08b40b1818e847f0acc11f811f0e71122e0f58780800b00140cd80bf01b506de0db816a89070db4273442786e6139a1f9c40f084d097612e856e837b0fcc0de418f831e15ba044c0890add1206461856e88ef1ba42b7447588ee15ba239c4a90add11be398856e88db1eac2b7446791ea15ba13fc27f0add11962a1856e86730ce42b74461925215ba22dc93f0add1136410856e887b1d242b7443b917615ba21cc8b70add10d6348856e88671dac2b744318ff215ba215c7af0add109e32e856e82d305a42b7416182c215ba200c4010add05760ae856e82cf059c2b742ad855a15ba20fc46f0add0ffe1ff856e883711d42b7441988e615ba20bc4670add058e0b1856e881f10cc2b7440b886a15ba204c3f308711016218856e88070fcc328417187e605c21fec40b0add0fee202856e87ef10242b743f1880615ba1f7c46d0add0ac61f982b087af0a4c14881df04750f26031830d029d0f0e0ef8294878308d411f829103d61a121dbc2570c7d029603480a4874f10943a188cb0fd10e161b6844b0ec21f0a07dc15301f502460898090816f1f9c05b867c86cf00bc11a819286b30d1c3c142b3852a0acc148433784b608ea197c235047d0c56119880100ce257a178c4d906ce138216cc00b00b90b2e1b184450fa90ace0f2868481631fc422282430162189a155c3770f890aa614a829104ca19e2026c06300990a1601f82b284f701a4129863a84db112c20f83ea84bb10c42338498809f0354027418f805e10d40c7424186b212da01ac02f068200d204ac095066d08fe14a828f02621a1211ec00d098a171211cc501037e110a0dec48b10ba0fda0d9c4d704f5068617f849e82df02fc493411589aa13043b284f505061b6c24082d881eb09742aa40ab929a138a054c1330fce0042027c04f0d3902461b987288113058c1eb406380c615d40448091021e1572048c089015602443a78590811302a408a856d0112142c1ca80f50906068416940ab897602260558573011209442ae40ab861a02ac25f40f587561dc2055c16f01ea02fc0de81b30d7e02aa0d9c1bd017e09f4051884f036502ae13886c90f3e012c01d80aa81eb054407a823904e609d4025863303c20c5211cc0f5048e09144aa80d3032e067c025863300760fba07ac1bd017e213a027c0f5009e03c20d6c4ab0d01041e0a9801a8113018c2ba81d3011103062628406811302242b540a18f76101a044c107011203040d687cb0b96173420e8285021a043c08a85910b8e0e541d6850b07b6028427582eb0f8d041e11c823f020e06b430d850900da1d041b188308473041c06082aa820f06b406083ad0a1e1bb445a8503059611c4083804b047209c4238804b0a1e08f443e826c8473173443e85910c660e5432141ad8f66030604484bb0482082c11c80c10c4a236c2dc82a912161be41428283021e072c2d1803b02a208240d6819b05750a06261814a847308e406083ad056a15bc38d864d05021bbc22584ab07d60a6c2b34281850217ea15ac4c302d90a0611f829b08461fdc3bf837511aa14942a682f10569090625d8573018215c43778899095e21aa060c239011212ec3768241018108e611f856c8183143c1d688b50d7a11c414085a30472030431a4281865e1b9c140432f88e20eb428782b10676) (ReplayFast.packedGroup 6 0x1ae2082c36d061e1ae2027c04f0ed9027e2958072813b174400785aa8127136c2a440658a360e8c1d7806509ed022609a82310b35014e1c582d280431e24147401f90ae1d4a001c00d0af60a9c00f8583098613142c280030b1213042c683ef0042160441f80930a1e014c3d2827900b71edc16940538a1e0eb428240398a1e0eb42684021880a10f200fc00d0325000e262858509821634006857b0006160400f83a3075a00842c585b505da1492010c00d03e9007e260858d04e213042c6880500a613042c684c308be00342bd84730af20224281850b0a26162c252857e8007130c00f8003007213042c684c50b0a016c0298169055a0d0c19c8217013e141c01082fd07fe0b1a02dc4c10b1a13142c283ad00a700342bd84a3097612f42c588f30b05007e2628585003e0d0c19f8583001a15ec25184bb11e6162a00fc4c3001a15ec260858d098a161400f8579055a022421a800706f2059c1fe857f08be0734243844b054d00e6029800d0af6001c0ab803880a713042c684c5013a161201cc4c50b0a130c15683fd098613042c684c50b0a0ab4233847d083609c4006857b10be086c110809f007212ec28183310a460d0a01cc02107660b4c01c82a3040a006a00fc2ad044a058c01a840b020a016c3928053003e001a044c5b1098a16142618089055a108c2c04089898216342618089084a15e20e7c29d0efa09da0c9c4bd0af506261bf82d282fb0bec0be418583ce12820c1c383030505c6353817083070b4c1c881ce8303130c1fa417f88521de20bec12107b9057e21185c082ab0a5c1b1889e827f0dc4436413d89aa138424284f306c60f52091c9270b21041613c821a820714641e1410186ca0c4a067c11d0b25031e39084ea817b0d7c08283b8816f11f43388437093102a6225841d1141024e2878542810f06cc270844f0a9501e609881f100b901de26b84d90a8d01d612b8765074617241ed406583ba1ec202bc42f02ed014628d8291051e048c0ee40478a1e10aa01ac40b0a5900a60808360802f078c269400f845a15ac0148347001e0ac40b186f4801f15ac0148341002e0054116872500ca01dc033816301360cec1d1834704ae003c0498079006a01d436a81fe806b170c02685ce802f15ac04d822d0d1a001c2b5809b00520d0400b800f045a011c1c680350226166402686af0b49011e2b5822d02be1bd201ac00f0ad600d400a4029802a00a42b5810d001e00d60498866805300542b5809b045a033c01780290dea057c0b180350095005e00a856b013608b41a286f502be058c00b867f009602a401ac10b05620cca00bc0290266033a00ac70b0ad5003e2b5822d013611943898257012e15ac023822d01361a34028800700fe165404385e5002e0d141b780bd002a178c01a85bf001e008c033800d05620cec1d1874709ee0f142f882eb05da09e42f681ef00b9005e2b5822d01361a340288007002a1c2c27e816305621c7200ac22d00460d64023801704fe025c01a85bf002a00341f08713004608b402b8193081a0fe2028c56b012e00d42df800d045a1c940b68162808f08b404d868d008e001c39287eb00a2058c1a382b100c9011e04b809b045a008c01a85bf018e003433f86af008d00d6049822d01361a3404b84750c4e00d402885e5068a0d1c2f184bb07c617ba032c22d00a20d1404d8065123e040c35783ba812708b404d868d012602dc04d8097045a16fc006870b0d5e249410f826f04ae17c40b1804b006a00a402385e50b2e031c15885e300ce0ba43a640b7813608b405180b7097a053c3578574816f08b404d80a30d5e087c0b18035016e09340a785ce816f08b404d821f02c600d4385826f124a012c01486af0d1a02dc0068047018e04f42cc83c90b4904f6116809b0c2102de2c882db0e19024e313815480f308b405b856a80eb159c116809300f21b7c03a813d00c901e62b384c30052024c11684dd008e031c03ac06700f201d430585a5049a13ea09ec0d90d4502de04d86ae8167008c4834097812e04f40c2822d02fe02cc05b413d845a04fc33d87e7027a060c003809304b6086404b817d0bc104f604b822d027a1a9c33c8265096504fe04b8181045a108409f818382a6025a0bfc097045a05fc0148789043102a6017834f019d025e04b80a903b2132a05bc02903d5025e05b818902be1f9c1168097019e00a40c181eb8f120a3204bc18902be1f9c1168097042e19e41464189845a12d40c480290f1217a205bc0b703d60a2c3c940b7816e08b43ed45e989960a322f0c22d0519048609981210095176e09982fd07b9176603a86530c6a09cc13a81250bc114b60ae852c8b971ed42e045c986021a122e3c34905f60f7a2ddc34f0fb10f0628c83c08aef0bec24b416f82de15da2dbc4bd0ad116d625e858283b307643f345b381e2003c07945b1883a16222d1c02f069a03422c3c22903da161c28d828e8b0f146c2c345a189920364025459f8d0a0a4a2cec2fb02520d3c1ef42a18542001a218c41f0861166e28d8880859310dc17d82c88b2f0d6404d80470cfd0f561d182eb07a9164e096804a8b1f0eac26845878f1204dc054456f846208fa2b6c1d709391556091813700950ede1db85d48a6f0c041ee418d886e14da016c02d0319076e0ed849e8aa30e041c882d287770d7c1dd44ef8a36)) (q (ReplayFast.packedGroup 6 0x91c0df84030386012c358802c8543022c03d8006850b067c169428388a615b213ac14f049904ee22f82810201037606e813a8273037409c40ef81de1572079c0f30ab9047608e855c825b04b42ae4273872a1572138c3930ab909ae1c1855c823304642ae411b8236157201dc03b0ab903ae075855c81db03b42ae403f807e157203fc07f0ab90236046855c8117022c2ae412b82561572092c1250ab9049e093855c80fb01f42ae407b80f61572040c0810ab909a61cc855c84cf0e742ae40e581ca1572074c0e90ab9034e069855c81ab03542ae426589da0efa131c4ed0a3d098627f8574849f140c2ba424d8a0215d2120c5050ae908461d88574841b144c2ba41f9883215d20ecc3b50ae9073e1398574838709d42ba41c184d615d20ddc2690ae905f620d857482cb09842ba415b84ce15d20a7c4710ae9043e234857482030fbc2ba40fb84e215d207bc5110ae9038e286857481af094421340cf86ea073a02ac42900a903361a7817c817f0c2c08040bd869e176a05dc0150a4102962288442809b01342b440a380560332041c0cf0ab9013e1d585748073020c2ae80630ad200e44bd838f002a028c05f8927009e001c01f8285019e1afc07d85df0f4e16e2051c0630635020e08780a4802b070400a84b900d315a4020c0630ab500560e0824d0aba07dc05180690076049405f81c300820b3c05d84b9000e053c03f857501ae0052020c1c101460104126855d049e02f415c8083002902f60fb824d0aba070405e80d7803a0e5205ec24d0aba02fc16d8014816b142c2ba4069849a15740e080a300d2034c02586ad008101a60e080a3048e18d4020c5350ae900760dc85690ac21d6c2ae806302b6156c00e8561000615a43ad855d065a056a00ec0bf0bb20592001c01d000601a42b0401d800615a4031858b01c615843ad855d04fa15c40dd85230aea02fc2ec81d90d5a0b6c0038317007e010405a80f701ae02f40258363073e00741e282dd05c20bb42fe83470581038e2b48561000609f41d180e300d206ec291857503b3140c12b82710c7e177a034c56900c6162c3ad855d009a02fc16d85750bb21ab4034800681c715841d1856902b606e4071857100221922071c56900c615840dc855b001a038c44941b98ac206c600681b8802b1ab43b1801482b70f242ba40e38ef6003a022c0450d6200dc0a981b481971ab42ba4015809618d432b40038ad2018c1b68015094e1304047823d000615d43a58313041a019c14b855d036220443668271017e1b4c003803b003a032c00d82dd01c501a618b8069085900560ad801480d30c5c01f80b501de012c0eb80d703b211fa00ac569009a15d41b6806309ca12bc108856110d61dec0fe8271028e0052023c50f0ae900e64bd8047130a00e41324047849e235403184af0d9e138c1b1844f008e080c034837b06aa07e210fc45b05a507e612784e30dde18f4127820300d2157403384450ae2157c0f180bf08f20a82023c1f9014d00e6127800d11aa037403181fd048212ac25684d509b215d401c84e706f60b5c1f580a90846104413185710506143c023821f01fa1b342e94039801a112c1f3857107f200e4194856a8483235427284e3089e0f94120837a826f0eb42ba40c983da146c198406589aa130428d8301026e1504032825707b613d41b1845f0faa1114064425f92aa157211cc0f70ab9081628b81e708b207c407a804b01f2167a078c0f10ab907ee1a183a907b90146111851b10ca12dc02841f185fe1fb20cfc3890ab9010e021855c8307060c2ae4187870e15720abc0d70ab9036e0cb855507ad03660c985ee81930c040f8849c813312c42e0402b8a2a00ac1c08830805712ec04c84510a2a00ac2758395040a067c49980db01b223940eb81ae81331454064402b8a2a00ac04c80c985a615440fd4099847215d422884b90ad201342f180af0536145404c855d00de1c9c27540998a2a0e54418402b86720cec28a8451097613ac0ab81e7067e0a4c14a81870ab600ac1e8834f093a1284204841680c30d141d7809880570cfc149868504be0c0424e84a1082e11041688409049600ac03080c8830f028c19b415783da145422884eb067e0a5414985c9093a1284220818702ad0cfe2aa83d308d50cee28a839512c90ce6169839112790cc609a8636861f0a6c45e42398472145422c855109d508e628a846909fe11442348515076215b41d884510a2a0c0411c804a854f0c3402685750a1e22bc070855d0b3a0a9c0c187d70bbd0be6342864e830703740c140418b6603bc1ad8041073d0ba62df864b0bdd023e0068852810b023c2ae404f810a013a163c06701021c5c2ae404785f6011a156c58f0ae90a9e1ca859c825304a42ae428b8106157213cc0bf0ab909be1c7855c84cb01a42ae4175884a05d2097c12f0ab9098e208841d07de15c2112c27d046a199c2d3421f881a104420e857106020fbc24f421b8a36155432741eb8a3607ac0284219888a06ba10bc1e5051900d601a8095000d08160f1818c83ab08ac42187e704c6075414741f5838e04820f7c0f5009507ae342813711010776451894b00ed076617c839e8327162c03186088323160403185f282e305c40c841698ac6159404b855e802b156c2b180150abd059e2e885d500c615f20abc495091a06ba082c10512e2) (q (ReplayFast.packedGroup 6 0x7f40a28209044e09c415685d30826016a156c1db008e016c14e8409060207a424f41fd83fa09c6222804700b60a74204830103d212820fec80700b70404023845b053a0ab402d4175802a07f4101817506221b3a135c4cd0ac902ee13c8006804b159405d8129004a05e211bc279050900961a78565017604a4135827105a6009416885bc804b082c11b802504f20a8e0688006853b032c0cb804a850708e40c9c0cb032e064a13ac89f09c206cc14e84d912b9070e0e381c30095073e0e78274834303dc11f415981ee06840ac426582260dcc21388a709ca0f2c26b82d505dd085e114825b042e24942aa425f8422033204dc09b05fd0466092811903350976095811b03dd0926095811b0337032c0254037807608e4077815701aa0e7c3ef80370336001a120c29103821ce210bc1df04520a32009c26f06960a2c00941fb809e0b5a0d2c15705da03cc34281a5049106760b2825e833307641af873905da064608f829281db064437940eb83ce06740d781b5033203ac07680e9007600fc02582930f36001a0f8c2310ade03d413287e70b42059410b402d87b600b424e41db88be076a021c269008608e20f5c4c901a6012a010c843023604ac39c8020838b04ac02541bb821e0a0a0dbc0fb0589065e0e180d3048d064e01d804a8323095c126418b8422093a0acc11f02b10626040820880a70dfc02941858bce00e42e24037806e0b9416e82d90369056608080f70499044601d803f0d0a154c00380d5099101e6095828c80a301442b9401380260b02028c4b9009900b6165802c806300b422283630faa00ac2b9402d8056011c0188111029e05641ad837f04d603340168051032500b60238111029e00c40ac835b019a09ac1bf802b005a0bec174807903f615a41b181850c2617343d1858a830b0d8c3da85c5116215ea0acc78f0223011c0c2815880f315540dd80788063011c01884110846109408081110b5906161ad82608063159c0188185053615a20c2c44506c621fc2b44167826e09820acc2e50aad052e11781ea80f3146c1e780790aa900c622982e5031100b6016814b0926123c22283630faa053c2aa87d502ca0a4a016c02d029608c41178223092210fc247848d08be0b94222802b0b160b4c0b5837f04d604042778569006201ac0fd89690bf9052e25e843f05ca052c13582d28297052c016822705ca00ac1d0835b06ba12442478185048e07d41ee414b887e0b94222836300560b4c1bf826b0ad20364028857f00d6235a028c44506c619d2016c02d00a212f40b3802d029600ac24784450ad201340a7810102b225041ad80cd063905661b1815882cf10fc172844506c600ac2f782d306fe15a43ea810102b310444b9414b805610fc24782e5088a0d8c169835b06fe09ac0a585ef0faa03ec127414b8cea064a016c493087e1234172844506c600ac0cb81b702a2062c0e2815905a60d741bf826b0ad2059c263814b032601341288101077a00b40c8414b88be17bc3ea814b020106de0cb843f08be0b942228363005606dc0ac82d306fe15a40b381f10b5617bc05c87d5020107c622f8063009a15e40edc0b9020106de22f802b083e06dc0a741978926123422f844506c600ac0cb81c5083e053c0c581b78faa05aa0cbc121032d062e0a8818a832f124421f848f05ca06141ee835b05a506161a58345014302842b4416b8b7202e42ef41598aaa166a0a0c12f0529047e0e081bb009504462078261049a0f3408581da814b0ab41694079829e090202cc15b049d00c62b4823106c600ac02c84450faa00c4035858a80b30b94135855680631f54396861280530594126400b821200a2000c45900161014000851703e213ac1ae84c88003002c202851700b2044400080a508ee0b4c1798457125607c42758079083e0b841618031023e05ac1fb40a58016101428b80a5080224ac169845103ce0972052c00b080a145c0c240598016145c2028059030a10140a08401014a24ac1694059801610141f8800b080a145c20b8058822312e40058517080a001c0888159030b10e402c4159880a145c0ac82f305a6105c22881e709310566202802b0a2e14241698457054601e42508497036e100408f8353057d04460058517080a10ec02cc2d305e6115c0c2400b897211642b3800b02b202b416685170186145c0f3805900de238c2d7823508661f9c14a4059927a0d8c0f3802b0a2e1c5c2d7807905d60c141e5805902220a5411a858282b3159c0058425015a145c22c80c302b2065c38b802a832f1d142ea825b0f7a13aa0acc4590a2e051c0a1893d033e0d74471824703aa0eda0a1c8c90735030e0cf84ea8017002c22884170c39002e25d800a80f3103c381400b8286002c16985f30a2e115c189806f127a079c17383288017145c0a1802b062e0b4c0618313127a079c3ef82f705ce12840cd8197036a103c0ac870f0016160c03c87e70b3d0ca60da8145099d0c5e169802b0a2e115c38c831384ce13aa0a1c5c305a61704061851709d60d8c1738143028a079c0da41a1880a0682185c5ed005617ba17fc33d026e0cd2176c03b01e50b6e202857685af055c1b04013802608e2168c0fb0f3d0b3e07d824c85830a2c137832085730e8c130428581aa001a125c2670509034606a8932804b009403f80d0837f00ec02e402d8496) (ReplayFast.packedGroup 6 0xb4c087861c8093156c06b828b00fd000e2b48003009e1114224844f02a207dc2b881e300e201241b6811304a2014c1e5407186da0a6c1f18715017e0944038404f8ad2027c211836d000615c424187f104a2136426b804f019e024204fc09f0ab5024608682ef079501de2b28005008e156c03b841d0896027c04880a106e613e2050c0a305161704017808d04f209a40c382d3063e0344499800701d2041a048c0910146158204fc56900060db4119897280ef10742258015070a2334271837106e612bc03b81ff0a5201ca019c1b5035e00ec01f84030065026e3538206811b0a2c034407f82320a74034804303c200ec1b181870a7e225423d401d89760072020c06d0081011e023831b008e12ec1868565003a001203ec06f0a9901a608c8282808f011c2b2897b0009018e03e808d000d018639585b6808f011c2af405d85160d3408c87cf0539011e2b98047097a15940238005061a158402dc015028e02ac224844f0c8e080c45386cf0a960dcc04f40478ae615940238569000a224c2ad810d06da0f2c067805b053a03e406e405b83660494128836b00c5012e02586a100b9011e0238565000a016c2bc801d01f60b8a02dc0470aca15a4002801d00b6036421281b7028a05da02dc55b003a224c2128227020a0a6c00e8571009e0944132404780b6011c2b2800500c2148a031c3bd05dd01862b480050ae6158c1b684c7009e0944367886a80b700140238565034e157c2b8805b0ad2177c0ed804f0572198202dc5710ad20db406781b3009e044c12883cb077a014e45382ee809f0a7413c81e9054200da023c00500061592022c17d049900c620e85708047077c0978292801707e41264005800a08340b280cb0aaa0a4c0c58738800b001425c800a803712f401c856080171594005800502f609bc096400b8ab6006c2b08005013615cc2b28015000a0d2c00580310ae2011c0f1816d009e008c16f8453014900c605486ef119a0a5c25783630e6a0c8200dc4bd000b002c2b2856900c6156c00281d3001d0016005801b0aca15a4031855b014202d41a2813702ce093c0e3812107ba0bac22f802b0ae21074242844500a602d41a2813702ce093c0e3812107ba00c41c883810f2e00ac1838005008a001a011c101081e127a00dc01b00d2159200dc00b0aca15cc05d8137068a1e5c2b4805b008e15c422580bd089610740948279000e01fc01f802302a6006c0aa823880b70d1409b80610ae2016c099853680c30d1409b8569083a112c030829b064e04a41ec836310fd01862258323001e018405ec251097d018605181b100c102ee2b48063019a011c2b8855b018215cc05d80bc819b15a4031855b0ad20334060c0c1001d03362b980bd04a20ddc18a80bd04a20ddc466857103c60ef40d884e70b8211140c640bd8372028e0a88233031101862e08129032e032c358804b00760bf43c0405b826e059c0e1824e80a702f4030819a809f04042364049832606d2009c2790541002e2af85650092014c00984bd0016156c01c804e8017109405188930ae2011c005823d0ac60b3c22f87370201014e02484bd0aca014c00988930ae200ac06f805b0bbe04ec02382ce80b700ac3d385cc80a7012425e85650092004c4498571008e0d2c0518563059e073c090810f00a6016a051c2510f4e1582024c5650ad2018c2ad85690aca004c02480b5008e15c405d85728093028c2b485650026012407084bb0ae204740b38345026e117c0a7810102d60ccc06682b0823b074c30940e181c20d14065811c81c3073425d8613050e095c100824e809315a42b2801304a20ddc21280bb0ae2038417d80490272130c1f084e7088a1fcc2b64139820224bc16d40e184a20ddc1de85668177094427440a38ad2159400980a3016a04e405a80df008e15a41bb8571077a07ca051c565002605d409b8345017603842e680a302ce093c0e3811d824206fa05dc1370ad209441bb811d077a170427381f3088a02ec2b841758aca15a400980e10b8a08f43bd40e181c215a209cc5cd01c3051c07040bb85f60124066814f0ad9002e09b82ff067a0bd405d82d306fe002c1ec8545027102ee08781668093012412f4041828e0e9a018c0b5026e059c1ec81f5049d004e0098565008215a425e8031008205d42b4826f02f201f404680ba82eb00e42ad412d8196065c025803b025a0bb411c808d046d04760a3817480b7011c1ef83d9060208440e7804a80630474096819a804b09d42734013804a004c2dc80b504e613ac22a845d03f60b4a009c0250252004c0eb8569006200ac02385cd00b60d3c17d83df07ba060c10881ba80b70204015805b028a082411382ad0bbd016e01585fd106e016a0ebc4bd009f12e42e64031804a00c421281290ae207342b980b504e613ac222845508ba0b4c027883307b506fe09b83dd02ce0bac22f8488802700940188425002a051c49a85710056004c30481bf054e17f20dfc147084a0c3a018c1290bde02d413984eb097212ec22288550ad216fc027814707b20df41a785e2804b159426f80310ad20d2c16084bd052e004c2b880a9004a0fb2009c26f0252011c2e38012804b00c42b484bd051604a40128012813708f404d808e8063157c094826b008e07f41a782fb07be0f74018821103ae15b40a786a1037e012a0fec7b30102)))) (q (q (ReplayFast.packedGroup 6 0x26c164400f8012003c1918571055e0fcc007821d0acd002e2ad81850092096415240098ab6006c003c5650ae2032400485710016161c0a585bd0006130400980070b8a0a0419584f10549001e00180650d0a001a009c51b03c6084c12b821b01b610c2005c0090ae2156c00585870ac5002e00184c10a3609ec1378023025e01d2004c5710056000c028830b0b7200ac25e85cd0b0e03f42ef400781ea086a002c55f005200441b6800309aa013400287b5000e0a6c1de8715017e019c04382430a7a15ec4908254800f004401480050f6a15c4004856703ce0db421b82b508de16f41218151045e1a3c0a680671172009c003816100be1cb401285d680131ed42b881e706da000c10580090b8216041218151045e1f5439584450066022c03d800a80131ed42b880090ac2068c1214009886e000c245820b03ce15ec2c2824302a208bc3478009117200d4009816100be009201ac00309aa100c10c87f0800b00a40088571046a1ed4002803508460a6c0828560806b1ed40f3800309aa02c42e04005846a079c00184c1022e10dc01780b30d4e122c00385c5012a001437e4029800600860268564802315a4001804d002200f42b88029006a00842b9829b0846116449e851702860d8c25d8145063215ec035819f01d601da01ac021065e17341638242805315c40148021015a162c2e682430e560162014c021065e17f408b85cc804302bc2f740118abe15c4001804d01fa00a438c8169006a158c1148021002215ca01ac5ef0ab61164008806d018d00a607e8003009a19c42b8803700521f2c01a40298ce215c42f785e30ab61164008806d0e5602dc01484ce806f00dc11a80970bbe174c28b80010eba00bc21b8054806f000c2f785e30ba2027422c8011005e0e9405b848108be10440c0851c806b162c2c08437040900a6275824b028a11040d7402586a20af407f810b0519007e0ae86d0803b135427a845f0879006628d822f03da0502009c5790017053400340058822057c01a8029003209fa001c005003a007c03080050016000c00e84bd0026137c01b829c803f000c00e800b000a156c26f8231018a06840b28553009500762b0801d003e002c3b38004803f000c01280050016000c021841d08960e14178801f028e22740d6844706e2015c14f401f803e000a021c07f0ae1007e2af8229036100760058003000a007400f8561028e1ddc012c02500b9007e2ad8561000608ac0d8401d8016000c002801d06e6010c00f857b0af2094c0ef88cd0ae203dc0b2828e803f002c0018005008a007c2d3404586e6094c46681a10ae1010e001855b006308d42af401d8016000c002801d0062011407b80430af2077c02ec16504920a32021c5710896049c2b880690086059402e828d0b5a072c0bf4043824e010a034c5af02ca206a021c81b051601c408f8043060600ec154403180060074018858302de05941248043048e09140ab853e8063000c11a81270b5e0a2c021816500d2061c40c402583ca0a7200ec00b000609f4002836d003a00c402280f70ae20e142258024806300c42bd8579070a0282018c7b50449007600580030822108c018801d0b950116022808d03be15e202cc279057500de0f2812b006d012e0f88006808b023409382408017002c020c4bb0ae5002e00584b90ae500a62058366803f059440d80cb0fcd002e2b985690016007c002800301c60dbc014855b00b20e8c3114029800a0dbc00180e302ca0f5c127810d1055007e00585610052000c07181d5000a051c03e80410002181c0b280450fce007a020c005028e01f42ea800301c6024405c40298006157c11a80e307861d74098811e8017002c2b9401d8202079c0ac400b8006038c00e8173009600a4020823b02b60164005804500ee038c0cf809e80ef215418982d28083038c04681e500ee1ce2014c0050096007421281730006038c1f084c30082170c0a38807088a0c4c06184eb05a60d8c0de80290baa056c02c8221074604241e387390f51010600180e30ac201042ad404b803a000c071812703aa023c052804b0b8617543a28067013202a2025c00301c6075421281b1009602660cf826701460b4a025c003024e038c27580a9088a117422a806705a602640cc8261049e0d8422f817d03820394242873905d6012a054c0e309d608e401d81a903210296001808f000215c2051c0a30015023e00180e303aa023c41a801c814705940014029800602e422f8028803b000c2af80a304ce067c00e82d28147038c275845508ba0674169407f83ce01fa050c1df00fe15c204fc19903b20712048c45f01d901de08f811b00ed023614782950256047a03cc9250de2034c0f5867900f101fe07b8165039e0a4c12780ff038901de071829080e30a2c2d140558d8e05c2024c57d007216f200ec279054600fc0a986f68007000c25c80030aca0074002404785360152001c565000a25ec2b98565008e001403b8003009201c42ad407382c60fea038c411081a01c408983730ae204040f180d7088a24c424d4071882215c40468269030e087a024c0490005013e25e8560801b00340ee8529009e05141f281b10ace0fe40c7404f80e6080a024c55b02e60124224844f009e094414488a70391013e0248445009e15c2029c1dd0a520adc03983e90405013e0468269030e) (ReplayFast.packedGroup 5 0x6a000c003061a01342b280030982001c18680050026004421285730ae21bf40004013802e004c00184c1000e157c203880308c2011c2b34013802610740d54013815a004a00bc013036202b2009c573000b001c1b68003000a10943ea844f08921354479830d009a05dc0e883e90a6602fc2ac400580061354186800711e60012003c0070ad2001c0148013003215c40018017025e130400f40138032000c26a801304ee005c003804d08961bbc3ea8369003a006e00d8974803b109444e83110a9d006e0018531032a149a00cc017025e00643e5855b103a06c200cc017025e006400d82730976007200dc5cd022208c404080ef01aa177200cc017003204bc12d879f03060074111828d02221ce406980f28033005c097801302e601042e6823b0a320aca009c003000e01342b280030026005c09784c10042004c225841d00061f541ba836909aa1bbc00b8007009a1ed400d4013802e04bc00985b904e60062009c2170026005c2b982730362007609785cd00330c240d288548027004c00b8003098204bc00c801d004315c400fc1e70a360a4c12b83970eca117c1d1802d06020be200ec003000e01340fb801909aa1bbc00b841d08961f541b483750037095429c853b0a5e149c0a484468033005c25d85b9003215c40018017025e16e40ef8243045e0a3403382bb04ae08543fa844c802f001c2b480170ab601ac05340178006005c00980890ae20aac0204017802e1584009813500de1d1440e8562802f006c0098031002e15c428d823e8037004c0018007009a007400f80fd0035007e09a8097045616e428c8842803b04d42d385cd0cda040a00dc1350b520f042ef40178556000a009c0030042001e003800b884a12f40d58560801309e409140078abe001c004800b009e004c00180170896008a00bc003002e004e09a82350b7600bc00180e71006007a005c0130012001c00d8025000611f426f8263089610742608349027a117c231840b097a01cc2df85bd0016096400e4025800e006c22580030026008a00dc003002e004e009804e8013001c00484bd0ac2006c2258003004726842b2401b8006005e02887048013001c00b834b026a206c0048685089a039c1924017800e0c34001801b00a2156c22580390db61f541288363097a00242e0844d00c6008c2de80170d7e020a011c00300a2112c26086db04a21f5426a8259110a024c1ab837b053218ac136401b897a15840098564802f08e4078803f0509004e10b81b0801f08e4078803b01a607ba004c8030005001e2af8009000e12f40018561041e158a004c009069615c40f1822d001e10dc017801711a2)) (q (ReplayFast.packedGroup 2 0x54001811504ae12a42af40118362003e000804f0ad1002e00285648013000c02885ee800b00042b484b9000215a400580050abe08a412d8078800b00442b98003098205b40d88005010a0022002c27d036200140078269030e087c2b8400f84ba003a008c0010ad10016003800309aa112c377813f05e2) (q (ReplayFast.packedGroup 1 0xc004800d001e2684005400d800a0024008800f001600e42ad800d0822004a006c007000200e402d855b002a014c006855e8027001c000803900b6) (ReplayFast.packedGroup 0 0x8569009e12e40038003082a00042b484b9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292494 : (runProg 6 (evenMask 217) (s2292494,get4 s2292494 0) p2292494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h44 h50 h58 h60 h64 h93 h94 h122 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292494 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2639,Z4132⟩,⟨Z478,Z1614,Z2863,Z478⟩,⟨(R u71 Z742 71),Z2057,(R (R Z3259 u123 123) u125 125),(R u71 Z742 71)⟩,⟨Z1000,Z2358,Z3948,Z1000⟩⟩,⟨⟨Z180,(R (R Z1393 u89 89) u123 123),(R u50 Z2660 50),Z4160⟩,⟨(R Z541 u67 67),Z1749,Z2911,(R Z541 u67 67)⟩,⟨Z791,(R Z2165 u105 105),(R Z3315 u124 124),Z791⟩,⟨(R u86 Z1103 86),Z2380,Z3976,(R u86 Z1103 86)⟩⟩,⟨⟨Z291,(R u93 Z1487 93),(R u101 Z2742 101),Z291⟩,⟨Z588,Z1866,(R u60 (R u57 Z3000 57) 60),Z588⟩,⟨(R u65 Z849 65),Z2253,Z3635,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),Z2439,Z4022,(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u93 Z1583 93),Z2808,(R u65 Z418 65)⟩,⟨Z668,(R u101 Z1936 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z668⟩,⟨Z950,(R (R Z2325 u105 105) u125 125),(R u3 Z3903 3),Z950⟩,⟨(R u86 Z1220 86),(R u57 (R u50 Z2490 50) 57),Z4049,(R u86 Z1220 86)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1335 u89 89) u94 94),(R (R Z2644 u113 113) u123 123),Z4138⟩,⟨Z482,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),Z482⟩,⟨(R u71 Z749 71),(R u57 Z2067 57),Z3292,(R u71 Z749 71)⟩,⟨Z1017,Z2365,Z3956,Z1017⟩⟩,⟨⟨Z184,Z1425,(R u60 Z2664 60),Z4167⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R Z1761 u97 97) u114 114),(R u57 Z2922 57),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z797,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),Z3415,Z797⟩,⟨(R u86 Z1118 86),Z2409,Z3982,(R u86 Z1118 86)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u50 Z2758 50),(R u71 Z330 71)⟩,⟨Z594,Z1870,(R u57 Z3010 57),Z594⟩,⟨(R (R (R Z885 u2 2) u17 17) u22 22),Z2260,Z3666,(R (R (R Z885 u2 2) u17 17) u22 22)⟩,⟨Z1177,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4029,Z1177⟩⟩,⟨⟨Z452,Z1588,Z2834,Z452⟩,⟨Z687,Z1957,(R u122 Z3201 122),Z687⟩,⟨Z961,Z2335,(R u3 Z3921 3),Z961⟩,⟨(R u86 Z1224 86),(R u50 Z2560 50),Z4072,(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R u60 (R u50 Z2649 50) 60),Z4143⟩,⟨Z490,(R Z1655 u94 94),Z2888,Z490⟩,⟨Z771,Z2135,Z3299,Z771⟩,⟨Z1021,Z2369,Z3962,Z1021⟩⟩,⟨⟨(R Z188 u67 67),Z1432,Z2679,(R Z188 u67 67)⟩,⟨Z576,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2926 57),Z576⟩,⟨Z801,(R (R Z2217 u105 105) u123 123),Z3522,Z801⟩,⟨(R (R u86 Z1126 86) u94 94),Z2418,Z3991,(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1516,Z2781,(R u71 Z365 71)⟩,⟨Z598,(R u101 Z1901 101),(R u57 Z3014 57),Z598⟩,⟨(R u86 Z901 86),(R Z2270 u124 124),Z3752,(R u86 Z901 86)⟩,⟨(R (R (R Z1206 u8 8) u22 22) u23 23),Z2472,Z4035,(R (R (R Z1206 u8 8) u22 22) u23 23)⟩⟩,⟨⟨(R (R Z461 u2 2) u9 9),(R u93 Z1592 93),Z2841,(R (R Z461 u2 2) u9 9)⟩,⟨(R Z701 u94 94),(R (R Z2035 u8 8) u39 39),Z3231,(R Z701 u94 94)⟩,⟨(R Z969 u67 67),Z2343,(R u3 Z3931 3),(R Z969 u67 67)⟩,⟨Z1228,(R (R (R u50 Z2567 50) u58 58) u178 178),Z4078,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1388 u89 89),(R u60 Z2655 60),Z4149⟩,⟨Z526,(R u50 Z1724 50),Z2907,Z526⟩,⟨Z785,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3306,Z785⟩,⟨(R u86 Z1053 86),Z2373,Z3971,(R u86 Z1053 86)⟩⟩,⟨⟨Z286,(R Z1443 u124 124),(R (R Z2697 u114 114) u124 124),Z286⟩,⟨Z581,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),(R u122 (R u121 Z2978 121) 122),Z581⟩,⟨Z805,(R Z2221 u123 123),Z3601,Z805⟩,⟨(R u71 Z1163 71),(R Z2430 u103 103),Z3997,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1560,(R u86 Z2794 86),(R u71 Z369 71)⟩,⟨(R u93 Z637 93),(R u37 Z1913 37),(R u57 Z3111 57),(R u93 Z637 93)⟩,⟨(R Z914 u114 114),(R u37 Z2281 37),Z3868,(R Z914 u114 114)⟩,⟨Z1213,Z2484,Z4043,Z1213⟩⟩,⟨⟨Z470,Z1598,(R Z2856 u103 103),Z470⟩,⟨(R u71 Z733 71),Z2053,(R (R Z3235 u64 64) u191 191),(R u71 Z733 71)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z2349,Z3940,(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1296,(R (R (R Z2618 u19 19) u35 35) u179 179),Z4109,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2641 u113 113) u123 123),Z4133⟩,⟨Z479,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2875,Z479⟩,⟨(R u71 Z745 71),(R Z2058 u103 103),(R (R Z3260 u123 123) u125 125),(R u71 Z745 71)⟩,⟨Z1002,Z2359,Z3951,Z1002⟩⟩,⟨⟨Z181,Z1421,(R u60 (R u50 Z2661 50) 60),Z4161⟩,⟨Z546,Z1751,(R u57 Z2919 57),Z546⟩,⟨Z794,Z2170,(R Z3316 u124 124),Z794⟩,⟨(R u86 Z1109 86),Z2382,Z3978,(R u86 Z1109 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R Z2748 u113 113) u125 125),(R u86 Z293 86)⟩,⟨Z591,Z1867,(R u60 (R u57 Z3001 57) 60),Z591⟩,⟨(R (R Z859 u89 89) u113 113),Z2254,Z3661,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1172 71),Z2444,Z4025,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1584,Z2811,(R u65 Z424 65)⟩,⟨Z682,(R u101 Z1938 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z682⟩,⟨Z952,Z2329,(R u3 Z3905 3),Z952⟩,⟨(R u86 Z1221 86),(R u57 (R u50 Z2493 50) 57),Z4067,(R u86 Z1221 86)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,(R (R Z2646 u113 113) u123 123),Z4139⟩,⟨Z483,Z1641,(R (R Z2885 u64 64) u184 184),Z483⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),Z3293,(R u71 Z751 71)⟩,⟨Z1018,Z2366,Z3958,Z1018⟩⟩,⟨⟨Z185,Z1426,(R u60 Z2665 60),Z185⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),(R (R Z1763 u97 97) u114 114),(R u57 Z2923 57),(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,⟨Z798,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),Z3420,Z798⟩,⟨(R u86 Z1121 86),Z2411,Z3984,(R u86 Z1121 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u50 Z2764 50),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z595,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3011 57),Z595⟩,⟨(R u86 Z891 86),Z2262,Z3670,(R u86 Z891 86)⟩,⟨Z1182,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4030,Z1182⟩⟩,⟨⟨Z453,Z1589,Z2836,Z453⟩,⟨Z693,Z2011,(R (R Z3208 u94 94) u125 125),Z693⟩,⟨(R Z964 u67 67),Z2339,(R u3 Z3923 3),(R Z964 u67 67)⟩,⟨Z1225,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4074,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R u50 Z2650 50),Z4145⟩,⟨Z522,(R Z1656 u94 94),Z2889,Z522⟩,⟨Z774,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3300,Z774⟩,⟨Z1022,Z2370,Z3963,Z1022⟩⟩,⟨⟨(R Z189 u67 67),Z1434,Z2680,(R Z189 u67 67)⟩,⟨Z577,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2927 57),Z577⟩,⟨Z802,(R Z2218 u105 105),Z3546,Z802⟩,⟨(R (R u86 Z1127 86) u94 94),Z2420,Z3992,(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨(R u71 Z366 71),Z1519,(R u86 Z2783 86),(R u71 Z366 71)⟩,⟨(R u93 Z628 93),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3015 57),(R u93 Z628 93)⟩,⟨(R u86 Z902 86),(R Z2272 u124 124),Z3820,(R u86 Z902 86)⟩,⟨(R u86 Z1209 86),Z2476,Z4038,(R u86 Z1209 86)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),(R u93 Z1594 93),Z2843,(R (R Z462 u2 2) u9 9)⟩,⟨(R Z702 u94 94),Z2049,(R (R Z3232 u64 64) u191 191),(R Z702 u94 94)⟩,⟨Z970,Z2345,(R u3 Z3935 3),Z970⟩,⟨Z1233,Z2594,Z4105,Z1233⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1389 u89 89) u123 123),(R u60 Z2656 60),Z4151⟩,⟨Z529,(R u50 Z1726 50),Z2908,Z529⟩,⟨Z787,(R u122 Z2155 122),Z3310,Z787⟩,⟨(R u93 (R u86 Z1054 86) 93),Z2374,Z3972,(R u93 (R u86 Z1054 86) 93)⟩⟩,⟨⟨(R u86 Z287 86),(R Z1444 u124 124),(R u37 Z2703 37),(R u86 Z287 86)⟩,⟨Z582,(R (R (R Z1844 u4 4) u44 44) u164 164),(R u122 (R u121 Z2979 121) 122),Z582⟩,⟨Z808,(R (R Z2222 u105 105) u123 123),Z3602,Z808⟩,⟨(R u71 Z1165 71),(R Z2432 u103 103),Z3998,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u93 Z1580 93),(R u86 Z2795 86),(R u71 Z370 71)⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),(R u57 Z3116 57),(R Z647 u69 69)⟩,⟨Z945,(R u101 Z2304 101),(R u3 Z3895 3),Z945⟩,⟨Z1215,Z2485,Z4045,Z1215⟩⟩,⟨⟨Z472,Z1604,(R Z2857 u103 103),Z472⟩,⟨(R u71 Z736 71),Z2054,(R (R Z3236 u64 64) u191 191),(R u71 Z736 71)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),Z2351,Z3942,(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨Z1305,(R (R (R Z2619 u19 19) u35 35) u179 179),Z4110,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z1330 122),(R (R Z2642 u113 113) u123 123),Z4135⟩,⟨Z480,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2880 u64 64) u184 184),Z480⟩,⟨(R u71 Z746 71),(R Z2059 u103 103),(R Z3262 u123 123),(R u71 Z746 71)⟩,⟨Z1008,Z2361,Z3952,Z1008⟩⟩,⟨⟨Z182,Z1422,(R u60 (R u50 Z2662 50) 60),Z4163⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1753,(R u57 Z2920 57),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨Z795,(R (R (R Z2191 u35 35) u44 44) u171 171),Z3318,Z795⟩,⟨(R u86 Z1112 86),Z2388,Z3979,(R u86 Z1112 86)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2753,(R u71 Z320 71)⟩,⟨Z592,Z1868,(R u60 (R u57 Z3002 57) 60),Z592⟩,⟨Z864,Z2256,Z3663,Z864⟩,⟨(R u71 Z1174 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4026,(R u71 Z1174 71)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1585,(R (R Z2829 u23 23) u39 39),(R (R Z436 u89 89) u105 105)⟩,⟨Z683,(R u101 Z1939 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z683⟩,⟨Z954,Z2330,(R u3 Z3909 3),Z954⟩,⟨(R u86 Z1222 86),(R u50 Z2548 50),Z4070,(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1363 u19 19) u28 28) u155 155),Z2647,Z4140⟩,⟨Z484,(R Z1653 u94 94),Z2886,Z484⟩,⟨Z758,Z2117,Z3294,Z758⟩,⟨Z1019,Z2367,Z3959,Z1019⟩⟩,⟨⟨Z186,Z1428,Z2666,Z186⟩,⟨Z574,Z1799,(R u57 Z2924 57),Z574⟩,⟨Z799,Z2203,Z3472,Z799⟩,⟨(R (R u86 Z1123 86) u94 94),Z2414,Z3987,(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R u71 Z361 71),Z1512,Z2767,(R u71 Z361 71)⟩,⟨Z596,(R u101 Z1891 101),(R u57 Z3012 57),Z596⟩,⟨Z892,Z2264,Z3689,Z892⟩,⟨Z1200,Z2463,Z4032,Z1200⟩⟩,⟨⟨Z456,(R u93 Z1590 93),Z2837,Z456⟩,⟨Z696,Z2028,Z3211,Z696⟩,⟨(R Z966 u67 67),Z2341,(R u3 Z3925 3),(R Z966 u67 67)⟩,⟨Z1226,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4075,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1373,(R u50 Z2651 50),Z4146⟩,⟨Z523,(R Z1658 u94 94),Z2892,Z523⟩,⟨Z777,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3304,Z777⟩,⟨(R (R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23) u29 29),Z2371,Z3965,(R (R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23) u29 29)⟩⟩,⟨⟨Z284,Z1437,Z2683,Z284⟩,⟨Z578,(R (R (R Z1839 u35 35) u44 44) u164 164),(R u57 Z2928 57),Z578⟩,⟨Z803,(R (R Z2219 u105 105) u123 123),Z3548,Z803⟩,⟨(R (R u86 Z1128 86) u94 94),Z2424,Z3994,(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1521 u22 22) u29 29),(R u86 Z2788 86),(R u71 Z367 71)⟩,⟨(R u93 Z631 93),(R u37 Z1908 37),(R u57 Z3106 57),(R u93 Z631 93)⟩,⟨Z904,Z2276,Z3823,Z904⟩,⟨(R u86 Z1210 86),Z2482,Z4041,(R u86 Z1210 86)⟩⟩,⟨⟨Z467,(R u93 Z1595 93),Z2850,Z467⟩,⟨(R Z703 u94 94),Z2051,(R (R Z3233 u64 64) u191 191),(R Z703 u94 94)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2346,(R u3 Z3937 3),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨(R u57 Z1239 57),(R (R Z2615 u35 35) u179 179),Z4106,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z178,(R (R Z1390 u89 89) u123 123),(R u60 (R u50 Z2658 50) 60),Z4152⟩,⟨Z535,(R u50 Z1729 50),Z2909,Z535⟩,⟨Z788,(R u122 Z2159 122),(R Z3311 u124 124),Z788⟩,⟨(R u86 Z1056 86),Z2375,Z3973,(R u86 Z1056 86)⟩⟩,⟨⟨Z288,(R Z1445 u124 124),(R Z2722 u181 181),Z288⟩,⟨Z585,Z1853,(R u122 (R u121 Z2982 121) 122),Z585⟩,⟨(R u65 Z840 65),Z2250,Z3604,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),(R Z2434 u103 103),Z4017,(R u71 Z1167 71)⟩⟩,⟨⟨Z386,(R u93 Z1581 93),(R u86 Z2799 86),Z386⟩,⟨Z652,(R u101 Z1933 101),(R u57 Z3117 57),Z652⟩,⟨Z947,(R u101 Z2311 101),(R u3 Z3897 3),Z947⟩,⟨Z1217,Z2486,Z4046,Z1217⟩⟩,⟨⟨Z473,Z1606,Z2859,Z473⟩,⟨(R u71 Z739 71),Z2055,Z3247,(R u71 Z739 71)⟩,⟨Z997,Z2353,Z3943,Z997⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2626,Z4112,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u122 Z1334 122),(R Z2643 u113 113),Z4136⟩,⟨Z481,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),Z481⟩,⟨(R u71 Z748 71),(R Z2060 u103 103),(R (R Z3263 u123 123) u125 125),(R u71 Z748 71)⟩,⟨Z1011,Z2362,Z3955,Z1011⟩⟩,⟨⟨Z183,Z1423,(R u50 Z2663 50),Z4164⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R Z1759 u97 97) u114 114),(R u57 Z2921 57),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z796,(R (R (R Z2193 u11 11) u44 44) u171 171),Z3324,Z796⟩,⟨(R u86 Z1115 86),(R (R Z2404 u15 15) u39 39),Z3981,(R u86 Z1115 86)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u50 Z2754 50),(R u71 Z321 71)⟩,⟨Z593,Z1869,(R u60 (R u57 Z3003 57) 60),Z593⟩,⟨(R u50 Z879 50),Z2258,Z3665,(R u50 Z879 50)⟩,⟨(R u71 Z1175 71),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4027,(R u71 Z1175 71)⟩⟩,⟨⟨Z440,Z1586,Z2833,Z440⟩,⟨Z685,(R u101 Z1940 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z685⟩,⟨Z958,Z2332,(R u3 Z3915 3),Z958⟩,⟨(R u86 Z1223 86),(R u50 Z2554 50),Z4071,(R u86 Z1223 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1364 u11 11) u28 28) u155 155),(R u50 Z2648 50),Z4142⟩,⟨Z485,(R Z1654 u94 94),Z2887,Z485⟩,⟨Z770,Z2126,Z3298,Z770⟩,⟨Z1020,Z2368,Z3960,Z1020⟩⟩,⟨⟨Z187,Z1431,(R u60 Z2667 60),Z187⟩,⟨Z575,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z575⟩,⟨Z800,Z2214,Z3491,Z800⟩,⟨(R (R u86 Z1124 86) u94 94),Z2415,Z3990,(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨(R u71 Z362 71),Z1513,(R u50 Z2770 50),(R u71 Z362 71)⟩,⟨Z597,(R u101 Z1892 101),(R u57 Z3013 57),Z597⟩,⟨(R u86 Z895 86),Z2267,Z3746,(R u86 Z895 86)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),Z2465,Z4033,(R (R (R Z1205 u8 8) u22 22) u23 23)⟩⟩,⟨⟨Z459,(R u93 Z1591 93),Z2839,Z459⟩,⟨(R Z699 u94 94),(R (R Z2034 u8 8) u39 39),Z3225,(R Z699 u94 94)⟩,⟨(R Z968 u67 67),Z2342,(R u3 Z3929 3),(R Z968 u67 67)⟩,⟨Z1227,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4077,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1384,Z2654,Z4148⟩,⟨Z525,Z1712,Z2906,Z525⟩,⟨(R (R Z780 u8 8) u15 15),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3305,(R (R Z780 u8 8) u15 15)⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2372,Z3968,(R u93 (R u86 Z1051 86) 93)⟩⟩,⟨⟨(R u86 Z285 86),(R Z1442 u124 124),Z2692,(R u86 Z285 86)⟩,⟨Z579,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185),Z579⟩,⟨Z804,(R (R Z2220 u105 105) u123 123),Z3551,Z804⟩,⟨(R u71 Z1161 71),Z2427,Z3995,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1553,Z2793,(R u71 Z368 71)⟩,⟨(R u93 Z635 93),(R u37 Z1910 37),(R u57 Z3110 57),(R u93 Z635 93)⟩,⟨(R u86 Z907 86),(R u37 Z2278 37),Z3854,(R u86 Z907 86)⟩,⟨(R u86 Z1212 86),Z2483,Z4042,(R u86 Z1212 86)⟩⟩,⟨⟨Z469,Z1597,(R Z2853 u103 103),Z469⟩,⟨(R Z704 u94 94),Z2052,(R (R Z3234 u64 64) u191 191),(R Z704 u94 94)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z2348,Z3939,(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1288,(R (R Z2616 u19 19) u179 179),Z4107,Z1288⟩⟩⟩,⟨⟨⟨Z179,(R (R Z1391 u89 89) u123 123),(R u50 Z2659 50),Z4158⟩,⟨Z538,(R (R Z1734 u2 2) u33 33),Z2910,Z538⟩,⟨Z790,(R u122 Z2160 122),(R Z3312 u124 124),Z790⟩,⟨(R u93 (R u86 Z1058 86) 93),Z2376,Z3975,(R u93 (R u86 Z1058 86) 93)⟩⟩,⟨⟨(R u86 Z290 86),(R Z1446 u124 124),(R u101 Z2729 101),(R u86 Z290 86)⟩,⟨Z586,Z1865,(R (R u122 (R Z2998 u114 114) 122) u124 124),Z586⟩,⟨(R u65 Z843 65),Z2251,Z3613,(R u65 Z843 65)⟩,⟨(R u71 Z1169 71),Z2435,Z4019,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u93 Z1582 93),Z2806,(R u65 Z415 65)⟩,⟨Z664,(R u101 Z1934 101),Z3158,Z664⟩,⟨Z948,(R u101 Z2317 101),(R u3 Z3899 3),Z948⟩,⟨(R u86 Z1219 86),Z2487,Z4048,(R u86 Z1219 86)⟩⟩,⟨⟨Z477,Z1609,Z2862,Z477⟩,⟨(R u71 Z740 71),Z2056,(R (R Z3258 u123 123) u125 125),(R u71 Z740 71)⟩,⟨Z999,Z2356,Z3945,Z999⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2627,Z4113,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292494 ok2292494)
