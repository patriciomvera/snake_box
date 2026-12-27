import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2295017 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11543830572) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185285) (lf 119310502125705) (lf 140203907735727)) (node (node (lf 385041) (lf 2031796) (lf 385041) (lf 385041)) (lf 7449485359) (lf 6107619411) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 16644833376) (lf 118207768879251) (lf 118207768879251)) (lf 20938407960) (lf 53332555767837) (lf 3244301)) (node (lf 4228128799) (lf 140200686117039) (lf 13208364209916567371814) (lf 3391829))) (node (node (node (lf 4630814725) (lf 16912539772) (lf 4630814725) (lf 4630814725)) (lf 127005338427555) (lf 1925315) (lf 13577312604388730732592)) (node (node (lf 11879456909) (lf 109964048269376) (lf 11879456909) (lf 11879456909)) (lf 16040583343) (lf 12617996332616565440534) (lf 140754603065534)) (node (lf 2214797333) (lf 68723570860077) (lf 69825364451415) (lf 3440925)) (node (lf 14966841503) (lf 4362592305) (lf 62129454243913) (lf 3375457))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 15906480269) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 2031811) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 123709622509721) (lf 141304224555201)) (node (lf 972865490711117960) (lf 106115557073053) (lf 1585320401457348640) (lf 3277113)) (node (lf 88521357631641) (lf 581699) (lf 15906726059) (lf 3359083))) (node (node (node (lf 7379382255801213173892) (lf 16644407340) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59927477723173) (lf 62128917192721) (lf 17249018073)) (node (node (lf 99516071190661) (lf 2031823) (lf 99516071190661) (lf 99516071190661)) (lf 12148056213) (lf 9150562459341049888920) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 69823350956063) (lf 9445746397716005126304) (lf 3408201)) (node (lf 8265006124671624773776) (lf 1630279) (lf 132507057627309) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 8560262142083443769540) (lf 9372026984762365821102)) (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 1531274456545771588) (lf 2089087)) (node (node (lf 100615985488019) (lf 16644964464) (lf 100615985488019) (lf 100615985488019)) (lf 94905178115550791936065562) (lf 51132995575837) (lf 3260687)) (node (lf 4228112407) (lf 140200551866551) (lf 131407277777095) (lf 3539285))) (node (node (node (lf 13221568645) (lf 12080840728) (lf 13221568645) (lf 13221568645)) (lf 11879637157) (lf 6241787981) (lf 141303419363561)) (node (node (lf 14026940553) (lf 126456722931776) (lf 14026940553) (lf 14026940553)) (lf 62126769446957) (lf 122609976533143) (lf 141304359002361)) (node (lf 88520954929301) (lf 68723839311901) (lf 140202833862875) (lf 3522851)) (node (lf 35736342749209) (lf 4362477601) (lf 16175145191) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 117658213859356) (lf 13745036271621) (lf 13745036271621)) (lf 102816082665643) (lf 909391) (lf 811091)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 16174817457) (lf 136904298930389) (lf 141303419248833)) (node (lf 50031738724379) (lf 139100905971885) (lf 123710025212113) (lf 3277119)) (node (lf 123705863954585) (lf 1630403) (lf 8389501035) (lf 3375473))) (node (node (node (lf 24740957888517) (lf 12483723322) (lf 24740957888517) (lf 24740957888517)) (lf 103915728511147) (lf 123709085556881) (lf 8523849851)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (lf 4228309015) (lf 6241869851) (lf 3416479)) (node (lf 103914654638235) (lf 69823216705583) (lf 876643) (lf 3162443)) (node (lf 87650737709102135901454371) (lf 127008023060679) (lf 62129856929895) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (lf 10846928735012479320070) (lf 8560262142083443769480) (lf 62129856946225)) (node (node (lf 927837191354318982) (lf 138550679928886) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 1531274456545656852) (lf 1720444884831944766)) (node (node (lf 6715326495144419672198) (lf 17047683198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3326229)) (node (lf 10805829783) (lf 140200551833759) (lf 130857454854310) (lf 3473751))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (lf 11879620745) (lf 100344827939109294114897932) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 118761685827734) (lf 141304358969537)) (node (lf 119307817394327) (lf 106115557187741) (lf 140202699579551) (lf 3391789)) (node (lf 53328528777241) (lf 141300197744817) (lf 136905372803273) (lf 3457381))) (node (node (node (lf 9731907717) (lf 138548935098396) (lf 9731907717) (lf 9731907717)) (lf 129205167022243) (lf 1958095) (lf 2072825)) (node (node (lf 86321931657363) (lf 16644636744) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 136903762026649) (lf 9482770506746634698944)) (node (lf 102815008792731) (lf 9298023808193998979228) (lf 141302345490593) (lf 3506497)) (node (lf 123705863938201) (lf 5704851525) (lf 7584194637) (lf 3482023))) (node (node (node (lf 86321394720901) (lf 13423247432) (lf 86321394720901) (lf 86321394720901)) (lf 130304812884133) (lf 132505178546321) (lf 8523833451)) (node (node (lf 7822230220957885309060) (lf 138552693194836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465886920854) (lf 14967070875) (lf 3522821)) (node (lf 121506572181645) (lf 96114251522628260181950494) (lf 1603340847951921220) (lf 3293515)) (node (lf 1351717) (lf 1646665) (lf 69826572574767) (lf 3359103)))) (node (node (node (node (lf 2483101701) (lf 15436144742) (lf 2483101701) (lf 2483101701)) (lf 15503515811) (lf 1679555) (lf 13577312605488510992464)) (node (node (lf 5436088337) (lf 117660227125306) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 1540282755446358086) (lf 141304358887615)) (node (lf 1253401) (lf 35738222026797) (lf 69825498701915) (lf 3195163)) (node (lf 12819095707) (lf 9371806279240076607646) (lf 130857387475110) (lf 3244383))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 127555161342088) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 136903762043093) (lf 141304224751857)) (node (lf 720660063086346376) (lf 103916399599773) (lf 1843297) (lf 3309873)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 1117024664621465800) (lf 3408231))) (node (node (node (lf 13490004101) (lf 102266124582956) (lf 13490004101) (lf 13490004101)) (lf 1417261) (lf 62128917192781) (lf 2072757)) (node (node (lf 117108525670547) (lf 14362001487) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 136903761928345) (lf 3195139)) (node (lf 981871590655615122) (lf 35738356244511) (lf 123709622460577) (lf 3227975)) (node (lf 106113677861009) (lf 117111478853765) (lf 8389500973) (lf 3506547))) (node (node (node (lf 112711552868493) (lf 14362771542) (lf 112711552868493) (lf 112711552868493)) (lf 8707709974640019669132) (lf 8855446076609906966672) (lf 2072701)) (node (node (lf 47832447049751) (lf 16644751446) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 53332555816989) (lf 3227913)) (node (lf 8117414157133615939724) (lf 140200686117051) (lf 1603340847951675428) (lf 3244369)) (node (lf 11611185315) (lf 57729796874309) (lf 132507192090855) (lf 3473791))))) (node (node (node (node (node (lf 1106053) (lf 1474567) (lf 1106053) (lf 1106053)) (lf 12148056197) (lf 128107132035269) (lf 140203773485287)) (node (node (lf 9961593105864873607174) (lf 16912908412) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 5839151123) (lf 1711436585126035516)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 53332555702301) (lf 3162383)) (node (lf 6375612447) (lf 140200686117023) (lf 13208337187768711561254) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 17046683655) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298467) (lf 1925339) (lf 132507192107241)) (node (node (lf 14026940557) (lf 116561118134336) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 122610110881991) (lf 140754602934462)) (node (lf 1677893641) (lf 68723570860061) (lf 69825364418591) (lf 3522845)) (node (lf 1318945) (lf 4362592289) (lf 7584161865) (lf 3408225))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 663631) (lf 1007715)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 136903762043081) (lf 141303956250849)) (node (lf 1269787) (lf 139101174472877) (lf 1585320401457250336) (lf 3309881)) (node (lf 106113677910173) (lf 680003) (lf 16040943787) (lf 3457387))) (node (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (lf 90673421238059478307651620) (lf 101553310987325458780586000) (lf 16712016089)) (node (node (lf 117108257235077) (lf 16913129596) (lf 117108257235077) (lf 117108257235077)) (lf 103366241058964) (lf 9150593986187708924056) (lf 3293443)) (node (lf 85837127663780156267462668) (lf 34638576148527) (lf 9445746397715736690848) (lf 3424585)) (node (lf 1335331) (lf 56630687899719) (lf 1135039063399416012) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 12886007872) (lf 1204359) (lf 1204359)) (lf 30239724199971) (lf 7969930299079227113608) (lf 9372022478413690945710)) (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 1531274456545771540) (lf 69826438225983)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 105015911211163) (lf 68725718556701) (lf 3293455)) (node (lf 6375596055) (lf 140200551866543) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 11208532105) (lf 7315529805) (lf 141303419363537)) (node (node (lf 11879587985) (lf 131954281152576) (lf 11879587985) (lf 11879587985)) (lf 62125695672337) (lf 122060287959238) (lf 141304359002305)) (node (lf 84122774184073) (lf 68723570745373) (lf 140202833862871) (lf 3309861)) (node (lf 53330676293663) (lf 11806208975238779502624) (lf 136904835915977) (lf 3375461))) (node (node (node (lf 9739988966106397196292) (lf 126454307012636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102815948431523) (lf 1712335) (lf 811059)) (node (node (lf 46730922074117) (lf 117661166649416) (lf 46730922074117) (lf 46730922074117)) (lf 16174686353) (lf 123709622493337) (lf 9482770506747171700960)) (node (lf 10404368998033204142098) (lf 9298023808194401697948) (lf 123710025179345) (lf 3350935)) (node (lf 123708011454623) (lf 1613893) (lf 7315742765) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 12886376512) (lf 42334217805837) (lf 42334217805837)) (lf 130303739125925) (lf 132505178579089) (lf 8389615723)) (node (node (lf 7822122132367603810436) (lf 126458065109076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691307031) (lf 6107586587) (lf 3424517)) (node (lf 86322065875085) (lf 69823216705567) (lf 811043) (lf 3195211)) (node (lf 11208532131) (lf 7896134315035445444742) (lf 69826572574827) (lf 3473789)))) (node (node (node (node (lf 1597603) (lf 14362001415) (lf 1597603) (lf 1597603)) (lf 10847144907794593103878) (lf 8560262142083443753096) (lf 62129856913489)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 14564368533) (lf 1720444884026638398)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366643761306) (lf 9298154428528259072156) (lf 3277079)) (node (lf 12819112095) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (lf 96768164659336) (lf 14027432133) (lf 132507057660081)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 999917878962077846) (lf 141304358904033)) (node (lf 119307280507017) (lf 103916399665325) (lf 8265145767599913156766) (lf 3457325)) (node (lf 35736342732817) (lf 141300197744801) (lf 16712081641) (lf 3506533))) (node (node (node (lf 110510650499205) (lf 139648446742556) (lf 110510650499205) (lf 110510650499205)) (lf 1053937981860438178) (lf 1712209) (lf 2040021)) (node (node (lf 99516071190675) (lf 138551887888456) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 136904298930377) (lf 9482770504547611443392)) (node (lf 102814874558611) (lf 1564735) (lf 123709890961617) (lf 3522881)) (node (lf 106113677893777) (lf 5704884293) (lf 7584194605) (lf 3359091))) (node (node (node (lf 95117487743109) (lf 1474639) (lf 95117487743109) (lf 95117487743109)) (lf 6936768500368374268044) (lf 132506252353681) (lf 8523833435)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 12752183462) (lf 122060556427418) (lf 3547567)) (node (lf 121508719730837) (lf 106115691405495) (lf 1603340847951921188) (lf 3342667)) (node (lf 3020202019) (lf 44535120453701) (lf 69826438324327) (lf 3383707)))) (node (node (node (node (lf 2483134469) (lf 16107233392) (lf 2483134469) (lf 2483134469)) (lf 12282355879) (lf 1794253) (lf 13577312605488510992432)) (node (node (lf 5436219409) (lf 16644522042) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 1540282755446358038) (lf 141304358756543)) (node (lf 18143619768341) (lf 35738222026781) (lf 69825498701911) (lf 3244315)) (node (lf 14966579355) (lf 1581121) (lf 1908841) (lf 3277151))) (node (node (node (lf 319495) (lf 16644243480) (lf 319495) (lf 319495)) (lf 127555161325704) (lf 13758931085) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 119311441764505) (lf 141304224751809)) (node (lf 972865490711134356) (lf 106115557138605) (lf 53332690051153) (lf 3359031)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 7449960491) (lf 3424615))) (node (node (node (lf 10268844169) (lf 13087637548) (lf 10268844169) (lf 10268844169)) (lf 26941055131685) (lf 62128917192777) (lf 1745077)) (node (node (lf 86321931657349) (lf 14362992726) (lf 86321931657349) (lf 86321931657349)) (lf 103915996881045) (lf 9150593986187843240136) (lf 3227907)) (node (lf 981886983952629915) (lf 69823350956091) (lf 9445746397716005191888) (lf 3260743)) (node (lf 123705863905425) (lf 954875284611965122) (lf 7315497005) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 15033860192) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488437388) (lf 5839167571) (lf 1711436586065690716)) (node (node (lf 84022336846697872777953286) (lf 138552827412566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465886920854) (lf 68725718605909) (lf 3326217)) (node (lf 8117414157133615890572) (lf 106115691372719) (lf 1892455) (lf 3260753)) (node (lf 12148056227) (lf 12101532530700077023300) (lf 140203907735787) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 1474695) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 128107668906181) (lf 140203773452463)) (node (node (lf 1187975) (lf 17047126142) (lf 1187975) (lf 1187975)) (lf 4228243499) (lf 1744981) (lf 17249050861)) (node (node (lf 118208171548823) (lf 16644882534) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124558541550665770) (lf 68725987057693) (lf 3211535)) (node (lf 4228112411) (lf 105015911309487) (lf 13208364209916567142438) (lf 3473749))) (node (node (node (lf 10000343173) (lf 17046757502) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1053962173398220994) (lf 132507192107217)) (node (node (lf 10805715081) (lf 117660629778496) (lf 10805715081) (lf 10805715081)) (lf 35737416622125) (lf 122610110881943) (lf 1153061708313116862)) (node (lf 2214797321) (lf 35738221912093) (lf 105785658228184424664121374) (lf 3359011)) (node (lf 18144022470681) (lf 4362575921) (lf 136905372803303) (lf 3440993))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 647239) (lf 1007699)) (node (node (lf 46730922074131) (lf 17046683715) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833297) (lf 119311441666201) (lf 141303956250817)) (node (lf 32437673631771) (lf 139101174472861) (lf 1585320401323032608) (lf 3359035)) (node (lf 123705863954589) (lf 811075) (lf 1941613) (lf 3211631))) (node (node (node (lf 24740152582149) (lf 139649520484396) (lf 24740152582149) (lf 24740152582149)) (lf 90673421238059478307651596) (lf 101553901283135817486237712) (lf 141303956185305)) (node (node (lf 117110136316053) (lf 17047347326) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 6376104027) (lf 3326211)) (node (lf 85837127663781805736230924) (lf 34638576148511) (lf 9445746396616225063072) (lf 3457353)) (node (lf 2885984291) (lf 98530627489893313900199942) (lf 1135037413930401964) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 56628003266595) (lf 8560226109437932765320) (lf 1974385)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 1531270608053633044) (lf 1720444884832075870)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 104466222637226) (lf 123709890977949) (lf 3326223)) (node (lf 6375858207) (lf 140200551866527) (lf 131407143297191) (lf 3408215))) (node (node (node (lf 13221601413) (lf 102264782405656) (lf 13221601413) (lf 13221601413)) (lf 15637733541) (lf 6241755205) (lf 141303419363505)) (node (node (lf 14027071633) (lf 16644571200) (lf 14027071633) (lf 14027071633)) (lf 11215908654132681342992) (lf 999917878962077846) (lf 141304358969585)) (node (lf 119307280507029) (lf 106115557187765) (lf 123710025162911) (lf 3211559)) (node (lf 18143888220177) (lf 106115691421873) (lf 16712016103) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 131951865233436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129204227498147) (lf 1695943) (lf 679987)) (node (node (lf 46731190509573) (lf 126457259802696) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607889) (lf 136903762026697) (lf 9482770506747171700928)) (node (lf 10404369013426501148690) (lf 9298023808194401632412) (lf 141302345490641) (lf 3375425)) (node (lf 88521223381137) (lf 46734412161093) (lf 68726792478765) (lf 3441009))) (node (node (node (lf 9887797112474236461060) (lf 1474627) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304812884139) (lf 132506252353737) (lf 8389615707)) (node (node (lf 7822230220957885309074) (lf 131955623329876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11437260579116744491030) (lf 14967087323) (lf 3449251)) (node (lf 88521223348365) (lf 69823216672815) (lf 7181492323) (lf 3244363)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 69826572574823) (lf 3506557)))) (node (node (node (node (lf 873787397950718084) (lf 14362402902) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419427) (lf 12175328519692063703106) (lf 62129856716849)) (node (node (lf 5435957261) (lf 109963645616186) (lf 5435957261) (lf 5435957261)) (lf 16040468655) (lf 121510330671253) (lf 14093884496544365527102)) (node (lf 7896026205551489900678) (lf 104466155389082) (lf 1826911) (lf 3408153)) (node (lf 14966595743) (lf 9371810785588751483038) (lf 127558852591782) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 117657945423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127555161342116) (lf 15906513101) (lf 141303419117745)) (node (node (lf 1543675923) (lf 1695939) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 122060220711062) (lf 141304358904001)) (node (lf 88520954912905) (lf 103916399665309) (lf 9371954918371161129118) (lf 3522861)) (node (lf 53328528777233) (lf 869299194305052832) (lf 16175145161) (lf 3539301))) (node (node (node (lf 10268778629) (lf 12081004588) (lf 10268778629) (lf 10268778629)) (lf 1053944579064430763) (lf 53331750395977) (lf 2039989)) (node (node (lf 117108257235091) (lf 139651399532616) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 123709622395033) (lf 9482761497348356702400)) (node (lf 120409073901723) (lf 35738356244535) (lf 123709890896033) (lf 3547567)) (node (lf 123705863938193) (lf 5167947781) (lf 68727060930605) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 1695924) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486564) (lf 8855446076609906966728) (lf 8523833403)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 12752183446) (lf 1810525) (lf 3383707)) (node (lf 6936696433977169445004) (lf 106115691405487) (lf 1603338648525766692) (lf 3457357)) (node (lf 3020201989) (lf 57729796874311) (lf 69826438291503) (lf 3408255)))) (node (node (node (node (lf 2483200005) (lf 2031623) (lf 2483200005) (lf 2483200005)) (lf 15503581351) (lf 1925325) (lf 13577312605488510795824)) (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 1540278906820018198) (lf 140203773386943)) (node (lf 1677910037) (lf 68723839311931) (lf 53332690001951) (lf 3277083)) (node (lf 12819095703) (lf 4362592317) (lf 7584161895) (lf 3318163))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 1400875) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 16107724912) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 123709622509769) (lf 141304224686305)) (node (lf 972861642219094152) (lf 106115557138589) (lf 1585320401457348688) (lf 3408183)) (node (lf 53330676293657) (lf 1153027620096835744) (lf 109412288176133265261609002) (lf 3457383))) (node (node (node (lf 13490069641) (lf 116559775957036) (lf 13490069641) (lf 13490069641)) (lf 26941055131661) (lf 53331750363153) (lf 138555109834932)) (node (node (lf 99516339658901) (lf 15034081376) (lf 99516339658901) (lf 99516339658901)) (lf 12685058213) (lf 8265118743802991411352) (lf 3252619)) (node (lf 981886983952621714) (lf 69823350956087) (lf 8302034753247350751392) (lf 3342663)) (node (lf 123708011454617) (lf 918844288368394372) (lf 68726792233005) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 15436513382) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719403) (lf 6107603027) (lf 1711436586065690684)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 4362526745) (lf 53332555767885) (lf 3178765)) (node (lf 1302559) (lf 106115691372703) (lf 61029942616135) (lf 3342673)) (node (lf 99517413499043) (lf 12101532526851584983048) (lf 140203907735783) (lf 10201653272))))) (node (node (node (node (node (lf 1335429) (lf 12214919222) (lf 1335429) (lf 1335429)) (lf 810742502000967812) (lf 119311039013001) (lf 8855513644349823500462)) (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 51132995624981) (lf 1153060608667254972)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665754) (lf 68725718556749) (lf 3244303)) (node (lf 6375596059) (lf 105015911309471) (lf 13208364209366475784230) (lf 3490133))) (node (node (node (lf 11074084997) (lf 94568200896536) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 5436448837) (lf 132507192107185)) (node (node (lf 11879456905) (lf 123158187999296) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 119311441649815) (lf 140203706269886)) (node (lf 10330320810210796666888) (lf 68723839311917) (lf 105785658223678075989245982) (lf 3457315)) (node (lf 35736342749213) (lf 4362575905) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 778319) (lf 1007667)) (node (node (lf 46731190509587) (lf 17047249022) (lf 46731190509587) (lf 46731190509587)) (lf 12953460881) (lf 136903762043033) (lf 141303956119745)) (node (lf 32437539397651) (lf 103915996946589) (lf 123710025212121) (lf 3440955)) (node (lf 106113677910169) (lf 1614019) (lf 68727060930667) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 12215287862) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307602444) (lf 132506252353741) (lf 140754200363224)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (lf 4228309031) (lf 6241869907) (lf 3350935)) (node (lf 88521223397525) (lf 69823216705591) (lf 843875) (lf 3490121)) (node (lf 2886000675) (lf 98531217785703672605851654) (lf 1957999) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 1695879) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 8560262138234951729288) (lf 62129856946257)) (node (node (lf 1695903) (lf 16644489270) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 12544200348022960848916) (lf 1720444884832075838)) (node (node (lf 118209782210711) (lf 16913465468) (lf 118209782210711) (lf 118209782210711)) (lf 104466222637210) (lf 123709890863261) (lf 3277077)) (node (lf 10805829787) (lf 140200551833775) (lf 130857454854342) (lf 3424599))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (lf 11879637129) (lf 5167947789) (lf 141303419347177)) (node (node (lf 14027202705) (lf 138551351017536) (lf 14027202705) (lf 14027202705)) (lf 11216124826914795126800) (lf 122060287959190) (lf 141304358969569)) (node (lf 88520954929289) (lf 106115557187757) (lf 140202833862815) (lf 3227943)) (node (lf 35736342732825) (lf 141300197744829) (lf 15638257865) (lf 3424613))) (node (node (node (lf 84122371432581) (lf 16644276252) (lf 84122371432581) (lf 84122371432581)) (lf 102816082649251) (lf 1827023) (lf 1666398938913718322)) (node (node (lf 10182728842672787832836) (lf 131954818023496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8855301943827497320592) (lf 119311307448473) (lf 9482770506747171569856)) (node (lf 87421711769747) (lf 9298010295745849426076) (lf 123710025113761) (lf 3408193)) (node (lf 106113677893785) (lf 5167980613) (lf 8389533805) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 1597620) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915460010125) (lf 123709085524113) (lf 8389615675)) (node (node (lf 7822230220957683957892) (lf 16644735060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 14832853147) (lf 3514795)) (node (lf 103914386137229) (lf 69823216672799) (lf 6913024035) (lf 3260747)) (node (lf 93469629776035) (lf 8486466157489704943750) (lf 62129856897071) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 15033171975) (lf 1089541) (lf 1089541)) (lf 12282290339) (lf 1695949) (lf 62129722499121)) (node (node (lf 5435957257) (lf 116560715481146) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 1761367) (lf 141304358887647)) (node (lf 7896026205551422750854) (lf 1548349) (lf 53332690034775) (lf 3522841)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 127554490237064) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 1812111379) (lf 14228676692) (lf 1812111379) (lf 1812111379)) (lf 16174686383) (lf 123709622509781) (lf 141304358772929)) (node (lf 119307817394313) (lf 139100906021045) (lf 9371950412022486253726) (lf 3178801)) (node (lf 53330676293661) (lf 1153027620231151792) (lf 16712016073) (lf 3359079))) (node (node (node (lf 110511187370117) (lf 100067101294636) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064422562) (lf 62127843418185) (lf 2072789)) (node (node (lf 99516339626131) (lf 14228774996) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 136904298930329) (lf 3187075)) (node (lf 120409073868947) (lf 35738356244527) (lf 141302345474209) (lf 3211591)) (node (lf 123708011454621) (lf 5704818693) (lf 8389501005) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 14228553812) (lf 112710479126669) (lf 112710479126669)) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 8255266875)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 12282282134) (lf 53332555817045) (lf 3178761)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 1603340847549022244) (lf 3178833)) (node (lf 1315075282931302404) (lf 44535120453641) (lf 110620845065368920025317422) (lf 3441023)))) (node (node (node (node (lf 4630683653) (lf 2031751) (lf 4630683653) (lf 4630683653)) (lf 15503646887) (lf 1794243) (lf 13577312605488242360368)) (node (node (lf 10805715085) (lf 13087801408) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 1540282755446259734) (lf 140754603065566)) (node (lf 2214797335) (lf 33539064438813) (lf 69825498701855) (lf 3326235)) (node (lf 14966579351) (lf 35738356260897) (lf 7047274569) (lf 3342687))) (node (node (node (lf 1122439) (lf 12080873500) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 14832738445) (lf 9445818464106941382832)) (node (node (lf 84672462880915) (lf 2031683) (lf 84672462880915) (lf 84672462880915)) (lf 16174686381) (lf 136904298930391) (lf 141304224686273)) (node (lf 972865490711134344) (lf 139101174472885) (lf 12986944728738600452128) (lf 3227961)) (node (lf 53330676293649) (lf 565315) (lf 16040960235) (lf 3506535))) (node (node (node (lf 13490135177) (lf 117659287601196) (lf 13490135177) (lf 13490135177)) (lf 33538393350181) (lf 62127843385361) (lf 17249018089)) (node (node (lf 117108525703317) (lf 2031695) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 9150593986187843240088) (lf 3260675)) (node (lf 1286173) (lf 69823350956079) (lf 9445746397716005191840) (lf 3375433)) (node (lf 123708011454609) (lf 954875284410613892) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 918828892453707908) (lf 16107602032) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 5704933395) (lf 1711436586065559612)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 20938489910) (lf 68725987057749) (lf 3195149)) (node (lf 2214846487) (lf 140200686117047) (lf 13208364209916567371846) (lf 3375445)) (node (lf 12148121765) (lf 12101532530700077006856) (lf 132507192058031) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p2295017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b3e228844b0c7d2b362ec8682936f0cc418747878f0e26dc3414acb8cfe19142444ac988f61272563c2f304360244562c10305e92b0e10f82f89583087c17b4abf8b86094a55ec1f9049609ca55dc1f904322ae612581ee956f08742ff8590956b0b2c559c05d04712ac6240851709312abe3f4867a955b19a43484aab915a2aa632a886a954f087c2c8869905e52a9602f82388f031f9c1e5878109112a8e079849c8df31f6c37c47e589b216dc02f84128f1f17f42c746ed8a821bb43c746e98dd21f92550c0a5004a04d40304a9f92661f8a54ec6670ca21b4254dc5b30d72199a54cc66f152f141433f47738ee6105254ac47b14f92a4e32a8884952312bc20084b4951b2a3410d82f6951f086c1794a8d8122064c17a4a8b89fe11ec3378a8994fa284c33f4a87867a0b8a542c7b10ae52a0e23d83d1137712344dd8570950313642db8a7f80be103a53ec4ff091529ee2d884d30ccd29e61f4858e94ef1914245494387a2250a53ac68114e7284c2454a718f5e15c2537c67d14db25c43104a6b87c6160a39bc21712f50ace16082b301210ab61568737010529a63d8857094cf06c42a2463d8afe179c31e49c58cf61ec64e287b08e2f173c33e46f38de61c5a382c705010529961f18a638ace15fa530c46514bf020c3bb87df0e050a3e147825494bb087c1794a5b86a60bd252cc45b0a89295e08682f68edb1db420a4a5588f612224a1c5670ae11f4e2b3847b091a250c3bf87f30fa5294e08384b094a30f442d18578949f145429f4a4d87a2268a525c50114930f442484a4786a60bca522c0f305e9290e08382f4825f04bc119476f842e0bca370c4150dc21dba520c29703da095a4aac1c912a928fe08382f693d719bc1b389eb0cf928f604482c107320eea3c5c7f30f1528ee1b9830e8e93076416383ba86e3020c1b887090f8e1d2251cc195146f02ac0484a358bf2163a519c103012125664ac874494631cec3f14a2f856e0242516c21f0b2128ae2da864085730b3415c80908ed311c404846d78dae1da420a4a298bda146c3494a2788c21882512c3ef0b5e0faa511c30f09e21a9a510c6690cf9287e0cd84f10a69287623d849a943719d41824a19853e0a5411c4a178cde0d5450ac67f127a0eaa509c7e90f071f743c14a11857627e2500ca01012205441c3830e940309245004a0f853a08e2506c47d09f6123a505c3e9096928260a980be940f1dac20a4a0585a20d541834a0386660c3a500c385061927fe1c5838d012127f629586a293f707e40f749f983f208ca37ac6f50e8a0c1a1bbc37506ed27de28d869093b7063c18783130326276a4fac659121d27ce1c482f493e30e1404849ef84360e1417849ed8b6e27724f5c69113d31fc43f149e787020e0c04849e5847207ac11d498389fe15123dbc9830f6d278e1b982f493c3092c13a49df856e08e24eec4d90ccd276e14c809093b307fc4ebc2bf047527561c882f493a7087c11b475b8f8e1d6a4e8c3e90961273e33485d90cf9273649a858293970d4c18a49c98cde19fa4e3c6450cfd1cce13387330cf927163e887ea93870aec0ff823a9383085c17b49bf802a26f61e383c9081d0dde1bb809093771ec43e887849367086c4d949b9842e0bc24dbc7a90fd926d61498193012126ce1bd82f093630ad410d8238935f112c22684108e471bcc39147338fd61f4439949ad856a02424d5c7cb0f5b1f9c3d649a9847608e40f58206934f0de418749a586560c7c44e46e98dd21e8c2a244338822103c21983de8ddb1bb43d249a388f612324d0c3290d05267e2858680933b0fa42ca47198fc21c62398c7e70e6125ce4b9878093370aec0ff82329333133c06a813c916f22dc00a499788da104248ec4d9099e23ba449c8b3101a24723d7c7dd0f5d202644988090029265637687830921264e435888313231aec440498f91d223cc35788ee931b136426288f893170b2431f49898d1a261e3f887a0930b066c0ac49838fe61f224c0c083082a1c144bfc7e10ed525f60cf86a292f70bcc17b819d022525e63a887a78f521e9a4bbc54112eb1f944b9c7e70f4525c649d87ca92df1fc43e447bb8fba1eea4b6c0ff05e925ae28081b70a811fc63f987f092d31eec3ee87f692cf065c05e811092cb14543464963843e16524b0c49b12bf1fdc4aec7dd0f1d256e327867f0fa625663f987e292af142c33f495583b60242493c37f124d254e3e9864e92a311ec285848a929f0b240e383ba8def020c02687030fbe1bda4a6c5670b011c3603a827a8dcf020c373870c929714142a0494983da089a4a3c1cb03be0242493c3830592024402d8926928b0b2c02d8238928711ec3274941898e232a377c6ef0f0d24fe32a8870927b1d3c49dc7e70fc924e62398560926f160449ac7ab12671fcc3db473b8fe61cea498c16502c201a40a38145125f000404186d90fc21c1236ec0010db71b7436d492d8fa21ec23a9c6f30ea524ae3f387809253000420a86db0fb61db2493c239047607ac11349258cde19f2491c473059618fa372c0010dce1b92490c083055e1cde38187df0e6d07160ea81c50121247e30086a0923b07ec1018014923716a410f8238912f195443f4895912a225c1e884888843108400a491981ea1272107c20f0bde160248bc4590a06151227cc4f90a2e150248ac2fd1051) (q (ReplayFast.packedGroup 6 0x110c223853c96db0f0c1df848896d717a42bf4b698f1612725b3c70d15b92d8616b8b6096cb0dfc1794b6386fe0bd25b0c2d90db90a2e30d86210516297c2314b5f8a2a1a421b7c51510f6219c2958b2d10f10db61b7836d0e0906d60da85448faf035c07387d689ef13dc2a04b5d8886112430f44298852109c24847e18ee61b9416b87e0885b122c216848c96b70f0c1df848c96b311f4272848a8307146c43c41818302060c3484b578892111c3464b478cea147c5a34b558cea0da42f8868e96a705942488063079600d25a8c7270fed2d3e10282e2969b0d6c4a44b4b8bda1a325a4c47d09ee122a5a3c36b0d2125be4b7861a968b129c17b4a25944a12c25a1c3e10bce163a5a0c35f06c21baa36bc4650dae1dda59fc6e50ef92cf63d68760967719d41ad89f690df21d44374b398b7e181a59bc2f305ee0674598c0b9022528f64958490935726ac30d4a25821e14d42554a17819214042454a078cea27da4a4c675118124be2c78595053e1822493c68d12be1262463c3d10ae9230e22e8455116523062f6868e917b1bac3ac83e691771d8c3e648b98ace160a45bc7630fed22d62d585909043002441048b38a32147c4c04707848215bc383489f897e2cc2444c47f091521be009801100121f1a42dc0e701ae1f52421c459130120be3f8868e904b14543514821802600443ea481b847e24ba40cc651102b195444148118a0a06dc0b0480f832e02f408b480d867201d4139480b88e61acc2b2480788e61acc320480186721c323cfc6e70f3d1ffe15e82b116111ff615d83b4817702ec18747f387120c523efc7df061d1f9e2b489528fc315ac4a947df82ae107a047c381124d022e045808e802b206c00a47d990421f623ebc7fd0fad1f5640f87d48fa3201c3e847cf90161f3a3e3c8050f8d1f7640888b68f8720543e147c190321f023dec7ff0f791ea641287a88f3b20043ce4795901a1e523edc44d14490f2602283c88e97010c4a443ef889a0fba1f5c44d07d50fb622683ec884b203c3a543e7888a0f9a1f2c44507c90f9e1e083e687cb0f041f2401380261092004c009084900460088424802b22f400a47d9918600523ebc82f00291f5646080148fa3222400a47cf913e00523e3c86f00291f0e45c80148f8322ec00a47bd908600523d4c8c700291e7642d80148f2b22cc00a474b916a005220fc41f00290f261e480148833106400a43c7878e005238fc74b0e3d1c463a587108df71d2c37d44158f3a1052041c79d010500063ce80008dbf1f1c36f477b8f8e1dea39fc7db0e7d1cbe3ed872e8eb31f6c3ac47938fc2281a36cc7e10db11bfe3f086fe8de31f7c37847558fbe1e520f4c75503d1008e3aa80228e6b1d5439a47278fba1c9a371c7dd0dc51d8e3ee87628e4b1f9c39247758f521e4a3b3c7a90ecd1c2e3e8870a88631f4421847038fa21c0a3b8c7d10f9d1d963e887bc8e531f443b245bd8fe616f2383c7f30e0d193e3ec864e8e4f1f5c32747258faa193a2dec7c10b791c2e3e185bc88631dd421844158ee210520f4c72903d11c1e39281e88e071c9c0f440838e16020a378c70301051bae383808280471bc401146e38dd6008a000c6e300011b7e36f800092630c7c49849db863a285a4dec2c114791dae224876a811f023c4ed4433937a10ca37bc0370ded2bd60e08af4936f0dcc4db4ab58b6a2ad2512c3c91449084601d821081f700e407d42138076084a232c44308c917de22485f68a4f111c2934525888e1492026c0370099012e01b804a87cf00f41f343e5807a0f92231c44308c52ade2d48ab6966b0e243534a7b8d8629ea51cc44f1471018601f806088ef112c23b4479889611e223ac44b08e9044e0208112822f010408b41118082044208ac0410229252614b89488c0f114430342278086089a29ac44f0a690f6e1e383da87bb0f1c1ee460988a2182229bc44f0a6d14ce227853287df0f241f743eb87920faa305c4510c150fb61e483ec957f0a6c55f4aa1807e2a8250fc44f143d259e020896696670dfc35a83ba929b17b44a64b318d6e2cbe295855e965b11ec07a849a94ff0fa453f47098e12020a4bfc41512fe1e5a36cc6d900012cae02882328e8b1fcc3a249b5815626d2594c7e90d012c9e08682f4964b054c18749538fe6254a591c24906192c86125830c963f0f2c2444b1d849a07ba38dc2bd01211b6e0a580010db61c6a3b5c4150bee1dac3f087c49637015409f4b1980b62b440a0843f005601fa58bc51509552c5608782f496270bcc10d8946962314ac3534b0f88f62c36539867e9617041c2564b0981222c1e020804305e1280619c8a00960b016c09c4b0382b20c3a291c5230a4226021f9c53d07e61262580c089010e0e6257fc6690cfd12ce1f484b28e131f1c3844afd8a362ab257dc07502e928f604381df147a0cbc1de43df878e0f7a56bcad707be104a2d3c5a70bfa18fa289c15f0a252be602e80b095ef0fa42554af581a203f409d4af38c8a19ea578c101095d2bbe23d848a95db1144226859695b70f8456d4aeb80ba2b741794ae9805e03ba573c5e70d1d2b960ce809095c703cc24d49658bce2592570c0c115bf017c0a04add86fa0dec0484adb8796102256cc52b09552b5e1e383c908112b5616389ac87230e3c1c8809095a7041c09f4ad180b602c2562c3911589) (ReplayFast.packedGroup 6 0x219a642c6530caa21da641c5b71903017c11d4c7f87860efc2474c7d8b6e31ee02e823a98f3210c30a85bc91370cdc19f889b06b622b263bc19702252bb629486a2925f088c17b458b8b160fb2417c6690bda28845d787e3074220ba2a6c4ff0cfd00a601483de80a70fa44e88a7909561654497804108a20a7c296854d083a0244208840900a60f7a574c46f082510062d6821f15da194c32a89630b220bdc1798045054206740488b8f080203fc083805b07d608e426c89b515d205025c7c235014e08da200c5ad043e19544b182f30b220a84576804505ee067404884010cce2a9c3298651171e30541b98c77057a2aec11a8239004e01741e4810d07d531de1a88c770c121b0c55a883f10f6221442a8877105221c444185d907a203243348b9298ef108c2e18313017a0562200c04505ee129c200897b046e08e4002800f057a081a5c7c303043e0bcc2d6859105422bb44b1804505ee067404886550ca630041cd86c70d8a0ec411c805d107e21ec43b8993105221c45c7887e98eb19a4639c50512ed2a5e3348a96880310041f54b8992e614f22f5c6690b9e168c4b785eb0be219f45fe87e308ae117c3f885230d21249e1f1851b1712190c3248926946f063c51b45978b5e0fa42cb4c718c8a2d7c2794c6f85320a740f74c6d863e0c1a635ca770cf531a635a837f076d319e2468c658c9215c2631c2090465318607f82f696f315a45bc4c5f858e0ad456e809105f3040c17c4c5d81fe2662542ca85139d316e081813e98b317f42c84c578282064409e427f850209fc2c04c55843e28fa629c5a90f1d314660a889a84af09ec13985df04ad1da60e98768989f0b2411a4769838602422d3c5a718961da2626c52b0d661a7a625c5fd0d3e06843504c4988a618fa623c5b50c7d311602e840c988724ec49584890c8a1a02374c6e90d0531061518238987f082411b479b8cd6173433e46e18dc21e6c2934a39858e0ad435889e7077228e43514c3d8b3a30a261dc02700c130e62e78a20986f1ec451049c7927624ac27f89c714f930d6363866698670e044a34c31837a30be27f8540930f1a444c3854092df25bc34749ab8b9e26aa616c0c501961b6245dc8bb07fd30ae06186dc985323042f6896e967b15c459e83fa984f16cc3628666984b1ee4611c92b091130860d084ae983f0d4c0d183b492d317b44b44c1d8a3a145c4c04c1b8eca1e1260cc933175714545d54c178a0a29b260ac65510d129b65368682982716b44b14c118d46129417a4c0f815a102a606c5b30ccd302e2f885eb13012a2623d84ff15113026334897792ee19fa603c025005e08da602c029006608da601c1b11295300634c8bff85420e525c8cb9107fd2e2e2e783d10b462e4c0918b8a97fb173c2d18a6e97f7173c22d894313061e9c3d94bf9927628824b4c8c112d216125fbc7a707e612224bac67b12ea14f2531c59d0bda298a4a6c59d12992fd62d683ec94cb17b45324bf38f621a0a5f8c40b17df0f2c2b84bed8caa2efa5f5c4ff0d052fa615f8be90c7609d410d821f0b86182a5f4c2bf04692f9e2fe859897cb2f1c24f4be3896212ac0cf80b902212f8621b83de8ce3185442186710d1d258617982f706a603cc4b0869297bf0fbc26183ec97bb050405c81168a87116c2a1497392e61222339c6710ce52f6e23d849897b30fec2bf89330ebd19ce33989808d1b19cc346484388c2210a5ebc0af04752f5632485768c6f190431b82950c152f4e28a869e97a3174c30d4b898afe1efc3dd87750fee1264078c645174d03b6076800501e126b65e78b8915ba070c4d683b6979f074c5e6c2c707792f2e23d848b09322f26495878c912b11ec2428894978f1dd43df46a98d521a825e2c20303f620225e1c20308412eae5d5869e97831c9c3f44bbf863a21a25dec1a3028129ce064850b14e62e0a49ec2a90baa0eac49e867c97770a7414f86a0977311ec23f85830db21d5c1f24bb7852e07b41294a2f859628ba589cb1307752b6625f8ad8976b0f442b383e31506268c3bf878512661ca42bf860f07f526ae4d58570948f08245234bb38a2a158a5d8c191022128ce2368412844b2b7417982f5044a28ca240c481090624a2128c25103dd2ebe5108bad92e2186a5d5c5e70afd2ea649687eb0cf92e9e28d868c974b19f44b8861896871e2c3f8849916861a321e6c49116920f344c04ba38192142c3e28b8297430b443c5847b165a2bbc28b895309120314065856907a61f825cfc2c306760ef25cec5710c9212225cdc6c308da134c2b24b9988fa13ec386867e965f1abc25f8b2e9313262429e4b9789fe19ec3f187e90fda1e2c3c187a7023622125cac83f068221525c9c4ff0f8a19ea5c8c7290f092e3e5c18975171906ee23081bb130506960a281a502c12e3622d81b1130528961f4858f0b2a289414f84230c11046e27f847b0a3629f424d811b0a812e2e27f845b0cf60ffc3b187e897132b741dc4b8790e216ac43e4b858f061ebc2bc857103e2192417180c109190d961b283630dd5265649d867e8f8b26543f4470d8fd21e0c244418b85821c320bfc17f031615022fbc7c50bed2e0e337832312ad2e06140876a96ff15a42b84b7d8c92160a5bdc5fb0d3d2de63b6856b0db92d9e5b383b496ef0c744354b7586ce1a3a5b9c71902952dc623e848896df))) (q (ReplayFast.packedGroup 6 0x2baa580c327139d2bae27f8aea805319540144aeb8a821e843d1878b1256287408e8aee95cf10344b0c43907bd18462f38592882f23c435c88ec822711ec28d8a250bda08244b04029882e044c228861100512a7e2e78c37194126de19887690769235e32985b70a9a235c4db88ea944b17b422580f10f7603cc3fb82f506a628a24dbc21f12eb2bac11c49158bda07c417982f5041207ac48a87d90402218c22585d30f721eb464d491581e6043405e88fb0a3611ec50e878d12ba24ac3fb8a17174e214433a89b7182922be45786c50d76242a457c8ab0d7222ba472c6c30d8e22aa46ecbc914391d6e45286c511ed184632981f1054616dc436880310e621dc308887f14f61ae435686c510f6220c442886b09fe19a41d083a507522a7c33f897710f21f8c3f487ed0a2a146428f84c30fe21ebc3d385450956114c04d83e9160221f2308c8190ca621dc0f885b70c22221435786b110f621ac27f83a50b9e1a0c3f487af19422a9c43e46118b6e19a430883a1074a173c51087e30fe2230443e821f15ce1642308c6690d12194c43b860d05ca16dc1f8886b05fe1b1c3a0887b0eb613fc308887907ca130c2e78a250cf621f43f1893314c5105e089845100520a8c2db8655122a325435886c50d8e21fc44284170066016411c82091326237443c84c313a20fa420748dd8cd2125c3298c9c882f19540898c950d622214362887f0d8e21ec48a8993082e1334261887712ea21e220bc65502263254362887f0d8e21ec358802903e216dc329887709fe2214334861110f2173c33d87e90f5e328443e83e90b2a08ac21944078b6e103c204805d082d060e14c8252822716dc151854d08a2199c26684d3098620640c1811311ba305465388e5179e195415183b70a9a21d443c887b13ce101c43b84ff110a184443f48e582be0cf443c887b10ee0c5c33784ff10ce21b44018873172a176434087e30fd21e0c5d048dd994e0cc446e8bcf076e235c1bb48dd86622f3c1db835306f20ddc47288db153e23722a6c03f008608e2089c8190b6e199c26184d3099a114401482a30caa153460a811310f22aac1d0887710f62a7c442838905ea1a8c079851518622cb63d0878b143915362db8667099a195440c84c309a61144151866f0a9a0e841d283a910ea21e4402887710f611ec54f84ff110a19fc4bb87e90fda14543c187a70d4612242a283910796114c02e8239081a2b8e10f8bde8a9b20642db86670caa060c26184d308a20a8c642866f02be201443c887510f621ac65289ad172a17645cb4183903216dc33384d308a22cb432a887b0caa199c2618183190a11ec43c418383063212089c65506e60bcc17a83bb076e07ac0c88113065e001410341838caa20fc32a82a3142e1dfc3c1878b0fd21e940c18cad0a9a19bc60a8879110a2b8c1c4886b0d4632be28a8c30995b0c5c194832310d630541b983b68307060c6014b2d965a32ae32a8866965b16dc33384c309a6133422882a3194e195443b887910f620fc23d80f5019206c450b877f0f121cec3c586f3165a049c28a851b008e221411c82090d460d4c1bc82ed05a23052654c47b0192142c2ec832b14e9329e32a8c94994b0dfc17983bb04361da2651c381123d2b8e1bf86a305ea14545714ca18b9e326a64fc36d0e0a147c3484c9b8ace16742b94b018ace1a3c2f382810be618ec4c085c5084e15da203c3b7077a2c040c98091053a0a8411c84070c7d324e11c89e5044d1846334851b0c2125d6334851b09fe18466498ba70c2a18444ba4c938fea1fec49d87a70cf6185c29e46618b9e19a464d40298052114632a8828805316dc151823b00b208d40218c7d08a2194432a80290cce134c26184070cc2220c43f8c8510ea21e443d86410c7e171414f8c91110a19a45cb46619926325410f8c8f10fd00a632a865300b2010c2db8661193e00a440c8c95042e086c3e3809102120bd40d08199070e2a4405f8c1510f203045bb866f0caa225c6428a7b151221ea64fc6c510fd321e45386c511fd2a7e334851b09fe27dc4c387f5024224ac577498991461b1447644518b6e0a8c11d823518fa11444c4881900b2010c32a8c9510ea085c10d821f01221f1c6438387182a2ddc435887d0b9e1674417498988a2206432a86890ca616dc33489890cce134c2618c9c93131b1c2db82a3047608d463e8a9f1311327643b887b10f2173c5cb4a9f841208644e8c6690ca621dc43d887d09fe17b42e7844b153e19ea4c4c0590f8e19a436386890ca6326443a887710f613fc4e888790a362e5c30886171311274633482090986274410e85cf10fa326e644867a93a3010c11380910216274264cc043043621d45ddcadd177511462db82a30476016411a8c7d08a22a4c2db82a30476016411a8c7d0d6219546494c97868e0b8a649c875192a086c0218c930121325648a886a9927085c64989d502121f3a649c043122a085c10d83910f8e2eee643809088a3010c32a88851776113c0488c911556245410b89d502121f1a227c451089e1a7a648c09113ce0eec0ca86a2991f190431f829f191b16fc3054c8b8a0a06c44bb4c898bda1f8c499844a81e3146c2f6844b0f7e1eec3ba87f701e2126a226c2d106ce0bb2225c5670b3a160220bcc350d8a11e2014c417089611340148408990f042417a4915922a) (q (ReplayFast.packedGroup 6 0xfac251869e91b70cc460a48d78b6628e46348ca3077a324405680a50c7e08e44f285fd044d150e51c83b718660ef21d4c45b0f661ebc3d387cd0c4218641d485e717a6150a421c4ff17e6250a203c655080d1ba628281b70dd11ede22d87b6880f101c4144825925624ec56547b789fe29b434183a90fda1e9c4c1465f8cde07c417f44078cbe101a3c0c86b107e0ca4276476d8016000c00687c68e7f010402182f68b8f116c27644078caa101a276c1b10a0a1ba223cccbb0fe5109610d838f05e5101e35786ad0d6200a464a887b0ca62064553887710fa21c443f859d17f606f443543b38c8619142c18bc709390bfe2e78ba91941091e11a80270471083615e805101db080411d408596fa1272014c651010a194c07684510caa00a42db880510ea220c4428877048e21ec27f820d0d5a32b4333886b098606f443c84250765091e26986af0ccd083632a887f010a194c43b80ed110a21d44028451005216dc27f820d10f2130c33386b10b9e2a9c435887d037a159c2ce8425162a0bcc17a82090436024402e82470cf625c43f685e70f4e32bc35342478c8a091c25586a707c2179c2c387b70c35091e27f8515095230c420787810f45083632a887f08a20214329887709fe03b44428873100621b40148497080e21ac0de8425041a11e417f824688f3173c33d42478cde1a9c23c8c14841b00a432a808509fe11440de842508f60fc43f187ef0fd21fb43c589330ea61e0c3d38a7d186206ec4c1811d018a032c28a851d0a2e1164123866b15921a9c3c9876d1086179c3ab86dd07ce08342254247810a145422881bd092e195401486a70bce091c23cc2f305ea087c10d8cbb0c0e170c18a42478a3a30545df83ab06ae307437585c70dba15ac12385bc884b0d4c1c48c15177e19bc50a44078d620dfc1d9c6a305ff145408f408581da114432a85b7192a21d44428baf0d62194c328866710ee130c43c83b3010a01741638cad047221fc104888310ce0bfc27f85cf01ea1454351835306f23054168866f05da28c433d43b388a2195407688850b6e325432988770d62199c26188790ca22ebc43a880505fe279c41242ff823e220a076c0ed0cd22062076c4510caa25ec07683b310f10b9e329887681db03b432a8867192a25ec29c80290b6e130c329866710ee206436284ff10fe173c33d87e30fe2259443e89d105ce30f2076c97b0a721a242288655005216dc3298cbf01da21d443b82ff100a101c43c84c3153a28bc58a810f1841101e228897b0caa0ece329849719390bfe2db854d10ea194c29c868905fe305440c8679186e1b4443c84c30766016411d82390066086c209847101220e1c58a43b38a9a21d41d9810d021e1f1c4f2821700ba27c417943b393de12bc17a8387012214d402e847108362b5a17fc81909fe2ddc33f87ef0ea621ac1ad81bd075503b665f897b08a2195401485b70ca21b1448a88d705fe153423c8cc1186e1cfc20381f90766086c07643b392ea0bdc46d810d084903b60fc86c50ca614e434485b7045629ec26189af137e04345dd82f5095e021c1d983af143e14d405f84ed01da01d40bc44078b6e153411a8c7d042e32643e183c908320f1c203473f8ca21b1423c873e880f130c203473f8b6e21d44ba8217040e1f1c63e8c9888f316dc02c823b047207c4100821f110613fc39f867f0fd21ebc43f8ca110f90bfe362865107360aec16382b5076211e417f88e391061cfe190885488f30ad416385b70ca214e44418c3705e60bd40218217045e11e408688db177511e61e48419078e11e420642ff8ca6000c17f88e301222c54179821f15d10bfe43f84ff0cfe1fb43d38b6f0fc61fc417281bb168e2d5440182ff0e7e1baa46bc6510ca60e6c4c488f1144a0ec465b88d6944b194432988f105e6087c61a4915982a0dcc1798cbf0d8a16dc328839b0ca625ec2288655005228942618b151916245447888d7196e2622645c21b058e08bc4d78b08922b245465c837305e6087c43e491586e60bcc10d821f00861944471890b120e024448a82c718f928961b982f3043e082465f86c50ca2194c4bd84510caa32f418b833119162894661cc3710f1322e47888e7108e146c6454cbd86e632f417a4cc18ca2220a65fc65312f6114432a85b70cce130c64e4cbd947632ee05e8c76993b206443c8c3710ed2ba657488f111da30d665b88ea95d329ec48588fb0226241a53dc5390d12327443f4a25921623ec512890692eb15344ba497b975e194c34486550b6e32ec43d8a7b09a630d4333887510fa014c10f8c131802164417982f7008a0e14304819d12f61074048800507be01745744c01843e164417982f7033a30025d7c6550b6e21ec5d78c9499771954014887b14f6206465cc87f196f17b42e7859d187a186c1a987c905e624cc104844a92e3173c27f861b12e219ea4b2c3e914f225942554cb58ace24cc33489810dd617242f985bd0e5e161c0f3821099670d7c2fa868e92fb0b2c517839112f932c61c8809112fb25f417a4cad8b6e1ab433384c30ca6328c1648c910b4e01742388c7d07de1034320803312c130f633485cf18792d462ce8b50986f146c08f4baf89a630d25a8c5cf175d1e1e064850b0f0e122a575c0c90a162c3246ec2d116a1047e23d8aeb0242047c46e8a7c97430e8c4bb4b97837a) (ReplayFast.packedGroup 6 0x179c516844908a219a432980a3005217e42fa85f30d221b0c35c865510da200c46181248c4b19a4347460b821a12d22fcc65510f9154e2cf8567118d117622e81bf0a8913b62cf856714d51296175858281470dbc65380a30b66199c01486550ca609ac43a876d145e12942648209105221f443c887110ee04761e8859f0ace0f8c08e858289930bdc0ce82f2823b1ee43df892b0eea268c08e8ac8894b0fb4517810f162a128e0d084b484d7304c10f804504d5028e2d9866706de00a42a680a30caa3254609821f04d72d141f540a38b660444014826b08a6028a135c641094618fa051c5b30cce028c25f84c90052195413585e70c72171443c887110fa21dc1bdc3d107c6167c2b38b3c84d721e4438887d10ee0f441f1859f0ace2f62051c5b3005219543298651014619042298829024b220c438887b10fa21dc1e884ff0b3e04942a287a30f4a24ac3b18a4902460ffa092c3d1024a048427640a3805216cc333811106f6194c26e86510caa15341f6836f0b8a128c31f840708a610d423b8089010e02a4051823b04d6083401785e50846144425283170a872214441887110f621f443b866907a213fc2cf897a894b05ec41488830f0221ea135c9e5047208ec4d4827104d6129417a84f3821a1f1a252c39505de0c4c50f84b486f70dec31c863f086a11dc04484a486f7128c32084f301120a7c1bd44f38c16107423b84a58152324a251c5bf0c4a182c647808906f7286461d823486df16cc36286670592153408880290ca619541b7837b097e11444428877103221ec33484ff10e2219c1e884a3062e19fc41287e90f461fd43c18a49024203242a2883f08a60cc431f8c150bce2dd2251c871159e0ef41db840706a60a842f387690d1e20fc3fa80c908d724ac52544078c7218fc21a80ad08ed0dee014811106de195432886530b660b242a686c5159e199c26e83eb06f6163c55b85f9128e0eec203809106ee06840cc8c1508d6119c2a984f310dd11ae36283bd0caa194432085610b8a13d421e85e504b220a418b86550ca6221443b88790cea11ec40c8a7501922e52203c087137a11cc32085e5083610f429b856086f70b241bd82350472009c0308089124611cc30585bf0c810dee1648c8f0ab211cc1dd829d044e001c03089e486df16cc164854d0d8a2b3c333836f097e2c4c1f58add18260dec2398c8f05ed0dbe32985b3059215343628acf0cce13741b78407094e0dec0878c1307760bcc647821b015a02421bdc2c90a9a2b3c1bd8add05de08e42ca80a90c82323431f440785ee2b8c25a436f8ca216cc164854d0d8a2b3c33384a5094626cc17a82f718260df456e8c8f0a6a02a423580ad084608ec1de860b0c7209c42f2411190320dbc44b8407022200a42d986550cce21d464a88710eda194c48a8425196225f443b887d07a2167c2b385430b8a18e432085e7015208ec11c81f1041224dc2ba4543880e1954014876d0b66199c48a887d0ace21c42cf865310ee0f442a1887b09fe15c43d987af0dde1fa457984888223150c20380290caa25c42d982c91946199c2a68653089e324448a84dd11ae0fb44ba86410c7e04441bf8c10822304441138235047209c401382068223021c00789e50222029425a869d077525d616480a9015a08e44f28b33044d25c632a836f10fd236e1e8897a8a87195446d836f08a2101c43f86790b660b2465186670a9a194c2278947192212fc2a183bb124611cc403887710f20c5c1bc869d0bf615842e2847b182a13d421e866f14ea17940648341107d236e1b784070052195443a8c9510e21db443f85b30cce194c48a84bf084a25f443b887d10f232c4403859f0ace0f8c49185c50bce250c49a857e913f0e2435047b7893a193e3ba864e8c9711ec28580c914e913b65c88a4887531dd43d9436f9032195401488710caa194c43b8407089e195422883d1100a0dbc1d48a39076e0ef41c083790ed230545d1883e87530dbc32a880507a211442d185cf080e00a464a886b09da20fc1d48b8b10f6192c25f8ad917ea199a325c655100a168c43c83eb08f6304c43e8943176a0f8c3d5811d16d10ea62d185cf0caa190c3378571182a0ea41c4830f164a21ec4fe8c7705e913b6194864a86df0f4422885a30b9e19542038029062e0dbc64a84ed107e192e28587870c8a25ea276c655062e0dbc43585cf0b461edc43d8425100a0f4422781c509da25ec33e84f50fd22cbc3d783eb1286304c43e44ed8caa0c5c1b7886b0b9e168c3db887b100a113c21281c507a2190c322866d0cde15c460a87b307120ce437789fd10aa1224246887907d613d428389ae86df0c5c2e7865506de116c5c584ed0cde236c41f436f8b9e0f444b883170caa20142d1887b12ea20fc0eb8331182a19bc4bd84f50a0e13ec44f887907d626bc4d18bb515061dfc43e864b0e761e2c2d68c130b2a219c1b7820901ea0bb41a986a2935f195443d8873100621b41e885a30246031406589af0f561ecc3c5876707fe0ff422983e30ac221f4609836e935f0f442d18a5116fe07cc494497b8d021fa43c187af173925d61e8897104b20c5c32a865102be0324285834f188612441bc878d0f0a1a8c496836f1286100443e4971862e195442a8b95065e03242858c15092219bc3c18b288b13199c02283ed0b121a7a48ac78f0bfa)))) (q (q (ReplayFast.packedGroup 6 0x1dd450e88f11602217262fcbe911012fde23d87f50ff624ac3ba8bf698b304c461a4c4d81a2036c3ec4c4381a2036c3e14c3d81a2036c3ee4c3b903e0a4c50087d5039a01d40a98174986b07345164a1f821a02fc50f860a986707ec10187d49843087c0fd8394804f009c019840c941304045044b33843e2cca60fc4350b1530760ec8add05e9306e10f8b330471302e02a814097f710dc2884bf580b604fa5f9c1d9038e02425f4cacb1825278e08389e28bbf21842f085df0b152f7e2d4890497a7040409e4bbb898e199a5bfc5cf16fd2ee609d8141020a016c0484bb5839a024247fc6ad0d5e23fa5d7c69709552eb60e6813901b603443ea4b9d945e246a5ccc60516d127e649182bd13f21f525cac09107222c523aac73f07222b1a37ec7550df92e46027814097172eb433e4b7f8b4629a25bec5ad098e199c1f4805f116218ac2084b1b80aa2c6c09e89b5005e08ca5bbc41d07be1f925b7c5ad0b6e0fb2022c21f0b5a304c54e8ab7008a0fac2648ab5012118461f086108d871b0c2d2866696d72c9c3ea4b698b321f6c2c84b678c0616624d6c3451359227e2f3889e96bf16a462c4b5d8bfa313257bc4bd15ed2ca627f8b28968b18040484b3d87da12aa43ac34110b90cc643a833094c721d453140a790ea029a56ac87515a925d643a8974852721d414949b790ea26da51bc875146d2cce43a8c5e918721d44614a3190ea28c246bc87511ad26b643a89ac965f21d465245a790ea169a112c875044928be43a8a2e801321d4004401190ea0042159c87505651ffe43a87fe802721d40094add90ea2b724dac87513690e4643a839093ff21d44ff4ac790ea2b1a584c875161128b643a8a2c857321d415c495590ea2552500c87514010dde43a8376811f21d4047409190ea02420e2c875038927ee49189fb0fa92cae49685709653284c53e4b1f815202bc11c46d38062102a343c6870ca21b4a58bc65311e11cae48285b3120506d623081b483ef11ec58f400180021cac0fb4b1387c61262587c5d50cf92bce1e885cf0912284e509867a95d30804015827a95cb07fc1714ae38a3627dc60f8540939b159c1f189cd1285271627f89c512852386153898090eb238432a88748ed31f7c43d433186622f3c1bb876894c713241c28090916316ac53c48ab81ba0b8a111c22305e5203649987f114c62d2c1f08b16852b0a54304429386720a4c590471b9212173c4874293801a203414988ab03321c6a455c24b06720c4a406c24b001a0ce40fc880d062631bc0cc8090914f229c45588a111621ae44544ad98b9e23da56bc87f118221f2567c5cf0af12b2e26384d907d52a9e41186af102d2a6648889010d662422444c0c511112a361bc830c94f7196444844358c7e10d431c4a6b89fe1242532c2c907691bd60a186f491b7176446d499d8ca6220249ec92b127631aa3f0c8910ca2223a338c655111d029e01f83bd07720a4c0538ae484d709ac33344498a162c3a1cac4c905e607bc14c83948887135c4ce43f3888619c2145c03b051506261e18a6482af0c9c49e40998016055a01cc4ff0cd219fc3f187f1174e1e2c23d851b09321fa43c184890fda1e9c1f989f7051a28740c484490072150429e80990dd61d641f384270de21ddc2f68464877f0efc3f04053897a014a30bc4430c2d0f3663f83cc85172d741454a658c922ee2227c44f192129462d08bfa9087167c4214a398892302a519c4471839148e22385229167111c45946e986521ba2518c00b177512061e18480945b1cfc5464543801a150a512c323153128562ce8a6493e319b45cc470785ae1c1a408c3291021248e15e89229287167c4a149e98d6a328a472c119194d1e3e2d2878e83170d040c5408b810e022a410c8e5190d1f5e06e87d68b17238441040438086162a3edc0450fb50fbe02283ee87db01141f649e789aa28ca3aec47d08fe1b943ae877307ca2daa4e8c56708f60f8c1e88583091b306c246476787c611ec2b3859f07a215d43d587b30f161d9c377849d07fa12340798047018204f24dec2090e6d1d866118760935f315c08b4115833a04524cec5b30d86199a4bec08700b6045c09f47df90e21ae443c46178c2e31e20c1c5670b3e15ca0abc157001e001421187df03060c4a4bac34116cd25c61638c7a928f207c02e805107da182c3ea493786e60bca491c2011655091e123823503f21f52074c21f0b5e267206cc0e901b21f1a3ddc7bb0fee25221f5c04507d5235e56e8b1501210e1610d838505e5231e32888d291871aec1a289ac91730b1c3c0c05104751db608c8881005221c417386510eda220a3b4c3b707720ad43b4476d8cd22e2a35cc5a10bda249a1b7c9e91291049610c859081470dbc653845101461b0c35c8111024a195443d8879110a220c61b82e68e6f167c45c4543801e1cda279c32918e50496642881902222a4c2d9865301461b0c35c836f022200a409283530ede195443a876d05ea13cc1a982f3162a087c10d8091041a21ac42a85d9073a150a092c029024a24fa3b1c515130d049605186c3024a189632a887a824b1144334836f022213fc09287f50ff624ec3d3867f0cf6171432a876d10d60c5c27f85b3037a30c419385450a2a215422982bf17d218ec10081f90f8e043430582f7095e16345ef45f996be12d2092c5b30c4a) (q (ReplayFast.packedGroup 6 0xfb4529890100be016c02a803f11f224143fb87d5042e298a025c0450016196c02589010cb612ea025c04b00160114376873f0d0e0fbc20b890111f2241447787df8226242220bc5b5082e10cc101823a8d0f041c2ba8a5313821a1a025c90100160fb4529873f008a012c47c851b0fbe23ac466890308f60f4422d8b8909fe321a3efc7df1192044c46747df8d722422025c6ed00961f7620b8c3304751bb606980ff0279105e51782cb020628b462d404b920a166c47c851b11a2012c37680c101a61f7407981030f4228bc20b47dd85ee270410489d10fb91bb662b813d145e03cc07f87a1082f082411981f10ece287a025c0e10406315c09e8a2f01e61f7c119404590d6002c4408045009621ea1e3c5b313ad011639f88a70089012e440800b10fa194c1e3804700aa016c02f83ed14a6012c37643c791021cfc00587fb07de0f1c4f685b715022a742198411006618d464143c790ee21e443e8871082e1bb43b385b3078e07c40818c0890a300c421947fb820e294c09f8b6f07da28b42578087015602b429a823b0fca106c01983de8097002c42888810e7e012c07980ff020602441c28c1506b6217454e859b0ff623d447388cb11ee0f4422d8b4d116e0ffa42ec385182a0d6c33a821b153616cc15b823510be257c42e81f90fb9217e47a88e711961f0c47d81f9138a176442f404b9382012c450ca2d0275012e0688c4300961f023fdc51b1676257c3fd88eb0eea2282422c5b311490f1e42283ef027a270406d8c430f820f1c540804a914f087c0838a5314ae2b0c4e08b1b079121462ba80d110a1229651782389143287424f83e311911da62da876890c7038c3ea4851820e15d452989c101b60f22422c0ff01a204f23fbc8d111de32446284417882e21f23efc2090f4313b41f18be48f2b212c42686b910891da623884108e6f041c2ba84b1125e1be6069868781c20f2225dc68711f2146c47784bb109e06dc280847b0a821e843c587f1093603cc17a865906a62bf44874687820e15d44978a068977037425d857511f1198e19988628c3f0c6c4344575820e04f409d80a5145913de28c84f68017002c549800b122102d624180b50939128e0fc823305620af4048400b89461954005887a891b11ec1e8848d1429002e251865509462fa4005812d138221ac43e84d109b2131c34386ed0097146c0608c3d01b603443ca83e31796194427f8c4c8017128c26884d9098e2fa400580f30082040c099804b1152229445088a71146146c1f185b3145e287411c879104120e7e3b287368097128c5f4804b0ed221f2025cbe910fa002c0998103008203cc25184d109b2012c28d839f11921ae41f188ed093e16cc517879104721d94645439f8a3603cc26c8a1d0f221e2c4ae87650f421fdc2ba82f304120e7c27688c6873f146c1cf457582060104079851b143a25743fb813306a60bbc5148663047228bc43f404b8266040c07f804109b2131c38986630fbe1dbc3e180171196204c46c811905e62b1c1048093041a01c42ba823b006a0a8c5178851079623dc5a085a108b617b437c861f009622ea2bac85f119607c42b3859f07a215d43d787e91602194447d4851854628bc47b85a108b617b430f87c912661fc42c0864311811f7e02082ef047228bc61d400b8946134426c84c717d2002c45488a51142228c1f188bd0f221d941c3c9bd05ed002e2518be9070e21f4005876989a2136426386ed90f221c443b883f0a361bb221bc6b911d9002e17b821b001631fc048814f829e02fa20bc7df10fd0e1e4e08be90f8e015443e8139070e128c4e082f70e7e0bd451689b5013e10dc20b86630475105e26884d9098e08b434387690a36068c42888c911da211c2cf892718ea179c20b840690a319444284687898e21e221bc7c7062e134426c8c35006a08ec2d983db086e10e413d868718d530d6100865118d50e1e5f4887d09460e1c60a89c109a213642638c3500aa1f0c3ee879519232cec1f187fb0eea22f2647c6b9002930ee3b488f693df086c119438798fe27bc17a83870e7e0242251c4a312013026517823a894722b444084a3020e03fc09688f918660b8c32c865b062e243c01c88ee943f07ec10187dc92e707ec10187c2894722045f484a29137226c48744a3894624744c684bb109e196463e890e897719644b98039121d128e1f68c3b0976128c4e088ef109e281c0db8501143e30cc17183170cb212d448785151811322e10484ec990f196448344a381ba128a5dac05501b62ed263fc05b039a04e263ec329007130d661a8138976b04e40e0c1c1176917e632285f898f31a3c65988b38be622ca62cc2170fa9128e083873f05ea0bdc62c829d0272016c25180908ddb0f8c0db85010dda22f21cfc03909fe0e7a389c8f909a2239a1cfcaad073e150207dc71301f52bee005815315f6024263bc2a116d113ce0db84f29893179c1518c488d271a3c34986690a3623ea639c0db0f8d2f6e0d381b30dd522f628d8bda888b111445e4c6b91060c9c42a4c698356150262fcbbf11052fa662f821f17d20bdc08380ff026630cc4e985af1877196c26d4a0781a603843ea49738cb2243c06e8317064e0c74171886118a2081461d48518a3611ec01c885111a606dc28083d112e615024afc51b140e257c50e485d8a362cec3fa87fb1276) (ReplayFast.packedGroup 6 0x20540de88df117e2074487866909fe0c9c4c3815715fe147c3f787ed0ea61e9c1d582a5054e109a3b0c815037a0bf446f88bf103a243c447866909fe261c28c851f0eae1fec6284757921e13fc0de8669130e147c28c886103fe207445f88df06660b8c06087570e9e1fd43478855109e0ca41d582810f461d8242ac29310b51d5e48784ff103e271c49e83290b8a1c6c3ab884e902b002c41d47fb863a2bfc3f187ef0fda1fc43a987a70d1e1fec1d544278dce1df427f866909ee1514213898108ca1724400c3d1008b011433d44278bae109c55747b7847a098a3cdc06702c910ae2648a2f0465109e213842b116d1e563cd88e08eaf280416288008e4b11fc4a946f5814620e2135c5ad04d51b461e984908d9f13f422c85448b7731c4245400b801613be54989108977037464b44a598ae28ba223c0d301c21ea21f3cac90eae0f9a005c00b082f189448043c787c6167c2b387250f6e1ee4252400b8016196c1e343cd84061f621e3c99d001505a63ca88488017002c019cc8511dd002e1e38aa9078e00cc18b88a100160f344f686d1103213fc01c8aff0fc61cec3f88cab06ba2ab428a88a909b216dc02f865515e220145be84af01e60414517884519062794104874b0f8e089c226802f04020a7460a814106a205a418a43cd878e00cc18b88a1117a0d741e68815007222a21e6c4c7103219a427f8aff0fc61fa439d87f10f062ab434785150bce0f342d685b30caa2b5a1e6c655095e12ac43880f307da0f442c884890412193417643c78066228400586cf115a0c5c4878039082e0f1c44788f9062e13fc57f87e30fe20d7455685190cd21a3c02f87ed0f4e21743f4878316da2d5c3f78753079a06dc1d5854511020a0440e885f10f6020a1e6c35d00be0c5c27f8aff0fde1d4c1e6888110be2184427887b01ba2ef41d54417862e243c01c898d078f243c27f831715fe1fb43d3885d0fd21e0c5b686690fc61fc45ab87ef0ea6223c1ae8aad0d1e14641e38259079a06dc1d585450502207404143cd91020d1c42743c7862e13fc57f87e30fe219a41ae868f0bce2ab43f4878316da1fb43d387ef0ea622041e381b70756151440e88d110c20a8c04d82a908a611544848c7917be18fa1e3c31709fe2bfc3f187f106ba2ab428c87ed0f4e21743348b570fd21e0c3a2881d11a22184427845d066a31441688a1b060e08fc12283cc80671bd40198aa8808b22dc3f440338dea002c45588bd06ba206433484ff008a06dc19484f3152e111c28c851f0fc61fbc3f487ed0fe21d4c3c187a70d1e0eac5b685450546026c14084530c2a1954401887f0b6600cc12c808280670f1c02f8c83082600cc4d443c789fe1e0c5b68669100621544388c9f14960f442ec80c7019a22dc169c1f30db1011637a881909fe19a400588ab117a0d7402288a90a3611ec20b8afd130e1fd40d18655125621c45708a7c808b1bd446c800b114222ac16988a5008a27b402f85b70da20afc1e389e5040222ec3e340458016228437a88ab11b20b4c4528873103213fc33488bd06ba01144388c1517da0f441688aff104a27c43f187e9055e1e8c3fa87450f06147c3478a1b060e0a1c2dd880310e211741e6c3cd193e02dc5b9404590321954277829310e21f1c02a80db040201141e381a3110e21fc528887c85a7206427f88bd06ba0464465832715fe1f8c3f482af0e761e0c28a84bb16da27b402f86550da2201440184af01e60414422820905da0b5416948d98caa20fa25dc8cb103213fc08c88c715fe1fa432a84ff0f062db4401887107a229242ec8489116e11fc00e81f30975232e32a8854918f195463548bd801632aa45dc0d117a522de3d7878317aa1222455c4d9098e32ac1ae88191152105c49f48a98caa21e237ac8a100161b3c37a88ac8fef092c590831318de06641cb46f59152223c37a835d036e14043fb805f11be22fc40e890f110219a419484f3152e145428c851f0fc61fbc3f687f10ea61e9c34783ab0a8a0a0404189f710f623e45788c32915322a444788ad0fee13144878c7d11f11fde3fb890f1102234419481ff152e0b8c3f480c10f06292a3fbc35d036e1404440890f11a2218433483290fee2a5c48487e30fde1fa41e885d90fe21d4c5c286e90d1e0eac2cd8c48915322b437ac88f0dea229c487886111f20c9c01c46f58dea229e440884f114b07fc45546f5909e22041ae80dd05c6243c4308c330cd20c9c27781011602314405f87e305a21bd2450c6510fa1221e2d68a9c90f70a8c154823b0b6a242242fcc3305b62f4a2cbc597046e24142da88c112110b4e32682d3091612241eb84ba90bb147c63447fb8a8a0a0404147f7855229644bc83aa8fa31964440476181061512256c30d095a0c4a1fdc5a307a21d841fd4673947219cc34747398efe1222256c19902b10fce0708b4e874f041425642af8cd20abc1ce8ba0855f19a455689870fea0e9c4ca40838136020c1f98739055d1cde0fe89e08e1f034c07087d08d0f10cc019840e89df034450444bb8dbe1c3c06744178a3613fc5fb8afc80971e143218b2a808b01ec0bd8175006a13bc5fd403f86ba0d6c443400b80162a4c488800b808a195445680450016012c01f805b0cb6105c39b821f158e132463b8090882f012c02d80450016105c06980ff1141105e005804b00be))) (q (q (ReplayFast.packedGroup 6 0xf44331886103fe12ec42785850fc61fc434885150ec21c3c25588f88e1f11ec387476189821c3c23d88f88e8711a44fa472b8ce6020c221865510fe21f401f865508d23302331cb010bb2198a339c03f106e20ec05188390ca211a441e445f80b60502180c2a917a10a56180839f08be12141cd86890106220439f821f09ae110c62a8c13080216b41f581d113ba017c45a8141180208e414a8c0714c602bc5bb445f8602117c440438792660e1a22fc3010ca2220c180887d0602020c1cf8443007e11a443f445787a221cc43688030cd20304284883f0b0a0ca43f187ef0fd22ff43f887530f06115c22f83ab141a069c339450981a231ca180c39f01060c0439585090e82087c39f82f305ee132407f8b690542024432a88d1186616bc5c747418caa2412102c20503fa1f52395c0830a121954482821f07a20bcc17b84c901fe27d461988f908f61a241cd86690e1e112442782e3066a2ffc5b4444981820374224884e8e1f142c38685848df30f442e78ba9159d112619484488a13130408385750e1e270437c44158a120f4c24441b3864a06cc20a470f8982294a20ac2a707550c063458655073e00fc041846906021052384c5b5132d105640f88d11212135402f85b50dda1f72180c6690caa0e7c172803f01060c043a184150b0a2c044278861068e229a20ac8df117e15ec1f883ed0cd21f8c3f487f10f5e2ab434789430a2a17cc2eb8709082a148447c470989822c2a369c67d0cc71fa43d7894288d316742e784688c2307fc25d45858652255a234c669105e0e94614445188f62c4a1e6ccb70b9e0e94417439f88a220ea1aec327139e1f8c3c587f11592184434743518ace28843f187e912661ebc2c18adb0ae10cde27d867e807f0d7401f87e1007e0d4c0f582f306a60cdc52188f9160e020c1048217043e086c1f78351120a23441cf80c106bd0e7e10f890507c62c1c10d8955042e08244b687d500aa04e4079838595920e7c3c8435f8b3e27421a8c95509aa017c62d8141027e024405c846f0da61f5219bc08309ae0bd4179865101e6041c07f820911f6110c3b7870f043e242c3ec890707de00c42f6859d15020d2446941eb907a194441d403f807e0d740f58866852f17b45a8422384760c3c18a826906a107ae01f822303d60d841af835d06a61c220f5c3530742020c26b829705ea0bcc07f81eb066e00bc387433788860cda14bc3530106135c1e6870f06b630541a982f5020603fc1798b0707420e14094867901b600ac18682970122110c20f8bb7057a09ec56884690bc5107e2118b02879b0d4c04184d70e1e0d4c179820905ea040c07f810701062c1c3348679073a0e84242839b018204a41e6835101de00ac2218ac7043e1ffc1068c8315a2166c229841f0b0a1cac5fe88cc8b0b274465b88ce883f2b6433143cd86a60bd407f82f30742036c1c2c4430ede0cde10f8015196e1f02111c3a106a620ec051883905e6087c65b8836807f0d741118a7b04460d4c01f876112da196417981eb079900fe111803f04b20d6c1a983370caa226c20f838486930f8c5648bc70b090cde416883d066e0d22111c22306ba19c2111c625007e0d6c1a98b070f3a25b411182f30e820c345e2474183d609645e18bb6844718943ce8655007e0b8c3a080dd04451c2646f87088f3b0d6c62883350caa1d04427422386a62c1c07080d30f7a085c4dc8103025608cc11b8a2f0b36088a3a0c3530c4a19a41ce836106be0d74285867f0fc61fc45ab87088e1f2c1c563805b03b60502384cb07103a0c04563874101261c22111c39d06a61ef442682230baa20bc425466391ee20bc47a414d89d611fc0a6434985c60bd4179830f061a02e40cb8217176e1f5c2118158807f0d6c1a9803f0ec21c3c3ce8663113a0d2442c4663866e198a387c35d14f500fe1ae835b0e1e1fdc404803f0666215a404c669073a0d6c1a980830ff621641a388410a1619fc3f48783102a034c4044815960e0bd4563810700b6076c44c814109aa2252404cb0701c2202410b89b9020604ac25147fb8666195443047f7905a0ccc413470f86ba0d6c1a98689073618943ce803f10ae07fc3fb870f05c51e764b6879d05c6107c070876f10111e764b681ff03f6080c3ce441f92da2c1c17180dd01c20bd4179830f061a040c0f6841f02b1189632a883a8107020c48080830c4915be0dc870481071a241cd800b010615bc44047618cb220f23abca3d0e29020e041868b8caa27d21c2c6591139020e041888107361a2400580830add0b4e42d884e855f3144140c86110aa213a041c6790caa13fc1c281f10ec20bf461b88bf103a237c157888f11f2147c28c868b01060c9c18e875718a1020e0de84ff0cd22bfc3f187ef0fd21fb43f887530f061e9c34783ab11121514140809b01061c140fa82d28d17145440f8353073a1a2c179876f162a2bfc104821f04361f8c4828b091266159c2c08661128e166c60489088ec319541cd868910290e16344839b070a1954005856f90521db4213c0a310fd0fd608684ae870b22840058881084e0d4c1ae835b07460e7441d88df117e2074487888f18a219a427f8c3712ee2bfc47c868b0fc61fa43f68b1505e61dbc1c289330f061e9c5848209043e2dac44485450126241400b8b410dba1d642b785870b020fd41f244278ec2) (ReplayFast.packedGroup 6 0x16a410f82f305ee13241a980f3145e08d461981ff14ae21841ae88f8810700fc014811712120bf44478881103e241408e88d10b6a0a5404181ff057e27641d2823500b2085c3ea8109017e066417a4083807e00a448282950106045c48488d108da16d42b3890f0cd20bf4447888110c2176458087e30fde1fa43f887530e461e0c3d78cb306a21a4428a817d03e207ec61982030aee0f4c1eb82de82fb207c1d284c9042e05f447c84bd021e12ba0bec17d05c60c9c23d872715d6213c19a814f18a21f5416b82d906b50e962da8a2f072a086c11a414f8212053a1cac5b5145e31ec048435b91be207445f801700b21b7443d86eb03720eaa1a8c861064e0bf4447888106a60d6c1d182f30ede31441a8884f066a0b8c1b0cb2518650d4640f80c90a160584577814311f20c5458a8bb7157e28bc2e0863a85bf0f2c05987f111a2241433482df06a61a3c34885f30a2a0d4425e83f486a30f2c468866911be207445f881f11f20fbc23d85210a4610341df80930456298c62842df85e62dac11583ef08190a56014803f022e242446885b5121e19a417e888f1102207c06082e1052a0afc4ec823500b2017410b821b10b61f54048884f0172161428582f50fd206843c18a9115de23e214ac029121e21841938294855f1dbc5b542958052218401f8029121e19a458087e30fe232cc3f487af0f061fbc39186f30182020c08b890911a211b42da82fd111e220446f881d117e207c14a868f0d2217cc5ac82af0afa0b7c427885b042e07ec2648a2f04690b7e3348b010fc61fc465987ef0e461d4c0d7850b036605940b0806b030e32d2157c5d90ace19a444788df103a22fc08c85730ae207cc0fa83d30f261dcc39686e5042211fc1a88aeb097a213c2a1885a852b030417e888f1102237c1a9836107460bd43b780f30172216c09387d5109e005c285879b0ded047601f8029120a045c484890f11020fc41e8866307da21840ff82bf023a0b8c1998294823b00a43318881023a0c7419482ae823b00fc01482fd111e22043318861023a19a416f83a503fe1a241cd86d30b8a09d457483cd042e092c1ca43cd8cd200fc014888110b61f5442780b90b0a2bac3f187f10bf1047608c88f9166e082408e43a586a60e7417a876f0da602e42e28ae90fa90a561a38c511746213a08bc029007e045c468860d0232243c17e888f11021c6c14a8905043e16bc07482f712c623e459b80f307c22b243c6893b16022884430831715c90a562ce8469073a20ba08bc03f05fa00a44478117120a220410f82f306a61834487866911be207445f86890e36115c2d186370be21124427829505c60c5c1a3805310c204840ab4295909e168c1cd80c110b6014c61083270501045e3068029121e19a438d8469073a1b4a014c8190736195401f8119014621fc014887111ca045c2d6821f0b220bcc2f383530b9e168c31b4117873600fc32a887d0232028c43f88e50b3a0f32082c5a30df1014e2e783d10cfa1fa43c187af18cd00fe01f8295020a165c029888113ea207c0418669074a234426a85af00be045c427858506521fbc3a984a50282034c5038c33043208da252c1a312aa0eac10e8c40874b223c40f857b01060f441d289090b52129442781d101ba15a409d85931772040410e82b7186608d22c9c083111e0f441d28909094a213c2bd8569022e016c2d483f1103e0fac47c847b0bd630cc1158af50b2617fc04845698cd222fc04184c111f211ec2f581f103fe218458083270bb21f8c3f787e913e21fc439a87af116e1a3c2bb85070ad21dac5c0828704c517ae06e8669117e12ec1718861062e0cd458089f118a21f8c3f482d10e8a1fc43c1895314361a3c2448569050e141c3b544a58b5219a440f80830e1e1d842c288f90fc61fc4556868f0a2a179c5788c33024a281c3ea8055094a08ea1d2c6690cf2237c40e88bf0736020c344860d0b9e168c36686370be2115c1d28449109e074406e84bb05c6218418b8335055231445fe89eb08a62eca224c5a30b9e0f442c2850b06521fa437c87830f5e15c4324856b091e033406380010dba2f6c0ab43a58cd2115c1e884c10ec223e442784490749115e2d181f103fe1be41938860874b237c40e88bf09760b8c4308317055217aa08bc1d101ba0502029c083007e0a5408285970d12121426b86c30ca216b4333865510fe220c2e78669074a21c402f805310ce201408b82390b220a8c2f38a190c121a3c4aa841d0ff205043b88c070c3a0f7c111c4530fc9045e26b85ad0caa201433486510736082410e821912aa050409f850901e6203c05c883f0f8e045c2c2802f033a1f8c111873b089a21a21d2c08309ae19442d6865511061b0c43f85cf07e20f442d188050c6e179c2f8858f0b220fac10e821912aa2ee406084570a120e9441f8a210a161fa43c187af0ce7319424746378cd21a3c4b787f5074a2fe22cbc39b0523189464a4105807e19cc395890511021d0c484881f01061a24242879d05222344487805f09aa16d423687090d7a279c1f78105040625841ef841d0c6d04162da805f09aa041411b42918f3a234402f808309aa1d0c40f86691212159c2da870913b2279c1f7886107962c042ec87e30fd21fc43d7868f0aee179c0f88597020b08ec1488a2f12aa041409f479d87e20fb44fa80830cd2)) (q (ReplayFast.packedGroup 6 0xa8c48080c9035e1cdc2808881084a22fc46f881d007a046417a8371060603cc3c188f9024e1fa428e804700da27643a1458b83ca0c122c2c5fd0b5228bc58f863e8ad311c45154543936a029411c40958722025228bc4b50ad212ba27ec4fd0da1143e0c983928a130e24179433790c20aa454c406d80da0cdc2844409921e271c4804037881200f401b89130cb22212270c35f119d10260ea8119006e0fde32c83c18222243a14dc5c30536181a1d1c47d09150e860398276851b14040b04037807a00dc1468884873b04640884357949a2f24228428d806e075608c8111110101de4408aed100a1cb435186a1012a21e428a85fd0bf621f41f7886f00ee20fc064850b17960f8c43884d3089101de440872d10f2201404a848502be143c0ea8b9b10e211443c687ad00ee17144a1407791021abc350880515da17ec437883f0a1e046435986a10bf61a8c2978aed012a28bc03b88070b66162a03bc6b30d4614bc04a8a2f00ee201c2d9884e80ef119c35986a10c021a8c29789fd012a28bc0e2880700ee202c14685b309c10a160e2850f1271025635986a30d4214bc5a24037806e00f43b04037806e31441aa835906ae0d4c04a426581922a2204ac65518a219bc18e803d103a237c4478285109e06bc0648b830a161fbc3f487ed0e461e0c3d3816502c22bbc031814904ca240439b85450a4e02543cf426591f2207c29c879b04ca1e7430681ff14ba10945ca8607057a16fc2e18276850b223c628866f063a19e41cd8119050a24040de84ff12ee19fc28a87e30fd21a8c353878b0f061b5431586290c5a17f43008371920a121418182f511f2137c1f780f308f6127424483e3079610244684303903e0abc5ca82030f010a164478c51023206e418180d7868e057c14281ff01ae0b8a181c347030906e6337831d007a121408c886104ca23e418185d5055219f43f187eb0f161dc417a80f3143a145435385e703710c0e29c881f1532242435186a115da18042fd852f038a162c04884670a1e01dc2b284e1051b28bc57c426590c214e424b879d0f36179c2ea82a90cfa1fac3b881b98c3605ee52e859d12090136337831d0cfa1fa43c187ef0e6a06e40bd86ff051a0994026801a851b19bc1228241185a1caa142cc330a86098e16982e2830b2c9c61982e301ce0aba01bc0370caa237a0a6c4f11309025e32a87d4806f0e7401b4081966a288c4c2406d8a0e1daa026c507085e122200dc26504c6006c036403787460c0c1a9803d0232161417e83f906c203242858081138e1cdc38a87a3031a151417a80f3024e00dc04b8371051a0a1402688bf02222312026c50b0192271c3d185450e2a049c04b878d0e6e053423d8aef0a2e1e1c3c486df0e462b2437d816507ee01a4026414d819200f40c285dd0b9a053419b86e0829b1fbc3f487230f06204453e8b4916b6053438f86de830b142c06486830f0e1fa43f586450786192423e87830e16149c214897e8103046401e83530b0a0bf41fc83610742142c0648353010211ec5778aeb0f0e1dfc3c4866b0cda17743c5872302c2061417a80f307822872292cabf0d41020628580c902be096418183530e1e14942ea86830fde1c8c0b08165030a019c0358371030a142c34187eb0ee21fa43c180c90f0e12440a680810ef61c72292c76113e60bcc292861d062a065c05e815909e21a8c47f8a988c3b170c5db45258ed21e721b0c525061a0d8417981ed0f29149619a88530222213a1fcc2fd0cc6223a040c081051a187430d83f908c50d861b082e287831494564879707821e4a3cec901162223e23cdca9913fa23e23cac65505a50d8632a8361109d1dae2ee86828ed323fc35047618caa24423aec655117d1c8632a88f88b0b0d4c01e81190502032428587430b0a1fbc39181610286280a2c2c50b01921614501814302c21c843c18a768e87219408888608e6f271c3d18c2e8e5b1abc4fe472b8da610b44c0470f903a208c40b8aa713fa204a140c65505010cde33683368e130b5c1208a1a842b08540f746e58b6a1b9237cc87d07d221e237bc4fb16e11b9602f89d88dbf17742e687728da713ec23e8b0c8d9b23bc361c65b11011af62b38bee8d232b0410f85a9021a0104339cc33171d15b62b6857e8cc70e6c47246378bb22a122f8c05f0b6a275a2bec0d510c500f601e857d110117ae0838ac107d903ee36f80fa802b038c00a45d181c62e422cbc02910ed164e26b800a8afb00a401e85738cb623ba01ec029190900ee01e803b0b051436286858a8adf23ec083883c8ad312f41f6417d8b9e2bcc283817c8a470f4c2e886728a4311ec3ae4509854a142222bc5af08ad1426193879488571cfc21540838672020a1e2c3c516f1129619c8afa8007000c58d44a38b3e27321a8c65506a111a60018bb4801b00342514457898a29fa222c03d0889112602e8768879b0ccc39b43bf83b22c121c3c0dd0a110d7619d8ae486b7016c11940418082043c0484281909e0cd4430828115c90d460ff83331576281c17142df960e2b1a14ac47b149a1dfc0f3c3e30f162a8c1c3417d87a2168c6338571018a032c5bc417b835215ba08ec1f10209045e02780b08213079c1094083852605ec0bb807b02a61f1a01fc48b0c921602014c02911021964014803f022e2424487866905fa223c440881f0106) (ReplayFast.packedGroup 6 0x1694231461587a213fc579804b809612222fdc81f0caa20122eec32d134d173627d83a28b871ad435145b18f621c5a2c3c0c106e1111633784448b0b017c0838c1d0a1915b62db86668a9b146c3c587f109362bf40798a5a8a4b13fc4e4451780b61d52098cbf3026226ca286c4c515a50b061de83b905820dda258c66d0da5127e39d82ec859b0ee41de82cd06ed121e23880890b6a18fc646856888c71d0443e444989fe14f441287a2822f0b1408b444586422c3a20fc50b11b506b60d68164838b0514183414d8a02299a026c3bd07720df456a404185ea010458a8ad5076a077c3b78b2714760c3420f8159029a094c20d81c5009a09ea06bc0d7029a1a8a1adc21706b61d52221c0ff18fe1d5221dc30712b219f2217c5cf0b4615c2216c05f0b5e08da016c02d08760f7a204c1010961101e282829487fb0ef41db81d906ed0fde33a8307143605140a3881a87eb16c44ee42718ca2194c1cd898911da27b416485b3088623242a6866717760fd456588e707ee10d431f863908ee171458f805b041208ec0f882710bca060c51a88ea830713b449a818287ef27b416485b3088615341fa88e91776179c1fb85b3059215344f485fd17e6023c1dd43f7862e23c447986930fea24ec54b8a21108e176443a43f5876e0ef45f982a1080d04a609480b917610f064418323107d0e862ed8267085e15e21c7c67516e90dd6285867b0fda0324377849086d319bc4a943618b6627740514269861e09a418a433793fe09f4351819b061d0c0e5e0868085f729a433d42958baa0cac34142878cd6172433d425588e218fa0f3c25503dd075628d849e837b0dd459141b98bb220020d4c5e90ad906161798ab5072105f61b48305050e1a3a0bdc41b084617920abc005001e03f410380d3027103e624d849901f21112091c9330fe2253452388c08243085c006410d935e04f2074c21d1731002e0ed8bf30015035e29287f2812b24ec5124077843e2f9a00dc03d003613ba036c3d31465006e00d803d02320fe40ea806d06520fda036c06d18a20c741fb406d87120d82029c21b071e0bea026c3950bc500de02882010069006e01e84ef006e00f41cd811907f21cfc142867903aa1954036871b1212006c48086d5037a13fc34187e30fde1fb449987530f4e0eac618898314b20a8c15485150c2a23443a186a303fe0e4402e82330412087c22589048037075432a806d12120a1433c871b117e237c40e83f90e7e00dc01e811900a6125c23d8787109e035c3a182a900ee0e241c88c51012619bc38b81570fc61fbc3f481a902421d1439a8783009a268c216823f07ae006c1828b610e0101de0ea865500da046401e8053092e0fe414286790e3611ec3c3884f01ae0d840dc8c5080a714e40ea865500da242414286790e3622fc1fc842511be207439f8037007a046447c8b950a56024c03b809507123144337871700a61fa43f588d10f5e1dc425e80e900ba12bc1fa890505de159c2ce89f90ae21d0c19b83d302ae0c043108463035217bc52f4095810e23e4484842505ea1e7452e82af021a179c0bd86071672080c21185c3012a31443378b8b05460e8419b40958fe60c3419a815880ef14ac1fc81d50caa109439f8b9500da242414286790e3622fc46f881d007a04644fe869f0712314433787170fd61dc403b890515ee2344029c5a307a21c5c3f487af0f06014c4f8897b090e05f203bc5e7121215ec2ce86070a2e0c042e1810d05de27ec3a1406d83aa195446f881d050a19e41fc8037007a04643068077120206f427f80950e4211ec091806d109e035c3a185d90d061fbc3f487ed0ea61e0c3d383ab091230c42a282a5054e0f4c1e8851d14c1048e0ea80950e420a1432a8077120213fc0de83f9084a1cfc0c283890722314433789770cfe14543f6869f0f4e17f42a2890508a6048a0c2c6a30a2a2e5a04ac28503aa195403b890109fe06f43ae860d07f2109440e86790e7e00f42428119172a1a4404980870596241404a806d109e06141c4869b0d3231440e2866f07e20e5455a85b508e219fc0f88c3303fe082431d87e30fd21fb405987430b8a1e9c38388b70a8a0f4c1eb8b3f08c9061618181850b6a0d1c4688743035f1764421409583aa19541fc84250d2224142b3873f172a0a1403b890109fe06f42428119012a0e24628866f12ee19fc28a87e30fda1a7c49987a70bce151422981c5156a06bc10483e10b0d07162718b3c812b0fe40ea8655084a1cfc5ca828500ee240427f82f50d4630442548515089230c446887a307a2209203bc3f903aa1954212873f0d660254043847300ee048c482821f0b09048e23d8497090a15ec1f781af11a20f8c2cf83d1052a079c091875f07f906be1658087072a01742b485b504062b9a03bc6550e7e025416586b3084a0a1403b87210a562d7428b8b7b038a03cc08682ef109e30cc55a81af0192142c11988d1008e0f443ab812680ef1acc4fe872100ed0dc62e785a31506190c02942858d162064440427d812227fc48f41c5903e0714142850d12710976064895080db240428083f911be207406481af006e0e6c08c83c10daa102439b860d0e9e1e3438a87a30a2a0eac2a28453013609746288389166a2974314806c84bb03245c1866f14e61f8c3f7864d0e8a1c8c1828165034a09f412e892080db))))) (q (q (q (ReplayFast.packedGroup 6 0x21d629487dc900f1d7c403809090e7072c296841690df0c8449247898f122162432c5b709a6199a431c3b70772022c3a044818902126a42fc75703be013242ec14702921e6242cc3b70772072c3a0429984f609d404f81930531215e20d84230bc5213632a88ee8d97072c0ef809088ef11b4208443588e6105a09bc0a30c1a09c41a986cb0d8a0b242d98749129e0eec333884d012204dc50c843508ee18fa2acc4730ab2098214cc299012120f62da883c8c77190434c863a90ab1d7c31f426990420e34353819b04d1213626b86670d8e263c01e88a28a6b134c25f83ea82c313c429a40c3828e030c0b048418bce163a36ac8410da90fde42083f68daf210436b46df90821b7a3ccc84112510f1642083c48a43210429042ad90820ab2240c84109010d96420836486db21041b64797908226023b9c8410ee51b9e42086e68e0b210438246f190821bc2375c8410dd51e4e42089308f13077c3ab475988de102a0aec2930f120ed41be875700ea09cc12685e3083610f40ae817887cb14ac26084aa8353149c42087990f2e1d643c983e50351210642088de8ed31da43ab8a8e909707ec10b876f09921d5c3a0805d0465211e10c8236908b157c056855a90831954439483d88da190241cc219106d1f6626a81dd0ac91b5618f87d8887719bc21d417d8cea05f2040c3890101102626284088d971b141fa400b8112002a29cc5390d95136e29c84da89c714e427144df8a72137a0f0c53903c1144629c851089bb14e426e45638a721b5223bc53908ed11d629c84748a6b14e429a45338a7214ca20bc563082d15762ae84168ac3158420b455f8abe105a2adc55b082d15962b2841683b7076c20b41df83be105a0e4c1c9082d072e0e584168aaf155c20b41dd83ba105a25bc4b7082d13062608416897b12f420b44d589aa105a2a5c54b082d15562aa84168ab3156420b447388e6105a2a7c54f082d11be237841688db11b420b45498a92105a296c52d082d15462a884168a5f14bc20b45298a52105a295c52b082d119e23384168d671acc20b41d183a2105a2a3c547082d1b2636484168997132c20b44d789ae105a363c6c7082d1ade35b8416897f12fc20b41d783ae105a357c6af082d1b063608416906f0fa42ca44d389a6105a417c5a50d5a19ac5658666905b1d041dd48278a8a150404d8a32838f0cbc0e348238d620dfc1dd4821857a0ac4048481f857a1d52097c795043604bc4d9461d8f82187240dc7850c8624b4217448f87a2123c324842e902f0aec19d83b6837b0cbc0de481587d22f8a323c0ff13e509de2da8c8083d3290413b41898ace1764190866f0a16191c4bd88db14ea1a0430a87b907ae1fbc0c4824103e607a2323c93b12560cac2858646902707ec10c85a9189d204610c87369017001c00782e30cb603aa1b4c2d106d1117e0ec845e87fb0cb41fe480985920ff22d3c2b90b4d201e02d823a900b0efc3ab82f48e3f01dc38f805f07d520061bf874905bd1ffe10f8ab50fef1d5c39047d387a21f4a0f2c1e500011f862858a1304b910261f484088fbb17f434f47d98e120fda3ebc377061d1f06390805b0ead09863ab83ba84bf098412f861a8f7b0ec417c87408f63087c21646fb820602422fdcc190efd16ae3f884c3101a16ac37d42c1843a0242159c3e315920ea44a140858f1624cc042424f915e29f441041c785820ff40e382b2842b093c10a44ad801e092c14984ac809b17ec026479f8bf626b22c2c5fb0b0904c62fd8130858317ec16042cd8bf60b32020c5fb0081002e2fd800a866f17ec19b41c18bf607020c2c5fb03090ff62fd83fc8a8717ec2a1427d8bf609f21cac5fb07290e962fd83a48f3b17ec422472b8bf61caa3cdc5fb17291e562fd8bf28f1f17ec5dc471f8bf61c7a38ac5fb0e290cc62fd83308f1317ec4ba47818bf626da3bdc5fb146d1dae2fd88c28dc317ec37047698bf6235a227c5fb089d1d862fd8b2e8b4f17ec2d342258bf608923afc5fb145d0ace2fd82b28ebb17ec4df44218bf6108220cc5fb08311d5e2fd8adc8e9717ec4da43918bf60e423a1c5fb13fd0ae62fd82b886ef17ec1bb408f8bf6023a048c5fb01211d062fd8ad487ef0c7c1fb41818a3e06042a0473f8b6a11c4622464794ee1a0230ac6470c9a29d217dc4ff0b460f442e786150c8a192417d457b865a3142243c57b090d01062bd8040853715ec14d446398a6118a074c0e908c510b621684628e6f2d7c231407780ee118a396ca3508c50d461a88462824b049423141698af605a2395cb3308c51c8652e84628e3f2e74231471d96ce118a22bc45708c51c5660d84628e1f2da4231470b9162118a259c4b308c509ae13584628e03282c23146ff8af6251a37dc96508c51b8648a84628803100423145a78b4e118a369ca7908c51a4e4e984628d23312c231466b8f1e118a331cb4308c5089611284628c732adc231462d92c6118a110c22108c5087610e84628b1b163423142198432118a1f4c3e908c517fe2ff84628c0b181423146038c06118a10fc21f08c5023e2bd808e8b5316a423145ad8b5a118a2d7c5af08c516ae2d584628c5715ec3a546078af6181a113c57b044d16662cc84628b23164423145958b2a118a2c7c58f08c517f62fe846287df15ec1f745b98af616e21f6c57b07d9187648d84628b4b) (q (ReplayFast.packedGroup 6 0x4bc47e876711e504be137812f0a3623da03fc03f02061d0400a802f01fe0fc407781ff03f6106403f40ef802a00bc01f80ff0ca603ba137c6b9153e23ea03fc47500fe2b42130c9e50caa194c06880ee82df309c00a803f01fe05a66198880826f050401f81030e8203fc089837f05de08e409b812b0d9216cc23989f90aca05cc58c4137802a00bc060803f01fe0fc40f88225023216e43638653009a19540778651062e05cc2af8515025e23f41ab88f2825f04bc54f88f706ae23b2097c56f06ae23c2089c01502061d040f88225080a217c1da86c10d6e1b1c4848317121e2a7c488403f93661e5406d813f13661e5406d81390182089401f88f90226132c477812f05e208241af412f807e23e408984cb11de26cc3ca80db02722d8c48880c1044a04bc2468908825f1d5c163801513661e5406d8139005e04ac364855915a209bc0b78270822700fc4d9879501b604e41f8849309b500fe06d84d1007e135a06dc0150456016c3ab82f0807f26cc3ca82250272030401f82c90b66195409b823904120d7c43c403f96c6089417b8209007e239c036c43711e500fe06089c1044a00fc1af88fc807f08941f88015005e03440368501018200fc1f1851b1795034606d8c4301a2323a036c16910a500fe00a802f0f86201443c4015844a01b409782f90412085c1d88015027e04e4060811304c20eb401f8c4311f21c4c42484d70e5611ac3dc403f876204bc00a813f02260eb4130813901820be410b820900da08944f18769098e13045218c51122218744848bad06a625242f685a1109e1fd43fc850112561d9401f43ad931a25044684261825e0ec400a813905f2085c164823b0b660d22089c12f0762005409c80c1027e0be410482250226093c26b826106be2342138c07f087e106a130c015025e0ec409f811309ae22f2117c70907ed005617c812f002a016c1178260849f017c26a813e822708941d88015025e013418b806d0226093c02f89ed027e133c13883bb0592243447680391216196443f42718eae0eb42438908849f044c24b83b105f2082400a812f009a089412783fb06a61d5c1d6805b077e04fc11d80c109b616cc270827087f70ec417a424f849e0be21d8c2f9043600541d842f9802a04bc02688bb0e820eb417c424f802a194c097821b042e15f4127805502720ec608182ef0e920242127c113025e005448487d501fe0b241df8260822701b400a8225049e194c4f6811311e6235422d82fb07f6244c280879f10a5044e35c81131191093e097801507620eec1278756876304bc3a08103002a01341d682f1045e04e462d89b9092e15f41d884da825f22ac09744058d760eea1d8c05f02620eec3a0810313720ec2127c22500da244435c88d100be00540ec82c70e9208cc177813f02262472036c801002b01b4202821b042e117c00a86b1069100560368405042e086c22f8015088e221200ac06d080a085c10d845f002a1b1c1a44015802a19644c8401580da101410482170436117c3ca86650cc208941cd8015121e22bc0898b16802b01b42028209042e086c22f87950cca198433486bf069203041cd86c5002a262423d824f0a9a1dfa35fc06d080a082410b821b08be1e5433286610a36089430686b9169614e43fc87650e2a017c64186bb98b61d02330c225073623e462186b10d761d6c363884911fa23ec28286608ccb041c5fa876888bf1e5422f86fb027510163de82330767016c0eac75705bd03c6364890880db075402f806d0f7a08ca036c1d5123a263423d822509b2207445f84d500be04c4104821b042e0ecc07980ff020604b43ea8395012222e44848093080a03c401a891100e201cc355884f10c2243c28084070fc61fa43c589330f06126c22584890bd217bc03643b3842e0ec61a4813883ab07543ab83b100b608cc11d821705de19941df8349940e22020eac3490262089452188c304120bd4079810302661d0411d866511a2075448786bf0b7107563a0823b0b36199447c83e3010a1f8c1d983b5062e19e43e087bf0eea0754488867d0d6a1c6a3e0c7410476199427688f88693089426b84c10d6e1b2426586c111a223e4488890911de243c1f186690b4217b43e088c3041229141a448c38f7a0bc409982328f8308941a98757076225a402d8c628e5723dc4a688fc8e2b233c4a688d48c3b15f44774421923a314447c8a8b121d089610f872b044a1f0411942258f821cac30e821f044a022438a8721100a07ec1018a3f06fe108238ac7150b5a2202210c4210c121c3a45ec4cb11dd22ee119812f00b6098245ac1db0392024229bc1db08de105a252c2a7054a1baa233c33901a22c943a1838b071a0734252401581aa005220dc41b08ce15840d085368907135456f40f7890603dc24d48b18cb62132455c2b50f29225600e8894914f017c267814090bf1b240ee83ba8f131b043c4804c82570b2409586c9076d04ae364885e801b0cec1ae81ff1016085c4e0812b02060032338c67110cd229626b866687f711ec1f183fa9147087c49b464181621904220807e8ab31b242ac489d8d922e7a307c4530c1e2fc244dc5b508da104a005c50d020e002c5164899843a277a44ac5db0b9607cc3cc480581a603fc40247a981fe034463f814f0121036e06d80d10f51221e295887d897e12aa43dc3770619) (ReplayFast.packedGroup 6 0x1e41198209043e13b43dc892b1102122432c850b121d01e600a88ad007a207c4884073820e03ec00a88ad007a244440f865b00aa080407781c10466036c10f85b90eaa01cc12b86570695014e0838015115a00f4488800301fe191c63080530eaa3144104821f0382076c427807911a2033427686570f72025448740cd8006125c00a88ad007a2444630821f020e1d540ed88d101fe0af402d88ef09b604f4060802c80f30054456807903fe00a203cc015115a00f448886470eaa041c056807901fe014c0e0884f03b6016c4cc88ef0a02000c23d8c510636125c630821f13aa02cc12c881d117e0e5448485670fa2243c210866f019a0bfc4ad82d7000101e6001849718c2087c1f782bd00b6102c2088137045a01e2083c0fb002a22b401e8911020e03fc3aa805b0272034c01440fb802a22b401e89110a2e03ea083c7d5020e1f541008055002a22b401e89110eaa27e415e812107e600dc199865b02c1048600a80291159041e00a88ad007a24443aa8015115a0af4039820d15a2100c01b802881f7003c10b89f90ea901b60c780be805b1d9c1af81f118c500a600180fb133a21dc0a7810700b6076c016812103aa0504014806d0182082410f886506be21c2090c0fb09ae2202036c05b010e048441081db01fe00a43e3821f041a01cc03680b0805b03ec08381db00b6021c0a7899d007a2214001887708f6125c0ad887f0e3e1d7c23983ef0ace02c4016873f10e2167c1f1803f02d204e4079849d05661e442e287650c7905a600180c1025a00ac1af89c10f8e0824630403f83b6016c0588141007e05c42b2415b800603ec4ce8877020e076c02d814f1102135c32888650282220c635858710e1053e01e888501f61abc440406d88de01b209ac21703de10ac14d41078eaa002a081c05f09aa11da07dc01f110100a608180ff00b6248c09087c6803f194c00f810310ee22040148885029e015407d82ef07221e7443f813510e213642db8c070a86050207dc14f00aa21dc4408029110a007c08180f3020e087c20085ad180e03ea083c00310ee125c1f7815b10e20f8c56481070f2221fc3b289bd0f39041e1e885670b3a0bec22d810682b713642db82df08221a1c5eb414f803e03fc3e382170206220443b8029110a1d5402d879d10fe000c3b78497026a21c426c89ed0b6e10cc34c83ef024904d617d881881f7007c07f876f0f8e03ec0e682de81f703ec179410791062f642f386a881f701540a08877003e03cc104821f1102000c26c887107c60e1206cc51512d5007e17a82f70436085c00f80fb01b2187c4f9800a81b320fc0b4846901b202440a787c681f7007c17b82170436000c24b801501f620fc0b481c1070e0e4409d81390b26017c26d40fb8c3e27cc0b7401f85ee087c2b3801e81ab1b740668792805f05240a28796803f0bdc10b800b072205a401788770a02000c23d805b13e621a410f849707de200c436811905ca220406a887107c61944441866f0a4a038c4ad8a8909e61f8c00f82d70f162b2416c851d01f5038e386852481ab136454085b710a204f2017c2f7042e002c1c8805b01aa1f1c071802e81ab002c1c8805b01aa00be09e84d11101002e01e8884800704c401784c50bd604c401784c70016000c52b821b02b6034c44040038262041c01784c713821f540988107096a01540058515026200bc26381e90006041c4e0803d122227cc1c88c51175a213c142866f09e500be0988a53026200bc08389c107922bc40ec8575026a1bb451f821f07da002c001803d110227b434d8884805f04c4529800b03b21d2c0988575026a00bc11d80e116de22020ecc00b0262041c09f805f00b628fc10d821f03b202420f4c00b0262041c2608a3f0436087c0ea8a2d0122093c0ecc1a107da2c2a0eac05b03b604fa005ca430261000e00a813103aa005409881071382002c3e781d91486000c10f83ed14a5076602a850d03b200bc52180150e96320c456400b826200540838b2703d2017c262800b095e1a6c4f688ac83d300540988a57043e0fb40ea8a5283b3041c4e0801503b21f3c52b8b270aea086c10f84c507da056a0ecc015020e015409e81d5898e22b20b0c07907b5056e2ba84c1020e1ea405f860b033213c40b089f302b505be2cb888482d320fc1c38c7e826f00141ee8c5d07bd01e620e843900f207a2099c59d0ace173c33785b10ae100de0708073006d04c645488f8825f0fac31640ef856227ba076c29b0d4d036e02a80ec80db11cc2dc403f9632159200ac06d01b600fc438806d01b600fc00a88051125036e00a822500be16142db865309b20fbc34340d18eae0dfc1778ab50fbe2442036c01500da05a203fc795027101b64028880807f00fc08389b301b627043ca813f0272131c1a4403f802a00fc07f8169007e040c03f8131026603bc11287411046135c26880f3002a07c4068806d02270f8c56483a90aa503be3a086c50f3a0bbc1dd40d1807e03fc00a897310f101fe1d9807f03b2075203fc03f02061d041f88015044a0504017807f0eae02441da811313620b6c0b785b910461dbc06880ee80ff00540a0802f007e040c3a080ff07e208940b7807f0faa16e44f2407f826e05bc00a8141005e030401f81030e8203fc0f882250232208c130822d126e314403f80df01ba1dac06881f911c6))) (q (ReplayFast.packedGroup 6 0x6a207dc7e90f061fbc3918a87109e03240d88b5281df00b4440801d0cb2243c5b18005107623e459880ef06ba3144430866f006e1c5c17f87e903e21e0c32d8a8711de097442740ef88f227ca068c6b701a1035e36480d18d960eea066c0af121102d625b84aa815f322461c40ab876a0dcc628400d801a2202053caeb109d02561b7844480f30d4c1bf8949122101de35b86c912222a7c484400d8ae600b40068c3314ae23e40ff886103e200745b28911126e0bcc17b8c510eae03cc01b811311a22ad40688909153e01ce487833f0f1100360168b651222009c00282350cb208cc2cd890f0cd2003432d88ef00e60d741718a8710c20c5c42782f3083e1d5c02e88d080e7196c42d802501d6295c59b400d805a009c00e8005000e08cc32c890f046a2d94425893700c23144052809d001a21841908073067a213c43088d1121e2444334859b083e15ca039c8d10cb2243c4058bcf0cb616e436481af11dd00360078659067600345e7827b0c5e0572013c0051076009c00e87d100e624443a0837d0ede0b1c15a8a310faa005c48782bb10c20b241518b63121216742ea837d103a22fc079810f033e065c47c80ed0d461fcc35b8c510cde0c842228b8b14de0bfc3f185ef0bd2118422c81f30f1628cc2404073921e0b2448482a3196d00fe2228c50805b0014013883a803b001441d801d004f22b400d86cc803b009c00e88d0804f087c2d7872106fa1d5c3a08ab2803b1b0c002883b11de0074013886111463144440872106fe244433a8037005a0304064884f0fa22a1c08e890e806f0c84038402d910200b43d787e918720a12016c3d10b46174c63387830cb21fa461c890e804f1fdc30680270b5e234415d821f1076022449182f705e60dfc0168a570faa27e40fc8b1d014a027405481ef0c12166425484a7006e09b405386850bc614e421e855c806f18340c5827b109e0c5c1a183af121e1c6c2e38416805b087c59b835d1101009e15d821f048e08e452b82f30eae01741f58594803b24242d4821f110213243af82351866295c00e88ad007a244403b818507d500762d487ff025d00160028909003a087c2d48078803b00dc00a88ad000a242401e89110006125c1f7801d11a2017c2da8079043600b456285b50ebe0e540488027135100b60028909003a23442da80790436000c24b83ef002a22b401e8911158a0e9432d875f012230cc10184710e7e03fc4b0863b05e9007601b8005003a2424001849710c20054456803d1222207445f83f107c600fc104821b09da1ee43df87ad0eea2ac44408ac50ebe024432d805b11de136c01684a30aa602d444a403f802a22b401e891118c20014484875500b601cc215401d9212000c24b83ef002a22b401e8911153200d4468801d0eaa0bdc02d82cb08e603cc215803f03e2132c08988ee80f30054456803d122225143aa40358b6a040a00ec2090006218400a88ad007a244440e88bf07c613b43dc87bf12561eb43ba8755059611cc01f84cb11de11ec25183d1149a154c22885db0b96122405a801d03e613943cc402788e2009a002c015115a00f44888035000a191c0394005806e00544568c51006a00f448880030eaa016c03c80ff18c20bd410f8353001e03fc5d6884f18c20824059800510c20c640f882a9103a22fc2e9859d040e281c09c81a303b60eac3a6874f0ea224cc38387310f5a1e9c2258267074213e42f480690f3101e600a88ad006a01ce6198028806b00dc00a88ad007a24440018497006a10940668073043e10b463083eb00f21f52039c003092e0fbc4308015115a033404a847b007a24443aa805b0c1a174c2b3859d00e6220406b89c106b602bc05580c1025a102c1e589ba81571d541ad80ab042e016c0438003092e120c32c81ef026a158c147869f084614ca06bc0cd002a22b401e89110faa281c22182e30cb20d32066c015115a00f4488864718b2142203cc71d03cd00d600a88ad007a244401a875480e7234430685b90ba630fc2514035802a22b401a803710c2174c154802900aa1a4c2cd821f000e0054456803d1222000c24b8a070cb20b8c284890f062e1c3c628866f0bce2e2a038c7d1121d00d60018497006e00d403c8095090a136c0398055002a22b40388140812b005445688ef0cb600a203cc1db006e00d446880550c1a00544568079028204e426580f311de00a400186590e360aca03cc01500e222b201ac055002a22b401e89110006125c3d883ef006a13543aa81db0eb2014e0188140806b0054456803d12221d5400a88ad0006125c3d883ef00aa218415485d30ace167402988ef00e601e401a807181c200a201ac07300aa001c002860d002a22b401e8911027200d403880a104660bbc440865905c60d342b180d680f311ec1e580310ae204e43d587b30f5e03cc3c586ef0f9a126c244853b0c4101ce2ce8567002a22b402a800710c20aa4306803d1222073404f8881140e196401a82e3121e0d342b183cb113e26aa029c4cf07b2303c2e8403781f6014c3ea820100e617c448480fb0faa080403987b1002a22b401e89110eaa220432c83f3006e243c18b8333079604cc628407391a2080402a8015115a00f4488800300f201cc4f9850907121d540798209043e08343d085b90a2a1a8c3148b3480f3041c07781c1109e000c477847b07a2) (q (ReplayFast.packedGroup 6 0x2bca03acc85003e0fc403a85150a5614bc43c83eb04fa11ec335847303b62c4c2b2878d09ea308a03ac6a307161d0c45a843480af007c01e8885001632141e8828507e20bec27f887f009e00dc28a87dd0d3e167c1f685670bce12ac43c83e308f630942bf404f850a321417d887f09fe00f4442800b07a219444348c5f01c611ec43c85b3177500de3288285190a00f4442803708a60bec43f84ff00160f4402788250f4625ac2a0883f0346015c02085d9108620ba02bc2930672119c3e3833700f6045a027c317065231ac19b883f058a01d40e6829308ce02c402787c6806f13fc1e8811910da112429e8b89177e0ca463587a30c8a11fc23e883f125624ec068829308ce292438887c7002e033a005cc85050a002c35782fb10fd002e36286ad001621aa00fc8710b6e00dc435803d110a026c3578c85003620a402b801f10cd014e2088433081e02b40294057850a00dc435803d110a026c356887f0b9e321435784ff003620a443882e500be015c34180af0fd21fb43c187a7021a033408888790df22ebc385411188f612242a283cb0445043602f800f1072043443c80c1152903360d181b702820e1c41f4057850a194401b886b007a221418b8bed18d6015c124838b061902be2ce856700be173c34187e90f5e32842b881f1079608ec3f282a308a629b202bc03710d6321400d8829050a194401e888510e2231c194883f0382119c14983870f8e015c0a04037984e00da051c6d906d900de43f839b10e2026c35889930d8e221433480a3170e194c43b84ff0b9e19ec3f185ab006e21e2051c09b0d6222141cd89930cd21b1c43f85ed190a13fc2e7867b0fc61fc44068ba710f1026e2b68870812b12fc047c08102220a1464282fb10fe1b141f882c9181a16cc04086e113d2023c3a4844e81030a1464282fb10fe028c14288850cd2321417d887f0b660b2436284ff07a22eec43c847b0072146c244831717ee1e0c3d28ae28077173c33786790736159c2ce809501020f0438b87e30fd624cc3f88771110a17b43478b5500760dac028408182be025441f804106820aec04085cf0cde026c3f1867b09fe0b9a04dc8850bda1fc4091809a81031b1c040409b910a0e3c33840958b3a159c2e7866f064222142f680950c6e0a5c0578ba510060a241b3836b03e6026c0668210825b2364427412b8ace0f441e9852082430d9c04a411d8a321a32089c26b1955043e1558a26820f003444740ff858e0dda07dc32d10c503e6278819b0a6503be51980f881db039445340d1850e19ec2eb8772819b1cbc37540b38bfa1a9a055c7410462055a028c61b00a21862053c2d50e4902060eb83bc80f31b241dc83b703960ae203bc5a90c7d01ce364883c80a3026c156404d8b5e20e2020c8cb10c100de23d851b0cc500b6034806705a208ba013c35306ce15ec1da401d803a0c1c27484eb060500763a387450e4e1f8c2738680801b0074013802d001a086c440808112220144365804103e207fc115822d040600dc0268072806f220402081ff10c200b4006821b00a21b2c0138317006e02aa026c077153e0eec02689090eae0cf42398640808300b4006805101022444440821704120074002883b0cb2243c03c88f90082314408980a702560332053c659121e044c03c88f90ed2021c488865b11de0cec19e8861109e2e0c3f487af015e17644848943074a234203cc9110cb2243c334865b11de11ec03c8317067a029a03cc9110cb2243c334865b11de04ac171871b0fc20b4a028c081122222040068217005a0074002805111f2196448780790cb623bc01c8317022632f462840798cb2243c47c83ef041207c40ff822b045a21842ec818311a2196c26f868680a301c404089110082314433a8881005a1da4049801d001a085c10480051076207445f805103e207fc619886101662c9c01b89cf0ace17641a987e30fd21fc438387af168e2ab434785770a3217d42f986eb0f2e0f5436e40518ed2021c32d811311de13fc57f87e30fe201443ea82af06a601e455689090a2a0e941f6860a80a3044c27f8aff0fda1e9c3f487830fc61fc449987450cea024c40e88bf00a222e407d859b01820b4c5868c03029a1934324842902fa22cc2c04041910200b43b4800d0436009c00e800506e60cb43c08b270cb619641da8c33013e0102040c881001a085c10d8209005a009c00e800510761a241bf865901a2243c08380ed01de125c59382af1866014445c865b0b3623bc08786b50d2e242407f8c51065a1e0404085dc81ff044c07f852482270c5c1918262821f0dfc32c890f0cb623bc40e8817076e1d84430832d109e3144064818881df041c0768515010e00b44408b6301e6009c006821b06fe034400e86590412001447c8cbb166214cc2ee835d0846290407789090d6a05ec3d0856911a1041e016888106fe19644878027001a086c0688b63000a20ec048879b0322065c47c83b50bba196c18b833d18a223bc427866f04c903b6016837f0b86021c0168881003a0dfc32c890f004e003410d80d10d12085c002883b121203b40778497164e0abc37f8c331172166c083831705c62a34169832318a1041e487865b11de242407f852518a2040e196830c81ff13fc45f87e30fde1fa43f689330e461e0c3d380fb01820b4c1d181b118062e341468917030e) (ReplayFast.packedGroup 6 0x1c00787fb030e026c11082050626055442b80a10121015e059865902b6243c0ec812d00ea030407288ef02c622b440980d700ae02bc0f488d0815f142c52487850f0624b43f48943144a1714057416381661964487815b03b204b403a80e511de142c0608005111e207445f803d065213bc0f4814f102223441f6816318a20b44337827b0fa60f9447c41638ff6061c09a81a90626171403181431286058c39187b483230d4c1aa8c510ff6072a03ac0b302b607640968659121e0b8c09b87fb0cb6088c4568c5111de13bc002888f03d201d440840b383d2281c05981d5115902ce32c890f007a13bc5038005111e07e409f814f025a0b8c32d87fb11de314403a873708c616a410e83eb0322036c02d87d50122040429880bf033202ca03ac50b007a13bc468881d117e0fb42cf827b04da0f9403a88f884f7167c2b3866f07a2142c19481b70a4a210c4f889db0fc61fb42e485d70e8a24cc3d38773140a09fc22e81450dcd09e6628866f09b2247423d8275000a223a13ac2d10e4d033e067846484e713fc14242718642314203cc32d00f109be0c7818514820432136c00b04d3183436482231531099e54786ca84cb23e41bd88d084c70904122879884c308640f742598016088a12bc8b509821e3a12ac1dd077900be1828c6d047e00ba111c03d115902161f18084829319bc3a387e9060a0c1c340823f02920514111425390ea13ba0dcc4ff037107460e8812c849b096c28f861684971b1c432424987d22102123c05b01c625f20c6c5ad0b1d01460c6805081bf037c09642318e6a1eda0ebc1d70259087e2da825480f31b2410f8078845f0c9c566422d8b5e017c02684090eb903860708c0a844f19dc3f340138d92004a112c5d9026d082e10587028297052c38c870484471b9c36f421f86ee077c166421b8656107a10bc32d101105be418801b1191020e0418238806312540188be0818f11fc063848a82570f5c09540a1826a02840b7407588f6159c1e880750e7102be09a8c50808302bc020409b8136010204ac095008102ae12c80aa81b7036c020421184d20102106c2990081081e1f98040840b12b40204201904201020ffc817008106f60de804082af09640ab41fd95ca01020fcc611008107a6372804083cf081402041d9897601020eac35d0081072e59080408133096404c41c7940601020e0c259176d06be3fe804083532af4020419f84b22afa0cdca110081065e4e1804083232764020418f933601020c5c24d0081062612c85e4830f092c0204185857601020c1c259059d05ee12c825282df09e4020416984ea01020b0c259069d05762f0804082b707f4020414f857e010209fc1ff008104f61a38040826f0cec02040ff865a0ff407f8862826b0f34020412f8f8a1a02091c8971211045e1a8804082271eec4a64111846608d402f85b8821b09cc02040f790ba0c22071c13f0172050206bc1dd01a3227402040cf8dce1df2066c64f093100ee236803a818b03d461683e681630d9c34a40af86a60d9c1db832f18a1026e55c87d4812b0cbc10282e3040a0f3413d802b0fa9004e23687d8802319a42ec86808013004c00480110791023e41a801b11cd002e32a800a81072794113404f86561e1a01dc8b5082d00de005888080530b441b38a1a803f13fc33d400b801622141428c85005220a401b8871003e130c66184d2806f00a4213800b110a00f443580370d8e3214014882907a20fc414286691006173c1ba883f066221a401d81130b5a199c04a853510f2165402780f504121cf4226408187a219a42e78af30cf619245bf40378016221401e808110d500a60058885007a00a4435400b873a20a4005839d1052020c26b8651006d020e43884d9003d00de173803710fe0bec441407587c61e2c4998bab08a100a6005802909b2023c438404f87a211ec49587ad149a122437b842f0196031428383c4806f00dc005839d105100de6608c8500ea21c401b886b01361214041804f00ea00dc435849709ba0b244f480d6810701d4438803710d6023c26b404f990a00dc435837f10ce0de443482d10cde01d4438804f0106026e04a8878810711ec1e340758d5a0d82027c6ad0b4a27a434885a70dc100de356808300ea00dc1f5866a806f1ab403a8871010621e42b383e30b3e0e741428c85105211ec1e884d7009e13fc01b85fb091101d626683f500e9020e25c84c700eb21dc00d882880af0b0c020402989ae002a00cc32f0081002e0058019005221aa00cc0150017007c4338285190a002c435808f0d8e199c00c85ad10fe173c0ee86c707e20fb44a187ab0f5e1fa402b86690cde221462883790d460eec297874080af159c2e786c700ae21a4168895308f621e4443803a80af071c1988041107e0cac4cf401990ce002c435801f011e1b1c606400b803e32141e882850ca200f4442800b003221a462f8057181a21fa02bc1330b5a199a00cc057003e00f4442800b190a0f44142865100ea21fc041887900f6006427a850b0a2a157c0e8883e810700f4442801f07e214ac2c48886803301ec285883f03a201ec285883f0a0e13ec27a85cf0b460f44401856508a6006452680c10106010463582a90c4229bc3e586430f5a10ba00cc5cf0b461dfc3c2878b0e5224b407b83ff085e15e400c83c480f711ec1e884891036)))) (q (q (ReplayFast.packedGroup 6 0x173c432816f04d6168c1e8894302661eac0428c50852300cc00d829081bf001401b403b81be229a01ac46d006a0fbc01d82bd03c10a8615082d780ea034416b828285d716a40f3858e85cf0acc17584a2854301d406882830542143c1c9819d049d0b7e0e880dd09050b661168a98809711ec2ec83d10096236a01dc08d00750b5e150829f842202420bac21f02e9099e0fc8266838b00242ad403b84f600ea042c1c5053e0bcc079820901090b560a88740859f0b240184127835a0ab40e783b9077a083415c4047808e049a166c1d307690b2e3eb815101210b160ef8bcc85830b1c134429f838a0bd20c4c26903110a76260827b074d0a1e06e82e284ff079c143406b88aa01aa136c36306ca30ac3c942538246168c468422383ce09fa0c4c1e7035a09fa0a7c153061d034603a8286816b01d405a40a18016183406d801b1159002600486230c4e228421e85bf006e028411a829f05860624005800502961b2c06840098016002444040a1831204fa004c0a1001210f445081890009028600482c3087a2284005814b0d920b2405086cb0aaa18fc1608189053a07fa050c8a103120342004c2c3087a22840058423001222040a586c905920b14018c1d7055a0ef2004c43d0846228401b8009058a0742004c43d08460b0c0188009014218bc318803704a6228400582cb082e10f42e2822311a201d40a7865b11f204ec01980f30565094e450825300ad09a6106820701210286211843d1142028402b8253006d0286136800b01421524134414f8cb6144c06e40a18142002c31f875f029e0b2e2a3826984460a1a0a7c417044609ea018c00b0b6a07240a5814f006107262da846d0d92262a018c4d500be120c018889a8297052c41d40a1839202820a7c1c90aae02862aa88548013002c1348009084610f4450800b0142053c319855504460ef44408253858a0ab20a7c5a9001618fc1648222814316a4143827f0a92068442a40098b5210f400488a1087a06240a785a90016028411a821d04461b2c06888808143002c09f8880801302841298008858b196c28942c380160032160c5b503120754550818e857f243c47c80db0cd2192a138c271121d0026004858e857b17fc2c68ab5012101ae2ed850300d60f3c218417d86ce1d143f8817d00521c241c782450db217da15dc1cf07790ad626283ee80a317b43f187eb12661fc43b8820f1696014446042758cb600da062c47b04ea15ac06242b180ea21f20f0c75f188d05d60f4827e82bf057c0f0416182be0582075c15f01d501f60af807c82b3057c0ac412d82ea04b20bcc179025905de0bb812c8387070c096417182e204b2073c0e70259059e0b3812c82db05b4096417382e604b20e9c1d3025907360e6812c839f073c09642af868a04b2156c33d0259037606e812c82d705ac096415182a204b20a9c15302590a66344853885271a241cc428f8d121822144c6a709dd0a1e34f84ee85071a8c277427f8d4213ba13ec6a509dd09ee29784ee84c31adc277422d8d5e13ba110c60309dd087e1c584ee84230e34277420d870613ba103c38109dd081629884ee8403181427741fd86f213ba0fcc37f09dd07a630084ee83cf17f427741e58d3213ba0ecc69d09dd072e34b84ee838b0e2427741ad8d6a13ba0d4c6ab09dd066635884ee805f0c7c0174149864205220c8c6130c1d025632a8094803b19b400e402d863e00b2055c0ab0309045e18d811681671404059403b89aa00ea099c31d0265008609f802083170b2c10f4073859201ca0c3c4d50a6d058e2d4889882b71d2c10641558016177a084c2830211052e1fc814a800b1954002414b91ca22b209ec5af154904d600588d0822f0d640e2410d80162072074c52909dd036e37a883a81af002c45f40d398660b8a059c0c903620592057c3350259028635984ee81372f0433e40758a5613ba02bc2c90d92095202ac17d02960c1a029c2d1005a06b436a4021826e0614086401790de003e0028036800f23e402683e90b5e281c02f898d08ae315c029822d05823012002c005111e207445f8057121219644878007001e0c5c09e81370ff604b44568c5106aa0b4433785cf02660bfc38b843b00421f8c0a387450b160002007c00f01a607f2007c659121e081c32d88ef000a223c00380571212207445f81e70faa076417181e3025a030438d850b0b3a159c00b86830fc61fa449987830f5e148c64d848f0ae20084290836918a2061c10281cb001e0c4c211815510ae31bc3038397042204d200bc90f06520c8c4568c51001f08140c288570269001e0038a07001e0c5c0fe400f800e281c0ea8679000e281c02b8909000a223c11188ad09de196c477871b03f204fc08b812d18a2142c1688355001e10ec3ea8143017e040407e88f901d20804048807b00b623442d7823a801f001444783550cde005c02b8007140e242440e88bf17061f8c3f787450ea628141828147001e23440f28104801f01542d780db054608041d58c57036e1352003c15b03b204b432c890f00ae001c62883230cde001444782d10cb623bc38d850b0d021f8c3a2800f026e22b40c88305047a0982007c15b05c6030432c890f02b607640968057000e3144191866f0cb623bc285871b0d021fa43c189090f5e123c468826102b6015c003818b148210b2003c15b0cb2) (q (ReplayFast.packedGroup 6 0xdc03b800f000606dc06b810d0016041c450890f0a0a176402d87e30e8a1fbc391809b18a2017c09185b50ea60264006808f056e1d7c00d809718ae18ac2628315101e1dec09c408f8016003409185b500be01b4047409b864a19bc4ed82d106aa0c145028117054a0a9c120814701aa129204cc90f0a0a00340838325036e0304503828d03f627940a182370546086431589db0756272c6284097833a064c09c409388260ad4206401b8b6a017c00d823701fa30ca047c5010b6a017c006827701060b6c6198089011a07a40af81e104fa038c09c84530a2a26340798b2d0a7d01b65078082803701dc02f85b5047208dc3af82db186601b40ab400f9142003c091800b1102006c05088b08037000c03b800f0016220432d8aab0016035c086890f020e220406e8327024600cc27f822f0fc61fa43f6873b0e8a1e0c3d3801b015e31441aa82d10cde0c1411f8245011e04d402f85b50126276c151823b1866025c47c83ad17a5025e52a83d3104d024e62882d106aa068c0df81ab028204e437583ad04f203cc397856702120bb2047c32709fe08bc3f1874505a219bc1aa83050482176421d87e90f060f4452481b913e202dc0fa825b0db606ac4ed401b8016243c27f822f0fc61cec083888101ba0c9c2ec812305c607c4619801718a20d54168866f087606e40a18135017e017c2da80f301fa1d7c11c820905d9005e06e82e3186607ec04c8153061e0c4c108821f02f6024420e81cd0a220212007c037001e00dc32d8037155600cc00d8625006600dc55580770552174c00180dd011e024c0578c5106aa0b4432a890f103a005c27f82fb0cde1f8c3f489db11a21cec3a281a3037e06ac02f8305028204e411f8241075a03cc375827905da1cbc2b38212812701dc555803701ba023c01982a90ba6000c17181f1040607ec0498c5106aa0b4432a890f09fe19bc21d89db0e66050c0d180630259024e17181f1050a025c5f581530fde08c4189408f864e0a1203dc17f0a3a287203bcaab000a006c13a803280b714144d040438d0625ec3f4864314e1000e4508003009500d6064850b07a204ba001c043000600d413082828087000c1a981fd041a09a43a08043012631440058107103a22fc13082c5062e016c44081370ae601d62ec82d10cde032428581490d021e0c3f18745060a0914368802e80b7098401888808087000c0fe8c510cde09a40ef820d0e8200d4005800d04c220ec12a8187062e234402188f9048e132c477847b07a2016c2858037044a041202dc003041a1d041308031006d010e0018035001609a4130818711a208343a08255062e016c0fe8c510cde081c2608257038a211406081230e3613d40b986810fd21e0c3d7848f0c3a23bc4f280e5016a0584021819a806b00d4001827b0e8201d41308077076e0eec18b81d7001623e444081ff065a1764628866f0c9615ca03bc03504f601d4001874104c207f41348c510cde01dc162813100f622040188ca90ae501ee329803319520ab401b4077800609a413082c5026e00da01ac27b0006098401a882d03ba0e7a01ac00304f600d400285d900ea09840fe826903b23144190866f058a01dc41d88351056194c125883310620fac173818c80ef077c04d82470996135c47788f911a211ec1e881050a160ab432e403584c207e4133882c800b00dc32a80051075003e32a8106800709d44508aab0066000c00d839e800700cc0078035098201d424b800302662aac487803700ee2344003805f05be01ec09182d9038a0a8203dc50b0ace0c9c2ec82a90b3a0a5453687e30fde1fa43f589330ea61ebc3b8857106020f4c2f3819105120f841a98583075606cc0d3828a80ef125c00184c100ea0fc403b812305b20714068828305ae07a40f381db072501de03a84c107a20c9c2ec8af102660aa42d1807b030601da03dc353055230cc19384c1011e142c14a87ef0fd21d4c3c187af0756123c0d180c100f5023e61984c103a2037403dc0e104ae31bc3ea40779716190c4d54035858600d4025c00b121d00d6555832700f6048c00582d9111e00dc03b850b009600d409a404b91f20fc402580cd07d6166c2cf827b01d2079c396875f183d01de47c847b0bb2074406e848311a20fac0478077019a13d42b0845304ca09fa066c04b0b3e09fa03bc51504f6152c2a3875f010a3144168866f00ee159c1f180cc80ef079c03b41058e1a1a02047c13b01e60acc175407b95560c9c2ec82a9006e195447c888f08f6023c285822f00f61f8c3f787e911a21e2c49987530f5e017c0828177034622d41d5835303d6166c50c828883d708bc3f587710602060e2f3828882ef017c26a86550c1a176424180e30136281c4be8c33011a060c119823b041208642cd87db0ace112c0c88a6c820b017c26a851504f6026c0d1854f07560ba425083e10822102c2cd86bd0b5d026e02f84d517ba093a047c47b0caa207430683270bb2074406e848311a2094c1e8804b06e227c427a8507010a3144168866f06aa10ec082809b016e07d41e24085815e0b8c0bb81531865003e5558085001e00cc00d883b045a12fc0478666801f2aac0428133001d076e1f6829c838b076c21a416f88da071441e4133845a2294047cb6f05610216019801b010a08b4007883a810b00cc06f808f0522006c0f5800d01b6) (ReplayFast.packedGroup 6 0x48c0058107001600dc2b9800b006e000401e8aab1142012c001832b0a0a19a433f87e3000a204c50387e90f06176408680d7090a00e4003813503720f4408280c703e207d432682e302fa15ea002c2c90bb2002c2b98001001600e442188f9075a23442da805f04ee27946198a0717a5000e000803d155600dc15681cf01ba0b8c0f88285000219a42ec800b002a0b2432d8a65020e009c477801f03721f8c46887f10b6a017c4fb806d000d0006002800f002e00dc09b8655050a19e4001865b030a075400d88ef018206b427f89090e3624f43d181bb000206c4367802f18a207f40e380bb035e0254045885702b100be27f893d0f46300c191866f144a2e8c258864b0fde0f5c39181a50166149c37e806e8003195417d88d109fe030440e88bf05020b4c62881e30cde19ec5c98b290fd20f5c23d847f0f5e23e40008ca10099001600b8004803704fc0c2813703fe0ef40fe826902b6027c05280210b8209ba00bc8a1006e006c00180430246005c01785d30caa243c41d832b080e171c3f787e90fda234437987830f4e16bc2b9803f8b8e23440d885050192260c12e8c2f0922114c47c851507960fa43808047081900be00b8043024600dc00788a1007e0664083890f0ae6000c20387e90f06003c00a80370036121417d802f11a23144003805f03fa0cb4187849708f6203c07c8a7d05120304100807e807f005c0218123006e003c450865501fe041c4878c510ae600be00184070fda1e9c3f487830fc61e2c3a282d10cde141440e88bf006e006c24282fb11a2001c23d81b5082a089c0778363005d005e0218123006e003c450801b000601dc0cc8107121e196c47782fb11a216bc00b883b00b61b4c2c788f907c211ec08f89190a2a1e34144893b03fa00fa02dc0770332196c477890f02460bec46885af020e207445f8201044207940e5807b18a209c433784450fc61fa43c5805b0b5e0ab402683e905a6034c17184b50b2a042c11482cd012101ee03b8199055a040c0a781c10ce60b2a02dc8f9018a2a2200bc00f006e01dc0cc88a1121e010c0918003055a196c47782fb11a2041c00d81cf01ba0a1c00b805f01a604e462880ab01e61114168813d076a1f8c1048353093d010e01b800f003606b40f385a9059218fc0c480ad01520ef416e823a8037228401b805b001e000c03d85670246174c2ce80430106066445f881d1076243c20387e30fd224cc3c187af194215c40f9801b0ae5020e04180430c4a0c7c32a81b10b3a174c2b388bf103a243c08384070a0a19bc16887e30fde1fac17f89330e461dc40f981f5041e030c087826d0db210ec0a2870480870ab403b8199117e207448781070cb623bc27f804318a207f4187815102a61d0406981670769010e2ce85d30ace0c84222866f05a2010c3f182ff12a624cc0f9812a80ef0ab403b82c70e8209a40e183b880f7003c0d6803700f6020e62881fd01f501ee450800b121e000c0078037035a0b2403b805b0c1a036c08385670ae60cac28281b10bb219bc34087ef0e46030c3f687a70fd21e0c3f1810d01ae032401a85cd14d602cc27e81a5026a0f5c033807b04c601d42f385bd06c61e5a03dc2c9035a16d40c5863f04d2114c527827c80ef0ab41db83bd03a609a2035c2ad050d016e001800f00b600dc450807b0246005403b808300d6066448782fb0ae501ae22d859d0ba6159c07f8c5105a202344d2868b05f619bc2038505109a0bfc5378ba512b61f8c3f5865303e607d412d85e907861d14035881d01ed02360e782ad07720b041de40838caa234203dc00b035a049c10b8135121e0cac2828c510bb219bc34087e90f5e250c4584077820e222c448865305f6223202dc077024616742e98003001e016c03d80150ace223c45f881d006e1f4448784070fc61fa449987af193615c40f881f30cb623bc095836918a207f4081832d053618ac187811105121d0410280f880ef003c02f8015059216d4036800f035a0b241db827705ba00da02dc077002a017c0e7805b024601ec4878037055a03b400b828704e2197c628407b833227b203bc1cf03520abc1dc82c10575016e16481ad0b6a01b41dd404781e6011a007c00f1555006e0958a16801f00dc0078077064a000c450801b00b6174c15486550c1a094c468890f08b6305a02dc00b001a052c005890f020e04d408680d7024622c42ec805b0fda1e9c3f487af0fde1c8c3f187450a0a06dc1e889430136252c45b85a903ce314428a81f10512084410f8806803700dc00d8655020e0bf441d401b806e22c403b801b0552000c2e9860d114200dc0078325036e1954487856300b61fbc3f687530f4e0eac1a980d90505006e01b88b1000601dc450800b121e1764007805b0fda1e9c3f487830fde1c8c3a987e30f161d142828107024616d408680d700be0fc401b8325036e121404c809b18a2006c04181e7000e11ec4b586e900f6105428a828906a60eac0d982a5019d020e09185b500be020c3af863518ae024c0fb898c8107002c00681230b6a017c13b8239010601b4619862b0112023418a815f017a04e200dc03700ee003c00181b701ae043400581071142243c28285d900b61f8c3a287ef0e46026c628805f024616d43a98099001a023c00d82e3186605d4041875f0116055a047c1e70446058c0c5829e8037))) (q (q (ReplayFast.packedGroup 5 0xd9c0298075005a07d41eb80490dc500462d781dd09aa017c07080e30faa30cc423400f800219a400187170fc61fc42b382ff052e230405381f303ea0aac0514007820e23bc03880010cd2000c002832b0e2e1fb43d387e90f061fbc379881d117e174c01c80110b5e00fc440800710750016000803d1556001412586c3000200f45558037055a00140eb828500061834083800d05be20ec00485af001e3144009801501a6054c05f8115061d005616982e10432049410a8251051d004e2d784bd07d2205441b82e304561a1a007c001000619a422283670fc61cec3f8868f0bce1644369820911f203d42264009800200f455582ad000619a40908c5100121fc44608353004e0b5418740098006167400085ed0ba61eac3e487e30011001600580048013328412f8a20800b003c000803d1556002432d8004801f000401e8aab006e0ab400185d3050a19a4477801f0fda1e9c3f487830fc61fc43c5860d0cf20a6440e88bf020e00442d780131076046c47c83e9009a0b4c17185950da608a42f3800f071e3142009c001007a2aac15681cf01ba01ac15d80ab01a5004600087eb0ee21fa43d787e30fe224cc00186690ba617b42b3859d19422d2c107861b0c32047412640099076073c01d400580061db40004003824600dc0058573000604d40028001050a19a42ec8009065600d2001c00b0d9a000c23680150d92001408c800b00020a1433485d90cf200dc004832b0a160afc34084bd10e61f8c15c87f1020e05bc0e4851500f2179c0588c508013000c00a80370d920b3a002c015001620ec01b800b0ae6000c0048135006e015c156800b050a19e4364821704e2077400086690bb20f4428580110fd21ebc4a188130026001447c4013940e130409d80e102021f52004c013001201ca00ac2590001001623d81048007048c0058037020e15cc0008285000a0cac4e787ed0f4e1fa43c187ef0e461f8c3f887eb0a0a000c06d81b10cd2176408680d70192013c01a80b3029a13dc44481810c2a13f4324806900ce119436b87790eee1b7437881f30486082a002c037000200f455582ad050a19a42ec800b0006036c08680d7020e196c4778273003e30dc3f187ef0fd21fb447c87450fe21e0c3d787a70302222400288130b520b4c17181f1008a06e431c83cb11a21b4c1f485e70e7e0e3c1658c50800b002c156865b11de0b2400681070bb2159c4a188d10b6a001400a8c3302a60c3c3eb805d00d900562da82ad00160b8c627897105a607b443d400f877a0edc0e98376800b000433485d90cf2314413882d106ce10ec00e870900aa1b6c0fa83d70196012403280228007) (ReplayFast.packedGroup 4 0x2430685cf05f6001c14c801f11a21f8c1f487f1006e04dc0ea80c1077a010459481290bf1002600088ef000a20ec1428107186e23e427f803d1556000c0c28669024600242d48037026e075409f8813189e065c169821d004a06c407580b9001e138c55084af004e1d8a007c395152206540d083b480130004477800510760a1461b88f9001a00f4555800300120fc41f684e3006e2f8c0ea4009824623bc14284ff001a041c000803d1556000c0c2866911a216d401b813703aa04fc6278197018225c43158059004205a42e2815502ba007c49e807d0fd21fd40b6816b02e21e0c01385ba800f159c00086690006173c2ce8051003d001606f8003806e195413a8003000a23444778285000219a4306825304360a140838003000a23444778001006e0bec33c83d10c1a094c01e8aab0ba6075c156800901022e1427a87e9144209c404282e105a6086410a81ef05960b1c1da8233061602740bc4005806e195413a800500e223bc000866900060cac38b87e30fe2207445f803d1556041c0068007006e003c2d78011107632a447c84bd009a0fa400a8c51065a005c1a9801b0e8214b425986d312ce067c188401b807a2aac196835310b2009c2a884aa802f19a4124868e802b032428580010cd2000c19587170fde1c8c3f187450fd2)) (q (ReplayFast.packedGroup 3 0x1c8c014823d004205a403184410056059403e81a30112021c14983b48013000c002800d110204fc000803d1556075409b8185020e19a40eb82810062039c1698027076a3144004801118de063c11a8293010e06740d08061152216bc47c8567129211ec46e401385ca142c000866904ea00f45558003003220ec0c280c9006e06f403c800f0d96048c3f0867b004e23e43f187e90fe21e0c3d788c1091e004c468400f800200f455580030b8a173c004800e8023000410481130431003e09f8185026e07fc0ad83bc80131b1c07840078016000401e8aab0006061414286690cf2001440e88ef020e003441d8c3711f2) (ReplayFast.packedGroup 1 0x413a8006800309d4019800b050a0014000803d1556000c3348107001a06144408137001e075409f80c10012004c2858c5106461a043f187ef0e8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295017 : (runProg 6 (evenMask 217) (s2295017,get4 s2295017 0) p2295017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h50 h58 h59 h60 h64 h84 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2295017 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z902 84),Z1853,Z2841⟩,⟨⟨(R u7 Z305 7),(R (R Z4031 u26 26) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R Z3183 u58 58)⟩,⟨⟨Z523,(R Z4150 u60 60),Z523,Z523⟩,(R (R u28 (R (R Z1418 u20 20) u26 26) 28) u60 60),Z2342,Z3375⟩,⟨(R u7 Z713 7),Z1588,(R Z2616 u59 59),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R u101 Z1899 101),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1175 71),(R Z2196 u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u28 Z558 28),Z1509,Z2394,Z3454⟩,⟨(R u71 Z751 71),(R u28 Z1611 28),Z2653,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R u101 Z1941 101),Z2911⟩,⟨⟨Z440,(R Z4098 u60 60),Z440,Z440⟩,Z1222,Z2256,Z3306⟩,⟨(R Z598 u92 92),Z1540,(R (R Z2458 u44 44) u64 64),Z3585⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3801⟩⟩,⟨⟨⟨Z189,(R Z4014 u60 60),Z189,Z189⟩,Z1094,Z2031,(R u122 Z3090 122)⟩,⟨⟨Z480,(R Z4127 u60 60),Z480,Z480⟩,(R u122 Z1334 122),Z2273,Z3324⟩,⟨Z675,Z1563,Z2485,Z3653⟩,⟨Z808,Z1765,Z2795,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z1865,Z2856⟩,⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),(R (R Z2138 u44 44) u58 58),Z3211⟩,⟨⟨Z531,(R Z4162 u60 60),Z531,Z531⟩,Z1472,Z2347,Z3386⟩,⟨(R u7 Z722 7),Z1592,Z2626,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3942 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z997 84),(R u37 Z1907 37),Z2890⟩,⟨⟨(R u71 Z367 71),Z4074,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1197,Z2214,Z3291⟩,⟨Z573,Z1516,Z2411,Z3486⟩,⟨Z764,(R u28 Z1623 28),(R u84 Z2680 84),Z3763⟩⟩,⟨⟨⟨Z152,Z3972,Z152,Z152⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z453,Z4105,Z453,Z453⟩,(R u84 Z1226 84),Z2261,Z3310⟩,⟨Z609,Z1544,Z2463,Z3610⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),(R u50 Z2758 50),Z3826⟩⟩,⟨⟨⟨Z264,(R Z4018 u26 26),Z264,Z264⟩,Z1104,Z2052,(R u57 Z3106 57)⟩,⟨⟨Z484,Z4133,Z484,Z484⟩,(R u28 Z1347 28),(R u37 Z2285 37),Z3331⟩,⟨Z681,Z1568,(R u57 (R u50 Z2493 50) 57),Z3661⟩,⟨Z833,Z1799,Z2807,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z938 u20 20),Z1869,Z2863⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4048,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R (R Z2143 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z540,(R Z4166 u60 60),Z540,Z540⟩,(R Z1497 u125 125),Z2376,Z3420⟩,⟨(R u71 Z736 71),Z1598,(R (R Z2642 u113 113) u123 123),Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1008 84),Z1931,Z2897⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,(R u84 Z1209 84),(R (R Z2220 u105 105) u123 123),Z3297⟩,⟨Z579,Z1529,Z2427,Z3528⟩,⟨Z771,Z1641,Z2690,Z3780⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3978,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1067,(R u101 (R u71 Z2000 71) 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z467,(R Z4111 u60 60),Z467,Z467⟩,(R u57 Z1248 57),Z2265,Z3314⟩,⟨Z628,Z1552,Z2471,Z3618⟩,⟨Z797,(R u50 Z1726 50),(R u50 Z2765 50),Z3830⟩⟩,⟨⟨⟨Z284,(R Z4022 u26 26),Z284,Z284⟩,Z1120,Z2056,(R u57 Z3116 57)⟩,⟨⟨Z492,Z4138,Z492,Z492⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2317 101),Z3338⟩,⟨Z696,Z1579,(R (R u50 Z2562 50) u58 58),Z3668⟩,⟨Z864,Z1818,Z2815,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3930,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z947 84),(R u101 Z1890 101),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4057,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),(R (R Z2191 u44 44) u59 59),Z3246⟩,⟨Z546,Z1502,Z2385,Z3443⟩,⟨(R u71 Z745 71),Z1605,(R (R Z2646 u113 113) u123 123),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3956,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),Z2907⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1217,Z2252,Z3301⟩,⟨(R Z593 u92 92),Z1534,Z2435,Z3550⟩,⟨Z775,(R Z1655 u92 92),(R Z2694 u114 114),Z3786⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4001,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1076,Z2025,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z473,Z4116,Z473,Z473⟩,(R u57 Z1254 57),Z2269,Z3319⟩,⟨(R Z647 u69 69),Z1556,Z2479,Z3645⟩,⟨Z801,Z1753,(R u50 Z2771 50),Z3840⟩⟩,⟨⟨⟨Z289,(R Z4026 u26 26),Z289,Z289⟩,Z1127,Z2061,Z3158⟩,⟨⟨Z512,(R Z4144 u60 60),Z512,Z512⟩,(R (R Z1392 u92 92) u123 123),Z2333,Z3353⟩,⟨Z702,Z1583,(R (R u50 Z2567 50) u58 58),Z3691⟩,⟨(R u84 Z891 84),Z1830,Z2833,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z904 84),Z1856,Z2843⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4032 u26 26),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1141 7),(R u57 Z2080 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1447,Z2344,Z3382⟩,⟨(R u7 Z714 7),Z1589,(R Z2618 u59 59),Z3710⟩⟩,⟨⟨⟨Z61,Z3937,Z61,Z61⟩,Z958,(R u101 Z1901 101),Z2886⟩,⟨⟨(R u71 Z364 71),Z4070,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,Z2201,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u28 Z560 28),Z1510,Z2401,Z3458⟩,⟨Z758,(R u28 Z1612 28),(R u50 Z2659 50),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z441,Z4100,Z441,Z441⟩,Z1223,Z2257,Z3307⟩,⟨Z599,Z1541,(R (R Z2460 u44 44) u64 64),Z3586⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3806⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,Z1098,Z2033,(R u122 Z3092 122)⟩,⟨⟨Z481,Z4129,Z481,Z481⟩,(R (R Z1335 u89 89) u92 92),Z2275,Z3325⟩,⟨Z677,Z1564,Z2486,Z3654⟩,⟨Z811,Z1773,(R Z2800 u114 114),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,Z1866,Z2858⟩,⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),(R (R Z2140 u44 44) u58 58),Z3231⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,Z1487,Z2348,Z3388⟩,⟨(R u7 Z723 7),Z1594,Z2630,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z999 84),(R u37 Z1908 37),Z2893⟩,⟨⟨(R u71 Z368 71),Z4075,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1198,(R (R Z2217 u105 105) u123 123),Z3294⟩,⟨Z574,Z1520,Z2414,Z3495⟩,⟨Z768,(R Z1630 u64 64),Z2681,Z3775⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3975,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,(R u84 Z1227 84),Z2262,Z3311⟩,⟨(R Z621 u5 5),Z1549,Z2466,Z3613⟩,⟨Z794,Z1712,(R u50 Z2760 50),Z3827⟩⟩,⟨⟨⟨Z267,(R Z4019 u26 26),Z267,Z267⟩,Z1109,Z2053,(R u57 Z3110 57)⟩,⟨⟨Z488,Z4135,Z488,Z488⟩,(R u28 Z1349 28),(R u37 Z2294 37),Z3332⟩,⟨Z683,Z1569,(R u57 (R u50 Z2497 50) 57),Z3663⟩,⟨(R u65 Z840 65),Z1813,Z2808,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3923,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z940 u20 20),Z1870,Z2865⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,(R u71 Z1163 71),(R u122 Z2159 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,(R (R Z1498 u89 89) u125 125),Z2380,Z3427⟩,⟨(R u71 Z739 71),Z1600,(R Z2643 u113 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1932 101),Z2901⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,Z1210,(R Z2221 u123 123),Z3298⟩,⟨Z581,Z1531,Z2430,Z3531⟩,⟨Z772,Z1642,(R u84 Z2691 84),Z3782⟩⟩,⟨⟨⟨Z180,Z3979,Z180,Z180⟩,(R Z1072 u69 69),Z2011,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z469,Z4112,Z469,Z469⟩,(R u57 Z1250 57),Z2266,Z3315⟩,⟨Z631,Z1553,Z2472,Z3619⟩,⟨Z798,(R u50 Z1729 50),(R u50 Z2766 50),Z3833⟩⟩,⟨⟨⟨Z285,(R Z4023 u26 26),Z285,Z285⟩,Z1123,Z2057,(R u57 Z3117 57)⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2325 u105 105) u125 125),Z3339⟩,⟨Z697,Z1580,(R (R u50 Z2563 50) u58 58),Z3670⟩,⟨(R u50 Z871 50),Z1819,Z2817,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3932,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z948 84),(R u101 Z1891 101),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4062 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),(R (R Z2193 u44 44) u59 59),Z3247⟩,⟨Z547,Z1503,Z2388,Z3445⟩,⟨(R u71 Z746 71),Z1606,Z2647,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1938 101),Z2908⟩,⟨⟨(R u65 Z418 65),Z4094,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1219 84),Z2253,Z3303⟩,⟨(R Z595 u92 92),Z1537,Z2437,Z3572⟩,⟨Z776,(R Z1657 u92 92),(R u37 Z2716 37),Z3787⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4004,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1077,Z2028,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z477,Z4117,Z477,Z477⟩,Z1331,Z2270,Z3321⟩,⟨(R Z649 u69 69),Z1557,Z2482,Z3647⟩,⟨Z802,(R Z1759 u114 114),(R u50 Z2772 50),Z3854⟩⟩,⟨⟨⟨Z290,(R Z4027 u26 26),Z290,Z290⟩,Z1128,(R u57 Z2067 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z514,Z4145,Z514,Z514⟩,(R (R Z1393 u89 89) u123 123),Z2335,Z3359⟩,⟨Z704,Z1584,Z2594,Z3692⟩,⟨(R u84 Z892 84),(R Z1839 u44 44),Z2834,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3904 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,Z1858,Z2850⟩,⟨⟨(R u71 Z319 71),(R Z4033 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1143 7),Z2117,(R u122 Z3195 122)⟩,⟨⟨Z526,(R Z4159 u60 60),Z526,Z526⟩,Z1469,Z2345,Z3384⟩,⟨(R u7 Z719 7),Z1590,(R Z2619 u59 59),Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u101 (R Z1904 u69 69) 101),Z2888⟩,⟨⟨(R u71 Z365 71),Z4071,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1184,Z2203,(R Z3262 u123 123)⟩,⟨(R u28 Z563 28),Z1514,Z2406,Z3477⟩,⟨Z759,(R u28 Z1617 28),Z2678,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z444,Z4101,Z444,Z444⟩,Z1224,Z2258,Z3308⟩,⟨Z602,Z1542,(R (R Z2461 u44 44) u64 64),Z3589⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),Z2753,Z3820⟩⟩,⟨⟨⟨Z259,Z4016,Z259,Z259⟩,Z1100,Z2034,Z3095⟩,⟨⟨Z482,Z4131,Z482,Z482⟩,Z1341,(R u37 Z2278 37),Z3327⟩,⟨Z678,Z1565,Z2487,Z3656⟩,⟨(R u1 Z817 1),Z1787,(R Z2804 u114 114),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z930,Z1867,Z2859⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),(R (R Z2141 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z535,Z4164,Z535,Z535⟩,(R (R Z1495 u89 89) u125 125),Z2359,Z3390⟩,⟨(R u7 Z725 7),Z1595,Z2639,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1000 84),(R u37 Z1910 37),Z2894⟩,⟨⟨(R u71 Z369 71),(R Z4076 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1203 u20 20),(R Z2218 u105 105),Z3295⟩,⟨Z576,Z1527,Z2415,Z3500⟩,⟨Z769,Z1634,(R u84 Z2682 84),Z3776⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3976,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z458,Z4109,Z458,Z458⟩,Z1228,Z2263,Z3312⟩,⟨(R Z625 u5 5),Z1550,Z2469,Z3614⟩,⟨Z795,Z1723,Z2762,Z3828⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4020 u26 26),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1111,Z2054,(R u57 Z3111 57)⟩,⟨⟨Z489,Z4136,Z489,Z489⟩,(R Z1367 u59 59),(R u101 Z2304 101),Z3333⟩,⟨Z689,Z1571,(R u57 Z2499 57),Z3665⟩,⟨(R u65 Z849 65),Z1814,Z2811,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z944 84),(R u37 (R Z1888 u5 5) 37),Z2869⟩,⟨⟨(R u7 Z338 7),Z4053,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1165 71),Z2161,(R Z3237 u59 59)⟩,⟨Z544,(R (R Z1499 u89 89) u125 125),Z2382,Z3433⟩,⟨(R u71 Z740 71),Z1603,(R (R Z2644 u113 113) u123 123),Z3750⟩⟩,⟨⟨⟨Z87,Z3952,Z87,Z87⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1934 101),Z2905⟩,⟨⟨(R u1 Z389 1),Z4084,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1213 84),(R (R Z2222 u105 105) u123 123),Z3299⟩,⟨Z583,Z1532,Z2432,Z3534⟩,⟨Z773,(R Z1653 u92 92),(R u84 Z2692 84),Z3783⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3999 u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1073 u69 69),Z2022,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z470,Z4113,Z470,Z470⟩,(R u57 Z1251 57),Z2267,Z3316⟩,⟨Z641,Z1554,Z2476,Z3620⟩,⟨Z799,(R u50 Z1731 50),Z2768,Z3835⟩⟩,⟨⟨⟨Z287,(R Z4024 u26 26),Z287,Z287⟩,Z1124,Z2058,(R u57 Z3118 57)⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2329,Z3341⟩,⟨Z699,Z1581,(R (R u50 Z2565 50) u58 58),Z3675⟩,⟨(R u50 Z883 50),Z1824,Z2824,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3933 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z950 84),(R u101 Z1892 101),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z361 71),Z4063,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),(R (R Z2194 u44 44) u59 59),Z3257⟩,⟨(R u28 Z549 28),Z1504,Z2389,Z3446⟩,⟨(R u71 Z748 71),(R u28 Z1607 28),(R u50 Z2648 50),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u101 Z1939 101),Z2909⟩,⟨⟨(R u65 Z424 65),Z4096,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1220 84),Z2254,Z3304⟩,⟨(R Z596 u92 92),Z1538,(R (R Z2456 u44 44) u64 64),Z3574⟩,⟨Z777,(R Z1658 u92 92),Z2722,Z3789⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4008,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1079,Z2029,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,(R u122 Z1332 122),Z2271,Z3322⟩,⟨(R Z651 u69 69),Z1560,Z2483,Z3651⟩,⟨Z803,(R Z1761 u114 114),Z2773,Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4029 u26 26),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1132 7),(R u57 Z2070 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,(R u28 Z1400 28),Z2340,Z3372⟩,⟨Z705,Z1585,Z2600,Z3696⟩,⟨Z895,(R Z1842 u44 44),Z2837,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z915 u114 114),Z1862,Z2855⟩,⟨⟨(R u71 Z320 71),Z4034,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1145 7),Z2124,(R Z3208 u125 125)⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,Z1470,Z2346,Z3385⟩,⟨(R u7 Z720 7),Z1591,(R Z2620 u59 59),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3941,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u37 Z1906 37),Z2889⟩,⟨⟨(R u71 Z366 71),Z4072,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,Z2205,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z568 u44 44),Z1515,Z2408,Z3483⟩,⟨Z761,(R u28 Z1618 28),Z2679,Z3762⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,Z1041,(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z447,Z4102,Z447,Z447⟩,(R u84 Z1225 84),Z2259,Z3309⟩,⟨Z605,Z1543,Z2462,Z3593⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),Z2755,Z3823⟩⟩,⟨⟨⟨Z261,(R Z4017 u26 26),Z261,Z261⟩,Z1102,Z2051,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z483,Z4132,Z483,Z483⟩,(R u28 Z1346 28),(R u37 Z2281 37),Z3328⟩,⟨Z679,Z1566,(R u57 (R u50 Z2490 50) 57),Z3658⟩,⟨(R u1 Z823 1),Z1788,Z2806,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,Z1868,Z2862⟩,⟨⟨(R u71 Z331 71),(R Z4047 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),(R Z2142 u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z538,(R Z4165 u60 60),Z538,Z538⟩,(R (R Z1496 u89 89) u125 125),Z2370,Z3417⟩,⟨(R u71 Z733 71),Z1597,(R (R Z2641 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1002 84),(R u37 Z1912 37),Z2896⟩,⟨⟨(R u71 Z370 71),Z4077,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1205 u20 20),(R (R Z2219 u105 105) u123 123),Z3296⟩,⟨Z577,Z1528,Z2418,Z3501⟩,⟨Z770,Z1636,(R u84 Z2683 84),Z3778⟩⟩,⟨⟨⟨Z178,(R Z3977 u60 60),Z178,Z178⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z461 u26 26),Z4110,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1232,Z2264,Z3313⟩,⟨Z626,Z1551,Z2470,Z3615⟩,⟨Z796,(R u50 Z1724 50),(R u50 Z2764 50),Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4021 u26 26),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1119,Z2055,(R u57 Z3112 57)⟩,⟨⟨Z491,(R Z4137 u60 60),Z491,Z491⟩,Z1384,(R u101 Z2311 101),Z3337⟩,⟨Z695,Z1572,(R u57 Z2503 57),Z3666⟩,⟨(R (R Z859 u89 89) u113 113),Z1817,Z2813,Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,(R u84 Z945 84),(R u101 Z1889 101),Z2875⟩,⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2170,Z3245⟩,⟨Z545,Z1500,Z2383,Z3439⟩,⟨(R u71 Z742 71),Z1604,(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1936 101),Z2906⟩,⟨⟨(R u1 Z392 1),Z4086,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1215 84),Z2250,Z3300⟩,⟨Z590,Z1533,Z2434,Z3545⟩,⟨Z774,(R Z1654 u92 92),(R u84 Z2693 84),Z3784⟩⟩,⟨⟨⟨Z182,Z4000,Z182,Z182⟩,(R Z1075 u69 69),Z2023,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,(R u57 Z1253 57),Z2268,Z3318⟩,⟨Z644,Z1555,Z2477,Z3644⟩,⟨Z800,(R u50 Z1732 50),(R u50 Z2770 50),Z3837⟩⟩,⟨⟨⟨Z288,(R Z4025 u26 26),Z288,Z288⟩,Z1125,Z2059,(R u57 Z3123 57)⟩,⟨⟨Z509,Z4143,Z509,Z509⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2330,Z3351⟩,⟨Z701,Z1582,(R (R u50 Z2566 50) u58 58),Z3689⟩,⟨(R (R Z885 u20 20) u26 26),Z1825,Z2829,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3934 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z952 84),(R u101 Z1898 101),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4066,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R (R Z2195 u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u28 Z552 28),Z1508,Z2392,Z3449⟩,⟨(R u71 Z749 71),Z1609,(R u50 Z2650 50),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3962 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u101 Z1940 101),Z2910⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4097 u60 60),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u84 Z1221 84),Z2255,Z3305⟩,⟨(R Z597 u92 92),Z1539,(R Z2457 u44 44),Z3583⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3791⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4009,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1087,Z2030,(R u122 Z3089 122)⟩,⟨⟨Z479,(R Z4126 u60 60),Z479,Z479⟩,(R u122 Z1333 122),Z2272,Z3323⟩,⟨Z652,Z1562,Z2484,Z3652⟩,⟨Z804,(R Z1763 u114 114),Z2783,Z3866⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4030 u26 26),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,(R (R u28 (R (R Z1416 u20 20) u26 26) 28) u60 60),Z2341,Z3373⟩,⟨(R u7 Z710 7),Z1586,(R Z2615 u59 59),Z3707⟩,⟨(R u84 Z901 84),(R Z1844 u44 44),Z2839,Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295017 ok2295017)
