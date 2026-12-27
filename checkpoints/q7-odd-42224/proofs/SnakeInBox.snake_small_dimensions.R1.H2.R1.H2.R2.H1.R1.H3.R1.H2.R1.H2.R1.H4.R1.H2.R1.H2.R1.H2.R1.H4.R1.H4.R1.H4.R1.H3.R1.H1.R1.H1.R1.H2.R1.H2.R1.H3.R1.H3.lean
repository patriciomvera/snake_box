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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 11476967587) (lf 1630279) (lf 8389533805)) (node (node (lf 1187975) (lf 138548666662936) (lf 1187975) (lf 1187975)) (lf 8707709976289488486540) (lf 53331750363153) (lf 2072789)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (lf 12752183462) (lf 1794139) (lf 3252619)) (node (node (lf 121506840682651) (lf 139654083887216) (lf 121506840682651) (lf 121506840682651)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3375433))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 10847144907794593103878) (lf 13490512009) (lf 1135037413930401964)) (node (node (lf 10805715085) (lf 109962706092076) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 5704933395) (lf 1711436586065690684)) (node (node (lf 6715326495144419672198) (lf 17047249022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855787295844155546) (lf 68725718605853) (lf 3211535)) (node (lf 6375596059) (lf 140200551866527) (lf 9445746397716005191840) (lf 3195219))) (node (node (node (lf 1368199) (lf 13422362631) (lf 1368199) (lf 1368199)) (lf 96768164659336) (lf 7315529805) (lf 140203907735727)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 16174686383) (lf 52232641470535) (lf 140203773386943)) (node (node (lf 972865490711134356) (lf 15436734566) (lf 972865490711134356) (lf 972865490711134356)) (lf 8389140541) (lf 139103053766813) (lf 3375389)) (node (lf 53328528793629) (lf 106115691421857) (lf 1892455) (lf 3359067))) (node (node (node (lf 1155085) (lf 17046757502) (lf 1155085) (lf 1155085)) (lf 1053944579064422562) (lf 15906480269) (lf 1657386792527724592)) (node (node (lf 5704491029) (lf 138550948364346) (lf 5704491029) (lf 5704491029)) (lf 3959873587) (lf 136904298930391) (lf 141304224751857)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 53332690034719) (lf 3506485)) (node (lf 123705863938201) (lf 1614019) (lf 1974473) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 3020202019) (lf 98531217821735768159698950) (lf 8389501005)) (node (node (lf 1433735) (lf 10469531676) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 101553901283135817486237712) (lf 17249018073)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465886920854) (lf 6376087579) (lf 3350935)) (node (lf 121506572181645) (lf 106115691405487) (lf 53332690051105) (lf 3490121))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 12282355879) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 11879456905) (lf 126455380754476) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 1744981) (lf 17249050861)) (node (node (lf 13745439023113) (lf 117661166649416) (lf 13745439023113) (lf 13745439023113)) (lf 4362575931) (lf 68725987057741) (lf 3490065)) (node (lf 10805829787) (lf 9371810785588751483038) (lf 843875) (lf 3375445))) (node (node (node (lf 40133852274697) (lf 14362402902) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 15944596496403) (lf 138550679928886) (lf 15944596496403) (lf 15944596496403)) (lf 16174686381) (lf 1540282755446259734) (lf 1153061708313116862)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 4094009373) (lf 139103322218701) (lf 3211559)) (node (lf 53328528777233) (lf 106115557105825) (lf 1612345298024710182) (lf 3408225))) (node (node (node (lf 9887797121270329483268) (lf 102264782405656) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238057828838834188) (lf 778319) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 109964048269376) (lf 117108257235091) (lf 117108257235091)) (lf 417829) (lf 136903762043033) (lf 141304224555201)) (node (node (lf 981871590655615122) (lf 139652339056726) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135012671898615964) (lf 69825364451415) (lf 3359035)) (node (lf 106113677861009) (lf 5167980613) (lf 7315742763) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 303109) (lf 1646665) (lf 139104396091627)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (lf 7449468967) (lf 132506252353737) (lf 8389615675)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 14832853147) (lf 3547567)) (node (lf 8117414157133615939732) (lf 106115691372703) (lf 12986944728738600452128) (lf 3244363))) (node (node (node (lf 13221798021) (lf 10200743943) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 1794253) (lf 69826438324327)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 62125695672337) (lf 1531274456545771588) (lf 69827243663455)) (node (node (lf 10330320810210796666888) (lf 16644636744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094124077) (lf 68725718556701) (lf 3277079)) (node (lf 10671579287) (lf 4362592305) (lf 7315677221) (lf 3490133))) (node (node (node (lf 9731907717) (lf 15436144742) (lf 9731907717) (lf 9731907717)) (lf 102815948431523) (lf 14832771277) (lf 62129856946257)) (node (node (lf 46731190509587) (lf 109963645616186) (lf 46731190509587) (lf 46731190509587)) (lf 12953460881) (lf 999917878962077846) (lf 141304359002337)) (node (node (lf 32437673615379) (lf 117661971955796) (lf 32437673615379) (lf 32437673615379)) (lf 106115557187757) (lf 139103053652125) (lf 3326247)) (node (lf 88521357631641) (lf 1153027620231151776) (lf 15503777959) (lf 3375461))) (node (node (node (lf 112711552868493) (lf 109961363914776) (lf 112711552868493) (lf 112711552868493)) (lf 97318390292621) (lf 1827023) (lf 1007699)) (node (node (lf 117108257235077) (lf 117660629778496) (lf 117108257235077) (lf 117108257235077)) (lf 303125) (lf 119311307448473) (lf 141303419248833)) (node (node (lf 18143888236565) (lf 138553498501216) (lf 18143888236565) (lf 18143888236565)) (lf 69823350956091) (lf 140202833862875) (lf 3350935)) (node (lf 8265006124671624773776) (lf 5704818693) (lf 15906726059) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1477220814650114056) (lf 139104396091565)) (node (node (lf 5436088337) (lf 138548935098396) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 8265082710607389065360) (lf 8255266875)) (node (node (lf 118209782161559) (lf 2031811) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124557991190806554) (lf 53332555817045) (lf 3326217)) (node (lf 4228128799) (lf 105015911309487) (lf 123709890961617) (lf 3457357))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 1450151) (lf 1925339) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 1531274456545656852) (lf 1720444884026638398)) (node (node (lf 88520954929289) (lf 14228774996) (lf 88520954929289) (lf 88520954929289)) (lf 68723570860077) (lf 139103322218715) (lf 3195163)) (node (lf 14966579351) (lf 4362575905) (lf 1603340847549022244) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 2031751) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 15906480325) (lf 1657386792662171728)) (node (node (lf 1677893637) (lf 123157785346106) (lf 1677893637) (lf 1677893637)) (lf 450611) (lf 123709622509781) (lf 141304358969537)) (node (node (lf 102815008792731) (lf 16644735060) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3211569)) (node (lf 123705863954585) (lf 565315) (lf 2040039) (lf 3506533))) (node (node (node (lf 918820095555379332) (lf 123155503644696) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915460010125) (lf 62127843418185) (lf 679987)) (node (node (lf 954848892909928580) (lf 16644571200) (lf 954848892909928580) (lf 954848892909928580)) (lf 3691307031) (lf 136904298930329) (lf 3162371)) (node (node (lf 85837127663780156267462668) (lf 138553901154406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 34638576148527) (lf 140202833862815) (lf 3227973)) (node (lf 2886000675) (lf 954875284611965122) (lf 7584194667) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476983971) (lf 56630687899719) (lf 7584194637)) (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 62127843385361) (lf 16913465556)) (node (node (lf 47830836371475) (lf 14227767363) (lf 47830836371475) (lf 47830836371475)) (lf 12752183446) (lf 6376104027) (lf 3285391)) (node (node (lf 86322065875085) (lf 16913465468) (lf 86322065875085) (lf 86322065875085)) (lf 69823216672815) (lf 9371950412022486253726) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 11745419427) (lf 14027399365) (lf 1135039063399170220)) (node (node (lf 11879456909) (lf 116559775957036) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 6107619411) (lf 1711436586065559612)) (node (node (lf 7895918115861830975622) (lf 13422420040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366643761306) (lf 53332555767885) (lf 3244303)) (node (lf 4228112407) (lf 140200551833775) (lf 9445746397716005126304) (lf 3227987))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 5436448781) (lf 140203773485287)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 1540282755446358086) (lf 140754603065566)) (node (node (lf 972861642219094152) (lf 16107823216) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738221912093) (lf 123709890928845) (lf 3522845)) (node (lf 53328528793625) (lf 141300197744829) (lf 61029808365639) (lf 3277149))) (node (node (node (lf 24740957921293) (lf 85772107743256) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 8707854109071898083468) (lf 17248952559)) (node (node (lf 5704425477) (lf 139650460008506) (lf 5704425477) (lf 5704425477)) (lf 3691405331) (lf 123709622509721) (lf 141304224751809)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 1135012671898730668) (lf 69825498701911) (lf 3522869)) (node (lf 106113677893777) (lf 1630403) (lf 2040009) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 303139) (lf 7896134315035445444742) (lf 8389500973)) (node (node (lf 1433759) (lf 109961632350236) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 101553901350691461298487312) (lf 8523849851)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 532535) (lf 6107586587) (lf 3416479)) (node (lf 121508719730837) (lf 106115691405471) (lf 1585320401457348688) (lf 3539273))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (lf 15503581351) (lf 876621) (lf 69826572574823)) (node (node (lf 14026940553) (lf 131952938975276) (lf 14026940553) (lf 14026940553)) (lf 62125695688749) (lf 51132995624981) (lf 141304224653533)) (node (node (lf 2214797333) (lf 123158724870216) (lf 2214797333) (lf 2214797333)) (lf 35738222026797) (lf 53332555702301) (lf 3391763)) (node (lf 10805829783) (lf 9371806279240076607646) (lf 876643) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 15033171975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 58827831894059) (lf 6241755149) (lf 9372026984762365821102)) (node (node (lf 1677893651) (lf 139650191573046) (lf 1677893651) (lf 1677893651)) (lf 106114751766673) (lf 119311441649815) (lf 140203706269886)) (node (node (lf 32437673631771) (lf 16913129596) (lf 32437673631771) (lf 32437673631771)) (lf 8389107757) (lf 123709890863261) (lf 3227943)) (node (lf 53330676293661) (lf 141300197728417) (lf 1612349146650951718) (lf 3440993))) (node (node (node (lf 86321394720901) (lf 105563317338136) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307602444) (lf 909391) (lf 16174948529)) (node (node (lf 117108525670547) (lf 12885549120) (lf 117108525670547) (lf 117108525670547)) (lf 417813) (lf 123709622493385) (lf 141303956250849)) (node (node (lf 981886983952629915) (lf 126458870415456) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 52232909938719) (lf 3391803)) (node (lf 123705863905425) (lf 5704851525) (lf 7449960491) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 11611185315) (lf 44535120453701) (lf 132507057873069)) (node (node (lf 3288473613) (lf 126454307012636) (lf 3288473613) (lf 3288473613)) (lf 7449600047) (lf 123709085524113) (lf 8523833451)) (node (node (lf 118207768879251) (lf 16107044931) (lf 118207768879251) (lf 118207768879251)) (lf 94905178124558541550665770) (lf 14967070875) (lf 3211529)) (node (lf 8117414157133615939724) (lf 140200686117047) (lf 1585320401457250336) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 10201653272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11208532105) (lf 1925325) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 1531274456545771540) (lf 1720444884832075870)) (node (node (lf 88520954929301) (lf 138551887888456) (lf 88520954929301) (lf 88520954929301)) (lf 4094124061) (lf 68725718491165) (lf 3326231)) (node (lf 12819095707) (lf 4362592289) (lf 7315431461) (lf 3539285))) (node (node (node (lf 10268778629) (lf 16107044871) (lf 10268778629) (lf 10268778629)) (lf 129204227498147) (lf 15906513101) (lf 62129856946225)) (node (node (lf 5704425491) (lf 13893058618) (lf 5704425491) (lf 5704425491)) (lf 16174817457) (lf 122060287959190) (lf 141304359002305)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187741) (lf 9298167940976811344076) (lf 3309867)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 130857387475110) (lf 3391845))) (node (node (node (lf 95118293049477) (lf 13892780056) (lf 95118293049477) (lf 95118293049477)) (lf 103915460059301) (lf 1958095) (lf 1007667)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 1387141673934684180) (lf 136903762026649) (lf 9482770506747171700960)) (node (node (lf 15944730714125) (lf 139653010145376) (lf 15944730714125) (lf 15944730714125)) (lf 69823350956087) (lf 123710025195679) (lf 3473729)) (node (lf 1335331) (lf 97926090784102505085681668) (lf 16040943787) (lf 3342703)))) (node (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 56628540137507) (lf 1477224663142154248) (lf 132507057627309)) (node (node (lf 5436219409) (lf 139648446742556) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 8855378520966094717072) (lf 8255135803)) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 68725987057755) (lf 3178765)) (node (lf 6375612447) (lf 105015911309471) (lf 123709622460577) (lf 3178833))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 1368201) (lf 1053962173398220994) (lf 140203907735787)) (node (node (lf 5570256915) (lf 13893025846) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 14564368533) (lf 14093884496544365527102)) (node (node (lf 119307817394327) (lf 14362992726) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860061) (lf 123709890977949) (lf 3244315)) (node (lf 14966841503) (lf 4362477601) (lf 195719646969892) (lf 3473751))) (node (node (node (lf 13490069641) (lf 16912449543) (lf 13490069641) (lf 13490069641)) (lf 129205167022243) (lf 13758931085) (lf 1657386792662171696)) (node (node (lf 46730922074117) (lf 126456320278586) (lf 46730922074117) (lf 46730922074117)) (lf 483379) (lf 119311441764553) (lf 141304358904033)) (node (node (lf 120407194837147) (lf 138552693194836) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 1826911) (lf 3375413)) (node (lf 123708011454623) (lf 581699) (lf 1892553) (lf 3539301))) (node (node (node (lf 918828891648401540) (lf 126454038577176) (lf 918828891648401540) (lf 918828891648401540)) (lf 6936768500368374268044) (lf 62128917192781) (lf 1666398938913718322)) (node (node (lf 954848893111279748) (lf 138551351017536) (lf 954848893111279748) (lf 954848893111279748)) (lf 11437260579116744491030) (lf 136903761928345) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 139653412798566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638576148511) (lf 140202699612375) (lf 3211591)) (node (lf 6644129827) (lf 918844288368394372) (lf 8389501035) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (lf 93469629776035) (lf 98530627489893313900199942) (lf 7584194605)) (node (node (lf 1433745) (lf 102265050841116) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 62128917192721) (lf 2105593)) (node (node (lf 47832446984211) (lf 14228676692) (lf 47832446984211) (lf 47832446984211)) (lf 12282282134) (lf 6241869907) (lf 3293443)) (node (node (lf 121506572230805) (lf 17047683198) (lf 121506572230805) (lf 121506572230805)) (lf 69823216672799) (lf 1843297) (lf 3424585))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 12282290339) (lf 14564270277) (lf 1957999)) (node (node (lf 14026940557) (lf 117659287601196) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 5839151123) (lf 14020088513050138345532)) (node (node (lf 7896026205551422750854) (lf 13893173320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104466155389082) (lf 68725987057749) (lf 3293455)) (node (lf 6375596055) (lf 140200551833759) (lf 9445746397715736690848) (lf 3277139))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 7315497029) (lf 131407411994799)) (node (node (lf 84672462880915) (lf 131953610063926) (lf 84672462880915) (lf 84672462880915)) (lf 12953460909) (lf 1540282755446358038) (lf 140754603065534)) (node (node (lf 972865490711134344) (lf 2031695) (lf 972865490711134344) (lf 972865490711134344)) (lf 68723839311917) (lf 139103322218709) (lf 3178785)) (node (lf 53330676293663) (lf 141300197744817) (lf 1612349146651181126) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 94568200896536) (lf 42334217805837) (lf 42334217805837)) (lf 26941055131685) (lf 663631) (lf 17248952557)) (node (node (lf 83418980732527781374738436) (lf 12885450816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 136903762043081) (lf 141304224686305)) (node (node (lf 120409073868947) (lf 16644751446) (lf 120409073868947) (lf 120409073868947)) (lf 1135012671898730652) (lf 53332690001951) (lf 3359031)) (node (lf 123705863938193) (lf 1613893) (lf 136355549855944) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 368677) (lf 8486430125394151096454) (lf 7315497005)) (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 132506252353741) (lf 8389615723)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 450585) (lf 104576584825608357357961242) (lf 3449251)) (node (lf 6936696433977169445004) (lf 140200686117051) (lf 12986944728738600452128) (lf 3162443))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 15503646887) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 11879587985) (lf 16644407340) (lf 11879587985) (lf 11879587985)) (lf 62126769446959) (lf 46734814781461) (lf 1153060608667254972)) (node (node (lf 1677893641) (lf 126457259802696) (lf 1677893641) (lf 1677893641)) (lf 35738222026781) (lf 68725987057693) (lf 3178773)) (node (lf 12819112095) (lf 1581121) (lf 811043) (lf 3424597))) (node (node (node (lf 9740205143286557491204) (lf 15033491552) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 10994736874783114616866) (lf 100344827939109294114897932) (lf 9372022478413690945710)) (node (node (lf 46730922074131) (lf 105565599039546) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 122609976533143) (lf 141304359002361)) (node (node (lf 32437539397651) (lf 17046683727) (lf 32437539397651) (lf 32437539397651)) (lf 8389107741) (lf 139103322218653) (lf 3260711)) (node (lf 53330676293649) (lf 869299194305052832) (lf 16040911047) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 10201096216) (lf 95117487743109) (lf 95117487743109)) (lf 97318390292645) (lf 1712335) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 13893107776) (lf 86321931657349) (lf 86321931657349)) (lf 3422855189) (lf 136904298930389) (lf 141303956250817)) (node (node (lf 981886983952621714) (lf 131956428636256) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356244535) (lf 69825364418591) (lf 3440955)) (node (lf 123708011454617) (lf 4899512325) (lf 109412288176133265261609002) (lf 3244399)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 11611185285) (lf 44535120453641) (lf 139104127639725)) (node (node (lf 5435957257) (lf 131951865233436) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 132506252353681) (lf 8523833435)) (node (node (lf 100615985504407) (lf 16107724912) (lf 100615985504407) (lf 100615985504407)) (lf 94905178124558541550665754) (lf 122060556427418) (lf 3227913)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 1585320401323032608) (lf 3293515))) (node (node (node (lf 73735) (lf 10469212167) (lf 73735) (lf 73735)) (lf 1368229) (lf 1794243) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 1531270608053633044) (lf 1720444884832075838)) (node (node (lf 84122774184073) (lf 139651399532616) (lf 84122774184073) (lf 84122774184073)) (lf 8389107771) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 14966579355) (lf 35738356162593) (lf 195720318304324) (lf 3359063))) (node (node (node (lf 13490004101) (lf 16107233392) (lf 13490004101) (lf 13490004101)) (lf 129205167038635) (lf 14027432077) (lf 62129856716849)) (node (node (lf 1946361877) (lf 116560715481146) (lf 1946361877) (lf 1946361877)) (lf 16174686353) (lf 118761685827734) (lf 141304358969585)) (node (node (lf 10404369013426501148690) (lf 126458065109076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472891) (lf 9298167940976811344028) (lf 3522861)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 16712081639) (lf 3424613))) (node (node (node (lf 112710479093893) (lf 116558433779736) (lf 112710479093893) (lf 112710479093893)) (lf 130303739125925) (lf 1712209) (lf 811091)) (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 1499191) (lf 136904298930377) (lf 9482770506746634698944)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956079) (lf 140202833862871) (lf 3522881)) (node (lf 2617548835) (lf 117111478853765) (lf 130857723322538) (lf 3375473)))) (node (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (lf 56628540203047) (lf 1477224663142137864) (lf 1135039063399416012)) (node (node (lf 82209907429036952849055752) (lf 102266124582956) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226795) (lf 5839167571) (lf 2072701)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 104466222637226) (lf 53332555816989) (lf 3244301)) (node (lf 2080595991) (lf 140200551866551) (lf 9445746397716005191888) (lf 3244369))) (node (node (node (lf 1122439) (lf 12885426183) (lf 1122439) (lf 1122439)) (lf 1351817) (lf 1679437) (lf 132507192090799)) (node (node (lf 82814444134824463330082835) (lf 116560447045686) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849709) (lf 990910679573102740) (lf 141304358887615)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 4362575917) (lf 139103053766869) (lf 3277083)) (node (lf 1318945) (lf 11806208975238779502624) (lf 1603340847549022244) (lf 3490135))) (node (node (node (lf 13490135177) (lf 16912539772) (lf 13490135177) (lf 13490135177)) (lf 1053937981860438178) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 5704458261) (lf 131953878499386) (lf 5704458261) (lf 5704458261)) (lf 417827) (lf 136903762043093) (lf 141304358904001)) (node (node (lf 102814874558611) (lf 139652204838996) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 53332690034775) (lf 3424565)) (node (lf 88521223381137) (lf 680003) (lf 16712081609) (lf 3359079))) (node (node (node (lf 918828892453707908) (lf 131951596797976) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486564) (lf 53331750395921) (lf 2072825)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 9150593986187843240136) (lf 3195139)) (node (node (lf 88521223397525) (lf 16644964464) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705591) (lf 140202699579551) (lf 3227975)) (node (lf 87650737709102135901454371) (lf 954873085387358340) (lf 7315742765) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 98531217785703672605851654) (lf 68727060930605)) (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 101553310987325458780586000) (lf 2040025)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 6241869851) (lf 3326211)) (node (node (lf 103914386137229) (lf 139654889193596) (lf 103914386137229) (lf 103914386137229)) (lf 106115691405495) (lf 53332690051153) (lf 3457353))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 15503515811) (lf 14564335817) (lf 62129856929895)) (node (node (lf 10805715081) (lf 123156845821996) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 102157552558725185994768402) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 53332555767837) (lf 3326223)) (node (lf 6375858207) (lf 7084410014100092207262) (lf 9445746396616225063072) (lf 3342675))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 32438613270563) (lf 5167947789) (lf 140203773452463)) (node (node (lf 1220629) (lf 16644489270) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 1540278906820018198) (lf 140754602934462)) (node (node (lf 972865490711117960) (lf 2031823) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723839311901) (lf 123709890928797) (lf 3522851)) (node (lf 53328528777241) (lf 141300197744801) (lf 1612349146651181094) (lf 3375457))) (node (node (node (lf 9887797112474236461060) (lf 100065759117336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238059478307651620) (lf 647239) (lf 16175177937)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 119311441666201) (lf 141304224686273)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135011022429847708) (lf 69825498701855) (lf 3473719)) (node (lf 123708011454621) (lf 46734412161093) (lf 7449976939) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 3020201989) (lf 8486466157489704943750) (lf 68726792233005)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 123709085556881) (lf 8389615707)) (node (node (lf 87421443301523) (lf 15435874371) (lf 87421443301523) (lf 87421443301523)) (lf 532505) (lf 14967087323) (lf 3514795)) (node (lf 8117288054694580748428) (lf 106115691372719) (lf 1585320401457348640) (lf 3195211))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 1679555) (lf 69826572574767)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (lf 62126769446957) (lf 51132995510293) (lf 2089087)) (node (node (lf 2214797321) (lf 131954818023496) (lf 2214797321) (lf 2214797321)) (lf 68723839311931) (lf 68725718556749) (lf 3211543)) (node (lf 14966595743) (lf 4362592317) (lf 7181492323) (lf 3473749))) (node (node (node (lf 84122371432581) (lf 15435874311) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 14027432133) (lf 1974385)) (node (node (lf 1946329107) (lf 13087752250) (lf 1946329107) (lf 1946329107)) (lf 132503030833297) (lf 122060287959238) (lf 141304359002353)) (node (node (lf 50031738724379) (lf 17047347326) (lf 50031738724379) (lf 50031738724379)) (lf 68723570745373) (lf 121510330736797) (lf 3309863)) (node (lf 87045020344130017658339344) (lf 1153027620231151792) (lf 16040911015) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 13087473688) (lf 95118293082253) (lf 95118293082253)) (lf 103915728511147) (lf 1695943) (lf 1007715)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 499749) (lf 123709622493337) (lf 141303956119745)) (node (node (lf 1286173) (lf 16644833376) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 123710025195735) (lf 3522875)) (node (lf 123708011454609) (lf 5704884293) (lf 16040960235) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569074278532) (lf 1477224663142154308) (lf 139104396091597)) (node (node (lf 3288604689) (lf 16644276252) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 8855446076609906966728) (lf 8523833403)) (node (node (lf 118208171548823) (lf 2031683) (lf 118208171548823) (lf 118208171548823)) (lf 94905178115550791936065562) (lf 1810525) (lf 3293449)) (node (lf 1302559) (lf 140200686117023) (lf 123710025212113) (lf 3342667))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (lf 11879637129) (lf 1925315) (lf 110621361578709332567638062)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 11216124835161333678124) (lf 12544200348022960848916) (lf 1720444884831944766)) (node (node (lf 119307280507029) (lf 14227767375) (lf 119307280507029) (lf 119307280507029)) (lf 33539064438813) (lf 123709890978005) (lf 3522841)) (node (lf 12819095703) (lf 4362575921) (lf 195720318304292) (lf 3408215))) (node (node (node (lf 10268844169) (lf 2031623) (lf 10268844169) (lf 10268844169)) (lf 102816082649251) (lf 14832738501) (lf 62129722499121)) (node (node (lf 46731190542357) (lf 117660227125306) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 122060220711062) (lf 141304358969569)) (node (node (lf 87421711769747) (lf 131955623329876) (lf 87421711769747) (lf 87421711769747)) (lf 103916399599773) (lf 9298154428528259072156) (lf 3178801)) (node (lf 106113677910169) (lf 1153027620096835744) (lf 1974503) (lf 3457381))) (node (node (node (lf 112711552966797) (lf 117657945423896) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884139) (lf 53331750395977) (lf 811059)) (node (node (lf 954846693886673028) (lf 131954281152576) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228309031) (lf 123709622395033) (lf 9482770504547611443392)) (node (node (lf 85837127663781805736280076) (lf 16644882534) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823350956063) (lf 123710025162911) (lf 3547567)) (node (lf 2885984291) (lf 117111747289221) (lf 1941613) (lf 3408241)))) (node (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 10846928735012479320070) (lf 14564270279) (lf 1135039063399415980)) (node (node (lf 9731940489) (lf 105564659515436) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 6107603027) (lf 1711436586065690716)) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (lf 104466222637210) (lf 68725718605909) (lf 3162383)) (node (lf 4228112411) (lf 140200551866543) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 1237127) (lf 12886007872) (lf 1237127) (lf 1237127)) (lf 1450121) (lf 5436448837) (lf 140203907735783)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 1761367) (lf 141304358756543)) (node (node (lf 720660063086346376) (lf 15034081376) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362575901) (lf 121510733455517) (lf 3326235)) (node (lf 18144022470681) (lf 106115691421873) (lf 195720318058532) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 17046683655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064430763) (lf 14832738445) (lf 1657386792661942320)) (node (node (lf 1946329093) (lf 16644522042) (lf 1946329093) (lf 1946329093)) (lf 417811) (lf 119311441764505) (lf 141304358772929)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 69825498701915) (lf 3473717)) (node (lf 106113677893785) (lf 811075) (lf 2040049) (lf 3408231))) (node (node (node (lf 9961593105864873607174) (lf 16644243480) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707655931444491223180) (lf 62128917192777) (lf 2040021)) (node (node (lf 47830433718291) (lf 13422362691) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 9150562459341049888920) (lf 3227907)) (node (node (lf 88521223397517) (lf 138554572243056) (lf 88521223397517) (lf 88521223397517)) (lf 69823216705583) (lf 8265145767599913156766) (lf 3342663)) (node (lf 11208532131) (lf 954875284410613892) (lf 68726792478765) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73e03f81cf0e3e20443a24b41810a020c1d54b3f84aa0c7259ec68b0d452cee2b18afa9673144418f4b3780de06321ffc3e107fd2cd6309866c966709241894b3196460c02597c1df03da1552596c02d01f12cae0db808c965301740a34b2787a20f5c0db8a0e964b083457f4b2387220e3c0464b218aea133a58fc2d1141d2c7608c84d296370e8c1d2808c963304640a24b1780ae02ca4c8c433132128561a9831e8f631ec450a86a6962b1a8c33884b0962712742634b118872154a2acc47f0cc115562ac84310aa92c3e1808229011a04541814b0d845a0c1a585c22d06092c262ad84d285d719e417584b4960f17cc12e4b058426094413d4b038426089c1288204960305740c84aff85b60cd41794afd894615742614afb8d161ada530c06f15f51eae3d58a6115f707740ca46f990221be40014779901a1de257cc0fd098d1c56406871495ef19fc47c4a07882e130c3da8780902f281c40b4af5858a0f3a579c67d130d2bc618588ca95df1a44576c52d0d452bae1a088fc8f2f1e5c2164ae98cfe2572573c1ab060514f629e851495c72b8c114830495cb08a41804ae3811a06b41814ae18a4a12743488adf95a629743514add866a28a256dc32f131d2b66022820704812b5e3eb85b695ab12741f584b5143216d2569c52509652b4633884b2959f086418249ab87d626aa566c55b09ad2b2e3528ac994ba12ca563c5df0c022602562c6a11587275c3304ac1880617223abc2cb0576023215ac2b50eae01fa55fc7d70b69289e34f87d7944e1f5a55ec7cb155d1cde30086a08e231c4439b47218e4201fa55dc403157316a42e24ab793320bca55ac36b07a92ace116830095630dac1814aaf88fe1652556c11d06091e463c8842c93f327e454e49ab8b5216d2400c5a9093a12d44d587a9104a2002555c11909a92aa61f585be9523030c5484aa781c22a7a552c5e3126927ee4fd85ba9547156c2c64aa187d6280254fc527153b0fac25c4a9b86d60c0254cc0fd06052a5e08c8302952b0aa41e64139827209023c9c22506011c0e21687030f252a4e14d820304c12a460d8816c937707644dd4a8f82320c12546c08505960eac1ea4a8b8b6e2a2633786a08f1b11ec242842d00ce1e34408871a8f6b20943da4a87870e0c7a542c1e905a20f52541c1af0e5b02b404640e58006039437c88110e592a0608b84d294ff045404649c193821da2411c823104a1d6a160c2c1011929f616b82c3011929ee056829901191bee37d878d085929e631585630d7129de40986fc94eb12143304a73881e176c2054a718d161a82537c2db066a0bcc4d386a094db17bc32582a5053e0c72535c1f5043d29a624e84c4812b106404a841694cf086411689b312ed299634b831294c719cc35b4a6180de1eaa52fc1df03c223ca52ec81b0f5b203c3d64a5b858a292a52cc6730d451eae3d5808d14af05641cd831e8f57093c3d54a558c561962529c15d01891e3e3c7842c8f570e6418e470b8e161eac25a4a51873e0e840464a4f8aea1b1a526c2130409292e10982409493095c18e4a1b8712286a523c5630d6d29161ce8302948708a41cc82fe94830e441e64a3f867a0ca444e4a3d8d6e28ee4e6881494730e541cb808c93cf14942ca47dd93ce1f7251bc387060528d627980ef028528ce19e8341115d26fe4df82f294630e941814a2f8d1628b630586a09457267c2e44a298d221a8a513c7fd103928961128304944719f447d4a2183da13e40a24a1f87261b1250ec9990b75286e1c5808c94331f5c3fe87ae942308a45084a17844a0bfa50ac7cf103d284e14b81ad011928461c782fe8e871c443a14a0f857e0232506c5bf14171fdc3e9c8190fa528263e9870b0fee1982503c70b0f921652502c52713f1280e1a6852d02f5280624e84b493ff0d3429886a493fb1cbc39cc8130e7127ee33a84b493f316544ecc9d90f5527de4fb82c5059223da4fbc89f05a622aa4fac4f101d2050a482c905002d27ce27d84f112b127c6423893901191f5640787d4919f233c41d80168e1b1c343d684b893df254c4ae86d712b11fbe27d84e712c91d363f7874c93db1acc4f5c9cd0f8d27a60da816893cf20943fa49e586fa1ada4f1c62d0c4e278603f842d0e42204c3c749df86020c140db81228f9b1f3c3e649dd8b1e276e40b89d990321f224ebc9a30fed27564e687f48fc3203c3f049d382220c0a4e8c5270396163a4e7c7d1139b209441149cb8fc2203c41449c98c56196a4e3c4c5138b20a43dcc80f0f711d8e3888762938719ec35188011383209440a49bf8e1e1d824dec5310d4526ee0f5808c9373200433d49b785a6075c1ea49b582b20c7a4d9c5a90b8d26c603782828e4f1dfc384c07f0e121c9a4d7c52d0b1d08c61018230935b076c0f7808c9357127433d49a989d224a24d3c75d10351c3e38787b0934b0a0c140820104c1268e40c8816934319fc493499f8fa2267641287dc8ecb20943b2499b800601fc37e88130e411c760bd817500d2053438e870180061bfe38086fe93331d7c4cbc7fd0fad1dd63888774932b20643d54993800610b437f880d0f21264621c85568ebb1c343ae498f8d221a82383c0030e121c1a3abc71f10221d5a0f2c35706360a020eac1e503aa02324c6c6410d89262e46888d507d612c221bc437002d262610e862d0b8d) (q (ReplayFast.packedGroup 6 0x1b5c2708b7893db27b42c54c03914e0d744484c018a4a1c3434f4bff8f0e1eba5fec47f038e279a4f1c6610cb6121423d89e297f7149423f869f083a1e1440d4bf987261b641e84bf796460f421bcc37b06f21c125fac9a30d451c36386881a97e70a741304bf190361eb425849b1859626c25f7c4a109690b9e17384a10e5526f6348833b13792fb633a85c897d718ec3614be984320c025f3c7910b5a1c025eecbdd07992f961be86b4833f0c5c189819f02a52f8e31486b497c3067418a4bdf8c4e17125eec9b116452f6e20285c897b30e4c1814bd78c0617e42d987970e0e128406684b497ab252c00a800b00261fa25e9c55b0d6d2b3e07e8ace97a308642e34385870a0e0c3904bcf839216525e6c46508d6197a407c7970e0e0b9440747c388f6148c2c545358e061f0c29a4bcb8dfa1d225e4c3dd07b212d20ccc19903361ada5e3c3dd07be0b3a5d8c6970ace2ec25e2c69706fe18bc35a4bc382f612e403083e500652f0641587a10b892efe3a38828977b180c3c84bbb86e22e725dcc35f17592ede23f89f8976b18ac3594bb38bf216ac2db4bb187021ada5d7c9d50cb51bee135826700ce092437d871a975b0f5c1e883910ead2eae1ba83770e092ea63e98782974f265c2db4ba58d2e0dc45234ba38bde19225d0ca0b0cb52e7e34b8a46973b1a5c5c74b9b8d662e664e284c2972f0a643244b9587d616ea5c9c5190a461e5a5c8c7cd0b292e3e31586b4971b16a42e44b8b8f0a20a25c4c02903292e1e1af86190d5928560058a14970b157c2b389e0970712842594b818dc61b3447e4b4f8c0a2aa239ac7870e692ce623d89e0964f17ac4fec0030ea60932085c0b902a627f40854a73939a1ad2537c5090dfd285600a80130f9d266e122899a9243119c3938408923b0abc33049198362030c092491586ae01bc13d491186ae26c2486c2c705722d3a484c25104260894102490581d204440b1813f1486015c0464901858a0f32473c0c1063d22de1a8831b078a0a02437c39d064921360b08a14904b0b7416f87009017202c18f481980a202ca406c35105760b2c40648138b560b3a408c55f0ac61e5c38187250e0e203e2d682ce82c7043c0b180c4901b286c04681590641202e0b28434901324e412882550016004c3fe48078e0218243c8480586ae2ce2401c69114dd005e42a80168ff721343fd47e990ba1fa23f1c8330fc51f3e42c87ce8f8b20e43e247c1907e1f023fec84712091ef642487bc8f4f21443d3478f90c21e3a3b8c8430ee110ee2378a7287c7010c1f14231808208c2207c46f081d102e237840a881b11bc206440988ce1022203c467080d1016233840488130f6c204440787b6101a202c3db0809005600a843a8017002c21d4013802610ea00bc915002d1fee48680168fd3247400b47e390de005a3e7c919002d1f1645b80168f83239c00b47bd9212005a3d3c911002d1e3e49080168ee3240400b4435886a005a1f1c3e3002d10be217801687c30f8400b47518ee21d4239fc7710e7d1cce3b887328e331dc438c442d8f8a10b203fc7c500fd000e3e280028e2f1f1438b44a7901a129a3a5c80d0e951df6406877c8e47204c391477790261e3a37ec8130df91c7e408871e83fb1ddc0fe47558eee1d523a3c80f0e8d1e1640787848e57206439540bd903202f204ec7cf01391e963e787bc8f131f3c3c4444d8ffa11323d1c7fd0ff51e863fe87e28f0f1ff43c345ed904a17b2286c8250a1919ee403867a8f33202433d4795901619ea3a3c8050cf51cae401867a8bdb1fa42f6450d8f821432253c7a3094d1ca63d384a68e4b1e9425347238f42129a226c799089910b63ca842c83fb1d1c0fe40bd8e5602f204ec729013901fe392807e8e3f1c7c03f47058e4601fa001c70500051eae1ab87aa951b00fc593478d88ca1e32536c083151929ae2398a6c942b0e1c50a4035806a29aa539c3e314e5087e01c821e821300dc084422180720882253c3dd094d18de235863689131194244463588d618d231cc46b0c710fce1ec83f2809b00d4026404b806a012a204c03b0811101e01d8406880b00ec202448788ca121a245c4650915043601b810c821700dc0854a83873a1b2a53dc47314f5126e2388a8280bf00f402f446d88da126a24cc46d0931125e2368496824700fc0914125807e0492090c03f024108c614d82308c9311cc324458188e216021fcc3e107f10fee1f083fa87fb0f841fe464b88e6192a2c1c4710b0515fe238857e881f0f8c207440b87c6102a326c4730c9910361f1840c960f0a7c5834b7f87261b741ea4b7d8c5626ca5bdcad10d452de62ba85a094ef000c53b872e8dfb1bf40014b7780a209023b5c76b1032209a5bac05714b52dce56e814910422dc618a876f8eee1dba3b4c8250ed1284e0568a1296df047418149b982ba0c7a167c82513710af616782bd01192db6127831c96d7094418e4b6984a608125b3c2c701192d9607186ff82a6000c37f873a96c7014c0a24b6180ae2c5c0a3845f004e01f25afc55b099d2d7608f830296b70c0411489ac96b3117422f828096af19043364b55842a09025a9c49d16a32b2435144d1823213425a7c08d169b00fc02082fe9697114422e866c9693015c09f4b47869a0cd44424b4582d20c7a5a1c2c507ad1d162b6856913c1104e2c584130985) (ReplayFast.packedGroup 6 0x4541834cb7822227d265ac11909be1352649c6d30d8d2b5e56b8a2e8a4314846494cb38ce61a8228ec51d0abe162a658c647072a1b12657c115028932b60a381ab028532ae14582870b8d32a61f584b4994f04a446f4ca584161c02651c0e115413286141827b0c26098264fc1e303a6023264ec157193706440c6845f00f532660ef83d698eb287c637c39307a20f3c5738a7a902f268c4ca84b10ce21a922e7c8170d4d04a609488b3061a173a51dca3b0d6917fe34685ff0d41126e16882bf0db228e41e8849b0d8d313637781e707ad30d63008a7098671f5c5384c2f872a26b23b3c7670b9127ae35b89eb0b1d306e2018b12975f2ebc35a4b43904e1f4c2da4b218c02306a44ec51f13c121a65c7862b175d20ee4e68c088b9f30bc434867d11c2173c46c84f90bbe237461988d7082220ec2ec840d1642238c3458b43025222cc18588cd0dde22743508c4d102930ce2e788d9168604a4459830b119a1bbc6198c6e8b9f30d42d485df1686237423f85cf11ae100c5d483eb18dd173e2e784e90cfa23843428c748b9f19f447085cf18dd2ea62da8ba9082d30363478afd181a1a8a2e7c60107d614942e786a70cea2afa5a1c67d11c2177c30088dc913b0c9c1a0834b168e233444e81df1685325e28d8c938d1e1a8a645c995096131d6469883b064e0d041a58b47119a22740ef83d107ae1d5c08b81bb09a531ae1b581bd079930c61a088cc939718ac4e54c0d93461eda600c5650aba27825fcc7a10f5d2b0e2ad8c0c949f14b411c4129825231ba4c5c1e303a62c8c635423995861a9a094c5df11ba08e433e88e111a620ec300812911a2139427d84f511ae21a446c8c8b0a4a1eb440d86a70d3e0c9c1a08b4706961a2c466889d17f2238a094c67d11c2177c46e860104720fac09484e909c221a446c80dd0b9e19c460041298bbe237433e88e10c021a1446b849d0b9e04a446c45cf87d6104430084a90a4a262c3d787ad132e206c2da866f0d3d08e62ec85df0472237433e88e10d0a180446d83411076178c468840d13561f5440d8c7514e223644718c331642235a11cc6850cfa23844668c3111ae324c4718393143e293c18088d90b9e236c2ef88dd0bc608e446883d5037a320a64ac0af0851324e2ec8c3111ae19f447088db0bbe23743008c4d0fa226ac6174c4d939a267446d867d11c21a2c31586b3189a2d7a61cc393143e0c045e8c62517a130c66188c3911b13246063814698731a1433e88e10bbe23743008c338bc630e2618cc330cfa238429288cd0d0a234c41d860118621eb440d86a7064e283c5a34c318cfa23842928c30991f0dd41bb89e0991b18bc31489e095bf12742928ade9917127406e8ad293bb27743514c8988fe29525ffc1c7135d2fee5ff841c825b18041f58c01025a2fea643c7890839310e62187c8990b180456249db93b61a9a641c60108fe26ac4f387cd0fb1320651d8a7093972e3c4e585ca98ff02d40844c7d8f9a104c2584c7b8d3e276c2c54ab98c562ae255dc62b157531e63eb86a698ef10a41f285b498eb19fc46a834118e714943534c71985a1322637c67f11a931b63ca82cf0ec61ea440a82f3096e16cc3524bf997f20e4c36c81d318d71d5c1e749d993b2163a4e3c301060a0dac07e89c70d71019e38f871b00cd31a60a38c67817e0492632c47f0b25318e4ec84b098af1a4c62b4c61893a130a62fc4170b8a26743c04bbd8bf22ef262ec0fd0289316e3158b8f0d721a4c5c24c5988fe16a430183e914aa282c2da4c578d2a278262ac563170a24841f4841698a7209c416882b0fa61e243d185bb083a197c103804505520902628c6750b89313e34a86b2989b236c2008ab89673121459c4c4b8cea16f2624c7d10b5226742e24c478ab61b0a622c6050cb5310e4ca84b28fbb1f742e24bf78b8a1f943f087a51052130c4fcc671181103ee06b81c70a4e27e207ac0f5000e03ea507cc4117ee2c8c0e98a0f079d31060f18c3f85a20f5a61ec49d0966130c61dc9950f6d30e64688129986a16a424e812907d6145c2da8c37943212c2094c403093a16a41f58ad50b6a1f443ec87b50f12131c26184170832156c23a81290b3a13e44344c358bb2236a619c5df11b930c62f1849d0952262a617c5e311a130b63d287e4981b30343614c2b91661a444644c29864a0c741a98168984b1d1c40d4c1f837a051a3b9c7a30ee5137626e84ce84070a6c101825c85830b541604c1590ba252448d885b01ae30542ef897f0bc617644998979081a16a41f58c1d12ce138460f8c21130e308c2ad830f11f630944ca87d3096a12e44fd85b50a0a082c1088bd6984b1f7c41385c704323094613c30d11913096180836b070e1aec34b88e096b72d6c1ea4c2389c2133a610c4e11641307e3158b21130d30761f585a908062b5450087a90f5e26743c385c50ca2105a60dcba10b69306610c8a9a982f10143be8790982b035c4b881c70a4e3052393c727080930562ef85e312fe2edc4994a7f835604823b3c7a10ecd08be5918301060608bc53f4c13894612944c9456b898e132425287010f2215ac38249d58d66275432c4c1194e2303e4eb865a981b18942e24c0b932e20743504c098ac61aca603c6a113ae1962602c5b50cea12c239fc31501720c4c18a85e902a61cfc3cb4bf1893e147c5f886a296f3))) (q (q (ReplayFast.packedGroup 6 0x177c17585cd077719f44bf42eb8b9a0eec5db85df0d0a17341dd85e319c621544a1892f072619fc6a683030602287c3638957037208b432483eb011a25d42f985ef05d60b442d489ab0b760f543058207014209fc4554bfb87d61c325dbc5df19f92de61ce86c496b70c3445c4799898e1e943cc4a8987ae0f3c1ca8c9e9403127429880d7159527761f5847f17f62a724d6c7a50fb11d9e3b382fa90bb189462348378c0a083455b8d008f63035c60e45cd87761a142f1867f0cfa33942e6885d19ea24cc4ad830d01ba23246a683930d8e0c0c0dc808d05a20f545ad8d07037a25c444c8527176d17363428ce50cfe0eec2f186010b9a210c6a58927061a22e46a68393143e1b1c1818c6f0ab606e4193808d05a20f545ad8d07037a24ac445852513ba19c43d845cd8c021a14672867f077617344238cd31a2235341c98a1f0d8e0c0c63781b9064e27c41688b5b1a0e254c6a9888c8e1b1a9440d87ad0faa30122e6c3eb0c02306c40d82eb155216d41778a8885d70eec06e830d061e1a1467285e30fb61f643b1870f14020bac25c85170a4a14c438685cd13be20dc1e783d707260e546878839135920de16288370935277e1a589de8b9b0c9c2e689df841a0bca386c68519ca0eec4798ce919ce33c44438d4d03aa2de22e6cc030e1a30842ba8043081a1734361470d911e0d7445243bb8bc619fc33e88810e1a0eec433830b19b617644ef4c1b87d61eb43ea8d051985277e43a887b102e21c430089ab0faa206c19386a70d4214c4348886306a604a21ddc70d064e19f4440867f10ea178c43885df10fa18041dd8305060608b41ce887b025226ac3488c0a877719f444086850bc619fc38685df10fa1804438832710ea20cc07e85d910f610342d489ab0fa21ed44ce8c3910d60eec43c8c21183621da386c70d102f177c43e470d90e620cc342881710f21c34435849b079e30bc1eb470d8616219c6a6867d11020d0440b88790c02178c438867f10ea0fac43988330e1a218c0ea8d570a2e2de443b85d910f616a420189df15aa34b406382190322030c1824d57868218041f586a710361eb43ea84b91a0b0bc4554470d8a62333c38686a6902f19f444086850c02178c438867f10ea0fac23f881710d60d041dd48178a4a1804439883309360f3c1eb8a39037a341440b47dd8fba196263cc52518f226aa2e7c52d0396173a1ddc47f07752c564ca89a316290eee29282390d4e0eec40f87cd13cd277e30089df043234b62d48d470b9203f43ef830313460e7469686a087ef0fdc0194ce7801a00140078ce69aab00fc02083049aa711fc6a8481793ce205c3e44d51838e14b42e74d4f959221ba6a6c22907460c026a5c30f11d1352633786710b9230b42634d478c0216a42e487df0fca268c3d286a10ce2131a6a2c6011816340a5f6cbed098d350e33e89709a8319f44ad4d199a322d4269fc335066222ba69ec303150e2b260618ac89a77016c5914d39861e23d269bc38706a60c0c18082291a420b4404681b1150d34be31586011a5e196c1b587f50602267410c89b293af1804292865b13ae1a7a69ac1f9043d34ce1ba86330d6934c629282ef05e21a9c52e8ad29887072c2938c429a5f1a2c30088689a5b1a440944d2b86fa2e7a608c60118211ec606b85310f6212ca694c3b313b9349e47882af1149347e24e85631a3e18ac10c89c69a4b23bc15788a2998f180468187d90faa1c3c40d8cc6986718046198d029a4714c46764d2186a6327c1e64d198cf2346268fc62b136627e43f080fd10520c0c1b58a789a3b08643d089b28dc31b8437686e312fd1b8647b86e111f5346e67d88fd0daa23da375c6eb0dde23da68cccd705e5345e47886ed12c5345618688ca9a2723bc371895a84bb0a7412e4d11861a22f2687c30d1181343600382169a1719cc1794d09870e0f3a683c39306020f541148c9e931b0e544c64d05864e0d3462088629a0718046804721870a1c842b386b6895b1a7c40d87d50b7a12b44e14d018b5216da621cc430b1d33fe33e888098f70c2c43346538d16158c67f8c090caa194c63d4cff904e20b44d187cd0d3e195c2c54ced8c021a2c6764cfd861e23da67dc6d90dda260241dc83b0f5133e647986ed12d933de47786ed12ad33d633e830f11f533ce3008a7299e30c3c4784cef861a22fa676ccdf0d3d33665918cd899d70c3c4764ce9861e336c45a4ce7861e1f0266cccd90119339623984710d85338e18688c499c3268c5174cdf8c5620544ce89b293f3158c31589b30fca1f843d2882913f2131266ec2e106fa0bea66dc30d10d5336608d830296732ce432a85ec80eb03b403a818e959306c4091424b8f22092c38245d18ba21032539c68b0c5629c46088815076229ca52cc2f30cf22b2452c4cd78ec21d74387881b16f5335643a8cd3861e23ba668c30f11e5333e07080d510e933360e58c638d162fde29689dc975f0d3419f88fa95db1a2c5764b9b98c6162a3a2c68b0c022ebc314862f0d42321440a8479090627343a286b68e5b100c2b18bf70cde19d45cd41a983521cb230bc9470c2e184450a4ccb853a0a841024cc9866e0c52663cad10d3d331634685fb0d41330e25a8cc18cea16d25ebc5b317ae127c25a4cbf8432090265ec111060932ee23f858a97cf16ac5f34cb985a20afc591808d060f) (ReplayFast.packedGroup 6 0x9cc1368275063e02cc231818102d1059619281b1185104be0b28011000e10e4405825d064504ae1ae8bdc81f70cd407d838711bd04363da899d18a2131a07dc32706960f3416288ac808f2d6c023894510ae245c18788f9021a104407d812b0b8208b432f88df04a622b4162812e84a7181410685670abe11fc16d8331050e162432c86610c5e0ac462a8b850f06094c1f487d30b5a16e22c4c7ff0fee1d8c3e982f30b6e16fc06585ad188d0a1e34b86050c5216ac5d982490bda1f42129c605041a1e2c3c187630fa60bcc5d985bf0196311a097c56312ca104423f812b045a2ab44a388590c9e1abc39388df0d2e0b6c09787cf0f26084c52d836b16460e3c1028045013e029c12182530c96174c200841b0f021da418c8a6502920c9c19a833305060f5c4c188970d56064a097c22d128e21640968b308257193c2f240fb821a1abc095882d0f1211fc3e68c65025e10741f58959038e225c4a38859061e23e42c2864f1a6e237c16d828701f6283a079c0f30f9d0a1e41687cd18ca071c44b830f11f20c9c1ae8287041a22b2095c10d08fe10444a38859061e23e4327812b115a0b1439388df0d2e0b6c5da8977045a211c1b58b230d722e7c3128965155a04b43e7821314b6174c1028045013e029c200824308361e043c287690f96299418c858b0b120ccc0a485170326225a423c64f08221c9c46f8697176a1cd655989768e6703746544727870e0c0411685e48257043423f830f11f234f44bb822d0256237c32fc387060104ae302820d08fe1a5c198865f18ca04ac1b586b68cbf0cc430287c90f96268c60d8a2f0b672564177c681130504ae16d830f11f206f40e3812b112e200c17989830ebe0d843d183cd05521982143c82f105a1d8c3e682f302563192096c21516ed043618788f9126204342ed89770c5604b43e88bcb115a0a1c4b282ef060a049c2ed89770c5604b43e88bcb115a0a1c56487c712ca162440a85a9150e237c34b82db1812209c395849d12b21a044c18335186916261ae835f112e2ffc4c142ef8c56086453389f90fc203f441486b30d2e28dc46f4287928e2164143822514ce1f8441486b3176e1ae434b898306d6237c1af89d7150e28dc06187cf0d521622096c99d139a299c54d86b8821b24c44a288570ac6159c4b2812d05de0a1c456810d083f176c4bb410d8c562f2c69e87d10faa12144ce87f91572043439342ef8ac625942ad894710b20864116822512ee18ac4d987df133a1f4c4d187f51a022f2c32c865b05de22b42c382a90d4e260c1af85b30f9e162420f82fd0d520f3a20fc41f09ad16ce08e841f19b504b62b189650ace157c498894710b2251448b85f70c02181430185f9130622b4096879706be176c4bb8ab90fc20a1c11482250b1220a43e7894710b2251442b811d19b228dc04788df178a1c222c4c229058a0854141806d16b9107e20f84d2850f0b144a38859155a0a1c3e7805516a90a1e3c98d3b14b504b62b1855f182d043630282ab0cb503ee34086f280931a2c30085290a3632344ea4047861e23fc33f804719ea04b4477404796b6011c33f88ff0bb203ec4aa404797ae23fc5ad8d4b1a5a19fc2d985c1061e11fc2088047108e341c689895b1ab2103469e81c71146355c4eb87c706d60e1c4e68cea808f00e4396862b08fe0bd406e8ad9179216a462c83eb008e2a7462984b518be295432f86710942119c2fc82870d662e4c5c285670b121ccc024810d083a1cd40984ad98c5611fc3d78787132e1e8c32f82a90b520fac56c4d2d91fe11fc6968cf495b3107456c85ba808f1fdc3fc89950fa61e140238c1a9a9723fc5eb8b5b061e352c315803f107e0bfc51b89b306d604a46adc7e110522e726a5c5c10822103423f8d2d1ab633d25ebcd5f1a962d6c11688ff0822010420682191ab62f5a6afcd4b16b608b46aec67d12f1356e23f862b0b6626cc3ef87e5133a26543e987890f9a1fd452a80471aae071c33f8d5992b624e457a888c9aaf31942ad84dd1a81011e2d480dd07d62f2462f841d13f600ec233804697af352c67a4047808e082c5eb4d4b96b608b447f867f025a341e23f8d2d12a903ee4a0885108fe04b407d897915ea224a2d9c47f024e18ac396893b109234b44b38af50dc6223c06a8d0702521a5c16d83331a7a22944eb836b0d6a20bc4158c530ec61e8c17985b314a934f63028bcb14162952683c3871a0d34b6315868b0c02295460387f705de1f4c681440b8086102a5aecb2316ba023268ec22907320c02683c3551a7933c61b085510d5923fe5ad85e311fe331e33e8932979708343028d0095eb1b8c1b08a0e93af0d7c57a48ff8bc623fc42082f50cfe249c06e89d70bb224b24ebc62b0a4a1a2c3008ced198e275c14381f5042234c410f84a117950986141827f06a209825adcd050bc633c45ad4d05861a231a678ccf10cfe3442678c1270cfa04b46024ceb973a04a2629c5a9105634746294ce9879e0f4415f8c9e825b1a2c096472d8c561cb2673ca1915513386670882699cb1ed42614bd397a6135a66dc11d09ad2e562d48b9499a712040e6859498f712042c94ac18b522b02637c2f90b91311e1f483ed132530e618281b7060130be0dd84d690e733ac4394c2799d231ec4354c2191020d044354c05984e22025dbc68b0d6517364ca8a9e85d7)) (q (ReplayFast.packedGroup 6 0x238619488e09b0b23bc1a0895a9b07233419988869a6f0d8450740fb864e216407d898318eb1b4c63a4bcf8a82154450a40419a6e010432f40fb90b20d3407d8bcf112e08a464f4999933216f26c0c229011935fe1ad831e9afb0ccc44c40158016004c00a87bc9af70d8444b4043807e010c26a498b93162eb26bcc9ab14321cca5d3c75f0bee2e9a62acc551aef1bbc36c8972939308641b582fe8d9b2574366895a88df11bc4e44d1388de344a054c46f01512c7e2378b1e951311bc544412b88de04aa5b3c46f16cd34862378d20835311bc0d44cb988de32e2674c46f19d12bd62378af49a6f11bc69b4aef88de2bba5aec46f16b9283e2378a0e931711bc4c5449b88de126a64fc46f193d2eb62378bac845f11bc11742c188de0b025dcc46f1771002e237800a802711bc009441388de104a3abc46f0ead2436237890c901b11bc406401588de0052591c46f1645284e2378a12963711bc58d4a5188de294251cc46f14712a362378a8c961f11bc58742bd88de0af2571c46f15c51eae23787aa94fb11bc53e49bb88de26ea50dc46f14350236237808c83ab11bc0ea4d7592f20d0447a4d7391620d2c4c34d71831a0654288816c9adf01dc13d8b59005a06526b3ca3311f60d2c44f4d4b975e22641a0888695d72bac4c34d3b87ca12f2526c12d149a1f3a611c12d0f9d2f3e1a0833511f2197c6534a278bae33624b8c9970b69253e06e8940929700bc2144947930625c42708966928719fc4aa46f78d5a19f437b49418cfe256a49fc34105dd24ee4bb85df12e924e64d58a0b0cb124963e98bca91db0f9c258446f928e11bc4a548d3880616e2439c485179d139624e80e1096513760ef890088df11bc4a3447181960364383446f88e211bc49f8c231276178c49288d3128619fc49c8601157611ce4cf89aa88e321cc23988ec88df250c469846f12761cb42f1892488df11bc23884cf08de11c426e89390d16234c4a184e5124a180451348d38bb22502239c94f08e611c436c86c290e70d044398d729177100c26148739a76234c16d869112860eb41858873128e22ec6b3893b0c0216a43508815059e12746a54d3b928634ec4a78d6f06e622ec6b88941076234ba6b7cd3b129e1a2c4a18d6f171e35ce4a08d718bb2251a6b7c94f0d16250c41389a30e6d34ee2398471150634ea6b6c6070d4135ae0ef83cc9ad319c45da4d6788de11c427484d09acb0fac30084b114ba1a7a6b1c4e9099d308e23784711845358607e84c89abf085401382829ab3137c2674c6b8ac6291c635858e945716a42018a2b1355289e2928a271355355e1a08a709a9719fc49c4d3b861622ea4a5c67d1295250e4a185df128d252633e8948941311fc5044ba18c562e844538d27855e29225d0c62b1a4e29245d088a49a4f0eb41578d2717431cb44504a498c0a2e845e549c986a6310450d8ce89293252c5b388af0bb225e40078bcb0b5218143e887d5133a27343fc8d3b11f634dc4648989129229241c689c894930d4c007868519d125261a9894b16ce22bc00782a9056231344b88949149234824a4c91b1292216c1b5838d130e295423d8c5a9a772f2c3ea87f90c0a0abc18588c9044a0c041ce89c89a5b0c2c4644d13987234740464d0795521f543fc847f0cb131466288d0099f30fac4964cf58ebe1d744cb881b151533ae1a08036939327244c34c7f933a273455c8bb508022d7a5b5c0dd10fd29de53b8c7e96cf0d5c5b38b6a99b325f43008982991b273459d4b67801e323414b8cd903662d9a66cc25106ae0c8a646c251001e0d5c10989150646332c0d9808c991723cc47b88e911fa1cb447a4c658c02258a62cc6010b7d315647e86d711e51b6e4c2896f0db625f2588c4331621314e1c4832098a318ac5d04c478ff2196a614c52517bd305e0b0819298270a841204c018c221ab25fdc6b705261aca03fc07f0fe12fe63058bfa97e3232433e88c697bf0d2c305820d17bb1a4457f89a70d492f36127827a9657058418f40a9807a0f5c1e8829701522caa5a9c53116a5241661c8301040a0a741d4481186ae0c7a311c1610a2912265e3881088270034482412f801a04ba01bc5250d161a8c40a89cd18121ed424e85630986206c3d684b1103e1f342098a47052629a40d1846b006e163c2c580990e0a1df4203843f0e3e1e6c31584888c3f187c2198622902311a4408480f87b2203a12ec46504b9278e5e689e297af0f64623498b86ba262a5e4c46b19192e162348c008b9f11a45c24347868e173a577c00d19b10f761ee8c1295c73554571433b86762bba573c3a515cd2e463478bf0825b0b1c096498d8dba26324d8c35d1361248601d89208dd71bac67c4b878dce2e1a50ac9471429058e07481628ba301042e8443b808610ea207c043081d1036021840c96ef0d5c0ca819100e605743c74273929e002c1394b5b893e1284383877f0f2e10145ef4b398a1e160a598c5a9093a100c1f585c915b32fe425a48ff880612742d483eb0b761f443ec87b50f121c3c2638419096a03f402280c70285237e10c8b8c908f0b3c3e8480b85e216ea3c5cc8b0f051c9e2ef89808d570954191465788ea2e422f6c52d0d4d16e623f84168b1308fc1ea42878106015c092814484eb0fb410885ba84e7253c00a80130f1d097632b8b3884a701b40038031004a) (ReplayFast.packedGroup 6 0x3f42b1885903ba023468e8ca7174a209c41689a30f4a355c2648cd908062c262f0893094d733ac488895894c704646458be1112e2bb440a89cd16122bea488c0ef028223b4571418593ea03c41f1415591f201244888d5514ae061434081548def298c1794185809224446aa8a57045a03cc61c8301054a02341d4805703ba0d6c2eb814714d6192c37b85f3030a0c8a52bc22d02322aac5568b0d144a36641f1491180921a04488889702aa256408c84d317c2295a488c68112b225dc64589651a3e25f42f089591a3e25f46aa8931174223fc68e835b1221322e2c980e71915349e3158d269baf00f40a14dcd94d2132420189269ac303c43e7415592ca158c0aa4a578ab637c2488c207041a295c16088ad011a18644884c8b8232164c5558a2501da0f8a63dc11101ce050a5d0c93112b22e846534c718e5e22a22c7c7b51ac2163a5e7c40d19162aac47848619582100c638473991262254396888a8e5f2294450872d1155068e0d184c48b7305646f545938232050c0a080a715c5073604d859282ab375c44b40b98e8e1db2024c049039a25cc4bd8de112d237e447e84fb126a100c279895d05ea049c05c889b1bea13ec49a840309e6257443080fd16261eec3c381098bbe26041f585b8817312740e5833f01c2149c6e684b30aba15943d487b30f5a1ed43a1881b162605d405c81090cfa1cbc4c3873915ba0552430ca2510c223b45e7805318f61e3a6fcc1cd130937de25280b5098d37d609b80ed01ce28943c74df38426090415c82c701193786274898495b312741f58ad91575377e24e8ddf0fbe1c2e1f5870a9bbf177c55d896c98f70c141148c7a9bb3158c0638dd901da039c3b88403187a19f42928ddc9b571e845c64cd38bbe334c2b1849d1bc2373439688949b4f177c4ab4d818cfa259a46fc8df0609334e4938c8f8e5a255a55ec527157a2a9a63dc08d02af055c06241cd8d0e07325dbc33f111d2e865d28403105a1e946304b898e5a005a521cba112c52726002805304ae0ae410a893f845209020e6c1cd12dd1cfe076873e8e931bf43a4821e8b1f27342c7473f81ce1fea0e6c1cd11f1163e3da899d098619c433a86b71392172212bc05301da2e220e6c04904ae251448b885712ee25644f984df1262073c20185630e7e03f426487b70f6a1ee44d187c71052163c4c1893f0d1629c459e8afb176e34cc224851b06ee073239fc95909be073c2b1804912ee27cc498840310b2245c4a28dc3130624fc3458ccd112e31ec4178827105a1dbc4d187a514e22cf42648afd0986112433c8a43194e0dc439f4a4381de23b452183030736023263dc56315622bea0e6c63113c2073463d48ed80ae077409f42578092095c48b885712ee260c1a0868b0a4a00dc59e89650fde205440d881f0232103449889cd0f5a1f346698be115f62f4c4768df297c30dac54b4bcf97c204fa5c4c13f159b07446d5425789520124566805d1b0203f401f8111022a04dc09d89770fde158c6eb8a69112e1ed43dc87c710522e94653835b191e02341148399063a095c14a82590f9e09045e78b88991f158c42b8917128a023c2f0897d14f22ed43e186930d2a323a6c0cacd00ba12a43f785631bae225c1828ddf044a369a617cb4d1b020bfa5e9c67117a52b360248c2f095213f408c840d06060dac44b8acd1be137ce35a8d330c62173a6f8c527039627ac3388dcc985f12a427e8119185e039c07683051bdf08943e74c2f895213f420681191aaa0c0c1828ddf054204fc02b8c2f011930de2d483eb186e16ea666c341199937b644b84f31119163e34084fc839f2594279895083332fec2c7858b033202640e74deb83a2063259bc00d02ba2cdc0464d719ae206cc0c644e58a4e13926f4c22d1536291a630c56318c1379e16f81089bcb01cc3fe4de381de3762646c58109ad194e2b18b9f138a29a2024c5d91bc6137c27889651262175c4b789850ac623e442b8917128a25f423f893f05de1a2c64286010566194c6ab8049102a0ddc6464abd8f5a2af26f1c22d151e17644ac896f0bb2259424e89850ac608b44e3cda1138d3786494888b0ac6375263ec49d104e20b44ca87a518f9377e09d8be09bbb039c07687e89bb7039c07687bc9bb3039c07687fc9baf25646eac49d1b992f860ee8ae28e7f2f8439f4dd3950a367a529c11314a5374620c80950095373e02982409b9b03846214dcb915e0d7444c4c7587262d3463a4dc988ea105a6e3c353194d32e61168cb89b8b181c11c4dc38d02256232eca0b0cb9370602b8a389b7f07a459183029b7b0d3444b4dbb81e236e6029814688af115c2a94db780ae05126dac1e903ae02326d9c119146d016602c81469b6322b430d8613142936be1f58ba89b5b05040a3811700ae02326d5c1dd01191b5636a86d712d9188e40286228fe318e400187f09b5307746d3c13f1b4b03b407387ce9b47031c3028ad4949704b41638a4b0f9d368631280f29b3f355458d8b0e9b3b1034555404f809e051a6cdc05903ba051a607cc0f0d4136660298b630286284c01682409b2f17642f1840c9b2b039c3e04d939836206a6c8cb6f0f9d363e1c986c681e710ec2e940eb81d603ca618c6430ba5238647083351861238647088fa9b07360c6c6c33f065222126c5c04111b536264b3833511ad361e4ad833511a9)))) (q (q (ReplayFast.packedGroup 6 0xdde2ec88c306eb18ac608429b92ee22b4517860b0fae3402094cba502520dac54b8965093a2d3434583af06ee0dd45c1829b0602089411682291376274c3e7801900a604fc0a380fd09ee2c3c047891710ae25144bb89311756100c4128b130f321edc2d789a31aae1a8c224889c891f0bfc08a8111194e24244868dcf0f9d04a61b583b1170613e40948303060204440ff848f005a2e82247c5df175d0a6e54b896506021274063868b091e039c14d448f844a1274063868b0f9e03b414dcb510a62225a094c36b170613e449d8ba106e204a41b58303022a04441808b4d07622eec099869d01da009c18e829b011a177c5a28203058e0a0c58b848f0c392d1621c8b4492770dac5c184f917420dac1808219060604540888119169a1a2c34e83af076212a41d680c702662f241b480f9004e177c587822d121a178c58b847517362f3c642893a979f2cc4697892e973731945cd4bc986d60c0c0888301076203b45ddc5df0f262ebe11680171a5e1e9a5d2c3b106d621fc2ef887d060208b4697887a8b97100c5898c2d0b952e865a68b0f00ae07ac0a34b9b92c629cc4b04b838d5e0eb4254869496ab090c1334b4b96b2117c5a5829f13492c3661c82c104811e7e3b787b28d2b00d434a8b0d11e50a3e14785c68e331c643cf4b0d90d6011c67e8af18bbe23e234ac0350d2a335255ec825094e0b3a34ac695157a0c3c5784af789420b3a578c035102d2af634a8abd15e20dac1b9830f006a21e444088670a4a1764180887b043233b2578c0350d2a2af41878879110230843458525167a20544e687c6957b19f434a4a538a82305a4f5c3ef097123ae291847b0b291f1e5c785d910f51a5601a830f10fd054e34a855f0d6d00d60a988fd006a2bc20a9c153006a230418588f28e7b100c2d4872b0f321f7c63741538e7a2bdc0a9473d82a619fc01a8a6a8e731ce444743b9918a22fc39688b882a7054c477803503330c2c45e415394a6054c55e83b9064e23ec01b88f109d2049c2f1832711f600dc4788525167a207c3e6881b0f5a20544e6868b107a23ac4748aa70332156c5c94511861622fa1dcca5302a60c9c55e830b006a232401b88bf09d20ee20aacc1f0779054e5298abd161a00d445a82d911f61494345812702a623c401b8baf0bc623c424e8563107a23ac4748c7d18121f1c0cc415394a62af458688fb02a62ebc576881b0f5a2a9c0aa4153961a2af40a981558bc623a20a9cb0d110e294c55e8035116a0b6447d85250d16239447583eb16aa055428888cd11c20df456e8b151722205440d88270ed21eb43ea86b51762299418a89eb09622a742f581530cea0bc439e85bd0c121c0a288c51116ce1f020aac8fb00a603b410a81550bbe06f447b85d9190623d25aac8fb113e359c106860b145e2e0c40d47c78f8e1ed41678c610b86176447a4b0d94a62af401a8b55061600d458688c9077314945c9855b07712e4e6cb84ce9717178c45c4b838faa1eb462584b096ab13a41858b0d919233ac45f4abd806a29de47c8a6b8616231a025c04b08392476302847f1239294e33e8a5294c7034c5f7446988d611a435c4a5394a60c2c47c4a538cfa294a52bc62b149128261068605055e28245a74a53806a231a521c5631975253618e894d06451e2e1f5878b082d289e5e48c570d6927ae0698b8292e31ea4258494d836605a248fc67117351d460ae86ab00250ee634583b9075e34a21dcc68b15f627ac41383b917e91bde20085c88ca71a5c653451181ce294a25ac02b07f5115e224850317cd07360768d94830b1ebc3378970812f025c0e6415580e606540c680330a22115a084c3eb114100d601a867f096902d608c8cb50b2628940c24049842a1e3a01ac155096a2a940aa895d009212d42ec865312d212744b9897b0b52253448f885f05ea02d420188ff07d6177c4c0810908fe1e043c18ba918be26744ca85f90c5a2b042588b930ea200d2210c421081912d60aa89848753347c4be41f183e205120aac04902aa0ea42f185d90bbe2f3a0d2c67f12a502d62018127093a0fac47f8419041608443c087830f6a265458984c3096a069405a8a76875301240aa85d9075219fc4a986f70bc624aa37bc5d90ca6257c4b588ff05e2377a1d4c1550cfe05542f1815500920ea432985df0dee223c4a8892912c625260e58abc8def158c66989551baa224a329cd9715550ea60aa83a9008a014c02b805d0cfe012464581551aaa1bdc07e8115011a347409483710bbe194c4b089511252258c1f5847f17762e2c20e46f7944a1bdc57181408def039c6ed8dd90f4d0ea60aa867f02aa178c02481551aaa322c513811501fa31ec521808d03ba051c0768a570dee1e9c4aa879319d6177c1d4894912e91bde2b180c71bb2373411287931be61efc3dc85df06d631c43b18829067a083437b4a438452347409483710bbe290c329c563174a194c41689550f4a3732521c961148637cc15c8b550f79295e08a89611bb608946f985df1485289e63d8143144a03b46ed87a70bc637620aac15512dd27166b484c482ab23e40aa804910b2260c34589c514ae25946f488271346289c6ab49c593060d044bb8a6312ca158c4e28ccd112d27164c18a6b01fa33ac4ac80ef0ac62164586814700ae01744988b0f08060dac26489c516752c364c18a6b022a) (q (ReplayFast.packedGroup 6 0x1d342c7897c891f15b44c1848f05351ac62b6887f053601744c1868b06821abc1d68035025213bc40a8821139a1d8c35a82f30c4a031c0a181190d621d32247c56d0682123a2b4c56d06820dac247c5e1156625f46798976853715b409486af075a21fc14d889714d60dce01a854709de03bc25e81e112222e840a3811105fa014c02b87cf174a2414109845b12950a6e2b68a6b0ada21fc09486af075a00d4277874512ca0bd41b9893113060d0442c894510ae245c247829b1aae28bc66c88ad0caa0b242908ca707360e6448489bb011a104c02b8495162e1f3c0138146853715b443f81290e8a259417a83731262260c3458341128a215c48b8815103627343c287d50d6a189414d8ca70ad21954025897c853715b443f81290d5e0eb401a84ef0e8a260c1a0885907360e644dd808d0826015c0a282fd149603cc14d4745996a1cd608c8b0b0819123e17a856d06e624c44c1868b068221fc35783ad006a04a42778859128a215c48b87351aae28bc3518cd9115a145c32a85d70b52103465a89650a42329c247874b121208a43e889bb0b76104c1f287cf01e212f239ac56d10fe0bd41b9893113061a2c1a086af075a00d409484ef10ae245c40a89cd15f6156c3a2874b194e15a439a474b8ada21fc09486af075a00d4277898306e6273457d855b0e8a2674498834106222acc4bb829b158208642474745963a25921b9c36b06e2329c2b68373118e21fc559898306821abc1d68035025213bc42c829b1212123c11489bb082636ec3e7471580620f8232ac5d712ed04a62b6812912b115b633f8bee8a430d043458569167a145c6ab8609198a0b6c2d485210f221d2c2b687d104ea1954105880707ba05345b887948cab1f443ad8aff0b76031c69d456d8ed226744e68313158234cc69a456985b616a440a881b0ed226744e682cf0faa0c4c5608d33094a09d40fc874888d303c400b404b8d160d0457d86b50e8a15b42b4862f0caa0acc234870507d21c5462c82110095013e078804e97df17640ab83ad0cfa36144ad89550bbe33cc4ab4be789f200d25f0c03b007217225eec5dd1b392f3e30485b49793259c08c888096b726e43d340cd8c02359429780cc95f3369457c480b87de180c4054a27893a2d6a129c43104a511a62348a2684a7020c1294bbb8a363032586cd5516192ebe1a68c62821f003408743df87be2f9a59bc357166d2eae0028d98974b35546894b7796ce2dda434c35710d1095e00282569693003c6f94a53866a2f721adc35b14a51d461ab8750896b07a45a4445b88b612d25cdc05704812e0e4848859045a0c14689811118452d3601f811f01192d0e5c785a916852d165a68b0e95f3065403987ce91bf100c3da8af911bd03361f58cc30b6a033406d8be694e71d2c10f4a6786360632110c1f904410f661ec83df0b6921a60ae88690321271e25986750b8d21a629d854b0ea1055e18781288237046c0ab48258f26364216ec60107d61a8440d87ad0faa330a094c2dd025229aa087c9bb028e050402b810f011904a62ec81289017330425b412985ba29ac16e85df076e04a4400c30b11850ede18588c4825304a416e83b70cfa34b23ccc30b1171147e02b814688af0abc62242dd8a3e04a416e85d908ae176c49846b1845a03ca2c7c22d0d1618046ab858f1029115e5c185d91aaa08b43588305023204444b285d712fa115c2c7866f0d2e329c68e8d131376015c52581471b4622b2398c0530f9d1ac65c185d91aaa08b427189650bae25f422b87b50b1e1a5c65383051a2603f4088813d14d2292c35888ad055e181460d8c4688af0fac24e894510ae245c11687a90fa22a842588a6305e2038c55485bb08ae271a2c7c9cd1b421ad216ec51f02520b742c7893100ba2e0c27b897710b21cc408c8111022a2594207849d0bc225f44008697194e34743cc82251be6349c45648018c5616a442c8b8f104e20ac3e9872b0f422f2c16d8a67115a329c5258d128e9b25dc2f083b712f91cc642c8305028a08a44dd458f8bbe19f42f1892f12660edc49642dd8a3e1044206880112ee29cc55589650806163c40585a90806127417a899d139a0b3c4128b8d1a660b74398874d043d163e405866f133a21a42c74a739706147c271896514e6202e3d487d10b520fac4058aa094e7100c3da8b1301fa237e4ce88de92970d8c0ca4825893a0bd43da858f059e2c4c2b68de690031044206851f170613e42ef867d129620044bc897f104a259a4a5c4f9155520062ef880112ea18046c98d5690032e0c28f85df09f204a434583b707d6258c47f82f105d2200249dc3eb0c02302c62c48698d6217121dbc6010d1629cc1db886891770f6c1ef85c48f8f127445d451f90fe04a467f85df10fa1a2c1a0860119021f1a1d8c51f0d4504a61b9812907622fc2412c8ff05e22b621d8c12906d60ebc1d88300891f0bfc0888ca71212123c10a87ce87630dac1d88a9712ca2d345c18219044a08b4114840f0f3225dc4988825113b031c5984825845a25dc2018b4d045226ec112821913a61f3c029813f01fa2c4c6d587ba8f3326ec27b805d195e051c0a2808d017e124c4a587ce87630c0c180867d01fa046410c89670bbe08b44bf89790c56178c2e58932875f22041bbc67d10fd04a61d783b106e604a446385df06ee2312060c0c10649) (ReplayFast.packedGroup 6 0x25e4300891f0a2e19fc555895512c20fac24e84b11a62339a48fc977123e34ea4a1cb6710a22d6a48fc977123e250a4dac5630f6a27342628b3b01fa2ac248fc9771aba3384461891f1a1625dc4da88511ac6258401b897b0db20e4c5428b0e99c3247c6858977136a1494606897510a2338444980e116f61f2467c88a90bc624b46b0847f0d221a2c4f388db12f606f41a886d9059533e629282d9123e342c4da8ce11126038466b89de99c3247c6858977136a1494606897519c20d4c1ae88db115228a4303881b0f5a359c4b0849d0962178c67c4d679ad2306c4964ce19a16077c48f8977136a0b64292885103220524670836b036633cc58f86a319322054410881f0ede1b644e687cd062a25ec63588db12c20e242748dac99c3342c0ef891f12ee26d442883cd1ace126c0a0897b09d233824dac851064e0d3419a834b136a224a514c525145135b602b8d9e9a1730344ba89770cfa25e46ba86010a4a1a9c40d8c1b1a1535a60ef805d09ce051a4dac8db115229844da413b9b6a04ec5084d6783220f340d88b1e9ac7214408c84b5144a28446da8aef027e014c3d3491f923e25da58cc5f10f21252e2738b18923f247c69d417d82fa307a165c3d707a20b2c50d491f923e355c6ae491f99fa25542f1892d181a25d423f840d018e252c4b084e90cfa133c4bc83eb0ab6149448f8d609297178c4968cfd12aa031c6ae8c0d129625d26abc33506960d3446d8d5711513586292892d181a25d423f8b7b0f92162c2ad840d15be358c4b04d57912616f607380ed0b7934ee43d8c0d12ea011c175897a936b0d7450d8b6d13690b5e1e883d705ae286a69ac361193134ce36e8dd29a530d4c1c38d6a96b701bc0398a1b16b5349e64f8c1f049e05fc1404d138cfa25da685c5e3125920061ce8800804b009405949e58d2e279267fc3391ad933f633f8976981b177c4bb4b4f981a2d3a679c6910d16236c1c6897a99d70afc1e74ce587ae0f441c88b1e99c300dc4b04cd592f6012c47a4b9b844a2e6c6cf4cd3822223b46cf49c1862a27043504ccd86ae307c0c945ff8c0216d20e6c8e11ace2d9c0e6835716ce06540c8807302ba1f02297cc5911f102d602e84df01690ec62ff852f07621e42660c2db0d2e0b3a65dc11309a91e76296879c93a70e4c4e94bc187ae0f3c0f48a1a97332f0435d86751731266e34b831514ca052c0a6899a994b07a41eb4c8b99c22cea640c7d30e5609d45e74c7d8cfe369a5e7c4a509460f745eb8bce933f2b044cf8d0097832f0435d4c7b841a0d2450e82f307d20fb43ad83dd19c929fe09980bf14fd2d1e5a38d7c98e307fc07944478c1a09ac22385be98df19fc4c249c58f6a27344e24be58d2e2f92632c1191489318e14e85f481af14c434f881f01ae1c3c25c4c618d220b3a62cc5df11ed09be18f826f06491a5633f8694943b287417946958d2a23f25eec4e90baa2f72629c67f11dd312e0e38bae988f30943524abf957e1a7a3cec607069e1a9a346c68d0bf61a7a3bcc7790f392dee4ca89a316f5311618e829f0d89097e12f8204985b158c2644b6d87122db2611c381062a068435b441f8c4e107a610c255101a0a0260fc357193e093c6294c1980960c3c4414c1786fe0c4c14686b4982318046a28cf51a15188621884390c41303650c8aa08d7326744e68b7d18322e3a144c6b30d720a2462b4b49844a2d220d5c03f1bad048e0d5812298171f5c2df4bf583d636d401a407f88d601fc31b46b18d6221ba0eac21503a92fbe4d1833a970701840bd4795842a1e525b8c6011aa52c762f188a0962b19fc44647738ee62472585c60b160f08346804ad7841a3512533c67f1145297633f88bc8be30844652452187de2e12184c22907460c22257c5230a3212bc2f841d5811a07541638520936b26d404649eb80a2085401940cd8c0203324f4c7c907d62c524ddc7810831252e3008ad50cde0b7246fc8df0fa103361f58b910b6a19bc33a873714ba0332488c20d1551241629189ea91670b6416d88b2874f06b41d34807873a0c023cdcb31125d0a7e2f9829f0c911e56036827e8f0b149c0ba474d824e0baa3a5cd790ce20b723a2caa118761f1a398c91710ae251450a843d13c11c7e28989e88c1f1894541452f8a5e183a358cb070d8919562ad8a688c1f183c35343b18d1e0ec22f8c3df0b750b96172824714c916f65b387a68b5f003400287e28b1f19dc2de4093812605ea2b6c5f1064515a6106810e8a4301bc5338914891f1c7c3cd848a883f16bc2e24373956625aa159c2b3090632121b8c45b097904a628184a30985012e187804a821f182c56b404b82521a04087856d00960a6e2f0897c821f15b4535810f194e0dc42b689311306012c4be887f0d5e0eb401a812909de251442b891705ea1d141b9865512ca148444b410f8ada21fc35783ad006a04a414d820d115a29ac27789090732347442c89bb021e1cc40a3439981d23582025c1290d02012c2b68983068233cc20f404b82521a042b6829b041a22b4498864f10fe04a44a28857122e260c66c834119e6355c4bb8815103627343c287d50616231c3a28b8312ca329c1b8804a853704a4340856d14d615b414d89830ad2123c1cc8ca705b61ac46ab85e119b10e662b4856d10fe017435783ad006a04a42778859073226ec0a285e10232))) (q (q (ReplayFast.packedGroup 6 0x7941278253011900fe555811909c6323201ec641072a1b22007c53101c20d3400782f30ec21d74387881b15a21a92007c6730cf22b2a006c52507d618040c286710cea2afa002c00d000a003c42c81ab0ff608842e085e30ee200f43f1803f0842010c3de403f8d0e216201ec00f000a00340d587fb044221642f1877108fe17042d48089010e020401e84e909e61a243de89f10e5a100c1f5849d03f61e3a01ec859001e001400685e30ee2170411081ab0ff602240438081007a00fc0a281bd0aae19f40f887e9190627c22e0c5d910b10a7e2e0829e800731c400147a78b82311239cc5c1174519ae2e087388ccf32e4001464d9566000a324cc31000503ce07980028c8f2c0c00146459962000a2eac5d5000508be1178002845708ac0014227844e000a321c647000518fe32180028bcb1914001422d845a000a2ecc5d90005176e2ed80028463170411845d78b8219222e9c5d3000516f631f8002881f170420745b98b8219322d7c5c10bc910362e0840c8b13175c0014421824e21640078005001a1cb4175878e8443108442a418587d614946b28185096107c642c8087010200f401f84f3146a07c20d5c8590356138402141ab8842215442c88490cfe2164110800f035613e418685ae8357003c00680050ffa216401e803f035620fc51085e30b5e210c2ec800301ba30720d5c00d000a00f401f830f106605140d581e101f1155e42c867f007a001401f800d028a06ac0ef80f888ab0e3436244218bbe216211fc45508d908866aa883883f7281c42e8c5e8007344c00141f7841a2d3a001c00319fa2552060c7d70e6d000e4bb89790b72155c23a858911b61a440608003055219ac642897481831a4411f80c111ea16e435089bd11260d7430588a88007030447a81fb12d621ec0f6891f07aa0dac2c488db0d220b6c23a823f095216e42de890f109e205441087650ed21d8c18a83130486000c454835d112603840a68aff040e07dc1108a21028e02fc07c8019004e09fc2fb866712ea301c562828b164d088611f80c111ea16f42c488db102a1d9441087630d2216e416d836b0ed20c4c00188a906ba224c07089cd10a202ac2108b231472230c4bd8b5313ca2d7c4b0400386d60b6c43d80c111ea07ec4b581ed121e21444278245048e2c9406380e301a605040a3800301fa02ac3a78b231186088417d4589847e21ec0fd896b018223d448f85b903da0d4c1a88893115214c4070858907aa33cc1c386a31186208416c876313bd162623a85b9055219ac6e289748aaf25e443d81fb12d6030447a891f095216f40f685a70b4a145c2ad88010aae16242dc80c111ea0dac679838d0d4628f44bd45579002247c0fd896b10f6030447a81ed0b7a169c2d2850f0ab6145c4bc823f10a2236c56e8815104227343b18557028206e43d383d506d62bec6e0897a8aaf236c43d80c111ea247c4bc81fb12d607b4063802303162bfc07c89910aae0d9c103801108ba117c16283d517e609fa400c91f03f625ac43d80c111ea07b42de85a70b4a143c11f88511442051c0dc80bf031603e42ab802d004e117440083670eae0f54059827f053a0232400c1fb12d621ec06088f503da16f448f85a5144206e442887a707aa02cc50d47a7818223d44288b1e847f21ec06088f5123e07ec4b581ed10a20f5c58f81ed07a20f5c0db823f144116e606088f510f607ec4b58851064e1e9c4bc8d5706960d3419a88a91126236c4a189770b721d5c62647a783f625ac06088f50dd221ec06088f5064e07ec4b581ed10a20f5c1e88b1f058a0e2c454833111b516f60fd896b10f613e44bb41d586aa2f041e882d11435030668989790182236c34883ad1aea25dc2ef867f0bc625d44aa892d0e6e18046c940c1981a25d406088a912ee012c48f897b10021b143128d1312f2181c2f1867f125a255422b8a0b122103060fd896b10f603040f083570b7a2d9c43487a700e6065429d854b0016095418e80c103f625ac43d81e106ae16f45b388690f4e01cc0ca854712aa055c4bd85b910a20e7c0ea40c1900230341d68d1313d20da443d81fb12d60c2c4bb804b1186247c27c867f1a3a25ec3628ba11b3e0a7c5d180c101f200b401382c704fd2006025880112f527a64bb85df009625ec4bb891f100231124f3c69119fd247e0fd896b0dde1b5c66a487b90f607ec4b58d39061a25dc37788c30bc619fc2ef82eb125a25544ba897b1aba0fac06e88510c021a2c06b82dd11260c9c50741fb83f634ec4bb41fb92ee178c0fd88c3061623d448f892d19fa25546898979165e30344ba847f123e145c3008c1b10361fe4353869f0cc20c9c6798a9483f707ec4bb494b80ba04646df894a87670e4c64941fb9aba2ac427d892d09e6255448f85170d3a2c3c6ba89e90d3a2c3c6ba8585006a23d448f8ab109e615540b78c0d12ea25542748961093a13ec496847f0a2e243c42789e70b160ecc0e2855d16220e7446d82db15ba1a4440a8d6113861da407180d306260c540fd86fe96232ac448f8517181a25d427d892d08fe162c2ad8b0f0b0a00d434486c6961f161448f8ab109e61a745888c0d12ea13ec496847f09d2258428b8b2f161e1f242c58a430ab625ec1c986d907aa2e5c3644b0f923e2ac427985850d3a155428b89a315ba362a558c5e3125a365c60689750cfa) (ReplayFast.packedGroup 6 0x251636e82d3079d250e0ed808c906720cc2ab8ae4926f07b40a0492b892a07ea491c5a1015e1672488c5490d5923ce27b81ed0b4d23662328c7a810f0cdc04348c18d222702448c697182d21ee34b8c228e9300e43a447fb869615a23d3c60512211ac61ce86b08deb07a44a1403d8dba00f2379c08510f51bc61888b46806b1b9c01a45858b0a1bd22d2c5850de513f62c284fc8aa716142a944998b0a126224bc585092d16062c285808aff16142bf45558b0a1552066c5a50199167e2cf80cc8b47168c06645a18b4203322cec59d0199169e2d380cc83d707ac06641ef83de03320ecc1d90199076e0ed80cc8adf15bc066453b8a76033229cc539019914de29b80cc83db07b406644d989b20332271c4e3019913de27b80cc8b331664066459b8b36033224ac4950199124e24980cc8923124406645978b2e03322bbc577019915e62bc80cc8ae715cc06645718ae203322bac5750199123624680cc8a87150c066454b8a9603322a4c5490199151e2a380cc83c30784066454d8a9a0332377c6f1019913be27780cc8a8b151406644f989f20332372c6e501991b4636880cc8dd31bbc06646df8dbe0332270c4e1019913b627680cc83cf079c06646d78dae033227ac6e9019913ae27580cc806b1b3c372803488d70d5437385dc88cb11944a2446789ea0332232c5d9128a178c491867f126e11ac23384650b520fac62f473f83020f5234acd2512ad00d601a8c190d291bae0b088108d2b1a5447c466586a2252a2e0c3510b8209ea17bc35103a620043ab8bcc84db09b42e041a58db20e4c1ea40cd819a25ba095c665025503360668991125622440d289730e7e23041858a5f04c623cc60183cd07ae1bac46c833512de315417b85d88e7f25cc4958891034a26344f8896f0f4e1e4c3fd873f042a014c03980330bbe178c120822910b2023440c844f092d1e9e4958891034a1e9c01a898d13e20e8c15e805716921fec12b82fd02591e9e4958891034a26344f8897304c6300c0ef8d29079a1e9c2ab87fb044a2dd24f8c11101ce23b4669808d185e0e3c01a498d92e624ac44881a504c6022c0e8811504ae26343fd873f19a600d46018a40931b04541098a1717360e4401a4973834a0b1c16288f3006a0c2c6cf88c092db0b1c15c808c92bf0b1c6cf413990a208a409c8a10925725bc49585d892a71ebc33789970bfd24ae4c885a90cfe178c4a9892b0a6203841f584b90f5e265c2ff85df12d90bde4c8868b05ed1e462d4841f171a17143c8829114e512de1f584b70cea17fa46fc35116d9229e10d86fe90f30b6c19a8691032a063428b8b728f4f001c07680731ae11de61ce87a6890f044452243f3887e0fcc3bc8486908f0564046467b85c2318228fc1e90a3d17761698854834b06944b745d587262a145a241a590f219ec4608991114e06944b6867f17ba08342ee895312be24ac305849d0baa237c68043738b52211c68041a59322229c30388790cf623041a5820d0bc624ac0d289730cfe254c49d869111b20e745228c6506e603f44b5895e834b229c2f1892b041a26441a5868b1276069243cc96f019b26344f8892b12da21e44c88cd105d625cc06681a493e3178c4b749e98aae19324c7c1df07a919ee453830b12de2634106899112da181c47982d9069617642d48d0318661f6c3ea89971aee1d8c40d867f13be254c070889108de2364348867b09561a924c6c5df12dd24564c6808c8dd722440c281e307160e241a98b6700de1bac0c68b3706361fec10a89148dd722445b3838711821cfc186887884e317043ab827102b2224a044c34d01111b5619a898e85ef264436a8737102a26744e6830b18aa2e3c17b8b7c8dab1bac36a804b12e526f60eb81aa810f0b94043499b90a2051205ac0b5081a32d24c8cd4312dd0a560c2831e83530d541c3831d150e001468482950351262e1aa885492f7193402b855692f3155c1ea4977872634ca18cc2db01c6038406989fd14de0c624bac3c5060e060249ec25712170454046484b99821f445e540d786660bca066c68b0c020fac06b8891109624f448580cd066a329c0208d0e819b03343eb8c3492d7100c58989ad13550dfe34b837f0c662e6239cc29f0e721e524b0c34d15d925563da899d17d925363708ad30dd5252e165885503ae1d5a4a1c2d1162d24b6008825116ce253248fc5631895243e4288b17030a2402002c00519c923d60028d3683ab00140ea48db800a252a09dc005027505f6002817c8597001416548c3800a262a16bc00505ad22a60028d2691270014666487b800a2fd2434c005184121760028c1e90b300145664715800a1c5242ac0051781199e00286668f5700143d54851800a36d2427c0051b5911be002846e90930014544412b800a04aa421c0051a4106a600281a8907f00146744839800a2bd2419c00516b920360028a0e8937001424d4801800a327a3f1c005175908be002822e85830014160475d800a2ee23abc0050ead0f8600283e0886b001421a4437800a10da2e0c005101910be002842e8aaf00145914421800a284a15ec005163508860028a5083f7001451c41f1800a0af20f2c00514f506ae0028a7c830b001450d408d800a02320c0c005163d022629886a6810f0cdc4cd40818c02255a021c00506ae114422e807302b206043ab8d6f0506)) (q (ReplayFast.packedGroup 6 0x1b9c371879f1b4a25f444b872d09ca24c43d4805d18ba2712234c13d12ea0864112822913f2214454c8a9b00060eb423489830dc2347c4a04469827a25d410c8225045227e44288a9915361a2c41b84690f3e36946de803688d3031c1d686ed08d233dc24e894d136a1ea241bc13d12ea0864112822913f2214454c8a9b0ac6000c327872d176a169441587a10bc620da55fccaf03012a6e00183ad12ca376c36c86e31a2e1ba4447896912ce14b46764a99823236dc41949f990a2147c485814092eb25d4120866780ae14862ab8b4489871bbc4be413d827a017426189750481130e09e89f30fde127400184fb10ae245c27b805d027608641148225098603f40888115026e1f3c2f0808d12fa023c21289f900662614035806d0da6225c45689830a4e1e7440a881b0f6a26743d684c5136612c4313862d0a41130e112849d00062f6409f89851b4a225c27287a9098633042e5ca37194d04f6001840d0b9604f41b5855707260e1c1e28057194e090411282fd0d1236a425a8985112e031c1cc879f0d2e149c27e83331532260c3338b511397209c5e9413d8b9604ec0018a97027a086418180fd022a1a2449889cb13062a6637385ae9397060434489650806255440a8d49079a0c9c34e89cb0fca1e9461689850d421b7466c49cb8d122b044b245cb800613e427186df0dde13bc27a893112ca26144be89591306100c345862b139604f410c8a990b9504f64ba82ff027a09024e5c00306d6155c1e289cb00ae32fa4bdc96316fa25a22f6c957111a256c30085ec906f24bc5be89348f3f0e644ac46678a622dea117c9f3194e2594570898280d30cc441b4003845a199c001897b0481000e4bd822f03d21764103822d0c9a2a3c1c9879f0426000c3128a9b0d0217640be85db157e0014193836701de051c2778a891596260c61a80690e6d2b2e4c1881d0f46180432c847f12612afe2ec858902fa16942778147018e2ac6653898319b2200a54dc6670bb61a0c544893112b222b455986051a6a341c27a479f845a2a3c3268393060a04441b5822f03d2021404785d9040e199c2c4817d0bb62a6c00c802d0052085440c81471562192c2198439092e2a442778599031e1e7c559c93112ca2564456889711bb03845a7479f90a6244c49788dd12c626044ab88ab112a0b6c651879f010d2ac611680f2953710dc32580f2952b13bc4ac4a898b1225f24f6c985112e24c4653895912ca1a5c2b1852708fe27b251ac2410272015c4bc4445888a110420b49b983d6076404643a78d861b1c15e8221054a0e9a4a5c1eb09260332454c4930b4d224e1ab80e7137208841cf83a103ba2cda234c0e908d121362d185a1092213fa3c5c431091a168c0dd85828c4713dc594431b96ce0c6a2e1c2bf10a1009e0c880270325130e4e687b50ac619d4261866f0b8630222e0c05d09e2051a287c6ef03da0f52229cbe916f90bde27a8a3500090a5616982950dde0f3a14ac6ef147909ce2d485d884e3031c4ef426d893a100c3c5417d845a197a011c69d066a0d346b988e30046226a024c6e90c69008e5b38023086610e412a87510f1e01cc10a85c080470d441368271009205f4011827302c2224c037829480472d9c03b819302ba05643c7802d1ade008c141824f08a602cc046404984da2d9c5bb885d02fe057402482f684db0d44454885d04da1174139850f109a188c4a5818c909b09b422e8273109a2d9c53d8a9484db0d4413689b1030a0b14544426d915221745b3835104da06141c3806f031a00b43c780e7152b345444148a982c22a54139426d86a209b445483cc952b2d9c0ae80430f1d2a265b3828300e626e43c749db8a5a0d344ed89ae8b371bbc2cd4a7d8cda1624312840318923402476c00d1549194623a865118ed046e08880e711da046c0464a7b81da039c3c74a738aea29be27084ce94bf2de45e8865e8b3b156c23a859c946b04bc51a4a518e9a2562520c3dd098928f62ab81ef000928e60a6814f132528d61e783d103b60602513c3970301281e141827d014206b60d68a0694431d3443a4a1b886210e430e41f183e219b2509c1db03de0232507c4950199166e24a859b12f1118e24a866c84c30d74461403180e2118c1fe803100120982503c29d011920262ba86c684df25b41d086cb036a09ba3f6c67d1b0918d61a882cb079e07bc0c2431b9bc618d2129c24f10120c6c04680af014e094c0198459050518d65b38191032a05746f244438fda18d2064c14d019205d2034c69111c5006e00d844300d116463e6859087730b6c19980e105e61d6c3b0899d139a1c3c27284b312c619d431585c717ca2e3c10c8a9b077111962328b188f2311943c8408788ca021a4f8c465179d0ec623283b093c311945de49c188ca3202144c465051114d62328534895f1194257499388ca264a247c465091d26462328c5687bf11941ef498d88ca289a15ac4650569092e232824a92e711945eb472188ca1c824b7c46518b5019e232806687bb11941ee456b88ca15aa1bcc46506f10e162328384922311944f0480f88ca203a37dc4650df510b6232842c8e071194381477788ca1dda3cbc4650f2d1c2623287088e0b1194382456d96d62562230c48d0b4d060e27a8910825f07bc2ab40f7892610a2009c183004e118407b812f0ada004a4a5c06f0309) (ReplayFast.packedGroup 6 0x144988139010e1f3c06b802d09e234744fc40d7827201f404387cf042a22b41c38897000a24c446d896500ba000c4ac8b2d027a035c09d84e5130a1ebc4bb8997179625f209eca1110a204fa09dc0051262236c4b28959093a03f406b856309ca30ec26240d780ba02f60f684f7030d021e1c38139000a24c41038003040207fc18e85e1100e0c9c1aa813d12f901f6002893111b6259402e8139040e32dc088895914222144339813f018e039c44b84e50f661d8c2e5803f85b6035a002c139040e000c208840d000a02d408c8db3142208cc5128ca710a2051409f84e909c6031c016891710ae25646d287cf104a225c5ec883319b60dac1c882db0666149c4c2808f007e156c17986970a021d6c3b08769139a1c3c18a86bb0972052c318863307ce2442002c4110272081c00182f500fa03f408881150302001409d81a5122e215c4b284030b520ee44ac84ef010e1f3c0f98213115a16bc5bf89850ac630b443087b70f761f4c3c387a10b6e2c2c13a84450b8a17f44c1863307ba1b9c47a846b0e9237b465382df019e053405e4087834a10440018087130a25dc2d74087834a04e410a88ad00320014001820700fa03f44b283b912b213bc2018857122e04ec08a81810e5a30b44be87bf0f6e1dbc3e98b0b13061b9c47a846b07aa37b4653836b0aae0b6c0478086834b01f408a80050276177c0018181034a13e427980fd0272081c13c82370773100c58989ad172909e6002807d022a060427c8139040e000c0e783eb0b5216ec3ec87d50e1e206c553888f1a5220e465389671b1228a2002c667000a07a4290400580fa04540c084110272000c0a3802d000a155c0c383bf0b5e06943c983b9097500162088003000a0efc2d78005077e04e40a3802d018e01f408a8181040e000c09381a5046a197c65384bb01de20e41dc82131a7e09e44b488ff12b909e622f82790ac6258a25dc139005a01f408884698cfe03e222fc72d1866259a1dfc14700fa04540c08b7f0bbe000c09c802d018e01f408880fd040e0bd448b885712ca1f3c4c2840303e6084c2b18c2d115a1d143db87bb0b5221844ac87d30f4203bc2db82750b8a225c2f3863311b20b7c3a44005828e01f408a81810222061c1c982fd000a0a5437785df092a292c2d3818b16c1001609c802d018e01f40888411040e000c09385af0dd219fc00280f90cfa0c9c0c585a10ab609e44b4874512b909e613c8c3312c61d144ab427997921d144ad4187827204540c0820700061bb428783cd09ea1b7c374897d064e04f64c18c33130901f65088851046605145088851046604fc0638003027a25941df84ef12b201f417f8219166101f609e8965077e13bc4ac8a1110a208cc09f8bd9130a031c001807d15b225f203ec55705a204e45088851046604fc01682950dde166c58b8279030e01f21dfc13d14222144119813f082212ec27e413d846613cc09e84f8846704e411980570aae0bfa09eca1110a204fc2ef8bd900060c1410c813d12a208de647895c827b031c51b8ca7144a000c09e8b3112d104f60018411027200b41dc82370a4e031c34b813d0806158c61e43b994f6376c0738b88846f19ac44d413d8a4e04e4208820700060ee44b44139800611a409c83bf043208943938237028a04fc063845f027a1e2c4158ddb12ca073c44784f912f617343ef482b8e4e04e411b8145027a04fc06383bf044a086423480031b6620cc27484e3152e329c4c2879f12fa36a41b58b9d0c56225c413882b0a4e26543d089c68f171fbc4d489308bab03a407887bc827b117c09c8727046e04fc0a283bf044a04f4002846900060b4c1ea85e10aae0e1c2ef80c7064e26143cf89311b52329c44b896509c616a41f582db153e28743d6820d103622b4576835f1305117e09c8727046e04fc0638145077e086400185d50ce613e441b8b31126101f603e845f0f1520de11b81390e4e05142ea84f915291e6e4978b3112ad08de1df8139027a015c11b89788ce7017427b81448bab1754339829b8bc60a6a339c5d5097e1c9c1df82190272000c33988370aae015c25a8145018e13f42ef879b18f920de39383028ce719cc1df4727877e08a409e8726877f04f409c8005146a06041df83068ce704f433f8139045208941cc867300a604fc393c11505fa2a1404646738baa04e409e897d0f9e044416984b512f11756234813d0006175433f85e30ce6257449a847f001a09b44c3852711ea226a339c72d1a3e249a2eac139027a19cc1ea85d50aad19ce09c8181022a04f400283bf05fe08dc09f8caf142e11a425f8003130a0e64315867309f904e62e181388ddb2afc1ea467380ba04ec4f983d5000a06041938115006e285c09f89831b4a075444b8ca709ca1a5c41d45d5800611a44c2872d1262017409e81e905a22a1412082fd028a347c4f944698baa04f609e8975043208a4112885113f2031c54c8a9b08d21b746cf83930dbe1b4c36c82d1079a1e7c4c18327093a149456f8cd70ce60bcc66c8d3088d304f44ba8219044a08a44fc885115322a6c1d68469130a1c9c62a8b8114f6261c44d80230a5a1804353881b0f5a13945744469827a25d410c8225045227e44288a991536031c23486e909ea1e7c6d28983112e1a2c1a68b5288d304f44ba8219044a08a44fc885115322a6c001856308d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c0888cbd027e086444e411b81062d241638111026e1f3c03689eb01660f946e440d7827204440418b4901ae08b40968437085e10d42ec8a1481af04e408880831692035c3e780c5858e031206bc0150272051c02585e301ae100c063811101062d2416385a90232378c23480f1025a01b44f7895d0bbe0bf4059867d12ae11d44ad86c5010218943ee411991fe2cc41038cbe81af04440418b49058e02143b88935025a177c36b82fd0e721b12062c06d016a02ca03ec1eb00ae02cc0a3807d0312169a05ac49301ad01c63028d011416115a015c6770cde0c5200ac0150056139c39a80150056137c27384e9030e01c408c84d70ab6031408d8931016a2562062c015023200ac2748a250f9e005408c84d700a603142ad80150056137c27384e9030e01c408c8a25009624c44ac8985057a36a405ac89713a21f244ca8aa712b100ae00a8aab002a04640b58593151e08b420680b515c6077404780c7043206f40c380710056012c2f18959130a225c5228527194e16a416d8857122e103420085c90fce1f7c3b18743132a1f4c179820d041608442f0871d101625f20b5c0c5002a04640a2805d00ae2a3c114822d02d602320c3c0c5002a04642718a8f045208b409c8ae3011a19cc0b5c1bb081a134209cc05703d60512062ca97002901c6001801500e2000c00a8119144a03143e08139152e2eac116840d155504e60018138818b000c06281398bc623e2062c003002a2ab4116840d155601c627488f8805700ac08c800300e2233454b8a451a3a0e6c04680570de605145f388f880e300ac08c8a2500060c441988d83113e046c4e487c080570ca408c8a25005628fc6c6811b1392233a015c33f02322a5c1cd8d1d011a015c52286f3027e00ac025889a80570464512804b14f5005600188f100560cf40c3800311e200ac19488d7148a045403884870f7a367c1ce8327114a2cfc486806d042a2edc1418ddb0dd61eac22e801480e300ac0c3800311e20894403823311ae0cac452402b830e07fc0158225100e235c038896507ca177c4b180c11b0100ae01580718bb22592015c18700e232f46b681ff0e2a2c344b183e1005e00ac00180c51a9a04e2062c1ff030e01c465e83e1005e35b438a8241084a051c210830080e307fc03883e1005e061c6b6822d045200ac00180c5027208dc4b141399252098c478864f0b5e0804447822f10b213e40a340c583fe01c41f0822d0b52086401583e5120e10441fa85e112a2258c30285b50fa21f544ce881b05720ec43be8bda80e308b4015826303fe061c0038111090e06946cf8a3100ae0b7c218816b00e225441fe85e10272258a038c0e9018900ae0ff8187000622940158487034a367c6a68057058e0b7c219845900e2269413c836485bf001c1fd8cb707fd00ae45281ff030e35b438a83e100560904096896d057a0c1a015c8a5030e35b411b81ff005600bc09e822d05be223c42c893d028e0b1c21280b30b5e113c27983f885bf22940c3823712c608b42d4821903fe0f940b782df05ea0d644b386010b6a1f443ea899d103626cc353862512ca14b436b8b7885eb0e7418e831f0e3e04ea16fc22d03fe0f9446b80c1057309e44b340c18b52180434880c10b6909e633e8964846f177c4b24233830e32f46b68d9f187204b45a487bc83ff061c0ff8d9e845f24745058bca83ff25942ef89630bc624a42ec8187000623c402b81ff114a1814100888f03ba2c1c3ed87d50ec6206c3fc891d09f219f40a38967018e32cc4ef420182de258c33e867f0d0a0da44a88779027107fe02b808312ca177c4b185e3125217640c3800311e22d241638201025a085403680330baa376c4a8888f129207fc36b81eb05fa19f440c86c512ce11d431286011271080602b89650bbe258c49487bd022207fc4b2867f12a106960d2818683ff19f43438967028a00340f541a59bb6334a0c3c00311e2012c4b4411b951e08a408d413d857224fa09dc29f0d9504e646b888f114a038403440d7892a16ba043c68b1a3101a616d806880fb2d842d3400583da13bc0a34003800a01f42f18667134201f4001811909d228444cd400380fa178c0028929093a04e400185a9010e035c3b881ff04261e4c32f88a10bbe0e4c55288d1109624ba06bc0030b52127403e85e3000a04444e98a11146e04f449a885111a2039c0a28cc1111613e405ec7a909c9021e03e85e3000a04e40168215027a04540c085df125e19f403e85e3000a2284499834b000616a409c8207179630cc3e88935133a0e4c36c898f079e297c1b3407d800a24c403e81df010e03bc2e0408780fa04e400185a9000a24c446d896512b212740438da504261784456897d17961f4405e8393070e26146608ca6817b01f44ac80870f263692043c07d03be000c09c85a9000a24c446d896500ba081c09e8623022a06046948ca705b602f46b58087064e0d841ae8983115a1494348860b095902f61c985e107522612043c07d000a24c402e813d022a060469481df028e188c46d8d6b064e0d84117407d827201f400185a9000a24c446d896500ba081c44b8087194e035c4ac8b2d093a038409e803f0eb61d84660870f130a13941c980bc81af04e416d80051262000c25480d7018e1e7c10985e1115a01a44be40d7800a24c427889f90a3e0e3c5a2408780fa) (q (ReplayFast.packedGroup 6 0x127451583eb15422e543e3860d0bfa12c46fb801f0412140c4c9402f92fa22b400188f90096261400a8a45100e0e7407e8219045a17844988403009626144308d4912aa156c40a86c70d9e260c1a28a2c8013000c47c804b130a00240178235100d00be05e8009005e0044686402f800623e402589851b3e015c05e88ad194e0cac0048207055e005425f89170c0a00bc3e78019005200b4035813f028e03f4027864d00ce188c277893112b22acc24e8aa907d605bc6b887d10fb61f641b187b50eaa1c3c34e8a6904ce09ac25885030492112c29a40678c9a0dac00188f9009626146cf808f10ae019c03ac5db1261019e302832b055e24743ff87f70eea1d543e983bd088e099c13581cb038a0914033406b800623e402589851b3e015c19582af002a12fc0de81eb00d619341b585db077a1dcc498406b83ba225c0f5840f00d208bc0708931018a2562017c8ad0c0a000c47c804b130a367c02b8ca70656081c15780150f2628941b580fd005e340403487db018e1dd40aa804f86560abc027893113e61274035404f8c0a25ac1178a94805f000c47c804b130a1e4c1128d9f002a12fc07986250d7a1b042ed88ad0c0a23e4653832b055e24c40278983005e28246e1402f840e00bc49888ad0c0a23e415781eb0a9a1a042d1895908ea1974554404f8d22303a017c6811565002605e800311f2012c4c28015097e00246a68075005e08b42ed8cbd0816013c3e7402f802a22b400188f900ea329c195802f093a012c4c28d9f055e01aa03ac00311f2012c4c284871bde201a035c605041a2f2c3ed875504d61f6438787d10b52023c48b82db00d20b3c07180e10d361bec1f7844b096100be00188f9009626146cf80571a9a22b400a84bf12b200bc1208cbd100e10ec05687cf194e013c03585c1018e01a2035c00311f2012c4c28d4d100e005425f843b009e193c2d7404f8c92097a017c959000623e402589851b3e015c4568225045a1f3c3cf8111196e050c498822f09dd002600188f9009626146cf8015017a00bc4988053115a01ac1168241015a028c03a8431001212a41fc8033018e07da004c60500a6002400188f912b21e7c027803309de0f941068a0d123901d6029806b045a0904051800311f2012c4c28015097e02f4017840b0c920024005807512b21e7c1fb4075800e020c00188f900962614035822d100e05b400a84bf017a00bc2058649001622b40298241015a24c425480d7041a2acc2a5807481af02f44568003141223e2035c0bd005e24c4456806b000608bc47c406b83d602f40178931002a100c02988ad00d6051c09f84ef01fa256458989250f6d01ae00a8009115a000c47c804b130a031c3cf806b026e29140348ca680d71274201813901fa2c4c38587b6805f014c00188f90096261400a84bf0bb6103c03584f71b3e07ac07b802f028d01ae00188f9009626146cf800311f2005425f85db081e014c00488ad055e18142d480c512b203a408d806b1b4a225c5e58a1909c901ae0478053000623e400a803300d6028c44b82410396035a08dc49d07ca00bc2da813f0fa21f643ea80fd0f6a1c3c3fc84c50962161c33040e9811e000c47c8053002a06f40ee80ad112e035c12040c589e20fd464a804e817b031405e80e90f9e014c10a813d023626e42f0897d02d613c41cc83f5195a00cc036808c82d7256400a80c50f9e085408d85db017a014c09e8859112e06f400188f9009626146cf808f1496035e10c849d0b52012c4c28857122e139407080d70f52310c653899d0ab6183c4d9411b92620854029800311f2012c4c2801502d6046c5228807073a03f410c822d10c216bc2ad86c70cc62a0a0b5c0bd027a216444b801512b205ac1208219045a0384598416b800623e4025895f1309046e05e80c5000623e4025898512be014c10a813d10b2090411685af1b3e01b4650868106c903a605e800311f2012c4c280150222121c65e83091b3e329c10c822d10b207ac44b80e91262046c56086810fbe2fbc4c1411b802a12fc00188f90096261465e822d017a367c0f5893102220b1c02b895909fa050c063811881d3000c47c804b130a121c6cf80bd02220c2442c889703d6015c4fa8959002a329c65e822d011e08640de8857122e17844be85a901af127416d84e501c21ea43d68c43133a0b3c3e585650aba171c34c88eb0c5a244205ec0c5000623e40258985002a12fc05e8111090e367c6538057058e36a409f8145112e031c074879f065a035c27e84e50396149c3d9874302f601842138b16818b000c47c804b130a35b40b540bd8f9e014c10a813d017a031444b8da500e624f40a3842513d502f63e78053000623e402589851b3e292c10c822d1262005420184bf000623e402589851b3e014c06b811b12b213f40a2814701fa36944aa80bd112d046e00a840300a6013c1cc813f01fa046c4aa8780818b000c47c804b130a367c00a85db00a6000c47c82c700da2c5c06284750846072c4f5879f140a13920b5c011044a292c6cf41158ae214e42d140d781ae07ac0ec808d027a08541148b490096045461782bd197a1e3a06bc0d7009604540a284f91b3e261208ac111022a02345a4813d042a367c3c740d782d6035a0c4cde3111905ae27c816b045a32f4525416b89f213dc49884ef12b2020c5a48015018a) (ReplayFast.packedGroup 6 0x2dfc40080f5046a17844988b3112ca2dbc4128b7f0dba2b9c04680a7014202bc50988010aaa0e4c4a285e100660fe4218843308b205a401886b106cd016e01a898310fe03744c2868b00b61bbc29280b5006a260c1148087064e0d341e68801112d021e01a898300b61bbc292887f130a03741148037167a021c4b288211036081c41287430f5a032c44b80d79002210c1e68ca706ba30a445640cb8a4a0374254816f038e03d45e180511065016e4c28035130621fc06e84a90452016c29280cb079e0f5419381bd100200dc59e8087112e03d44b288211036081c41287430f5a08ec5e140cb930a149434580b586d60bf41c385e1194e103419a803716a22dec4e5896480b7037414a8a1307aa0e1c2f08ca712620b6c2d483eb00b60314298805f819622b202dc2db016900d643f805b01ba00d40d48ca700be22b416d85e1126216a41f580c480bf0d7c4eb86190eba08d4503405b90fe08a44be805f194e0e1c0d4805b0da60266023898480bf25f443f80dd00be0e4c36989d700d222b202fc87f01ba035a02dc4f50132250c1ea404f81460064033800910fe017c4ac856d06020e4c1c38ca7009e016c06bc97d130a01a4456835f008e0bda02dc387194e0b6c01a85e111ea24c42d483eb112e031419988ad143a1d741af8619040e281a027c387194e0b6c4c1804f01ae145c05a404f870e329c4c183350aae023c1c985e100b625f41208cd9040e013a06bc9310b5e16a41f580c5115a2e1c4c180b50a4a14c414a80cb86ba225a062c331041a287205ac3350d2224c442b89170b520fac636870d143a127c25085fb0c12119202fc05f05dd02660f784f507a9017e051801900ce002443f885700be22b4180836b0722155c1c9838f070e023c4c28ca7066a032c06281ef015628f41ae8897016a168c06a85a70ab6136427589650b0624c421c8403013216e407f810106fe1c1442b89170b5e16a42f8866d174e2bfa055c393130a1a2c1c38ca70d3a1bbc4be80ab104e268c66c86a0818b22b434e80c50a5a225c1ae88c303c601bc2d2819501d6084c09540c5930a329c19a82db0d16031445640cb870e329c19a82db0726261434588ad0aae0dac28b80cb018b2b7440a8769139a0c4c5cf8243018a2592065c517072626143458387194e155c1b585430a6e285456e8815139a02ac35a897d0c4a1bbc24a8b34818b2ab45264099923e035419a869105b6100c26487bf0f761ee43b187110f0e20a41798207048201141bf841b083204c404c843f037e2ed424740ab86d60e4c5ce898480bf0d2c254887f10ae245c2d4860b00be197c65382db0d222c1c3e887db0faa1da4167876310362c9435280d501b2032c2828abd0e521cec2388247033d017e1a5805f01560c02056c5a90ff502ae1b583931916261202fc20d0696098c34e80ad00be0e4c40380aa80bf0d2c10680ad097e182c131869d130a30cc4be829500220e442ab83870782178424a83671262151c2d18a7d0c42160a008c2ff07aa048c0f780070022085c12085e100bd02b636f86ef130a30cc4be40ab87aa0f3c0f383668033002443f806b0552019c16982c512fa22b400c80ab0432295c5e589850fa21b4c4ce8a1f0c4a26ca055cc3903010066055898503020e443c982d1057e2bbc3e7801913060b1445682d3055202b45ec40bd8d222b5a056c97d0c0e0e4442b891701fa047c0dc81b112ca04ec363886f0dbe329c348833913ce303c5628d45102a18b4313848508f608243da8b85148102ae4c182d312fa0aa469740a98ae6168a051c009013f01ac43f4067801221fc033806b861e23e2033ca890c9e002403385db1262027c30f868100d5027e0048a8900d6019c456887f041a19340be8ca7072626142ab808f06d6181416d8331009e028c04f875a81470cc416d82f3008e03546bd82f6813f1a5c3b489cd06260c54448887b0d6a1adc1218249029218942ad85090a7a17d4398404f994e0b6c4c2864f10ae245c4c1804f14e22ac42d6881501b2032c3b489cd0e02224443d870480d700245448067115a05f40358ca6810b1d843af870f132e330a035c95905b60834198856d156e1e9a033c9e90c9e176c49882c5045a21fc042812d060a0c041c98067155a1f3c525821316d2029c04f80ab040a192c2e984cd099601ac13b80a90d5218742d2845d0b3d01ae32789b10506225c193835f0786260c66c8d530199019e0be8ca7045a0c041c989850d2e0dac042864f0bb603cc312864b0be617bc033898319b228ec36a4067858a1a041af828105ee01bc4f6404f8c9e260c66c85b7005f1f5c36a4009801225f42c4800912fa2c2405e8009009e00bc00a88ad000623e4653832b10ae245c201806704322b043f287a515fa2b043f287a50fbe1f4c3f38763080616a410682db160e09d4179860d0bfa37dc3cb8707048e07f2033c00311f2012c4c28015017a0024027897d005e22b4653832b10ae367c1828301011e015c07e836b161a081c1dc895900ce182c177406785b6100c4cf8b070fa21da43da810d098e132414886710aca2ccc03f404f92fa005400188f90096261436d85e11262013c6cf830500ae0b5424a80fd161a01f410384ef07722562027c219002a22b400188f90096261442b891708062b043ef87e5132a1f4c3d28d9f05aa125403e84ef12b2))) (q (q (ReplayFast.packedGroup 6 0x267442f82db04160b3c09e8ae8814302f402882c50b52180434883ad06ba028416d86d502d6205440d881d041608444ce89cd178e0b3c3ea87a317c216d409e812315d105ae34883351a89048e644812281431ba405040bd867202f20b4c6d9093621220a1c8970286059633e889882ab0d7c02841438bb20cd4348860105b6222441a85a90daa351440a881b041608444ce82cf0faa16d458a813d8b520fac1f7898c827721ec5e280970c561762095c3d1144e0f5a091c5a917c22ec434b862b178a2ae40868c09012e10143be89e08133026408dc5df0011026663a867d0131044624587191ba1016e3c387a100b504362af8c4e821314642584101896203fe250849f132503ee149828e80b7016c6e887170e9d01fe2d48be1171a171414885cf0c6e01fc3f585610eed03de19b869719920b9451c40f5856229d2079c67d12b103ae682887e81d3002446340d9841a16fa06bc5c303a9032e28981b50afd02be33a89f0815707240e082b4814f169c35f859e812f196c04b865881470b8c57b40a183ce0f5a04dc6ef07a20f3c0ed81aa812f026c15a406788a6193201ec6dd007a284c2d1405f843226cc116405b8b8a1724148821e80a322b4028805b1142178c456405b80be22bc02d88ad001a299a02dc8ad00b619f4457405b915a2c7403388ad012e18042ec8d9700b619fc45180dd1af226ac60e86710fa222945398c7f1161025e0338601115a138445284ed1146127423388a100b635e42ec40679156177c456405b90ca22b4033805b1161019e03388ad0b52178c2ef88ab1b2e012c315889f012e07b4374867f1146042433e88af0c021a2c5908b4305522ad204bc8ab0c56228423f872f09d219f445786010d162d7c4ea40678bb222b202fc67d1159016e2ec867f1146178c450840d0cfa22bc02d88a514e60034028405b8cfa22bc2f188a10cfe228c02780518bbe22aa027c5a9001a180427c8ad505e223fa018c4ef126d006600c83150a0e142c62340198eda1da43a388150a0a1a92004c04f0452028c00c8067001221fc018895900b60e4c07d805f12fa01444b280a7016a02bc1d9813b1306035c6538691012e33640658d450aca02ac1e682070c3e028413d40d79a9e2912065c00900ce0064051804f00b6017c11483930062256443f8051014e02d405783b3130604ec4b2897d01f6025c66c81c30aca2f644ed8ac9112e21bc1ae8ca70c3e02aa05ac6df016902be2ad808312fa03ec1c9822910fe15fc21c85130bae287c369898319b2286c0558ca7150e0c941a8820281571a4436a8d45103e081c10687cd115a2ffc4d88896814f028c027805b0452023405380a3009e016c114808d032e0e4c36380970dbd029e0dc8bd8812f002403380190146013c02d805f12fa16a443f803112b201444b280fb072608641d68857122e0ecc09d898319b22f6407e8ac91a8e21bc65382db0d221b546a28815103a207c106899d059e1e8c3e689b3094613044f1862d012e0ad2028c22900a202345a6857d09ae134c26d840c80a30e4c5b7882512fa08a410c8051014e31d41e68983037a200450980af112e0bd42968ca715ba205440f899d0f9a2abc49884db07ea10a42d486f6814f0e4c41280fb014e0d7c1ae835100da260c44b8ca70d2202ac36383d50ab615d40de8bf681571b7c1e5833b038e14b440c8657103d029e1c9808312fa03ec1128229115a029c36986df130602ac42180bd194d02ae4568983112e1e7440d87d51795029e1c98b6f0d8e0f542bd880102d21ac4340836680bf178436e8393128a08a45bf880115ce02342d4887f112e0354112821900be20945b780ab0af61c7c50f86250c76171c50a87e70ec6029c45686b1041a030e01f8ca6814f0d4405340ab8dba363a053ca930c361e5202fc9310dba0e4c36389650ab6218407e8bd880b7002403380190146013c018887f0132256405582ef0b5226144ac822904321784498840d00b6029c3fd805e80b70c9c10c8857122e1bbc50983d506d60bf42ab8387011e125465380c3112e0354065805b12c9032e16d868b0b522b043f387df0ec61dbc3958aff062a299425184a5041617c40a5824b08562702061c35d0a8e22b42d3860b041a13644cf8964816b284c1ea40ab930a2564112822904320a5434089830bc216a44ac87fb115a029c44b880101d60f341b58557070e01bc43c8ca6814f24c420680d5069a247c29681c7175e2bb44b2855b102a208440f84d7133a1c443e680fd171a04c420a85948133002403380190146013c018895904520864177897d130a02641c38843112e0d3401a4099994e0cd44c2803512f9016e26c84d480ab1364267403599be30d2018c229043221fc01a8983006225f402a898500b6284c04c8d23112e0d744568dc701ba01a204cc087079a02ac51e4087864e0cd41e68387194d016e04c897c80ab00d44c1887f01ba08a407d805b0dbe149466b8055040e296202ac035130621fc11480dd006203ec02d86df0726035c07d887f01ba14945bd87c9072625f42548229112e03d40e38bfd17fe24c42ad813b00aa329c51b886f1506030c0b284390bad0156292869115ba2b7c410881b12ca1d0c3d6882500aa2f0a02dc3930d8e0f542ad81bd1002284c44b852516f61f244d74031806a21fc06e84a9044a08a410c805b0726) (ReplayFast.packedGroup 6 0xc1e44980508093012402843058c6a014217fc66500a10bde496805085eb1bac02842e584c61a52171c96d00a10b7e48780508027098c00942d58c8e0142165c2cb00a1010e0218050859b204402842c990d20142163c8df00a10b165a4805085831aac02842bd95f2014215dc26314650ae63a88050855f2d9c028429d9abe0142096c12d00a10a5e4eb805085231f8c028428f92020142145c75700a10a0e5c3805085032424028427f916e014213ecb5900a109ee582805084f32014028427794c20142133ca6d00a1098652d805080df01bc028406d80da014212bc2bb00a1095612a805084a31854028407380e60142112c25100a10856162805080f7098c03d421384fe0142102c28100a101de03b805083eb09f4028417d850601420b4c26306cd04de3098050826b18640284133842a014207fc21300a10316163805081630b2402840a786ba0142050c35700a101fe131836880b7098c1b140418dbe191405a403792fa00dc47b82050e9a21f433f895700b6225403f804109f6366c6cf83b6808300dc47b82050e9a21f413c892f0776028433f8957122601042ec40a180fe19fc4ab8037040a016c44a874d10fa13e436b81e10bc6051c4978d970bb201141f58a730b52258c0d48403137501fe33f8957077600dc102805b112a1d3443e80c701ce03b400b807f118a005451287930142367c09b8133026a145c29280a70bc602c449781190bb102860638225144a30e44038135194e2d245ef805080ff00dc18588f68083100c24e852507d612c43d487af0f5a1ed44ce8787132e206c3e38095082e26ac346844100fd00de1d68c7d008221f401b80a1112901060628ca718fa01042f1892f01ba0fac33e897f0a620d3425c87af0f5a265c40d830d04ce23140288b0b02f9031663e80410bc624bc06e891310a60fac1dd80878d2214c425c87b30f5a1d8c40d80ff007d010663e80dd112a010437485e319c611bc653892f18fa176413080510b520fac062404198fa03740208ca719c6178c41c892f12fe149419a8a2910361eb454e40418082338a01bcc7d006e0d4c653836112fe0d74028832710fa000c46282d90bc624bc348860b0bb208341f585a906e603142558bf8806f21f40ef83ad18fa021c01b86e1188220fc64c8a8d03ea0afc12b408783be13e43748c41107e2a345b181f4806f05a44c0868b18fa021c43e8003118a0b640ef816f0a4a09dc653827b069600dc3518963104213a43b189df018e022c28f8181030a0f3213dc46f00a22d9c26e8017030a03b4344851e84ef149434582d91226214c1be8335145200dc40a881b0eca1da44e687ad062a06d443d8153021633740fc8277153a0a2a13bc0d316c907d60ef83ad08de310464c85e3194e0b140c089f7036606ec64d80c7023a30a41dd411d89f203342d0845108d9021e00380871882047443e8c9903be039c1628c9d03010476043880d19c5021e0b48981075a1b84374808706960472043c6e9075a1b840b48981010e047601b8963023a21f40ef80e709d2044c0a0411d8a4a2cf440d87ad102a273401b896301ba2b4c67185e30bb22dbc08e840d06d62f4a043c3ad13ee01443708335194e057442e83cd010e0e2c1c48b3701ce338c43e40a191ee25f40fa8277118a028413d881b0f5a0a3a050c1f512fa028414787ad103625841dd40a185221eb440d80a0852307d44be828f954e0a2e2f1892e8143260416c80e11226214c3d9876301420c9c179820d00a20d7c332897f194e1a4407fc0ff0b6227fa13dc6e112c233ea13bc00311ed07d6001897d0dd213e40f680e10bb216a42f1892f07d607d44b18aa10e8a100c3d7855b0f0e372406641f58dd213e46cb88c505b207b465d867d12fe29cc26a834d022e28740c08207041a0f5c1ea805106a20eac66582a11b9e005a02dc8f7061e21f407082770f5e0c2c46280150bb2178c2d48997095224bc3cd83eb172a100c13a81f500b509de07085e304ee176213cc015076d09de497840d153e2a84539896284cf0eb4162835100922bb468d8981071a0f3a07fc7ad10361ea410582110d220b6c4ff82cf0bf6182407f425f9ab62df2045c08b03ae213a127c24f00a10756293856303a9035e06b898a848b082c10889fc8487090402e85ae847709ec0284237802a22d211ac69317c5008e34e802315d502fe0a280bf028d08ce2b785a0845f16a44d581a90fa1087e308863b0bea2fac362829d0af202341608462818b0b6c062421788fe18041a342098cc20a2c32c42059302012c62c41cd83c223840e68b670a76152c3a887c084070dac1be83cf06a2329a100c49111e507fe29c81fd8a9228520fbc30f10ed07564ec84e48397178c49941c58b522efc5da41c38bbe21f400685e310e105b621784350aa502d636f80b502da1b1a0d1c565034506fe48883dd034506d6170837d14c906c6292869e8353100c3da899d15861f1a0d2c6010ab1067e1668050832f0d44028417b8d16206c3fc88290d3e196435985170b3905b62bc818082d712741f584b112a63592095c39f0639048e14b86c4817b1bf41c240a1825621441ca8cea80431804348869d075a16a405e80a10de21cdc40a881d133a27343d180210c561ad45e28be10702025a010c6910d3a02843788d450c0216a439b881b0faa16d401083d9102a)) (q (ReplayFast.packedGroup 6 0x2520d9c01f0dca177c30b80958ae214e42d08923074d007e00f8377061e2bc200fc589036615d42ef89650bbe1b943408959036613dc093855b0c9e24c43a287c70f6e1f4c04a801f172906ce0ab86e50bbe087c24684950b321b1c3618641011a06cc28a8a14845f16a46d7421f95e2087c37281570bbe0c3c1bb81eb0b4604540fe421f82ae177c0ff86e5074e168a0abc6e5043d027e0ab802305d6027a00bc15700460f8c2ef86d714e6005c3de86010bc61dc411785d884470b8c099823a8407012c47c40fb88062552077c3eb05e628743b086750e1e32a2053cbfb088500862ef8021006d01462168752804319f4010802300960144053868b0c0206c440a881b103a26744e687d50f4617642d4862b17962f845da8b8f14aa196c2b380fb090a0ad2053c02300a2008405385d9041a18143158d070395029e011804b11f6246c42d8051004217642d4862b01de178c6cb8933059211fc1f58939197617dc2fc8603014e0114029841d0fd21e043c181f3139a26543e9810d14c6078613a8992814f085400184a9014e04cc1208219046226cc0fa87df1b96265455340a7842a000c3f480ff04c208c411181f510a2213c05380f881df13ec27482c880a3008c010804b00a223ec12e86e905fe329c16d869703da246c42d85df000608542f185d91192099c1eb83d5040624cc2d4862b023a0c9c6e583eb0ab606ec07086bb011a28744178827050a0844105876f0fa60b9c0da89ab0bd227f2028c25d00a21ba417f80ee80a3008c12e84f9009601442f18023186a206c30080210046012c60d88e880a3352c0f0805101da36e212ec02305d20972132c20d04c90d5e0f0804085d308341a582659866176212ec5d90046012c47d84f90dd207b4010820d0c562f2c3e887db133a27343b18ab90802178c49988ff0006259c46484cf05b2156c2bb818107ae0f54193836b05e61aec0638697109e0e2465341d584ca159c12e41c18ac618ac27281d503921ea43d681c1139a1f2c6048a790f860e0c4c8428780ae02fc14342c992661cb44b34021804203c20d3c21502aa0f5a078c67d12810086011804b0042314a04bc1a7012d00860788023047a176401085a9194e1fec02440cd8b4e2ce4066423d8bbe00da078c67f01e2177c011804b12ae23bc11e80ef81de329a11ec04b11de177c4ab82ff0c0e0d2c538881b0faa177c4ab8bcb0bb103c634e80230bbe161433f80f1194e012c67b8003117a21142ef868b010208f440a881b103a26744e687d50f46176431585a9176a2f2c4c48567012d08f6345873712c21a7c193834b0082145c0ef830881e3008c025867f19ee1a742ef858501df00842ec4023930a008c574404f81de0102011c98515e6008c17489848047008c078830d11060c2c47e89850bbe260416c84f918aa07b42ec8d97158e2a941f582731356013c3e889690eca135465d80fd022e06041ea836b05f608641648207047a324450e42c981e20c2c47e8181061a220c120805700a60b240464351814e0102119c53904650d16157804085db01cc01942e98bbe23b401b42d78cfe0022078cc6f01e20d1401b82e9126a0b5c4c3800d12b90ba62f1898481e303c416bc8cb0cfa0022164cccb0f1d03c60788984830f151c02040f1930e008c46585df006e0b24441800309f2061c47e85d901e2031c14c8d1d11c61a446a285df006e008c42f821104160bb41408aa4853326e40a3814100ae242a140c4030b52180456d8691018220541f4899d059e107c1ee40f1919617642d485df006e061c300800311fa008c42f8c11041a082c17480f111c62b6c34880c1102a267416785e30946129449a89730806107a078c8cb0bb216a40c38d1d050226e42f1893515aa2574209878f0006014c07882988593261c2ef8037004619fc2f1895d126a176430080dd0e950a665f3814684f3079c0204165832e0c7a04dc6ef05ae026a0a1c49503e104de34c88128083010444b40b58be21c12020c67f0082223405a85e3111502d62ef8895001a0592020c041110e012c44d874d10c6177c44a85e30cfe222c446867d1132365c2ec804f14e6223a020c5d90bbe22540a18885026e012402085a90cfa1fec44c4049842a0122020c5df112a04dc37485e31116050c442889b071a02d402088090cfe115414c888f111a0124302822e826f05942f1888b0bbe22540068b148087177c6de400b86960cd419385df10fe329c0ef82af06a2369413c87cf00e606340b08043001604dc164427982ba0b040c6806f00ee061413c8a1486a30abc6d28b0105790d1e2d385a30ade13fa1a2c5df13090cee26c856f099e0ce62068588865b182c1f580dd041a0cb439986790cea26644ef432d841a182c3d987af0ec6265c2c789de85af06140f782d6810f0fac04341cd86520b6c3488525138506a6187888082230c3c438409587d616a420181cd035208bc2248781012a044420b432b972a1f643c487d10f6a0fac20188ff093a1f1c27c84170b0e30da043c0e1010d034625080d109650c6e10a83d684c723a43718932827b0fc409e4101976616fc4fd85bb0c0612bc2d6810081b70fc406d89fa839b12742d483eb035225c2028c1cd00a1080e101805080fb098c03e401184c60042188cb4b00a109be137805086130c6c02841f183e20142129c25300a1) (ReplayFast.packedGroup 6 0x104194833d064e0314041806f194e028412a825105c60812050c0a1067a0ca419f80410166031465381dd00de0d6c09585510cfa2852095c33d06520cfc02080b3018a329c18381dd055e0c9c33e82bc818b0ca40628ca681e71b4401140c5867e010419e8327018a056404680f30141031619f8041016635fc11080a081670cfc0208341067a0c9c1d688e1025604cc0598983004208840798847059902ce1578ddd00de015c13b81dd018a0634059816108a22f52099c3ad11c20cfc0208341067a0abc19384330872095416082b902b21fa4039822282570d040d4412990a2137c1cc884e823f020c171806d026605f208dc0f30045040e11385d28143012c01140338142010200ec9590bbe255c08180330c0a0eb417289030fda08345e587db0faa1d5440d87f904d6046c52486610c4e35046088c970f3a00743c6411b809600cc4ac85df12ae040c18588bd041a0eb43f68023023613e433e895b182235340638298823725640258a210045040e2ec895881e7093c095403392b2056c4ac80f1006618944ac83ad0fda177c4ab804b0046046c43a8903108a1a74040811f1b2e176453985a912a2100c3ee85c508f2120c3ef87e5133a1f4c4d187a50fea340c13a86a7198a196c105812913260ab42b58103122100ce4ac80f112b2177c4ab8033075a1fb40258023023621d4422819916f2176400a8ca701821a4416d83ed1a8a082c140403381e625641d687ed0bbe255c0258023023621d436686d70102059c019819908220e746cf83a5194e015c16282db1182085c0a480411bc6077403780b3031e04862288496806721d44ac804b0046177c4ab86cd0dae11fc18588bd002a1e4c10b864d008216a42018de31752334c1f287fd00a601cc09980328217067408540f392b20eb43f685df023621d4025802301e6256c04081210dae057c2f18927023e012c01189590bbe255c1d687ed01e6256c1b585e3124e059c23f86cb0ab60654079895b0a52146c14983ad12b2177c4ab836b0fda012c0118903108a05fc653869106de0db41598911117a189c32641958d4e08e440f83b50b2105fe28b852d00820bd418382af01420b346f187fd063a0c240ac817f04a5059e23f82a9190a1a441378ca682bf2564025802302421b5c08d8875075a03cc3f68625023e056e2f189268243046c43a8959075a177c4ab80f312b602041b587ed0096008c48188450bc6249c36286c70c4a156c08f880912a2176420185a90fba171423c84830fbe1f944ce87d313461e943fa8a8b04ea1a9c662865b041604a415681be823f25642ef895712b6020423f8659180e1fdc33786910fa6268c6538a8b0b6a17b418382af040e0f943fe8de300a60bb208dc04b14a2008a066c69105b62f1a061cc250d4102a62ba802281370b4c377812280f72cac0204051844a0c8a021c1950081002e093800b008500f62a08040803f14fc020401386260c54126814f00a10046009801100f60ddc08d85df052a3412009c6810bc2177c03d801309fe046c00f86e5010612540f780cc8023004c01e807b06ee046c2ef80110aae341201ec07b0d02046c01e85390dca177c0d583c90ae62132013cae514250046009807b007a1b9429c811b0506009c509801100f60ddc2ef8d04804f1b941ea811a8027177c2f0803d0a7201ec2b7851500260ddc2c4840d1a0a026c08f401184520042009c01f00f600f4372853902361a04141843106c2079c35680a90922168c2b985130356009c0c8819307a6004c14a8b4081531b9401e853902360d840f386ad00f61a0414184310bbe0d1c24a8669004e0f4c289815b02be155c42681210672135a03dc11b03da01ec1b080a880f701ec27186e5007a14e408d82010bbe1a04141804112ca24c44ac820d01c22a843d9809b0ec6030a054c11b007a14e437286ad07ae06ac33480a88137026c08d407b8bbe1b9401e853902360a0c34081ed040208cc2d08573035610c42d384950a26009c02089651262256410680e115421ecc1eb876306aa030a013c3610326009c03d40958bbe025208fc4d719b6047c0b3411b803e008c2ef8202807b007c01185df007a080a035c9b909c6213a01ec03d023601ac020418389c615dc54041578c7a318a091c1ed07ad046e372854d06c2300208ac3ef07e2203a035c06b194e026e1aa809a80d7177c199806b01b70024075406b8d0207b4372806b02aa067c1eb406b85b6177c4ac80e1041a03bc584403d8dca177c30b8a150a92060c6788283064e0d540208ca7041a0b6c01e81ed0402118449884ef12b20384077403d8bbe1b942a4818306aa329c16d8283041a33c40208327087a215c48b801f00460ddc06a82f30eb61d843af87690e1e265c01e868112b2036c03580f6812b046c682406b86fa03a201ec5ab0bfa16da00fc5df00d6007c2b88616803f025400f86e5007a24ac363409580d6177c29c861680d7048c00f809503da055c372811503661b9400f806b012a00f42bc81ab011a19b43608a84812b007c34086e5024601ac50981fb0bc202520fdc1230dca007c0358a13022a055c0d9c5df03f9048e00f849503f61b943638579122902562ef803d0b4e15d427f406b85862d5a00fc6e50bbe007c0d980950a9212342308123137201ac1bb41238c82048c336409582ae177c50a801f0dca)))) (q (q (q (ReplayFast.packedGroup 6 0x5c13781430256182c054802d03d621fc43b88670cfe178c43a887103ef08a42ec41eb83de0a1c27784f90d05050e1358221004e1cfa095c017025600dc300826f030202a4135814303d607d439f81ed10fe19fc2f185d910ea333c43885a915a9050e137818104d60c1465380a9005a07bc168835101f621fc43688310cfe178c43a808710e103ee07d828709de13e44ac891710ae021c498412b84de0604095826b0c9e0244062850f005a08040a141f590ee07b439f41eb84f20d441e941d98a8611820c9c49311e505ae33f80e8827319fc43f4017802e046633f8088802f005c082c06701e719f4061c00914d5030633e80f301820a340ff81d9044903060798285050209bc0ff401780ce007404f801d002e030403380c3002a002411e84f90bc60aec2ec81f5041a0a6419580c718220772061c0c300cd03ee02e84f718d219ca061c20d14ee178c2ec830b117e0cac45c401780ce005c061830f059621fa061c067002e030625f8015059629da052c1eb141d005e00b82670113002453b4017803a005c0fb8c27061e0ebc00480c50c02178c08885d907d626ac06087d101f6329a00bc01d014a005400484f90bc617640fa8299018e030c171808d00ae005c08c81dc802f002427c81f50186023409c805705c60a6406380a10bb208f43008c11040e005c044881504820bf44ce810500bd030e137823e80f300cc03c40a594ee177c11e85e30bb2029469680a10a621804353881b0faa0c2c4d588b8814b34b401b835701421804288849d14ee13e42f185d90b5205ac28b85a10b4e09bc0528193194e22cc34880c283270d5c019811b0326023448c813882d705ac3cc425d809e170212ac20d11b908a64b582f9145508960db867283eb08a40fa42058d020b720ffc4f7046609744dc808d03fe22a20eeccc71261019e03388f880f3046c03c808c82df088c54289b7011a09540b7407d89de01f2013c221004d03ee0fe8205060203f410c80fa83a309ac13c818d84420b020c3c03303fa05ec0c6857e82fb13ec02e817c82db07740e8808d0066046a012c06f008601040b0815d0aa609f4012822502d904960c384ef009e049200bc08d09f20a6402b80ed01ce0b1400b425784460a02097c291025e095a01ec1df008604fc020803d152106ae0d58ca480ef0abc03b804284af0f3c1e8825714250b460f78c3e84a70b44016424592320102102c1fd060507d6122830080f3094c0c64029840a07d4014807885830f540c0826f050905f60a38cad03ba0b02032c47700c901b64c98a390d363322012c06d08ba1144012817c842f085c0fd828085bf088413583d485bb19fc4c1408b8a3e022c163808c859b0dc402142c385720f32092c1b908b6010a03ec50f02d2061424a807c80ab02a402a402d84a209340464007800e014c120802d028e04fc2718124853f0884142422f8662329a032c60d0a5601941f4844c826b12042c6408585b20b4c00885df12b20fac373813505260acc04282370ad9021609a820d0bee021416c82f3066208ba149c20d01c22a7c1a489be846f077c1eb422f8dce193c65383550bba0254062422d8c4a18ac0fe82808373013c0c384bc82f707f4011829f0639025e3158815103a26744e687a313122ed404b8b8e8197032c18f402383fa008a096c4d503720a4a033c067020f19fc00e41058c4a0a02033c5e311d2316416685e311d20fac03385d909c210342d48c590cfa1a1416188fb0c5618042ff87d502f5019e03385e311d23164472883d11e20c34435867d11f618042ec80b58656100c4b58a2b045e0414083821d090602d2033c5e311d2316445a806710d608dc51186010bb225ac5678a2a80cf178c4748c5901ba019c4788c1d0bb1019e2f188e918b20b7c033836b0cfa03741f588fb065a18043458b4305ba08b44708ba5155a0b54096406785be178c4748c590cfa23ec300864d08e6019a16fc5e311d2316416582cd801a288a096c12d0f810b2e27080a917250b0e0548a6e85832d14122808c847f08fc142418d8066056418f416f843e0a0203fc16f00fd05a60b7816881f305bc07c407982de01e2020c18d0081064e0c980408323064402042bd8a9a01020e8c1d10081074e0e9804080df01bc020407380e60102076c0ed0081062e0c5804083c7078c02041dd83ba01020efc1df00810ae61a9804085670d8402040e781ce010203bc07700810abe2a7804082c30584020415982b201020aec15d00810ab635785a4852b1abc1d542938d5e1602011c6cb00450a363618022850b1b1c01142818d8a008a13bc6c9004509be2bc802284d71b7c01142678dae008a12ec63f004509561cf802284a70e840114251872e008a126c395004509161d18022847f0e9401142338c86008a111c38d004508861c98022843f190401142178b7a008a100c6c1004507f61ce802283f71b7401141e78da6008a0dfc6d9004506ce33a898c80331a3c00c41a9841a09120cec4330621066610a82de823b177c08e4109893e0422060c32f018106561e28c12831f178c682417f89ee252a0b3c197059502462ef8db08037024400d402198ca0082052c0a5047d007600e88ee82bf0a34593415b9262177c497413390ae177c429412b8ae2008a062c81710fd02ce48b85df1225028605980a1061e0dda050c0b3067e) (ReplayFast.packedGroup 6 0xb641a5820d0c1633d4179812710ae245c34886d5190a301c40a881b05560ac43b487d501b22ecc2db83ed0c7216b43f980e50e1205441bd802a813f00540ef89830696182c10680170a4a027c653822305720f3435382a9030220840ac875516aa0c8204fc983002e149407482d90696182c42b8917041a00bc3488c290d4a031c06980e3102a206c3d6807f006e003425689310cea16ac2d6805d09621c1c0a381150efe1fbc2038bba80ff00bc2c440278cfa036c00a81e7004e035c6534027804e0b6c33e8dc3005e005c149807480bf0f3c1eb81e3005900be0178015002e01fc04f80db037e08f45e587d10faa267440d879d110203540348ca7180a197c116805e813f036c0df823d0c0a2f2c3ea881b013e329c36a8069129e220204fc2230572095c14283d1079e06bc0f2407f805e19f406d407980f20f3c4de83d080e3083429382930cf230da017c071002e01fc5e587d90faa1c3c40d802f0f3a027c4998983154e250204fc01503ce01fc01780d7194e01a4070809e81532974074409f8cfa370a017cbcb0faa1fe440d860500e2005400b81df004e000c019802f037e24c44c181a50daa0aa46538223058500ce07488b9119219fc00688bc805f077c5e587d50ff2206c3028033005e19fc493895b034a1b541548ca704460f52017cbcb0faa1fe44988983005e0aa40d24083926206944c1403385b2077c2d48bcb0fa226745f087d510361f643c48605041a00cc4998983123611fc1f580b5083a259c02284e9028e05140638117143a06041938236804f009c00a407f80e2005400b815b047a00dc07482d303f600bc1a4807f1306182c585852d0faa206c352869102de329a03fc01705b2005416981fb005e0a4c6e1402f804e08dc4c182b90c162c2c0178ca680f309440d5802c804703f401140718bc200dc00b80150006178c4638071041a0d245e582d90fb61f543b1881b05e61e7407085b280e3009c0ef85e1006e178c4c18605041a2f2c1a587d51822206c06380330b822562019c34b18e5009e0ef81e705660f441298236804309a40b98316802b0054033401d9262260c23f8a4e802b0c3c00a887f013e041a00ac0150066007200ac027002e0054079807900fe0d0c070830b01d21764074864f041a304403488c90042329a00ac1050029016e33881a2802b019c00a80788047086417d4015815203a433f80270152083403382bb003a027c041805b018a00540fe83030c9a03f45e580710fa218943da865500450316013801d002e282430288c9117231cc061c81b0faa03065e585da8107005c01380a901d2019c00e809f14120aec0418ca7018200542ec849d0b5201a40e680c702fa24ca060c20d119230ac6a285d88107009c00e809f002e28243278b8b004300840fe80830c99009e082802681530c2c03340a181da039c3e74083819605ea03dc9210efa2784104402780ce0c3c0138205003a009c440898300ce0c2c4648015047a246c00b85d903960fac23f8403065609b4469820b0a32148c3c0899d0f21009e033802700f308f4061405580e61f3a013c067002e009c019c30b02d5009e0508601003a0034639881b0f5a009c272830b01d200cc00a8058804f00740068027194e0c2c074803301d2015400a849d04e6073202ac00d00b1009e00e800d0c9e0c2c07480270067178c08840278066009c0fe80550042061c3264027868a22e427d802701da039c3e24059971603a202ac1fd00f5009e0b6805900f1005e00b826b004e004401b8055056602a40aa8355194e030450983c10106035403440c1802e009c06280c101510316135818c818319f468240a9802e009c135837701ae01541598ca703da069c33e80030182256427785450b4209bc054873f050e00b2060c20d0cfa004401b80e1007e01a43af89970f4e24c406086730c4609bc0548c6680ab09ac168802d00a9020e119828080ab09ac02a8280804f005c0138983047a19fc2f1895b059624cc4b3808303a2000c2ec87b11101020e06289830596259c2f189330cfe256c11e826b1192048c12a89830bc609ac13c873f010609bc08e830d1101048e10a83d503da3012062c9830596088401680c5180903ee0f784ef050d01561e883cf03b60792013c055002e009c135828480ab005c0138055025602960048d0480ab005c1118ca7005a07bc1288181004e04ac004826b10fe048c0bf805512ca0a1c277895901f624c424e80e9064e005c1118ca705c21a441a8860b041a0dcc2c4893b006d015600b8027025600b4135817f126209440c08123064e015c1118ca70d220934271806b014a248c063803719b2145c0c586a510361eb43ea84b70f3e256402a81690ba20982095c26b053e09ac142826b044600b465382d10d220cd409582cb047a180433f8cef1a22050c500835082570b2c06285e3047a180433f887710ea21c40fb8866818b07bc27c8286804f005c1378181018a009c16f40c5818a005c1378181015209ac09583d504f2341411e867f0bc618042ec85a919de344406a830d15aa22e2095c0c5025634140a1c67f0bc63444186832d117104ae00b8223194e1a4401680c5015209ac168832706a23414677830d047a19fc45e860114010316054826f002e09ac0a1812b03d607d439f81ed04f221fc062867f0bc621d412a887083d7)) (q (ReplayFast.packedGroup 6 0x188a030c5e300c200540258067005e016a031c015103a1e8c40d87d5102a27344ce80170d16181431585a91a062ed44c4865b0cb204340ea4061802e181400a802d0d16256406181b0805b178c00a804b00ce260c01684f5057a0acc13c800901d6019c0c98a8d0ce5016e43f805783be0972017c017008e0052016c4110bb6083400a80170c0a34f431585a91a02295c242847b0fa20aac3da899d139a2ae45f088bb021a25bc00e84050ac6302402d8288803b1dec3bf87770e121a4c2b38bb4803714cc1f48c0b0d49006619b82e106fa06d45f285eb01ed005e11e800901d6007400b8019002a1a2c07482d900362564025852f12fa0b4c34e802d002a1a2c00d8349041a04cc0598961102a208440e876313be037c06785db02b6019408789cd002a16ac2d683df09121c04053810c803b005c00e8018805b1bbc03e809a803b16a400a83490ad1006e30580e113fe269c4ef4019847a00ac6e1802b047a25f400880170b1201c45844017802e00ac1a58015006e28bc40d87d51616162200bc23d002a012c297803705a6002437382b3046e03aa00ac019005e007400a8017005a03541a681c70a5a015c3008b710d4e20843a1830d02ea03a40a4805f0442018400d8165194d006e296834d0c021a9c410876301aa071c3a18a03102a033457f80c90422082c00d40618bc6210200dc52d0c021a9c4108711038e1be438d830301fa354400d813080bf063c45c4057812a00da016c01d002a00641a8802d051e074c14583cf037e0292016c35104420944145805f037e341200cc06d010e0064011c13910e900660438015005e007400b8019003a00540118ca70446065c0314023802a007400b802f069a14b430086a7103e1f3440e87a30d3a0eb416d8023037e215c0168931010611fc10480ab0b2900b64ac82db069a14b430086a710361f54410874300ba27cc01681bd0796176c0018215069a340c1038241046208ec1788b82805b017407488570d2214b430086a710361f544108743102a26743b283ad0b820514063839901fa09842ed82190b5217242e382fb13121004328837b158a0ad40e48092804700bc3488015003a085400b852d0c021a9c40f87cd103a1e8c40a8769004619fc2f18845124e11fc0168c84804700bc3488015003a085400b852d0c021a9c40f87cd103a1e8c40d87d5102a26743b487650d3a215c07480231262020c23f802d84121964312802d07aa09dc0de8aa2805b0eb41b5802d062a023c0a582b48047256410a805d13e6008c0de81e910a200b42ed85a91a06081c1208219054617242e38277080219445514023842a170401180ff0731006611e8037016604cc074800912b207ec0cf807905fe329c00c81bd03d221440eb83c1043e09dc2ad85890bc210340ad80570bee19b424c84510862113c2bf84df09aa29fc25e40578b521a441a6852d0d4a208440d881f0e861f543e682750b6a16dc1f4820b05e204d438e401983f60bfc653869105b2067c4ac813301660d3429683d506d600b404780570b1217842d4815b003217dc2fd8609016a1d043ad87d104ea01840638147096a137c07e896508061cf43b3821b015d018617982070416090451c823102f2018410940b58b521a443b4899d0cf60c54189814d029e052c1258911094e087456040198d220d343528019102a206c3b487d5062a0c4c2da85b7029a052c1f485f10495021e0178017010e070c43f408781c200bc1a680170a5a1a7400e8015010e329c111819705fe06fc0fd8cd9051e1a9c0de88511042093c3a1832102921e12043c02f002e00740438014813304f42da4087810e00dc300834d18e6206c3ea87ad102a03344ce80e11006082c108800d05b61a442968215016a06fc498880b013102d607086011006081c001800d00b20d34639881b0faa1eb44108743102a03344ce87650d222b7c3c5820b04220b6c2968023037a1e144058099126221042ec8a39036604da04cc5e30bb6215c2d481b318d9008e1ea836b005a015c12080230289021e32785df016604cc03fc087161101b600e8015002e01fc036407780de1bd2036c35100da06fc0fd887f12b208540ef804f04ba0f3403b8497005a01bc58b407f8952007400a802f0d3a01b40df868280c70a3c08d8850805f081400e8015002e01fc031895b005e256c4408c15130500be017898300560bfc653833305b6149c070891b10b6085400185e312662a9c4ee80ef0f661ebc02282070422082c3a189970482176411889ab0bee180c2fc8213147201840bc4063816a007400a81550132018a05ac01d002a079c0d3829703d200b204fc351042a08da03fc015003a00bc036c351042a017a031c67d01d500be0df81e7130500ae4c185df12fd009e00188bc804302dc286401d804e00ac01785d9069208340178015002e245c42b898301d2182c16c8021194e088c10b80370f3a208440d881d0ec61f543d182f301be033c2ed8931003a11fc5d985b7055619642d687f080430b64296860b10ae245c1a4820d0d22294c35280df019e2054410881d0ed21d0c3aa8021048e092438085db126201940368a3906f207240318176805700bc2ec802701b6260c1a5860b01d200bc00a801703be027c4ac804f04ba01fc498803708fe00ac653822305720f3415481810472056428b81908057) (ReplayFast.packedGroup 6 0xc9c00a800309de076434585a9081a005c4b2840300321f4440a82750042145c35285fb0c12004c56087670fbe03f43958141015e07cc1cc401385c2087410d801307ba02e2010c4ef000a00542d081bb052a0a8400383fb097a0e6407f8cca8033100c2d482e1002a1a2c0028769133a0b3c5328ac10b8a129425185eb043a086c0af81a912e6037c50e40178bc21bbc27781ed03b2001405883d505fe000c19d8091142a005c6ac8005002a06ec2cb8295054a07c200bc0150b4206ec0ab8294802308f406d400d806e08f40088982801704b42674001801a000400a800b047a008400b8014801b002c00a823d000219f402388808017036c000c00b0bb20004005823d0c0200540258067000a0854345869d0b5200344228027012e2584538835103be361c147818500de009413d8188801b16a430080670006001400a868b0a4a00340d88ced0072025c02c400b802a00040258959001600640068589006d006603a800b81d20b642928857122e005434580670b5200a401b801900160fac63c8b3d13862e442fd8609103612843ea8465172900a62d480150d16001430080970361006614d89308003007401485d900320fac0148015122e03a44c18589006e11fc0008527154e1ebc3d687870f461f2c20b8873148614742ca858b0812066c03d400188fe0054208804b00ce1624002815507d608540ef83cd06d600c465380010d2e259427e8a47005e20b40228c868063077c16a81850712028403781990242010a000c005042a05540ef83cd06d611fc00a8857122e0fac6538031008a10743c087830ed227344ca87d3176227940a98235178a298c019800104160402019ca63002a1a5c0028319120a27ec10889928063077c0aa802d014204fc01e811300a900be0ef8147014200b611382608053007400c8411081a16a400a804b00ce000c1f58029047a11fc315893918be180c2fc803b07b619f401982c909d232ec0168527154e1ea43d6899d0f96262443985cf0b1500b600a862b08fe24e42fb8005042a0d440ef83cd06d600b4653818500de047c13d87e8805b16a41f580150c5611fc62f83db007624e42fc86030d2e097c5f2821b104e26543e982e702120782014c019082203a44c185af000a0054025806702aa085404282830dce11ac0ce809f052e069c0f481ad005100660ee801d0032176a00ecd4112b100660ee80150096019c00282150032007427d87ef122e215c0748983093a158c0e082d902aa07140ef8697079a329c0c2842700ed00762f180150096019c0168527000a038410a80190c9e245c42b80e90382259400e82070422082c121821916fa1f7c3f287e1132a1f344148ad101a221cc05e8b8e803b017400a804b00ce00b400280190c5600742fb85e301d2260c0aa802f194e022c17f8215053a03e447383c7017d00be01f882317c900762d480150c56340462887d10faa26744e687f9157222ec5f08cab021a2954202847b090a0072016c0670006001400a835103be027c147802d00ba051c0a281b70bc6028407f8195068a0a52016c2631261006601b85e102b5001600280188043011c43a4017808e070a002c017002a0d2c13280048033001433f8017002a012c033802d000a08343028031003200844ad893311921e9c00185d90fa20ebc6bc899d01ba19e4017834901dd00c61068005005a005c16c8019198e00844ad87a70fa21f6c4ce87630bb200bc1a480e105e500be00a804b00ce09e400286e9041a00b400b840d1576251c4b384cf0ab615dc0c0873f07ae0dac15c865300c1008633e80048033006400b801508fe34f42ec8004803300b466380058042018c0748009002e0054017802d1262215c48b804b00ce1814075820d069602b416c81ed09de33d453889df102a206c0638769139a1f5400280310a3e16fc02983e507d20fb40dc84bd003214dc2a18ca7142a0614032884f011a24640b1832504b61f3a032c2bf045609642f282a68043018c074802d1262215c48b801708fe00543458605041a0d2c3fd82d914e233d464286750b5616b440a881b13be0aac15889cd0faa1c842df83e907da173c3bb86fd0a360082031c205005d018600b8605002a18ac68089cf0d7500be0178017005a24c44ac80150d1608341a5893a805f260c01780150096019c27a800901d225640168931002e08343d382d90fa21f6c3b4876301d607b406b8ca7045e1a5c1be82f3062a031c070814905660af40c8402f92b200b4498801708fe0054074806107d6245c02580670c0a00bc10687a705b221fc68387d90faa0a4c0ef86250c5e18a43c4870f0f9a1fe420b841d021203d4200804500c613f425f840912421dec2b387c30eed018e0a38103014101864c18017002a2564302802d126226ac3e8899d16fa03a410d80090096019c3ea87f9191213d44e687690b5218ac42b891705b203ac06b8ca7045e1a5c034837d19820c5405180e101c61aec24f81a10dfd00b62f1806109520194016834f0822018c2ed80150d16005c39b881b0faa181431585a91a8a0dd460385b5041e0ac41f9406381d2019400a868b002e00b41a7873710ae245c03185da80cb0bbc030c95901d200b400b820d06920b6407082f30ebe265c060402d8bc60054025806700c209e400b802d0d160d2c39b88210ec603a406d82d904e2))) (q (q (ReplayFast.packedGroup 5 0xe001801d001a04e4014800d009e19fc0ef800506a2003c0038015002602a4010868b05b2016c498809f051e0ab41b5801f194e0cd4012851703220b340a484df039e0c543b58d2a804b0cd416c8007002a1a2c2d48add1386205440d87650ed227343ea8315176234ac0a98275021602ec45382fa803f013c33f81df06a200940c2801f00de024413f8040805300a400ec6810d3a003c00e4029800e000409c8005000e000400a867f013e009e2c482ac8043215c33f8844802f19fc463401385ba256a007c4a9001b0004003c00d000e25640788007001a00144ac80150096019c6d385df108a1a74040804911aa361c16d86d5102a20743b489cd0f4604ea003c0150096019c0028013000e005c1d7800f004e00840aa8c14804f0ebc1868bf0802f001c0028013002a012c033868b047a180400780e10a6227fc40a881b0f5a1f5425b85e310e20c3402f86b90bb1003e374835104f20c6a003c0050026005402580670dd207b427c82ff0cfa329c16d800f0056000c10a85e30636027c6cb85d907aa24cc19380e10b520fac56c8a1d12ce081c0c18cbb052a0a8466580070fd1003e0028013002a012c03386e905fe329c16d8697066a08f43008c35102a206c4ce80cd0faa005c0708531001e082c2ec85a917c2009c6364017802a004c002804b00ce1ba404f401381b600540258067000a07b400980171305004e42b891701d200a40708013194e00b403f8036805b00541be834d05b2180461a88c1102a20843b489cd0ec606d444882350021004e0028029069a14c407080150096019c34581ed032e059c147801306d61cdc40a881b139a1eb43ea8b8f096e01d2014c005002a1a74025806703da0d4404f828f0136004c1b58cd90052329c36a8815103627345ce802d183624c2016c05d09ee00ba014c1ed06a20a3c004834507120614050806b00de091425a40278b520262012c043032201cc0ae816105ee1f3a010c6e9025d006e304801a80271ba42614011807e05340d4400d801a0044009867f002a080c02e867f000a00540f680570c4608141cc834d005a098410c80348033012c03340118232003432780130cfe001400a81ed0022005c66c891710ae03a4498898305b21a2c1a68c35102a206c3b489cd0faa0064653837d036a2f144608235029a053c0d48ab1003616dc06f83de8033005400281ed002e19fc4c1868b0006065c147836b071206145c780fb05aa04a200bc4f5034d004e16b867f01d50046002835106ae0492006c00d047a0222006c037001a08f400885e1016604cc074815b0b121bbc002809f05fe329c17085e1016207b41ea836b0136) (ReplayFast.packedGroup 3 0x1da440f82d90a5a1a2c00685a9069a270c42b804b001e00142088013194e0df444881b5173e2f945c7831502a618c40a687230e4a004438987590e421c0c06f817102e6013415b847d0139004e00a8019000a0854003819710aa1784156400d801a003c054400d840a0b6400a8003001e001c002869d0d160d344b0881510421d943b489cd0ec60c34010867f10fe0034653837d112206d46958be513ca0c542f589650ab6053400884df09a6037c07e815f03f20bea006c01500320014003802705fd002663589648007005400c8003122e003c33f89028007000c00480070cfe0002001c00d002e0c34001800f0045)) (q (ReplayFast.packedGroup 2 0xd344b088151036207c3b489cd0faa1f34186887f002224c42068275000a329c1be8891036a2f944f283150c6205340d4801b091100160018007130614b400a868b0032001410a81970012005400c8005032e001c26f82c7099e002c094851300a100460018983000e00544b088210ec60c3443f8815139a) (ReplayFast.packedGroup 1 0x1e0004481867f122d0006003800105ae001c000800f015219fc340885705b200342d480150006003c00389830d16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h44 h50 h58 h59 h60 h64 h84 h116 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),Z1765,(R u50 Z2764 50)⟩,⟨⟨(R u71 Z319 71),Z3958,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1126,Z2029,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2276,Z3322⟩,⟨⟨Z682,Z4164,Z682,Z682⟩,Z1569,Z2432,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z940 u20 20),(R u116 Z1854 116),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z362 71),Z4005,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z540,Z4102,Z540,Z540⟩,(R Z1497 u125 125),Z2339,Z3384⟩,⟨(R u7 Z720 7),Z1595,Z2484,Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1908 37),Z2841⟩,⟨⟨(R u65 Z418 65),Z4043,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1215 84),Z2181,Z3257⟩,⟨⟨(R Z595 u92 92),Z4123,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u26 Z1513 26),Z2365,Z3451⟩,⟨Z762,Z1635,Z2594,Z3733⟩⟩,⟨⟨⟨Z247,Z3938,Z247,Z247⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u26 Z459 26),Z4063,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u57 Z1248 57),Z2255,Z3301⟩,⟨⟨Z635,Z4142,Z635,Z635⟩,Z1542,Z2386,Z3569⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),(R u116 (R u84 Z2692 84) 116),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z871 50),Z1791,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z328 71),Z3966,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),Z2034,(R u116 Z3095 116)⟩,⟨⟨Z514,Z4088,Z514,Z514⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2291 37),Z3328⟩,⟨Z696,Z1581,Z2439,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z948 84),Z1866,Z2808⟩,⟨⟨(R u71 Z366 71),Z4012,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2117,(R u122 Z3195 122)⟩,⟨⟨Z548,Z4106,Z548,Z548⟩,(R u26 Z1501 26),Z2343,Z3397⟩,⟨(R u71 Z733 71),Z1603,(R u57 (R u50 Z2490 50) 57),Z3707⟩⟩,⟨⟨⟨Z159,Z3924,Z159,Z159⟩,Z1032,(R u37 Z1913 37),Z2855⟩,⟨⟨Z441,Z4048,Z441,Z441⟩,(R u84 Z1221 84),(R (R Z2195 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,(R u26 Z1517 26),Z2369,Z3500⟩,⟨Z773,Z1646,(R (R Z2618 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1101,(R u37 (R u7 Z1973 7) 37),Z2901⟩,⟨⟨Z470,Z4067,Z470,Z470⟩,(R u28 (R u26 Z1290 26) 28),Z2259,Z3306⟩,⟨⟨(R Z647 u69 69),Z4146,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1552 u90 90),Z2394,Z3589⟩,⟨Z801,(R u50 Z1724 50),(R u37 Z2710 37),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 (R u26 Z884 26) 50),Z1818,Z2781⟩,⟨⟨(R u7 Z335 7),Z3973,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1148 7),Z2054,(R u57 Z3112 57)⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,Z1447,(R u101 Z2311 101),Z3339⟩,⟨Z701,Z1585,(R Z2459 u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3895,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u101 Z1891 101),Z2817⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1198,(R (R Z2138 u44 44) u58 58),Z3225⟩,⟨⟨(R Z568 u44 44),(R Z4111 u60 60),(R Z568 u44 44),(R Z568 u44 44)⟩,(R u26 Z1505 26),Z2348,Z3427⟩,⟨(R u71 Z742 71),(R u28 Z1611 28),(R u50 Z2548 50),Z3713⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3930,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1054,(R u101 Z1933 101),Z2862⟩,⟨⟨Z447,Z4053,Z447,Z447⟩,(R u84 Z1225 84),(R Z2218 u105 105),Z3293⟩,⟨⟨Z611,Z4132,Z611,Z611⟩,Z1528,Z2375,Z3506⟩,⟨Z785,(R Z1655 u92 92),(R u116 Z2630 116),Z3775⟩⟩,⟨⟨⟨Z289,Z3948,Z289,Z289⟩,Z1105,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,(R u28 (R u26 Z1302 26) 28),Z2264,Z3310⟩,⟨⟨Z653,Z4151,Z653,Z653⟩,Z1557,Z2411,Z3613⟩,⟨Z808,(R u50 Z1732 50),(R u101 Z2736 101),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z917,(R (R Z1842 u44 44) u52 52),Z2794⟩,⟨⟨(R u7 Z343 7),Z3978,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),Z2059,(R u57 Z3123 57)⟩,⟨⟨Z529,(R Z4098 u60 60),Z529,Z529⟩,Z1473,Z2330,Z3359⟩,⟨(R u7 Z713 7),Z1590,Z2472,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1901 101),Z2832⟩,⟨⟨(R u1 Z398 1),Z4038,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1209 84),(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z577,Z4115,Z577,Z577⟩,Z1509,Z2358,Z3443⟩,⟨(R u71 Z749 71),(R u28 Z1618 28),(R (R u50 Z2564 50) u52 52),Z3719⟩⟩,⟨⟨⟨Z185,(R Z3934 u60 60),Z185,Z185⟩,Z1064,(R u101 Z1937 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u26 Z454 26),Z4058,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2250,Z3297⟩,⟨⟨Z628,(R Z4137 u60 60),Z628,Z628⟩,Z1535,Z2381,Z3546⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),(R u116 (R u84 Z2682 84) 116),Z3782⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3953,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1119,Z2023,(R u57 Z2928 57)⟩,⟨⟨(R Z491 u90 90),(R Z4076 u60 60),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u28 Z1349 28),Z2268,Z3317⟩,⟨⟨Z677,Z4160,Z677,Z677⟩,Z1564,Z2418,Z3635⟩,⟨(R u1 Z823 1),(R Z1759 u114 114),(R u50 Z2754 50),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z849 65),Z1773,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z320 71),Z3959,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,Z2030,(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨Z506,Z4085,Z506,Z506⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2278 37),Z3324⟩,⟨⟨Z683,(R Z4165 u60 60),Z683,Z683⟩,Z1571,Z2434,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z944 84),(R u116 Z1856 116),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z363 71),Z4008,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z541,Z4103,Z541,Z541⟩,(R (R Z1498 u89 89) u125 125),Z2340,Z3385⟩,⟨(R u7 Z722 7),Z1597,Z2485,Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3916,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u37 Z1909 37),Z2843⟩,⟨⟨(R u65 Z424 65),Z4045,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1217,(R (R Z2191 u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z596 u92 92),Z4125,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1514,Z2366,Z3458⟩,⟨Z765,Z1636,Z2606,Z3746⟩⟩,⟨⟨⟨Z261,Z3939,Z261,Z261⟩,Z1076,Z1957,(R u116 Z2890 116)⟩,⟨⟨(R u26 Z460 26),Z4064,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 Z1251 57),Z2256,Z3303⟩,⟨⟨Z637,Z4143,Z637,Z637⟩,(R Z1548 u90 90),Z2388,Z3570⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),(R u116 (R u84 Z2693 84) 116),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 (R u26 Z873 26) 50),Z1813,(R u50 Z2771 50)⟩,⟨⟨(R u71 Z330 71),Z3968,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),Z2035,(R u57 Z3106 57)⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,(R u28 (R u26 Z1395 26) 28),(R u37 Z2294 37),Z3331⟩,⟨Z697,Z1582,(R (R Z2456 u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z950 84),(R u37 Z1876 37),Z2811⟩,⟨⟨(R u71 Z367 71),Z4013,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1186,Z2124,Z3198⟩,⟨⟨(R u28 Z558 28),Z4107,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1502,Z2344,Z3403⟩,⟨(R u71 Z736 71),Z1605,(R u57 (R u50 Z2493 50) 57),Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3925,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1038,(R u37 Z1914 37),Z2856⟩,⟨⟨(R u26 Z443 26),Z4049,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1222,Z2205,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z602,Z4129,Z602,Z602⟩,(R u26 Z1518 26),Z2370,Z3501⟩,⟨Z774,Z1648,(R (R Z2619 u52 52) u59 59),Z3760⟩⟩,⟨⟨⟨Z284,Z3945,Z284,Z284⟩,Z1102,(R u37 (R u7 Z1974 7) 37),(R u116 Z2904 116)⟩,⟨⟨Z473,Z4068,Z473,Z473⟩,(R u28 (R u26 Z1291 26) 28),Z2260,Z3307⟩,⟨⟨(R Z649 u69 69),Z4148,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1553,Z2395,Z3591⟩,⟨Z802,(R u50 Z1726 50),(R u37 Z2716 37),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z891 84),Z1819,Z2783⟩,⟨⟨(R u7 Z337 7),Z3975,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1149 7),Z2055,(R u57 Z3116 57)⟩,⟨⟨Z523,Z4095,Z523,Z523⟩,Z1469,(R u101 Z2317 101),Z3352⟩,⟨Z702,Z1586,(R (R Z2460 u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨Z87,Z3896,Z87,Z87⟩,(R u84 Z999 84),(R u101 Z1892 101),Z2824⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,Z1202,(R (R Z2140 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z573,Z4112,Z573,Z573⟩,(R u26 Z1506 26),Z2349,Z3430⟩,⟨(R u71 Z745 71),(R u28 Z1612 28),(R u50 Z2560 50),Z3715⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3931,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1056,(R u101 Z1934 101),Z2863⟩,⟨⟨(R u26 Z450 26),Z4055,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u84 Z1226 84),(R (R Z2219 u105 105) u123 123),Z3294⟩,⟨⟨(R Z621 u5 5),Z4133,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1529,Z2376,Z3524⟩,⟨Z787,Z1656,(R (R Z2646 u113 113) u123 123),Z3776⟩⟩,⟨⟨⟨Z290,Z3950,Z290,Z290⟩,Z1107,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,(R (R u26 Z1313 26) u58 58),Z2265,Z3311⟩,⟨⟨Z657,Z4152,Z657,Z657⟩,Z1560,Z2412,Z3617⟩,⟨Z811,Z1734,(R u101 Z2742 101),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,Z932,(R (R Z1843 u44 44) u52 52),Z2795⟩,⟨⟨(R u7 Z344 7),Z3979,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),Z2060,(R u57 Z3124 57)⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,Z1487,Z2332,Z3372⟩,⟨(R u7 Z714 7),Z1591,Z2479,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 (R Z1904 u69 69) 101),Z2834⟩,⟨⟨(R u1 Z405 1),Z4040,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1210,(R u122 Z2159 122),(R Z3237 u59 59)⟩,⟨⟨Z579,Z4117,Z579,Z579⟩,Z1510,Z2359,Z3445⟩,⟨(R u71 Z751 71),(R u28 Z1623 28),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3721⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3935,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1067,(R u101 Z1938 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,(R u57 (R u26 Z1242 26) 57),Z2251,Z3298⟩,⟨⟨Z629,Z4138,Z629,Z629⟩,Z1536,Z2382,Z3563⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),(R u116 (R u84 Z2683 84) 116),Z3783⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1123,Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z492 u90 90),Z4077,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1367 u59 59),Z2269,Z3318⟩,⟨⟨Z678,Z4161,Z678,Z678⟩,Z1565,Z2420,Z3644⟩,⟨(R u1 Z830 1),(R Z1761 u114 114),(R u50 Z2758 50),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z859 u89 89) u113 113),Z1787,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z321 71),Z3964,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2031,(R u122 (R u116 Z3089 116) 122)⟩,⟨⟨Z509,Z4086,Z509,Z509⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2281 37),Z3325⟩,⟨⟨Z685,(R Z4166 u60 60),Z685,Z685⟩,Z1572,Z2435,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z945 84),(R u116 Z1858 116),Z2806⟩,⟨⟨(R u71 Z364 71),Z4009,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R Z3183 u58 58)⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,(R (R Z1499 u89 89) u125 125),Z2341,Z3388⟩,⟨(R u7 Z723 7),Z1598,Z2486,Z3703⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,Z1025,(R u37 Z1911 37),Z2845⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4046,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u84 Z1219 84),(R (R Z2193 u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z597 u92 92),(R Z4126 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1515,Z2367,Z3469⟩,⟨Z768,Z1641,(R (R Z2615 u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨Z267,Z3941,Z267,Z267⟩,Z1077,(R u37 (R u7 Z1962 7) 37),(R u116 Z2896 116)⟩,⟨⟨Z462,Z4065,Z462,Z462⟩,(R u57 Z1253 57),Z2257,Z3304⟩,⟨⟨Z644,(R Z4144 u60 60),Z644,Z644⟩,(R Z1549 u90 90),Z2389,Z3572⟩,⟨Z799,Z1712,(R u116 (R Z2694 u114 114) 116),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 (R u26 Z882 26) 50),Z1814,(R u50 Z2772 50)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1145 7),Z2051,(R u57 Z3110 57)⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,(R u28 (R u26 Z1397 26) 28),Z2299,Z3333⟩,⟨Z699,Z1583,(R Z2457 u44 44),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z952 84),(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨(R u71 Z368 71),(R Z4014 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1191,Z2126,(R Z3208 u125 125)⟩,⟨⟨(R u28 Z560 28),Z4109,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1503,Z2345,Z3412⟩,⟨(R u71 Z739 71),Z1606,(R u57 (R u50 Z2497 50) 57),Z3710⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3926,(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1046 u5 5),Z1931,Z2858⟩,⟨⟨Z444,Z4050,Z444,Z444⟩,Z1223,Z2214,Z3291⟩,⟨⟨Z605,Z4130,Z605,Z605⟩,(R u26 Z1519 26),Z2371,Z3503⟩,⟨Z778,(R Z1653 u92 92),(R u116 Z2626 116),Z3762⟩⟩,⟨⟨⟨Z285,Z3946,Z285,Z285⟩,Z1103,(R u101 (R u71 Z1988 71) 101),Z2909⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,(R u26 Z1296 26),Z2261,Z3308⟩,⟨⟨(R Z651 u69 69),Z4149,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1554,Z2401,Z3593⟩,⟨Z803,(R u50 Z1728 50),Z2722,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z902 84),Z1825,Z2788⟩,⟨⟨(R u7 Z341 7),Z3976,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2057,(R u57 Z3117 57)⟩,⟨⟨Z525,Z4096,Z525,Z525⟩,Z1470,(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨Z704,Z1588,(R (R Z2461 u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1898 101),Z2829⟩,⟨⟨(R u1 Z389 1),Z4035,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1203 u20 20),(R (R Z2141 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z574,Z4113,Z574,Z574⟩,(R u26 Z1507 26),Z2353,Z3436⟩,⟨(R u71 Z746 71),Z1614,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3716⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3932,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1058,(R u101 Z1935 101),Z2869⟩,⟨⟨(R u26 Z452 26),Z4056,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u84 Z1227 84),(R (R Z2220 u105 105) u123 123),Z3295⟩,⟨⟨(R Z625 u5 5),Z4135,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1530,Z2378,Z3534⟩,⟨Z788,(R Z1657 u92 92),(R u116 Z2678 116),Z3778⟩⟩,⟨⟨⟨Z291,Z3951,Z291,Z291⟩,Z1109,Z2011,(R u57 Z2926 57)⟩,⟨⟨(R Z489 u90 90),Z4074,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1341,Z2266,Z3314⟩,⟨⟨Z675,Z4158,Z675,Z675⟩,Z1562,Z2414,Z3619⟩,⟨(R u1 Z814 1),Z1753,(R (R Z2748 u113 113) u125 125),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,Z935,(R (R Z1844 u44 44) u52 52),(R Z2800 u114 114)⟩,⟨⟨Z360,Z4001,Z360,Z360⟩,(R u71 Z1169 71),(R u57 Z2067 57),Z3158⟩,⟨⟨Z535,Z4100,Z535,Z535⟩,(R (R Z1495 u89 89) u125 125),Z2333,Z3375⟩,⟨(R u7 Z716 7),Z1592,Z2482,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1012 84) 116),Z1905,Z2836⟩,⟨⟨Z410,Z4041,Z410,Z410⟩,Z1212,(R Z2165 u105 105),Z3246⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,(R u26 Z1511 26),Z2361,Z3446⟩,⟨Z758,(R Z1630 u64 64),(R (R u50 Z2566 50) u58 58),Z3722⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3936,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1072 u69 69),(R u101 Z1939 101),(R Z2882 u52 52)⟩,⟨⟨(R u26 Z456 26),Z4061,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u57 (R u26 Z1244 26) 57),Z2252,Z3299⟩,⟨⟨Z631,Z4139,Z631,Z631⟩,Z1540,Z2383,Z3566⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),(R u116 Z2690 116),Z3784⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3956,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1124,Z2026,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,Z1384,Z2270,Z3319⟩,⟨⟨Z679,(R Z4162 u60 60),Z679,Z679⟩,Z1566,Z2427,Z3645⟩,⟨Z833,(R Z1762 u114 114),(R u50 Z2760 50),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1788,Z2768⟩,⟨⟨(R u71 Z327 71),Z3965,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),Z2033,(R u122 (R u116 Z3092 116) 122)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2285 37),Z3327⟩,⟨⟨Z695,Z4167,Z695,Z695⟩,Z1580,Z2437,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z947 84),(R u116 Z1861 116),Z2807⟩,⟨⟨(R u71 Z365 71),Z4010,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,Z2086,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,Z1500,Z2342,Z3390⟩,⟨(R u7 Z725 7),Z1600,Z2487,Z3706⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,Z1028,(R u37 Z1912 37),Z2850⟩,⟨⟨Z440,(R Z4047 u60 60),Z440,Z440⟩,(R u84 Z1220 84),(R (R Z2194 u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z598 u92 92),(R Z4127 u60 60),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1516,Z2368,Z3486⟩,⟨Z771,Z1642,(R (R Z2616 u52 52) u59 59),Z3758⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3943,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1098,(R u37 (R u7 Z1971 7) 37),(R u116 Z2897 116)⟩,⟨⟨Z467,Z4066,Z467,Z467⟩,(R u57 Z1254 57),Z2258,Z3305⟩,⟨⟨(R Z646 u69 69),Z4145,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1551 u90 90),Z2392,Z3577⟩,⟨Z800,Z1723,(R u37 Z2703 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z883 50),Z1817,Z2773⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u7 Z1146 7),Z2052,(R u57 Z3111 57)⟩,⟨⟨Z520,Z4093,Z520,Z520⟩,(R u28 (R u26 Z1406 26) 28),(R u101 Z2304 101),Z3337⟩,⟨Z700,Z1584,(R (R Z2458 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,(R u101 Z1890 101),Z2815⟩,⟨⟨(R u71 Z369 71),Z4015,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1197,Z2135,Z3211⟩,⟨⟨(R u28 Z563 28),Z4110,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1504,Z2346,Z3424⟩,⟨(R u71 Z740 71),(R u28 Z1607 28),(R u57 Z2499 57),Z3712⟩⟩,⟨⟨⟨Z178,Z3929,Z178,Z178⟩,Z1051,(R u101 Z1932 101),Z2859⟩,⟨⟨(R u26 Z446 26),Z4052,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1224,(R (R Z2217 u105 105) u123 123),Z3292⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,Z1520,Z2373,Z3505⟩,⟨Z779,(R Z1654 u92 92),(R u116 Z2627 116),Z3763⟩⟩,⟨⟨⟨Z287,Z3947,Z287,Z287⟩,Z1104,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,(R u28 (R u26 Z1299 26) 28),Z2262,Z3309⟩,⟨⟨Z652,(R Z4150 u60 60),Z652,Z652⟩,Z1556,Z2409,Z3596⟩,⟨Z804,(R u50 Z1729 50),(R u101 Z2729 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z915 u90 90) u114 114),(R (R Z1839 u44 44) u52 52),Z2793⟩,⟨⟨(R u7 Z342 7),(R Z3977 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),Z2058,(R u57 Z3118 57)⟩,⟨⟨Z526,(R Z4097 u60 60),Z526,Z526⟩,Z1472,Z2329,Z3357⟩,⟨Z705,Z1589,Z2463,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1002 84),(R u101 Z1899 101),Z2830⟩,⟨⟨(R u1 Z392 1),Z4037,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1204 u20 20),(R Z2142 u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z576,Z4114,Z576,Z576⟩,Z1508,Z2356,Z3439⟩,⟨(R u71 Z748 71),(R u28 Z1617 28),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3718⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3933 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1060,(R u101 Z1936 101),Z2875⟩,⟨⟨Z453,Z4057,Z453,Z453⟩,Z1228,(R (R Z2222 u105 105) u123 123),Z3296⟩,⟨⟨Z626,Z4136,Z626,Z626⟩,Z1534,Z2380,Z3545⟩,⟨Z790,(R Z1658 u92 92),(R u116 (R u84 Z2680 84) 116),Z3780⟩⟩,⟨⟨⟨Z293,Z3952,Z293,Z293⟩,Z1111,Z2022,(R u57 Z2927 57)⟩,⟨⟨(R Z490 u90 90),Z4075,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u28 Z1346 28),Z2267,Z3315⟩,⟨⟨Z676,(R Z4159 u60 60),Z676,Z676⟩,Z1563,Z2415,Z3620⟩,⟨(R u1 Z817 1),Z1756,Z2753,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z938 u20 20),(R u116 Z1852 116),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z361 71),Z4002,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z538,Z4101,Z538,Z538⟩,(R (R Z1496 u89 89) u125 125),Z2335,Z3382⟩,⟨(R u7 Z719 7),Z1594,Z2483,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1015 84) 116),(R u37 Z1906 37),Z2837⟩,⟨⟨(R u65 Z415 65),Z4042,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1213 84),Z2170,Z3247⟩,⟨⟨(R Z593 u92 92),Z4119,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u26 Z1512 26),Z2362,Z3449⟩,⟨Z759,Z1634,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨Z189,Z3937,Z189,Z189⟩,(R Z1073 u69 69),(R u101 Z1940 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u26 Z457 26),(R Z4062 u60 60),(R u26 Z457 26),(R u26 Z457 26)⟩,(R u57 (R u26 Z1245 26) 57),Z2253,Z3300⟩,⟨⟨Z632,Z4140,Z632,Z632⟩,Z1541,Z2385,Z3568⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),(R u116 (R u84 Z2691 84) 116),Z3786⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3957 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1125,Z2028,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R (R Z1388 u89 89) u92 92),Z2273,Z3321⟩,⟨⟨Z680,Z4163,Z680,Z680⟩,Z1568,Z2430,Z3651⟩,⟨(R u65 Z840 65),(R Z1763 u114 114),Z2762,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
