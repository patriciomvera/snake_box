import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2477452 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100066832859176) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 1925339) (lf 139104127590573)) (node (node (lf 253969) (lf 15033958496) (lf 253969) (lf 253969)) (lf 4058562945784431853606) (lf 122060287959190) (lf 8255135803)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 67624193466427) (lf 9298167940976408625308) (lf 3309863)) (node (lf 10537345169) (lf 1630403) (lf 1071984270166769830) (lf 11543830572))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (lf 128105521160357) (lf 14832738445) (lf 140203773485231)) (node (node (lf 927837191354318982) (lf 15302418532) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288702993) (lf 1794139) (lf 572024230805094462)) (node (lf 7969822186296669536392) (lf 33539064438813) (lf 123710025162911) (lf 3309887)) (node (lf 11476967587) (lf 125908377215173) (lf 7047258185) (lf 14228185172))) (node (node (node (lf 581639) (lf 12214362166) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 6510223433) (lf 974947)) (node (node (lf 1812127763) (lf 14228774996) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 68725718605853) (lf 141304291655872)) (node (lf 1286173) (lf 11732412989545260630046) (lf 9445746397716005191888) (lf 3244369)) (node (lf 6778298373) (lf 7896134315035445444742) (lf 1925227) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 12482895930) (lf 92918464454789) (lf 92918464454789)) (lf 792728653582860428) (lf 50583239802948) (lf 974935)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 531458844581478422) (lf 121510733455517) (lf 3211535)) (node (lf 423372451913875478) (lf 140200551833775) (lf 15906709733) (lf 3178861)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 59930565189677) (lf 100066027552796)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 385055) (lf 17047224446) (lf 385055) (lf 385055)) (lf 16040468655) (lf 123709622509781) (lf 68726792364093)) (node (lf 118209782210711) (lf 4501275802401721630746) (lf 53332690034719) (lf 3309867)) (node (lf 15100780689) (lf 42336097181701) (lf 1908841) (lf 12483354682))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 663631) (lf 1144045712696787118)) (node (node (lf 3288473609) (lf 16913031292) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 6376087579) (lf 140203773386943)) (node (lf 10404369013426501156891) (lf 8389107757) (lf 140202699579551) (lf 3227973)) (node (lf 2751766563) (lf 125907840311429) (lf 57731139051561) (lf 15033491552))) (node (node (node (lf 1630343) (lf 13893025846) (lf 1630343) (lf 1630343)) (lf 1053944578930204834) (lf 101553310987325458780586000) (lf 1007699)) (node (node (lf 10403111059) (lf 15034081376) (lf 10403111059) (lf 10403111059)) (lf 4094058533) (lf 68725987057741) (lf 3195139)) (node (lf 10537361557) (lf 106115691405471) (lf 7181492323) (lf 3178845)) (node (lf 125905692565667) (lf 40136939708425) (lf 8255299691) (lf 13087473688))) (node (node (node (lf 110512261111941) (lf 123157785346106) (lf 110512261111941) (lf 110512261111941)) (lf 1062944631225090188) (lf 6174711876) (lf 8523800631)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 123709890928797) (lf 3211543)) (node (lf 1826975) (lf 9371806279240076607646) (lf 15369543845) (lf 3285391)) (node (lf 56628540203047) (lf 745549) (lf 7315693613) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 3837138962656239321096) (lf 7315628109) (lf 8523735143)) (node (node (lf 1187975) (lf 1695939) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 123709622509721) (lf 68726725247036)) (node (lf 1677901832) (lf 12752216234) (lf 69825364451415) (lf 3178813)) (node (lf 15101075609) (lf 55531042086981) (lf 57731273498665) (lf 1105987))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 1712335) (lf 7449747505)) (node (node (lf 9731940489) (lf 13893173320) (lf 9731940489) (lf 9731940489)) (lf 106114751766673) (lf 14967070875) (lf 1153061708313116862)) (node (lf 102814874558611) (lf 1564735) (lf 1843297) (lf 3342663)) (node (lf 3020234789) (lf 8412634141899923931268) (lf 7047028777) (lf 15436144742))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416805) (lf 5839167571) (lf 679987)) (node (node (lf 117108525670547) (lf 15436734566) (lf 117108525670547) (lf 117108525670547)) (lf 4026941476) (lf 51132995575837) (lf 3285391)) (node (lf 14832345229) (lf 140200686117047) (lf 59930162520101) (lf 3162463)) (node (lf 125905692565637) (lf 468414498119122952) (lf 15906726059) (lf 117657945423896))) (node (node (node (lf 7379382255801213173892) (lf 139650460008506) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 52232641372183) (lf 8523849851)) (node (node (lf 47832446984211) (lf 125359358771296) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719513) (lf 139103053717709) (lf 3162395)) (node (lf 14966579351) (lf 141300197695665) (lf 61029808136231) (lf 3219847)) (node (lf 100616656707747) (lf 12175328519692063703106) (lf 68726792429645) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 14027432077) (lf 69826438324271)) (node (node (lf 1433735) (lf 14362894422) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 123709622395033) (lf 140754468831452)) (node (lf 204808) (lf 104466155389082) (lf 105785658223678075989245982) (lf 3326269)) (node (lf 2886000675) (lf 97926681079912863791333380) (lf 7047274569) (lf 1695751))) (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (lf 96218878664867) (lf 1712209) (lf 60480387940400)) (node (node (lf 1450129) (lf 126457259802696) (lf 1450129) (lf 1450129)) (lf 483379) (lf 68725987057755) (lf 141304358772929)) (node (lf 120409073901723) (lf 69823216705583) (lf 6510329936) (lf 3260747)) (node (lf 6778331173) (lf 98530627489893313900199942) (lf 128108474212521) (lf 17046757502))) (node (node (node (lf 40134926082057) (lf 12886425658) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292645) (lf 5839151123) (lf 1876181)) (node (node (lf 117108525670533) (lf 17047347326) (lf 117108525670533) (lf 117108525670533)) (lf 279253416822489110) (lf 105181121517887267174711324) (lf 3178761)) (node (lf 6375596059) (lf 105015911309471) (lf 486445941139456068) (lf 3318163)) (node (lf 1368103) (lf 8560262142083443769540) (lf 7315742821) (lf 138548666662936))) (node (node (node (lf 112711552868493) (lf 1572943) (lf 112711552868493) (lf 112711552868493)) (lf 7449468971) (lf 531476438915268630) (lf 8523833451)) (node (node (lf 84023517546408279781031942) (lf 126459138850916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717040758936) (lf 9298167940976811344076) (lf 3326235)) (node (lf 15100797085) (lf 581699) (lf 4353927054535982366758) (lf 10470088732)) (node (lf 127005875314855) (lf 1925325) (lf 139104127639781) (lf 126454307012636))))) (node (node (node (node (node (lf 548869) (lf 102265856147496) (lf 548869) (lf 548869)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 130307497500845)) (node (node (lf 385041) (lf 15302393956) (lf 385041) (lf 385041)) (lf 11879702699) (lf 118761685827734) (lf 2072701)) (node (node (lf 118209782161559) (lf 139654889193596) (lf 118209782161559) (lf 118209782161559)) (lf 67624059232283) (lf 1826911) (lf 3326247)) (node (lf 12953297049) (lf 1613893) (lf 127558852591782) (lf 12214255623))) (node (node (node (lf 4630585349) (lf 12886310956) (lf 4630585349) (lf 4630585349)) (lf 128105521160329) (lf 15906480269) (lf 140203773452463)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 6376104027) (lf 572024230804963390)) (node (lf 1269787) (lf 68723570860077) (lf 140202699612375) (lf 3326271)) (node (lf 11476983971) (lf 117111478853765) (lf 7047258153) (lf 14362001415))) (node (node (node (lf 1122439) (lf 13087719478) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 53331750363153) (lf 974931)) (node (node (lf 5570224147) (lf 14362001487) (lf 5570224147) (lf 5570224147)) (lf 3691405331) (lf 53332555767885) (lf 141304157438144)) (node (lf 51131384569883) (lf 11732696719070832476190) (lf 6913040483) (lf 3227987)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 7449976939) (lf 102264782405656))) (node (node (node (lf 110510650499205) (lf 13893058618) (lf 110510650499205) (lf 110510650499205)) (lf 1062946280693907620) (lf 6174711890) (lf 974903)) (node (node (lf 17044108140563) (lf 138552693194836) (lf 17044108140563) (lf 17044108140563)) (lf 855785096552431766) (lf 139103053766813) (lf 3244303)) (node (lf 1302683) (lf 140200551833759) (lf 15638241445) (lf 3195245)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 68726792478765) (lf 102265050841116)))) (node (node (node (node (lf 1106053) (lf 109962437656616) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 7315529805) (lf 1957999)) (node (node (lf 647199) (lf 13422362691) (lf 647199) (lf 647199)) (lf 11745452199) (lf 119311441764553) (lf 68727664902236)) (node (lf 6715326495144419672198) (lf 4501284809600976371738) (lf 69825498701911) (lf 3178801)) (node (lf 15101075613) (lf 55531042054213) (lf 7047274597) (lf 1572871))) (node (node (node (lf 13221568645) (lf 11543371820) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 647239) (lf 1144045712428351662)) (node (node (lf 5435957257) (lf 17046683715) (lf 5435957257) (lf 5435957257)) (lf 106114751783081) (lf 4501428942933745877018) (lf 140754603065566)) (node (lf 10404369013426501148690) (lf 8389107741) (lf 8265145767599913156766) (lf 3342661)) (node (lf 55528088969251) (lf 125908377182341) (lf 860233) (lf 15301640199))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 123709085556937) (lf 1007667)) (node (node (lf 84672462880915) (lf 15301640271) (lf 84672462880915) (lf 84672462880915)) (lf 4026941476) (lf 53332555702301) (lf 3227907)) (node (lf 10537361549) (lf 140200686117051) (lf 6913024035) (lf 3195229)) (node (lf 95119098552453) (lf 57729796874309) (lf 7449960491) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693858444) (lf 990910679573102740) (lf 7986798679)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 139103322218701) (lf 3227927)) (node (lf 10671579287) (lf 12953575609) (lf 1062977070777794724) (lf 3342703)) (node (lf 88858040197222780681601030) (lf 745551) (lf 8389501005) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 468396903785332744) (lf 14027432133) (lf 7449927727)) (node (node (lf 1302673) (lf 14227767363) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 119311441666201) (lf 17249050861)) (node (lf 204822) (lf 12752216218) (lf 69825364418591) (lf 3244349)) (node (lf 15101075601) (lf 46734412128261) (lf 860263) (lf 1597575))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (lf 58827831877675) (lf 1695943) (lf 7315529777)) (node (node (lf 1187981) (lf 116561655005256) (lf 1187981) (lf 1187981)) (lf 106114751733905) (lf 122060556427418) (lf 140203706269886)) (node (lf 120407060603027) (lf 34638576148527) (lf 53332690051153) (lf 3162443)) (node (lf 24741763391493) (lf 8412670172895966150788) (lf 128108608659657) (lf 16912449543))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 59927477755949) (lf 6107603027) (lf 549504032302579762)) (node (node (lf 86321931657349) (lf 16912449615) (lf 86321931657349) (lf 86321931657349)) (lf 491556) (lf 68725718556701) (lf 3293443)) (node (lf 990878240020267148) (lf 140200686117039) (lf 55531981545509) (lf 3211615)) (node (lf 1026915284316102818) (lf 468418346611163144) (lf 16040943787) (lf 123155503644696))) (node (node (node (lf 1155085) (lf 1572931) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 531476438915366982) (lf 8389615723)) (node (node (lf 47832447049751) (lf 126458870415456) (lf 47832447049751) (lf 47832447049751)) (lf 101717107875993) (lf 121510330736797) (lf 3195163)) (node (lf 14966841503) (lf 17248559289) (lf 4353927054535982596166) (lf 10200743943)) (node (lf 127004935774371) (lf 1695949) (lf 68726792429613) (lf 117658213859356)))) (node (node (node (node (lf 1597603) (lf 138549740404776) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 15906480325) (lf 69826438291503)) (node (node (lf 1433759) (lf 15033172035) (lf 1433759) (lf 1433759)) (lf 3288719405) (lf 1008925627905638600) (lf 2089087)) (node (lf 10268893321) (lf 4094124077) (lf 123710025195735) (lf 3211583)) (node (lf 6644097059) (lf 97926681115943859833552900) (lf 7047274537) (lf 1105999))) (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 53331750395977) (lf 60480119504944)) (node (node (lf 1712273) (lf 138551887888456) (lf 1712273) (lf 1712273)) (lf 417827) (lf 53332555816989) (lf 141304224555201)) (node (lf 120409073868947) (lf 69823216705567) (lf 6510313552) (lf 3293515)) (node (lf 55528088969221) (lf 98531217785703672605851654) (lf 128108541542600) (lf 85772107743256))) (node (node (node (lf 79790579942186610048679940) (lf 12482797626) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130303739125925) (lf 102157552558725185994768402) (lf 16913301716)) (node (node (lf 954848893111279762) (lf 117661971955796) (lf 954848893111279762) (lf 954848893111279762)) (lf 531458844581576742) (lf 139103322218715) (lf 3211529)) (node (lf 4228112407) (lf 140200551866551) (lf 486445941139456036) (lf 3342687)) (node (lf 30239321546787) (lf 7969930299079227113608) (lf 8389501035) (lf 139648178307096))) (node (node (node (lf 95118293049477) (lf 1695936) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 122609976533143) (lf 8523833435)) (node (node (lf 100615582834835) (lf 138553766936676) (lf 100615582834835) (lf 100615582834835)) (lf 105565532782744) (lf 8265136760400524181660) (lf 3178789)) (node (lf 12953313433) (lf 680003) (lf 128108608413863) (lf 11274616839)) (node (lf 127005875298467) (lf 1794255) (lf 130307900350637) (lf 138548935098396))))) (node (node (node (node (node (lf 286739) (lf 12886278184) (lf 286739) (lf 286739)) (lf 1384489) (lf 1679437) (lf 139104127393965)) (node (node (lf 647185) (lf 15436611686) (lf 647185) (lf 647185)) (lf 11879702695) (lf 999917878962077846) (lf 68727732019293)) (node (lf 100615985488019) (lf 4501284810151336230954) (lf 53332690034775) (lf 3195179)) (node (lf 15100780697) (lf 46734412161093) (lf 1071984270166769830) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 1144045712696983758)) (node (node (lf 1140957193) (lf 15436636262) (lf 1140957193) (lf 1140957193)) (lf 11215841098488869093392) (lf 6241869907) (lf 572024230268092478)) (node (lf 10404224882845128286226) (lf 68723570860061) (lf 122610245099679) (lf 3350935)) (node (lf 93469629776035) (lf 125907571875973) (lf 7047258185) (lf 14362402902))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 5436416017) (lf 974899)) (node (node (lf 369322658980085779) (lf 14362992726) (lf 369322658980085779) (lf 369322658980085779)) (lf 3959840803) (lf 68725987057749) (lf 3162371)) (node (lf 50579481247756) (lf 106115691405495) (lf 7181475939) (lf 3277139)) (node (lf 95119098552483) (lf 8486466157489704943750) (lf 7315742819) (lf 12886147096))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 8707655931444491223180) (lf 5704925252) (lf 8523800679)) (node (node (lf 30238247673875) (lf 139652204838996) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168998) (lf 123709890928845) (lf 3260687)) (node (lf 1302679) (lf 7084410014100092207262) (lf 15906676933) (lf 3342701)) (node (lf 30239724199971) (lf 647245) (lf 8389501029) (lf 12886179868)))) (node (node (node (node (lf 1204357) (lf 11274936360) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 6241755205) (lf 7449960551)) (node (node (lf 647215) (lf 13423370312) (lf 647215) (lf 647215)) (lf 12819226795) (lf 119311441764505) (lf 68727664902204)) (node (lf 7895918115861830975622) (lf 105015911211163) (lf 53332690001951) (lf 3211569)) (node (lf 12953264273) (lf 46734143692805) (lf 7047274597) (lf 1572999))) (node (node (node (lf 10000375941) (lf 13892943916) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 778319) (lf 7449976913)) (node (node (lf 5436219409) (lf 17047249022) (lf 5436219409) (lf 5436219409)) (lf 106114751766697) (lf 14967087323) (lf 140754603065534)) (node (lf 87421711769747) (lf 68723570745373) (lf 9371954918371161129118) (lf 3211591)) (node (lf 3020202019) (lf 8412670172896167502018) (lf 860201) (lf 15301927012))) (node (node (node (lf 22541129293829) (lf 117659958689846) (lf 22541129293829) (lf 22541129293829)) (lf 1417261) (lf 123709085524113) (lf 811091)) (node (node (lf 86321931657363) (lf 15302516836) (lf 86321931657363) (lf 86321931657363)) (lf 491570) (lf 68725987057693) (lf 3252619)) (node (lf 14832345243) (lf 106115691372719) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 125905692598437) (lf 44535120437257) (lf 4501501009324950700074) (lf 13892780056))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 1761367) (lf 7986798647)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 123709890863261) (lf 3277079)) (node (lf 12819095707) (lf 141300197744817) (lf 1892455) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 876623) (lf 8389500973) (lf 10469629980)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 468400752277372936) (lf 14832771277) (lf 8523735087)) (node (node (lf 1433745) (lf 14228676692) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 123709622493385) (lf 141304224653533)) (node (lf 1677901832) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 1008893188419813520) (lf 55531042021381) (lf 7047274569) (lf 13422362631))) (node (node (node (lf 13221798021) (lf 125355869110316) (lf 13221798021) (lf 13221798021)) (lf 10994520702001000833058) (lf 1827023) (lf 60480388137040)) (node (node (lf 1187977) (lf 123158724870216) (lf 1187977) (lf 1187977)) (lf 864788446912512144) (lf 1810525) (lf 141304359002337)) (node (lf 120409073885339) (lf 34638576148511) (lf 53332622934096) (lf 3195211)) (node (lf 55528357437477) (lf 1630279) (lf 128108608659625) (lf 16912539772))) (node (node (node (lf 40133852274697) (lf 138550679928886) (lf 40133852274697) (lf 40133852274697)) (lf 33538124849165) (lf 5704933395) (lf 2072805)) (node (node (lf 117108525703317) (lf 16913129596) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 68725718491165) (lf 3326211)) (node (lf 1302559) (lf 140200686117023) (lf 57731139018789) (lf 3244383)) (node (lf 1026913085091496068) (lf 468418346611146760) (lf 130857723322538) (lf 125354526933016))) (node (node (node (lf 95117487743109) (lf 1597632) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 531476438915366934) (lf 8389615707)) (node (node (lf 84022336846697872777953286) (lf 138553498501216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288604825) (lf 139103053717661) (lf 3244315)) (node (lf 10671595673) (lf 1153027620231119024) (lf 4353927054535982596134) (lf 10201653272)) (node (lf 100617059377319) (lf 1679555) (lf 68726792233005) (lf 123155772080156)))) (node (node (node (node (lf 873787397950718084) (lf 139649252048936) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 1695903) (lf 15033983072) (lf 1695903) (lf 1695903)) (lf 3288719401) (lf 1008925627905638552) (lf 69826438225983)) (node (lf 14563877015) (lf 4094124061) (lf 140202833862875) (lf 3244351)) (node (lf 3615787041520735256611) (lf 125907840344261) (lf 57731273269289) (lf 1695879))) (node (node (node (lf 188423) (lf 102266795671606) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 5436448841) (lf 59380607877168)) (node (node (lf 14027202705) (lf 139651399532616) (lf 14027202705) (lf 14027202705)) (lf 417811) (lf 68725718605909) (lf 141304291885280)) (node (lf 981871590655615122) (lf 69823216672815) (lf 15101321437) (lf 3342667)) (node (lf 3020201989) (lf 98531217821735768159698950) (lf 128108541542568) (lf 92369177608216))) (node (node (node (lf 79791760533807327459983364) (lf 13087752250) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130303739125901) (lf 1744981) (lf 1040503)) (node (node (lf 954846693886673028) (lf 123159530176596) (lf 954846693886673028) (lf 954846693886673028)) (lf 531458844581576726) (lf 123709890977949) (lf 3326217)) (node (lf 6375596055) (lf 140200551866543) (lf 468429893160960036) (lf 3228003)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 7315742765) (lf 92369446043676))) (node (node (node (lf 112711552966797) (lf 14228652116) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 122060287959238) (lf 8523833403)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 9298167940976811344028) (lf 3211559)) (node (lf 15100797081) (lf 811075) (lf 130857454854342) (lf 11275395112)) (node (lf 127005875364007) (lf 1925327) (lf 139104127639725) (lf 139648446742556))))) (node (node (node (node (node (lf 548883) (lf 11274838056) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 5436448837) (lf 1067481769849749676)) (node (node (lf 253959) (lf 16913006716) (lf 253959) (lf 253959)) (lf 12819243183) (lf 122060220711062) (lf 68727731888189)) (node (lf 118209782145171) (lf 4501284810151336230938) (lf 69825498701915) (lf 3244331)) (node (lf 12953297041) (lf 55530505183301) (lf 130857387475110) (lf 12482723847))) (node (node (node (lf 9463472261) (lf 13087637548) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123428) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 5435957261) (lf 16912449603) (lf 5435957261) (lf 5435957261)) (lf 97318524526761) (lf 6376087635) (lf 572022031244836926)) (node (lf 10404368998033204142098) (lf 4094009373) (lf 140202699612319) (lf 3178821)) (node (lf 1351717) (lf 117111747289221) (lf 7047258153) (lf 15033171975))) (node (node (node (lf 1368199) (lf 12214460470) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 6510223377) (lf 1007715)) (node (node (lf 10403094675) (lf 15033172047) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 53332555767837) (lf 3187075)) (node (lf 50581561647116) (lf 106115691405487) (lf 6778806307) (lf 3342675)) (node (lf 125905424130211) (lf 1646665) (lf 7449960547) (lf 10201096216))) (node (node (node (lf 110511187370117) (lf 117660227125306) (lf 110511187370117) (lf 110511187370117)) (lf 1062946280693907596) (lf 50583239802948) (lf 8523800663)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 104465954168982) (lf 139103322218709) (lf 3326223)) (node (lf 1564831) (lf 9371810785588483047582) (lf 15906676901) (lf 3244399)) (node (lf 56628540137507) (lf 630851) (lf 7315693645) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 13892911144) (lf 1335429) (lf 1335429)) (lf 468400752277372964) (lf 7315497029) (lf 8523735147)) (node (node (lf 9961593105864873607174) (lf 1695811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 123709622509769) (lf 68727664771132)) (node (lf 1253401) (lf 104466155389082) (lf 69825498701855) (lf 3326257)) (node (lf 15100747921) (lf 55530236715013) (lf 57731273498697) (lf 548871))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 909391) (lf 7449976881)) (node (node (lf 360314359609655304) (lf 13422420040) (lf 360314359609655304) (lf 360314359609655304)) (lf 97318390276241) (lf 14832853147) (lf 140754602934462)) (node (lf 102815008792731) (lf 11658900734477227884572) (lf 9371954918370892693662) (lf 3227975)) (node (lf 6778298403) (lf 7822338331541218279556) (lf 7047028777) (lf 15435874311))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 33538393350181) (lf 1008921229322190992) (lf 811059)) (node (node (lf 117108257235091) (lf 15435874383) (lf 117108257235091) (lf 117108257235091)) (lf 409636) (lf 68725718556749) (lf 3260675)) (node (lf 121506572230797) (lf 106115691372703) (lf 1876069) (lf 3277149)) (node (lf 125905424130181) (lf 468418346611163204) (lf 16040960235) (lf 116558433779736))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 47834326425623) (lf 7986667575)) (node (node (lf 30238650327059) (lf 139652339056726) (lf 30238650327059) (lf 30238650327059)) (lf 106115288719529) (lf 139103322218653) (lf 3326231)) (node (lf 14966579355) (lf 12953526449) (lf 61029808365639) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 745539) (lf 7315497005) (lf 13892812828)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 468400752277356552) (lf 15906513101) (lf 69826438324327)) (node (node (lf 1302663) (lf 14362001475) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 119311307448473) (lf 16980484317)) (node (lf 1677901832) (lf 12550750362) (lf 105785658228184424664121374) (lf 3309885)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 7047274537) (lf 13422878792))) (node (node (node (lf 7231862348606289805445) (lf 126455380754476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736874783114616866) (lf 1958095) (lf 60480388137008)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 450611) (lf 53332555817045) (lf 141304359002305)) (node (lf 102815008776339) (lf 69823216705591) (lf 6510329948) (lf 3244363)) (node (lf 2751766533) (lf 56630687899719) (lf 128108608430249) (lf 17046683655))) (node (node (node (lf 40134926016521) (lf 139650191573046) (lf 40134926016521) (lf 40134926016521)) (lf 59927477723173) (lf 6107619411) (lf 2072789)) (node (node (lf 117108257235077) (lf 17046683727) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 2080595991) (lf 105015911309487) (lf 59930162274341) (lf 3277151)) (node (lf 1026915284316102788) (lf 110514274869385) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 13423345736) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 531472590289027094) (lf 8389615675)) (node (node (lf 84023517438318590189256710) (lf 139653010145376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105565532897432) (lf 139103053652125) (lf 3277083)) (node (lf 12953313437) (lf 565315) (lf 4353900032388126785574) (lf 10469212167)) (node (lf 127005338443943) (lf 1794253) (lf 110016824868412175078228012) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 15906611405) (lf 140203773485287)) (node (node (lf 1695919) (lf 15301640259) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 1008925627771322520) (lf 572024230805094494)) (node (lf 14563877001) (lf 8389107771) (lf 140202833862871) (lf 3277119)) (node (lf 11208532131) (lf 112713432342661) (lf 860261) (lf 14227767303))) (node (node (node (lf 319495) (lf 12886392886) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 6510223437) (lf 1007735)) (node (node (lf 1204243) (lf 14227767375) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 51133398294557) (lf 141304291885248)) (node (lf 981886983952629915) (lf 69823216672799) (lf 17248821465) (lf 3211601)) (node (lf 6778363941) (lf 127008023060679) (lf 128108541313192) (lf 94568200896536))) (node (node (node (lf 79791760605864921497911300) (lf 109963645616186) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739076749) (lf 51132995625029) (lf 974951)) (node (node (lf 954848893111279748) (lf 125358553464916) (lf 954848893111279748) (lf 954848893111279748)) (lf 531454995955236886) (lf 139103053766869) (lf 3162383)) (node (lf 6375858207) (lf 140200551866527) (lf 486445941139210276) (lf 3342691)) (node (lf 30239724216359) (lf 8560262138234951729288) (lf 68726792478821) (lf 94568469331996))) (node (node (node (lf 918820095555379332) (lf 14362869846) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449600047) (lf 999917878962077846) (lf 8255266875)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 34638710399019) (lf 9298154428528259072156) (lf 3227943)) (node (lf 15101075615) (lf 1614019) (lf 130857454854310) (lf 11543085063)) (node (lf 6715398561535624495238) (lf 1794243) (lf 139104127590605) (lf 94569274638376))))))
set_option maxRecDepth 524288 in
private def p2477452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282563c1f914492b1625a8ac0922b0fe448a4ac388a211da560c32915752afe1fa83ff09f12af6220863c926307dc311857e8a030ca44ec893089fb14041fb84fc957717b43484ab98c8a0b3255bc6710d1d2ad60228049090d2ace3c480a0956303842818480955f174c1234aad871616ac5224aab838a08fc1304aa9847e0692553c1a712fd2a96036822c954327641664a9988ae14142394a958ce21a8a39bc18113ad1b2e440887910e61e2c54c85e5152a110421f86610b3e2a84552868b0d1a12e429986cb0eda1cdc1f885450ab615640d781c105920e5c329872708b21ca63b786c500111b2e330872f0d961ca455381af038200241cb84590ab211cc2a183ba954f19844fd855b077619342394aa58c8e19d4339855b0ab20fc40e08737072e2a8e3b6872895432a5c4404a9f84de18da54aca990bca220434186c30b3e18d43058a950a712a76076811495332a644404a9b888218ea54cc8830cb221f454bc4c514b12a56281850b0d562222549c4c514092a46072811492f70bbc4bd4a8f855a0dd2535ca6b05992a3633b8a8b899a1a3a39ec73d07e12a260dc85a3042d2a1e15b82de950b0c741664a8388860f4a4bbc2e905ce0a444bb498d863e2632540c0e1022529fe03783de94fb16541c68a7b0aee15cc0f3860d122d29ee2a4854b122d29e6262846294ef0efc2be4a75856e2862539c0e901ca248a538c31f124d293e1c58a4e94df11041ea4a6d859e29ae328846294d3140c2434a6781da19bc16e430f825e0c3a532c2b105520282385c2a50e16023a531c0ed02251b86370808e94c3150c2b94a5f8c0a28ca52ec1f905c9291e2c68a4694b7131c2314a5988a2118a52bc4410a751b3600486cb0d9a1cdc2ec83f094ab041c1744a538cc6215a528c73707e1293e2a18558949b040c2414a4b871616842af4a49898e290a523c5430bd2156a522c55d0c9a1192521c38b08d1290608182e6947f0e0c2344a3d80b2046251dc2ad04d528e632f8900946f040c17982e6946b0e2c2ac4739823608920f8c1f105c906ce0d982168da30fc43688738946701f41354a3183be0ccc16d4a2f8516068c1254a2d80b20452514c31b145128ae121826894530ae44984a278b5e11041e94a2582060ba2511c3bf0b66160a510c66d03c60b6a50fc03d007e0b7a50ec6670ce226ba50dc59103c6083a0ebc3450625074e0e9800f03ad286619482ca942f107c2e88402942b1b943b4871e942717943464a1182d2283e05c80a0941b07440e4801c820304042404a0b8a3611f2504c0ff0141281e0d382ca80cf019c1d183de851302e414480a0940b1a2c501c64908c51cce1cc87330ede1c9a363c6c70e660fc2500c65308be15624ffc103131d27f6308850b0d4927ee2a1855a93f31dc436449f7888e18f24fac3c50b6e0f024f9c31309621aca4f8c6710d1927be15c831f05a127b62e185c70ab127ae0b784b10a5927a6228847493cf0f4405583ce93cb0b344f1c65108c91a9e2a186650ae902c6113822905e6009c05880708d4b1a9c31f86a493c319f418249df8c8a192c35149bb855a26ea4eec669066e0b724edc5d704cd2766325868e93af272405089d5825e0d6418949c9847627224e9c6110c6927463e189cf85720b3a4e6c3bf090d272e09880ca8e6b1cd41f849c986ae0c424e3c5b7110925c64488970938b0d741af80a09387254c46249c18a3e1aba4dfc337111126f6189812f014126ee0e282249373131423449b7847e0c5a4c8c35905cd25c64b885b913211b5e1f886d70e7926d615c831d05a10d261a38348936708ec1a383109363255c47149af8a161a8a4d6c81f1336208a4d5c163132f0c4c18b8167132d26a615380a0934f0d6c17349a584760d7418849a383ea0d5c17149a183060614440499f86a60d54050499d898a14ea4cdc34505cd26660fa80a0932f0a34050499592fe20024c9c1f9045526461f9843108660ecc1ed498f877e120a4c6c6770d1d262e0f882e8931325fc41f498786a21ab24c2c01d13070dfc1c083de9303212c4bfc2b7059d25f61308263084601fa1a4c349014125ee0fa897492f30a1c4bbc167014125d61a682e292e70aac0fa822c92e310c421983e092df1964417496d855602824b5c34b06250c86196832110dd25a62a1858d0ab9259e1a586ae92cb0f841ef84130765258e01082ce92c30efc2c1495f8dd21bce3b886f292bb08dc38286fc92b707342dc822892b3125c067812092af131c23447058ee21c124aac2f5055a089244ac8950039254e228846492a321743c4801c929f1ad4440494d91060644478494b82de04f24a4c3370d45251e309860d128b023c1f886e112871dc439a49418b6a15fa49fc16b0192042a49ec5030d3d13b627684dd080524ee047805f0dbe1dbc36c4939825e0c4a49bc66d0aea193c16f493580ee09aa499c7310dcf023c36b86e6926306c4165492f837e0b2a496c1a3040524ae0bf8193014124a60dc82ca924f0ae4166492584d6099c0d0824a9247002404786c90ee21b82490c009123f1b34365491d85720b2a48dc2b7059924661c8891780120fc4365876d0e6d245620084fe8e171b7c3b7870a922706240bc80a0922319bc487c0ed08ed24360f486130ae9242e23a865105b9242621f84cb0a75241e25d85050a6d24162cf859311f1) (ReplayFast.packedGroup 6 0x29b259ec677167525e605c8978967713143474b398c9e156a593c10705cd1b1600481c30d8a1dbc37d4afd89a62cca57cc88315eb167c577c55b158b193c1674ab382620c4a506c0e103b20b7a4d6c23f0621247e53888588daf13144c6436f824e002448f86f4829f2b1436b814f10460dbc3ef832b096a2a82399c82305e20b5408189ac89ff140c23e44ed8ce6176c345436f896a0534550831f03ae20820a7c6d7029e1ccc27f84b50d06117427e82a9056213b4577817f06de2832084c10905cd285e17882e690bb0b940fa892a89ff12d427f8a7d154113fe42e868308ba2bbc27e8aff09fe107c2108267047624ac48ac045008e0bb242ec34506a21a0c22e8aef122a217427e499985e62662399c14f096a2ccc3f2414f8e66062c0a74a0d814226f6022804705c513b61a2834f131a0d8e4318ab2829f1ccc43d887509da0d8c43d8733029e0a1c43a84ed0dae12d450b8077137a1e3443a824306b60c5c44481311466175c2f28269141a220a50bc78d10f61b5c25a80a106b226f20a7c73310f621d4276814f06c72bd425a898c829f1ccc36b887b10ea1e3426e84b5029e175c50b8a3311120d6c1b1885900ee0ae418f8a0704c128ce338868a829f21ec43a84b5029e26f2399c6d70e6628cc25a8af9055a12d459382b10d06117457e89d6966f1ef40dc87d494671ccc36b84b514662be657c898d0f112cae1a882ea95f3011c022834505d928ce399868308ba2bf436b84b514662be4595818702ee028456b8b2696570bbc593cb13164729c44344b1395420c7c42d878710c2200c583ca790c921a2c2f585db160d2be6341845d15fa2c4c5664a338d0611741a28aff09f2107c25a8a328e6712d439989bd931a2162399c68308ba1b5c3c6873311121974338888110f221cc3c58afd096a1a2c2f585db15f22c8c338868b0bb617ac3c6887910e61e2c4de8b07100926f615382af13792c8e338833106ae0d6454a86a10142143c28386150146251257cc881096a1a0c22e86d70e662224338865d0d16175c595867106622c54350473386b6053418946d7958a1b5c40f87330fbe2b26195891a8e672b1436b882303161cca53ec32b063e1f8a51ac13d06251b5e39984b5146a1b5c550832b164d1b5e25a8b230dae1ccc51a818b15f21eec3f584630c921a2c25a8a6d034e11a41c1838b0fee175c2b5838508c6114c22a87ed0fce1ddc341845d15de245433185db160e2b242da87f914fa0f2408c4b3581c2121a599c32b15412c8e5918a3496630d2c1884b0794da118c0db81a908aa114c48b4ae58a2614444a24ad588a6118a55fc58711a1053e2768243029e099a51ac7330dae12d443a887b10ee2be43f284ed131a2164121814f161609a42eb85fb0d16220c32385ab14691cce36b8ac5096a11743418abf15fa1ccc40f883310522b9441a8ad5093e1efc4bf8a7908d2069c324845107061a2c41885d70ad62c1c41487810b6a0f0c220847d0a0614d2583c7ff00b228b40708a27076a120a56acac50d06117456a882295bf190c53c47338d06117427e873315fa12d44c68adf0f122c1c15482b1165f05dc0504b2d8d361af2584c7a50a0611fa56fc6d70e661174596849f15be011402487a914f2114424187a495bf1a0c22e84fd15be061c5844b2d96461cca595caff09f228ce5858a3296531a84305858695bf1a0c22e8afd16260d22399c6d7096a21dc52b88808daf2b7c36b8732964f062c3f046d7896a062c57c8b270eee1f9c3f687dd14da118c0db81a90c92115422980090d161b542ed85eb0dad2c9e57c8a6d08c611a40d3864907061a2c2eb85e50fee16e42b54b258c2221b2111c22307b52c8e22e868315a92c8652c88c4963f182c2c04b1d86560b3258dc1e30c2215e258cc64d08c5217625a898d10ba21c458bc32b156d12161df848495df0fcc1fd84fe8e672b1456f83c7096a2bbc412882b103e25fc23184690c92114c012868b0aae176c2f5873307e12bbe25a8aef0c86118a577c68308ba2bf427e83c7096a2c4c0bb8b07055a0aa457780a0960f1a0c22e84fd02a212d45834aef8f221ea43be8a6d08c611a401281a908aa1e1415b8a1f15ca2bbc5494b158c5a2672589c68308ba061c27e4b11853a0a8c587c343142b285404746e58ed21b92586c98d10792c2e0d38a6c961313f457e814d02ee028411d8314960f29b423181a70c9209ac2eb868a94a719745294b05837220d2581c2b714412c0621c83b507b92bfe257831295fb0fcc1fd84f895f71984331884c87670dfc1d94af9865629aa42ec85d09da1f8a578c2b712512b7e41f8adf15e2201257bc45108c12bd642c8af384860c42578c8730f160f1c25a8ae512fe06a40db846908c6192422a868b15df002420786d507321c943954aed91062bae0dc897e95bf20fc25a8adf0b722b944414adf95be20fa0a7c14f062d2ba6198831095bf12d456f8ac510462b9444181cd15cf28fc2b54ae592fe11a423185570c921a2a571c0fd09012b862eb8a0495bf175c25a8a0495bb175c2b54adb839a15aa56cc1030901266617382e501fe266256bc1f505c92b560c1819109f922e62c985ab11712b4e1988ad18c161a82567c4ad08f928e632e8a38927b182c49e4acd869e0d340504acb837e06c440b4ac9901213b43ee496d856625b21b1c36106c6)) (q (ReplayFast.packedGroup 6 0x118c20684648e9f1b443a784d697e32fc404786e50e921d5c28a845112a6118c20684d697fb1b2437e4bfb97e214525fcc37b06ee11925fbc65511052fd632a88fc97e71d4c28a4bcb9796044a5f8c4530946118a5f7c50b01f12fb622984b70a0e12aa5f5c45108aa27e64fc80f8979719f40ae8bca97d3023c37087270d9211542318465081a0e625f3c42f085a1a7a5a8c37b16a12f96307869e97c7014c1518447015d2f8633e850f17952eae31e8637087e2eaa5efc67d06722f7630a86a097b72f4452283910e69051e0a3846900e60e0c01b4759901e1d625ecc60b0afd2f5e2f38a508eb3004400d80190eb12f562818bd38c22199434f4bd18bb215142ad4bcf88a612dc2314bcd8c1e176431b4bcb86761a8a37dc0110df52f2607082ec972321ec5c84bc788a2296a5c0c01117012c160d88b04978b00f401d811497870ed4305857c9783150c2c8855a977f06d42ad4bbd8b9e189a5ddc8490036004400c877097730a441004bb78cfa26ba5dac67d16ad2ece2be8583052618a25d8c38b0ab92ebe25b84c30e792eb6221843b173d2eae3078734935f199c4d74b578cca2d5a5d4c6d30e5e0eea5d3c66d03c616442a18576974b16a45d1c38b14892e0e0088b829743175c34c4b9f8a0e143c4a24b9d80a604625cdc0590b5e085a5ccc04f04252e5e22a80e501892e562638536970f00445c34b9388aa118a5c8c01b003200443b74b8f8c1e245a5c6c5e914952e2e21f89449713140c1da847e8e13172c11bc0090e1208da5c3c01900361d424afc0c1024e257c07b4b85866e19a415f89dd14f60b6a5c1c01b003225425c0c01b00321d8a5bfc059144d1bee00d86fa94f7077c53d4b7d8a0614da5bdc7570a292de653387a10662140c3574b6b81da21fa53dc1db14e50e361c6846893eb10ac49983bc930717a431e492d8cd20b6a456c89b118e1e9c49148a995e60062452c13b0a3612ca18cc35b0631228609a81d6913b0aec15e8920827304e40eb48998fd20c4a44ac35b06210c3e15482b1061d22462a28652911b141c285873d0da21b7c36a88758a8e194a187c349061e0282421c6910d1a130426a867314a1209e3ee81b90fed202615b82dc8fd304ec1ff46fb80321de20e1c72912421bec52885f103851f2643d8243002221ec11f824300321dba3d4c09713051e863378b6a803b1ea400e47818f6a1fa23bac7750f911dc63c287708edf1e343b747798f4222523b6c7a50ed91da63d887688ec71de43b1475f8f5a1d7a3aec7b90eb91d663be87588ea31e043a8474b8f2e1d2a3cec43313e9100e3ce8402870301241c04793808e24b21e2c43307890f0621983c0878710cc1e147258f3a1c921dec42b07790eee21583ba877310ac1dc43bd86f20ef21ddc37907750ee61bc83b888071e4c201401b8036100a008c0110805006600c8402803b227400e47e9915200723e4c7c900391dc6421801c8edf21d400e476d913200723b4c8a500391d8e3f4801c8ebf228400e475d915a00723acc80900391d46413801c8e97223400e4725912200721ffc3ff00390e061c0801c87eb0fd400e437f86fe007236ac7250da91c8e39287228e331c9438c470f8e4a1c3a381c7250e051be639286f88ddf1c9437746dd8e4a1b721f8c75907e100263ac80088d9f1da4367454d8eda153222dc76d08b51bfe3b686fe8dd71db4375472f8eda1cba39ac7710e691b263b886c88e8f1dc43b147458ee21d2a047c76f011d1bc63b786f08e871dbc3a8454d8eba153239dc75f0a99116e3a1845a8dc71d1c22d46df8e8a116a1f8c73b07e1023e36f808e8da71b8c04740098da60022367c6cf00111b5636a800894e700f453949ab86fa29ea4c1c09d135525964c18964927700ec49d490d8cda243256dc5b515b5019e24b8066945717f45154b778b1a27ea4fac38113e9277615f89dc92e70bbc4b941ef807e07ba0f5c03f03d503d601e80f483db00fc0f6445b86f6116a2a6c37d0a990e661bb83988c3b10bc30e4519885a146228ac42d0a29145e216851687370ddc1cd439786ee0e5a02fc03b00bd017601d805c80b700ec02d43bd80820ef21ddc04107750ee602083b8889310a422440f9807a03e207bc03d01ed2dd61ad86b2851310dc1444a11886a28421d7c37f075d01c60218070889f10c4227410d808a0432085c045021524b6145892c8403011c1004627886e189a0ffc04703fd080e02382028a5b10d429643ad86fe0eb21d8c37f0761189621b86248c5310dc314462b886e18aa295c4350a5514be21a852e878b0e041e243c187020f021e1c38107852abe1478aae93d710d44f5493f808a24fa5b9c61116e3150c2ba4b6f94061a3a5b6c32b09a62ada5b5c45101da11d253fc3bf14fd2da655382248dcb1b9404749f9801227e43744b07898a2c1a5b3c2bd057606dc4904b638d4218dc14e8b6296cb11543294b638d3e18dc0af82a3142b28541a04b13898a2c4a5b0c0ed05bd2d7e4688b5d8b6a15f25adc1f7052d2806500864d0aa611924a1c51507e2250c3a946c98d9200225acca7110c52afe19882db1442076455f4b578c221a825aaca7110792d4e0f1821296a30df43294b4f81c2120a5a6c6350c7a183c1518944969709041314b498a061aca5a3c4c50d152d1633b831f0d192d0e15b82da968314c435e4b3f898a) (ReplayFast.packedGroup 6 0x2b142ae4d47881e350a6a2c1b91a7e21a46a0886f14da34e26a1c7290e4e0e5a6a0c4cd065627641654d3f8322216269ec1b905a534ee31183530d5934e632b88649a6f131c535499385e6264a69ac2710a7614dc056815f0da534ce139826f0ae934c6165864f0ab934be0d789209a5b0e2c4a94ce38372157a597c187165d32d665a886f0caa167c4354cb590c61e2465a859f0b5a164c435880310da21641948821055a29f40bb8187030602843e181f70232012c4ad4c919446324453b4cb3805e196420e83ae985f1144431878914b2296c25a88690d761a64300886b0b3e30bc089880301c203b441e897b12551bde43187891256064403983530f8620f44e08a6310cd029632b88650f0e216c430897f035e0adc654859f194605a439486cf0db21bdc659846308a60464089805f01d202940958144996712fc08c8c390a7b017c211c0a9015618f20b4c0e5022501ce4c383510d5e108c437816900e621a20b4c8630f12147429e818b12561a643f18621064e2e0c302882080e7261c1a886af0f122f8c177880300e6108c43781690fc6195c4328c21898e29b20b4c3510d5e05a43c48863030e02846598d2e884705a41948a7d1042062c6964073884601cc4374be386a20dd46818288884706e46104073930e0d44357832914fa20840d388630f121e1c42d88610306062c0bb8ce30512061c3e1886905de0284401826d0c420a3c0d481b704c60984039842302262f8c5c18c990a46219a697c2ed05ca038417881130f8534b6434835110c61e245328375030e0bbc05088030c4621b42c98b1310ca27ec32c886a9a5702ac29c4d2998fa11ca693ca2103c6349632785749a47065c16545e38ce6178c3464d21856e299a68fc3b708f1145e3a985169247077c0ed89229a3b082408a4d1b82e2042a68bc66d01da0edc68b4d19898a14da68bc2df0ca211da68ac6690b0607645a14d138972344633a868e9a1f1a3c34684111a1b12e45284d0b8a1a14144a24d0981c20ba2683c6470ab1341659c82ca93f717940dc89fa9a0705941734ce3830e05dc5668ce29a0333942ac4cff8bbe294267ec5a30372083a67dc5110cce184434f4ceb8b2e33aa67cc5db0ce61a3267bc6150c1e25125b3c2d316ce0b3267ac5c1122d33ce220859513a533c60e5807b04d633be13085d1049533b60ec857899d7184c31d4ce98b2a0edc1e94ce78b1619943088a6096e7162c5b94ce58c8e1a2a0fdc1fb05d9338e5328374994716ac1c58aad035e1194326845319453386220853899bf2d5c323857299bb008408c4cdb876e15e2668c67919a133660dc886a99af114423946a7845a08bc0ec81f9039a21b4353886a97af17645eb4cd5871e2272669c61116ae1a9433c8b9e99a319ec4a24ccf870e0f3a666c89d059d332e070847e999319342b94cc78cf61a7a5c5c44717152f060dc8bc0998b0edc2b94cc38732330636a872a997f11042d7863a997b17a431b4bbd8c92325206fc3531779036e06d800d01bd32ee14f8b9a99730a543134cb7921a29ca65ac5ab10bd287e5a88a1f05be0b6c367815b0dda03da659c29105261ab2658c64308a211542bb8caf8d9232b639683b8994f0a2c6534cab804a1192654c1c1059d329e0d18246994b19f44374ca39872156264fc1b9158a327a650c3b90e5e294264fc1b90ab924ce2ba857303c224cc1dc4c9d809e04625dfc64b0d4128261788acd05ca0b9c0fe8a088bc317845df4c9b88ae116448b4c9981d6039c49142c185820b0c3644c978a1614d264ac6670a161a7a5e1c66708e62f0c34f4c9388d22f3c1c2894499230a4c0ff4c8f8ab219342304c8d8bda1a32645c107131d3226223899c990f171c32949478c7a18dc223843f128d321619a83330da5320e45a83bf11cd24d61588934977f15145df487582ba14da162c2c510e90b1e1638b64990309f4139820e94630afc5184c7f857e03a46204c7d8c9a15da63dca510a8e24825eec735184e2f744a24c79898a28ca63bc4550586194a63ac2350b9931ce1ca81bb148903e607c811698e30cdc3504c6f866e0c2a636c6190d4131ae074811698d301641e84c678c1e1a82632c3bf08f9318e19882e698c3133c62fc5eb0d153176214842d0a69316e1bd837708c13016602839898b3287c3c14c57885210bc31a41ab8a8e06aa62acbc517f22512629c3511381314602a8118989f18342b941b3809e06ca53dc2db14f60b72626c04f0376085a625c6490cfe1a045ff873c989301ec01b4c47842e065c10a4c4583de0852621c07d0849310619a82dc987f038c0894c3d86a20b9261dc35105cd30e62f385d90aae1cf436a8c3788aa119261ac60b0ba930ce46a801b002200643c04c318a061a8a37dc8c10df530be34c85d70caa21ac6128b0515dd30b633089e898570ae4614c1b9059d309e19f833d0dc130962eb860110d6308e0dc8aee984319544354c1f913a29420d5c1ab0ab530760ad81129837195459b4c19834e083a5d5c63d1756111c370474f97fe1d3a60bc20f0042085260ac0590425304e5a882bf1081304625b8536981f152c2bb45098a1214da4a7c94f0d6e1aec47b494f929e2222606c429085e18ea605c409080e11a238bc0090e2d3026214842d0a71301e2078468980b013c01282169807235c35b8878980310fc261853497ff))) (q (q (ReplayFast.packedGroup 6 0x379626486909bc706dc0d48920955307145544bd983b22f626f0c135096522365a8888c97bb19a45ee4ddf80a6045a658c37b1961377602a8a8299430de46504beb86f62faa44cc0131131160621984370b0135ce2628ab6911b10b44464b6397ce2d8a5f4cbf917d12f765f38bdc969b315c5a64c93885235ca606cc5b19252fc62168bf0928f30344a34cb18c9a32c269acc091a6936be1bb8dae975b10b45d64cf7885e33da5c5c4291715342e2168d0a921719bc4854923807e248a693c66d1a4d326601e8c9895cb10b45724b9f885a2e7a650c42d194136561778d949b9b0bbc6e649fb8b2e27ea6a1c3771a8533c60078cf099f719ec67d4c9b86f6326a5f5c03d17d525de6d389769acb124c4ff4a8d8b6a3592014c2ef00510c961928a8c99d70a746754c918b6632425cbc2b915092d2e1618b96949f17ec5a5458f8b1e293a6cec5b91b3936462dc8d9097db19ec5f649f5808227d23d4c0930f512e1e4168b869707218c5c1479d80921e721e2c04907890f0e02483c2969707245a54dd591b200446ea4c4f88a6115436a8c4e9bb7068c1004c4f8e621cf41dc8c4e9bb3150c2c78bb09baf090c18b4595888216541e74dd591b2006c00c875c9ae718cc6b94d838bfa1a6244cc13b002e003420088991b060c5a664c595076e332423b4dd383f2372a6e8c38b08c9373e0fc89618b6e2582650c50b0a0e32826e6cdb9030e2b326e5c5b50b0537261988bb6937706bc4dd4dc794b61fea014c97303ea0aac6e38029044d0f0602483c09b8f025403889729b8b2b3408480a09b870d141724dc183ea0d5c1724dbf8a1633826dec4f70d3136ee1598061045d36e61ba82ab165d36de2ca8611141d36d608384869b67110c29c4db19a22343a6d7c387071e245a6d6c6710d3d36ae1ad86ac8467183411985cc9b0f0fe46c3402b805608926d4c5e9037e2dda6d3c045008e0ba26d2c1f506c20b926d1c227005208b26d0c2af00c2072c1174d9f98fa11da6cec069074a0f726cdc31f063620e26ccc1ad1241365e2f689f0821b03240864d95868a0b940fa8b2e9b27184464a4d9180d2363e0e7822e9b1b105c2274d8b8ce22d5a6c4c4c50a1619c434585350c5a32526c3c40109f5361619b8bb49b070a341234d81868a0dd26bfc5e516ed35f63348c270dc235ee28786a29af317945194b738cca2dca6bbc437086a1aaa6bac5430b1615d26b9cb8b0c621732086c16b021935c602881189adf14743574d6d89a62962365c87f0d96221a6b5c00d002e075205bc227016e08aa6b4c32b110d359e3388a8a9acb073c0e383810b05358e47e88bd149223925c0c7ef1701283e1db86670a1615cc323869e82c7058c50745858b6e0efc2c24d61851a0a440d24d5d886610d42434d5b818e12ca6a2c2b70595347668e82de9a7306e415e82ce9a2319cc2ef868c8be717cc0df8b39143130962f98329037e167c6824b2b88ca19342ac49bb8aae30e42298464814b0c9c49740739a2221bc612820513761f0c03980a510792c9625d85070a6d287e52886df0d4f19e4329407393761f0c69c81190096044c0708c2510b20c9c41082ad0a9e0bbc35386f700e6069c2dd822e80e7309442c8d3913761f0c08980e102320bbc37b886d0d4e217c688807310e225a41e48ce68def07e417446a790b2344469c8327104201cc438865d184a0bbc4dd87c30dee21a465a811900960ab43c3885b078e242435385b710da150c50f8611034e15d40ec822480e701cc4374a1f92d20b3c011865105760af452d8d429377309442c8d39064e20841568d1105ea287c6a2806f1ab6357435385b710da150c4dd46a7845a1a9c0fc8b2493770bd459582ad0c2215d40ec82251376072c4a88d5f81f60ba26aec86f10e201ce35b80729ab716242c6822d03f221b26a2c6f710d23444437885f0cae29244324a1f907a351415b8663184a216417a810f1a720c9c41082ad0dee21a4263895714b225fc1c58395034e06bc42f846300de192422a822503b2287a6aac4410a6931ee2a28c7a9a73344443786f710d234e46aa4d598c2215d26abc2f505660aac56680a105d703fc1754d5594d635164328d111a89354e07d89589aa3040c24684829657197c330865d10da219c43881f902062caa69fc6b70d5d344637b886919ff133419585e50d212cce2668b3299eb19c450946f78f0e216c43086f710de0cac6a681c119ea0b32260c4c11a2133d6195864b13b2227434684c109aa33fa651c5f3185f286442ec64b0d191bde2cf8d3f0dee1f0a3c4c327037e0b4a37bc8590d76309443187891aa206fc0d781c11042195c4328ca30dee0b3415b883d05de21741a6892a8def216432b8865185e1bdc4334ca390c61e1c42d8861096a13ac26d846308d22e0c22a8453072233d237bc8590d76195c43288630f0e216c43086990c0a17f45c18ca310be123c37b8a0b10e20ed41df8ce710d9354616786570c9e1944432855b1a9f118c6a3c5d71a8312d434c4c259a821f0c40181b90b4e1e1c42d8c2510d20b3c51e8c9d0c9e194415d82bd0ab6157452d8d46984b200c0dc85a710b20b4c195886f0d760c9c32b882110ca29b425a8c250d3135066a088029a9b0cac1694d4b8976141c29a4d458cae21ba5d2c1b91749350669f8869037235044378d451a73131c69c4d498706) (ReplayFast.packedGroup 6 0x91c4074abf876e11ca392c5eb0d210b8603d8152848f1c941238849056e198c2198437157e0b84189424790f6091c17081d716b1250e4a1880894eb121c462494386620c4a1d5c5eb09aa1a42170c2e107550fce1fe83fb07e62e0c21a843706961aca1d5c09d07f604f405f83f307fa2e041d58b83048e223c3cc8427086a10dc1958cf90982250c46c8b7510920adc1658de3108617ac5284943848e27c455b85e509a6250c46642e190f6060c170473b8bca2d1a170c2e10e4b0eac43146338cee129e18f8a12875729c412342e1848e16b43e683fb07fa0fcc1708a750e7620b40d38e3511b227c41958b810262389457788cc85c3091c3e683ab05c238d446c43ab8bda20b42f288cd07f60ff41f981a71c4a04c46a68b8085c3091c338869b0bda20b431988d107560b845ab43ab840a175c12385e5119a027c100867111a22d5c5e9815f0c22197417e83fb07fa0fcc5d984a7059a16fc19586890ad62e041c1813108d21c941d588c097670cc43e685ad0c9e0adc2ba884904f60bb4070811500a638624a1c6591181129e1e382470ce22d5c5e9815f0bca23342ed85eb059e0b340d481b70d12129c326865908c62302253c611048e19c432e85ad111e1e6421385730ca632842538c9b128518ce3e682470bca23342b685db0bd616b446c86710cba223c3cc843307fa10dc2c38bb303b216cc4588059042a0a8c14e862f0c661a8434f83d302be2b944fa473b848e1f342d68e3511b219c432e82fd02461e6421983fb07fa0fcc53a882d13e221ec1958b810262386c16a834516c626b430886150c1e1c94468801f00f62ecc71b864f059e1934327888f0f32109c0d481b90e762e7436a8e030dcd38de21984370b0e07642d68e37037223342d988b100b2158410a829904d538de2d682130ab6016446685b31161386e1f983fb07fa091c2d687cd1c6a23644f8832b170204c45198a75105a19743cc8427109224fc15b8e1b066226b4392801f1aba231407682df03b638dc31b863d0c1e1a742048c9b08e938de10581169c6b10d421b8b751092198c15b8e1b06621aca53ac247086a10dc0d8832913e223645ba8a751091382e21a843706620cdc70588d8993f07642c34247848e212446a865515d62332123c24710c6235415c865518522332123c2d510f623542d6888f0f32109c1fd809f013a0ff421a843705fa383c1a288d906260c4464f882d048e0a7c0d88017041e085c09e818b1192060c3e680531c6e38d4468861103c218dc2f78cd29c6f16b40d8829f041e09ec10b8053183a386264fc8d50b5a0bf44478799084e093432a8657119a23040dc8bd1193e29b41698c7307220b3c44e871314a212fc1974e35886610dc0d185869c6710d421b86b29c6319245e94e2f9bc62942716c547033907fe0d181fe9c37386c53388c49c57038423c4e29899a0cb455b4e2783620b4a712c1d103921c92711c1e304bd37ce0e58df29c430cac6b34e1f839600b41354e1d886610d4246847c9c3710cc21a8b3505b938663cc84271429385e13782129aef19746bb88d89c2b0fec1fe83f3063e2e0c43d82ef1b01384e1988a1c85870b0c07282de925b0afc4964c938c6e324c31a4e0f8696382e35b86b09b7319544664d618d6e35da6a4c1d91b8530d60c383491b7126de220863485c30cc44d642d9837223e212fc2e10c8a0b6205ece0b047e097c05e8683033e0d9c32d49a99022169c46f490f802a2cbc1a389ac8e7f2bac427442588a2243a15ac64f0c820b6a143cab10d4502f605e823f04be22545988e0b110e384413481a713110696364873f089102f60d28e0b047e097c1b3824d05fa221c444888306220c5c198816d13522014708826705320a1c15a80bd0b3e19744398879110e05040dc8bd1084a006c61a86370d42179c325867b05961b4438a832e884b13dc6a48424834b0054705823f04be0d9c1878aab04ce384413081a711f6206c2d38e0e833f382c11f825f06ce26dc5548d611c2626b40cf81a5034e16b470a834512fe0b3c428864f1389385670788829c2708fc4db819f1552097c6b080151c160d9c1878e130b5a06940d388830bca2bba709c015047e0c3c67ec657110d067e4db8aa904be358400a8e0b047e0d9c0ec819f04c20a641878cfd1105097e12f89ac955307cc5544d61802a08fc6b08e0b047e0d9c40b8261034e167c707cac51389358618788049353005455582af135126de4db89ac938b099c13085d7034e156a4dbc25f0cae26dc705823f06ce383c13081a7138a0d146b0897f10aa35fc4284e0f936e0054705823f04be0d9c32b830f138926de12f801515560abc1438e13136d35864bf8852938b2014442888713f6220a1b3c1c904d217ec707425f847e0054705807d00ee006c1a489c5062e05b44eb83671ac20a5412f85d49c2705b40504e118c0a17f400d4e0f8c06006a706c5e50abd2a0e02b8a82925b0cdc4964e0b826a26da4ddcca913760b3a704c2a3053a2e7a703c62d0a75381633d85070d3e18b429a4e0381c60312700c347062937fe228850b0cce11ca6fec28d04c137ee1988a949bf306f444e4df78b4a37d61c58b2a9be701ec1354df18d4609fc34f4245868e09141884def80b221126f6c23b04c137ae09a83128ba317441884de98a16325429b85390c1e12e45c54de78be2)) (q (ReplayFast.packedGroup 6 0x1ed46e68a229abb197448186551287137447e490f928623fa3f7cd5d121e23743f787f11666238c26e865511bd1fbe3e6865f11c2198c42585ad0c8237a446f81b90fde156c47185d70d6e1a646de898709c6187c37d4de98f9a197c47086631096198446d8de9147a22ca6f4ca23008e37360fe8912928723cc59987f8921f373432c890f0c7e37a43fa894311e137a62d68b330fde1fda487c6591b9a197c48788f90b4e1fba487cdcd0cb235742d687ef121e28f445b490f8f9a198c2d687ef10a20d4433088e909160efc645847d0a46191453882cf10d6270c4878af30ebe0e9e1d380109b9b196432b8dc589ba23ea6dcc019003600443b44d778c3e261a6aec65d11ca197432b89030b5a1fbc632c65911f91fbe32087ee874f13cc1d347cd900a1f345ac810f05f635744438c6510ee198c41f8645145a0b34070831f134e2162632c66110fe123c28f865f18ca22126aecd5d10fa198443f851f0cbe221435a86ab0c3e35dc6cac877174a2fda6bbc3bf091e282c5c884eb089615026aec66110fe147c32f8885091211f424083bf01c228b443b47cd91021f34321887d100a35746b0ca79110d357632a8d5789ba220a68dc65f193f137447c47cd900a195c3208659110e220c0dc85a70f9930d61d1846a97c7197c4424b5f8cc221fa5acc65d11112cd6022804909052cbe5f18986962b04bc2954acd8caa22ea53ac15b022d29960ec8a0986620b8a4ebc10d0625270e5658b050ffd267e68d847c933314ec2518518813b027461a40bd813a02f2487c09d121d25b604e896c932f02747084367813a0d9a0cfc09d033d058e04e816292f302746ab4977813a36524b8c09d1b8924ae04e8dcc9227027459748d9813a2822008c09d0021006604e80189153027445448d5813a2992187c09d061d006e04e801a91a3027456648cd813a25e2464c09d133d231604e8998916302744bb4737813a1cda447c09d125521ee04e899690c702744eb4349813a0d22050c09d0141212604e8912901f20ec19489028fdf06e43e6c5e50ab51e6626e88508b0327ac240453f910e0ca441143a98c060ea21d3c0d9074e11aa1d4c1d1075215aa28dcd690fc913763228c28886f146c219c4dd1bc110c6070899a8813168c2ad43fd8d821a62088c537081214e204ec09d022223546bb865d11b21adc43d409d813a21ea123c72f0771027608888d5013a358446c409f888e14ea04ec2470662203c219809f013a10dc34d83fd10c60da45da88d103f2161a1fec24707fa23141988345109210c44044435864e246a1fec24707fa10d4424834510c6062c5cb87ee886b091c1fe833103222d643e643fd848e0cc4219843711922edc4fe886311a20d144248c9f16850fee38c832e87e7038417142478a7e212412383fd10c60fcc46c843507f6203c6ae88c50f3216042db88b1032236fc464479991a2184444787990322060c46487ef13fa142c64a8b25067e0cf429c867917150fee1fd809d062603240c1813c886b0ff4431853f086a230649f8312886b14fc21a81130f9910d63e68849086610d40768a74884f1b5439843fd8a7e212408888d5086610d415f8e0b07fa1f3453382dd166a23121fec53f1092246c18e81830fdd091e29f884903b2091c4e18862848f14fc4b8831103061fbc0c888c90f26386c4668849056e0764219843516860b7c07082471c3a11fc4608493149222c2123c8c50222235421b84351c1e2364424833d067e091c4478799084e0ff43c98ca71c3609340c888cd030623242cf87ef0a162c9429c844717161c2c5e6497183b221243e689c310c625c446280ed150d25c64b883129387044446a82bf1c160b6a4b8c433086a24fc243453f8222235471988d9101e0bbc29f88d10c2225c40ec8d751b7125c6407882d85de0b9229fca5d101d0446538811111b20fcc43d443181c23572088c87b0d061a6c41686bd032220b434d86830d7a14fc58a880f022216e4219843107b20e0c6f488c1138610cc4078b15086204446ce87cd1bd21a6c341882d0d7a10d4247847f12e22c8607083c98096045a088c69b0d0620b435e88b10a7e37a4460869b0d0620b435e887b03161fbc2698b21162a203c2198435086e11fc0708b5f0c2219743e68de9118216ac34d8683105a1af443d818b0fde134c2348463022219341e485729bd3196458ac69b0d0620b435e887b119a17944f8832b03161fba4a1c32b142520b64a18de90cba21ec407882d0c9e0ae415b886310920d1417281d903f223442c98d58905b19c44a18b1d0fde37a432e887b101e0b34194882d055a0dd40c5833111921a8458a8b469bd319c443d880f111e1e6417a82ef0f9a212415b8b1d0fde31840c58113119203a45a38c89179e176c5ee4943918238642cf867110f6203c4a18849142617cc70a82ad1059250e2f28de9118a1974338887b0d1a0cac18f87ef10c6060c16a8433086a121c070893f128537a632e867110f6203c44787991c06234470d88cd14260ca4195882d0fde0ab40c18e150f9a21240768809067e0cf40c58de91191386e4078433086e2d72701ce03116218443388431086a325446484950a8212d434585e51c3319644664e038c22164c32e867110f6203c1db8cc90af22d5c07081d905ae0cc44248c9b85de0b8a5d9c4c515412d660768808901f) (ReplayFast.packedGroup 6 0x3852498c66312ea1e6425387c109ba200441687850b6a24c470e482d8cc620fc3ccca530b5225d4253863f157207e4416835105de0b8c4de8103156a1f643ea879914252ae652984dd12ea129c3de8103100a285e1a88a1694a713744ba8661094e1f4440982f303f230f45af45a98cc616a44ba84a70f821e1441f86b71a7638724e0ce250d5d16a64ba85a9122a20b62d48b5f02061bdc4164961837e20ca416c4dd100916a64ba84dd094e1ef441687c489bb25842d484dd0cc6129c0c887c092c316a44ba84a70cc213740c886b906a227043e844dd89ba198c5298ab9109e21545d88c2912c2212a614c63f16752ec62d486630656060c3f04ab9957225d42d4835114a613743308bb10206285a5d8c8ed0656060c3f94a53894e25d42d486630f8213743ec87990fa618fc50987d50cb22cec3e7479986a20c7c19583290f861eec61487be89bb25d42d4866309ba245432a8798922b0d4417889bd165d1376253865509ba1f52322c01100362ec22d4c4a714a62d7c2d484910f8916a65af8a5312ea198c25386450f8a20fc440848d10fa16a444384c5163a38d428087e510b2208c1ad89148b532d7c52984a70f8a124c43b848d10fa19542d48882922b245439b4a5392ea198c3308a531aae21fc41f851f15b1355e6ab8e371102190c32a8d609c6f196443e4a53894e1f124bac6610cba129c52987db0f7223bc081888905e238740fe89749c6b18fc18f8b3a9c670bcc0fc82e292f307e44bc4e258a52028270ec18d02f602822d4c1b90b51346e081899a98a7148c3554bb180321dd258fc1810141243e008801900361d7a37bc2f30ded19060328121119a00c411245a98c8216a23f7c1d9076a2c7a2d4c5a917611f36066876e894f129c487865f0cc61fbc35c87cd1b8e314c42949618c7e196450988508f9b1f34253890f0cc61fbc68d8ab90d72147c4b08785138234ec1a5883d10920c743f04e1586561f8257dc65711c92ad617781f914aa373c2da8a8d005202dc4b8496186a21aba35ac6b50d551e762c3879d0afd243e55c8be31c2a129c32e890f11122d7c70c835b122a146c28f86b30c462122487c4a70cba222435a8b5f0a3e27041ad8dab156a0d8442444a78f9a1fbc32f866312c2129c4298ab906a20bbc0f88afb165e23fc487831f12ee21b2597c6b7165d2bee009800b0ed1129e4b086630fde1f34253882d109d129e55c89610cc6129c3f787cd0c8620b44258afb14f2215257dc4a70cc61f343f78961105a212c3c286b71a762bec1a5883d063a244c3f04afb8d6e34ec331878515f6190c35785290142061c52d87e09c37238c18f886492c3258444049b78b5626da70ac663107d258632f888512c2385270cc887063e216270ac4a710fa190c6b04c9f8026002c00a876e92c3198c41f87cd16be129c0fc887d12c2327a6d5c859063a1f9264fc64310ee37445fb4b8981c22e22253c7cd0c7e327c6d5865f0cc6214c32c88f90cae23fc4878977094e21b24bbc2ef12ee011c6e14e03864e0b326e3c65f0cc223aa6d5cc9f0fde198c6d58dc7109d36ae3318c9f0fde1f3431f8dab1666371c3f0865910a2284c3b8c785063e0ca43b8883d103e0ab40e5807b04c208ec4894771863e0ca441e881f06962aa455987709b8f20b43e64dab8cc636ac6e2c65710a936ae3e687ef105a327a68dcafb105b07e41a8882c993f1fbc3e6865f0cc2198c67e888510fe20fc6e788770cb2220c44085a50cc620fc341863f0d86284c2f28441063e18d442c860b1b552d662d5859f116d250e0fa80a08fdf1f3432e864514a628e40fc8b5905de370c43887ef059a0c7c48147ef8cba1fbc4728a530f9a28e433088ef1b9e22f43218dd117e91fbe32e8a5316b21f3451c81f905de370c438863f0cae240c18f8659142623f23e6c65d0f9a1fbc40e86610cc6204c400835112862b7e35c89c0928719743f787cd102a250c59987dd15be204432c8817103a198c40083510c7e284c612831f0ffe200c614c1d7025e272448a818701412b7e3f7881515be250e3f7865d103a1f34331880106a21984409865f1032190c322881b0d6e35dc35785230eb2250c32b881108c60b3c4e186051a81250e3f7865510351fbe33187cd0fde30a468d89430f9a1fbc6148c9f0cc21ae44e0818b0fe5327e3228b1c98531fbc4a187cd0cba191458e818b0ff9250e3f787cd193e250c33186b91852270468dc35106a61e144474c298cc2191461488e892871f343f78c9f0cba250a64fcd1b193d357618e87fa9a371ae433186610caa215462988ec993f19744cbc65512051fbe32186450fde346c4cb8a79163a1fd24cbc65f1b8e327c6e38dc51b8e265c6ae4dc79b8e380a6e6c0190022006c00e4dc79a361fbc32186551b8d357668d87ef0cba190c47b8a5b0ff9346e68d8dcd1c29346e3f78d1b1aba2b7c51e88b49abb1f343f78d1b1aba198432f8dcd11e6239c2d98a771446188c02389129b9b1fbc56f8d1a9abb19743218a7911ed346e6e68d5d1a3538563228c2911e135766e68dc51b9a35744cbc7cd0d6e1fbc33186610c86191426e88e910a20d444c386af0c3e148c1678463138612d434c8605132e0064008875e9c07195447a4dcd9c06373432a8e11947a22ea705c1b11975380e32f8de98caa23fa6e6c6630cc21f3432a885511da)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1c54a86a10b862eb429d4427884e0eea521c67118c233da4ffc39115ee1046208855e93ab142c4ea49598716157c521855d082212dc32385450a8e0ad452886a104fa1bfc0f645c7872a15721c0c835071620a207ac0f5111108062ba864717a507ee4f489fe81eb22040fd82f301ea08043c68381110e171c39bcd670fc9171e442867103f603d439b8da6840307ec17980f50f1a08041c0c381158d08060fd80f5110a299443f85c70fca0bcc285820110ee2f1c43e895901c22c7e718847492b301bc179898b0242256406b876e8b8f0bcc285820110ee01bc2e380e1185a30a2100c599076e08022e3c2f30b8e262c0908ad981a61dba532c0f502061cdc3f28657090221f42818b948f331e64441499383f216d45468992870307e41798103149a2954719898b0c820e0239bc2f31bb6033439b49ff88f20edc45947998a8616342bb473785e6040c6ed8a4d1316034c1c045c781f6033409043598c960b2a100ce2b14c907ee4408201100a07ec1ac88590cae29c4443435986b2371a2c0ce21110d13760ad847486b3221407a8657110e19c41ac8737110e208c29f8d9686b30bf43c6878b10f20b54081848313fe1dc41da848110ee140c2d886a31be22a0c50a8155163d07ee402820110fa1e641ac887d10b228a44118be1057219f4442878b10e621e40fd887f0a1611442398c950a6e37c432983b50c16130c25b85c70b0e15f44a281d90b120a8c695821483f7216433e80f50206120428186a309ba0cc406980cd03f61dba26ec0f509ba040c42c867d0a6e1a8c25a833103f61dbc03d858102a51e6607a8799110e131429b85030a162b6443f4799900a1e645d887e48f331e3410088851aca21fc2858c2d01c206043cc4d65900a35946ca4201840222026edc103024202d44584dc78fca195c4438d678a36359a1acc8591b56249a100c805040221f41ac88590572195c70c82cb037234a632c888286b334a444383591ad2359a1acc8870ce215b407a87e506b2369e6c9887e86b3040c1ac4d29840230a268fc40f1a8530c6056853886b3120c0d1804906b12f8e32a89c2840308040708103187a21fa100cc3110b219f463182010fca36ac69b4201900a15b407a820117c621fa631c8871c3235ca5f1c59b17a6140c23f83b517c530c62b681a301ea0cc463187e5098e2f1c231887f0c9230c42404c638f1a0d661ac8357163d2f8e30885730af2191c0ec8b5706620bb207ac0f511112ae66d4883a93fb002c03289bd054e072c4d1c1f5044903d607a888093231b2437e81ea81eb2ae407a85030a1621fc08184930786121a07acab9110a03d4070810310fe264443e84971a3e21da4c8cc2d10fd03d655c888501ea0bcc4c887e5134621fc4fe887d092e21dc2cc83b714cb11cc324864d0d4629942bb49fd978e21fa4d1c48d134621f24c8c78d1572221407a82f313fa21f42468497132221fc43b88590b320edc5db833105c6076469449fd9572221407a82f3134621fc4fe833105c607d43c689bc934703d41798c631572124c1e180f50d462f8c33e88591346296c3f249a385e6369c4d18a3706b22c7a4c8c2f30302268c4c883590141264617981811322250a4dec175163d250e4de894305c52f8e3248c31090d2ee61748bb905cd283e18882e50adf0a2c6ed40f5957203d44448881110a221c5078d7310fa123424b887f0ade21da507c8870ce22214439887905aa0c7c507887f0a16287464a8df10a6e185c26484c509721cd443e871b092e0d046e38876941f040c246849310fa0f0c2628a690a6d186e1bc837b112e142c239456f8a162f8c55f40f595720b5408788790f1622244028881110a166c2b787e51c7221fc2858bc710fa125c43b83b7141e36cc23c84730c36192422c89af02b61b9437680f49c731f94440848d092621f443b8e2594922fda2b7cab91c4a21fc6148201910222242858805110a1144616897501c2296471c88230402216433e82b9192a15bc3294201900a02f432a820111060cc40dc89df059d38e644084b70986166c3c5887310f206c432a88830bc225a471aca51072a3332712c805091a124c70acd9510f9384e28684789b8f056c68f41a3834608026b0c03d008211e2684c35705c60a2c18841a385da068c188420185da0c441458200987b142c6164ac790fe142c0fc8c3d0c92342423a4ab99102222455c8ac710fe142c17981f905d20b9407083311ac2125c616887c958f0bcc5634d6190fe220424d8657143a221a6abc07310d530f60fc89af06620b92614c65710f92f8e32882cc93ab275433c89ae9763131c5368ba983722fda55cc88111122ae443e848d092e21fc6df887695732204444887310f215b416a810f15720f1c249887f0a1625d461683bb0e5a1cc44ea86ef0e4619e464a89af1be2171c0ad8341058e03d25afc4c514a52ae6402888110ee365455ac887098a295a529c655110d285e15e82cc93ab14dc08884b70e6925d62858cd6926310ac5d4482d807a010456187a28e6f0354416819f0e6e011400580470f6a1db470982ec905b03ec4e547998ee22754050477183fa0d5c17644dd820e160406544a789ba371c32f866310a6129c3eb81031472285c26e8be28c7f06bc36445a993161da226ec6630f3225d426e88011262214441685a910aa18fc2f2868d0ee2) (ReplayFast.packedGroup 6 0x18145c84ab181ea1f14440887908d22964012887f0226046429d8a570a6e03840ad844710ee140c34e8655139a24ec441888504f635d2360c87d1562220425a86c10d32175c5af8af8956329b443e49198e260cba353c1af1231020644080f510fa1f143c58873179e385426186a7059a246c3258ab116be2e7408981190102220a353c88110fa03d43e28d7d1c2a130c25a8bcf0d821a0c34c85d71c6220143538859176e2ed443f88851ba207640fc8b43107d1a9e1648881098e130c5e7887310f20bf45af8883037e167c1978b2b0e2a154c22f86a70da138c62eb849b0362220c30088229c2b2f3c3c5887308c6192435186a10a1e18543078df9971614ea6bec87d01ea1f146be88809ba31e2c439867d176a1a8455888850c16161408c805510ed371e1ca889c95631a8455886a29afb1e2c43982cf12fe192c32882bb057a277c4d784650a1e0464089802313f1337e44e845b0ca531f60258228983f2a8416684bd183d318e1668df905a531262fe824304c52f266538bc897df0e442344b5d898610fc29d4ab18a1e33da530cbcf122d287601081b900a601640d48be893971b2436d805e8103194415d82bd1ba211941ca86c90db61ba402f808117de34aa39bc1af17d51b2e33d85070d4516061bd837708ca224a208c40d0821126e2d38c22874706a45f540f581ea222212fc1a715b903d607a8880833f184466f4145838a07cc11440f581ea20fc0a2825f1396221c15b878d09361b2c0cf850b1c421f9450e853706620cdc25a84b910b211ac2c083a10746220c63189ad15660dfa2c0c887143a0cfc338850b1be232542368877078229845ae419f8d96126c44382b710fe2ac4198833710b2067c43b86591106318c39b806f0b02072c1d18c4898c7208c29f892e833f221c71087e50cb2220c2d285f3033e208a558c87f1562221a616c1bf1a891b2e24686ca96bb2214305878b10e60e0c5ae888313da29965c5853893db16944f64a618b320edc23c847305ae31f24e5c65702891b8e36a86e2828b051443e4581939602f43b74145828a03d441f88871592221c26286710fca318c5a385370a1621fc4e58a65073f1794441414590fa30b412f858106620cdc42c839f0a162f1c29b814516be371c411439f985a160419b8859067a0cc415b878b10e621e412f8205021e38544118145098e2e4c4bf8957179e118c01286490c9a195444181af0722155c6be86d512421b2416f873d0e0e1bf411a81ed05c3185c2e64145935a1e343f28ab30ede0e7c25a82e1030204bc0a2439f839601943f280d300f600dc51585370a0629841cf8b91026a138c2594a6194ae21da4e3c3271a6d25d62cf855c92b31634530458190e621e412f8205168638c42858975135e1a944e385810ae219e413e88770b12221429b85b5175e220c38189591c67065c0f64e3190122d0c3c5887310f2043c70a8e311c66131c5c9897f12ae00946be4e33856e1e2c43988790d0619544418ca91afa11545c98c3712fe0b342a986530cfa19e41978719175d38c615b8197059d38ae442898f10ed35f636a86cf0d921bb407b8089010221d46be8679175d388e217842d0d49271e2858b430d4a16042b889c68b03142c5a186a50b0215c44424e158caa371e44181bf12fd30b607a883e94a70a9c6f6425f84be220224dc0d50a36246a1d3c2871011097e61680f5100a20fc12f849b01aa195c1d3887f0a1614dc25a846b0706221c285853714a60e8444185a703722bc4344855e874f201441f888715620cc419b88590cb2220c578853f033f0c44189819f048604d41d34ab1856e2ac20cfc9cb033e1dba3f7c3110fde0c5a6d3c65510692ac616e8ab11529359e1d2856a840318441004ccb83a21dba2d0c5a107160f3a576ccf719a21a8256cc6a50d4619ec67b4ac788a2115407b47ef82da04f22c0cb4312ea1fbc35242b58262375c00c425f893603d443c88730f1620fc402887d15b2097c19b833f067a0ad428380a6828b0c4411d80a08257078c2cd8579126e0ed466540a7898e2ec423186f50da61154095853b014e051215acb9510f9097e43e814101ea20fc5ca85030a1621fc15a888504be2b1c2c042b583c6166c71182b51acd2b6607a8805107e2b645764ae383c62dc256cc49b0fca21f45af85370a06142c43f8ae30caa29964438671168e175c6b98c63029e14fc53280bd15b136561378273177f2efc16d4d6781c211fc6b2c3b50aed171e4b2803507bd06ee0dd85c69653305c02e425f877e1214070825f05ba07643258b2885c3034c17049cb819a272a24dc881093630b607a883f100a1f94710888717ef2bac5fb4bb194da2d3623184551bc52b1e43b887d1c4a1f924eac03d007e097a24dc8810936125c24680f5107e201443f89d514a7221c50e850b0ce214dc19f8df1056e12e426488770b621e2c4398a530d120b32529c4411699275632b849a876300bc1d8449b910220144ea80f5107e0cdc42c887d0936124c43f850b0a6e2bac26287cd94a6220a24dc87d093621dc5d288831c2a221c338814f1ae62d1c29f85d7017a299406987cc94cb02f43c689cb0ede074403d826904d6054c11d8162939703f44e549d581ea21e4439883f10fa2c0c53283c7092621fc4ba83bb13aa1cb2532cb4303be21f43c5887310ee38544438671098a)) (q (ReplayFast.packedGroup 6 0x13a42198889086e21fc4c48e990ad607443b782b50896310a4c4c9890a0637824c4ca9513d21e8419880e105ce20fa21bca7110b202f424789890ad610dc74c4989834e07444c4876f020e322c5dc4433817a1e344de851f08663a647368ccb0ad526f608784a710fe275c41f82b71d19269607a8e3711051f2619481b10f91247629889a10f891f262f68c2e81eb06e4443891d01ea1f142d38c25104602f40dc818510fa39f43c689a5096a05440a684f309c21f2418a8ce5119a276a4d2cc25104602f43c689a50ede04c465349a58b4e06e42f2855b0c8e1a2c0dc85a7003e061443e8d390f1621e443984110bca06ac2ad8b770abe1b246a18c7b07061bf402c8b9b097211ac109811704de22042448b6b03dd06161698a6d0d122bba07ac1b9110e129c48e8c2510461e340c289bd134a03d2274c14f09d221f2752c06f0b6e08aa751c4a50ca529862cf8a6d038206bc73783911726298272bc5e31cae2a6c5284a0b894e11f4505852301e9359e2dc8d669d43129c15c867d0ca538ce14e82a30dc903f607e84829abb0dd40c6834897e304d45f84b158d6e0d2c4b58deb162a1aba07bc2df05b6056c07b43d98a3e0c4472d86b28447088c1ec4a7d94fa357257ccaf910452c7e1048e328ccf199c58f4e9f8c2607842bc405780ae3a7615182149d370cdc1434c718cfa31c274cc6030bf62e4274bc1b1041d3a5602a81169d272d0c07483429d23175c6f94af98bfa2be248ec8591c322472747cd1f0ab93a36076845108ee1e8416f8a6703c6077c0af8ddf126135be54b887e976f16745db4cb985460a744a2432d8bda0cb4348433b8ce6177c34543078622396c356415986760c1c0ac86a28a7f14fc65c8d6e9d17094431d4e898bc61a442648a509c8b18347224e0d857206fc18d82ca9c03090c18782668d6b244c11d8e008a7f147435a451b8b3e38320eac33106b62c0c41f41d38062069c32c86570a36074c0ea8e8905a5146e32b88870cb2220c01881a70a7e1dbc068851b194717941ac453f910e069c0e288230a7e328a744c51b017a3862743c6030bf6006250dc62f14350d661ac868c9d0b0fdc20086069d0711d423980f31261230e14f88c29d0318442cb81e3126d39fe34f86a504e2334273ec0d901a21dba666c5a7037231cc6664e7b866a39e60ae88089cef063c70e80f4871301441c483d4887b10f42228aec994f39c443d4319994e0c62057c055015d39d607688ec93af0d6c4eb89a6995702dc655822694d329a4670459586f20ddc4458595114537f652886751a1d34be0e08d2e939706bc4e54cf199e239d4356419b8336065c2ad4cf180f637f46784e7580f633c414782609ce7012424387a49ce302cc0a9493992720282737c9bb16553396672855a9cdb2acc1ae88489cd7191c204406180c2072c01b4e699236213a525c833116a23c40df8a4a97df130c5f74e67856e0ae441e4e658146017a731c35b05c939862c985749cbf0bec1734e5d8c6e095c1074e5b8ba60a3c31348c38b4606d410748979186225a66bc42b19ae230a72cc66119ad252e258894a96eb2dd44f9894a912f225c3d189449caf133c72b4ca7955e1ab2224c5d3194d0f2e041827f0c7218dc1e584489caf17d43484725899e1c9254dc67515353956054811897cf2f9c33888d29ca731ec2ae4bf182a601dc43d441d8d421a8c13e8bf0805f10740174e51817a1da2727ca191c9b06f41694a19924222740d68a189c97004c00587749c930b6c16e81e903ce29ca060c0c10225391e49f84b29c8b15242b949258cd2249201dc04100760f4a721c0d101b20072143c67d050e277222bc4a308ae11ca61ac0d71869390601a837e9c7f06b448b4e3d89e6138415a4e3b808200fc2bb476b8e061daa711c1f905d9304e42d867d182525d61bb837d12ea227a1c9c39308d12efe30a81df177d055e0ac815713be0b72627c3910bce323a321c4510c8504ae336812a8467177411945918cda164253fc5b714fd190e3218c4e95db388c5764a1d807628721d3c4a7074d38e662d8bb08ba319c42e842018cca08020cfc665033d07ee33581fa98f70df463d464180161902664c66b199108ce33f823295c7002c4de45918b222b8a53fc49314fd24c602089309a370bc468d4809894e20225a1c4a716850ec620e83b083ff0a2c0ff4e318b5a1ef2717c6550fed38562d682149c0f0b0416e4cab854e02822e8c6790cf619242e8412d859a2a8432884cf025a32ac1694dd189d6181434c4c478c0a2eea622cc47188935f62a98466983f06640f64bd986ee0df42ac4bb780b20852096ccf9183d0416082812d01952d7e1bc837d0ae52a6e25e868e946b329c2008a34948f06d4523421180ba0842492c92d17b21a823a7c02508d100be01783ae8d830a3c49245d18e9e280a040c88110fa02043608b5f110e069c26286710f1621cc43c8b470bae176c2f585e51c0e220c7028469191217445288383004a2514551856b04e20e642c48a9a96bf221c2628e1495632f3c5c98e2e8d83220459f88868ba3143c68c43fd84f615d2040c8810d82020443e878b10e621e45e78ba907fa216433e83390676249c17f831b0caa220c0d781c10b3e30e45958bab0aa61c2c618869d19250ff61988881156212d426387e516be0ff444181bf06261744411813515f3) (ReplayFast.packedGroup 6 0x117425385310d36020406e8905119e228c3d887af126a098c49c823110da19f45ef8be1058e2e3c6494b3d894e19f45ef8be1058e279472a8baa92c72f3c52283911885037e06f87d7162a258c3fc4ad98396294a06fc90101ba241458a87f911f214c444289a511fe1adc06f869915b2175c40c82d915dd269626289a481bf240444286b70d32175c57781bf106e360c3028db90a46314c06f86ae962b037448288f919fe23fc5b588e1110a22e448086b7172e229443649e58da630bc4a248b9919e228c3d784c7094e118c3288a03172629b45308d2f179a183c69a86a0823b387408e897a81bb037432c88e08daf195c47040dd81ba20646f488cf11461ebc58340dd81ba1fe43d8888511721b5c436865511fe131450283290bae20dc15689d68daf1b5c6f448b9976637a2279c9e50293009416940dd898e29ac1958de8811313cc04480dd0b1222142d68905117220640e682ad0292036c2d4c06f05ea08ba0a4c0dd0112241427988e1110a1ec432a88ff0dae052443640dd8112037440c85a90ff22c5443682b914e22f9258ac7b1029222122d4c0dd103213cc47084c714da2bf459e40dd8b52240427988e101121ec406e87f901b6131c5e38463110a23ac32882ad05ea2a144368d1b1aba214c35b8ac911fd03762d4890109e6238429880dd11d6114453c88ff15b2258c3eb4ad991d61ec44428b150d6e21b449582b916f2214a06ec5a909e602243d88963110a052444282ad120221b415c8a71059e23fc0d386b70d32360c678860501ba36e42918d5a92c7060c44245a989e623842538bcf0112093429888cf11461ebc34d808112c62b6428588eb16ba2dbc606853b098e1fe46f488f918860b642d48853056e322c646c1830fad322e08c89bb0c7a18d40548cf68b5320642538bcf119e228c3d782ef12ee21b415c8bdf0b521f5c08c89bb175602a438545a98206033406985a89887233c45187af17a238d45224c0d89e6129c298869b01020224470896316de23fc5ae8ad90a1623ac5e788cf11461ebc223853319ee280c2348b9308c61a843288c0d10da2f7c5c586d319de30be6978bd0981b23fc12688e1119e228c3d782fd0caa23e41ca863f10a6346c60682cc8c7f25fc31f8c26981b238445187af01b629b40a08d2f12312dbe47084a70a621a6c04087b1098a2dbc4c68c8b191a21b25f2c2cf167b310c47f4ad989e623842538c0112c614c434d8081179e233c45187af0a6e14e426284c7088e23fc3fc8ad919ee1a7c33e867919a219544368a51067a23e44298ccd12ee20624b1c4f3094e14c434d808111c202243d88be10a1e21b45ca81490ff1022627988e1094e233c45187af106e30bc6538bcf167a21b44428ac111fe1adc4808cdf181a258c3eb8ccb0a1e300404487350cf22f92044c0890e5a1bf41dd8dff11d6346c429897f067e06c40d681ed1685332e3d788a3119e258c3eb8c0d094e2f3c6658d8f0a1623ac68d885312fe38040df81ad037a18545f44963894e2f3c4b18ccb1b1e380430a8cf717561b4c2618de118c5380631a86370a6629ac6f0c24f14d9363e6008d289997020c6654d2999ee39fc31b4963894e2f3c2878c1d16ba046461f86a313be19e416789631c7d337e2f48cee981b11045e788cf11461ebc31e863505360a84606850f19c130363078c0d098633da59ec4f311c22cf441b4ca7920a13cc4708ca7106d2b062628ac0985f20dc27988e1185e2414653cca70caa23fc2628aba994f0ca46f44c2f906e13cc4708885194e20640d882b511fe1a6432a85d7185d329e27988e1194e21b43d88cdf01b602741778853123625fc19481bf11fe33be32a88f899bf1ec417a809d138e1fe2665c2a11755329e27988e1167b0c6c6538b3d11fd329e32a831b057224bc47c4c8d81b605260a486b499170c7c194832b10da20dc3fc80cd01a63942279c4f310da0ae4166831f0ed131b640c8c438caa0b62279c4f3106e195c47f85ed0652217642e82cc985f2bbc47c4433868a10ca5dfc91b10a52ee61938e2689e713cc3fc8b6b96661da632b88fe89e703640688e5089c302f43d88e3d09e613843b48db900f6380249cc349136624e259cc2f51ab9270646489c095bf360443649db80ca363a4ebc9130d6a08ec0a5826686130ae418449bd894e337a4d2c5e51409262633a84b90d1506ce14f81b292930cf45df491d8cfa2522191c323191922961a583068137025404d8194909303a408947a186962b7a3a1c5e5165513a62f48b38879b131c33181190226255c5e78a030a6e13a41e680ab01d2008c20383990e4e1d0c04786c70a320cf463645c58a061e82274c4c70a7511d646a80a100ee33bc49a447391fe0cac442844b83161fe221bc6bb0d3110ce17781f0884f193c16643d988ea11cc073842683ab014c29d80ad042d03d644381d5110203d43c5887910e634a4583887c85f7171432942b5898a14020eac91d03aa28f443b41d5934a221c07a888314e2216427487c9104602f40ea8383073a0e944a9876f10fe229415a41d5923a269444380f5110629c442c87c910460f1c102810f05f610cc2d98885086e26f40ea83d8886f03d444185b3110a221c48e89a514e21e2c3c68879111219c45ab8bd302be212408c826d00a628744bf8a148867129c5388859017a0f1c102810f05f6))) (q (q (ReplayFast.packedGroup 6 0x15b43c944038ada189a101c56d04050f162c38080878715fc04043638b06020204bc57d010102462b68624809315b448240478ada0f12022c56d0b79010e2b685ba807315b41e140158ada16fa009c34b0d59002e27a80970cc60adc02285310122011c02187910f3600e400a800b00261e3402483630ec60cac193897f0f6a1d440d386bb0caa37443d6807f03822bac0d78a2b0efa100c3b582ad0452128472584df0b12175c32b87791bea2cac3cb83910aa616dc040853f0c861ee42f9846286c70d8c3c644bd897a2b5227ac097002a002c00989510f1a0d8c04c876286c7062c0224099856e2a12022c0150026002c04c8779003a1da402284f5178e2bf43d287b509261e5c52483628f5f078c73044ed898a13b23b4c00b002600543b4876e8f0b083c05482128ed7011c02189548ed3002c00980150ec6060c022462b836225fa04cc099193e011400a800b0026012419581830ec5012648d8096808b18ac00a8e4b09ea002c009801d00921de424f83c7012e04644bf8021022603943c88039008a140c68c8d2b0f6a19543d68aeb139501160228e728093002c0098015003a18ac3d284f509161e5c024804514d11b5e02c8b528d4f095c31e462b802a18aa34ac59f0c75196e5bb80250ab118ae3158e4a89eb005427a8e4b166a1e94315ca63012d13d600a8013001613d43bc801d0c560054009800b09ea1de400e84c70cb518ae024804514b22c2429b44f5812e0adc00a800b00260b3431584f50ec518ae00a800b002618aa32dc7630c57060c3b744f58656026632b87b4812f025c64f82b901321e14023804505d20bbc3be82cf03720d8e32a87ac8133025c53887b4812f1e1404c80970122011c00a800b008a004c1b182ed068a1dba26fc09100161aec6e8869904d613bc03f44738036092a04ec4b514b1020604088f3013a0644442444b8ed6187216cc4c119f2137a096c6ad0d5e04b45578310825b005c4a58312813b221422582d911c202044798473013a04b440c82ef177d0c8e33b832288971b5c16cc2d911fe2214040844b11e50b6632a82d909ea23e404088f30fae221435d809d094e233c45187af120a1a642eb8aef165606e40e081af037e0e442a98819106e0bbc6e888531b720adc48d84a10a7e24042f984e914062e4c5e6860f185e1736350827118e2173438382348be7117c32986790ba2245c0a18b4a89eb23e416c808111e6221435d89050d32175c2fe8aef037e20da274ca6d08d22b545c981c10d4d0b66442808111e613bc3fc8b9710da13ac26d8db9048a1a5c25a84f50c5629ac2ea8327048620da04ec5f311c2027440c869511f20b64274865b0d9b169c5368d4715dd1a562f988e1110a0204479865511fe112e57e844a8be7027440c812d8ed2020447988cf11461ebc341847319f2221409687f90982137e1d584de825b02040c588f2813b221404e808111e604b432b8472825b0b3415c886d056e214c04088f30f623704447409d810223cc4708885013a1aec35c88ff12022db422540df8652365a04ec8e101be37a444288cf11461ebc04e812c81bf037c274c8f9110a020447984a70d761ae447f8905120217940c28a330ce233d459582c90aa6117c32940df91f2221448280df055a20dc270c5e909c1037e3eb8885010223cc3d880df06ea0b3c44781a702320a44025822481bf0adc15c8adf10a502763d8832b063e1fe404e886c81bb040c4bd8e1c81130d4469f408181ba20640448081096a233c45187af01be23fc3488cf90d1e17ac33a84df96ce294206fc0df19dd107e4e48e1c81bf037440c85ad0112037c3eb87b103722bc420f82cb10a620dc15c886d1392387444240dd8112020425a80dd14d6238206ec0dd0ed1107e49781bf09d1037604084b501ba263443640dd8112020425a80dd157620da06ec8850112037c3eb80dd083e069c0e68ca311f1107e15687b10d9903760448081096a175c348408981be1f5c04488ff01ba2212044c0df0fae020425a84a7119e228c3d887af110a022427b84f10842107c3fc88e1064e0c7441b886d14da13d40d38901178e2f3c13588eb055a235468d881902aa214c4a480a68113221406f87d7010212d43d8808902820c9c18e883710da17cc6dc84df11c229b40d38c6d05ea0ab46ae86950d9b098c11d8e1c8be7020429886571b0d022644280df01121f5a27ac6b7114913860df8aee829b0d1418840df81be23fc36b814d010212d4535414d910a037c47f810f010212d4298814d0ff20c74436865511f2026c48285370a06195c4708d871172189c7078900829b037c47f808109ee138c6dc85c109ea238425a88cf11461ebc32a88f914da0b2453040df81021ec406f888506560c7c19487f910da20dc0a686b481bf22145d988e1010212d459987f9131a1a4443685d70bda138441b40dd865602260c187f8810303744828b150ff223e404085e5110a23e43d885f314e22bbc41b886d034e0b6440c89130d6a052c529408181021da4470408181ba241447c80810986313a040c0dd11f224144d280df12c606bc0e08bcf119e228c3d78081165630dc3664081962a1fe447f845d094e14c434d8081034e037447c81bf106e0b6440c82ad14be06bc0e089050112233c45187b10f5e155c2a989390bfa36e45f8886d167a323249ccb150ff2) (ReplayFast.packedGroup 6 0x16ee46a812f0d6915ee1df80fc89d3122c2c3408191ea195c040428385de0a0a20cc33d0c2a2a7c5a1409b925a27740f680e517f902064408081109e13a44bf40818136205446e808111ea16b4274841908e913a604d857b102911d66a08a6c8833175c61188f10c0217e42ff88331b9a28a45dc886911421fd20a2c3490625026e2dd808111ba23d420c884f09d2026c198835511920d4c1a5891b10d2028c48082b7094e1e9c44d88c706360c7432a88330fea23c42cf8e6f12fe32a41c581a71c9222d423a853f00da0512274c84f11ee39a43d3889b118e17144cf84630c9a280c5c9897f056e129c2cf81bf137606bc2748d2f0c1e17345e645c592fe0adc25387a71136231c25a86990caa23c42cf81bf195206bc73788330722154c2fe86050be612846e6409b8136239c2e286ae813725fc0d38205021e1ab435785290a4624043e986210136373432a8a5f12c223c23e9c2b70f4e226c463865511e226ec4bf8ca90232044c6fb81af01da039447386c912aa1b6c73244198b76043c20c4283868a0c440eb8d8102c70a0c0b145bb81021f4c2dd8815115a24ae0bd8900915b0bd40c187f5115a39a44b1886905720bd40c187f5115a0bd4482897b03ea046c5038224915b0c7449588688b7715ec3e989cf115a21a2040c0810b760ae4167857b8af623d22ddc8f50102220443485bb0fa615ec456c5ad12fe213c1788345083e20cc115863f83b20b922ddc8f5010216ec575899e8b7723d4434894f0102213c44083450b76076454082ec8b77044c2bd85ad094e083c167878504260a7432582bb057a013c4568c1d02ba1a8a2bdc1b9133d08ae14f8e9681032054040822b109e106644087d3022603844bd841910d22e5c47987f488330384177899a8457205404087d304560dc602581188457205404084a7056e0b5447a894f0456076416d892d066221a41b884df06210dc604087d3056e129c46e81d905be03b447380e501c20b6c47a8881129e1e9c44d88c706e210644e0857a883325fc0d382b70f4e226c46388b50b761954478859f195239bc0df863f070620cc05183dd1b1a113c20c8a3a8af723d46fb899e86e314fc2bd849f090508ae46e897f034e246c15b88151102253c3d3889b118e08ac11483710afa14fc47888b5137637da1b8c58911ba1f4c4bf891b056e1e9c44d88c70c220db41b889c19376267a1b8c6110b120adc25387a71136231c31b8635015a1954478854319522434724833f0e150db612b824f0c6d08ae0d38299055a0dc4419822b037e095c2c488f10c6e18442be408191ea220435b894f094e0204308836d109e31c443489cd139622044e0806b06920c440c189050fea08ec48d8327106527362538611109e31c443482b703b2137c57482da93970ab44198da9133d270644082f516d10f4619880e110110db644088f5129e1adc04082f511ba129c1e888e708a21eb445a806f13820db411685b911e2150c6d48ea11066107c434436d85ea0db41758900938323d40ec8b73133d1eb63088593076e33b444243d185ea346c4348bb50662290208fc4a718e10206440808103ee2412040c9c1094e1954478888105ea23743d6884f154e020445a838b139621a41e882ad044a046c08f43d191e220cc2f48a4a823f0e2c17a8225009601ac1e88349076a0c4c08f89eb08fe34b447349cb894e2f7c706891d13ba20cc73d82ad044a012c1e883d508e211144fa47ad85ea23743d3889b0b7a1eb4051806b05d2370c11280e1020621a40d388e717be2f444ff8ae513d127062cf899f8caa23c24c9c2f303f202024c7c23b0141261607689dc92f32b4c172497183ee02824b6c28502ca02e405047ef925605ec46a47a9802e08fc05e87ee81bb1ea4050400b8016037220fc00b083d0476005811c92c7002c59c4955801627024a0c00b13ad11d600584749273002c73b46b580161ad2497c00b1c8124ae0058d5c924b002c655491380162cba3d6c00b0f5924160058e1c9203002c4b641638016058a47fc00b12e123e6005892a91e7002c48945bd801616f23f4c00b0fd1235600588d486ff002c1bf43ff80160ffa475c00b13090c3e005830e87eb002c1fa48d180162342466c00b1199232600588c8918b002c462428980160a22058c00b016123860058a10911f002c447487b801621ea431c00b10c50d2600583488143002c05048d9898a1a42467c3b9181d22e601e89f8914b143c29b48a3891611f2442c3b70b32184466480e11412067a436c99f0905214e6a38468906f0c442b6c56d1cb50c1e2b6830681033a9404045958ada165240cc92501011fe671180808faf297404047b99ba602020a2c14501011ed62b68a0e8f63264c04041a38ada068a3b8c77101011eb64bc80808f4b2504040479d8ada28e23cdcd7701011e5e53f80808def1bdc04047938f3a02022b7c56d0add121624280808f23373c040478d939a02023becaa9010116162c280808ed7372c0404769951a0202313cd3b0101189668a80808c4729dc040461f992202022dfcbc3010116f646c80808b77320c04045b796b602022dacadb010116ce51180808b0f263c04041fd83fa02020fbc1f7010115ee2bd808083e707cc04043bf877e02022c1c623010115fe30f808083f307e4040457d8b6a020229fc5b7010113d62d9808089bf)) (q (ReplayFast.packedGroup 6 0x282336c0a30cd928460c988d0941309ac13180b302ce2822360c6c104cd283e0bf819301411d2626c86c70e91282614680a0940f147c35749ff80da08a24fcca171a5d27ae538886493d312c429649e5872e275e55187a088f317f46234051876e1104674847708f2014422c850d12421b4a042c0851bf909660428258939b021458343cd810a0f322f9c0850be5272e04289e49383021474449bb810a38ca4d5c0851cad267e0428bd69323021465c496b810a298248bc085122d25860428e528cdb021433645d1810a17424aac085156125260428a1c928b0214668493b810a31ea49cc0851429029e04280a68c8702143214933810a26ea385c0850e15248e0428db0923b021450f48f7810a36ba47ac085175d23c60428cd291cf021468748dd810a248a46bc085161d234e0428c989197021465b48c7810a24ca45fc085189522be0428c38914702145d5489b810a321244bc08514f521e60428be890c302146134843810a2512415c08517b520560428c5487e302141f846c7810a1b1a368c0850da11cd604287348e7b021439e46e7810a1b9a372c0850dc91b8604286e0811f021404747a1810a2942369c0850da51af60428b84838702140e145f9810a210a2d0c085162110de04289aa885f0214539442d810a24ea215c7b903f229541e0442983f21e921f6c5ab10150fae35d87a084a711043088cf304a618ea1f2c2b906360b321cfc39f110d0a6e309829b0c75023628c808b810a1d543a9872f0e6a0ee472240858bf2021421b88ae810b168421683ed010a023404583e507d610ac44b83bf085222fc2d088d3102a123c28f847c885710a421588be885b10b446b44298b42234c21784290cb2232c2f286bc885b234c216842f0ce21802406c3bf11451fb605d801c8f4313ac34c45a18b4221e2215c42d085639622d0c42d085e10a425387a10b42203444d8c030d76317426385ad0fda1a7c31d867d053e21840ca882a91371e8440685a1085e10a42d686350bae195434c88cb096a06e4536489598ae34a2336c66d1c910a1e33482868f5b19943d6488f8cde3a0a1e5c2710795056633e81588daf0d6c5ba459d8b3a1b5a440c669129121a601f899082af19a40ab46b585ea1ad2427c66b157d211e2cb8e9e80af16bc02b431986b60c6240cc1671a0515ee249857a8feb19a448e47a7812a24e2361c2fd14f914c624b8c34893f14c424f449d8a62127227dc53109f513e629884f88a8314c4361444f8a62113a296c5310a5914ae298852a8a5f14c429744fd8a6213f200ec5410039063e0c7801c8327064c00e417982f200720bec17d003905fe0bf801c89b7136c00e419183220072244c48900391246248801c891f123c00e449989320072226c44d00391486290801c8a3b147400e451f8a3e0072272c4e5003913ae275801c8313062400e44ef89de007235cc6b90039062e0c5801c8d771aec00e4495892a00723d0c7a1181200723d0c8790d761e8414188f910c22e5c3f647a1908e223c0c587ed12360c9c18e882b1366218235ec59f0c69168632b88be89cf0efc1b14437886e22fc43c85a1003a10b42538cd709ce234c5f38a7111ae1e8443044e7886e22fc214842b0b560f3c1c58655119510de21b85d70fe910de43c85ab0b42007462b87a70bca234c27384368b43168445f86bd0f4d1fd62d58c568d7b168445f842f0852169431a85e50fe9168621584290d7a16844654815898a31723fac65711a51cfe07684788bf31fd445f873f003a17e42a188cb0d7b317426286bc8feb17e42a187a78cb2232a39fc8790bf2150c465864f0caa234c0c58b1d0fd91af632a88d28c03129c34f45f9894e164c215842f0ae5110e6048d350992343221dc43b099214ea1a3c337103102be22180ae84b3285c2538113172e0b3408c82d31236192c15d802103a222e428589af1a5637c450a41d1983a35ea040c5e51cd61a2a00ec8810bf2020400e832b063e1fd44348195936623ca00ec881032a205404088c711361e9c12c886905b223c400e81d085b317940dc835883a30b643fa401d803a17e405e8e4311ce01ec0e886bc84b3020400e86771426180200ec8810102237442788f510d217e41a388f7069626b4559801d00f6096435e430f861e098235ec17711e623546f6425991ea21a41a388f70bf20d2c4d68ab3003a065440a81d111e2096412d88950e7d09662fc894104b20c3a1a3c88111ea21a42fc83470d7a1fd42dd8183032a20542d688f510d217e417c88a1068a2bcc4a08dcd0bae180c61188f08d7b02045b688dc868f020446e869b0d061af447a88690bf222041a3884f95fa1fd21a3c17711e623541a383748e730abc15380a08d6b24140fa873912f506560408b2311021ad4427834505de255468188c50329255644085f905de0ab41a283750fae2bcc35a809512aa23dc61d896b080603245ba495581021a0c596484f909e020435a8ac90fe91ad644088f510d217e405e88f30d6a04c40a58ad9003923d6538808091cf17e405e801d026238f4738887a916b28bc13248ad85ee08ba419c56d0d651f4e0c688c88c4328d40a645bd831a16f22fcc5f9109e02044198329118e226c3d385ed0f9220546318843168a1fd443489771101180632c88f08bf317e441945ff865230b22fcc0810b9b0adc2e2c3290599) (ReplayFast.packedGroup 6 0x208452c8345029a20c457f873309f61efc1fc8bc9022505ae0a78839096a28445f18a6c827f161c09f847c82cf165c58d415987062b7209fc1710a59047669c85a3023610242af81ab1a86193c654411b8bca16bc69c81ab19c62f444c488f6820b078c51140fd876e115c23b884f0e6a03ac28b40fb88a2142c2df40d7818603b422d40d398621c2a067c3751682283a01ac16b096500ae01a802a819b0bbc1a788d112022a9205cc1590da500ce0c780a08063047408186f70016047408282f30206262c066876f01a61f9406b887d00661244263803110ee00e424385031aa900ce005811d05e6040c4c580cd0ede00c451b864103f200e45264031820a00cc01880650206002c1798493019e220c6c885b91ace233405c83e31286105c227817c819f0bcc08280330f2e124c01884a70206150c520806505e61904466816703b207d411780a10b1202ec6b283da819b047400584a702060bcc52a8b2703b207e4066806f092622c446680fd01760ed43cc85b9045e15a41f140cd8016047408280cf10fa03343f282f314aa07e407d8877007229342488bb31c4a221a082c2f30206262c005811b0ede29545938ddb03ea07e424980390209046e08182f302360254458411b80162b8c3f2800b02060bcc0328121091a21f42498491094e03ec5128a41116223343d380b3134e046c0e78a3f006d046e42c82b911060b440d381bf006e208c08d83ac820b0bcc6ed8491020604140658db502da12c44f489a7027d03ee081800b05e603ec42c8a37134e0ba4198888903b2086c0fc40fb85e6040c4c5800b05fa0c6c6d5882301f627f43b7411d801621fa08dc3f9083601e445a40ff86b60c44189894b106503ee1798a2503ea0412048c2bb09e61b12035c2a71345002e005811b00d5002e1798abb144a06840058191043203ec35a81830122073c3b68bc70ec5024608e818d05e6060c48286b5043203ec0d0892f001606442de8047157603fc480822d00860f6c21c844f07ee0fe41fa813d0396024456d86b70a76131c26287fa81230d340488297028a09220d0c191023a16f40238abb05e603fc480800b08ba1ad400781a1038e087c482818d069a369414b809107f20ecc22783da843f1ad40e38abb05e603fc4808abf0459086e32f85748017002c4b9890481ff0d3c175400b8b7a1ad4179821b01fe002c2dc80470646105424b8d53043e0f6c226818d11a2113c0f883f4889b16f40058047092e0f6c179844d11a20b9210fc2f31aa616e435a821b043e0e0c49781a1032222141a881f0910b002c2de86b5034e063448288d1052e182c188896911fa23a443585318cfa325220ac5bd0d6a03fc00585b90646086c46d88df03221ad40d385bd05e62ddc6bf85e911c620bc20f81c510ca1de448a80fb11ca37241714323808e00d40e58323092e14c40c8818d07b61054227432391be36a441740ff8d6a086c2de80ff06462b7c35a85bd160e1de2191c5bd05e603ec1718c3b06620d144728bb510c903fe2de80390d6a086c1798d5115a62b944428ad907fe1d741a8804305c6370c0e680ff12a21d4456d86b706461e0256dc3510d5e14ac0c8488595ca2b4c2de80391aa22b6c35a8885160e1db2442c5bd0d6a086c1798884960f071c0214ae58b7a1ad456fc1cf00852b6e35a8ad315b21d2c0e78abe95b31ad40e38abe95a703ec10c4abf808616f210cc97b120901ae35a82f3043201ac46882e28aeb164c3088b570c8e15d235ac92b0d692aee0fa8904947f131c51f4ab1956223ba55ccaaf15632dcc4744aaf8a160802554c4ad0a552a7e55c88fc810b1a3c2d284c90d1a177c04289f911cd2a36207840b079d26ae0c7817d01410f7e1ef89aa950f07cc273448589ce12140ec8a7f81c2288a53ec31f0fb129ce5398a630f7529ee1fd873c94ef06443f24a738fca04440c84a659bc61b4a485c88711c62f1c0c187fa81eb03d43f246678e5e1e82088c6630cce242c19e833f0a1604444efc4470a7126be32980f1127524c632a87d48223142c6b0846d0c3636fc498888f15322ef40888cf68ccf242c28586670b260b5c100490b8a16198c4d7867b13aa11b430d86a50cf2242c07989df05b609f45324a698cfa19744d787f30d46141c350860b17c21ddc3f38b5703f22f7c3078aed13ea2e2c2c28ccf0fd518fe31f8b7294c30bbc3eb4a1185de1aec508817f12020dd252fc671152a1a8416e860f02ba0d663688b7a810b0d642ef82cb1a6233540424a5d8d8e1b62528c2ef03f2370a407c683063e0cac4078871032a1ff2525c1b712fd233e32c88e4858303b407486d3085e1cbc46741db8582381c16d80e503b61b2251dc145026e028251cc391122d005e1a28af3002e003451c89030caa075c4e487e9026e03240508dd511aa0b9c03c860505de35ac1354a39832a1ff41a2832b15e6005c0068a3905ce0bbc40e82d3034e06e447e83130fd204dc6ea8e8711aa098c135823b00f2028251cc34501920c4a51ac2070c79288e2538a86943f014c74e49e18cae240a42ec5e5065621723a1c59f0e85104e08187a7116104160668181020a02821efca171c9d085e1f0841307bd0136151804d042d08de19b867d057e08dc4908c6f13c21bd4254831d024d1ec637b80fb0f6116662cc8cc4803b140c21c801c943b17b431b4a158312))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b43088640827f04fc410847f027e208433e879901020d1c40f413f8f321a6c1f184ff0ea20efc44c813e8ea30f8c3a883bf010221b23a8ca87077e208c3cb857b00de0bd43a8892f042e0f846dd844e89ff020440f84ff090b164c24244ff8d360f8c5a0820508da0f1c040881f104a1dfc19f833d1b4e164c30884ff19cd1e661f1846d078e020440f88250efe16240b382050b7214fc41a86110a8624342428ce7067e13fe1dc82eb0e5e17642f3899f194219ec5e944858c22198c5ab864b033e0b745c486a488ff02046c2881e82cf020440f87ff02ce2c0c040881f077e2d3c40441678ffe1a6c1f18081103e0cc419b8821090a0c4c31f84ff08fe0ed40b344ff8102207c0708e80890b0f8c1df83130c7e11f21f1c46d1046020440f86630efe1aec35c8839107619c424285890f320efc29f84f50ffe20d42f28a3307c6182c27f87f5152a208419883c5010207fc18844ff877e13fa1f1c69f0d4218dc0af84a313761d5c1f147998b12020440f86110f3219060f186408f3318442c48081103e1dfc3ff85b9106a17946c5833f067a0baa242c48510461aec41c86b910761e641da8ce7106a19640e1882e82cf198c0b34799890a11f441186b910761aec41c867117a9121641186bb0d7220ec41c86710102207c3318623127a12123b6ca07032623223a7ccf7112a14cc31a4675867e19d2295c54f0702255a0bfc17f05120dd20b7c16f0a55115e36484568aa319c44f885df0be20b2c55b89f90aa23a8c3d047338bca167c683868c8e43164c4a345c98b92321a37bcb930d921d3c4bf46b59652385233ac0e902ae143c0b04397872e008c08c411b840a046c0c546418402140c09545f9840a17e231fc16f13d117e6040881f0ffe2bac6d345af9276247208dc83510721dfc3ff89c30235168e02a842e8aeb2c7c37f86d28ae309f42d289ed175a0f541e780550ae227d211bc92d04fa277407282bf1952198c63f8aeb12fe065c11b8617013515a615b8652811f110431a827307a6108c106805b0db2023c0798e128a9b19cc173c6750f41070e0e182e68a2f1054411832b03161f7a279c42302310bae31b82eb0c6911de15b86631a42297a20ac0811236207a1f8c0ed1445081e37482a3040e1b8407b80f305bd070e040881f104a1dfc2ed85eb03861ffc25e87a1123625fc3448b4c838717ac2ed85e507e2020440f8663104a1dfc1028415097a1e8437582b712fe246c3448a5908d22e4c01280f703ce070a226c6630f5d0fc62ed84bd089a1ffc040881f07e219c441285eb0da21d5c39a877f0bca10546c58bd3067e21845318c890a29115e430889687e30fc4226c8250bd61e843bf816287e3020440f87ff0bca10542c988250bd60fc4390877f056e0b344bf8a710d122e4c23184690c9a009448681c303ce3a4c51144158102207c41a85d70afa0adc166897f0d12069c57343e38d3e1a8419f851486e7133c603416396ce1a245d840819046058c1b9808087670aec164889d03de2e620b5c4a7059e06a46f1854d16c902060408163104611740b582ef0ffe0ecc41a8b050b4e2bbc53682d30bae1a2434c88388767208c0b180810caa20e425e82ef0ffe20943bf83b307c629b45c984691bc6103c206c5db0f410f8e1d98081097a20943bf84cf0d120b3450b84f30576176c48b43b381020b9e4118afd0fbe2814262818a85c7175c23a42858b62305204ac82b0dc100ce04a803282c7058c411835110760d1441088d1032606343df81870fbe20943bf831d04b1058e0b18081050a1f7c57e88391046244c41d8081164e0b94173883101c20b8c61e86ba85c725b41ba416390460a143ef82e306ea058c5cb882082c7075c0b1814c85c702043ef882315fa20e435d8bc7098e20c4535831d1042370c0848620850b208c1428821029a23cc1458dc2850b29c441c834f0f7e0a1454082e2850b208c1d98375050a23ca1d9c0810572208c25387bf059e244c41d86bb17c22f7c1d687ff03ea23ca1d6c94902310d3e0c18822819b07e429f80cc8633103c20583d48103020441d8823094e0b6441c896f106a167c2f28b4510420c6452887ff13860c8e5628408863319c416a877f1b1618445e9815f16c618dc31a827105d702b438542e98ce2129c5a28b6285b3195c41742498c7e1f5a040c82f0102208c177824910420bac48988388493208c1a882ef03e2002c4bb89a70cae1f7c41c8b330d72281c086831881030924411882f104a1dfc3ff82d91042195c41c8081170e22843ef811d86560eac1744081905e208c32c89c3106a1ffc2d689fb0bca338c040879b081a047435c42d985b21ffa175c63305d50b6632b88391b360b641754249905e208c12483231042195c41c834f12ee2ccc3ef434f905e195c41c8249080a196408ec7ff0efe20d44e185e502390c8e41786571072366c33b8a1305d5092612482eb8cb220d2174c32b09820b465b38cf90f41092641188250efe195c41c85e503161f7c1958d4d13f217e2117c1d916e207e210fc5730aee09f40f5421b942e21a415d8d2282930b2c6988d0505760af40a48d1e84330d6c0d141a18a7e2a1a0b5c82f029e20e425a816b0fbe138c27b84ef03422e1a0e3c32f059506865c985c1104a1dfc5368bcf0caa20d45f7818f9a5e1e820b5c82f096a05040b58a6b063a) (ReplayFast.packedGroup 6 0x1fcc6da81c50ec50ace32a85891422091c3328be10cfa0bbc15987ab0fee18445da8bdf192a0cc447481f1164e1d7c1f28433840a003417582ad1d210ace02183c70b120ae450882470cca19f45a882051c1a19942a18e3b17c219f43088bdf19ce17cc64a82eb07721cbc4cf4283972e355a123c28308da0bbc48984a701ba21c415c88ab0f6e284416a82050b26195447e854319520b3c0d7865711ca2f3c09f8bef0c86194c45f867f0e061e84123821e85071954177891300161f6c47780dd10e20ae416682cf094e22ac3db88fd0a8632a40d7865711ca114432988bf06061b5407380c482132e5c43840dd8caa0bbc1a282e503b2244c5288a110092042455880dd155e2a7a06ec2ef068a075c17281d9122629440248a11021207d44bb843301ba206455c86a682130bbc1a281d705ca07d41418977086623fc08482b3164e04f431080b30fd2072c349826a8d4f081405182ef0016370c0ec8a510f3a1f6c45587fd11fa005c3ae813d003e368425080431aea046448483c70c1a297402f439b86ee275c1cd46a3891211f22fcc5c90e6912de25b853a8be7141c66344b7894614e2230c4b708c10ff613f83fc8b5f122474d4159898a2cfc0d38a0502b226e22aac9c10d1a286432581bd059514c60bc8a1480b7108c02d44458cae1112295c27d085d145e15089f689ff04443e844e18c2214c2222c00d0caa237c20ac59f09c10e0630883b90e621cbc1c089d30c6e02b421f86e7067e23c21c0c5dd0bde328466387a086df17bc31a434f91b604444254347853e260a0e1c2b7059a070c35342d98b56138211bc1f70449070e4bf824f1235046e33e83468103111431e400d82360b64040881f056e0034414811b104a1dfc6d3813f926637da096cbcf122d046e41c81c3105e19640068829046e11042d588390102207c096882303061efc3bf88350236179455e863504e6212408c80550e1504b609f882f0fbe003441481c31072208c32a88350702169429584650d761934429855880db1d5415b86631212295c67084bb0b5e1462006c081103e01b441c800d10621054411832b0fbe060c09642378a2e20e2036c081103e0034418806d0222208c0c8812d94c61efa036c06d104620ec35b8657105e020440f82b7001a20c45bc81910f7d01b6411883b0d6e195c417800d1062020440f82b7178e1f7c5bc834f0f7d0036006848b105e070c41c84930f7e123c23684151046020440f88250efe01b43ef831d1042059c41d86b7069604b20b3c4c7056e0f345368675195206bc4ab8bcf172614ec45789210aaa111c20c86d280db0034245882f038620e424987bf091e208c03686b71076070c41c877f104a020440f84150282369c5e78675056e2bac11b85f30b3e24cc5f7833d065e0bac38a860f0da101b60a0800d091620bc0e1883909261efc2478655106a01b42cf8081103e0adc0e184151046198c412877f059e07040d78bef179e059c5c98a031a5e1c4c1978c7f06de17cc27f883a8be70cdc11b44ff856e1abc19888c916860b7418580a304ea10ba0b3c081103e198c15b82cf035e07040e18839104620943bf84b50d32175c595855308be194c06086790cfe20ec4b388208183245c0608b4a80db020440f81c31072195441a8aeb02820adc20a8663104a1dfc281806d080a36f42eb859f10920b3c0e081af179e2cac2a9853708be194c0b389170e7a2d2c37c83030251059e4118081103e198c3bf85c905d609b4479406d838620e432a88350282020440f82b7104a1dfc03684b509c62e1c2e0896a81a72fbc48b406d838620e420a8081103e20943bf869900da148c258883b046e0cc419b8313104101b62eb8081103e0adc0e184150cc620943bf8b870b82167c4b582cf098612dc47a81c1035e1c645958917065e154c5a5830318ed00360b3882f001a070c41c400d82ce20bc0698da700da1a6425a8469001a155c23a406d8bae00360b3882f01a613fc3ef86a30f7e369c00685430b1a020440f86630ab615641ca8391082a208c412877f056e06bc0368a5b08c61db425f85f3107501b61e388250efe190a006c5f90ffe059c27f87df0d46369c2a78415104602041df853f063a20842c3886d127e00340a2806d12c91a8e27f87df01a610544118081103e195418e882112fe270c320c92b12c513fe1a787bf09fe208c0c58167105e020440f82b70caa20d40a08683082a20943bf864110760cdc19f832f0e261c4437882cf179e04a45a58d2e8c830cc4040881f01a6208c32a88350cc6167c356860b11e6044c31382d716e113fe0b3882f069e1efc0698081103e0adc4118655106a05043418415104a1dfc0c588f3101208dc136883b06a60b3c35781c1035e140c21783e39a56046211bc2b70cc60b7465482cf17de2f3c07281af1a5e245c3898679065e1a8c11b86a082cf195c20a813f0102208c0c18d9b1042034c0b38deb06220c4c097893f0902062c479852d051e004a0b3c4151046366c410883906620d2c41d867101020e9c40f413f8fbe105432b832b1071034e20a8823027e20ec35b883901a60cac3ef40d387c6208c09f883b0d6e20e40e1882f082a020440f88250efe060c3df831f10420d2c559831310da196449f83b5077e20d424085930a862e9c2f28503121a262442480d30e4104fe09f816688ff)) (q (ReplayFast.packedGroup 6 0x8c0f8c9531c6d05be2cd8d26828f19644714125933214e2091c59b03c6246c091829f1cb9048e553800d123602f4226854b0b36349c0f1893702b600f4331857916be0254087812501e2051c091820e828f09c415186d314962482092c59b040a049414c827105461b9c39883b9078e110400a86350bae09ac659856a824711342a486470b36349c0f1893702b600f433185790b222d7c04a810f024603c409282710546083437381470e621d941dc84410c6a0c642fb4147863e16bc2d085f31321049665f863b0772111c39886dd0d69048e0db844d0a92152c32686470c9e166c69381e3126e056c01e86630af216445af8095021e378c36486f50dd2048c07b831f0b5e0cac2388437024a12e425541238cc6051c1388206817b246c2c88883024623ec2cd8d270662078c04a820503e205bc0518785034e0c7c19589c310d61fdc05e8ab30ebe01ec0ba898f061d07c6441826d120905be2c8812311f611342a4859b1a4e078c49b815b007a198c2bc8b5f0dce1b94398871f063e0d0c08885f3077210ec42141238b22220c091869b0b221a0c2cd8d270cc6078c2268549126e056c01e8b5f012a043c115814704e2168415186d303061fdc18e8b66828f32fc10a86370c7602ac20586b50bee1d1c36d41238b22166c22685490c8e078c49b803d0cc62d7c04a88fd02221a7c47485030256123424988df116e32fc5ae8e08812b02540a381e30b36198c49b8b5f007a048a0a3c1e30b3603b449b41238b3602540f18a1f0cc6048c1618937176e1674074829d14c9048e2cd81e3143e198c1618b5f089a15e449b854b0082048c1dc80e9053a14f2091cbb7182e32ba04ac095028e048c48d87d90f8a0cac2cb414782460adc2268647028e19643e741478fb22c7426282b50f7626343e2800d02c21f0a091c591126102562c887d4811327cc0b786b280bb150c308866919ce24342f983b907021cc4397870f133e18d431b84470549009e05287730f8e129c3e286570f9e017417780dd0f86009c0a3812301121f6c33e8bdf17c21be43ea8a610662234436580a3012902263e2805d004e03743e186b711f202220a3c7c500ba091c0528593004e1f1402e80dd0f860bbc25387730f8e19f45ef8be10c2213845da8bd30be61f441988b2703e21dd40a3823317161d4431d85ef05422e7a0a3c0dd0f861dcc2198089936a1eea013c7c500ba03743e182ef040a029432b87cf094e1dcc3e381a70112164c1088bdf17c218442708bb50be61f441988b2703e21dd41a3800d05d60ab42eb84331c3e09ac3dd8027098e0c740a343478b2608cc5c58e8b0ea108463e78247011303743e182ef014a022448987da8113048c33e808882470bbc2d585730f9502260fc81a705de129c37c87d5037e00341568227044a14fc02587cb071629ba02ecc1b0caa1f1432b8e310f9e1ef43ea89d1068a075c02e87db0d6e261c044860b0efe12c43228123001a181423a4123853e32f202ec7c5014a195c71889d103ae048c3ea87cf0f7a0b543e38bed10561b6c37e805d001a291c1a3829f171a17a422386370abe06ac30a839503de084202ec9d10faa195c71887cf0f7a31cc0528e310f7a1f1c3b98ba5049a1f140eb812317da20ac17e8bd10d0613ac02e80830146029c43187ba80bb1b6c02e86e11c2e2a22275c50f18022e543d086d1113a1c540e340a589d602923ccc8d106e916ee15f865289d71aec3e240a589d61f043e280a50b2f062c3dd40a58caa1f543e282b7014a246c006831d0f8626cc50744eb8f8a19543ea859f14222cdc0c587bb136a1e2416787c3001a193c1a28af30ab613ac5d04573819a1f5a275c4db09d61912139c63d04e618d226ec65f12b107362dc81cd0b5108062cb86110882111c21f85f30b760804352869f03c2191c3248679128a15cc39a84dd195916ee2cb86110882111c21f850b0a1e231c2a48b9f1942211a0b0cb470b76175c4a041578a1e0cfc43a815702c11dfe2e9831083930724006476d839a00323b1cdef100113e61fa83ff09f11d465c586348467152411946f9885207e44bc44dd8a1a1372209c10305e230ec20946a78e7a1c8c1a0468b897238144c445af8992317a1cdc4410e6a210c39683bd13ce0f4c05480230b5e26741cd46218c222c642b941e9918213a20eec54b03ba3562028c3b71bba19ac68b80ed03ce07a402845af8bca2af200ec6710d1618d434f84b5003914f639786d285570bd4482835305560dd2185c61105d50ace2a1838b0722190a0ccc7f703321fec2f286770d861a320ccc7f7040a0acc3f081990ffa0c2c3dd82bf0cae14f43f845718a7e27fa29ec59f059e06bc3bb87e7126632a42b881190226039436486db0a7915c63f38777027e0e3e32b87f086171adc17a8e0d001a1f4c547419983320acc3f08a730fe60cdc15f86630fce1ddc5da811f0c160b6c0ec85850fd616bc09f87f083330acc3f0833714e619f415f8663040a0e3c6c289dd16861fd45f08bdf023e3834283860f12be0c2c0cc895d183d0e3e53987f3066e19f415f86630fce1ddc5ab867513ba0b6c3fa811f01ca0764305860f0b0a1fac2b8838b071e0e1c44642b385de383400682ad122628443fe867d0d4e298415986208d4f167c19888d1014629a2310cb730c22339c5e981d9192a0ed428182271b46) (ReplayFast.packedGroup 6 0x3042009c0130ff61f9c3bb82ab00261fec32f80ab0ce2010c50784c50a6e295c5a3859316ba18842ed8ca0808702ac021820b0f76044c07082ad040a08043f1877704da08ec4bd87e112fe03a40d382630bae164c18540ab80261fec10587bb022608043f187e70ffa0d2c10c86b9141e281c2ce80ab0fc1086625e865f098a2a5c29b8a570b262d7404585e28417010c15682010fc6004c0c8890512c608ec0ee8b310ff9077634d8b408087077416a80130ff6010c33887dd0b361f9c3bb84bd0c220ba42ed8c6102c61e820eec04303ba1f72021c2010fc61f74021859b00261fec3bb87fd0ade082c3f0802303c60414581827d02b6235c1a1871d15461bac10c810f158e16844fd8057042a305c21186890bd60e642334219973a1eea105c14d03ae082c0d18219020e15b436b456f84021f8c3fe87dd0086004c3fd856f021e246c5d987e10d72281c10c456f8ffa1f8c3dd820b12361f82105c14d05e215bc731420180261b0c49341dd84661f8205ec64d07f9004e32a801280870cc41a28b030fc1004e3fb85430b1a197c3f3877700261adc35d87fd0c2217cc02187e3033219f43ee82c7040207740dd8921133e274a021c7f700261aec35b87fd0c221f9c3bb8043148e02f40f087e1083e1eea021c7f700261adc3fe858d0d762dcc0ec87e70eee1f7406e87e1022201741e3838b1bb2163c2208043034e17a41ea82ad18f9004e3fb865f04161f740cc87e301ba1f840098d7503ce16fc0df87168b7f150c2c687e70eee15745bb85bf0566353a38bc7dd0fc603743f0865f002635d40f387e301ba1f8432087bb0d061f9c3bb891b0382044c19780e50e2d004e305861100261ff234ac02314362dda1a6c2f1120a0d341548374841708143fb882705c62f020f0c58d0cbe18445b982010be6078434a89d30546082c2ec85e711e229d442147bf852a26aa3daca1f085d1ebe36585071be224e22f1c15d0a3115560738112887715542f18a190876239a3d4c2d314e206c43d3c19510e11ce639c83748f3b009c3ec479b9246379c2a642198626043410c477f847a02823bec813152e206a3bac1a704d51d963b987830f16002c3bd4761857e21d46204751872a0aca2dfc3951489144657c8698805b14442df400d805a00320e6c1cd001905860b0800c849b09347424445849a1112035c06b001906560ca800c8e8f09346cd447988f20032360c6c10019005e00b800c8e73282400647158fde0032387c7a900191be639c800c8b6b16d400646f58efa003220fc41f00191bbe4d9800c80c3018400646dd94a60032363c92500191ad66eb800c8d6337cc0064449849a1122336cc4900190ea61d4800c8cd3293c0064631938a0032304c9ad00190d9e1b3800c8c0f093444c4605951e0032301c935001917f6454800c8bf7235400645f9955600322fbcaf3001917d6515800c8b3b2724006459792b600322c8c97d001901de03b800c80eb01d4006423d847a003212ec25d001908e611c800c85530aa400642a7854e0032121c24300190906120800c8a930934304453d8bfa0032275c5fb0019096e12d800c89570934303407b80f6003211fc23f00190ab6156800c84d309a4006426584ca0032133c267001901f603e800c80f301e4006447f8c060032238c6050019098e131800c84d709ac00641cb839600320e2c1c500190abe157800c85630ac4006444d868a1ed221dc5f514321532219c3310cda0d220b3c11102cd10761ca891687030a5420142ab86520f7a060c6490cf211945ff8025018109862e8841c844308841e1423b84760032090c6b7055500b613082f5144603840c1818d12fa0194016812084ff0894113806f008509f613e827f16850d1e0af8e78866b06e44b4431984c20032033c57b077e01bc29f81a100ce23aa187c0310826204a160c0311026346c40142b5907e00c440242338c22008a109c6c70ec217da103c67918cd0696407888882df024c0a24095857e28841988095040e06940b78099040e060c53887fa842329c447d420781322fdc07a412b83722fd204ac1e3125a29c448182bf144205bc08786630b36084c095833505be008c3068afb16ba025448d83010ca6150c5fa40d781da049429d84b70eaa1d4c26484c501ae17e20b7c12b03c624b40b787db0cc60afc16f80ed0b36288419a82d518b228c40118a1f0dca1d5c09281e3143e084c3188441040d05be15f8a210662008c30582110f8a29c40b787d884230afc51083310046182c5a4812b0cc6078c2cd8213057e0b5462c82df14620844011421386f20df42bb421183c6287c29c8ce10c62081e60b82c0834b008c305816f8d6e1ab2095c2bf14420cc433181e305be24b4011860b14e206940b78b97025505be19887c5137e03b40b78a0710fd04ae103816f0255081e0c587fc834b29c40f182bf144224b4011860b03220cc40d289be83e32bec48141a58d5a05be4a786b9110d04ae358851f031602ae3dd80ed0fe502562298ac70dde1cf2011c0950246008c248847f0256147c0c888888047164401187cd012a048c0c84023812a048c0c8859b03c605bc3318579126e056c020844d0a96191c5af8591024621fc4418cdb01e211c434f80230426085415185a11136248401281f08047008c31b863b182e17ac05581a480470a8c2d0889b1242))) (q (q (ReplayFast.packedGroup 6 0xafe07a88048567072c36e4127857e14543a986f30e6a049c2e58c6e84c317b45a3425f876e367a0f8c797109907be1a38ce083cb26840094159917636dc47640d587fa057c175405f870612d4266846b01aa004a00fc5eb1bc9005e00b82b7003e017c2a782cf111206fc0ac81b5850606963778a0e8333212420c8119032b108c21641599112007c07f406d864e29aa02fc8fd002e0adc16681a5132d007e00f859f11fa233c00f859f11fa16240ac899680430adc16781190042044c0728a63109206bc0d58d2f0d921b3c3aa806d0db60494223805e803f005c15b801f0fb60b340d28903032a22ac3db819917ea06ae42482b7059e32a409f8933035e1064279842f085a04520ccc017056e0b340d281f0832b005c15b82cd15d606940ca4091835225fa00fc09112062fd400f881d15d6005a048c01f103a069445587b7012208644724091803e207400b81a515e2319200fc091003e240a095c3a50f2d02460488889129e04aa032c49300c906565fa89028123007c4818bf5111202440c1c1830025024604888e5002e0adc654859f0a9e22ac3db84c7178e255c6b1897f08c623bc1c181af05661e5a095c0170c8221c4084c1830132004a048c9e1003f005c15b81a50599005e44480911206007c00b8857103a2d0459980cf91f2004a048c857002e2074048888905de091c2b940918caa23f445e8017103a215c45587b71112037443882b9027e2bea00fc01f129e222442b8017103a007c47c80dd0212004a00fc8ab0f6e240c0d2801f117a285c67c809111fa328c3998a131a5e0e1c17340919206069450b801711561edc2a7865911ca0f7c166809105a5007e00b8903034a207400f88fd0b72033c0098afd059a239432583a10d1a097c16940cf8316222200fc1a510ba328c444801314e206fc3d34017802e004c444801f120604ac00b8889003e240c0678bf48257065443882b902560b3a00fc013034a1ea200bc8570332240c0d5831d064e2224438841f068a005c3ed85f70c121d7400f8bf50b5a22ac3db81b91a720b3c32782bb113a156c2ae86d50bae267c2f3872b094237541f58bcf147a0e5a0d5c1ab1a7a23f20d5c997033322ac3db811c81ff062c00940cf853e17a40da85a716ee18dc2f481b5118632042f081ab089607ba044c073037226d2009c08900261fea044c2e90112209c3ee87f70bca0c8a044c2e90fee1f940cc87e301121eec00582f50fc2004c3fd85ff0e2a0644063c905168208ec598401380260e3a044c7e505d206643f187f70b3e022465481c10c9e0adc2ad87e10bca03743fd40898fca0ba40cc87e300261fc4044833106960d1406387fd0fc229cc3f98489074e19c41d940898112033a063c0c70fca0ba40cc87e3040a129c3fb859f00261fc43f3877706620d2c1a283490ffa1f840518a730cea081c36582b708662d0c40487f301c2039427487eb08820e4c2f3884303ca245a063c2e90fee004c06387f0819f1f94174819906261f8a05fc60f073502263f282e903321f8c3fb808914a20bbc06e8da905ca0ab40fa80cf134e032407f4089821e24fc3f082e90fee004c3f88089017e031e61283b2817f1f9417481990fc61fdc00987f1055a02fc3fe8a730fe6122424084830962252c1da85fd018e339c27286570b0e11ac3fd83830762106c3ba851a817f1f9435c830704c102263f082e90fee167c00987f105b21ff432b87fb0bca17fc20c88490fca0ba40cc87e31662090c11d87f700261fc432b87fb0bca2624102859f0fce1ddc175860b01121acc4f9852912962e0405080bf080a028c4e5441984fa18dc137827116850b66087893f0fc20ba410287f70b3e004c3f887770d3629cc33a863f0fe6121c24083b509161fac22082d91bba0e4c2f283b38cae1fea1c9c41906cf1c2c31e430b8cba0c7c15c8550848309041b342e9802619643f84297942e393421d41378dce1d6a03cc311062608ec09d8137014217f437c807904d5073632e8bde82d70ab40e640658a7e01bc0d0857b11d5004e3f28393002606443dd401382d608141c980650ff60c2c3fe86710fca318400987e70eee29c425e87e314a21f8415b847712fe1714198833d067e069c1568a0f023207dc11d804b052e098c114860b0bae1624175416b872601943fd830b0ffa19c463080130fce1ddc3ee85ad0432119c3dd84bd0a0a14ac3d086ff02c6308c174816b0c2a0eca295c5db0c1e0ba20b5c16b0f4114162d684a7056e220423b8a4b12fe06a468e842f05ae287a233ca77072701943fd87e70eee0e4c4e687dc872701943fd830b0ffa19c439d87f7002615f40ac430b80ca1fec00987e70eee0c2c2628bb3139a26e44d28a0506521f741c187f70bae16d2185c7e50026098635c8627141d086654d872505a1080611d85b680cb195410080650fc2004c3f28a510fba16b417e86830fce1ddc3fb882718e60b3c1698c23113a17a448c406580ca2bac71740658fca0adc10c8065059d08de1c1879680cb004c3ee8201034e01940df8e2e80cb0bd4156818d120a08ec11b80650b21086610082b70f760b3c16682fd0d061f9c3bb86550fee06fc197871302d234ba105c80901d22d0c0cb8663040e098436580c117ba1a8426183930a5508063f287e30caa1fdc61581990fb902ae33f88908027004c3f240438a0a) (ReplayFast.packedGroup 6 0x14ae3318b6087e70fcc08b436182ee061c2fd879885530dd41548a0e85cb0d84172435f86be132a212c35d0849132e09783128977155448b448b86a218fa0edc0ed01c2229c16b81e303b61cb447684e9077a2a0c45d44378a36190a107cbc711c507ce005881b05e2105c14f81b1041e07645148dc310dd031e0f9888710aa22ec1028417114e1ecc21b87d9018e02644374437894e295c0898849099612ec6b88119086a039421b8055121a232c385884303ce14ac2e18946818f215421a82f5018e1c52218c34b120a109611d831083e7221c0a3c00b05de1f645cb8113086221ba095c81b117623ec09581470de616e436d4147903622ec2dc84e7028e23b2095c8fb103622ec0ec81f910aa04ac47681f30cb2242c37943f18306221a0f9c3f10fb104ae0fc885511f616e445387b302561f64212848b091e238c44386e703e510960fc885503b21c5a20bc5930b5a16ac40d88bb082e1c343ec842503b207e442a83f111da123c38bca7f0b0d1c3620b86f38322221a095c12b00c910962c9859f11f616242d588bb09ce23b42d6881b028f1f64443807510aa051c3308425076a0d8a20bc5ab117616b440d859f11f6164c2c4841709ce23b436d87d90cc2221c03a885501da1dac1da8ac3028d1b6e03787b110aa1b6c37944178b5a206c2c981f7082e1bce4828886882f221c3ec85930b5a206c2d588bb0b3e23ec2c486f303e71f640fc885503e607dc0ec8a2316860384076833111da188c1df870d0f02073c6ce85cf082e1e34314852318651c3642a81d90f1a1c14437892d0a521c260c380a08e0b04c418946f38b2616b440d81f910aa167c47d88a70f66051c373ca6307991b6e0fb84e711da04442c187a4837f23ec1698887037e0ab416682b9056e21bc42a82ef1b8636040fa81dd141d1b5e03b807b069218243c0813102891b0e09887808d7f0ae415b886f14a221520bdc18d02f61ae637780a084930bbc1a282488d6f101c2df46b5907a044443346ab8d562012359c51b0cb51a8e28d86a28d63206c011885486a70d541a980a082e30d44321403582e200d22a8c135030e0512288c44b0d31093609a81d6844b13dc34c41d3929e0d2c0e98883037e14420e9c35f06ba028428e84db08021a64126838109661bd42a8401386622d0c0ec82d506be028432b8887184a2b2403b81810026233405a82f7057e074c11246af93c60b3a356c50301c21e32355c2d310e61e2c0dc88831752221c10c8e368d53182c17540d98486100435a831102da04f2068c0d101b21dba34dc35b0c7d162e1ad88370d350a962f285af13122d142c58c250c6a111c2c586370a86129c20c8d75054a079c386870518ea1cd218bc23f0e1e04d418b469b86b6005a296c26f0c75120e24181710a591a4e685853304e513ee2818642856713ec0978131026a1c3c159876e838b07140e5876e856701ec1598189014119fe03e826a8703196c1c086428cdf23141b080a089fb1fb40bc80a089f7062443d408f8cde023a0a0c14109f5054e0a084fc80ff050403f413d828204f206dc14101b5004e0a9801282f305e400941898312004a277c4ef002505d60ba801282ef05dc009407780ee004a0a8c151002501ee03d801281b303640094187830e004a0c0c18100250346068801280fb01f400944f789ee004a09ac135002504be09780128297052c00941338266004a098c13100250da634d83688cd71a6c35f452d8d3614b2297c69b0a5d18a634d8628802f1acc00b465b8d56005a321c6af002d18fe35680168c4f1ae400b457f8afe005a293c527002d0d761ae801686bf0d7c00b435586aa005a1a9c353002d0d861b080168a47148c00b45298a52005a2c1c583002d0d2e1a5801686a30d4400b46218d52005a1adc35b002d185635b8016805b19ec01640fd8cd603f21eccd6107b1180e32686428bff19bc74641db93aa076a2fec5430cb517a619e8d948bc32754703425f8cd6097a2ccc66b0b31175632f8e608b9716ac53745bf86ee2792230c45308c115ce33886a084831004120407585de15ca030c07500c100a60058028839f073c6b3427584ea307a018c0310f7211b41e0427984f21c22298c531002516865a480168a3b147400b45919c9a285c6cc82ca8af700f401f8a230f0515be5e782cf148a371c3d0452b8a963982049c0930df214aa2a8c30d0fd201d416c452b80ea072c135452184861752205c4070816157a28fc4a70cee0ae45a8451b8a3e005a033c49700cd141600584e392362142090c00b10a2253448d897f09c6005c09088fb09cb0cac0c144e38016214429f81a70b1201bc17a81110c2223a41b68493055a08940ec84df0019070e220853b0faa131c0c14071916e037443582830572004c0e182cf11f2069c34982ad05de1ac430188f300e201aa1b3c4f306cd070e0e1891b07ca214406e886a8387110418d886b01ba21440e1897e82c319c471081608317062c193801282c3058400944779bd6004a233c8ed02222152225c4e3002510ee538885e886707f41e14287866e0a1a216c23b141d0f7e56582d28767236c076884a876321ac474898510a10e863fc8e5e871f220c6fb887682031244290810085d318ec50e82e88247048c29b869d16050c8e3388260860f0ca44f842e9888222ea173c53f0c450b6637c81cb0631)) (q (ReplayFast.packedGroup 6 0x220c036820b85de370450741c386a20bbc56b8a0e8327214401b88fb159201c20c5c817006e23ec038889f0f560472038c18b00e2064c44182ef07ca21ac093cdc1024d064e038803711f61f2440b418b90a20adc01b88fb0b8a01c20b3c35b0bed01c601b88fb00e2220c09cc187025f05dc35c4121830e05dc21280a080e329c4435406d90d6084401bc883006e1aec0368071064e34dc09c4071806e18543d586bb113e01c40368259063a21ac09080dd10a2059c09c4121806e1aec03680710c2a227c3d58817193a04e4066c11302ce131c52d8a6d114a0e8a038c0370d761f54038881700da04e415687d5098e29b40d381c3116e04842d4407180da1bcc01b861500da1aec44f87ab05fa107c428888102722f3c053406d80da214403880cd01ba0f9443540cd806e1aec036885100e203343ea889f0f56205c56585ad197606cc09c80e9859e29b435782bb057a130c66140cd80160bc440b85ad145208ac6a4886a80e304e401b86bb0c2a03a4097886b039a129c5f082b9021e01b442882cf075a205c1778071019a05160c38177022603844a140cd86622ed4066407180da214401b86bb16b201c2097c06d10a204a62ce8127830e04ba036c2b700da0b341f2886b006e1aec30a80e90cea01b408888e9113e1eac222897f179e2b2c12782570e42062c29f80d9877e0d8c311862508922ba2067c5cf0c4501b648d8139006e18540748683113e1eac4bf806d10d60cdc49689dd0416065c0728b9d19ba1b12036c0370d761854074897f034e2f3c33a8683113e1eac17e832f0e261c4437881291696378c40b82ad0cda01242a8890e809311c433f4037913e1eac01b8127009201b4067825901b21f52067c037028a033c4284145856e0b34036c03700da214406e82ef10d60a0c18d836080db04e40a287d50092049c44f87ab02ce0124093811111d205143ea8675006e01b45e7897f0326093c2eb889f0f561c840c583bf0a7e0d8c04b81f70b9e18a20c9c127009205143ea8675006e081403685d70a7a11c4106890f0aa221ac6c2853f0235012602480370326214406e892710d508761a8848b02e20bbc123858311c20dd20c9c91b0093064c3ea8127006e227c3d58049063a21ac06e865710a21b9c46f4049806e012442880dd05de0d8418d886a809308c418d886b0696064c3ea8127006e01b42eb8a6311d225fc0318643049e182c2e78529031618e431b84ab120210e42c4804908360dd41df84e7043a0f72118c2d503261f540938037040a01b42eb84a70a7a11c44878697034a21ac63f820d14c623a42918381096624fc3c6420d8f5622dc5ac844108320d9a0d2c34b08ed064e01b81450a09062e45b8b591579051601b86410489049e01b8a1110a20adc166818b00da14f4238890f028a00dc4a68a1110a21f5409381a510d60ec433e8337091e0e9a093c037129a01b429e8471121e284442887d512fe128410285d7094e227c3d588b716b210640d2886b050619f419b898513ba31fc49687f5023e10f40728197024e0e2436241458a3a190c09dc19306a5018e1a5863e806f018c1ef80368273195c46f403780c6205c036853d08e2243c32b81390faa246c493885110d600dc0a2413980c60d342714063902e227c3d585ad00c611145658139059e194415d82bd0d5e2ffc14f8b9b03663304602413980c60c9c074c1830fa9018e40b85ad00da175c25387ab0a7a11c4487865711be08c40748851028a2e7401b886b05060ae40c38177059e046464e8a3d014206a4106826d0c6e21e43058be1091500de46f810f03ae05342ce8139049a04ec12d825d047e028406d8a3d12ae1d7c45b838300c600da074c4a7102e16b4036865711be08c42eb889f0f560adc525897f035234740748b9d08321b6a118c06d0bae1f541a6885103221064118824590d60c740c14231869a2144036853d08e2243c32b88df0942227c3d582fd0306029e0538151868e2e520a2c1a502830a0c07f4101856e17fc04ec059153901b632b806d028208c404e80d98c82002c435809910a102760a0881704622ee4036814111be1a6404e88e9020208c40a2834d0bf6214448d831d10d603646b5866c828301b40a2840107f21a640a0818280db237c3ea81450b8210041fc889f0f5601b46a08a6d034e2e4c2348699028209140a8826b055a17ec40b81550b5a25546f18b9d0da610fc2078272848b00945e7889f0f5606b45ae891680db01b4118c4ef0d3101b634c88df028a12d40368231063a21ac06c824514760ac4585866c846312d453588de80db01b446f41458462237c0a2890f09e21a62118c145121e0894118828107d5101618e8a6a8503131c535831d10d614dc1a584fa84630fac112889f0f56131c11887d514da09640b3831d10a221ac06e88170226118c0d481b704d321d45f54231844a131c202889f0f562e5c43586410d32205c2108a6b064e11d41a681a7035206dc4288bcf1726055c134826b122e029c11882990c320cf40ef8280828b1c5c386885109b6144444f87ab0d32195c25a84af11be059c04c87d510d6190457f8145102e0cc40518b431c72055c0ef86d28e2f1c3442882b70a221a64256864306962a14435470d8a221a6425781d70de72e5c43544db89b61a6236dc879085e28b22aac5830c7d04be0a2812f0141) (ReplayFast.packedGroup 6 0x91c2a186990bae11c429e85590df60e0c2918187008e12741d988db089e088c0fd4275848e163432f85431c76185415681cb04f221040b9817517de2f3c0d381af009222bc2c78559108a180c1c184631a8214f423c8275070109e62c682ad04f212d45be82838a86185432d86430ada0d4c03b863084f318542c6865f0a8638ec34c85d708e214f42c7855917b20e041c18155055a072c32287cb04eb148c0c38047093a113c11142738306002212dc5270e1108de2918e470025087e07080ed09d223b20f4c1770e11079e408800b1095072e1ba81c5830e0d4a093c2ef024d06ae46b85e10dc104b62638b930259067645d88b306522362004c135001105d61718b768027148c3c6400980260024614408f81c20e82010c59f0041009622084190c7a18d40f6808f0c3a288c23785c8801300dc019801306be009400441678b3e0e2c22084610b960f3c02a83bd13ea1cbc4cf8272804b21cc3c5820502aa0094049c4c7178e044c4ab8a6d172621d41ca81af11710096102878b10e6055441f8bef179e129c2cf80930a8605cc01288590572249c167813f035e180c23180ab0ca623d439a891706061c0c39680c5043e039c1dc4025862e0d6c1cb81670049024e102878b10e6055441f8bef179e129c2cf809310b20ae41678ca9126604fc0d784f310ee1e4443f845114b20f6405585330a1a09cc40a4093862e0d6c1cb8093004b01b41898af9004a2e420aac59f03550026019803700260d7c10287c5001220fc15a8bc71a5a21dc037828302aa21620b9c395038225a20aac2b905e60b3c0d3806b01a706040ba80a080870bcc0fc8d5f038a264a004c59f10e61e2c0048043098e118c234832f12fd010e00485430f8a08143c5887304b60adc654805b050621640218a171a8a06bc36a80d308a202ac32988f50d0228e457b40d38b3e0adc6548a171a8a06bc36a87311a5e1d541dc84dd1c8a09e447a87610a6e146425486810611010e2a182b7195221cc3c580bb0086114405586530d020c0416e80f101a5010e2cf88730f16010a05dc543056e06bc0f3819d05fe0b6a021cb5d0a86243430180ab0ca61a04180808b122e0b740778b8b02490026102878b10e61f1415b8ca900b621dc00484c7178e11a411b887e801308143c588730f8a096c14188590086167c15b8ca900b6285c6a281af1a5e1b5400487310e020eec05d81ed04ea106419983050d02267a05dc6cf0dda1b5415b8a2305b603dc0ad8ac7153202ac48b899f11ea0e4464740438f8a0a0c42c82050f1621cc3e282b71952016c43b80bb154e010a05dc7c502ea1be2021c20504b62d7429f806f056e32a43c580490452076451182db060202ec43f8451008626ba05dc493077e02ec1f0405b8b3e0e2c5568c3708c2172c0d78d2f0e52267c36c805a812714f41c440858d121a1404240258262024c1fa40138066150401b859f110e0d7c1e883eb094e2ccc1ee801310ee00941ad81670d3616740e5860b00da100c11782af0ae10096102845d004a132443b85e513122ccc087859f10e620fc17b82b7083232a40aa85430ab216fc339860d0549055641f810f0a7e055443f880d077e07a4310809682ab1e2c1028a670a560cc40ec81cb0c7e1b1c305815505d500962f2859f1a023394012833a802700cc5998317006e17942cf83eb06be110431a860b0d3620fc52b84b50c7e196c0b9835d00260284098830d00ee0b643b743eb806621f41efc9a5006d0f7644388730f16216470c836586ca27ba1e8c88719fe1f142f28b45050621621afc35f100908fe238823e86bf0d7c32b803700661e2c43983b110f902ee05d844e8763169c0dc83a394da2f44261856e872f0d6c23b43898afe148219dc9890a760cec35b8d0086cf2624672855f0ab613242a289d7072d0d964fc879a86bf00dc15f888710e61e2c108432f835e1d42141c18100d905fe15f888702770cac69b4033850600cc09d862702fe18fa188c90d10850b962cf8036850700dc01980ff0f1200cc18880ff05ca0a0a188c36b00650b962168310827704ec01942818b3a283a132c7c90f7908ae01b885d01fd074e2bf863e83270bc41b0417d8c16005a0b6c59f0bca285c5ec8d050d221a3469784cf0a9900ce0198135882a00da019c281110e195c1408887129e00dc0c988730f1621f401981350506099441f82b703a604fc43f88770a36123c32183d1090104d64a784a70b3e13bc34c85d715f214f46fb8aef0a3a12cc1c08877034e196c321813502da14fc2c1860b0df202844ff822f06c900ce0c9822b107e05f4019866e84570a0444381e503a608ac43f41d38502221c4a780370326296425a897f013201cc34c81d315f2147432142818502217401b42118656084214fc1f505c90a0601b81930bca2d14159885883970c5c0e587050edd099634d859d02ce0d6c20183a10c860c4c28d810c84bb28bc132425b8cc2198c15a4245894e0b2434386528327064c4024211842235340d781c10982344450b8916847f14f43ac421189aa17c43484193806e064c10888871852253c118c1b90d9908ae4a7851b0d661efc321421190e61e2c08e419383262012052c0a50fb1064e01b85a70326253c2778699041b175c6114193910e062e01b80718bca126a036c42506be028201bc03711f601c459981930316)))) (q (q (q (ReplayFast.packedGroup 6 0xdc01585e5001208844f8402b8282082c05280370b3e00240158495026a195c3d9885501a2150c308890d04220cfc17585d7154e0ab421682628423348424288ec81a300ac32b8135055a14fc10f8a2303b225fc0d383c9045100ae01580d1042233f2068c191005700ac67e80a5028200dc1058657114e22ec42a82b712fe32a40d78a0f0232044c13685a2805700dc00ec59f001217943388683026a284c51984b5065608ac3e2878b1c32035437a80d10a62062413682a703ee08ec00e883f05ee00ac244887f1a420cc419f86a90b6d00ae235802b06fe04c443d401d8d06386409a801d0912089611d877106ae043418a401d83f21a0c70c80090cd60cac01b859f0cba179409a801d0c1616743c983c509fa11ec2818dfb0741088e33880371426088619580fe81ab00dc004865d0b3e179433881350a8618446c580d517a5084601b878b10e608440f2421d959e07ee241847c83e304d400486790cfa29ea0f6c0a104760c520e5c1f1100106ae1478628819f188c06784e7052618a20b2c0e50dc504f633e85ba820f041c3a541158fea1ab44ee410f8186044a07bc7b3114e09643ec40d790e61e2c12c87c48193197415b80911496115a019c73510c100864cd8a5103ae05942c584b1019204f2006c6e50dbd002600680f7004200dc0068135001200cc087807101ae0d4409086331006045c0bb8187034e02844a18b2100d5035e2bd812101ad043e00680370b3e17946118033001a00dc0048135004218cc08a8177030e0dac050810f05de06360908802821f045c0d3810f05f2035c36e823b02e3052c18a41178bca2bd206bc4a70bca167c5ec8633107a399c20c8ca915de06bc42482eb02e2111c21180d7022d05c621781aa822b1dec177857a80430034019803719fe008207bc033008b33fc01b4021806600340048135006e09cc3e387730042009609087c280430c7c1b2400d801200dc022845d0cae1ecc08a800d0b4e06e40c682050fb20224575885505e211342de400d808a195c40d8115006e229c3d980090066003401081ca801b002409a80450cae206c1568115006e129c45387b300661f640058855056e07ec0d381c1035e0b940068201117611040b88a171a5e1b243b386e90dfa07b407b8025120e267a0f6c1ed04fa14b20b8c2ad02e10036022865700660024005885505ea04d4156811504fe031c0ec84df092e0032100c53f0b5107ee0048115006e04d44da843100e5045601b80450cae04d4004811503720b3c15c812110dd045602286570012206c08a885503a70bbc0bb8187053e028208ac037008a195c01982730fb2229c3d981d303f611044bf88490402045451188091d2a09ec2ba420181da039469781258eaa04920fdc8bb043e044a0e9c0450cae00dc13987d900660b9445387b30a86243415b8ca912fe06960d7815182260394217892109e6111c25b899e828b2bac01b4045826a00240198037008a051447181510fb205d40198009006e206c0d281cb828e21520d2c8a70f6600820a8c15102eb06e4610415190360ab40058855056e05441668171863a01cc1a589050b0608020a8c4c7114e1ecc2c68150828b011401b814502ea169c0b887cf0f3e063e0dc818d9a72308c1678c9d147a193c15d8e8e82e305c402241758066002430a803702e220443e788930f3e0874010884a82e300cc26380090c2a00dc0b8834b080a01ca0b8cb7d0c850546536817112ad05160228037028a002409a8615069a00cc0dc8c21130105160048135028a18541a68033006e201c3bd88111002131c1728957072226542ab8bcf1726027c20c81511395051617a814482e30cbc23141458c2a18140c68352808b00240198037008a1ecc45388e304e61f641d8881b02aa21541a882ef028902ae5758854808f0ae444e8918808b04d400480370c2a01141028175008e02ac17c835102e2074c2aa825b04621bec2388224815718540e581770bf5011e0198037008a002430a80ab03722ddc2eb8699096a011c4258b7d02e105d602280090c2a04d401b834d015603ce575884a815700dc00486150461011e00480370046025434a860b00c63362022c0090c2a04d4019803704e601141728047100e1dec40887bd02aa20041a8817103a61554055844b09ee1d62055c6150d32096c11f40478c2a0ab410e81cb094e011c3e7884b01561a5c22584f70df6074c2bf833106a62d0c03b81d9044209aa055c6150f3e1a642eb84710a7a106437d81a510ca31fc175860b06d618fa023c615043a011c25a844b09ee316c055878317762e4c53685c117de2f3c0c740ab8c2a087402384b518b613dc225804b0c2a1dcc32282b71952074c2bf805b06aa196c3e582e71551011e30a84a70d32175c238853d17b2011c3e08783177637dc27981a515de2fbc422883d1cce07040d78237109a11441ec8a5901561a4a023c6150d32175c5ec8047009715ec0aa40478c2a1a6429e84710bae1dcc32284191bee1f2c11b87d108a2011c28189df111d011e20c865b0c86182c19882eb01e62022022c03304e6002430a8135006e150c2c68047100e1dec40887bd02ea07040d78bcf008a055445788010b1e1564245817110160e0c3058503023214e426e804b1601011e2c682ad04ea0a0c2818047096a14da023c2ad0c2a0a0c28187cf0396) (ReplayFast.packedGroup 6 0x2432e8037003a167c5e78049098e296c4ab809f140624243288395114a034c67b86a1127209ec1388277179a18dc09685571c59034e004865d006e00742cf8be117be2f3c02d81350e162f34421404981a6007401b859f00122f3c025805b0086197404c8135027e2fbc2798aef1656069c0d781c10aa601240408cf702622f7c1754081806e002432e801d17de2f3c0408042826300dc00e8135001219742cf805b1bee217c4018bcf0096225467b850b05d618dc4338d330f2101261a280dd0bee132c12685fb00921d62069c1350096016c04c801d001201960ee881b05de0d82025c05b008600dc0328873009620fa032c05b008600dc5fc806500961e0a049c26b00ee04ba032c05b008600dc00e8155012604d402d8037008600740aa8801055a002432e859f17de01945e78099027e13cc5778b2b034e154c03d883d0cfa2f7c5f082c7139501ee024866d0aa22eea032c03700b6010c04c804b10a9017637e86e100a60a8c622405b80b60172021c0090cba00dc00e859f0086131c04f8c5b17262f3c5e38bef08c6280c32688a500b6019416a876519ee272c3508bdf07fa01cc03d82b50f8901ee1608a510f79019601b859f0086016c00e80090cba131c50188a508d20e0c231864d17de2f1c5248bcf013e316c5c9857b19ee272c35083fd067a1f040e5884480b700dc0ba801c8087016c16a8009006e007409a805d00ca20143e282b51a5a30f443b80e100f62164270804280f70bcc68480d280cb016c04c81830f39017601b81b9139e050a02dc131001200dc00e859f08ba04d40b6857b030a21cc40287c5107e044415b8ca910fe016c43b805d00de14fc24983bf00ca171c5058115042e01ec5c885f510b106162bd818b139e15ec0c2818b8316060c3e0418b806e070400e80090cba167c5e78bef17f2026448d80ad03e230dc2a98c76830b00dc00e859f179e2fbc5fc8099026a2f4452287a10e7a0e5444e8719038d05b601b801d0b3e06e42bd89750745050e00e80370b3e25d45e78bd1013204d452283910e7a0fec169413181321f6404c83f08207028c57640f190c2077c5a1409987be0072023cb9d085d007600e8047013203fc43e40d182621de2035c5e5006d011e04c81e500d6062c081806b0f8a21cc04c80370372169c09a8c73059e0b4c5e2804680d7002403581030f1600dc2cf85e502da28cc0c287430aa6117c122406b82060344078806b014904fe01b81351266194423283950aae011c16940f18012040c068883f006e167c09a80990f1621cc32e8531023209b42ce885905722f2c6548933027e0652068c0370b3e040c15b8ca90f1621cc4998b2b01e20e440684103813203fa068cad501a103c604c80090cba00dc57782b70ba22802077c0091af200da068c03700122e4c2cf865d015a29b204cc099026a06d2062c2ad040102660688009003a1e2c439887d0cba00dc081859f00d60adc4bf8ca90132313c0628b9301590316004865d006e19ec2298d7d0ca50266004801d006e21f406881030b3e01ac04c82b71952246c4bf878b10e6197425f84d1028603bc0568455018a0384078887f092206646fb8e2a833300dc2ab8c36815b00dc0d780091a5e1b2448b899f0c1e081c5e68635015a2182077c2b7006e167c004801d0f1621cc43e865d0a8618445b9890d0332115463b80c50cf203bc16b80f10e6a2fcc3524199806e150c0d78135001234bc48b8707133e19e411a82e080d7002401b801d100a21cc43e8135107e0ad41798d2d12a621dc1ca806f13560a9c0fa806b045a069c29f82cf043e2dca0b9cac91ada0ad2081c0d1001200743c5887310fa00dc2d381b9174621dc24c897f107e0b3c32782bb057a06ec2ad89210daa267c39884bf14b221fc1dc810319ce161a068c009003a1e2c439887d0cba00dc09a87c50b3e2e5c42c8211100a08846fb838f15de2cac0e081af0aa60e440cc883f0b3a05cc0fc8231097e117c068822304560b24247865310fe19e425d42318f1621cc5c98a5915aa245c43f85c10c521612115c009003a00dc43e88730f161f14108859f04422bbc0e081af02e60e3c59583910aa6197425f845f04460b24089865301c219e448b858701ce21fa111c037003a21f41c880090b3e1e2c439865d026a0b3450b889d122e1d04307820707960baa0b9c037003a21f400488730f161f14108859f044237dc57781c1035e06641c7861116e605cc31a8637091e02b4137887f11a6044a110c5e70bb224cc32882bb057a118c23284bf083905ce01b80090422167c3088b7319ce05cc1da821f12662cac31a838308720dc41ed421f8c960aec15e8b5704f621a2108c59f18e6308c0dc8d390bce17644998a6d057612fc48b4141826a002401b85430c22243417540d18cba020660e8c3f040e245a015c78b10e633dc5b18637053a251200ec01d19fa0644015404d85460202015c02b003b062c00e402b814a034401582d501fe0f1c01b801d001234e40dc85a70cba11744da8657059e1ecc325864f057610242ae85e71a860134626829d0c5e1a8434f815f1271034600e80a5147a195c45d402b803a00dc5758dc4803b0074402801d0012195c111881a803b007401b802b0bca1a0c004819101a238644f840d1832200dc015813510ba0aca015c19119f9007601b801d19fa)) (q (ReplayFast.packedGroup 6 0x1401b80070b1a150c0008887003a0024020887d000628cc3e2883f022221fc2ac848d00bd001e00080f50002221c00e80090cba010443e80070f8a20143c5883f05ca044443f8067009621da003c001110e0004001400580020e7a001c57b013220fa000c0410002224c32b800106ee00dc4538003000a0cd4403400580020014093851f10b5000e00088a7000a00dc1f783e706fa0ddc00380030f1e0dec0048ea110b6294440385a703722582002c0090ce2000442080090cba0df41bd85688003009c020801d001200dc006879f0002078400280370002169c02740058082003403280370002169c013879f05aa04d42eb805d00862192000c041001a1e7c00e80090cba00dc03282d5000204d4408859f01ba21945f081cd00d6150c5b9861109c23a842f982eb133e1bfc22d800503d501ae000800900820034032881101ba219432e801d039a2f843cf807100ca0034020881103f2000400480dd10ca197401b8027003a167c0e68be1026a0bbc3cf807b0e16228c1f4806a80e300dc2f3806b80e2298202ec0370bb2179c004865d003a07345f0867d00ba1cd470284a500d50126211804880f7028c21188d107e501c600e80090cba0cc446886cb02050196020803700ca0034079404f8372013a032c027003a002401b80410b3e00343cf884b0cea0adc654807102821064032892d0336026a032c041001a212c0328071804e00dc02080090cba007415b8ca90f3e175c2f385d900e2219433e87f513ba03944464071826a010a032c037004e00042cf857b026a013c0d3806510020ab403d883c80cb00dc0e081af003a167c20c8150809f2bbc01b400d8cae0006013801d001200dc02787b300ca078400e803700ca169c013804f010200240dc800103aa1ecc32e82d500e2003433d85070be614246f885350f5e01ac326862d0ab501c601b85a70082238c00e8009081614d464b850311da203445d8059070e0f52006c01d006e01942d38027009e04d40208009037200040ea8d390f66197405588a500e215142ad85d70b861a8464a804310de3a8419c800c815700dc32581f1125101c600e80370b4e00240ea87b30082238c32e88a50a6e210c281850b190223b4350880d04e22e6c45d4001809e02040328009003a009c3d982d5000219ec2838bd300e1000601b8009003a06e42d384111a72010426c87490e9a151433c86eb0ab6170c3008c950a1e00044de4071806e002400e8027009e04d404080650b4e1ecc32e82d50cf6141c2528df100d621bc106804280d700dc69c801d00122f8415c82c519521b2402e406580120074027813500ca0202027c0370082013c0358071102101ae0558080809f00dc038806a8003000402780f880d701ac01b80090a8619742c68e3b01a9021601b8009003a150c32e858d1c760c2c33884b9099202143468b770bfa06bc12281d10186180454a8df10c2e1a9a042c01d099212e402080370bbe021434487a113f20522035c08100d602ac3bd406b81de00dc004801d004e0c2c338865d01020b5425c80ab05ca01ac4f880bb0a8a156c0d781c1048a07440618a951be20f8c49c40c3803a0024020850b021e1b8a05dc009003a00dc26484b9061619c432e86d10f421c7c05d8a951be230741a040bb8e5e002400e803700d627c4285853301760ef440583cf15de044c2a98245018634ba05dc01d0012140c285880d102502ae004801d026a034a040c027003a002401b865d010202ac3d98855056e32a405d85a7037234e40648ddf03b61e1205dc027006e02ac42a8009003a0adc65481110f66197440d81150a8616340df80bb022e21ba05dc0370a86010400e8009066e277409e80bb0d96059208bc135055a00dc36b8631047607a208ac027006e02ac42a8009003a0adc654811111da1ecc32e8041025a21bc33e8337023e24b44ee87f5022a1b2c13e80e101ca140c45d809b090e16942a38197076a156c4de8a8d022d04b609a8138822f170c3d040ab801219c4013801d0cba00dc2bd859f0bca03bc34585af03a213cc3a7409981aa00dc004801d056e32a408886710cba167c2f2868b0b5e012c08b81af01310206020884b0102009a04cc169010f010401b893b1a861562040c04111c600743cf80370b3e179415b84191952069408b404382ee061c2fd8349014208ec0b88266804f010c0138099026a0204021c0410086060c32b87ce8087010c0c187730fb2035401b80ab008627ec01b40438086021c013c183004d021e02180870131034e17781dd06c1026604c87d8817f29f4493409980121dcc09a8037061604e43e14087826a020600e800903ba064a021c0430cae010402dc1830f9d012600e8441006e0f4c2e583bd070e199a021c57b0086129c0c187d90f821ef4004801d02221f4401b80490f961694025c0090ce2007401b85e508821a2c20c85af03de02fc31a40498a7e05dc0c3897109cd010e0c181450f81010600e80370086012c16a8041098e296c4ab811314da0e5443a8736808300dc004865d003a167c021813508ba026402d804b0b0201044028bef0f162f3c09f84f315de0e3c59580d3035e07042a988590102167467b88950c6a0bac11786370a6634cc11840418096016c02180090cba00dc00e8049007a0104043877b105a30f4673879102ce1e52024c04b05aa) (ReplayFast.packedGroup 6 0x1645ce8a91019101367108042808b001407782ad027a037200cc70f010e03bc15680dd0102098c00e837f0486006201ac3f7080201842a480610bae00d400281dd008a0d3c63c8466808b001401b804d0bae00140228855021221ba026c5d709421c5417a80f501d2238c3d988a710aa22ec40d81ef0882013431a8b5d19ed03a62eb84e513e1018601a80cf00c1036e1a7832308cd033e00280cf11c6271c0c140cf865235cc48d884a80c3001403080cb869e119c6b9831f02c21ad2049c0e50125018601a84a108020fdc096809300c2030e2368e6701ea02cc42a881b117621bc49689dd0fea03842818487059e0ed41048a268167197460980050ce216bc02285db14e215ec41e880310be07bc440839a8127001405682ad05ea037406183ae80c3128400282fd025615ec2a88e2111c6229c42a881b1102029a01ac40107ee001401a84b500c2175c519857b11c61f6442a8a5902ae152447685d7006e105c03d84f3088228f41c940618cba001403080930013304c2bd80f7020602b40048854812700140308139006a12bc256860701ee024c002849f090205bc0854093800a02040d084f880c300d425a800500c202cc04988e314b223b2059c0050cba01846098035096a1004095812d093e08741da80f50126238c3ec885510de206c45d838d1bba1af2049c4b5029e26344324061800a00d40a9804280ab03bc1568092806b10041fb80550a92015400280350bae044409f8551008a119a02ec18702ee0d240f6403580aa175c0028035006e127c09980458ce227c45a38e1a806f0224067403580aa10040028037008a01743778551019e18a406d849f012e0f0c01a85fb014201840ff80b30631018637a806107fe1fa4259847b01950156002805501d203de2bd858102062154315881a81d3001402a81390cba0504609857b01ee03a424f810302672154143886e81d302b431180810342182c1ff813301d103de714832101ed05062a88e21064e03da09cc65d0c3615ec081846681d312cc281869f1b5a329202ac40101d2044409c813f0aa205dc2fd852f0966052c13586c104ce07fc02a83c2827f38840898e7510a904e62008005015a03bc15680dd04d6098c1c1802f02721544517836307ae019209cce21136103a6002840102560be409c812d093e077401a85fb06ea1ce41b4829100aa03a201ac525006a120209ec02f04d504b60448623010a0a4c0964139825610043778551025a04d671087d90263384440d412d811218a4311412b8802001405680ef055a03741358263005e06ac311411b90061e1c08d412583ee02aa08fc04900be30ca08dc85b023902e615c831d16ce02e2087c37706f2043c44541179ad21aaa08ac2f910de0d2c154411189fe1f02087c5b118d1040e1948d13052d03e62d782d081eb16b41f640e9852a0f0a001c003025500c600180e8800300c400040f384820002077c76d000103960b5800081bb16d400040d78006084a06ac1c90001034e2148000818b1ec400040c393b6000205dc42b000102b62be800081571e94000409b8f72000204cc0030799022627a8000810f187c00040858b660002040c1cf000101ee566800080e70ea400040718cd20002035c7690001019e001887880cb165c000405f89d6000202ec567000101562b18000809f0e94000404b80060e62024c47f000101162b28000808315ac00040378ac20002013c655000100761ce8000801b16e4000400b8c1e176c31a4009823621ba003c3bd0e5e0492002c6590001000e2a78001800601044498009003a00047108657114d000e0008041026a00dc003800310fa0014425804903cd0016020800310fa001c0048037026a0014575881116e60ab417a81d9154e09fa002c03715d600740208003000e002408888db1022002c4598441006e0b943cf800103de352c002899f0e5e0ef41e7855712fd002e020887d026a124c03780c5077e14fc2e3400380060034003801d001200dc00081350016009c022841f011201cc27088128093107c044404580121974000803708da346c044830e804f001c2de800d800600dc000800d037235346e28145001b001c32b8001006e003442e881a801b04d400e8009000238840df831d02f621ba003c0370002010400e8009001a21f43cf87cf16660964471831d10ca001c42580dd102226a40c74007803a00040048b25022601043cf865d006e0adc003897e801b000400e8009001a009c32b801d001200dc00080411c421ecc3ec80451036169c0c740458002002400e8e2101ee0c744378249006d009e06b86571ad1001600e84410012044409a8635000a0e4a006c657003a0024000800d1c421f62006c01d0012197401b800116661ecc42a82b7059e044c5928007995203942cf89090159000e0018cfc800b183c0244003803a0114000c00110e60104000887d0cae00140048001110e19c400182d5003a03d4003800d1b260ad2006c0090f8a021451940078002007415f80f50012221c338800305aa07e400382b508da142c300860b0f25001e0018001003a1e2c0028009110e19c432e87c5146612e426482e5000e0744089811901c201541d0833119ee15ca003c0370012007451984c909721e2c020887d06ce21dc0d781c1010e044c07080e709d221fa001c041000221f432b800101ea))) (q (q (ReplayFast.packedGroup 6 0x21f432e81f901a6026c042860b076a21fc2b98ac30662023a009c00901fd002e53888028013000c0058009002604d400cc1f9015a026c01482ef078223fc05d806a802719740058009003a016400c80130fb221bc15c8be107ca0b3c08f8045103607341d640198032016600e800b0012000c1a28a51015602743ec88bb103616c402c8a2d01c20bb40ec8285042a069c0d88299023e1b5c13540ab8016000c1a2801d000a224c3cf88e30206029e2fb86fb0092010a00ec65d00160024001824d003a004c3ec886f05722f841f282cf03ba0d840e682ef075a206a035c06b016d004e33884c506462cec009831f10be020e4018a3d0f850076001800b049a006600280068013002c002800300ea020c0028003001601d4004801d000e2c4c00c409390061e1c4e6401d801601d40448345010e027440d801d03620b3c32580fb11da188c0498084803b022408f85f718660074039804106260354361409d8ce22cec1948160812711240a6408781120014449879f11c6040c2fb86fb003a0124039804101aa034418940098006002c03a80050012020e02384c718b63884031c4c70f661f6440d8a6d036e0332023cb3311c50026002800300ea093400380090033022432e87d9103621bc15c867d01f62f8447682cf075a188c19c8ad080130014001824d000e02243388b470bae131453681a7003226e2003c8651c36249a001c027000e002400180470106215448d8d69063a189c4378a0f0b06018a041c32b009a2b243c1884104322002026c0050035011e0018009000e011c0268a0f110d011e564800515fa212a001c009094e001c001804680f3035c33c82fa808f01c442a82b71036221c4538a4b12fe06a44408079008e3472038c00515fa006e449879f023a2042001c009000e006c42a88870d7e380c00288e3110e000c45d88a70f6608142d580450bae047c20c84a100e201e60c887d880e316ac42482eb0c1e01c42348a03070a31445ee407189a231444214003840a0f1c001401b80122db40028ac91095004e51985d70089002600d80070012004c43b8065900a0794030ca3d0f89002600d8007002620fc44386ab06523864004887f14c607943e2403787ca21ba017c04d0a61006e0038013110e247c41f8887056e17141594013800e03fa004c317010d001e0138007000a20fc15b887d0012221c0bf85c5098a02b40778afd131a216403682af030202d44564007804e0014017800710961e0c4208855139a2002003c02f001200dc40d8013117600144718007098e295a003c00511c6006c00380608027206c315800511c6004c4768bc71036004c00288e311da006e0808060802702240438623010a03542bf81d914460384009811f0036016e00e8040806f00bc01b84c50af6316c02d89cd098a295c405405b95fa13144c682b70af617144e68803062e021c3be40378012001401788930f3e204408e80371166019404e805a80cb00143cf8893023a001c02d404f800a1e7c44988651c3619dc07c4007888201645bf8c6b000d00de01784a701120014408879f112604743e4803700b6001446d8893056e292c1d9852b1bbe07641b183b50e7e24441a3845911b900de0028087062e27aa017c00500120134017884b006a2152017c009005e00dc027406183061f62027c04d006a23b45e3818314c61f62026c583024900de01b8205094e15ec56088a70006105c220804d056e106428b86350c1602ac0ec82db05be056c46b86d306361642026c2b71236095c1674037840a15ec01b80450bae013457e84c714ae000a026c2051526060c00187d9082e110427984190c7a21243854037815a08141e386230b06000c01acafd03d100be00288e3056e129c004802f0b8a02b4002803511660f0402280970bae182c4db4035855a001407287cf07660b7c0ec83c900c900be15b85c5056e001401785d70092017c37d8523006a22cc2d58441168a18d4432860b0696005a01ac085141a004a017c0ef055a02b400280dd008a098c0d08623010a013c145857f0ef2092c1a580788013009c004800b800a21f444388730f1605fc33882ab168e175c06e838313710026002800b01b6002c00485d7000a0c1c42a891b006e067420b844112fe093c31e401987060102004c009019e002a004c00b000a197400480050016006447187b30fb2229c42a891b01ee25fc5e780ad034e06b40de824f04aa0104060838301b230dc24f88bb0d920e9c0578860803300143388261001f224c3cf8102801700d4002804d0196003c01a800b003200bc236800501ea01844718bcf0185018600289eb179e02ca017c005015a03bc15682f501ba024c113802f07f2097200cc493077e07ea005c00f08da00d400282fd0032011400588e30f66229c42a881b030630842638bcf0352029c37b808301e1002e022865d000a19c40b088930f3e212c45988110b621a2c2d781ef08822204005839a801f00d4002800f009b175c024805f023e28cc26286fa801f1974002804d1826003c02280610fb22154437881b14962e7435e40618cba15ec60989eb098a26345c987c3107a200c5ce80c8801f013401a80890c4602141498061025a021c1fc800f01e601c42fd82b100fe05da030c0ef055a0374131801d0ba611ca026c0350032011402687b30fb2229c42a88bb1036) (ReplayFast.packedGroup 6 0x7bc2f4870a809702a44ce81190fb100b600688bb02c210ea003c027000a238c71088930f3e012c081802d000d00de01b8000809f22ec4458795020500ce00086650c2217cc2208cf30c760a6c2f785dd054200cc478404b804e0004025800d0af6001447188b31126212c4088b030046048c34e833f067a185c25c84c91b66210a025c00511c6037c4718e21004227aa01bce21018d00a600085930c22037c17488bb10aa33cc12982b704a20b2a010c0ef03d201740a586dc801b009c006401d98160dba007c0010b2629b41b68a6a801b00dc01087d90052003c0068627000a238c5cb886f069610dc4768019103604045dc828110a90066313886f069610dc47687d90416298c42a400d8002003c01087d9005218445cb886f001a206c3588bb905010036000800f0042164c5cb86110cbe229c102800d064e393421a82cd043e3492006c001001a0814437800f0f6600a400c82ad041603bc02788551092011c2eb808104c6007403f404788320baa01bc0290321008601b8005001e2bf400dc32b1236006c166884b05720bbc0108864806f00dc58b800e806f0014014800f09a60cac00d82cd12360ae4425802f84162192014c029005e00da020c44d000100be01780410002197c2098001078e1ecc0078855000a238c26380471036166c0f18c21036e06a46588462808f003c42a82b71c060392020c02f000a000432f800f0082104c23683c7008e388419580010cbe166c19284cd0d1e2764323804b1a6e212a025c00103c6288416f857707fa056c1dc83430e461cc2023c13b1021010600784cd065a0392017c02f005200de476800f000a083a017c02900021f64453800f005e0014471803700c60d445cb886f1502068a01bc147001d00be00787d9114e1ecc2368855000a02644714029800a003c09d8046801f03fc0c1802f005200dc0078ac1005f000401780410052003c1e380530f66229c3ec881b10de166c15c82cf036e06a402c804b08c6180c658840f080e28d2025c1a9036e130c02581e90e4e0464089826d0e52038c4a44059800211a423284c30c05014e02083c7098a316c5c9898d10061e1c5368a0513720dcc0db81a91982012a020c00d055a03bc177822703ea07a2017c029001e00bc560886f1cce1d1c166402f800200a4007802f006a215440d809510dd00d6000865f098a399c62c8c5b131a20f43e18013100500be15680ef003200bc3ec8035023e30cc131823d03d100d600084a110de215445387b301de0ab410280350b26361442480410002098c13582390ada01dc05083530a4e005a01ac001094221bc42a88a70f6603bc00682050b26361442480350083175c20c894709e61c2a01ac0010802098c020824b0ada0e0c146801712a6148c476402f8002197c1e384c518b6263401a857b107a09b454b891b0a6e32d45028bcf06e613b46448347173e0232014c02f001e0f1c029812715821ecc45387d9103600042cd802880a700bc007800100a61ecc45387d910aa246c4bf8bcf049e095c2c98849128d014e2628c5b0af6040a018c15b11ad00be0078031049a00bc08f80428063000400783c700621ecc3ec88550dae0adc027881b0d620b3c0db81a90c2621245ce8066809f000400682ad01de17e436e8203045227fc0348a3b0f0100c6007802f898a2b84021400f800a238c4f58005001e238c3cf8893020600b61a2824d014d003e47189eb10961e7c44988e30f9e040c17e8013001e204200ec4df13fd0066077800d0092016a009c0010cbe166c525809103c6008c5818105058609f40ad842f0d922484029871b042a110c30b8342801f000400682ad01de1bbc0978317040627fa004c00103ae04340d14001804e0002001cd551015000600180090002003c08b80030012000400782be8003000403780c4801f00242de800280130014007887d110e2bf40078009002621dc00c802f00c2201200cc005001e004c43b8ab510f9004e00480030112004c00c8530802301cc0084019801e001443e888700060afc0fc80851add003e0048003001e1f6400e8019000a238c16a808900ea004c40d8a0f098e30840898a5b193a06a4134401d801e000c00487d9003a006600c8130805306cc0d88030803b02240f480138b0610ca007c003001e007400c8070801f000c004801301fe00140148ac1001d00a60028581003200b4262898d005100b600280191022048470d8d13009d004e001800906a2004c07f8075000a13142c0898d0052040c280877a80530484049401381fe00144f5824d010d00260028013001221f45b688868013004c00480030052006401681310149013651e881a805b2db400c804c8053004c0048003003a00a4015cb9710dd00a61a282fd000a238c05280751036229c3d980890cba0b545dc8b9d0bee105c01481d903fa18a4311809711da0ed4228802d12a6396456180e70a262ffc1c18cf70056192c33c82cf1bc61e82015c6a116c624e42eb829d18320102014c089010a0f0c1128628803b01d4038401380120014001801310fa221c439878b055629c442c801d10ee01940fc80d3015a03bc0bc8531051202c436e401d8006001443e87c50cba29c425e86710f1621cc16a801d100a16b46308b9d00523074015804582c61032014c65d097a15cc54a8a4302ba044a00ec003000a)) (q (ReplayFast.packedGroup 6 0xaac00940098006002c0048027110e29c442c818900d9002600180010b26197c3e288730016001443e8009178e24242638a57179e044c04585e30a6d0026001800d0022000c0048013804e221a008c0030016001443e8027001f000c0778887098a2ecc5028e190bae01b403b82af04d5003601382be8017000c0058007800a21f457e80068017002c06f8007804e001a005c0030002001443e8027110e19c463085930c221e2c4398665097a29c40058805046601145b1400b8002000c0778205000a21f43e286110cca15cc538833110b2002c2fb8477172201f436e85308017000c00086650c2215cc60e8a710b261e2c644800b14f202f449c400b8002000c3c586710cca18442c98b5f0c02143c3458b57067a011c2ed8b8b12361a2429d4009800621cc3c58102800f221c001c0030322001c0018009014a002c0e1800d004e04c2005c0090016003c21a8010801f002c0018009000e189c0138b9700320452004c003000e003c0e180010b260034001800700160cac67c83ab00722bf400d86a30012005c009811d002a1e8a00bc00106561ef440380171025003e000800d0006001c01c800b06562bf41d58cf900361a8c007801d15921f0200ec00106562b24420884d002f0b34550865101f9003e5648844800f001c0018190800f003c0018007014a00340138e10800f0004007859b001a004c0038015023a002a00ac001007a00fc12f8794800f00340078013000603fc19580068027043c3e3400f80060644007800300260054013881a802b000430880a5002a009c000800d1176215417787ac802b000400680ed199201ea009c0df00020034007865f004e18442c98b5f0026206c405877b0f7a15cc1db8cfb19921664722857901da03ac2a5827b03d60bac37e85eb0e69004e000800d001e197c00180270b26184400980a511760edc664819f0af20384076833103b2326c42a40138002003c00680030c2203fc195891b0026000400682ef04161eb45cb885e8027000442284270b31003e0018191001d00460138854800f000433886110cbe15cc5e984c119f20eac003400f8002164c308865f000600440078327059a246c325864f16ae17541fe8b5f05a606f410d400f804e001400085930c22197c5af80df11c6174400e800f0c022d5c251815f0a2a135c3a287528023009c005801100e2206a008c0010016000c01385930c22197c006800516be00443d988bb0fb2238c5cb886f0416215415b8849008e314400986490cf62ffc03c4013800218443008b5717f60cf409b40118ce20cac48d868f09a6212c5cb802e8017000c07f400782be0d62001c0270006002c00382f1030601040158325023500264458795023a202a003c001001600342ca8007005a00cc01a87d90ee60472003c001001a165400580150006001c0048011002609943ec40138002164c220803b1c16040c40d4011801204a404180bf14e20132004c00d1176013c21d800106a2003412681a30bee18240048011020d002e000800d004a000c00381d28007009c003800d0016005c2bd80210026060c00085950af6164c19584cd023a007c67c8d131516000c04f88010c8e0d1c188401380022154358881b0c26004c00040218002003445d888b108a202c3e4811d004602540828b030c26217c0ad88d7014601b200bc00d002e060c0008441018e133429d4017801a22ec42285cd001a03bc1568183064a0cac266885f0d22175c014400b8002001c006857b0b2a008401b8441006200d400b800a806b28f4016403180021f043de8ceb0027078c04a81051606015c018400b8002164c2bd800d0b2a008401b800b10aa1ac440d861303c6041452580910f69002e000800d0b2a15ec021834b006a0124009800a80870004220857b001a012c3b18ce9109a010c01a8049800a212a021c0010b26010c2eb804900be18d40298bba809700040068595002629c40c64037801a22ec3e588450026202a010c001001a164c2ca857b006e008402784410536005c3ec87c1065217b400f8cf91a26145c0f78842802f000400685950af6040c42a83e510de0d2c000800d0b26165402884410536338425b8503068e146400b87570c161b9415082e8806f0004012cb33018d008601b80210fb2012c2eb8b450049012e05f80550f8500860e2800108820ab4077800d0b2616542bd802110aa0144476804b0bae047c31a80538a4605f2025c00104d6098c03b807d0ada005c29185290efe30ca010c57b009600845aa404b8002110415680ef001a164c2ca8a7100a2014c433804b000209ac131807700fa15b400b85230a521dfc5c14053800211042c980550097175c31a860b0b42338201bc00d117629c4010885e80672ccc45d402d9666206a009c001012a004a014c26304762412003c0270002001c332800d005218442c98b5f005a0c8c3d988bb03e600cc42a402d80021994308859316be0774014800d005a1ecc45d8159088218ec01b86b11036064c68d8ceb054602e44374037801a00dc0c1402d805238840c140298002003430885930052013c12982e919e609441694029800e00a40ee8053005a012c02687d880a70034177803706c1012e2628161131a020a014c001000e00343088593005215ec01684410c76012c02c823300a5016642a84c502c22c32029c0010cca) (q (ReplayFast.packedGroup 2 0x21cc443800105560012000c0030002221c1028003000e00140b981e48003081400080050006221c57e800e8003001400080070006221c32f84ed098a1e2c4398d890c221a2c15a8573114a0cf46fc400b8006001c6b481e480130014001817e800b0014001887c800f000c00380030f1621cc002887d0012) (ReplayFast.packedGroup 1 0x138003000a001c00088050f1621cc443800b0431001e00080270011000601380030f16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477452 : (runProg 6 (evenMask 217) (s2477452,get4 s2477452 0) p2477452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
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
  intro h10 h26 h28 h32 h44 h56 h58 h60 h64 h80 h94 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477452 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,Z966,(R u101 Z1901 101),Z2797⟩,⟨⟨(R u7 Z304 7),(R Z4072 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1151 u151 151),(R (R Z2219 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,Z1451,Z2381,Z3505⟩,⟨(R u80 Z795 80),(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3902⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1011,(R u101 Z1940 101),Z2847⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4092,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1198 56),Z2276,(R (R Z3233 u64 64) u191 191)⟩,⟨Z596,Z1508,Z2415,Z3611⟩,⟨(R u65 Z843 65),Z1752,(R u56 Z2659 56),Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1056,(R u56 Z2028 56),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1250 57),Z2339,(R (R Z3315 u120 120) u124 124)⟩,⟨Z652,(R Z1574 u32 32),Z2482,Z3691⟩,⟨(R u26 Z884 26),Z1813,Z2700,Z3943⟩⟩,⟨⟨⟨Z179,Z4054,Z179,Z179⟩,(R Z1123 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z493,Z4135,Z493,Z493⟩,(R (R Z1366 u28 28) u155 155),Z2362,Z3384⟩,⟨(R (R Z728 u16 16) u143 143),Z1597,(R u122 Z2578 122),Z3810⟩,⟨Z924,Z1869,Z2760,Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,(R u37 Z1907 37),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z314 7),(R Z4078 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),Z2250,Z3178⟩,⟨Z538,(R Z1472 u157 157),Z2386,Z3524⟩,⟨(R u80 Z799 80),Z1725,Z2647,Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,(R u37 (R u7 Z1962 7) 37),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z340 7),Z4100,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R u37 Z2291 37),Z3257⟩,⟨(R Z623 u5 5),(R u26 Z1518 26),Z2427,Z3635⟩,⟨(R u26 Z866 26),Z1757,Z2663,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1074 u69 69),Z2033,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z424 65),Z4119,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u26 Z1293 26),Z2343,Z3319⟩,⟨(R u80 Z679 80),Z1582,(R u57 Z2499 57),Z3742⟩,⟨Z897,Z1822,(R u37 Z2714 37),Z3947⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,(R Z1127 u94 94),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,(R (R Z1391 u89 89) u123 123),Z2368,Z3424⟩,⟨(R u80 (R u71 Z740 71) 80),Z1605,(R u122 Z2587 122),Z3823⟩,⟨Z935,(R u37 Z1875 37),(R u56 Z2766 56),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z993 u148 148),(R u37 Z1913 37),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),Z2256,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z568 u10 10) u16 16) u44 44) u140 140),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2394,Z3598⟩,⟨(R u80 Z803 80),Z1729,Z2651,Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z361 71),Z4104,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1222,(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨Z631,Z1553,Z2435,Z3651⟩,⟨(R u26 Z875 26),Z1761,(R u60 Z2667 60),Z3930⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,Z1089,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z473,Z4123,Z473,Z473⟩,(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),Z2347,Z3324⟩,⟨(R u80 Z693 80),Z1586,Z2548,Z3750⟩,⟨Z909,(R (R Z1842 u44 44) u164 164),(R u101 Z2736 101),Z3952⟩⟩,⟨⟨⟨Z189,Z4064,Z189,Z189⟩,(R u7 Z1137 7),Z2188,(R u57 Z3106 57)⟩,⟨⟨Z509,Z4147,Z509,Z509⟩,Z1426,Z2372,Z3441⟩,⟨(R u71 Z749 71),Z1650,Z2613,Z3868⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z2770,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,(R u101 Z1935 101),Z2821⟩,⟨⟨(R u71 Z328 71),Z4088,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2267,(R (R Z3208 u94 94) u125 125)⟩,⟨(R (R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44) u140 140),(R (R Z1499 u89 89) u125 125),Z2408,Z3604⟩,⟨(R u1 Z823 1),Z1735,(R u60 Z2655 60),Z3918⟩⟩,⟨⟨⟨Z88,Z4015,Z88,Z88⟩,Z1050,Z2011,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4109,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u57 (R u26 Z1242 26) 57),Z2332,Z3300⟩,⟨Z641,Z1568,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3666⟩,⟨(R u26 Z879 26),Z1787,Z2689,Z3938⟩⟩,⟨⟨⟨Z161,(R Z4050 u32 32),Z161,Z161⟩,Z1103,(R u57 Z2080 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,(R (R Z1362 u28 28) u155 155),Z2354,Z3351⟩,⟨(R u7 Z720 7),Z1591,(R (R Z2562 u58 58) u178 178),Z3756⟩,⟨Z917,Z1865,(R u56 Z2754 56),Z3958⟩⟩,⟨⟨⟨Z289,(R Z4068 u32 32),Z289,Z289⟩,(R u7 Z1145 7),(R (R Z2195 u44 44) u171 171),(R u57 Z3116 57)⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R (R Z1444 u90 90) u124 124),Z2376,Z3449⟩,⟨(R u80 Z788 80),(R u37 (R u1 Z1672 1) 37),(R Z2619 u179 179),Z3898⟩,⟨Z952,(R u101 Z1892 101),Z2784,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3983,(R u1 Z7 1),(R u1 Z7 1)⟩,Z969,(R u101 (R Z1904 u69 69) 101),Z2798⟩,⟨⟨(R u7 Z305 7),(R Z4073 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1158 71),(R (R Z2220 u105 105) u123 123),Z3158⟩,⟨⟨Z529,Z4167,Z529,Z529⟩,Z1457,Z2382,Z3506⟩,⟨(R u80 Z796 80),Z1712,(R (R Z2644 u113 113) u123 123),Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R u101 Z1941 101),Z2850⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,(R u56 Z1201 56),(R u37 Z2278 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z599,Z1509,Z2420,Z3612⟩,⟨(R u65 Z849 65),Z1753,(R u56 Z2660 56),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4037,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,Z2029,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z402 1),Z4116,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1251 57),Z2340,(R (R Z3316 u120 120) u124 124)⟩,⟨Z662,(R Z1577 u32 32),(R u57 Z2490 57),Z3701⟩,⟨Z887,Z1814,(R u37 Z2703 37),Z3944⟩⟩,⟨⟨⟨Z180,Z4055,Z180,Z180⟩,(R Z1124 u94 94),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z494,Z4138,Z494,Z494⟩,(R Z1388 u89 89),Z2365,Z3385⟩,⟨(R u80 (R u71 Z733 71) 80),Z1598,(R u122 Z2582 122),Z3811⟩,⟨Z926,Z1870,Z2762,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,Z976,(R u37 Z1908 37),Z2806⟩,⟨⟨(R u7 Z315 7),Z4079,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),Z2251,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z540,(R Z1473 u157 157),Z2388,Z3545⟩,⟨(R u80 Z800 80),Z1726,(R u56 Z2648 56),(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,(R u37 (R u7 Z1971 7) 37),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z341 7),Z4101,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1213,(R Z2299 u173 173),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z625 u5 5),(R u26 Z1519 26),Z2430,Z3641⟩,⟨Z868,Z1758,(R u60 (R u56 Z2664 56) 60),Z3927⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R Z1075 u69 69),Z2048,(R u57 Z2925 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4120,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2344,Z3321⟩,⟨(R u80 Z680 80),Z1583,(R u57 Z2503 57),Z3743⟩,⟨Z902,Z1830,(R u37 Z2716 37),Z3948⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,(R Z1128 u94 94),(R Z2165 u105 105),(R u57 Z3013 57)⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R Z1392 u123 123),Z2369,Z3425⟩,⟨(R u71 Z742 71),(R u80 Z1638 80),(R Z2590 u113 113),Z3825⟩,⟨Z938,(R u37 Z1879 37),(R u56 Z2767 56),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1932 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z320 71),Z4085,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),Z2258,(R u122 Z3195 122)⟩,⟨(R (R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44) u140 140),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2401,Z3601⟩,⟨(R u80 Z804 80),Z1730,(R u60 (R u56 Z2652 56) 60),Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R u56 Z2875 56)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4105,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1225,(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨Z632,Z1564,Z2437,Z3661⟩,⟨Z876,Z1763,Z2676,Z3935⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,Z1091,(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2348,Z3325⟩,⟨(R Z703 u94 94),Z1588,Z2551,Z3752⟩,⟨(R Z912 u90 90),(R (R Z1843 u44 44) u164 164),(R u101 Z2742 101),Z3953⟩⟩,⟨⟨⟨Z247,(R Z4065 u32 32),Z247,Z247⟩,(R u7 Z1139 7),(R (R Z2191 u44 44) u171 171),(R u57 Z3110 57)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,Z1428,Z2373,Z3443⟩,⟨(R u71 Z751 71),(R u80 Z1651 80),(R Z2615 u179 179),Z3895⟩,⟨Z947,(R u101 Z1889 101),Z2771,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3997,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R u101 Z1937 101),Z2824⟩,⟨⟨(R u71 Z330 71),Z4089,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1186 56),(R Z2270 u124 124),Z3211⟩,⟨(R u80 Z577 80),(R u26 Z1505 26),Z2409,Z3608⟩,⟨(R u1 Z827 1),Z1737,(R u60 Z2656 60),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,Z2022,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4112,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u57 (R u26 Z1244 26) 57),Z2333,Z3306⟩,⟨Z644,Z1569,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨Z880,Z1788,(R (R Z2694 u120 120) u124 124),Z3939⟩⟩,⟨⟨⟨Z162,Z4051,Z162,Z162⟩,Z1109,Z2086,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨(R Z489 u90 90),Z4132,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R Z1363 u28 28) u155 155),Z2358,Z3352⟩,⟨(R u7 Z722 7),Z1592,(R (R Z2563 u58 58) u178 178),Z3757⟩,⟨Z919,Z1866,(R u56 Z2755 56),Z3959⟩⟩,⟨⟨⟨Z290,(R Z4069 u32 32),Z290,Z290⟩,(R u7 Z1146 7),Z2214,(R u57 Z3117 57)⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R (R Z1446 u90 90) u124 124),Z2377,Z3488⟩,⟨(R u80 Z790 80),(R u37 (R u1 Z1677 1) 37),Z2630,Z3899⟩,⟨Z958,(R u101 Z1895 101),Z2786,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3984 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,Z1905,Z2799⟩,⟨⟨(R u7 Z306 7),(R Z4074 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),(R Z2221 u123 123),Z3166⟩,⟨Z531,(R Z1469 u157 157),Z2383,Z3519⟩,⟨(R u80 Z797 80),Z1723,(R Z2645 u123 123),Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1017,Z1957,(R Z2853 u120 120)⟩,⟨⟨(R u7 Z335 7),Z4094,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1203 u32 32),(R u37 Z2281 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z620 u5 5),Z1510,Z2421,Z3613⟩,⟨(R (R Z859 u89 89) u113 113),Z1754,(R u60 Z2661 60),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,(R u56 Z2030 56),(R u57 Z2922 57)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4117,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u57 Z1253 57),Z2341,Z3317⟩,⟨(R (R (R Z674 u10 10) u16 16) u142 142),Z1580,(R u57 Z2493 57),Z3703⟩,⟨Z891,Z1817,(R u37 Z2706 37),(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,Z1125,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,(R (R Z1389 u89 89) u123 123),Z2366,Z3386⟩,⟨(R u80 (R u71 Z736 71) 80),Z1600,(R u122 Z2584 122),Z3817⟩,⟨Z928,(R u37 Z1873 37),(R u56 Z2764 56),(R Z3965 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u37 Z1910 37),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),Z2253,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z541,Z1487,Z2389,Z3546⟩,⟨(R u80 Z801 80),Z1727,(R u60 Z2649 60),(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,(R u37 (R u7 Z1973 7) 37),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z344 7),Z4102,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1219,(R u101 Z2304 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z626,Z1520,Z2432,Z3644⟩,⟨(R u26 Z869 26),Z1759,(R u60 (R u56 Z2665 56) 60),Z3928⟩⟩,⟨⟨⟨Z153,Z4042,Z153,Z153⟩,Z1076,Z2055,(R u57 Z2926 57)⟩,⟨⟨Z467,Z4121,Z467,Z467⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2345,Z3322⟩,⟨(R u80 Z682 80),Z1584,Z2511,Z3745⟩,⟨Z903,Z1831,(R Z2722 u181 181),Z3950⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,Z1129,Z2170,(R u57 Z3014 57)⟩,⟨⟨Z503,Z4145,Z503,Z503⟩,(R (R Z1393 u89 89) u123 123),Z2370,Z3427⟩,⟨(R u71 Z745 71),Z1641,Z2594,Z3854⟩,⟨Z940,(R u37 Z1880 37),(R u56 Z2768 56),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1933 101),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z321 71),Z4086,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2260,Z3198⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R Z1497 u94 94) u125 125),Z2404,Z3602⟩,⟨(R u80 Z806 80),Z1732,(R u56 Z2653 56),Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4107,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R Z1233 u120 120),Z2329,Z3293⟩,⟨Z635,Z1565,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z877,Z1765,Z2677,Z3936⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,Z1093,(R u57 Z2074 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z479,Z4129,Z479,Z479⟩,Z1341,Z2349,Z3327⟩,⟨Z705,Z1589,Z2557,Z3753⟩,⟨(R Z914 u90 90),(R (R Z1844 u44 44) u164 164),(R (R Z2748 u113 113) u125 125),Z3954⟩⟩,⟨⟨⟨Z285,(R Z4066 u32 32),Z285,Z285⟩,(R u7 Z1141 7),(R (R Z2193 u44 44) u171 171),(R u57 Z3111 57)⟩,⟨⟨Z514,Z4151,Z514,Z514⟩,Z1437,Z2374,Z3445⟩,⟨(R u80 Z785 80),(R Z1654 u94 94),(R Z2616 u179 179),Z3896⟩,⟨Z948,(R u101 Z1890 101),Z2773,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,(R u101 Z1938 101),Z2832⟩,⟨⟨(R u71 Z331 71),Z4090,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1189 56),(R Z2272 u124 124),Z3231⟩,⟨(R u80 Z579 80),(R u26 Z1506 26),Z2411,Z3609⟩,⟨(R Z833 u145 145),Z1750,Z2657,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1053,(R u56 Z2023 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z370 71),Z4113,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2335,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z647 u69 69),Z1571,(R u80 Z2465 80),Z3670⟩,⟨(R u26 Z881 26),Z1791,(R (R Z2695 u120 120) u124 124),Z3940⟩⟩,⟨⟨⟨Z163,Z4052,Z163,Z163⟩,Z1112,Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z490 u90 90),Z4133,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1364 u28 28) u155 155),Z2359,Z3359⟩,⟨(R u7 Z723 7),Z1594,(R (R Z2565 u58 58) u178 178),Z3769⟩,⟨Z921,Z1867,(R u56 Z2757 56),Z3960⟩⟩,⟨⟨⟨Z293,(R Z4070 u32 32),Z293,Z293⟩,(R u7 Z1148 7),(R (R Z2217 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z523,Z4157,Z523,Z523⟩,Z1447,Z2378,Z3500⟩,⟨(R u80 Z791 80),(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3900⟩,⟨Z961,(R u101 Z1896 101),Z2788,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3985,(R u1 Z16 1),(R u1 Z16 1)⟩,Z971,(R u37 Z1906 37),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z311 7),(R Z4077 u32 32),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1163 71),(R (R Z2222 u105 105) u123 123),Z3168⟩,⟨Z535,(R Z1470 u157 157),Z2385,Z3521⟩,⟨(R u80 Z798 80),Z1724,(R (R Z2646 u113 113) u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1018,Z1958,(R Z2855 u120 120)⟩,⟨⟨(R u7 Z338 7),Z4099,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1209,(R u37 Z2287 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z621 u5 5),(R u26 Z1517 26),Z2424,Z3632⟩,⟨Z864,Z1756,(R u60 Z2662 60),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u56 Z2031 56),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),Z4118,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1254 57),Z2342,Z3318⟩,⟨(R (R (R Z678 u10 10) u16 16) u142 142),Z1581,(R u57 Z2497 57),Z3706⟩,⟨Z894,Z1818,(R u37 Z2712 37),Z3946⟩⟩,⟨⟨⟨Z182,Z4057,Z182,Z182⟩,(R Z1126 u94 94),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R (R Z1390 u89 89) u123 123),Z2367,Z3390⟩,⟨(R u80 (R u71 Z739 71) 80),Z1604,(R u122 Z2585 122),Z3821⟩,⟨Z932,(R u37 Z1874 37),(R u56 Z2765 56),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1911 37),(R u56 Z2808 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4082,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),Z2254,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z546,(R (R Z1494 u89 89) u94 94),Z2392,Z3551⟩,⟨(R u80 Z802 80),Z1728,Z2650,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R u37 (R u7 Z1974 7) 37),(R u56 Z2863 56)⟩,⟨⟨(R (R Z360 u16 16) u136 136),Z4103,(R (R Z360 u16 16) u136 136),(R (R Z360 u16 16) u136 136)⟩,Z1220,(R u101 Z2311 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z628,(R Z1524 u32 32),Z2433,Z3645⟩,⟨(R u26 Z873 26),Z1760,(R u56 Z2666 56),Z3929⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,Z1087,(R Z2061 u120 120),(R u57 Z2927 57)⟩,⟨⟨Z470,Z4122,Z470,Z470⟩,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2346,Z3323⟩,⟨Z687,Z1585,Z2541,Z3746⟩,⟨Z906,(R (R Z1839 u44 44) u164 164),(R u101 Z2729 101),Z3951⟩⟩,⟨⟨⟨Z187,Z4063,Z187,Z187⟩,(R u7 Z1135 7),Z2185,(R u57 Z3015 57)⟩,⟨⟨Z505,Z4146,Z505,Z505⟩,Z1425,Z2371,Z3430⟩,⟨(R u71 Z746 71),(R u80 Z1649 80),Z2606,Z3866⟩,⟨Z943,(R u37 Z1882 37),(R u56 Z2769 56),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1934 101),Z2817⟩,⟨⟨(R u71 Z327 71),Z4087,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,Z2264,(R u122 Z3201 122)⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2406,Z3603⟩,⟨(R u1 Z814 1),Z1734,(R u56 Z2654 56),Z3916⟩⟩,⟨⟨⟨Z87,Z4012,Z87,Z87⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),Z4108,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2330,Z3294⟩,⟨Z637,Z1566,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3665⟩,⟨(R u26 Z878 26),Z1773,Z2683,Z3937⟩⟩,⟨⟨⟨Z160,Z4049,Z160,Z160⟩,Z1094,(R u57 Z2076 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z481,Z4130,Z481,Z481⟩,Z1358,Z2353,Z3328⟩,⟨(R u7 Z716 7),Z1590,Z2560,Z3754⟩,⟨(R Z916 u90 90),Z1848,Z2753,Z3955⟩⟩,⟨⟨⟨Z287,(R Z4067 u32 32),Z287,Z287⟩,(R u7 Z1143 7),(R (R Z2194 u44 44) u171 171),(R u57 Z3112 57)⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,(R (R Z1443 u90 90) u124 124),Z2375,Z3446⟩,⟨(R u80 Z787 80),(R u37 (R u1 Z1666 1) 37),(R Z2618 u179 179),Z3897⟩,⟨Z950,(R u101 Z1891 101),Z2778,Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z4000,Z35,Z35⟩,Z1009,(R u101 Z1939 101),Z2843⟩,⟨⟨(R u71 Z332 71),Z4091,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1195 56),(R Z2275 u124 124),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u80 Z590 80),(R u26 Z1507 26),Z2414,Z3610⟩,⟨(R u65 Z840 65),Z1751,(R u60 (R u56 Z2658 56) 60),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4035 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u56 Z2025 56),(R u57 Z2919 57)⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,(R u57 Z1248 57),Z2336,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z649 u69 69),Z1572,(R u80 Z2480 80),Z3690⟩,⟨(R u26 Z882 26),Z1799,(R (R Z2698 u120 120) u124 124),Z3941⟩⟩,⟨⟨⟨Z164,Z4053,Z164,Z164⟩,Z1121,Z2122,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z492 u90 90),Z4134,(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R Z1365 u28 28) u155 155),Z2361,Z3382⟩,⟨(R u7 Z725 7),Z1595,(R (R Z2567 u58 58) u178 178),Z3774⟩,⟨Z922,Z1868,Z2758,Z3961⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4071 u32 32),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1149 7),(R Z2218 u105 105),(R u57 Z3123 57)⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1449,Z2380,Z3501⟩,⟨(R u80 Z794 80),(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3901⟩,⟨Z964,(R u101 Z1898 101),Z2796,Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477452 ok2477452)
