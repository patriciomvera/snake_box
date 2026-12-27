import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (lf 12013838499) (lf 17248559281) (lf 486445941139456068)) (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 468400752277356552) (lf 13758931085) (lf 7315693613)) (node (node (lf 30238247673875) (lf 12214460470) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 9076798002144061571270) (lf 2056403)) (node (node (lf 10537312397) (lf 125358687682646) (lf 10537312397) (lf 10537312397)) (lf 12819325099) (lf 121510330736797) (lf 140204310257855))) (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 11953940565911115702276) (lf 61029808136231)) (node (node (lf 3288604689) (lf 15436316774) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 12396576851988690042896) (lf 16040943847)) (node (node (lf 118209782161559) (lf 125356808634426) (lf 118209782161559) (lf 118209782161559)) (lf 11879653521) (lf 5973401625) (lf 8523800663)) (node (lf 10805829783) (lf 1564735) (lf 140202833862871) (lf 3227907))) (node (node (node (lf 1122439) (lf 1278087) (lf 1122439) (lf 1122439)) (lf 8412490009117514285188) (lf 3837319124235667931144) (lf 57731273498697)) (node (node (lf 3422740499) (lf 139649252048936) (lf 3422740499) (lf 3422740499)) (lf 59926672416805) (lf 14698602707) (lf 17248936113)) (node (node (lf 88520954929301) (lf 14228676692) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 119311374647448) (lf 8523833451)) (node (lf 53330676293649) (lf 69823216672799) (lf 123710025212113) (lf 3178773))) (node (node (node (lf 92919001325701) (lf 17046757502) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 1925315) (lf 7315742819)) (node (node (lf 117108257235091) (lf 12483723322) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 121510330671253) (lf 1007699)) (node (node (lf 1270064574955216914) (lf 14362001487) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 100617327796375) (lf 16846119067) (lf 884828)) (node (lf 106113677861009) (lf 140200551866543) (lf 6913040483) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 1728707) (lf 130307497681093)) (node (node (lf 1302673) (lf 1474716) (lf 1302673) (lf 1302673)) (lf 97318121824393) (lf 663631) (lf 15906726061)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 11215841098488869093392) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 8117288054694580748428) (lf 126458870415456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953542813) (lf 69825498701915) (lf 9445881521099733975230))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 1026932878448541828) (lf 4353927054535982366758)) (node (node (lf 10805715081) (lf 100066832859176) (lf 10805715081) (lf 10805715081)) (lf 129204227498147) (lf 15101206673) (lf 17114718383)) (node (node (lf 6715326495144419672198) (lf 12885491776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 5973385289) (lf 7986667575)) (node (lf 12819095707) (lf 69823350956091) (lf 140202699579551) (lf 3326211))) (node (node (node (lf 1122313) (lf 12214919222) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 745549) (lf 57731273269289)) (node (node (lf 10403111059) (lf 105564659515436) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 1744981) (lf 17248886993)) (node (node (lf 119307817394327) (lf 15436636262) (lf 119307817394327) (lf 119307817394327)) (lf 1098977826827436180) (lf 6241869907) (lf 8255135803)) (node (lf 88521357631641) (lf 106115691405495) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 756688309476966532) (lf 12080840728) (lf 756688309476966532) (lf 756688309476966532)) (lf 127005875298467) (lf 5436448837) (lf 7449960491)) (node (node (lf 86321931657349) (lf 1474639) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 9002984002601856041108) (lf 679987)) (node (node (lf 102814874558611) (lf 15301640271) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 6510321755) (lf 572024230805094494)) (node (lf 8265006124671624773776) (lf 7084410014100092207262) (lf 6913024035) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 55530505183301) (lf 9003074085041039229092)) (node (node (lf 1433735) (lf 1597596) (lf 1433735) (lf 1433735)) (lf 128104447385737) (lf 1712335) (lf 15906480301)) (node (node (lf 10256777031044749778962) (lf 105565599039546) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751783081) (lf 48934106603593) (lf 16443416757)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 12953493677) (lf 69825364451415) (lf 17249067233))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 1468229558850879559) (lf 9076870068535266394310)) (node (node (lf 14027071633) (lf 11274879016) (lf 14027071633) (lf 14027071633)) (lf 837765199746654370) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 53332287234073) (lf 16577781975)) (node (lf 14966841503) (lf 69823350956079) (lf 1843297) (lf 3178765))) (node (node (node (lf 40133852274697) (lf 1105992) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 1486246157188972620) (lf 7047028777)) (node (node (lf 1220629) (lf 13892943916) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 414379549934633028) (lf 1153052362329948336)) (node (node (lf 119307817394313) (lf 14227767368) (lf 119307817394313) (lf 119307817394313)) (lf 30239992635415) (lf 8255168603) (lf 16846250171)) (node (lf 123705863954585) (lf 106115691372719) (lf 123709622460577) (lf 3244315))) (node (node (node (lf 112709673787525) (lf 13087473688) (lf 112709673787525) (lf 112709673787525)) (lf 8486322024707362447494) (lf 7315497029) (lf 15772442795)) (node (node (lf 117108257235077) (lf 15033860192) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 52232641372183) (lf 2007267)) (node (node (lf 120407194820755) (lf 17046683727) (lf 120407194820755) (lf 120407194820755)) (lf 1107989974220062870) (lf 6241820749) (lf 572022031244836926)) (node (lf 3422855203) (lf 4362584112) (lf 15369789603) (lf 3260721)))) (node (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (lf 55528088969221) (lf 55531042086981) (lf 9003074085041038983332)) (node (node (lf 1187857) (lf 14228357204) (lf 1187857) (lf 1187857)) (lf 1044928033423917192) (lf 1712209) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 13893058618) (lf 100615582834835) (lf 100615582834835)) (lf 11879686313) (lf 6510288983) (lf 974951)) (node (lf 4228112407) (lf 864793395117523100) (lf 105785658223678075989245982) (lf 141304291655872))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 44535120453701) (lf 9076870068535266164902)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 12470404365078758055954) (lf 16040960177)) (node (node (lf 396334361072549908) (lf 139650862661696) (lf 396334361072549908) (lf 396334361072549908)) (lf 12148170899) (lf 119311441764505) (lf 1040507)) (node (lf 53330676293663) (lf 69823216705591) (lf 436900847076180048) (lf 3244303))) (node (node (node (lf 9740205143287027277828) (lf 14362402902) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109426215) (lf 1925325) (lf 15638241449)) (node (node (lf 1243039678052057092) (lf 125355869110316) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 3154468903) (lf 119311307530437) (lf 974947)) (node (node (lf 972861642219094152) (lf 15435874376) (lf 972861642219094152) (lf 972861642219094152)) (lf 531458844581576726) (lf 14967070931) (lf 8188166236)) (node (lf 123705863938201) (lf 140200686117023) (lf 9445746397716005126304) (lf 3211553))) (node (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (lf 216195324652584968) (lf 14832771277) (lf 7315742821)) (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 4353854988144777674774) (lf 2023651)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (lf 549473243359494186) (lf 121510733455517) (lf 140204578824415)) (node (lf 6644129827) (lf 12953575601) (lf 8634112179769926238370) (lf 3309887))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (lf 15235063971) (lf 1153027620231053472) (lf 486445941139456036)) (node (node (lf 647215) (lf 139648178307096) (lf 647215) (lf 647215)) (lf 97318121824421) (lf 15906611405) (lf 7315497005)) (node (node (lf 47830433718291) (lf 13893025846) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 121506572181645) (lf 126458199326806) (lf 121506572181645) (lf 121506572181645)) (lf 16845889723) (lf 1008927827197264028) (lf 140203773386943))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (lf 125905424130211) (lf 125908377247941) (lf 4353927054535982596166)) (node (node (lf 5436088337) (lf 17046929534) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318601250) (lf 12396644407632502292496) (lf 17114718443)) (node (node (lf 100615985488019) (lf 126456320278586) (lf 100615985488019) (lf 100615985488019)) (lf 12953460881) (lf 53332287332425) (lf 8523800631)) (node (lf 12819112095) (lf 35738356244535) (lf 123710025162911) (lf 3252619))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 8412526040113556504708) (lf 3837319128084159971336) (lf 57731273498665)) (node (node (lf 5570224147) (lf 12081004588) (lf 5570224147) (lf 5570224147)) (lf 216197523944275980) (lf 14430134419) (lf 16040730801)) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (lf 12550824083) (lf 123159866687640) (lf 8523833435)) (node (lf 10625612834976808763408) (lf 96111964126363120197550110) (lf 123710025212065) (lf 3227925))) (node (node (node (lf 92919001391241) (lf 10470227992) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 1925339) (lf 7315742763)) (node (node (lf 99516339626131) (lf 12886376512) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 9003002018649834406084) (lf 1007667)) (node (node (lf 1270064576834289691) (lf 14362992726) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 105015642742935) (lf 9224371956933029675162) (lf 2089087)) (node (lf 123705863905425) (lf 140200551866527) (lf 7181475939) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 1859779) (lf 125909316706469)) (node (node (lf 1433745) (lf 12215091254) (lf 1433745) (lf 1433745)) (lf 128104447402121) (lf 647239) (lf 130307900350637)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 11215908654132681342992) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 12550840493) (lf 69825498701911) (lf 9445881521099197104318))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 1630279) (lf 4353927053985891008550)) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 1008921229322190992) (lf 140203773485287)) (node (node (lf 7895918115861830975622) (lf 12885549120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 48933972287513) (lf 17114783975)) (node (lf 14966579355) (lf 35738356211759) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 12483354682) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 745551) (lf 7047258185)) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (lf 11611185293) (lf 51132995625029) (lf 1153052362330144976)) (node (node (lf 119307280507017) (lf 17047249022) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 8255152219) (lf 17114816747)) (node (lf 106113677910173) (lf 106115691405487) (lf 141302345474257) (lf 3277079))) (node (node (node (lf 1207006482650996740) (lf 100065759117336) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 127005875364007) (lf 6241787981) (lf 4501501009324950700074)) (node (node (lf 99516339658901) (lf 1695924) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 9003002017000365523092) (lf 549504032302579762)) (node (node (lf 120407060603027) (lf 15302516836) (lf 120407060603027) (lf 120407060603027)) (lf 1107989974220161190) (lf 6241869909) (lf 572024230805094462)) (node (lf 1335331) (lf 9371810785588751483038) (lf 13060772241828668530722) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (lf 55528357404707) (lf 55531042054213) (lf 8707908163813707907236)) (node (node (lf 1433759) (lf 1278024) (lf 1433759) (lf 1433759)) (lf 792726454291169416) (lf 1695943) (lf 130307497500845)) (node (node (lf 10256777044239291973655) (lf 13087752250) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 11879702697) (lf 5973401685) (lf 134705476960436)) (node (lf 6375612447) (lf 12953493661) (lf 69825364418591) (lf 17249067201))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 1468229559387799623) (lf 9076870068535266394278)) (node (node (lf 14027202705) (lf 11274936360) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 5704933395) (lf 16040960233)) (node (node (lf 13745439023113) (lf 123158187999296) (lf 13745439023113) (lf 13745439023113)) (lf 12282405043) (lf 6510288921) (lf 16577781943)) (node (lf 1318945) (lf 69823350956063) (lf 53332690051153) (lf 3326221))) (node (node (node (lf 40134926016521) (lf 1105999) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 1695949) (lf 15638257893)) (node (node (lf 46730922074131) (lf 116559775957036) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 414379549934632980) (lf 1153052362061512880)) (node (node (lf 720660063086346376) (lf 14362001480) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307581975) (lf 14967087323) (lf 16846119099)) (node (lf 123708011454623) (lf 106115691372703) (lf 9445746397716005191888) (lf 3277083))) (node (node (node (lf 95118293082253) (lf 10201137176) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 7315628109) (lf 16846250155)) (node (node (lf 117110136316053) (lf 15302295652) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 4353854988144777773126) (lf 2007251)) (node (node (lf 120409073868947) (lf 17047347326) (lf 120409073868947) (lf 120409073868947)) (lf 9076653868811560468630) (lf 12839366271999406669900) (lf 141304358985919)) (node (lf 2886000675) (lf 4362584096) (lf 15772475619) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3277149) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357404677) (lf 55531042021381) (lf 1892455)) (node (node (lf 2214731785) (lf 14362574934) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957384) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 118207768879251) (lf 116560715481146) (lf 118207768879251) (lf 118207768879251)) (lf 11879686289) (lf 53332287348761) (lf 974935)) (node (lf 6375596055) (lf 105565599989932) (lf 123710025195735) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 40136939708425) (lf 9076870067985174806694)) (node (node (lf 3422724115) (lf 123156577386536) (lf 3422724115) (lf 3422724115)) (lf 1417261) (lf 14430150867) (lf 17248936169)) (node (node (lf 396330512580509704) (lf 1597512) (lf 396330512580509704) (lf 396330512580509704)) (lf 12550856883) (lf 123709622509721) (lf 1007723)) (node (lf 35736342700049) (lf 69823216705583) (lf 436900847076180000) (lf 3260687))) (node (node (node (lf 9740205152083120300036) (lf 15033491552) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10847144912193109418018) (lf 1794255) (lf 128108541542568)) (node (node (lf 1243039678253408260) (lf 126455380754476) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 4228243499) (lf 121510330785989) (lf 974931)) (node (node (lf 972865490711134344) (lf 17046683720) (lf 972865490711134344) (lf 972865490711134344)) (lf 531454995955236886) (lf 16846151899) (lf 999532)) (node (lf 106113677893777) (lf 105015911309487) (lf 9445746397715736690848) (lf 3277089))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 468400752277372964) (lf 15906513101) (lf 59930565189677)) (node (node (lf 117110136283269) (lf 105565330604086) (lf 117110136283269) (lf 117110136283269)) (lf 26941189365801) (lf 122610110881991) (lf 2023635)) (node (node (lf 10805813403) (lf 126458065109076) (lf 10805813403) (lf 10805813403)) (lf 549473243359494170) (lf 123709890928845) (lf 140204578824383)) (node (lf 3615787041520735256611) (lf 12953575585) (lf 1876069) (lf 3350935))))) (node (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (lf 11476983971) (lf 1614019) (lf 468429893160960036)) (node (node (lf 1216014783430770704) (lf 11275567144) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 92919941079177) (lf 14832738445) (lf 13429720636300764741676)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 14832345237) (lf 139652339056726) (lf 14832345237) (lf 14832345237)) (lf 9224227823600260169882) (lf 1826911) (lf 9445881521099734106334))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 125908377182341) (lf 4353927054535982596134)) (node (node (lf 5436219409) (lf 94569274638376) (lf 5436219409) (lf 5436219409)) (lf 96218878664867) (lf 15101206733) (lf 17114718439)) (node (node (lf 118209782145171) (lf 139650460008506) (lf 118209782145171) (lf 118209782145171)) (lf 7084346957107568115856) (lf 6510288981) (lf 7986798679)) (node (lf 14966595743) (lf 35738356244527) (lf 140202833862815) (lf 3260675))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 3837319128084159954952) (lf 7047274569)) (node (node (lf 3025491222364862709779) (lf 100067101294636) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 486415151055323172) (lf 14698569875) (lf 17248919785)) (node (node (lf 119307280507029) (lf 15033983072) (lf 119307280507029) (lf 119307280507029)) (lf 12148056213) (lf 1794139) (lf 8523833403)) (node (lf 10625756950164884619280) (lf 96114251527134608856825886) (lf 123710025179345) (lf 3277077))) (node (node (node (lf 684626317392527492) (lf 92369177608216) (lf 684626317392527492) (lf 684626317392527492)) (lf 127005338443943) (lf 1053962173398220994) (lf 7449960547)) (node (node (lf 117108525670547) (lf 1597620) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 8117540287063797563540) (lf 811091)) (node (node (lf 87421711769747) (lf 15033172047) (lf 87421711769747) (lf 87421711769747)) (lf 135802505322663) (lf 1810525) (lf 69827243663455)) (node (lf 123708011454617) (lf 140200551833775) (lf 6778806307) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 1613893) (lf 128108474179749)) (node (node (lf 1695889) (lf 12483526714) (lf 1695889) (lf 1695889)) (lf 97318121808009) (lf 778319) (lf 15906676941)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 1777753) (lf 16443547861)) (node (node (lf 2214846491) (lf 126459138850916) (lf 2214846491) (lf 2214846491)) (lf 12550840477) (lf 53332690001951) (lf 9445881518900173848766))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 14026940553) (lf 105564391079976) (lf 14026940553) (lf 14026940553)) (lf 102816082649251) (lf 1728595) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 13893107776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405331) (lf 5973385241) (lf 17114783959)) (node (lf 12819095703) (lf 35738356211743) (lf 9371954918371161129118) (lf 3178761))) (node (node (node (lf 40134925950981) (lf 12886007872) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 876623) (lf 7047258153)) (node (node (lf 14161207443) (lf 11543314476) (lf 14161207443) (lf 14161207443)) (lf 8707655931444491223180) (lf 51132995624981) (lf 1153052362330144944)) (node (node (lf 88520954912905) (lf 647240) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 6241869851) (lf 17114816731)) (node (lf 123705863954589) (lf 106115691405471) (lf 141302345474209) (lf 3326231))) (node (node (node (lf 86321394720901) (lf 102264782405656) (lf 86321394720901) (lf 86321394720901)) (lf 6715398561535624495238) (lf 7315529805) (lf 15906726115)) (node (node (lf 117108525703317) (lf 14228553812) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 9003002018649834291348) (lf 2023669)) (node (node (lf 120409073885339) (lf 15435874383) (lf 120409073885339) (lf 120409073885339)) (lf 1107989974220161174) (lf 6510321749) (lf 572024230804963390)) (node (lf 2617548835) (lf 1581121) (lf 15504023779) (lf 3326251)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 46734143692805) (lf 9003056068993060733092)) (node (node (lf 1695919) (lf 1278031) (lf 1695919) (lf 1695919)) (lf 1044931881915957412) (lf 1827023) (lf 1067481769849749676)) (node (node (lf 10256777044239291965458) (lf 12482838586) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12953460911) (lf 48934106603545) (lf 2023543)) (node (lf 2080595991) (lf 12953428125) (lf 105784551419033653416149022) (lf 141304358772929))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 963883583311200390) (lf 8781695141208057757862)) (node (node (lf 7674638256168252833928) (lf 13892911144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064430763) (lf 6107619411) (lf 17248936173)) (node (node (lf 18143619768329) (lf 125357211287616) (lf 18143619768329) (lf 18143619768329)) (lf 12550840499) (lf 5973286937) (lf 16577650871)) (node (lf 35736342749209) (lf 34638576148527) (lf 53332690051105) (lf 3162383))) (node (node (node (lf 40134926082057) (lf 1695879) (lf 40134926082057) (lf 40134926082057)) (lf 10846928735012546469922) (lf 1679555) (lf 128108608659625)) (node (node (lf 46730922074117) (lf 117659287601196) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 396363501956268052) (lf 1153051262549885104)) (node (node (lf 7969714099905612644488) (lf 15033172040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253416822489110) (lf 14832853203) (lf 1144052309766652090)) (node (lf 88521223381137) (lf 140200686117047) (lf 8302034753247350751392) (lf 3326235))) (node (node (node (lf 112710479126669) (lf 10201194520) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 7315496973) (lf 9224444023324234498218)) (node (node (lf 99516339626117) (lf 15436513382) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 4353854988144777773078) (lf 2007219)) (node (node (lf 981871590655615122) (lf 117661971955796) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 123709890978005) (lf 141304358887615)) (node (lf 3422871587) (lf 35738289045536) (lf 15504007331) (lf 3211583)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (lf 10773348923200854310916) (lf 11953868503918762827780) (lf 61029808365639)) (node (node (lf 3288473609) (lf 15033663584) (lf 3288473609) (lf 3288473609)) (lf 1044931881915941000) (lf 53331750395921) (lf 13503516619794991923246)) (node (node (lf 100615985504407) (lf 117660227125306) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 5973401673) (lf 974903)) (node (lf 6375858207) (lf 105565599924380) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 57729259970569) (lf 1908841)) (node (node (lf 5570207763) (lf 125355600674856) (lf 5570207763) (lf 5570207763)) (lf 59926672416811) (lf 14698586323) (lf 16040927441)) (node (node (lf 396334361072549896) (lf 1597519) (lf 396334361072549896) (lf 396334361072549896)) (lf 12282388643) (lf 123709622493337) (lf 1007707)) (node (lf 53328528744465) (lf 69823216705567) (lf 436900846807679008) (lf 3293455))) (node (node (node (lf 84122371432581) (lf 15301927012) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 1925327) (lf 1925227)) (node (node (lf 86321931657363) (lf 139649520484396) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 117112149942421) (lf 974899)) (node (node (lf 972865490711117960) (lf 14227767375) (lf 972865490711117960) (lf 972865490711117960)) (lf 531458844581478422) (lf 14967070875) (lf 999516)) (node (lf 123705863938193) (lf 105015911309471) (lf 9445746396616225063072) (lf 3326241))) (node (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (lf 468396903785332744) (lf 14832738501) (lf 7315742765)) (node (node (lf 7822122132367603810436) (lf 13087719478) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416622125) (lf 122609976631495) (lf 2023603)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 549473243359428634) (lf 123709890928797) (lf 140204578693311)) (node (lf 11208532131) (lf 17248559295) (lf 59930162520101) (lf 3178821))))) (node (node (node (node (node (lf 141839281831940) (lf 3162443) (lf 141839281831940) (lf 141839281831940)) (lf 15235080355) (lf 1630403) (lf 486445941139210276)) (node (node (lf 1187975) (lf 11544002604) (lf 1187975) (lf 1187975)) (lf 128104447402149) (lf 1695823) (lf 15906726117)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 9076770979996205891734) (lf 1859763)) (node (node (lf 14832345229) (lf 125359358771296) (lf 14832345229) (lf 14832345229)) (lf 12953542837) (lf 53332690034775) (lf 9445881521099734106302))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 954875284410613892) (lf 4353900032388126785574)) (node (node (lf 9731940489) (lf 12080971816) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 14027432081) (lf 16040911023)) (node (node (lf 118209782210711) (lf 13087801408) (lf 118209782210711) (lf 118209782210711)) (lf 1466419) (lf 53332287332377) (lf 7986798647)) (node (lf 10671579287) (lf 35738356244511) (lf 140202699612375) (lf 3285391))) (node (node (node (lf 1630343) (lf 1474695) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 647245) (lf 7047274537)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 486415151055323148) (lf 8043744303020015894674) (lf 17248919729)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 16443154581) (lf 6376104027) (lf 8255266875)) (node (lf 10625756967207516225552) (lf 96114251522628260181950494) (lf 141302345490641) (lf 3211543))) (node (node (node (lf 756683911430455428) (lf 94568200896536) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005875314855) (lf 1679437) (lf 8255299691)) (node (node (lf 117110136283283) (lf 1474632) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 9003002018649834406036) (lf 811059)) (node (node (lf 102815008792731) (lf 15034081376) (lf 102815008792731) (lf 102815008792731)) (lf 135802505322647) (lf 53332555817045) (lf 69826438225983)) (node (lf 123708011454609) (lf 140200551833759) (lf 7181492323) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (lf 24741763391523) (lf 46734412161093) (lf 9003074085041039229124)) (node (node (lf 1302663) (lf 12886179904) (lf 1302663) (lf 1302663)) (lf 128104984289445) (lf 909391) (lf 15906676909)) (node (node (lf 10256632915856673923090) (lf 139650191573046) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879702701) (lf 53332287348821) (lf 16443547829)) (node (node (lf 2214846487) (lf 139653278580836) (lf 2214846487) (lf 2214846487)) (lf 12550774941) (lf 69825498701855) (lf 9408965512754617893054))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 1468220762757857351) (lf 135805726941351)) (node (node (lf 11879587985) (lf 13087604776) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 5839167571) (lf 140203773452463)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 6510288969) (lf 17114783927)) (node (lf 14966579351) (lf 69823350956087) (lf 9371950412022486253726) (lf 3227913))) (node (node (node (lf 22541666230281) (lf 1597575) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 876635) (lf 57731139051561)) (node (node (lf 7748434236364146507923) (lf 11543371820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 51132995510293) (lf 1071986469257216176)) (node (node (lf 119307280490633) (lf 1695816) (lf 119307280490633) (lf 119307280490633)) (lf 34638307680279) (lf 6376087635) (lf 17114816699)) (node (lf 106113677910169) (lf 140200686117051) (lf 141302345441489) (lf 3195163))) (node (node (node (lf 95117487743109) (lf 105563317338136) (lf 95117487743109) (lf 95117487743109)) (lf 8486285992611741450374) (lf 6241755205) (lf 16040943787)) (node (node (lf 99516071190661) (lf 14362771542) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 1761367) (lf 2056437)) (node (node (lf 102815008776339) (lf 15436734566) (lf 102815008776339) (lf 102815008776339)) (lf 1107986125593821334) (lf 6510321741) (lf 572024230268092478)) (node (lf 2885984291) (lf 35738356162593) (lf 15772459235) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 55530236715013) (lf 9003074083391570215076)) (node (node (lf 927837191354318982) (lf 1695900) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560081976655523119240) (lf 1958095) (lf 1957999)) (node (node (lf 87421443301523) (lf 12482895930) (lf 87421443301523) (lf 87421443301523)) (lf 97318390276241) (lf 53332287348809) (lf 1040503)) (node (lf 4228112411) (lf 12148121757) (lf 105785658228184424664121374) (lf 17248821441))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 1035941177349128326) (lf 9076843046387410583718)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 5839151123) (lf 16040960209)) (node (node (lf 18143619751945) (lf 126456722931776) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 123709622509781) (lf 2056315)) (node (lf 53328528793625) (lf 34638576148511) (lf 53332555735073) (lf 3211535))) (node (node (node (lf 9740061028098951421956) (lf 14228185172) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144907794660253730) (lf 1794253) (lf 15638257833)) (node (node (lf 1243006692703223812) (lf 123156845821996) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 7449485359) (lf 414379549934518292) (lf 1007735)) (node (node (lf 972865490711134356) (lf 15301640264) (lf 972865490711134356) (lf 972865490711134356)) (lf 531458844581576742) (lf 14832853147) (lf 8255283293)) (node (lf 106113677893785) (lf 140200686117039) (lf 9445746397716005191840) (lf 3178785))) (node (node (node (lf 918820095555379332) (lf 13892780056) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786647049) (lf 14027432133) (lf 1941613)) (node (node (lf 117108525670533) (lf 17047126142) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715651750) (lf 4353827965996922093590) (lf 2056439)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 279255615845777434) (lf 123709890977949) (lf 141304358756543)) (node (lf 6644097059) (lf 4362469408) (lf 15772442787) (lf 3277119)))) (node (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (lf 95119098552483) (lf 11953940561512800755716) (lf 56631493189671)) (node (node (lf 5435957257) (lf 15302099044) (lf 5435957257) (lf 5435957257)) (lf 32438613270563) (lf 53331750363153) (lf 13503584176538449985582)) (node (node (lf 118208171548823) (lf 123157785346106) (lf 118208171548823) (lf 118208171548823)) (lf 12953460905) (lf 48934106505241) (lf 8523800679)) (node (lf 10805829787) (lf 102266662387868) (lf 123710025195679) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 10201653272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 3837319128084159971396) (lf 7047274597)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 59926403964965) (lf 14295916691) (lf 16040927409)) (node (node (lf 396334361072533512) (lf 1695939) (lf 396334361072533512) (lf 396334361072533512)) (lf 12282388627) (lf 123159866687700) (lf 1007675)) (node (lf 53330676293657) (lf 69823216672815) (lf 436899747296051232) (lf 3326223))) (node (node (node (lf 92918464454789) (lf 15436144742) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 1794243) (lf 7449976939)) (node (node (lf 99516071190675) (lf 12215287862) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 119311307415701) (lf 1007715)) (node (node (lf 1269787) (lf 14228774996) (lf 1269787) (lf 1269787)) (lf 105015642841255) (lf 14698569883) (lf 8188166236)) (node (lf 123708011454621) (lf 140200551866551) (lf 1859683) (lf 3178789))) (node (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (lf 468400752277372936) (lf 15906480325) (lf 7315693645)) (node (node (lf 1237015) (lf 12214403126) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 122609976533143) (lf 2056419)) (node (node (lf 14832378013) (lf 123159664394326) (lf 14832378013) (lf 14832378013)) (lf 549471593488007194) (lf 123709890863261) (lf 140204310388927)) (node (lf 11476967587) (lf 141300197744817) (lf 59930162274341) (lf 3227973))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x264e28c852f12a5 0x264c4bf851d12a9 0x25d428c89769327 0x1464299887a932b) (w 0x13d43748358932f 0x4342c683ad1333 0x189437383569337 0x118400d499d849e)) (q (w 0x195c133829a88c3 0x884118801a933f 0x7740e680969343 0x1ed441d87ee9347) (w 0x2844d2c0850612 0x26a639f875a934f 0x1ea600387ab0f51 0x26ae25483210da5))) (q (q (w 0x9ca4d6c2f907e1 0x26be14d829d03fa 0x1d7a4d8c6770eb5 0x202a4d9c6770aca) (w 0x1c22887a11072 0x22404583e8936b 0x26e6260850a936f 0x1c3d0c7a30f41)) (q (w 0x1e7c41e87b68f47 0x17e24ddc007010a 0x2b436a49bd8406 0x26fe32c8321053a) (w 0x17844e0c2170c05 0x2716262870a9387 0x26fa4e3c4a90bb1 0x6fc1f949bf8466)))) (q (q (q (w 0x272e34786109393 0x18424cec7271339 0x26ba4e6c68f0472 0xf6418f809700c6) (w 0x1d6c15e83f0935f 0x93c1ab49cf86f2 0x274e102827293a3 0x275646683951125)) (q (w 0x1eae04287ab0f7d 0x15943b047bf900a 0x19644ab49d78cee 0x1894373835a93b3) (w 0xe3444949db8e4e 0x20ec3d649dd922a 0x277e042805b0f6a 0x278618f81cf0805))) (q (q (w 0x278e13d820d0c21 0x279617c86bf0d72 0x25624d7c3d5135d 0xe5c46649e78c8e) (w 0x27ae075889293d3 0x27b607084bf09cd 0x254a4f7c4bb0a01 0x15dc23249f18a42)) (q (w 0x93c31249f38afe 0x27de0d4856293eb 0x4a24fcc5850ed1 0x18ca4fdc1a70192) (w 0x141a4fec5ed0caa 0xebc1f849ff8976 0x280e2be84e69403 0x136638284d90c29))))) (q (q (q (q (w 0xdac1b781ad0255 0x281e41e8808940b 0x282604284510f6e 0x5d2505c3b90ed9) (w 0x27644584a0d8356 0x283e18f86cc93b3 0x1fae3e988330fd5 0x2846489884b0035)) (q (w 0x268649d88511341 0x6a509c4bf019d 0x257c04b4a1581c2 0x250400d4a1790ae) (w 0x286611588d89283 0x284a3f4c83d0fd1 0x20f43e74a1b81ce 0x287639685048f9f))) (q (q (w 0x144c50fc4af09a9 0x17c450a84e89443 0x139a50ac70d0e0a 0x7f41214a23897a) (w 0x25a121c29d0536 0x98c14d4a258622 0xf441b44a278622 0x28ae0d180969453)) (q (w 0xcf41b44a2d85ce 0x1bf41b84a2f84be 0x98c51483d11463 0xf361e680969453) (w 0x28ce1ea872f0f0d 0x28d62f0863f0c09 0x28de12f833d06dd 0x1d6a51cc73f0eb9)))) (q (q (q (w 0x28f639c8a3b8d02 0x25a51fc74f0709 0xf9c1b64a418d52 0x17b43074a438e5e) (w 0xc64117829c948b 0x29261318096948f 0x292e14d81fd0539 0x29361eb83d9012d)) (q (w 0x1d82527c70509cd 0xf6c1b44a518d02 0xf7c1b64a5384c6 0x295e2c5876c94ab) (w 0x135a1e5c3cb0799 0xee449c43cd8ada 0x1684396878894b3 0xf841f1809694b7))) (q (q (w 0x297e397836c94bb 0xdea530c2330691 0x1142531c3290746 0x17c43084a659012) (w 0x5a60b48a1294cf 0x218a534c73506d9 0x1b8c3ae4a6b8726 0x1c8c1dc835894db)) (q (w 0xbcc174829a94df 0x29ce36f860494e3 0x29d636e86e30ed9 0x1dbe3b886d70edd) (w 0x1dc6220809f087d 0x16b253bc4af09e9 0x180253cc1ab0aba 0x1d6a53dc65f0cca)))))) (q (q (q (q (q (w 0x17843014a7d8e72 0x1e74403845094ff 0x201c41d87fc8f3b 0xc5404b4a81883e) (w 0x10345104a838646 0x18c437f8786950b 0x1a941338632950f 0x2a2e07884e89513)) (q (w 0x2a3634385ef0c1d 0x1842547c313012d 0x6cc1f94a918446 0x2a5608e80969527) (w 0x2a5e35085f30c61 0x1c3411a84250c29 0x2a6e21184e29533 0x2a763dd88330fed))) (q (q (w 0x100a54fc085078e 0x9f2550c1e1063a 0x1d6a551c24f0c92 0xa52552c6030dbe) (w 0x1c9c4e84aa78caa 0x2aa6090836e93a3 0x185423f8031084d 0x2a6411a82990c22)) (q (w 0x17b432a8a909557 0x1d7c36f86029523 0x15429a813a955b 0x2ac60d38178955f) (w 0x2ace17582050571 0xd5a55ac24f0c4d 0x203255bc24b076a 0x206c3d3c4510f4e)))) (q (q (q (w 0x206e10a8280901b 0xdaa55cc4230c2d 0x51c1494abb84be 0x2af632a8610828f) (w 0x264255fc12106d9 0x15409f4ac18e32 0xdaa295c52b1587 0x104c26b4ac58742)) (q (w 0x2b1e2098a1e89af 0x135226bc52309ad 0x2ac2564c6050dca 0x91413d4ab18192) (w 0x2b3609085069597 0x1142567c5e10c01 0x1c74487480b9016 0x2b4e092836e95a3))) (q (q (w 0x274256ac0eb1145 0x184256bc3290746 0x12bc2694ad98ca6 0x2b76133836a95b7) (w 0xd5a56fc2e30569 0x2b8e1948ae18746 0x228a572c11b019d 0xc041fb4ae781f2)) (q (w 0x2bae2f0862295d3 0x189a3dbc7b70109 0x1ca41ac4aed885a 0x97c5024aef8212) (w 0x2bce122827e95e3 0xdba567c413159d 0x4044dd4af5848a 0x1b842694af7820a))))) (q (q (q (q (w 0x2bee2b684d295f3 0x2bf62f385e91369 0x13b257fc6f706d5 0x13a2272c4e50de6) (w 0x1c441a484ed8e12 0xa1437683489603 0x28aa581c36906da 0x28ae1b7836d05e2)) (q (w 0x138a582c49f0885 0x20442284b078df6 0x1de24280769023 0x2a4016814d00c9) (w 0x142426085ac829b 0x17d43854b098a0e 0x1a943184b0b8e56 0x20e43d74b0d8e56))) (q (q (w 0x2c3e07f84f68f5f 0x13ca3ffc8390ffd 0x1e6c0034b118dca 0x1ce43b6479b9076) (w 0x12d42c384f29627 0xa9e153820a962b 0x1ac258bc66f0565 0x25a58cc5ed0bde)) (q (w 0xc7c2014b1b9096 0x2c7e2f68b0c963b 0x13da590c7390eb9 0x1bc43094b23895e) (w 0x1b8426846138c32 0x1b4a592c75d0c33 0x22aa593c4970922 0x1bdc3c54b299472)))) (q (q (q (w 0x18c05a478b8f1a 0xf941f380968f1b 0x289618e8a249657 0x22fa4f3c9e71161) (w 0x279e4f386510c8a 0x2742596c7010f09 0x22d44b7878b0742 0x2cbe24b84951206)) (q (w 0x2cc61e983d1012d 0x2b02599c0ff09e9 0x154c2804ac18e2e 0x1a5c3b545558aaa) (w 0x98c1b54b358742 0x2ce608c8152966f 0x292259dc6590c25 0x29261b6836b023a))) (q (q (w 0x141259ec5651641 0x144c2684b3f8236 0xe544514b41895e 0x244c4f9888c9687) (w 0x27ce34886d09227 0x2d1638d871d120d 0x2d1e292851312fd 0x2d26292852d10f9)) (q (w 0x2a1a568c71715a1 0x13c43134a878d4a 0x2d2e1a984f689e3 0x2123ddc8330f75) (w 0x114254ec3c5153a 0x1bec2844a819502 0x1aac3c345038a06 0x1a3c11786128a13))))))) (q (q (q (q (q (q (w 0x1ed441d87d6969b 0x70e04281c3169f 0x2d462dc843909e5 0x1b325a7cb4f0109) (w 0x184a5a9c7930d4a 0x16445044b558d1e 0xf3c3c54b578b26 0x2d6e51c891096b3)) (q (w 0x2d7623c84830da1 0x28e25afc6a30f0d 0x246458d4b618aca 0x2d8e09085029637) (w 0x114430872f06e5 0x1c0c3c44b658086 0x1cd4093836c96cf 0x144c296887a96d3))) (q (q (w 0x1214019807896d7 0x2db6031878d02ba 0x1f6e3f888330fb5 0x1a74404883d105d) (w 0x16143b647f188a2 0x1c3d087d09013 0x15b451c47a182c2 0x2dbe0b0837e8fa3)) (q (w 0xc3e18d830f012d 0x201c41d882b0d09 0x4941b6480788a2 0x2dc639c87589057) (w 0x18ca5b9c6e70c05 0x17c41054b758dfe 0x28b60578a2c96ef 0x10fa5bcc4130c0d)))) (q (q (q (w 0x15b43ac4b7b8826 0x2dfe2c2878e96fb 0x11025c0c24f04f9 0x17c1494b838826) (w 0x1e7e3cf8006970b 0x281e2288a07103d 0x2e1e37c86ed0c2d 0x1e3a5c4c10906b5)) (q (w 0x2125c5c72f0e9e 0x1e5c44e47bb8f76 0x12bc08484f4971b 0x2e462d085d6971f) (w 0x189257ccaf90eb9 0x1e4c2014b938bc2 0x10c4fd4b9587aa 0x29e624a8a7893f7))) (q (q (w 0x2c5a0a6c0410299 0x1040344b1785de 0x10de203843680d3 0x10d2358c4970d61) (w 0x12542d54435880e 0x16be24a85ae8b57 0x26f22fcc40b0bf1 0x101421449bd8816)) (q (w 0x131e20484c68853 0x26522d6c4950b59 0x1141394995968e 0x9b6022826c84e7) (w 0x9c2137c04504dd 0xbac4e94271808a 0x4a6021812893a7 0x4aa096c0430259))))) (q (q (q (q (w 0x1244255412b8086 0x19602080648957 0x109a033c04100cd 0xf7c5c54427880a) (w 0x2c6624b8b18968f 0x128a4e6c70f1399 0x12342cb44a38912 0x165624685948b2f)) (q (w 0x1a722ccc48d0b31 0x1224250469d891e 0x1a7e247869e8943 0x29ba523c659148d) (w 0xcec5294a6f8652 0x29fe31f8a7e94a7 0x2e3a489c9191225 0x190c4e14b8b8a2a))) (q (q (w 0x28562058a149387 0x1fc25c7c51315b5 0x1ca44cd47f1891e 0x2aae0078aaa9337) (w 0x1a5a8c51716a1 0x1ee404240078f4a 0x1ed63da80848f4b 0x1142042c7bd0109)) (q (w 0x205c25c4451901e 0x17ae41485ea8973 0x1e7a3dac83b0f69 0x20f4532479f907a) (w 0x1ef641c88028f73 0x1f223e1c8390f85 0x20e43f147c99072 0x12e641c84b88fc7)))) (q (q (q (w 0x212003c833000d 0x20942284085904a 0x1ece3fd87b288a3 0x1f523e6c7fb0f99) (w 0x1fec3ee47d58ff6 0x1f9e3fd87e68fbb 0x6a3f6c7fb0fd9 0x101400d440b8816)) (q (w 0x115622a801a880b 0x6a204c4090035 0x117c00d4407880e 0x1fee49e801a88bf) (w 0x6a401c93f0035 0x232c00d480f9276 0x2096457801a902f 0x6a414c94b0035))) (q (q (w 0x224400d4833928e 0x20ee4a4801a9073 0x6a41ec9430035 0x249c00d489191ca) (w 0x232e47e801a915f 0x6a438c8710035 0x5c232401b928a 0x3e0078464802f)) (q (w 0x119200cc01908c9 0x122c2174465909e 0x10c62458430885f 0x200a219c48b0865) (w 0x124c21b480390aa 0x10d62498434886f 0x101a427c04513a5 0x214c3fd4407808e)))))) (q (q (q (q (q (w 0x119642a84648ff7 0x205a407c851101d 0x210c4124817908a 0x20a64308828904b) (w 0x20e2419c85d1065 0x217c41d48399082 0x20f642c883c9077 0x2242420c8571281)) (q (w 0x21344574845908e 0x215e42488ca90ab 0x6a42fc83f10e1 0x1ca45c5401b90b6) (w 0x22461eb89ae90e3 0x2102457c40509d5 0x5cc22f48cb802e 0x18d437c863882e7))) (q (q (w 0x1bd438484ea8c6b 0x54c29c812c8c73 0x5bc06748e582ba 0x45e1a184bf022e) (w 0x1baa47ec70d0c2d 0x17c05a49278bca 0x2b0413488289277 0x11fc275493d8e2e)) (q (w 0x38457244838906 0xd0c1a0845e927f 0xcec1ef8a3e9283 0x25162f7870a9287) (w 0x1cc421b49478e1a 0x21ca4a4c5030a0a 0x25524a5c5330a5e 0x26be4a5887d0a6a)))) (q (q (q (w 0x274e28e853510f5 0x274e4e989f110e5 0x27c6441853512b5 0x21f251fc7530ac5) (w 0x29964cb897f0a42 0x2b064a7852f12cd 0x54c5298063012d 0x2b960708119022e)) (q (w 0x209a527c6f1149d 0x165405088278f56 0xfc43ae81930a8e 0x2e2e39c8b1307e6) (w 0x2e5e25487910bb9 0x2e66377870109cd 0x2e6e0d380c90259 0x2e7639586ab0c61))) (q (q (w 0xa025cfc72306ad 0x11fc2134ba1842e 0x10ca5d1c6150c22 0x9f25d2c48b0f7e) (w 0x2bda5d3c247041e 0x16143c44ba9848e 0x2ea61258ba89757 0x20e2465c0191195)) (q (w 0x28425d6c019002e 0xfc25d7c019002e 0x6440b4bb18602 0x10ac2814bb3802e) (w 0x21441a869c976b 0x5843f582a0976f 0x5c00788548fd7 0x3c4224bb98032))))) (q (q (q (q (w 0x134a5ddc019002e 0x3c5d94bbd8966 0xa7c2f481fa9767 0x13c0de813e977f) (w 0x16242c78a089783 0x2ebe0078bae9787 0x10c25e2c5e10c4d 0x2f263d28bc78f7a)) (q (w 0x181252bc72114ad 0x295c4834bcb8826 0x2f3e3a28a56979b 0x1c2a5e8c2f104dd) (w 0x5c42b4bd3819a 0x2f564818019001e 0x2eea5ebc1bf1139 0xea452b4bbb91d6))) (q (q (w 0x1e744094bd98e8a 0xecc3d24bdb8942 0x3c5d64bdd8762 0x2ee64968bb8975b) (w 0x2f7e12280ff06e5 0x1db2465c00f1195 0x159c2694be1877a 0x5c41245678962)) (q (w 0x1db25f1c00f0032 0x1a5c3194be58752 0x2f8e45a8be297cf 0x2fa63a2858f17c1) (w 0x2fae247848d0ed1 0x1db25f6cb4f038d 0x2f825f7c1910326 0x134a5f0c7450336)))) (q (q (q (w 0x4e25f8c4b10a8e 0x2f863a28bef17c2 0xfc25f9c81f0b29 0x4ea5fac2ff074a) (w 0x107c000804b022a 0x1ed43dd87fd0f96 0x2fde1d383f28003 0x2fc42ca4bf9836a)) (q (w 0x1d141dc8aef0eda 0x1f1c3e7816097f7 0x96a5fec0bf022a 0x2fee3f0881f17f6) (w 0x2ffe269846f09a9 0x300602580290501 0x300e244848d0b79 0x1ff41978927083d))) (q (q (w 0x249e408879d0f52 0x3016204840b0e15 0x16fa603c04b027d 0x17a43134c098942) (w 0x303602a827c9817 0x217a607c3a91761 0x9fa608c0e301ea 0x4fa010c27b0042)) (q (w 0x4e2609c04f0376 0x8443014c158332 0x30660df83f6982f 0x176253bc71b14ed) (w 0xc0c1404c1b894a 0x307e2068616983b 0x14345a48b9116d5 0x232e4af88ca9843)))))))) (q (q (q (q (q (q (q (w 0x1cbc19983d506d5 0x309605f837e9847 0x188a613c3b706b1 0x96c13f4c298e32) (w 0x30b638b8be09857 0x106420984cf1811 0xa040f6827e899f 0xfca617c7a31813)) (q (w 0x2ffc4084c31836a 0x1d2637087470e92 0x30ce02582190501 0x16844e38b2b0f15) (w 0x30de19786ea986b 0xb14161847500d5 0x185a162c20f053e 0x6ec3d244758be2))) (q (q (w 0x8763ef821c9873 0x1f7e1ab8ba906b1 0x2ea6107824704f5 0x1e8c40dc04b1035) (w 0x13043854c3b9752 0x30fe1d483f2987b 0x2822620c9691411 0x179460b4c43919e)) (q (w 0x3116600841e982f 0x16e2623c33910ad 0x110a624c489091a 0x4dc6044c4b80aa) (w 0x38c07a801a989b 0xed45044c4f913a 0x13c02587df076e 0x31460ca837a8fbf)))) (q (q (q (w 0x12cc3ef81150332 0x135451086e90db6 0x1e743e687fd083e 0x1f36025852d1022) (w 0x1f7e1c98391110d 0x15ca52fc3d514bd 0x14d44a8480d901a 0x315602a844098a7)) (q (w 0x315e0db81050279 0x316638b83a90ed5 0x204c02a84a30885 0xe9c3da8001174a) (w 0x1c7438c837909aa 0x304c36e86db0e36 0xe5c46b40018a5a 0xe5c4514ba5913a))) (q (q (w 0x2e943c88c5b91ba 0x1cfc33e865f18b2 0x31643c8897098bb 0xfda62fc48f12ca) (w 0x318e1838c618376 0x31745fc8c5f1412 0x1d742b684730ad6 0x317639f8bf50eb6)) (q (w 0x12bc5108103124d 0x4fc3b6804b0b2a 0x71c1dd852b0272 0x14b461687171412) (w 0x1ee440f88110fba 0x1bac2f08bfa8b2b 0x30cc3d183310966 0x16e40db8598924f))))) (q (q (q (q (w 0x205440f84a10b7e 0x2e3c5e084d70f72 0x134226bc52d0ace 0x28409f45678962) (w 0x30ce1cb88c897f7 0xcc46124c5f8cfa 0xafc10a87a9184b 0x9fc14089270d0a)) (q (w 0x4fc09d80a11812 0x30b42ca807d009e 0x1ee440887170a5a 0x1656228882d1016) (w 0xdfc1bc819702c1 0x1ea419786eb03f2 0x165406980d5099a 0x1c5c62f88110faa))) (q (q (w 0x223c49987911272 0x1d742b684730ad6 0x1cfc62e892b0eb6 0x16563f9830a83f3) (w 0x2e32342c3b90ed5 0x7e43ae856d0726 0xe5c44c41f98e7e 0x19f4493c8d3105b)) (q (w 0x2c4a5c6c73f0eb6 0x317e38b8c2d8752 0x151c4bb879112fa 0x11cc5c688110ad2) (w 0x318c3ad875d0f56 0x1cfc4978bf517f2 0xe4c44c4b8d92ba 0x7e60fc8b8d18cb)))) (q (q (q (w 0x31645c6c65f1411 0x23dc5fa8bf918c6 0x23c43cb879111c6 0x23a42b684730ad6) (w 0x23b439f875b0eba 0xc1c50441f983f2 0xfcc1f8865f17de 0x220c38b83a918b2)) (q (w 0x11cc2b5887d0f22 0x2fd43ad875d0ada 0x319e43788750e7e 0x220c634c56d1641) (w 0x319c3cb879310fa 0x18ca0fcc1f910f2 0x319e39985f504d2 0x24942b68791123d))) (q (q (w 0x7e448d8a7d0ec2 0xbfc1d883f098d7 0x6d41d983f298db 0x1e444928c6d1412) (w 0x245c2b6856b123e 0x133c26b4c6f98c6 0x1ee448f8815037e 0x2c94492873d0f22)) (q (w 0x19fc6378b210eba 0x14b463189170cf2 0x135e33e88c6899f 0x247c40ac3011831) (w 0x1cf42388791100e 0x1d7459289250e76 0xe5c26b4c719642 0x31c4239888d18de)))))) (q (q (q (q (q (w 0x245c4888c6b099e 0x7e4436891b0a5a 0x135e1a9827e899f 0x1e4c48f8c691249) (w 0x7e448d84cf0f2e 0x2dba0fcc1f911c2 0x4fa267c6e90966 0x12c600837d07de)) (q (w 0xcbc19887a302c2 0x1f4c26784d50dd6 0x14b400087a50f76 0x584197837e8003) (w 0x406980d50f46 0x198433186790fa6 0x310c000c7a50f76 0x15ac2b6873f119e))) (q (q (w 0x450444cf8ae2 0x133c1cb88950003 0x1cfc6318bf517f2 0x133e2b8856b0ada) (w 0x179640585e50f45 0x26a42678c33111d 0x123c62c8970899f 0x316632f8c5898d7)) (q (w 0x1034637c43f1299 0x30a44b64c718c2e 0x123c24585df0bda 0x122c2448c709853) (w 0x9ec122836a98e3 0x1cbc6148c71041a 0x28244b889010666 0x31041d083a30e1e)))) (q (q (q (w 0x2fe41808c0f1762 0x30a62968c6317ea 0x4fc09c852b0f99 0xb143d147cd8a5a) (w 0xbec3e680d301aa 0x1ecc40587ab038e 0x1ea23eec8110fba 0xdec025829f0662)) (q (w 0x6440c6813b06fa 0x204429687cd031e 0xdfc0cb837898e3 0x3543d1832f053e) (w 0x65e4058c7101a6 0x34c1bf80bf0275 0xafc10a87a90662 0x13c1818c090502))) (q (q (w 0x24ac40881970fba 0x133c340867d1852 0x1cfc2b6856b0ae2 0xa7e4d486770a5a) (w 0x133e351874b0f09 0xa7e39f829f0eb9 0x189a10ec79b0439 0x63c2954c298dca)) (q (w 0x4146134c71955e 0xca455b4c278652 0x31ce2f18600956f 0x107a63ac2d70fe1) (w 0x1f643fe81c718e2 0x31c63dc879d0f9a 0x12c0e3818f0275 0x1ee43ec87cd18e2))))) (q (q (q (q (w 0x6341bd4c718a5a 0x71c374819118ef 0x1f3463887d909aa 0x185a0e3c52d0f72) (w 0xb5c13d4c718472 0x1a043ef4c7985be 0x12cc3754c7b9352 0x30943d14c7d8662)) (q (w 0xa0409d82bf042a 0x71c050804f1812 0x71e296880b0f9a 0x71c3e6c3931129) (w 0x15ac2b887df0cfa 0x26a41f6873f0ada 0x309639f875d18f6 0x30ba0cbc1970fb9))) (q (q (w 0x202c0cb804f0606 0x1f7c33e87cd032f 0x1cfc2b6856b0ae2 0x1d7406a80d307da) (w 0xa7c4d48c7b184a 0x38c420429f8e7e 0xafc14047cd81ea 0x3141bf81350fbb)) (q (w 0xb143cf4c258662 0xdfc09b87dc858b 0x206c1628331184a 0x28241fb85490a9a) (w 0x1edc493867d0602 0x1cfc3ad875d08e6 0x318c5fa87b50f62 0xa7c4978bf912ba)))) (q (q (q (w 0xfca14fc29f18ca 0x2902162c3a718ee 0x29dc43d8c35024e 0xccc397837301fe) (w 0x21aa3eec877107e 0x165c12287dd0746 0xe841d4827f1106 0xc1c1fb83f10136)) (q (w 0x21f45fa8a090132 0x1f7643a87b9103e 0xcbc150818d06f9 0xe9c1628bb107e6) (w 0x21d440887ed0fba 0xe5c433418d97ea 0x1d6c0c6867d0fbb 0x15c42b5856d10c6))) (q (q (w 0x21e4437873f0eba 0x161438b8be4831b 0x143461085d71106 0x1d742b6887d031a) (w 0x29ac43c873f10de 0x20c6c1f9053e 0x15c46318bf517f2 0x23a4471856d0ad6)) (q (w 0x23b439f875d0eb6 0x34c06a81968003 0x1d6c340867d038e 0x1d742b8856b0ada) (w 0xe5446141978e7e 0x23a44448197038f 0x23b40c6800107da 0x60c68869031a))))))) (q (q (q (q (q (q (w 0x1baa0c6c5851625 0x178c4e04197865a 0x1ea425984d483f3 0x15409b820f188a) (w 0x282416e827f04f6 0x1e7440881b50ffa 0x1a041fb83f11036 0xe5c46383010cfa)) (q (w 0x1d6c2b58571111a 0x244463189170eba 0x4436891b0a5a 0x282416d82c6826f) (w 0xfc440d81b500d6 0xa7e463830107ee 0x231c1808c4d07ed 0xe5c3d8829e858f))) (q (q (w 0x1d842b8888d0f3a 0xb1a14fcc63122e 0x204444687a9072e 0x134c238802701a6) (w 0x1cf414f8757164a 0x244409b86e10e76 0x21b448d852d122e 0xe4c44641378002)) (q (w 0x23840008137053f 0x17b44e640018002 0xb1e2b6875c826f 0xc923d4c9651411) (w 0x1b2c36684a905ca 0x1ec62f686a50c66 0x1ea23f6c6511251 0x1ec23d4c8d70cfa)))) (q (q (q (w 0x19f450447b18e56 0x1ec446d896d0ffb 0x318c5fa8bf90f52 0x193431e89570fda) (w 0x1ea633b86470ca2 0x1ff46218c5911b9 0x318c5fa8bf918d6 0x19443d489290e7e)) (q (w 0x1ec61d0878a8f53 0x1fb6326865112ad 0xe5c4e685ed1141 0x249e62e89288ffb) (w 0x1d74239856b0f51 0x1fb43fe89270eb6 0x194432387d10e7e 0x224a3d4c0010c7a))) (q (q (w 0x19443d487fd8726 0x432888730002 0x1ea6000865112a2 0x239a493c6f30c1d) (w 0x245400087a90ca2 0x1baa000c0010ca2 0x145456d46658cca 0x287e28a8a1e8f53)) (q (w 0x1d720e3c1c71111 0x1f544084a418ad6 0xde41bd866302c2 0x30861bd80bf15b7) (w 0x1342612c5f11399 0x9b2617c6010dca 0x1a044e04c3585e6 0x1c842c587689383))))) (q (q (q (q (w 0xebc391876c988b 0x9fa62cc739189b 0x1c142744c5d849e 0x1cbc5af4c6b8de2) (w 0x31de3a8879107be 0x27ca63dc5a113dd 0x2ad218dc31b094e 0x1b9c4e844a78e4e)) (q (w 0x1e7a253c649094e 0x26ea195c32b065a 0x10124f9c1070206 0x82a55ac33d067e) (w 0x12dc4da4c7f855e 0xccc1b74c81896a 0x7e633d81f89907 0xdac1b6826b1529))) (q (q (w 0x1b8c3b54a959662 0x32e065812c990b 0x321e273803b0851 0x6840944c8989c6) (w 0x9343df842e9917 0x2b123dfc6250c46 0xc845474c8d848a 0xbac10282b2951f)) (q (w 0x1e7c400842e991f 0xbc417987869923 0x32560dc83f29927 0x1cfc47c4c97875a) (w 0x326e21284049933 0x252264ec70909cd 0x18da64fc0ff0b0a 0xcdc64d4ca18bda)))) (q (q (q (w 0x2c061a48b010672 0x326e11882211421 0x2bc2253c42d094d 0x6fc1fa4ca3866e) (w 0x329e2168622994b 0x1ac2654c03d084d 0xba636a86cb05d2 0x146c57786e909e9)) (q (w 0x17844904cab8212 0x13a40188158995b 0x17cc3854caf81e2 0x32ce37286229963) (w 0x282265ac0ff0a05 0x12ec2714cb78e86 0x32ee25784f29973 0x2bd265bc741196d))) (q (q (w 0x3cc2734af5864e 0x32a6654860e997b 0x2c2438481b116d1 0x4a265fc5030a0e) (w 0x141c28081af018e 0x2d9e5b3836c835f 0x330638286f91599 0x330e2c5858d153d)) (q (w 0x43a662c5650eb9 0x2e40874cc78f92 0x332e12286289993 0x3336018803d0531) (w 0x333e01680390531 0x2822668c40d09d5 0x18aa669c3b10766 0x6945b34cd5848a)))))) (q (q (q (q (q (w 0x10b427b4b678342 0x336636f860099af 0x336e2c685871411 0xfda66ec1b302a5) (w 0x282266fc3070382 0x325c1d58ce18382 0xb1a671c3f107ee 0x1d72539c41314e6)) (q (w 0x15a44054ce58b6a 0x1d743ad847319cf 0x33ae39e875c99d3 0x1bec2744ced8ad2) (w 0x33ae6758ce299df 0x4f2678c4691411 0x3543cf44d789ae 0x3e45014cf381a6))) (q (q (w 0x33d62168b229407 0x26d267bc7270212 0x13da67cc6790422 0x15b42dd4cfb8dd2) (w 0x2842293c52719fb 0x1e2267fc3370672 0x1c042618129035a 0x34062d085010a06)) (q (w 0x10b427b86e906b5 0x340e39381090a3e 0x91e12582471375 0x26ee2b4856f0f71) (w 0x13e2682c81f0b2d 0x6dc09e4d07885a 0x282434183089a13 0x1d743b0873b0e7a)))) (q (q (q (w 0x1d6a685c7b50fde 0xc24686c73b0cfa 0x15a42b788111a1f 0x1eac3da87ef1a16) (w 0x1b323f7c3ab075a 0x6cc09f4d0b8632 0xa7e14f89109a23 0x25a689c42d09e5)) (q (w 0x1b443c584a90b4a 0x345e12786289a2b 0x16f268ccc2909e5 0x1e1a04fc09f0136) (w 0x1a9439587850362 0x15a42b78ce29a37 0x1cec3418cea9a3b 0x343468e875d0ec2))) (q (q (w 0x16843c8878499d7 0x336666c875a9a3b 0x108258fc653163d 0x6cc09c40238046) (w 0x1a842f986329a3f 0x348e18f82949a43 0x189209bc653026d 0x1e92692c2d705a6)) (q (w 0x6743d24d278fc6 0xb542df85bb014a 0x5640d08a8e9a53 0x34ae133829b02ba) (w 0x34b60ae81a102b1 0x2c4a697c11d02b5 0x1a8c5194d31875e 0x2a563998a949a67))))) (q (q (q (q (w 0x27fa2c3c58716a1 0x34d609087350a72 0x2cc404b811d06e1 0x17921b8c31d0622) (w 0x1b9430045e58bc6 0x19e43ad4d3789aa 0x14ec0944d398e76 0x1684396850b0a02)) (q (w 0x642048407107a 0x26e2094c465002e 0x20f420380430e5a 0x2cb42854d3b88be) (w 0x124c24a84970e5a 0x1d343968c3c965b 0x2bec37082c6987b 0x154298813e9a7b))) (q (q (w 0x9b4399826e9a7f 0x188c36f87689a83 0x350e21687210b16 0x2eb21b4ca3106d1) (w 0x101c31b4897912e 0x28c62f682350446 0xa62569c33f15a5 0x101a5d6c2950156)) (q (w 0x341374d45867a 0x55c016815a9a8f 0x3526033815a805b 0x352e19e826906dd) (w 0x35362ce874d0f11 0x34fa0d3c1a70255 0x48c1b64d4f837e 0x125c24a87849aa3)))) (q (q (q (w 0x2cc46a880969aa7 0x163c3b64d51867e 0x355e35487869aab 0x39c2024d5987ae) (w 0xa726adc4e709c6 0x1a6c3b54d5d846a 0x9526afc71f0762 0x19ac3f1862b03e6)) (q (w 0x28243d286790d32 0x18ae2f0871f0e72 0xdba064c0c9034d 0x30a427b41a784ce) (w 0x2aee19e8aba8cd7 0x17c614c22d0539 0xcf45784d61862e 0xa54017829a95e3))) (q (q (w 0x359610683489ac7 0x359e13183e506d5 0x35a619c80e30691 0x35ae021804506dd) (w 0x13a4273847d0851 0x88411884089adb 0x35bc38483489adf 0x6c42d54d71897e)) (q (w 0x158a6b9c7870f0a 0x131c3854d758aee 0x35e639c87689aef 0xdaa6bdc1b10a15) (w 0x13ca6bec36f035a 0x35fe2c58a570dc2 0x360620884171369 0x33a26c1c49f0889))))))))) (q (q (q (q (q (q (q (q (w 0x17845764d859a72 0x16fa6c3c64115db 0x142a6c4c49f0382 0x2bc26c5c4c3024a) (w 0x19045e24af1802a 0xc7402f829c978b 0x363e38485009b1b 0xcec13183db06d5)) (q (w 0x2eb403282989b23 0x2cc45b480969b27 0x22c0328a269b2b 0x10d6023843480cb) (w 0xa52502cd6b1409 0x98c1888065005e 0x103421f4065944e 0x328632a8ca09b2f))) (q (q (w 0x366607b80e51089 0x366e19e833f1089 0xdaa5c2c22d1709 0x13526cec3c90676) (w 0x1ccc6504d9f8826 0x1bb43084da184ce 0x32cc27b4da38df2 0x6c42ac85ac9967)) (q (w 0x6400b88289b4b 0x15ec00c4da792e6 0x93c6814da98aea 0x36b6370875a9b57) (w 0x4b26d7c0a900cd 0x8c41a44db19a5a 0x9ca6dac0ef1b67 0x2e8a6dbc29d05ca)))) (q (q (q (w 0x5626dcc6ed0df2 0x19045e54dbb81a2 0x3c6d34bcb8bc2 0x7043d24da792e6) (w 0x36f61f883f7074a 0x1be417682f50ce9 0x11c21b4dbf8dee 0x33fe19a8cfe886f)) (q (w 0x2eba08bc0e1022d 0x23445d94baf9232 0x2e762f98b9c9767 0x1f32608c0eb1821) (w 0x1f7c0e347cd81f2 0x362e39a8d8a838f 0x2b42569c73515a5 0x130c49f493d927a))) (q (q (w 0x29de2898a76927f 0x2b6263fc34118fd 0x1cd45664ad98bda 0x34763968d1c959b) (w 0x35626b3c72f1acd 0x19045674d598f26 0x2e1618b8b84959f 0x29025dfc32f177d)) (q (w 0x1cac5434dc18e7a 0x2d9e1f38b66950f 0x2bc267bc51119ed 0x19545184af18026) (w 0x28ae6b58a2a9463 0x2c026e1c8951411 0x546514b018e1a 0x35460088d509947))))) (q (q (q (q (w 0x32ca6adc7111ab5 0x12345e14cb38e4a 0x371639087689787 0x32aa5abc48d16ad) (w 0x1ca44cc4cab8e52 0x336e2468cda9333 0x35fa661c48d1985 0x1e4468a4d7f8e42)) (q (w 0x34ae32b8d2a9a2b 0x161a694cc031a51 0x1ca41ad4587896a 0x124c24b86349b8f) (w 0x1d2c3a68bae9b93 0x17dc63f4dcb8e9e 0x2d9e3978b6698ff 0x2b92651c0131945))) (q (q (w 0x18c0a94ae58022 0x1c34635860e9b9b 0x249e38289269b9f 0x19d20b6c16d147d) (w 0x374615586890d42 0x2e825f3c24517cd 0x87c153464f8c9e 0x2742153c3410bea)) (q (w 0x2d3c0e24ba194ea 0x118422f8754969f 0xbb41f54dd3980a 0xbb66be836b0416) (w 0x28226eac0550279 0x29f43ae867f0ad2 0x1d826ebc7391a72 0x376e33f8dd98ade)))) (q (q (q (w 0x4526eec6431381 0x2cfa6efc7bb0f96 0x1a1c3084b3f8986 0x185c23e84269bc3) (w 0x2d7e3a58b5e9bc7 0x20d26f2c6ff0f11 0xb843b44de7810a 0xcdc6234de98eda)) (q (w 0x104c2948d36988f 0x29f26f5c64b1a6f 0x1a045be4ded8cee 0x37c621b850a9bdf) (w 0x11ee369847b0d99 0x35626f9c4250c71 0x34c5de4df58e06 0x2e7e1dc8b9e977b))) (q (q (w 0x1d6a6fbc0531609 0x2f344844df98dae 0x1a2c3498018979b 0x37f639c8a569bf7) (w 0x2ae611386931571 0xd5a153c261054d 0x23ba36cc6e70db2 0x1b741aa4dff8e42)) (q (w 0x15b43b0435586ba 0x35f46c8809686bb 0x380e53e89729c03 0x253a5cfc329173d) (w 0xd6a702c95f0a52 0x2d62703c32d0202 0x380a5acc495092e 0x382e33b8e098f26)))))) (q (q (q (q (q (w 0x383632c831f164d 0x3722707c3a107e1 0x1cbc6a94e118cae 0x384e1068a7e9aa7) (w 0x29f41d0878b12e5 0x385624a849707e2 0x8cc6914e1785f2 0x38247064d238cb2)) (q (w 0x1b1c14a4e098cee 0x385e70b8b269c33 0x24b432c86771c32 0x117422986951c12) (w 0x386611988ea9c13 0x382270dc3a11bf9 0x117422986951c32 0x114c2fd86949c13))) (q (q (w 0x196470b4e1988ba 0x385e33b8e1912d6 0x385c4968e0d0d29 0x2c02706c45d08a6) (w 0xc145044e1781e6 0x325c67183ab1c33 0x2d1c2b7890306ae 0x1cf43c88baf12ce)) (q (w 0x1d844b986e30e7e 0x37e453e875b1a1a 0x117424a8453092e 0x234433b848708b6) (w 0x38347058245125a 0xd6a704c8b51c12 0x1cd44f74e0b8172 0x38764b1895f1c1b)))) (q (q (q (w 0x1ce45d78b4712e5 0x125422984970e7e 0x225a70fc45b08ba 0x1cfc710cbaf071e) (w 0x116c22e84530eb6 0x3824712c6771c47 0x389e1808a009c13 0xf544818329165d)) (q (w 0x1e4c5ac878b1232 0x125c53e8973163e 0x38a613a8493092a 0x1d6c70f8ceb1205) (w 0xc04243879112ce 0x24b41928b271c06 0x23434788d11c52 0x382413a8677012a))) (q (q (w 0x25bc5658dc8964f 0x234410b830114fe 0x24b44b5864d0cee 0x382459386771c46) (w 0x37261278b9e9597 0x2b2c34a839111d5 0x2b2e22e8453164e 0x2d6459783291231)) (q (w 0xe5c44b49199206 0x116c22e8453164f 0x34025acc8eb165f 0x3fc2854d018e5a) (w 0x388e02a864e9c07 0x114c34ac2bb0d29 0xd8c31d4e2988ba 0x1e2c6a98b2d0dfe))))) (q (q (q (q (w 0x25cc4b7890312c6 0x1c5c38c871d0e36 0x124c24a84970e2a 0x389471488d0965b) (w 0x38561808e149aa7 0x1d6c4b98e1f1231 0x234470a892d14fa 0x1b146a9868f0ca6)) (q (w 0x19dc70482751596 0x114c1c988969233 0x2b2e475845b08ba 0x1434290852d1c39) (w 0x24b26a9c493092a 0x1a0453f4acb9596 0x385619483569c13 0x31b40e081b91bad))) (q (q (w 0xc6445a848707ee 0x387617c8a3d11a2 0x25ac32c8b270649 0x23422e84531c3a) (w 0x2c9e1f6845b012a 0x1b4270ec24f06a9 0x125c3b18799164e 0x2b2c1f689190922)) (q (w 0xe5c4684b278b62 0x1d6c44b86811c4b 0x116c22e84531c3e 0x38ae2098b249c53) (w 0x34946714e2d8ada 0x362433f873d1412 0x178424387610eba 0x1662717cc971a72)))) (q (q (q (w 0x29431185bd085a 0x20bc3d5869f0382 0x20443dc8d25103e 0x38bc2b4856f19c6) (w 0x17842438d39192e 0x2b0438c8e291206 0x195c4b5896f129e 0x2b062d8863d0cb2)) (q (w 0x13ac306803d0851 0x38be0e087aa9c53 0x38c65d7838d112d 0x116c22e84530746) (w 0xc0471288969c67 0x38cc71ac3f11c4b 0x22d422d845d08a6 0x2b2c4818b271582))) (q (q (w 0x3e471483489c67 0x257c3ae8565112e 0x116c22e8453058e 0x1c043778e1f0666) (w 0x1e3c1d08e349c53 0x22d4719872f1c52 0x125c59389731582 0x116c22e849508a6)) (q (w 0xbe47074ac19596 0x125c3c886d10f16 0x2c9e48c8491092a 0x38c2714c1b30bb1) (w 0x117422983f10752 0x2c9c4b98e2508b6 0x259c22d845d08a6 0x2cb43c889729c4b))))))) (q (q (q (q (q (q (w 0x2cbc4684b2d8e2e 0x22d432c896b1476 0x2b045658e1f1c4a 0x2fbc0508a08916b) (w 0x197c16b84730a8e 0x1dac53e8b2107e6 0x1ce41d78a010eda 0x2c9e2438b2712e6)) (q (w 0xebc4b987910f15 0x389624a84970742 0x2cb445a8b271205 0x22d65658ac112ce) (w 0x124c24a85371c19 0x22d645a88ea8927 0x9fa560c735157d 0x1b7c3124acb849a))) (q (q (w 0x383608c836e964f 0x8c411082831006 0x37bc4af48038666 0xd24387871112d6) (w 0xc941ce80eb1006 0x2341998b2f11a2 0x23ac2008e1f012a 0x10043cc872f168e)) (q (w 0x200e4b38495092e 0x259c17c848719d5 0x100449648eb91a2 0x240c5ac88eb12d7) (w 0x22d436586cf1006 0x200e24b84911232 0x240a475c3330691 0x14744b184931402)))) (q (q (q (w 0x24b436782f9129e 0x1b2c3c889730f2e 0x381424b84911232 0x15940d985d4965f) (w 0x124424a8b2107ee 0x12564b9892d05f2 0x110a5acc2671c21 0x2d644b7842d0c8a)) (q (w 0x240c504809b0146 0xfc45008d0d0762 0xfdc2b8856b17de 0x234439c84871642) (w 0x246436782f90632 0x253c4af84970922 0xfc41d48e2092df 0xbe422d845d08a6))) (q (q (w 0xc943c8897308a7 0x24b404686cf012a 0x124448c86cb0f2e 0x14ec4b1896f092e) (w 0x25cc59784950a7a 0x1e5c5968791125a 0x22d436586cf1006 0x23624b84911232)) (q (w 0x1da4279842d0d39 0x15242a38963129e 0x257c2b98493089e 0x114c49640958b62) (w 0x1b2c3c889730f2e 0x124424b88b50d9e 0x38941f844539232 0x25222dcd531206))))) (q (q (q (q (w 0x1eac2b5881d106e 0xec448186831412 0xfc45008a7d1a1a 0x2c841fb81bb036a) (w 0x1ce422988d108b6 0x2cb43c8892d12e6 0x1b3c17c84870f2e 0x124448c88b50d96)) (q (w 0x2560468877092e 0x21dc4b582f91831 0x1b2c367809512ce 0x125c2488919116a) (w 0x3fc27c408d811a 0x114e2a3875c812b 0x9b222dc5651c51 0x12fc2044205840a))) (q (q (w 0x12ec07984e888bb 0x1246693825a890f 0x9fa249c10b0f3d 0x103430344958092) (w 0x200e39e8a08892f 0x188a40ec5391c2d 0x1ef421748778876 0x1cd419d8abe916b)) (q (w 0x240e1d183f091a3 0xdba48cc1091965 0x253e07f892d8676 0x257e2dd846b0b79) (w 0x5b24b1c42b0881 0x25ae2bb89678982 0x25be2f987511ba1 0xa6a2adc55b0e15)))) (q (q (q (w 0x364a4b9c0ad0166 0x2afe2f68a311556 0x2cb6271803b09cd 0x2a9a55fc655157d) (w 0xd045854a319462 0x15a43dc4aa78e9e 0x268e04689a29617 0x224204bc08d012d)) (q (w 0x2341e54891811a 0x2a0e0468a828797 0x28aa584c08d1611 0x2341874a2b811a) (w 0x29260468a48861f 0x2972526c08d1499 0x2345954a5d811a 0x28b60468a2c9657))) (q (q (w 0x62597c08d1661 0x2345724019811a 0x5e046801695cb 0x2a3a007c08d001d) (w 0x23454a4a8f811a 0x2cc60468d14952b 0x32fa5acc08d1a55 0x2346ca4cbf811a)) (q (w 0x34560468d5099d7 0xdc2094c08d0251 0x2346d44371811a 0x34ae0468dfa9a4f) (w 0x3802512c08d1449 0x19cc105408d811a 0x8bc2f689ca8ce7 0x16fc2a385989397)))))) (q (q (q (q (q (w 0x226c39288a08b33 0x354e35286329aa3 0x9b26cac72512e9 0x1c9c4844da983fa) (w 0x1c944c24dd19312 0x37ee1d083689bdf 0xe841f94e01848a 0x37be6f789909c0b)) (q (w 0xda2708c1990279 0x175a70bc043008a 0x1aa404b4e1f9346 0x1e243c385a91c43) (w 0x11c2834e259656 0xcec3854e298086 0x19dc56c4e318e9e 0x38d607f813c9c67))) (q (q (w 0x2952057c0af0649 0x1a9468e43258676 0x108c349861294ab 0x38e62f8870a9c6f) (w 0x28ce3c986a51465 0x119400b80190809 0x8fa71dc4250846 0x13042b14e3d801e)) (q (w 0x5c20389ee9c7f 0x15ec29b8d27001e 0x351619f8d449a4f 0x1852720c4c30e15) (w 0x98c04b4e439c76 0x99c6a28ca09c8b 0xf7c19d83729c8f 0x392e237843e9c93)))) (q (q (q (w 0x17b454c8e470e15 0x1d2c4a34e4d8caa 0x18dc6b18d449c9f 0x260a6b1c70704ce) (w 0x2ff2728c7190e36 0xf7c52d4195832a 0x1aac2f9863a97fb 0x2dd65ba8d1c9ca7)) (q (w 0x395632b86a50c69 0x18ea693c5751a4d 0x195c5ba4e57886a 0x314e2968c5296eb) (w 0x260a5bac6a516e9 0x37be6f7871f0e42 0x31d272cc0dd10a9 0xe41494c758cbe))) (q (q (w 0x1840168159145a 0x397632a8aaa9cb7 0x358c6678a2d02a5 0x184133836906de) (w 0x24e439188fa9cbf 0x398e2d5878e9cc3 0xdb4135811d012d 0x39966b58b2b06d6)) (q (w 0x3a402ec05d02b9 0x25d428b89509ccf 0x143c29189529cd3 0x16143c54e699cd2) (w 0x39b61d086971cd7 0x2922737c9471c75 0x2da2738cd6b1656 0x18da739c0971656))))) (q (q (q (q (w 0x1d3471d4e7584d2 0x1b2c05986cc9cef 0x39e63578e568167 0xb1a73dca8f133d) (w 0x3c0944e7d8dae 0x39fe08f83e88253 0x3c00b80191065 0x3a0e0ea80969d03)) (q (w 0x57408f8063012d 0x5c42f4e8582ae 0x259e2d389669d0f 0x1e12744c265012d) (w 0x342a745c74d0b4e 0x12642224d0b8cae 0x7840e780969d1b 0x109411d88fc9d1f))) (q (q (w 0x16a62d480968477 0xdc2284c74b0a11 0x4745214e9184ce 0x2a2e2128a8a9d27) (w 0xdba74ac26706d1 0x195c72f8cbf1a8a 0x3a6602984429d2f 0x10fa545c70d1515)) (q (w 0x3a6e20686cf0932 0x3a763a5874d0031 0x3a1a74fc4330881 0x391a743c00f0032) (w 0x1bd438382671cba 0x34d465784069c8f 0x397a657c1210a72 0x215472ec0090cae)))) (q (q (q (w 0x16a62d487889d43 0x30126ffcdff11ed 0x284a751c0e701f6 0x8dc1f58dd30352) (w 0x17d473a4ea58716 0x17d411082ec9ceb 0x35b2753c2670666 0x3aa638883490462)) (q (w 0x20a2610cc511841 0xc0446e8225046e 0x362a628c20d0502 0x130c09280cf14f2) (w 0x3aae0ea8a2a94f3 0x5a619d811902d1 0x3ab606e80e91081 0x3abe06e80e91079))) (q (q (w 0x1da2755c1491d55 0x22da758cde90fe2 0x52c73d4eb398d2 0x1c1c1b78eb59afa) (w 0x99c39986570c6e 0xbc04480669d6f 0x3ac1c6834907d6 0x3aee01780669d73)) (q (w 0x3af604481a302a6 0x23da6a5c7331a95 0x3b47564ebf98d2 0x3b0e5ec88ee9d83) (w 0x3b1647088ed0a72 0x3b1e46a8bd9118d 0xea461f85b51625 0x3b1676288f69d93)))))))) (q (q (q (q (q (q (q (w 0x3b2e2b4856f1d61 0x6e40e08de91411 0x15a42b785b50cfa 0x1ce4590875b15d2) (w 0x23a447b88a71186 0x3afe75f8ec5071e 0x2232762c30104f5 0x1fc2766c89b17b2)) (q (w 0x31142b4856f0cbe 0x1ce45908a7d1136 0x186c63688990a72 0x3afc4518c69110a) (w 0x2f262458bc89d7f 0x3252767c58b1975 0x3afc4784c958766 0x3b4639c8de89d7f))) (q (q (w 0x3ad275fcebf11c5 0x1ccc19d892d1ad6 0x1c1c72b4ed384ce 0x1da41d0869706d6) (w 0x162c133873314ae 0x3ade21a8eb69dab 0x23843708b331259 0x23bc2c58bd91daa)) (q (w 0x352c72e88449daf 0x99c399812115a6 0x35ac6be8a8e9cbb 0x3b6e07488449db3) (w 0x143447b8e5d1dad 0x397675f82670e66 0xfcc074806119b9 0x3a546a583a10036)))) (q (q (q (w 0x3adc133812115a6 0x227472e885b1d7e 0x352c750485b9cba 0x99c399812115a6) (w 0x39767698ebe99bb 0x397448887451da9 0x24e475f8cdd1262 0x244242dc85b1266)) (q (w 0x1b843a284f5129e 0x162c13387331daa 0x16243f8494f9262 0xb3c686876b08e6) (w 0x1ce453e8b131642 0xe341cb83eb1d8e 0x1ce43b545898742 0x35f430d858899bb))) (q (q (w 0xccc1b58c830242 0x23722c4c73310b6 0x230472ec3971762 0x1ccc1b583a10b12) (w 0x247a2c4c85b0666 0xe345d28ea1981e 0x3b4e4c588bb1d7f 0x6222c4c85b0b12)) (q (w 0x6a4033802b167a 0x54c1c683eb0112 0x3aac075812106da 0x9ac42d87330666) (w 0x3ae40a9402b8b12 0x3b5e075833306da 0x28f44c08bd91241 0x374c11e8edd9d8e))))) (q (q (q (q (w 0xe341cb8ed70232 0x35ac29f87110692 0x1ccc1998eab01d6 0x1624134826b10b6) (w 0x38b44c7402b8056 0x3b5c4be895b0e1e 0x3aac28681210a72 0x23726e9c7330666)) (q (w 0xd241cb820d1d8a 0x14fc4ad87110ca2 0xac4608dd31dbf 0x91442d80eb0666) (w 0x216c769858904d6 0x1c3c71689348057 0x24bc494826b1d72 0x14e4641836d02a6))) (q (q (w 0x3aac075850d0242 0xac49987330666 0x386c1b5458990b6 0x31a44974dd38666) (w 0x24d275cc9331c37 0x232442a823d147a 0xd2476b83970232 0x9ac1348eb90e22)) (q (w 0x24cc2c489311ba6 0x3ac755802b1272 0xae42d83330e66 0x162606f80ef1071) (w 0x221a6e9cebd0691 0x3ae61c583f10602 0x2274769cc691131 0xac45185390056)))) (q (q (q (w 0x3b86388853e9daf 0x3ae47698ea50739 0x35ac77085890692 0xe84641826b1a96) (w 0x216c199873306da 0x3a946fe88b89d4b 0xccc399836d0742 0x3a9642d802b1dae)) (q (w 0x15a44438d0d1b85 0x25c04c8b210ade 0x31b41d0836b04d6 0x35ac75c838b192a) (w 0x29da75cc7330666 0x226444d8ee18b16 0x221475c8ecc9dc7 0xac42d8ea5023a))) (q (q (w 0x227401588a31dae 0x3bc42a4ea58056 0x3a944474eb981be 0xbd472b402b8056) (w 0x3ad46414ea58816 0xccc6b5802b04ce 0x2352015c73310b6 0xc1c5ed485b9762)) (q (w 0x3ad61fa895f0b7a 0x1fc276bc30507ed 0x257c75a82ff085a 0x224a75ac48b07ea) (w 0x3b9e4508ee5885a 0x2d3a774cbd911c1 0x3bb61408eeb8136 0x311430ec61d0dd5)))))) (q (q (q (q (q (w 0x1eec3e5810e9ddf 0x34346708ae89de3 0x3bce170862899c3 0x14e477acc6911d9) (w 0x12dc6638bdc9def 0x10b42798df709f2 0x162c6fe83b311ce 0x229c3238ef711de)) (q (w 0x4bc47488f711ea 0x2f76015850d0696 0xfc41f98307169d 0x2f765ee88f0998f) (w 0x16e45f780a30385 0x238a77bcde90b76 0x14e444c4bdd97ba 0x3bee2da83f29df3))) (q (q (w 0xdb41d08b211626 0x2f7419987350242 0x3bfe1cb88d49dfb 0x15bc2b48ce11136) (w 0x1ce46af8b21192a 0x2f7477e89611306 0x337c5044efd8056 0x37dc5044f018ad2)) (q (w 0x34343418f038ad2 0x1ce4590875b085a 0x245c49189151d8e 0x2f64277838d072e) (w 0x1a642b78f029d8f 0x224c6bc8b21085a 0x3b1c2c588a1112a 0x14346368c9513ce)))) (q (q (q (w 0x3b1e5ee802b1dfa 0x3bf676384c91d65 0x22ac781c38d1109 0x3c1e45c8bd91e0b) (w 0x2f7477e88b70a72 0xe347504ec79d8e 0x3afe75f889c9d43 0x3b1e76388bb17ba)) (q (w 0x24ca5e8cbd11905 0x3bc277ecec718d2 0x13cc27c8df7096e 0xd2c0978be91de3) (w 0x1a6c2c5842d1256 0x223a5f4c6471a86 0x3c264888d43871a 0x14e4498892917d2))) (q (q (w 0x2f742868efd125e 0x3b1c49b8933115a 0xc0462d4ec78056 0x2492785c3f11dfb) (w 0x1d7439f8f0d871a 0x262c5ee856d1146 0x33945744f0f9d8e 0x237439f83a71de2)) (q (w 0x3b7c1cb8925049a 0x25c40978e5d071a 0x3cc323898b0a1a 0x14e44c2895b085a) (w 0xd2c787897d1146 0x230449c8bdd0666 0x2f760158ec71322 0x18c2048d7b012d))))) (q (q (q (q (w 0x97c178815300c2 0xdb41b78eab14f2 0xbc609087351ad6 0x2112672cc2d1245) (w 0x35ee39a836f04be 0x35ec72ec33d1089 0x18926bdc0dd01d2 0x142a3b2c6df0eca)) (q (w 0x202625686e11012 0x391670b8e4506d1 0x29e2761cec311c1 0x3a41784a79867e) (w 0x3a0e0e48e829d8f 0xbc419d8c2d1235 0x1cd429c8a371d5a 0x18c0ea81529dbf))) (q (q (w 0x22be20488ae9de3 0x245448e842d1afd 0xbc2787c76d0e8a 0x142c51b87091d5a) (w 0x226a788c7350a72 0x2472789c58b1df2 0x3c56370874509ea 0xea448a8d071239)) (q (w 0x33966728f150eda 0x3396672858b11dd 0x3c5644d8ee709f1 0x3b7a78bc58b1135) (w 0x3b7e77c8f110b0a 0xe3c0308461191d 0x59c37b8153070a 0xda4722836d0392)))) (q (q (q (w 0xcec7788a2f1c2e 0x3be61d08b1282cf 0x2224076816902ce 0x5a40b34f119d86) (w 0x30fc1f9891d0742 0x3c4c0768b210b6a 0x3b7c29f8f110b16 0x31a45ee802b086e)) (q (w 0x239c68388ee9dbf 0x1fcc6874f1391ea 0x163c24680851786 0xc141c788d48b1f) (w 0x226c1fb8d5f0b1e 0x1d6c59084730b6a 0x3c4c2c589830e72 0x3b7c07f812119ca))) (q (q (w 0x2f7413a802b0a1a 0x59c1ee80968b1f 0x3b47788a5302d2 0x3bc47638e5882cf) (w 0x23441ee8097146e 0x1cd419d8d6b14a6 0x1db43a28911111e 0x5a6015843717ba)) (q (w 0x54c687c1c9012d 0x396603080e91de2 0x98c19f8855111e 0xe8470b836906da) (w 0x2f7439a8a3702d2 0x5a62c784c90a7e 0xe841b482451a31 0x2444322842d179e))))))) (q (q (q (q (q (q (w 0x14e40b389311252 0x2f742868169125e 0x163c426802b126e 0x5a6122836882cf) (w 0x1b943b68e010c4d 0x223a700c4f30dc2 0x24c20b3c58f02ce 0x341c4944edf94ee)) (q (w 0x59c07f81211262 0x163c01589370a1a 0x1024763888e82cf 0x10dc2858d8b0e12) (w 0x24c439a8121146e 0x21340b385850b16 0x59e5ee802b0b1e 0xbc619980eb05e1))) (q (q (w 0x10242c7c0ef0691 0x142c6c586f31ade 0xdb421b8ef90b0a 0xac39a8a371ad6) (w 0x3b72683c33317ba 0x120c1744ec7871a 0x1594275842908b2 0x6cc0f480b10b76)) (q (w 0xa1c37d8ae5022e 0xe841b4836d1072 0x8c411087991626 0x8ac119802b1d8e) (w 0x1c4419980f30692 0x59c6838bdd0a7e 0x9146c34ef98a1a 0xda448e89151242)))) (q (q (q (w 0x3be478783a10752 0x3cc1a482330a1a 0x341c29f87110666 0x263277cc16717ba) (w 0x3be2787c8db147a 0x8cc7638f0f1e2e 0x1c4407983490456 0xccc5ee802b0a7e)) (q (w 0x226a683c1671a0e 0x3b1c41c4ef9871a 0x88411582310466 0xccc29f87110692) (w 0x884118883c9d8f 0xe341cb8edc9e1f 0x3c5e78783490e1e 0x3c6611082311081))) (q (q (w 0xe3478dcbd91235 0x3c761998f171dc2 0x48408c81451d8d 0x341e0b38bdd1a0e) (w 0x3b1e119870f0691 0x2f7421b82f1111d 0x37ec3b64f1f8056 0x13cc5e286e1048a)) (q (w 0x3cc1a48233126a 0x24a429f842d0e22 0x37ee49883330a1a 0x37ea790c0eb111d) (w 0x2f7478f89310b16 0x341c015893702ce 0x88411888549bf7 0x3b7c49787110692))))) (q (q (q (q (w 0x4640a289310b16 0x341c6fd80ff0242 0x59e5ee81670666 0x341e3cf87e104a9) (w 0x2d3a687cef11a1d 0xfcc1f880a105fa 0x3b7e54782929bf7 0x6a78fc16711e1)) (q (w 0xbc444e4f2381de 0x235c51e89869e4b 0xd241158f278466 0x3c9429f871101e6) (w 0x6a792c333086e 0x3c7a794c2210462 0x59c0158bdd1e4a 0x6cc7028e4482cf))) (q (q (w 0x18472c81530126 0x218453c8ef11052 0x35ec39a8121146e 0x228a53cc1211146) (w 0xbc621b8a7905e2 0xa4c1868317012d 0x7b43134a79843e 0x12dc05c84f683db)) (q (w 0x3c7e417869e9af7 0xb7c208867b0f72 0x361c311860514fe 0x23744c785e1162a) (w 0xd24106822b0466 0x1914216871101e6 0x25c4286895b0a7e 0xbc419989851316)))) (q (q (q (w 0x23dc01589911272 0x19a015cbdd02ce 0x36940aa83731a8e 0x1c2404980890392) (w 0x10dc5668b090a06 0x2b320b3c1210e6a 0x2382178c7091a8a 0x146444d467b987e)) (q (w 0x2f7621b89fe9613 0xfdc61fc0a50b79 0x325434c8a090382 0x15bc2b48d5f1af2) (w 0x1ce42c585191642 0x2f7639a8bdc9a8b 0x24726a3c0ed1111 0x2c845f58ec91a8a))) (q (q (w 0x351c4764da58e72 0x2f760908bdc9a8f 0x16f427c842d0941 0xf0c03d8bef0332) (w 0x1e743d388130fee 0x3bdc34c856f0ad2 0x14646fe8c451bd2 0x4bc5ee89310b16)) (q (w 0x24ac30d802b0696 0x1ee497873906ea 0x5640ab80a91455 0x128639a81210787) (w 0x31a44ae8d4512e9 0x3c6e78d89749d93 0x1cd40908437197d 0x3b24795c61b1e4b)))))) (q (q (q (q (q (w 0x23a46a24ec98056 0xac19d84a111de 0x226c44a8d449e5b 0x1284796838d1e5f) (w 0x3772796c02b0676 0xe840c64ddd8bc2 0x12ec1b68505031b 0x3cbc19d87350242)) (q (w 0x3b2479680ed0056 0xac5ee8da49e5b 0x2f767968ec90c36 0x3fc0ab81b319f9) (w 0x1284498851914ee 0x24c42c5807b0676 0x2f74015833b0942 0x14645f4892880f7))) (q (q (w 0x1ec4888f251262 0x2f74456861b0056 0x1ec79088e280f7 0x2645ab407b97ba) (w 0x2fa61c6889c97bb 0x164c6634cfd91e2 0xea43a28d5f0eda 0x33f448f812f12ca)) (q (w 0x369645d8f2b12fe 0x24ca764c0eb1139 0x1ee015807b1b4a 0x36962b4847319c1) (w 0x3384790c38f1185 0x29f4590856908e6 0x3cae4748c9518da 0x19446fb8dd7113d)))) (q (q (q (w 0x139c449870d0a5e 0x27fc25d85650856 0x226464a8c6d1642 0x226c399812118d2) (w 0xac79588a1112a 0x36945904dd780f6 0xe3c47488c314fa 0x1ce46fe8de90766)) (q (w 0x36964448dd70b16 0x370a6ebc38d1131 0x34342b4856f0382 0xe2c4438b2115d2) (w 0x369464a8c6d071a 0x161461688e09b4b 0x31a447684bb0a0a 0x369401587350242))) (q (q (w 0x22ba616cda51d86 0x12fc76e8d6b0452 0x139c1cb803d0df6 0x3c6c38884e50692) (w 0xccc6348b210aca 0x30b419984a11d9a 0x229c616cda50056 0x12bc5a88b409b4b)) (q (w 0xccc2508f0696a3 0x30b60158c2d1b4a 0x351a6d2cc6912f5 0x101a6a3cc2d18d2) (w 0x1ccc0908cbf1a96 0x3fc6a585889d9b 0x3cc4508ecd1dc6 0x351c06f80eb01de))))) (q (q (q (q (w 0x1626616807b0056 0x238a616c19909e9 0x3bc2034d478b12 0x32fc6a58ecd81be) (w 0xccc39981210942 0x3bdc6868eca9dbb 0x14644478c330e72 0x351c76e89310b16)) (q (w 0x4bc2c4892b126e 0x255203dc07b0056 0x1ec47845898ca2 0x3b2e1c6891e9a8f) (w 0x22ec4998ebf1a8d 0x48465f407b80f6 0x351e04a8e00997f 0x228444385e11381))) (q (q (w 0x2f6448a4e01910a 0x19142168d469d7f 0x46406e81589dc7 0x385c49683ea9def) (w 0x10c022808f0122 0x10b42c58d469e0f 0x2542795c63f1e37 0x3cb653b84f9085a)) (q (w 0x5f60ac817d02b5 0x56278dc6451e35 0x19146a34f2f8082 0x3a5a6a3c8931dce) (w 0x3a5e13387330242 0x162c27a86e11da9 0x3b9e77189289dab 0x253a798c58b0a32)))) (q (q (q (w 0x3cce74b89310a32 0x25d279ac02b1e49 0x31a47564f3798d2 0x3b8c63489509d5b) (w 0x3ce679b858b1b4a 0x1bd43848ab509d1 0x55c77880611456 0x339279dc0ed02b2)) (q (w 0x754672c0971b22 0x47407f80ed02ba 0x18c6724f3d9e76 0x3cec07f811d1e7a) (w 0x1ec0158f071e72 0xac0be4ce59e6a 0x3cdc2c58f1282fb 0x29dc4ae8d449e73))) (q (q (w 0x5f407f858b1b4a 0x3ab20becf351e6e 0x7241ee8157145e 0x3ce407f8a53012e) (w 0x5f402080631d86 0x5f679a807b0056 0x3b40e4cb3d09cd 0x339437686fb02fa)) (q (w 0x5f679a89930056 0x162c78880ff1e25 0x5f45848ed31136 0x21020bec07b1e6a) (w 0xdbc72d833f18d2 0x99c3998e951a96 0x2c2407f8ed49613 0x23ba584c9951e6e)))))))))) (q (q (q (q (q (w 0x3cec07f89931daa 0x3a5c4448b090e66 0xac0be87331e0e 0x3cc4498417d80f6) (w 0x3ccc49b802b1e4a 0x1ec015817d109a 0x3c6c4ab417d91e2 0x3c5a4c9ce691302)) (q (w 0x226c19980eb1dee 0x339607f8f1c9613 0x35160758ef702b2 0xa4c1068bcb1e31) (w 0x4646c38ead848a 0x3b0e6968159151e 0x2bb6641824515d9 0x4746c38a8f1d59))) (q (q (w 0x224c76180df15da 0x18f44c98b091a8a 0x3fc6dd49938cb2 0x2bb62098a771442) (w 0x260c4bd89590b16 0x260e32c8993131a 0xc8408e8a2b1a5d 0x4640ac4993951e)) (q (w 0x3cac4074d4581be 0x8cc787883b1066 0x264c14e8a4b0462 0x39a46a283331306) (w 0xbb41c0820a9307 0xe0612f8abb0be2 0x32fc783898302f9 0x260e015807b086e)))) (q (q (q (w 0x3fc0ac8a371e45 0x25fc4ca842d1646 0x260c4c4897712aa 0x1ec0be8d45197e) (w 0x2c224c1c4370056 0x3bc5d149938e6a 0x2c2611986590692 0x2f6448a838d1a8d)) (q (w 0x39a46a3cf1b0b16 0x25ec57689589b77 0x162c5848dbb131a 0x1bb437c83331326) (w 0x3b241a449938e6a 0x260c37689931e52 0x1ec0be8d450666 0x101427449838056))) (q (q (w 0x36d402182211ade 0x3cc38881590692 0x3c1c6be8e7a9327 0x264c4c1873304ce) (w 0xccc03d802b1a8a 0xa2c5d1498382fa 0x50c1c08c830816 0xccc119870f0692)) (q (w 0x226a576c0610082 0x28dc07f81431e3a 0x28da6ddc061107a 0x203c4f5889319ca) (w 0x27ae2c58e691dc6 0x97c0468bcf1245 0x29241d089eb1076 0x1840208dbb0666))))) (q (w 0x10b45c149eb80c6 0x25fc4c389950c7e 0x26564c4897712aa 0x1240be8aed13d6) (w 0x1ec4c18437197e 0x9eb8056 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033769),(3,220454363217924),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(16,468400752277372933),(17,11953940565911115702281),(21,76775054664260659010805878),(22,972865490711134341),(46,7969714099905478402181),(50,8560158545546373832856),(51,92368641532036),(52,92369178402948),(59,995381289220677764),(61,628941246887245574288060702838),(66,1824000733125787664),(70,609123023362784143795528269958),(74,5571448186699267104838),(75,95668115996806),(79,436900846807162889),(87,7084346957107568115873),(89,1153052362330144913),(100,117658147291287),(101,963870387829194903),(139,959369535638675603),(148,631420150498008126055739801686),(149,963857191877664914),(150,963870386419851410),(155,127008962420909),(163,53198971810228306418278551),(166,10805747849),(179,42207654375042346375927137958368583828),(180,104465886789671),(182,8191345281055680061597),(185,8080516166485946712196),(190,628941246887245580885130469494),(198,122608365330550),(202,405371249087438871),(203,4501537032622733451283),(211,9076838516396282683542),(215,609131789255712101706524459157),(225,23576414872910430543740944),(227,1581100),(228,9002984002601855647871),(246,35667149065323534627414051),(252,481942341511651369),(258,819750801170038951),(270,3689546993468761587716),(285,8707894651364685750405),(289,574473093641755076055350182020),(291,193135270371347694958948777988),(310,819750800968704162),(311,1035923583082487970),(312,1035927981531660455),(313,1035927981531652258),(335,102266728611898),(339,1040434329870999715),(354,549474892626935839),(355,8188076117),(372,77380624464303882124443856),(374,42207978898540510334966603661945634979),(376,7969961814379738636420),(391,97318390186118),(397,1153052360249286801),(402,1148553157460549782),(405,216057726263300),(426,34088551759894),(430,7248552021),(436,104465886920854),(440,609124836751509062139663032454),(448,5152341175044940241696276601929891),(481,74356907723996135383285908),(485,869299743993495686),(486,436897548071370772),(514,887298196832829572),(515,109412279795844),(516,950348591616016516),(517,1022406185653944452),(531,116561924366468),(532,125358017388676),(535,179226167279687),(536,179227241021511),(537,179227241136199),(538,1753287),(539,1884359),(552,1824016129241759820),(553,8188059739),(554,923326993851793540),(557,9445746397715198877729),(558,959382729979379844),(559,986377388634980484),(560,1058434982672908420),(562,128657491853447),(570,9003074083389556687011),(573,1153052362061488304),(577,9003078578194030895252),(579,73752444958323253211209881),(584,252563344060155608334577418256),(585,14499532685342140456964),(586,617050326775963686),(587,887268507200036900),(592,7969961814379671527572),(593,1513262256791060496),(595,3800421132488084480041),(597,123159329734800),(604,14647120165776485146642),(611,981902380739747986),(615,1153061708850094302),(619,2109588495269298967992738181750792),(620,73753035317186206864400548),(626,990910679573102740),(630,9002984002600916377748),(632,292185285143130409415026720791),(641,999917878962077846),(644,9445881518899972595902),(659,436900846605959193),(661,3136275277845557878804),(682,9076793500193768792262),(685,74357940935343790536409266),(691,414381199403425860),(707,35666890761363059643064389),(708,123152349528105),(711,9002826357370357227653),(714,14905257468874591666192),(715,12913288357932669026334),(716,7099155351487940967603626408411166),(724,5192928283521803664847668568522886),(725,1008928926708973726),(726,1144037465621479582),(727,1144036915530088606),(754,30529029805962833669799940),(757,14905446649199623692322),(764,1053968771944571042),(777,1062977070777794724),(780,553993337607725124),(782,36876591429803774273183794),(789,1416237533225195052924974868279543062038036496),(794,1071984270166769830),(796,990909029164671124),(807,3726571092053426774024),(818,4501537039771236974642),(821,292185285143085369019565654038),(825,75868766168444007664091299),(829,837768495260770336),(834,4686022498755333808183),(842,1067481769849749549),(846,1648378493627318318),(847,1648386740300103726),(856,1144045712696983726),(876,54429986775078),(932,123314971896097810057486356),(946,38387933203288546393972774),(951,69826371108926),(952,3837319124235667931153),(965,1153061708313116862),(966,62870636635070971071570060),(973,213857293451268),(974,1751958535203831884),(975,216056316706820),(976,3320567072149536391172),(977,218255339962372),(978,1783468336479453200),(979,1806001730732277836),(980,414379000178352148),(981,1842015131635269648),(983,3252489),(984,1153061708313116735),(985,3350797),(986,1751943139087859728),(987,1765453937969971216),(988,1769972933713313868),(989,1805986334616305680),(990,3252551),(991,160631556181250641397687526341465732268048),(993,3252501),(996,3252503),(998,815240603533221972),(999,3219739),(1000,6510256187),(1002,3350811),(1005,2498849),(1006,815237854417747992),(1007,12953493548),(1009,3252519),(1011,3350823),(1012,3219755),(1013,2150158261098418866108090116431890),(1014,15301681193),(1015,240183944073206745197961347088),(1016,4095654622005155168302),(1021,89070240825423),(1022,12953493576),(1023,3252549),(1025,37178380014216029011165200),(1027,32947139744651717431099436),(1028,609131486396797644528505479230),(1029,1783483732595425356),(1030,32040076413534074370113612),(1031,89070240825416),(1032,1837526928123871308),(1034,436884901003075609),(1035,774708206148550700),(1037,3837138964855463813125),(1038,69218936232255452798460038),(1042,756693807639068712),(1043,1580806353247780880),(1044,1144003375592931454),(1045,9076766462650871070867),(1046,116560380665940),(1049,1026909785281298532),(1052,89070912028804),(1053,1035916984536039526),(1054,963859390498111574),(1056,954852191243370580),(1058,98966919331972),(1063,126456052408487),(1066,864780198695960640),(1067,819744202422255670),(1069,7895981129966958395433),(1071,729666712316706840),(1080,423386199433338905),(1083,292187098568775839152672907273),(1096,631419546219453162339865665670),(1099,128657491853468),(1111,604181237950387018668943917188),(1114,218258830065735),(1125,1053962173800874068),(1128,968378386040152217),(1138,527417468764034219185229938824),(1141,1098978926540390548),(1150,8707894651364685938852),(1153,35738087776304),(1161,1053966022695403578),(1164,272378244514519284621179805721),(1171,1062977070777917636),(1174,1107988324952621206),(1181,62870636635070970534658181),(1182,1144006124372000887),(1183,7933059316282608001171),(1184,986391134744920196),(1185,1148520721598988442),(1186,75566940623006105582846130),(1187,75566940582470409327886514),(1188,8191327264458147020934),(1189,10201342041),(1191,38385799289368916964973067367577485376),(1199,436900846807654432),(1201,7342272564081059201032),(1203,9408830389920846012573),(1205,8302034752697527656605),(1207,129208119943341),(1209,1044950023857815697),(1217,5152286694500315677004453018255425),(1225,534854478949701846095505801352),(1226,69521647352062767604170760),(1227,117657945514073),(1228,3468384250457521315862),(1229,3579064714899979952159),(1230,4058752127206357917737),(1231,1040432131049070728),(1232,815244452360765512),(1233,1013405584475791494),(1234,23575861470594267242283024),(1235,23575861470594267242307614),(1236,884795),(1237,9445804950009054306449),(1238,11878801470),(1239,15033630809),(1240,1941626),(1241,15906611322),(1242,32039854985043495507607556),(1243,864796144299327633),(1244,9076798003793328914582),(1245,1769972934183198798),(1246,1053968771944571045),(1247,9445795941157579333777),(1248,468429893160771625),(1249,486445391383207977),(1250,75566940623001157109170323),(1251,9445746397716004733073),(1252,53330676531225),(1253,9003056070092773499049),(1254,1044961022799421613),(1255,4501298322049729970221),(1256,463904850171019305),(1257,14362542169),(1258,12952600620),(1259,1941725),(1260,128099816112168),(1261,4058752127205888016406),(1262,12147294266),(1263,193140408490553001469529890820),(1264,9445602264932320272537),(1265,4949492321115697447237826419957798),(1266,604186980938614244832480403494),(1267,15436415081),(1268,99516338995244),(1269,2832529516282288005935245349939672689698324545),(1270,9003002018649833939091),(1271,9076798002144061595846),(1272,139648178307161),(1273,215425142586392244015402713092),(1274,35667370430758769427669033),(1275,75566055071195379099230367),(1276,1004372544080232558),(1277,100065961246871),(1278,9076870067985375895718),(1279,9076770979996407218326),(1280,69823350890544),(1281,73752777004220180550033565),(1282,74356833937019841417511058),(1283,1580821749363753036),(1284,32039854985043496313012240),(1285,4686022498754260066359),(1286,1004422574141300882),(1287,9445804952208547520681),(1288,837758600931737658),(1289,7859114700806403817619),(1290,567045152502920110435027959940),(1291,954858789118541908),(1292,8412530542063915925548),(1293,7859128224799693914259),(1294,9408839395470833500310),(1295,391859901389021204),(1296,47834460618772),(1297,9003002020299303198868),(1298,869292046204256390),(1299,8560158545546373832840),(1300,869295345141883030),(1301,9076622340864248823952),(1302,105015240040582),(1303,855784545857069206),(1304,74357461333482831091122322),(1305,1148555359436677303),(1306,56631627382820),(1307,1107986124989816982),(1308,753723),(1309,8188108845),(1310,8523653165),(1311,8191345281055680061594),(1312,8188026965),(1313,1148518522240098454),(1314,9003074085041173471428),(1315,125905692598408),(1316,609123930057148854766536884358),(1317,1044931881915932808),(1318,1148524020670529670),(1319,1022438076189417620),(1320,6778748973),(1321,842273747377660054),(1322,1148555359436939479),(1323,572024229395619902),(1324,9371810715761507786807),(1325,9445881521098324631742),(1326,1148522920890466438),(1327,1148524020133937302),(1328,9003042531802678108308),(1329,549474892626976794),(1330,123159664853081),(1331,9003074085041038721187),(1332,968378385771675798),(1333,106115020029976),(1334,753715),(1335,69822948237334),(1336,1076487866035806344),(1337,3837377684225969954852),(1338,69825297104947),(1339,51682885672982),(1340,52292277445516784579969158),(1341,499958389490360388),(1342,1040492),(1343,59380540940324),(1344,262473514794756239832910438404),(1345,106114751643782),(1346,108307734503444),(1347,9445881511203122495678),(1348,77078097843478997297979561),(1349,8449581680390569140357),(1350,1099007517265797316),(1351,97318121750662),(1352,9003074084491282948259),(1353,10805059646),(1354,69822587350213885338714246),(1355,1108014716520554694),(1356,8560320698775009304709),(1357,73752924596188818204934349),(1358,311984466314865314643757482000),(1359,311984466277949306299178270736),(1360,9445602264932320223377),(1361,3800358072196287201288),(1362,59380608049188),(1363,9408938482908637126819),(1364,9076766458802244731033),(1365,73753035317191151713566853),(1366,486445941139406884),(1367,328785314464317460),(1368,119859250946199),(1369,128655344099495),(1370,887309743919513732),(1371,531457195314110505),(1372,73752924623208766164541603),(1373,1107989974220087459),(1374,73753182900152593737392292),(1375,609140252326830766918380748946),(1376,968378385771675801),(1377,3246955742287815188500),(1378,1107986125593821247),(1379,3726638667490998689812),(1380,31435797948646748888268820),(1381,3837386664484639416328),(1382,7969961829224420925593),(1383,486445391383535689),(1384,17047142519),(1385,118209782268051),(1386,1144013821423296638),(1387,463906499706937385),(1388,1099008066954502308),(1389,20272937941219549022894557490112086034),(1390,9076838520244908998825),(1391,1053944579265757355),(1392,4353724367810517680166),(1393,531460494117494822),(1394,64382199801014222205427859),(1395,1144031415488389246),(1396,35737148137504),(1397,4353927054535982620742),(1399,391847256133091353),(1400,9076761955202013356184),(1401,752158315597078536),(1402,1107986123713830951),(1403,193135270555792614949463916548),(1404,50583441154068),(1405,436897548071485460),(1406,31133492715770148257153028),(1407,1130507972357013670),(1408,69218973125743600217522310),(1409,470472529963214962081739735177),(1410,31435650374687562276151304),(1411,9113790571682373214404),(1412,604183958513321695626493501593),(1413,14499618276828764553292),(1414,1148545463832297670),(1415,5571448183400665071686),(1416,4353877509441516658758),(1417,69826907979838),(1418,4353868500592994476102),(1419,131403183644834),(1420,1144045712361414830),(1421,837765198806908986),(1422,1153027620230996128),(1423,140203236565190),(1424,1040476),(1425,4353827965997123420182),(1426,50583441154116),(1427,4538430527368699109414),(1428,102265856426024),(1429,1148522920622030982),(1430,9003002018649834406021),(1431,869299743725060230),(1432,631421359829687627806932320390),(1433,5571448186699267104850),(1434,1076465322825826422),(1435,9076653868811560542377),(1436,6752228991040648011912),(1437,1062975419295539364),(1438,1810559),(1439,9076798002144061104275),(1440,50583374045252),(1441,139650930155646),(1442,14362787959),(1443,1148548761762881719),(1444,123155503587413),(1445,292180448849484069200078495783),(1446,1044961020786090153),(1447,29017097570010325697363984),(1448,35666890770370808653717577),(1449,9408902454662783312048),(1450,1044961020786090148),(1451,38387305910397901178519568),(1452,571993586896374400416123781254),(1453,105565599268928),(1454,1153052361323290800),(1455,1153061708850094270),(1456,1810491),(1457,8191327264457341984921),(1458,855784546460819582),(1459,1153061704621629599),(1460,968378385771675807),(1461,117657945448533),(1462,36724304899068945175001638352756875409),(1463,698235057715132394369278263314),(1464,8523710556),(1465,486445941139071012),(1466,77078097838972098397413542),(1467,8449410519962276364451),(1468,3984965149813551734820),(1469,31435797948646749693878342),(1470,67077457846357),(1471,9408965512754617630815),(1472,3837386668332527419400),(1474,779215655408902277),(1475,1112518865702125732),(1476,4353823444802960932889),(1477,314472436832327435990535225390),(1478,274855635270704175495799619600),(1479,50583374045204),(1480,77380661308244735987212448),(1481,4353927054535982620710),(1482,1148524020133920928),(1483,9408852908468805566609),(1484,1130524467246309524),(1485,117659959255191),(1486,1148547113166889158),(1487,69822948237350),(1488,4685936917165052977193),(1489,73753035317191154599231620),(1490,123157449801772),(1491,3837170490052855488520),(1492,3837170491702391414819),(1493,9445881521099733712991),(1494,1044928033423917201),(1495,1053962173263855674),(1496,35738289020969),(1497,1053962173263740972),(1498,999917878961684551),(1499,33551602663459632055566352),(1500,1053962173263904832),(1501,128657491853492),(1502,414379549934166035),(1503,3800295016303744548899),(1504,3579064689608527872017),(1505,38387305919409498479771664),(1506,4353895527687310065702),(1507,218259903807559),(1508,3763460089245669244944),(1509,463926292661215268),(1510,67707741924607740829220918),(1511,572010484828979259),(1512,609136019610515430833850171542),(1513,75566940623001154357485715),(1514,1053962173263822902),(1515,1008892082800304153),(1516,572010484829003835),(1517,32039854998555396720361488),(1518,43828246911458822951895086),(1519,9076653868811559428119),(1520,38387748600715076633305108),(1521,1053962173263708200),(1522,4686022498754260115515),(1523,9076843046387409870887),(1524,123157853151328),(1525,69827176611919),(1526,29017097651082266016989200),(1527,572024230804463647),(1528,427891998285537300),(1529,14462679751585358856222),(1530,35738087710761),(1531,35738087587871),(1532,35738087579673),(1533,3246847647099859902472),(1534,77380661420837475383206071),(1535,396363501956341780),(1536,3837233542096906035205),(1537,53332220174368),(1538,619044377583409274917980520580),(1539,3246811622151467204613),(1540,468400752277348360),(1541,4353900032386247475235),(1542,3837251552646923583513),(1543,571992890763747369),(1544,815240603533221912),(1545,3246919713490326421521),(1546,3246910701343672049684),(1547,486445941138989091),(1548,53330676416537),(1549,9445746397716005101728),(1550,3837125451857222836232),(1551,9003074083391569952837),(1552,2474723869777776980333808287367191),(1553,1148524020133961894),(1554,1044961019779457187),(1555,531457195313979417),(1556,8560081978854747472005),(1557,5963285945831363328468749115473928),(1558,35666780062882019517390879),(1559,32644834507276465109377092),(1560,35738288906265),(1561,864790644794064940),(1562,1076460377775333538),(1563,4501537032622733484067),(1564,119686534126683053747322905),(1565,982955825293259964260374749202),(1566,9408938480160462266546),(1567,3579091737046426058769),(1568,564532698138107373520033136656),(1569,425883413369146834369548369936),(1570,572024230268117079),(1571,819754649997312054),(1572,53332488683599),(1573,31435318297265438485454873),(1574,572024229194113079),(1575,1008905833206161504),(1576,5152180223495322671225823971057672),(1577,14227808281),(1578,31435318265738591692202009),(1579,3579064697305511960584),(1580,69825297129527),(1581,139650124464172),(1582,3837386668332997222408),(1583,69825297129531),(1584,35737349333009),(1585,35736879570961),(1586,116561186037844),(1587,1071984270166646947),(1588,8523620437),(1589,1022435876964696212),(1590,69823350825001),(1591,3837319128084562624580),(1592,73753182891143743202042029),(1593,486447590608248900),(1594,4095668132804037279793),(1595,1148547112696766647),(1596,499956736397221924),(1597,77078097811945552831226054),(1598,4501537032622934810643),(1599,1058448727910678691),(1600,32039744327098153717481476),(1601,1107986125795147926),(1602,572022031244574771),(1603,604183656060523895077528502469),(1604,73752887702700670785831116),(1605,819743653069250706),(1606,1107986125592977447),(1607,128654404575399),(1608,3173164278886158188548),(1609,9445881521099733590183),(1610,69825498456095),(1611,53330676473887),(1612,102266796204086),(1613,6863004039872313966650),(1614,9003002018649834152084),(1615,7969961829220125237271),(1616,9076838541686392299686),(1617,74356833937021490886369432),(1618,436884902143983641),(1619,35667370430758769427931209),(1620,604186074354943536047022768293),(1621,3579091736497542848537),(1622,1026922976534880314),(1623,604179726793328692407116701842),(1624,75566940623006105717063858),(1625,33249297426088779860983830),(1626,999917878962077719),(1627,38387933023129164310626320),(1628,9003002018649968648388),(1629,4353854988144777797702),(1630,73752592536779443454517401),(1632,8375794705194437501081),(1633,240189082819596848264777154576),(1634,1810554),(1635,237708063994631476100196450328),(1636,10256632915856673923093),(1637,6161744005855139651654),(1638,1044943426788049029),(1639,1044928033423794309),(1640,9003002017000365129797),(1641,314468809833471633321965903888),(1642,6161744005855072501830),(1643,35667112104275346289401878),(1644,59380608049220),(1645,32040113316027771239383056),(1646,69826908110910),(1647,53330676359185),(1648,1967616584338141079916105542475806),(1649,262472608100391528860559532080),(1651,14610298741271021862988),(1652,1783492529762345038),(1653,64986884071755370049175686),(1654,794715),(1655,9113790569483148492948),(1656,262470492148165806083165896720),(1657,1769961385082691605),(1658,35667112104275346490728470),(1659,3800421139085892444185),(1660,2211032737889676698726549285912580),(1661,4353827965996116631574),(1662,15033917536),(1663,99517815881786),(1664,633902377437122862257838407832),(1665,3800421132487614578713),(1666,14462814860124271362078),(1667,16322195845417702990692356),(1668,3579064684110969749512),(1669,9445804952208480247977),(1670,876589),(1671,430854216727749794746206421126),(1672,725127920196157448),(1673,35667112131297494145056841),(1674,9076667379610173989008),(1675,35667370430758767548620841),(1676,292185285143112391168226803750),(1677,1153061709118496927),(1678,1148555359906701527),(1679,725127920196173844),(1680,1108014716520554662),(1681,1031430429688012966),(1682,4353900032388126613551),(1683,74357571995958167096451285),(1684,119687235224578136406892576),(1685,1067479020399337635),(1686,972864940955304072),(1687,7969817686545936883848),(1688,572022030170857527),(1689,9445881521098995540151),(1690,968391031162069145),(1691,3984965149813551734804),(1692,876645),(1693,77077212341178725563400278),(1694,53332220223508),(1695,3578997135614587117588),(1696,1112484776747786402),(1697,105565667106880),(1698,7969817698090406273160),(1699,38219017007946481571647984809118720065),(1700,65288193085858804929790084),(1701,127005875265686),(1702,9445881518899301408958),(1703,3578997148809330630676),(1704,126458199769207),(1705,9408947490659057287334),(1706,4686022498754461417503),(1707,9445881521099733713071),(1708,1148555360443310255),(1709,544758907139085341769740632196),(1710,8560320671284265549957),(1711,572024229798092847),(1712,1044930232648343685),(1713,74357498235982026726834345),(1714,1098977826827304997),(1715,1148518522240229545),(1716,1098977825887854739),(1717,135252212596871),(1718,73752887684684622807072900),(1719,7785341243557791547526),(1720,73752334259826818446164102),(1721,633902378359595186578265948374),(1722,75566165760667020611002522),(1723,5071211541165059919798140304507026),(1724,69826908110942),(1725,4353827965996116385811),(1726,1107986125593821343),(1727,4685909892270431715390),(1728,262473817026211141840735059986),(1729,31435650374687562141933576),(1730,1783492529426800718),(1731,4353895527688249614374),(1732,3579082729848782200849),(1733,999917328065290387),(1734,8560158537849054044293),(1735,9076798002144061472947),(1736,1107988324952694953),(1737,8560050449808729768068),(1738,963886876476629076),(1739,7268485587786690797638),(1740,959365687549337749),(1741,100617395003524),(1742,1107991623756079270),(1743,3726638666391285735444),(1744,1040457421293019305),(1745,1112518865903722660),(1746,1035944471051419745),(1747,1144042962843959422),(1748,819750800968704165),(1749,3800421132487614603289),(1750,884819),(1751,92369782382724),(1752,534854781217937638013594124424),(1753,9002826357370692731013),(1754,9002826357370692771973),(1755,574473698178420331718269747336),(1756,9113736533434378256516),(1758,119687235161515096971542558),(1759,1112518866104737967),(1760,745557),(1761,47152018080079915230937104),(1762,572024230268092503),(1763,391843407506751510),(1764,572013781484757033),(1765,140204578537530),(1766,6235720156976914792593),(1767,71335183677956398759051412),(1768,1035951071812313184),(1769,4949380891096475733852510376607892),(1770,3246955742287815188502),(1771,116560783384660),(1772,7248552013),(1773,6778789965),(1774,56631627194409),(1775,212949262803023434589264822288),(1776,9003069581441411858596),(1777,604186074244249558057103949956),(1778,9445881518899435651262),(1779,1652863947285708816),(1780,572024230804963375),(1781,486444290798067732),(1782,1941631),(1783,139653413519479),(1784,9076834034239615418518),(1785,8449599694786998206597),(1786,1148553157863170223),(1787,31435650374687562276347921),(1788,974956),(1789,29017097655594662542688280),(1790,69825498636350),(1791,139652339499127),(1792,8486276985411748036709),(1793,9076798001593970114583),(1794,12818325536),(1795,531454995149824019),(1796,56631627194404),(1797,4353679326865300561939),(1798,9076622340864584392851),(1799,12818325552),(1800,3246910701343672049672),(1801,90716957892709),(1802,531458844850053158),(1803,12752183431),(1804,2150158270771006113733280138633246),(1805,954868682642432064),(1806,463904850170945558),(1807,633893310382813303043425280134),(1808,1148549307223376006),(1809,3726571092053426774041),(1810,633902378359595173931130159238),(1811,571992890495311913),(1812,1108004270019068039),(1813,454914145805574217),(1814,454916894584643657),(1815,123616244075262640916799518),(1816,77078097897519442973647031),(1817,1099005318040682605),(1818,680091924392255496),(1819,8560320691627646886052),(1820,75566940623002805772632227),(1821,1053968221517553861),(1822,579421832369809290518511001762),(1823,9224371956933029716122),(1824,75566940623001156840734867),(1825,604185469892033728732838142116),(1826,7010586999660775391376),(1827,9076838541685385748649),(1828,9408947465916823945366),(1829,31435502800738821360656454),(1830,5071211541165244436777923411108009),(1831,77078097856988695796269234),(1832,15436791927),(1833,9408947492308324499622),(1834,1148544911861424294),(1835,9076870067985174937766),(1836,52594508859882547132285061),(1837,534847829414918055874192785541),(1838,824257699868983428),(1839,4990047236498757693006849277739141),(1840,1144019870683160640),(1841,5172633493308538213648956292317342),(1842,77078097838949006170071184),(1843,7969714102104837202053),(1844,117661972045913),(1845,1153061708312854623),(1846,1153061699789250623),(1847,619044377030187124733630783666),(1848,77078097622773474673238160),(1849,77076953924640905016508550),(1850,9076843046385531412643),(1851,9408970009756571443397),(1852,77078097838972648086167718),(1854,7986749525),(1855,532372252379549026161985265815),(1856,1053967671761666148),(1857,783714856385847430),(1858,534855083154316699033710788742),(1859,1053962173263577112),(1860,8523156962210663760006),(1861,9445881518900173824215),(1862,7711207445555250233352),(1863,869290396399902854),(1864,609136321915757308587025834118),(1865,1148518522240098457),(1866,1040435979809530006),(1867,5152304035333489993603218073133190),(1868,31435318297265438485454865),(1869,4827797863492606607893446817030214),(1870,140204578537635),(1871,807168341448910074680627986440),(1872,554651847286037574203358945321),(1873,5071211541164580137799243078475910),(1874,40878446636900676106797467525312462980),(1875,5152341175649403165017139655811235),(1876,564565947767651426169200648340),(1877,74356944617484283339317401),(1879,7895936133009253769302),(1880,314473646569893875051563532364),(1881,954855488502898728),(1882,1237835654360820280514395700397278241803804704),(1883,69823472933543761698562182),(1884,7084364964907732607040),(1885,92370050875529),(1886,57732406735788669460988052),(1887,6862760805904782262337),(1888,729669461565677652),(1890,3837215526049129218084),(1891,1031423832416919700),(1892,1008905832602181728),(1893,1008905832870182970),(1894,896315842521931925),(1895,38387748641263419956830278),(1896,69826907979823),(1897,116558702567521),(1899,35737148063761),(1900,9076622340865322721446),(1901,6641557535997004259474),(1902,628943363688170165234767929497),(1903,6235747184622529740934),(1904,572010484829167638),(1905,453124442127117468929402527817),(1906,85768819892295),(1907,3894675768343247838866801649442880),(1908,6862999513178378526785),(1909,29017097570010325697363977),(1910,17281911249659011843750011313552867352),(1911,2576168112700459921436119235354674),(1912,6235706646178032681105),(1913,35667149065308140994945062),(1914,116560313180257),(1916,117660295012438),(1917,436901396898914366),(1918,9371761210250601308201),(1919,963869836596396076),(1920,2150175606465101769136674963791902),(1921,102816485277736),(1922,99517077078056),(1923,1144049558168723591),(1924,105565263495226),(1925,9371761210250601414697),(1926,1144013821691543610),(1927,7896021708000048857174),(1930,69521130536931144598487062),(1932,7822234731705210650708),(1935,1765480330611736622),(1936,102816418078764),(1938,76775276056727937204281497),(1939,67706524394485972355506272),(1940,8264956589474239889504),(1942,64077422335099186285568022),(1943,972861642219094151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c08c8a2b02ad 0x5f4199802b13d6 0x27ae03d898300c6 0x1bb437c83331611) (w 0xd24075889a95db 0x351c6d24b839e1e 0x265473483331706 0x1cd4376804915da)) (q (w 0x67c0bd81e8932b 0x37c08c80cf02ae 0xac4f586fb132a 0x260c031817d0666) (w 0x11746b6499580f6 0x1c441a482210466 0x1176030804101e6 0x46404b8ea71d49))) (q (q (w 0x29246418d7d011a 0x26543998edd04ce 0x104030806308ba 0xccc03d802b1306) (w 0x162c773498382fa 0x24bc2928f251262 0xac4c189371266 0x265476e894e932b)) (q (w 0x5f4015892f0a4a 0x253e4c1893300f6 0xccc22e8d451325 0x1ec0be894f1307) (w 0x6e45fb407b8056 0x253e08c882882fb 0x3fc27b842d12b5 0x1a0c401499582b2)))) (q (q (q (w 0x1d843ae8d0d0372 0x9fc16e8ae919be 0xe5c46e830107e2 0x15b425789950092) (w 0x25c40758167130a 0x2644323898b0a4a 0x256a0b3c8a31182 0x6cc27b85bf0872)) (q (w 0x200e0ac815d01fe 0xfc413f82dd19c1 0xe5c2c688dd0602 0x19445a8840f0b0e) (w 0x103e2b68b4112e2 0x1a04341873d1501 0x23743b0875d1a1a 0x9c4b8840f072e))) (q (q (w 0x12bc57d856d1682 0x200c02488a30a4a 0x15b457d8b4101a2 0x59c76e8985095e) (w 0x24e401588c111ee 0x59e03d898b0a4a 0x2d0426980d11005 0xfda207c4af0a4a)) (q (w 0x15b4207458785f2 0xac4c58f25130a 0xb3c3dd440f80f6 0x33240ab87cb1a1e) (w 0x16cc24f84d301a2 0x2c8c221858d01fe 0x256c322842d09e6 0x2614257840f0092))))) (q (q (q (q (w 0xd2c09789911e4a 0x59c43089710056 0x1ec4c585251146 0x104c2b68b40881f) (w 0x256c21a8ca1131e 0x1ccc1338e97130a 0x262c430802b081e 0x263a0b3c16700f6)) (q (w 0x59c4be440f9796 0x1ec47b416780f6 0x1d744dd87b68f97 0x6e45fa88039a1a) (w 0x1cfc1808cdf07ee 0xe341cb892511ba 0x1f2c4c588a312e2 0x1f2e03d89391182))) (q (q (w 0x59c3e5898311ed 0x13a2015c07b0056 0x3b1203dcd6d007a 0xe5c4624167849e) (w 0x26561c688f88f97 0x23e24ddc3af0752 0x215a4f5c3af0752 0x8a44124a81847a)) (q (w 0x31a44824aed847a 0x2d461c6891095f7 0xfc41808c6911a5 0x104c4664b83872e) (w 0x106c3024bf791b2 0x1d042478bb69943 0x18d25dbcc4d0ede 0x30fa65fc697048a)))) (q (q (q (w 0x2ec45d24c3f8142 0x387436c84f09993 0x13c612786471742 0x30d2670c0a3169d) (w 0x30d631b863103fa 0x3bd2303c4730c0d 0xebc57d4b839706 0xe3446f4ce58056)) (q (w 0x386c6728b829a1f 0x33244784b839d66 0xac48488bb075e 0x2e0e5c18cc99266) (w 0x23ba672c0370851 0x70475a4d478a72 0x3162125c24b176e 0x237c6a38bb78b16))) (q (q (w 0x2a061148a809a8f 0x14e44838bd91329 0x14e45d88efe932b 0x92c1ab4da5875e) (w 0x29d43b787410e86 0x92e4cd8a571afe 0x162c1d7850d09e2 0x26566a389951b4a)) (q (w 0x26544548bb71171 0x26565c185390056 0xee4488838d11c5 0x23ec5dbc9311bfa) (w 0x2e0c29c802b132a 0x235c1cb88f0932b 0x22ec49983af1762 0x265601589951212)))))) (q (q (q (q (q (w 0x6e47174b839da6 0x26545c1889c9a8f 0x162c253824a9707 0x221444d8893075e) (w 0x2654015850d1116 0x26544478b830a72 0x363a125c995113a 0xac57d44a78dfa)) (q (w 0x8a411e883a932b 0xfcc2da8d3095f7 0x26564ca83af1642 0xfd25c1c2191941) (w 0x386a650c1c1060a 0x93c5c94995932a 0x276c2158cb49727 0x32d612786470c52))) (q (q (w 0x31324e2c3431389 0x1ce41d78b211df6 0x72638881c89aff 0x35fc25d88df01e6) (w 0x363e4ca824b0056 0x1fc441b849d0f55 0x26ec6fe449d8d3a 0x35fc48388df1116)) (q (w 0x101241bc02b1b1e 0x2bb41a449bb866e 0x238a6c7c709097e 0x2edc07684bb0392) (w 0x20dc47d89950496 0x327c3b641c98056 0x20dc0e4888e8497 0x19242168d188393)))) (q (q (q (w 0x72466445178a2e 0x4463e481108393 0x20de261811b1291 0x258a5dbc22f1b45) (w 0x258e14c86370092 0x327e247848d0edd 0x16fa664c0df1071 0x18fc5754d19814a)) (q (w 0x321e6438cb895d7 0x18422e811b1375 0x3cc0ae81570082 0xd241198ea89377) (w 0x20de00888369b4b 0x36926ddc45d1325 0x3cc22e8993097e 0xac6bf88de88bb))) (q (q (w 0x2e143168d609327 0x101c08f81e9086e 0xcdc2538505073a 0x20dc6dd86fd066a) (w 0x11f40bf85830aa6 0x12ec27484e71376 0x47e38880f30a72 0x2f32316c7111ae1)) (q (w 0x1ce4445838d13d6 0xac4c9811f1afe 0x238c41bc9950392 0x37f41dc8f089327) (w 0x23ec4c9811f1262 0x7240158995106e 0x20de0c78b4e823f 0x264e19c80df0691))))) (q (q (q (q (w 0x2fbc5a749958036 0x28041f980a105ae 0xebc4b2812f0ed6 0x1c1c1a449bb8e72) (w 0xac4dd8908970b 0x91a08fc11f1266 0x3bc414424780a6 0xe3445149bb81be)) (q (w 0x338a6b0c925179b 0x35c664b8d0d1c32 0x35fe46e838f1145 0x338c6ddc2fd1ae1) (w 0xe2c46e86831c37 0x1cfc39d873d124a 0x262c4b8875d0ec2 0x24e447b802b121e))) (q (q (w 0x36ec4814e2f823e 0xe341cb892511ba 0x15bc2b488a312e2 0xac48788f71c5e) (w 0xae08f898b1272 0x47e2998b4910f1 0x1842303c46f0c0d 0x12cc0b04b498bde)) (q (w 0x12414b4dbb8962 0x343470c4e2f848a 0x39a634b86ce9c33 0x217a73dc2dd0c49) (w 0x193a74bc2210462 0x35f476f464f8602 0x3aa633f87589d4b 0xa02756c6790eb1)))) (q (q (q (w 0x21b2759c0550ca2 0x141275ac8670716 0x1b52761c4c3024a 0x3546034ec58d1e) (w 0x3b4e01b8426980f 0x1daa533c22914cd 0x22725f3cb9f17ce 0x6ec3db4ed5872e)) (q (w 0x3b7e38789869dbb 0xea45f4cbe9123d 0x3bd617e8e189dcf 0x15c42b583f117f2) (w 0x22741c6891f1642 0x3b9c76a88d712ca 0x1d8c015887d11e2 0x209276acc6907da))) (q (q (w 0x3b9e4528237044a 0x8ac1108231102d 0x1ccc56e4ee79dce 0x2bb61198aec95bb) (w 0x3bde44282311071 0x191421687670c51 0x3a5c59d4efb9dc6 0x103420980b710fe)) (q (w 0x2d5c3e38771021e 0x1a642b886770f72 0x1dac6af875d0eb6 0x10b42c885931646) (w 0x21d41a58ee30c8a 0x21cc5b5887b0e72 0xe0451e887e821f 0xd241cb8c1110ce))))))) (q (q (q (q (q (q (w 0x16146c588631d2e 0xccc3b184371626 0xfb408787350c36 0x12bc2888d12821f) (w 0x19fc3b8862a8703 0x2b3c21685910b26 0x18ae44f889b0826 0x2cee4c08a3d1dfd)) (q (w 0x2c2641c85f11611 0x255c4498a3d13d1 0x3bc06f840893d3 0x12845668f07146e) (w 0xccc29d87350242 0x2dac51b8ecc96d7 0x14ec39a81210942 0xe5c46d4b6b8666))) (q (q (w 0x3a5e4c688a1147a 0x1baa766c0dd1db5 0x2bd62f08bc515ea 0x333276dc06302b9) (w 0x14ec75b4db79b6e 0x333e6678d929d6f 0x33a77fc25f0529 0x22820b2c12302ca)) (q (w 0x64c6634f09872e 0x9fa788cc6d07e6 0x91413c4f1380aa 0x3c6e05b87a29e2f) (w 0x30e2615cc091855 0x64c5a74c39836a 0x3c8e1c588c49e3b 0x2584247848d1b89)))) (q (q (q (w 0x3c9617c86cc9b8b 0x3b72563c511158d 0x2c3c57a4edd836a 0x19b42fc4af5885a) (w 0x2aa639a8aa89e57 0x236a754c5711d51 0x2f7c09e4f099e12 0x3c46788876c97bf)) (q (w 0x222a75aceb510d1 0xe2c4434d0f9a1e 0x334a799c38d1e63 0x235279ac3f70376) (w 0x269a79bc86711a2 0xfcc2c982d71c32 0x1ce4589876b07e2 0x269e590856b0ae2))) (q (q (w 0x269c1f882d71715 0x1ce43b58ed50b62 0x10c0938096934f 0x386603182929717) (w 0x812623c333188d 0x1204672420585d6 0x33963998e7485d7 0x1422729c72b1ca5)) (q (w 0x1cbc19245098e56 0x39263978e48864b 0x279a73ac72d1d15 0x1c3c5334e8b84ea) (w 0x47e2d8811e94cf 0x3b32761c7351d85 0x17c455c4ecd81d6 0x3ce60f08dcc9573))))) (q (q (q (q (w 0x272a718c72f1c61 0x1bf472349cb8ca6 0x136638684d89c8f 0xe026c3c7251b0d) (w 0xcfc0b243818e4a 0x2dd63968b7482cb 0x39926b1c6fd1ac5 0x1ccc7484e658e66)) (q (w 0x29e60098a789d23 0x2e4a767c7211d9d 0x1b5c3b246438c86 0x2e4e0048e588ecb) (w 0x232000c2750001 0x148c716408d9ad6 0x38b63888ea28a47 0x389272cc0091cbd))) (q (q (w 0x12ec6574e258e5e 0x39363998e4c995f 0x3a9a72dc0091cb5 0x6b475e4e5f8e66) (w 0x3a9e3928f2c9d47 0x33826c7c70d1b1d 0x41c6844ce18912 0x1b6e36d88089a13)) (q (w 0x145a404c7111b49 0x35ac75245178e4a 0xbb619e82ec9b4b 0x13c26e9c1ad1ba5) (w 0x123c24e44f18e42 0x1c862928d3c893b 0x39c255cc70d1571 0x143c7674d3d8e5e)))) (q (q (q (w 0x190e39386429ce3 0x3962046c33b0119 0x1c347264e598e66 0x1176388845c9c9b) (w 0x2de228dc51b1a11 0x1c9c65a4b798c96 0xfc40508f1c996b 0x1d143b68d0987e6)) (q (w 0xd62752cc9f1246 0x3af60c78bef0dc6 0x3b3e00780191809 0x32163918c8515dd) (w 0x19c633882090bf1 0x18020d3c733034d 0x1bec5154f1d8cfe 0xe344364f2d819e))) (q (q (w 0x3b542d88f110752 0x1c5c39c886310ea 0x1a041d48eb49e77 0x21d438b875b134e) (w 0xe344314f3d8e72 0xea47a0c86d1e7f 0x219438b870f021e 0x3cf443f410f9e76)) (q (w 0x3802087cf3b021e 0x9d430d838b071a 0xe3444f4e018c8e 0x231a700ce011e77) (w 0x22344e08f3d872e 0x2fac2f08f110752 0x3d161d48f109e87 0x38047a18f479242)))))) (q (q (q (q (q (w 0x191c76a85b117d6 0x2e1a700c7390e2e 0xd241b580d1150a 0x9fc44d820d048a) (w 0x3bac33b8ac10502 0x2ba43ad83a10766 0xe3444383011762 0xccc76a85b10716)) (q (w 0x2a16387871718da 0x8341808eed15d1 0x3ac1cb8349118e 0xccc1d983a9111a) (w 0x2fac5428f1118da 0x1c3c38b8ed50b62 0x2a163238e010e72 0x14a44a98b6b1161))) (q (q (w 0x18ac1c04b878a26 0x19141c6862b9136 0x2fac7818b6b13d2 0x1d8c76a8b871abe) (w 0xd22700c71707da 0x8cc6da8a671992 0x29f444286770cb2 0xccc700870f071a)) (q (w 0x33260878a850e72 0x22cc45583a9134d 0x32b43114e018e2e 0x10b468487670752) (w 0x14a43158b3b0702 0x16c45f58d5f13d2 0x255a315c7171daa 0x18ac4f4c6450c7e)))) (q (q (q (w 0x1ce43b18e0116d6 0x2a141f687171daa 0x3ac06f8b088c57 0x38041198db50692) (w 0x1324664862b0e1e 0x43e0878a850666 0x18ae4318a3d0fb9 0x219c1c68c0f10d9)) (q (w 0x218c315887f026e 0x2b741d089a68c57 0x21d4440862b10ca 0x3cc2315c7170666) (w 0xdaa3eec38d147a 0xe841d98eeb1e2e 0xc045d88ae918da 0x1f763ee8f3a950b))) (q (q (w 0x248c1d48bf51d49 0x2fac7a288c69613 0x2fac7a2888c9677 0x2cec1cb8b6b8e72) (w 0x32b639c8717147a 0x1f7465689691e8d 0x1c5c39c8ed50b62 0x8347198a7c8fbb)) (q (w 0x22844438733150a 0xccc1c5838d112a 0x8345424cad8e1e 0x3ac5f58b3b0692) (w 0x2c245b58733026e 0x1ce43ee870f195a 0x1c5c1998ed50b62 0x323413d462b8c56))))) (q (q (q (q (w 0x3bc11e83488fbb 0x3ac7638e96950b 0x2c2619988a1117e 0x397c1108bad0119) (w 0x221441c865704ce 0x1ccc07580df01de 0x2d64031808c9677 0x3c143998eb704ce)) (q (w 0x2cec3998f0706ea 0x2b6a046c3ed0ec6 0x39c42f4b3b88e6 0x1846b64b5981f6) (w 0x19d4179827096d7 0x217a138c2af18fe 0x172157c0e501ee 0x2e6c0c4405d81e2))) (q (q (w 0x91e026824698ff 0x1d443a98e3b09c5 0x33541b44c8d8e02 0x2c8c1c080ff0ece) (w 0x1012656c3a1085a 0x183c6728cc9807a 0x33562f6865315b2 0x380621280f109c9)) (q (w 0xbac214847f0599 0x37862f78de09c67 0x4246428cbf06a9 0x151c25a84f2997f) (w 0x3a5e25a84f49cbf 0x138c59680e50809 0x3ade07d88389d4b 0x2bba776cb2d1ab5)))) (q (q (q (w 0x92c5374cfb99f6 0x3a94273424b8e8a 0x2f9e3918be69d4b 0x25a67dc10919f5) (w 0x179c31149ab9356 0x1d4c71d4f038cbe 0x3c5e3a9870a9e0f 0x3cc607d80e70035)) (q (w 0x128a79dc68d0c1d 0x251a7a1c7b51026 0x77451549478ea2 0x1a0c33e88109e8b) (w 0x3d26239880c9e8f 0x3d2e53e8b211a1a 0x31d27a6c5691e8d 0x29f459084730a8e))) (q (q (w 0x3d3e346861298eb 0x27ee28589fb0ac5 0x22227a8c32915dd 0x2292790cf331e42) (w 0x32aa7a9c885072e 0x29b41ac4cab8b16 0x3d5e63e87a29eab 0x201a7acc571100d)) (q (w 0xccc5604f5b8cbe 0x3be677c891c9ebb 0x248c7afcadd1155 0xe84087862b1e66) (w 0x3d8619983af0752 0x3d8448d838b11a5 0x27aa7b0ca3d0752 0xebc51e8f611e46)))))))) (q (q (q (q (q (q (q (w 0x1ee45f98eb09e47 0x3c844704bf397d6 0x3c8c51e83a91ec3 0x23141c7888a9e47) (w 0x18ac046898c9ec7 0x23cc485887f021e 0xea479189791242 0x43c3154f23875e)) (q (w 0xac76a88788c57 0x3b5638b876307da 0x2345844f239e46 0x3d7c584408d821e) (w 0xe84199862b021e 0x217a087c3a9075e 0x269a584c0110012 0x269e39c87171e22))) (q (q (w 0x1f6c0e24f5f8b62 0xb5c0508bef0612 0xc263b583f107e6 0x1f6e56782c11795) (w 0x3c462d887391e21 0x3d7a0b6c56502d9 0x15ac2b34c9f993e 0x3c8c64f8ed48acf)) (q (w 0x25747918f10993f 0x3c4664f87171daa 0x327c7afca3d12f1 0xc2638b8308993f) (w 0x3c8c76a85b1193e 0x21a264fc7391e22 0x3c46431886d071a 0x3b542d889a70752)))) (q (q (q (w 0x23446e249a790ea 0x7dc12a4f239202 0x3d1c6568efb0fce 0x1c5c47788e711ea) (w 0x2c842b58a7d011a 0x23ba0fbc3b1075e 0x2b740fb8513170e 0x1d8c1f6833b11a2)) (q (w 0xebc39c8f2304ea 0xe3444541f78742 0x3b540fb8d0e970f 0x23820fbc3af134e) (w 0x7dc47c810f821e 0x7de1d783a9134e 0x236c40386611959 0x18c5244cad919a))) (q (q (w 0x19641178a471b46 0x32b479b4f659c2e 0x15c453e86771eca 0x17ec38b8b210ad6) (w 0x32b619d83a115ba 0x32b4289852912a5 0x3c8c7b183a111a2 0x7dc39c83a1193e)) (q (w 0x2ad2656c9a7075e 0x291c7b28b5500c2 0x231c347822f1c2e 0xebc0fb8cad11f2) (w 0x19644d383a10752 0x1ee43ec41f7993e 0x34341828bef038a 0x15ac2b883f107e6))))) (q (q (q (q (w 0x1f6639c87171642 0x1c5c5f58ed50b62 0xc22656c1f70e72 0x9d476a85b10e72) (w 0x2faa0fbccad03ee 0x2fac3ec43098e2e 0x27aa656c7390e2e 0x29f2087c3a9021e)) (q (w 0x327c2fd876b1eb6 0x15c42b587390e2e 0xc2639c83091642 0x3c8e483862b11dd) (w 0x22ac454808d114d 0x22cc3ec83a9075e 0x10b412d408d8b62 0x110c13f8c090fce))) (q (q (w 0x96e47386511e8e 0x338412d862b170d 0xfdc2b58eeb14fa 0x13bc2898dc51642) (w 0xecc1d783010e72 0x7dc046810f0762 0x96e4d38ed50b62 0x239c1b9865115e5)) (q (w 0xcec31581210e6a 0x18ac4748ae91dd6 0x43c12d8f231a1e 0xe841d783b30762) (w 0x7dc04683010b62 0x16c46568ed5134e 0xe3c48a408d9daa 0x43a0fbc8cd1126)))) (q (q (q (w 0xc2404689a71e42 0x32a4308408d811a 0x96e2408ed2821f 0x17943028cf90c01) (w 0x97410543098ace 0x120639c8bea84bb 0x1c5c2408ef507ed 0x18ae59085710ad6)) (q (w 0x343431581bb1411 0x2c842b585711e42 0xec41d987170902 0x15c416b8b8c8c57) (w 0x2c8453e876b0ad6 0xfc405084810e72 0x18ac16bc3f3036a 0x3cf4446462b8e2e))) (q (q (w 0x3cd23ecc62b0752 0x2bce1d98d0d1dea 0x15c457987d911c1 0x12041d48b210ad6) (w 0x1c5c16b862b0e2e 0x18ae3c88a5a85af 0x11c43d347d98e9e 0x1d743b08b250e76)) (q (w 0x7ec4da4af39b82 0x1d820fdcdc114da 0x34e450485710cfe 0xb541fb4b8d9b82) (w 0x32a62b88ef497d7 0x2c943b084711de9 0x14b41d68dc11952 0xf1c3dc87f49953)))))) (q (q (q (q (q (w 0x228c315889c995b 0x33e61ba838d1df2 0x34743c3872f120d 0x15b467c4d0f8f22) (w 0x2f363a78bcc9b8b 0x6640ce8a771b89 0xdd41d08571195a 0x37165e68d0d1b82)) (q (w 0x96434f843d10ed 0x1f9441a87ff083e 0x1144405801f03f6 0x66409e8139177a) (w 0xb0415e8cad164a 0x1b5c36f86830d02 0x34346e2875d0ec2 0x32a429683751b82))) (q (q (w 0xfdc79982d70602 0x1a0c3b041fb97d6 0x21c4503859684b3 0x323a21ec2d7075a) (w 0x2c5c3c3466f8cde 0x281e2b8825890ef 0x6fc1d082d719f1 0x3fc1924b1783f6)) (q (w 0x1ee440f859714ee 0x10f41c688a31116 0x2c5c6e08d0d140e 0x7ec0df81b505ae) (w 0x10f63288f1283f7 0x3ccc16b8bcd03f5 0x28362ae8a0c83f7 0x258258bc71b1975)))) (q (q (q (w 0x12342968b170fb2 0x1f6616b89710916 0x1f644b281bf1805 0x7ee0fd83a10a5a) (w 0x2452315c3a10c55 0x1e24395892319ee 0x247443885850f22 0x18ac0fd83a111f2)) (q (w 0x3bd46308a088c57 0x15c43e587d99a1a 0x37043ae89011116 0x1cfc1d283a70746) (w 0x1cec678462b8c56 0x37043ae8b25014a 0x15b429685bf1832 0xeac1d687cb837e))) (q (q (w 0x7ec48b88f9123e 0x1a943c74bbd8c56 0xe8c3e88908979b 0x18ae3158bbd17d7) (w 0x1e243c385a51c41 0x10b448a4bbd8f22 0x16143528b171246 0x296c3c48787123a)) (q (w 0x7ec397852d0f22 0x1fda630c62b0742 0x14b416b83c715e6 0x67429347f78ada) (w 0x6fc60c82d50fee 0x31843fbc91f0a4f 0x18ac1a581fb122e 0x477a89a498c3))))) (q (q (q (q (w 0xe044494ca98132 0x32a40ee889b1142 0x2582654cdc10992 0x2e5a656c48b1976) (w 0x32a41fb81b30a82 0x1d742b28571195a 0x1e1c2c286a51ca2 0x1e445de8a5b0f12)) (q (w 0x2d9429684c9025e 0x1cfc397833305ae 0x25943ec8ba49953 0x37043ae856d0ae2) (w 0xe9c6548cf18e7e 0xe843158c61074a 0xe5c46e462b83f6 0x1d7445185710fb2))) (q (q (w 0x249439f89711b82 0x24941d283a705ae 0x7ec16b862b18c3 0x1bdc3808df08c57) (w 0x15fc4e34ca98b42 0x1aa44d14dc59346 0x196a710c78b0bb2 0x9ac23d86d10d1a)) (q (w 0x15042ee89a305ca 0x388232dc57f094a 0x32a2769c4a50afe 0x1e2c76986a50086) (w 0x3b4a76ac7910b42 0x247443885851096 0x23e46e5888d1daa 0x3b54445484b8f22)))) (q (q (q (w 0x3c8e3a5874d17aa 0x231479ac30f0da1 0x1f6433b85a50ef2 0x222c6e0875b1da6) (w 0x24044248467094a 0xe941d383a317aa 0x7ec1d087911096 0x18ac3a5874d0e6e)) (q (w 0x372c76a888c9097 0x29dc07f836c9e6f 0x22347698f3d8b0a 0x1bdc6e58f37123a) (w 0x1e4438182d716ca 0x24ec0688d1e9eb7 0x115477b80710692 0x3fc37787031daa))) (q (q (w 0x16843c586a51952 0x1c613a84a90f22 0x347e44b8cc51c41 0x1bdc55d8a8f00e2) (w 0x49c3a5874d0e6e 0x32a45c584a9024a 0x16843c586a90d4a 0x6cc6ea40718f22)) (q (w 0x159433085d90f7e 0x1d6c6e0875d1b86 0x221445087190c8e 0x1cdc2338ed5112a) (w 0x32a407f869709de 0x1e442d0878b0d4a 0x12a40388d1f0a5a 0x1a946548b8b0132))))))) (q (q (q (q (q (q (w 0x1cdc2d0878b0d52 0x2d94296874b0e9a 0x49e3c8870305ae 0x16943bc8a8f1661) (w 0x2cc62a085d28f7f 0x150470f4ca98f22 0x1efc65484a5112e 0x1d743ad85650cee)) (q (w 0x1cdc264812f1ace 0xb5c5b2874b0e9a 0x22f23dfc7910e06 0x1b42654c8a51476) (w 0x161c3684d1f9362 0x40d9875b0cee 0xdcc07f8a771172 0x3b4c2c287790cb6))) (q (q (w 0x1bdc264812f0afe 0x1c0c16b8b650e6e 0x161e25287bf0f22 0x1e442d287791e69) (w 0x159433b88871662 0x1d743ad88950fb2 0x119c25285871b82 0x2d9439b84c9025e)) (q (w 0x49c3c8870305ae 0x3a046388bb28b0f 0x1eac5c686771e8e 0x1fec6318dc10eb6) (w 0x2f8c74e8017080a 0x49c3df8587001e 0x7ec7ad83a5074e 0x1d3439b86ef0dfe)))) (q (q (q (w 0xe8416b8b650e96 0x161e425862b0e06 0x2fac39b82c7123d 0x1fda315c62b03f6) (w 0x18ac1a581fb122e 0xe9c678462b8b0e 0x31842c3862b074a 0x28220fdc2d703f6)) (q (w 0x5b45dd458792c2 0x3b4c37d86a315e6 0x22243c4878b1046 0x42453b85850b2e) (w 0x1d3c3c88a5b11de 0x370442388e911c2 0xe8416b83a3075a 0x237c2d8852d03f6))) (q (q (w 0x1f2c478416d83f6 0x237c1d583ad11d2 0x239a0b6c1fb02da 0x2c5c47a862b885a) (w 0x1e1c47785850d4a 0xe843c88a5b0f12 0x14b40fd816d0e5e 0x3b4c79e88ee8cb7)) (q (w 0x211c39787911daa 0x1d343a58bbb0e06 0x5b41d0865b1112 0x64460a465b83f6) (w 0x1f662468cac8f97 0x23a40b6834b0a4d 0x1f440fd865b11e2 0x5b60fd865b11e2))))) (q (q (q (q (w 0x149e0d5855d0b55 0xb5c0fd816d11ed 0x83c1248bbe82db 0x196e00b8ece83f7) (w 0x81c3858559098d 0x324c1378207802a 0x1196232865a898f 0x1cbc3c484c706e5)) (q (w 0x196e34b8b7e898f 0x1fde48f83a31211 0x3bd2425c54d06fd 0x2dfe5038b319b82) (w 0x1a8c0944bb387e2 0x271c2bb8dc50253 0x15fc60d4bbf9346 0x1e14351846517d7))) (q (q (w 0x306e0b689c8982b 0x2fac4898e3f175d 0x16843c2888d0d46 0x26dc58d4c618e5a) (w 0x318452d82f50352 0xfcc0d987911a3a 0xfb448e8c1b123e 0x5b41f949b782da)) (q (w 0x1fae15e87ea98c3 0x1b42638c4c11ae9 0x19dc5f584a5145a 0x134a516cbd50eb6) (w 0xdec0b08dbb0a9a 0x3b743d587cf0e92 0x40409882d30376 0xd5c61383f307e2)))) (q (q (q (w 0x1c74296816d06b2 0x11343f544d38652 0x1d6c08082d903e6 0xde426983f11b82) (w 0xd641ab8c2706f6 0x1cfc0b683290e3a 0x165c16988268203 0x33ec43883550916)) (q (w 0x175a0f9c5150212 0x29040ca42d98a82 0x65639f816d06f6 0x228ac5f1183d) (w 0x1cdc3ae4749998a 0x15942bb8c150fd7 0x1cbc59589a3138e 0x1cbc6b5882787ca))) (q (q (w 0x2a4c60a4a418666 0x11c69d850b0e02 0x4402180090026 0x35aa413c72f104e) (w 0x245c5044c158666 0x1d84238873b0e7e 0x42b28b410eba 0x3cda60fcdc10992)) (q (w 0x324e52d8f230202 0x258448384d31df1 0x2fac6388bd489a7 0x21241f489a30352) (w 0x347408086a30d52 0x324c2d083ed136e 0x372c5498bea936f 0x28b2638c16d0202)))))) (q (q (q (q (q (w 0x1d2c3bd8c711092 0x324c4db87370e9a 0x247a3bdc7910b42 0x26de60d89090202) (w 0xe344db877b09a5 0x24045bf88c489a7 0x37040da81bb03e6 0x134c38d83f307e2)) (q (w 0x306c0b682d7072e 0x22345d98f2089a7 0x22541f98101036a 0x4060b684d31116) (w 0x16845208f370f11 0x1cbc48f8ef90f22 0x2f8a269c38d1836 0x296c769874b00e2))) (q (q (w 0x1cbc6a68c150b42 0x8cc4de40718f22 0x4ac0668d690e16 0x1e241b686a30b4a) (w 0x22e43df8add1a1e 0x1cbc1a5812f00e2 0x1c63c8852d0666 0x12a445c8a8f1a3d)) (q (w 0x290459585a10f06 0x30543c8807107ce 0x2b436940718e5e 0xc841198659053a) (w 0xd245338c4e819b 0x1a044c382330cb2 0x306c39f875b0cee 0x1cfc03888bb174a)))) (q (q (q (w 0x1c660d833309a6 0x134e48b8b7f118d 0x13bc3ec81b51661 0x106c11988d88f7f) (w 0x35440b8a1f1ad2 0xcbc3d049b7803a 0xb441bc837d0662 0x3d4c65189b7134a)) (q (w 0x1d742b887d90f7e 0x6d40dd84d30e7e 0x1c6c1f983f11b82 0x5b4097807109de) (w 0xe5c1c6852d0e5e 0x134e0b68bb080e3 0x2fd45fc81270f11 0x231c3c885a1104e))) (q (q (w 0xccc39784d3174a 0x5b41cb838d1836 0x49e0b6839710b6 0x6cc0da82ff183d) (w 0x49c63183f307e2 0x5b4097838d00e2 0x1e8420a889280e3 0x1ba4198832f09aa)) (q (w 0xd241bc837d01a2 0x22144d2822b05a2 0x1cfc3ae85650002 0x2dfc7908887111a) (w 0x37040d981b50376 0x1c444a83f307e2 0x5b4264812f0a5a 0x2692038c1010666))))) (q (q (q (q (w 0xfc40da81bb16fe 0xdaa080c16d07e6 0x15942ec412787be 0x161409884990f52) (w 0x10b41c084f70886 0xdf60d984af0e4a 0x296c68e83e30251 0x13bc3c8874f12d6)) (q (w 0x6cc5f5877b0b42 0x1e4427785a118c2 0x7cc46f41299112 0xfc46e081b50376) (w 0x4a44778b4507e6 0x4a62d8816d05ae 0x4a4269cc1b11e1 0x1dee41185968253))) (q (q (w 0x23823d0c0710251 0x45419280c1032a 0x2382060c34b01fe 0x7bc0f88b4706ee) (w 0x924312827d0d2e 0x34c67981610bd2 0x1f3c3e480c1155e 0x4043db87a500aa)) (q (w 0x3704322871911d2 0x5b41f981bb036a 0x1d747ac875a8183 0x370436f85e10bce) (w 0x23bc2d080c0832b 0x3494080805506fa 0xfc40da8b7f032a 0x14b438c864507e6)))) (q (q (q (w 0x5b447488e711ea 0x16141c040c18f22 0x2fac3a58bba83df 0x1e442d08a551cea) (w 0x161453b41f18d4a 0x159451085d70262 0x2c7c47984131682 0x7c42a0843511de)) (q (w 0x1e44264812f0366 0x22240b683f311ce 0x134c3d080710182 0x68c1f4407180e2) (w 0x7c63948cfa8183 0xdde26085a713f5 0xdf63978b2b1779 0x2c923d0cc1b1311))) (q (q (w 0x224c20983f308b6 0x25c5df84a9113e 0x10dc2858043035a 0x1aa42d0879109de) (w 0x6b42868d00835b 0x347452d8791086e 0x349408041ad8f22 0x261c2f0863f07e2)) (q (w 0x1e840b689651ba2 0x4d4220445b9836 0x192c2098c6106aa 0x14b40b68909130e) (w 0x4bc52a81ac8f43 0x1bcc37786ed02da 0x1e820d6c0710e1e 0x18cc2158955048a))))))))) (q (q (q (q (q (q (q (q (w 0x116c32b86a5161a 0x1bb43788275035a 0x116e0388c1b0e1e 0x6ec5c682ff07e1) (w 0x25944c38c61036a 0x5b422d81ad1176 0x6b60388c1b0e1e 0x271c2b28a391225)) (q (w 0x133c5c58c610366 0x347435486ed0b42 0x1bbc3c88a5b07be 0x168452a8df100e2) (w 0x1c437986ef0dda 0x2e320d6c1ad08b7 0x6d40dd83f11a4a 0x1c642f0863f18c2))) (q (q (w 0x128c21f47a182da 0x1e743de88130866 0xfcc69c81bb1016 0x192c6e08b250ae2) (w 0x128e60d816d0826 0x25944c387a112aa 0x13bc0d6852d1836 0x134a0d6c0710e1e)) (q (w 0x6b60d6812908b6 0x116e04b8a5d1aad 0x1e84251c4a312a5 0x1ea629681ad1302) (w 0x1a9468d86571355 0xbfc48688a90f22 0x21245c687a1059e 0x37043d481f31216)))) (q (q (q (w 0x6ec38787d907e2 0xb5c6308129036a 0x14b403886ef02da 0x4a60d68b451836) (w 0x2e341aa82d307e1 0x261c63081b50376 0x2594484870f0212 0x306c0b688f112fe)) (q (w 0x4a603881ad0252 0x25843d0852d0945 0x23bc3878981035a 0x17720f9c1ad00e2) (w 0x4c45c785650a82 0x2ef42c284a914ee 0x13240978b650f12 0x1bbc37686f505ae))) (q (q (w 0x6b463081b30252 0x128e3c8807103e6 0x1b4c254885106f9 0x4041c08d250c7a) (w 0xb6400085850f06 0x2e3c5bf8565032a 0x6cc37784c9025e 0x6b43ec8c61036a)) (q (w 0x14b438d83f105f2 0xf7c3c8816d00e2 0x159457941018252 0x16142cb82d91046) (w 0x128a16ccdc10992 0xb6453b81310202 0x6cc0da87d90f22 0x4bc16b81ad1836))))) (q (q (q (q (w 0x7cc38d8c610a5a 0x263438788f48203 0x15045cb837c8947 0x4042518b1f10ba) (w 0x4c42158b8f0aca 0x1e4416c8a77162e 0x1bbc16b84c9025e 0x6d40d98c1b0252)) (q (w 0x1c6c03887d918c2 0x4060d6852d03e6 0x1c40808edf09a5 0x2f1c40541019836) (w 0x4c45ff8ac70f42 0x34e416c8a77162e 0x6cc0da87d91b82 0x14b416b812f18c2))) (q (q (w 0x1e4438d8c1b095e 0x7ce08081f3035a 0xbfc45d82671cad 0x26245c686a507e2) (w 0x31843d081b50376 0x5b408081f312ca 0x6b403886ed0de2 0x5d2038cc1b0252)) (q (w 0x2eca080c943071a 0x25c40b68c61036a 0xe5c46e82d700e2 0x23dc03882d71146) (w 0x2302038c07105ae 0x8a460241299e16 0x5d6695861682db 0x31ea0d6c6590531)))) (q (q (q (w 0x1cf467441f38a6e 0x1a044bc42d79016 0xdf6111829485b3 0x3cea269c2671ca9) (w 0x161427c46f19c76 0x14dc5c847a181fe 0x1efe19f882a8f53 0x1e3a409c5771195)) (q (w 0x1a2c5a448278e06 0xcfc54c845e9057 0x1fbc4e448518e0e 0x216e0df83f7060a) (w 0xdda489c0711bad 0x232c21b874d0aee 0xfcc44c81b317d6 0x1cb42d08b75099e))) (q (q (w 0x2bbc1ab8975048a 0x244c48d83290746 0x25dc482871d025e 0x2574482885b00e2) (w 0x2ff2489c07111a6 0x204c4e3496b8e9e 0x25ac1ce81dd1b8a 0x1cbc2d08e73099e)) (q (w 0x250a409c3331ace 0xc940648c770566 0x1d6c76382d88567 0x1f34159891b0e7e) (w 0x4bc4098ca31132 0x1cbc03888d307da 0x402159c3331ace 0x1efc1b585a70cde)))))) (q (q (q (q (q (w 0x1d3c1ef87890f0e 0xb62080c3330e5e 0x23b2409c677137e 0x1d6a489c0711226) (w 0x40448d873f1026 0x30546b38e730112 0x1cbc03888d30666 0x1a3436a41019226)) (q (w 0x1c408088ec9027 0x1d3c43b89428203 0x2fe440148778e5e 0x21dc48d873f1007) (w 0xb54182836d0192 0x4bc4e48c190742 0x1cbc03888d312ba 0x21dc159897690ef))) (q (q (w 0x4bc1998c151946 0x1c408089130e5e 0x25da080c07111da 0x234c4ae885b0f22) (w 0x10ec30042b380e2 0xb6409e85e1178a 0xa74322865912f2 0x91438c805f12a2)) (q (w 0x3fc4bd8f191082 0x2b743df8abb06d6 0xc8439783df064a 0x17e1998d671ce6) (w 0x19641a48a670f99 0x19dc16c870f0466 0x246c39f875b1132 0x1c41998c1500be)))) (q (q (q (w 0x17e29981bf0e5e 0x2c2a16cccc31d4d 0x1d6c3ae87b70d06 0x3fc16c873f17f2) (w 0xe8456e836d12f6 0xfdc18282fd1392 0xccc02f8d0d12ea 0x25dc0df853311da)) (q (w 0xacc482872f0f22 0x1c44ae88d30202 0x12a47448b7480bf 0x1ea42e981a1086e) (w 0x38a40f984cf1a4e 0x168425d8a1d0e5a 0x1dec27a41018a6e 0x225408485210f76))) (q (q (w 0x1cf45a281f39136 0x13d2159c75b0dc2 0x148439e84b508a6 0xb6644d8dc30212) (w 0x16c43b182b30d06 0xeac1d68d0d168a 0xace1c68ed707e6 0x1425b8cd704ad)) (q (w 0x1f0c3f1835b01b2 0x1e943db89df0656 0x4e409e83ad003e 0xfdc18282fd07e6) (w 0x247448b81090a42 0xace5a280710566 0xacc229cb8711f1 0x1a0c6d681f28567))))) (q (q (q (q (w 0x7ce68682d90892 0xb661d582fd07e1 0x165c27a41f383e6 0x13d2224c6e10e7a) (w 0x1d6c7a384b50a8e 0x1eac41184490eba 0x245c08484498f76 0x274c16c838d123a)) (q (w 0x16c43b1812f03e6 0xacc0da81bb08a6 0xe8c4e741f3968a 0x2432159c73f0652) (w 0x203458f8e5f085a 0x1d6c34086831216 0x10d447f8d0d0eba 0xacc48089070a42))) (q (q (w 0x16c403881f30e7e 0xeb44d241f3968a 0xfdc1f9809d0756 0xe8c5774453827a) (w 0xe34463877b8652 0x7cc46288d5110e 0x13e20f9c05f0202 0x1126224848b091a)) (q (w 0xc1417e83f3075a 0x23bc084852107ee 0x1ea65a285b10ec6 0x42429082d90891) (w 0x1ea40da81bb11de 0x237c5a285b10ec6 0x17c08081f31186 0x247c48b885a8203)))) (q (q (q (w 0x1ea67378f4e83e7 0x541048a0d0709 0x17e411987a88413 0x1c2c31e838d0412) (w 0x169c23286a50976 0x1cb43c386a30f12 0x8263a78711066a 0xe164c4896d10b5)) (q (w 0x1a5c1a982090c49 0x1c2c2ef83a10f0e 0x1cb43a784bb066a 0x2f437543538e22) (w 0x1edc77a879f0e7a 0x188c1a682510916 0x4e400f820913b6 0x119c1c28353027a))) (q (q (w 0x1a8c2d385df08ca 0x1e2438586970d4a 0x7cc3a783350f0e 0xc141d083a3075a) (w 0x12ec39683f707e6 0x82638e82d90e22 0x2f5c128c2b31d95 0x2eaa104c209037e)) (q (w 0x1fbc4638c3f0e9e 0x272460c83a10746 0x8241a6c8d7119e 0x7ca104c05f0e5a) (w 0x235c44e82b3071a 0x82608082090a66 0xc144788c030fdd 0x6fc47842b387ee))))))) (q (q (q (q (q (q (w 0x272447842b38566 0x26bc1a682b38566 0x404104872d025e 0xd360dd8ed68413) (w 0xd4e4bf81090891 0x6fc1c2cc0310b5 0x17e61d68c308893 0xb641a6844906a5)) (q (w 0x1c740978a650bf2 0x4240df8452869b 0xd3446788d511ae 0x8241a6c12f14ca) (w 0x200a104c1010ec6 0x24045c388f91932 0xd4e60c82fd060a 0x824462890911be))) (q (q (w 0x379c34f41018202 0xe8467c4209891e 0x7cc3a784ef0ec6 0x10da0f9c3850746) (w 0xe1639684fb179a 0x1fda0f9c79103e5 0x6fc5eb8449871a 0x22720f9c79103e6)) (q (w 0x1e440f989c904a2 0x7ce3c8812f135e 0x1e440f989af0565 0x280a0f9c101025e) (w 0x11bc30042518e22 0x28741c2850a8567 0x231c61f874f0b0a 0xe841d187ef01fe)))) (q (q (q (w 0x14cc1fb89c908a6 0x233c3c888d7037e 0x12ec396810103e6 0x1e441a641f380be) (w 0x7ce08081f30ec6 0x23143c883531211 0x40608081f311be 0x7ce25d853704a1)) (q (w 0xdaa128c1911c21 0x1914313434d8666 0xaa1a9c71b085a 0xdaa229c1e31d1e) (w 0xa722fcc1fd0402 0x1eee11987a98cb2 0xfc416882bd1349 0x1cfc3ad8379058a))) (q (q (w 0x198c2a68f48857b 0x1d6c1bc837b0eba 0x12f40bc42d18e7e 0xa1405a4379897e) (w 0x2cac0fe82410506 0xe5c1b6836f1ad6 0x1cbc19981891562 0x284c09285428cc7)) (q (w 0x8c411084e7115e 0x5fc74189a30c5a 0x359c60a834902f6 0x3e439783330e22) (w 0x20946ee88169007 0x32c2411c83b1066 0x28d449048778e96 0x59420249139246))))) (q (q (q (q (w 0x1a044d44917811e 0x2324488893512d7 0x24824c4c3f312ff 0x1d7439f88c714a2) (w 0x15941c683971357 0x26de1998db2935f 0x26bc72787eb08c9 0x159439783330e22)) (q (w 0x5b23f5c5810af2 0xd246b589ab047a 0xe5c1c6856501f2 0xccc3f58701097e) (w 0x310a0b6c72f0e22 0x318c2b7856917ea 0x219c46b88c717f2 0x21fc40a89868fd7))) (q (q (w 0x22ac39f8ca8935f 0x34e468688d8937b 0x219c60c88d6938f 0x273c10b89ae939f) (w 0x26be4de87ed04f6 0x22b44378e231251 0x26bc4e7c8c9126a 0x219c4e488d6935f)) (q (w 0x21944e488ba93bf 0x22aa4efc9df1762 0x1faa4fdc8bd12d6 0x1fae45289ab138e) (w 0xdcc501cab10311 0x26bc1fb82450366 0x1fac4ef83a10602 0x25fc3f589fb12fe)))) (q (q (q (w 0x26be3408aa48fd7 0x283632689df842e 0x22fa50ec2290811 0x287e46d89371762) (w 0x13ac7278e770e15 0x24541a989229443 0x1d6c36f873f123a 0x268c74187ea945b)) (q (w 0x200c12085f907ca 0x10a422b84770cc6 0x35ac0b6839305d6 0xf41cb838d0e5e) (w 0x3e419987110692 0x332425f8a208cc7 0x5b433182290c16 0x35ac07c87110692))) (q (q (w 0x2872331c72f0666 0x3240c447eb847a 0x622064c1cd1486 0x3241bc812b1e8a) (w 0x12fc25d872f0a86 0x3aac50181528193 0xbc01a80c91007 0x1fac31683970482)) (q (w 0x12f41a48d6b097e 0xe3433184e509d6 0xccc397816d0e22 0x1cfc57a40c981f2) (w 0x236446388d5119a 0x26f41f88a1f0602 0x11947298e5112fe 0x52c401843500ea)))))) (q (q (q (q (q (w 0xe84595836f140a 0x1fac06485f903fa 0x12fc25e862d0a1a 0x139425687010976) (w 0xe341cb866309d6 0x1cbc0b683491ad6 0x3e438883330726 0x266c55b8f008193)) (q (w 0x233c46388d711aa 0x2a943038681118a 0xe8c5d8416d968a 0x236448589210483) (w 0x26ac4e3816c8bf3 0x25fc4de87ed0bf2 0x3b9c4b5885c82db 0x5b413a862d1936))) (q (q (w 0x205a2fcc4bf041a 0x2a0442a8a110482 0x8cc11e82291b1e 0x12fc1c983970bf2) (w 0x90607c871109d6 0x9240268f1b1b79 0x240454088ff121a 0x9ec14087f7074e)) (q (w 0x8341808bb11206 0x231456b8f088bf3 0x248a2fcc2390bf2 0x17e446388f902ce) (w 0x59e11c820d1d16 0xaf22fcc72b1869 0x22a41d183291942 0x22ac45288b31176)))) (q (q (q (w 0x59e119823902ce 0x198e11983931159 0xc0c17d810d1411 0x371c58a867d0d06) (w 0x93c216875b04f6 0x24cc49b873f0652 0x23ec48889311252 0x2d141c9892b1192)) (q (w 0xe344f381670cc6 0x83429c853d0a1a 0x182c2fc82330472 0x90421a82330c1a) (w 0xe34286853d0a72 0x25a470d41678192 0x271c2b486811216 0x244c4d5873f0eb6))) (q (q (w 0x1fdc19482d08bf3 0x25fc2fc890912ca 0x28d446d42d19226 0x834168c2d111b2) (w 0x1b3c14186348bf3 0x2e6c0a9460d8d4a 0x195c30646638312 0xe4c1cb816d0bf2)) (q (w 0x10a4233847f08ee 0x904206803d02ce 0xe3406484c9041a 0x14e421a853d0a1a) (w 0x9061328e7882cf 0x22bc7418c7f1725 0xa6435f8e568bf3 0x17e402080450526))))) (q (q (q (q (w 0x1c1c4c980c90482 0x1c441a483370dfa 0x1a9431d424181f2 0x23141d188c68bf3) (w 0x18364de83f315d2 0x24d446482171159 0x23940d9860d0d7f 0x9b445780930062)) (q (w 0x9040b685f9008a 0x14f4286838d0192 0x264c1c98539086a 0xcdc37e8707072e) (w 0x59c1a4863905d6 0x198a120c0f90e22 0x208c018860d0366 0x5b6175816d0d7e))) (q (q (w 0x17e60208061115d 0x28b416087ef1189 0x16144af8c3f05a2 0x300c12282f30f1e) (w 0xbe41d087f70526 0x1bf426483f71312 0x9d438883490e06 0xe345c980c901f2)) (q (w 0x20ca168c3970726 0xb4467f881712d6 0xd2419b83971326 0xe344bf80f90e22) (w 0x6cc0a483970726 0x9040b685f90cc6 0x14341c680c905d6 0x264c1c985390a7a)))) (q (q (q (w 0x18e42068337072e 0x3e438881670692 0x2ec40d6884282db 0x205c1d18041008a) (w 0x311c67f840510aa 0xcdc31c816d084a 0xe4c1a48993072e 0x59e38880f902ce)) (q (w 0x5620b6c0431e5d 0xde40c441ad9b62 0x6b403380a90112 0xf40b687eb05d6) (w 0x1c2425d834908ba 0x59c27284e713da 0x32407c8711071a 0x5b60188db682cf))) (q (q (w 0x2822120c2750201 0x1d843ae846d0e76 0x16ec0ce8c030b7e 0x1baa168c1bf0a66) (w 0x7c06c80bd0176 0x2a2205ec139027a 0xdca1bcc72f0cae 0x1cbc3c38703012a)) (q (w 0x17e632c8ec4812b 0x33a2306c25f14f1 0x4345e446639a1a 0x223a3f7c4f509e6) (w 0x1cac6a9480381f2 0x238a411c657102f 0xe5c43148039006 0x21761998a609087)))))))) (q (q (q (q (q (q (w 0x201a157c2af09d5 0x1d6c3ae84731e06 0x23960c88eea919f 0x21e2093c72f024d) (w 0x16d41fb4913934e 0x1c5c6868ef51d62 0x15a42b78739192a 0x21d4590884310ce)) (q (w 0x257e30d886910fa 0x274c43481f310c5 0xfc20f9c91312be 0x1c5c589876b18ea) (w 0x25961d4895f8e72 0x12824c4c73b1d59 0x1c7c0e4499b8666 0x398401541c99272))) (q (q (w 0x269e39f89109347 0x13e24dec7511e0d 0x4240f88cb31cda 0x28163248f129407) (w 0x1a1227dc4fb0869 0xee412546858e8a 0x287e38d88ee943b 0x31e0a080c71915)) (q (w 0x378a510c6ed160d 0x2202516c00d0452 0x360478e41f383e6 0x290625b84b51902) (w 0x110a521c02d1a91 0x1edc24d879f009a 0x141a52acdf71412 0x2b7252dc4c30236)))) (q (q (q (w 0x3632530c6571ac6 0x8544da4a65846a 0x37044054a81841e 0x2af2544cd0d140e) (w 0x15243754ab18bda 0x2b1e2978928957b 0x28c17081910411 0x16ec2dc89db06aa)) (q (w 0x141c127858501fe 0x1d8c39688fb13de 0x24dc21b81c91a6a 0x194429c85b104ea) (w 0xcd45ad41c99252 0x1cc42d889a310ee 0x15e45dc865d0392 0x14e427385650b02))) (q (q (w 0x2b1c47180f90e22 0x238c07c85391336 0x141e39588768393 0xd6c170810b14a9) (w 0x1b9c2f485e70db2 0xd4c58a86290b1a 0x1c6c127842d0a2e 0xe344bf465d8ca2)) (q (w 0x16042758423072e 0x19d243bc0f90e22 0x394c6b982050d8a 0x1d2c2f986ab173a) (w 0x59a102c72b1772 0x24dc43b82050af2 0x23ec49484350cba 0x24c438d802b0192))))) (q (q (q (q (w 0x16c413a892b0392 0x59a0e4cac711c6 0x10d425e82050b02 0x24c438d802b0192) (w 0x197449b85b10976 0x23ec13a892b1252 0x238c2d8802b0192 0x12ec498871b158e)) (q (w 0x1fac1a441678392 0x1c2407c8711109a 0x181c58541c9897e 0xc0c17d8aad0f6e) (w 0x273c35f868103f2 0x15428d81c9126a 0x12ec49889290ca2 0x59c43788e31256))) (q (q (w 0x24e20e4c2bb04ea 0x23ec58981f98192 0x7e2102cc5704a2 0x315c10288fb0e2e) (w 0x24e406488fa83f3 0x24e2102c7170e3a 0x23ec6ef80c91da2 0x269c3ad451b9256)) (q (w 0x2a045514877871a 0x4f40fc80b90a36 0x16dc2d9849f027e 0x13bc22084450866) (w 0x139c2758543081a 0x198c2b285690f7a 0xe34488873f0eba 0x15443b867d0d06)))) (q (q (q (w 0x16c449589290ca2 0x21bc56380f90e22 0x724471820502ce 0x2d420b3c8e31866) (w 0x15b4471875d0e7e 0x280a0b3c167125e 0x72638c8645085a 0x3baa0fcc68f073d)) (q (w 0x9ec140819105ba 0x3d343ad420587e2 0x5d4204451b8eba 0x5d63868705097e) (w 0x3a331cd2b08e9 0x23243bc6870d1a 0x25fe264808d80e2 0x266e11b82251075))) (q (q (w 0x1d7405f854d1675 0xd641bd82c50eb6 0x1cfc1d183290e3a 0x34f22a6c96d017f) (w 0x25b608c833f1de2 0xcf412f8e191a79 0x884118883a9347 0xdb241dc0eb12da)) (q (w 0xccc00a811917a2 0x283457d898c934f 0x22824c6c99b11b6 0xe34491499b8192) (w 0x22824e7c9651142 0x273c4c84a03871a 0x13740ba4991926e 0x266c4c84175897a)))))) (q (q (q (q (q (w 0x22fc4d3898c9337 0x228407583491076 0x22044c8872f0666 0x24dc4cd897b00e2) (w 0x220606f8b389077 0x236c45fc68119b1 0x192c20988a1072e 0x128c4cd897b12b2)) (q (w 0xe4c45044a39076 0x2aba251c4a31077 0x1cfc3af48a181fe 0x1be46f248db8d02) (w 0x25ee6868bf292b3 0x1d624c6c7451415 0x248a4c8c73d0ad2 0x24dc251890d0a9a))) (q (q (w 0xce450d44a39076 0x128e50184a28a9b 0x23d241dc68116f1 0x14e427344a38946) (w 0x97c1be48f58976 0x24360308d5c86fb 0x2a847478df51a79 0xc7c3c98b950e5e)) (q (w 0x1cb452685a89247 0x3a3c0a48a288b53 0x266e04d8442926f 0x3d2a4e7c20507ed) (w 0x385c4244a038b22 0x2400888389417 0x1a647a44a1b8026 0x1db43b58a7d0b22)))) (q (q (q (w 0x1c54429897f1642 0x29562d8873910b2 0x128a551c38d108d 0x37f400d4a5594aa) (w 0xe841e4885514aa 0x1ccc39a88591416 0x218400980090022 0x21c0488b1b1c92)) (q (w 0x21240218045011e 0x10c022892c9417 0x23c0438b1b1416 0x35aa022c8490122) (w 0x211c4248009188e 0x5540ec8838925b 0x54c0eb88389417 0x286c1c9884694ab))) (q (q (w 0x286c1f58e169437 0xdd4496872f011e 0x1164248091008a 0x2102424c0f31415) (w 0xe4c41c492d8ada 0x4c00480111417 0x286e50d884c955b 0x20e2557caad1099)) (q (w 0xa43004ac78f9a 0x6fc50d4af394fe 0x2c2400480110036 0x1545c04a1b8026) (w 0x2c6c1c6883895eb 0x441f983a315f7 0x23c04380130012 0x215450d80450122))))) (q (q (q (w 0x2ab400980110012 0x10c52a4a1b908e 0x4c50d80f30082 0x284250dc0090022) (w 0x214c41c838d017e 0x4c004801110aa 0x214e42380451436 0x286e13d809d04f9)) (q (w 0x6c3e88aa31635 0x21c04888531082 0x440098839011e 0x7640a948538012) (w 0x1c441f88391822 0x4c00480430022 0x213252ac8530082 0x240088a551416))) (q (w 0x31640224a0b8026 0x11c02185030b0a 0x12ec714872d10c2 0x23c5058a170a6e) (w 0x295642980870122 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(3,220454363217924),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(16,468400752277372933),(17,11953940565911115702281),(21,1144037463540572278),(22,972865490711134341),(34,1105974),(46,7969952794534355280005),(47,77076843194631911740080153),(50,8560158545546373832856),(51,92368641532036),(52,92369178402948),(56,5704785945),(59,995381289220677764),(61,73752887684684622807212180),(66,1824000733125787664),(70,116556756066369),(74,348491517697090588978451510142279854252102),(75,95668115996806),(79,436900846807162889),(87,7084346957107568115873),(89,1153052362330144913),(94,5598247143644374306629473311858710),(95,42885316042807),(96,7084410014100092207265),(99,100066363891861),(100,1148535015250239645),(101,963870387829194903),(102,9445804948356834074769),(128,77075736389987489166983193),(135,73753182904656193365115084),(136,14647102120587623063570),(139,959369535638675603),(143,116558433886297),(147,1148520721599053990),(148,9371761233344439263294),(149,963857191877664914),(150,963870386419851410),(155,127008962420909),(163,53198971810228306418278551),(166,10805747849),(178,7748456757111532191891),(179,864777446627999785),(180,104465886789671),(182,574473698731881201824223740037),(185,8080516166485946712196),(186,567040921077903856918271672452),(190,53330676506655),(198,122608365330550),(202,463925193149628460),(203,4501537032622733451283),(211,1040432131183288470),(214,65289890285392777876488328),(215,609131789255712101706524459157),(225,23576414872910430543740944),(227,1581100),(228,633902372935540777143270563865),(246,35667149065323534627414051),(247,1004359347591618633),(248,3247018808627530489881),(249,5608382211641445982232),(251,4832313388),(252,1067479018251911324),(253,463903200232415267),(258,2109608306843768292513470432419864),(259,5071211541164949221318197744296099),(260,4649079464410648657936),(270,3689546993468761587716),(285,8707894651364685750405),(288,9408659227293394673689),(289,574473093641755076055350182020),(291,193140711054053807001964789769),(293,4381532852079203354292626756427831),(296,396351403905458184),(300,6174646317),(301,14228693133),(302,68310876637340193592213667),(310,819750800968704162),(311,1035923583082487970),(312,41543162098846422859991187079067631779),(313,1035927981531652258),(335,102266728611898),(339,1040434329870999715),(343,4949452701291341560548644437032984),(345,3984965149814424313933),(350,23576451838470466994241552),(354,549474892626935839),(355,8188076117),(360,240188176235921611682650202128),(363,1783483733065187404),(364,35737819275309),(372,77380624464303882124443856),(373,15302434957),(374,5152341174138245890498852180754595),(376,7969961814379738636420),(388,17282012686477014632390436164749901828),(391,97318390186118),(397,1153052360249286801),(402,140200283398294),(405,216057726263300),(422,1107989974220185766),(425,463924643527991334),(426,34088551759894),(430,7248552021),(436,104465886920854),(440,609124836751509062139663032454),(443,5172633493307874108342654270357656),(444,1148544913740587177),(446,8560320675133026279587),(448,463922444504834121),(450,9408965496810155598014),(481,74356907723996135383285908),(485,869299743993495686),(486,436897548071370772),(514,887298196832829572),(515,109412279795844),(516,950348591616016516),(517,1022406185653944452),(519,76775201828336747751743524),(531,116561924366468),(532,125358017388676),(535,179226167279687),(536,179227241021511),(537,179227241136199),(538,1753287),(539,1884359),(542,328789163828887577),(548,67706561328499914720157759),(552,1824016129241759820),(553,76773209737630265895862390),(554,923326993851793540),(557,633902378359595158536289648774),(558,7969952806080905289881),(559,986377388634980484),(560,1058434982672908420),(562,75566940623005555088785586),(570,9003074083389556687011),(573,1153052362061488304),(576,8523792463),(577,9003078578194030895252),(579,73752444958323253211209881),(584,252563344060155608334577418256),(585,14499532685342140456964),(586,617050326775963686),(587,887268507200036900),(590,274854729019146898384798203934),(592,7969961814379671527572),(593,1884262),(595,999917878962077875),(597,123159329734800),(604,14647120165776485146642),(611,2854842514969503465088320041725565353170632854),(615,1153061708850094302),(617,1148544911861538985),(619,2109588495269298967992738181750792),(620,8560320693827207323812),(626,990910679573102740),(630,9002984002600916377748),(632,4685936913316762279977),(637,14967054535),(641,999917878962077846),(643,9408938485109069856946),(644,1153061708111863998),(650,9003074083387409195077),(651,31133418946813199529615398),(653,1837535724686655533),(657,55531847458889),(659,123160269340827),(661,3136275277845557878804),(678,959366236768223379),(682,9076793500193768792262),(685,74357940935343790536409266),(691,50033685340228),(707,529870376669163829950157144080),(708,123152349528105),(711,9002826357370357227653),(714,14905257468874591666192),(715,12913288357932669026334),(716,7099155351487940967603626408411166),(724,633902378359455550247449788550),(725,1008928926708973726),(726,1144037465621479582),(727,1144036915530088606),(754,30529029805962833669799940),(757,14905446649199623692322),(764,9445764404414980137129),(771,468429892825489444),(774,6752287546632903573640),(777,1062977070777794724),(780,553993337607725124),(782,36876591429803774273183794),(789,98962959425607),(790,7859263334438789087366),(794,1071984270166769830),(796,990909029164671124),(801,495452590638030889),(807,3726571101399275610120),(813,9408965512751395758175),(814,255044967790932804413021413417),(817,73752924587170621149184163),(818,4501537039771236974642),(821,292185285143085369019565654038),(823,131403183644839),(824,126459139874987),(825,75868766168444007664091299),(829,837768495260770336),(834,572022031244550199),(842,1067481769849749549),(846,1648378493627318318),(847,1648386740300103726),(856,1144045712696983726),(863,8412580083309285474341),(876,54429986775078),(877,74356870898046587466571838),(888,604185469892033728732838142157),(912,6510256148),(932,7822257244754672566313),(946,4686026994657910317094),(951,69826371108926),(952,3837319124235667931153),(957,391848905669009433),(965,1153061708313116862),(966,62870636635070971071570060),(973,213857293451268),(974,1751958535203831884),(975,216056316706820),(976,8227927965295285297222),(977,218255339962372),(978,1783468336479453200),(979,1806001730732277836),(980,1031421083033829512),(981,1842015131635269648),(983,3252489),(984,1153061708313116735),(985,3350797),(986,1751943139087859728),(987,1765453937969971216),(988,1769972933713313868),(989,1031423832282701960),(990,3252551),(991,1108003718585311379),(993,3252501),(996,3252503),(997,396351403905458196),(998,815240603533221972),(999,3219739),(1000,6510256187),(1002,3350811),(1004,963835197349601359),(1005,3800484189480675581997),(1006,609121814252163763774796668964),(1007,12953493548),(1009,3252519),(1011,3350823),(1012,3219755),(1013,8449559144797226287238),(1014,15301681193),(1015,19608181976366408559500213862661472272),(1016,4095654622005155168302),(1019,8264979114614571147327),(1021,89070240825423),(1022,12953493576),(1023,3252549),(1025,117110874480704),(1027,32947139744651717431099436),(1028,65289853518020815200002196),(1029,1783483732595425356),(1030,32040076413534074370113612),(1031,89070240825416),(1032,1837526928123871308),(1033,9445777926760882086064),(1034,436884901003075609),(1035,1148545463832297638),(1037,3837138964855463813125),(1038,69218936232255452798460038),(1041,1148544913740472486),(1042,756693807639068712),(1043,9408947493956987895987),(1044,1144003375592931454),(1045,9003069581441411424420),(1046,116560380665940),(1049,1026909785281298532),(1051,29017097570010325294702608),(1052,89070912028804),(1053,454910296507916324),(1054,963859390498111574),(1056,954852191243370580),(1057,99517413392408),(1058,98966919331972),(1060,37388918909342314292574918351898345604),(1061,4501424438782214946858),(1063,126456052408487),(1064,4706086070781728003655163123613830),(1065,1835143),(1066,864780198695960640),(1067,819744202422255670),(1069,29319329110494471545749529),(1070,9003042532902391062676),(1071,729666712316706840),(1080,423386199433338905),(1083,130307497607301),(1088,6752323570481449033864),(1096,631419546219453162339865665670),(1099,128657491853468),(1104,680083678659026964),(1111,604181237950387018668943917188),(1114,218258830065735),(1119,57181383196717),(1125,1053962173800874068),(1127,2474746156930646931135429555568684),(1128,968378386040152217),(1133,55531511701549),(1138,29017097646578666389569545),(1141,1098978926540390548),(1146,9003002018100078125204),(1150,8707894651364685938852),(1153,35738087776304),(1158,8560320671284265689221),(1161,954846692409614360),(1163,519994362848713737483528077444),(1164,272378244514519284621179805721),(1169,77076142299429607631429766),(1171,1062977070777917636),(1174,7822149150665691897949),(1179,65591346981557735961862278),(1181,62870636635070970534658181),(1182,1144006124372000887),(1183,7933059316282608001171),(1184,986391134744920196),(1185,1148520721598988442),(1186,75566940623006105582846130),(1187,74357608907455764484284594),(1188,8191327264458147020934),(1189,10201342041),(1191,76773541783527192697798782),(1196,1153061707574919358),(1199,69825834000446),(1201,334876401347877429032808620331751103340612),(1202,69825834000443),(1203,9408830389920846012573),(1205,6778478637),(1206,77075773269958246540673171),(1207,129208119943341),(1209,1044950023857815697),(1213,21103969179241865408069809969553580062),(1215,8523522113),(1217,7969952807180618244249),(1220,7181475932),(1222,572022030170808375),(1224,7248552027),(1225,1098977825887821971),(1226,604182445695624027477013200992),(1227,117657945514073),(1228,3468384250457521315862),(1229,31435318297265438485389329),(1230,4058752127206357917737),(1231,1040432131049070728),(1232,815244452360765512),(1233,77075773301490041740353689),(1234,23575861470594267242283024),(1235,74357424232831849524830355),(1236,884795),(1237,125356809224284),(1238,11878801470),(1239,57181383008292),(1240,1941626),(1241,15906611322),(1242,32039854985043495507607556),(1243,9002835366219214913669),(1244,9076798003793328914582),(1245,9371761230047717007486),(1246,1130529414847176891),(1247,9445795941157579333777),(1248,468429893160771625),(1249,486445391383207977),(1250,75566940623001157109244051),(1251,15302230123),(1252,53330676531225),(1253,1099005318040756393),(1254,1044961022799421613),(1255,257520545269014684144710746136),(1256,463904850171019305),(1257,14362542169),(1258,12952600620),(1259,1941725),(1260,128099816112168),(1261,4058752127205888016406),(1262,12147294266),(1263,57181383008297),(1264,9445602264932320272537),(1265,4949492321115697447237826419957798),(1266,604186980938614244832480403494),(1267,15436415081),(1268,15301681255),(1269,837769594772398143),(1270,9003002018649833939091),(1271,9076798002144061595846),(1272,139648178307161),(1273,215425142586392244015402713092),(1274,35667370430758769427669033),(1275,75566055071195379099230367),(1276,1004372544080232558),(1277,1026922980896514088),(1278,9076870067985375895718),(1279,9076770979996407218326),(1280,69823350890544),(1281,38386936975516427524620333),(1282,3800358068347996520473),(1283,5704884269),(1284,32039854985043496313012240),(1285,12147810389),(1286,6778363945),(1287,9445804952208547520681),(1288,837758600931737658),(1289,7859114700806403817619),(1290,567045152502920110435027959940),(1291,954858789118541908),(1292,8412530542063915925548),(1293,468396903785332753),(1294,534855084482324628209549140023),(1295,14362771575),(1296,1112510068736827588),(1297,9003002020299303198868),(1298,869292046204256390),(1299,8560158545546373832840),(1300,869295345141883030),(1301,9076622340864248823952),(1302,604186074244249558057104089251),(1303,855784545857069206),(1304,74357461333482831091122322),(1305,1148555359436677303),(1306,56631627382820),(1307,1107986124989816982),(1308,753723),(1309,8188108845),(1310,8523653165),(1311,8191345281055680061594),(1312,17614380564842424918034218487638147076),(1313,7969750132551123648656),(1314,9003074085041173471428),(1315,125905692598408),(1316,609123930057148854766536884358),(1317,1044931881915932808),(1318,1148524020670529670),(1319,1022438076189417620),(1320,6778748973),(1321,842273747377660054),(1322,118209647796289),(1323,572024229395619902),(1324,9371810715761507786807),(1325,9076770979995400216723),(1326,1148522920890466438),(1327,1148524020133937302),(1328,1040435979809587369),(1329,549474892626976794),(1330,8560320680630114459781),(1331,1062977070777671843),(1332,968378385771675798),(1333,106115020029976),(1334,753715),(1335,69822948237334),(1336,1076487866035806344),(1337,3837377684225969954852),(1338,69825297104947),(1339,51682885672982),(1340,6383334649110935617672),(1341,499958389490360388),(1342,1040492),(1343,59380540940324),(1344,262470492037476321247178825746),(1345,106114751643782),(1346,9003042531802677977221),(1347,9445881511203122495678),(1348,217709007192109),(1349,8449581680390569140357),(1350,1099007517265797316),(1351,97318121750662),(1352,9003074084491282948259),(1353,10805059646),(1354,69822587350213885338714246),(1355,1108014716520554694),(1356,8560320698775009304709),(1357,73752924596188818204934349),(1358,311984466314865314643757482000),(1359,311984466277949306299178270736),(1360,9445602264932320223377),(1362,59380608049188),(1363,9408938482908637126819),(1364,968374537145335961),(1365,73753035317191151713566853),(1367,12147810368),(1368,9003074084491282948260),(1369,128655344099495),(1370,887309743919513732),(1371,531457195314110505),(1372,1031441426414936227),(1373,1107989974220087459),(1374,4501537032623471943730),(1375,609140252326830766918380748946),(1376,968378385771675801),(1377,3246955742287815188500),(1378,1107986125593821247),(1379,6678451019745906950228),(1380,31435797948646748888268820),(1381,3837386664484639416328),(1382,7969961829224420925593),(1383,486445391383535689),(1384,17047142519),(1385,118209782268051),(1386,1144013821423296638),(1387,463906499706937385),(1388,1099008066954502308),(1389,20272937941219549022894557490112086034),(1390,1040435979809603753),(1391,1053944579265757355),(1392,4353724367810517680166),(1393,531460494117494822),(1394,64382199801014222205427859),(1395,1144031415488389246),(1396,35737148137504),(1397,531485236082286662),(1398,1031423831544315944),(1399,391847256133091353),(1400,9076761955202013356184),(1401,3984965150914137309189),(1402,31435871668052554829561881),(1403,193135270555792614949463916548),(1404,50583441154068),(1405,448186888471917624779615535162),(1406,31133492715770148257153028),(1407,1130507972357013670),(1408,69218973125743600217522310),(1409,470472529963214962081739735177),(1410,31435650374687562276151304),(1415,5571448183400665071686),(1416,4353877509441516658758),(1417,69826907979838),(1418,4353868500592994476102),(1419,423386749323616326),(1420,1144045712361414830),(1421,837765198806908986),(1422,1153027620230996128),(1423,140203236565190),(1424,1040476),(1425,4353827965997123420182),(1426,50583441154116),(1427,4538430527368699109414),(1428,102265856426024),(1429,1148522920622030982),(1430,9003002018649834406021),(1431,869299743725060230),(1433,5571448186699267104850),(1434,1076465322825826422),(1435,9076653868811560542377),(1438,1810559),(1439,9076798002144061104275),(1441,139650930155646),(1445,292180448849484069200078495783),(1446,1044961020786090153),(1447,29017097570010325697363984),(1449,9408902454662783312048),(1450,1044961020786090148),(1451,38387305910397901178519568),(1452,7859128216003466666008),(1454,1153052361323290800),(1455,1153061708850094270),(1456,1810491),(1457,8191327264457341984921),(1459,1153061704621629599),(1460,968378385771675807),(1461,4949472509238775234862699766775945),(1462,36724304899068945175001638352756875409),(1463,698235057715132394369278263314),(1464,8523710556),(1465,486445941139071012),(1467,8449410519962276364451),(1468,486444290798067748),(1469,31435797948646749693878342),(1470,67077457846357),(1473,3837377684775725506565),(1474,1099003115796201620),(1476,4353823444802960932889),(1477,968374536876777616),(1478,3726625151741696655376),(1481,6420228132309881241733),(1482,1148524020133920928),(1484,1130524467246309524),(1485,117659959255191),(1487,69822948237350),(1488,4685936917165052977193),(1489,73753035317191154599231620),(1491,3837170490052855488520),(1492,3837170491702391414819),(1494,1044928033423917201),(1495,1053962173263855674),(1496,35738289020969),(1498,999917878961684551),(1499,9113754549483296104617),(1500,1053962173263904832),(1501,128657491853492),(1504,3579064689608527872017),(1505,38387305919409498479771664),(1506,4353895527687310065702),(1508,3763460089245669244944),(1509,463926292661215268),(1511,572010484828979259),(1513,75566940623001154357485715),(1514,1053962173263822902),(1516,572010484829003835),(1517,32039854998555396720361488),(1518,43828246911458822951895086),(1519,4989943235028163053393220659781640),(1520,38387748600715076633305108),(1522,4686022498754260115515),(1523,4990047236500343923828955613192247),(1524,123157449801786),(1526,29017097651082266016989200),(1527,572024230804463647),(1528,427891998285537300),(1530,35738087710761),(1531,1026915278745280556),(1532,35738087579673),(1533,3246847647099859902472),(1535,396363501956341780),(1536,3837233542096906035205),(1537,53332220174368),(1538,619044377583409274917980520580),(1539,3247009785483343634437),(1540,468400752277348360),(1541,4353900032386247475235),(1542,3837251552646923583513),(1543,571992890763747369),(1545,3246919713490326421521),(1547,486445941138989091),(1548,53330676416537),(1550,3837125451857222836232),(1552,2474723869777776980333808287367191),(1553,1148524020133961894),(1554,1044961019779457187),(1555,531457195313979417),(1556,8560081978854747472005),(1557,727940178934492593807220350984),(1558,35666780062882019517390879),(1559,32644834507276465109377092),(1561,864790644794064940),(1562,609136625549358428175966994597),(1563,4501537032622733484067),(1564,14610172622886114959385),(1565,982955825293259964260374749202),(1566,9408938480160462266546),(1567,436900846807425041),(1568,564532698138107373520033136656),(1570,572024230268117079),(1571,99517815881782),(1572,53332488683599),(1573,31435318297265438485454873),(1574,572024229194113079),(1576,5152180223495322671225823971057672),(1577,14227808281),(1578,31435318265738591692202009),(1580,69825297129527),(1581,139650124464172),(1582,3837386668332997222408),(1583,69825297129531),(1585,35736879570961),(1586,116561186037844),(1587,1071984270166646947),(1588,8523620437),(1589,1022435876964696212),(1590,69823350825001),(1591,3837319128084562624580),(1593,486447590608248900),(1596,499956736397221924),(1598,4501537032622934810643),(1600,32039744327098153717481476),(1601,1107986125795147926),(1602,4685968438514153873433),(1603,604183656060523896177241505996),(1604,73752887702700670785831116),(1606,75869098223371226418159803),(1607,128654404575399),(1608,3173164278886158188548),(1610,69825498456095),(1611,53330676473887),(1612,102266796204086),(1614,9003002018649834152084),(1615,1026937271796375576),(1617,74356833937021490886369432),(1618,436884902143983641),(1619,35667370430758769427931209),(1621,4685909891718998056985),(1623,73752408055811411581018258),(1625,33249297426088779860983830),(1626,67103352950386161659338793),(1627,38387933023129164310626320),(1628,9003002018649968648388),(1629,4353854988144777797702),(1630,73752592536779443454517401),(1631,574474000999981850562608422937),(1632,8375794705194437501081),(1634,1810554),(1635,237708063994631476100196450328),(1636,887299847174111366),(1637,6161744005855139651654),(1638,1044943426788049029),(1639,8560050449808729768085),(1640,9003002017000365129797),(1641,314468809833471633321965903888),(1642,604186074318050032504494243974),(1644,59380608049220),(1645,32040113316027771239383056),(1646,69826908110910),(1647,53330676359185),(1648,3542139679013033197592),(1649,262472608100391528860559532080),(1650,1044962120432017571),(1651,14610298741271021862988),(1652,1783492529762345038),(1653,64986884071755370049175686),(1654,794715),(1655,9113790569483148492948),(1658,35667112104275346490728470),(1659,3800421139085892444185),(1661,35666558697440188184322073),(1662,15033917536),(1663,99517815881786),(1665,3800421132487614578713),(1666,14462814860124271362078),(1667,16322195845417702990692356),(1668,29017724903441614231683096),(1669,9445804952208480247977),(1670,876589),(1672,725127920196157448),(1673,35667112131297494145056841),(1674,9076667379610173989008),(1675,35667370430758767548620841),(1676,3579082729847171317777),(1677,1153061709118496927),(1680,1108014716520554662),(1681,1031430429688012966),(1682,4353900032388126613551),(1684,119687235224578136406892576),(1686,972864940955304072),(1687,7969817686545936883848),(1688,572022030170857527),(1689,9445881521098995540151),(1690,968391031162069145),(1691,3984965149813551734804),(1692,876645),(1694,9408663734191557648528),(1695,3578997135614587117588),(1696,1112484776747786402),(1697,105565667106880),(1698,7969817698090406273160),(1699,15089873544343584096289),(1701,127005875265686),(1703,3578997148809330630676),(1704,126458199769207),(1706,4686022498754461417503),(1708,1148555360443310255),(1709,544758907139085341769740632196),(1711,572024229798092847),(1712,139650124464186),(1714,1098977826827304997),(1715,1148518522240229545),(1718,73752887684684622807072900),(1719,7785341243557791547526),(1720,240187571330339487295050465325),(1723,5071211541165059919798140304507026),(1724,69826908110942),(1725,4353827965996116385811),(1726,1107986125593821343),(1727,139650527117356),(1729,31435650374687562141933576),(1730,1783492529426800718),(1731,463926292795432998),(1732,3579082729848782200849),(1733,999917328065290387),(1736,1107988324952694953),(1737,8560050449808729768068),(1738,963886876476629076),(1739,7268485587786690797638),(1740,959365687549337749),(1741,100617395003524),(1742,1107991623756079270),(1743,3726638666391285735444),(1744,1040457421293019305),(1745,1112518865903722660),(1746,74355690216364325486231688),(1747,1144042962843959422),(1748,819750800968704165),(1749,3800421132487614603289),(1751,92369782382724),(1754,9002826357370692771973),(1756,9113736533434378256516),(1759,1112518866104737967),(1760,745557),(1761,47152018080079915230937104),(1764,572013781484757033),(1765,140204578537530),(1766,6235720156976914792593),(1767,71335183677956398759051412),(1769,604172472057675260480042770580),(1771,116560783384660),(1772,7248552013),(1773,6778789965),(1774,56631627194409),(1776,1099007517265797284),(1780,572024230804963375),(1781,486444290798067732),(1782,1941631),(1783,139653413519479),(1785,8449599694786998206597),(1787,31435650374687562276347921),(1788,974956),(1789,29017097655594662542688280),(1790,69825498636350),(1791,139652339499127),(1792,8449599696438547390597),(1793,9076798001593970114583),(1794,12818325536),(1795,531454995149824019),(1796,56631627194404),(1797,4353679326865300561939),(1798,9076622340864584392851),(1799,12818325552),(1801,90716957892709),(1802,531458844850053158),(1805,262472608100391528860559532077),(1806,463904850170945558),(1810,77380661420831975677231238),(1811,571992890495311913),(1812,1108004270019068039),(1813,454914145805574217),(1814,619044376439724661944037318790),(1815,8560081976655387877385),(1816,9408938480159858057399),(1817,68916040527927558104449156),(1818,680091924392255496),(1819,8560320691627646886052),(1820,75566940623002805772632227),(1821,1053968221517553861),(1822,579421832369809290518511001762),(1824,75566940623001156840734867),(1825,604185469892033728732838142116),(1826,7010586999660775391376),(1827,1040457420286353577),(1829,31435502800738821360656454),(1830,75566387153117803982545065),(1835,9076870067985174937766),(1836,70126220757662196756037765),(1837,65289041676625739242455173),(1838,824257699868983428),(1839,4353850486194484994118),(1841,5172633493308538213648956292317342),(1842,9408879909723054481552),(1843,7969714102104837202053),(1844,1062977069368344687),(1845,1153061708312854623),(1847,619044377030187124733630783666),(1848,572010484829167686),(1849,77076953924640905016508550),(1850,1153061708313092311),(1853,35667370430758769427734575),(1854,7986749525),(1855,532372252379549026161985265815),(1857,783714856385847430),(1858,534855083154316699033710788742),(1859,1053962173263577112),(1862,7711207445555250233352),(1863,869290396399902854),(1864,69822587350213336656715910),(1865,1148518522240098457),(1866,1040435979809530006),(1867,4353854989794112364566),(1868,31435318297265438485454865),(1869,4827797863492606607893446817030214),(1870,140204578537635),(1871,807168341448910074680627986440),(1872,554651847286037574203358945321),(1873,7047412931614827815060),(1874,604181238061297200778131513478),(1876,67076987985997),(1879,7895936133009253769302),(1880,314473646569893875051563532364),(1881,328789163828871193),(1882,83566776385560),(1883,7859128216003735101586),(1884,7084364964907732607040),(1885,92370050875529),(1886,4686004453566807547935),(1887,6862760805904782262337),(1888,729669461565677652),(1889,999917878961954963),(1892,1008905832602181728),(1894,89070979195029),(1895,5071211541165355067697819817230470),(1900,9076622340865322721446),(1901,7969754636150751002769),(1902,14462598670296438546457),(1904,572010484829167638),(1905,453124442127117468929402527817),(1906,85768819892295),(1908,6862999513178378526785),(1909,29017097570010325697363977),(1910,604181238061297200779406622854),(1911,2576168112700459921436119235354674),(1912,6235706646178032681105),(1913,35667149065308140994945062),(1914,27203708975713964217704478),(1917,3711995429905346278447517048234022),(1918,9371761210250601308201),(1919,8560113505701406736547),(1922,99517077078056),(1925,9371761210250601414697),(1926,1144013821691543610),(1927,7896021708000048857174),(1928,10201022488),(1930,69521130536931144598487062),(1931,74357940935341590908985522),(1934,468429893161033796),(1935,1765480330611736622),(1936,1531948),(1938,1153052362330144817),(1939,67706524394485972355506272),(1940,8264956589474239889504),(1941,1067479570826682530),(1942,453139857517967260161749966992),(1944,8265100711259184210016),(1945,12550840364),(1948,7121204404911619604625),(1951,102816485146648),(1952,99516003336216),(1953,29017208394613596604317712),(1955,1837528577391312941),(1957,4685905389770114711597),(1960,391847256401567769),(1961,99517076963368),(1962,531475337725796374),(1963,982961267783963185351873544196),(1966,968378385771700377),(1967,1026937271796531245),(1968,12080070700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21344c683871635 0x1cb42c2886114aa 0x12ec29b8e290a06 0x11438e80470086) (w 0x23c5058a1710a6 0x2bea023c0870122 0x4c00480110ef6 0x21640438091011e)) (q (w 0x1160228aaf008e 0x11441f853d1091 0x10c0088a0b142e 0x21c02080130012) (w 0x211c4298091011e 0xc7c32c86d48013 0x4e32984a28023 0x10da020c99f0945))) (q (q (w 0x186c35840438c36 0x11e2f684a2808b 0x128a043c5f30945 0x1a94251408f8c5e) (w 0x10de31884a28123 0x128a2f6c6370945 0x18d425145f38c66 0x18c631d84a28c5f)) (q (w 0x9ba139c61b04e5 0x186c427426f8c36 0x18d639984a28c67 0x128a31bc6550945) (w 0x186c448463b8cae 0x195639884a28ca7 0x128a32bc72b0945 0x17d4251426784ce)))) (q (q (q (w 0x1a8635084a28beb 0x128a352c6ab0945 0x1a9c25146ab8d5e 0x9a613484a28d4f) (w 0x128a130c2610945 0x9ac251426584ca 0x1abe54884a284d7 0x128a358c61b13cd)) (q (w 0x2d4c251472b98ce 0x1cce54a84a28e63 0x128a3bdcb1f0945 0x2b64251483f9a36) (w 0x212669084a2908f 0xba2426ca870945 0x4dc25142e98c36 0xa9e15384a2826f))) (q (q (w 0x128a427c96f0945 0x2a9c2514853957e 0x218651884a290b3 0x128a448ce570945) (w 0x3394251496f9cb2 0x279e51984a2933f 0x128a505ce4d0945 0x14242514a17948a)) (q (w 0x28c674a84a28a13 0x3542519c61b1bdd 0x272c2514a458c36 0x295668584a29397) (w 0x128a543ce470945 0x399425149fd93fa 0x2a5674884a29523 0x128a551cd4b0945))))) (q (q (q (q (w 0x258c2514aa7986a 0x2ab66d084a292c7 0x128a557cadd0945 0x186c79541a7834e) (w 0x2b6666a84a2957f 0x128a138c61b04e1 0x2a5c2514add997e 0x2bee5f384a2952f)) (q (w 0x128a583c61b1e29 0x186c26344d389a6 0x5b630d816c898f 0x128a40bc8170945) (w 0xde425148239046 0x298653084a286f3 0x128a283c5070945 0x186c33844a39562))) (q (q (w 0x186e30d89a68ce3 0x269e35483d70f15 0x17b204ace6b0129 0x2ac631d863504ce) (w 0x20e407c8b3d115d 0x211400480711082 0x2c2438888449613 0x402584c0711082)) (q (w 0xd6c12788250716 0x195c41e810914da 0x372c67f8ecf0e5a 0x1c442088af0aca) (w 0x2ebc2048e3110ae 0x102c230845508be 0x215c38e88450012 0x20a4204840b1c62)))) (q (q (q (w 0x118422a845f175e 0x1c444578b610012 0x2c240388841108a 0x21140388ac70012) (w 0x215e2178c0a904b 0x29b617881210059 0x9b2563c21716f1 0x2404b426d85ca)) (q (w 0x194e0048652812f 0xf2a50ac0091429 0x2454143cb8012 0xc3e004830e9507) (w 0x2932524c0091491 0x2452e4a4d8012 0x2c260048b2a94bb 0x2522585c009165d))) (q (q (w 0x2422a49498012 0x1026004840888ab 0x117a230c00908c1 0x24205445f8012) (w 0x101600484048817 0x5ca4a0c0091281 0x2460241738012 0x2c060048b00961b)) (q (w 0x1cca547c009151d 0x2455a47338012 0x2c6e0048cea956b 0x35ba58fc0091ab5) (w 0x241b84b2b8012 0x28960048a2486e3 0x38b240ec0091039 0x247124b2f8012)))))) (q (q (q (q (q (w 0x2ce60048e849663 0x39ca59dc0091d1d 0x2454a4b418012 0x22be00488ae952b) (w 0x3bb2316c0090c59 0x2456c4b458012 0x92e004824a95b3 0x21425a3c0091d49)) (q (w 0x2422d48518012 0x2d260048cc888b7 0x3a0a50ec0091439 0x243f54b518012) (w 0x114e00484528fd7 0x248a0bac00902e9 0x242d449238012 0x2600489368b53))) (q (q (w 0x24de25d86550e15 0x9725a9c31d0f19 0x2c1212ec341055a 0x3cc47a42ad80a2) (w 0x2cd659a836a960b 0x25a5adc10914dd 0x4741b44b61823a 0xffe1ff8a2516cb)) (q (w 0x100a491c3d51245 0x18c5854b759616 0x2c241f44a6194c2 0x2cc0d88a5d05ce) (w 0xfa63c387850d9a 0x34d25bfc0910c76 0xcf43854b818086 0x56a5c3c5f50c6a)))) (q (q (q (w 0x2b43c64b8f9676 0x2c2c5258b3b014e 0x97c55d837107a2 0x2e465858a48814f) (w 0x21825cbc06302b5 0x18d41338a0b097e 0x2e7631d862e9417 0x10ac34b82450c42)) (q (w 0xebc67d8c8506aa 0x1e125d2c1090e3a 0x14e42504bab8122 0x1f763ee8bb09767) (w 0xccc5424bbd8602 0x2efe397861a950b 0x6a5e3c0f91139 0x136200dc3370672))) (q (q (w 0x3d7226cc4bf0fd6 0x4745214bcd8742 0x195c04887869487 0x4c023881697a3) (w 0x2f8e2f8840a97af 0x1a7a5f3cc3d1c75 0x88c5a44beb85c2 0x251c6f0860f097e)) (q (w 0x1c3432c86870bde 0x2ff619d812697e7 0x134a602c4350ef5 0x2c0c0a94c0b886a) (w 0x28a479c8b3b1616 0xe4c44e4b038666 0x398a60ac8f11823 0x118e647866f08c6))))) (q (q (q (q (w 0x9bc6ee8a67130d 0x19be47888d704ea 0x22ec79480630539 0x1aa404880970cde) (w 0x1e3c35a86bb0d82 0x118c4a185270f12 0x118e7ae8119023a 0x1cbc1ef8325024e)) (q (w 0x1cdc39f802b123e 0x305447883330dae 0xc941ef84628a4f 0x118e39788f10e9e) (w 0x278a337c5270eb5 0x261c38780470026 0x23c433786770d02 0x305449988d70602))) (q (q (w 0x162645d82450b12 0x1c3c1a480eb0739 0x191c5de8987041a 0x235c45d85891bba) (w 0x23c460a89330666 0x2652231c4630e5e 0x16263878a850466 0x97c2c48a3b130d)) (q (w 0x149c47888d708c6 0x18c7948da488c7 0xdbc1b58b090232 0x23c4397833308c6) (w 0x149c5d888ba8a4f 0x1cbc231836b0742 0x3054499833311ae 0x1c5c015446391e2)))) (q (q (q (w 0x118e60a84631316 0x242438e8c110055 0x3082015c8f108c6 0x29bc53e8dc1140e) (w 0x149e39c83290772 0x11722c4c33508b9 0x3c9c478466f8a72 0x1aee1c988f08d6b)) (q (w 0x118c4848903123d 0x24cc1c688d70602 0x1aee47888bb0d76 0x1cc430882e51b51) (w 0x10d2360cbd7008e 0x1aec44e49439cea 0x1d6c39f8be88d77 0x78476d499591e2))) (q (q (w 0x2a3c363883e93c7 0x1854308829d02da 0xcdc00d80610cb2 0x8cc1a487070e06) (w 0x1aec01584630e1e 0x1a044ca401b91e2 0x3b2446b801b130e 0x3244c5401b91e2)) (q (w 0x1e2c02180908057 0x8841a4416d8a02 0x9844114463866e 0x13c3d246bb8bea) (w 0x257a411cc3b04fe 0x10f44aa4995875e 0x235c180801b10fa 0x10f61228c151266))))))) (q (q (q (q (q (q (w 0x242408089951315 0x24cc21e88bb04ce 0x255600d887d182a 0x21f40388bc712ed) (w 0x305449988f10036 0x22ec42e81009477 0x24cc03889770e22 0x23c400d887d182a)) (q (w 0x2ec40648448978f 0x1c44bb88d7113a 0x24cc478801b10fa 0x359453f4c11982a) (w 0x261c1998c1b8d02 0x304445d8bc70202 0x25dc38888d71476 0x21f460a893300e2))) (q (q (w 0x25564aa88f10036 0x9144788b9f17d1 0x23ac48489551316 0x1c44bb87110d6a) (w 0x6c43e89551316 0x1ad64788c151266 0x19647988ded14cd 0x261c21e88bb0d6a)) (q (w 0x235c4aa898b147a 0x24cc038897711e2 0x10f600d887d182a 0x10f400d8ccf178d) (w 0x1964478823304ea 0x22c02280b28d6b 0x184c17484230956 0x262c3cc8a7d0cee)))) (q (q (q (w 0x8cc32c8de10d6a 0x24cc03889770e22 0x23c400d887d182a 0x247c19981268d6b) (w 0x1d6c4c5873f0202 0x1ad44c38681147a 0x6c43e88d704ea 0x10f44788c151266)) (q (w 0x2ec4224889c824f 0x24cc46b81271176 0x262a21ec8f1182a 0x227421e80c91d42) (w 0x23c446b81271176 0x3054499807112ee 0x1fda093c01b10fa 0x22745d88c0f0056))) (q (q (w 0x1c44bb88f111ae 0x6c43e8c151266 0x402015ccfd123e 0x25944c541018192) (w 0x247c0938c151266 0x4041ce412799fa 0x33f401588bb024e 0x3054499807112ee)) (q (w 0xe5c478801b10fa 0x383200dc89d11e2 0x2acc166402b867e 0x1c4407983488203) (w 0x10f608c8324824f 0x102224cd590b51 0x51c514404194c2 0x25a0a3cb3b04c6))))) (q (q (q (q (w 0x20da186c317061a 0x16a61f883f305fe 0x23f235ac42b0bd9 0x1c1c21286391366) (w 0x20de3768cee8fef 0x15a42b78c951de9 0xe3c436487d9642 0x22ee3e58d54913b)) (q (w 0x16fa46bc3b915f5 0xb42478c49b0ade 0x15bc67349098e7a 0x188a48fcc031a52) (w 0x3122499c48b091e 0x257429289558ada 0x261e28e8d1292ef 0x24ca4c5c5351895))) (q (q (w 0x28ee27989b38dca 0x122c244864116f5 0x2ace08484f894c3 0x25c24c5c6511315) (w 0x192c5bd4afb8902 0x1c3411784a296f7 0x5c00787fa978f 0x77c00d4be98032)) (q (w 0x1e563ca801a83bf 0x6a29ec53d0035 0x77400d47978f2e 0x7660ec801a83bb) (w 0x6a2bec57d0035 0x15fc00d47918f22 0x15ee2bd801a8aff 0x6a252c4a50035)))) (q (q (q (w 0x167400d45a18b42 0x167e2cf801a8b3b 0x6a2d2c5a50035 0x168c00d45c78b8e) (w 0x17062e0801a8b47 0x6a2e1c5c30035 0x172400d45cf8b9e 0x12a6254801a8b93)) (q (w 0x6a2e8c5d10035 0x172c00d45c58b8a 0x14ee29d801a8b97 0x6a29bc5370035) (w 0x15d400d41e583ca 0x17362e6801a8aeb 0x6a2bbc5770035 0x74c00d459b8b36))) (q (q (w 0x7460e8801a83a7 0x6a0e6c1cd0035 0x78c00d41e783ce 0x17762ee801a83c7) (w 0x6a2e9c5d30035 0x176400d45d78bae 0x17562ea801a8bb3 0x16aa00dc5db0035)) (q (w 0x16c42d645ab8b62 0x12ae2d884aa8b5b 0x160a2a1c5b10a85 0x16c40f445838b62) (w 0x14fe2d8853e83d3 0x2d322d8c5b10f31 0x22c22945db8cb2 0x1e663c989a688a7)))))) (q (q (q (q (q (w 0x1a124c6c7231319 0x7845a946858e46 0x269e3928d1283c3 0x1bc2156c5310559) (w 0x192457a453188ae 0x2bd639289868de3 0x2c1a5a6c1911d79 0x147c0e44a45948a)) (q (w 0xdee39f837a8393 0x1fba360c0130d81 0x1c7c77147298e52 0x92e391824a8fdf) (w 0x1b4a391c71f1df5 0x2c1e04b8a830d4e 0x174c2ee81a503ce 0x2d4e2d08b62834b))) (q (q (w 0x161a601c0c91b85 0x26cc4d34c118b42 0x14744d9c725091a 0x28ea60ac64512c2) (w 0x28ee392848d0916 0x13ca4d9c6451365 0x133a60fc4af0a26 0x174a618c72d0b42)) (q (w 0x141a61ac5d70162 0x15d43fd8be9066e 0x138c07d80e70af6 0x2bea61dc40d09d2) (w 0x26ce4d9871b0ef6 0x22ca61ec64b1475 0x25c402a890109a6 0x13e424084430212)))) (q (q (q (w 0x26cc4b4864b187a 0x21d44a684350e36 0x143429b853d12c2 0x310e246848b0912) (w 0x10fc2568c3b12e1 0x122c24484f30902 0x14744748711091a 0x3126621864b1877)) (q (w 0x174e252857b0ba5 0x2bea625c4bb190d 0x312c2ba8be9099e 0x1fc62485870caa) (w 0x112c22380830102 0x23a438885d3089a 0x31264a689691886 0x133c0488e7517d1))) (q (q (w 0x1c5c38d89710b0e 0x20403f8c490e2a 0x113422584470106 0x24ca624cc430ba6) (w 0x312e31f85e10e32 0x2532624c9691892 0x1c5c2404c4f8ca2 0x195c3968c1498af)) (q (w 0x8a43fd44cf899e 0x2a2c40e811b182b 0x161c43a84bb1292 0x20403f851d0a6a) (w 0x113422584470106 0x25c240ec94d11d2 0x25342678c6198ae 0x22cc1308298899f))))) (q (q (q (q (w 0x8a431e8c4f0c8a 0x10340a6843f11d2 0x175c5a284e309ce 0x133c5f484bd0aea) (w 0x1c344a688e9103a 0x122462185d31892 0x191431444cf8916 0x1fec12282610e32)) (q (w 0x3ec07980e7199e 0x8cc247848b1602 0x26cc4b0426191d2 0x138e286853709f6) (w 0x133c271865904c1 0x1c6c608897084c3 0x20c040807f0e2e 0x138e226844b088e))) (q (q (w 0x174e24584891315 0x10d428e8a3b0ef5 0x12044b885a112c2 0x984459865109c6) (w 0x24ca130c94d099e 0x7940ab481d8bc2 0x25346258c3a9267 0x133c271826112d2)) (q (w 0x134c48049b392c2 0x13e4240810912e2 0x253461e85d31166 0x143429e84fb10ea) (w 0x123424589611366 0x133c271826112d2 0x13ee2d08afa89a7 0x133e26784e309a6)))) (q (q (q (w 0x133c269c64b1299 0x2f9a130c26112d2 0x133e25d8507008e 0x141e62b879112e1) (w 0xcdc3fd426184c2 0x133c60249b38672 0x10fc4a6870d0c8a 0x14bc24089711366)) (q (w 0x12242068425129a 0x2582267c2610916 0x13ac25684bb09e6 0x16e42b2889501f2) (w 0x984246848b0912 0x161c24388749367 0x1fc28685190a66 0x112c22380830102))) (q (q (w 0x133c4d98261089a 0x26ca243c8e90e1a 0x253429788e90e22 0x122463744cf84c2) (w 0x134c267840d0916 0x2532243c48712d2 0x98613084870a5e 0x23a44b88c031201)) (q (w 0x1fc13087170e3a 0x112c22380830102 0x25544ae4261889a 0x1e4457d448784c2) (w 0x3bc3fd44cf890e 0x48459f84a11546 0x24ac03888750a76 0x161c48087950666)))))))) (q (q (q (q (q (q (q (w 0x1c6c38e84e312e2 0x133c38a87170e32 0x20403f88e9090e 0x113422584470106) (w 0x25da243c26112ba 0x149428344cf84c2 0x121e130895d090e 0x2a0a269c2331325)) (q (w 0x1c7424044e38b4a 0x1dec4a188768a0f 0x240428389710122 0x184430a803b10ba) (w 0x121c31b82331746 0x23a43878261008e 0x1fee11e8c148b0f 0x2cfc3fd80130c29))) (q (q (w 0x10fc29d85a1081a 0x25c443a86570fb2 0x1c7428385d3099e 0x14a4023848b0912) (w 0x23a4387826112ba 0x25342c388b30ca2 0x2e8c01d88ea8a0f 0x23a438782610c2a)) (q (w 0x122c2448d968fb3 0x1944130895d0a52 0x161e4a685871166 0x1314385874d18c1) (w 0x2a34307868d17d2 0x4c3ec87fb0b0e 0x141c48086350666 0x141e02388e90e1e)))) (q (q (q (w 0x25322c3c5a50f15 0x2574245848916f6 0x141e283896904c2 0x257428385291299) (w 0x31c1a4450784c2 0x25a4326881c818f 0x130c59587fb1166 0x12044b8872d0a02)) (q (w 0x120628388e90e32 0x345a3ecc6a9012d 0x1c64247848b0c8e 0x61444a47fb8a0e) (w 0x12406385d702ba 0x140c25384430902 0x1c443a853b16c6 0x10c243848b0912))) (q (q (w 0x2984620870f0c8a 0x9844ae894d0a52 0x20c223844b0102 0x141c474844d00fe) (w 0x122c6658d22818f 0x310432288e9091e 0x141c38c852914c2 0x112c040826112ba)) (q (w 0x113403f8083088e 0x240429d8b6280ff 0x22cc2e987fb10ea 0x10c063892b00fe) (w 0x1c6427d8507129a 0x307c4b0407f8a0e 0x2574246848b00fe 0x133c283871904c2))))) (q (q (q (q (w 0x1eec2b689aa80ff 0xe1c5b380970152 0x1e4c18f8b950722 0x222a040c3331ace) (w 0x20604080838726 0xb1a054c2331431 0x1dfc06640c79932 0x11fc26e8e9d0e16)) (q (w 0x299c1fe86151746 0x9cc19b84630be2 0xf5c1ea8a65175a 0x336119870f149a) (w 0xe5c619807110cd 0x1c4464418581d6 0x1964612426190ce 0x13dc30f835a8723))) (q (q (w 0x14b425781090dd6 0x158438544478e3a 0x15642ad444b8abe 0x118e35c8586889b) (w 0xd4637383510c4d 0x2222240c0191c79 0x39c22a44879b32 0x362c46f44558452)) (q (w 0x99c4fe44898b0a 0x99c56984348917 0x5411f448d955a 0x12942ee423f8016) (w 0x129e0fe826e891f 0xf461b7836d07a2 0x2bda267c07f153d 0x1fc57e44fb80fe)))) (q (q (q (w 0x156603f87a48a0f 0x1ed22adc07f1015 0x1fc042455f80fe 0x174e03f87b6810b) (w 0x204230fc07f0f55 0x1fc3dc477f80fe 0x1e9e03f87a68f4b 0x11423cec07f0f39)) (q (w 0x1fc504445180fe 0x1ed603f880c8f57 0x2fb23dbc07f100d 0x1fc4f947b980fe) (w 0x1fee03f8a9c8f77 0x3202403c07f15b5 0x1fc610480b80fe 0x204603f8ce2901b))) (q (q (w 0x361240ec07f19d1 0x1fc5a7487580fe 0x70e03f81c2912b 0x351a459c07f198d) (w 0x1fc2f248e980fe 0x240603f8cb68bcb 0x35c2495c07f1bf5 0x1fc70d494380fe)) (q (w 0x255603f89a4929b 0x3baa4aec07f1de9 0x1fc684496180fe 0x25c603f8c3892d3) (w 0x91a4bbc07f1db9 0x1fc669424780fe 0x26ce03f8f42934b 0x2e324f9c07f1e95)))))) (q (q (q (q (q (w 0x1fc4da49fd80fe 0x282603f8f46936b 0x216a184c07f0611 0x1fc0ca485b80fe) (w 0x286603f8a80832b 0x2f6a15ec07f0579 0x1fc4724a3b80fe 0x233e03f88ce91cb)) (q (w 0x1242530c07f1511 0x1fc520449180fe 0x197603f865c9483 0x2fa4e7c07f139d) (w 0x1fc10240bf80fe 0x146e03f851a840b 0x149a501c07f1405 0x1fc411452780fe))) (q (q (w 0x16a603f85a89047 0xb5a43ec07f10f9 0x234476407f80fe 0x2a06046889885af) (w 0x1ee2544c1191905 0x93466d4a9d8136 0xfc42d287b0953f 0x1ec63c882f9061e)) (q (w 0x107456dc7ff0ab5 0x25163a58944883b 0x1c2a57bc6571755 0x228a57dc3330c6a) (w 0x37847214afd8afa 0x74c5834b018e1a 0x228a583c79703ce 0x37c49e4b3f8726)))) (q (q (q (w 0x2aa409084a1005a 0x16b249ecad10666 0x3cc0ab4b458aba 0x2bf657e897c969f) (w 0x23dc4c2853b1279 0x224521493d8e36 0xccc0908a2a9487 0x24f447b898503c6)) (q (w 0x2d2249ec7150e36 0x19d4427823f03fe 0x378454686870ea2 0x146a11fc0470d42) (w 0xec41d98cdf0c3e 0x2542427c73912be 0x1c3c50b4b678ca2 0x26cc22288ed081a))) (q (q (w 0x29f463184730cee 0x314c02a87390eba 0x4c1d883b312a2 0x257c4974b7b92be) (w 0xe3e1c78898971b 0x2e3449783a91236 0x2eae51e88d2971b 0x244c5bd8979171a)) (q (w 0x211a5bdcb67125e 0x81410688ed0e1e 0x234a5c6c30115d2 0x19dc5c6838f871e) (w 0xea448d87390eb6 0x2dec4af812f193e 0x1eda5b3cb67125e 0x1a725bdc4730cbe))))) (q (q (q (q (w 0x18d4245469d9062 0x1a1c34688ca8917 0x1e0c54786d29063 0x1dd43674b8d8b4a) (w 0x2ec445b47758daa 0x2c2419f8a4897b7 0xa7403080631082 0x1e225f3c72f1346)) (q (w 0xaf25f4c72d0b42 0x2fb648183f30142 0x2dd2601c42d1d31 0x246a2e8c4a90ba2) (w 0xc0c27d4c118712 0x28145d3821505f6 0x305612780550de2 0x2e8a60fc4a90035))) (q (q (w 0x8cc38786371556 0x18d45444c21808e 0xfcc2da89f29513 0x309638b8b211626) (w 0x2722619c38d11d9 0x79c04b4c398742 0xc3c3684c3b83a6 0x30f638b8b12861f)) (q (w 0x1b42620cd3d10f1 0x1402621c4a90122 0xc6414a4c498b42 0x312e11582670c76) (w 0x1812627c435086d 0x1fba62bc21b082e 0x3aca630c51d0b16 0x375c48d4c678602)))) (q (q (q (w 0x1a04637c75b0e7e 0x31c64bc882d11a6 0x161a63ac3331d25 0x17a2c3ca8307f2) (w 0x213c5b34c7784ea 0x1b2c23b810e909f 0x11c009870f142e 0x2bda5b3c09118e2)) (q (w 0x39d44184c7b8b3a 0x1dec0488b67086a 0x7640ae4b6798e2 0x8cc42788b698ff) (w 0x20b44698ded0c22 0x31c402380130e1e 0x2d9c4be8c65125e 0x24141d78c24909f))) (q (q (w 0x232c01d854510ba 0x37841748477084e 0x234c11986590c26 0x37b43b1870f105a) (w 0xba6497884f18e2 0x303c48d8c331131 0x234c17488b716cf 0x2c62174c92f105a)) (q (w 0xbce30886cd05e6 0xda2174cc6505d1 0x2a0c2538b0b0246 0x100a58cc3150646) (w 0x33632c831f019a 0x25663c5895913c9 0x8242e9849313b5 0x2ea468683ad0136))))))) (q (q (q (q (q (q (w 0x2ec416c827f0042 0xc04323824f07ee 0x375c05f891a8927 0x37625d4cc65125e) (w 0x1fac3084c259412 0x1c1426084c31062 0x33142ec4c338e1e 0x1e2c3c486bd0e6e)) (q (w 0xfdc0d98bb10742 0x20b44698c818602 0x24143978c65125e 0x22dc174897d1752) (w 0x21e2643cc710cb2 0x241440a8bb1179a 0x31c432c88b71752 0x20b44698c65125e))) (q (q (w 0x2f342d08c86979b 0x1d225e6c2e912fa 0x1e247ae87370e9e 0xfdc0d98bb10742) (w 0x21e2643c72f0602 0x2d041908be718ee 0x321c45b82331ace 0x25f4638882d11a6)) (q (w 0xccc632892f05d2 0x2d065d48905179a 0xc045f3cc1910f1 0x26fc3c188b71eba) (w 0x16843978b3107d2 0x25f45a085a71062 0x2ea44828bcd05d2 0x24bc41688d318e2)))) (q (q (q (w 0x11dc3654b3198ca 0x1bfc3bc8c878c1e 0x169c41888cb1662 0x2f3461989451682) (w 0x1cbc1998c710e1e 0xba44be8ba9120a 0x9143728352928b 0x1de428e809515ea)) (q (w 0x2ea448285850efa 0x25f44a8842d1b2a 0x25144ba884f05d2 0xe8432c8bda812b) (w 0x20b4469878b190e 0x232c4188c65125e 0xba44be874b0e9a 0x254638870f0dfe))) (q (q (w 0x2d061d287aa9663 0x19f458a8cdf0372 0xc0464083f71762 0x196445b851d0eb6) (w 0x2414397892f11a6 0x246c39b8d951752 0x119c4168c650e9e 0x1d344658951085a)) (q (w 0x31c4174897d0e96 0x2544a28975109e 0x1b540578000812b 0x11dc23e88b7177e) (w 0x184430782331692 0x2cc4354809514ce 0x1d2c3a788311196 0x1c3c41686ff0e9a))))) (q (q (q (q (w 0xba44be884f18e2 0x2565d4890518ca 0x9d41378ac51761 0x2ea4482872f0666) (w 0x234c42782e912fa 0x2be632892f105a 0x22dc02f89bf1881 0x299c199882d015e)) (q (w 0x25439783e90d52 0x2ea448282e912fa 0x17e6388c65125e 0xe843c487a1098d) (w 0x10b428e872f1762 0x17c32c88b712a2 0x31c4387882d11a6 0x319449782e912fa))) (q (q (w 0x25d45d489050666 0x25442789451b2a 0x17c33b8c6e80bf 0x2560ee809680bf) (w 0x329a02fc05f11d9 0xcfc41440af8c8a 0x1c3c26942e9867a 0xba61748b9087d3)) (q (w 0x3747788165012d 0x2a64414447d8232 0x3cc1a48707066e 0x131e1f482330e1e) (w 0x240c269c31f1271 0x243417c8267121e 0x2e8c2c78335124a 0x18dc26380471842)))) (q (q (q (w 0x9ca263c2330e1e 0x243454282990626 0x8cc387800d00c2 0x1e8656a83488b1f) (w 0x1c3c2c78829066e 0x196426383e90466 0xfc0c388a2898f 0x264c19b88290c72)) (q (w 0xfe07987110692 0x2374416c6810c01 0xfc20688a3072e 0xcdc41480610bc2) (w 0x1c441a4863d1326 0x18ec263898f01e6 0x91457084d2807f 0xfc14e829915a2))) (q (q (w 0x243c492882900c2 0x23ac1938335066e 0x1c4407989930692 0x256c32589ae807f) (w 0x134e11588dd041a 0xfe263898f007e 0x822418c7a51e3d 0x22fc46e484f85be)) (q (w 0x192c20988a3072e 0xfc4be84c7131e 0x131e0758c7e807f 0x82201fc03f12b5) (w 0x1dc40cd82df14f6 0xe045918d870c46 0x251621685e10826 0x1c44d7c3931271)))))) (q (q (q (q (q (w 0x29ee59f8938937f 0xe8c1f981bb0579 0x24e46b088830652 0x2cfc487803f04ea) (w 0x2b461198de0958b 0x2c6a2e8c7970ba1 0x2b8639a8b0b166e 0x25f43888ae711d5)) (q (w 0xfc4418a7b00e2 0x134c4c7403f958a 0x13aa01fc03f0466 0x1c4400580e70852) (w 0x198432f80ae89a7 0x282c5438ed88cc3 0x25a505c63504ce 0x14e45454a7b816a))) (q (q (w 0x13ec3de8856958b 0x215e08481050ab2 0x109a573c3391c81 0x1e5c5074b1b894a) (w 0x2cc604188de941f 0x4e609c8a9d0275 0x100a54ec30718b9 0x222259bc79703ca)) (q (w 0x11bc3f84b3f870e 0x1ef434e47f1888a 0x1b843a084f30862 0x162c28c8a570ede) (w 0x1a7605185b88863 0x18f4218809f0fe1 0x91434b842b0c5e 0x13cc310849d0b72)))) (q (q (q (w 0x29d41ab82df0dc2 0x1dbc3a08999021a 0x1c7428c8a570e86 0xc12b409f8b16) (w 0x11bc222824700ae 0x1ca448087ad0fca 0x16e404f855f010a 0x1884317849d0c7a)) (q (w 0x13cc12282df0856 0x1d0c3a0869706ae 0x29d4086810b0dc2 0x1c744cc8a570ede) (w 0x15e655858b0a32 0x27e374834f09e9 0xc2c10a8ba70f3d 0x11c308410b84ee))) (q (q (w 0x95e34e85ba848f 0x3bbc28c8b171792 0x12bc2b6809f1ce2 0xf042c585190e3a) (w 0x27e39c8057077e 0x1eaa13bc3111675 0x70c24d81091d2e 0x16ec12b85b90cbe)) (q (w 0x162c28c871d16e2 0x15c1df83c1075e 0x23841c488888387 0xebc47183b904af) (w 0xe1c6a1430b80ae 0xee41d7829f853e 0x223a185c30b00ae 0x304444c416782ce))))) (q (q (q (q (w 0x70c2b68311925e 0x35e402b83b9075e 0xc420e1c71d0b16 0xee41d781c3013e) (w 0x36a46d1405780ae 0x27e023862f086e 0x1a6c5a680a11129 0x257c50083f30ed6)) (q (w 0x70e39c871d075e 0x29bc4c685911019 0x70c14f83b90652 0xc2c5908a7d08e6) (w 0x70e39c8889025e 0xc460848a6f053d 0x218a1a7cb070bb1 0x257a188c1c30622))) (q (q (w 0x7c464283550c42 0x4242908311075e 0x70e44481c310c6 0x16ba188c4a50bb1) (w 0x115c25285d90362 0xf062a085d6877f 0x10c618282fd0ab1 0x30224dca5d17d1)) (q (w 0x175c5848a5d05ea 0x14ec5f48785186a 0x12fc20440c18e5a 0x78c0e88096893b) (w 0x11c4236843e89e7 0x12ec3968c4888db 0x18c5ba455f8a6e 0x1022ddc293028e)))) (q (q (q (w 0x2e044964041952a 0x318439f883d0eba 0x51c5ca8b3705d2 0x284440780410dfa) (w 0x1840318b0b0676 0xdc2174c33f067a 0xba637e82e90512 0x3b0441c80f11131)) (q (w 0x344390833d067e 0xd841af8153166e 0xba418f8293028e 0xdc62a985aa85d3) (w 0x101448b811703f1 0x1bec6dc8da30c2a 0x292458186f90dda 0x18c0a5814f012e))) (q (q (w 0xdf414e890d04c6 0x10041748659052a 0x5c42c141f987fa 0x20a22c1c47d019e) (w 0x16ae41e880f18c2 0x120c21484eb0b06 0x184031814f012e 0x2cdc362853f053a)) (q (w 0x7e456084010082 0x1bb452f8a2f1452 0xff4174836d0df6 0x1dc22c8100829f) (w 0x1de23e80970b06 0x10a471984590571 0x11f41cf807709d6 0x1842d58097022e))))))))) (q (q (q (q (q (q (q (q (w 0x2458181531e72 0x28a456084010082 0x1bec3768a5f145e 0xff41b482e906da) (w 0x3842d540778a7a 0x14f403b80f10203 0xff45178ac10082 0x2cda03bc2e914be)) (q (w 0x53c03b81178a7e 0xba41fe8ac10802 0x31844c7407783f2 0x28f4466414f9b0e) (w 0x53c15cc95712b6 0x16ac036806f1136 0x25c5ca86c90f1a 0x914131825f166e))) (q (q (w 0x4740a58293053a 0x240fc80770232 0xff456084010082 0x34d4080406d85d2) (w 0x31843cb40778086 0x151c3f38a088203 0x1d7427c82551352 0xa9439f88dd0cd6)) (q (w 0x7ac12e820b124a 0x256c414842d0a3a 0xb3c5198275130a 0x4060808040829f) (w 0xa944668a3d13b1 0x9d4080880f0416 0x46408e8097029e 0x292437c836901fe)))) (q (q (q (w 0x1840318d3d1616 0xffc14a863d0526 0xd2c02082e91552 0x28f432c898083f3) (w 0x20f410582a511aa 0x47404b814f03f2 0xda437c80ff0232 0x18c69e8b0b1492)) (q (w 0x2aa4149863d00c2 0x1041a583ff052a 0x2d840ab414f85d2 0x226a0fccb3b13c6) (w 0x97c090825d9d5e 0x1b40a7826303f2 0x18c570825c852b 0x97c174829502b6))) (q (q (w 0x53c13181f91676 0x2b844a9429580da 0x40414a43ff80c6 0x203c06e88928203) (w 0x2cec12f802d0202 0x1b40a7826303f2 0x203c0748ee48203 0x3fc38c85130cd6)) (q (w 0x97c12289510232 0xa7431e8041052a 0x4040a1811d144a 0x1b40a7826303f2) (w 0x46412f880f01e2 0x98c080806d03f2 0x147433540e9829e 0xa7431e80e9085a))))) (q (q (q (q (w 0x3fc08e8143144a 0x7e412282950202 0x1c64036814f04c6 0x1c6433540e98082) (w 0x147421686450203 0x36e44a2898e852b 0x2c2c52480e112fa 0xb4031828b1052)) (q (w 0xa5407f8a5f02b6 0x91417486450a3a 0x98c0fc8b3b04be 0x10438c806d029e) (w 0x297c4ad428b81d2 0x160e39089508803 0x203c4ad80f10f2a 0xba414584010232))) (q (q (w 0x98c0fc80d104be 0xa2e074806d029e 0x10060908b9715c1 0x3a414587931309) (w 0x53c1318b3b0802 0x2a82036c2e900da 0x1b41748d3d07aa 0x51e13b814681d3)) (q (w 0x2dd20a7c0f100ed 0x16ac08c831f1e72 0x51c074806d0082 0x2a8404b427789de) (w 0x54c145c11d06c6 0x97c0a7827700c2 0x51c074804104c6 0xfe45b2427780da)))) (q (q (q (w 0x1b42dd82e9944a 0x98c036828a8803 0x9dc200428b8802 0xa2429f8d2e84ef) (w 0x1b455084031c8a 0x16ae1458401028e 0x2c2c031853f02b5 0xa2c0a382770b56)) (q (w 0xa245ba427789de 0x10040a3806d00c6 0x16ae32c88f28513 0x1e41dfc485077d) (w 0x6042e881e0890b 0x9dc58e83f91616 0xa2c144815302b6 0x227c0f0c06d028e))) (q (q (w 0x2c741fc829d0cb2 0x9de144806d028e 0x91413b8d871125 0x7860f080410802) (w 0x9de36d8d9f00bd 0x14fc13b872112f1 0x10c068850d029e 0x78429d825c84ef)) (q (w 0xa2c144815b02a6 0x9760a3840104be 0x9740a782770b05 0x19641b283a101a2) (w 0x54c18f8403053a 0x97c145828902b6 0x3a403681470802 0x1c844be406d8082)))))) (q (q (q (q (q (w 0x1b44c28b810a76 0x3440ad80e90082 0x51c145828902a6 0x3c441e406d83c2) (w 0x2c2c1b440e981c2 0x51e036828500c6 0x1e3416581810909 0x54c01c87970ba2)) (q (w 0x1b45148b3b028e 0x54a0a7cb0b063a 0x2e3a0f0ca291676 0x2f3c29e425d9452) (w 0x256c51e89d484ef 0x782144c9571246 0xa22145c11901c2 0xa22165c06d0446))) (q (q (w 0xa2c165880f046a 0x572144c06d12a2 0x2352165c1e50a7a 0x32ca18ec981147a) (w 0x1a7a1b2c66b109e 0x318447b440185be 0xe449182cb11de 0x34d4144806d0462)) (q (w 0x102242c0410086 0x2db42ee458398c2 0x1e5c58584a90b77 0x1b4147821f166e) (w 0x307c585469d83ca 0x1b160f28b370f2e 0x3b434e845f0b5e 0x79429e82cb1a5e)))) (q (q (q (w 0x34d4036828f0b06 0x1d8c14580410086 0x87c111831c8597 0xa2403682cb107a) (w 0xa2c02080431a6a 0x248c47b42cb890a 0x20a22c1c06d0442 0xb2c2c1869d9246)) (q (w 0x53a165c28b090a 0x2cec4be815b18c2 0x28a41b48a5f12ea 0x10419f811915a6) (w 0x248c51e897c890b 0x87c11188d312f2 0x1e322c1c06d1082 0x2cdc0ae8b0b0ba2))) (q (q (w 0x25f44ba8c6103ca 0xd40f089230242 0xb2c24285830072 0xa1c14780410512) (w 0x91414a428980da 0x292c14d880f107a 0x97469780ff144a 0x1045c08a271676)) (q (w 0x248c03b428f8516 0x203c14a80ff03c2 0xa2c0208b81107a 0xa3c29e829b048a) (w 0xf4c5b24077863e 0x7f41748a4a8517 0xa5415c41fd80da 0xa3c18e8984851f))))) (q (q (q (q (w 0x289414d82451246 0x8b40f080ff023a 0x2e0403b82350072 0x1de0fe806d0082) (w 0xd8c550853f0b9d 0x289404b829b1276 0x7840fc811d0242 0x2cec0368039006a)) (q (w 0xa3e1448077144e 0x4640f080dd1131 0x7f403b828f1082 0x31a445140778512) (w 0x7f6766888881bb 0x1b40f0825f068a 0xd601a893a8513 0xe441e8295101d))) (q (q (w 0x46407f824503f2 0xa24020812104be 0xd8c08b806d04c6 0x1b414182890242) (w 0x53a0fcc0770992 0xf244148a11179e 0x20f41b483a107aa 0x2c8c216880e8507)) (q (w 0x10438c828301fe 0x20f428681f900ee 0xd429f84a88507 0xd45858116806b) (w 0x1dc264806d0506 0x240fc828b144a 0x176422685ae806b 0xefc03c81870e26)))) (q (q (q (w 0x1e5c58583670f1a 0x14fc59b85d1029e 0x88c11082031246 0x1b40068201043e) (w 0xa2c51280770992 0x53a004c00903f2 0xda403b84c90a7e 0xcfc08c8a5f03f2)) (q (w 0x1772004c009006a 0x16bc2a98b0b0952 0x1b1459b8797006b 0xa2c51281e51246) (w 0x1c8208bc00903f2 0x3184207414f81a2 0x75c0c3c89b1126 0x24106814f02ba))) (q (q (w 0x1044918077022e 0x61a0a7c06d0446 0x104036820d1246 0x5740eb8077022e) (w 0x8d441c41878012 0x1b40ae81d7030e 0x53c004825d0232 0x20f4770869c830f)) (q (w 0x45c0a781870072 0x2412e80ff0232 0x16b2004c07700da 0xe429d83d508be) (w 0xda451b87090a16 0x2b4c02181e104ba 0x2409087351552 0x1b402081f90516))))))) (q (q (q (q (q (q (w 0xadc41b8d9c8013 0x2c8c17b88410592 0x10b428e8cb30d2e 0x20f4230880f0c8a) (w 0xbc02087191692 0x3fc142828b012e 0x50c0a581210232 0xa340a380631616)) (q (w 0x25f2017c06d0012 0xae203bc9791756 0x45e2898cb3085a 0x45c1ff8bcb1301) (w 0x7fc17b8697041a 0x52c376807b00ee 0x359c14880a70df6 0x88c142828b012e))) (q (q (w 0x2c2c0178201043e 0x50c036828d00c6 0x240a380ff0242 0xbc11189e90082) (w 0xad2004c04100da 0xda437683dd1bc2 0x2a3c18c811d1afa 0x88c5bb837d05c6)) (q (w 0x239a017c33d04be 0x184407804187d2 0x1044ab406d805e 0x224a03bc6450c7e) (w 0x2a3c189811d1726 0xbc03b880f121a 0x18f4322863f12ae 0x1ee0308c2880ef)))) (q (q (q (w 0x29e12f82210531 0xc8464f8d3d007d 0x3bc4db829d0e22 0x29c407858f0462) (w 0xccc0048929025e 0x256c0938c9e822f 0x203c69e8221024f 0x45c030806300da)) (q (w 0x24a409788e70666 0x34f4093406d8012 0x24a409780630522 0x224a08bc3330012) (w 0x196c31241279de2 0x4841b1895314ee 0xfc69e812701fe 0x36944a88c9f048a))) (q (q (w 0xd2437686ef0e22 0x24a403b8719025e 0x36920a3c3330012 0x203c01f825f0e5e) (w 0x51c07980ef193e 0x17840048929025e 0x45c199827513b2 0x1b64d0806d0cb2)) (q (w 0xcf44d183211a79 0x1b603688e6822f 0x34f20a3c711136d 0x1c3c4db414b867a) (w 0x25b4449414f81de 0x5ec09381e8830f 0x54c0ac819f0a7a 0xcfc00480e11426))))) (q (q (q (q (w 0x61a093c06d0232 0x327c4ad88e701be 0x24a4020812f024e 0x3afa020c06d0012) (w 0x254c0a8853d15ca 0xfa464f8b811306 0x18c69e895b11ce 0x24494812f0082)) (q (w 0x25a020c06d067e 0xdb2036c16f14a6 0x25c06783dd0df6 0x1b619f8a5300da) (w 0x2aa4261826308f9 0x52c41e4127867e 0x2d4a0a5c06100c6 0x2344ba41518a76))) (q (q (w 0x24c4387885d01e6 0x26141cb831d0012 0x1ea20b7c8ef1136 0x61e11a80610642) (w 0x2aac17283611725 0x196437a8707121a 0x61c0b78d3d1136 0x20f41f488ee830f)) (q (w 0x52c6d24187830e 0x5419e825f0446 0x52e0b7872f030e 0x5ba0c3c33311dd) (w 0x3c3c47741e19816 0x224547829d03f3 0xc84525420180c6 0x80e0b78d3d00c6)))) (q (q (q (w 0x1c4455f844b02ed 0x2c429f87751426 0xdb44b6815303c6 0x46421e8d4501be) (w 0x18c397883d0486 0x5bc69e8089151e 0x2c400582008163 0x5bc69e814b0406)) (q (w 0x8ac47740b183c2 0x18c0588317053a 0x2c60b781871a7a 0x23aa0c3c681159d) (w 0x3a447781e18e22 0x97c143818712ea 0x51c477420192a6 0xac0fc81168407))) (q (q (w 0x80a08bc16f0e5e 0xac08b883d01d2 0x2604058863b0402 0x3a60b7872f0296) (w 0x2604074818712e9 0x2c44a9863b0296 0x23bc1cb889a8163 0x2d2058c0b111aa)) (q (w 0x3b3477840e98952 0x5da0a5c889022f 0x6a42ae8b45064a 0x130c23e80cf1b16) (w 0x5be250853b0242 0x21540a785231269 0x14ec021892902de 0x2e0413184a1125e)))))) (q (q (q (q (q (w 0x69c6418a691d72 0x48451b80090666 0x2c400488e30e6a 0x61e3e8888c829f) (w 0x61c5c987d11421 0x21045c98898830f 0x1cd43df8a37030e 0x2e041b4826311a2)) (q (w 0x61e05881211462 0xb42d181e31c89 0x61c29d82f10a0a 0x1cd40908ac10e12) (w 0xd7c51541878162 0x4840168e5b03c6 0x2c429d81870e6a 0x18c0f1815a83f3))) (q (q (w 0x6c40218b628403 0x99c1008203812e 0x7e41788aa904c6 0x61c05881210a76) (w 0x98c101826683f3 0xb403182f11552 0x61c058812102b6 0xe841f9814e8407)) (q (w 0x80e0c382030366 0x2aa41318b931111 0x28dc3808b0d1b6a 0x1bcc26187350242) (w 0x69a121c0b10e12 0x38140c341a78666 0x327c47b425d829e 0xb9c6418293046a)))) (q (q (q (w 0x53c097826307ca 0x1841018539030e 0x53e05881210e6a 0x6cc0a980ef1111) (w 0x1840a78b9304ba 0x2c220a7c0b10242 0x117c2d68839022e 0x6c40fc8a37029e)) (q (w 0x48439a82430a16 0x222208bc1870162 0x98c0b780df024e 0x2c40c3833f15a6) (w 0x23447b4117822e 0x18ec4b7412791da 0x10c1338ad3080e 0x48439a8a37022e))) (q (q (w 0x9dc47040b18162 0x68c229809707b6 0x49c47b80f102a6 0xe8405884ef1bfe) (w 0x2c2208bce5b00c2 0x45e00681170296 0x239a0a7cee911ed 0x1cbc47b816f98c2)) (q (w 0x61e0588a371546 0x25c1f5845315c9 0x49c0708a130352 0xcfc01587150e5e) (w 0x45c0048187108a 0xf6c1f2814e822f 0x55a08bc0b1022e 0x2d44766814f8a7e))))) (q (q (q (q (w 0x98c05884ef1112 0x5920c3c11704be 0x366404b8845097e 0x596444814b1726) (w 0x45c131825f030e 0x2c4277814e822f 0x22240b28b511d9a 0x45c517836904c6)) (q (w 0x239c67a8aac822f 0x2c438d84ef086a 0x19044a2414f81fe 0x18fc4a288e682cb) (w 0x23cc38d84ef1816 0x143c0a78c9f11ee 0x4bc08b88ed0162 0x2c244138d3c829f))) (q (q (w 0x197c70941878e5e 0x26403183650526 0x1a5c2c2858d030e 0x10b41228cb309f2) (w 0x239c6058a8f1b0e 0x45c08e80ff09de 0x1c6c31e876311e6 0xa6a0d8c0b10a32)) (q (w 0x239c6c382450642 0x302c03188f30162 0x80e0d880b109de 0x29c42758371030d) (w 0x211403080f1199a 0x98c55d86f50e12 0x80c04b8b091a7a 0x2c4277872f0362)))) (q (q (q (w 0x53c08b811d0232 0xe840b78aae829f 0x1b84470876d0676 0x45c07f84f517b2) (w 0x23dc2c585190e36 0x21120a7c0b1029e 0x2a3c0b7c02f121a 0x88c5d68d3c830f)) (q (w 0x19640c341b1867a 0x45c08c811d029e 0x21142d581b0822f 0x23dc39785fb0056) (w 0x4640a58d3c829f 0x53c12f8845067e 0xbc0a5414f91ee 0x5da0a5c5fb0b56))) (q (q (w 0x1b40ec81d10aea 0x12fc509815709ce 0xb5c29e870d01c2 0x16ac0178845067e) (w 0x53c0a585fb022e 0x4742d5818680db 0x1b62fd806d0232 0x184c3c883e708c5)) (q (w 0x54c29e803b024e 0x61c08e81d1005a 0x17ec08b85ab02de 0x1b411a80610016) (w 0x52e3d28d0480db 0xa4a0a7cbff17e2 0x78c04b8263151e 0x45c29e8d2d02ba)))))))) (q (q (q (q (q (q (w 0x159446d88e082df 0x20dc27288c31b22 0x340b78b49045a 0x56408c806d11e6) (w 0x34b40ae81e3012e 0x23da0b7c1170a7a 0x34f44618187947a 0x21140d8c33d0c1a)) (q (w 0x57408c81e302de 0x1b447981591a5a 0x39720b7c1170a7a 0x98c3978d670056) (w 0x1b451e88f28407 0x5bc030820311ee 0x38cc63542039186 0xcf410f82a50416))) (q (q (w 0x87e049830d04c6 0x12fc01586ed16d5 0x98c101821f108a 0x18408b853d00da) (w 0x7440ab420382de 0x18c1018097023a 0x5be08b853d02de 0x104412a87e70efd)) (q (w 0x188c220869b0d32 0x14743f78591178a 0x23dc2f08641085a 0x239c69e8aa31bfe) (w 0x9d402480630286 0x23cc05884ef0696 0x211419e81eb00da 0x50e0b780f101c2)))) (q (q (q (w 0x25c3068a530731 0x24100815b03a2 0x211407681170a7a 0x50c0b780f101c2) (w 0x56c08e81b082b7 0x5bc07880e1108a 0x6c603688f30286 0x175422b87770b5d)) (q (w 0x2d45b685bb00f2 0x746254853d0642 0x74455d872f030d 0x50430688c30362) (w 0x21140a1815b023a 0x5bc07880e101da 0x23cc08b80b109de 0x45c3c8414180da))) (q (q (w 0x4bc0a08c9f11ee 0x16943ec414380da 0x2c2438187870f12 0x23dc39781171a7a) (w 0x1b40978141193e 0x60c2ee415b8286 0x18c05a815d0b76 0x914015416f83c6)) (q (w 0xcc6c38a37108a 0x54a019c0b1028a 0x10b40b78033161e 0x1c9405a88e70a22) (w 0x13bc6058a8f0952 0x2c447684af11e6 0x50464f88f70e5e 0x2240a1806d025e))))) (q (q (q (q (w 0x45c0ad81e300c6 0x211403780e88287 0x183418681e30232 0x2d2037c0630112) (w 0x54c60584a90066 0x23cc27788e700de 0x327c47b872f0162 0x18c036812f0282)) (q (w 0x50c186811703c6 0x802019c15b0112 0x56c0a1803300de 0x67c7964033822e) (w 0x6a41b4406d8112 0x24c37d8d41019e 0x19c0a9406f802a 0xccc00580df00da))) (q (q (w 0x55a036c11d0112 0x179c0a740b595aa 0xd4c21684af1976 0x14ec0a9898501a2) (w 0x256c52180670a52 0x224049826f001a 0x24f40d1811d0316 0x17f463e400d848a)) (q (w 0x1d6c754830904fa 0x1c3c4c784130e7e 0x1244ad8dd30ca2 0x7401681530a1a) (w 0x3455188291376 0x1b408e8333048a 0xf7449281a31182 0x3d5a006cc75127a)))) (q (q (q (w 0x1d1c2f38821082a 0x53c2cb84d503d6 0x2bd406889bb17e2 0x12bc0c5895b1ba6) (w 0x261437686350a26 0x24f40068aa91906 0xf74492811d0666 0xf7449287d118ea)) (q (w 0x129c3d0400d98ea 0xda41b686ed0c6a 0x4740498333001a 0x129c31a400d98ea) (w 0x4a2036c36906da 0x1c441a4806d0742 0xccc006897d01e6 0x3663a811d0126))) (q (q (w 0x2a0206fc3331ba5 0x37c074c0eb01e6 0x1c3c64f40df801a 0x3a41a441178e22) (w 0x3408b80df00da 0x4740498333025e 0x37e19983c2801b 0x54a074c64d14e5)) (q (w 0x9f404b804903c6 0x18d41b7824504d6 0x64c0ce83f28253 0x151c3d2881f0b2e) (w 0x178c09480ff14ee 0x12bc268860508e6 0x3a429d8b79130a 0x2b240688bcb0666)))))) (q (q (q (q (q (w 0x104c106864d0a52 0x131c1678cda81d3 0x57422988a3012e 0x12402984730bc6) (w 0x29dc62884d10c0a 0x46438d84af16f2 0x128406f898501fe 0x2b2431a80d101d2)) (q (w 0xccc29484131796 0x1eaa074c20d0c9a 0x114c0f4412999be 0x34074895a8283) (w 0x1bb43d040e99182 0x9ec10b8c5a8287 0x50c1b541458c9a 0xccc77e8145048a))) (q (q (w 0x50c1d08f0a8287 0x1e82074c8c101d2 0x5a413c41438666 0x54c1f880490742) (w 0xc0408c83f70366 0x8a446e89bb1052 0x23040a1820d0472 0x3a44c7870f150a)) (q (w 0xccc29d84a081d3 0xccc3888c1a8287 0x8345de414581e6 0x237432681450c6a) (w 0xd24114898f044a 0x516199871101e6 0x914542894f06d1 0x53e4ef827b131e)))) (q (q (q (w 0x53a0a9c65112b5 0x316c1808bb10742 0xd240a28153041a 0x3a44be80f30e22) (w 0x158a074c3331182 0x21c33a41458896 0x17dc339870a810f 0x54e2c2801a829f)) (q (w 0x56e20181df073d 0x4940b4c53713fd 0x1e5c61d840282df 0x30c08484b88307) (w 0x61e29e89328187 0x62e1f680c90739 0x295c5f78c6d1165 0x23743a283a907e6))) (q (q (w 0x2ecc46a871b0316 0xccc1ba812f01e6 0x54e0a983808317 0x269c3d281071a09) (w 0x147c2168e5f09ee 0x23ac0c28886833f 0x2364054870f030b 0x2c42778c0a8347)) (q (w 0x14a40d181650353 0x98446e80b10e36 0x59646688c912fe 0x2441d389ad0da1) (w 0x19dc2e987910952 0x2fd4548875b0132 0x1e9438d89450e7e 0x3c8469c88d5118e))))) (q (q (q (q (w 0x2c9429185710286 0xd1c46c8bf71b82 0x14a446183330e1e 0x23446e88cd0ca2) (w 0x310c54840998992 0x251446741a38f22 0x1d6c33b81a3085a 0x273c46382f90e7e)) (q (w 0x83403883331e42 0x233432885291b82 0x614264808d11ba 0x9840b288a50132) (w 0x1f4438d88c31192 0x23520d1cf21118e 0x231c0d187d10286 0x2640c283451e42))) (q (q (w 0x59445282611192 0x1e445e840999186 0x6163c88be882cb 0xec46af87650edd) (w 0x221a0d1c69b049a 0x2cba0d8c8dd0192 0x2cac1a480f315e2 0x12fc37d87110666)) (q (w 0x16443da41d18976 0x231c1d48bd91626 0x1d7430389c71e42 0xd2410685fb0c96) (w 0x2ecc46a871b0e22 0x234c461833301e6 0x3ccc46341e98e72 0x7a405488a50316)))) (q (q (q (w 0xccc07987110692 0x234c0d888d31186 0x232446688c30132 0x62e2168cb28153) (w 0x26446981b11185 0x151c32f87b48363 0xea4589876b1392 0x29f42398f33118e)) (q (w 0x6c438b87391642 0x230c04c80a910ce 0xb7c12a40999192 0x592054c6230c4e) (w 0x14dc65c41b18e9e 0x1e4c3a58d3283d3 0x169454186d08403 0x38e2101c7930ef2))) (q (q (w 0x359c0c1421f867a 0x230c1c98886845b 0x20411640998132 0x2a0a040c3330696) (w 0x25a116cb3718ea 0x194460641a18342 0x8b61ea822c846b 0x90e38e864713e9)) (q (w 0x2a844f087d90d99 0x9763c98653063e 0x231479080bf118d 0x2663ef88c90132) (w 0x130c32d1c15 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257818525302825),(3,220454363217924),(4,106115154387097),(6,6752323574879898247233),(7,128657491853445),(8,9445795941159391469737),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(16,468400752277372933),(17,11953940565911115702281),(21,1107986124788408467),(22,972865490711134341),(23,8560320675132556468377),(25,824257699197952065),(26,348491351239419354061406735586545622040672),(31,139650124816510),(32,824251650809847880),(33,1630311),(34,1144045712696524903),(35,15369789542),(43,954832946501181495),(46,7969952794534355280005),(47,17181605972),(50,8560158545546373832856),(51,92368641532036),(52,92369178402948),(54,57430728741762265953640598),(55,611597694331022807484150743187),(56,5704785945),(59,824251650809864295),(61,8560081978854747611269),(63,217710416633932),(64,631407757716927352315286200405),(65,106115087376438),(66,222654191878160),(67,9224444023324234039398),(70,116556756066369),(71,135805726416998),(72,17114718310),(74,783714856452989024),(75,11678236816),(76,12148113452),(79,4827797863493787298636242756108390),(83,8560113508450185797768),(84,5963320608758734235036160794886178),(87,4353927053985891147849),(88,100616656592982),(89,1153052362330144913),(90,76774759354208298873307262),(94,5598247143644374306629473311858710),(95,4362559543),(96,5192928283520918243663873750278240),(97,119989208389033215431745559),(99,837769592759296054),(100,1148535015250239645),(101,963870387829194903),(102,633902377584593213362441289831),(110,139648446505045),(111,74356907723997784650727572),(116,76773541869103832089215041),(128,31435871735624143372337174),(133,534974393573084163096935488125231522005008),(135,73753182904656193365115084),(136,14647102120587623063570),(139,1103481423031443480),(143,116558433886297),(147,139652205281345),(148,262472608100382515612715655198),(149,963857191877664914),(150,963870386419851410),(155,125906229502054),(156,237711086272214958134509355028),(160,628931574336877928096916750433),(161,7932924209942987178080),(162,5071211541165059937815837818896562),(163,7859137233649222713477),(165,38085074460002242498494494),(166,10805747849),(167,609140252474319156062939545763),(168,9408807860375689306208),(169,5192831711501844954797100908585033),(173,633883637795511623114210771040),(178,1148555356684468320),(179,105559626350633),(180,9076766475296261193824),(182,633902378211913135502300692670),(183,74356870965626973914816608),(185,986391133604241540),(186,69218862436267560658968708),(190,53330676506655),(193,869299193499730016),(194,1148555358362910816),(195,7859182254251058561120),(197,33249297426088779861008406),(198,122608365330550),(202,56631493304364),(203,4501537032622733451283),(207,171521921191281275747487143581850997956633),(208,95668317380752),(209,4685941425712683933737),(210,633895425929192633554361434208),(211,824258248953741414),(212,1148518521636069478),(214,65289890285392777876488328),(215,609131789255712101706524459157),(216,1148522371134308448),(225,85770430505015),(227,1581100),(228,77380660758732454326886425),(230,88521357631584),(232,9224331419586164859049),(233,106113677910112),(236,88521223381088),(238,88521223315552),(239,106113677893728),(240,959367338091905172),(241,88520954880096),(242,106113677860960),(243,106113677795424),(244,9003002018100078477408),(246,35667149065323534627414051),(247,1004359347591618633),(248,3247018808627530489881),(249,5608382211641445982232),(251,4832313388),(252,824251650809790550),(253,463903200232415267),(254,98966919389333),(256,140203504705719),(257,77078282328929733648588896),(258,257520544789322773185970839576),(259,5071211541164949221318197744296099),(260,4649079464410648657936),(270,3689546993468761587716),(271,75566940623002805772673187),(278,9408708772937415729248),(282,328785315336847385),(285,8707894651364685750405),(287,604185772123488610947104571494),(288,9408659227293394673689),(289,495452590436704297),(291,9003074085041038721126),(293,65289927304967415438729271),(296,396351403905458184),(299,12953485370),(300,6174646317),(301,14228693133),(302,77077728908576628560568423),(304,531454995149791251),(306,96218610196582),(307,100616656707686),(308,100616522457190),(309,100617059360870),(310,819752450236145826),(311,783718705347706983),(312,41543162098845212495303009005561208935),(313,819750800901554279),(325,869295344537821337),(330,463918595274227734),(335,12147228730),(339,842268249416818790),(342,3837359656632313913361),(343,4949452701291341560548644437032984),(345,3984965149814424313933),(350,2398355985198087471120),(354,549474892626935839),(355,8188076117),(360,240188176235921611682650202128),(364,35737819275309),(373,15302434957),(374,5152341174138245890498852180754595),(376,7969961814379738636420),(377,5192925805827967506366335093629092),(388,2109620689267213691231374051262468),(389,69825498636343),(391,9445804952206936744094),(392,9445732885816604360800),(397,1153052360249286801),(405,216057726263300),(422,1107989974220185766),(423,633895426002997624247709122656),(424,35667149065308140458106903),(425,463924643527991334),(426,34088551759894),(430,7248552021),(443,5172633493307874108342654270357656),(444,1148542162075721830),(445,34088820293658),(446,8560320675133026279587),(448,463922444504834121),(450,9408965496810155598014),(455,116560782589996),(456,1031423832081375395),(480,633892403614634591978979000416),(485,106115691405456),(486,436897548071370772),(488,609124836751513565189467455591),(500,1031423831812808851),(512,1648386740300103719),(514,108312768168068),(515,109412279795844),(516,116009349562500),(517,124805442584708),(526,32039855012065095822385156),(531,116561924366468),(532,125358017388676),(535,179226167279687),(536,1783461189855322142),(537,179227241136199),(538,1753287),(539,9076870068534930620518),(542,1148520721598849171),(547,36876037919385274512982041),(548,77380661420849020255346832),(549,9076897086833690034331),(550,9076897086833958805682),(552,222658218901580),(554,69218862409250361008365700),(557,77380661420849018376011920),(558,7969952806080905289881),(559,120407396073604),(560,129203489095812),(562,75566940623005555088785586),(566,4021858630813608386630),(570,9003074083389556687011),(573,1153052362061488304),(576,70730204146705235658997925),(577,9003078578194030895252),(579,117110069280917),(580,7932991763387238834230),(581,1071982617677865062),(582,1031424931324387430),(583,9445723876418326364256),(584,30829600855720030204313616),(585,38084963738988908571369513),(586,617050326775963686),(587,887268507200036900),(589,77380661420831975945666656),(590,117112149655684),(592,7969961814379671527572),(593,9003074083387744747622),(594,14027432032),(596,14026940512),(597,114912656490593),(615,38083487868852574695440400),(617,68916889244808478203486355),(619,2109588495269298967992738181750792),(620,8560320693827207323829),(625,1148540513479434336),(626,990910679573102740),(630,9002984002600916377748),(632,4685936913316762279977),(633,95668317397088),(637,16624427273292065200537604),(641,999917878962077846),(643,3800475185030400983044),(644,1153061708111528038),(650,9003074083387409195077),(651,31133418946813199529615398),(653,224308560142381),(657,55531847458889),(659,572003885880107053),(661,3136275277845557878804),(664,73753109117679898526916813),(667,119311441764448),(669,119311441272928),(670,119311307055200),(671,119311374647393),(673,119311374155873),(678,959366236768223379),(682,9076793500193768792262),(684,217706389553168),(685,217710416576588),(687,1148536116775272544),(691,50033685340228),(698,121510733455456),(699,121510732996704),(701,121510330736736),(702,121510330343520),(703,121509793472608),(707,9445881514499107070048),(708,7969952809379641499801),(711,70126146961678702662951015),(714,14905257468874591666192),(716,7099155351487940967603626408411166),(717,122610245099616),(718,140202699612256),(719,122610244640864),(720,140202699579488),(721,122609976205408),(722,140202699120736),(724,29016618026726400930799632),(725,128105185615972),(726,1144036915529629793),(727,1144036915530088606),(728,141304291393633),(736,122610379268192),(737,122610378874976),(738,122610110832736),(739,141302211158112),(740,122609573568608),(741,141302076940384),(742,141302076547168),(744,8006828286427220279392),(745,215507366297616),(746,8191345279406278180960),(747,9445732885817342558304),(748,9445732885816805687392),(749,125907236135081),(750,9445723876418527690848),(754,3726688208735562776580),(757,14905446649199623692322),(758,9076843043636752203878),(761,9076870068534930358374),(762,15235047526),(764,9445764404414980137129),(777,1062977070777794724),(780,553993337607725124),(781,74355690229874573739974759),(782,36876591429803774273183794),(783,224853215133712),(789,98962959425607),(790,959382731254734996),(791,1071984267951915110),(792,9076870065234516426854),(793,100067035111527),(794,16577388646),(795,128108473950310),(796,990909029164671124),(797,15637749862),(801,495452590638030889),(807,3726571101399275610120),(810,16577650790),(811,17114783846),(814,31133418919791601765507113),(816,4353922552585622577225),(817,73752924587170621149184163),(818,4501537039771236974642),(821,292185285143085369019565654038),(823,7933059317933486186649),(824,125359560679527),(829,837768495260770336),(834,69826370822199),(842,1067481769849749549),(847,1648386740300103726),(848,16040943718),(850,140203773485158),(851,16040452198),(853,140203772993638),(855,9003074083387744739430),(856,11275149415),(858,9076843043634604195911),(861,140199075274854),(863,8412580083309285474341),(864,631423173218435065798873907302),(866,67103352851347106931351648),(876,54429986775078),(888,3800358072196287201305),(912,6510256148),(913,453124441573647588874407895078),(917,1071984266945257574),(920,9408902454660233035878),(921,7121267469050499432550),(932,7822257244754672566313),(952,3837319124235667931153),(957,140203102093414),(959,224307486343244),(965,1153061708313116862),(966,62870636635070971071570060),(968,17249067104),(970,141304358510688),(971,17248559200),(972,140202632290479),(973,213857293451268),(974,213862125879372),(975,216056316706820),(977,218255339962372),(978,216061149134924),(979,220459195646028),(981,3911115109377417396240),(983,3252489),(984,9408911431621575180353),(985,3350797),(986,3911142140323983687756),(987,4021867644610805334060),(988,3542063117819367899152),(989,26295833830209098598187012),(990,3252551),(991,1108003718585311379),(993,3252501),(996,3252503),(997,396351403905458196),(998,815240603533221972),(999,3219739),(1000,6510256187),(1002,3350811),(1005,3800484189480675581997),(1006,4989925902353725561850333835370532),(1007,12953493548),(1009,3252519),(1011,3350823),(1012,3219755),(1013,1031440325292630162),(1014,15301681193),(1015,55313042184286451540877385),(1019,69218862292147423706914938),(1021,38083524784860919274651664),(1022,12953493576),(1023,3252549),(1025,117110874480704),(1027,2474723869777703130305468794388498),(1028,65289853518020815200002196),(1029,3911101602428839280644),(1030,302090316134973526648616796183),(1032,32040113293503725050454064),(1033,9445777926760882086064),(1034,436884901003075609),(1035,1148545463496261734),(1037,3837138964855463813125),(1038,217711490449505),(1041,17281079596588255268336518619606491154),(1042,729663412841750553),(1044,1144003375592931454),(1045,9003069581441411424420),(1046,468429893160960045),(1048,4649079464413601824814),(1049,1026909785281298532),(1052,89070912028804),(1053,454910296507916324),(1055,1153061709117907046),(1056,954852191243370580),(1057,99517413392408),(1058,98966919331972),(1059,1099008066819752038),(1060,1108014716520022118),(1061,4501424438782214946858),(1062,9445881511200907837542),(1064,574473397312222656696186904738),(1065,609140252252773572995693297766),(1066,864780198695960640),(1067,160630559239894627827267003932194306654212),(1068,9408938471362221334630),(1069,3578961114515022086169),(1070,9003042532902391062676),(1071,729666712316706840),(1072,74357387307811907510091878),(1080,423386199433338905),(1082,217711490408545),(1083,130307497607301),(1086,572010483352477741),(1088,6752323570481449033864),(1096,9076870065235590168678),(1098,3541982045879048273936),(1099,128657491853468),(1102,779209057398898712),(1104,680083678659026964),(1111,73752592523240602864861316),(1114,218258830065735),(1117,314473646569853334954107412500),(1119,57181383196717),(1125,1053962173800874068),(1127,302093036734698111710867800108),(1131,609136625364445089288950341687),(1133,55531511701549),(1138,3542058614219740479497),(1140,1842025578270933025),(1141,1098978926540390548),(1144,436897547534540832),(1146,9003002018100078125204),(1150,8707894651364685938852),(1153,35738087776304),(1156,304562569509822880558711250960),(1158,8560320671284265689221),(1161,954846692409614360),(1163,519994362848713737483528077444),(1164,272378244514519284621179805721),(1167,119687567288489461315674144),(1171,1062977070777917636),(1173,3542067630215893598232),(1179,75566866754954021261688934),(1183,7933059316282608001171),(1184,120409074065540),(1185,29319771881897334705340461),(1186,2555875795345253617333719280558153),(1187,74357608907455764484284594),(1188,999917878962176150),(1189,10201342041),(1190,32040113293503725050454061),(1194,1807988108998335512592),(1196,42540468483750197474528594119073538086),(1198,3320756242576816054302),(1199,69825834000446),(1200,3541982045879048273929),(1201,334876401246324254943303312956332473655364),(1202,69825834000443),(1203,9408830389920846012573),(1204,3542202739855123136536),(1205,6778478637),(1208,1783461189653897241),(1209,1044950023857815697),(1211,1765446791144415257),(1213,21103969179241865408069809969553580062),(1215,8523522113),(1219,4353895523839958990921),(1220,7181475932),(1221,360328107062009881),(1222,69825297080375),(1224,7248552027),(1225,1098977825887821971),(1226,69825834000439),(1227,117657945514073),(1228,3468384250457521315862),(1229,31435318297265438485389329),(1230,4058752127206357917737),(1231,1044943977483362406),(1234,38387305887873854989656080),(1235,3800452665933491224649),(1236,884795),(1237,125356809224284),(1239,1144013821691543616),(1240,1941626),(1241,3542139695506580029456),(1242,3911115109376611991556),(1244,9076798003793328914582),(1246,1130529414847176891),(1247,9371761227297125474329),(1248,468429893160771625),(1249,486445391383207977),(1250,75566940623001157109244051),(1251,15302230123),(1252,53330676531225),(1253,1099004214770999398),(1254,1044961022799421613),(1255,31435613377602877586178072),(1256,463904850171019305),(1257,14362542169),(1259,1941725),(1260,128099816112168),(1261,4058752127205888016406),(1262,12147294266),(1263,57181383008297),(1266,604186980938614244832480403494),(1267,1148555356886458470),(1269,837769594772398143),(1270,9003002018649833939091),(1271,9076798002144061595846),(1272,139648178307161),(1273,572009935274672173),(1275,75566055071195379099230367),(1276,1004372544080232558),(1277,1026922980896514088),(1278,454910294695854096),(1279,9076770979996407218326),(1280,69823350890544),(1281,4685905392519095156781),(1282,3800358068347996520473),(1283,5704884269),(1284,224307687669805),(1285,9224403478279714316390),(1286,6778363945),(1287,8781713156154108223584),(1288,837758600931737658),(1289,7859114700806403817619),(1290,69219378967641615043338372),(1291,9003074085041038983270),(1292,32039854976019254292553746),(1293,468396903785332753),(1294,65289927304967419196825655),(1295,14362771575),(1296,1112510068736827588),(1297,9003002020299303198868),(1298,106114751733918),(1300,869295345141883030),(1301,9076622340864248823952),(1302,604186074244249558057104089251),(1306,56631627382820),(1307,1107986124989816982),(1308,753723),(1309,3911115112128210075664),(1310,8523653165),(1311,8191345281055680061594),(1312,2150192940044241323002223600615428),(1313,7969817690944050552985),(1314,7895909081720715673622),(1315,125905692598408),(1316,74355948493304303560368272),(1317,1044931881915932808),(1318,140200686117008),(1319,1022438076189417620),(1320,6778748973),(1322,9445804952204587901030),(1324,9371810715761507786807),(1325,9076770979995400216723),(1326,140200551866512),(1328,26575806509),(1329,549474892626976794),(1330,8560320680630114459781),(1331,1062977070777671843),(1333,106115020029976),(1334,7969961814379738693785),(1335,69822948237334),(1339,51682885672982),(1340,6383334649110935617672),(1341,62870636657588969543925896),(1342,1040492),(1343,59380540940324),(1345,12953460894),(1346,9003042532902390931589),(1347,1031424931995656294),(1348,6752323573779983917158),(1349,8449581680390569140357),(1350,1099007517265797316),(1351,11879653534),(1353,10805059646),(1355,1108014716520284262),(1356,8560320698775009304709),(1357,73752924596188818204934349),(1358,31435871632023757810442248),(1359,2150190462955126252158751932211216),(1361,100616253915238),(1362,59380608049188),(1363,609136625364764877852272533606),(1366,1031433178601300070),(1367,855784546461098086),(1368,1017922379719188582),(1369,35666780062882018712018969),(1370,108314177724548),(1371,531457195314110505),(1372,1031441426414936227),(1373,1107989974220087459),(1374,4501537032623471943730),(1377,3246955742287815188500),(1378,8449577176790941769861),(1379,3984951630217771065385),(1381,3837386664484639416328),(1382,7969961829224420925593),(1383,486445391383535689),(1384,9003069581441411489961),(1387,463906499706937385),(1388,73753182891128349166551142),(1389,178677753790540),(1390,574464024742419781414476505113),(1391,1053944579265757355),(1392,7932969247040450404496),(1393,531460494117494822),(1395,75566940623001156840759443),(1396,35737148137504),(1397,531485236082286662),(1398,1031423831544315944),(1399,391847256133091353),(1401,3984965150914137309189),(1402,463922444504809545),(1403,1153061709118423142),(1404,50583441154068),(1405,75566866754951270469378150),(1406,1144035809843478612),(1407,1130507972357013670),(1408,8560320698775345209508),(1410,9003002018100078354585),(1411,8560226105037402456160),(1412,140200551833744),(1413,106115691372688),(1416,4353877509441516658758),(1417,69826907979838),(1418,4353868500592994476102),(1420,58337423101966339470942311),(1421,954878033189175392),(1423,66498890031626628634001540),(1424,1040476),(1425,4353827965997123420182),(1426,50583441154116),(1427,4538430527368699109414),(1428,102265856426024),(1430,9003002018649834406021),(1431,75566940483364826897465493),(1432,12953501750),(1433,5571448186699267104850),(1434,609138739398439132322914582646),(1435,869299193499557984),(1436,65289927142860925175013524),(1437,106114550341785),(1438,1810559),(1439,12953542812),(1440,262470491963639815253252096016),(1441,139650930155646),(1443,73752592536779443454361757),(1444,108312969625746),(1445,292180448849484069200078495783),(1447,7969952806079697199254),(1448,95668317429913),(1450,1044961020786090148),(1451,38387305910397901178519568),(1452,7859128216003466666008),(1453,572004985391734809),(1454,1153052361323290800),(1455,1153061708850094270),(1457,8191327264457341984921),(1459,7821991490589376749609),(1460,968378385771675807),(1461,4949472509238775234862699766775945),(1463,698235057715132394369278263314),(1464,8523710556),(1465,486445941139071012),(1468,486444290798067748),(1469,4095668131704727093292),(1470,67077457846357),(1471,633902378359595185476606435430),(1473,3837377684775725506565),(1474,1099003115796201620),(1475,9224471030624857383014),(1476,4353823444802960932889),(1477,968374536876777616),(1478,633902377695408800638403158112),(1484,1130524467246309524),(1485,117659959255191),(1486,1071965574308085862),(1487,69822948237350),(1488,4685936917165052977193),(1489,73753035317191154599231620),(1490,51081801748077405184385049),(1491,3837170490052855488520),(1495,1053962173263855674),(1496,35738289020969),(1497,7933059319032997683348),(1498,999917878961684551),(1499,9113754549483296104617),(1500,1053962173263904832),(1501,128657491853492),(1503,77075773324007489383063655),(1504,3579064689608527872017),(1505,38387305919409498479771664),(1507,8707894644215175782502),(1509,463926292661215268),(1512,1153061709118160998),(1513,75566940623001154357485715),(1514,1053962173263822902),(1515,140203101831270),(1516,572010484829003835),(1518,43828246911458822951895086),(1519,4989943235028163053393220659781640),(1520,38387748600715076633305108),(1521,125909316288644),(1522,4686022498754260115515),(1523,7822104087728161824816),(1524,9445881521097653338208),(1525,1648386740300103743),(1526,2398355985198423097384),(1527,572024230804463647),(1529,74357608907455762940706985),(1530,35738087710761),(1532,35738087579673),(1533,3246847647099859902472),(1534,140200283398310),(1536,3837233542096906035205),(1537,257522661258232988006093234193),(1538,140203102224486),(1539,3247009785483343634437),(1540,468400752277348360),(1541,1148535565005955174),(1543,571992890763747369),(1545,3246919713490326421521),(1546,257522660704686531363129729047),(1547,486445941138989091),(1548,53330676416537),(1550,3837125451857222836232),(1551,9445732883614561083488),(1553,1148524020133961894),(1554,1837521980321538093),(1555,531457195313979417),(1557,727940178934492593807220350984),(1558,35666780062882019517390879),(1559,32644834507276465109377092),(1560,1153061708111732832),(1562,9445732885817342435424),(1563,4501537032622733484067),(1564,105009870544921),(1565,106114550341728),(1566,8523595838),(1567,436900846807425041),(1570,572024230268117079),(1571,99517815881782),(1573,824258249222332518),(1574,572024229194113079),(1575,9076870068534930751590),(1577,14227808281),(1578,31435318265738591692202009),(1579,3837377684774920232965),(1580,69825297129527),(1583,69825297129531),(1584,6752080344761731047497),(1585,35736879570961),(1587,2693517393479137001497),(1588,8523620437),(1589,1022435876964696212),(1590,69823350825001),(1593,486447590608248900),(1595,9408794335282215788569),(1596,499956736397221924),(1597,9445881521097921052768),(1598,4501537032622934810643),(1603,633899053370824349284533289165),(1604,73752887702700670785831116),(1606,75869098223371226418159803),(1608,3173164278886158188548),(1611,53330676473887),(1612,102266796204086),(1614,9003002018649834152084),(1615,1026937271796375576),(1617,74356833937021490886369432),(1618,436884902143983641),(1619,35667370430758769427931209),(1623,73752408055811411581018258),(1625,33249297426088779860983830),(1626,67103352950386161659338793),(1628,9003002018649968648388),(1629,4353854988144777797702),(1630,73752592536779443454517401),(1632,8375794705194437501081),(1634,1810554),(1640,9003002017000365129797),(1644,59380608049220),(1646,69826908110910),(1647,53330676359185),(1648,3542139679013033197592),(1654,794715),(1659,3800421139085892444185),(1665,3800421132487614578713),(1667,16322195845417702990692356),(1670,876589),(1672,725127920196157448),(1674,9076667379610173989008),(1676,3579082729847171317777),(1681,1031430429688012966),(1682,4353900032388126613551),(1688,572022030170857527),(1690,968391031162069145),(1691,3984965149813551734804),(1692,876645),(1694,9408663734191557648528),(1695,3578997135614587117588),(1703,3578997148809330630676),(1708,1148555360443310255),(1711,572024229798092847),(1715,1148518522240229545),(1718,73752887684684622807072900),(1723,5071211541165059919798140304507026),(1724,69826908110942),(1725,4353827965996116385811),(1726,1107986125593821343),(1727,139650527117356),(1729,31435650374687562141933576),(1731,463926292795432998),(1732,3579082729848782200849),(1733,999917328065290387),(1737,8560050449808729768068),(1739,7268485587786690797638),(1741,100617395003524),(1743,3726638666391285735444),(1745,1112518865903722660),(1746,74355690216364325486231688),(1747,1144042962843959422),(1748,819750800968704165),(1749,3800421132487614603289),(1751,92369782382724),(1754,9002826357370692771973),(1759,1112518866104737967),(1760,745557),(1761,47152018080079915230937104),(1764,572013781484757033),(1766,6235720156976914792593),(1767,71335183677956398759051412),(1773,6778789965),(1774,56631627194409),(1776,1099007517265797284),(1780,572024230804963375),(1781,486444290798067732),(1782,1941631),(1785,8449599694786998206597),(1787,31435650374687562276347921),(1788,974956),(1790,69825498636350),(1792,8449599696438547390597),(1793,9076798001593970114583),(1795,531454995149824019),(1796,56631627194404),(1799,12818325552),(1802,531458844850053158),(1806,463904850170945558),(1811,571992890495311913),(1813,454914145805574217),(1815,8560081976655387877385),(1818,680091924392255496),(1819,8560320691627646886052),(1820,75566940623002805772632227),(1821,1053968221517553861),(1829,31435502800738821360656454),(1839,4353850486194484994118),(1843,7969714102104837202053),(1844,1062977069368344687),(1847,619044377030187124733630783666),(1850,1153061708313092311),(1853,35667370430758769427734575),(1854,7986749525),(1855,532372252379549026161985265815),(1859,1053962173263577112),(1862,7711207445555250233352),(1869,4827797863492606607893446817030214),(1870,140204578537635),(1871,807168341448910074680627986440),(1873,7047412931614827815060),(1876,67076987985997),(1880,314473646569893875051563532364),(1881,328789163828871193),(1882,83566776385560),(1883,7859128216003735101586),(1885,92370050875529),(1888,729669461565677652),(1889,999917878961954963),(1906,85768819892295),(1912,6235706646178032681105),(1913,35667149065308140994945062),(1919,8560113505701406736547),(1922,99517077078056),(1926,1144013821691543610),(1928,10201022488),(1931,74357940935341590908985522),(1934,468429893161033796),(1936,1531948),(1938,1153052362330144817),(1945,12550840364),(1948,7121204404911619604625),(1951,102816485146648),(1952,99516003336216),(1960,391847256401567769),(1961,99517076963368),(1962,531475337725796374),(1966,968378385771700377),(1967,1026937271796531245),(1968,12080070700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9de00f802504f9 0x156a13ccf1d0611 0x230a141c73b0e7a 0x2b6c20f40998132) (w 0xa263968168850f 0x1e2c42685a10869 0xa363c880910c76 0x2bd2147c0910f1d)) (q (w 0x1bd464e42918b0a 0x17c41a0870a8527 0x309c55b87b88533 0x19fc3bf429d827a) (w 0x35e2152c9890eb2 0xade2da87ab0d32 0x5e215cc071193d 0x3cc27241798016))) (q (q (w 0x161407f89488593 0x93c1d78ba106aa 0xb5e33386648597 0x139a171c7911861) (w 0x1752172c4bb0a6e 0x2902173c5dd0eee 0x12ec09642e98dca 0x203453742f7897e)) (q (w 0xc5e25d8542861b 0x139218ec74511ad 0x241218bc4eb062e 0x224202bc97500ae) (w 0xc962fa82690c6a 0x38ec19b833908c1 0x1cb447a83771cde 0x36bc0ac434789d6)))) (q (q (q (w 0x200c275415982ae 0x2560e6809486bf 0x1b321b0c5371439 0x24431d8b7f144a) (w 0x9521b2c83f0cae 0xb8473d436785ba 0x12cc25889b486d3 0xda41f8437189a2)) (q (w 0x1784325882c86ef 0x13dc0cd89868733 0x341c3f284b7010a 0x10b431182df0152) (w 0x271c418439f8e32 0x17ec3408a3d1322 0x7042e943bf8576 0x151c2de43c38372))) (q (q (w 0xe6420883be87a7 0x15442a585b8877f 0x7d4195825487b7 0x153c2a485b883eb) (w 0xf6c39d87a487bb 0xf7468687a487b7 0x189420b81f50dd6 0x10e41ed843b0c9e)) (q (w 0xe6420883bf0c46 0x14bc38c864b0bc2 0xf4e1e985be83eb 0xf4c0dc81c10ab1) (w 0x1f8c3f38d0d0efe 0x188c21c841103ea 0x14bc1cc85e1077e 0x9520fac7190c96))))) (q (q (q (q (w 0x1a0455289430426 0x7d43f083c307a6 0x189421c843b0c9e 0x1c6429783bf0c46) (w 0xe6420885e10c96 0xbf42f0837683eb 0x7d638c864b03ea 0x1e9212ac03310d1)) (q (w 0x192c62b42d785ae 0x21e429b887a86ef 0x219469a88b68733 0x2d6440443bf9172) (w 0x21a41edc3331576 0x21ec1cc87350976 0xe841df81f910f2 0x16843c8816c83f3))) (q (q (w 0xebc25d88830e5a 0x21ac43c887b0732 0xfc47b416d8742 0x243a1eec3af0733) (w 0x6121eec3dd147a 0x1cb42d085010e02 0x162448e43ff8a76 0x241c29e83a311de)) (q (w 0xe841ee83ff12ea 0xf7602181f902da 0x22a41ff83af1181 0x7e40b683dd1172) (w 0x23020b6c3a10086 0x28f41cc41f9947a 0x14dc4f741f983f2 0xf7463b88b687bb)))) (q (q (q (w 0xaec0fc872d0b42 0x24720fcc1f50086 0x23ba1ffc74f12d6 0x91415d8241069a) (w 0x17843c386970c4a 0x1cbc120440f8f22 0x192c15d83ff081e 0xffe1d081f50e32)) (q (w 0x22e41ff8a3d1309 0x2ba41f9816d03f2 0x1f6c1fb416d83ea 0x84c1cf416d82da) (w 0x192c1fb83051c12 0xddc5748d870a3a 0x1eaa0b6c5e102da 0x269c27c84b5020e))) (q (q (w 0x28c09e4107885a 0x10820fcc0510886 0x12ec1b0437795b6 0xe7e45a855886c3) (w 0x7f60d981fd02b9 0xf8452e84f3183d 0xffe37786ed0f12 0x2a7a207c07110d1)) (q (w 0xf3c3c344178bce 0x15c42f244218e9e 0xd0c422443981a6 0x12ec3a78859126e) (w 0x123413388528877 0x118e5aa809888a7 0x11f638b85930ed9 0x250a242c53511cd)))))) (q (q (q (q (q (w 0x168439e848d8ade 0xb643b088f70eb6 0x129e04c8a3d0d02 0x239c05786e515e9) (w 0x23bc5e887870d2e 0x161438e85a10f22 0x962258c6ef0dda 0x12d64a182598ade)) (q (w 0x253225ccced05b2 0xd74341867d19da 0x264424687608987 0x23cc246c68105b2) (w 0x131e26188ed0e1a 0x15943c88c350935 0x1d8447b853711c2 0x129c51e87131352))) (q (q (w 0x1bbc15d85fb0d02 0xffc73f449b898e 0x1e1429d86a90a0a 0x16843c8886917d2) (w 0x1c34476812700e2 0x1bb41a5849b11e6 0x238c26386f30dde 0x239c0c98af487ff)) (q (w 0xe841f883f312ba 0x1bbc3768af70f12 0x281c6e088ef095e 0x23b426381270f22) (w 0x4344ae83f08937 0x16142588a770742 0x49c6e08a070936 0x43647784c711da)))) (q (q (q (w 0x6cc434853d05cd 0x29741f98aef0952 0x12c43c441278742 0x15943718791024e) (w 0x1d843ad88f711c2 0x23cc3408a3d1352 0xffc477810d0e1a 0x238c26386ef0dda)) (q (w 0x23cc32588e6821b 0xcb40888430824f 0x9141aa8357031e 0xfcc45385ab102e) (w 0x17ec38e8bb107e2 0x2a2c21d4111808e 0xe1427e84c311da 0x238c3bd828f051a))) (q (q (w 0x11c3a78655021a 0x2ba424a81fc851b 0x229c42c86510602 0xa34122838509fa) (w 0xe845eb877b051e 0x1954473810d0222 0x265447b874f11de 0x4bc47180bf11c2)) (q (w 0x25340f488ec8223 0x180420684110826 0x1d8436f873d0aca 0x434340864b0eb6) (w 0x4364718d0d11de 0x20541d085a1051d 0x21a412088a71762 0x265447b874f0222))))) (q (q (q (q (w 0xaec32a80bf11c2 0x23cc47788e30696 0x2572086c8e7021a 0xfcc5f786830a8e) (w 0x29f461e8a011642 0x44638e83af0e72 0x3fc1d085651ea9 0x1e4428187890182)) (q (w 0x23b403888690a76 0x10c38e85a10abe 0x23dc3a788ef0e5a 0x43405f88e10222) (w 0x33b425a410d91c6 0x43647182d9021a 0xfcc1fb83ad12b9 0x1b845a5835283fb))) (q (q (w 0x10b428e871d0dbe 0xa3e051899a851b 0x397c34187ab03fa 0x10b4146875d0eb6) (w 0x1d3c3c88bd10c8a 0xebc1d688e111ee 0x343416c83a10746 0x12e4473851d0e3a)) (q (w 0x26620fec8e3021a 0x23da0c7c193031e 0x63c4958241174a 0x7f45d883f3114e) (w 0x43425c88e70a3a 0x4361a582bb11c6 0x100a0c7c58d1859 0xb920c9c1e50f2a)))) (q (q (q (w 0xea459089c90aca 0x99c5438b3483fb 0x2c9a146c48b0c6a 0x292c13942e78e32) (w 0x25cc04580ad04e7 0x1b4c23d832d8956 0x8be1178098870b 0xffe43d807112e9)) (q (w 0x146c39e8c251021 0x273404c44119a1a 0x10ee038887e8863 0x640078017080d) (w 0x89e1138098892b 0x1a8432a84350c5d 0x167c541449b9092 0x1e5c58386d50bb2))) (q (q (w 0x167c0348a7a894f 0x30ec2ee85d90a7a 0x1e435386b90d6e 0x24dc21a83890c5e) (w 0x1d4c3cb84571282 0xe427540698aea 0x12f403484250c2a 0x1a6023870d0aea)) (q (w 0x10fa03cc9a9053d 0xc32011c4430046 0xca439f89a919da 0x15bc590430d8772) (w 0x19645db430d861a 0x3062d080c088af 0x2eea258c71915d5 0x9c14344b58aea))))))) (q (q (q (q (q (q (w 0x2c9457c873b08e2 0xa1e6e0875d0ec2 0x188a263c68f0131 0xf7220bc629082e) (w 0x151c3da44d18e6a 0x15ec0a78e8689fb 0x13a465c836316b2 0x45c115833307b6)) (q (w 0x21a439a89130976 0x27bc2cd86810132 0x1cd4489804313fe 0x7cc53e88730a5e) (w 0x19c4176414f8a1a 0xb341c5836316b2 0x21a411583db03c2 0x10c4ff814f05d6))) (q (q (w 0x17ec286876307da 0x26418c867703e6 0x244c25d8a7d0d02 0x3ad20a7c9d30e6a) (w 0x1a040a7886b017e 0x10c2aa414f94fa 0x2d6471d8a4f13a6 0x299c30886131b46)) (q (w 0x2b444d8870d0a1a 0x21a432c870d0466 0x21fc489873903e6 0x32e44e9414f829e) (w 0x251c43642ed8a1a 0x166c3b68e870752 0x2ad439a89ef0b0a 0x14bc25d82cb10d6)))) (q (q (q (w 0x108c43989d30086 0x2c842b282ed084a 0x1c5c39c850d1226 0xb2e0f9814f10ca) (w 0xbb604c884310d1 0xb2c432887f1bba 0x21a20a7c1f3029e 0x53e489814f0e22)) (q (w 0x364a0f9c3050579 0x3ec5ac825f0cb2 0x21a4386823310ba 0xaf651e887f1226) (w 0x10341068475055d 0x21cc3288445040a 0x19dc39c875d0aca 0x244c51e887f0e1a))) (q (q (w 0xecc67088630602 0x31b45748a7d11ca 0x21ca102c14f1762 0x21ec21a8ad9134e) (w 0x152410284bb097e 0xaf443289f30a8e 0x19dc39c875d0992 0x28f443f870d14fa)) (q (w 0x25a20a7c913029e 0x21ac1d78c4d05b2 0x257a0a7c739029e 0x81639c8d5f0762) (w 0xabe38b89690ed9 0xabc15ec3a91139 0x26439c820510c6 0x23a41fb414f829e))))) (q (q (q (q (w 0x81439c887d0a36 0x269432f8d78855f 0xfc41fb81c10b6a 0x1db20e0c56f0e2e) (w 0xb2e38b83ef0b6a 0x70416582bd07e5 0x29f443182af0132 0x1ce40a78ced0eba)) (q (w 0x106430c8ea8829f 0x8e611c80988383 0x220c43480c910c5 0x168457b42bd8e2e) (w 0x21ec37f8e7d0f22 0x1c6438b88830e36 0x1e2a165c2bd10f2 0x2621d8c7910b42))) (q (q (w 0x2c247438bb10636 0x1e441d88e750742 0xde44328e7d05c6 0x1c5c44180910596) (w 0x21e438c871b10f6 0xb1c1d842cb857a 0x21e4165886f07aa 0x1c6c43d86d7057a)) (q (w 0x1c6438b88830122 0xb2e3468c86857b 0x10b4258431b8026 0xca41d18bec86f3) (w 0xf6e0a7886e8767 0x35643cc85c90405 0x2fc78842039876 0x21a4535886f0833)))) (q (q (q (w 0x135c16a84fa8a03 0x4c6099813104ee 0x4ce50280211921 0x151c2af8769131d) (w 0x6543db89790ad2 0x142e23985e70dbe 0x142c60a8303073d 0x1d6c4c0813305aa)) (q (w 0x424082842b0eba 0x276c31486df0bd2 0x381c1218643133a 0x140412786470e3a) (w 0x142e0428594873f 0x28456182770439 0x142c1f78ac28a1f 0x1bc460a850f0262))) (q (q (w 0xb54082824f0c8e 0x12c13b8bfa8263 0x2004402879f0c3e 0xb540828131085e) (w 0x4c6323824f0266 0xa242c2876913e1 0x14344e984bb1292 0x17a4215813118a6)) (q (w 0x18a44ce80ff0dbe 0x1c7470389db0486 0xe7c2fd824f0c8e 0x4244ed41338a02) (w 0x4c213bc24f0c8e 0x17a44ce839f0bf6 0x14cc3148e070486 0x140438e82770266)))))) (q (q (q (q (q (w 0x4c6127864713b6 0x14e4396804313fd 0x337c23987aa8267 0x9de3ad8ced0eba) (w 0x93c4ed81990756 0xa2612185e70dbe 0x23ba1cfc39311e5 0xfbe47381330cba)) (q (w 0x22640998ee51135 0xe4c1f788ec8a03 0x372447043ef8a02 0x14061c9838911ee) (w 0x22244518dc9053d 0xb1c0b383ef0a02 0x3fc38e86290262 0x1b7c127864713b6))) (q (q (w 0x26a45d743ef8486 0x142e2cc85bc8a03 0x191c4ce828907dd 0xfbe323899c8513) (w 0x2072287c6630131 0x146421787bd0bce 0x18a412186df0a5e 0xa2438e8647049e)) (q (w 0x144621686288513 0x161a28dc8ef11ce 0x24746e4898513ca 0x1c3c0f28403070e) (w 0x26741d082430bbe 0x191c12781310512 0x2ba44b0827e8a9f 0x3ccc2a8c6470602)))) (q (q (q (w 0x24c405f83ab123a 0x276c0cc812f0a9e 0x93c0988289133a 0xebc4c2454f8c8e) (w 0x153c3cb87911262 0x153e1448647133a 0x23bc2a786431301 0x93c28887fc8a9f)) (q (w 0x146c2a7871d0c8e 0x155612786470e3a 0x93c323871d0a35 0xebc2498f328a37) (w 0x24a405f83ef122a 0x1c74323824f0a22 0x124e2aa854f0a36 0x238447b874f0309))) (q (q (w 0xfbc56b83a1075e 0x1e5a0c2c2890926 0x1b7c4fc45118512 0x14ec38e8243196a) (w 0x146e09882890926 0x1d2c3a684791775 0x16845f485d70036 0xfbc1d0851b11ee)) (q (w 0xa240f284930a76 0x61447185110262 0x11e61d18a58830b 0x32d2288c53b1969) (w 0xa24249853b0b42 0x1444249451b8262 0xb92288c1310512 0x15446bf454f81e6))))) (q (q (q (q (w 0x4c4097824f0756 0x1da4144851b07de 0x1c742c282430dbe 0x15441c389388aa3) (w 0x90c36f8769124a 0x93c38e835b0332 0x161428d83ef030a 0x1b9c12145118a22)) (q (w 0x11e40f280b48487 0xd6c28880ff173e 0x6141f7851b0486 0x4c414484930a76) (w 0x23da05ac24f0e3a 0x61645181318726 0x93c121cb9f08f2 0x32ea144c32913a2))) (q (q (w 0x161425785130c3a 0x1e441d8878b1262 0x1cfc14483ef8d2e 0xca456b89d10742) (w 0x64a249c71d016a 0x1e540c9c78b09c6 0x2d434b82890926 0x124e19489d10742)) (q (w 0x281c6868dc11061 0x218c084889a89c7 0x1e2c2d083950a23 0x1c741f7851b8f2a) (w 0x2d0c23c43ef8d2e 0xca4271809907de 0x2d4249873f0742 0xd6c5cf8ab715ae)))) (q (q (q (w 0x1c7419489d1049e 0x1cb42d0850487df 0x24bc49884bb0a6e 0x218c1c988688927) (w 0x8222a8c86f09c7 0x26468688230606 0x381c08484930a36 0x2adc56b86970aa2)) (q (w 0x27441db83a1173e 0x93c194835b01fe 0xe5460a80988927 0x11e4451864712b6) (w 0x2d432384931106 0x2744127835b173e 0xe561f7871d0652 0x554056803100cd))) (q (q (w 0x15f407685dd09ca 0x2d3c44444798a7a 0x17c0f2853d08f2 0x1e4423c44938f2a) (w 0x124c497888f03b2 0xca41ad80ff04ea 0x2b5c1f783950486 0xca438e824f13a2)) (q (w 0x13c61f84d68487 0x2b5c3c98166872b 0x19a45b743ef8486 0x8243e7844f0e8e) (w 0xedc19483950ba6 0x9f43f9810a872b 0x4d404285d304fe 0x16141ca8085837a)))))))) (q (q (q (q (q (q (q (w 0x381c29983ef0f16 0x2adc56b80b50d2e 0xedc1d0835b173e 0x93c121832913a2) (w 0x1542085c71d0c8e 0x212085c10b15ae 0xb5a042c24f0c8e 0x207c2b7856d0186)) (q (w 0x142c2df83d31042 0x29426b40c38212 0x1d6432f8209009e 0x2141ca80c30b66) (w 0x220c70385330e7e 0x2adc56b80b50216 0x27441db835b173e 0x191c12782430652))) (q (q (w 0x2b5c0b340858e3a 0x3fc09940c38486 0x23b4127832906b6 0x224c085c39311de) (w 0x1c74292852f0a32 0x226c32e889285af 0xd6c07f88990266 0xb5c38e824f0652)) (q (w 0x239c32e810a8267 0xb5c38e81330726 0x90c04282890186 0x21a2042c2430fa2) (w 0x2c445640c3890a 0x1014274410b91f6 0x27b459684048267 0x90e29c84bb1972)))) (q (q (q (w 0x24e04981cf1671 0x73e11983350691 0xa264b4819d0295 0xb5e29b85a10bad) (w 0x175a1cac477142d 0x14f422e43b78a76 0x14a471543d3866a 0x113e1ef8aae87df)) (q (w 0x11760f8842b15b9 0x1d6a120c38b0481 0x15411a827f0582 0x1e8c12885588583) (w 0x85470e830305f6 0x1bc460a8a05174e 0xf1217dc24f00aa 0x10bc4388767033a))) (q (q (w 0x1c437383290c4e 0xe2e17087f51002 0x41427d83031045 0x1e7c170838b06b6) (w 0x83c1278e07042a 0x189c084842e820b 0x200408286d906aa 0x381c10a820f0f3e)) (q (w 0xcac1c54105849e 0x12c42b8e1d06b6 0x41413e8a1b18f2 0x381c05a852d05f6) (w 0x12e38e824f0c8e 0xa02027c04f1839 0x16fc1e1805905fe 0x17fc20d87a50f5e))))) (q (q (q (q (w 0x337c6e0807f1476 0x7042918761164a 0xa8a082c56d1312 0xd42151c2bf1352) (w 0x274470e80ff176a 0xc0e15d839a85f7 0x262195c3970131 0xc6404c422b8456)) (q (w 0x8de11b80988633 0x262112c2250131 0x1a2404c435b8d22 0xe5e15d839c8717) (w 0x2621cdc6930131 0xaec15a42cd859a 0xac615d82b0856b 0x2621cec68b0131))) (q (q (w 0xaac04c42a98552 0x1ce03980988557 0x2b7a1e2ca470131 0x2ae404c442f8576) (w 0x124e4e5809888f3 0x26226bce370131 0x176c04c44fb94f2 0x148e41580988a37)) (q (w 0x2622a8c2bb0d7d 0xaec4d545558bf2 0x161e52a80988b07 0x26209bc1370131) (w 0x5d404c42a7854e 0x16265e3809882eb 0x262240c2bb0901 0xaec63b43918722)))) (q (q (q (w 0x165e3d880988b2b 0x2622cccc4b0131 0xc3c04c423b8476 0x56e15d815a861f) (w 0x1a203dc07b0131 0x115c04c40698576 0xaee21d89348133 0x3c21dc82510bd)) (q (w 0x89424e4457802e 0xaec4bc4225846e 0x2414038886a846f 0x18fc2cc45ab91f6) (w 0x16ee32c8de08b73 0xaa62fb82a90ce9 0x189222bc01908ad 0xa6a1b3cbeb06ce))) (q (q (w 0x1c44a8427384e6 0x1924653429b90e6 0x2cdc01a86c48b7b 0xd60f28a431506) (w 0x2852208c8e90821 0x118c3078dcf0072 0x5ac0c44039898e 0x21d46ed82828b7f)) (q (w 0x196403281828b93 0x129440945cf863e 0x24e4574832a8ba7 0x23dc01f88c10726) (w 0x3acc4ad45db9146 0x2bf22f1c847041a 0x1a8479245f580e2 0x178e34380130bc6)))))) (q (q (q (q (q (w 0x17d40c2c1851271 0x17642cd85408beb 0x26fc47b45f98bba 0x3942df46079146) (w 0x17742068e8c8b7f 0x1132306c53703d2 0x250403486d3011e 0x167c26389251506)) (q (w 0x28c2ec84a7053a 0x103421284450932 0x14c46d384bd09d6 0x4c02385e301a2) (w 0x26140848dab0276 0x230402a86510c1a 0x6cc1f687970732 0x256c38685f50bb6))) (q (q (w 0x4bc303897d13e2 0xe3447b40698e3a 0x228c49c80bf124a 0xc04039406980d2) (w 0x91404b85bf04fe 0x20a424e89171c76 0x267c54b85ed0d4e 0x4c0238635086e)) (q (w 0x1c341728985085a 0x10ac212895b0ca2 0x28e07c88f6811f 0x19442068441011e) (w 0x89c287408f92b6 0x8243dd818a8277 0x9fc40d82dd0922 0x4ec1808bb11a1a)))) (q (q (q (w 0x4ee328805503d6 0x185c11d820d18cd 0x12fc09d882910ee 0x28c2758705097a) (w 0x15404781e9130a 0x6d445183991182 0x17d42ed81b30376 0x25f44f8895b0e1a)) (q (w 0x1a4487812f0c0e 0x1a4098893880d3 0x283419540699146 0x23044c788a311ee) (w 0x612034c0690732 0x1a62ed8069037e 0x1d7a047c0130e61 0x1a0430086eb0996))) (q (q (w 0x28e38c863f0bc2 0x274434b83a10325 0x227c0668885016a 0x1cfc0f287950146) (w 0x2234116888b0652 0x202098c889070e 0x225a040c3d5063e 0x80c3cc868d0b3a)) (q (w 0x4ee3ca84030306 0x4ec54185a512b1 0x191c6ee889f0e1e 0x308c1228081110a) (w 0x2224100872f07aa 0xfec09d40818f2a 0x227c39682e3019a 0xca422380a31136))))) (q (q (q (q (w 0xc7c1c3888d0e7e 0x204445804b110a 0x1e54444813110c6 0x6dc3d54081838e) (w 0xfb451c829e8147 0x222445180810ada 0x16143f7889a8103 0x123c2ec888b0a76)) (q (w 0x79458d8dc90a52 0x221444984270f2e 0x299c51686590e42 0x3f441c85f108ea) (w 0xa7c33b80810992 0x1a0444f870f07da 0x22241a280d10fbe 0x1546888000819b))) (q (q (w 0x1d7444288930aca 0x218c309852d0cb2 0x34426480ef0076 0x30ec16787aa8077) (w 0x15940008be1009e 0x191c50c87210eba 0x370439c87190992 0xf343cb40fd8a5a)) (q (w 0x348c30982f3081a 0x3f4442831f0cb2 0x2dc4c988630a5a 0x3441a2803b019a) (w 0x19dc04087390ec6 0x1a0c1f6829f070e 0x1a0444f870f0cfa 0x26d201dc8890fbe)))) (q (q (q (w 0x15ac2668507186e 0x218c07e875d01aa 0x33604087390e32 0x157401a85d10bb1) (w 0x5dc3cb81e50aae 0x1cd403780cf01ba 0x33430d81190df6 0x22146e4888b1632)) (q (w 0x2dc19c83490466 0xa7c1c380810ec6 0x1c3c33e868307da 0x22243ef8681113e) (w 0x8a441c40358076 0x8a411e883880df 0xd4293888b11d6 0x1a0444f870f0076))) (q (q (w 0x22241f687df053e 0x29f404040358102 0x3d744454035806a 0x12bc1d083a31136) (w 0x1c6416286eb100e 0xd4447807110c6 0x264c28a88388077 0x1c3c11c8a8509aa)) (q (w 0x19e43e2889f01ae 0x15c433b89b5000e 0x1e44488630ad6 0x185c4c984750815) (w 0x106c44f870f0472 0xd2200ec01d081a 0x28d444f870f0472 0x7426a80d1004a))))))) (q (q (q (q (q (q (w 0xcbc194888b000e 0x31f401d83270dd2 0x15c433b807110c6 0x3c8444688890ad6) (w 0xd444787190eae 0x66c0a54007832a 0x3041038788803b 0xe5c3a783df17fa)) (q (w 0xccc39789931072 0x8a45df8838804b 0x1c3c54280250466 0x163c5338838804b) (w 0x2d444283e90cb2 0x9444582d90d3e 0x1e943c8882f1112 0x1c340867d113e))) (q (q (w 0x15942b685710ad6 0x228c33b807110c6 0xd444784c9011a 0xe845f48a44800f) (w 0xb641ac87910512 0x23445180710986 0xd444787190992 0x2a1403788ea804b)) (q (w 0x2dc05c80251116 0x10543e180d101ae 0x1cf41418af9050e 0x1d7459286e30e6e) (w 0xd4447807110c6 0x1a0c33e889f0e1e 0x223201dc0070d02 0x20639f806f9e66)))) (q (q (q (w 0x1c01d80c18eba 0x14a444940079112 0x31644514007800e 0x9201dc5850b42) (w 0x281c68686e30e6e 0x3fc799875b1b82 0x218c29d803b0a06 0x26a4446804300e2)) (q (w 0x223c00388930a52 0x2344514025806a 0x10c012888b02a2 0x223c03888630992) (w 0x52a012c889006a 0x37040cd85710e76 0xe0459187610eb6 0x1c38c88931dca))) (q (q (w 0x223c264808d0a26 0x96012889b006a 0x1e012800706b9 0x226a012c2ff1595) (w 0x195c32a88a30386 0xee3288892806b 0x3d741d884c31115 0x228c048877b086a)) (q (w 0x4dc5d8808d0742 0x1c443180070992 0x1c42928104819b 0x2a4c2eb40d58c9a) (w 0xec429d85a10742 0x129418740d78f22 0x1d3444b85a506b6 0x2445e885090f16))))) (q (q (q (q (w 0x2d7444b40dd8f22 0x226c73a82e301ae 0xc1c4b485a914ee 0x3741d083f105fe) (w 0x218c06a87910b2e 0xae4451809100e2 0x19344ef80070992 0x223c44480cd113e)) (q (w 0x222450687de819b 0x1d3444b40d7819a 0x385207ecbd10a12 0x914446888b0e3a) (w 0xe845eb83cf07aa 0xd446b829e820b 0x1ce400380470263 0x19dc3cb86cc8277))) (q (q (w 0x223419189a90fa2 0x4ec44583c91616 0x1ce438b876b0d2e 0xfb41d081051146) (w 0x2082c0070026 0x60c2b283230e66 0xdd43e88b211876 0xd34135829f0992)) (q (w 0x1c1f686350666 0x4ec098888a8277 0x4c02383ed0e72 0x3f2098c105000e) (w 0x228c04887930636 0x11c38781050262 0x1c06680d7113e 0x37b436640cd9112)))) (q (q (q (w 0xe840c140d78f2e 0x1ce434b86a70ed6 0x1c31d80d70e2e 0x31a40668885063e) (w 0x3bc030815c81af 0x29345be84a881df 0x19dc44680fd0e7e 0x1cc4210847b0da6)) (q (w 0x228c32b80910f26 0x221431d831f01ae 0x1ba06bc007019a 0x6a444580bf0986) (w 0x223c0388863000e 0x1be066888501ae 0x2f4422d84a91719 0x22343a78af7107e))) (q (q (w 0x1bc4458791017e 0x25fc45186570352 0x1c06688850c76 0x35c447807110c6) (w 0xecc44640079112 0x9d42cc8f331116 0x336447839700df 0xe0c5058a3d113d)) (q (w 0x1bc2278aaf1146 0x1c44c80cd066a 0x376c4a640d7911e 0xf4c0e78ced113e) (w 0x1d3c35d8863165e 0x26544518d0d0482 0xcd406b888b006a 0x1c44447806f019a)))))) (q (q (q (q (q (w 0x592037c0071132 0xb64451874f0822 0xe8457483011402 0x11340a240cd9762) (w 0xd244de84e109ba 0x11c00986151602 0x277c13d889f041a 0xcd400388990e22)) (q (w 0x18d41b582450076 0x2ec41d080cd1116 0x2d6201dc3350602 0x3cc07380fb104a) (w 0x221401d8396819b 0x4a201dc88f00de 0xe9c06e80d799da 0x26a42398bf50742))) (q (q (w 0x2594451873f0eba 0x5f46768dc281fb 0x1cfc3ae89a908e6 0x2c24254830e820b) (w 0x41406e879107ce 0x34e407e83f1060e 0x2fd409b8091113e 0x2fc44589a90cee)) (q (w 0x3ccc44689651146 0x223c03788850076 0xd601a888a8077 0x211a037c4ef0869) (w 0x18d401a40dd898e 0xee01d8888806b 0x1cd4172821f0199 0x224a07ec70d0976)))) (q (q (q (w 0x1c64082c89b130e 0x14dc64680fc8253 0x2c4c1d4888d0252 0x27cc2b285470a92) (w 0x1c3401d87191642 0x223c44480071132 0x13ac11e845481fb 0x225c33b856511fa)) (q (w 0x1d2c3ad875d1c76 0x1bfc38087370e9a 0x4c600388990e1a 0x397c3da846b1c95) (w 0x7600e84f68277 0x1b8439e86830252 0x147409d875d0ec2 0x226c4498ee50c8a))) (q (q (w 0x5166868719000e 0x228c0a280430abd 0x222a0a2c0071132 0x27cc07e85471a62) (w 0x1c6400381451642 0x50207ec88f0076 0x5065df8881001a 0x15643e080d90f95)) (q (w 0x329440d87a30f36 0x5044318533009e 0x9341248049016e 0x8f413d82811072) (w 0x1c64003820d0452 0xec323888901fa 0x23ac44788850602 0x1c44c870d10ba))))) (q (q (q (q (w 0x353c449404f9112 0x3cc431888f01a2 0x3f444480071132 0x221432c80a68283) (w 0x14cc09f80490282 0x3cc0668863037e 0x1c44c804f01a2 0x13e447888901fa)) (q (w 0x3cc0a0885b10c5 0x222407e80071132 0x29e027888b111e 0xebc1d58d0d0411) (w 0x2d466f83f1192e 0x223c07e803b0602 0xe5a027c04f1116 0x29c0278885039e))) (q (q (w 0x1c44c870d1112 0x223413a83b2809f 0x1c3442e888b1e66 0x13c44780071132) (w 0x23ac44540a79112 0x2214799888d010a 0x1c3411c803b014e 0x13c44480071132)) (q (w 0x11e474e870a814f 0x8e4066833302ea 0x8ec444872f0e1a 0x222207ec0071132) (w 0x3f40a0c5f1019a 0x13c44780071132 0x50444c40fd814e 0x506053888f000e)))) (q (q (q (w 0x1dac61e854716f5 0x17520a8ca7d0e72 0x2b0c22281b30932 0x161444280551a9e) (w 0xea41c887450eda 0x224c29a8f33111a 0x103427084df0c7a 0x33447e861110c6)) (q (w 0x504444823901e6 0xec38c80fd1146 0x223c00388990e1a 0x3f605380d1009e) (w 0x3ccc26f8a1d1119 0x226c11c84bb11fa 0x228c0a081c31112 0x1c44c803b0e32))) (q (q (w 0x3f444580a7009e 0x3a74396870a8283 0x5d419b85f108f2 0x3cc07d80cd0a22) (w 0x222400388990e1a 0xe8c4428359045e 0xec38c80850652 0x3f444580a7009e)) (q (w 0x2222053c141111e 0x13c053888d1e66 0x1ed2027c04f098e 0x30444440a788de) (w 0x2224040875a8183 0x2234531888a8103 0x2e479981e102c2 0x274115813f01a2))))))))) (q (q (q (q (q (q (q (q (w 0x66413b8955110a 0x272460c80bd06d2 0x18fc38c8533037e 0x1c44c803b0bc2) (w 0x2043ab85c90f86 0x222469c877f0faa 0x15bc027889f111e 0x2fc44540818182)) (q (w 0x223c79988eb111a 0x1c44c80f30e22 0x334451a40bd9112 0x3cc05e820d044a) (w 0x3042b2808110c6 0x1c44027889f0076 0x33b444480071132 0x2f60d18bc28103))) (q (q (w 0x226c1b985211665 0x226416b81048183 0x3f63c88719000e 0x914431855f0181) (w 0x12c431284f30856 0x129436886970d52 0xe8417c8b5f112e 0x3f40d983f307ee)) (q (w 0x2f9445187910e5e 0x1ed42a385490a8a 0x222c3ae83330aca 0x2fc39f86770cfe) (w 0x3ccc69c888d1352 0x1c44c88890102 0x178431f8719111e 0x206027889f0076)))) (q (q (q (w 0x2040278681113d 0x3f62a5875b0183 0x4162378d0d0839 0x7d430186010436) (w 0x178431f888f000e 0x204027889f0076 0x199c25b81968283 0x2bc3f187a30152)) (q (w 0x15cc44d88191dca 0x11bc08281e90f6a 0x18045798213081a 0x222438889c30c06) (w 0x18fc38c80071132 0x13c44f803b0bc2 0x3040a085650102 0x294444f403b81fa))) (q (q (w 0xee01d8081009e 0x1c44c80e71d6d 0x221432c825c809f 0x1dec0e4865d10c6) (w 0xec0e188a30f26 0x105c58885bc8103 0xb7c2c285168153 0x2a434b869f0f16)) (q (w 0x126424f8011110a 0x1dec3228ee50046 0x1c45183d50f26 0x10d444985fb0076) (w 0x1fbc758402389de 0x222c01187390b16 0x11443ff88350102 0x33b433b86830ab6))))) (q (q (q (q (w 0x13bc21a88931a1a 0xd4c20080ae8047 0x114441a80818ef6 0x1d8445186df0ade) (w 0x10d40118a7d0eb6 0x343467684ef1126 0x2a659f888c8047 0x2a2060c03b1352)) (q (w 0x38e2054c03b0e7e 0x182c47540fd866e 0x109441c834715ce 0x222407e804f09d6) (w 0x1124191808f0086 0x1c44c84bb0e1a 0x23e01d87930e5a 0x159404781311111))) (q (q (w 0x8c44d80a90eba 0x1112047c0c10cee 0x221402a8d3f0b6e 0x23f431e8659081a) (w 0x13c2f8822914ce 0x2a6003889901a2 0x217414f830d1115 0x2264386803b07da)) (q (w 0x18846bc40fd800e 0x111422085b30866 0x221432880550582 0x2a4275840d01fa) (w 0x15944448b0510c6 0x23c45187391642 0x226c25d870d1126 0x19dc00388990046)))) (q (q (q (w 0x304341855b0f7a 0x224a011cced1a1a 0xea011c0230a5e 0x8e011808f838e) (w 0x222c25d813115f5 0x222445180471136 0x1c5c38c871b0e3a 0x2a600388990e1a)) (q (w 0x19dc4f383650d81 0x222414f81311352 0x1c44c870d07da 0x2a4011803b0f2a) (w 0x20e411e87f68183 0x226419b8339009e 0x9ac68a404f800e 0x2cc5338b49069a))) (q (q (w 0xe8434b888b142e 0x26343cb8013108e 0x27cc2a38c3d0ed2 0xec1f687df053e) (w 0x8c00388990e1a 0x2c8439c80350152 0x3044518a7d0cee 0x14d409c40359112)) (q (w 0x218c068889301fe 0x153c172873506da 0x4a41d083bd1116 0x152461e8de9131a) (w 0x15940a287b50a8e 0x26a43ae804f0d06 0x1f7c14f8d0d0e7e 0x1c3401d83ed1112)))))) (q (q (q (q (q (w 0x2a401180071132 0x25ac0474007806a 0xfb414f8007113e 0x71a003c8890076) (w 0xe4c0034023947a 0xee0348882806b 0xbda027c1df000d 0x1a034c0670112)) (q (w 0xc04208408981f2 0x1a047cae905b2 0x3a44d740a98656 0xee01d8007007e) (w 0x243c00380bf1e19 0x23dc00389af0076 0xfe216813a8077 0x1a060c1d9000d))) (q (q (w 0x3f627380e98afa 0x2d1a076c0ed000d 0x1a094c007093a 0x31ec01d41318712) (w 0x50632588b08273 0x5163878aed0691 0x1a0b0c2af1ea5 0x14f40b0803b0192)) (q (w 0x15b40a18c0482c3 0x1cfc397861b0eba 0x59621e88ab13f6 0x514782837513f5) (w 0x1c075832b02ca 0x58445b83330076 0x5860b088b7011a 0x2cda0b2c0eb000d)))) (q (q (q (w 0xd445641759506 0x1b9c162814a82ef 0x10d43bd80810702 0xe3439f89fb1162) (w 0x1e9441780071e0a 0xec6868dc1140e 0x13bc0bb84c9011a 0x1f4478240818e36)) (q (w 0x240a040cf530102 0x61619483a303e6 0x22a419981610941 0x3d4c78280eb030a) (w 0x219404088b9000e 0x22a2040c17700e2 0x3c147a980c9030a 0x22dc0038393115a))) (q (q (w 0x50c45440eb8102 0x7f40c282af10ca 0x3d4c38880eb0076 0x3c1404088b701f2) (w 0x3ae0038393115a 0x2f641d48a031879 0x61445480c90076 0x3c147a98081116e)) (q (w 0x22e40038393115a 0x4640ac408181d6 0x3ae216866a8193 0x237a07cc1671159) (w 0x12e44824161821a 0x62e1ff893082ef 0x1a0c9c29b1251 0x254003417b82f6))))) (q (q (q (q (w 0x22da0cac5d9012b 0x22f20cbc8ad00e2 0x25e20ccc63f0c8e 0x6820cdc9350572) (w 0x6861b5836d04d6 0xdb20d1c1cd000d 0x77400341a98c6a 0x70e2cf89f6836f)) (q (w 0x7264798d3711cd 0xb920e6c6a70d99 0x7b20e7c0d101d2 0xee412541d98bd2) (w 0x77e13585f283bb 0x7a6386857b1535 0x30c388808905c9 0x3de07b800683d7))) (q (q (w 0x7aa0f6c71d06c1 0x4bc4e98c530a66 0x7ae2998c5301d2 0x25a0ebc1d7000d) (w 0x1bd427641f38b46 0x1740ae87330062 0x15e4003405d81e2 0x80639c8c4483fb)) (q (w 0x2a2101c33b1e2d 0xe340034207855e 0x33b45bd8a7c8427 0x8b601a8934844b) (w 0x1a11ccb3d0001 0x92e2ec82418aee 0x33c08c812510f5 0x97626286350896)))) (q (q (q (w 0x2a9c37b81c30305 0x48c22580ce8387 0x70c31a8ab515b2 0x175c29b84df086a) (w 0x12a436180970b3e 0x38ec25e8575094e 0x11c35386a11876 0x1c3450b8425048e)) (q (w 0x137c76141238f2e 0x12ec225844d019e 0xe7411d41c3824a 0xfe425486d4848f) (w 0x15d427342779616 0x24d2141c4bd0a7a 0xa7601d8111073e 0xb3e2b886830eb1))) (q (q (w 0x9fa14ec29d000d 0x66404dc2090136 0x9d40d880b5049e 0x24841d083ad0ec6) (w 0x2ba41f882d91a1a 0x23c14e83011206 0x6c63818afe8333 0x1ed213fc5a10075)) (q (w 0x1d6c33f85fd157a 0xea14ecd390eba 0x17ec0a842d78f22 0x1d741d48717193e) (w 0xfc216fc91b0e8a 0x8140dd81b512aa 0xb7c48d83a907e6 0x8145498000840b))))))) (q (q (q (q (q (q (w 0x1d742b282df025e 0x648d83a90e8a 0x21a102c4c10405 0x16d427e40878556) (w 0x21042f88ba28557 0x23b411983e90e1e 0x2434363884685bf 0x1c3c11982df0b1e)) (q (w 0x54216fc8ed00be 0x1c5c3ae83af0222 0x1f3400341118e72 0x299c088890510ba) (w 0x1ce432c875b0cee 0x446476870f0bf6 0x2d9c000c38f0001 0x47af8111116e))) (q (q (w 0x44605488ec8003 0x19e45fa817d01ad 0x17a06bc9a90cfe 0x546000803b0f22) (w 0x294467680290209 0x7d434088bf154a 0x25e4088863f02a2 0x4162ca88788053)) (q (w 0xec27780291815 0x2c408240298002 0x444000803b0052 0x17c0bb87908053) (w 0x41608880010076 0x283445b40298052 0xa608889790052 0x9ec106868d108d)))) (q (q (q (w 0xe5436741778052 0xbe418084c70026 0x9145eb42e38052 0x5dc01480010076) (w 0xea0bbc65105c6 0xb8e00080918122 0x246c2b28967000d 0x1a1c4d487611196)) (q (w 0x4c21a810f0cee 0xec17181770ef6 0x254401480470002 0x165416f8878821f) (w 0x18dc000803b0926 0x43e014810f116e 0x23b20bbc2ab09e9 0x43e014810f0e1e))) (q (q (w 0xb7e00085950075 0x10f4017890d1081 0xb7c79042e38cb2 0x401d82e310f2) (w 0x34f45f342e38052 0xec17182f90642 0xb8e19d81510002 0x14fc0038b511ccd)) (q (w 0x34f46b380b109de 0xbce0a880010076 0x1cbc12f82231b49 0x3bc217bcd3d00c6) (w 0x210408c80071d82 0xa469e82f305ee 0x23b2179c0010076 0x360a179c2f30666))))) (q (q (q (q (w 0x118c4aa840d013a 0x254413a86450cb2 0xfdc0be83f3074a 0x3d607a800682fb) (w 0x6fc48d817d021d 0xb8c014822f02a2 0x544179811f10f2 0x5f6179887905be)) (q (w 0x2104114816511d5 0x23b43878a85177e 0xec1808c1910f2 0x22dc0a880290002) (w 0x6088810f02fa 0x412014c6330599 0xb4c1e140018002 0x95446f410586ae))) (q (q (w 0x1c41e182ff114e 0xfcc1f887a5020a 0x2c94371873b08e2 0x14943ae8ced06ba) (w 0x3543db41058ada 0x15b459284710602 0x4c309410f8a4a 0x194416182e7041a)) (q (w 0x35447982870f6e 0x9c035840d0cee 0x337c3bf87b315f2 0xf0c17082db05ba) (w 0x11c43d2810f07ee 0x1d7439d835d164a 0x414292856d19da 0x21a401988a70002)))) (q (q (q (w 0x187a035c00100e2 0xeac40888e91a32 0x41403588df192e 0xd7459284710efe) (w 0x15b43ae873b19da 0x473e80010a4a 0x1c3422c853080d7 0xe6c1ce845681ab)) (q (w 0x4462ce803a820b 0x8ea072c0e5000d 0x1c4000812f020a 0x5f60298a9c82a3) (w 0x2ab2064c0e10191 0x32f2037c0b100de 0xd2212ac6fb0dda 0x2f4a143c6ed0dfa))) (q (q (w 0xb22065c12d0196 0x2fc455412d8a7a 0x17042e28c888587 0x24ba164c6fb0dda) (w 0x23400042d38002 0xae615c8000811b 0x1efa16dc333155d 0x1c3c42e42df8e6a)) (q (w 0xb9e3878a8485c7 0x51a0e8c70103a1 0x131c04c40fb81f6 0x51e2f782468133) (w 0x2c7a032c00900c9 0x1c346464247893a 0xbde18c855485e7 0xba17fc65915a1)))))) (q (q (q (q (q (w 0x1dc358402f8cb2 0x21e3a8808680ef 0x214218dc7531389 0x14d45614321867a) (w 0xcbe36e83508657 0x163a1a2c4bf09a5 0x19340a043478cb2 0xd3639285bc8283)) (q (w 0x20220d0c6350341 0x241e843518c5a 0x8fe009823e86c3 0x1982057c725015d) (w 0x1bc22943658e36 0x7062b881c08707 0xe21c4c0090b9d 0x1c9407540398e1a))) (q (q (w 0xd3e3cb834e81d7 0x32213bc3fd04ed 0x17dc13840c98016 0xe3638b876884e3) (w 0x70a12ec33f04b9 0x14743f741c3867e 0xe463928944871f 0x1c8a150c2a30541)) (q (w 0x1c9c17d42a38a3a 0x67e392819e85f7 0xea1c9c74f0075 0x1cb401d43958e5e) (w 0xe663a5803a872f 0xea1cdc74d0075 0x1dcc01d439d8cae 0xeae3c9803a873f)))) (q (q (q (w 0xea1d6c3df0075 0x1a8c01d43b18f06 0xf0e354803a8773 0xea1e4c77d0075) (w 0xf5401d43cd8f02 0xf3e1e7803a87a3 0xea1e9c6ab0075 0xf9c01d43d58b4e)) (q (w 0xf961f2803a87bf 0xea1ebc3d70075 0xf8c01d43d987b2 0xf861f0803a87c7) (w 0xea1f3c6ad0075 0x1e5401d43f98d4a 0xff62d2803a87f7 0xea200c78b0075))) (q (q (w 0x1e2401d440b8f0e 0x10563c2803a8823 0x16ba01dc78f0075 0x1d8c02244178ec6) (w 0x106e3b185ac808b 0xfaa20ec7630ea9 0x1d8c2d843eb8ec6 0x5ae0b580068843)) (q (w 0x1a219c581000d 0x38c003407580ea 0x7560ea800681c7 0x1a0edc1db000d) (w 0x5fc00341818302 0x1ce039800682ff 0x1a0e5c1cb000d 0x624003443d8afe))))) (q (q (q (q (w 0xb5c04886ca800f 0x1a5c1bc80908313 0x111e1e1840a86f3 0x24c2187c38b061d) (w 0x92a0f7c27f03de 0x10f45dc41b7836e 0x30d40d180968497 0xf9404b41a38bae)) (q (w 0xe2e37686f51492 0x112607a80e310a9 0x1052226c6970801 0xeb401d444f8b0a) (w 0x3a4272403b8726 0xeb4205445381da 0x116e0fe8a2288ab 0x118e07280f710a9))) (q (q (w 0x1102248c5751445 0x23d2249c42d0a3e 0x3b407e449f81da 0x2445ce40fd8a7a) (w 0x23bc1d784888943 0x1ce40578cdd0ed2 0x171c51f44898e2e 0x1b3c36684210aea)) (q (w 0x5cc2ef84890d2e 0xa644738043080a 0x26418c84250c22 0x1d4c1f6851b098e) (w 0x1c342918bbb097a 0x1c3406e822f09ae 0x76c04b4173845e 0x73618a81cc83b7)))) (q (q (q (w 0xe64244c495086d 0x12561ce86ff0736 0x129e1ca83d10821 0x12de387804715f5) (w 0x2ee2260c3950829 0xb5c26044c588ae 0x4e41ce84888983 0x25a244c2d7092a)) (q (w 0x18c1ebc3d907ae 0x9ce17a804504e6 0x6400b84090265 0x14f40798711001e) (w 0x4c21b400f8aea 0x314c29488728267 0x132e1cb84108813 0xf7222ac39508a9))) (q (q (w 0x2bd21eec27f072e 0xe5c20a401d803a 0x12d402f44cd84fe 0xe541f2840a896b) (w 0x242c0cc893489a7 0x1376038800089af 0x172c367414f829e 0x5d226fc9d70d9a)) (q (w 0x105c1d841758516 0x275c00d86d10aa6 0x13861108efe882f 0x13b61e883fb0805) (w 0x13f604883ab0815 0xc8e19183ab0805 0x140e21b84cd0869 0x3c840af837b11c1)))))))) (q (q (q (q (q (q (w 0xbac0938007117e 0x37cc31c88f3081a 0x272407b81b301d2 0x1c4169832707e6) (w 0x244205437b87da 0x103414e8a3505ae 0x3dc6f9863911e6 0x287c38186fd064e)) (q (w 0x1d742b28b2d0a6e 0x1c2437a88e10e7e 0xdec1d483a105a6 0xa761f6807111c2) (w 0x49c3d580511b05 0x23cc2068d3911ce 0x33b407b8df30c72 0x1d742b28473053a))) (q (q (w 0xe945fc89a90e7e 0xfb403882d311c2 0x3c82028c37b090a 0xfb4028833b02c2) (w 0xd0c1a0884480a3 0x2fc6cd88de853b 0x144193c29d11c2 0x1a043258cd880a3)) (q (w 0x242a1a0c9151242 0x22fc26b8343830a 0x25ac1a1437b87da 0xccc1a0837b0fda) (w 0x33431c840d1be6 0xce421d807105a6 0xcd41f6812f066e 0xd0602880a900a2)))) (q (q (q (w 0x113a028c0a900a1 0xba42f084f50122 0xba638186fd0c02 0xfb403880e905a5) (w 0xb4c0df80e886f7 0x1d721d2c3ed00e2 0xfcc18282fd1212 0xe94028837b07ee)) (q (w 0x1042028c3410aca 0xff4512434184fe 0x9240ec827c86f7 0x45608a87a3085a) (w 0x5260a481d51455 0x2441eb849509f9 0x2ad473741d9873a 0x102a124c4db084a))) (q (q (w 0x175213ec3d1072a 0x1474473444f8182 0x19fc15982a489b7 0x164c2c88b570c3e) (w 0x239c24c8c02854b 0x159423985d916ae 0x7943cb8b2114fa 0x2dc2159c5850c8e)) (q (w 0x14c5ab846d08de 0x2dc2029c443087e 0xc1c5ab846d08d6 0x10b40298ce107ea) (w 0x337434d86991bfa 0x1c64323876d0b26 0x1a6c15988e311ce 0x37f466e876d0d32))))) (q (q (q (q (w 0x14e26d8719025e 0x1f1c60081030229 0x1e942ad80a503f2 0x154249846916ae) (w 0x1644473842d1316 0x33743b686990d36 0x191c38c847d09e2 0x14e029886909b6)) (q (w 0x3a6a081cded141d 0x24ac28d8319098e 0x4bc32c810311c6 0x23b429e8452822b) (w 0xa943b8840d0826 0x164c08a88f30bc2 0x1db434b86990d36 0x19142168dfd19ba))) (q (q (w 0x229c26d871911ce 0x2d6c470405380a6 0x21a458583cb11be 0x14dc29e84a911de) (w 0x2c4c2c285d70bb2 0x21a208ac7170742 0x9fc29e88ef15de 0x237c2ec85dd0652)) (q (w 0xf3c1e884a911c2 0x102a152c3a107ae 0x2acc43442b3892a 0x12646cb43cb91be) (w 0x79429e85dd1442 0x9f41ce842d0796 0x147450f85850816 0x9f6200827f11de)))) (q (q (q (w 0x1294368815b06b5 0x9f41c983991776 0x10041fe8a830222 0x132c477415b91ce) (w 0x2eec05783fd0736 0xf0c1dc85e1012e 0x1a5c3cb83d703b2 0x1af425488f30046)) (q (w 0x294600402391ce 0x124c23483770f56 0xe2445380551316 0x179c16e83a111be) (w 0x18a466e810911e6 0x164465984b10c46 0x1914216838d0b26 0x29647387390e2e))) (q (q (w 0x5c451f868511c1 0x1abc5568b4911be 0x1c3409184a3142e 0x1af435b8023012e) (w 0x2eec2ec84bd0952 0x1a9c3508c3b096a 0x14f421a8869014a 0x132434b87970a1a)) (q (w 0x12d42eb402391de 0x1e5c35386a11876 0x1e5c07485d68247 0x21a406180a482e3) (w 0x8c091817103ca 0x27e447784c90d2e 0x8e34b87390e2e 0x48e2c287390719)))))) (q (q (q (q (w 0x5c63cb8a830d99 0x313419381a911bd 0x13fc01e817111c6 0x2c0421b8687151a) (w 0x7a400980471776 0x12ec29b87390e1a 0x1a5c58983a10caa 0x16142d1859b0246)) (q (w 0x22411b403d8e2e 0x43c408412382ca 0xd74592873b08e2 0x3704292856d058e) (w 0x3bc0bf8292821f 0x2484199834281df 0x5c613a80a9066a 0xccc0b884d71179))) (q (q (w 0x6820b8c0a907da 0x5fe0ea809707ca 0xdaa0d0c2131241 0x5c43ee41d587ca) (w 0xfb405484d70602 0x31f213ec8bd0fda 0x286422889a70bd6 0x12bc5fa8d0d0512)) (q (w 0x15ac2b889810e36 0x14a4163875d0286 0x1c4449080010e7e 0x83410783490426) (w 0x135c097817104fa 0x255c1f681230152 0x8344754001917a 0x4bc000811704fa)))) (q (q (q (w 0xfb409188bd09ae 0x162c07e40018152 0x18d40468981071e 0x1bb437d83950e6a) (w 0x22f426b89570002 0x255a000c3ed0152 0xd0c058863518c2 0x84c49082750152)) (q (w 0x1bb437d80fd0002 0xe5425c890a822f 0x1bec05480fd022e 0xe541a141178dda) (w 0x84c49081170336 0x413a83ed0152 0x2a40c281a0822f 0x9f600081a184ea))) (q (q (w 0x37c14281491101 0x88441981190056 0xe2a015c3491b6a 0x37c1ef81491b9a) (w 0x884419414986da 0xd8c6d242318462 0x91414a8956850b 0x8c41428aaf06d6)) (q (w 0x47408c838b00c6 0x2c4015814901fe 0x66c08b827d1216 0xfb409181710002) (w 0xc7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8412530541513354805313),(3,990879889287708812),(4,106115154387097),(6,6752323574879898247233),(7,70730314867715269306032224),(8,9445795941159391469737),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(14,1405107578398976210922508022773821847672266822),(16,468400752277372933),(17,591800024168992969901833445472),(18,3837386673830488252424),(20,584362711161498060632718368812),(21,40878710342885427048279373207208886372),(22,972865490711134341),(23,1031424931324518553),(25,824257699197952065),(26,1581237),(28,70126147119328881762574380),(29,9076870063034755113086),(30,567043943540206998860596035680),(31,19608263130768157755804011729968070729),(32,824251650809847880),(33,1630311),(34,1076488965479981159),(35,15369789542),(37,3800412115392084123673),(39,12953329760),(40,12013019161),(41,54407307158369097782845502),(43,7896161326732772384852),(46,534854479392446216914869461094),(47,17181605972),(49,8412670160248628871233),(50,1044941228704391337),(51,92368641532036),(52,64383085240225610276610180),(53,116560312934465),(54,57430728741762265953640598),(55,1031424931324436582),(56,5704785945),(57,9731940396),(58,13758505101),(59,100615582457959),(60,12147589184),(61,8560081976654650449964),(63,217710416633932),(64,12148080680),(65,106115087376438),(66,56628808704041),(67,8781713157802972463148),(68,14295670933),(70,14228119617),(71,436884901674197033),(72,16040050790),(73,65289927228429318027944084),(74,11678261344),(75,11678236816),(76,135805055344684),(77,20937592543553152504557237182979645470),(79,4827797863493787298636242756108390),(81,262472608100382505166482645008),(82,32071276546509771973468321093922750489),(83,3911142140323983687749),(84,1482796),(87,495452590436966473),(88,100616656592982),(89,1153052362330144913),(90,60480052191273),(94,21103644626026188149723283420910788624),(95,4362559543),(96,10805780576),(97,12080840793),(99,837769592759296054),(100,7969952807179745697939),(101,619044377583625476289812742295),(102,959366237305086017),(106,1044961022799683789),(107,454916893040926761),(110,1099004214166470700),(111,74356907723997784650727572),(113,12147925139),(114,14295408787),(116,14832803936),(117,31435871735624143573663766),(118,14295441557),(119,534854478949706349695133188229),(122,12147925125),(123,14295408773),(124,105564391350336),(125,959367338091946117),(126,1098995421160874080),(128,31435871735624143372337174),(129,8781695120313511043168),(130,8744788135109963817004),(131,160630891546948053393114602613965475487760),(133,7084238822330750910504),(134,105565196312621),(135,436895897461645353),(136,122610244370528),(138,5192841616534534393829402996629600),(139,9113718492643629760577),(143,116558433886297),(145,1026926280304664676),(147,15302295657),(148,9003002018649834012804),(149,963857191877664914),(150,8117526766917120106592),(152,1581243),(153,9076870066885663178854),(155,125906228920364),(156,9445858986051112845408),(157,19608263130766042024916703138560942150),(160,11275149413),(161,7932924209942987178080),(162,8449424035157996879912),(163,1058471820808724524),(165,38085074460002242498494494),(166,10805747849),(167,116558434132033),(168,69219342083116677621710873),(169,5192831711501844954797100908585033),(172,7969750128702631608452),(173,42540123623360976737243520679535247456),(176,105565331554349),(178,12147957909),(179,105559626350633),(180,9076766475296261193824),(181,14698111123),(182,31133566426178101128306720),(183,74356870965626973914816608),(184,1026920232856092737),(185,4706086068967380030025087205253164),(186,7121298996997542584416),(187,19608263103528943087620161800090427414),(188,981886983952621701),(189,1319067),(190,31435871668058053327265809),(191,55314924013425937037115494),(192,1220749),(193,869299193499730016),(194,292766415063457832),(195,7859182254251058561120),(196,8707908152262124159072),(197,963886881375977558),(198,122608365330550),(199,35666890743346461774700575),(201,116561118691400),(202,9445732885816805802080),(203,954868685393428505),(204,8412165693312111845417),(207,20937491124075077819245243300099727385),(208,8412530542059553562679),(209,9445732885817342672992),(210,633895425929192633554361434208),(211,824258248953741414),(212,855784546460942438),(214,65289890285392777876488328),(215,609131789255712101706524459157),(216,138001461469350),(219,9445732885267049750624),(224,55531243479117),(225,4990076945549871640387038838448275),(227,1581100),(228,8412526004925090144276),(229,12953329823),(230,9445795942807652130918),(231,1098996520873361429),(232,959382731389051049),(233,106113677910112),(234,9076622340865188479102),(235,12953329817),(236,8560208090637752320102),(237,106114550341790),(238,7969961829219655180343),(239,74357719601438150637248614),(240,959367338091905172),(241,88520954880096),(242,106113677860960),(243,106113677795424),(244,8449581680390569566304),(245,729113),(246,7933059288241168408631),(247,552179290609664534924084453440),(248,3247018808627530489881),(249,1004420926081728608),(250,3800484196077745479725),(251,4832313388),(252,31435318265738588806365201),(253,463903200232415267),(254,14832853205),(256,69826371133527),(257,74357940935341590908985527),(258,74357940935341591244529847),(259,99514325934145),(260,4649079464410648657936),(265,1532085),(270,3689546993468761587716),(271,75566940623002805772673187),(274,4685972949262955946028),(275,125905155678252),(277,99517145063468),(278,125356473090112),(279,125905424130092),(280,8412530542063916302436),(282,328785315336847385),(283,1026937276159164516),(284,7822257244754672607273),(285,8707894651364685422636),(287,73753145997634154232348774),(288,14832853088),(289,9003002018100078198937),(291,8117540287061851127940),(292,619044377030200638281493291191),(293,8634071641873372151872),(296,396351403905458184),(298,9113682483092091478169),(299,12953485370),(300,6510190637),(301,14228693133),(302,4949467558384205374172874530275352),(304,531454995149791251),(306,96218610196582),(307,100616656707686),(308,100616522457190),(309,100617059360870),(310,819752450236145826),(311,783718705347706983),(312,5071186779642752109867098759782503),(313,39715433032384132140569281051145478247),(315,8707908144020149690464),(316,2109620692289638961264785891672068),(319,122609975935072),(321,9002997513396912554080),(323,135801834078356),(325,869295344537821337),(326,69217755442446662150045798),(327,3837319124235667644433),(328,1004359347591594057),(332,75566940623002805772705955),(333,116558433681473),(334,102816418259076),(335,12147228730),(336,10994736874783047458850),(337,55313042184282602243350566),(338,5192841616534534393829402996621408),(339,842266049990410284),(340,9224444023324233981996),(341,3911137636723953598497),(342,3837359656632313913361),(343,69825498456109),(344,837765199679471661),(345,633899657833716126804830306406),(346,1053944579064422445),(347,172883050598102944603109111441633392705552),(348,125358553686081),(349,1026926278358106197),(350,100615515463704),(352,36876074749801035976720409),(353,837761894030172200),(354,549474892626935839),(355,8188076117),(356,74659582080920792013045856),(357,77380255538428507475165389),(358,8707655929794820931628),(359,67075914178605),(360,240188176235921611682650202128),(361,14228652116),(363,17248010336),(364,35737819275309),(365,855784546662424678),(367,118210252169363),(369,1031424932129874068),(370,9003002018100078084192),(371,1031424932129742981),(372,1569409389059369578516765565139089669731859872083148455940),(373,15302434957),(374,10200907800),(376,7969961814379738636420),(377,9261296970277639069883),(379,1153047412648255532),(381,549710667369536414716009046057),(383,1099007517064077481),(385,105565599989805),(388,2109620689267213691231374051262468),(389,69825498636343),(390,69825498406967),(391,9445804951657180807212),(392,9445732885816604360800),(395,73752592523259294830985313),(396,11879653420),(397,9076897086833690108051),(398,74357498213433237096063031),(400,70126147132839679772483753),(401,869299192425750654),(402,1071974371340607590),(405,328785314934104084),(406,574467352129582645901616013409),(407,3837386676579804274711),(416,77380476935376840541847648),(418,8412706206641257095315),(419,8449424030210529992807),(422,4058747620859629346857),(423,70125888882923499357519968),(424,7969952806080905289876),(425,463924643527991334),(426,34088551759894),(429,15906480172),(430,7248552021),(431,73752592523266994365530176),(432,609124836751513563539394707559),(434,490951190168395849),(435,4081436564332337578954449468059242113125384226),(436,4353900032388126728239),(440,262471096869361559476845690884),(444,1076429586952806473),(445,8228117148920664014944),(446,8560320675133026279587),(448,463922444504834121),(449,9076897088480541483110),(450,633897239760490773286025486433),(452,8449478084952944091232),(454,69827176546398),(455,6752080344761529720905),(456,311992325771710000764004507721),(457,16845856894),(458,16577388670),(459,16577650814),(460,16846250110),(461,16846119038),(462,16576921702),(463,141304090058878),(466,121500397215769),(469,17248559230),(470,105015911309438),(472,131406606360702),(473,35738087776296),(475,77379443800615120482279520),(476,16040943742),(479,59848580335907143879557144),(480,633892403614634591978979000416),(481,16040452222),(482,125905423892524),(484,138003676127358),(485,450664581570102753222829203526),(486,135804652871806),(487,106115691405438),(488,106115691372670),(489,131403384602726),(490,122610245099646),(491,106115691053182),(492,106115691176062),(493,105563317854232),(494,968391031161602144),(495,105015642677374),(496,105015911243902),(497,105015911112830),(498,105015642808446),(499,131407411535998),(500,1031423831812808851),(501,7084410014099555205247),(503,55531511914569),(508,131407411134566),(509,141300197212256),(510,122606217838688),(511,963886878691082305),(512,1153052361390276734),(514,108312768168068),(515,109412279795844),(516,116558433820757),(517,9445859000902036734078),(519,98966247743553),(520,9445859000900962992254),(522,9445859000902036996222),(523,42539778812494497129424998648536875104),(524,83567246237720),(525,1004422574275289185),(526,1130532163961700479),(528,141300130111585),(531,116561924366468),(532,125358017388676),(535,1053944579265749037),(536,1044961022799421484),(537,14832804045),(538,1753287),(539,9076870068534930620518),(540,250093812281182046009059090436),(541,729666712316706881),(542,14832738400),(547,9445859000898815385726),(548,864790645130305600),(549,9076897086833690034331),(550,1153043563149246575),(551,8191345279406278123616),(552,222658218901580),(553,972894630654976096),(554,9445858996500567613566),(555,1053962173263577153),(557,1098998720098902164),(558,574442565386721367666364702745),(559,120407396073604),(560,129203489095812),(561,959372284619038784),(562,75566940623005555088785586),(570,9003074083389556687011),(572,1031441426414854188),(573,1153052362061488304),(576,70730204146705235390537773),(577,9003078578194030895252),(578,12080324633),(579,117110069280917),(580,589330189420595642534363709536),(581,1071982617677865062),(582,454916893040893997),(583,9445723876418326364256),(584,9002997515050206527584),(585,31435871731112847029248008),(586,9261337509270549151846),(587,887268507200036900),(589,129208186880102),(590,117112149655684),(591,1098999269787607193),(592,891805646093008998),(593,9003074083387744747622),(594,14027432032),(595,9445858987704877244542),(596,14026940512),(597,114912656490593),(603,9224403476630446973030),(608,9224444015624162623584),(609,436895897461645357),(610,1053962173263904920),(611,15906676780),(614,9445858996502446194784),(615,38083487868852574695440400),(616,8191322759758202986592),(617,9445858996500299112574),(620,8560320693827207323829),(622,14227611673),(623,1071984269495500896),(624,8560113508450655608995),(625,12953255960),(626,990910679573102740),(630,7121267467951457419360),(633,95668317397088),(637,6235747184072773926956),(638,9224480028478732746854),(640,1053962173263855724),(641,5192915902912189920106092702777440),(643,3800475185030400983044),(645,866596112242148767599620784158),(653,125907236102188),(659,572003885880107053),(661,3136275277845557878804),(667,119311441764448),(669,119311441272928),(670,119311307055200),(673,119311374155873),(678,959366236768223379),(680,8412580081103282741285),(691,50033685340228),(698,121510733455456),(701,121510330736736),(705,125356808568877),(707,9445804952204318916652),(708,8707894644214906798124),(716,824258248953348140),(717,122610245099616),(725,954868686333870134),(732,6752323575426029756460),(733,1099007517063979172),(736,122610379268192),(737,122610378874976),(740,26575937633),(742,141302076547168),(745,9445777926760680521824),(747,9445732885817342558304),(748,9445732885816805687392),(750,9445723876418527690848),(754,3726688208735562776580),(758,9076843043636752203878),(761,9076870068534930358374),(764,633891799114822287118694547552),(774,348489689643574917922082691921805425844232),(777,1062977070777794724),(780,553993337607725124),(781,74355690229874573739974759),(783,224853215133712),(789,98962959425607),(790,959382731254734996),(791,1071984267951915110),(792,9076870065234516426854),(794,16577388646),(795,128108473950310),(796,990909029164671124),(797,15637749862),(810,16577650790),(823,7933059317933486186649),(829,837768495260770336),(842,1067481769849749549),(848,16040943718),(851,16040452198),(856,11275149415),(858,9076843043634604195911),(876,54429986775078),(917,1071984266945257574),(921,7121267469050499432550),(932,7822257244754672566313),(966,62870636635070971071570060),(971,17248559200),(974,213862125879372),(977,218255339962372),(978,216061149134924),(979,220459195646028),(981,3911115109377417396240),(983,3252489),(986,3911142140323983687756),(988,3542063117819367899152),(989,26295833830209098598187012),(990,3252551),(993,3252501),(996,3252503),(997,396351403905458196),(1000,6510256187),(1009,3252519),(1012,3219755),(1013,1031440325292630162),(1014,15301681193),(1021,38083524784860919274651664),(1023,3252549),(1025,117110874480704),(1029,3911101602428839280644),(1034,436884901003075609),(1037,3837138964855463813125),(1042,729663412841750553),(1053,454910296507916324),(1058,98966919331972),(1059,1099008066819752038),(1061,4501424438782214946858),(1066,864780198695960640),(1069,3578961114515022086169),(1072,74357387307811907510091878),(1088,6752323570481449033864),(1098,3541982045879048273936),(1104,680083678659026964),(1111,73752592523240602864861316),(1117,314473646569853334954107412500),(1119,57181383196717),(1127,302093036734698111710867800108),(1133,55531511701549),(1141,1098978926540390548),(1144,436897547534540832),(1150,8707894651364685938852),(1164,272378244514519284621179805721),(1167,119687567288489461315674144),(1171,1062977070777917636),(1179,75566866754954021261688934),(1183,7933059316282608001171),(1187,74357608907455764484284594),(1189,10201342041),(1201,334876401246324254943303312956332473655364),(1202,69825834000443),(1205,6778478637),(1208,1783461189653897241),(1211,1765446791144415257),(1213,21103969179241865408069809969553580062),(1221,360328107062009881),(1226,69825834000439),(1227,117657945514073),(1234,38387305887873854989656080),(1235,3800452665933491224649),(1236,884795),(1240,1941626),(1241,3542139695506580029456),(1242,3911115109376611991556),(1244,9076798003793328914582),(1248,468429893160771625),(1249,486445391383207977),(1252,53330676531225),(1255,31435613377602877586178072),(1257,14362542169),(1259,1941725),(1260,128099816112168),(1262,12147294266),(1269,837769594772398143),(1270,9003002018649833939091),(1273,572009935274672173),(1278,454910294695854096),(1282,3800358068347996520473),(1283,5704884269),(1284,224307687669805),(1286,6778363945),(1288,837758600931737658),(1289,7859114700806403817619),(1291,9003074085041038983270),(1295,14362771575),(1298,106114751733918),(1300,869295345141883030),(1307,1107986124989816982),(1308,753723),(1320,6778748973),(1325,9076770979995400216723),(1328,26575806509),(1330,8560320680630114459781),(1331,1062977070777671843),(1334,7969961814379738693785),(1342,1040492),(1343,59380540940324),(1345,12953460894),(1348,6752323573779983917158),(1349,8449581680390569140357),(1351,11879653534),(1355,1108014716520284262),(1356,8560320698775009304709),(1361,100616253915238),(1362,59380608049188),(1368,1017922379719188582),(1370,108314177724548),(1373,1107989974220087459),(1378,8449577176790941769861),(1379,3984951630217771065385),(1382,7969961829224420925593),(1383,486445391383535689),(1388,73753182891128349166551142),(1392,7932969247040450404496),(1393,531460494117494822),(1395,75566940623001156840759443),(1396,35737148137504),(1399,391847256133091353),(1402,463922444504809545),(1404,50583441154068),(1408,8560320698775345209508),(1418,4353868500592994476102),(1421,954878033189175392),(1424,1040476),(1425,4353827965997123420182),(1426,50583441154116),(1428,102265856426024),(1430,9003002018649834406021),(1432,12953501750),(1433,5571448186699267104850),(1435,869299193499557984),(1436,65289927142860925175013524),(1437,106114550341785),(1438,1810559),(1440,262470491963639815253252096016),(1453,572004985391734809),(1457,8191327264457341984921),(1460,968378385771675807),(1461,4949472509238775234862699766775945),(1465,486445941139071012),(1468,486444290798067748),(1470,67077457846357),(1473,3837377684775725506565),(1474,1099003115796201620),(1475,9224471030624857383014),(1476,4353823444802960932889),(1477,968374536876777616),(1484,1130524467246309524),(1485,117659959255191),(1486,1071965574308085862),(1495,1053962173263855674),(1496,35738289020969),(1497,7933059319032997683348),(1500,1053962173263904832),(1501,128657491853492),(1504,3579064689608527872017),(1509,463926292661215268),(1514,1053962173263822902),(1518,43828246911458822951895086),(1519,4989943235028163053393220659781640),(1521,125909316288644),(1525,1648386740300103743),(1527,572024230804463647),(1529,74357608907455762940706985),(1530,35738087710761),(1532,35738087579673),(1539,3247009785483343634437),(1540,468400752277348360),(1543,571992890763747369),(1545,3246919713490326421521),(1547,486445941138989091),(1548,53330676416537),(1551,9445732883614561083488),(1555,531457195313979417),(1557,727940178934492593807220350984),(1559,32644834507276465109377092),(1564,105009870544921),(1565,106114550341728),(1571,99517815881782),(1574,572024229194113079),(1575,9076870068534930751590),(1578,31435318265738591692202009),(1583,69825297129531),(1584,6752080344761731047497),(1585,35736879570961),(1588,8523620437),(1589,1022435876964696212),(1593,486447590608248900),(1598,4501537032622934810643),(1612,102266796204086),(1617,74356833937021490886369432),(1623,73752408055811411581018258),(1625,33249297426088779860983830),(1632,8375794705194437501081),(1634,1810554),(1646,69826908110910),(1647,53330676359185),(1654,794715),(1659,3800421139085892444185),(1665,3800421132487614578713),(1670,876589),(1682,4353900032388126613551),(1690,968391031162069145),(1692,876645),(1711,572024229798092847),(1718,73752887684684622807072900),(1723,5071211541165059919798140304507026),(1725,4353827965996116385811),(1726,1107986125593821343),(1732,3579082729848782200849),(1733,999917328065290387),(1743,3726638666391285735444),(1745,1112518865903722660),(1748,819750800968704165),(1749,3800421132487614603289),(1759,1112518866104737967),(1760,745557),(1773,6778789965),(1776,1099007517265797284),(1781,486444290798067732),(1785,8449599694786998206597),(1787,31435650374687562276347921),(1788,974956),(1792,8449599696438547390597),(1793,9076798001593970114583),(1796,56631627194404),(1799,12818325552),(1811,571992890495311913),(1815,8560081976655387877385),(1818,680091924392255496),(1821,1053968221517553861),(1839,4353850486194484994118),(1844,1062977069368344687),(1871,807168341448910074680627986440),(1873,7047412931614827815060),(1880,314473646569893875051563532364),(1881,328789163828871193),(1882,83566776385560),(1885,92370050875529),(1913,35667149065308140994945062),(1922,99517077078056),(1928,10201022488),(1936,1531948),(1945,12550840364),(1948,7121204404911619604625),(1951,102816485146648),(1952,99516003336216),(1960,391847256401567769),(1968,12080070700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480834 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c48581851241 0x45c03187110056 0x48c054800104ea 0x242a000c17107da) (w 0x18ec0c4402b8342 0x152462f8af500c7 0x26a433e87b50a8e 0x120c23b89570eba)) (q (w 0xd14275898108ce 0xaec05480e905ca 0x1cfc0f0823103a2 0x8dc38882131242) (w 0xfb400081230056 0x1a0c18287aa8057 0xfdc16a83a70cfa 0x6fc4e489a919da))) (q (q (w 0x21fc054802b022f 0xae00082131242 0x1fb409a819f1855 0x15243f184f512ae) (w 0x11cc15587b512e2 0x160c4d48c0f17ea 0xfdc68682131242 0xb944c0871b0a42)) (q (w 0x1c4415d8123102a 0xc04000887f046e 0xac45e819907da 0xe941fb41238152) (w 0xac45e83010246 0x6054800110fe 0xae1ca83ad06d9 0x1132000c0010459)))) (q (q (q (w 0xe8427c8cb30b0a 0x4d638e8b888247 0xe001800501b1 0x1634b80b50121) (w 0x5262ec89d70da1 0x17720b8c3b10bb1 0x2ac75d4189882e 0x6661e7840a8157)) (q (w 0x66e25d853903b9 0x1d720cfc4a90f19 0x68639c8201044a 0x32ca000c00111e5) (w 0x424577842d17d6 0x80613f8b6283bb 0xdac07f824501d5 0xe5419d83ad0056))) (q (q (w 0x3ae1fe85d88057 0xcfc253827f0255 0x98c514836b0362 0x241ca81d31876) (w 0x111a095c3d107f6 0x25a0d8c39307c2 0x9e20e9c2f507c6 0x89637284b31706)) (q (w 0x175c0aa827f1735 0x8b605488e282ab 0x8c6000883b1251 0x55411bc3b909a5) (w 0x12a40188bb9012e 0x177421483fd0222 0x1c16b848f0bae 0x3a45cc80c105d6))))) (q (q (q (q (w 0xc629e845301da 0x8b42a8823105a6 0x8c65bc88e682ab 0x2dc05c82e91aed) (w 0xe7409c88ef0bbe 0x31cc30081c10612 0x104c2948acf099a 0x238447381c90726)) (q (w 0x305c4d482310432 0x4326871d000a 0x2e6264871305ae 0x238409cc39308a9) (w 0x237c56789a90122 0xb5c00080b911ce 0x70605f8f608173 0x1b9c18382c513f9))) (q (q (w 0x18144e7873f17ea 0x2f2c048813911c2 0x193447388df0826 0x9fc1db41c985ae) (w 0x15943ab86eb143e 0xc241b88d9f0176 0x8444738529044a 0x7242ff85fd0432)) (q (w 0x2e433c867f0382 0x432680c1025e 0x2e60aa80a905ae 0x2e605c80a9114d) (w 0x4447908179000d 0x175c175842907fa 0x3a406082d7091e 0x2ee29e845301da)))) (q (q (q (w 0x273a05cc0b905a6 0x22fa0bcc2170602 0x20445341c98826 0x2e40a081790423) (w 0x2e6097800102aa 0xff416481b1012d 0x123c2ee85d70952 0xf94200414185ae)) (q (w 0x3d607a843a82ab 0xdba0bcc07105d9 0x9144778a1f1666 0x17fc215823507ba) (w 0x193402a84450886 0x151c2a488e7072a 0x1d7433f87b51366 0x26a45fa8bf911be))) (q (q (w 0x34e447080bf0e7e 0x12140288f2118c6 0x40bc82d310d2 0x283405c822d0152) (w 0xc3a05cc2110002 0x5e61dc83fd0b82 0x6c61cc83b90999 0x3a0aac3c302a9)) (q (w 0xe6422b400f8af6 0x2fc43642198736 0x2442c3422590d6 0x9e613384a08463) (w 0x42e38d871d0215 0x21520eac26303a9 0x7841ca8ca301ce 0x91413040e781f6)))))) (q (q (q (q (q (w 0x18ec2ef85e512c6 0x2b3c3008571050e 0x30bc0b28deb0ace 0x2de4106821b11c6) (w 0x42c32584130a52 0x24a4000868104ea 0x23ec16980b9045a 0xde41338b9c8217)) (q (w 0x24a421a864b0722 0x2c428984ef0002 0x42e16980b90216 0x24454b847b1771) (w 0x1042130c39d0c76 0xe5c1c984cd03a6 0xc408541d384fe 0x180410d84388063))) (q (q (w 0x159c5bc8deb185e 0x104c325852d0d02 0xc443782d31252 0x982085c001045a) (w 0x44427c8a8f085a 0x2e7210dc58507fa 0x7c41aa842d048a 0xde410d84010742)) (q (w 0x148438e8929086a 0x22417289310212 0x2e400088e30e22 0x3a401888fb10de) (w 0x75210dc2d70216 0xf7c5b441d5872a 0x129423f806284c3 0x13ac106842914fe)))) (q (q (q (w 0x22407d81d101ce 0xc405c88e30e22 0x1a0408580e90436 0x68a018c001045a) (w 0xc413f853702aa 0xb5c08580e90436 0x304039819e8063 0x70446f40638632)) (q (w 0x2a401940738152 0xecc75a407380e6 0x1c443580e784ea 0xe4414d410b85a6) (w 0x144c20785b90b32 0xb4c03983ff0216 0x10f41d98bae833f 0x175c0e988ff0482))) (q (q (w 0x9fc13a80c100c6 0x6c427780b10a76 0x68e0f18c1e80c7 0x18c2eb856507dd) (w 0xb4c13f853b0182 0x2e4018819f05ae 0x15940ca40638002 0x25c14d84a907de)) (q (w 0x103c199826103aa 0x9fc031810b05ae 0xb4c05c8001033e 0x192c0e440638062) (w 0x23fc0c289dc8217 0x65613a81610216 0x10621a804104f1 0x2e400081950216))))) (q (q (q (q (w 0x25ac48a41958062 0xb5c0d181d3033f 0x14ec13f80010216 0x65603182d3032a) (w 0x654085c10b0535 0xc4169800100c6 0xc0a05dc0bb00c7 0x14f406080e90282)) (q (w 0x275c6df414180c6 0xe641f38401082a 0x3c27985cd0b86 0x18b45b584e702ba) (w 0x14f405c871101e6 0x50405d415d80c6 0x39c05c40bb82ba 0x3d02073c0bb0062))) (q (q (w 0x39c0b08275030a 0x2ec01880b90696 0x6c1cf8b8681cf 0x13ec0a680ad0086) (w 0x9fc1ee85371716 0x2aec51b8ca31afa 0x7840ea80cd04be 0x1c44115833303a2)) (q (w 0x3c4200dc39510d2 0x18c00d800112d6 0x39c43580b90062 0x224273401b8176) (w 0x70205dc71101d2 0x29c45f40cd8152 0x1d6c39e8a511a1a 0x84c0cf40a78d02)))) (q (q (q (w 0x43426480a70c96 0x18c0188001019a 0x3364d48f608063 0x4ec09c8a3911c1) (w 0xf74477842d06f2 0x239c09387190086 0x19dc33c82d70462 0x2a406188df019a)) (q (w 0x403184c90172 0x6e018801b025e 0x24447f81391229 0x26a4053863f0c96) (w 0x400d82d70d02 0x6e01880630992 0x3c5cc4031838e 0x18e079853d0732))) (q (q (w 0x12a40d1827f0311 0x7941fd83d907ae 0x2e62bd848e814f 0xfec02f8ac711cd) (w 0x33600086810036 0x33429e849708a5 0x85c3268681006a 0x6c271801b0002)) (q (w 0x2a0c05340cd8062 0xd445340a787b2 0xdb2066c01b019a 0x474145826f067a) (w 0x8d436c88fe81cf 0x177c21a8631048a 0x193434089c31382 0xec41e683a1042e))))))) (q (q (q (q (q (q (w 0x52208ec3d104fe 0x270c25480911506 0xf641eb81e7023a 0x254a08ec68107f6) (w 0x18c41228235026a 0xe7420584350dfe 0xfec00289c316e6 0x47410b864d0d02)) (q (w 0x18c41228234824f 0x102c21a88ff0dfe 0x49c4e1839d0122 0x85c34083fb04fe) (w 0x49e000801b023a 0x4d620089c30121 0x47434083fb024e 0x60a093c0010036))) (q (q (w 0x1bfc21a863104d6 0x2a0c4e1809109fa 0x47434083fd04fe 0x49c1ca80010036) (w 0x47409a80cd0062 0x1a04066801b07f6 0x33610880010062 0x1a5479c866d0195)) (q (w 0x15043c680750302 0xa940e38a250e26 0x12a4368818913ae 0xf3413f81e707a2) (w 0x289401a83c90762 0xf5c1fd80cd07b2 0x2bbc48e40758036 0x32e371873f1932)))) (q (q (q (w 0x159421e88db175d 0x5242ec81b70772 0xfec00080310952 0x3341ec8a25079e) (w 0x1d400d83d703ce 0xc7c02784028063 0xc4066801b07f6 0xc61cb83408037)) (q (w 0xfec253837b09d9 0x33603580f880eb 0x6a08eca0d0151 0x474000412781f2) (w 0x4d6054806a823b 0x9ec1228e0f06d5 0x526340835c8283 0x283479080d711c1))) (q (q (w 0x474093801b0002 0x35c04088a701af 0x39407b882481af 0x1545ef8234823b) (w 0x21e1fc8086824f 0x892071c0e301e9 0x3d60448f3f03c2 0x3d20a6c2bd10d5)) (q (w 0x4d403988690456 0x4d61d98f6080e7 0x8b406b80730035 0x2a413a813480e7) (w 0xec27f81a8826b 0x2d0201dc395075a 0xfcc69c8ced17f2 0xab421a803b11c2))))) (q (q (q (q (w 0x6fc028864b11e2 0x18bc473842b0a66 0xee31d809104ce 0x2741b38003027d) (w 0x376c3d287ab105e 0x2fe469287c30fc6 0xfcc69c8ced0b92 0x1c6479088e11832)) (q (w 0x237c01d85e10c7e 0x429980a9026a 0x6c0df80d704ea 0xe116807300e2) (w 0x14e433780ef1ad9 0x582038c71102ca 0x1a0403c40738066 0x1e6001800111c6))) (q (q (w 0x23fc02084ef0161 0x10dc1068b848083 0x2a941ce863b0122 0x1c432581f5086a) (w 0x84c3888681033e 0x5940a482d30c5a 0x6c001807900e6 0xea038c0d70002)) (q (w 0x6fc0b088e702da 0xb4a01dc10d10d2 0x103418b409d8216 0x192c52888bf0aca) (w 0x4940d340b1813a 0x8842a18e09104a 0x3ec0f08351041a 0x2c443988ff00a2)))) (q (q (q (w 0x27604e87110112 0x63a058c9a91e21 0x241c3ad84cf0dc2 0xe8417e830505b6) (w 0x6fc4e489a907ee 0x2c64cb80b11bf2 0x1c401d848d0139 0x35c00d800100f2)) (q (w 0xcdc20240038006 0xc8c07380968037 0xee1e883951676 0x100a038c0350005) (w 0x25ac12b4079862a 0x1c603880030002 0x66204ec7030e65 0xf3c27e40d78726))) (q (q (w 0x26a447040e78726 0x3ee0e581da81df 0x71a073c0e711c1 0x2112001c00300e2) (w 0x532038c0e101e2 0xe5c2a140f18e3a 0x29f4001410b8e16 0x23ba09ac0010d02)) (q (w 0x7b4498413f9a6a 0x1cc471414996b6 0x5761778044829b 0x362a0b6c135038d) (w 0x238a0c0c2df031a 0x52448841838cf6 0xebc22e414991f6 0xf6c47788df090a)))))) (q (q (q (q (q (w 0x19fc15583f28313 0x26a41d48c5f1642 0x2c820c6c0030002 0x61a0c7c7170276) (w 0x33720c3c0e10232 0x65638b83bb0d36 0x238c0ccc1350151 0x634470419f82da)) (q (w 0x4d40548f211a72 0x6000819f0992 0x415c816d11c5 0x17a000c0030332) (w 0x22424340038f2e 0x3245518cae80bf 0x32600485390242 0x229a09ac5fb0001))) (q (q (w 0x42638589026e 0x1c2c3a98bba82db 0x2a641c3829d128e 0x229a0c6c0010e1a) (w 0x19540c641999e0a 0xd447788e10976 0x354185830d0332 0x63600080470026)) (q (w 0x12ec2eb80bb0079 0xf600080e90a6e 0xd445380230205 0x6343cb804f007a) (w 0x4023801301aa 0x1a1c1ea85008177 0x2cc20a84350cee 0x76406b8495086e)))) (q (q (q (w 0x2ec1ce80910756 0x11c00980d51662 0xbcc49b40b38002 0x4023870d0a6e) (w 0xa7402f8df28177 0x7f43a989370532 0xc74470823f1776 0xc2c47784bb0caa)) (q (w 0x11c00980d50e1a 0xf5458040d78002 0x10540458da9086a 0x76424a85f3086e) (w 0x3541ce80910756 0x40e00080470026 0x8c18a8677013d 0xf42018a7d086a))) (q (q (w 0x3a43cb804f022a 0x4c06a810301ae 0xf600088df008e 0x2cb4470829d0175) (w 0x1c3429b84bb03da 0x9d401e409f8002 0x45609b8000807b 0xf605980350079)) (q (w 0x285c3de840d1d3d 0x343433b868300fe 0x412059c0010eb6 0xa9c422839d0636) (w 0x18dc54c81730b12 0x5ce00080470e1a 0x3a404f80130311 0x584470817301ae))))) (q (q (q (q (w 0x4bc47188df017e 0x11e4262409f8002 0x5440828845010e 0xe4c38584bf097a) (w 0x2fc470809f073a 0x238c46f816100a2 0x409780470e1a 0x22b44ca88a8810f)) (q (w 0x8cc4d884a2813f 0x439c870d013e 0x2fe40a8166813f 0x2fc0a489eb1761) (w 0x21c08a809f0426 0x216c488409f807a 0x86449b40d79352 0x35c47d8c470162))) (q (q (w 0x185433b82130846 0x18dc54c82330946 0x409780470e1a 0x22b442d88a88163) (w 0x24421b40b18162 0xe740238637020b 0x61478241518002 0x10d40a888ad1152)) (q (w 0x1c3405880e905ca 0x2c600080a90112 0x3540488a970911 0x41ce80470026) (w 0x2fc07482e5086a 0x1c3404480a90162 0xf4043809f0002 0x40098de0810f)))) (q (q (q (w 0x10dc49b8434813f 0x24406a84950163 0xe74023870d0026 0xe645dd41518002) (w 0x99443041738736 0x55c59c8a250236 0x14e407681d70126 0x127a049c0010caa)) (q (w 0xc2c477870d167a 0x4c54b411b8002 0x1bec2118bbb086a 0x3f42298491093e) (w 0x14f438680ed01d2 0x46e46f811b0002 0x11c04984350209 0x40c0008637073a))) (q (q (w 0x70447140938236 0x21a446f809302c2 0x2b8c4364093810e 0x5442f98335048a) (w 0x3c41ce80130122 0x11c1ed886f10d6 0x6c1a440f18002 0x409b80928207)) (q (w 0xfa40818614820b 0x1c3431b8a990466 0x40e00080f3008e 0x3e208dc2af1159) (w 0x40c08d81031c4e 0x46c15788fa8237 0x1a8413684de8237 0x8a4123800f0936)))))))) (q (q (q (q (q (q (q (w 0x11c0098b01047a 0x1c34141853d0206 0x41408d800101e6 0x24c043803d01e2) (w 0x10d45628406801f 0x10dc3848339066e 0x11c009809102a2 0x3c40078001073a)) (q (w 0x3e0438093007a 0xf600086350705 0x8d422082450d69 0x83402a8651081a) (w 0x131c06e88e7142e 0x30c43480470e1a 0x25ea043c0010026 0x23841de84690166))) (q (q (w 0x262c22084ef0ed6 0x1a5c2a284bd0406 0x17cc5dd842b086a 0xb04122849b0bda) (w 0x21c47380550ca2 0x18d438687390e2e 0x3540618869114e 0x24e0008013008e)) (q (w 0x2441d583d10565 0x11c00980d50126 0x4386803d0c6a 0x3c625e82028167) (w 0xc5a081c0010e1a 0x5a082c0010e1a 0x38408c8a130896 0x8ec56c8ab5152e)))) (q (q (q (w 0x354263860f086a 0x18d4023870d0026 0x1a5c09940178002 0x1ce40238435071a) (w 0x18d400088ef0b16 0x386000870d0192 0x4c06a80230649 0x1744228001008e)) (q (w 0x38429e81e5030e 0x8e000870d0192 0x4c06a817309f9 0x8c1e88001008e) (w 0x8e00786350166 0x17631a808702d9 0x2ec04984351561 0x259415788e101d2))) (q (q (w 0x238c4348051008e 0x2c202ec00100ba 0x4c06a809102e6 0x431a80470e1a) (w 0x238c434805100ba 0x21e0d5841a80bb 0x141412e893f01d2 0xbc442280710486)) (q (w 0x13bc25d81210a72 0x37400b823b044e 0x18d4023870d098e 0x24e02e8001025e) (w 0x5cc11d8ab5126d 0x3542638017142e 0x4023870d0026 0x3c011805d0126))))) (q (q (q (q (w 0x40c11f8480802f 0x259433b88e1108e 0x1c3400980d514fa 0x238c0198635008e) (w 0x2a2c0ac40938002 0x10d425d81210a72 0x244395843700e2 0x431a80470026)) (q (w 0x17401980170126 0x5e007802311c6 0x2011c70d0001 0x8cc00040338e1e) (w 0x1c632c800080bb 0x2049c4c70001 0x17bc00040b18862 0x2ee2f880008167))) (q (q (w 0x2064c6130001 0x184400040dd8c2e 0x40e307800081c3 0x208dc4250001) (w 0x182400041338846 0x55e3468000826f 0x20b6c135083d 0x8f400041878452)) (q (w 0x63611180008313 0x20ccc6150001 0x4d44ec419f8d0e 0x69e1e280008347) (w 0x20d4ca990001 0x368c00041ab91fa 0x72649380008383 0x20e5c4790001)))) (q (q (q (w 0x2a2c00041d19c76 0x756533800083a7 0x20ecce010001 0x251c00041db9bc2) (w 0x78e28d800083c3 0x20f3c3210001 0x299400041ed88ea 0x80e17b800083eb)) (q (w 0x2108c135119d 0x1fac000421785c6 0x4e00980008437 0x2110c37d0001) (w 0xb9c0004047808e 0x8965f980008447 0x2114c4d90001 0xbfc000422b87d2))) (q (q (w 0x8ce58080008463 0x211ac48b0001 0xb2c000423d868e 0xbe0178000847f) (w 0x2121c2990001 0xa34000421f843e 0x9761c18000848f 0x210ec1350439)) (q (w 0x8ec0004227844e 0x26604c80008477 0x2117c22f0001 0x174c00042618712) (w 0xe601c800084c7 0x20a2c1450001 0x4400042658b76 0x1be03780008023)))))) (q (q (q (q (q (w 0x20a3c1470001 0x35400041e983d2 0x4d609a81a081ab 0x20d0c4b70001) (w 0x924000426797c6 0x117c08c854c8003 0x5a124c2230ac2 0x6240cc426d806a)) (q (w 0x2020c4c0230236 0x2fc31a802304ba 0x151426240bf87b6 0x10d454b89f304bb) (w 0x132404480e905ca 0x11c06a81150046 0x45405f86350026 0x1a9c07882b4817f))) (q (q (w 0x1cac105809f0466 0x11c011818704d2 0x45400983330c6a 0x2a5c109841c813f) (w 0x3cc5d98249086a 0x27c24e80bf0342 0x18d402380130312 0x9b419981510666)) (q (w 0x90a007c00f002e 0x12a40f940178ea6 0x1e5c00981a50bae 0x5ac1ea8562813f) (w 0x7f422d845f0a86 0x2fe24e80230736 0x41206ac65118a9 0x117c0fe80e50386)))) (q (q (q (w 0x3dc08240e58046 0x21c06740f18236 0x12ec07281251b16 0x24411a4087867e) (w 0xc2c0cd88ee81cb 0x56207bc8df11c2 0x8c27381ad00d2 0x149c470406983b2)) (q (w 0xc720a8c8ed11be 0x237c32a80470026 0x31a402b416b91c2 0x15c098816a80af) (w 0xb4a02bc035001e 0x15c0b5c00f18d2 0x62604688fa80af 0x39a0cdc00f11d9))) (q (q (w 0x15c0cd839d0fa2 0x5b63ff816c81cf 0x2df2073c03501cd 0x19dc292856d0c32) (w 0x6860cc80e1081a 0x238a081c0130205 0x39c00781a580d6 0xb4c02381a0835b)) (q (w 0x39c31d805d001e 0x22aa0d0c1ad0066 0x2b8c109810f821e 0x17ca0e1c71d048a) (w 0xe7402380910026 0x3c16980570386 0x68407380f9035a 0x15c10980c680af))))) (q (q (q (q (w 0x6b400780e705a6 0x3c04688e280af 0x39e20788e2818f 0x11c04882d70a05) (w 0x8fc24a41a1873a 0x1bbc023809105ae 0x10f45dd41a18342 0x4c40a841ad8482)) (q (w 0x546063800f038e 0x15c0d0c0130341 0xc169415182a2 0x2344564003801e) (w 0x45608a81508387 0x84c04685271221 0x5440018035001e 0x622001c11500ae))) (q (q (w 0x54400780030106 0x20e07184488007 0xe02b80030341 0x15e61d853b013d) (w 0x229a04fcc690335 0x2fbc3dc40e38472 0x1c5c75981270142 0x1ce412380e28143)) (q (w 0x4c40278717001e 0x53c471809f0006 0xe4c27e40e3801e 0xf4431a87d111c2) (w 0x38c0d0800f11da 0xf4c0ef41158006 0x2192093c635008e 0x39407c4151832e)))) (q (q (q (w 0x454071800300d6 0x38e07181a1001e 0x2cdc02b86c3189d 0x161413b81cd069e) (w 0x343475886770aca 0xb3c53e8b211b82 0x11c0098797038e 0x3c47687390c6a)) (q (w 0x38c001809f0e2e 0x13f4191809c80af 0x75c02b83d10c6a 0x31c02bc00301c6) (w 0x15c06681a0813b 0xc071806f001e 0xd40b54057813a 0xcc01e409d80ae))) (q (q (w 0x66410680a0807b 0x337420683a105ba 0x17cc215869701aa 0x2c416082450bda) (w 0xcc31a80470026 0x194439c87170666 0x27401e81c30326 0xd416983db0a5a)) (q (w 0x15c001800f029e 0x1b475183ea807b 0x2154544811904d6 0xd41098187011a) (w 0x1bc111816511d6 0xccc019800f007a 0x40a01ec00300ae 0xd7433b8b25081a))))))) (q (q (q (q (q (q (w 0xcc023811f0ada 0x15c01a800f05a6 0x1b4a007c03d0342 0x2ac0568ae7073e) (w 0x464440806d086a 0x49c21b8097080e 0x340bf80910026 0xccc31a804701f2)) (q (w 0x61c0378223007a 0x3c0b2803511d6 0x68402b80330006 0x46410d4003807a) (w 0xb2006c8eb01be 0x1192007c1210a76 0x127411d814706b6 0x18e43828701097a))) (q (q (w 0x13ac37d802309d6 0x2cc23240138046 0x2382016c6ff0e0e 0xc46f88a7010a) (w 0x1e2023c131007b 0xf44004803b0756 0x1cfc3a440098006 0x15e11381ec8077)) (q (w 0x1b6503816d14c1 0x141a037c12b00e9 0xc3412b4075818a 0x1c1c570407991be) (w 0x60442281f50352 0x10c4738c6111de 0x1c418f82210e3e 0x24647680790006)))) (q (q (q (w 0x362c016855d019d 0x4cc55a8087024a 0x10c0788105115e 0xc39a84bb0046) (w 0x89c070409780be 0x21c230409d8176 0x7f45dd802d028e 0x10c02f80970866)) (q (w 0x17e00187350046 0x111431085b30719 0x21e001805501aa 0x2f0419588bb056d) (w 0x15bc2b487390e3e 0x34408240978006 0x1594043840d012e 0x71c160824d1642))) (q (q (w 0x30c45386b10e72 0x21e00188e710d2 0x228204bc0230251 0x244043409f81a2) (w 0x239c63088ee810f 0x10c69a80918006 0x23b403c80870006 0x269c372834c80f3)) (q (w 0x31a403c40878006 0xed4129835680f3 0x77428581bd0f56 0x4440f882f0932) (w 0x343433b86830f4a 0x3bc1948c2719da 0x1914434813111c2 0xc38c83ab11ce))))) (q (q (q (q (w 0x252c03c88df008e 0x103408240a1838e 0x100c03280fa8157 0x38d2032c071063e) (w 0x2ad422283730b6e 0x2f0405140ad881a 0x3c405640a38656 0x1f4406888ed020a)) (q (w 0x1594122824d0146 0x1a0c676875d0582 0x2384077873f0cfa 0x19445380550262) (w 0x239c43486450756 0xe541e881c71296 0x19600180790142 0x100c1c283b904e5))) (q (q (w 0xc1d58071063e 0x19403c81d7008e 0x2840eb80088143 0x8ca032c07900ca) (w 0x166c05d8079831a 0x3a459685d7012e 0x25e01185370976 0x9da050c52704ad)) (q (w 0x28e1308a7d0cee 0x25c47680a111be 0x1c40e38797009e 0x3a424f4097914e) (w 0x25c47740a18046 0x102443c409780ca 0x1d9c05240ad83d6 0x10b467b81f10796)))) (q (q (q (w 0x1c64473886911be 0x28c00184ef13a6 0x1ed2051c06500e2 0x28c45340a59cbe) (w 0xe8402940a3812e 0x229c18f8739166e 0x19404b80a30006 0x1d24011860c812f)) (q (w 0x4c402780030c8e 0x1543cb8b210aca 0x239c47780c310d2 0x28e04b873900ca) (w 0x73a058c8a102d1 0x13244f940c58046 0x1e5c02785dd0a82 0x71c5908e5f0aca))) (q (q (w 0x21a4032898b0932 0x25c38c88e7085a 0xc05184ef13a6 0x11e13a80468147) (w 0x109c1b086f301b9 0x29b45668cc1091e 0x1cd400780a10242 0x1e5c0f280430a76)) (q (w 0x9140ba400f8006 0x23bc02982a30742 0x19dc5908565001e 0x239c39c804714fa) (w 0x28c04b80650006 0x2eec25481b6801f 0x9fc01881b107ae 0x56a023c17307f6)))))) (q (q (q (q (q (w 0x32cc1d080e90d2e 0x10b40848f5111da 0x95c02388ef19ee 0x237c473864507f6) (w 0xc453817300de 0x21a4038831f04c6 0x3c1fd88a70186 0x1adc0e0405380ca)) (q (w 0x275c0b8406f8bb2 0xf5c25480110da6 0x2b2008c31f07f6 0xc02189d307ba) (w 0x12940ab86d0812f 0x23bc26682f902e6 0x93c6d58005140a 0xc473886911be))) (q (q (w 0x194007805307f6 0x11c0d683108147 0x13c1fd827f0362 0x1a5c2c28086808f) (w 0xfec074815b0bb2 0x11c477804f11ce 0x23b42a08152810f 0x10b44c58499010e)) (q (w 0xfec027804711de 0x19400780970c8e 0x14c001886911ce 0x11e00780a307a2) (w 0x1c418f8011166d 0xa44200401183ca 0xd5c1a983a10dca 0x10b428e8101065e)))) (q (q (q (w 0x13e00186450e32 0x9fc29d80a70801 0x93c002804f11de 0x239c1fd8011114e) (w 0x11c007800311be 0x11c0f2800900ca 0x1601a8065001e 0x7e4129819d0ff5)) (q (w 0x42468181f109f2 0x3d4408481228013 0xc3228719085a 0x462ba8562801f) (w 0x78c18c84770659 0xd600180710406 0x2f2023c00502c1 0x23c405a817d0d32))) (q (q (w 0x6fc46f8c4d114e 0x239c35885330e72 0x13e002800307b6 0x13c029c00511c5) (w 0x142108047006a 0x6bc248802c806b 0x24c04c822f01c2 0x7a403880430046)) (q (w 0x58400184bb0a6e 0x124a016c005006a 0x78c0d3840d0092 0x343409d40478006) (w 0x23bc21680471642 0x1914264871f005a 0xf6c01a81eb11ce 0xbea016c003000a))))) (q (q (q (q (w 0x313445383af0b0a 0x1ce429b805311be 0xebc0f840498006 0x23bc216805311be) (w 0x239c322802d0092 0xc1ed803503d6 0x39c169402d800a 0xb6002802d006b)) (q (w 0x1b34255808b0089 0x8bc18c813304ca 0x8c049820303c6 0x14a022c00300e2) (w 0x1407c4049855e 0x72c00b8018809f 0x1cd425d81e100be 0x1440c180910046))) (q (q (w 0x124022804f037e 0x1401683db0842 0x124c7178352802f 0x10142ef816f11de) (w 0x274206811b01c2 0x78c04c822f0632 0x191402180230126 0x66001807111ce)) (q (w 0x14011880305c9 0x12401f88ee8093 0x13245908d0d0aca 0x1c7c47386450032) (w 0x1e2024c00303d6 0x2cb42cd843b04ce 0x12ec268853702de 0x1c402180230e6a)))) (q (q (q (w 0x10b40c7405f8006 0x3a4686805f11de 0x132401680190092 0x5c0f588e70c8a) (w 0x66002800307b6 0x12639a80c50161 0x15c00284630025 0x27cc011809301d2)) (q (w 0xe3c2498591081a 0x22b402a804911de 0x239c32280430992 0xb92009c0050006) (w 0x8c39a8169013e 0x3024574821c8093 0x6ec6bd80270502 0x11a44d98c13060e))) (q (q (w 0xe3c249898b0b26 0x15402488ef085a 0x4c0748d5f114e 0x7ac47386450032) (w 0x1c7c39c80170086 0x14001802d07b6 0xa7a009c005006a 0x22410b88fb061a)) (q (w 0x1400980f9000a 0x4a00bc013040e 0x84c0a440198152 0xf6c0028089042e) (w 0xb600280170026 0x24c42168e5f13e5 0x93c2b288fb0092 0x22b400c82c11642))))))))) (q (q (q (q (q (q (q (w 0x24a439c8645005a 0x7ac02184c90e3e 0x1400183db002e 0x7442a287b4805b) (w 0x343433b86830192 0x132400c8b2114fa 0x8c4038805d002e 0x22e2024c0130066)) (q (w 0x15e00188b1007e 0xaac48a81071239 0x15c5748c63181e 0x1c7c04482e50426) (w 0x357c07484c90066 0x1a0c6868b210e72 0xf6c0f586b114fa 0x4c00c80050006))) (q (q (w 0x5e01680170092 0x16ac0ea8083042d 0xa7c53e85270cee 0x2a400b814f05a6) (w 0x66002801300e2 0x97c270842f0415 0xb604182130176 0x34c26a852b00d9)) (q (w 0x6cc60387a30966 0xa7c530874903f6 0x14b400980a90426 0x53c0a8873907b6) (w 0xc00b82d30032 0x141164013800a 0x46c05f81d0802f 0x22400981d50192)))) (q (q (q (w 0x19dc10980d68033 0x17410b88fb0032 0x21bc02980890462 0x1c400282750046) (w 0x126002801701f2 0x2202fc1ff0561 0x10b43228719001e 0x7241af40098006)) (q (w 0x3aa007c0050046 0x1b541898a8f012a 0x3c206843f0932 0x24c4216864505ae) (w 0x3a4494804307ba 0x13aa007c0050006 0x87c3858463026e 0x13141cd84bd03ce))) (q (q (w 0x1c40078157033e 0xe5443781eb0046 0x3e00280e90026 0x161406e86b30829) (w 0x12fc1148af50436 0x139438284ad0e02 0x1034029808909d6 0x3a400788ad01aa)) (q (w 0x23ec1ca842d0046 0x10c1ee89310012 0x12416b81eb1252 0x14001801310de) (w 0x14c3e8829e8013 0x3e002800905a6 0xca41ac8e030315 0x1a5c47d829f015e))))) (q (q (q (q (w 0x20c20a83a1042e 0x177c37f87050822 0x4c07081c103aa 0x1402e80330e32) (w 0x2542fc40498006 0x275c16b83c30d6e 0x33dc0c540658026 0x19426084cd11f6)) (q (w 0x1240ab84c50736 0x8c40c9804303de 0x21bc03880530066 0x3c16b800905a6) (w 0x12600280030026 0x1961dc83990981 0x1e600282410495 0x12945c589b90989))) (q (q (w 0x1e42ec83c10952 0x7bc0aa809500ca 0x23ec1ca81930086 0x5c02488ad0096) (w 0xb5c00482d310de 0xc0028013001e 0x85c01680a88013 0x17401983330462)) (q (w 0x47405f400f800a 0x76c04e811b03a2 0x4c038822f03c6 0x5e04980230012) (w 0xdb2016cf210079 0x3fc01683951872 0x229c4738055027a 0x14429981bf002e)))) (q (q (q (w 0x5e43480090026 0xf60018645008d 0x23846318bf91365 0x354015802508d2) (w 0x229c01680551316 0x19140048097007a 0x10c1ee88ef085a 0xc00b88e70026)) (q (w 0xd9423980a48057 0x10b438c89a91472 0x21cc43d8eb50006 0x10c04b83dd0056) (w 0xc2648013002e 0x99c10288ee802f 0x3c405b810703a2 0x1f0c06c805b020a))) (q (q (w 0x247c00f80d10f5e 0x1f2c0ce85650ade 0x133c1688d0d04a2 0xbf418288e1044a) (w 0xfdc08b8395114e 0x5840868ced15d2 0x14429981bf1392 0x8c26487190026)) (q (w 0xc00280170012 0x1a0c00e401f90d2 0x1d743b086e10e7a 0x1914477842d0276) (w 0x343402188e707ba 0x132438c80130186 0xd40018017003e 0x760548017800a)))))) (q (q (q (q (q (w 0x4dc25e810b08b5 0x1c41188019098a 0x5c044803300ba 0x4c00481330432) (w 0x15940828081000a 0xfdc17e830505a2 0x2244e48ced15d2 0x2402881bf003a)) (q (w 0x17407a4019802e 0x1d200fc0170012 0x1b9c372811301b6 0xda4216804d02c6) (w 0x1f0c3e487d317ea 0x1e9c3d5843f088a 0x6e42b785b700fe 0x133a015c0030012))) (q (q (w 0xc36f873f06d2 0x1594055802a806b 0x2ec40dc80350eba 0x21945748cdf011e) (w 0x33b43228d0d003e 0x1c64009894b10e6 0x5c04480090992 0x660018019003a)) (q (w 0x1044200817b00dd 0x131425e81110022 0xb5c11882630432 0xfcc03882f90742) (w 0x4c074803307ee 0x5c02e80090032 0x61447f4011800a 0x9743d5402b922a)))) (q (q (q (w 0xbe43ad82630d06 0xb5c68683f10196 0x1400482d90026 0x8242168918807b) (w 0xb6401e83a3123a 0x19140048d0d0026 0xfc3ae403d8006 0x191438c8c99120e)) (q (w 0x1c401e403f8006 0xfc00b80330462 0x440dd81b50056 0xb942648275042e) (w 0x25c68680330112 0x6407482130026 0x460048017003a 0x1ac438c80571651))) (q (q (w 0x1eec0bb402b8006 0x7ec3ae86831016 0x254c39f89a917ea 0x318c5748d0d122a) (w 0x282201ec0030e32 0x26a43ae82a11096 0x133c01a87e90662 0x25c44bb861f0f46)) (q (w 0x28140128c09049e 0x6d401e80551d66 0x2ba45d8881b18c6 0x44358802b0602) (w 0xb9426487191a1a 0x4c04b80330112 0x7400c80e90426 0x460018009002e))))) (q (q (q (q (w 0x2bc1a9824d0411 0x1c6410886df0e76 0xae001842d0c8a 0x64414783691129) (w 0x1d745748bb10dbe 0x343400f813b10ca 0x21ec21686450e32 0x21cc009804307ba)) (q (w 0x6400484c9003a 0x6404b80030022 0x6e401a40118026 0x85c4328ae91762) (w 0x1b42d586451b12 0x3440138f330986 0xb1c4368b2515f2 0x5c00987d10ada))) (q (q (w 0x1c6400884dd05a6 0x6600280030012 0x1c400784190b55 0x5c004801109ba) (w 0xdd401d400f800a 0x1f405a83c6802f 0x6400981c517d6 0x20d43fc879d0fae)) (q (w 0x281c6e08d0d08a2 0x5c5d8819105a6 0x219400e8ae90366 0x4400484dd001e) (w 0x4405680050006 0x46c635823a8013 0x460978008801f 0xc2c2c5838f11f5)))) (q (q (q (w 0x2c842b2849f1262 0xc00480231252 0x1144534013800a 0x142108013055e) (w 0xee41cc82a88027 0x116c274840503a2 0x12ec29c81d314b6 0x10c0498023072e)) (q (w 0x7da00bc0030012 0x2445880410766 0x126473480ae8033 0x1034070843f0bbe) (w 0x1c418c81e3045e 0xc21686450126 0x8c4778019114e 0x4e0298013002e))) (q (q (w 0x229c002814d0011 0x229a009c0130033 0x76002800900e6 0x27404c8a5b0809) (w 0x68c4a988b10072 0x143401185190a5e 0xc00480430126 0x3e2868093001e)) (q (w 0x7400fc0051251 0x3e009800f0a5e 0x34d400b8f2101ed 0xc004804311de) (w 0x1b842c68af48027 0x191c38c82110056 0x2c5409a8003085a 0x191c009842d1bee))))))) (q (q (q (q (q (q (w 0xc00788e70e32 0x2409f81608027 0x9347794017800a 0x239c00b87ab085a) (w 0x337c6768d0d0372 0x10c5748bb104b2 0x1c64323827501f2 0x3c00980050006)) (q (w 0x3c29788e6801f 0x22a2007c00901da 0x6c0cc40138586 0x1740388267028a) (w 0xc004822b047a 0x5c040800e802f 0x2400780f30046 0x7600281670037))) (q (q (w 0x23ac216849f120d 0x1d7410680590aca 0xd413d80210c52 0x2694012824d05c2) (w 0x2407980230f56 0x23c3d780110006 0x337c12c8bb100fe 0x2ba40dc8ced1a1a)) (q (w 0x191c38c80a90602 0x3c00d801d0006 0xe541068140801f 0x10140c682648037) (w 0x114c25f81d903a2 0x14f445680fd01d2 0x1400780230506 0x9940e8401d8012)))) (q (q (q (w 0x14f40118039045e 0x72010c009001e 0x1a200ec00901da 0x28407e80e9097e) (w 0x24007853d0046 0x7413a80258696 0x12642c2844e804f 0x1034256843f15ea)) (q (w 0x8c29e84e509ce 0xc216851d001e 0x17c0d5402b8012 0x8dc000867502f2) (w 0xee403280b30272 0x2ee416b83950732 0x15944eb857b1642 0x23ec69a89310056))) (q (q (w 0x191c0218929004e 0x3c0118283003a 0x3b40018009000a 0x6401040018012) (w 0x3c011828300e2 0x3a4015401d8012 0x9445483bf001e 0x10c00e86b11162)) (q (w 0x7600180110992 0x10b427b80ff02b1 0x1c6447388ef0a3a 0x764172801d04ea) (w 0x3c29e84e7095a 0x3a400180090046 0x7600480ed001e 0x3cc01180170101))))) (q (q (q (q (w 0x72010c009003a 0x19dc13840258152 0x744006821b11f2 0x139c45783af14fa) (w 0x9544f681d91732 0x14f407483f1025a 0x8c00e80f30506 0x303c1808275001e)) (q (w 0x401280090006 0xb6404d400d8042 0xfc40c880b5049e 0x9e00183010c8e) (w 0x102c01a8cc504a9 0x147421683b9051e 0xc405c890717aa 0x1c6429e82d711fe))) (q (q (w 0x191c01180f30506 0x3c00e80630042 0x240c883a10366 0x6c475400f8006) (w 0x3434013800f0666 0x3cc0118ae907e2 0x841808647003a 0x3401280030012)) (q (w 0x1416940018002 0x40d2400d8002 0xa414b400f800a 0xc1178061006e) (w 0x11640ae401b8012 0xc12d8427059a 0x80c36782d70002 0x78c007801b1636)))) (q (q (q (w 0x24c038822f0632 0x14066400f8002 0x3c016401b8002 0xbc03d8404801f) (w 0x24038831903c6 0x86000808c803b 0x8e004853b0401 0x23846e0873f0421)) (q (w 0x9600680030e32 0x9419d83ad06e5 0x161407f815504de 0x23bc1c0842d1646) (w 0x1dc38c88e70a52 0x10c011839505ae 0xa6004800d0006 0x10ac011862b11dd))) (q (q (w 0x229c3238f21004a 0x14c001801b0042 0x58400dc00f003a 0xe04477401d800a) (w 0x52c02188e70046 0x281c6868dc10322 0x6418083f71762 0x34001808d00d6)) (q (w 0x7402980198002 0x2c6c101401b8036 0x3a00ec00103c6 0xa2007c00502c2) (w 0x2c01082d7003a 0x14c035801b002a 0x3c00c8001001e 0x191c001400b80a6)))))) (q (q (q (q (w 0x5600288fa801f 0x244200cc0051159 0x14498401b800a 0x8e38c8002803b) (w 0x2152012c5710019 0x31f40064005800a 0xc1c0800c8053 0xb63e8800c8057)) (q (w 0x32017cdc10019 0x186c0014031940e 0x88c00440358012 0x6000825a806f) (w 0xa01cc1430011 0x2204004403b810a 0xfe0608008807b 0x273a004c1650011))) (q (q (w 0x65400140118022 0x36087800c8007 0x5a020c0a90015 0x2c01982750012) (w 0x10e109800a802f 0xee021803b0035 0x34340018bdd0055 0x2c8400f8067004a)) (q (w 0x1401a803d072a 0x23ac01c8187003a 0x6c01d8015006e 0x64027803f0086) (w 0x2400b80410066 0xc0400840038016 0xb400688f8800b 0x4e00b8012801b)))) (q (q (q (w 0x57c06e8001000d 0xcc42b2837f0bbe 0x1d7433b82bf0052 0x23e464c89a9136a) (w 0xbc0188d0d004e 0x2ba4008820f042a 0x8c009800f0602 0xfc00580090066)) (q (w 0x10c0108017001a 0x12000c0030082 0x41068013001e 0x10c0018017001a) (w 0xb400840018082 0x841ca80351422 0x61c109800f0602 0xdc4758081041a))) (q (w 0xcc00480030002 0xb80410016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h26 h28 h33 h56 h58 h60 h62 h64 h92 h94 h100 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z845 65),(R u94 Z1647 94),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z315 7),Z3955,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1938 101),(R u62 Z2771 62)⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,Z1193,Z2217,(R u121 Z2940 121)⟩,⟨⟨(R u94 Z695 94),Z4141,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u94 Z1475 94),Z2373,Z3256⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,(R Z1737 u33 33),Z2613⟩,⟨⟨(R u7 Z342 7),(R Z3975 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R Z2034 u56 56),(R u120 Z2833 120)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,(R u120 Z1227 120),(R u60 Z2233 60),(R u57 Z3011 57)⟩,⟨(R u71 Z736 71),Z1553,Z2414,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3898 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z913,(R Z1842 u164 164),Z2650⟩,⟨⟨(R u1 Z401 1),Z3998,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1089,(R u121 Z2102 121),(R u120 Z2894 120)⟩,⟨⟨Z573,Z4086,Z573,Z573⟩,(R u121 Z1279 121),(R (R Z2273 u100 100) u124 124),(R u57 Z3116 57)⟩,⟨Z778,Z1572,Z2463,Z3412⟩⟩,⟨⟨⟨Z181,Z3938,Z181,Z181⟩,Z947,(R u101 Z1899 101),(R u37 Z2706 37)⟩,⟨⟨Z470,(R Z4018 u26 26),Z470,Z470⟩,(R u7 Z1149 7),Z2161,(R u57 Z2924 57)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4116,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1381,(R u101 Z2322 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z801,Z1594,(R u57 Z2490 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),(R u101 (R u65 Z1703 65) 101),Z2573⟩,⟨⟨(R u71 Z320 71),(R (R Z3962 u14 14) u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1002,(R u37 (R u7 Z1962 7) 37),(R u120 Z2783 120)⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,(R Z1205 u56 56),Z2221,(R u121 Z2944 121)⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,(R u94 Z1529 94),Z2385,Z3260⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,(R Z1761 u100 100),(R Z2619 u179 179)⟩,⟨⟨(R u71 Z365 71),Z3982,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1056,(R u120 Z2057 120),(R u120 Z2841 120)⟩,⟨⟨Z540,(R Z4067 u100 100),Z540,Z540⟩,(R u57 Z1248 57),(R u60 Z2237 60),(R u57 Z3015 57)⟩,⟨(R u71 Z745 71),Z1557,Z2427,Z3327⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z921,(R u37 Z1875 37),Z2657⟩,⟨⟨(R u65 Z424 65),Z4002,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1107 94),Z2117,(R u120 Z2902 120)⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,(R Z1338 u92 92),(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨Z785,Z1580,Z2470,Z3425⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z3942 u26 26),(R Z191 u100 100),(R Z191 u100 100)⟩,Z958,(R u37 Z1906 37),(R u37 Z2716 37)⟩,⟨⟨Z477,(R Z4023 u26 26),Z477,Z477⟩,(R u71 Z1165 71),Z2167,(R u57 Z2928 57)⟩,⟨⟨Z631,Z4120,Z631,Z631⟩,(R Z1388 u92 92),(R u62 Z2332 62),(R (R Z3232 u64 64) u191 191)⟩,⟨Z808,Z1600,(R u57 Z2503 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,Z1724,Z2589⟩,⟨⟨(R u71 Z328 71),(R Z3967 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1012,(R u101 (R u71 Z1988 71) 101),(R u120 Z2795 120)⟩,⟨⟨(R Z515 u3 3),Z4050,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1213,Z2225,(R u121 Z2982 121)⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1537 94),Z2394,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,(R (R Z1788 u3 3) u33 33),Z2641⟩,⟨⟨(R u71 Z369 71),(R Z3987 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1070 u69 69),(R u57 Z2070 57),Z2858⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,(R u57 Z1254 57),Z2241,(R u121 Z3039 121)⟩,⟨(R u71 Z751 71),Z1562,Z2435,Z3372⟩⟩,⟨⟨⟨Z159,(R Z3916 u100 100),Z159,Z159⟩,Z932,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u60 Z2667 60)⟩,⟨⟨Z440,Z4007,Z440,Z440⟩,(R u7 Z1132 7),(R (R Z2138 u58 58) u170 170),(R u120 Z2909 120)⟩,⟨⟨Z590,(R Z4105 u100 100),Z590,Z590⟩,Z1355,(R u37 Z2290 37),(R u121 Z3149 121)⟩,⟨Z791,Z1584,Z2479,Z3445⟩⟩,⟨⟨⟨Z286,Z3947,Z286,Z286⟩,Z968,(R u37 Z1911 37),(R u101 Z2745 101)⟩,⟨⟨Z481,(R Z4027 u26 26),Z481,Z481⟩,(R u71 Z1172 71),Z2188,(R u121 Z2932 121)⟩,⟨⟨Z638,Z4130,Z638,Z638⟩,(R Z1392 u92 92),(R u62 Z2346 62),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z819 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,Z880,Z1729,Z2593⟩,⟨⟨Z334,(R Z3971 u14 14),Z334,Z334⟩,(R Z1020 u92 92),Z2011,Z2817⟩,⟨⟨Z522,Z4055,Z522,Z522⟩,(R u120 Z1221 120),(R u60 Z2229 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z722 7),(R u94 Z1547 94),Z2408,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1819,Z2645⟩,⟨⟨(R u1 Z389 1),Z3991,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1075 u69 69),(R Z2086 u33 33),(R u120 Z2889 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4078,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u121 Z1271 121),Z2253,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z768,Z1566,(R (R Z2456 u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3924,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z942 u3 3),(R u101 Z1892 101),(R u120 Z2686 120)⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4011,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R u7 Z1141 7),Z2145,(R u57 Z2920 57)⟩,⟨⟨(R Z596 u92 92),(R Z4109 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2313 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z797,Z1589,Z2485,Z3470⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1933 101),(R u62 Z2758 62)⟩,⟨⟨Z485,Z4034,Z485,Z485⟩,Z1182,(R Z2195 u171 171),(R u121 Z2936 121)⟩,⟨⟨(R Z651 u69 69),Z4134,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1469 u30 30) u157 157),Z2362,Z3251⟩,⟨(R u1 Z830 1),(R u94 Z1634 94),Z2537,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z847 65),(R Z1657 u92 92),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z316 7),Z3959,(R u7 Z316 7),(R u7 Z316 7)⟩,Z997,(R u101 Z1939 101),(R u62 Z2773 62)⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,Z1194,Z2218,(R u121 Z2941 121)⟩,⟨⟨Z696,Z4142,Z696,Z696⟩,(R u94 Z1477 94),(R Z2379 u126 126),Z3257⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,Z1755,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z343 7),(R Z3979 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1049 u5 5),(R Z2035 u56 56),(R u120 Z2834 120)⟩,⟨⟨Z531,Z4060,Z531,Z531⟩,(R u120 Z1228 120),Z2234,(R u57 Z3012 57)⟩,⟨(R u71 Z739 71),Z1554,Z2415,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z915,(R Z1843 u164 164),Z2651⟩,⟨⟨(R u1 Z402 1),(R Z3999 u26 26),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1097 u30 30) u150 150),(R u121 Z2106 121),(R u120 Z2895 120)⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,(R u121 Z1280 121),(R (R Z2274 u100 100) u124 124),(R u57 Z3117 57)⟩,⟨(R Z779 u14 14),Z1574,Z2465,Z3415⟩⟩,⟨⟨⟨Z184,(R Z3939 u14 14),Z184,Z184⟩,Z948,(R u101 Z1901 101),(R u37 Z2710 37)⟩,⟨⟨Z472,(R Z4019 u26 26),Z472,Z472⟩,(R u71 Z1158 71),Z2164,(R u57 Z2925 57)⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4117,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,Z1384,Z2325,Z3211⟩,⟨Z802,Z1595,(R u57 Z2493 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,(R u101 (R u65 Z1704 65) 101),Z2577⟩,⟨⟨(R u71 Z321 71),(R Z3963 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1006,(R u37 (R u7 Z1971 7) 37),Z2786⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,(R Z1206 u56 56),Z2222,(R u121 Z2945 121)⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,(R u94 Z1531 94),Z2388,Z3261⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,Z1765,(R Z2620 u179 179)⟩,⟨⟨(R u71 Z366 71),Z3983,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,(R Z2059 u100 100),Z2843⟩,⟨⟨Z541,Z4068,Z541,Z541⟩,(R u57 Z1250 57),Z2238,(R u121 Z3036 121)⟩,⟨(R u71 Z746 71),Z1558,Z2430,Z3328⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,Z922,(R u37 Z1879 37),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z427 65),Z4004,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u94 Z1119 94),Z2122,(R u120 Z2906 120)⟩,⟨⟨Z581,Z4102,Z581,Z581⟩,Z1341,(R u37 Z2284 37),(R u121 Z3142 121)⟩,⟨Z787,Z1581,Z2475,Z3427⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3943,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z961,(R u37 Z1907 37),(R Z2722 u181 181)⟩,⟨⟨Z478,(R Z4024 u26 26),Z478,Z478⟩,(R u71 Z1167 71),Z2168,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z632,Z4121,Z632,Z632⟩,(R Z1389 u92 92),(R u62 Z2335 62),(R (R Z3233 u64 64) u191 191)⟩,⟨Z811,Z1603,(R Z2511 u33 33),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,Z871,Z1726,Z2590⟩,⟨⟨(R u71 Z330 71),(R (R Z3968 u14 14) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1017 u92 92),(R u101 (R u71 Z1997 71) 101),Z2798⟩,⟨⟨(R Z518 u3 3),Z4052,(R Z518 u3 3),(R Z518 u3 3)⟩,(R u120 Z1215 120),(R u60 Z2226 60),(R (R Z2998 u124 124) u126 126)⟩,⟨(R u7 Z714 7),(R u94 Z1538 94),Z2401,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,Z905,(R (R Z1791 u3 3) u33 33),Z2642⟩,⟨⟨(R u71 Z370 71),Z3988,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u120 Z2886 120)⟩,⟨⟨Z548,Z4072,Z548,Z548⟩,(R u121 Z1265 121),(R u60 Z2242 60),(R u121 Z3040 121)⟩,⟨Z758,Z1563,Z2437,Z3380⟩⟩,⟨⟨⟨Z160,Z3919,Z160,Z160⟩,Z935,(R u101 Z1889 101),(R u120 Z2674 120)⟩,⟨⟨Z444,Z4008,Z444,Z444⟩,(R u7 Z1135 7),(R (R Z2140 u58 58) u170 170),(R u120 Z2910 120)⟩,⟨⟨(R Z593 u92 92),(R Z4106 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1358,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨Z794,Z1585,Z2482,Z3446⟩⟩,⟨⟨⟨Z287,(R Z3948 u100 100),Z287,Z287⟩,Z969,(R u37 Z1913 37),(R u101 Z2746 101)⟩,⟨⟨Z482,(R Z4028 u26 26),Z482,Z482⟩,(R u71 Z1174 71),(R Z2191 u171 171),(R u121 Z2933 121)⟩,⟨⟨Z644,Z4131,Z644,Z644⟩,Z1393,(R Z2351 u14 14),Z3241⟩,⟨(R u1 Z823 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3746,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,Z1732,Z2594⟩,⟨⟨(R u7 Z339 7),(R Z3972 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1021 u92 92),Z2022,Z2824⟩,⟨⟨Z523,Z4056,Z523,Z523⟩,(R u120 Z1224 120),Z2230,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z723 7),(R (R u94 Z1548 94) u126 126),Z2409,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,Z1822,Z2646⟩,⟨⟨(R u1 Z395 1),Z3992,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1076,(R u121 Z2093 121),(R u120 Z2890 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z4080 u100 100),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u121 Z1274 121),Z2256,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z775,Z1568,(R (R Z2458 u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3926,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z943 u3 3),(R u101 Z1895 101),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4012,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,(R u7 Z1143 7),Z2148,(R u57 Z2921 57)⟩,⟨⟨(R Z597 u92 92),(R Z4113 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1365 u28 28) u155 155),(R u101 Z2316 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z798,Z1590,Z2486,Z3472⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3952,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1934 101),Z2760⟩,⟨⟨Z486,Z4035,Z486,Z486⟩,Z1183,Z2201,(R u121 Z2937 121)⟩,⟨⟨(R u94 Z681 94),Z4135,(R u94 Z681 94),(R u94 Z681 94)⟩,(R (R Z1470 u30 30) u157 157),Z2366,Z3252⟩,⟨(R Z833 u145 145),(R u94 Z1635 94),Z2541,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z3960 u14 14),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z999,(R u101 Z1940 101),(R Z2776 u56 56)⟩,⟨⟨Z499,Z4041,Z499,Z499⟩,Z1196,Z2219,(R u121 Z2942 121)⟩,⟨⟨(R u94 Z697 94),Z4146,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1499,Z2382,Z3258⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1758,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z344 7),Z3980,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1050,(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨⟨Z535,Z4064,Z535,Z535⟩,Z1229,(R u60 Z2235 60),(R u57 Z3013 57)⟩,⟨(R u71 Z740 71),Z1555,Z2418,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,(R Z1844 u164 164),(R u60 Z2655 60)⟩,⟨⟨(R Z410 u137 137),Z4000,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1098 u30 30) u150 150),(R u121 Z2109 121),(R u120 Z2896 120)⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,(R u94 Z1331 94),Z2276,(R u57 Z3118 57)⟩,⟨(R Z780 u14 14),Z1577,Z2466,Z3417⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3940,(R Z189 u100 100),(R Z189 u100 100)⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R u37 Z2712 37)⟩,⟨⟨Z473,(R Z4021 u26 26),Z473,Z473⟩,(R u71 Z1161 71),Z2165,(R u57 Z2926 57)⟩,⟨⟨Z626,Z4118,Z626,Z626⟩,Z1385,Z2329,Z3225⟩,⟨Z803,Z1597,(R u57 Z2497 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,Z1712,Z2583⟩,⟨⟨(R u71 Z322 71),(R Z3964 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1008,(R u37 (R u7 Z1973 7) 37),(R u120 Z2791 120)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1209,Z2223,(R u121 Z2980 121)⟩,⟨⟨(R u7 Z707 7),Z4153,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1532 94),Z2389,Z3262⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,Z1773,Z2630⟩,⟨⟨(R u71 Z367 71),Z3984,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1060,Z2064,Z2847⟩,⟨⟨Z545,Z4069,Z545,Z545⟩,(R u57 Z1251 57),(R u60 Z2239 60),(R u121 Z3037 121)⟩,⟨(R u71 Z748 71),Z1559,Z2432,Z3351⟩⟩,⟨⟨⟨Z157,Z3910,Z157,Z157⟩,Z924,(R u37 Z1880 37),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z428 65),(R Z4005 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1125,Z2124,(R u120 Z2907 120)⟩,⟨⟨Z583,(R Z4103 u100 100),Z583,Z583⟩,Z1352,(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨Z788,Z1582,Z2477,Z3430⟩⟩,⟨⟨⟨Z284,Z3944,Z284,Z284⟩,Z964,(R u37 Z1908 37),(R u101 Z2732 101)⟩,⟨⟨Z479,(R Z4025 u26 26),Z479,Z479⟩,(R u71 Z1169 71),Z2169,(R u121 Z2930 121)⟩,⟨⟨Z635,Z4122,Z635,Z635⟩,(R Z1390 u92 92),(R u62 Z2341 62),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z814 1),Z1606,(R u121 Z2516 121),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,Z1727,Z2591⟩,⟨⟨(R u71 Z332 71),(R Z3969 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1018 u92 92),(R u101 (R u71 Z1999 71) 101),(R Z2804 u126 126)⟩,⟨⟨(R Z519 u3 3),(R Z4053 u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u120 Z1217 120),Z2227,Z2999⟩,⟨(R u7 Z716 7),(R u94 Z1540 94),Z2404,Z3300⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,(R Z1813 u100 100),Z2643⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,(R Z1073 u69 69),(R u57 Z2076 57),(R u120 Z2887 120)⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,(R u121 Z1268 121),(R u60 Z2243 60),(R u121 Z3041 121)⟩,⟨Z764,Z1564,Z2439,Z3382⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,(R Z938 u3 3),(R u101 Z1890 101),Z2677⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,(R u7 Z1137 7),(R (R Z2141 u58 58) u170 170),(R u120 Z2911 120)⟩,⟨⟨Z594,(R Z4107 u100 100),Z594,Z594⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2307 101),(R Z3155 u126 126)⟩,⟨Z795,Z1586,Z2483,Z3449⟩⟩,⟨⟨⟨Z288,Z3949,Z288,Z288⟩,Z970,(R u37 Z1915 37),Z2748⟩,⟨⟨Z483,(R Z4029 u26 26),Z483,Z483⟩,(R u71 Z1175 71),(R Z2193 u171 171),(R u121 Z2934 121)⟩,⟨⟨(R Z647 u69 69),Z4132,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,Z2356,Z3246⟩,⟨(R u1 Z825 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3608⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,(R Z889 u26 26),(R Z1734 u33 33),Z2606⟩,⟨⟨(R u7 Z340 7),(R Z3973 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1022 u92 92),Z2026,(R Z2829 u56 56)⟩,⟨⟨Z525,Z4057,Z525,Z525⟩,Z1225,(R u60 Z2231 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z725 7),(R (R u94 Z1550 94) u126 126),Z2411,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,Z1834,Z2647⟩,⟨⟨(R u1 Z396 1),Z3993,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1080,(R u121 Z2096 121),(R u120 Z2891 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4083,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u121 Z1276 121),Z2262,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z776,Z1569,(R (R Z2460 u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨Z178,Z3928,Z178,Z178⟩,Z944,(R u101 Z1896 101),Z2700⟩,⟨⟨Z467,Z4016,Z467,Z467⟩,(R u7 Z1146 7),Z2152,(R u57 Z2922 57)⟩,⟨⟨(R Z598 u92 92),Z4114,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1366 u28 28) u155 155),(R u101 Z2317 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z799,Z1591,Z2487,Z3475⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3953,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1936 101),(R u62 Z2762 62)⟩,⟨⟨Z488,Z4037,Z488,Z488⟩,Z1184,Z2207,(R u121 Z2938 121)⟩,⟨⟨(R u94 Z690 94),Z4139,(R u94 Z690 94),(R u94 Z690 94)⟩,(R (R Z1471 u30 30) u157 157),Z2368,Z3253⟩,⟨(R u65 Z840 65),(R u94 Z1636 94),Z2548,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3661,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z853 65),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z319 71),(R Z3961 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1000,Z1958,(R u120 Z2780 120)⟩,⟨⟨Z500,Z4042,Z500,Z500⟩,Z1199,Z2220,(R u121 Z2943 121)⟩,⟨⟨(R u94 Z698 94),Z4147,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1527 94),Z2383,Z3259⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R Z1760 u100 100),(R Z2618 u179 179)⟩,⟨⟨(R u71 Z361 71),(R Z3981 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,(R u120 Z2053 120),(R u120 Z2839 120)⟩,⟨⟨Z538,Z4066,Z538,Z538⟩,Z1235,Z2236,(R u57 Z3014 57)⟩,⟨(R u71 Z742 71),Z1556,Z2420,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3904 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,(R u37 Z1873 37),(R u60 Z2656 60)⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1100 u30 30) u150 150),Z2112,(R u120 Z2900 120)⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,(R u94 Z1333 94),(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨(R Z782 u14 14),Z1579,Z2469,Z3424⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3941,(R Z190 u100 100),(R Z190 u100 100)⟩,Z952,Z1905,(R u37 Z2714 37)⟩,⟨⟨Z476,(R (R Z4022 u26 26) u100 100),Z476,Z476⟩,(R u71 Z1163 71),Z2166,(R u57 Z2927 57)⟩,⟨⟨Z628,Z4119,Z628,Z628⟩,Z1386,Z2330,Z3231⟩,⟨Z804,Z1598,(R u57 Z2499 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,Z865,Z1723,Z2588⟩,⟨⟨(R u71 Z327 71),(R Z3965 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1009,(R u37 (R u7 Z1974 7) 37),(R u120 Z2792 120)⟩,⟨⟨(R Z514 u3 3),Z4049,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u120 Z1212 120),Z2224,(R u121 Z2981 121)⟩,⟨⟨(R u7 Z710 7),Z4157,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1534 94),Z2392,Z3263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,(R (R Z1787 u3 3) u33 33),Z2638⟩,⟨⟨(R u71 Z368 71),Z3986,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,(R u57 Z2067 57),Z2850⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,(R u57 Z1253 57),(R u60 Z2240 60),(R u121 Z3038 121)⟩,⟨(R u71 Z749 71),Z1560,Z2434,Z3353⟩⟩,⟨⟨⟨Z158,Z3914,Z158,Z158⟩,Z926,(R u37 Z1885 37),Z2663⟩,⟨⟨Z436,Z4006,Z436,Z436⟩,Z1129,Z2135,(R u120 Z2908 120)⟩,⟨⟨Z587,(R Z4104 u100 100),Z587,Z587⟩,Z1353,(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨Z790,Z1583,Z2478,Z3443⟩⟩,⟨⟨⟨Z285,Z3945,Z285,Z285⟩,Z966,(R u37 Z1910 37),(R u101 Z2742 101)⟩,⟨⟨Z480,(R Z4026 u26 26),Z480,Z480⟩,(R u71 Z1171 71),Z2170,(R u121 Z2931 121)⟩,⟨⟨Z637,Z4123,Z637,Z637⟩,(R Z1391 u92 92),(R u62 Z2343 62),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z817 1),Z1614,(R u121 Z2519 121),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,Z877,Z1728,Z2592⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3970 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1019,(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨Z520,Z4054,Z520,Z520⟩,Z1220,Z2228,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z719 7),(R u94 Z1543 94),Z2406,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,(R Z1814 u100 100),Z2644⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,(R Z1074 u69 69),(R u57 Z2080 57),(R u120 Z2888 120)⟩,⟨⟨Z557,Z4074,Z557,Z557⟩,(R u121 Z1270 121),Z2250,Z3105⟩,⟨Z765,Z1565,Z2450,Z3384⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3922,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z940 u3 3),(R u101 Z1891 101),(R u120 Z2680 120)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4010,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R u7 Z1139 7),(R (R Z2143 u58 58) u170 170),(R u57 Z2919 57)⟩,⟨⟨(R Z595 u92 92),(R Z4108 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2311 101),(R u62 Z3166 62)⟩,⟨Z796,Z1588,Z2484,Z3469⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3950,(R Z295 u69 69),(R Z295 u69 69)⟩,Z982,(R u101 Z1932 101),Z2753⟩,⟨⟨Z484,(R Z4033 u26 26),Z484,Z484⟩,Z1177,(R Z2194 u171 171),(R u121 Z2935 121)⟩,⟨⟨(R Z649 u69 69),Z4133,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1468 u30 30) u157 157),Z2359,Z3247⟩,⟨(R u1 Z827 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2532 121),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,Z891,(R Z1735 u33 33),Z2610⟩,⟨⟨(R u7 Z341 7),(R Z3974 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1028,Z2029,(R Z2830 u56 56)⟩,⟨⟨Z526,Z4058,Z526,Z526⟩,(R u120 Z1226 120),Z2232,(R u57 Z3010 57)⟩,⟨(R u71 Z733 71),(R (R u94 Z1551 94) u126 126),Z2412,Z3319⟩⟩,⟨⟨⟨Z87,Z3896,Z87,Z87⟩,Z911,(R Z1839 u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u1 Z398 1),Z3994,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1083,(R u121 Z2100 121),(R u120 Z2892 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4084,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u121 Z1277 121),(R (R Z2270 u100 100) u124 124),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z777,Z1571,(R (R Z2461 u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨Z179,Z3930,Z179,Z179⟩,Z945,(R u101 Z1898 101),(R u37 Z2703 37)⟩,⟨⟨Z469,(R Z4017 u26 26),Z469,Z469⟩,(R u7 Z1148 7),Z2158,(R u57 Z2923 57)⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,Z1378,(R u101 Z2320 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z800,Z1592,Z2488,Z3488⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3954,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1937 101),(R u62 Z2770 62)⟩,⟨⟨Z493,(R Z4038 u100 100),Z493,Z493⟩,Z1187,Z2214,(R u121 Z2939 121)⟩,⟨⟨(R u94 Z694 94),Z4140,(R u94 Z694 94),(R u94 Z694 94)⟩,(R (R Z1472 u30 30) u157 157),Z2370,Z3255⟩,⟨(R u65 Z843 65),Z1641,Z2560,Z3635⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
