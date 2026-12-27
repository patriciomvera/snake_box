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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356808634426) (lf 155653) (lf 155653)) (lf 1053944579064430763) (lf 119311307530437) (lf 9224480056518695862450)) (node (lf 5435957257) (lf 1482917) (lf 14967070875) (lf 141304358772929)) (node (lf 396330512580509704) (lf 69823216672799) (lf 15504023779) (lf 3211615)) (node (lf 15235113123) (lf 1794253) (lf 7315742821) (lf 15436316774))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (lf 4228243495) (lf 4353854988144777674774) (lf 17114783975)) (node (lf 10403111059) (lf 12953510069) (lf 123709890928797) (lf 3211535)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 9003074085041039229124) (lf 10201653272)) (node (lf 125906229469349) (lf 14027432133) (lf 69826438324327) (lf 139649252048936))) (node (node (node (lf 40134925950981) (lf 15034081376) (lf 40134925950981) (lf 40134925950981)) (lf 26941055115281) (lf 6510288983) (lf 17114816747)) (node (lf 99516339626117) (lf 549473243359494186) (lf 140202833862871) (lf 3178789)) (node (lf 14966579351) (lf 55530236715013) (lf 8781695141208057757862) (lf 17046757502)) (node (lf 10847144912193109426215) (lf 1712209) (lf 1153052362330144976) (lf 12483723322))) (node (node (node (lf 385041) (lf 125359358771296) (lf 385041) (lf 385041)) (lf 1466419) (lf 119311441764505) (lf 572024230268092478)) (node (lf 100615582834835) (lf 1564735) (lf 123710025212113) (lf 3227973)) (node (lf 123705863938201) (lf 1035941177349128326) (lf 128108608659625) (lf 126454038577176)) (node (lf 468400752277372936) (lf 12470404365078758055954) (lf 549504032302579762) (lf 12214460470)))) (node (node (node (node (lf 1106053) (lf 12885491776) (lf 1106053) (lf 1106053)) (lf 59926672416805) (lf 121510330671253) (lf 134705476960436)) (node (lf 14026940553) (lf 34638307680279) (lf 1810525) (lf 3187075)) (node (lf 1269787) (lf 140200686117051) (lf 15504007331) (lf 3342687)) (node (lf 55528088969251) (lf 1794243) (lf 7315693613) (lf 100066832859176))) (node (node (node (lf 13221568645) (lf 1695816) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 9076798002144061571270) (lf 16577781943)) (node (lf 46730922074117) (lf 12953510041) (lf 53332690034775) (lf 3326223)) (node (lf 6375612447) (lf 4362584096) (lf 9003074083391570215076) (lf 1474695)) (node (lf 125906229436549) (lf 15906480325) (lf 16040943847) (lf 105564659515436))) (node (node (node (lf 40134926082057) (lf 15436734566) (lf 40134926082057) (lf 40134926082057)) (lf 11215908654132681342992) (lf 5973401625) (lf 16846119099)) (node (lf 1237015) (lf 9224227823600260169882) (lf 140202699579551) (lf 3326247)) (node (lf 53328528793625) (lf 11953940561512800755716) (lf 1908841) (lf 12080840728)) (node (lf 127005875314855) (lf 12396576851988690042896) (lf 1153052362061512880) (lf 1474639))) (node (node (node (lf 1216014783430770704) (lf 139653278580836) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 3959840803) (lf 123159866687640) (lf 140204578824383)) (node (lf 100615985488019) (lf 69823350956091) (lf 9445746397716005191888) (lf 3162443)) (node (lf 123708011454617) (lf 3837319128084159971396) (lf 1925227) (lf 1474716)) (node (lf 32438613270563) (lf 14698602707) (lf 2007251) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 8707655931444491223180) (lf 9002984002601856041108) (lf 974935)) (node (lf 7674638256168252833928) (lf 531458844581576742) (lf 6510321749) (lf 3285391)) (node (lf 120407060603027) (lf 140200686117039) (lf 59930162520101) (lf 3211631)) (node (lf 55528088969221) (lf 1679437) (lf 15906726061) (lf 11274879016))) (node (node (node (lf 13221798021) (lf 15301640264) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 9076798002144061472918) (lf 1007723)) (node (lf 117108257235091) (lf 12148088985) (lf 69825364451415) (lf 3326231)) (node (lf 6375596055) (lf 1614019) (lf 61029808136231) (lf 1597575)) (node (lf 56627600613411) (lf 663631) (lf 17114718383) (lf 13892943916))) (node (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (lf 12953460911) (lf 5973385289) (lf 999516)) (node (lf 47830836387863) (lf 12550840477) (lf 1843297) (lf 3178801)) (node (lf 53330676293657) (lf 954875284410613892) (lf 7047274569) (lf 13087473688)) (node (lf 6715398561535624495238) (lf 15101206673) (lf 974931) (lf 15033860192))) (node (node (lf 1695889) (lf 12148170915) (lf 8255152219) (lf 9445881521099734106334)) (node (lf 7895918115861830975622) (lf 69823350956079) (lf 9445746397715736690848) (lf 3293515)) (node (lf 2886000675) (lf 647245) (lf 7449960547) (lf 1597596)) (node (lf 96218878664867) (lf 1744981) (lf 2023635) (lf 105565599039546)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 52232641372183) (lf 8523800631)) (node (lf 5570207763) (lf 12282388647) (lf 123709890978005) (lf 3227913)) (node (lf 981871590655615122) (lf 140200551866527) (lf 468429893160960036) (lf 3342703)) (node (lf 125905424130211) (lf 6241755205) (lf 15906480301) (lf 117659019165736))) (node (node (node (lf 1368199) (lf 14228774996) (lf 1368199) (lf 1368199)) (lf 26941189365801) (lf 48934106603593) (lf 8523833435)) (node (lf 99516339658901) (lf 100067639099544) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 10671579287) (lf 1613893) (lf 4353927054535982366758) (lf 14228185172)) (node (lf 56628540137507) (lf 1712335) (lf 16040960209) (lf 125355869110316))) (node (node (node (lf 1207006482650996740) (lf 123159664394326) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12953460905) (lf 53332287234073) (lf 69826438225983)) (node (lf 10256632915856673923090) (lf 12953428125) (lf 436900847076180048) (lf 3277119)) (node (lf 10625756967207516225552) (lf 1468220762757857351) (lf 7047258153) (lf 116558433779736)) (node (lf 1384489) (lf 6107603027) (lf 1007667) (lf 102266795671606))) (node (node (lf 927837191354318982) (lf 12282388627) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 13745439023113) (lf 69823216705591) (lf 7181475939) (lf 3227987)) (node (lf 11208532131) (lf 876635) (lf 15906726059) (lf 14228357204)) (node (lf 129204361715875) (lf 414379549934633028) (lf 2056371) (lf 13893058618))))) (node (node (node (node (node (lf 286725) (lf 126456320278586) (lf 286725) (lf 286725)) (lf 1417261) (lf 121510330785989) (lf 16443547861)) (node (lf 3288604689) (lf 1482901) (lf 14698569883) (lf 17248821441)) (node (lf 396334361072549896) (lf 96114251527134608856825886) (lf 15772459235) (lf 3244383)) (node (lf 8338730055520019054755) (lf 1925325) (lf 59930565189677) (lf 17046929534))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 122610110881991) (lf 17114783959)) (node (lf 7748434236364146507923) (lf 12282405033) (lf 123709890863261) (lf 3244303)) (node (lf 2214846491) (lf 1581121) (lf 9003074085041039229092) (lf 1278087)) (node (lf 125905424130181) (lf 14832771277) (lf 69826438291503) (lf 12081004588))) (node (node (node (lf 22541666230281) (lf 15301640271) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605713) (lf 53332287348761) (lf 17114816731)) (node (lf 117108525670533) (lf 549473243359494170) (lf 123710025162911) (lf 3211559)) (node (lf 14966841503) (lf 55531042086981) (lf 9076843046387410583718) (lf 10470227992)) (node (lf 10847144912193109418018) (lf 53331750395977) (lf 1153052362330144944) (lf 12886376512))) (node (node (node (lf 647185) (lf 126458870415456) (lf 647185) (lf 647185)) (lf 3959873587) (lf 123709622509721) (lf 572022031244836926)) (node (lf 118207768879251) (lf 35738356244535) (lf 123710025179345) (lf 3211591)) (node (lf 123705863938193) (lf 44535120453701) (lf 15638257833) (lf 139648178307096)) (node (lf 468400752277356552) (lf 14430150867) (lf 2023669) (lf 13893025846)))) (node (node (node (node (lf 1204357) (lf 12885549120) (lf 1204357) (lf 1204357)) (lf 216197523944275980) (lf 9003002018649834406084) (lf 2023543)) (node (lf 11879587985) (lf 30239992635415) (lf 53332555817045) (lf 3195139)) (node (lf 1270064574955216914) (lf 106115691372719) (lf 15772442787) (lf 3178861)) (node (lf 55528357404707) (lf 1925315) (lf 7315497005) (lf 102265856147496))) (node (node (node (lf 13221601413) (lf 14227767368) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 8191327264458147414166) (lf 16577650871)) (node (lf 1243006692703223812) (lf 12282306713) (lf 69825498701911) (lf 3227925)) (node (lf 2080595991) (lf 35738289045536) (lf 9003074085041038983332) (lf 12214919222)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 17114718443) (lf 13087637548))) (node (node (node (lf 9740061028098951421956) (lf 17046683727) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11879702701) (lf 53332287332425) (lf 8255283293)) (node (lf 30238247673875) (lf 12953542837) (lf 8265145767599913156766) (lf 3195179)) (node (lf 53330676293663) (lf 11953940565911115702276) (lf 7047274597) (lf 100065759117336)) (node (lf 100617059360931) (lf 12396644407632502292496) (lf 1153051262549885104) (lf 1695924))) (node (node (node (lf 1187975) (lf 139653412798566) (lf 1187975) (lf 1187975)) (lf 3959840787) (lf 1794139) (lf 140204578693311)) (node (lf 118209782145171) (lf 35738356211759) (lf 8302034753247350751392) (lf 3195211)) (node (lf 123708011454609) (lf 3837319124235667931144) (lf 7449976939) (lf 12215091254)) (node (lf 58827831877675) (lf 14430134419) (lf 2007219) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 9003002017000365523092) (lf 974903)) (node (lf 1204243) (lf 531458844581576726) (lf 6510321741) (lf 3326211)) (node (lf 120409073885339) (lf 140200686117023) (lf 59930162274341) (lf 3244399)) (node (lf 55528357404677) (lf 5436448837) (lf 130307900350637) (lf 11274936360))) (node (node (node (lf 7231862348606289805445) (lf 15435874376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 9076798001593970114710) (lf 1007707)) (node (lf 99516339626131) (lf 12953395353) (lf 69825364418591) (lf 3195163)) (node (lf 6375858207) (lf 1630403) (lf 4353927054535982596166) (lf 1105992)) (node (lf 30239724216359) (lf 647239) (lf 140203773485287) (lf 116559775957036))) (node (node (node (lf 756683911430455428) (lf 125358553464916) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686313) (lf 48933972287513) (lf 8188166236)) (node (lf 47832447000599) (lf 12550774941) (lf 53332690051153) (lf 3260721)) (node (lf 53330676293649) (lf 1026932878448541828) (lf 7047274537) (lf 10201137176)) (node (lf 8486285992611741450374) (lf 1008921229322190992) (lf 974899) (lf 15302295652))) (node (node (lf 1302663) (lf 12148170899) (lf 6241869851) (lf 9445881521099734106302)) (node (lf 7896026205551422750854) (lf 69823350956063) (lf 9445746396616225063072) (lf 3342667)) (node (lf 3422871587) (lf 745549) (lf 8255299691) (lf 1278024)) (node (lf 102815948431523) (lf 51132995625029) (lf 2023603) (lf 13087752250)))) (node (node (node (node (lf 873787397950718084) (lf 1597519) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 4353854988144777773126) (lf 7986798679)) (node (lf 1812127763) (lf 12819292327) (lf 123709890977949) (lf 3178765)) (node (lf 981886983952621714) (lf 140200551833775) (lf 486445941139210276) (lf 3252619)) (node (lf 125905692565667) (lf 7315497029) (lf 130307497500845) (lf 123156577386536))) (node (node (node (lf 1630343) (lf 14362001487) (lf 1630343) (lf 1630343)) (lf 35737416622125) (lf 5973401685) (lf 8523833403)) (node (lf 117108525703317) (lf 105565331456152) (lf 123710025195735) (lf 3211553)) (node (lf 12819095707) (lf 55530505183301) (lf 135805726941351) (lf 14362402902)) (node (lf 56628540203047) (lf 1695943) (lf 16040960177) (lf 126455380754476))) (node (node (node (lf 86321394720901) (lf 125358687682646) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 6510288921) (lf 572024230805094494)) (node (lf 10256777031044749778962) (lf 12148121757) (lf 436900847076180000) (lf 3309887)) (node (lf 123705863954589) (lf 1468229558850879559) (lf 57731139051561) (lf 117657945423896)) (node (lf 26940786647049) (lf 5704933395) (lf 811091) (lf 105565330604086))) (node (node (lf 1187857) (lf 12550824099) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 18143619768329) (lf 69823216705583) (lf 6778806307) (lf 3244381)) (node (lf 11476967587) (lf 1486246157188972620) (lf 16040943787) (lf 14362574934)) (node (lf 129205167022243) (lf 414379549934632980) (lf 1859795) (lf 116560715481146))))) (node (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (lf 59926672416811) (lf 117112149942421) (lf 16443547829)) (node (lf 5436088337) (lf 1499191) (lf 16846119067) (lf 141304291655872)) (node (lf 396334361072533512) (lf 96114251522628260181950494) (lf 15369789603) (lf 3277151)) (node (lf 1351717) (lf 1794255) (lf 7315742765) (lf 94569274638376))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 122609976631495) (lf 17114783927)) (node (lf 1220629) (lf 12282405017) (lf 121510330736797) (lf 3260687)) (node (lf 2214846487) (lf 35738356162593) (lf 8707908163813707907236) (lf 11275395112)) (node (lf 125906229502117) (lf 15906513101) (lf 13503516619794991923246) (lf 100067101294636))) (node (node (node (lf 40133852274697) (lf 15302516836) (lf 40133852274697) (lf 40133852274697)) (lf 35737416572945) (lf 5973401673) (lf 17114816699)) (node (lf 117110136348821) (lf 549473243359428634) (lf 140202833862815) (lf 3227943)) (node (lf 1318945) (lf 55531042021381) (lf 9076870068535266164902) (lf 92369177608216)) (node (lf 127004935774371) (lf 53331750395921) (lf 1071986469257216176) (lf 1597620))) (node (node (node (lf 647199) (lf 139653010145376) (lf 647199) (lf 647199)) (lf 3691405347) (lf 123709622493337) (lf 141304358756543)) (node (lf 118208171548823) (lf 35738356244527) (lf 141302345490641) (lf 3227975)) (node (lf 123708011454621) (lf 40136939708425) (lf 15638241449) (lf 11275567144)) (node (lf 15637749927) (lf 14698586323) (lf 2056437) (lf 116560447045686)))) (node (node (node (node (lf 1335429) (lf 13893107776) (lf 1335429) (lf 1335429)) (lf 486415151055323172) (lf 8117540287063797563540) (lf 1040503)) (node (lf 14027071633) (lf 34638307581975) (lf 6510321755) (lf 3227907)) (node (lf 1270064576834289691) (lf 106115691372703) (lf 8634112179769926238370) (lf 3309933)) (node (lf 24741763391493) (lf 1925339) (lf 13429720636300764741676) (lf 105564391079976))) (node (node (node (lf 11074183301) (lf 14362001480) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 9076798002144061571222) (lf 2056315)) (node (lf 1243039678052057092) (lf 12953493673) (lf 53332690001951) (lf 3227927)) (node (lf 4228112411) (lf 4362469408) (lf 1892455) (lf 12483354682)) (node (lf 1368103) (lf 15906611405) (lf 17114718439) (lf 11543314476))) (node (node (node (lf 9740205143287027277828) (lf 17047347326) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 106114751783081) (lf 6510288981) (lf 8188166236)) (node (lf 47830433718291) (lf 12953542813) (lf 9371954918371161129118) (lf 3260715)) (node (lf 35736342700049) (lf 125908377247941) (lf 57731273498697) (lf 102264782405656)) (node (lf 127005875298467) (lf 15101206733) (lf 1007735) (lf 14228553812))) (node (node (lf 1302673) (lf 12282405043) (lf 6376104027) (lf 140204310257855)) (node (lf 118209782210711) (lf 35738356211743) (lf 9445746397716005191840) (lf 3244363)) (node (lf 1335331) (lf 3837319128084159971336) (lf 7315742819) (lf 12483526714)) (node (lf 10994736874783114616866) (lf 14698569875) (lf 2056439) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 9003002018649834291348) (lf 8523800679)) (node (lf 1543675923) (lf 531454995955236886) (lf 6241820749) (lf 3350935)) (node (lf 120407194820755) (lf 140200551866551) (lf 486445941139456068) (lf 3285391)) (node (lf 10773348923200854310916) (lf 6241787981) (lf 15906676941) (lf 13892911144))) (node (node (node (lf 1122439) (lf 17046683720) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 1777753) (lf 1007675)) (node (lf 117108525670547) (lf 105565331554472) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 10805829783) (lf 1728707) (lf 4353927054535982596134) (lf 1105999)) (node (lf 56628003282983) (lf 778319) (lf 9372022478413690945710) (lf 117659287601196))) (node (node (node (lf 756688309476966532) (lf 126458065109076) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879686289) (lf 5973385241) (lf 884828)) (node (lf 47832446984211) (lf 12953493677) (lf 53332690051105) (lf 3309873)) (node (lf 10625612834976808763408) (lf 1630279) (lf 57731273269289) (lf 10201194520)) (node (lf 8486322024707362447494) (lf 1728595) (lf 1007715) (lf 15436513382))) (node (node (lf 1433735) (lf 12550856883) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 1253401) (lf 34638576148527) (lf 1859683) (lf 3178833)) (node (lf 6644129827) (lf 745551) (lf 7449960491) (lf 1278031)) (node (lf 129204227498147) (lf 51132995624981) (lf 2056419) (lf 12482838586)))) (node (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (lf 3154468903) (lf 4353854988144777773078) (lf 7986798647)) (node (lf 5570224147) (lf 105015642742935) (lf 121510733455517) (lf 3326221)) (node (lf 10805813403) (lf 140200551833759) (lf 130307497681093) (lf 3187075)) (node (lf 125906229436579) (lf 7315628109) (lf 1067481769849749676) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 14362992726) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 48934106603545) (lf 8255266875)) (node (lf 117108257235077) (lf 105565197238424) (lf 140202833862875) (lf 3277089)) (node (lf 14966579355) (lf 55531042054213) (lf 9076870068535266394310) (lf 15033491552)) (node (lf 10846928735012546469922) (lf 1827023) (lf 16040927441) (lf 139649520484396))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 12953460881) (lf 5973286937) (lf 572024230805094462)) (node (lf 10256777044239291973655) (lf 105565599989932) (lf 436900846807679008) (lf 3350935)) (node (lf 123705863954585) (lf 1468229559387799623) (lf 7047028777) (lf 123155503644696)) (node (lf 468400752277372964) (lf 6107619411) (lf 811059) (lf 13087719478))) (node (node (lf 2214731785) (lf 12550824083) (lf 14967070931) (lf 17249067233)) (node (lf 18143619751945) (lf 69823216705567) (lf 7181492323) (lf 3277149)) (node (lf 11476983971) (lf 1695949) (lf 9224444023324234498218) (lf 15033663584)) (node (lf 837765199746654370) (lf 396363501956268052) (lf 1859763) (lf 117660227125306))))) (node (node (node (node (node (lf 141839281831940) (lf 13087801408) (lf 141839281831940) (lf 141839281831940)) (lf 59926403964965) (lf 119311307415701) (lf 16443416757)) (node (lf 5436219409) (lf 34638307680295) (lf 9224371956933029675162) (lf 3162371)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 15772475619) (lf 3318163)) (node (lf 24741763391523) (lf 1925327) (lf 7315693645) (lf 12080971816))) (node (node (node (lf 4630814725) (lf 647240) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 122609976533143) (lf 16577781975)) (node (lf 46730922074131) (lf 12953510057) (lf 1826911) (lf 3293455)) (node (lf 4228128799) (lf 4362584112) (lf 9003056068993060733092) (lf 11543830572)) (node (lf 125905692565637) (lf 14832738501) (lf 13503584176538449985582) (lf 102266124582956))) (node (node (node (lf 40134926016521) (lf 15435874383) (lf 40134926016521) (lf 40134926016521)) (lf 11215841098488869093392) (lf 48934106505241) (lf 16846250171)) (node (lf 117110136283269) (lf 549471593488007194) (lf 140202699612375) (lf 3309863)) (node (lf 35736342749209) (lf 11953868503918762827780) (lf 9076870067985174806694) (lf 94568200896536)) (node (lf 127005338443943) (lf 53331750363153) (lf 1153052362329948336) (lf 1474632))) (node (node (node (lf 647215) (lf 126459138850916) (lf 647215) (lf 647215)) (lf 3691405331) (lf 119311374647448) (lf 140204578824415)) (node (lf 118209782161559) (lf 35738356244511) (lf 141302345474257) (lf 3342663)) (node (lf 123705863905425) (lf 57729259970569) (lf 128108541542568) (lf 11544002604)) (node (lf 8560081976655523119240) (lf 14295916691) (lf 2007267) (lf 117659958689846)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (lf 486415151055323148) (lf 9003002018649834406036) (lf 974951)) (node (lf 14027202705) (lf 279253416822489110) (lf 6241869909) (lf 3252619)) (node (lf 87421711769747) (lf 140200686117047) (lf 1876069) (lf 3342701)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 15906726117) (lf 13087604776))) (node (node (node (lf 13221666949) (lf 15033172040) (lf 13221666949) (lf 13221666949)) (lf 16040452267) (lf 9076770979996205891734) (lf 1040507)) (node (lf 1243039678253408260) (lf 12953493657) (lf 69825498701855) (lf 3277079)) (node (lf 4228112407) (lf 17248559281) (lf 61029808365639) (lf 12886007872)) (node (lf 30239321546787) (lf 1695823) (lf 16040911023) (lf 11543371820))) (node (node (node (lf 9740205152083120300036) (lf 117661971955796) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11879702697) (lf 53332287332377) (lf 999532)) (node (lf 30238650343447) (lf 12550840493) (lf 9371950412022486253726) (lf 3326251)) (node (lf 53328528744465) (lf 125908377182341) (lf 57731273498665) (lf 105563317338136)) (node (lf 127005875364007) (lf 14027432081) (lf 974947) (lf 14362771542))) (node (node (lf 1433745) (lf 12550840499) (lf 6241869907) (lf 140203773386943)) (node (lf 6715326495144419672198) (lf 69823350956087) (lf 9445746397716005126304) (lf 3260747)) (node (lf 2617548835) (lf 3837319128084159954952) (lf 7315742763) (lf 12886179904)) (node (lf 10994736881380318601250) (lf 8043744303020015894674) (lf 2023651) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1761367) (lf 8523800663)) (node (lf 3422724115) (lf 531458844581478422) (lf 12839366271999406669900) (lf 3178761)) (node (lf 120409073868947) (lf 140200551866543) (lf 486445941139456036) (lf 3309935)) (node (lf 95119098552483) (lf 7315529805) (lf 15906676909) (lf 116559507521576))) (node (node (node (lf 1237127) (lf 14227767375) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 53332287348821) (lf 8523833451)) (node (lf 117110136283283) (lf 105565331554456) (lf 105785658228184424664121374) (lf 3326235)) (node (lf 12819112095) (lf 1859779) (lf 4353900032388126785574) (lf 1695879)) (node (lf 56628540153895) (lf 909391) (lf 16040960233) (lf 123156845821996))) (node (node (node (lf 756688309946753158) (lf 139652204838996) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751733905) (lf 6510288969) (lf 2089087)) (node (lf 47832447049751) (lf 12953493661) (lf 53332555735073) (lf 3211583)) (node (lf 10625756950164884619280) (lf 56630687899719) (lf 7047258185) (lf 13892780056)) (node (lf 8486322024707295297670) (lf 5839167571) (lf 1007699) (lf 17047126142))) (node (node (lf 1695919) (lf 12282388643) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 18143619768341) (lf 34638576148511) (lf 6913040483) (lf 3211601)) (node (lf 3615787041520735256611) (lf 876623) (lf 4501501009324950700074) (lf 1695900)) (node (lf 129205167038635) (lf 51132995510293) (lf 2056403) (lf 12482895930)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 4228243499) (lf 4353827965996922093590) (lf 7986667575)) (node (lf 3025491222364862709779) (lf 9076653868811560468630) (lf 123709890928845) (lf 3162383)) (node (lf 10537361549) (lf 7084410014100092207262) (lf 130307766132933) (lf 3219847)) (node (lf 125905692598437) (lf 7315496973) (lf 1957999) (lf 126455112319016))) (node (node (node (lf 22541666164741) (lf 15033172047) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605737) (lf 53332287348809) (lf 8255135803)) (node (lf 117110136316053) (lf 1531963) (lf 123710025195679) (lf 3326241)) (node (lf 12819095703) (lf 46734143692805) (lf 9076870068535266394278) (lf 15301927012)) (node (lf 10847144907794660253730) (lf 1958095) (lf 17248919785) (lf 12215287862))) (node (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 7084346957107568115856) (lf 123709622509781) (lf 572024230804963390)) (node (lf 10256777044239291965458) (lf 105565599924380) (lf 436899747296051232) (lf 3178821)) (node (lf 123708011454623) (lf 963883583311200390) (lf 15638257893) (lf 125354526933016)) (node (lf 468396903785332744) (lf 5839151123) (lf 679987) (lf 12214403126))) (node (node (lf 3288473609) (lf 1482931) (lf 16846151899) (lf 17249067201)) (node (lf 396334361072549908) (lf 69823216672815) (lf 6913024035) (lf 3342685)) (node (lf 15235080355) (lf 1679555) (lf 1941613) (lf 15302099044)) (node (lf 1053937981860438178) (lf 414379549934518292) (lf 1728691) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b622084571059 0x21b442c8445105d 0x110422d875a90db 0x10742ef829290df) (w 0x35c25682ed10e3 0x14d42ee829090e7 0xe2c00d4875836e 0x58c0ad80788717)) (q (w 0x1a7c38e86d090ef 0x20c43cc069048e 0x21f631a864e90f7 0x1a4e00386950d25) (w 0x21fe1e8825b0b91 0x1bb2440c57f0c9d 0x1c1bd868d0e36 0x1b4037831e9107))) (q (q (w 0x221e1f48432910b 0x1a36003868f0d19 0x1a4345871f0d41 0x63c28b468f800e) (w 0x1802445c4f71113 0xf44277488d87da 0x22460a88328911f 0x148a43ac61d10e9)) (q (w 0xc9a449c597034a 0x2256160864f040a 0x75a44bc1b70521 0x1a5435441d782fa) (w 0x1aa6373869580d2 0x22662bf84890ca9 0xa5244dc5651061 0x227630e85350bba)))) (q (q (q (w 0x227e3fa82d10ee5 0x13c34f871d0d2d 0x154c41948a180d2 0x2c41f3840e9067) (w 0x22961f184289147 0xe3a453c4491059 0x14d2454c4a30936 0x129c32d48ab836e)) (q (w 0x22be25584da915b 0x22c609c80a101dd 0x22ce28085610a7d 0xc9a45ac3e3085d) (w 0x128420748b785de 0x17ec20085269173 0x22f638f86ea9177 0x22fe034837b0d42))) (q (q (w 0x462460c2f90cbd 0xac43c64119827a 0x226c3c848c3855e 0x231612c85c29137) (w 0x1b3635a87150d99 0x231e3f9872d0035 0x6a464c3e70145 0x20e403c48cb8162)) (q (w 0x207400d48cd8e72 0xac415987c2903b 0x1b2e38f86ca919f 0x10b2359c71f0d65) (w 0xf5c1fe48d18c46 0x104246ac43b11a7 0x180c2fd85051196 0x235e1f2840e9197))))) (q (q (q (q (w 0x1e2126c24d00f1 0x19ca46cc229026e 0x146246dc30f0c4a 0x194246ec4f70a96) (w 0x162432748df8c6a 0xb22471c62f11c3 0x16c403c48e58c8a 0x23a6280852091cf)) (q (w 0x23ae188831300f1 0x1952476c5fb081d 0x12ac32f48ef8b12 0x23ce17c881891e3) (w 0x23d626086230ce9 0x23de18b831900f1 0x23e613182e30585 0x148a47dc6eb06f5))) (q (q (w 0xb5c3a148fd8a0a 0x24062ec865091ff 0x240e30c82f90525 0x24162e985d90cbd) (w 0x198633185cd0cc1 0x193a331c3d70839 0x13dc28b49078c5e 0x1a24374837a9213)) (q (w 0x97412880788d13 0x14f42fa867284a3 0x16b40e4853e9217 0x243e05e8410921b) (w 0x24462c785030a41 0x148a489c24f00f1 0x51419449158332 0x16a4283853c922f)))) (q (q (q (w 0x68c1a785269233 0xd3420541a38c06 0x1a9438a86d89237 0x247e0348305123b) (w 0x24860db855503bd 0x248e28b85d50c9d 0x245244bc61d112d 0x40248ac5010ac2)) (q (w 0x46a492c04908ba 0x6dc29b49278272 0x6cc17a82909253 0xdec34886ee9257) (w 0x78a377c6fd0d23 0xd3429446fd831a 0x24be2b08522925b 0x114c498c0490209))) (q (q (w 0xffe19e83fe88a7 0xffa469c33d11a5 0x28449343ff8896 0x24ce0d681dc924f) (w 0x145249ac0e7085d 0x1bb41bd493789ee 0x98c17188968ddb 0x24ee2af85229273)) (q (w 0xa4249ec3d707f5 0x28a49fc26305c6 0x8fc196494181c6 0x251627b85329287) (w 0x14da350c6a100d1 0x187c149494786ae 0x6b40f0494981a6 0x24de19e89369297)))))) (q (q (q (q (q (w 0x253606780cb0d1d 0xfea4a7c5d707f5 0x13fc44149518922 0x17a420a495389fa) (w 0xf1c1b6440d881a 0x25562f8840a882b 0x11a2379c6f306f5 0x255e209840d07c6)) (q (w 0x256631085090c01 0x256e31085ad0a79 0x1b8234cc71b0d31 0x1a1c00346e18e36) (w 0x18bc32f46878e3a 0xf74254841a92bb 0x7ce0f981828953 0x1e20ffc57b03fd))) (q (q (w 0x14044ad457b8e5a 0x2586317865092bf 0x14924b1c3d7083d 0xfe2292c52b0bce) (w 0x2596328852b8bae 0x259e1df83b90b91 0x19da4b4c8df0f15 0x1e233bc6790bda)) (q (w 0x93233cc31b063a 0x20cc3c8424d84ae 0x15742a8879e84af 0x17dc338425784ae) (w 0x19dc17088969067 0xef43f187951092 0xc2c03c496b877e 0x32420e430b861a)))) (q (q (q (w 0x11ec23c8428861b 0x25b6244896088f7 0xfe24b7c0e30859 0x1e0a4b8c3d70876) (w 0x22a43b6497385b2 0x16642e347f38fe6 0x184430987e69153 0x113422a875c92eb)) (q (w 0x242e2d6890a92ef 0x107a20cc4190a6d 0x1c543524979851a 0xc0c48e80688d4b) (w 0x10ac2f88430923b 0x10c62d986728857 0x25ee2cb819f0a49 0x25f634f871d0d71))) (q (q (w 0x1a20aac06902aa 0x16b42e1497d92fa 0x165c292497f8cfe 0x260e18486769303) (w 0x171a4c2c8df0fe1 0x19ca4c3c3a3075a 0x17dc2be49898b56 0x122446f498b8bf6)) (q (w 0x15ee3fc857a931b 0xa7a4c7c0e70855 0xdc01c87410c4a 0x10ec22a875a9323) (w 0x1b4c38a86bc9327 0x1bac38f87108d7b 0x237a369c37b0b4a 0x42c16346eb8922))))) (q (q (q (q (w 0x95412580788e2b 0x1c74385858c8497 0x1932374c37b0dd2 0x177428b470b8c5e) (w 0x265e2fa853e932b 0x23624ccc5050305 0xcf428d48d98116 0x267619e83689337)) (q (w 0x77a4cfc4910c99 0x1a2c00349a1836e 0xdec45e8700800f 0x22f606982948d17) (w 0x268e31286450cf5 0x1df2352c6a500d1 0x34c20e49a58d06 0x130427649a787ae))) (q (q (w 0x253e4a786509353 0x22c24d5c4f70a69 0x8bc0ff48b1806e 0x15601a805483ff) (w 0x16d21b0c33306c1 0xccc1af45b5877e 0x132e1de84ca86bf 0x1432267c3bd099d)) (q (w 0xcc41a9450d866e 0xfbe19a83ee86a7 0x742266c3bd0999 0xe40e941d18072) (w 0x75601c81d483a7 0x3ba0ebc22d03ad 0xdc07940ef806e 0x3c601b80f081e7)))) (q (q (q (w 0x15a1e9c3b907a5 0xd40294057806a 0xd46198835080a7 0x224a4d1c3151345) (w 0xec41e548938c0a 0x12de1da84b68797 0x12e225ac3b50969 0xedc2d244b9876a)) (q (w 0xf261d883c88b4b 0x240a2d3c3b70b4d 0x152c484490384c6 0x1fce3fc87f29213) (w 0x222a4d3c43d134d 0xcdc465488b8a9e 0x24f621d893c9197 0x21ca369c3b70da5))) (q (q (w 0x1a8c03448738c3e 0x1a7e34f80688d47 0xdea034c6a700d1 0x1be41f0437b8de2) (w 0x1a7e38e869e87c3 0x23ea003c71f000d 0x1c6c37246a78e3e 0x1aae38d86aa8dcb)) (q (w 0x1b12356c71b0d59 0x1c6c1f046c58e36 0x1a6383806887c3 0x1a721bdc70706f5) (w 0x1b74358469d8dba 0x1ade36e86b68d63 0x1b2235fc6dd0d7d 0x1b7436746c98dba))))))) (q (q (q (q (q (q (w 0xcde19b801a8d9f 0x6a198c3310035 0xcd400d437f86fe 0xcce199801a866b) (w 0x6a1c4c3890035 0x1eac00d46dd9036 0x1be63c7801a8de3 0x6a383c8250035)) (q (w 0x1dc400d471b9046 0x1c7e40f801a8e3b 0x6a3b8c7c50035 0x1f7400d478f900e) (w 0x1d463a8801a8f57 0xe3a00dc8210035 0x3c1c74017802e 0x6600c838e801f))) (q (q (w 0xd621c7c731071d 0xecc1ad43598766 0xd761d9835c86b7 0xd7a1b0c3bb06c1) (w 0xe40eb435f8776 0xcce01d833283af 0xe3a36ec7350db9 0x1c9c378438f8e6e)) (q (w 0x1be639286f88de3 0x1c6a383c7410e0d 0x1c8c38e471b8e7e 0x1c7e39d871e8e3b) (w 0x1dc2391c7391039 0x1cbc3c747318e52 0x1ce639587aa8e6f 0x6a3a8c7210ea1)))) (q (q (q (w 0x187c4d3401b8e7a 0x1dc619884128e7b 0xe223c7c0170e45 0x17bc2a24117822e) (w 0x17fc20945418a82 0x180c29445458bd6 0x1f1627d85e08f57 0x1f761d683a90825)) (q (w 0xe22403c0b11281 0x239240dc27d04f6 0x180240ec275062a 0xd8240fc6030a06) (w 0x2086215842d0c4e 0x208e22d84570ea5 0x208c3ae845d105d 0x111422e875a904b))) (q (q (w 0x2394453875291cb 0x1d8c22e8834914f 0x23ee324848691cb 0x21bc42c84490eb9) (w 0x20a422b88409283 0x23b62f388ec934f 0x20c384c6950e11 0x1944094846d096a)) (q (w 0x18bc4ae8329064e 0xf4433e84f2935b 0x17942fb840e935f 0x4e405080f29363) (w 0x18842d9853c81e7 0x26d630c82909367 0xd424dbc18f03c5 0x26e629385230752))))) (q (q (q (q (w 0x26ee1d986a906b9 0x26f60d7818703bd 0x19d24dfc1af1299 0x6cc4df49c1894e) (w 0x1e3e00c878e937f 0x270e00c80170e39 0x271600c8017118d 0x1bc24e3c23f064d)) (q (w 0x16924e4c0170032 0x7b24e5c0690e2e 0x1cda366c10b0d9a 0x273600c8017001e) (w 0x6400b800f0e61 0x27461ed83fa939f 0x5da4e4c00f1391 0x4124e9c1e909fe))) (q (q (w 0x27124eac043029e 0x1b941ad49c5801e 0x23c24ecc6a313af 0xcf428c48f18c2e) (w 0x3c00b873893b7 0x1df24eec7e30032 0x1f2c4e749df82a2 0x18ec17488f0939f)) (q (w 0xf2434486f493c3 0xbc417986a293c7 0x270e00789c293cb 0xa7a4e6c80d1399) (w 0x1e3a4f3c1ad0192 0xbf432f478f801e 0xf6424583fa93d3 0x6400b86f88917)))) (q (q (q (w 0xba432f49eb801e 0x27be2cf853e93db 0x196a4f5c79513d5 0x5624f8c3b7076a) (w 0x4a432f49f392fa 0x4c44f449f5824e 0x11b41fd49e98c76 0x27a407f49f787b2)) (q (w 0x12d24f4c63b13ea 0xb9419349f98e02 0x37c08049fb847a 0x1abc1a48001007e) (w 0x634f86a50dbe 0x51c4fec2e70651 0x197c4fb84b493ff 0x70c31d82f91292))) (q (q (w 0xff24fbc6c30e02 0x78a500c3fb0732 0x1372501c03f004e 0xd22502c3b1076a) (w 0x1a4c36f82690f8a 0x1802503c6f30d12 0x412504c335066e 0xf2426f4a0b807e)) (q (w 0x283e27f8536941b 0x271a508c04903bd 0x7c0f04a1385d2 0x534082401f83ba) (w 0x4bc07f4a158086 0x28660c48516942f 0x198a50dc1510659 0xf3427746638c22)))))) (q (q (q (q (q (w 0x25dc4d48992943b 0x20e43c74993886a 0x287e04d82c68f1f 0x14ca510c2f70525) (w 0x279c0f04a238c1e 0x289e0e181e0944b 0x28324f4c60d13d1 0xfde1a1833d07ee)) (q (w 0x5be0f1816f03c1 0x51c1944a0d8d1a 0x18fc50086f29453 0x78a31fc5d70c7a) (w 0x19da515c03f0322 0x28b6260888f0cf2 0x834105839f00b1 0x14a21cfc18703d2))) (q (q (w 0x5343514a2f8a0a 0x65636081949463 0x1b0614889bf0525 0x26fe0c381af03b9) (w 0x1a3437ec03f0df9 0xfa43004a33937e 0x28de42188be946b 0x286251cc7af117d)) (q (w 0x280c1a44a1989f6 0x28f613987389477 0x28fe1d883b509b1 0x5ba520c04906d9) (w 0xbd445f4a4381fa 0x10c01f86c105ee 0x4ae09582c28d83 0xf6c36080df025e)))) (q (q (q (w 0xff446a85df0ba2 0x1a2435886df0692 0x1ac601f84550de6 0x1b0616b82d50ecd) (w 0x20aa377c6ef092d 0x1241b54a4588ba 0x5240678102948f 0x1834174865c9493)) (q (w 0x1241e5836c9497 0x1a7c00089bb0dea 0x183c16083fd05ce 0x174c2e886110c26) (w 0x1eda000c455142a 0x1e0a2e8c77d05b6 0x174433e87bd05b6 0x18d42c2856b1496))) (q (q (w 0x292c33e884a9377 0xcb250ac3b7107e 0x293e1228a4d829a 0x26ec4ff8a15117e) (w 0x1944248839d091e 0x26ee31a89fb0c9e 0xf5c46a80cd140d 0x41432f803f096a)) (q (w 0x56417d845301fe 0x11544f4860d117e 0x1a9c38086f30d7e 0x178427b89f685f7) (w 0x28ac346826b07b6 0x13640a484b8896b 0x1bdc38083c909be 0x24f44ea83ff0d4e))))) (q (q (q (q (w 0xfe21e4c4550916 0x20c08243ff87b2 0x27de16d87a88917 0x9ac50f4a078b0a) (w 0x81c0c68693142b 0x7840f184b50b1a 0x414080808302de 0x27a417d80610086)) (q (w 0x1a9c379860d08aa 0xbee1bd870d0dda 0xb1c160812d0215 0x1a4c13485e102ea) (w 0xbec05380a907ea 0x183450386f30d6e 0x1dbc409867d1032 0x1944248839d091e))) (q (q (w 0x18d44dd880b0c9e 0xbee36a824882eb 0x26921fac2f90cb9 0x5d4328849105ae) (w 0xb6c3bc41758c6a 0x1614386c7b3096b 0x25724d2c6350c9e 0x281e30689e985d2)) (q (w 0x11b4428867d10ae 0xe744d286f3091a 0x293c32786510d2a 0x18d440789fb13fe) (w 0xb5c3bc49a5906e 0x5d60ba89a5143f 0x292c4d2c56b117d 0x1f5c4fd89ff149e)))) (q (q (q (w 0x1f44341867d0f86 0x1f24248839d091e 0x1f3431a864f0ca2 0x91445f417582ea) (w 0xca4193856b13ea 0x1d8c30682e91496 0xe74247875d0cfa 0x27ec32786510922)) (q (w 0x28ae3a787550c6a 0x1d8c528c49112c1 0x28ac341867f0eba 0x1a820bac1750eb2) (w 0x19f43ff4a2b8d96 0x241c32a88050922 0xc9a529c1750ff6 0xca252ac23d05e2))) (q (q (w 0x295445f814705e6 0x123c3ff867d100a 0x295e52787f70922 0x1bdc0a883f70791) (w 0x18cc33e86a70ffe 0x25843288965100a 0x1fdc2c0858714ae 0x1e9a1e4c455149e)) (q (w 0x8fc50d43f78b0a 0x19f437487ff0def 0x201431886330736 0x29664b0865112ca) (w 0x1db452b82db07ed 0x294c1e48a59073a 0x1fec22a87f70fe2 0x7821e4c1750e9a)))))))) (q (q (q (q (q (q (q (w 0x294440243f7851a 0xf24341867f0ffe 0x5d43e081750ff6 0x177c1ed871482eb) (w 0xb1419281048793 0x1a34085803f1406 0xff42f0826904d6 0x1a8c35286b50792)) (q (w 0xb1a000c4550002 0x2a4346810b04d2 0x160435a8001014e 0x1a8c352856d0ade) (w 0x18d43d78a390003 0xf2624a848f0922 0x1dd4000c001117d 0x27ec4ff83c905b6))) (q (q (w 0x123c2488635149e 0x13ec34643c9892a 0x27dc3b744fb8dda 0x212a1e4c87d0792) (w 0x292a529c3b71496 0xda44134a4b8ad6 0x2966294833914af 0x13d42808a23108d)) (q (w 0x2962511c3b70766 0x288c14083b30762 0x27fc51b8605117e 0x288e22a8a4f13f6) (w 0x41407f84530d61 0xe7c34646b188aa 0x8e435880a70152 0x1a74376869502b2)))) (q (q (q (w 0x1a4a35fc6f30d7e 0xb0c01f81e904d6 0x49c0918101058a 0x1bcc22a86b1024a) (w 0xb1c09682c0946f 0x2a4346826903d2 0x4b63768a37014e 0x29c163809b0201)) (q (w 0x81c0c6869304d6 0x10c120816f03c6 0x202c379812d0d7e 0xf242c485851446) (w 0x18d4248848f092a 0x7a643e857f08aa 0xf262d586410ce1 0x7a631a81e90ca1))) (q (q (w 0x14da0cac6870329 0x49422946878bb6 0x33c5104a23924a 0x98c4954a2184c6) (w 0x28de2d085329257 0x1b4a52cc4f90a29 0x288c1a44a5b8436 0x1ac435d86df02b2)) (q (w 0x402511c6a70d12 0x288c01f8159024a 0x115435386bb0d62 0x297609182c29447) (w 0xff40ac85df024e 0x1a9c3588a230d76 0x694294415988aa 0x88c10d81dc9447))))) (q (q (q (q (w 0x21f42c486c094bf 0x9ac1ed85e094c3 0x63450a868c94c7 0x5bc0f18101040e) (w 0x1ac40ac80830086 0x1dd20acc4550dda 0x16140ac86b185ae 0x124424784950d82)) (q (w 0x298443e83230c6a 0x1afa50ac6350ca2 0x904506412d825a 0x4b6376812d0086) (w 0x125436085850d62 0xc8c31a8491091e 0x285432880a9014e 0x18d40f4887d14c2))) (q (q (w 0x1ac613487c483d3 0x2ce06080b30e45 0x3ec060c20703c5 0x1afe135809f058e) (w 0x3021cfc39f000d 0x9ac35f82c701fa 0x11bc23986fd073e 0x161411f88bf065a)) (q (w 0x19441ce86a10e1a 0x1a7c34d86350c9e 0x27fc41b8a4f13f6 0x7a450f81e9101e) (w 0xb9c52e83288183 0x28b407688e683d3 0xa7c06486630eb6 0x1d5c390826d0c4a)))) (q (q (q (w 0xe7c171874a873f 0x7843b184b7035a 0xc9c03e82e105d2 0x22fc03d8245065a) (w 0x1a9c380875d13f6 0x48c162439f8eaa 0x271c194826903da 0x1b3c1cf82e703d2)) (q (w 0x48e4fd87550de6 0x48c2c282db0e8d 0x123c24887430c9e 0x1d3c31a8651092a) (w 0x18344f641238eb2 0x264c2768763094e 0x12443ae8123086a 0x1d6431a874f0ca2))) (q (q (w 0x3060ba80c111fe 0x293c4fd89ff0001 0x1f0c248848f092a 0x18d4328864f0f92) (w 0x2a409640018f9a 0x16242c28159014e 0x125424784910c9e 0x1e8a091c6350ca2)) (q (w 0x1da4091812d85b2 0x30400083230f92 0x3043a480c10f9a 0x306253895c8003) (w 0xff2091c2670bc1 0x61c51d869307b6 0x7840ee804901fa 0x51c36f88bf0442)))))) (q (q (q (q (q (w 0xc9c37e86890de6 0x8fc2c28589065a 0x12543b682db0f4e 0x1fdc328864f091e) (w 0x1fec22a87f1149e 0x83a07ec0010e9a 0x51c02c88bf043e 0x8fc19683270dfa)) (q (w 0x290c19641598f4e 0x5620bac7a7047e 0x1db434482db0d36 0x293c3fb8655092a) (w 0x1a4c16d817482b3 0x9405386f30eda 0x192c4b283fb0736 0x175c318863302b2))) (q (q (w 0x11543fb87f101fa 0x3f6000874d0ff6 0x3f40acc2d70ed9 0x600087c10002) (w 0x194207ec5011125 0x20fc45f41758922 0xf44113825e858b 0x16b429f85c10b86)) (q (w 0x1574404439f8a02 0x1edc2c282c48d27 0xe7e310839e858b 0x211c34dc585117d) (w 0x27fc162839f0f76 0x20c43498a4f13f6 0x154c2ae85590a92 0x292c3de42c58afe)))) (q (q (q (w 0x27fc529869b1472 0x202431a8a4f13f6 0x19da162c55d058a 0x1574418439f85c2) (w 0x14043c046938ab2 0x202234dc2db1126 0x123c16246bf9376 0x1afc3278651073a)) (q (w 0x1bac31a86930d36 0x42a4855d0aa6 0x1a6e16b8772858b 0x1d4c000855d058a) (w 0x157441580010aba 0x17a429042c58002 0xb142ae87c68d7f 0x42ae87f50002))) (q (q (w 0x107407b84da8003 0xf5c30b84ab12a2 0x15c42f042c58922 0x4b609687688ae3) (w 0x1bca367c48f0ca1 0xb0c2b7810b0d6e 0xb0c04d856f8582 0x1c3628288928dbf)) (q (w 0x1f1628a85db07f1 0x196a444c5891111 0x197a473c6170956 0x18bc4a8c2ef0c32) (w 0x179c2fd84109327 0x283626088a49377 0x95612a83cf1151 0x225a1e7c61d1251))))) (q (q (q (q (w 0xf3e2aa83cf0bba 0x9961328267000d 0x33606880cd0d1d 0x22a613b82790661) (w 0x220a494c1fb0305 0x197250ac3dd07be 0xbc1a94a2d8bb2 0x290e2058a3b881e)) (q (w 0x292e25080bb081d 0x14cc0da86a906b1 0x96c48946a98a6a 0x1c371835884b7) (w 0x8c411986729227 0x294e0a583288463 0x18d43ec4a5d85da 0x29962ff840e94c3))) (q (q (w 0x299e06484a71041 0xf3a534c5010a85 0x54419543cf86ae 0x29b61ab853294d7) (w 0x16d2537c03106a1 0x8ae2e585c10456 0x110c4a485df0839 0x141c3004a7181a6)) (q (w 0x29d62ed853294e7 0x22fa53bc0c90855 0xf8c2054a798c72 0x29f61eb841a94f7) (w 0x103a53cc63714f1 0x29bc2904a7f817e 0x18a40e6829e94df 0x12243284a8184ee)))) (q (q (q (w 0x36635680d89507 0x2a1617882f3117d 0x1452543c357083d 0x54c1964a898baa) (w 0x54c45f4a8b848a 0xcb452e82eb151b 0x12343764a8f864e 0x1944327839d1523)) (q (w 0x2a5631986509527 0x2a545474a97891a 0x2a661c988be952b 0x22e21fbc3f70205) (w 0xd5c4b148b9818a 0x220a54dc61d01a6 0x107a54ec5810312 0x9943504a9f8bbe))) (q (q (w 0x113c24884da9543 0x9c413988c6889f 0x3bc09f86749547 0x10a421585f707d6) (w 0x177c14a4aa58982 0x34c2238357083e 0x6bc3474aa78c3a 0x124c35341af8366)) (q (w 0x1c0425b468f891a 0x22fc2c582469553 0x194432a86310c66 0x193a555c69f0da2) (w 0x91c556c6310b0a 0x2aac24684930de6 0xbb434a869f0da2 0x94c2e146d185d6))))))) (q (q (q (q (q (q (w 0x5660ac87f09557 0x14e2557c3570835 0x1a1c20d4ab1836e 0x20403e84dc9567) (w 0x19c40a186728103 0x2a3a55ac5ad0c42 0x2a5255bc48d0926 0x194432a86310b16)) (q (w 0x19c254acaad156e 0x193a55bc4c10cfa 0x157c4af4a899512 0x16a4283853e92bf) (w 0x3f62af80fc9573 0x2aee10d82170a69 0x1a8a55ec6c50d45 0x137c26d80870266))) (q (q (w 0x5042654abf8432 0x2b06177895c8283 0x39c31584611169 0x13ee27c84fa9587) (w 0x2b161fe85db0a29 0x2b1e31885810c9d 0x10cc214846301dd 0xccc38f84c10c46)) (q (w 0xe3c00b8019066a 0xdc311888681df 0x2b261c4871f0666 0xefc31188330865) (w 0x28d2419c3bb077a 0x41251ac6430c46 0x270a565c04908b2 0x9dc19947778eee)))) (q (q (q (w 0x12f432186749387 0x4e609c80f0959b 0x19c2567c1511595 0x197a568c3bf077a) (w 0x16c433944af895e 0x2dc1984ad38622 0x197256ac40f0816 0x2b5e30a82f10b46)) (q (w 0x107a050c0a10271 0x50c26541398d0e 0x121a265c6730ce2 0xfbc30046878936) (w 0x2b6e317865a95b3 0x12ac47885d70835 0xcec1a0888295bb 0x2b861e3836e95bf))) (q (q (w 0x251a571cac71525 0x137a4a3c54d09ee 0x10ca572c3c702a6 0x15da573c3eb01d6) (w 0xec1af41eb83d6 0x15de19c836886bf 0x1cc2534c56114d1 0x1cc2574c0c3016a)) (q (w 0xff2575c27704f2 0x18a45344aed867a 0x178c2914a698392 0x29d420f45ef8bde) (w 0x17c42f18a4a94eb 0x6400b87069497 0x127c00c4aef909a 0x6dc5534af18932))))) (q (q (q (q (w 0x2bd62eb864e95e7 0x276e27b854d13b5 0x2a86021803f1541 0x2bbe426800f15dd) (w 0x2a8a1b0c03b06c1 0x1fe44e24aa384de 0x27263d889c8938b 0x2ca4d9c5071365)) (q (w 0x1b0409640b3818a 0x2b9e3158ae6825b 0x201a525c4651495 0x10ec331480787d6) (w 0x24a613d89288cc7 0x24d249dc5011275 0x188c55b49358c56 0x2b4e33f8ad2956f))) (q (q (w 0x274a2a6c54d126d 0x18cc367426984d2 0x242e310890a8d9f 0x22fa49bc4391535) (w 0x181c56a49d38eea 0x29d630d8a749537 0x29c256ac6170cb5 0x187c4384a718c3e)) (q (w 0x2b7630b8adc90e3 0x2afa162c4370589 0xefc2a04abf940a 0x190c4e24af78776) (w 0x24a257cc6450c82 0x26ec29049298a16 0x17ec35f4afb8c06 0x44e08988fa8d7f)))) (q (q (q (w 0x7dc2c885a90af9 0x27be0d689ee95fb 0x7ca2adc55b136d 0x65e13d8509032e) (w 0x55a0f9c905112d 0x124081497d92fa 0x161c24688be936f 0x18bc56389070ca2)) (q (w 0x2c06249865495ff 0x153c4444b038b0e 0x1a9435780de960b 0x1abe1f5896e81bf) (w 0x1eaa4b7c58f0a45 0x19044c44b078b1e 0x2c2603487169313 0x2c2e32f82250cb5))) (q (q (w 0x2b1251ec2711479 0x155c562c33d08a2 0x2c3e2bf8906961b 0x170a588c3610865) (w 0x15121d2c5c9074a 0x29c4e84b13869e 0x26d617c89b493a3 0x193a58ac0470829)) (q (w 0x166c00c4b178b9a 0x18bc4784b198b26 0x66c2cd892c9637 0x65e0e28196925b) (w 0x7162ee85cf0521 0xa3e14b85d3051d 0x213214bc4910ca9 0x98c4da45cf920e)))))) (q (q (q (q (q (w 0x20e42288828936b 0x99c0658294963b 0xef41df8982963f 0x2c8633f85ce9307) (w 0x9644b34b238afe 0xb841934b258aca 0x2ca62b18af6964f 0x2132568c62515a1)) (q (w 0xc9c48382e10cee 0x8dc595c3bd077e 0x2c944b3880d165b 0x1a82597c5650afe) (w 0x2a54353823b0486 0x20f43f188730926 0x188c312884110da 0x2ab442686330cfa))) (q (q (w 0xebc32a89070c9e 0x2032436cb2f0afe 0x21b6597886d1646 0x2c862bf8b211649) (w 0x2c8e42088910ead 0xb841718af90cf5 0x241c426867d1646 0xefc15182b10fc6)) (q (w 0x2c8e2bf83bd06fa 0x1f2c5918b2d12cd 0x203443685650afe 0xe1c1be859d1642) (w 0x90c45f486d8f62 0x21b643687949643 0x20e4591c62b1149 0x268c4264b25907a)))) (q (q (q (w 0xefc31a862f138a 0xe141c383bd06fa 0x271416987769347 0xdf43278635165b) (w 0x15fc597c385070e 0x22da436c86d1663 0x98c4b54b33847e 0x19dc3fc830f0fc6)) (q (w 0x21344af867f1306 0xeec1de83bf120e 0x2a543f14b3583b2 0x19f4420864f1346) (w 0x259c2e7823f075e 0x1ec459a880d04be 0x15fc03b80710b2e 0x2bda2e7c86d03b2))) (q (q (w 0x8fc48488491266 0x15642bf87b1031e 0x15fc597880d108a 0x26d2499c86d0b9e) (w 0xb543e54967836e 0xdf42e789330b3a 0x98c3fc42d5870e 0x173e3f1898312d6)) (q (w 0xdf43fcc2db0eed 0x1f2c499c385070e 0x260e3118aa492d7 0x156a552c0c90865) (w 0x80c2ce4af78092 0x2cbe1c3837d0b3b 0x20cc2fa829d0a8d 0x1f8c41e867715a2))))) (q (q (q (q (w 0x184c308884d1092 0xefc305860d0c1e 0x1ec214ec3bb077a 0x2caa419cb31165e) (w 0x268c2e74ad1847e 0x2034483864f109a 0x165c2af87b115a2 0x76416a85bf1066)) (q (w 0x1dda16ac57f10da 0xe141c3837d05ae 0x115459245cf8f96 0xeec1de84350892) (w 0x173e2e7880c9067 0xa42436c5891211 0x52c57f4ad184c6 0xebc1968a5502a6))) (q (q (w 0x238c3d882530f2a 0x1fe412f4b25846e 0xdf459288450aca 0xe1403b8071070e) (w 0x6dc14747f98646 0x1a143fc85c6964b 0xb541dc83bf0cae 0x1fe626885cf0646)) (q (w 0x1624595c2db0f61 0xdf44d1864f0eee 0x2592597c385070e 0x2a3a598c491067a) (w 0x161c31988bf1576 0xebc32a865115ca 0x2cd652e8ac709ee 0x14cc26e83570971)))) (q (q (q (w 0x1a542d38153010e 0x1a9c55d87010e22 0x12342498a8f0de6 0xebc5638a5d166a) (w 0x183c59787e309ee 0x21144248829134e 0x13442a485650ac6 0x2cbe0a98694934f)) (q (w 0x2cd64e282d10eed 0xe141c3837d05c6 0x8fc5958776966f 0xdf459b83271657) (w 0x269c3ca8385070e 0x2cde2e787e30ff2 0xa943d886f70ead 0xe1c1be877705b6))) (q (q (w 0x269c3ca8b37070a 0x2c9a3fcc5cf0ff2 0x19f42e38677046e 0xb541dc83bd077e) (w 0x2c9e0a284ee934f 0xdf419382e91669 0x21345958385070e 0xe141c3837d134e)) (q (w 0x19f44264b2b9082 0x1ec214ec60d053a 0x159442288e11266 0x173c4d18b2b0f2a) (w 0x20c45f47958ff2 0x86c1ce846d13ea 0x241c4b083290ad6 0xbbc45b865f0cba))))))))) (q (q (q (q (q (q (q (q (w 0xebc4d3884d0c5e 0x213433e8676908b 0xef41df82e105de 0x1e5442287e29267) (w 0x173c3fc8841053a 0xef422f8b228b9f 0x173c3e543bb8776 0x1e560da81e08b9f)) (q (w 0x1f2a3fcc5d50a69 0xebc54a47cb854a 0x21163d88841046e 0x2114197c32f1019) (w 0x17143e587e312d6 0xee416a85cf0b82 0x22dc3f147cb877e 0x20a4222883d0776))) (q (q (w 0x1a0c40685c5046e 0xb542e0867d109a 0x211658e83bf0772 0xcb4244814509d5) (w 0x8dc1dc83bd12c2 0x2ca21dec84d101a 0x15441b6496b8392 0x2144b5884906ae)) (q (w 0xbc43f188bf00fa 0x27d419388b7155a 0x25841968495091e 0x94c3d8862f075e) (w 0xee416a85c5046e 0x21264148839077e 0xdf419382e91659 0xdf611b8385070e)))) (q (q (q (w 0x1dc12f867d109a 0x1a0c40680710b8a 0xefc1dc82d50b82 0x1194231883d1092) (w 0x20344268845077a 0x1f2c341829d0cfa 0xb542e785c10b8a 0x1692038c3bf0772)) (q (w 0x20a432d841b06ae 0xde4237846d107a 0x134441c84970776 0x1a0c1be880c80ef) (w 0x17142e0867d109a 0xb541dc83bf0b9e 0x1f8c499832686fb 0x1c6403b43859066))) (q (q (w 0x22fc34a848f0dfe 0x2ab417887e30b16 0x51c19388b7120e 0xe144b0832d029a) (w 0x2134317837d0f62 0x1a0c14e867d101a 0x17042e28237075e 0xefc1dc82d50b9e)) (q (w 0x286a03bc0710eae 0x21043ab832f046e 0x173c2e085c500ee 0x1c41df83b905aa) (w 0x1de064842080e3 0x2c9a14ec46d0ca1 0x5f40e842d58912 0xf8c05f8410865f))))) (q (q (q (q (w 0xe1655e81c286fb 0x146a1c3c0d5000d 0xd9429943af8672 0xeee37283588773) (w 0x29d21dec2e3064d 0xe5426e43bf81a6 0xfa408945cf89b6 0x191c57e47578936)) (q (w 0x11fc30047b18a0e 0x102c017840e88ff 0x191413d8958805f 0x1f8e03888768f97) (w 0x94203cc07100f1 0x1c4125425180e2 0x203603888ea8497 0x19e2414c07111ed))) (q (q (w 0x1c446c467980e2 0xc2e038830a9067 0x5a00cc0710031 0x1c4007401780e2) (w 0x96e038825a801f 0x2bc2077c07101dd 0x1c458c483980e2 0x1c6038824c907b)) (q (w 0x93626f846d0971 0x12e63bd861b0f01 0x213a420c5ad0a7d 0x5e40e848458c36) (w 0x218c30e87e89093 0x21de0978102909b 0x10ba46cc5b100f1 0x1802475c0370076)))) (q (q (q (w 0x40a47bc64504ea 0x22c12f49338192 0x97e2d68ab68117 0x25661a6859b0a49) (w 0x236a4b5c5050c01 0xcc246dc67f0b5a 0xd341c780170032 0x3c0d549a3869e)) (q (w 0x2a561f48486934f 0x3c00b83331149 0x20e624f845f1072 0x149a4e1c2791385) (w 0x9d414f4abd9346 0xe641b44af1862a 0x2c66320881e95fb 0x2176307861110b9))) (q (q (w 0x2c762d985070a8d 0x15024cbc997156d 0x20e2591c5630b5a 0xd7c2a348398932) (w 0x265e2b18996964f 0x265a522c4551489 0x15ac52d49978b5a 0x206430c87da94b7)) (q (w 0x2cae25386769653 0x268a596c2e10b3e 0x7342a14b35903e 0x2ce632189a2966f) (w 0x23e2e0808f0b85 0x3ba59dc5cd02e9 0x39418f40ef801e 0x5c00c871a81cb)))))) (q (q (q (q (q (w 0x5c3a8471b801e 0x71e0e38078967b 0x2cfe32184c70ce1 0xdba555c5631555) (w 0x69c3d54b418782 0x131c33d41a7869e 0x132403c4b438c86 0x10c632084308993)) (q (w 0x243e301834f121d 0x2d1632086430031 0x2cf25a3c35d06d5 0x19d259ec00f0032) (w 0x142459b44c98992 0x4ae09586de8a13 0x1b7e58586d30cb5 0x1f5a59bca510f2d))) (q (q (w 0x27843e74b4994a2 0x1f043e684611697 0x2c2c45f4b4d8fae 0x13542c2814b02a6) (w 0x193c4a1848d0926 0x1e1c3d1862f12c2 0x2d3416987c90fae 0x15ac3694b499692)) (q (w 0x1dec473848d0926 0x11843178961120e 0x1d942968a550ef2 0x2d265a4878314a2) (w 0x29f24ecc3b313b1 0xbcc5294b4d8956 0x2d265a487d094a7 0x1f0a5a7c62f1615)))) (q (q (q (w 0x28ac0f64b499692 0xb0c16384f905ca 0xaac5a444f98bc2 0x2d26317865c9457) (w 0x17445a8ca130ffd 0x29444074b5385a2 0x2d5e528877896ab 0x1ed2515c2a51455)) (q (w 0x9144f14b59938e 0x2d6e19585cf09ba 0x1b4a5aec2430659 0x2d6c11e8b5f86ae) (w 0xcae1d9832b0b9e 0x1e042e7c3570ee5 0x2d8603e897c96b7 0x239c297c52f0bc1))) (q (q (w 0x2ab4546894296c7 0x2d961128538951b 0x11845b3ca510f99 0xf7c06c89e496d3) (w 0xd5c20d8b150842 0x12ac58d82f30f8e 0x1e1c2a98b690f9e 0x3d43e487d70faa)) (q (w 0x3665158435050a 0xc9c194824512f9 0x1f0c06c87d093cb 0x28ae26a832881b3) (w 0x1ed206cc2a501b1 0xb443b24b6985b6 0xb445a84b6b8f16 0x2d4e5a9877c96a3))))) (q (q (q (q (w 0x20125b6c2d10edd 0x2d2c3e04b6f85a2 0x1dc619a87709697 0x10825b8c35706d5) (w 0x1dea5adc77b16b6 0xaac06c4b7385a2 0x1c36181bc81b3 0x20c11d897c96eb)) (q (w 0x169a5bbc329064e 0x270c49a4b798e22 0xd8445a49358bfe 0x2dee04384dc9387) (w 0x168445f8153065a 0x123456b8adb14a6 0x12ac22089610926 0x18ac4e14b7d8c5e))) (q (q (w 0x2df43e749c38a5a 0x1f2406c89c316fb 0x270e1528a510f9a 0x1f244e180e716f9) (w 0x2ec3b449c3854a 0xa943e14b7d8f9a 0x13dc58249c39386 0x2dfe15287d0960b)) (q (w 0x1f445c0c2d10ef9 0x270e4e18b7e9707 0x2e16246839d1519 0x2a345c3c2d30f45) (w 0x241c4b0848d073a 0x2a363e48a5314aa 0x157458a8aff0efd 0x103c3b9860308ae)))) (q (q (q (w 0x22d41f1848906aa 0x1de45298a5512c2 0x1dec31480e714a2 0x36454687810eea) (w 0x2e144b049c39386 0xb4c3e487a3120e 0x18bc58d8b0b05e6 0x270e3b489c30956)) (q (w 0x274a546c2d10ef1 0x2ab4246849302a6 0xb3c3b389611286 0x270c5298a5505a2) (w 0x129c4f487c09387 0x29443e683e3085a 0x270c06c862b01ce 0x1e1c15289c31696))) (q (q (w 0xb844e340d9854a 0x3645288b7c9387 0x4bc20e40d9854a 0xa9406c87c293d3) (w 0x1ffa57fc7d101b3 0x2d4c57f4b4b85a2 0x36606c879b1026 0x36257fc96d081d)) (q (w 0x52c4fe40d98556 0x36415287d693fb 0x2d4e11b832c81b3 0x2ab4328868f0d41) (w 0x2df616d87a48d1f 0xba45c2c2d10fb1 0xba43ec4b8985de 0x29443f24b8b85de))))))) (q (q (q (q (q (q (w 0x2e3e16887f0971b 0xc9c11f8a510f65 0xd1428c4b9185b6 0x18dc1db89ca9727) (w 0x15024e5c9510cc2 0x2dea5cac59f035a 0x271c2e84b7b8106 0x2c940e28418972f)) (q (w 0x10660db855303e6 0x146a5ccc08512f9 0x2e445b34b9b873a 0x3641778b8c96cf) (w 0x2e7616887be9723 0x2cdc5aa8b9116cd 0xbbc5cb87d0966f 0x204c06c87e90f36))) (q (q (w 0xd4a59bcb3716cf 0x11843e74b918056 0x272c0a9832a972f 0x12ac4c941b38366) (w 0x272e3df8b970657 0x11843f389e11709 0x11844e38b68970b 0x6cc1484b6985de)) (q (w 0x241433086370c72 0x6ce43988f115ba 0x12ac17784350832 0x10664e58b8516d2) (w 0x10643c4832b0f31 0xcae59b846101b2 0xbe43f882d10f85 0x1f6c20cc8111636)))) (q (q (q (w 0x2cdc23080d90656 0x1edc16d87d08657 0x1e6c40982ef138e 0xcae06c832b0fd2) (w 0x52c597487396ae 0xcac439877c9397 0x12ac1e781b290e7 0x1d943bd877305de)) (q (w 0xcac06c84350ed6 0xcac3b7887308c2 0x2e320d9c32b0efa 0x1354560432b81b2) (w 0xcac17789610652 0xf3e0c88b928657 0x26aa195c32b16a9 0xd5453b4873836e))) (q (q (w 0x6dc2a98539113a 0x223613e888c9357 0xbbc4b08a2b12a1 0x181c57f4a2b8c5e) (w 0xf8c3df80bf14ef 0xcac0d980d91456 0x1c641e2869495bb 0x2c6a1e2c5a50da6)) (q (w 0x1f9c3df876b1712 0x1c6606c8add1456 0x2ec1f18a770f85 0x1f6c19581b30832) (w 0x197a0d9c0d90e32 0x6cc3b7432b94ce 0xd5c55941b38e32 0x2d9a20cc43f0aaa))))) (q (q (q (q (w 0x1ab406d41b38366 0x10fe0cf85ee81b7 0x1c661db83b50cc1 0x2512533c08709bd) (w 0x28ec53d49458a96 0x36451587be9477 0xac43e181b30562 0x4944be4a2b8366)) (q (w 0x86c4fa897c94ef 0x197445b83290106 0x18bc177883f01ea 0x28ac40980d90fd2) (w 0x11e02381ae9457 0x20140d7c2d10f05 0x2ab45908a8e9567 0xb4c3c14add94ba))) (q (q (w 0x8ec56e4aff8f7a 0x162c597ca8f1637 0x18cc40282cf0f7a 0x194432a86350c62) (w 0x3643f788651096 0x2cde51588190fae 0x20143de8b1b0779 0x1e0c42582d105b6)) (q (w 0x1f5c59b8493091a 0x219440c80d90fde 0x25dc3ac40d99456 0xe645cd497788b6) (w 0x2c6e28185229457 0x2cde1ec83db0215 0xf60d6803d03cd 0x1712590caad1641)))) (q (q (q (w 0x88429a4b558b3e 0x156e11f855a96af 0x19325b3c5870c99 0x15740f14b698b02) (w 0xb3c3a64b858092 0x165c2e54b898e8e 0x2a60548a0a971b 0x23f2505c02b06a1)) (q (w 0x27bc32e48fd833a 0xb6c3be49ef936a 0x2e5e0a686a09727 0x1ffa5cdc60510c1) (w 0x2c825c0c2e91702 0xc9c4ff8b9f8476 0x1ffc4b08495091e 0x1edc41f877d05a2))) (q (q (w 0x1d743e88b811726 0x2944191865701b2 0xf5c21c8aae9703 0x3a408780a29727) (w 0xca409489e4821f 0x1240f049e594aa 0x289e0b78a269743 0x25f2518c1471461)) (q (w 0xb3c3d24ba38252 0xedc1da8ad4974b 0x8dc2e14ad59076 0x10e621c88d2974f) (w 0x2d9a469c147172d 0x279c0814b67892a 0x27964f2865e93cf 0x1daa5c4cb890e91)))))) (q (q (q (q (q (w 0xb3c3b34b97973a 0x5345424b9d85a2 0x2c8443d4ba9865a 0xc9c19484b30436) (w 0x1254317895d0cba 0x26b243dc961091e 0x134443d83270436 0x21ee317865d1702)) (q (w 0x3b601b80ed00f1 0xcba4d6c26d1479 0xeac5c8422d845a 0x14263148508865f) (w 0x10c251ec6211639 0x189457844318c42 0x2c763118b3e95e3 0x23f2590c6231685))) (q (q (w 0x13444bb48fd8c0a 0x24b6282892c92ef 0x22ea47bc62511ed 0x186c4a348bb8c06) (w 0x2cfe30d8b92928f 0x265a087c279021d 0x185c5a649978c46 0x153e2a788728c2f)) (q (w 0x2cc2000c1d90001 0xec45cc444b8896 0x106630d841890e7 0x24b21e2c3b70789) (w 0x10dc30b492d8c06 0x153e30e854e886f 0x26aa30bc5571335 0x20c5d1461d8c3a)))) (q (q (q (w 0xa4a4cdc329064e 0x26ae09289f50bb2 0x2cc600780191411 0x28b630c8a2d1291) (w 0x2d0e31481c9053d 0x2e225a6c5870a29 0xb443a14b9185d2 0x1e9a5ccc74d1727)) (q (w 0xe742b74ba385b6 0x31c05b87509757 0x2ebe23688be975b 0x24a42be823303a9) (w 0x30c3a841d583f6 0x10402341fb816a 0x19244d1840a808f 0xcc2119c5f70c8e))) (q (q (w 0x148428489298062 0x2ec6280855f1276 0x2ece1a780bd0819 0xa3a4b7c50312dd) (w 0x2e560698a2d172a 0x2ed623683dd0835 0xcc25dbc3dd0839 0x2ee6205802f016a)) (q (w 0x25225ddc0c70e39 0xcac4814a9f953e 0x2ee4207432b8c76 0x27be30c89ee9773) (w 0x1e254fc0d3153d 0x13f4299487f90fe 0x19243004bbd8ad6 0x2f062ca8520977f))))) (q (q (q (q (w 0x2f0e34f86f50795 0x207a512ca250201 0x16143794bc58c8e 0xe743774bc78b16) (w 0x241c4b08aad1793 0x2f362468bc69797 0x25841ce846d14b5 0x16542924a5b920e)) (q (w 0x10cc4588486979f 0x2f4613189489163 0x2e1e5ce8b870ed1 0x2f4e3b282db0f09) (w 0xa4a538c4ab14e1 0x12543744bd59202 0x2f662b586e897af 0x1ff2221c443115d))) (q (q (w 0xa945c848af96e6 0x2e945c54b7391c6 0x2dce17788e316e6 0x27c435389f90dbd) (w 0x2e465c387c093f3 0x2dce5b988e305d2 0x1f4c3f582a50ebd 0x1d625b9c2ef16e6)) (q (w 0x195c19180d91702 0x243a84b818c1a 0x279443d4ba58022 0x134443dc62f0c1a) (w 0x91c35e815697b7 0xca410d808313ea 0x276a123c65d064e 0x279235ec54d0412)))) (q (q (q (w 0x44a5eec4d10c5e 0x1c645ed41138912 0xffe24783fe8e33 0x1c665b987191701) (w 0x2e0441b8b7317b9 0x214a5edc7190c1a 0x1c6638c8bdd91c6 0x1c64123c60d048d)) (q (w 0x2f6c5b98b8109a2 0xb443a447198c5e 0xba45b9c7430e9a 0x1d545c084d110f6) (w 0x2f6e168876a90f7 0xbbc43d82ab172d 0x2f8615287c097bf 0xba443d8bdf0fb2))) (q (q (w 0x1a9c35d4bdf85de 0x2ab412189f502ae 0x123c24a83270652 0x1aee317860d12c2) (w 0x18344f88b8109a2 0x91a5f1cbdf0c5e 0x7645c084d10c5e 0x27c2123cbe317be)) (q (w 0x27c435d4bdf8c1a 0x2e2a5f1c62f0c1a 0x241a5f0c2e917c2 0x1c64287865d17b2) (w 0x1254247862f0c1a 0x2f663178bdf12c2 0x2f7e3f382a50f9d 0xbbc3c482a50f0d)))))))) (q (q (q (q (q (q (q (w 0x1aee26887930d76 0x5bc36483570385 0x15745e3836d03c2 0xa945ed41c38f8e) (w 0x2d8448388730386 0x2b544b0832d091e 0x8fc31784170876 0x2f8417882f305de)) (q (w 0x2e0426882470d76 0x15744a541c390f6 0x39c31587c7053e 0x250c5b08275054a) (w 0x2f7c5cb82a50f92 0xbcc1788be10386 0x8fc26882e105de 0x2e0443d82470d76))) (q (q (w 0x70e5c084d117c6 0x1eb43b982d30fe9 0x21ec5c38be0848f 0x70e0e18bd90386) (w 0x282a35dca6f0a45 0x2a7428a43ab8756 0x252e1ff84fb0a32 0xcb24f8c62f13e1)) (q (w 0x123c30689f1173e 0x22fa505c961092a 0x2e1c5568a0b029a 0x27c44b0848f092a) (w 0x282e17882f30c1a 0x123c24a821b1349 0x18bc4b089070cba 0x51c193808313e2)))) (q (q (q (w 0x1834505821b8652 0xba45d1876c934b 0x2e7c5d44a0b934a 0x1f02537c2f3155a) (w 0x123c24a8a6f1416 0x18344f882e912c2 0x86e306821b134a 0x19144d2c67d11e9)) (q (w 0x18c41cd86909417 0x1b3c328865512ca 0x24040bb888294df 0x161c32a41778d9e) (w 0x1b3c56388bf092a 0x2b5610c832c953b 0x2e7a5c0c495173d 0x2e044b286550736))) (q (q (w 0x2e0622a82ed0d9e 0x2e5e18286a70dad 0x22bc3c189a50ef9 0x12445d1c2bf05a2) (w 0x6be32281ae9753 0x4bc09986631751 0xafc1708495172e 0x2ea60d78aad0d9e)) (q (w 0x7042d383670771 0x1b1c38b86e10692 0xdec376801d02ee 0x4bc08180ff13a2) (w 0x8241028b9712ca 0x17342ea858b0b12 0x2ab45d486510caa 0x2e0422a82bf0d9e))))) (q (q (q (q (w 0xcb45ce821b047e 0x162c32a417795aa 0x1cf434584b68383 0x19ca1b3c21b05da) (w 0x8402c41ff83fe 0x702010c20f041a 0x86c5d1420d892a 0x83e0bb815105c2)) (q (w 0xce40e9817f0a51 0x257c30282810546 0xd543bf8af107fa 0x15fc2c480c901ee) (w 0x12dc010866314fa 0x1a9c37987010d3a 0x87c16887830ed6 0x8341b3891f0426))) (q (q (w 0xf5c30886cf155a 0x51c15f821b041e 0x5dc1928151029a 0x2e7410d81af08aa) (w 0x46624081188043 0x20ea0bbc61114f9 0xed422a81771416 0x6be10d884b0766)) (q (w 0x6bc41f81511409 0x8601082e108aa 0x1fd20d7c2e11349 0x19d43108803126e) (w 0x1ff439e84a70cfa 0x6bc01082e10fb2 0x2e7c52688be835f 0x12545be820f955a)))) (q (q (q (w 0x1b3c32887e10ed6 0x18d417282e705c6 0x18c454c41af835e 0x1b3c3288965010e) (w 0x124422a84df1436 0xbac176836782a2 0x843fb87d90ffe 0x16b433d43b9835e)) (q (w 0xb8c37587e88903 0x6be0d783b90d17 0x19d433984c511b1 0xd5c3fa43b98cfa) (w 0x129c2d681771006 0x23d433a86730ffa 0x8431284550cfa 0x1b6246cc1af05c2))) (q (q (w 0x115410d830514de 0x4cc22746d98922 0x54450d82190db2 0x236436cc7ff089f) (w 0x6bc14280210fee 0x45cf887891b3 0x2cfc3b949a580f6 0x26940b1877b0f02)) (q (w 0x20ea4d2c6cf07e2 0x26ba4e8c3b314fa 0x2694196814508ce 0x1944244849513a2) (w 0x19cc25385ad10ba 0x19f41dc88f50cea 0x264422a83f101ea 0x18d4312826d0436)))))) (q (q (q (q (q (w 0x20fc10785d090bb 0x1b3c3288491092a 0xb9c42e89a58c6a 0xb840d788d905ca) (w 0xb6c3de41af8042 0x19443c18495041e 0x201431a884b0d9e 0x201417282e70436)) (q (w 0x8410d81af10bb 0x17b42fb8b10835f 0x128c44748d98982 0x16c43f14a0b8fc6) (w 0x159a526c67709de 0x73c1d285c70b2a 0x119c27987e3044e 0x293254cc4a3079a))) (q (q (w 0x236256ac3cd0946 0x19dc56a85ad006e 0x2b525bec67d0982 0x1ff439e84a70e5a) (w 0x1f6457c876d16fa 0x2df43b5472d8cfa 0x2e06320864313ba 0x1e945cbc24b0b8d)) (q (w 0x83c2bf84c50cce 0x1dac367864f15aa 0x1f843958391079a 0xb9417382e313ba) (w 0x84170867d0e5a 0x6bc32086430c5a 0x2be45be876c8e5b 0x40a289429753)))) (q (q (q (w 0xa8c16d878b0f4e 0xfc407a876d0fe6 0x2a0c5264bd98c82 0x5144db4a4d8eee) (w 0x12242b684ef0d52 0x193c367865113a6 0x1d943c0860f0aa6 0x18b41c88b7d0eea)) (q (w 0x2364064859f082e 0x19f426086770b5a 0xf441518a4d08aa 0x16b446c80ed00f6) (w 0x18b426086770b62 0x86c4c886410c86 0x13a2354c67d0bf2 0x23843ce48d988ce))) (q (q (w 0x22042e349b78f0a 0x15fc5a985c6949b 0x1e6400081450c9e 0x2a6414f80c90cc6) (w 0x128c56a84a70cce 0x18b42f683f101ea 0x19f42fc821b1322 0x2e5a2f6c3cd0546)) (q (w 0x236433e84c50cce 0x83c244857f0ece 0x1b3c328864f0eea 0x3d41c883cd0bda) (w 0x86c4c8862d07e2 0x83e354867d0bf2 0x2f1c38d8a231391 0x193c34a8a9d0afe))))) (q (q (q (q (w 0xcc436e8a4f0d9e 0x3c4f58b45002e 0xb9417382a3041e 0x17942fa802117b2) (w 0x264432086430c5a 0x6bc2fc82e10436 0x5d43ff420f8e5a 0x6bc010868b0c5a)) (q (w 0x843fb86d8835f 0x6be10781af050a 0x6bc17282e71349 0x86c010885d041e) (w 0x6be41d88be8043 0x16ac5378113139d 0x19dc3828ad50be2 0x129c25b87690cea))) (q (q (w 0x23d43e780d30cc6 0x1f243e086450cfa 0xb8c17686cf0e52 0x115401082e10436) (w 0x44e01087bf09a2 0xbb43e483670fa1 0x8408987bf05d6 0x83e1ab87c68227)) (q (w 0x129c2d681770faa 0x23d433a86730f9e 0x44c31282e10cfa 0xe921b3c4550042) (w 0xa7c15e81e504b6 0x131433386630192 0x2df456a87cf094e 0x17e439486250cfa)))) (q (q (q (w 0x1da43218641139e 0xb8419180f506ce 0x285a0f2c0210226 0xed44e84367824e) (w 0x44c142844e8bdb 0x840f287d10f92 0x840f287d10dd6 0x8610d80210fae)) (q (w 0x44e0c381b104d1 0xfba0d8c0171661 0x540bf860108fa 0x6c20bfc23103a6) (w 0x3dc51241b1871e 0x5fc14f41d381f6 0x1f1a0bfc6250cea 0xb8c3f441e5967e))) (q (q (w 0x11cc16342318ffe 0xe3e3678b9e84d3 0x113e19383ef841a 0x282c077c5ab01dd) (w 0x1a2e3f1888f0936 0x6c436cc4a31439 0x224238dc6710b56 0x2a544e2472d8042)) (q (w 0x1db42d586d90fe6 0x217631184c10ce2 0x8d409d88850af5 0x19f455b885d11ea) (w 0x1cb43ff8329028a 0x217601083230ffa 0x1b32442c0210651 0xfa434346cd840a))))))) (q (q (q (q (q (q (w 0xf3441985c68d0f 0x2774327857f0db2 0x2cdc23983fa9067 0x1acc31f82c30216) (w 0x85c0a688d30d2a 0xca419380cb01ee 0x8414982911442 0xfee131861308aa)) (q (w 0x8740b883770d99 0xc9c367864f0196 0x288416182c107f6 0x98c30982930522) (w 0x1c22065c6350042 0xa3c1d984b7042e 0x10f40698a9f0e7a 0x87623384ec82e3))) (q (q (w 0x194221eca830001 0x126c38d863f8c5a 0x19e43f1888f0912 0x1c92366c31b0c4a) (w 0x9b436687098546 0x17dc48b871a91b3 0x4c01d8ac90866 0x1b3400880370012)) (q (w 0x1fdc45f46cd8c4a 0x19541cd86310c6a 0x424489710ca2 0x2ea238dc6cf07e2) (w 0x269647a8b810196 0x20ec3f383fb115d 0x1b6434389dc87f7 0x1cac18f87e30276)))) (q (q (q (w 0x2adc06585ab0b62 0x2694260832310ba 0x2be448b86d88277 0x20ca343c0210196) (w 0x190433486870e56 0x269409d862d0c86 0x1ffa09dc67d0982 0x19a639687e90196)) (q (w 0xb44334813b07f5 0x1f841f787a487f7 0x1b3c0a3814d02e2 0xfec3088329064e) (w 0x1cb4010821b05b6 0x1db42278b8687f7 0x1dd419480cb028e 0x32e01083fb0ed6))) (q (q (w 0x130446c8ba90ce9 0x18943ff88af0cfa 0x27aa1fdc2d10e5a 0x23d456a86410546) (w 0x189456687090982 0xa8c3cc46698cfa 0x96c52646698cd2 0x130433783d10f32)) (q (w 0x19a418e88d90cf2 0x1e6a334c7090cfa 0xfec31a86690546 0xfbc3d343fb8e5a) (w 0x51c1c746698fee 0x2f4a1c7c4170bda 0x194424a838f0546 0xc9c0a386690c6a))))) (q (q (q (q (w 0x841fd86110652 0xe3e16d82d108aa 0x19d21fdc021138d 0x1b344fd89ff0d52) (w 0x17443d3867d0982 0x1cb4136862507f6 0x2d6401082db05a2 0x1c6a1fdc02105b6)) (q (w 0xc9c0a28147047a 0xe3c1fd8a4f0652 0xe3e01080f505a2 0x122400082a30ec9) (w 0x2e1c3b686350ca2 0xc9c0a2814707de 0x3d41c787750652 0x32e065802107e2))) (q (q (w 0x51c0a683ef10f1 0xe3e0108329064e 0x23d455b831901dd 0x105c33e86450eae) (w 0x51436c813b0982 0x19f420b84c1110a 0x5c43df40ef8ed2 0xc9c3678147029a)) (q (w 0x3bc3e789750652 0x3be26880210436 0x3bc09dc72d0fa1 0xc6638284b681df) (w 0x3d41c781d90579 0x193a1fdc7c90646 0x13dc27e865117ae 0xfea2e8c6cf0baa)))) (q (q (q (w 0x51c1f785d11576 0x183c2a88329064e 0x843e487c70faa 0x19a62538b3e87f7) (w 0x2c7436c8641139d 0x16b433e84c104be 0x3dc25386628d0f 0x25c424488d509da)) (q (w 0x1f3c4af87d3067a 0x514343846706be 0x1f1c33e83f101ea 0xfec3b480210652) (w 0x32e065813b0196 0x2a7a09bc137063d 0x131c45843fb8c3e 0x19e41dc468787d2))) (q (q (w 0x1cb443146a98c4a 0xca416a89648d9b 0xf443bf8773067a 0xdc09f80790d16) (w 0x19f420b83610866 0x260a09fc5b10982 0x19f41b0813f086a 0x4fe33e8ab711ea)) (q (w 0x152c1938abb071d 0x20fc426886109ee 0xb5639686cd0042 0x221414780fb06d5) (w 0x1fa44308557067a 0x4fa345c4550042 0x178c01080f504be 0x32c30285e90bca)))))) (q (q (q (q (q (w 0x20bc0d6868a827f 0x16b44ad853f06aa 0x76409f82d50ac6 0x1cb430285e30bce) (w 0x8f419342d58196 0x22140a3814d153a 0x4fc3cd883f10c2 0x1cb4302802105aa)) (q (w 0x237c3f9413f8196 0x22140a2888f0912 0x178c26083c901da 0x23d418a8ab70b62) (w 0x2c4406585e50cfa 0x17942f184c104be 0x4fc12fc0cb0bd2 0xc9c55d8a9c827f))) (q (q (w 0x152c4428147029a 0xb56010860f09ee 0x1bd41ae83cb06d1 0x53437686890dca) (w 0x259424a8329158e 0x8419e85570d9e 0xb5441783cb8e5a 0x1154396883f10c2)) (q (w 0x32c3028417027e 0x3bc12f813a827f 0xf2c416413f827e 0x4fc42d82d504bf) (w 0x158c43f43cb88aa 0x1e2433e85ad156a 0xb54109823d0fda 0x5c43f5872b153a)))) (q (q (q (w 0x17b419386cf0796 0x3bc0a3814d0c0a 0x1794010821b110a 0x25d439684550196) (w 0x85c19340ef827e 0x51c0a68a9d051e 0x18140698861110a 0x1f4442c883f0fd2)) (q (w 0x4fc077872d0042 0x115412f40ef8196 0x216c09f883b05aa 0x4fc06587cf0c0a) (w 0x122423384f282e3 0xf4433180f7127a 0x264433a83b9094e 0x17ac10d83f101ea))) (q (q (w 0x51407785e50bc6 0x32c0b8813f110a 0x1ccc35442138cfa 0x2aec2a485c907a2) (w 0x129c337838f167e 0x12242e8821d0002 0xfc407a893d07de 0x22140a381450bca)) (q (w 0xc9c11b813f0bda 0x8406584550c22 0x97e07783150cfa 0x874382848914dd) (w 0x1b3c1f884a7096e 0x3dc12f8212843b 0x17b433e821d0cc6 0x4fc3968145028e))))) (q (q (q (q (w 0x221422a80f50436 0x1f52109c1710c22 0x1aa212fc8670c0a 0x1cfc233838f935e) (w 0x1224109825f12be 0x5dc07b8355127a 0x3d433e821d0cc6 0x3bc2f2821b07e2)) (q (w 0x22140a381450e5a 0x5c430880cb0bda 0x4ea109c13f08aa 0x1cb406582131736) (w 0xb544eb86ec8277 0x5dc07b8a010872 0x1b3c563821d0cc6 0x22140a281470bda))) (q (q (w 0xf5c22a821b01ea 0x4fc33e86110e5a 0x2c9a0b8c13b02e2 0xc9c11e879b0392) (w 0x5344318a9d0b5a 0x20fc44282d5028e 0x179c010813b02e2 0x3bc09f80cb0bc6)) (q (w 0x51c22740cb8e5a 0x32c4258021110a 0x1e0c16d87bd0436 0x86c3eb80cb0436) (w 0x20f429440218196 0x3be22f8a0c8197 0x4ee37686331525 0x2f0209fc1c91645)))) (q (q (w 0x129c21041719346 0x117c4d442138192 0x8762c98b1a8437 0x17f413c81a30711) (w 0x90c368889084bf 0x2a3216ac151065a 0x126c34343b98042 0x1b643c783610c86)) (q (w 0xf241948779028a 0x6b431184c1132e 0xb8c4a48291109e 0x3d41dc87fb04c6) (w 0x8442887e50c26 0x1ecc41b87e505aa 0xa8c01087cd0042 0x773)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257818525302825),(3,216056316706820),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,468400752277372933),(16,5704785945),(23,9003002018649834406021),(30,8560081976655387877385),(35,193140711054053807001964789769),(41,92368641532036),(42,92369178402948),(43,92369178460297),(52,1824000733125787664),(56,869292046204256390),(59,5571448186699267104838),(60,95668115996806),(64,436900846807162889),(69,7084346957107568115873),(71,1153052362330144913),(80,117658147291287),(84,3247009785483343634437),(89,815240603533221972),(96,122604070289470),(101,604183958513348725470259347619),(102,215425142586392244015402713092),(108,1144037463540572278),(109,14647102120587623063570),(111,212949262803023434589264822288),(114,532372252379549026161985265815),(118,968374536876777616),(119,9408947486809692741830),(120,963857191877664914),(121,117659959255191),(126,127008962420909),(135,7748456757111532191891),(137,463903200232415267),(139,8080516166485946712196),(140,122606016749714),(145,4501537032622733451283),(149,2474723869777776980333808287367191),(150,1581100),(155,7084410014100092207265),(156,292185285143085369019565654038),(157,1783483733065187404),(159,1148544911861538985),(160,1008928926708973719),(170,23576414872910430543740944),(172,102266728611898),(183,468400752277348360),(184,604185469892033728732838142157),(186,8188076117),(187,423386749323616326),(191,2854842514969503465088320041725565353170632854),(202,3689546993468761587716),(203,1040434329870999715),(209,8560320698775009304709),(211,8707894651364685750405),(215,529870376669163829950157144080),(216,75566940623005555088785586),(217,76775054551657472173531254),(224,6174646317),(225,954832945695694872),(226,54429986775078),(227,8523156962210663760006),(232,819750800968704162),(233,334869421927225035357501515223408392216599),(234,41543162098846422859991187079067631779),(235,126456052408487),(242,810704564084465749),(244,549474892626935839),(245,36876296268389996135145517),(249,4685936917165052977193),(253,7859042644861767557144),(255,633902378359595160186496835746),(262,5704884269),(263,98962959425607),(265,8227927965295285297222),(269,77380661308244735920087200),(270,9003069581441411424420),(277,77380624464303882124443856),(278,100067035119783),(280,8264979114614571147327),(281,75869098223371226418159803),(291,4832313388),(293,97318390186118),(294,7099155351487940967603626408411166),(296,106114751643782),(298,1153052360249286801),(299,15436415081),(301,97318121750662),(303,4706086070781728003655163123613830),(306,216057726263300),(308,4501424438782214946858),(327,34088551759894),(331,7248552021),(334,8188059739),(354,572010484829167641),(362,29319329110494471545749529),(381,14905257468874591666192),(389,869299743725060230),(390,5571448186699267104850),(396,14757962765303624187934),(405,4381532852079203354292626756427831),(407,15302434957),(408,887298196832829572),(409,109412279795844),(410,950348591616016516),(411,1022406185653944452),(424,116561924366468),(425,125358017388676),(428,179226167279687),(429,179227241021511),(430,179227241136199),(431,1753287),(432,1884359),(435,396351403905458196),(445,1824016129241759820),(446,73752444958323253211209881),(447,923326993851793540),(450,252563344060155608334577418256),(451,14499532685342140456964),(452,986377388634980484),(453,1058434982672908420),(455,631424986201295598368830259334),(463,1153061708313116735),(466,1153052362061488304),(469,14228693133),(471,887268507200036900),(476,5192928272034610108112773002362905),(477,218258830065735),(478,35738087776304),(479,272378244514519284621179805721),(482,274854729019146898384798203934),(484,1153061708850094302),(487,3837377684775725506565),(489,123159329734800),(496,14647120165776485146642),(506,4686022498755333808183),(507,2109588495269298967992738181750792),(509,3247018808627530489881),(511,50033685340228),(518,990910679573102740),(522,31435650374687562276151304),(524,31133418946813199529615398),(533,999917878962077846),(536,1153061708111863998),(539,572010484829167686),(542,7822257244754672566313),(543,9113754549483296104617),(545,4685909894469454659609),(549,55531847458889),(553,3136275277845557878804),(573,9076793500193768792262),(575,74357940935343790536409266),(576,9408965512754148131006),(581,3246847647099859902472),(596,4353868500592994476102),(599,4686022498754461417503),(602,116560380665940),(603,12913288357932669026334),(604,126458199769207),(612,5192928283521803664847668568522886),(613,633902378359595186578265948374),(614,1144037465621479582),(615,1144036915530088606),(636,11145265866102550463273281207178454106858653433872),(637,30529029805962833669799940),(644,1044962120432017571),(646,1053968771944571042),(658,1062977070777794724),(661,553993337607725124),(663,36876591429803774273183794),(672,1071984270166769830),(674,990909029164671124),(678,486445391383535689),(679,495452590638030889),(685,3726571101399275610120),(695,20272937941219549022894557490112086034),(696,4501537039771236974642),(699,7268485587786690797638),(701,837765198806908986),(718,1067481769849749549),(722,1648378493627318318),(723,1648386740300103726),(730,1144045712696983726),(743,85768819892295),(744,463925193149628460),(758,963835197349601359),(759,1112518865903722660),(779,486444290798067748),(782,67103352950386161659338793),(799,2056284),(816,69826371108926),(817,51682885672982),(820,1004359347591618633),(827,1153061708313116862),(828,1148522920622030982),(835,5172633493307874108342654270357656),(836,1751958535203831884),(838,218255339962372),(839,36875816517902552204034064),(840,1806001730732277836),(841,15301681193),(842,1842015131635269648),(844,3252489),(845,12953493576),(846,3350797),(847,1751943139087859728),(848,1765453937969971216),(849,1783468336479453200),(850,1805986334616305680),(851,1769972933713313868),(852,9408965501206054174854),(853,3252501),(854,3252503),(855,9076798002144061104275),(856,4501537034272000925731),(857,3219739),(859,3350811),(861,73753182904656193365115084),(862,3800484189480675581997),(863,1062977070777917636),(864,12953493548),(866,3252519),(868,3350823),(869,3219755),(871,745557),(872,240183944073206745197961347088),(873,4095654622005155168302),(878,89070240825423),(879,314473646569893875051563532364),(880,3252549),(882,3252551),(884,32947139744651717431099436),(885,6510256187),(886,1783483732595425356),(887,32040076413534074370113612),(888,774708206148550700),(889,1837526928123871308),(891,436884901003075609),(892,756693807639068712),(894,3837138964855463813125),(899,1144003375592931454),(900,100617461751848),(901,8523710556),(902,1044961019779457187),(906,698235057715132394369278263314),(908,1026937271796375576),(910,89070912028804),(911,963859390498111574),(913,954852191243370580),(920,98966919331972),(923,864780198695960640),(924,819744202422255670),(926,423386199433338905),(936,729666712316706840),(952,604181237950387018668943917188),(955,128657491853468),(967,1053962173800874068),(970,3837386664484639416328),(981,8707894651364685938852),(984,129208119943341),(994,32644834507276465109377092),(997,9408938482908637126819),(1006,9003078578194030895252),(1020,4538430527368699109414),(1027,7933059316282608001171),(1030,1148524020670529670),(1037,986391134744920196),(1038,1148520721598988442),(1039,75566940582470409327886514),(1040,8191327264458147020934),(1041,10201342041),(1042,15033630809),(1044,1148522920890466438),(1052,74357571995958167096451285),(1054,1067479020399337635),(1056,9408947490659057287334),(1058,963886876476629076),(1060,819750800968704165),(1078,56631627194404),(1079,117657945514073),(1080,3468384250457521315862),(1081,3542139679013033197592),(1082,4058752127206357917737),(1083,3246910701343672049672),(1084,23575861470594267242283024),(1085,7822104104220903350296),(1086,884795),(1088,1941626),(1089,32039854985043495507607556),(1091,9076798003793328914582),(1092,468429893160771625),(1093,486445391383207977),(1094,75566940623001157109244051),(1096,53330676531225),(1097,1044961022799421613),(1098,4501298322049729970221),(1099,463904850171019305),(1100,1941725),(1101,128099816112168),(1102,4058752127205888016406),(1103,12147294266),(1104,193140408490553001469529890820),(1105,9003002018649833939091),(1106,9076798002144061595846),(1107,14362542169),(1108,887309743919513732),(1109,35667370430758769427669033),(1110,1004372544080232558),(1113,9076870067985375895718),(1114,9076770979996407218326),(1115,69823350890544),(1116,73752777004220180550033565),(1117,8560320693827207323812),(1118,4353823444802960932889),(1119,32039854985043496313012240),(1120,4686022498754260066359),(1121,99516070494248),(1122,9445804952208547520681),(1123,837758600931737658),(1124,7859114700806403817619),(1125,567045152502920110435027959940),(1126,954858789118541908),(1127,11342651456),(1128,9408839395470833500310),(1129,14462598670296438546457),(1131,9003002020299303198868),(1133,1148555359436677303),(1134,56631627382820),(1135,753723),(1136,8188108845),(1137,8523653165),(1138,139648178307161),(1139,572024230268117079),(1140,9003074085041173471428),(1141,1108004270019068039),(1142,1022438076189417620),(1143,6778748973),(1144,572024229395619902),(1145,9371810715761507786807),(1147,9408938480159858057399),(1148,549474892626976794),(1149,8191345281055680061594),(1150,1062977070777671843),(1151,106115020029976),(1152,753715),(1153,69822948237334),(1154,69825297104947),(1155,1040492),(1156,59380540940324),(1157,9445881511203122495678),(1158,77078097843478997297979561),(1159,8449581680390569140357),(1160,1099007517265797316),(1161,3173164278886158188548),(1162,9003074084491282948259),(1163,10805059646),(1164,1108014716520554694),(1165,73752924596188818204934349),(1166,311984466314865314643757482000),(1167,311984466277949306299178270736),(1168,3800358072196287201288),(1169,59380608049188),(1170,328785314464317460),(1171,119859250946199),(1172,887299847174111366),(1173,531457195314110505),(1174,1031441426414936227),(1175,73753182900152593737392292),(1176,3246955742287815188500),(1177,680091924392255496),(1178,7969961814379738636420),(1179,3800421139085892444185),(1180,463906499706937385),(1181,1099008066954502308),(1183,531460494117494822),(1184,123159664853081),(1185,35737148137504),(1186,531485236082286662),(1187,463926292795432998),(1188,391847256133091353),(1189,17282012686477014632390436164749901828),(1190,193135270555792614949463916548),(1191,50583441154068),(1192,572024229194113079),(1193,31133492715770148257153028),(1194,9113790571682373214404),(1195,73752740128746430700650644),(1196,8560320691627646886052),(1198,69826907979838),(1199,140203236565190),(1200,1040476),(1201,4353827965997123420182),(1202,50583441154116),(1203,572013781484757033),(1204,102265856426024),(1205,75566940623002805772632227),(1206,1810559),(1207,1099007517265797284),(1209,139650930155646),(1210,14362787959),(1211,116558433886297),(1212,292180448849484069200078495783),(1213,1044961020786090153),(1214,29017097570010325697363984),(1215,9408902454662783312048),(1216,1044961020786090148),(1218,105565599268928),(1219,1153052361323290800),(1220,1153061708850094270),(1221,1071986469458567338),(1222,1810491),(1223,8191327264457341984921),(1224,855784546460819582),(1225,69825297129527),(1226,486445941139071012),(1227,9408879932815281823910),(1228,8449410519962276364451),(1229,29017724903441614231683096),(1230,31435797948646749693878342),(1231,67077457846357),(1232,3837386668332527419400),(1233,1053968221517553861),(1235,579421832369809290518511001762),(1237,4686004453566807547935),(1238,99517815881782),(1240,1130524467246309524),(1241,1148547113166889158),(1242,69822948237350),(1243,1026915284315750440),(1244,73753035317191154599231620),(1245,1022435876964696212),(1246,3837170490052855488520),(1247,3837170491702391414819),(1248,9445881521099733712991),(1249,105007722897449),(1250,1053962173263855674),(1251,35738289020969),(1253,15089873544343584096289),(1254,1053962173263904832),(1255,128657491853492),(1257,47152018080079915230937104),(1258,3579064689608527872017),(1260,3763460089245669244944),(1261,463926292661215268),(1262,1053962173263822902),(1263,1008892082800304153),(1264,572010484829003835),(1265,32039854998555396720361488),(1266,2576168112700201581438598411264024),(1267,4989943235028163053393220659781640),(1268,35666780062882019517390879),(1270,4686022498754260115515),(1271,4990047236500343923828955613192247),(1272,8523792463),(1273,29017097651082266016989200),(1274,572024230804463647),(1275,864790644794064940),(1276,21103969179243074555277377280701726750),(1277,35738087710761),(1278,53330676506655),(1279,35738087579673),(1281,3837233542096906035205),(1282,53332220174368),(1283,69825297129531),(1284,619044377583409274917980520580),(1287,4353900032386247475235),(1288,3837251552646923583513),(1289,571992890763747369),(1290,32039744327098153717481476),(1292,486445941138989091),(1293,53330676416537),(1295,116561186037844),(1296,531457195313979417),(1299,727940178934492593807220350984),(1300,35738288906265),(1301,468429892825489444),(1302,4685968438514153873433),(1303,9003074083389556687011),(1304,14610172622886114959385),(1305,982955825293259964260374749202),(1306,9408938480160462266546),(1307,38387748686308213397405766),(1308,425883413369146834369548369936),(1309,604183656060523896177241505996),(1310,1148547113099509926),(1311,53332488683599),(1312,31435318297265438485454873),(1313,73752887702700670785831116),(1314,14227808281),(1315,31435318265738591692202009),(1316,3579064697305511960584),(1317,1112512817314111641),(1319,35736879570961),(1320,8523620437),(1321,69825498456095),(1322,69823350825001),(1323,3837319128084562624580),(1324,486447590608248900),(1325,572018182417276977),(1326,53330676473887),(1327,499956736397221924),(1328,102266796204086),(1329,4501537032622934810643),(1330,9003002018649834152084),(1331,3579082729847171317777),(1332,1040457421293019305),(1333,436884902143983641),(1334,35667370430758769427931209),(1336,4685909891718998056985),(1337,75566940623006105717063858),(1338,33249297426088779860983830),(1339,29017097570010325294702608),(1340,38387933023129164310626320),(1341,9003002018649968648388),(1342,4353854988144777797702),(1343,73752592536779443454517401),(1344,1040435979809480854),(1345,1810554),(1346,314468809833471633321965903888),(1347,35667112104275346289401878),(1348,59380608049220),(1349,53330676359185),(1350,116560783384660),(1351,262472608100391528860559532080),(1352,14610298741271021862988),(1353,1783492529762345038),(1355,794715),(1357,544758907139085341769740632196),(1358,3726625151741696655376),(1359,35666558697440188184322073),(1360,193135270740314107678650736649),(1361,99517815881786),(1362,9076798001593970114583),(1363,3800421132487614578713),(1364,14462814860124271362078),(1365,9445804952208480247977),(1366,876589),(1367,35667112131297494145056841),(1368,35667370430758767548620841),(1369,139650124464186),(1370,1153061709118496927),(1372,1108014716520554662),(1373,4353900032388126613551),(1374,604185469892033728732838142116),(1375,119687235224578136406892576),(1376,572022030170857527),(1377,968391031162069145),(1378,3984965149813551734804),(1379,876645),(1381,3578997135614587117588),(1383,3578997148809330630676),(1384,531458844850053158),(1385,1148555360443310255),(1387,572024229798092847),(1388,5071211541165059919798140304507026),(1389,69826908110942),(1390,240187571330339487295050465325),(1391,262473817026211141840735059986),(1392,31435650374687562141933576),(1393,1783492529426800718),(1394,3579082729848782200849),(1395,999917328065290387),(1396,959365687549337749),(1397,100617395003524),(1398,3726638666391285735444),(1399,1144042962843959422),(1400,1148520721598955670),(1401,3800421132487614603289),(1402,884819),(1403,3726571092053426774041),(1404,140204578537530),(1405,71335183677956398759051412),(1406,31435502800738821360656454),(1407,139650527117356),(1408,7248552013),(1409,6778789965),(1410,56631627194409),(1411,8671001163217266835620),(1412,1652863947285708816),(1413,572024230804963375),(1414,486444290798067732),(1415,1941631),(1417,8449599694786998206597),(1418,31435650374687562276347921),(1419,974956),(1420,77078097856988695796269234),(1422,1153061708313092311),(1423,531454995149824019),(1424,1148548761561784510),(1426,463904850170945558),(1428,1144019870683160640),(1429,1153061708312854623),(1430,1153061699789250623),(1431,262472608100391528860559532077),(1432,5071211541165355067697819817230470),(1433,571992890495311913),(1434,619044377030187124733630783666),(1436,9408970009756571443397),(1437,7986749525),(1438,1053962173263577112),(1439,463922444504834121),(1440,7711207445555250233352),(1441,8523251546600273944726),(1442,140204578537635),(1443,807168341448910074680627986440),(1444,69826908110910),(1445,1008905832870182970),(1446,468429893161033796),(1447,69826907979823),(1448,554651847286037574203358945321),(1450,1062977069368344687),(1451,35667370430758769427734575),(1453,69521130536931144598487062),(1454,35737148063761),(1455,274854728576379996922377199662),(1456,29017097570010325697363977),(1457,2576168112700459921436119235354674),(1458,35667149065308140994945062),(1459,67076987985997),(1460,67077390770268),(1461,99517077078056),(1462,105565667106880),(1463,1144013821691543610),(1464,31435871735624143573909512),(1465,10201022488),(1466,16322195845417702990692356),(1467,29017097655594662542688280),(1468,1765480330611736622),(1469,436900846807425041),(1471,123157584486496),(1473,15033917536),(1474,328789163828871193),(1475,1531948),(1476,83566776385560),(1477,837769594772398143),(1478,9445777926760881848493),(1479,864790644794064954),(1480,12080070700),(1481,102816485146648),(1482,574474000999981850562608422937),(1484,99516003336216),(1486,12550840364),(1487,27203708975713964217704478),(1488,3837251556495415623705),(1489,75564874330934977625849942),(1490,89070643503128),(1491,1153052362330144817),(1493,20272937948650816109852659321869156370),(1494,7859128216003466666008),(1495,262472003748162185986954215440),(1496,604186074318050032504494243974),(1497,8449599696438547390597),(1498,4353850486194484994118),(1499,4353854989794112364566),(1500,604181238061297200778131513478),(1501,7859128216003735101586),(1502,4353922552585689817158),(1503,74357940935341590908985522),(1505,29017208394613596604317712),(1506,74357608907455764484284594),(1507,1837528577391312941),(1508,32947139726638968994431054),(1509,4685905389770114711597),(1510,15053034109838933213229),(1511,1044961021390258340),(1512,391847256401567769),(1513,99517076963368),(1514,531475337725796374),(1517,102816552493110),(1518,1026937271796531245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f321e5c5950b95 0x20721dcc0210772 0x7fe312864503fe 0x21421f7c9ff0d1d) (w 0x1ecc41b82d50cfa 0xa8c3e644398042 0x841dc84390fca 0xf440e389968773)) (q (w 0x86c274813506c2 0x23ac07783c91072 0x13041f188d10c46 0xc6420e40ef88be) (w 0x1dd406984490d4a 0x18cc4ba81358ef6 0x10720e3c64f0bae 0x112431983dd053a))) (q (q (w 0x86e3bd89d301a6 0x134432b81c70b16 0xbac1768aad12ea 0x71e1688b5d0652) (w 0x141ef8a87037d 0x1aac3628295015a 0x1a8c35088a104ca 0x3fc08182ed003a)) (q (w 0xcb4121823b0652 0x1ff43fb80d30892 0x71e4ba8021038e 0x71c14ecbdb0fb1) (w 0x162c57a8134838f 0x4d6556821b06e6 0x86e175823b064d 0x12dc20e4135826a)))) (q (q (q (w 0x107218cc5d70c66 0x193c5e383dd08da 0x1a5438283190ca2 0x1fdc06983198d4a) (w 0x229c10d82d10ffa 0x134432b80f5026a 0x71c0a3814d053a 0xb8c44a413592ea)) (q (w 0x1fb20e3c63504c6 0x1bbc4af8bb506ae 0x193c2c4858b0fd6 0xd7c3ef8aad0ca2) (w 0x71c3f087e70892 0x134401081350c6a 0xbb443c413592ea 0xcb4194807f05d6))) (q (q (w 0xb8c4a4429d8206 0xb443d3837384c6 0x4d43d287b50ece 0x108209ac3b901de) (w 0xc6618c83b3076a 0x90c11d832905da 0x1f3c0698449065a 0x10e64ba84d10cae)) (q (w 0x34c224821b0631 0x10e40a3814d0f9e 0x1efc4ba84d10cae 0xee407781350f46) (w 0x1ffc3fb82d481df 0x10e659a8bce826b 0x540c081190591 0x14340d084388233))))) (q (q (q (q (w 0x18042a482d10232 0x131c0d885ad07c6 0x188c33985ab0cea 0x466322860704de) (w 0x606431884705a9 0x167c14681190a69 0x180427a82e10ce6 0x188c32283e304de)) (q (w 0x2642f0428d8c0e 0x1a845cf80070c66 0x14cc14381b90766 0x3fc00e8119113a) (w 0xe440c0828d0206 0x16ac26384f50362 0x19d4300859f0b5a 0x4d4322826f0ce6))) (q (q (w 0x90c17082e305da 0xf8c311832d0652 0x466309821b0c0e 0x277c0c0c1c71695) (w 0x270208cc11902a2 0x1b443d38b7b0c8a 0x224450d82e105c6 0x4640dcc7b70f5e)) (q (w 0x4d208cc3b90c46 0x1edc3be81c705a2 0x466077811908b6 0x90c3e88a050da1) (w 0x5443e841c7865a 0x22443e841c7838e 0x20940dc81c7838e 0x3bc08c862301ea)))) (q (q (q (w 0x6e60a68b5c8233 0xa1e42c80d30631 0x544146ca0505a9 0x10e61768a288593) (w 0x86c0dc82c9050d 0x184c07a89410872 0x34c0a8829c8373 0x6e43d787b50f6e)) (q (w 0x4640dcc0f51282 0xfba08cc0ef0cae 0x1f845ed87d914c2 0xa1e50d823b0486) (w 0x4643d287e90f7e 0x2c242d340ef81de 0xb845d14119876e 0x4d432284170cae))) (q (q (w 0xd8209ac28d05c6 0xa3631184230902 0x8c209ac67d0269 0x5444ef82c985a2) (w 0x1df209ac67d026a 0x19f409a88910302 0x4d633e80f5104a 0x19f409a8825038d)) (q (w 0x22e209ac0ef01ea 0xa3421941818c0e 0x2dec32284a711a2 0xb8c36880c90f4e) (w 0xcb4448829d05c2 0x19f43db815108b6 0x188c07781350f5e 0x6e209ac3b907c6)))))) (q (q (q (q (q (w 0x3bc09a86570cfa 0x19f414387e8826b 0x3bc09a87bf0f4a 0xf8c22f8180826b) (w 0x6e609388768303 0x18441ab85510a6d 0x8541028878838f 0x193c16081e9064e)) (q (w 0xf9408d42058c6a 0xa94234421587ce 0xa763218486850f 0xcc2160c64114e5) (w 0x21f2087c073021e 0x1fc440a83ef8b12 0x23bc40044398f52 0x113e32886350f4e))) (q (q (w 0x120624482d105b6 0x120458c863f0361 0x1224312826d0c0e 0x113a240c4a5093a) (w 0x100c0d88281160e 0xb6c24085fb0bee 0x122424e84a505a2 0x1206312826d0c0e)) (q (w 0x184442d88e10f69 0x1bdc3ad44b78b9a 0x2eba2f3c8590f6a 0x32420f841d0766) (w 0x49c0d68221053e 0x1f451581dd05c2 0x250c0c781e3064e 0x28e22fec559047e)))) (q (q (q (w 0x293c249848d13f6 0x1d1c3db87a713fe 0x1d7c37b88608c7f 0x179c31f85fd0d17) (w 0x1e2c31a89b68bcf 0x2b1c55687b88bfb 0x17f422785e70d1f 0xb4416d8439096e)) (q (w 0x250415182d704da 0x12de31283d5054a 0x181c25b8469081d 0x12de1528481018a) (w 0x179e3a38a1b0f6d 0x7742f3818f0d15 0x20222f3c5fd0d26 0x20543c6874f15ee))) (q (q (w 0x1eda2f3c5e70f52 0x1e6a2fec7471122 0x17f44e387451122 0x28d42d6850c8bfb) (w 0x484493838d1642 0xcb40d68145053e 0xb84312823f0bce 0x1e2a1c6c4390bfa)) (q (w 0xe34286c79d07de 0x113c347863e871b 0x10e41c6863f8f0a 0xa8c16b826d05b6) (w 0x181c209832f054a 0xf8c1688481018a 0x249c090438d896e 0xcb40d68145053e))))) (q (q (q (q (w 0x17f4170823f0bce 0x18fc28684390c7e 0xb6c1a983810872 0xcbc168838d001a) (w 0x181c25b83e30826 0x189416b826d018a 0x3615282a30902 0x22240d684f50a8d)) (q (w 0x205c2d6835f03be 0x162440480491116 0x1e343a7818f0ab2 0x184418c438d902a) (w 0x1d7c42d814d03a6 0x193c17082e70b12 0x8fc19689fb064e 0x18d445389b70d26))) (q (q (w 0xa8c312826d0cae 0x74e0c084d1054a 0xc660c785891245 0x20043c584b78ab2) (w 0x18941c682a303a6 0x340c082a50546 0xd043d641d385ae 0x3342ee81910a32)) (q (w 0x11cc358841d09f2 0x27fc52783dd08da 0x16042c386ef13f6 0x156431a844f0c9e) (w 0x1e143d386110892 0x1d1c3d487af0f72 0xb5c1f881d30f6a 0x60426882a50546)))) (q (q (q (w 0x3616882db001a 0xca0e9c19d0669 0x85408f806d00ae 0xcc0b1805680db) (w 0x16c35440338242 0xa94151806d0066 0x120406285f705a2 0x1034234834f0352)) (q (w 0xf8c1f38a09069e 0x9b406286070bee 0xce15284810c4a 0xa7407584bd050d) (w 0xcc44d181111192 0x104c2078b19069e 0x9b406286070066 0x1bc2019c4810c4a))) (q (q (w 0x1c244c8872f1386 0x195c01980110012 0xb5c00682db04da 0x205c4e3879e8067) (w 0x1245b840578f76 0x1d3c408880900b7 0x1e6a036c8a7138e 0xca44488145071e)) (q (w 0x1b6036878d0e8a 0x1d1c3c2805b0f59 0x229c02b806d0f6a 0xce4200835f147a) (w 0xf8c47e8a2f0a92 0x804320881f0af2 0xb8418d829b0306 0x1204312826d0c0e))))))) (q (q (q (q (q (q (w 0xb6c16882a50546 0x674282801305ae 0x19ca02bc00d0066 0x16e4ab867d0b6e) (w 0x104c58c8b390c01 0x151c117820080db 0x7341af8183147a 0x1eaa08fc5050c4a)) (q (w 0x17dc4d181b10b2a 0x1894240806d07ca 0x6c630380c504da 0x16e3d5805b0a4d) (w 0x5f433e8141053d 0x16ac4c5867b0ce6 0x5062fb86250a3e 0x1ff43fa81c71005))) (q (q (w 0x6b432785d50c6a 0x148c2bf85790306 0x47c0d8805b0282 0x1b42fb83e307ca) (w 0xcc282819d00ae 0x181c00682db05a2 0x1204312826d018a 0x6a40e9400d854a)) (q (w 0x1ea40c7878c8067 0x76409a4057902a 0xe5c31888be80b7 0x281426f86550ca2) (w 0x54422d84db0266 0x26404b85e080db 0x3fc081801d015a 0x18942b1890c8133)))) (q (q (q (w 0x17e403b829e81ff 0x2e3203bc6250ce6 0x2ab4549411f8aca 0x106c06b89d88283) (w 0x3143b7417d883a 0x6c631088408307 0x1d0a0c1c1830f85 0x7ec20941cd85b6)) (q (w 0xe745de86e883a7 0x2d820fdc64f0ca2 0x21ec3ac4201824e 0x1b7c26a832c842b) (w 0x294c3068aad173e 0x1d1c24684930c5e 0x1d743aa8961039a 0x1d0a143c52d0e92))) (q (q (w 0xa1c45387490302 0x296c1934181842a 0x18bc306895d0cba 0x2da214dc2e9050f) (w 0x18540d9429d8c62 0x2ca406c41b39032 0xe3e31a87f0871b 0xfec53a8b2d0841)) (q (w 0x15545d0439781a6 0x108e211835e8903 0xfd227cc6350bc1 0xbe419543f58c76) (w 0x147e30887ce8a1b 0x1d822bcc5e312a9 0x2b7c5a641818302 0x179e1ef83dd142a))))) (q (q (q (q (w 0xf0c003804106d9 0x17f658a88bf0d42 0x38e1f580e3085d 0xfae0c3818d1105) (w 0x2ab410686cf0dd9 0x1a2e280892e8c7f 0x2022352c46f0bc1 0x49c08c46a988ae)) (q (w 0x22741478085044a 0x129c06484db09b2 0x1f6c452842f036e 0x6cc56186570c46) (w 0x13440ec881706c2 0x6ce404855d08c2 0xe34160826f1309 0x15a40d9862709a2))) (q (q (w 0x1224252849d139a 0x3143038461081e 0x1f0c15286a90f86 0xb0631082c08367) (w 0x17f21c6c2db00ad 0x71414a822501aa 0x12b42ee84ff09fa 0x10640e384a90a72)) (q (w 0x157430881b706ae 0x20541c685188833 0x180419c84f50a02 0x181c24e86430826) (w 0x10e21c6c621018a 0x104c1a682db05a2 0x10be0628607094a 0x132c11685bf0af9)))) (q (q (q (w 0x141c2d989b3147a 0x8b631089cd0c82 0x10bc116827f0719 0xd7c2ae8419102e) (w 0x36400687db1012 0x202c0d988110c22 0x1aa43e184d103b2 0x1eac31a88808367)) (q (w 0xb6c16884390fe2 0x9fe2fd84010502 0x15c3d485890a35 0xce41a682db102a) (w 0x8b4252827f081a 0xd7c2ae8419102e 0xf940ec880b1012 0x134406c800d0fb6))) (q (q (w 0x184435487c3018a 0x6ce0d983e31022 0x124c2468b5f0835 0x19442558adb1616) (w 0xaec00686351032 0xf541688aad0fe2 0x20241f188110c22 0x7640d986a90f86)) (q (w 0x9fe0068818845b 0x29240dc87db12ba 0x1f6c306827e8577 0x1f6a13fca490576) (w 0x18343098819001a 0x345a788188577 0xe3640587db01be 0xe3e168838f0c9d)))))) (q (q (q (q (q (w 0x2541c683eb1241 0xf1c082810304fe 0xdbc1ae84d709a6 0x11a419c841706d6) (w 0x1234372840f0826 0x18d432881410912 0x16142c582d10fe2 0x20242ae8049071e)) (q (w 0x31430384d11016 0xaec0d9874f0d52 0x1f0c4fb822d0f86 0x194431a8b8e8283) (w 0x50440784910f86 0x15441ab83968283 0x8845b041b38c1e 0xc9c0ee81e3024e))) (q (q (w 0x19445e6864e845b 0xf9c065833484ff 0x28ba065c6030bf6 0x165400742bb907a) (w 0x840e1438d8b1e 0x26c2398baa871f 0xb0c0f4864f0ca2 0xb8c13186130526)) (q (w 0xe5e423809b8c6a 0x200a1e3c00d0f01 0xfae14d878105a2 0x21aa200c2d10f01) (w 0x32a1f5c81707d6 0xfaa065c3e5080a 0xa943b043c7878e 0x205c1e388550042)))) (q (q (q (w 0xfae2c48a88878f 0xf1c202c2d70f01 0x10be0648924878f 0x10e62c486350ca5) (w 0x2302239caad13f1 0x123432644a58c76 0xe5c40144cb8c66 0x101440b83c70fda)) (q (w 0x162430b43978802 0xe5e1cb87d4878f 0x10061f18461081d 0x1016311880d0991) (w 0xcb2264c07d06d9 0x12c45e5451b845a 0x1cac31584688b7f 0x122422145fd81ea))) (q (q (w 0x2cc39b840f02a2 0x4c00480110542 0x18ac39d85f10bc6 0x1ac03a8073119a) (w 0x17f4162871d0e52 0x4c00480110036 0x1d42bd8af10e82 0xdc01c807300d6)) (q (w 0xb16395862b0e76 0xb1439082a901b1 0x1ac03a857b15e2 0x182c01b803900e6) (w 0x70c39142c58e56 0xaa439b871d1496 0x4c00480110e42 0xdc01c8af10e82))))) (q (q (q (q (w 0x1bbc27e8a368387 0x1cd42a88357176a 0x241c4b0839d0e66 0x2439b802109a2) (w 0x110e22480130022 0x4c00480110e39 0x2bc422187408bfb 0xe5c30580370072)) (q (w 0x18ac39d81c30c52 0x15ec162872b059a 0x1c74039806b00ea 0x70e00980090022) (w 0x1cd44b08bc9120d 0x197c25888f10042 0x1cdc306865d0b42 0x4c0088009060e))) (q (q (w 0x9d414f82e10c5e 0xdc01c8af10e82 0x1cec1708ba5050e 0x9d414f83070e6e) (w 0x1d0400980110012 0xb1601b803915e2 0xaac26889e50e49 0x18bc16280f501b2)) (q (w 0x1cdc30682e10e6a 0x2413a829f060e 0x2bc43a080130022 0x10ca06cc0370072) (w 0x8446683e30182 0x36439482a5174a 0xb8418387370c1a 0x2bc43a081c3053e)))) (q (q (q (w 0xdc008857b04ea 0xec01c80130012 0x1cac03a807300d6 0x2334006871c8183) (w 0xa8439b83210042 0x26b4152829f174a 0x4c00480370022 0x1d4039806b0072)) (q (w 0x1ca406082bf0e56 0x41c0b0871c8073 0x17f416b872881b3 0x1c7416d86f08387) (w 0x1ca41518725138e 0x44004873705d2 0x18940e187410026 0xe639580c10072))) (q (q (w 0x1c72060c0bf01b1 0x2400880d985ae 0x70c39742c58026 0xc86162872e8387) (w 0x1452059c0b30e39 0x70a013c909004e 0x24008801b02a2 0x268200dc013174a)) (q (w 0xb4438e41c38092 0xca417184338af6 0x1ac00980090022 0x6c01c807500e6) (w 0x4c00880090e6e 0x6e1578729058a 0x1c74168809b118d 0x2400887370e6a)))))))) (q (q (q (q (q (q (q (w 0x1ca401c801b0026 0x77403f81de8037 0xb8c4e3872483bb 0xb6c46387270562) (w 0x84390871d05a2 0xe400980090022 0xb1406c872e858b 0x36600980090022)) (q (w 0x10ac25389930071 0x188c3a0803b006e 0x233422f83e311d6 0x1ac03a807301b2) (w 0xb2c2bd42c58036 0x1d04162872f094a 0x23ac2158623094e 0xec01b83e308be))) (q (q (w 0x233400d80390c26 0x1ac03a807301b2 0x441b984328077 0x1d403980130012) (w 0xc8401d873b00d6 0x119406040398072 0x36446680390e42 0x4c00480370022)) (q (w 0x1d4039806b006a 0x172a004c7290036 0xe5a008c2590aca 0x14b41b040138abe) (w 0xd629685b48037 0xe5a01bc501072d 0x14ec1cb40398a0e 0x1ae2d683968077)))) (q (q (q (w 0xe5a039c53d072d 0x14fc1cb40758a86 0x3662a083968183 0x75a162c547072d) (w 0x18a41cb41d78a5a 0xd8629685668643 0xe5a1b9c561072d 0x189c1cb44338ac6)) (q (w 0x140631083968887 0xe5a0e4c1c9072d 0x16cc1cb45078b52 0x14f62d783968a77) (w 0xe5a0e7c1cf072d 0x14b412b453f922a 0x15064bf839684af 0xe5a2a1c95f072d))) (q (q (w 0x24ec1cb4547956a 0x158655c83968abf 0xe5a2b1ca81072d 0x14b411545679216) (w 0x3f607e83968457 0xe5a0cbc197072d 0x1f2c1cb457b8f62 0x142628483968b53)) (q (w 0xe5a2d6c8db072d 0x10c41cb45af91d2 0x12e629684b88863 0xe5a2d9caab072d) (w 0x29a41cb45b59166 0x18865d883968bfb 0xe5a0eac52d03a9 0x2e541cb46279686))))) (q (q (q (q (w 0x1aa648c83968c53 0x2d6a358c9ef072d 0x4fc1cb46cd8a5a 0x5fe296817e827f) (w 0xe5a0d8c1b1072d 0xb041cb40ff81fe 0xe5e34583968583 0x1d203bcb2b00ed)) (q (w 0x14b621983210392 0x1c74062896d0ee1 0x1cc400480210e46 0x1a2c30387308d17) (w 0x4d2345c0210e46 0xa540db86f9059e 0x140438f80d31202 0x2be45518b310c46))) (q (q (w 0x8439187710912 0x271419a88f70e72 0xcdc1c5837f0712 0x1ce430987310012) (w 0x1c1c19a833711ee 0xe2c1bf8389138a 0x181c3b8898d0012 0x1a2c01087230e62)) (q (w 0x1cc401080b30012 0xb3e1ac8a0e8167 0x742345c18f0c2d 0x2403c41d1844e) (w 0x1b4600488ca80f3 0x92a128c00904a1 0x24414424b8012 0x19e600486788db3)))) (q (q (q (w 0x2082185c0090615 0x241bf46df8012 0xcd6004833486ff 0xe221c5c0090715) (w 0x2419b43898012 0xcc60048330866f 0x45a378c0091035 0x2412d41178012)) (q (w 0x1bd600488a884b7 0x1c237cc0091535 0x243b840718012 0x188600486208e0b) (w 0x2ee2195c0090655 0x2412f47098012 0x1c6e004892884bf 0xca286c0090a19))) (q (q (w 0x2406540338012 0x2600484048197 0x10161f184430c01 0x100220ac0450829) (w 0x34c481471d817e 0x8a433c831e8e3f 0x170c04781430db2 0x10cc0a1c6730ce2)) (q (w 0x10cc06c422980d6 0x167c0d68531063f 0x2a7c516828f06aa 0x1c86069861305de) (w 0x22ea391c06b0ce1 0x19ca392c3e70066 0x6c2393c50100d6 0xcda394c013006e)))))) (q (q (q (q (q (w 0x28d44d1472b8a0a 0x1cbe11285a68e5b 0x14841f381990e35 0x163c2818bc512de) (w 0x150a399c6030aca 0xb5c3be473586be 0x83409547398fa2 0xbe448189070d9e)) (q (w 0x1f4239dc62f04c6 0xef43ff473f85ae 0x1edc11f8b7f0fd2 0x1e6c39f881305a2) (w 0x89c424473f8fa2 0x1ca401b85410a46 0x1d0658e835e844f 0x13e239fc73f0ef9))) (q (q (w 0xac439f44f984c6 0x34432473f8fa2 0x19dc00d806a8eaf 0x10c35147618852) (w 0xa1a3b8ca3303c2 0xa8c09a478185de 0x1ce4409879b0f0b 0x7643e8873f0eba)) (q (w 0x1bc01a808e8f3f 0x1494115834d07a6 0x219434289070afe 0x6842b2896f0f3e) (w 0x204c01088510c0e 0x1f4439f875d0e72 0x238c3c288648f3f 0x1edc0ec879f10c2)))) (q (q (q (w 0x1ce4409873f0eba 0xb243be47858fa2 0x1edc3c2879b138e 0xb263e887391026) (w 0xb240068b5110c9 0x1edc3c2879b0efa 0x204c01088510fa2 0xb2639f875d0e72)) (q (w 0x271c50987570461 0x21443e887b70efa 0x1d7439c88130042 0x8c65c187ff0e7e) (w 0x219209ac00d0269 0xb2439c88130536 0xb7a164cb830ffe 0x8c43cd82c9026a))) (q (q (w 0x204c01088511706 0x1f4439f875d0e72 0x4d63be87d105b6 0x29da004cad30011) (w 0x8c61938329047a 0x2e7a164c35500e9 0x2584246849314a6 0x1cfe169874c8e73)) (q (w 0x1ac2257c367095d 0x124c26f46b185f2 0x18cc03647578786 0x2afc2498a908ebb) (w 0xedc299477d940a 0x124451f47858766 0x1e7e41b844d0f37 0x29023d6c445155d))))) (q (q (q (q (w 0x176c3c247af88ba 0x10823dac41b0f63 0x15743d747b781a6 0x1ee64f8884a8f5f) (w 0xe5a3ddc5571339 0x1b723e5c603033e 0x1f4600c8017001e 0x4d20b2c1650269)) (q (w 0x119409a46818d02 0x1a0e341813488cb 0x4d20b1c1630269 0x128409a416182c2) (w 0x19f633e81348943 0x4d2251c4a30269 0xf3409a449f893e 0x13062608134879b))) (q (q (w 0x4d225ec4bd0269 0x131409a44bf897e 0x13962728134898b 0x4d2261c4c30269) (w 0xf4409a44e189c2 0x138e271813487a3 0x4d2273c4e70269 0x117c09a446388c6)) (q (w 0x5a60b4813488bf 0x4d224cc4990269 0x12ec09a449b8936 0x57e0af81348977) (w 0x4d20aec15d0269 0x5ac09a415b82b6 0x59e0b3813482d7 0x4d2279c4f30269)))) (q (q (q (w 0x13b409a44e989d2 0x13be277813489db 0x4d2275c4eb0269 0x1344266413589e2) (w 0xf4e26883d2899b 0x1a12234c4d108d1 0x15944bd44d189a2 0x129630c84a489e3)) (q (w 0x7fa1fac61907e9 0x186c55741ff862a 0x105622c84148d0b 0x70a0b8c38102e1) (w 0x186c3d641c38aaa 0x1f5609389aa88b3 0x6ca25cc4b90d99 0x18d416141b3888e))) (q (q (w 0x89e00982268587 0xcaa0bec61f02f9 0x14f42e4432b8c32 0x263a30cc07904a2) (w 0x843aa461f8982 0x344e946cd9016 0x1fa626081ae8fc7 0x186c1da87b10d09)) (q (w 0x154441d84450f63 0xed41d987b48fdb 0x15443d847b58c36 0xf5c21d841a8f63) (w 0x188c26083c88fe7 0x13b404684e88fef 0x1f4413882c0811b 0x2dc24f84990dba))))))) (q (q (q (q (q (q (w 0xce4208840b018e 0x18442a187b88fff 0x155c3da47b18f62 0x1f8409f87929007) (w 0xdb4069884b0092 0x155c401842113e2 0xd7c30887b11086 0x119441d8755104e)) (q (w 0xecc1d8843508be 0x1ffc42547b1876a 0x106c4f8836907aa 0x181c1da83b30762) (w 0x155c3ffc4450f92 0x127c274480d8f62 0xf8c51d44e9879a 0x1f441e487b89027))) (q (q (w 0x6bc22188130932 0x19c0328063101a 0x13a41bb837506e2 0x210c3d887c90c0e) (w 0x2c743e8480d904e 0x212c0d783c900d6 0x2034305860d0c22 0xdc4033806500c6)) (q (w 0x1ec4274837706ea 0x13dc30787848c17 0x210c30587858a96 0x203630689f08c17) (w 0x1264141c283081d 0x188c3f6481387ca 0x204c3e883c90a02 0x180c274880d1096)))) (q (q (q (w 0xf2641387b10c16 0x1f22274c19d0db9 0x268c27843c98792 0x27c442584bd01de) (w 0x1f8440587550c26 0xf2415182ad0562 0x1f240d0896f03b2 0x212a077c6030aca)) (q (w 0x18c30686110fd2 0xdd41b8806700ca 0xec43d7460b86ee 0x1ed42a147b18766) (w 0x130441d835f088a 0x157430589f11096 0x209c1e480ef0f26 0x209c3c287fe81df))) (q (q (w 0xf2430580ef1086 0x4fc3f047859076 0x10844f880d31096 0x209c40187b10f26) (w 0x10d423284230eaa 0xed41d9883b0f0a 0xf2430580ef1086 0x108e26087b8827f)) (q (w 0x4fe1e4860b027e 0x4fc1e4c557104d 0x1cb2077c0ef1086 0x4fe1f182c1006e) (w 0xb06406867d1095 0x9c436e40ef81de 0x4fc39a460b84e6 0xda441386030aa2))))) (q (q (q (q (w 0x115c4f8884b0c16 0xec419c834f104e 0x20ea09fc0ef0766 0x104c1ea83e30836) (w 0x13642448775018a 0x3bc1da83b30762 0x6bc1be87548c17 0x18c21a844108b6)) (q (w 0xdd41b8806700ca 0x4fc30580ef06ee 0x182a09fc7c90c06 0x209c22b87c90c0e) (w 0xec452b41af81de 0xf240d783390766 0x209a09fc13f1086 0x3be077813f08ae))) (q (q (w 0x1f2442587e30fc1 0x18c077860d0c26 0xdd41b8806700ca 0x1e6c41b406386ee) (w 0x19f43dc406580c6 0xa943aa406780ca 0x1f84340880b0042 0x19c30686131096)) (q (w 0x18c41b87c900ca 0x19e031879e80cb 0x20dc032844d0581 0x184c4f8406580c6) (w 0x150c3a0838c81df 0x1f84077884b00d6 0x6844dc85230546 0x18c01b806506e6)))) (q (q (q (w 0x13a2032c7c90c0a 0x4c293413f8352 0x130419c86af027e 0x14042f6836908c6) (w 0x1ec4033884b0eaa 0xecc1d8861301de 0x18c41b8451006e 0x1e4c2ae87c90c0a)) (q (w 0x1b32032c82700ca 0x18c41b82a50542 0x19603287e10f92 0xecc1d887bb104d) (w 0x1944218063106e 0x194228882680cb 0x2ac2032c063106e 0x183c1db83b30aa6))) (q (q (w 0xac43c940ef80ca 0x118c4c787e10c3a 0x6c1db80210eaa 0x1943e48063106e) (w 0x6be15687c8827f 0x1d543f08463131d 0x6bc3c987b101de 0x209c00d813f1016)) (q (w 0x194307842300ca 0x3bc3f9883a81df 0x18c41b83b50766 0x18e03380650c1e) (w 0x5d2032c2d70ed5 0x843d4406794c2 0x159438640ef8e8e 0x120c2428600827f)))))) (q (q (q (q (q (w 0xb0623e847e835f 0xa2e2ee828b0a6d 0x1da21b8c019134d 0x2dc1bf437595d2) (w 0x2b9c3df4377833a 0x7242da437d894e 0x2c00a81aa86ff 0xec61e684f28357)) (q (w 0x25321d9c063123d 0x18c4a943b580c6 0xf2603186a2876f 0x1a7a211c0630dd9) (w 0x18c034447d80c6 0x11fe03186a080d3 0x1bca241c0630d29 0x18c353448580c6))) (q (q (w 0x16d6031869089d3 0xdea2f6c0630d11 0x18c45f437b80c6 0x1a2603186ee8c17) (w 0x27ca348c0630dd1 0x18c066469580c6 0x1a7e031891c819b 0x28522b7c0630add)) (q (w 0x18c09546a180c6 0x1a8e0318a8e8257 0x2b8a353c0631525 0x18c55046af80c6) (w 0x1b76031897c8d9b 0x272a0aac06302a9 0x18c27d46e980c6 0x1bb60318a7889f7)))) (q (q (q (w 0x37a377c06316ed 0x18c56e40df80c6 0x1c360318b2e8de7 0x2e7a396c06310f1) (w 0x18c5b0473580c6 0x1d56031899a8e83 0x234a3bac0631461 0x18c023478580c6)) (q (w 0x1e4e0318a84808f 0x2f2a3cdc0631785 0x18c54e479f80c6 0x1ed603188828f63) (w 0x252a3dcc063178d 0x18c16a47bb80c6 0x174603185d085ab 0x278a102c0630409))) (q (q (w 0x18c10047c980c6 0x7ee03181fa8403 0xe1231fc0630c7d 0x18c2f3438580c6) (w 0x106603184188bcf 0x26a28dc0630a35 0x18c116409b80c6 0x9fe031827e845b)) (q (w 0x1cea2dfc0630b7d 0x18c3b8473b80c6 0x8c603182308ee3 0x4ea39cc0630e71) (w 0x13141cf406380c6 0x19f411b824b064e 0xe7e37084228277 0x14043914347868e))))) (q (q (q (q (w 0x9b419086008e47 0x1f8625087828fa3 0x1f8e301896f1579 0x1a0c0b5815f0c31) (w 0x1fa616b87828c33 0x215a0fcc1f90af9 0x5ec38d47e18fc2 0x191c2be857b0356)) (q (w 0x141c4b789110b1e 0x120c13f41ab806e 0xa1c17882f31516 0x1574415457b8c5e) (w 0xce430285ae8fdb 0x15fc3cd836f0f9a 0x19444838a4f073a 0x20ac52280490c5e))) (q (q (w 0xa1c00982f105e6 0x1ffe143880e8fe7 0x1fec169c2d30ef1 0x1ffe3ff880f05d2) (w 0x214c3ff88e30f65 0x1fb440782150fe6 0x1f34302855e8fe7 0x8fc4a1822d030a)) (q (w 0xb4e16987b28fff 0x18bc327857f0ffe 0x3d438c82e90ff6 0x1fb440787f3050e) (w 0xe742b586908fdb 0x169638985a48fe7 0x1e3a1bfc32106fd 0x1e5a389c58f0b2a)))) (q (q (q (w 0x130433a47ff938e 0x20c10248038c46 0x1fea405c3bd0652 0x9041da480d859a) (w 0x12044de818d0472 0x204e0db80490386 0x1e7a40bc3d10269 0x25844ae832909aa)) (q (w 0xb443e6481b8c1a 0x57c0b58078903b 0x92e12585c682bf 0x1d6240fc60d12b9) (w 0x130421448218556 0x64c1a08518904b 0x20a611f8b84904f 0x193c31a8a8d0ff5))) (q (q (w 0x12d43d98589105f 0x7641dc483390a6 0x15ee2bd87ec906f 0x16bc2e083a10d75) (w 0x20cc01b80130c0a 0x12f439146bb80d6 0xd7c58e87128fdb 0x20cc2a1806b0d76)) (q (w 0x6842bd87968d77 0x12d43d98b0f0a46 0x20cc01b80130c0a 0x1aec42b8a1f101e) (w 0x1f94177881a8af7 0xe843c7846b0546 0x1594292896f0456 0x181425a87b30342))))))))) (q (q (q (q (q (q (q (q (w 0x15ec4198b0f0cae 0x20743bc422b901e 0x1e5c35dca130ff6 0x203c25a87b30456) (w 0xe1c44e422b943e 0xbb403e811908fe 0x78400f89bf155a 0x6dc19689c70436)) (q (w 0x1fea1c3c23f0aa6 0x287c4078a8d0136 0x20763dc8b009037 0x16f43168a8309dd) (w 0x271c17086770cea 0x20e611f832d028a 0x20ee37b82a50eb1 0xa9431686450879))) (q (q (w 0x5144e382e10cea 0x20f6312823f065a 0x1ecc41e82a30f2d 0x203c1158857096a) (w 0x20f640d87e5143e 0x1304151883b0f2d 0x1f941158857107a 0x203c25a87b31036)) (q (w 0xe842e0483b943e 0x176c0e345c18a42 0x111403b8459035a 0x1f94253866b0cce) (w 0x20ac1ab88451036 0x213c2bd822b10ae 0x15943ff40779076 0x1ecc33b85c105c2)))) (q (q (q (w 0x1c4c50f880f096a 0x215c32086430f1e 0x20cc30285f50456 0xb94305466780ee) (w 0x12a4545814b0cd7 0x20e419689c70b0a 0x1e5c222864f047e 0x189440787b30aca)) (q (w 0x18b4422881b0fca 0x12d450f86450ff6 0x1e3c41583570722 0x8ac42b86410c86) (w 0x20ec427857b1066 0x22c000407780ee 0xe9c3cb82a50b96 0x148c29081a10742))) (q (q (w 0x1e3c33385b100ee 0x190c32086450e26 0x20cc30284b50bea 0x1f9450f822b10ae) (w 0x128c3c740779036 0x7fc25e87790002 0xa943ac80a102a2 0x271c170867502fe)) (q (w 0x76411f832d028a 0x189413688330c0a 0x8ac42b881b0fca 0x1ecc03b857b1076) (w 0x22e50f880f096a 0x22c3cb83b91041 0x50c2d588fd096a 0x8ac42b80770c4a))))) (q (q (q (q (w 0x287c407881b0fca 0x84c0bf408b9066 0x18944e382e10cea 0x1e5c4158357088a) (w 0x12d43d9808b0aca 0x8ac42b88330c0a 0x1f941368a1f101e 0x20ec422884f1036)) (q (w 0x20ba03bc0770af6 0x1e203bc0770afe 0x1dc3e6408b82c6 0x2862a88a6c80ef) (w 0xa3c14a82ed0d99 0x5fe2c485148287 0x20620ffc4e916f1 0x8ae010821385ae))) (q (q (w 0xb8c194814d0409 0x2064559876304c6 0x1fa43f782b103b2 0xe860d0896e8723) (w 0x2821c8c2a30721 0x1e21d3c56d0ad6 0x118448740918122 0xed437282ce8773)) (q (w 0xb3e06980cf0792 0x231225ac3cd06a1 0x1943df456d8d06 0x199e16587688af7) (w 0x1b361b783990da5 0x106c1ad86e50b49 0x23c433085d70c6e 0x13621adc4ab0882)))) (q (q (q (w 0x20436645a5810a 0xd5406c854906b6 0xf1426c81ad0b3e 0x88c2eb841b0a62) (w 0x21c406b89050522 0x23c431c86610c6e 0x20625586130882 0x11c0258003037d)) (q (w 0x1a5c363839906de 0x11f4034817d0dda 0xf142a484d90102 0x88c1aa853101b2) (w 0x167c148841b035a 0x3542eb86390c6e 0x23c4330890501ae 0x12ac220861310e2))) (q (q (w 0xa2420e404794e2 0x26f4003404b8bbe 0x2060ed8249031a 0x276406ac5a509b5) (w 0x10dc5b1844102ee 0x184c1eb84910096 0xbfc18084ab0882 0x182a025c62f008e)) (q (w 0x5541e180d3176e 0x136c06a84d90ad6 0x12ac22086130e16 0x11c17f830105de) (w 0x1f04166876881ab 0xbbc3e182f902ab 0xb2c5b6417d808e 0xbe4177815982b2)))))) (q (q (q (q (q (w 0x1dba0bec17d008e 0x20343bc41418282 0x35424881bf901e 0x2b6c02382f905de) (w 0x6fa06ac6130956 0xbe417780d50096 0x20c36e4047808e 0xca432e85a30faa)) (q (w 0x184c1778287116e 0x12c4095404b8c5e 0xbe41318903094a 0x241c1ce804b02b2) (w 0x1da407a817d12c2 0x240c0ac404b8c5e 0x356025874301a6 0x28b41478531050d))) (q (q (w 0x112406a82ef07f6 0x1da4025874301a6 0x3561e684ee8097 0xf220dfc46709d9) (w 0x200a0edc2430476 0x8d409b42498db2 0x23427686790db2 0x188c23188030ce2)) (q (w 0x8d61f38334826f 0x5760b3815d00f1 0x117c1f186231049 0x4e630781388513) (w 0x187a17fc5650fa5 0xa8c3e7430188c6 0x1f341c787d686b7 0xf162748aa88787)))) (q (q (q (w 0x15f220dca8b0c15 0x129c09a40398072 0x11f622f88b4886f 0x34c1f044ab81d6) (w 0x10dc59f409d813a 0x13a40688aa887c3 0xd5c5da841f0d0a 0xa940774437888e)) (q (w 0x136e15287a281df 0x1c9a077c0ef0f45 0x19f440145a38cfa 0x1ef400687668b4b) (w 0x187e1ab8a748bbf 0x3bc3d985df0f45 0x11b42b586888bbf 0xba44ae865d1122))) (q (q (w 0x241c1ce8b9d0f4e 0x177c306862f12c2 0x1e8c07784db0e8e 0x88c0de40ef8f52) (w 0x168a26dc5330a6e 0x117c53d45df8c8a 0x18e613b896a8c6f 0x3bc3d182d70ecd)) (q (w 0x19862ae8a1081df 0x1a5e30985531155 0x1e945c3809b0f4d 0x3be36087a901de) (w 0x8e00e802303bd 0x108a366cb4d0f75 0x1e8a369c6310c66 0xe7c1a440ef81de))))) (q (q (q (q (w 0x1c2e311847c8ddb 0x19dc2b384c106bd 0x159e33e806b0866 0x1162389c06b0cf5) (w 0x17ac5324747894e 0x141413d86008ecf 0x288449586948f1f 0x168456d47a38206)) (q (w 0x1c622d0c4d50c16 0x2c08d47a58042 0x46e05f840c8017 0xa3c25380c90dbd) (w 0x7ce0db82ef03e6 0x1fda2b8c5730ae1 0x117c20747a78cfa 0x199427547a987c6))) (q (q (w 0x176c2f3466589e6 0x4ae09589028bcf 0x1ac23d9c3e308d1 0x1ecc20647bd8c76) (w 0x11c3f247b38826 0x9cc1c54047909e 0x1a1c59a89a304e2 0xe2e20986230802)) (q (w 0x22a343c1830825 0x117c286408b82b6 0x8a403885c282b7 0x151c280806b0866) (w 0x151e11081bc8453 0x1ed23eac22516ad 0xf661fc83db07b2 0x5fa1fcc7d5064d)))) (q (q (q (w 0x1eb20bfc4f70aae 0xf7c034841f0262 0x88c26d8b750d8e 0x88e30783570a66) (w 0x238c265868f03fd 0x1a3e101850f0b12 0x1b1e0a5815308fd 0x1a3a3f4c46d09b9)) (q (w 0x1362347c17f0676 0x6f223bc47708e2 0x13620b9c17304ca 0x13a223ac47508de) (w 0x13a223bc4770c62 0x5cc2f08475155a 0xd942ad85350682 0x1a3c299836308ee))) (q (q (w 0x155c27b817f0676 0x137a0b9c4570c1e 0x54c1e443418fd2 0x2ab424283410296) (w 0xcec0b986c50d92 0x13dc347853306c6 0x183c2ab845702fe 0x1bcc0c581bc82e7)) (q (w 0x1b1c1a085891246 0xd942ad81730d86 0x1a3c299853506c6 0x13dc2ab860f08ae) (w 0xfe20b9c17f0676 0x155c0b9823b09ee 0xaac3a441738c1e 0x6f62b884e882ff))))))) (q (q (q (q (q (q (w 0x1d6a1b1c557104d 0x1e5a1b2c75908be 0xfe63cc87451586 0xaac23ac2a30e91) (w 0x19f43b0447787f2 0xf8c3b186230982 0x1d643ad836505de 0x1f5a1b2c2e10e96)) (q (w 0x156e17784d98722 0x156e2ad88e30fdd 0x130421485f70b49 0x1f3a214c4630c46) (w 0xb842ad84290562 0x156e00d847706ca 0x1e2421482ef0f41 0x11dc1b2855b0f32))) (q (q (w 0x1e821b2c2e10036 0x238c26c442991c6 0x117c45244298852 0x11dc41b879688ef) (w 0x80c21486230982 0x16a214c1730036 0x217a1adc20306b6 0x10a43cc835b11c6)) (q (w 0x5cc4a1832906ca 0xd6c35e832c86b7 0x21b40c5822286b7 0x11142ab832d0486) (w 0xd6c1b18943128e 0x344305422389ee 0xd5c342842107ba 0xdb4042810281a3)))) (q (q (q (w 0xe7c1a5435b808a 0x56e1f1815a8697 0x205a1b1c3bb0791 0x19d418b86d902ba) (w 0x1d221b2c5e50bc6 0x125427d436d8042 0x9f4398439f814e 0xf8c32285a9080a)) (q (w 0xf764c080ee8777 0x1bca214c45d0f8d 0x130431984fb8926 0x86c32a87d70c9e) (w 0x156e07788e30b12 0x1f1c05085db08b1 0x1f3c39386730b3e 0x129c30984c10cfa))) (q (q (w 0x7022b8c5e50bc6 0x16a637981c18926 0x1c32347ca970436 0xa5c2c58585152e) (w 0x132c27d86548d7b 0x1f4c265c5890436 0x13ee35e87cd0c06 0x122433e808d0491)) (q (w 0x19543eb845f0f82 0x156c471860910fa 0x1794101850f0b12 0xd94072408d89f6) (w 0x19c423185b1085a 0x130433e87491006 0x180c3e683c30042 0x178c142808d0fa6))))) (q (q (q (q (w 0x1f0c27d85e90bca 0x1f1c0948458811b 0xb8419383290e6a 0x17942f187230cea) (w 0x83436787cf07ae 0x1f3427d83c30cfa 0x35c39a832681cb 0x129c2b8866305c2)) (q (w 0xf0c367820d01ca 0x35e3e784fb0f9a 0x5143a484650cc9 0x1b64194894907a2) (w 0x15c433a40e585c2 0x12242ec867d01ca 0x195432787d70f82 0x1f4c2c488e310fa))) (q (q (w 0x2343e780d70c06 0x1f0c27d85e50bc6 0x1f4c2ab87c6811b 0x99c06d81da81af) (w 0x6b41478291024a 0xca43c382ff0362 0x143c30989c7064e 0x243c1dd40db806e)) (q (w 0xa3421286bd0f9a 0x1f0c2a187130ace 0xdc3228443011a 0xa1406d82e1056a) (w 0x1f043c087d70f9e 0x36e07a87c30136 0xcf438686370f99 0x122428a83390676)))) (q (q (q (w 0x193c32a85d50c66 0x1f3c04685890aae 0x1c4a046c7c3155a 0x271c37b82e10982) (w 0x36c3a4805b0f0e 0x1f043c087d70c8a 0xa1410184430136 0x2343e987cf0f86)) (q (w 0x11b439a408d8f8e 0x258419489f50b16 0x18bc483881f116e 0x2f5206dc61305de) (w 0x4dc06482e10912 0x118c33e842b0cea 0xa243e680210e92 0x188c00d86130982))) (q (q (w 0x36c3eb86450f9e 0x1f0c046809b0f82 0x23454b85a8811b 0x1cd2046c7c30436) (w 0x396194832d05da 0x17542eb8979038d 0x4de1ab84450c26 0x3940d8c0850991)) (q (w 0x193c5da858b0c16 0x15441ab81370ca2 0x1f5c322867d0e4e 0xb8c17782ed0f82) (w 0x184c556821b05c2 0x23434787c7088a 0x49443840e58f86 0x1c843eb41258252)))))) (q (q (q (q (q (w 0x1e1c09286ef00b6 0x111407289c70652 0x1f0c046868f0f8e 0x7e2046c2850406) (w 0x1e42858b450b56 0x131425e8731139e 0x13cc27688a3079a 0x39623286031766)) (q (w 0x5dc1aa81e50a85 0x182c03d80e50f9a 0x15fc2c4858b0fa6 0x2ab4328864f0912) (w 0x39625689e880f7 0x258444884890f51 0x183c3fc412585d2 0x4de0cf80ee8253))) (q (q (w 0x5de3ad8021109d 0x9fc319881d0d45 0x224c077419f955a 0x796010875e83b7) (w 0x6400780170665 0x66e0cd80ee83f3 0x141c221835f01b1 0x12fc12842498ac2)) (q (w 0x1a0c30c85cb09de 0x12fc02a809084cf 0x57c27984ef08ca 0x17c29e85bb0b72) (w 0x10141af82cd01b2 0x192434183810de2 0xb420940558932 0xf9402a834f0a4e)))) (q (q (q (w 0x15601b86030932 0x4aa02fc87d02b1 0x98c31a887d152e 0x124c4b0409185f2) (w 0x159421f40918122 0xa3630789448257 0x1bb217fc499139d 0x253c318839b004a)) (q (w 0x1b3c328865512ca 0xd962cb80ee8677 0x1a221c0c62b08ed 0x26c5c443bb88da) (w 0x241c2c484750e96 0x229c00d847a8787 0x17bc5d689a311da 0x10d447e85230a4a))) (q (q (w 0x6841d088810c06 0x6043a485650c06 0xf0c3af82150c5e 0x10d453d88a68787) (w 0xba45e2874c884b 0x129c25d865f167a 0x1d2c37a862b114a 0x6c22b83e303e6)) (q (w 0xd3c1a68753114e 0x8544b08489084a 0x1d14306862f086a 0x1d220f9c1810786) (w 0x1d7c58280ef039a 0x6041e181f30e8a 0x60430387488303 0x90c1024181842a))))) (q (q (q (q (w 0x61451781d2839b 0x15741b7822d0672 0x18bc32884890ea6 0x238c3af86030afe) (w 0x21cc3a1823f042a 0x250c483820105e6 0x74e0c089c714aa 0xd7c31086850ea5)) (q (w 0x74c1f183e70eb6 0x1d143cf846d08de 0x18bc32883f108ea 0x1d7c30189070afe) (w 0x60610a818111c6 0xbbc4a8821b0ea9 0x60631781810e96 0x18bc56b82f1050d))) (q (q (w 0x18343aa865e83a7 0x806174873e83e7 0x18bc0e9874303e6 0xcb20c0c18101de) (w 0x18bc39c827f0dd2 0x15ac56d41f383a6 0xcb40a984d50f26 0x54e249860d064e)) (q (w 0x183419284d50cbd 0x8141008328840b 0x1d0c0f980ef02a6 0x60454b8651120e) (w 0x14ac5b341538c5e 0x69407741818686 0x1d240068742834b 0x1c8a100c60d0ec6)))) (q (q (q (w 0x17d459d867d0982 0x18343b186110eb6 0x81610087590c1e 0x85633e84c10ced) (w 0x2cf44e3825501dd 0x85458e82e10cf2 0x1d1459d87a70cfa 0x1d8c035820501fe)) (q (w 0x183c308875b0c1a 0x85207fc2010eb2 0x3fc3a7830f02ea 0x1d6c2e682010eb2) (w 0x18343b1806b0c22 0x16542e040ff8c1e 0xa32102c0130403 0xb8c405422d86ae))) (q (q (w 0x54c3a7425584c6 0xa1e04d8b7284ff 0xbc63a488ff0e9e 0x8c1fb82190769) (w 0x244a07bc0f901ee 0x21a207cc481003e 0x123423682890cb6 0x17542e8869110a6)) (q (w 0xd8a179c39d09fa 0x86417988130482 0x1944327885b01f2 0x13fc06980cf06aa) (w 0x21d444e85390baa 0x184c58f86970a9e 0xbce17881b70aa6 0x65217dc06905f5)))))))) (q (q (q (q (q (q (q (w 0x65604189310046 0x3dc17d83251261 0x154c0e18813032a 0x3de10c80cf036e) (w 0x120c01f80230915 0xd6437186e7000e 0x3e410c80cf01ee 0x2392011c553036e)) (q (w 0x1b7c38584a70cb6 0x291421a88a707c6 0x175427f83550046 0x1a5c29c88750192) (w 0x154c3098b1f113a 0xbc4179850f036e 0x154c069889c81ef 0x143c01140f9836e))) (q (q (w 0x1a5c27f887505e6 0x3dc22d8539163e 0x2274178861301f2 0x22d2011c1b70aa6) (w 0x3de23086230036 0x1944545839d0c15 0xbac07cc64f152e 0x17540db889d025e)) (q (w 0x1f4a0cac69709fa 0x10643e742f185ae 0x1dea179c7c701ee 0xbee3bc80f70b9e) (w 0xbec16b82f30f99 0x1f5c4b387c085e7 0x56217dc2d7059a 0xbec3b4878312ce)))) (q (q (q (w 0x8c0ba814105e6 0x227406486130a72 0x1a5c2ea81b70aa6 0xbee43e89c485e7) (w 0xbca126c24d09b9 0x6562a98875032a 0x3ba179c55310e9 0x13f435342bb8576)) (q (w 0x115c22083590dca 0x6dc29c86970baa 0x6560ca86130aa6 0x1f1c192c3570a71) (w 0xabc01143438f9e 0x250c3a081e086c7 0x2e741e1c553047e 0x204404d82eb0ffa))) (q (q (w 0x227409780f506c6 0x6dc011819510ea 0x1a6a1b1c7cf0aa6 0x184c2a981b7064a) (w 0x154c309834306c6 0x184c1a14425836e 0x2e721a1c1b70aa6 0xbcc3fa82ef070e)) (q (w 0x6dc19288090136 0xd8c1a186130aa6 0x19142d24325884a 0xb8417787c10fae) (w 0x65419282f31272 0xd8e0ca86828687 0x1a5c30e85d51159 0x65419284630c26))))) (q (q (q (q (w 0xe8c4e743878046 0x13b409a86410c86 0xe1c3eb84c11006 0xc9423182f305c2) (w 0xd8c011819502d2 0x23ca1a1c3430f86 0x118c30e436385c6 0x118c260861c870f)) (q (w 0xe8e0118195064a 0x8c0ca83870649 0xbac1e18afe864b 0xbcc01180f5036e) (w 0x175432d81950746 0x65630984a70d2e 0x20140ca82cb1031 0x4bc34b85d50cb6))) (q (q (w 0xd0c0db8613052a 0xc9425383a305e6 0xc962ee8696832b 0xc940ca82af06c5) (w 0x8c1a182f30746 0x65616b87d68047 0x26d41b182f38f06 0x98c44b81b7064b)) (q (w 0x1f3c21d807a8687 0x1ee31a80ef0d9e 0x130403d82d90ed1 0x5a43408677094e) (w 0x14bc53e407b8f86 0x204425383d70876 0x167c33e82150cee 0xb8431a8343070f)))) (q (q (q (w 0x8c1318939112e 0xd0c03d82af0c26 0x24ac49c80230b3e 0x98c44b82f705c2) (w 0x1b3c0ff407b8c26 0x1dea0ffc20d155a 0xb641d1c74301a6 0xf0e34086770982)) (q (w 0xe1e2cf8613070e 0x3bc1c3897306c5 0x18d4170826303fe 0x24ac49c802300f6) (w 0x225c0db8295136a 0x10b203dc61304c6 0xf8c22f86230982 0x1d220ffc80f1022))) (q (q (w 0x1d3c1c3c74305ae 0x1dc4120811887af 0x7fc1e180ef155a 0x167c1eb8b1f01a6) (w 0xb844da892b1272 0xa54064889705ee 0x3ba0ffc1b704c6 0x154c41a82d91026)) (q (w 0x7fc3b183630f06 0xa544da80230aa6 0x184c1318897036e 0xa402941ff80f6) (w 0x13cc20681070112 0x14e23284a10176 0x14c044c2af0ed1 0xabe340807702d2)))))) (q (q (q (q (q (w 0x1dbc0b0867d00a5 0x3240ec82af101e 0x7fc1928263052a 0x6dc44b893900f6) (w 0xfda029c2630c26 0x50203dc04316f6 0x7fe02989390cfe 0xde431e85750e29)) (q (w 0x1ec23f81190d66 0x20203dc2f704c6 0x11fc0f081df0daa 0x1a60a780fb00d2) (w 0x7fc33b84a700f6 0x8c2cf8b1f08b6 0xa544da892b1272 0x98c44b82f705c2))) (q (q (w 0x184c2a981b700a6 0x20449c83d68103 0x6dc2a980688103 0x124404e81bc80d3) (w 0xd0438187010926 0x276069824d09be 0x464021808707ed 0x274269864d0ad6)) (q (w 0x116c31a806900f6 0x8c0408763163e 0xa544da892b1272 0x14c131889705ee) (w 0x1a63098553036e 0x1ee02989390281 0x98c14a80c901ed 0xb5c3e787cd036e)))) (q (q (q (w 0x115c22087730103 0x1dca04ec613089a 0x1de407b877b0832 0x6dc13182950192) (w 0x20207bc09d0c26 0x3dc16b87c70832 0xd0c03d809d0c26 0x14c375805300d2)) (q (w 0x1a6214874880a7 0xcc203dc3310821 0xf8c53d88a3005e 0x4cc1e2408188c2) (w 0x1304276409d8eaa 0x118c27640f788be 0xfec1aa8628837b 0x784104864e83ff))) (q (q (w 0xf22104c0490cc2 0x90411c868d0372 0x12044de818d164a 0x6dc02481c31026) (w 0x196409983028387 0x98c29b83590e7a 0x1b5c37180210bba 0x9043b84239844a)) (q (w 0x8e414a80cf076a 0x2c7c0c68007044a 0xd62067c187036e 0x714147853701a6) (w 0x61c00386e3019e 0x1e0db8b1f031a 0x2c9414a82650471 0x77452f803f059e))))) (q (q (q (q (w 0x11540e1800703be 0x6dc2a98b1f0046 0x8f40f140078c26 0x1a6426f86c7009a) (w 0x1f24289834509d2 0x259454586cf00c6 0xa740c0844b0caa 0x21f40f7403f8922)) (q (w 0x80c16e40cf840e 0x77616d80ee8387 0x3ba0efc25301dd 0x164407741e38b32) (w 0x8e610182de83df 0x3ba120c59b01dd 0x80c0fe42118422 0x94e2c980ee83fb))) (q (q (w 0x3ba0fac1f501dd 0x7c407741f783ee 0x17602e80ee83e3 0x3ba132c92d01dd) (w 0x13c4077429592b2 0x87610e80ee853b 0x16a02bc20300ad 0x47c077405b8406)) (q (w 0xabe101844e823f 0x3ba16cc5b301dd 0x65c07740fd81fa 0x32e06580ee832f) (w 0xdc216dc7cb01dd 0x4fc07742dd8406 0xb7e1018836827f 0x3ba09dc13b01dd)))) (q (q (q (w 0x92c07741a7834e 0x15610180548497 0x102a077c12b01dd 0x2052095c3a9075a) (w 0x2cc3a841e583ca 0xbde00b800f0407 0x1d2a181c1e510a5 0xc963ed87e50042)) (q (w 0x15f21a0c56512dd 0xbda0fac50b03ea 0x151c29a42f78032 0x8441543438e5e) (w 0x155453643458ea6 0x67e374819e86b3 0x148457d802d0da1 0x482016c36507ba))) (q (q (w 0x2c0c36943638222 0xf341e543718d5e 0x20644a181dc86f3 0x1f5c1c887a105ae) (w 0x2e1441a43918f06 0x1f821d4c55f030a 0x141c5d343ad8042 0xea62c780130752)) (q (w 0xeb4179c2f31031 0x13bc25d8466875b 0x8ac3eb43b589e6 0x2d41b1422b8f06) (w 0x13cc19c8b4086c7 0xb021e1c45f0c6e 0x1bc402a85c90076 0x12fc1b2880504a2))))))) (q (q (q (w 0x21427782670f46 0xce41a7836f0782 0x5c457783e50826 0x4c01b83a9014a) (w 0x217c0698af30202 0x1e84024855d0786 0x514191868309b2 0x20d430183ad0722)) (q (w 0x3d4115885711ca 0xb443eb403b8c26 0x1e0c40c809b100a 0x8fc02e403b8076) (w 0x6b403c836303c2 0x1c1c11a810f1346 0x142435480750a7a 0x4c01b832100e6))) (w 0x180c3d4885f06ae 0xd541a788350aba 0xab 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(3,3800412115392084123673),(4,77380661420849020255346832),(5,981886983952621701),(6,1148535015250239645),(7,128657491853445),(8,9445795941159391469737),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,1630311),(15,468400752277372933),(16,5704785945),(17,60480052191273),(19,3984965150914137309189),(22,604184865318384903032535195692),(23,9003002018649834406021),(25,1031440325292630162),(26,1144045712696524903),(27,15369789542),(28,9224444023324234039398),(29,9371977383034795515929),(30,8560081976655387877385),(31,257522057127369080366147379224),(35,7896161326732772384852),(37,85770430505015),(41,56628808704041),(42,1557186847761739664633907231566604104392136250758116220936),(43,8412580081103282741285),(45,9408659225637147746329),(47,12147589184),(49,217710416633932),(50,106115087376438),(51,837769592759296054),(52,12080840793),(53,17114718310),(54,240188176235921611682650202128),(56,106114751733918),(57,9076870068534930620518),(58,9076843043636752203878),(59,17181605972),(60,11678236816),(61,604180029024783584518598705284),(64,9003002018100078198937),(68,12953288857),(69,95668317429856),(70,105565196312621),(71,1153052362330144913),(72,69825498406967),(76,5598247143644374306629473311858710),(77,4362559543),(78,2555846082366163931526489551781912),(80,4353927053985891147849),(84,3247009785483343634437),(89,729663412841750553),(96,9076870068534930358374),(101,69218862436262611849871404),(102,26295833830209098598187012),(103,90068884478223824697204770),(104,160630891546948053393114602613965475487760),(106,9445732885816604360800),(107,15302295657),(108,1071984267951915110),(109,69823350890541),(111,25993897577256564964868112),(113,9076770979995400216723),(114,35666890743346461774700575),(118,968374536876777616),(119,1112518865701904428),(120,963857191877664914),(121,117659959255191),(123,77380661285723988869513312),(124,36876148644874717323665438),(126,125906228920364),(127,100615515463704),(137,463903200232415267),(139,986391133604241540),(140,4649079464410648657936),(141,8117540287062857916569),(143,9445764404414980104236),(145,4501537032622733451283),(146,604179726793049438437383823385),(148,554003234286264358),(149,9003078579843499704525),(150,1581100),(154,9445732883617782431840),(155,125905424130092),(156,31435871735624143372337174),(157,9408911431616407543852),(159,1031423831812890668),(160,105559626350633),(161,2393485282060431514285922089877513),(169,83571407069208),(170,12953485370),(172,12147228730),(173,64987621689283748714471479),(174,95668317397088),(175,106114550341728),(176,88521223381088),(177,88521223315552),(178,106113677893728),(179,88520954880096),(180,106113677860960),(181,106113677795424),(183,468400752277348360),(184,73753109117679898526916813),(185,3800484196077745479725),(186,8188076117),(187,963886878691082305),(190,69825498636343),(191,100617394921496),(192,454914145805574221),(193,117110874480704),(202,139650930024574),(203,842266049990410284),(205,125905155678252),(207,29318849450108710600155169),(209,8560320698775009304709),(210,125906229436460),(211,8707894651364685422636),(213,604185772123488610947104571494),(215,9076897086833690034331),(216,3837319124235667644433),(217,77380660758732454326886425),(220,396351403905458184),(222,77379443800615120482279520),(223,633892403614634591978979000416),(224,6510190637),(225,105565599989805),(226,54429986775078),(227,463924643527991334),(228,100616656707686),(230,19647332230742733167632424),(231,100617059360870),(232,819752450236145826),(233,8523358255),(234,41543162098845212495303009005561208935),(235,100067035111527),(237,1044961022799421484),(238,12147990572),(239,11879653420),(241,15906480172),(242,1026926278358106197),(244,549474892626935839),(245,36876296268389996135145517),(247,15906725932),(248,96218744381484),(249,69825498456109),(250,9224444023324233981996),(251,129205167022124),(252,128657491853511),(253,302093036734698111710867800108),(254,837765199679471661),(255,574442565386721367666364702745),(256,77380255538428507475165389),(257,729666712316706881),(258,77380255538426858006224998),(260,36876074749801035976720409),(262,5704884269),(263,98962959425607),(264,8707655929794820931628),(265,1144013821691543616),(266,1148548761293144160),(269,35737819275309),(270,9003069581441411350572),(273,31133566426178101128306720),(275,631423173218435065798873907302),(276,9445881521099062452326),(277,139646433140761),(278,495452590638293065),(280,29016618026726400930799632),(281,75869098223371226418159803),(282,117112149655684),(284,105565599793197),(288,130307497500716),(291,4832313388),(292,129208186880102),(293,9445804952206936621100),(294,866596112242148767599620784158),(296,12953460894),(297,130307900350508),(298,35738087776296),(299,11275149415),(301,11879653534),(303,574473397312222656696186904738),(306,1031441426414854188),(307,584377824357790933357278576736),(308,4501424438782214946858),(319,105563317854232),(321,9003002018649834406069),(323,83567246237720),(324,1148536116775272544),(325,35667149065308140458106903),(326,60480052568134),(327,34088551759894),(330,8560320691627646812204),(331,7248552021),(333,69825834000443),(334,125907236102188),(343,125356808568877),(349,73752924587170620545196076),(353,34088820293658),(354,9076870065234516426854),(356,9076843043634604195911),(359,160630559239894627827267003932194306654212),(361,116560782589996),(362,3578961114515022086169),(364,9445804952204318916652),(365,8707894644214906798124),(366,70730204146705235390537773),(367,9408794333625968861209),(376,125357278863460),(377,17046683712),(379,1053962173263577153),(381,1053962173263855724),(383,8634071639125399076960),(384,9408807860375689306208),(385,1026937276159164516),(389,106115691372688),(390,5571448186699267104850),(396,57181383008297),(399,1071965574308085862),(400,16577388646),(402,954868686333870134),(405,65289927304967415438729271),(407,15302434957),(408,108312768168068),(409,109412279795844),(410,116009349562500),(411,124805442584708),(413,450410546178203720),(416,1099007517063979172),(417,4081436564332337578954449468059242113125384226),(418,116558433681473),(419,32039855012065095822385156),(421,32040223973972566092587012),(424,116561924366468),(425,125358017388676),(428,35667370426252420283179049),(429,31435318265738588806365201),(430,179227241136199),(431,1753287),(432,128108406833255),(434,15906676780),(435,396351403905458196),(438,98966247743553),(440,26575937633),(441,128108473950310),(442,117110069280917),(443,69218862409250361008365700),(444,9445777926760680521824),(445,222658218901580),(446,7932991763387238834230),(447,1071982617677865062),(448,8191322759758202986592),(450,30829600855720030204313616),(451,12953255960),(452,120407396073604),(453,23295470270264725315641693946623955590818368225412),(454,130307497607301),(455,116556756066369),(456,17046683680),(459,9003074083387744747622),(463,250093812281182046009059090436),(464,9003069581441411489961),(465,963856092365250583),(466,1153052362061488304),(467,4353922552585622577225),(469,14228693133),(470,1144035809843478553),(471,887268507200036900),(472,9445723876418326364256),(473,38083487868852574695440400),(474,633891799114822287118694547552),(475,3800475185030400983044),(476,8449577176790941769861),(477,3911142141423696642124),(478,35738087776304),(479,272378244514519284621179805721),(481,348489689643574917922082691921805425844232),(482,38085074460002242498494494),(483,454910296507916324),(486,14027432032),(487,3837377684775725506565),(488,14026940512),(489,114912656490593),(492,262471096869361559476845690884),(496,5192831711501844954797100908585033),(501,57181383196717),(503,6778478637),(506,69826370822199),(507,2109588495269298967992738181750792),(508,59848580335907143879557144),(509,3247018808627530489881),(511,50033685340228),(512,9003002018100078125204),(514,75566866754954021261688934),(518,990910679573102740),(522,3837359656632313913361),(524,31133418919791601765507113),(525,262472608100382515612715655198),(529,217710416576588),(532,12080324633),(533,999917878962077846),(535,680083678659026964),(536,1153061708111528038),(537,15637749862),(539,171521921191281275747487143581850997956633),(540,55531511701549),(542,7822257244754672566313),(545,16577650790),(553,3136275277845557878804),(556,463922444504809545),(559,119311441764448),(561,119311441272928),(562,119311307055200),(564,119311374155873),(569,21103969179241865408069809969553580062),(570,100616656584728),(571,9076798001594171441248),(574,9076766475296261193824),(576,3800358068347996520473),(577,224853215133712),(578,224307486343244),(588,121510733455456),(589,121510732996704),(591,121510330736736),(592,121510330343520),(593,121509793472608),(594,69825297080375),(596,4353868500592994476102),(597,74356870965626973914816608),(599,314473646569853334954107412500),(602,954878033189175392),(603,6778363945),(604,7895909081720715673622),(605,122610245099616),(606,140202699612256),(607,122610244640864),(608,140202699579488),(609,122609976205408),(610,140202699120736),(613,454916893040893997),(614,1144036915529629793),(615,1144036915530088606),(616,141304291393633),(620,17047036030),(621,5963320608758734235036160794886178),(624,122610379268192),(625,122610110832736),(626,141302211158112),(627,141302076940384),(628,216061149134924),(629,8191345279406278180960),(630,9445732885817342558304),(631,9445732885816805687392),(633,9445723876418527690848),(636,531478637602889783),(640,17114783846),(643,16040943718),(646,65289927304967419196825655),(653,31435613377602877586178072),(655,14362771575),(658,1062977070777794724),(661,553993337607725124),(662,1017922379719188582),(669,140203773485158),(670,16040452198),(671,9003074083387744739430),(672,9408902454660233035878),(673,140203102093414),(674,990909029164671124),(678,486445391383535689),(687,1099008066819752038),(689,855784545454309478),(694,8781713156154108223584),(695,2474723869777703130305468794388498),(699,7268485587786690797638),(700,1112510068736827588),(701,12953501750),(718,1067481769849749549),(720,172883050598102944603109111441633392705552),(721,1148555356684468320),(723,1648386740300103726),(726,1148555356886458470),(727,9003074085041038983270),(730,220459195646028),(735,4685905392519095156781),(743,85768819892295),(744,56631493304364),(751,1148522371134308448),(755,262474724126444760328699133956),(758,213862125879372),(759,1112518865903722660),(766,1031433178601300070),(773,3911115109377417396240),(779,486444290798067748),(783,33249297426088779861008406),(784,73753182891128349166551142),(787,7010587004609315913830),(795,9003002018100078477408),(796,75566940623002805772673187),(799,26575806509),(816,328785315336847385),(817,51682885672982),(819,12953542812),(820,1004359347591618633),(821,262470491963639815253252096016),(827,1153061708313116862),(828,140200551833744),(830,17249067104),(832,141304358510688),(833,17248559200),(834,3800452665933491224649),(835,73752592523266994365530176),(836,3911142140323983687756),(837,3984951630217771065385),(838,218255339962372),(839,53330676473901),(840,4021867644610805334060),(841,15301681193),(842,3542063117819367899152),(844,3252489),(846,3350797),(847,38083524784860919274651664),(848,3911101602428839280644),(849,32040113293503725050454064),(850,4501537032623471943730),(852,1108014716520284262),(853,3252501),(854,3252503),(856,609136625364445089288950341687),(859,3350811),(861,7821991490589376749609),(862,436895897461645357),(863,1062977070777917636),(864,12953493548),(866,3252519),(867,1765464384605634593),(869,3219755),(870,2109620692289638961264785891672068),(871,745557),(873,26576117836),(878,3541982045879048273936),(880,3252549),(882,3252551),(884,1842025578270933025),(885,6510256187),(890,108314177724548),(891,436884901003075609),(892,66498890031626628634001540),(894,3837138964855463813125),(898,73752592523240602864861316),(899,1144003375592931454),(900,73752592536779443454361757),(908,1026937271796375576),(909,108312969625746),(910,9003002018100078354585),(911,572004985391734809),(914,8560320693827207323829),(915,1153061709118160998),(916,140203101831270),(917,125909316288644),(918,1807988108998335512592),(919,1648386740300103743),(920,98966919331972),(921,74357608907455762940706985),(923,864780198695960640),(925,572003885880107053),(931,1004359347591594057),(938,3542202739855123136536),(939,436897547534540832),(942,304562569509822880558711250960),(947,990910679572963476),(954,1783461189653897241),(955,128657491853468),(958,119687567288489461315674144),(960,69825834000439),(962,1765446791144415257),(967,75566940623002805772705955),(969,38387305887873854989656080),(970,3837386664484639416328),(973,3542139695506580029456),(975,572009935274672173),(978,1026937271796539457),(979,140203504885856),(980,9003002018100078084192),(981,8707894651364685938852),(982,4353895523839958990921),(983,360328107062009881),(984,454910294695854096),(985,73752592523259294830985313),(986,3911115109376611991556),(987,35666780062882018712018969),(988,224307687669805),(989,2109620689267213691231374051262468),(990,74357498213433237096063031),(994,32644834507276465109377092),(1000,75566866754951270469378150),(1002,4353900032388126728239),(1006,9003078578194030895252),(1009,8560320698775345209508),(1014,9445881521097921052768),(1017,4095668131704727093292),(1025,9445881521097653338208),(1027,7933059316282608001171),(1035,9445732883614561083488),(1039,8523595838),(1041,10201342041),(1044,2693517393479137001497),(1060,819750800968704165),(1079,117657945514073),(1086,884795),(1088,1941626),(1091,9076798003793328914582),(1092,468429893160771625),(1093,486445391383207977),(1094,75566940623001157109244051),(1096,53330676531225),(1100,1941725),(1101,128099816112168),(1103,12147294266),(1105,9003002018649833939091),(1107,14362542169),(1110,1004372544080232558),(1115,69823350890544),(1118,4353823444802960932889),(1121,99516070494248),(1124,7859114700806403817619),(1127,11342651456),(1131,9003002020299303198868),(1134,56631627382820),(1135,753723),(1137,8523653165),(1138,139648178307161),(1139,572024230268117079),(1142,1022438076189417620),(1143,6778748973),(1148,549474892626976794),(1149,8191345281055680061594),(1150,1062977070777671843),(1155,1040492),(1159,8449581680390569140357),(1160,1099007517265797316),(1163,10805059646),(1165,73752924596188818204934349),(1176,3246955742287815188500),(1177,680091924392255496),(1178,7969961814379738636420),(1179,3800421139085892444185),(1183,531460494117494822),(1185,35737148137504),(1188,391847256133091353),(1191,50583441154068),(1192,572024229194113079),(1198,69826907979838),(1200,1040476),(1201,4353827965997123420182),(1202,50583441154116),(1204,102265856426024),(1205,75566940623002805772632227),(1206,1810559),(1207,1099007517265797284),(1211,116558433886297),(1219,1153052361323290800),(1220,1153061708850094270),(1223,8191327264457341984921),(1225,69825297129527),(1226,486445941139071012),(1228,8449410519962276364451),(1231,67077457846357),(1233,1053968221517553861),(1238,99517815881782),(1240,1130524467246309524),(1245,1022435876964696212),(1250,1053962173263855674),(1251,35738289020969),(1254,1053962173263904832),(1255,128657491853492),(1257,47152018080079915230937104),(1258,3579064689608527872017),(1261,463926292661215268),(1262,1053962173263822902),(1264,572010484829003835),(1267,4989943235028163053393220659781640),(1270,4686022498754260115515),(1274,572024230804463647),(1277,35738087710761),(1278,53330676506655),(1279,35738087579673),(1281,3837233542096906035205),(1283,69825297129531),(1289,571992890763747369),(1292,486445941138989091),(1293,53330676416537),(1296,531457195313979417),(1299,727940178934492593807220350984),(1306,9408938480160462266546),(1313,73752887702700670785831116),(1314,14227808281),(1315,31435318265738591692202009),(1319,35736879570961),(1320,8523620437),(1324,486447590608248900),(1326,53330676473887),(1328,102266796204086),(1329,4501537032622934810643),(1331,3579082729847171317777),(1333,436884902143983641),(1338,33249297426088779860983830),(1343,73752592536779443454517401),(1345,1810554),(1348,59380608049220),(1349,53330676359185),(1355,794715),(1362,9076798001593970114583),(1363,3800421132487614578713),(1366,876589),(1373,4353900032388126613551),(1376,572022030170857527),(1377,968391031162069145),(1378,3984965149813551734804),(1379,876645),(1381,3578997135614587117588),(1383,3578997148809330630676),(1384,531458844850053158),(1387,572024229798092847),(1388,5071211541165059919798140304507026),(1389,69826908110942),(1392,31435650374687562141933576),(1394,3579082729848782200849),(1397,100617395003524),(1398,3726638666391285735444),(1401,3800421132487614603289),(1406,31435502800738821360656454),(1409,6778789965),(1414,486444290798067732),(1415,1941631),(1417,8449599694786998206597),(1418,31435650374687562276347921),(1419,974956),(1422,1153061708313092311),(1433,571992890495311913),(1434,619044377030187124733630783666),(1437,7986749525),(1439,463922444504834121),(1442,140204578537635),(1443,807168341448910074680627986440),(1444,69826908110910),(1450,1062977069368344687),(1458,35667149065308140994945062),(1461,99517077078056),(1463,1144013821691543610),(1465,10201022488),(1474,328789163828871193),(1475,1531948),(1476,83566776385560),(1477,837769594772398143),(1480,12080070700),(1481,102816485146648),(1484,99516003336216),(1486,12550840364),(1494,7859128216003466666008),(1497,8449599696438547390597),(1498,4353850486194484994118),(1501,7859128216003735101586),(1503,74357940935341590908985522),(1506,74357608907455764484284594),(1512,391847256401567769),(1513,99517076963368),(1518,1026937271796531245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15402ec0c50fad 0x20d42ae833906d6 0x2160cd82ba80ab 0xe1408c80cd0c3d) (w 0x2ab40f086fd0442 0x5b4042823f138e 0x20a2042c55d0092 0xe3429481a7030a)) (q (w 0xf941f380850e0e 0x217c02e84130bf6 0x1e8402480550c6e 0x5340a3878309b2) (w 0x180c1d68391028a 0x8ac42b88e5106a 0xee01d87ef01ea 0x1e0c01d81951031))) (q (q (w 0x1f5c25b81dc8077 0x13643d088690f06 0x544179403b8076 0x50a01dc3910076) (w 0x4c2a04055859e 0x17841f9865280bb 0x152c27b85890a2a 0xa843b440858c1e)) (q (w 0x1c15687648203 0x2243a181010ed6 0x182a044c12d0ed2 0xa943b5410f8292) (w 0x7a42b782e30287 0x2243b780210e86 0x52413181428293 0x1254010874314c6)))) (q (q (q (w 0x2e1c3b68769091e 0x2243b7860f0c96 0x4c41e241498ba2 0x656158876482db) (w 0x1dac10d85a70046 0x13a43888769054a 0x125424781490b0a 0xfc41c780210e86)) (q (w 0x12e20a4c0890ede 0x19f404e82e11006 0x8435e821b0526 0x183c1f8838f0f06) (w 0x50c04ec0890ede 0xcfc35580ab012a 0x18cc369894f0676 0x19444b285d90c5a))) (q (q (w 0x2243b780210e86 0x5242c4858b0b0a 0x18d45ce876c8157 0x2ac115c6510287) (w 0x1dca055c7690292 0x1e0a055c0ab08a2 0x52625384c11326 0x2ab42ec862d0139)) (q (w 0x2e7432786cf041a 0x118c0a4842b0192 0x1db400d80210e86 0x2ac3b9845110fa) (w 0x1e0a04ec0890ede 0x2743b58301071e 0x843a183f10036 0x2763b480890ede))))) (q (q (q (q (w 0x4c424a86310789 0x258c32a864f0d9e 0x183c3b985cf167e 0xfc41c7843b0156) (w 0x2743bd80890ede 0x22405582968113 0x27611e87948113 0x110c3c1804b0ef5)) (q (w 0x1af43b540ab8a02 0x150c1af82a5042a 0xe3c170878300d6 0x2241f880fd138e) (w 0xfa064c0210e86 0xfe2ac8021089a 0x1304170891709d9 0x4c633e821508c6))) (q (q (w 0x13140f183cd0495 0x10c433b86430eee 0x52633e806b0e4e 0x1e9c09889870eed) (w 0x8c4331877b163a 0xc9c11e82450eaa 0x19f409d814905c2 0x1ac0108743007e)) (q (w 0x2241f887a50f06 0x3243bf85590632 0x1b02064c76f0ed2 0x4c60648769096e) (w 0x1c9c21886430eed 0x1dac3098ad08277 0xc2418781ad0eda 0x5620f1c2e10e52)))) (q (q (q (w 0xdc055c0ab0d62 0x170a10ac62f0112 0x21f4375857f0d06 0xc1c185876d04ba) (w 0x19742cf82150ed6 0x78c3c1862f0c1a 0x224009832305c2 0xa84055876a83c7)) (q (w 0x4c01b83230c5e 0x81409d40ab8112 0x2ac3c1806b0cfe 0x1dfc01b860503c6) (w 0x1da404480c90262 0x1d9415687688113 0x2240ca40ab8112 0x2ac3b780210e86))) (q (q (w 0x9543b640898ed2 0x168a055cb9d0ed6 0x86c3c18645033e 0xb844a1823f116e) (w 0x2cc5d640c9938e 0x4c605f80b7018e 0x52409dca970835 0xe744fd82e105ce)) (q (w 0x1e0c31a865110fa 0x2a5c4e941e38536 0x194443e839d13fa 0xf4412542058c6a) (w 0x52433e831d0cf2 0x78c1938245040a 0x3f4035877f158e 0x1dac43e857f13f6)))))) (q (q (q (q (q (w 0x1db414d87830136 0x1e043c14149973a 0xa8c3a1876b00b6 0x3243b6405b8562) (w 0x157c3bf40c985c6 0x1e0c48388e30afe 0x181c11c86f70bbe 0xb8414080890ef2)) (q (w 0x3243b582a50e86 0x16c3b2876f138e 0x5243b7405b8ede 0xa8c05540c980b6) (w 0x16c3b780c90eca 0x2ae1b2855e80b7 0x4c202dc05b0ed1 0xf8c31587a90c72))) (q (q (w 0x1eb43b940c98c06 0x78e30781498ef6 0x78c22f82330191 0x11bc4ae82e90eda) (w 0x25843cf848908da 0x1de4301805b0c1e 0x3263b787690112 0x1eac20981a906ed)) (q (w 0x268c3bb857f0912 0x190c320864f0ca2 0x180c2fa85f70c5a 0x2bf2102c0890ef2) (w 0x8565da8689072a 0x78c0b6c16d083d 0x19542eb86330b16 0x154422282150ca2)))) (q (q (q (w 0x2243bd87730b9e 0xa220f1caad0c1e 0x1de43c181e30036 0x2b043b541e38112) (w 0x25843cf80c908da 0x16c307808903c6 0x1bdc3a140c98ede 0x3241518765054a)) (q (w 0xb52118c7690ede 0x89402a423983b2 0x1bf41fb80490086 0x8fc01181b714d6) (w 0x116c11c87650aa6 0x32402d860f02a2 0x10e118876b0ede 0xbbc1758aad0231))) (q (q (w 0x8c545832714ba 0x1dbc064805b047e 0x1d0c0ca82310ed6 0x952021c7690086) (w 0x1dac5ce876d03b2 0x1da4021876f0546 0xe9c06f810280ab 0x274c049804902a2)) (q (w 0x11ac19b8773092e 0x104c4d18435069e 0x17ec281850511da 0x293c24186ff0c1e) (w 0x27ec152874313fe 0x18d4328839d0912 0x1db4029876b10fa 0x1543b2876f173a))))) (q (q (q (q (w 0x2243bc860300b6 0x1e0a064c0430ed2 0x196c3bd89a3146a 0x134c2e785690ad6) (w 0xdbc1b5858d0f36 0xce43b9804908ba 0x1c3c1ce80c90f56 0x18d4241857f0ca2)) (q (w 0x27fc52789fb10fa 0x1dac13682a50e86 0x6945ce876d00a6 0x1543b285530ed2) (w 0x180c287805b0c1e 0x10c3b780890ef2 0x9945a2860080ab 0x694098826d0196))) (q (q (w 0x69c3b486250c06 0x1da2064c0890ef2 0x32406fc5050262 0x10c3b780890ef2) (w 0x37c3bc40c980aa 0x37e02a876f0112 0x197440f846d0fe5 0x13aa081c9070c5e)) (q (w 0x24c41b781450782 0x129c3b28049159e 0xba409f863b0cbe 0x1dcc22e8b9d0eda) (w 0xce420484070a92 0x4c43d585230e86 0x37c3b481a5017e 0x16c30780c90f06)))) (q (q (q (w 0x1dbc04487790c06 0x32602a80a50086 0x2e74203850d0ed9 0x1dec0d283e30f56) (w 0x1e0c06f804b0ed2 0x2243bc805b0c1e 0x3243b580550086 0x2d14311860081bf)) (q (w 0x32c138850504ca 0x2fc06381310746 0x1da404487790c06 0xb8c3b28293026e) (w 0x16c307805304c6 0x3243b580550086 0x1da202ac0df0ede 0x10c02a876d173a))) (q (q (w 0x1a22021c04306ca 0x8ac3b440558732 0x1da40a1864e818f 0x1db447c876a8193) (w 0x2545ce82a30216 0x1cb43b2807f020a 0x2643ea812f01f2 0x116c0a888911436)) (q (w 0x16c27b854b0c1e 0x192c1b886ab0112 0x2b1c24286b70192 0x10c3bf876f0ed2) (w 0x1daa04cc0c70926 0x2e74152876d0136 0x2643a187690ede 0x11241864099952e))))))) (q (q (q (q (q (q (w 0x522063c77b053e 0x183c044877901ee 0xa2406340c98cfa 0x5741aa81ad0e86) (w 0x167c2d8828d0a6a 0x26243bb83cd0b8e 0xca419682e1046e 0x19f431280c9028a)) (q (w 0x11bc23589ed0f06 0x9b4244868908da 0x15fc2c3876b0ca2 0x1db443e809b0c6a) (w 0x1da404c8b9d158e 0x183c3b780890ef2 0x1dfc02d84f70a96 0x16243bf40998086))) (q (q (w 0x193c063c0990086 0x2ab41a340c988e2 0x14540c980cb8732 0x1dbc04481730a2e) (w 0x1dfc02d84f70a96 0x48a06fc0990086 0x1a3426d857307be 0x1bec2e780a10d8a)) (q (w 0x18dc34484970ef6 0x62c19c83990196 0x222c28b8515004e 0x2243bc87690c0e) (w 0x16c27b854b0c1e 0x122404c80430efe 0x9e06480c701be 0x26402188ef0efd)))) (q (q (q (w 0x2dc5dd4027804e 0x1d92021c0890ef2 0x6cc20c87430566 0x12c3c1867f0a86) (w 0x4043b5404b804e 0xd7c3b980270096 0x199c3b6404b882e 0x266013887d00b7)) (q (w 0x16e013863500b5 0xe2a05bc27112d5 0x10c209834f0542 0x17400d8769016e) (w 0xf8c301800904ba 0x19fc31180890ef2 0x8143b44009804e 0x16c32884890012))) (q (q (w 0x2642bf804b0ef6 0x2b2c26b836e8013 0x159419c87650092 0x67447e87ab0a92) (w 0x1de405280430a0a 0x2443b540438112 0x9c19182a302b2 0xd742988ada80b7)) (q (w 0x8241b7836b09a6 0x16c3b2855d0092 0x1d0c02184130672 0x258424487690e3a) (w 0x1dcc00487830c5e 0x12c3bd83e30c06 0x1b942bf80890ef2 0x2ab404c858b0846))))) (q (q (q (q (w 0x115c3b94009952e 0x4b401340098012 0x1f42004c0090087 0x1dec3b583e3040a) (w 0x184c3b48783006e 0x180c306860f0c22 0x89a025c0890ef2 0x21f42bf85ad0452)) (q (w 0xc8c3b48159040a 0x1a0404487790c06 0x16e0258009004e 0x1de430182810abd) (w 0x1e0c483857f0112 0x1daa02dc76900b6 0x1a2423684a50542 0x21f4328858b03c6))) (q (q (w 0x1b040ac8aad0c6a 0x22401383230ed2 0x2602d804b0012 0x243bf83ef0085) (w 0x1da4013832302b2 0x9e471812c8013 0xc8c15988c30f0d 0x12e16b80088087)) (q (w 0x2201dc03b0ec5 0x314004405b82ca 0x86c11f819e80bb 0x77400440899286) (w 0xee152803a8133 0x1fbc004809b16dd 0x1f5c00482130076 0x2de1ab82148077)))) (q (q (q (w 0x31e0e581f11331 0x22064c1610011 0x37e20780cb8942 0x1c2205dc0bb0011) (w 0x2207bc009046a 0x1fb401d40f9859a 0x42e2ab87908203 0x1e3205cc0b90011)) (q (w 0x7341de41238096 0x1e22097c26305c6 0x2dac097813f854a 0x48c010874517a6) (w 0x3409787888247 0xb5c3c68b6b17a6 0x50e09187970012 0x494097813f0e89))) (q (q (w 0x2f4c30381430076 0x2dac0918797018a 0x31600482d70f1a 0x278417485bf103d) (w 0x4bc3c4800d0076 0x2dac5e981230f2e 0x1e6400482d70f1a 0x5043c6400d818a)) (q (w 0x48e04687be818b 0x2042092c68f0fc9 0xd14404413f82ee 0x47608e80088287) (w 0x1e5a045c08b0011 0x1e720a4c78d0042 0xaf20b0c54b0aa6 0x58c00441658c4e)))))) (q (q (q (q (q (w 0x1f4c56287c682c7 0x54078856282e7 0x3c617c832a802b 0x5de301849f1235) (w 0x1a4303805d0f51 0x30e06180088317 0x62a0adc61302b5 0x3d44538a4508b6)) (q (w 0x62e22d8a450196 0x239a0cac49d0011 0x9d45df419f8c5e 0x6ce0f98098834b) (w 0x241a0e5c2d10011 0x20520e6ca970fe6 0x25b400041dd8096 0x7c624d800883c7))) (q (q (w 0x3ac3ad420589de 0xc840d780a301c2 0x6bc05140eb87da 0xc8437a862101d2) (w 0x117c203835f0572 0x1e425f84ed08ca 0xf9424c826707a2 0x14f4283815f1346)) (q (w 0x180c2d7834f006e 0x160c0f540a38d06 0x119424c840e81d3 0xbc440a41eb87ca) (w 0x84e004803b01b6 0x1f608c807d03c1 0x177c01181b702c2 0xb84176865703b2)))) (q (q (q (w 0xc9c10d8aad1002 0x84c11f83bd1286 0x130401d41618112 0x1444352868883c3) (w 0x2b1c328864f0b0e 0x89e33e803a8427 0x183438c850f0205 0x1fec31d865105d2)) (q (w 0x51c39683268453 0xba419481d3029a 0x20e9c2290ff6 0x8a407a81d3122e) (w 0xba431d86510912 0xfa40d240018ff6 0xe60fb803883a7 0x40a0fbc4d50775))) (q (q (w 0x183432882ef01b6 0xa8c3f240db8c5e 0x36e3e6850f01b6 0x1aec000c2d30001) (w 0x45ee80db0f2e 0x36e04c87cc8003 0x16044fd89fd0275 0x1da081c87d0b0e)) (q (w 0x4ee000803b0cfa 0xec15582df0eb1 0x19f2114c0db0002 0x401d8077024a) (w 0x1ac01d400181b6 0x4960fb841c80d7 0x286c3ac82a50f99 0x8a43cb813b047e))))) (q (q (q (q (w 0x75c10840db81b6 0x606d80008277 0x36e14882170d8d 0x8f43c3817f0f7d) (w 0x13a406d80210d8e 0x18c41cd8329064e 0x2a5c14b89650bb2 0x36e248844d0ca2)) (q (w 0xe6c11f803f0d21 0x5fe226849112ca 0x4a40c280130a49 0xcec348855d0416) (w 0xce42bf803f0fa6 0x1a744a7802500b2 0x87c1108a8b090a 0x5fc19686c7044a))) (q (q (w 0xa5c4b2839b09d2 0x124454b86510c62 0x1e1c00080db089a 0x401087490556) (w 0x1ba45338482807f 0x1efc52e82eb0d46 0xe6c24280db007e 0x18c454b829712ca)) (q (w 0x422684910ca2 0x5c201fc0011676 0xbda02cc6030706 0xea06dc24104a6) (w 0x2d40044129897a 0x3d406d81a6816b 0x29fa0b8c0210002 0x46a0ebc5f10bc6)))) (q (q (q (w 0x26c3c5411b88ca 0x13842718a428417 0x203a10bc5f10bc6 0xe3c000421f8002) (w 0x8ae3d280008453 0x1c72077c36501dd 0x8d437c42318c0e 0x8ce30182328473)) (q (w 0xe8208fc1df023d 0x66c063423d8aca 0xe63238038818f 0x97a120c6491119) (w 0x1174498425384ee 0x97e2e9828a84bb 0xd62085c5590215 0x18f407442678c36))) (q (q (w 0x6ae00981aa81d3 0xe9a050c61b0141 0x12540c042778c22 0xb6301802c8303) (w 0x196a0eac50b03a9 0x9e407542818c1a 0x33e06781ec81d7 0xea0f6c61b086d)) (q (w 0x189401d42798c8a 0xa2e311803a8513 0xea15dc6410075 0x140401d42c18c86) (w 0xb3e33f803a859b 0xea168c3150075 0x16ac01d42d38cde 0xb7e2d8803a85af)))))))) (q (q (q (q (q (q (q (w 0xea175c66d0075 0xc2401d42ed861e 0xbce263803a85e3 0xea17cc31b0075) (w 0xc4c01d43018622 0xc2618b803a860f 0xea185c53b0075 0x131401d430d8d02)) (q (w 0xc4633b803a861f 0xea189c6730075 0x19c401d43158cea 0xee33d803a862f) (w 0xd218cc657099d 0x195c26640358cae 0xc7632b84d08637 0x22088c1110011))) (q (q (w 0x484004432b8946 0x167c116806a8013 0x8b616f83128243 0x20420f7c1ef0495) (w 0x812125c1e10cd2 0xcac4e6416382c6 0xcde2cf8310840b 0xea19dc4a7062d)) (q (w 0x103201dc27905a2 0xc4a19fc0bb0196 0x65446b434785a2 0x2d4061873686b3) (w 0xd8e24c88d686bb 0xdde1ab844706d5 0x37a1c2c0bb0801 0xdf206fc4650176)))) (q (q (q (w 0x2d2432d87cf05de 0xdf6306862f0142 0xc7424c84e511f5 0xdf42cf85c50b86) (w 0x6c198811709ea 0xd3c291878f0f8e 0xa741b280ef03be 0x273c1f286490646)) (q (w 0x4dc14a8603043a 0x45e09b86030156 0xaec0fcc1f900e5 0x87616685f50582) (w 0x273214ac289062d 0x89c14a437d85ee 0x40416681f8852b 0x1e20fcc227043a))) (q (q (w 0x1ea180c3070602 0x3c00c8017066a 0x126423280bf0c0e 0x29142288752801f) (w 0x1ee14583148033 0x11da19ac289068d 0x11621a3c1e10516 0xa2c18b416d82da)) (q (w 0xbfc03b438b83c2 0xa2417c831285ff 0x1fac0b08814871b 0x60108000871f) (w 0x139c2e2415382a6 0xb4a1c8c8990b86 0x4d42e384790632 0xb3c18941359132))))) (q (q (q (q (w 0xe2c1af431980d6 0xb0c3e0439580e6 0x241f58b870212 0x1f4c19c832f01ae) (w 0x5140658b130a8a 0x98419488910186 0xb0e1918021043e 0x2374113806b0625)) (q (w 0x15143e983390426 0x17cc13080c31626 0xbc22f851f0bf2 0x1f0431a86510912) (w 0xb8410f85ff0bd6 0x843e082c305d2 0x11457042138646 0x2b1c3e380d70c16))) (q (q (w 0x2c4c2a287d30672 0xe741098a970186 0x21f431a86510912 0x87c3e082e513fe) (w 0xb0c21483230042 0x9d40918b86808b 0x1cc2022c323008a 0x1efa109c27d04f6)) (q (w 0x84c3e0809b15d6 0x2a22022c04504c3 0x1fd440085890aae 0x9ee09787ea84eb) (w 0x9f619183eb071e 0x9f434983ef04f5 0xce4589826d04ea 0x8410f81310a8a)))) (q (q (q (w 0x3d413882730406 0x264022826f0646 0x2640224131808a 0x1074035833a808b) (w 0x17cc28a85e709ee 0x32c10f42758bf2 0x32a13dc3230042 0xc8c010821f02a2)) (q (w 0x8ec3ae865084fb 0x9ec19683290486 0x4c4244827d008a 0x4c60f08314808b) (w 0x1ac180821d0631 0x1bd459a427b859a 0xc4a161c403069e 0x13aa172c2ed0512))) (q (q (w 0x2c3c2b6433b8192 0x1f3c4a487488743 0x13cc13181e108ca 0xf443e087bf09de) (w 0xb8418082f105da 0xe9e10e83128747 0xea63df87b70e91 0x13cc2bc83c10aed)) (q (w 0xd5c1d4816908ca 0x129c18982e5059a 0x7843e784450a3e 0xa9c1d442e58622) (w 0xd86222835706c2 0xd8400a84330571 0x119405a80c30e62 0x171c09585950fba)))))) (q (q (q (q (q (w 0x17dc15d89cf079a 0x4a425382e50bca 0x9440f0851f0f9e 0x563e38311061e) (w 0x273c3e382bb05c9 0xc3c1288015074a 0x1f3a00ac3110252 0x28418782c100f6)) (q (w 0xb5c27b8079139e 0x1a0c180827b05be 0xf443e980270b3e 0x280a013c7c70b7a) (w 0xe4c1a5860b010e 0x1e1c02487af06ee 0x13f411087bf054e 0x14cc29c8b4901a6))) (q (q (w 0x12cc2588a75051a 0x18342a883570502 0x1f0203dc7c70c5e 0x1efc08a88fb07ea) (w 0x16bc29f85fd0e36 0x1e430180a3072e 0xf442de85b9004e 0xbfc4e784ef07ca)) (q (w 0x1ec29e850702be 0x10d4232835f0e92 0x1f3c1f8859f0d06 0x57c17f84ec804f) (w 0x21e341853d0a0e 0x28e34180cb09d9 0x5a43a4806900f5 0x167c01380870146)))) (q (q (q (w 0x183445687cf07e2 0xa02013c59f0c5e 0x170a043c4a70c5e 0x592051c68304a2) (w 0x32c13087bf0102 0xc405187c312a2 0x163c4888179084e 0x273c3f180c100e6)) (q (w 0x180c0bb8013006e 0x110c1f1845f0c5e 0x21c2cf895d05c2 0x183425384c30976) (w 0x2e402e83028063 0xe6c0bf86a2810f 0x5d414b89650c62 0x28e367844d0922))) (q (q (w 0xe3a08ac1cb1001 0xc8c04c879d054a 0x4bc08a412b8562 0xa8c3f581d90132) (w 0x162c121860a822b 0xcb410c82e70b0a 0x544448887d152e 0x3ec0f68a2682ef)) (q (w 0x1b1420e88310d26 0x7dc344877508de 0x21f450989fb073a 0x2ab40e58801055e) (w 0x216c3088449065a 0x79404386f70f52 0x4ac3af83030c0e 0x1e740b08323047e))))) (q (q (q (q (w 0xcb2043c099022a 0x1e7411f808704fa 0x264095875f022a 0x129c19b408783ba) (w 0x3ee170842114ea 0x17241d283d104f5 0x184c45e411580d6 0xc00280ac8257)) (q (w 0x167c011806a8007 0x13bc44c85c6800b 0x4d609a84f282c3 0x3c20bcc2f10625) (w 0x1942078c3e308c2 0x5fe317819f039a 0x452043c0870fa5 0x9642198115861a))) (q (q (w 0xd5c3978a74833f 0x263a0e6c0d31292 0xc3c27741dd83c2 0x9e4184822c83cb) (w 0xf6c1e786cc83db 0x78407942198bb6 0x1f0a079c4ed020e 0xf1c40441078132)) (q (w 0xb5c1c6422d810e 0x273403c80f304c3 0xc3c09483d10052 0xec427684f306a6) (w 0x3241978009044e 0xcfc05d80cb1362 0x15c116821f08ca 0x185c3e34029820e)))) (q (q (q (w 0x25413a8ad880af 0x4043e784f50126 0x14540c087bb059a 0x11442a6838b14b2) (w 0x1f1c0b98279067a 0x21f402b81910f82 0x156430980051432 0xfc43048227010e)) (q (w 0x25613c833480af 0x153443e806b0f82 0x21c02b87c70f7e 0x26c5c84057844e) (w 0x9140f487b081e7 0x146c31a89fb0bba 0x1ac04a87c10a32 0x1f1c3df833d13b6))) (q (q (w 0x6f2080c2270ab2 0x192c2f0851f03c2 0xf6457680970912 0x1f1c22882190f76) (w 0x144c28881910312 0x16042c380f30202 0x156406480f500ae 0xa404c8227010e)) (q (w 0x15c04c878680af 0x2e1c005800880af 0xcbc1a9830f0252 0x32411383b109da) (w 0x119419f80bb0196 0x15e02b821f0017 0x25e0c7823f0a35 0x1e1a080c33d07d5))))))) (q (q (q (q (q (q (w 0x42c04b8173801a 0x3d4043802900ae 0x85c0f680788053 0x13cc27683d1061e) (w 0xc4202bc2270762 0x26415e409785f2 0x5cc04384b70052 0xc3c27081ee8053)) (q (w 0xb5c1c5410b85ae 0xb7c04b41818576 0x3e24f800e812f 0x62616082bb05ed) (w 0x6463a5809b0e99 0xa20dec06b05b1 0xe944e641e9919e 0xb34219806b0d52))) (q (q (w 0x14540c9839e83db 0xffc30b8b0d0f8a 0xcf42ab84550b12 0x7a43a7821f1012) (w 0x7b20c9c087020e 0x4a4210825b06ae 0xc7a0f6c4a7061e 0xfec1478357035a)) (q (w 0x4840f6831105c2 0x1124309880906be 0x1743d4881101a6 0xa404387c30c0e) (w 0x32c0f487db0e9e 0x1f0a0c9c2270326 0x64e0c980290546 0xaac04c80f30f7d)))) (q (q (q (w 0x76412a8b8883d3 0x87c010874b03db 0x7bc151836c83df 0x205a0f7c21f03d2) (w 0x7bc0c9416782ce 0x155c08041ef8052 0x1f7c097889e8203 0xaac0ec81230202)) (q (w 0x85e0c98029010e 0x87a10cc3ef0fe9 0xd1210bc1ef042e 0x7bc10b81018202) (w 0x7be0c9821f010e 0x15c0e1400b8016 0x7bc23280c90196 0x70e158802880af))) (q (q (w 0x2e0e180570015 0x2c0c981ed0051 0x7640978b9880af 0xa414280570246) (w 0xa202bc00b0326 0x2c02b874b08ea 0x181c06582828017 0x70e04c80f280af)) (q (w 0x23bc556805507d5 0x1562c4864f0c66 0x1542ab81cb0431 0x21c0e1808d07e2) (w 0x2e420c9c1ef0326 0x237c3e041c390fa 0xd5c0908215012a 0x183c00d83470f9e))))) (q (q (q (q (w 0x89c0de87c701ae 0x1efc0e1857f0b02 0xfc4014809900d2 0x2c07a808703de) (w 0x2543fa400b8326 0x152c2ab806b0fbe 0x89c2c4887d00aa 0x7bc1f880870016)) (q (w 0xa6096800b8326 0x119415d800f1361 0x78409a4055817e 0xc1c18083d102ce) (w 0xec206bc169061a 0xc2c1894121893e 0x1f1a0b3c2cd0576 0x2c18680770d16))) (q (q (w 0xcfa0b4c0870b12 0x12c0b48465075e 0x21c0c785590b12 0xa400583870016) (w 0xc1c12880d682d3 0x5a4025878681af 0x7143ef41698016 0xd7c16281ad0cc2)) (q (w 0x1624445888909ea 0xbac170818f0ab2 0x64e17681e105a6 0xf44035825102c1) (w 0xc040b581931116 0x64e2c4830d060e 0x6b4330812b1059 0xc4c1af85f5058a)))) (q (q (q (w 0x144458995059a 0x63c2ac8589061a 0x6b4330412b8326 0xd7c3ef85f5058a) (w 0x222c166806b0626 0x162418681e10256 0x21c0058193031e 0xc44445806a8257)) (q (w 0x1624186812b031f 0x4ae043800b0326 0x167400a84670761 0xf4415085c71132) (w 0xb140e7815f00f2 0x1ac18c85f506be 0x784128888b02ce 0x162407a830d061e))) (q (q (w 0x21c00581930ab2 0x5a4014812b0512 0x2c1868193031e 0x21c014858902d2) (w 0x15242a5811480f3 0x1e603c8172822b 0x22641d182b308cd 0x5ac1e885c7026a)) (q (w 0x1c402582d303c2 0xc041868079060e 0x25243fe412b8016 0x4d62ec863514c2) (w 0x122419584391389 0x584277816305ae 0xc34043802907a2 0x1e4183807105e2)))))) (q (q (q (q (q (w 0x4ac005830102d6 0x542cf80e880e3 0xe6423780770d12 0x13e432980850912) (w 0x1efc28a863504c6 0x96408a830d0f82 0x3e40cf84f70c1e 0x1c40148589055a)) (q (w 0xa9c043800b00f2 0x4c2005c0790016 0xfc06240298516 0x1e625b809880e3) (w 0x21a042c0c50015 0x40c3e0407980f2 0x2c04384b7170e 0x1e1c03cc079010a))) (q (q (w 0x2ca03cc079001a 0x1982042c0b50186 0xe2059c04913ce 0xa8c0c840398616) (w 0x3fc3a540b59726 0x7a405a874881d3 0x40e12a8b9081ff 0x3fe08380ff00f1)) (q (w 0x40e04c81d90205 0xb4401d842702c9 0x27fc335403b8512 0x1f041948ac7152e) (w 0x1d5c20a835f0076 0x54402280f50aae 0x3643e3835508b6 0xee219806b0392)))) (q (q (q (w 0x1fc1a180030209 0x2c0c274860b0e22 0x27fc55d86ab0d8a 0xca45638a9706e2) (w 0x183c5c387c11436 0x1efc01d84f70a96 0x21c22d80990206 0x2c0a8807903b2)) (q (w 0xe08380ff0042 0x17a010c2ab0245 0xc04387c30b12 0x1fe15587de80bf) (w 0x1e400182b10041 0x1f1c111803a81b3 0x2343a481510246 0x3fe080821e8077))) (q (q (w 0xfac24483390f65 0x40607f855711de 0x17408082a30fbd 0x2dca07fc0ff0c0e) (w 0x175c072410190fa 0xa8c3f3864f0766 0x21f4196823b0486 0x40458b81511122)) (q (w 0x132c07f40e590de 0x21c02f80d90076 0xe00180790016 0xfbc0aa400b8096) (w 0x2e0058003010e 0xc6201dc27902f1 0x1f0202fc27905e2 0x17c3e0407990fa))))) (q (q (q (q (w 0xc005812c80bf 0x2c405e87308007 0x2f630980e88017 0x366300828b08d1) (w 0x21c2c489070005 0x3fe56187ce81d3 0x40638f815b1021 0x4b2081c22f0069)) (q (w 0x4043f8410581d2 0xbbc0ff41018fb6 0x9fc3e787bf0852 0x161c0fb8328822b) (w 0x21f41748a0712c2 0x2582095c003010e 0x262098c60d042a 0x4143e1815f81d2))) (q (q (w 0x2b1c09587c082c3 0xfc40748099170e 0x1f0a043c08702c2 0x57c043822b020a) (w 0x1a0c03b40038006 0x21e02e837480ef 0x1e1a074c50f0005 0xc1b282db01fa)) (q (w 0x180432489ce820b 0x68c1658213178a 0x1e1a095c0030c06 0x110c095415f96d6) (w 0x12c3e787c107c6 0x1640be809102be 0x4ae00180370026 0xf8c27680570061)))) (q (q (q (w 0xc600180cb08be 0x12c3c380270741 0x4ac341805b0062 0xc01b801300b2) (w 0x163c17982fa804f 0x23c18b835f0afe 0x9ec01d821d00e6 0x9c166806b059e)) (q (w 0xdc00980590af6 0x8cc20240278006 0xc01b860308be 0x84c0438b128063) (w 0x65432484050f1e 0x1ef43e081ab139e 0x5f43e783e30886 0xdc00980590c06))) (q (q (w 0xbcc3f1403b8006 0xc5c037884906be 0x9ec10e80c100e6 0x164166806b059e) (w 0x15e00180370026 0xbc3e082130061 0x180c22f83e302b6 0x76415c40878006)) (q (w 0x3f4001408f81ea 0x9c025808e8257 0x1b9419c8b46804f 0x15fc2c580630b5e) (w 0x23e001864f155a 0x1cc4166824101b5 0x68c08b82db032e 0xc01b860306e6))))))))) (q (q (q (q (q (q (q (q (w 0x21c0098114822f 0x1f0408b803b0196 0x1f0c3df809b0246 0xdf201dc00301ea) (w 0x36c398803904ca 0x18041f383e502e2 0x1f0401d82cd04f2 0x1efc09180450136)) (q (w 0x3d401b86030f86 0x1e043c440398006 0x22041cb403b8f1a 0x18bc301803b0342) (w 0x1bdc0a0403b8006 0x4045c589c6810f 0x4ac01d81cb010e 0x1fc201dc0270072))) (q (q (w 0x101204dc87d05aa 0x1f6c4d680e50312 0x15fc0e5834d0136 0x68c0d083970a4e) (w 0x3d401b860306e6 0xb543c440db8006 0x1ca06dc0db0f1a 0xb3401b837300d6)) (q (w 0x4bc5b540e58006 0xd7c072878d0f12 0x180c06d80cb0f52 0x36e001809900ba) (w 0x16403586a903f1 0xc16680370026 0x21c06587a906be 0x180c02e809901b6)))) (q (q (q (w 0x9c01c803b0006 0x1cc202835e804f 0x1ac02c821d0073 0xb3401b86030026) (w 0xaec4e7403b8006 0x25b41c240db8582 0xc0be87cf0c06 0xd7c00986a881cb)) (q (w 0xe142f8834d139e 0x32c06f833f06c6 0xc23286030176 0x15a072c7bf01ca) (w 0x1f0a02bc0e50566 0x1efc02b812301e6 0x12c02bc0270e92 0x6b449f874c81cb))) (q (q (w 0x1ac01d80c104de 0x1d2c05e82cd0026 0xc01b827f0e9e 0xc07e8056817b) (w 0x3f60f9878c81e7 0x3f41588b330189 0x7cc3ed40fd8562 0x7441c840fd81fa)) (q (w 0x8e400782490a0e 0x4c3f181a9033a 0x7ac23282b1006e 0x3f400180bf0c06) (w 0x9c07280bd01e6 0xee4199400f80ae 0x17fc139827106be 0x4c035803b00e6))))) (q (q (q (q (w 0x3c00182cd006e 0x9c02b80e5017a 0xdac0d682c8801f 0x1242ae83390cc2) (w 0x2ac3e385af030a 0x1d2401b860306ca 0x9e001801300d2 0xbf41c9808f08e5)) (q (w 0xdac20b865d0f82 0x11ac1f281a50f5e 0x273c1aa835f0b3e 0x6b412480750182) (w 0x1f1c024855d0412 0x180c317860d004e 0x1a43a487870642 0xc009803700b2))) (q (q (w 0xb3c17683a680af 0x4c02c805700d6 0xc1538321006e 0x180c1f281a4811f) (w 0x180c3d940bd8006 0x6bc00b40e58006 0x1aa405880e11192 0xd7c0d386210dea)) (q (w 0x4c02c83650a42 0xc19080370c06 0x3c154808e802f 0xc840138104811f) (w 0x15c1af852c804f 0x7cc3e080cb0062 0x1d2402280370536 0x9e00180270f86)))) (q (q (q (w 0x16403580db0071 0xc8401b86030026 0x1d2402280270006 0x4f418d40278f86) (w 0x10b407588070196 0x24d4398800b0102 0x105c1f180e708c2 0x2ac00b81a70336)) (q (w 0xc8401b860306ca 0x2e013800301ea 0x36c0d386f50809 0x1641b280170b5e) (w 0xc01b86030026 0x3c04780270016 0x2f40d582dc8017 0xa6c2bf87c10abe))) (q (q (w 0x180c0098059120e 0x1f0c1558321006e 0xa6420240178006 0x36c03980c106be) (w 0x180c009805900d6 0x5c0018321006e 0x3c04780270016 0x5e30180028017)) (q (w 0xa013c6050005 0x159400140318342 0x15e1b280028073 0xa039c1db0005) (w 0x141400140818a06 0x2ae2928002811f 0xa058c5290005 0x148400140bd8a46)))))) (q (q (q (q (q (w 0x39e1a7800281c3 0xa075c34d0005 0x165400140f38a3a 0x416074834881fb) (w 0xa08ac1990005 0x163c00141178a4e 0x56e074889a827b 0xa0afc7ab0005)) (q (w 0x1afc00141618bde 0x59e4d1800282cb 0xa0b4c90f0005 0x2ecc001416b91fa) (w 0x5ce4b7800282e3 0xa0bcc29d0005 0x47c001418f84a6 0x64607481fa823f))) (q (q (w 0xa019c0330005 0xdc00140138026 0x64e3998002806f 0xa0cbc7250005) (w 0x1f8c0014199847a 0x67e1bf8002833b 0xa0d0c2010005 0x66c00141a38c72)) (q (w 0x6960d380028337 0xa077c0ef0005 0x31c0014137826e 0x69e1bc8002818f) (w 0xa016c02d0005 0x4400141a98682 0x16602c80028023 0xa074c0e902fd)))) (q (q (q (w 0xb0c001417f8e56 0x6ae025800a8007 0x9fc04382a30019 0x6be235837c810f) (w 0x1ea41af86a90f3e 0x5c1f8805d0196 0x4c01b80590256 0xa9409580870642)) (q (w 0x2c0d5826d0076 0xbcc243400b801e 0xd641c484690222 0x8d400b82c1032a) (w 0xee2ae8a46801f 0x16607380c301c9 0x1f3a043c06b033d 0x1efc3e0817d01e2))) (q (q (w 0x1efc39d87c08187 0x4c3de40f18f9a 0x1f043df8443006e 0x11e52880468223) (w 0x2c02380f90221 0x294410f40478096 0x11e02381118016 0x1f320cac2290fb5)) (q (w 0x1bac02f419f8016 0x17e023819f059a 0x17a082c6e10209 0x14ac4cf405f8096) (w 0xce42bf844d0922 0x3820d5c117017a 0xfc3e140e18026 0x70e02f800b037b))))) (q (q (q (q (w 0x2c10f80370355 0x9c02f84330062 0x28c3c541ab8386 0x6b449f81cb0147) (w 0x4c06041c58c26 0x714166803700d6 0x70c005821f008e 0x11e0d5805f018a)) (q (w 0x87c02381cb00cd 0x11e0e1800b00be 0x17e00582290f85 0xe52033c36d0f85) (w 0xb3401b806b044e 0x89c0d0821c8357 0x6ac2f2803700d6 0x7c419589ce80d7))) (q (q (w 0x4b407c80f08343 0x1aa078c05f0016 0x3c4023806b8026 0x2c03b821e81e3) (w 0x6ae114878c80ef 0x1fc2095c12b01e1 0x2c0e582290e76 0x11c07880770096)) (q (w 0x1940ca40778256 0x1ac078800b00ee 0x29440cf4047808e 0x1de0f1878680cb) (w 0x2cc04189f50d29 0x1da041c60d170a 0x3e402d800b054e 0x54c3e18065008e)))) (q (q (q (w 0x9e418c40658016 0xbb419086eb0f82 0x194035800b0f9a 0x5243a24077808e) (w 0xfc04380c48167 0x2c03b8065008e 0x11a032c06500d6 0x17c03bc0650552)) (q (w 0x1dc038806a80bf 0x11c03282ab0016 0x12c088405f80be 0x614041406580be) (w 0xce41708221022e 0xd542cf803b1692 0x8240d680750182 0xc8401b801300e6))) (q (q (w 0x18bc306826d004e 0xa8c0d581430aba 0x87c13f845500ca 0x11c00581530096) (w 0x11c02f82a500be 0x259419c80e08027 0x25dc24882970afe 0x2c10f8027006e)) (q (w 0x4c035805f0096 0x2e02f8047054a 0x1efc3c380530f81 0xde07c80138016) (w 0x18fa023c6350879 0xeda02fc20d020a 0x2440aa4065813e 0x1ce153806b8f7e))))))) (q (q (q (q (q (q (w 0x1d6047819b0179 0xdbc29884d30501 0x1de00580490076 0x275412e84af0b41) (w 0x124c246862f0c2a 0x29407240838016 0x122403b83390106 0x4b410481b512c2)) (q (w 0x1a43c382570c5e 0x1de00587c70e92 0x10ba041c01701ed 0x1cc03b4087814a) (w 0x1ae3e6806b0552 0x2c34285db04cd 0x1ae528806a80e7 0x182c17a81bb0521))) (q (q (w 0xf040e6824d029e 0x13a400887010e22 0x2a5c556857f0b16 0x1f0403c82631442) (w 0x1f1c2a8874901f2 0xdc005860f059e 0x4b4411806b0f7e 0x1de19c80e48023)) (q (w 0xdbc14f84d71265 0x43a04fc3390dea 0x27a060c25d13aa 0x2943e680e500b2) (w 0x6b40da80c10dd6 0x2a5c32882090912 0x1e431a85850b16 0x1e1c02480f90f82)))) (q (q (q (w 0x1f1c3a48551054e 0xa24176812d1046 0x46005806b0022 0xaa400882b3006d) (w 0x4540ce40118022 0x20c25d808f00d7 0xf8c065802f09da 0x55203cc01708be)) (q (w 0xa9c3df40838e76 0x16c03c87cd0106 0x1e1c01c812d0d06 0x1d6203cc0110f9e) (w 0x1ea00cc18b0032 0x24dc1fd83a90cb2 0x1f1c3a487bf06ae 0x2c20b88a70c1e))) (q (q (w 0x2ed4344407b854e 0x1e403d87868107 0x5c1e140798086 0x16c0058553087a) (w 0x1a0c4b0848901f2 0x1f3c03487490092 0x1e431780110f8e 0x119c1f8879e80f7)) (q (w 0x1224341805b09e6 0xf040968961176a 0xd5c3a480110f5e 0x229c03c860f0f8e) (w 0x1ee005807b082e 0x1e415481d9006d 0xf440b1403780f6 0xa40c08301139e))))) (q (q (q (q (w 0x1e606d830d03c2 0xb84065859f0029 0x34c5e887cd14ea 0x1e43e7893706ae) (w 0x1f1c2a8830d02aa 0x2c3c382a70f7e 0x1d2401c8259034e 0xdc186878700d2)) (q (w 0x16e40b0407b8022 0xd1c00c408f89de 0x27e005801b114e 0x36c1e680fd0b8d) (w 0x12043e7838b046e 0x1efc0db8af3000a 0xc3400587c70e92 0x306008803700f6))) (q (q (w 0x60403c81a101a9 0x1e602d830d03c2 0x13bc2cf84a700e5 0x1f1c18680cb002a) (w 0x5603c87cf00b6 0x543e6846707c1 0x1f3c1ab87af0782 0x154c186805b00f2)) (q (w 0x1f1c0088037013e 0xbb403d800b0e92 0x10a00ac0370182 0x1d1c188404383b2) (w 0xa440e382e10bb6 0xd5c222813904be 0x16e00585510c1e 0x78423180d70621)))) (q (q (q (w 0x6dc002805b0f9e 0x1f1c18680430f0e 0x5401b800b0f7e 0x12c00a82a90022) (w 0x6ec099869e8023 0x2a9c1fd842106b6 0x34c07d401581a6 0x1544307835717a2)) (q (w 0x126424340378016 0x12e00887c28087 0x87a039c011056d 0x1bc01a406780ce) (w 0x3ac0d485c307a6 0x47c0bc813703be 0x2c01c801700ae 0x1be0f9804a806b))) (q (q (w 0xc7403780350579 0xf40e3406f8022 0x13d425587cf06ee 0xce407380bd0662) (w 0x3bc09b81df00ea 0x6c00b805702f2 0x2c01c87c70aa2 0x5c0c187a8807b)) (q (w 0x2dc3e740798022 0x2584556848900f2 0x1f1c2a8803d07e2 0x1e6005818b0c2a) (w 0x12ec101817f00d5 0xe0422f84ab005e 0x6c00b862b07c6 0x4c2017c00b0072)))))) (q (q (q (q (q (w 0x2ab401787cf06ae 0x1cc01e80790196 0x62c3e3855107e2 0x44005827f00de) (w 0x11f404387a8805f 0xaf2035c0170c56 0x440338011005e 0x1f6c0488158805f)) (q (w 0xbc06280110546 0x1be01781b30022 0x402039c099005d 0x9fc00882a30396) (w 0x1e6008806f005e 0x20441ab8bb50f3d 0x6dc24487db00d6 0x1e34039820912c2))) (q (q (w 0x2024317855100f2 0x62c00d83f10c2a 0x44005827f00de 0x59c235868880d7) (w 0x2ab42bf858b0156 0xfc40398961120e 0x66401c803100de 0x1e6203cc02f004e)) (q (w 0x1ee0058791016e 0x7dc3fa80d10ff9 0x1ec4a18a4f1426 0x185402e87a90396) (w 0x2b5c06583f1004e 0x162c55689610c5e 0x9fc0c58257120e 0xbc03980110016)))) (q (q (q (w 0x1ae035806f00f2 0x56439d82a30649 0x2640358153043e 0x17a037c011005e) (w 0xf6c05383fd08a6 0x44c0a280a90d1a 0x72c0ac863f087a 0x9fc22a802f0132)) (q (w 0x1bc0a980b30c5e 0x44005806b043e 0x1ae0088106805f 0x2ac073800f02cd) (w 0x1be02e802f02d6 0x1bc2bf81cb0135 0x66401882a30fb6 0x76400b874f0096))) (q (q (w 0x1ac06280390022 0x5ec0fe40738022 0x183c01b801480f3 0x5600583570aa2) (w 0x4400b81650d0d 0x96c04581e4806f 0xda41e085cb049e 0x154411380370672)) (q (w 0x6c1a3881106ae 0x4400580cb1012 0xd740798412806f 0xf940c781a30c02) (w 0x3f409e837d0582 0x62c00b8039006e 0x32c01782890e9e 0x16dc18b40378022))))) (q (q (q (q (w 0x116401984a70162 0xf542fb83e7032e 0x174209840d0bf6 0x1e3401d83390096) (w 0xd5c00b80cb006e 0x204400a87db0512 0x62c404801b068e 0xbc3a78073044e)) (q (w 0x56200ac0110016 0x5410f804b0dd6 0x2a9409f40378022 0x56405082630526) (w 0xb84151859f0fb6 0x17d42fd8315062e 0xbc05e816109ea 0x4401880270c1e))) (q (q (w 0x22c1da403b8016 0x226411382df0b72 0x24dc09f4073805e 0x1cc14a838b0fb6) (w 0xec07e837d0582 0x6640a1801b0496 0x1d3c01c804b004e 0xdc1138015043e)) (q (w 0xee008800b005e 0x1ce16b82bb0529 0x21e00881f10409 0xf34076888706f9) (w 0x21c27781bf07a2 0x92c04b808b00e6 0x1f6c14481430036 0x1ac01d878d000e)))) (q (q (q (w 0x89c00a821f0e9e 0x2c008802f006e 0x59c042800e800f 0x5e40b9807501ce) (w 0x1c0178039026e 0x4a007c057002e 0x3c15e4013970e 0xada007c7490022)) (q (w 0x3c15e8011007a 0xe7404140158022 0x183c43e88df04ee 0x1d6c5c4800b06ae) (w 0x27c1a380150ea6 0xfc4017800f0036 0x74c3e7400f8016 0x24c068816702fe))) (q (q (w 0x2b402780e500b2 0x7405286990d56 0x4cc24484930efa 0x1b455681b906ce) (w 0x90c3e081930766 0x5dc14487870476 0x23454b8943065a 0x116c0a888910246)) (q (w 0xfc4307802f008a 0x440078007002e 0x5b200ac7490016 0x19542eb86330b16) (w 0x1f3c1ab82150ca2 0x6c3e383470aa2 0x183c0178069155a 0x2c007801507e2)))))))) (q (q (q (q (q (q (w 0x264007c01100ce 0xf9406c8358802b 0x664037837d01e6 0x17401380310072) (w 0x1c0758189001e 0x3940068011005e 0x8ec121806d0912 0x224454b8943065a)) (q (w 0x1140a8801500ba 0x1a00ec00f000e 0x19201bc00f016a 0x17742ed80dd015e) (w 0x1f541ab8041021a 0x1aac35686b513f6 0x16d4305836906de 0x52c24984d700c6))) (q (q (w 0xeca01dc00b000e 0x2c2ea86350faa 0x122403b803a807b 0x271c0a5803d0ca2) (w 0x1d144a18a8b0112 0x2a5c2a88aad006e 0x183c01788230ea6 0x3c02e800707e2)) (q (w 0x76005801d002a 0xc54188811d011d 0xdf41f281290086 0x89c0cc81a70312) (w 0xca401c823705c2 0xbc0658027065a 0x3c0188007003a 0x4bc3ef40318022)))) (q (q (q (w 0x6bc305403b8fea 0x8dc32781a70b16 0x89c5568327026a 0x44003821b005e) (w 0x4641ab83be8083 0x86c02082e30ffa 0x15440038aad005e 0x2dc32840418016)) (q (w 0x15443078a610fce 0xe402040438016 0x10c00780270332 0xc40a681470076) (w 0x1ea41f881d90546 0x27c556802700ba 0x7406581cb005e 0xc6003800f002a))) (q (q (w 0x95c307807b12d1 0x334092403b8016 0x44c328858b0d42 0x20b431a887d13f6) (w 0x293c4a18aad0fea 0x1ee2020c00b0c1e 0x21f432880cf04d2 0xecc01e86cb04d6)) (q (w 0x1dd43c284830d1a 0x120404e816f036e 0x51c0208049170a 0x250c4e386fd149e) (w 0xc412b803b047e 0x1ea41f8860f155a 0xbc04f802700ba 0x5400e80cb0396))))) (q (q (q (q (w 0xc60058007001e 0x2840e381b50231 0x183c0c885d50c62 0xee00583570aa2) (w 0x49c0d887d50db9 0x19444a189c70baa 0x2ab401b82150e8a 0x1d6c1ab85510c1e)) (q (w 0x1d4c017801b068e 0x7400383f1002a 0x7404f800b0062 0x52c01e401d805e) (w 0xa8c3a28943138e 0x17c192855115ca 0x253c0128b9d0d7a 0x12440ba874d12ca))) (q (q (w 0x87c007802f0dd6 0x1c307801d0002 0xc92012c0110016 0x7400082a3050e) (w 0x3e008800f000e 0xc12018c2bf008d 0x55c39780610046 0x17b435c8025005e)) (q (w 0x2ab41bd87170db6 0x49c10f820d0d9e 0x250c0a28031138e 0x40078745002a) (w 0x44005801d000e 0x692000c01d0032 0x2003c0e71376 0xaac3ed400f81ea)))) (q (q (q (w 0x12241c2881102fa 0x400b878d12c2 0xd43c340158022 0x4418e801503e6) (w 0xb5c15d81f4802b 0xd64208833102ce 0xf8c230816901c6 0x6c02b80170516)) (q (w 0x91a00cc00b0002 0x43c8807f04aa 0xf045aa80a0803b 0xce405e836909ea) (w 0xe40ef8179026e 0x2c1ab855100ae 0x5c3e7801d0f0e 0x5602580150032))) (q (q (w 0x1e1c00880210001 0xcc200ac015003b 0xb403a80ef01c6 0x115c0ad882d0f22) (w 0x15c21a80170882 0x1c00580010036 0x5400e843500ae 0x645c380c2800f)) (q (w 0x400d87cf1586 0x12b422c40158016 0x183c0c8803b0bae 0x3a400583570aa6) (w 0x541ab8b150952 0x1c3e3860f0aa6 0x3fc09140158016 0x2d9200cc0110002)))))) (q (q (q (w 0x643058357036a 0x2a5c556814b0f8e 0x250c4e381c11516 0x154c0ec80c50036) (w 0x54008800b0c1e 0x115c3e34007800e 0x1e00080bb000e 0x200ac20b0f11)) (q (w 0x3400340198562 0x504010c0070032 0xe143f340258022 0x13424482a506ae) (w 0xf400f85390ca2 0x1e4c04e81b5044a 0x2c00080170c16 0x18c0448699001e))) (w 0x2ab454581c1138e 0x8fc4a1814b152e 0x2c2a9860f0132 0x1e0038021004a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,75566940519413967230640311),(2,131400095686697),(3,1744993),(4,990879889287708812),(5,102),(6,12148080680),(7,25),(8,193),(9,100067639099436),(10,837769597523861544),(11,2007253),(12,1482921),(13,1630311),(14,12079964200),(17,60480052191273),(19,2007221),(20,9445858983856384753760),(22,8560262144831886925868),(25,116010624786578),(28,1908905),(30,311998068722768989516642631696),(31,116560312934465),(37,1474624),(41,56628808704041),(42,9261224891238895829088),(43,1941548),(45,77380033673016739631652902),(56,954868686199783521),(57,1058467970504704096),(60,837765199679496237),(62,20937592543553152504557237182979645470),(64,1925347),(74,1153052359041409150),(76,1482796),(81,56221249154984920494850103),(88,1099008066618687652),(91,19608263130768157755804011729968070729),(92,12147957909),(93,14295441557),(99,824256600089059372),(100,10805780576),(101,14832803936),(111,1098995421160874080),(129,1076488965278654567),(133,77379923429475132065447980),(138,11342749859),(141,8117526766917120106592),(143,140751448383532),(144,9445705860370549440608),(145,105565331554349),(155,11342749740),(157,584362711161498060632718368812),(174,95668317397088),(175,1062973771169169572),(179,128657491927237),(184,990910679572750469),(188,13154721836),(200,36876591398278577418453036),(212,134156190556324),(216,3837319124235667644433),(222,116561118920801),(229,1532085),(234,5071186779642752109867098759782503),(235,9113682483092091478169),(238,65289927250955012343316576),(239,11879653420),(245,9002997513396912554080),(262,5704884269),(263,98962959425607),(264,8707655929794820931628),(269,35737819275309),(271,14228652116),(275,17248010336),(276,14228119617),(280,990910129817165977),(299,11275149415),(304,9445858994851031670910),(324,16577388670),(349,16846250110),(363,16040943742),(393,9445859000902036734078),(408,108312768168068),(413,8191345279406278123616),(415,972894630654976096),(419,968391031161602144),(424,116561924366468),(469,14228693133),(482,38085074460002242498494494),(508,59848580335907143879557144),(518,990910679573102740),(556,463922444504809545),(561,119311441272928),(562,119311307055200),(591,121510330736736),(602,954878033189175392),(629,8191345279406278180960),(653,31435613377602877586178072),(871,745557),(885,6510256187),(898,73752592523240602864861316),(947,990910679572963476),(980,9003002018100078084192),(986,3911115109376611991556),(1086,884795),(1100,1941725),(1105,9003002018649833939091),(1155,1040492),(1185,35737148137504),(1200,1040476),(1240,1130524467246309524),(1251,35738289020969),(1254,1053962173263904832),(1262,1053962173263822902),(1289,571992890763747369),(1328,102266796204086),(1329,4501537032622934810643),(1345,1810554),(1366,876589),(1377,968391031162069145),(1439,463922444504834121),(1475,1531948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x59c19881150351 0x32c19f83e702e2 0x7ac232878d01be 0x40088007002e) (w 0x4dc0d48166803f 0x1c2328017005a 0x2ec00f40218002 0xa1415a401f8002)) (q (w 0x4400f81d9004b 0xf04253833a805b 0xce41ea836908b2 0x5c232840d081e) (w 0x2c1ab8445000e 0x1e40af402f8002 0x984001857d0216 0xb5c0398081012a))) (q (q (w 0x273411382890576 0x122444c849f12c2 0x1f6c5618811005e 0x154c00d8809005a) (w 0x1c00b81eb003e 0x2ec00580010022 0x7401040038002 0x1c00b81eb0072)) (q (w 0x44012401f8002 0x1c065802e8043 0x1e44010878907f2 0xfc400d801f04ae) (w 0x31a00fc00b001e 0xad40a2815d1286 0x129c1b483c109d6 0x1f3c22c844506ae)))) (q (q (q (w 0x154c0ec80030f8e 0x1c143b387a9003e 0x103419c88a302e2 0x1c232840f07aa) (w 0x2c0088001002e 0x405d80070196 0xc00c800c8007 0x7e04c8002801b)) (q (w 0x8c44088445016d 0xfc44b08aad0912 0x154c00380030c1e 0x40058011003e) (w 0x16a010c0111012 0x1600581b7000a 0x204400282a50fb5 0xc0108227068e))) (q (q (w 0x400388090036 0x16006800b0022 0xcc3ec857f03a9 0xbbc4838167054a) (w 0x5c44d8840f0e0a 0x32c193811b1146 0xc05f81eb08ca 0x8fc0ec8007002e)) (q (w 0x7c000800b1426 0x1f2010c00d000a 0x49c01181b70436 0x2c11f8553064e) (w 0xf454181d68047 0xd5c16b81b10626 0x4843f389dd088a 0x119411387df0052))))) (q (q (q (q (w 0x5c05f81eb0c1e 0xc02a800d0aa6 0x49c1708145000e 0x8c152800b0002) (w 0xc4a18327155a 0x7c000800d047e 0x87a001c0050042 0x6f2002c0030022)) (q (w 0x79a003c0110006 0x4dc028802b0276 0x40a006c0010016 0xeac1a882110706) (w 0x171411380030016 0x1c00684b5023e 0xe409b81df02f2 0x1c2003c00300ae))) (q (q (w 0x4a006c0030022 0xaac0004007800e 0x5e00182288027 0x7e000846303b9) (w 0x1f0436786350321 0x86002800b0c1e 0xd5400f820f0f9d 0x1e1c2a98b870042)) (q (w 0x12c005800d002e 0x48c003c0070026 0x2cfc3e7400d8022 0xf1400d87c7003e) (w 0x83455686cf024e 0x7411f832d138e 0x140058229007e 0x1c006804b0006)))) (q (q (q (w 0x362a9800a800f 0x1e32009c0110fb5 0x443f8401b8022 0x76307800a8023) (w 0x1200fca630009 0x1b3c00240218dd6 0xa61068004804b 0xeaa015c2a50001)) (q (w 0x14c00540038006 0xb606480008017 0x146a000c0b90001 0x28c002400f801e) (w 0xbe04c8006800b 0x1a00cc019000d 0x2c00840318396 0xac009400b8062))) (q (q (w 0x1c00c801b0016 0x4611f800e8017 0x1601080050fb1 0x22009c0190029) (w 0x13d408480b10006 0x7c1358489058e 0x1ed4328857f040e 0x8c3ec8a6110fa)) (q (w 0x6340128029155a 0x8fc4a1800f030e 0x9c00e8013001a 0x1401680070002) (w 0xbc01880170032 0x3400840018016 0x1400081850026 0xbc018800b0032)))))) (w 0x70056 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1073 u69 69),Z2145,(R u121 Z2945 121)⟩,⟨(R u7 Z341 7),(R u94 (R u92 Z1325 92) 94),(R u101 Z2317 101),Z3300⟩,⟨(R (R Z570 u28 28) u140 140),Z1572,(R u121 Z2516 121),Z3752⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),(R u62 Z2758 62),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4090,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1146 7),(R Z2195 u171 171),(R u121 Z3036 121)⟩,⟨(R u65 Z424 65),(R u92 Z1421 92),Z2368,Z3384⟩,⟨Z700,Z1603,Z2588,Z3896⟩,⟨Z905,(R u101 Z1932 101),Z2817,Z3998⟩⟩,⟨⟨⟨Z157,Z4119,Z157,Z157⟩,Z1194,(R u60 Z2229 60),(R u121 Z3142 121)⟩,⟨Z483,(R (R Z1469 u30 30) u157 157),Z2414,Z3488⟩,⟨(R u71 Z749 71),Z1728,Z2643,Z3938⟩,⟨(R Z942 u3 3),Z2011,(R u120 Z2906 120),(R Z4018 u26 26)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4147,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1235,Z2253,(R (R Z3235 u64 64) u191 191)⟩,⟨Z522,Z1553,Z2463,Z3635⟩,⟨Z797,(R Z1814 u100 100),Z2677,Z3955⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2086 u33 33),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4067 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1089,Z2161,(R (R Z2998 u124 124) u126 126)⟩,⟨(R u71 Z367 71),Z1353,Z2329,Z3318⟩,⟨Z599,Z1583,(R u121 Z2529 121),Z3757⟩,⟨Z868,(R u101 Z1898 101),(R u62 Z2771 62),Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4104 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1163 71),Z2217,(R u121 Z3040 121)⟩,⟨Z455,(R u92 Z1426 92),Z2383,Z3390⟩,⟨(R u7 Z714 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2592,(R Z3904 u26 26)⟩,⟨Z910,(R u101 Z1937 101),(R u120 Z2833 120),Z4002⟩⟩,⟨⟨⟨Z161,Z4123,Z161,Z161⟩,(R Z1206 u56 56),(R u60 Z2233 60),(R u121 Z3150 121)⟩,⟨Z493,Z1499,Z2427,Z3506⟩,⟨Z765,(R Z1735 u33 33),Z2647,(R Z3942 u26 26)⟩,⟨Z952,(R Z2034 u56 56),(R u120 Z2910 120),(R Z4023 u26 26)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4157,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u57 Z1253 57),(R (R Z2274 u100 100) u124 124),Z3252⟩,⟨Z531,Z1557,Z2482,Z3661⟩,⟨Z803,(R Z1839 u164 164),Z2700,(R (R Z3962 u14 14) u26 26)⟩,⟨Z1028,(R u121 Z2102 121),(R u121 Z2933 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1125,Z2167,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z386,(R (R Z1363 u28 28) u155 155),(R u62 Z2341 62),Z3324⟩,⟨Z632,Z1588,Z2548,Z3820⟩,⟨Z880,Z1905,(R u120 Z2783 120),(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1172 71),Z2221,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z470,(R u92 Z1434 92),Z2394,Z3430⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2613,Z3914⟩,⟨Z921,(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120),Z4007⟩⟩,⟨⟨⟨Z181,Z4133,Z181,Z181⟩,(R u120 Z1217 120),(R u60 Z2237 60),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z500,(R u94 Z1532 94),Z2435,Z3545⟩,⟨Z777,(R Z1760 u100 100),(R u60 Z2655 60),Z3947⟩,⟨Z964,(R u120 Z2057 120),(R u57 Z2921 57),(R Z4027 u26 26)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1270 121),(R u37 Z2284 37),Z3258⟩,⟨Z541,Z1562,Z2486,Z3668⟩,⟨(R u1 Z823 1),(R u37 Z1873 37),(R u37 Z2712 37),(R Z3967 u14 14)⟩,⟨Z1050,Z2117,(R u121 Z2937 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4078,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1137 7),Z2188,(R u57 Z3012 57)⟩,⟨(R u1 Z396 1),(R u92 Z1369 92),Z2356,Z3353⟩,⟨(R Z647 u69 69),Z1595,(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨Z894,(R u37 Z1910 37),(R u120 Z2795 120),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1183,Z2225,(R u57 Z3117 57)⟩,⟨Z478,(R (R u92 Z1444 92) u124 124),Z2408,Z3469⟩,⟨(R u71 Z742 71),Z1712,(R Z2619 u179 179),Z3922⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),(R u120 Z2888 120),Z4011⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4140,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u120 Z1226 120),Z2241,Z3231⟩,⟨(R Z514 u3 3),(R u94 Z1540 94),(R (R Z2456 u64 64) u176 176),Z3610⟩,⟨(R Z782 u14 14),(R (R Z1787 u3 3) u33 33),(R u60 Z2662 60),Z3951⟩,⟨Z970,(R u57 Z2070 57),(R u57 Z2925 57),Z4034⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1277 121),(R u101 Z2304 101),Z3262⟩,⟨Z548,Z1566,(R u57 Z2493 57),Z3701⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R u101 Z2736 101),(R Z3971 u14 14)⟩,⟨Z1062,(R (R Z2138 u58 58) u170 170),(R u121 Z2941 121),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1076,Z2148,(R u121 Z2980 121)⟩,⟨(R u7 Z342 7),(R u94 (R u92 Z1326 92) 94),(R u101 Z2320 101),(R u120 Z3310 120)⟩,⟨(R (R Z571 u28 28) u140 140),Z1577,(R u121 Z2519 121),Z3753⟩,⟨Z859,(R u101 Z1892 101),Z2760,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1148 7),Z2201,(R u121 Z3037 121)⟩,⟨Z436,(R u92 Z1422 92),Z2370,Z3385⟩,⟨(R u7 Z707 7),Z1606,Z2589,(R Z3898 u14 14)⟩,⟨Z906,(R u101 Z1933 101),Z2824,(R Z3999 u26 26)⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,Z1196,Z2230,(R u121 Z3143 121)⟩,⟨Z484,(R (R Z1470 u30 30) u157 157),Z2415,Z3500⟩,⟨(R u71 Z751 71),Z1729,Z2644,(R Z3939 u14 14)⟩,⟨(R Z943 u3 3),Z2022,(R u120 Z2907 120),(R Z4019 u26 26)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4148,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1248 57),Z2256,(R (R Z3236 u64 64) u191 191)⟩,⟨Z523,Z1554,Z2466,Z3644⟩,⟨Z799,Z1819,(R u120 Z2680 120),Z3959⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2093 121),(R u121 Z2930 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1097 u30 30) u150 150),Z2164,Z2999⟩,⟨(R u71 Z368 71),Z1355,Z2330,Z3319⟩,⟨(R (R Z621 u5 5) u14 14),Z1584,(R u121 Z2532 121),Z3810⟩,⟨Z871,(R u101 Z1899 101),(R u62 Z2773 62),Z3983⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4105 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),Z2218,(R u121 Z3041 121)⟩,⟨(R (R Z461 u14 14) u26 26),(R u92 Z1428 92),Z2388,Z3415⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2593,Z3906⟩,⟨Z911,(R u101 Z1938 101),(R u120 Z2834 120),Z4004⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4130,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u120 Z1212 120),Z2234,(R u62 Z3166 62)⟩,⟨Z496,(R u94 Z1527 94),Z2430,Z3519⟩,⟨Z768,(R Z1737 u33 33),(R u60 Z2649 60),Z3943⟩,⟨Z954,(R Z2035 u56 56),(R u120 Z2911 120),(R Z4024 u26 26)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4161,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1254 57),Z2276,Z3253⟩,⟨Z535,Z1558,Z2483,Z3663⟩,⟨Z804,(R Z1842 u164 164),(R u37 Z2703 37),(R Z3963 u14 14)⟩,⟨Z1032,(R u121 Z2106 121),(R u121 Z2934 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2168,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z387,(R (R Z1364 u28 28) u155 155),(R u62 Z2343 62),Z3327⟩,⟨Z635,Z1589,Z2560,Z3821⟩,⟨Z883,(R u37 Z1906 37),Z2786,Z3988⟩⟩,⟨⟨⟨Z87,(R Z4109 u100 100),Z87,Z87⟩,(R u71 Z1174 71),Z2222,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z472,(R u92 Z1437 92),Z2401,Z3443⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),(R Z3916 u100 100)⟩,⟨Z922,(R u37 (R u7 Z1971 7) 37),Z2843,Z4008⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4134,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u120 Z1221 120),Z2238,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z503,(R u94 Z1534 94),Z2437,Z3548⟩,⟨Z778,(R Z1761 u100 100),(R u60 Z2656 60),(R Z3948 u100 100)⟩,⟨Z966,(R Z2059 u100 100),(R u57 Z2922 57),(R Z4028 u26 26)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1271 121),(R u37 Z2285 37),Z3259⟩,⟨Z545,Z1563,Z2487,Z3670⟩,⟨(R u1 Z825 1),(R u37 Z1875 37),(R u37 Z2714 37),(R (R Z3968 u14 14) u100 100)⟩,⟨Z1054,Z2122,(R u121 Z2938 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1139 7),(R Z2191 u171 171),(R u57 Z3013 57)⟩,⟨(R u1 Z398 1),(R u92 Z1372 92),Z2359,Z3372⟩,⟨(R Z651 u69 69),Z1597,(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨Z897,(R u37 Z1911 37),Z2798,Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,(R u60 Z2226 60),(R u57 Z3118 57)⟩,⟨Z479,(R (R u92 Z1445 92) u124 124),Z2409,Z3470⟩,⟨(R u71 Z745 71),Z1724,Z2638,Z3924⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),(R u120 Z2889 120),Z4012⟩⟩,⟨⟨⟨Z284,Z4141,Z284,Z284⟩,(R u120 Z1227 120),(R u60 Z2242 60),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z515 u3 3),(R u94 Z1543 94),(R (R Z2458 u64 64) u176 176),Z3611⟩,⟨Z788,(R (R Z1788 u3 3) u33 33),Z2663,Z3952⟩,⟨Z982,(R u57 Z2074 57),(R u57 Z2926 57),Z4035⟩⟩,⟨⟨Z334,(R u121 Z1279 121),(R u101 Z2307 101),Z3263⟩,⟨Z551,Z1568,(R u57 Z2497 57),Z3745⟩,⟨(R u65 Z843 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2742 101),(R Z3972 u14 14)⟩,⟨Z1067,(R (R Z2140 u58 58) u170 170),(R u121 Z2942 121),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1080,Z2152,(R u121 Z2981 121)⟩,⟨(R u7 Z343 7),Z1341,(R u101 Z2322 101),(R (R Z3313 u124 124) u126 126)⟩,⟨(R (R Z572 u28 28) u140 140),Z1579,(R u121 Z2523 121),Z3754⟩,⟨Z864,(R u101 Z1895 101),(R u62 Z2762 62),Z3980⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1149 7),Z2207,(R u121 Z3038 121)⟩,⟨Z440,(R u92 Z1423 92),Z2373,Z3386⟩,⟨(R u7 Z710 7),Z1614,Z2590,Z3900⟩,⟨Z908,(R u101 Z1934 101),(R Z2829 u56 56),Z4000⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,Z1199,(R u60 Z2231 60),(R u121 Z3144 121)⟩,⟨Z485,(R (R Z1471 u30 30) u157 157),Z2418,Z3501⟩,⟨Z758,Z1732,Z2645,Z3940⟩,⟨Z947,Z2026,(R u120 Z2908 120),(R Z4021 u26 26)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4152,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1250 57),Z2262,Z3247⟩,⟨Z526,Z1555,Z2469,Z3645⟩,⟨Z800,Z1822,(R u120 Z2686 120),(R Z3960 u14 14)⟩,⟨(R u92 Z1005 92),(R u121 Z2096 121),(R u121 Z2931 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1098 u30 30) u150 150),Z2165,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z369 71),Z1358,(R u62 Z2332 62),Z3321⟩,⟨(R (R Z623 u5 5) u14 14),Z1585,Z2537,Z3816⟩,⟨Z876,(R u101 Z1901 101),(R Z2776 u56 56),Z3984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4106 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),Z2219,Z3105⟩,⟨(R (R Z465 u14 14) u26 26),(R u92 Z1431 92),Z2389,Z3425⟩,⟨(R u7 Z719 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2594,Z3908⟩,⟨Z917,(R u101 Z1939 101),(R u120 Z2837 120),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4131,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1213,(R u60 Z2235 60),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z497,(R u94 Z1529 94),Z2432,Z3522⟩,⟨Z775,Z1755,Z2650,Z3944⟩,⟨Z958,(R u120 Z2051 120),(R u57 Z2919 57),(R Z4025 u26 26)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1265 121),(R u37 Z2278 37),Z3256⟩,⟨Z538,Z1559,Z2484,Z3665⟩,⟨Z811,(R Z1843 u164 164),(R u37 Z2706 37),(R Z3964 u14 14)⟩,⟨(R Z1046 u5 5),(R u121 Z2109 121),(R u121 Z2935 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1132 7),Z2169,(R u57 Z3010 57)⟩,⟨(R u1 Z389 1),(R (R Z1365 u28 28) u155 155),(R u62 Z2346 62),Z3328⟩,⟨Z638,Z1592,(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R Z889 u26 26),(R u37 Z1907 37),(R u120 Z2791 120),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4113 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),Z2223,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z473,(R (R u92 Z1442 92) u124 124),Z2404,Z3446⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),(R Z2616 u179 179),Z3919⟩,⟨Z924,(R u37 (R u7 Z1973 7) 37),Z2858,Z4009⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4135,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u120 Z1224 120),(R u60 Z2239 60),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z509,(R u94 Z1537 94),Z2439,Z3550⟩,⟨(R Z779 u14 14),Z1765,Z2657,Z3949⟩,⟨Z968,Z2064,(R u57 Z2923 57),(R Z4029 u26 26)⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1274 121),(R u37 Z2287 37),Z3260⟩,⟨Z546,Z1564,Z2488,Z3689⟩,⟨(R u1 Z830 1),(R u37 Z1879 37),(R u37 Z2716 37),(R Z3969 u14 14)⟩,⟨Z1056,Z2124,(R u121 Z2939 121),(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1141 7),(R Z2193 u171 171),(R u57 Z3014 57)⟩,⟨(R u1 Z402 1),Z1384,Z2362,Z3380⟩,⟨(R u94 Z681 94),Z1598,Z2573,Z3866⟩,⟨Z899,(R u37 Z1913 37),(R Z2804 u126 126),Z3993⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,Z1187,Z2227,(R u57 Z3123 57)⟩,⟨Z481,(R (R u92 Z1446 92) u124 124),Z2411,Z3472⟩,⟨(R u71 Z746 71),Z1726,Z2641,Z3926⟩,⟨(R Z938 u3 3),(R u101 (R u71 Z1999 71) 101),(R u120 Z2891 120),Z4016⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,(R u120 Z1228 120),(R u60 Z2243 60),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z518 u3 3),(R (R u94 Z1548 94) u126 126),(R (R Z2460 u64 64) u176 176),Z3613⟩,⟨Z791,(R (R Z1791 u3 3) u33 33),(R u60 Z2667 60),Z3953⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2076 57),(R u57 Z2927 57),Z4037⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1280 121),(R u101 Z2313 101),(R u120 Z3298 120)⟩,⟨Z557,Z1569,(R u57 Z2499 57),Z3746⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z2748,(R Z3973 u14 14)⟩,⟨(R Z1070 u69 69),(R (R Z2141 u58 58) u170 170),(R u121 Z2943 121),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4066,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1083,Z2158,(R u121 Z2982 121)⟩,⟨(R u7 Z344 7),Z1352,Z2325,Z3317⟩,⟨Z594,Z1580,(R u121 Z2525 121),Z3756⟩,⟨Z865,(R u101 Z1896 101),(R u62 Z2770 62),(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4103 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1161 71),Z2214,(R u121 Z3039 121)⟩,⟨Z444,(R u92 Z1425 92),Z2382,Z3388⟩,⟨(R u7 Z713 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2591,Z3902⟩,⟨Z909,(R u101 Z1936 101),(R Z2830 u56 56),Z4001⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,(R Z1205 u56 56),Z2232,(R u121 Z3149 121)⟩,⟨Z486,(R (R Z1472 u30 30) u157 157),Z2420,Z3505⟩,⟨Z764,(R Z1734 u33 33),Z2646,Z3941⟩,⟨Z950,Z2029,(R u120 Z2909 120),(R (R Z4022 u26 26) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4153,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1251 57),(R (R Z2273 u100 100) u124 124),Z3251⟩,⟨Z529,Z1556,Z2475,Z3651⟩,⟨Z802,Z1834,(R (R Z2697 u100 100) u124 124),(R Z3961 u14 14)⟩,⟨Z1019,(R u121 Z2100 121),(R u121 Z2932 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1100 u30 30) u150 150),Z2166,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z370 71),(R (R Z1362 u28 28) u155 155),(R u62 Z2335 62),Z3322⟩,⟨Z626,Z1586,Z2541,Z3817⟩,⟨Z877,(R u101 (R Z1904 u69 69) 101),(R u120 Z2780 120),Z3986⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4107 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1171 71),Z2220,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z466 u14 14) u26 26),(R u92 Z1432 92),Z2392,Z3427⟩,⟨(R u7 Z722 7),(R u94 Z1647 94),Z2606,Z3910⟩,⟨Z919,Z1958,(R u120 Z2839 120),Z4006⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4132,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u120 Z1215 120),Z2236,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z499,(R u94 Z1531 94),Z2434,Z3525⟩,⟨Z776,Z1758,Z2651,Z3945⟩,⟨Z961,(R u120 Z2053 120),(R u57 Z2920 57),(R Z4026 u26 26)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1268 121),(R u37 Z2281 37),Z3257⟩,⟨Z540,Z1560,Z2485,Z3666⟩,⟨(R u1 Z814 1),(R Z1844 u164 164),(R u37 Z2710 37),(R Z3965 u14 14)⟩,⟨(R Z1049 u5 5),Z2112,(R u121 Z2936 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2170,(R u57 Z3011 57)⟩,⟨(R u1 Z395 1),(R (R Z1366 u28 28) u155 155),(R Z2351 u14 14),Z3351⟩,⟨Z644,Z1594,(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨Z891,(R u37 Z1908 37),(R u120 Z2792 120),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1182,Z2224,(R u57 Z3116 57)⟩,⟨Z476,(R (R u92 Z1443 92) u124 124),Z2406,Z3449⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R Z2618 u179 179),Z3920⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),(R u120 Z2886 120),Z4010⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4139,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1225,(R u60 Z2240 60),Z3211⟩,⟨Z512,(R u94 Z1538 94),Z2450,Z3608⟩,⟨(R Z780 u14 14),Z1773,(R u60 Z2661 60),Z3950⟩,⟨Z969,(R u57 Z2067 57),(R u57 Z2924 57),(R Z4033 u26 26)⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1276 121),(R u37 Z2290 37),Z3261⟩,⟨Z547,Z1565,(R u57 Z2490 57),Z3690⟩,⟨(R Z833 u145 145),(R u37 Z1880 37),(R Z2722 u181 181),(R Z3970 u14 14)⟩,⟨Z1058,Z2135,(R u121 Z2940 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1143 7),(R Z2194 u171 171),(R u57 Z3015 57)⟩,⟨(R Z410 u137 137),Z1393,Z2366,Z3382⟩,⟨(R u94 Z686 94),Z1600,Z2579,Z3868⟩,⟨Z903,(R u37 Z1915 37),Z2806,Z3994⟩⟩,⟨⟨⟨Z155,Z4118,Z155,Z155⟩,Z1193,Z2228,(R u57 Z3124 57)⟩,⟨Z482,Z1447,Z2412,Z3475⟩,⟨(R u71 Z748 71),Z1727,Z2642,Z3928⟩,⟨(R Z940 u3 3),(R u101 (R u71 Z2000 71) 101),(R u120 Z2896 120),(R Z4017 u26 26)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4146,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1229,Z2250,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z519 u3 3),(R (R u94 Z1550 94) u126 126),(R (R Z2461 u64 64) u176 176),Z3632⟩,⟨Z794,(R Z1813 u100 100),(R u120 Z2674 120),Z3954⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 Z2080 57),(R u57 Z2928 57),(R Z4038 u100 100)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 (R u92 Z1315 92) 94),(R u101 Z2316 101),(R u120 Z3299 120)⟩,⟨(R (R Z569 u28 28) u140 140),Z1571,(R u57 Z2503 57),Z3749⟩,⟨(R u65 Z853 65),(R u101 Z1890 101),Z2753,(R Z3974 u14 14)⟩,⟨(R Z1072 u69 69),(R (R Z2143 u58 58) u170 170),(R u121 Z2944 121),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
