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
private def s2475552 : Store4 := (node (node (node (node (node (lf 286725) (lf 1400875) (lf 5973401625) (lf 17249067201)) (node (lf 5435957257) (lf 7084346957107568115856) (lf 123709890961617) (lf 3285391)) (node (lf 7969822190145161560200) (lf 69823216705583) (lf 7449976939) (lf 100067101294636)) (node (lf 11208532131) (lf 1925315) (lf 2056419) (lf 17046683727))) (node (node (lf 10000343173) (lf 216197523944275980) (lf 6376104027) (lf 3260687)) (node (lf 3422740499) (lf 294932) (lf 15772459235) (lf 1695879)) (node (lf 2214846487) (lf 140200551866527) (lf 15906726117) (lf 13893025846)) (node (lf 6778363941) (lf 663631) (lf 7986798679) (lf 6778363941))) (node (node (lf 22541666230281) (lf 7449600047) (lf 761933) (lf 3309861)) (node (lf 30238247673875) (lf 9076626847213796245654) (lf 1892455) (lf 117657945423896)) (node (lf 14966841503) (lf 1630403) (lf 9372022478413690945710) (lf 13087801408)) (node (lf 10847144912193109418018) (lf 745555) (lf 8255266875) (lf 10847144912193109418018))) (node (node (lf 647185) (lf 35737416572945) (lf 140202833862871) (lf 3342663)) (node (lf 6715326495144419672198) (lf 12550774941) (lf 7047274597) (lf 15302099044)) (node (lf 106113677893785) (lf 1468229559387799623) (lf 1007715) (lf 17047249022)) (node (lf 216195324652584968) (lf 52232641372183) (lf 572024230805094462) (lf 216195324652584968)))) (node (node (node (lf 1335429) (lf 129204361732267) (lf 5973401625) (lf 3162371)) (node (lf 9731940489) (lf 417827) (lf 8302034753247350751392) (lf 3187075)) (node (lf 102815008792731) (lf 106115691405487) (lf 8255299691) (lf 11543314476)) (node (lf 11476983971) (lf 7315497029) (lf 1859763) (lf 126458199326806))) (node (node (lf 11074117765) (lf 11611185293) (lf 14832853147) (lf 3227927)) (node (lf 7748434236364146507923) (lf 279253416822489110) (lf 1876069) (lf 15436144742)) (node (lf 4228112411) (lf 9371810785588751483038) (lf 15906480301) (lf 126456051843126)) (node (lf 125905424130211) (lf 1712335) (lf 17114783959) (lf 125905424130211))) (node (node (lf 92918464454789) (lf 16040468655) (lf 123160135155868) (lf 3260715)) (node (lf 10256632915856673923090) (lf 106115288719513) (lf 4353900032388126785574) (lf 139648178307096)) (node (lf 53330676293663) (lf 5167980613) (lf 17248919785) (lf 117660629778496)) (node (lf 127005338443943) (lf 14698602707) (lf 17114816699) (lf 127005338443943))) (node (node (lf 1302673) (lf 106114751783081) (lf 8265145767599913156766) (lf 3293515)) (node (lf 396334361072549908) (lf 1564735) (lf 7047274537) (lf 100066832859176)) (node (lf 123708011454621) (lf 3837319128084159971396) (lf 811059) (lf 15033172040)) (node (lf 97318121824421) (lf 4353854988144777674774) (lf 141304358887615) (lf 97318121824421)))) (node (node (node (lf 1335443) (lf 1053937981860438178) (lf 729161) (lf 3293443)) (node (lf 14027071633) (lf 12282388643) (lf 9445746396616225063072) (lf 11275395112)) (node (lf 981871590655615122) (lf 106115691372703) (lf 9224444023324234498218) (lf 125355869110316)) (node (lf 3020202019) (lf 14832771277) (lf 2023543) (lf 139653010145376))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 9224371956933029675162) (lf 3244315)) (node (lf 1677893637) (lf 531458844581478422) (lf 486445941139456036) (lf 94568200896536)) (node (lf 10805829783) (lf 4362584096) (lf 13503516619794991923246) (lf 12482838586)) (node (lf 125905424130181) (lf 1712209) (lf 16577650871) (lf 125905424130181))) (node (node (lf 756683911430455428) (lf 16040452263) (lf 53332690034775) (lf 3260721)) (node (lf 100615582834835) (lf 105565532782744) (lf 131407143297191) (lf 12483526714)) (node (lf 10625756950164884619280) (lf 6778626117) (lf 1153052362330144944) (lf 139650862661696)) (node (lf 127005875364007) (lf 5570600981) (lf 8188166236) (lf 127005875364007))) (node (node (lf 1433735) (lf 97318390276241) (lf 53332690051153) (lf 3211615)) (node (lf 88520954929289) (lf 69823350956091) (lf 57731139051561) (lf 11274879016)) (node (lf 123708011454609) (lf 1486246157188972620) (lf 2056437) (lf 14362001487)) (node (lf 128104447402121) (lf 9076798002144061571222) (lf 140203773386943) (lf 128104447402121)))) (node (node (node (lf 1089541) (lf 26941055131685) (lf 5973286937) (lf 3178765)) (node (lf 1543675923) (lf 409636) (lf 7181492323) (lf 12886007872)) (node (lf 14832345237) (lf 105015911309487) (lf 7315693645) (lf 105565330604086)) (node (lf 55528357437477) (lf 15906611405) (lf 974903) (lf 55528357437477))) (node (node (lf 1630343) (lf 4228243499) (lf 761947) (lf 3211553)) (node (lf 86321931657363) (lf 135802505322647) (lf 8707908163813707907236) (lf 13087473688)) (node (lf 12819095707) (lf 141300197744817) (lf 17114718439) (lf 123157785346106)) (node (lf 56628003282983) (lf 14027432081) (lf 1007707) (lf 56628003282983))) (node (node (lf 95118293049477) (lf 35737416622125) (lf 69825364418591) (lf 3178821)) (node (lf 118209782161559) (lf 549471593488007194) (lf 9076843046387410583718) (lf 1278031)) (node (lf 106113677910169) (lf 1026932878448541828) (lf 1153051262549885104) (lf 14362894422)) (node (lf 1384489) (lf 50583441129492) (lf 884828) (lf 1384489))) (node (node (lf 1187857) (lf 106114751733905) (lf 123710025212121) (lf 3309923)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 15638257833) (lf 123156577386536)) (node (lf 6644080675) (lf 1925325) (lf 2056439) (lf 15301640271)) (node (lf 8560081976655523119240) (lf 1777753) (lf 9445881521099197104318) (lf 8560081976655523119240))))) (node (node (node (node (lf 141839281831940) (lf 10994736874783114616866) (lf 53332287348809) (lf 141304358772929)) (node (lf 3288604689) (lf 1466419) (lf 123709890896033) (lf 3309935)) (node (lf 1269787) (lf 69823216705567) (lf 7315742819) (lf 102266124582956)) (node (lf 11476967587) (lf 1925339) (lf 2056403) (lf 17047347326))) (node (node (lf 11074084997) (lf 486415151055323172) (lf 6241869907) (lf 3293455)) (node (lf 10134659219) (lf 1499191) (lf 15369789603) (lf 14362402902)) (node (lf 4228128799) (lf 140200551833775) (lf 15906726061) (lf 117659958689846)) (node (lf 6778298373) (lf 647239) (lf 7986798647) (lf 6778298373))) (node (node (lf 40134926016521) (lf 11879702699) (lf 123709890977949) (lf 3211559)) (node (lf 30238650343447) (lf 9076653869361651826838) (lf 61029808365639) (lf 123155503644696)) (node (lf 8191210140627843104918) (lf 1728707) (lf 16040960209) (lf 12885491776)) (node (lf 96218610196643) (lf 679955) (lf 8255135803) (lf 96218610196643))) (node (node (lf 647215) (lf 11215841098488869093392) (lf 123710025162911) (lf 3162443)) (node (lf 1253401) (lf 12953428125) (lf 57731273498697) (lf 15436316774)) (node (lf 123705863938201) (lf 963883583311200390) (lf 1007699) (lf 647240)) (node (lf 468400752277372964) (lf 4353854988144777773126) (lf 572024230804963390) (lf 468400752277372964)))) (node (node (node (lf 1597573) (lf 102815948431523) (lf 6510288969) (lf 3195139)) (node (lf 10805715081) (lf 417811) (lf 9445746397716005191840) (lf 3219847)) (node (lf 120409073885339) (lf 106115691405471) (lf 7449960491) (lf 13892943916)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 1728691) (lf 139652339056726))) (node (node (lf 13221601413) (lf 8707655931444491223180) (lf 14967070931) (lf 3277079)) (node (lf 1220629) (lf 531458844581576742) (lf 59930162520101) (lf 17046757502)) (node (lf 6375596059) (lf 1581121) (lf 1067481769849749676) (lf 139650191573046)) (node (lf 125905692565667) (lf 1695943) (lf 17114783927) (lf 125905692565667))) (node (node (lf 92919001325701) (lf 11745452199) (lf 121510666272924) (lf 3309867)) (node (lf 10256777031044749778962) (lf 101717107875993) (lf 4353927054535982366758) (lf 11275567144)) (node (lf 35736342700049) (lf 6778593349) (lf 17248886993) (lf 123158187999296)) (node (lf 127005875314855) (lf 14430134419) (lf 16846250171) (lf 127005875314855))) (node (node (lf 1433745) (lf 11879702697) (lf 9371954918371161129118) (lf 3342667)) (node (lf 396330512580509704) (lf 35738356244535) (lf 57731273269289) (lf 102265856147496)) (node (lf 106113677861009) (lf 3837319124235667931144) (lf 679987) (lf 15301640264)) (node (lf 92919941079177) (lf 122609976533143) (lf 140204578824415) (lf 92919941079177)))) (node (node (node (lf 1597587) (lf 1053944579064430763) (lf 5973286937) (lf 3326211)) (node (lf 14027202705) (lf 12282388627) (lf 6913040483) (lf 11543830572)) (node (lf 981886983952629915) (lf 140200686117047) (lf 1941613) (lf 126455380754476)) (node (lf 6778298403) (lf 15906513101) (lf 1040503) (lf 126459138850916))) (node (node (lf 1122439) (lf 4228259887) (lf 1810525) (lf 3277083)) (node (lf 1677893637) (lf 105015642841255) (lf 468429893160960036) (lf 100065759117336)) (node (lf 12819112095) (lf 4362469408) (lf 13503584176538449985582) (lf 12482895930)) (node (lf 125905692565637) (lf 53331750363153) (lf 2056315) (lf 125905692565637))) (node (node (lf 1207006482650996740) (lf 16040583343) (lf 69825498701911) (lf 3211583)) (node (lf 118207768879251) (lf 1531963) (lf 9076870068535266394310) (lf 12886179904)) (node (lf 88521357631641) (lf 11953940561512800755716) (lf 1071986469257216176) (lf 1597512)) (node (lf 6715398561535624495238) (lf 5973254165) (lf 999532) (lf 6715398561535624495238))) (node (node (lf 1433759) (lf 11879686313) (lf 436900847076180048) (lf 3277151)) (node (lf 119307817394327) (lf 35738356211759) (lf 7047028777) (lf 11274936360)) (node (lf 1335331) (lf 1695949) (lf 2007267) (lf 14362992726)) (node (lf 97318121808009) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 97318121808009)))) (node (node (node (lf 2483200005) (lf 59926672416811) (lf 123709622509721) (lf 3162383)) (node (lf 1812111379) (lf 409620) (lf 6913024035) (lf 1597575)) (node (lf 14832345229) (lf 105015911309471) (lf 7315693613) (lf 13087719478)) (node (lf 2751766533) (lf 14832738445) (lf 8523800679) (lf 2751766533))) (node (node (lf 1122313) (lf 7449468971) (lf 6510321741) (lf 3277089)) (node (lf 86321931657349) (lf 7010591510958326464662) (lf 9003056068993060733092) (lf 10201137176)) (node (lf 14966579355) (lf 17248559281) (lf 16040911023) (lf 125356808634426)) (node (lf 56628540153895) (lf 15101206673) (lf 1007675) (lf 56628540153895))) (node (node (lf 112710479093893) (lf 35737416622121) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 100615985488019) (lf 9224227823600260169882) (lf 9076870068535266164902) (lf 1695900)) (node (lf 123705863954585) (lf 1630279) (lf 1007735) (lf 15033983072)) (node (lf 22542605918217) (lf 48384015106068) (lf 2089087) (lf 22542605918217))) (node (node (lf 2214731789) (lf 12953460905) (lf 123710025212113) (lf 3178861)) (node (lf 7969822190145161576596) (lf 69823350956063) (lf 15638241449) (lf 125355600674856)) (node (lf 2886000675) (lf 1794255) (lf 2023651) (lf 15302516836)) (node (lf 8560118005452542083208) (lf 6510288983) (lf 9445881518900173848766) (lf 8560118005452542083208))))) (node (node (node (node (lf 1106053) (lf 10994736881380318601250) (lf 6510288983) (lf 17248821441)) (node (lf 5436088337) (lf 450611) (lf 123709622460577) (lf 3342703)) (node (lf 1270064574955216914) (lf 96114251522628260181950494) (lf 7315742763) (lf 105564659515436)) (node (lf 12013838499) (lf 1053962173398220994) (lf 2056371) (lf 123159664394326))) (node (node (lf 13221568645) (lf 486415151055323148) (lf 6241869851) (lf 3326223)) (node (lf 10403094675) (lf 30239992635415) (lf 15772475619) (lf 15033491552)) (node (lf 6375612447) (lf 140200551833759) (lf 15906676941) (lf 123157516910646)) (node (lf 88255274378863047984037892) (lf 778319) (lf 7986667575) (lf 88255274378863047984037892))) (node (node (lf 40134926082057) (lf 11879702695) (lf 123709890863261) (lf 3309863)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 4353927054535982596166) (lf 125354526933016)) (node (lf 1318945) (lf 1859779) (lf 16040960177) (lf 12885549120)) (node (lf 100616656707747) (lf 6107619411) (lf 17114816747) (lf 100616656707747))) (node (node (lf 1216014783430770704) (lf 97318524526761) (lf 140202833862815) (lf 3195211)) (node (lf 18143619768341) (lf 12886425772) (lf 57731273498665) (lf 17046929534)) (node (lf 106113677893777) (lf 1035941177349128326) (lf 1007667) (lf 1695816)) (node (lf 468400752277372936) (lf 4353854988144777773078) (lf 572024230268092478) (lf 468400752277372936)))) (node (node (node (lf 1204359) (lf 129205167038635) (lf 794713) (lf 3227907)) (node (lf 11879456905) (lf 3959873587) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 102815008776339) (lf 140200686117051) (lf 7181459499) (lf 117659287601196)) (node (lf 1351717) (lf 6241755149) (lf 9224480056518695862450) (lf 125359358771296))) (node (node (lf 11074183301) (lf 1433647) (lf 16846151899) (lf 3326231)) (node (lf 1677893651) (lf 531458844581576726) (lf 59930162274341) (lf 10470227992)) (node (lf 4228112407) (lf 35738356162593) (lf 1957999) (lf 105565599039546)) (node (lf 95119098552453) (lf 1827023) (lf 16577781975) (lf 95119098552453))) (node (node (lf 92919001391241) (lf 16040452267) (lf 123160135041180) (lf 3326251)) (node (lf 10256777044239291965458) (lf 106115288604825) (lf 4353927053985891008550) (lf 11544002604)) (node (lf 53330676293657) (lf 4899512325) (lf 17248886961) (lf 125357211287616)) (node (lf 100617059360931) (lf 14698569875) (lf 16846119099) (lf 100617059360931))) (node (node (lf 1695889) (lf 12953460911) (lf 9371950412022486253726) (lf 3211601)) (node (lf 396334361072533512) (lf 35738356244527) (lf 7047258185) (lf 105564391079976)) (node (lf 123705863905425) (lf 3837319128084159971336) (lf 549504032302579762) (lf 15435874376)) (node (lf 128104447402149) (lf 9076798002144061571270) (lf 140204578824383) (lf 128104447402149)))) (node (node (node (lf 1597603) (lf 1053944579064422562) (lf 729113) (lf 3350935)) (node (lf 7674638256168252833928) (lf 12550824099) (lf 7181475939) (lf 12214919222)) (node (lf 981886983952621714) (lf 140200686117039) (lf 7315742821) (lf 139649520484396)) (node (lf 3020234789) (lf 15906480325) (lf 974951) (lf 139653278580836))) (node (node (lf 1237127) (lf 7449485359) (lf 6510321755) (lf 3326235)) (node (lf 204821) (lf 100617327796375) (lf 9003074085041039229124) (lf 102264782405656)) (node (lf 14966595743) (lf 12953575601) (lf 16040943847) (lf 13893058618)) (node (lf 1368103) (lf 12396644407632502292496) (lf 1040507) (lf 1368103))) (node (node (lf 95118293082253) (lf 8781505959783715651750) (lf 53332690001951) (lf 3277119)) (node (lf 100615985504407) (lf 549473243359494186) (lf 9076870068535266394278) (lf 1597596)) (node (lf 106113677910173) (lf 125907840311429) (lf 1153052362329948336) (lf 1597519)) (node (lf 8486285992611741450374) (lf 6241689621) (lf 999516) (lf 8486285992611741450374))) (node (node (lf 1695919) (lf 12953460909) (lf 436900847076180000) (lf 3318163)) (node (lf 119307280507017) (lf 35738356211743) (lf 15638257893) (lf 13892911144)) (node (lf 2617548835) (lf 1679555) (lf 2007251) (lf 15033172047)) (node (lf 6789194545579406164104) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 6789194545579406164104)))) (node (node (node (lf 4630814725) (lf 59926403964965) (lf 15034163414) (lf 3211535)) (node (lf 5570207763) (lf 3355738132) (lf 13060772241828668530722) (lf 1105992)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 7315497005) (lf 12214403126)) (node (lf 6778331173) (lf 8707854109071898083468) (lf 8523800663) (lf 6778331173))) (node (node (lf 22541666164741) (lf 4228243495) (lf 794717) (lf 3178789)) (node (lf 85771907383428) (lf 9076653869361651925158) (lf 9003074083391570215076) (lf 10201194520)) (node (lf 12819095703) (lf 9445602264933327044768) (lf 17114718383) (lf 126456320278586)) (node (lf 10846928735012546469922) (lf 1008921229322190992) (lf 8523833451) (lf 10846928735012546469922))) (node (node (lf 112711552966797) (lf 35737416605737) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 118209782145171) (lf 12953542829) (lf 9076870067985174806694) (lf 14362574934)) (node (lf 123708011454623) (lf 56630687899719) (lf 974947) (lf 15302418532)) (node (lf 26940786663433) (lf 50583441014804) (lf 69826438225983) (lf 26940786663433))) (node (node (lf 2214731785) (lf 11879653521) (lf 123710025212065) (lf 3211631)) (node (lf 7969822186296669536392) (lf 34638576148511) (lf 128108541542568) (lf 126455112319016)) (node (lf 6644129827) (lf 1925327) (lf 2023635) (lf 15435874383)) (node (lf 8560118009301034123400) (lf 5973401673) (lf 9408965512754617893054) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204357) (lf 96218878664867) (lf 5973401673) (lf 141304291655872)) (node (lf 5436219409) (lf 483379) (lf 9445746397716005191888) (lf 3252619)) (node (lf 87421711769747) (lf 106115691405495) (lf 7449960547) (lf 13087637548)) (node (lf 15235063971) (lf 6241755205) (lf 1859795) (lf 125358687682646))) (node (node (lf 10000375941) (lf 486415151055273996) (lf 14967087323) (lf 3211543)) (node (lf 10403111059) (lf 34638307581975) (lf 15504007331) (lf 15301927012)) (node (lf 2080595991) (lf 7084410014100092207262) (lf 15906676909) (lf 125356540198966)) (node (lf 95119098552483) (lf 909391) (lf 17114783975) (lf 95119098552483))) (node (node (lf 9740061028098951421956) (lf 12819243183) (lf 123160135155916) (lf 3326247)) (node (lf 47832447049751) (lf 106115288719529) (lf 4353927054535982596134) (lf 126454038577176)) (node (lf 35736342749209) (lf 1613893) (lf 16040927409) (lf 13893107776)) (node (lf 100617059377319) (lf 5839151123) (lf 17114816731) (lf 100617059377319))) (node (node (lf 1187975) (lf 11879702701) (lf 140202699579551) (lf 3244363)) (node (lf 18143619751945) (lf 12483657884) (lf 7047274569) (lf 94569274638376)) (node (lf 123705863938193) (lf 44535120453701) (lf 811091) (lf 14362001480)) (node (lf 468400752277356552) (lf 4353827965996922093590) (lf 572022031244836926) (lf 468400752277356552)))) (node (node (node (lf 1335431) (lf 102816082649251) (lf 6510288921) (lf 3252619)) (node (lf 11879587985) (lf 12550856883) (lf 9445746397715736690848) (lf 1278087)) (node (lf 120407194820755) (lf 106115691372719) (lf 16040943787) (lf 123156845821996)) (node (lf 2751766563) (lf 14027432133) (lf 2007268) (lf 126458870415456))) (node (node (lf 13221798021) (lf 3288719403) (lf 14967070875) (lf 3195163)) (node (lf 172051) (lf 531454995955236886) (lf 486445941139456068) (lf 92369177608216)) (node (lf 6375596055) (lf 4362584112) (lf 69826438291503) (lf 13087752250)) (node (lf 125905692598437) (lf 1958095) (lf 16577781943) (lf 125905692598437))) (node (node (lf 684626317392527492) (lf 12819226791) (lf 1826911) (lf 3178801)) (node (lf 87421443301523) (lf 105565532897448) (lf 128108608413863) (lf 12215091254)) (node (lf 53330676293649) (lf 55530236715013) (lf 1153052362330144976) (lf 126456722931776)) (node (lf 127005875298467) (lf 6241804309) (lf 8255283293) (lf 127005875298467))) (node (node (lf 1302663) (lf 106114751766697) (lf 1843297) (lf 3244369)) (node (lf 84122774184073) (lf 35738356244511) (lf 7047258153) (lf 13087604776)) (node (lf 123708011454617) (lf 876623) (lf 2023669) (lf 17046683720)) (node (lf 97318121824393) (lf 8191327264458147414166) (lf 140204578693311) (lf 97318121824393)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 6510288969) (lf 3211529)) (node (lf 1204243) (lf 3422855189) (lf 6778806307) (lf 12483354682)) (node (lf 10537312397) (lf 140200686117023) (lf 7315742765) (lf 102266795671606)) (node (lf 24741763391493) (lf 13758931085) (lf 974935) (lf 139653412798566))) (node (node (lf 1368199) (lf 3154468903) (lf 6510321755) (lf 3178785)) (node (lf 172037) (lf 105015642742935) (lf 9003074085041039229092) (lf 105563317338136)) (node (lf 10671579287) (lf 17248559295) (lf 17114718443) (lf 117660227125306)) (node (lf 56627600613411) (lf 15101206733) (lf 1007723) (lf 56627600613411))) (node (node (lf 112711552868493) (lf 1450033) (lf 69825364451415) (lf 3350935)) (node (lf 118208171548823) (lf 549473243359494170) (lf 8781695141208057757862) (lf 1278024)) (node (lf 123705863954589) (lf 112163408068740) (lf 1153052362061512880) (lf 1695939)) (node (lf 8486322024707295297670) (lf 50583441129540) (lf 8188166236) (lf 8486322024707295297670))) (node (node (lf 927837191354318982) (lf 11879686289) (lf 436899747296051232) (lf 3342687)) (node (lf 6789122479188201341064) (lf 69823350956087) (lf 128108608659625) (lf 117659019165736)) (node (lf 2885984291) (lf 1794253) (lf 2007219) (lf 15034081376)) (node (lf 8560118009301034123428) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 8560118009301034123428)))) (node (node (node (lf 9463472261) (lf 59926672416805) (lf 14564376728) (lf 3244303)) (node (lf 1812127763) (lf 3355738132) (lf 15504023779) (lf 1105999)) (node (lf 2214846491) (lf 140200551866543) (lf 13429720636300764741676) (lf 12214460470)) (node (lf 3020201989) (lf 1695823) (lf 8523800631) (lf 3020201989))) (node (node (lf 40134925950981) (lf 7449468967) (lf 6510321741) (lf 3227941)) (node (lf 1237015) (lf 9076653869361651925142) (lf 9003074085041038983332) (lf 13892780056)) (node (lf 14966579351) (lf 1614019) (lf 140203773485287) (lf 139650460008506)) (node (lf 10847144907794660253730) (lf 712787) (lf 8523833403) (lf 10847144907794660253730))) (node (node (lf 918828892453707908) (lf 35737416605713) (lf 140202833862875) (lf 3293511)) (node (lf 118209782210711) (lf 12953542813) (lf 1908841) (lf 15033663584)) (node (lf 88521223381137) (lf 1468229558850879559) (lf 974899) (lf 15436636262)) (node (lf 26940786647049) (lf 1761367) (lf 572024230805094494) (lf 26940786647049))) (node (node (lf 3288473609) (lf 12953460881) (lf 141302345490641) (lf 3244399)) (node (lf 7969822190145161576584) (lf 69823216705591) (lf 1925227) (lf 139649252048936)) (node (lf 3615787041520735256611) (lf 1794243) (lf 2023603) (lf 15436734566)) (node (lf 8560118009301034107016) (lf 729175) (lf 17249067233) (lf 8560118009301034107016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6620284170ecd 0x1e643c284070ed1 0xf942b582ac8f33 0x31e063845505ea) (w 0x60c1088381002d 0x1cec1a583d68703 0x72c0fe479b8e62 0x72c378479d89f2)) (q (w 0x1e7e27084ef0eda 0x55e0b3815700ed 0x59e2e285c70709 0x98c30d86890c9d) (w 0x1e86041864f80ca 0x184a3d1c5bb0ba5 0x155a3d2c0030c2a 0xcba3d3c3bb04fa))) (q (q (w 0x6040eb47a984ae 0x112a3d5c1fd03fe 0x1a1c33343838706 0x112e00183710c1a) (w 0x1eb6034806b064d 0xa6a3d7c0bf0559 0xa1c14c47b1850a 0x183e307860c8f67)) (q (w 0xc7438e47b58006 0x1ede14382850e62 0x194305868b0c39 0xeec24647b98006) (w 0x1ef60a683308f77 0xa623dfc2870535 0x1340fe47c1833a 0x1343d547c384fa)))) (q (q (q (w 0xb3418b827b00ee 0x1f160c682988f57 0x75a3e3c1bb0555 0x68414c41d78312) (w 0x1f2e0ca82988f93 0x189603286150c49 0x1db23e6c4fb0ed5 0x110c1c247cf89d2)) (q (w 0x6ec26347d1888a 0x1f5614980168fa7 0x19923ebc2f7065d 0x1941b8861d0d16) (w 0x1f363e686f08fb3 0x18ce31986810c91 0x19263978697002d 0x1f6e166826f03e9))) (q (q (w 0xfc2317c68b0c5d 0xefc1ed47dd8b52 0x1da3f0c3ff0fbf 0x71c0fe47e384d2) (w 0xc3c15d47e584d2 0x4ce09980768fcf 0xa4415d47e9848e 0x15fc16147eb838a)) (q (w 0x71c3f3830f0fdb 0xc2e18580768fcf 0x1fbe18985ab0be9 0x1fc60e282910581) (w 0x1752268c4d10bf9 0x71400b47f38b76 0x16d428d85d28feb 0x1fe62e482da8fef))))) (q (q (q (q (w 0x1fee2d58325057d 0x7fa3fec1a903f5 0x1da3ffc273035e 0xc1c15f4801838e) (w 0x7f40c081fe9007 0xc5418b80768303 0x89c2828204900b 0x146c2ec42058442)) (q (w 0x71c18c82ba8443 0x201e18e82be844f 0xc2a404c4530bc5 0x185433543098612) (w 0x185614887d48617 0x1f5623085a90bed 0x202e18f832100ed 0xafa406c1090285))) (q (q (w 0x19941b8480f8b56 0xa76143829c9023 0x1d2a409c5650ba9 0x12ca40ac16102c6) (w 0x15942f148178ac2 0x16fc16a48198abe 0x179c2ad85e49037 0x7c044804e8bcb)) (q (w 0x7e0fb81f90596 0xa6c044c56b07b5 0x207605a84130bcf 0x2061b5808106d1) (w 0x11aa40fc3bf07c9 0x12ba09dc13b085e 0x174a283c5010a0e 0x1a2c30548218b6a)))) (q (q (q (w 0x209624984b09047 0x9b613f826d00ed 0x209e26985810be9 0xcc2414c26b00ed) (w 0x5bc248482b828a 0x35403b482d8c0a 0xc5c23285fa905f 0x14e42d3855704da)) (q (w 0x20ce06b83f09063 0x134c2f9846106c5 0x20d629c85a702ce 0xc1431086810ca9) (w 0xb3419e465580ca 0xdc241bc16b04f2 0x174c1c584370a2e 0x10a408848398baa))) (q (q (w 0x2d415040a5814a 0x12c42b085d28223 0x1f1e2d187c68853 0xd5a41dc0d90581) (w 0x12dc25d8395004a 0x1f2a012c1b103f6 0x1064075483d850e 0x4dc08a40eb808a)) (q (w 0x92c0c48214822b 0x6260e282bc826f 0x1eca078c0f103e9 0x2d41ed483f831a) (w 0x36416582be9083 0x21162ca87969087 0x104e209804501d9 0xf72423c0d9057d)))))) (q (q (q (q (q (w 0xd2c3ef43dd8696 0xf7620583dc9093 0x102e259856707b5 0xfca08ac0a70229) (w 0x199c1b8484b81b2 0x21362cc872a8ccf 0x12da427c0dd0581 0x9740f3485189ea)) (q (w 0x21561df83d890a7 0x1eca42bc1cb0579 0x97419948598342 0x187630e806490b7) (w 0xab242ec35d0991 0xf6242fc0c50b4a 0xa1414c48618ad6 0x21962b183d890c7))) (q (q (w 0x112a433c43d07b1 0x175a434c4990936 0x93c099486b8aca 0xdb2099c2c1057e) (w 0xa14157486d8766 0x21c628985d890df 0x11aa439c66b06e1 0x21d61f983f50792)) (q (w 0x134a3f3c2c70fcd 0x196a43bc5a70a72 0x1824001465b8d0e 0x16dc1b848798d12) (w 0x16d42f1487b8b72 0xf1422883e290fb 0x1146409829a878b 0x17da287c50f0421)))) (q (q (q (w 0x1c642e485ab063a 0xa6a43fc72d0ea2 0x1054430c0b510c2 0x1da441c4331103) (w 0x9ec19e46978d2e 0x221e24f8876910b 0xa6a444c5b50ba9 0x109c234488b8abe)) (q (w 0x161406c80d50bee 0x11a62d582bd0586 0x7bc173811901ed 0x56415f833d051e) (w 0x11a40e3807701aa 0xb3418985ab106e 0x11341bb844888d3 0x11240b088848893))) (q (q (w 0x1ebc07b444d859a 0xc5c03b804d0232 0xa1422682e9062a 0xb3423487250b32) (w 0x18043bb86a5042e 0x1ce2226c44902c2 0x112416f8469907a 0xef2226c44d0df2)) (q (w 0x1dc29e85550722 0x1d2c22686c28723 0x204c3e5444d9106 0x223640982988f5f) (w 0x60406981b1002d 0x9e402680f703fe 0xdd41bf8446911f 0x224e1df83e69123))))) (q (q (q (q (w 0x12e625f85730971 0x175425fc56307ad 0x2256110874c8ae7 0xb3413d830d0679) (w 0x176428d86fb0e76 0x1ebc22481610fe6 0x1b1244bc6010866 0x220c44a88970442)) (q (w 0x109c2fc42218866 0x14f4292844702ce 0x9ec03b8391062a 0x584357868d0d7e) (w 0x2244224816502aa 0x1fcc35a43918c02 0xea42ab444785be 0xd8c43b4895875e))) (q (q (w 0x1dc3d5888f093e 0xcf418b8313062a 0x9ec27d8895059a 0xcc07b47ab8c02) (w 0x4643d5888f806a 0x147443d47ab859a 0x195c33588390bb2 0x2bc0c880030c26)) (q (w 0x1bcc228888d016e 0xe4422387ab0f5e 0x224421987af0892 0xd1c43884b88723) (w 0x13ec4468573031a 0x1ebc11083910dda 0x220c219844d081a 0x11ec2b785f28443)))) (q (q (q (w 0x1484250854f096e 0x1f240c6874d09f6 0x59c14285ff10c6 0x111422183850a6e) (w 0xe4611087470e82 0x1b4a1c1c3790705 0x223a1c8c7190722 0xc5c17380770232)) (q (w 0xb3419e830d062a 0xe1422186ac888f 0x20142fc844d8a6e 0x111c35c868d02ce) (w 0xeec24183b708f6 0x120e13d85ff0752 0x17240b3844505cd 0x17ec2bc85f89073))) (q (q (w 0xa640d086c48bf3 0xe6422645fb89f6 0xa142fd85590aae 0x17fc35c86bf0d66) (w 0xe6610b848304f6 0x14aa226c04d0129 0xdf43ab85550f56 0x46c2268447075e)) (q (w 0xcf418682e7088a 0x120c1cc816f059a 0x85c2ff839104f6 0x3fa1c8c2211106) (w 0x119403b80350066 0x1d0a1ccc48f075a 0x21543a444478822 0x40407f80ab01b2))))))) (q (q (q (q (q (q (w 0xc8c19280768907 0xaf406887f48bf7 0x12c30a85fb057e 0x185616585ab009a) (w 0x161403b80d5057d 0x17ec2fc85f70a7a 0xadc0fa47578b56 0x17c013802901ee)) (q (w 0x17cc29b83850886 0x11341cd81670bee 0x120423c875704fa 0xb2c2d584330906) (w 0x1d043a386990c2a 0x11f40b68756804f 0x1d1c1658217004e 0x2212013c4470d32))) (q (q (w 0xb2c013816f0626 0x59e13c87e2804f 0x111e23e8465067a 0xb1c22388390bed) (w 0x1adc34686bf0626 0x16ac2ff80270d72 0x88444182170722 0xe1422286ac804f)) (q (w 0x109c41c85f50a6e 0x180c35f86b9042e 0x172441e86b48723 0x180c18983910bee) (w 0x88444186b70d5e 0x8421c8c5ab004e 0x2f414782db0012 0x28c1738383014a)))) (q (q (q (w 0x23408080ff0232 0x11e423282490732 0x16ac2fb85f508f6 0xb24301816f067a) (w 0x1a6c13640a38626 0x17e2052c2171072 0x35405283af075a 0xcf40518585057e)) (q (w 0x180c0b782c90626 0x1cb2051c5ab042e 0x1bb42e480a5907a 0x111436940bd804e) (w 0x1d1c3a08537070a 0x16ac2fb85f5084e 0x8841c880a3017a 0x2f418e80a4817b))) (q (q (w 0x8841c880a30dda 0x28e11085ff004e 0x1c64052c19510c5 0x2f605180270dda) (w 0x1bc208cc8050bf1 0x13cc35d42118f9e 0x13cc27386fc8493 0x1f4436542118422)) (q (w 0xb7c36743838dde 0x65441e88630e2e 0xe461d785370706 0x4621ccc5830be5) (w 0x14842a783bb08f6 0x1bd434883830df6 0x46630187cb0f92 0xc342a7847b0bf1))))) (q (q (q (q (w 0xa1c2eb87170a26 0x10cc08c8565050a 0xb7c38b41198c06 0x111e37486cf107a) (w 0x11ec232826d0aa9 0x16ec16a44798c06 0x17e4174830d0dd6 0x1284288820108f2)) (q (w 0x1a441c185c50a42 0x80630187cb0dea 0x13f41008285088d 0x20d208cc3910232) (w 0xd041d58831076e 0x127c26a8877006e 0x14e42d3860309ea 0x6840ca86fa8403))) (q (q (w 0x146c43582988707 0x8041c188630e4e 0x1f1a08cc4330232 0x1bd43bf85f905d2) (w 0x8061d783ad0e42 0x2f405180270231 0xc3c03b40278442 0x164c42240a38622)) (q (w 0x4660e382bc817b 0x1b92110c0ab0541 0x2002187c73f05be 0xe0e15f82bd01aa) (w 0x222421987f3061d 0x22243a8430f8866 0x9e2198027061e 0xc3e2b383d10965)))) (q (q (q (w 0x1cb21c8c2e10da5 0x10cc1e8c7f305c2 0x10cc1e886d2888f 0xefc1ff83d687a3) (w 0x11f6171844888f7 0x1552240c2850f81 0x1b42241c5370a46 0x155230ac72f0fa2)) (q (w 0xa1415546ef8a52 0x165c2cc87228e5f 0x1eae14287c68eaf 0x1f3e3f982df0e05) (w 0x1f8e20684150d85 0x209a3fac5931099 0x1a0431048018a72 0x209e01d80f88c43))) (q (q (w 0xfd2418c0bf01f5 0x1b421f7c3ef0afa 0x118c1f743f58fe6 0x14fc2fa483581ae) (w 0x149c0d784b88a7f 0x111e22384489073 0x18de30d86890c6d 0x2116208840d0ed1)) (q (w 0xf8a223c47d088d 0x19223ec47306ce 0x14e42a846378c6e 0x149c25c484d8c02) (w 0x1c1421987ce90d7 0x111e2238449004e 0xfd2187c30f07ad 0xf4421982dd05c6)))))) (q (q (q (q (q (w 0xfd627d86f487a3 0x1ec2186c30d0bf1 0xeec2414449816a 0x158c2dd879a8907) (w 0xb7c382479b8bae 0x1e6a3e7c02707a2 0x15523cdc5130a42 0x17e4402827f0776)) (q (w 0x1c5429b879b08f2 0x10cc30287cf1112 0x1c2420886930e0a 0xf4438587070fa2) (w 0xf443668447004e 0x6743624027804e 0x120c2fd43d18d5e 0x14dc2fa44478bfe))) (q (q (w 0x120e39a869688f3 0x1efa34bc0d907dd 0x16142fb479b816a 0x16c406f82be8f9f) (w 0xdc4185864c8fa3 0x1a0431d430b8406 0x1a2c33e463b8ca2 0x19461b885310cca)) (q (w 0x414001860f0c61 0x27c09380b70c1f 0xb5c3df829902ee 0x16ec14282ad05aa) (w 0x19f621e87f28ccb 0xf3606783cd0151 0xbf4286810505b1 0x10e4220866506e2)))) (q (q (q (w 0x184c32b866b0b76 0xc30686870c62 0x2dc142829902f2 0x1da306c7bf015e) (w 0x15b2133c27704ce 0xa6c3f983cf0c1a 0x18362dd82850b32 0x1c64170872d0e8a)) (q (w 0x18c63df872c8c27 0x184c369466585c2 0x17c437783848c27 0x111c2ff87bb08be) (w 0x1ac03483bb0652 0x8ec43486508653 0x206c2b685e10a1a 0xa6c05b80af079e))) (q (q (w 0x17ec3a88593050e 0x1d143a080270652 0x16ec30986990e8e 0xe44396867d0e96) (w 0x1fcc220843905d2 0x112a194c3910e5a 0x174c14c81790a06 0x111e2dd82870ada)) (q (w 0x162c2c184d10589 0x106c23087dd07de 0x1d443a4874f01b2 0x16442c985970b2a) (w 0x2bc1e7844689a3 0x10e4143829b016e 0x19ec28f44478882 0x147e1b886630d12))))) (q (q (q (q (w 0x13443f98745088d 0x1d2c309832909a3 0xca61c8872d0cfa 0x69430486890c79) (w 0x205436945f18006 0xe4439683290cfa 0xe4606e82be8653 0x1adc05a86650da5)) (q (w 0x160426a43298652 0x1d1c18d82668c13 0x198e19486130d32 0x19962c984471111) (w 0x1d42335c32504cd 0x19ac39687450cca 0xca430986990e8e 0x128c0c543298cc6))) (q (q (w 0x198e05a829a8947 0x19f43a584d10d6e 0x1cb414383290c26 0x1fa2194c6d305c2) (w 0xb8c194408f811e 0x184e02481f489a3 0x12f2305c60b0005 0x1ed225ec57b0ade)) (q (w 0x19ae14582890336 0x19ee2d585c90bf9 0x1a0600188230c4d 0xca2310c62100c9) (w 0x3141f246ef85ba 0xb2435643e5877e 0x1efc301833d016a 0x1b3c37286df0626)))) (q (q (q (w 0x1fcc3068665087a 0x122a36cc6d90da2 0xcf23f4c60308c2 0x1b6240ac3130c02) (w 0xca619484d10dde 0x143a09dc3ad0275 0xd041b244d1849a 0x143e1d7854086cb)) (q (w 0x11b21b1c34106c5 0xcfc1ac446d875a 0x11ae1d6846a86b3 0x7520e9c03703a5) (w 0x92c0eb41d5806e 0x38601a80e083af 0x13a125c3a90779 0xcc028404f8066))) (q (q (w 0xd5e19f835680a3 0xed21dec31d0cf5 0xe9422e43b58742 0x116e1d2845a88bb) (w 0x14ca298c3a70a61 0x13b43cf4533874e 0x19ee16387e48a83 0x89a36cc4fb0ffd)) (q (w 0x13844124227851e 0x185639a86148ddf 0x21521f2c40107c9 0xe9c328479f87fe) (w 0x31e2d280c68ca3 0xe0a012c00b0049 0x100c23e43838596 0xe30880028807)))))))) (q (q (q (q (q (q (q (w 0x19223ec61f00c9 0x188c03246118c36 0xdc6334837080cb 0x184224ec6790939) (w 0x1a2c30546118d12 0x186e34588108c17 0x18fa30fc6870c51 0x19d432f46238d0e)) (q (w 0xe33a80028c53 0xdc2032c67500c9 0x195c31643718cea 0x18d632b86348c5b) (w 0x193231fc6570c8d 0xd1400b46478cae 0xcfe19f8016868b 0x5a1bac375002d))) (q (q (w 0xd0400b43438686 0xdfe1bf80168683 0x5a326c755002d 0x1c1c00b46578ea6) (w 0x19a63b080168cbf 0x5a33ac75d002d 0x1d7c00b46798daa 0x1a263ac80168d0f)) (q (w 0x5a345c741002d 0x1ae400b46d58e36 0x5e3ad80168d73 0xe12009c0130709) (w 0x541c2400b8016 0xe1634d8384802b 0xd821afc3a306bd 0xeac1b243618746)))) (q (q (q (w 0xd8e1d5836286cb 0xd020ebc03703ad 0x1a7c32643418072 0xe1635083848c9b) (w 0x197a32bc69d0cad 0x1aac334465f8d26 0x19d635386748cd3 0x1a1a33cc68f0cf1)) (q (w 0x1a8c34446878d52 0x1a2e34c868a8d13 0x1ae2347c6950da9 0x1a9400b469b8d1a) (w 0xf962d283e4802f 0x18f433385190349 0x136a350c8790f6a 0xab226bc4d70af6))) (q (q (w 0x67437044db850a 0x12404a46a78d96 0xa2414587b48d73 0xa3c18e87f88dab) (w 0xfc42d683648e0f 0x10143b945ad87de 0x17362e684308e37 0x102634d84090d11)) (q (w 0x7d238dc71b0eed 0xc6403b804d04e2 0x15ec16082bd01aa 0x82c0d381c50316) (w 0x189433b420b851e 0x108422d80830e83 0xcc419785d5024a 0x15623a9c5b510fa))))) (q (q (q (q (w 0x12423aac3bb0bfe 0x1be23acc3bb0bfe 0xaaa3adc78d09de 0xe541ab459f8b3e) (w 0x19e225dc4bb096e 0x19223aec0150026 0xcba3afc0150026 0x192c101476184ba)) (q (w 0x18cc101464b8006 0xf0c1ec4203820a 0x1d7e005875e8c67 0x102e278834b0815) (w 0x12ca3f2c59d1011 0x2dc22547f98696 0x1f92404c0af0fff 0x4c34748118b7e))) (q (q (w 0x1a3e39080150016 0x12c624984e50961 0x139617c82fb08f9 0x208e1ad852d09a5) (w 0x177a3aec00b0eb9 0x178a412c3a7074a 0xd4a42ac123024a 0xf0c1ec83db070e)) (q (w 0x184430e86590c16 0xf0421083d890e3 0x220e338845a90f7 0xbb612d82ed065d) (w 0x190a43dc87b08b5 0xe1c1ed488d8c16 0xd142c6438787b2 0xf407643458686)))) (q (q (q (w 0x1040a580ec807b 0x3a609680e88083 0x17d2447c6d50ccd 0x534199489185d2) (w 0x225e2cb881e829b 0xab244cc3b70919 0x1741ce42fd85fa 0x226e0e081e4873b)) (q (w 0x22760f3817503c9 0x21ca44fc0590061 0x158c2e085c3070e 0x1eec2fd85f8870f) (w 0x52c23e45c388c2 0x228e17883309143 0x11ce1d083a508e5 0xb5a452c04506d9))) (q (q (w 0xc4c4074127824e 0x164c17885e0901f 0x1e342ff8794914f 0x9840a583329153) (w 0x22b61e083d69157 0x182a457c5010fb1 0x22ce30e88b1831e 0x140442a82610fb1)) (q (w 0xbc44538331065e 0x1b0c2ff86c90b26 0x175421e838b0872 0x1af42dd82ed0ba6) (w 0x10f444448a78d6e 0x180436186c9116b 0x229e3cd88a70c0a 0x16bc25381cf09a9)))))) (q (q (q (q (q (w 0x96c17c832e916f 0x1cf41ae80cc9173 0xed427a812106da 0x12e402280eb0826) (w 0x1964289834706a6 0x174c420866f0c4e 0x110430588790e76 0xa2c14286d5087a)) (q (w 0x63c0ce85650ad6 0x198c228818d0336 0x2d420a82a10082 0x33613a83288083) (w 0x10f43d780eb8e06 0x10439686050e72 0x170a25cc8a70d6a 0x125c3da45c38a72))) (q (q (w 0x17142f9466f8cce 0x159c26448a78a6e 0xa3406182fc9177 0xbf611a86508187) (w 0xbbc198811f05ad 0x1b042e186c6823f 0x165c2ca86c90d66 0x111c36186650c1a)) (q (w 0x1af435f87f3087a 0xbbe25c879b0d1a 0xf6a223c44f10f9 0x65407544b98786) (w 0x1ad4020872d0222 0x10f42ea404185de 0x13bc279876a81d7 0x170e2c9876e85df)))) (q (q (q (w 0x922306c5750969 0x13cc39880410f36 0x10043ef40418082 0x199621c85d48493) (w 0x1414082863510e5 0xb5c04f82d505ae 0xf8c41185de8c6b 0x6ec0f247df8b3a)) (q (w 0xc742d584789047 0xcfa45ec5cb0bfe 0x20ba45fc2910526 0x28c15e82bf03a2) (w 0x66c459482f8592 0x200e14788029167 0x402414c27d1051 0xcc2460c0ab028a))) (q (q (w 0x1362461c2f50292 0xd7426248c5893e 0x10d421d8808918f 0x12c60ce84b09013) (w 0xf8a464c5670989 0x186402948cb877e 0x5043e840538c22 0xfbc1f988750b16)) (q (w 0x6ac0d986488c23 0x1f3e3e782be8c33 0x233622984550ca9 0x322467c4330ba9) (w 0x6d426548d18132 0x8401681fa91a7 0x235e1df886691ab 0x2366150866b0535))))) (q (q (q (q (w 0x236e17c82fb0fb1 0x15b2266c1b50999 0x4d43e748dd8daa 0x2b414d41318262) (w 0x187423e860b0daa 0xa6405886d48f9f 0x53c19948df8542 0x53c3ec48e184c2)) (q (w 0xcbc19988c305e6 0xd2c40b80ea91c7 0x199a278c4f1033a 0x17542e9838b086e) (w 0x23962dc85d4902f 0x239447148e7886e 0x23a62b583e691cb 0xa62475c67108b9))) (q (q (w 0x10fc3ec48ed8326 0x16dc28b85d291df 0x23ce139855091e3 0x175a47ac34b1039) (w 0xf8a1ebc3d70ac6 0x5042fa48f786ba 0x23e629c85a70be6 0x23ee21b843f11c5)) (q (w 0x17642db851d11c9 0x239647888fb0baa 0x23ee23085ff0be5 0x1da443c4f5110d) (w 0x129426a415582aa 0x5940aa48fd8a6a 0x5960c987b482ab 0x23fe14c85690965)))) (q (q (q (w 0xaf2480c5690f81 0x240e0e585af0596 0x241611a8231098d 0x241e16580d501fd) (w 0x174a417c5af105d 0x68428d82990aca 0x1dc06a82c29213 0xb3413c82690146)) (q (w 0x19be24a866e8587 0xf6e1ed8567095d 0x242e28d81a10851 0x24362db85150ba5) (w 0xfdc1f6841b01c1 0xd0434484610b52 0xe1400980150686 0x16a41cc83f681c3))) (q (q (w 0xe661d583ad075e 0xfb6433856301d5 0x1d7215dc7ed0575 0xa4c42746db8db6) (w 0x7dc04681fa8ebb 0x1fb61488340811b 0xd920eac00903a9 0x8407f44cf899e)) (q (w 0x14407f402181f6 0xa440e782c0909f 0x117c2e385f690cf 0x2ec02d811c921f) (w 0x5dc11787b880b7 0x24460a7832d05aa 0x17ca489c0db057d 0x1da48ac3af075a))))))) (q (q (q (q (q (q (w 0x244e14980a31226 0x245e18a853d0be9 0x246614882930d15 0x178248dc1b103fd) (w 0x14be2cd82f90a5e 0x62245dc8bb07cd 0x6b40ff41898522 0x7dc01181fc923b)) (q (w 0x71c19182bc923f 0xd401b82c09243 0x249622184309247 0x249e36782e30e01) (w 0x24a62e4831d0be9 0x155c1c980910495 0x5041fb40918aa2 0xb0409e82bc8497))) (q (q (w 0x24ae4868816827b 0x2176271849310b9 0x24b61d9814f08ed 0x24be1e580dd07ed) (w 0x24c613c804903fd 0xa3c0e383190579 0x28c3e880769267 0x1ac027867a8fa3)) (q (w 0xd8e01c8362809f 0x9a4027802303ed 0x2312027c67b038e 0x6b4309467b89ee) (w 0x72c2d7867a8c27 0x15ec2b784b6918b 0x232646483e6926b 0x24de0a0842b08d5)))) (q (q (q (w 0x12ca49cc43d1101 0x1ee21a7c34f0346 0x12ea49dc043007e 0x1fe225dc56f0af6) (w 0x1b92271c49309c6 0x142429947f982c6 0xd92284c56d098e 0xdc26743658072)) (q (w 0x1d7e39a875e899f 0x1d72497c5b1125d 0xffc44b475d8b62 0x214624f8850912f) (w 0x23ea425c5b11095 0x16ac49048fb8b52 0x245e30089169243 0x1992309c2710c25))) (q (q (w 0x169c400493d8b72 0x4c619281309003 0x4ca027c2c7009d 0xb2c10541339246) (w 0xfee1fd88d68417 0x232246bc00d1225 0x16742ef48c98b42 0x23361d288cc9227)) (q (w 0x24fe1d583af09ad 0x250601b803909ad 0x17242e285c70ebd 0x4c62d581309287) (w 0x1832105c00f0415 0x42c2e645878b0e 0x148c29a85108217 0x6ec157420d841a))))) (q (q (q (q (w 0x17d229ac2850b46 0x18dc0a845a38b8a 0x183616482be8b9b 0x18de0cd818f0f69) (w 0x11e24a2c521096d 0x19434144798b8a 0x178c12085de80cb 0x1a0e29c85f88483)) (q (w 0x13b41a5841107b5 0x251e289882087b7 0xb6414c821d0ba5 0xd941fb4949850e) (w 0x155c1c985509297 0x245e2c289168727 0x167a4a6c0b507b1 0x17741f1459f85fe))) (q (q (w 0x1f1c26484cb0ace 0x6ec1ae85a5080e 0x10c43644eb89d6 0x21b6142885e8b4b) (w 0x2dc057868111a1 0x253e23083628d03 0xaa6158855f0551 0x1da158c43d0bb1)) (q (w 0x1e0a499c13d1266 0xa342cf49519042 0x254e20887648b3f 0xc361d683af0619) (w 0x144c4aac60112a1 0x13ec13d889492af 0x65c1c6805292b3 0x1c8403d812305e6)))) (q (q (q (w 0xcbc11182250bb2 0x16d43c183bd0666 0xeb41d785d304ba 0x23943bb4053873e) (w 0xeb41d785f90bfe 0xba41974197873e 0x1f5c3c181970447 0x1ddc46188ee832f)) (q (w 0x23c43c185b90bfe 0x155c41085d90ba6 0x65c12b825904be 0x13ec1cf83a9075e) (w 0x1bba029c0530dea 0x13e449f41978342 0xe362d58914844b 0x208417485f90f05))) (q (q (w 0x23be1d683af065e 0x256444a874704ae 0x18724adc4fb0a26 0x239430d825904be) (w 0x1dcc39080c7087e 0x16a42d587770f32 0x23c43c185b90bfe 0xe7c2ec88210ba6)) (q (w 0x1d1a063c95b0a26 0x31e4ad80c712ae 0x2556289895512b1 0xcbc390821900a5) (w 0xa643af82e9077a 0x15942d985bb0bfa 0xebc41085d30f06 0xdec1be83ad06e6)))))) (q (q (q (q (q (w 0x25543a380c70a26 0x1c2c1be83730a56 0xbac4a185fc80a7 0x97c3ec40c785d2) (w 0x14e02986f48a57 0x1e0a4aac2dd0ebd 0x16ec2da875f077a 0xdf41d68373075e)) (q (w 0xb8436d495786f6 0x174c2dd89598ebe 0x144c1bd837d06e6 0xa34100405380a6) (w 0x17e439a83130e42 0x1e0c4438601061a 0xeac1d683af1042 0x2394390495b83b2))) (q (q (w 0x17fc3bb85d312ae 0x22544a8825d073e 0x1c2c4ad87470502 0x144c03a806d0a4e) (w 0x174a44ac05303b2 0x24fc25381d312ae 0x1e0c258877f10ee 0x144c1d58075128e)) (q (w 0x14c44a877b03b2 0x804146873483a7 0x1dfa100c721061a 0xadc26e430d8962) (w 0x17e41c683990b02 0x1e0c3bf87210ee6 0x164c2ca85990b2e 0xeac1d683af0b22)))) (q (q (q (w 0x24542d985d2871b 0x144c18689510b4e 0x14c3bd81d30a92 0xe6612e88ee861b) (w 0x174c3c189570401 0x1c2c1cc87471042 0x1524186852709ea 0x144c02981d903a6)) (q (w 0x1c2c41e873480a7 0xdcc36d82e305be 0x223a0e9c37b06fa 0x1f2c4788437087e) (w 0xa82100c39f0f5e 0x74c3a3430d832a 0x64c04e86a083a7 0x174c36a82990ada))) (q (q (w 0x242c1a7892b121a 0x10dc2498595073e 0x1c2a1ccc5b51112 0xe6448587bf12aa) (w 0x1d1c1bd837d06e6 0x180430287830eee 0x1dec3bf87650aaa 0x1bd427d84f904f6)) (q (w 0xea41d7874703a6 0x15ca0e9c4df00a6 0x14643bd43998696 0x96c3bf87d9110e) (w 0xcc419787c7029e 0x96e46183ab073e 0x1a1423a814f0c49 0xabc264850907c2))))) (q (q (q (q (w 0x175440985610ac6 0x95c11143ab873e 0x17fc2aa85f90447 0x14c1d483ad075e) (w 0x1d94463877e87c3 0x140428a877b09ea 0x1e0a23ac4df0a06 0xe362c9838d0bfe)) (q (w 0x12c61f088890f05 0x96c0ba80990d41 0x6c1cf872f09b6 0xf9c1ae876484b7) (w 0x1dcc38d83ab054e 0x17f42d385a90efe 0x230c12d82e905e6 0x255c3c182990e42))) (q (q (w 0x16cc2b185b90b6e 0x17642ea88891026 0x1ddc1d683af08a2 0x175212dc4df0962) (w 0x10f412dc25b0ab6 0xa9e10b81d30eee 0x147c36a88ed0f69 0x106c3b984750cce)) (q (w 0x1b6c35f81630912 0xdcc05780b50872 0xdec1be83a9075a 0xe2c2198217073e) (w 0xeae1f087831042 0xdcc1d587bf12b1 0x1dea1d5c37b06fa 0xfd60d1819b07ea)))) (q (q (q (w 0xfd423ac0b70541 0x96c153838d0756 0x24ea12dc1d3042e 0xa2c19781e705f6) (w 0x6543e5825d0512 0x13ec37a87651172 0xf8448487830ef6 0x79a153c4df073e)) (q (w 0x65412e8201007e 0x1dec27d86f50eca 0xa9c3bb84df1212 0xfe0e9825b0e16) (w 0xb020e9c5b1108d 0x255c075420181a2 0xebc063425b8eee 0x24d2063c3ad06e6))) (q (q (w 0x1204431877b031a 0x181c37a832f018e 0x95c13a82730e8e 0x154c2a7825b0e42) (w 0xfc02983a9075e 0x95c1cf88e4818f 0x1d1a153c70b0eee 0x31c15383ab8676)) (q (w 0x153c2a9825b0e42 0xebc1d48053007e 0x10cc0a28488818f 0xea41d688890666) (w 0x96e3c1874704ae 0xdb2112c1cb0449 0x8943bf835d09ce 0x1c843ec807d010a))))))))) (q (q (q (q (q (q (q (q (w 0xcbc3eb88f105f2 0xccc220843910aa 0x1c2c2da839f1112 0x14c2a9825704e6) (w 0x8963b283af0752 0xdcc19782f112b1 0x1e0c12b837b06fa 0x154c03a82810bfe)) (q (w 0x153c302874700da 0x8941d783a900a6 0x254c12d841b0ee6 0xe342ff87470f06) (w 0x153c2a980c70c0a 0xebc1d48053007e 0x15b4335811080db 0x14042ef845b077e))) (q (q (w 0x19dc21c861b0a06 0x215427286250c3a 0xcbc41088ab0716 0xe7c44483331172) (w 0x11bc03686bf04ae 0x16d43028747071a 0x1bd42a785ff0f06 0xebc01f855304e6)) (q (w 0x1f6203ac0530752 0x23c417c851d0872 0x52c0a3832f1042 0x1d438588890666) (w 0x18142ff87470f06 0x153c2a98257073e 0xebc1d48053007e 0x53203ac06d0d7e)))) (q (q (q (w 0x1ddc35f83ab04ae 0xfc2a7855300ea 0x1b41d783a900a6 0x14e05f83e8807f) (w 0xca2036c1750f71 0xa3c421407584de 0x2410a40c78b62 0x896175832e829b)) (q (w 0xdaa12dc28f0581 0xf24085426f86b6 0x172c10642818886 0x10b42c6420d894a) (w 0x55e01f8156854f 0xc2203bc03f00ed 0xfc1364309807e 0xdce01f887484db))) (q (q (w 0x99a099c03f0265 0xfc1c14267807e 0xdf601f880486f7 0x17ea1c1c03f1015) (w 0xfc047438d807e 0x28e01f80a2811f 0x82a00ac03f0029 0xfc009420b807e)) (q (w 0x2e01f800a8027 0x20ba1cfc03f1051 0xfc0aa43a9807e 0xeae01f861082ab) (w 0x235a1d6c03f0fa1 0xfc07043af807e 0xb0e01f82c281c3 0x24ca0b3c03f02cd))))) (q (q (q (q (w 0x144c25b403f807e 0xfd629c84d487c3 0x1e2a216c19510a5 0xba415d44a58b42) (w 0x6341f044b1836a 0x1426174833087c3 0xaea252c4a50f2d 0x2d44454549806e)) (q (w 0x152601a85488b1b 0x119c2e5c53d00ed 0x17ee1c685f70bea 0x195a303c7c10f0d) (w 0x221c3c44611802a 0xa3c403466b86c6 0x1afe29c88fa8cef 0x4c00a800b0d0d))) (q (q (w 0x180429c87ee8deb 0x1f0238dc7570e17 0x5434447218abe 0x10c239ac00b0026) (w 0x165433544318792 0x1a0e23086828cd7 0x1da3a3c2930fd9 0x1d1c33d4765838e)) (q (w 0xa3c16247738396 0xfac1de4777863a 0x14e41b184d6877b 0x127c1fa477b89f2) (w 0x247c3a3477f89ee 0x1e0e2c481cb09b2 0xaf43dcc5850e15 0x174a3e0c313058e)))) (q (q (q (w 0x156c2af829907c2 0x16542cb878887c3 0x182630488fa8f8f 0x1f4627c853909ad) (w 0x18223f6c36309b9 0x1e22304c53909f2 0x1296252859b0b3a 0x154a17ec50105f9)) (q (w 0x7d223fc55108fe 0x8407e808f005a 0x13dc012459d8096 0x235404780f68fdf) (w 0x72c15d82c10f06 0x2442402c04b0596 0x157425948078292 0x6c05788b08abb))) (q (q (w 0x202e2af829b0532 0xdea3fec1c50ff9 0x1362414c923071a 0x24c2a8482f839e) (w 0xd941f740938a9e 0x210e06c841b08c2 0xfc2423c39f0f39 0x16142c182bf0bde)) (q (w 0x214e2ad80ea8bdf 0x19d2070c00b01c1 0x19d60058013002a 0x227a43ac15f00ed) (w 0x13e4479488b8176 0x227e06c8802912b 0x5660b5815900ed 0xb0a29fc5c50a7d)))))) (q (q (q (q (q (w 0x3543fd48b18396 0x1c2e385826d0b0a 0x235616581cb0575 0xeac46bc7470581) (w 0x235e46b867a91cb 0x1d7416082910cd1 0x72c40288d691db 0xf5413748d78596)) (q (w 0x3e42ea884b0076 0xa6c1f080ab0aea 0x3642ad855f0822 0x1b242cb878b0fea) (w 0x170c27985930b1a 0x127c27a88d70dfe 0x1fd406c86ab0b22 0x163436485970f16))) (q (q (w 0x157c14c426f8b26 0x1c8639087948b87 0x239627c880511c9 0x9be2c9826f0e41) (w 0x72c27c880511d9 0x1c8606c86ab0596 0x106c476c8530f21 0x164439086ff04de)) (q (w 0x1e2c2c686c90fea 0x1b92137c5930b2e 0x164c47647218172 0x1634364826f0ff2) (w 0x202c30e426f8b26 0x156c2af811f05da 0x1ad41de86768d93 0x1aec27985a50d92)))) (q (q (q (w 0x1f8c29c888706b6 0x1af413785910d86 0x166435985970d82 0xadc2f743bd8b1a) (w 0x17fc47d84d50bf2 0xef4230853909ea 0x1adc1378591093e 0x165c36081d905a2)) (q (w 0xb462c685990d66 0x163416883d10b85 0x165c33542d183b2 0xec41b443bd84de) (w 0x214c3c243b18aa6 0x99c1d843d18b2e 0x1c3c1ea851308ce 0x1f2c2ea85d307e2))) (q (q (w 0xf844a0835b0aea 0xa6c29c84f5110e 0x214c422876909e6 0x156c2af859101b2) (w 0xf4424f82d104de 0xf4642987248763 0x1da21d8c5990762 0x1e340ce855d0696)) (q (w 0xec40ec88530eb6 0x157c1de86068763 0x160c35f43bd8b2e 0x118406c83e18fba) (w 0xdaa233c26f077a 0xec33083d506c2 0x2bc08087a50baa 0x1b3c14d81630156))))) (q (q (q (q (w 0x63c38e84f30822 0x119c16785c30336 0x165c2ca855b0abe 0x166416883b103b2) (w 0xda404083b485a3 0x19b41c583d506c2 0x202c2e985d50cba 0x1da41b5c4f30536)) (q (w 0x16542ad855f10a6 0xec616883f90b2e 0x1b4c39682e10e09 0x106c1b586ba876b) (w 0xfe41de83b108de 0x16342ad855f05a2 0x1b0a168c5970b2a 0x9ba1b5c58d10a6))) (q (q (w 0x1b721d8c2d10e36 0xdd42cb802700b6 0x34408a816b039e 0x18341d482bd0e6a) (w 0x16142e485c50b8e 0xcac2cb85910762 0xc4c1b582c90a92 0x183202dc26f05a2)) (q (w 0xc4c02d80d90f72 0xdac168826f0b22 0x10f43d7892680b7 0x166402d87250b32) (w 0x1c2c19e405b85a2 0x456164854902de 0x106c0b780270fd1 0x16642c687570d66)))) (q (q (q (w 0xb44137805b0656 0x45434186c086d7 0x16c301836b0626 0x9bc2cb858d05a2) (w 0xcc4403829880b7 0xa6c05b80af065e 0x1dca08ac55b0abe 0x15dc2c481cb0fde)) (q (w 0xdae26f83f485a3 0x157430981a10e1d 0x1e34002834b071a 0x72c1378769002e) (w 0x14025884686eb 0x193408a86488763 0xc9417483750762 0x456165826f063a))) (q (q (w 0xdac08a83b10d15 0x4562c4829105a2 0x1a2c00284f91009 0x72c3bd826e85a3) (w 0xdae2cb805b0dee 0xdd602d88530df1 0xec613785910efd 0xef62fe83eb0589)) (q (w 0x634289801f0455 0x9f414c85d3042a 0xe34358831d0646 0x1624276890b077a) (w 0x22dc26a86bb0b02 0x13e447e84d71282 0x16441d886c50a72 0x9bc2c6855b0abe))))))) (q (q (q (q (q (q (w 0x7e1ba81cb06d6 0x1d7416083250229 0x7c06c82cb11aa 0x72c1b5826f0b22) (w 0xdd40e587c106ea 0x16641e8826f0b22 0x118420d83e0803f 0x163435786f701b2)) (q (w 0x7c02d826f0b2e 0xdac0e58608822b 0x1644137801f022a 0x93c4198076822b) (w 0x18243d385f90b06 0x14e427c85ff0d7e 0x1a5410ac41b08c2 0x4543ab86b30dd2))) (q (q (w 0x1644137805b003e 0x1ca200fc5990b1a 0x1b1c3e385991086 0x214c3c780bd0b1a) (w 0x20ba00fc01f0b2a 0x49c31a405b894e 0x2a409d892e817b 0x4ca08ac3cb01ba)) (q (w 0xc64162412782be 0x1a2209dc5af03a2 0x49a137c0b90176 0x19442ef412781e6) (w 0x3d4423436b8482 0xc3c1ee4375827a 0x125c404430f8696 0x12cc187840b092a)))) (q (q (q (w 0x16a1d8c19d0696 0x13d426c43bd89ea 0xf762d7886687a3 0x11d21f0c7bf0c91) (w 0xd2428f43eb8336 0x17642db85b90f5e 0x13c4075843d0ae6 0x22d43c086ff0ede)) (q (w 0x8f432a43f587f2 0xcbc0f18149029e 0x1b92205c19510b6 0x28414d4467916a) (w 0x19fa23ac8d10192 0xa6429880af0c6e 0x179440c85bd0536 0x22e417d812510aa))) (q (q (w 0xd843148644892b 0x22740f2836d0382 0x17341308043010a 0x10e27988b9092a) (w 0x1c3c0e0c2e10e71 0x1da4021885b1146 0x1dd415180e307be 0x1ed2021c3f90df2)) (q (w 0xa2c3ff4361816e 0x23c415084958512 0x1c3a24bc1950f96 0x10c20e44d585c2) (w 0xfd43c886df0982 0x1d2c45a87508087 0xdd2021c04309e3 0x16bc147825b1246))))) (q (q (q (q (w 0x1e0a12dc2cb0396 0xba4197825709f2 0x16bc06c88d50582 0x1fb212bc2cb0396) (w 0xba429682bd0b12 0x72c2d787e50bbe 0x95c20e437588a6 0xf7416842578086)) (q (w 0x72c2d780d90eba 0x96c02142d18596 0x1cb42df837484b7 0xb2c168874904b6) (w 0x95c3a587510086 0x95e2da85e08087 0x1fb212dc453112d 0x97c19942d184a6))) (q (q (w 0x156e1ae86d686eb 0x6e432a455d8dc6 0x216c0f18149029e 0x97441e8761032a) (w 0x20c197414989d2 0xbb408f85cd05e2 0x53e2df82871146 0x79c03ec07d0b99)) (q (w 0x216c45c82fb0373 0x163612e8761032a 0x38c0a7873909aa 0x1be43c784e90eea) (w 0x17322d2c6df0f22 0x16f6197833104c2 0x13c402183f50b49 0xd0c125807687eb)))) (q (q (q (w 0x93c07b804b009a 0xb040938115038a 0x16c41658923057e 0x142415d412781b2) (w 0x57c0a98077038e 0x1402580f7028a 0xfdc18d846a8497 0x7141a1837f07c2)) (q (w 0x16c449182bf0582 0xa4414783e0849f 0x2ac05c80bb049e 0xd0e41580f6849f) (w 0xf862a487650575 0x49a08ac2930229 0x54c43a44f18176 0x1340af80f68b4b))) (q (q (w 0x17be40c829a8b87 0x1da303c2e10e19 0x170c07b860982a6 0x1322306c04b0176) (w 0x158c2b385e30962 0x49c36f44b187c6 0x5144518739051e 0x45400b804b01ee)) (q (w 0x49e16585b10fe2 0x13c42b1c0b9002d 0x1efc39c828f0dbe 0x1fc41b281270156) (w 0x6f2093c2cb0b62 0xaea278c60b0c86 0x184e17485dd11a6 0x158a304c5c30c11)))))) (q (q (q (q (q (w 0x49c20e45638176 0xe7c3e281f4824f 0x15ac2b384c9036a 0x1da4273835d07ce) (w 0x18a63c283f90d4a 0x18a231ac39f03e9 0x2fc06c80d501ea 0x1e3c1fa82cb024e)) (q (w 0x3d645a874b0086 0x7d2093c7f70f19 0x14241f04629838e 0x183407b8073028a) (w 0x4542e186690096 0x16c406c87f10d56 0xb2c372824f0596 0xfd420e836501b2))) (q (q (w 0x10e07a87510086 0x3d61e3809907cd 0x3e416281d500a1 0x1cc0348153126e) (w 0x212c1b983ef0b16 0x14606c85b106ca 0x4562c587471095 0x6de31381b70c15)) (q (w 0x2ac170830d0e09 0x75631886ed0da6 0x216c0f38145104d 0x1b42127c25d032a) (w 0x22c099430d8f7e 0x16c406c80fd01f6 0xdce41580fe8117 0x16c406c83650755)))) (q (q (q (w 0xf1e48084b28757 0xfd61df840308f5 0x1c3c2c684f30ed1 0x1b7c0a7873905c2) (w 0x1d2c37c877501c6 0x14c258414f916a 0xeaa029c4e706ba 0x36447243ab8596)) (q (w 0x100e0e585af0596 0x211a168c4a705a1 0x14c3b444a781aa 0xc6439c44b18596) (w 0x54c3df87eb00ee 0x3fc055856302be 0xc6635282cb01fa 0xcc21b9c61306e5))) (q (q (w 0x15ac2ee829b1182 0xdcc05f83e71192 0xdce029835d09ce 0x18ac19880850c41) (w 0x2fc23a836d0c26 0xd741b988930076 0x116415180e309ce 0xeac3c284b10ed2)) (q (w 0x1dd40a782cb0086 0x16d43c7874b0a5e 0x2141d58798810b 0x21645a814f0086) (w 0xf741608293002d 0xb440c443738b5e 0x34406a801700ee 0xb2c025804d06e6))))) (q (q (q (q (w 0xb460e585af0d4a 0x1a9416584a70631 0x1a9420182d10dbe 0x53c02188b5010a) (w 0x53e170873e810b 0x14602880ab0f7e 0x1b920d9c1b31115 0x1e5c0a4871500a2)) (q (w 0xa8c37f87910f02 0x11ec238836880a3 0x6dc2644149881a 0xa6a0dbc8690192) (w 0x6dc168c28b015e 0x11540a48349069a 0xd741e283e31126 0xefc3c0840d09d2))) (q (q (w 0x1cfa0a4c78b0ede 0x5220dbc2e10fe6 0x1e5c02180e300a2 0x2143a886ff0f22) (w 0x88412740518546 0x10f40db4149832a 0x1dbc27981490e2a 0x1e4406c87510dfe)) (q (w 0x6de2d783bc8293 0x57c03b81d107a1 0x19a406880f902a6 0x2ac1a381b3036e) (w 0x1c5421e879f08f6 0x1e5424f85af0d56 0x97441e840a81f3 0xd8c27983b101f2)))) (q (q (q (w 0x10343c082a30ede 0x22ca07cc78b0dca 0x53c3d9815385da 0xfd41ec8455015e) (w 0x1b9438a843d125a 0x1e043a8840d077e 0x1d443b784f3085a 0x52407c803b0f16)) (q (w 0x1bfc02186e500a2 0x14604287510f22 0xf9c23b83670edd 0x3f408080bf028a) (w 0x103423d83d90156 0x1e2c165843d077e 0x10c02887910756 0x8b431040f9810a))) (q (q (w 0x234407d862b0c12 0x11c41d983d90156 0x224c1b68455017e 0x1dbc273835d07c6) (w 0x1e2c1df80f90076 0xa8c07187970756 0xb2c35587810086 0x1e4420686e500a2)) (q (w 0x10f423d403b810a 0xd8c33d87950696 0x72c201878b0ede 0x1aac021803b0b5e) (w 0xee02880850f22 0x1c5a021c4e30f29 0xfba028c2f705e2 0x2bc319408581ae)))))))) (q (q (q (q (q (q (q (w 0x1b540c8829881af 0x5260d7893481f3 0x57e1d383a50bc9 0x11da0d9c0af0971) (w 0x13b41874087810e 0x68443141b7881a 0x8d442a85cc83a3 0x17843eb83310106)) (q (w 0x16d417b877501c6 0x22d43a5803b0e4a 0x20c118806c8443 0x1b619783310e5e) (w 0x93e10f851d11c5 0x6c26d809900d9 0x23c429588e280db 0xb8437240999186))) (q (q (w 0x16dc2dc824f0e2a 0x1fcc2ea85d90e7e 0x93e3c8878110c6 0x1cfc187c2e10e29) (w 0x1b417982eb0132 0x1e0414d88c310c6 0x10fc21b86e5050a 0xec3958791049e)) (q (w 0x139201dc2210ea2 0x14040d285e11156 0x21e4333863d11e2 0x208400e84ad0daa) (w 0x10e422082a11082 0x22042b582890516 0x2d43f1829b0b6a 0xec45a86c30eea)))) (q (q (q (w 0xf041e181048133 0xa6c21c888e8443 0x147a127c8f108a2 0x14aa18cc19d032a) (w 0x103c430434991e2 0x10f401d86b70e96 0x18d204cc0990e96 0x14642e84367827a)) (q (w 0xf2c06e83f086d3 0xdce293855881bb 0xd5a01ec0b30079 0x52c30e40b38056) (w 0x9640a383488757 0xd221d8c32f0662 0x176c04c425984b2 0x16bc42b40998656))) (q (q (w 0xd742ee88c88767 0x23da1dec05309ce 0xf0e1df83c187fa 0x1d9a1e2c41b0d2d) (w 0x4021e8c3650d2e 0x41c05443dd809a 0xb8436e40db81b6 0xcc409285bc87c7)) (q (w 0x7436a41259172 0x11602281e487cf 0x6fe16a817b037d 0x22820f2c89d1135) (w 0xe9448943ef828e 0x18421fac771074e 0x2122201c0130016 0x51c1d543fd87fa))))) (q (q (q (q (w 0x1b743fb86068757 0x42e221810a8817 0xda2207c5b11075 0x4942f143698882) (w 0x1ac4063870c824b 0x8d41a487a0885b 0x1784197833108b2 0x10e422085b510fa)) (q (w 0x8d43a943499112 0x2642378349065e 0x1da1a4c5b50bc2 0xa6a06fc03501be) (w 0x1340fa44558516 0x16e2d7805a88e3 0x19da23ac5a70a7d 0x16ac3bb44778b56))) (q (q (w 0x4ee147813a88f7 0x372253c1d90421 0x106c41a40dd8b62 0x12e600f872e8963) (w 0x227a26dc01f09b5 0x168442e452b8592 0xf0e2d083c28a5f 0x1e0a06dc29301b5)) (q (w 0x16bc458453f8afe 0x163616588288ac7 0xfa2dec0050c19 0x13dc46b403f9246) (w 0x1736002880489ef 0x17ea10ac5a90429 0x142ce45d18b56 0xd9e49183668b3b)))) (q (q (q (w 0x14aa1f6c40d07d9 0x16ac2c6452b8b62 0xfe147803e8b1b 0x173227bc5af09ed) (w 0x16ec4a445cd8b5e 0x16fc0df859e8bcb 0x541a241bf851a 0x18fc34245fb8016)) (q (w 0x8fc28581bf0a62 0xa342cf881b0bc2 0x139c270876a837f 0x167e31b82988a63) (w 0xd741e185dd0989 0x177426682ba8c13 0xd7444983c3017e 0x35440644cd85d2))) (q (q (w 0xbec0dc83328bbb 0xbc19f41b985f2 0x214425a805b005f 0x2512306c49f09ea) (w 0x14a41ce46118942 0x23a442f439d876e 0x187629485588c27 0x237c31b80ad11b1)) (q (w 0x184e06286128c57 0x18c628084990989 0x18ce28e851710e5 0x2d440e834d049d) (w 0xe2c21082fc8c6b 0xec217ec8211112 0x18f633288810882 0x147a321c4410a3d)))))) (q (q (q (q (q (w 0x240c37846458a02 0x138427784ed0eda 0xb84356464d851e 0xbc4328c6b50d62) (w 0x91403b46558fee 0xb14296803708fe 0x3641e285df09fa 0x116c2d880c70962)) (q (w 0xbec17485930816 0xd942da828f08de 0xb84384440b8982 0x224c304855d08ff) (w 0x236c03c840b07fe 0xba432684c10926 0x16d4412861b0ce2 0x19bc46e440b8b26))) (q (q (w 0x224c1af83fd016e 0xdac22d83bf07fe 0x189c33880c90816 0x186c33382d10cba) (w 0x20941b485130872 0x16d448688211112 0x164c23782fb05ee 0xf1e0ce83c686bf)) (q (w 0x209430d888306d5 0x15b414b84b286d7 0xd2c1fe80b70cde 0x12c41f04297877e) (w 0x1bac1ad80d90596 0xf1c03c80810e6e 0x110428a87d9052e 0x22240d9893d0ba6)))) (q (q (q (w 0x13b4208834b0b6a 0x19541af87330e62 0xbec17882e90b26 0x1b3a03cc7f705f2) (w 0x14414bc70105c2 0xbdc3fb807900a3 0x1e1c1de879280f3 0x32416580c70766)) (q (w 0x18cc24b862d0df6 0xa3c3bc86c505d2 0x110421c88210e4e 0x164c20882d11112) (w 0x1cec37082e10e22 0xbdc17880790ed6 0x110424b407985f6 0x2621adc8890872))) (q (q (w 0x1e603c835f8b26 0xef6208834b0bcd 0xff600680050d35 0x16d42c981250691) (w 0x5421a4c46f024b 0x20c42a82630c76 0x17841978331046a 0x57e0af834884c7)) (q (w 0xd7a1a4c4391159 0x98a03cc07902be 0x3e43da415f8b26 0x40cf820481f3) (w 0x199c323807b01f2 0x23c419986330fb2 0x110412c82d11042 0x1ac4000c8890872))))) (q (q (q (q (w 0xbe435686b505c2 0x1ee35e82f105f6 0x2dc102c19f0541 0x1ec092426381f2) (w 0x1ee35e835f08de 0xbe417d82f10001 0x1c7c06383f48003 0xba403d8001024b)) (q (w 0x2205c5b505ee 0x102e178840b0e66 0x1c4c28f85030999 0x1341bd445b8e12) (w 0x13ec0d786d9126a 0x10b224bc2cb0a92 0x2084289849708b6 0x164c44484390882))) (q (q (w 0xba416583b30952 0x10443b3442d851e 0xba4063842d07fe 0xba403c8125052e) (w 0x1ec17b840b0b6a 0x21ac02588be824b 0x6bc2a486d9092e 0x1c5c38182cb0a4e)) (q (w 0xbc417b840b024a 0x1e427d807b05d2 0x54430d8638824b 0xcc4478825f10aa) (w 0x222421c8441065e 0x11bc0a8c5b50b26 0x16d42c9882506be 0x16d40af440b824a)))) (q (q (q (w 0x7641af846f02bf 0x2092092c40b024a 0x20940a8440b8b26 0x1c32216c5b50b26) (w 0x191441043e387c6 0x164c03c84a90bc2 0x222422084390b6a 0x542205c5b50816)) (q (w 0x623786f30002 0x16d41ef83f506b5 0x79c274836a82a3 0x110441288f100fa) (w 0x164c44483330872 0xbe417d825d0b6a 0x42378151032a 0x11bc216835f024a))) (q (q (w 0xb84375400186be 0x1b2c373815f05e2 0x4092835f08de 0x66c44681e4824b) (w 0xbdc19981b900fa 0x54616882f905f6 0x984272836111b1 0x15b4304828902a2)) (q (w 0xd7c237851f0a06 0xb4441280790952 0x5462798593077e 0x1b5c178847f0e61) (w 0x4ec03b415182a2 0x1a5c24483650776 0xb1401b841b0bba 0x58c14780d90b62))))))) (q (q (q (q (q (q (w 0x113c32285de8277 0x1b6a0cdc82502bf 0x8340e7834506aa 0x160c1e485870d9a) (w 0x16b409d83650aea 0x12a40cd80dd0d2e 0xb1401b841b0a26 0x4ee14780d90b62)) (q (w 0x4ec267815f0789 0xf8c06c85b1058a 0x16d441284a9051e 0x15d4428413b8b26) (w 0x1a5c1f8861906ca 0x14042ef844f01ba 0x147c20d80d90b62 0x12a409d87030e6e))) (q (q (w 0x16d441282f105d2 0x54402885130b26 0x10cc21c84411042 0x1ec03c835f1112) (w 0xbdc09280010b6a 0x2ca000c0010816 0x70c0c54051872e 0x13941f783748167)) (q (w 0xd4c044817e81bb 0x2434281850510e2 0x77432d86650fb2 0x139401e841303be) (w 0xbe417d85b50c9e 0x208419980ed00fe 0xf620a88890882 0x209203fc66f0965)))) (q (q (q (w 0x2d401e40898b6a 0x44201ec5930112 0xefc124856d07ce 0x140433985df10f6) (w 0x1f641f786210a06 0x11bc01e814b016a 0xbe417d80890132 0x222422084390b6a)) (q (w 0xf62c984151042 0x164c04482590665 0x26644484410872 0x23c404c814b0fb1) (w 0x222421c8441007a 0xbe417d85930112 0x110411a88ae807b 0x222441085e10872))) (q (q (w 0xcbc04180890b6a 0x164c01e8331028e 0x110428e85d8807b 0x11627980448133) (w 0x172a076c5971195 0x17fc2fb85f508ca 0xe8c4658770824b 0x15e42c1894a8277)) (q (w 0x14f40ab415188c2 0xedc22285f9091a 0x14e401a815082bf 0x17fc23085f902be) (w 0x171c34786cf02a3 0x544368415f8b8a 0x24e439241519286 0xe74487868e82ff))))) (q (q (q (q (w 0x1c0427f84bd0bfe 0x144c127844b0e4e 0x63400e8347095a 0x1b3c08885e70ba6) (w 0xa2c21984390882 0xa6c22885650512 0xba4224871f016a 0x11240bf419b882a)) (q (w 0x112a0cdc19b02ff 0x48c07441b9927a 0x4ee1d2813a81d3 0x8cc31a80450349) (w 0xc141a98063047a 0x21e432986410cb2 0x74256860b0006 0x44407485e70ba6))) (q (q (w 0xa1c144828b0882 0x105414d84510aca 0x2d40cd82a3007a 0x7412784d48007) (w 0x1ce436f81110bce 0xa6c22882870882 0x1163ba80b5082a 0x9dc30e40639272)) (q (w 0x93c18740e98772 0x1b9408885e7003a 0x1e0420a84510882 0x66e39f803d016a) (w 0xe3cd803d0006 0x70e1c280130bf5 0x73e39c82eb0e49 0x77638687d50e1d)))) (q (q (q (w 0x2262070c53701c1 0xc3de41df888a 0x1854218875e83cb 0x17cc368853703be) (w 0x120a106c5a908c2 0x1f5412981390f5a 0x5142ff88fb041a 0x1cdc0f287390662)) (q (w 0xcc20f2c0030656 0x86c101420d8006 0x8ce1e489248407 0x77c1db808f0aa9) (w 0x23e34785d30a26 0x414110842507b1 0x1894317838705ae 0x394118814b0756))) (q (q (w 0x30c198832f0182 0x105400182ad0556 0x80a072c28d0b32 0x30411b817b06de) (w 0x394197893d0ba6 0xaac06182d705aa 0xc1468599055a 0x8c43a040c18b76)) (q (w 0xf9415483a308ba 0x30e20080c50c26 0x1f540af80c102a1 0x77c119868e818b) (w 0x1a5419381570272 0x23ec06085370a7a 0x314230832b03ca 0x250c41581de81cb)))))) (q (q (q (w 0x23a060c0030182 0x17142f680c10d2a 0x31407285b30b8e 0xaf2047c5ff08c2) (w 0xc8407040c1863a 0x172414087d511f6 0x23c23083df0bfe 0x1184106814503be)) (q (w 0x1c8a047c5ff07be 0x21b439440c58892 0x122c219894c81c3 0xefc1ae80ed089e) (w 0x21b438e40e58802 0x8340a280e101ca 0xc071841f018a 0x23c22486ce81c3))) (q (q (w 0x1c7447a8726811f 0x24f40a3814b0186 0x221c3ab8331065e 0x23c1b180c501c2) (w 0x11bc001803d0bfe 0x190c2e9408f82fe 0x158424984990baa 0x18ac32740c3927a)) (q (w 0x14dc0e140c588fa 0x162c2c183c911f6 0x31411680df07ee 0x1eec24683b1076e) (w 0x220421984390882 0x11842ff83650b56 0xcc40a58145065e 0xc58006))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523358232),(1,4362592281),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(15,119),(16,7969822190145161576581),(18,604184865318429923084078465157),(19,1810496),(23,887299847174111366),(29,1144037463540572278),(30,8523358233),(31,74355837817346209709605008),(32,990894183341555753),(33,9371972879435638054948),(34,15033171993),(39,8560158545546373832856),(40,1613965),(41,3732416491514034475475223639154761),(45,1044962120432017571),(49,1835033),(50,1652863947285708816),(54,292177425723188213143291805717),(58,869289847181017152),(59,95668115996806),(60,125352848924696),(61,83571407069208),(62,29017097570010325697363977),(63,2109620689871418346621656369348612),(64,3837319124235667931153),(66,8191327264457341788313),(67,3579082729847171317777),(68,8523792463),(69,65289927187904619238072468),(70,8560118005452542083217),(71,140199946887193),(72,9445804950008987254945),(73,1153052362330144913),(76,630829),(81,869299743725060230),(82,3691356201),(89,68310876637340193592213667),(94,2474723869777776980333808287367191),(96,77078097640791172657332390),(97,56631493247020),(98,42374091843107912537944695832655937561),(99,7932955738440927092889),(102,106114483224640),(107,6174736403),(109,7748456757111532191891),(110,980486897386778786308576092185),(111,968374536876777616),(116,1153049061714403473),(117,999521),(118,51682952798278),(120,455615133428830169469295992983),(122,4353827965996116385811),(124,218256078159876),(133,8302034752697192112285),(136,294937),(138,7969961814379738636420),(140,74355948497810652570968233),(143,549474892626935839),(146,77078245480478680806457478),(147,1026943868866396205),(152,9445881484811621900447),(153,74355727132375418508853392),(155,128655344099495),(157,117655663738959),(158,9076626847213796245663),(164,9113754549483296104617),(166,1053944579064422533),(167,1144009423645032506),(168,77078282279385738492985402),(169,193138293349988529233780162576),(170,869290396399935622),(171,1013405584475791494),(172,869290396399902854),(178,1787984579886465028),(179,869292046204256390),(192,8560118009301034098824),(196,9076653869361651851427),(203,59380540940333),(205,1143983578947207193),(217,5906137107),(219,454916894852980772),(220,3911061066181083545604),(223,314473646569875838660472397864),(224,1008901434823671866),(225,75566940623005555088785586),(231,8264979114614571147327),(232,6778445869),(233,7932955736791659724953),(234,864783497431613460),(235,126456052408487),(238,633902378359342948706658467884),(256,74355727132375418844422291),(258,3020062725),(261,6899906537418279641241),(262,4362338329),(264,15436415081),(266,77077544409622788701364358),(273,12819243073),(274,35738087776304),(275,6899911046515867852950),(288,572024230804963375),(293,3732416504209194652677351039606849),(299,69826908110910),(301,69825498636310),(305,26642587666),(307,97318390186118),(310,106114751643782),(311,7895936133009253769302),(331,102816551452716),(334,3959717908),(339,74357940935343790536409266),(344,884833),(349,855785096552431766),(353,609124836751509062139663032454),(360,19),(374,35738087710761),(375,15301681193),(382,572018182417276977),(388,869299743993495686),(389,262470492037476321797136015394),(390,12483526676),(391,1144017120226426924),(396,32947139699609123953123365),(404,96768634388544),(415,887298196832829572),(416,109412279795844),(417,55616233081580814252646462),(418,619044377583409274917980520580),(420,6107627588),(423,468429893161000965),(427,13691822212),(428,125358017388676),(433,1753287),(434,1884359),(435,609122116668419432823647404168),(436,8188108877),(440,1824016129241759820),(441,9445777926760881848493),(445,609123930057148854766536884358),(446,1148524020670529670),(447,986377388634980484),(448,52594619603403980974112900),(449,1148522920890466438),(454,1148522920622030982),(456,74356870862036485904154771),(457,1153052362061488304),(460,55531511939145),(463,97318121750662),(468,69822587350213885338714246),(470,532372554352735999789439778950),(471,74356059178275094559613072),(472,27203708975713965090119705),(473,8523251547150365376681),(474,105557411708972),(478,6778593300),(480,4353895523839958990921),(481,56631157776457),(482,8302034750497363517593),(483,57181383196713),(486,66195256380948201331654803),(488,69521425955088039680852040),(491,59379802636356),(493,59380406493204),(494,65288783422205408773832849),(496,57430765657765662059315344),(501,335877),(502,794644),(503,14610172622886114959385),(509,6510272532),(510,89070643503128),(513,128657491853384),(516,7895936130260004798553),(519,7932928714643804045465),(532,59380608049188),(547,122604070289470),(548,450585),(549,32039854985043495507607556),(550,62870636635070971071570060),(552,753684),(554,163859),(563,17046929505),(564,1008908577555193897),(565,1144037465621479582),(566,1144036915530088606),(568,55617081717386495296479377),(569,53332488683599),(570,1153061708111863998),(571,1148520721666203798),(572,1153061708850094270),(573,1148520721598955670),(574,1783468336479453200),(576,6778445865),(577,837765198806908986),(586,3911115110478942461973),(590,14905446649199623692322),(593,8449410519962276364451),(594,139653413519479),(595,15435898921),(604,4161200166),(605,1112516666678608004),(607,67626139844676),(616,131403183644834),(619,1071984270166769830),(621,4161200150),(625,56631627423780),(629,38387195193896963911598121),(632,16322195845417702990692356),(635,69823915515782244624154758),(643,499958389490360388),(644,12818325536),(647,1144045712696983726),(655,32947139744651717431099436),(661,968380035307593881),(663,463926292795432998),(664,15301681255),(665,1648386740300103726),(666,56628540153878),(671,70126220762173494709846185),(672,100616521982053),(676,104465954168967),(685,85768819892295),(686,126454306889799),(689,69822587350213336656715910),(697,6174736452),(710,9408663734191557648528),(718,534847829968333896031388483717),(719,218256413892626),(721,9445881518900173955262),(722,783714856385847430),(726,8191327264458147020934),(734,55617007930405251917725829),(737,55616823408919120069165201),(741,1148549307223376006),(742,70126220757662196756037765),(744,77380661420831975677231238),(754,3959791642),(755,5906137108),(759,69825297104916),(760,30224768984008544149979140),(764,1153061708313116862),(771,963873135131279404),(773,216056316706820),(774,604186074318050032504494243974),(775,3320567072149536391172),(776,1099007517265797284),(778,1053966022695403578),(781,1769972933713313868),(783,3252503),(785,3252517),(788,55617340003333672759754888),(790,3350807),(792,4353922552585689817158),(793,1837528577391312941),(795,218255809880082),(798,4501356870494354513945),(799,3350823),(804,837758600931737658),(805,32038231518424479794610180),(807,23575861470594267242283024),(808,83566776385560),(811,89070240825416),(815,774708206148550700),(817,409625),(819,1783483732595425356),(820,1144003375592931454),(823,30529029805962833669799940),(826,1053967671761666148),(828,89070912028804),(830,794683),(832,1992401498842247389205),(835,1035916984536039526),(836,963859390498111574),(837,864780198695960640),(843,8191327264457341984921),(848,18112881600840248593723887170487468036),(851,125355601133605),(860,62870636635070970534658181),(863,1148555359436939479),(874,26642636804),(876,1031425481348817032),(877,128657491853468),(887,59380540940324),(890,1053968771273293926),(899,1148520721598988442),(912,1143998427992055934),(922,1053962173935091798),(938,9408902454662380519569),(940,9408852908468805566609),(942,968375087236694163),(943,1053962173263855674),(944,35738289020969),(972,15034138713),(973,483353),(974,8523224525002375504008),(977,884795),(978,224852409729028),(979,9445804950009054306449),(980,11878801470),(981,56629010030633),(983,6174384169),(984,450580),(985,483364),(986,218255339962372),(987,140200550924339),(989,9445746397716004733073),(991,483348),(993,8560118005452541993105),(996,6778404909),(997,3355811881),(998,128099816112168),(999,23575750736078931868385284),(1000,1148544911861424294),(1001,35667370430758769427669033),(1002,9445881521098324631742),(1004,32039854985043496313012240),(1005,58337054131054968682258568),(1007,40878466961410817424006821977403351122),(1008,5839028244),(1011,869295345141883030),(1013,7010591510957722460310),(1016,9076626847213192241302),(1017,753723),(1019,8523653165),(1021,9408668240540568117398),(1022,70126146975197199200444552),(1024,9445881511203122495678),(1025,9076667381809868628118),(1031,9408708773487305965718),(1032,572010484828979259),(1033,753715),(1034,9408708773487305949344),(1035,1783492529762345038),(1037,571991241496346666),(1038,4899504153),(1039,531476438982516758),(1040,1040492),(1041,3837386668332997222408),(1046,8302025743848535761049),(1048,7969822190145161560087),(1051,9445602264932320223377),(1052,1044961020786090153),(1054,3959791657),(1055,1351739),(1056,48384015106073),(1059,69822255308815611099938950),(1062,9408902454662783312048),(1063,534845713757813220527953805444),(1064,1099008066954502308),(1068,6778478637),(1073,450596),(1074,67626139844628),(1076,31133492715770148257153028),(1077,1044961020786090148),(1079,64874877337622),(1081,1837526928123871308),(1083,1148545463832297670),(1086,69826907979838),(1087,77379443674465396205240374),(1088,753689),(1090,9445602264933326987424),(1091,140203236565190),(1092,1040476),(1096,9445881521099734106175),(1097,531473140380385302),(1098,9445804952208480247977),(1106,31435318297265438485454873),(1107,1153061708850094302),(1108,1157550457016320096),(1114,1040481),(1117,292185285143085369019565654038),(1118,1148547112696766647),(1121,53330676473887),(1122,1040457421293019305),(1123,35667370430758769427931209),(1124,33249297426088779860983830),(1126,240189082819596848264777154576),(1127,1810554),(1128,10256632915856673923093),(1135,26642513945),(1136,53330676359185),(1137,262472608100391528860559532080),(1139,794715),(1141,14462814860124271362078),(1144,876589),(1146,6778593305),(1148,1153061709118496927),(1149,1148555359906701527),(1151,57181383196708),(1154,4353900032388126613551),(1155,65288746528717261757423752),(1156,827437),(1157,6980149293),(1158,876645),(1163,1148553157863170223),(1164,864791745782644800),(1165,70126146975193350909526149),(1166,70124486732196270763475077),(1167,8560118009301034123397),(1168,9408668240540568248489),(1172,9445881518900173562039),(1175,999917328065290387),(1176,70124818809616195195641989),(1178,1112518865903722660),(1182,91),(1185,140204578537530),(1189,9076834034239615418518),(1191,140202833862855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475552,get4 s2475552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c2e4828702a1 0x31434f838d0ba2 0x22040a284330f76 0x11842ff80030662) (w 0x3160018331028e 0x52c482834d0f9d 0xa24198881d028e 0x198c19784e70ad2)) (q (w 0x3143c487710ece 0x1c4a062c01f0006 0x39639e80e185c2 0x70c1ae88bd0e61) (w 0x157431e894301ca 0xa0c2b282870746 0x117c1db866301da 0x5142458491089e))) (q (q (w 0xc44083310866 0x107c20085ff0b56 0x31607180c507be 0x181a072c44f0785) (w 0x10e422087370762 0x1b743318451050e 0x41600180b50ee2 0x1b8438882e10e75)) (q (w 0x12b4289821f10a2 0x4442f385d3031a 0x198c1978565050e 0x31405a8003082a) (w 0x1232001c063011e 0x31629e854302ae 0x44614282870e2d 0x51e2d5838d0249)))) (q (q (q (w 0x1eec21987f30c29 0x229c06f820d028a 0x23ec29e856f08c2 0x15c42ff87d5063a) (w 0x118435f894b0006 0xc2ba85710ade 0x41406fc08f00c6 0x1aa41ae869c820b)) (q (w 0x1d64227814701da 0xd8c0a2848b110e 0x8342ff8433083e 0x38c03184510b1e) (w 0x105406f80030ae2 0xe08280b5011e 0xf433182870335 0x6b401840038006))) (q (q (w 0x117c08540318092 0x10d41ea807e807b 0x68c0b240498876 0xa6c05680f880c7) (w 0x1afc1b1407f8daa 0x6a40fb408f910e 0x3b60e587d081bf 0x4160bb84250c1d)) (q (w 0x237a085c2930721 0x15b203fc07f033e 0x1942994147813a 0x139c2644065874e) (w 0xea0a5c59706ba 0x7fa0a8c16d02b2 0x86c327415789f6 0xb5408f832f045e))))) (q (q (q (q (w 0x10a20afc5bb0ba6 0x13bc0cc81658a36 0x5fe27d837282f7 0xc0416a823b0bc1) (w 0x176421f86668333 0x4ac2f1419b91e2 0x147a095c30305ae 0x174c2ea838b0c62)) (q (w 0x77e091807c8387 0x10a2060c5ab0181 0xbf419741e589da 0x16d42c9887d0bc2) (w 0x1ecc396420385e2 0x86e29c8928841b 0x192a10fc5bb0ad9 0x178428581770136))) (q (q (w 0x66400d881b05ae 0xaac09680ca82ef 0x8442740cb855e 0xf2c06983f2825b) (w 0x13e429f83b281a7 0x8be0d889308443 0x7c14385bf0ad9 0x26449e84948463)) (q (w 0x8ce14c88f10542 0x23c404c893d0ccd 0x2dc11ac0f90133 0x1d14119423785a2) (w 0x19f439642338e0a 0x926211856c8477 0x13bc17081650e09 0x93e0ce820d033a)))) (q (q (q (w 0x83610682e10465 0x147c1e785030461 0x10e422085d30536 0x15c404787511112) (w 0x16ec143874510a2 0x23e382874d0a4e 0x30c119c3cf0ad9 0x7c3a287bf0baa)) (q (w 0xb8439685bb050e 0x1cb4047874f0e0a 0x6e2047c70505c2 0x65404741b985a2) (w 0x23e127820d031a 0xa62106c0ad08a9 0x198a127c18f0512 0x1eba12cc8410ad6))) (q (q (w 0x23c382874b087a 0xa06281856c84ef 0x23c3a582e10475 0x8f403e408f84ee) (w 0xcbc0f181e70246 0x6e41e7828080fb 0xa1c2ea838b003e 0xc00041238f7e)) (q (w 0x218c036829a83c7 0x8ee14681e7823e 0xbac146859903cd 0x9de3be81e78b76) (w 0x1632154c8c300d9 0xb2c06882930b86 0x714238858c855f 0x1cf2162c2cb0522)))))) (q (q (q (q (q (w 0x105c3b642f985be 0x6e40c8851e85f7 0xa6400d8389095a 0x16dc43285730bb2) (w 0x3ac21e893d0aca 0x54a17dc2fb0efa 0x2c4102415391c2 0xbf614382d8840b)) (q (w 0x246a06fc1c501bd 0x245c2c643018096 0x20542d5883702b2 0xc0e163827b0c02) (w 0x1c4a182c0630ccd 0x1df417182d1046a 0x179c00e82a086a7 0xe340c4401d816e))) (q (q (w 0x1aa4025804d0d0e 0x1f9a0c4c5ab0596 0x1632079c15901e6 0x62602681890526) (w 0x1b8a1aac5bf02ed 0x2d414d828705f2 0xbe636380030e9e 0x1df4253807d0665)) (q (w 0x97417d82f901c6 0x1bf437180e1032a 0x1b8c48480e086b7 0x1d542e5855086bf) (w 0x17ca1b0c5ff073e 0x110c22f857d018a 0x148429286f5007a 0x1e3c2ff85c90d52)))) (q (q (q (w 0x6c41c0403d85f6 0x15fc49a80cf05b6 0x119408481250286 0xd8403980690642) (w 0x13ec0708217007a 0x17241ad835f0f26 0xbe437181630d52 0x1e5a01ec2fb0f1e)) (q (w 0xbe4071803d0002 0x31611b829a807b 0xf439e82870efa 0xa640c98122819f) (w 0xa1c1de85d3016e 0x1df43b680e18b76 0x1c4a084c03d0e7a 0x1ca416580cf0db2))) (q (q (w 0x1cf4084879304ee 0x1e5a067c2f9007a 0x1ca406781890406 0xf439e82f904ee) (w 0x4260c78122819f 0xa6c2e98299016e 0xa1c2dd80cf0dfa 0xf63be803d0e7a)) (q (w 0x16ec3d981090ba5 0x4261688234819f 0xf43a783530dc5 0x1d3a092c3f9003a) (w 0x1bf20c4c03d04ea 0x1d3c13d82038f96 0x6243898235807a 0x6fc3cb4189850e))))) (q (q (q (q (w 0xba4051837d0e52 0x1aa40ec82cd067a 0xf43a7816f003e 0x80c17d878f05f2) (w 0x1c4c41686050776 0xa1c2dd81890652 0x1e3c17c874f02de 0xf4013812505f6)) (q (w 0x4b416487288313 0x9b411a813f050a 0x20b41dd86a904f6 0x1d3c0b786050916) (w 0x1e3c09282f9007a 0x29437e413f85f6 0xcf416482cd0e52 0xc240668713027e))) (q (q (w 0x1aa441686050776 0x1e3c17c874f02de 0xf4013812505f6 0x1aaa01ec1890e7a) (w 0xb8c32f4125888e 0xb24000868a827f 0x3c002800d0d1a 0xd401b847b0d56)) (q (w 0xc34541898a92 0x6fe007800d000a 0x3c002800d0cf1 0xb7c0df81888407) (w 0x19c03884830d2a 0x14006867900de 0x78c3454189801e 0x140068189060e)))) (q (q (q (w 0x120c23d86ab001e 0xdc037806700e2 0x1e6c033c695006a 0xc4c09283f680df) (w 0xb0415d858b05d2 0xd4037868d0592 0x7c34a8039006e 0x1a9423083c480df)) (q (w 0x1a34000866901d6 0x34037868b0006 0x1a5401c800f000a 0x1a42000c0670b76) (w 0x58c06780f70596 0xa6c33c80ab016e 0x3c0028035001a 0xa1c34a80330d3e))) (q (q (w 0x274140403980ce 0x23840a982ed0fb2 0x47c14d801f0d3e 0x88c15d406f850e) (w 0x1bc34882cb03ea 0x17540c6838b086e 0xe400b87b30ba6 0xcc0078005001a)) (q (w 0x1a5401a80670b76 0xc1fe4039806e 0x4fa01cc039001e 0xb1c3488679107a) (w 0x1a540078005001a 0x4143d9406f80ce 0x2b416a82d70256 0xff414d88890162))))))) (q (q (q (q (q (q (w 0xa1c00f85bb001e 0x3fc0b786a480e3 0xcc01a83f9080a 0x340b08678815b) (w 0xc2a058c00f000a 0x143414e85d3043a 0x8c416a819902fa 0xa1c00f85bb0d3e)) (q (w 0xefc49e85d50882 0x1c405880f70156 0x1a8c2dd8033006a 0xaec17483130d56) (w 0x1a5401b803500de 0x19c01c86990002 0x1ecc10c81768003 0x16fc14d881b065e))) (q (q (w 0x102201cc59305e2 0x3c002800d015a 0x1a5400085b10d46 0x1400684090592) (w 0x1a5400085b1001e 0x15b4261889280e3 0xe2c14383bf017a 0x178422b85d31112)) (q (w 0x1bc15d82e910fa 0xdc34f803500e2 0x1a8c2d7803d0b22 0x16ac35585bf0b62) (w 0x1be03386950002 0x1a2c01cc2870071 0x3c006800500de 0x42d586ab00ce)))) (q (q (q (w 0x104434e40018d2a 0x1be05587b080cf 0x112400040718002 0x1f6a056c00f07fa) (w 0xa6201bc0370066 0x1a7c142829b0552 0x3c00680050d16 0x3c00b80010b32)) (q (w 0x15ca058c005001a 0x3400b8067087a 0x21a05ec00f000a 0xe2447187d9065a) (w 0x3ac49e85d90b6e 0x2c417982f5017a 0x19c000869f0d16 0x140068017087a))) (q (q (w 0x18dc3484087801e 0x63432f8667006e 0xa6408485b70712 0x3ac2b9893d0bb2) (w 0x35c142869f003a 0x21c00b843d0002 0x3c0068005015a 0x33c348403780ce)) (q (w 0x7434680f7059a 0xcc34f80350892 0x14324800100ce 0xdc0b4800f001a) (w 0x484198403380e2 0x1efc03684db006b 0x166434f82eb0f66 0x1400686490002))))) (q (q (q (q (w 0xcc33c4037801e 0x1400680370d32 0x1a7c0844005801e 0xa6400d82e10d26) (w 0xa1400282030536 0x13d401e40018002 0x363ce803c800b 0x143a007c4c106c9)) (q (w 0x127c01e40338982 0x19e29c803c806f 0xf2038c4d30079 0x135c01e408789b2) (w 0x2c626e803c815b 0xf205ec4c103ad 0x130427e40d78b5e 0x47e27c803c820b))) (q (q (w 0xf2090c5a70079 0x14ec01e41258396 0x4fe0e4803c8257 0x8420a9c8770079) (w 0x213401e41778982 0x6261d4803c82fb 0xf20ccc7df0079 0x23e401e41bf910e)) (q (w 0x72e400803c8393 0xf20ebc4f70079 0x16c01e42038b9a 0x84635f803c80b7) (w 0xf210ac2150079 0x1304252421988ea 0x8c6423803c8447 0xf211ac8950079)))) (q (q (q (w 0x13041e842378ac6 0xaa6462803c84ef 0xf2160c3b30079 0x3b401e42db8c1a) (w 0x886110803c81db 0x1c5a01ec21b0079 0x1094319421b852e 0x16ec2e987f30bca)) (q (w 0x1de0008076852f 0x99a136c00104d9 0x41bd42678002 0xbe6000837c85db) (w 0xe3217dc0010705 0x405143098002 0xc2e00085ac8147 0xcfa196c00106fd))) (q (q (w 0x41a2432f8002 0xd16000839e867f 0x5520c4c0010311 0x41d641558002) (w 0xb0e00082c286a7 0x75a0b3c00102cd 0x410a41d78002 0x8c60008230842b)) (q (w 0x8da0acc00102b1 0x416d42378002 0xbe000802e85b7 0x5421adc0010b49) (w 0x418141518002 0x600080f28607 0x2ca079c2790899 0x19ba059c295041e)))))) (q (q (q (q (q (w 0x1b2107c1b3016e 0x35403b4035806a 0x1f214ac5bd00db 0xb0203ec333032a) (w 0x35415d42c18596 0xb3419c816706bf 0xc0e18983028673 0x28a1b0c0a30679)) (q (w 0xc9a110c221009a 0x50417d82470612 0x17d42f985510126 0xc9e42c87388127) (w 0x3fa1b2c5ab1251 0x13407f436b82b2 0xdce08f80ac86df 0x1b7a1bac0670be5))) (q (q (w 0x19c2fa437b85be 0xf3c2eb437d8242 0x4260cf810886ff 0xe06387877510c6) (w 0x11da1bdc37b0e71 0xb9c3838017014e 0x1dc0aa84d1045e 0x37c098804f0122)) (q (w 0xb1c13d8601102a 0x13e27d83810e4a 0x1b0c02780030e95 0x37416f874a809f) (w 0x21f412085e50e72 0x199c21084250dbe 0x222441088f10a3a 0x1fc02787910b6a)))) (q (q (q (w 0x1b0c387801f0eea 0x13c484878c809f 0x8f40f0404f8e1e 0x1fc15083ef01ce) (w 0x1dd412e83330ec2 0x20f41bd407f832a 0x1be4361807f0e96 0x302027c70f009e)) (q (w 0x15a439c84c9036a 0x7c14c87b30506 0x1dd43c2835d0212 0x31203fc76909ce) (w 0x11dc048c739050e 0x1dd403f80d9014f 0xe04392804f0e1e 0x1be412e807c80ff))) (q (q (w 0x1dd416482cb0e96 0x139c03f807d81c6 0xe04392870f0ed2 0x146c0cb407f809e) (w 0x1dd403e80a681bb 0x1f423b8326814f 0x1f606c876909da 0x1da437c84f3014d)) (q (w 0x36403e878d03ae 0x29e1b180ec80fb 0x5943c640e780fa 0x1da41b184f3037e) (w 0x1f407386f9032a 0xe04392870f00fe 0x64225407d809e 0x16c0cc801708ae))))) (q (q (q (q (w 0xa2414585170a3a 0xa642e980050ad6 0xdc15486f9032a 0x1e641b187f70f1a) (w 0x35c3c285b50eea 0x224a00bc0d901a2 0x5c3b4879906ba 0x7c05f80d90f0a)) (q (w 0x1ce410e82d8802f 0x28404f82df053e 0x224c46880c90dbe 0x116441086330c5a) (w 0x1e641ae805308ae 0x38c00f87750f0a 0x1da439282c90b6a 0x16c295809080b7))) (q (q (w 0x1e4400f803b0eea 0x11a437c405b8e4a 0xb2406b81d71006 0x7c01d801700b6) (w 0x13c03e87250f22 0x1e44093870f0702 0xf7200bc70f00fa 0x20fc39c403b82d6)) (q (w 0x16e1498200809f 0x17403ec1370455 0x21ac0fb835706f2 0x1e3436c84fb0096) (w 0x9cc36f876901c2 0x144c02780170eea 0x16ec02286c30ba6 0x73c11d404f8e72)))) (q (q (q (w 0x7c02782cb0e4a 0x16ec02286c30eea 0x34423b40458e72 0x5c17086de809f) (w 0x11040dc4045808a 0x64c00d890d0bb2 0xd4156405d90c6 0xa1400f88630536)) (q (w 0x114171874a806b 0x32022c6df002e 0x3c43f3407f8442 0xa6a048c159038e) (w 0x1dd404fc0cf016e 0x70414380450df2 0x27a00bc6df002e 0xc1428f4045850e))) (q (q (w 0x2863d987a3013f 0x33e1d183a70989 0x2292070c43d08e5 0x139c3b140e78832) (w 0x222067c01f019e 0x185c02340ed803e 0xdb400d860b03b6 0x132c14d866305a2)) (q (w 0x1d8c27384110532 0xe9c1d183a1003e 0x33c24d856900c2 0x18620b80e0808f) (w 0x842067c4f301cd 0x21bc38f40e78b06 0x39c18580bf01b2 0x106c023801f03b6)))))))) (q (q (q (q (q (q (q (w 0x172410840e788c2 0x1e0407387b30e66 0x226023801f0112 0x4ec04480e1002d) (w 0x33c35e841106da 0xe8c1d0801f09e6 0x72c4a785f88113 0x1af2067c5ff00ce)) (q (w 0x1da070c2150006 0x2b42c0813f0392 0x1d14070836302a6 0x17fc3d380cf05f2) (w 0x47c076878100ce 0x5c04486f3008e 0x5a400b404780c2 0x226301801680c3))) (q (q (w 0x5a056c605002d 0x17fc00b40cf82c6 0x39e222801681c3 0x5a076c3b7002d) (w 0x117c00b40f188c2 0x49e23280168213 0x5a098c463002d 0x121400b413b8776)) (q (w 0x54e20d8016827f 0x5a0aac16f002d 0x57400b41638886 0x56e0ad801682bb) (w 0x5a0b2c171002d 0x124400b416982da 0x5be243801682db 0x5a0b8c48b002d)))) (q (q (q (w 0x123c00b4199891a 0x6fe237846a802f 0x20e20e0c46f0839 0x1ac0a841cb89f6) (w 0x3ce0b580f282a3 0x1fa01dc2cd0075 0xb34048407f859a 0x5ae2d083c08123)) (q (w 0x33203ac32b00e9 0x166c02940cd8656 0x9b4095855680a7 0x5b409a816500ee) (w 0x11c3b1413582de 0x1ac40018704808f 0x73e21582a682df 0x75e2b482a50991))) (q (q (w 0x5b20edc6630d59 0x11c43441e181da 0x84602386a08403 0x199a10ac04708f9) (w 0x11c439421d808e 0x8be023861a8443 0x147a11dc04706e1 0x11c40b423d808e)) (q (w 0x976023866e8483 0x112a152c0470631 0x11c31942a7808e 0x1260238048855b) (w 0x57a061c0470185 0x11c0ef415f808e 0x70e02381c283bf 0x66a04cc0470131))))) (q (q (q (q (w 0x11c0dc419b808e 0xa5e02382968373 0x79a091c0470245 0x11c10741e7808e) (w 0x31602380c4841f 0xd202ec04700b9 0x11c0224035808e 0x27e023809e808b)) (q (w 0xdd2023c0470141 0x10bc0df40a18242 0xe2c280823c858f 0xa9c24e8146859b) (w 0x27414d41478476 0x18c255828b0ada 0x17a42a9409d803e 0x26c307423b8ab2))) (q (q (w 0x141417e82d50252 0x26e00d818f054a 0x4a62d480f10bed 0x894198808302bd) (w 0x4ec09f83608107 0x5e09d8016827f 0x5760ae816500ed 0x8d20afc2670aa9)) (q (w 0x114c029416580ce 0x4240504053880e 0x12d41c7854e8143 0xa9627388c6844b) (w 0xe2414c80c5013d 0x15cc2ec88130b6e 0xb56168893d0baa 0xbe605d80b90cd1)))) (q (q (q (w 0x1b5439f8099061d 0xc1600e829b0f7e 0x16ec3d18281008d 0x1c54170873f050e) (w 0x3e404c4047803e 0x1b9418283cf008e 0xb4400e82d50882 0xb441314047927a)) (q (w 0x170c06d807684c7 0x19206dc0d10172 0x204097823f0a0e 0xf0c449852f098a) (w 0x1961ae84930696 0xd4a040c0ad027d 0x4662d880a30232 0x4fe28185010549))) (q (q (w 0x172118c04d0461 0xba43d5405d8422 0xa0607683568423 0xd2182c2611045) (w 0x55419e42f785ee 0xb8c388430b815a 0x562187c74d0dc2 0x23c369426984d2)) (q (w 0x6640a0846c811f 0x17218cc37701da 0x1ec4486893d05a2 0xa640d181930902) (w 0x30c2b6405d850a 0x103421e82d48347 0x2661318098864f 0x56e0b4815b00ed)))))) (q (q (q (q (q (w 0x7d4048804d06c1 0x8dc03f42638596 0xb2c33e830a80ff 0x134051828f0c92) (w 0x8de14982910096 0x15fc11b81ef0585 0xb0e05583ec846f 0xacc07b82cb0616)) (q (w 0x9ec0fa8091056a 0xc2a11bc2cb046e 0x74c19d83538382 0xcde19b82370596) (w 0x1dbc19dc7f70e11 0x14c056436d8ed6 0x108431f82ac86e3 0x17541f481bd0f46))) (q (q (w 0x81c2dd87151176 0x5cc059818b0e7e 0x1dbc334835d080e 0x8b411181d90f16) (w 0x1fc1658370837b 0x1c243fb87cc8447 0x88c32b818b040e 0x35403b81bd03b2)) (q (w 0x15ec15d80bf01a2 0x1342c680a305da 0x7dc26f81f50096 0x8dc165840f0672) (w 0x1e1a111c2a300fe 0x81c38687f709f6 0x6f411186890316 0x2fc06880d500ee)))) (q (q (q (w 0x28c17682bb0af6 0x137c025804d0b1a 0xce40fb840f03ea 0x8dc03f82cb0546) (w 0xec03680fa8317 0x1b7201dc1590596 0x71406c806d84de 0xcdc0c581c70076)) (q (w 0x13408c806c81f7 0x8dc16580fb01fe 0x71c01d8159038a 0x1d9a07dc3370316) (w 0x6f6165804d0232 0xb2c07d837100fd 0x195c05c86d68447 0x71416580210446))) (q (q (w 0x62c0e3803b02b2 0x2ec2ad4223866e 0x16541ff88bb0cae 0x7140da80d1017e) (w 0x7fc26f807f01f6 0x3bc16580d502ce 0x62c0e3803b0446 0x101c45d42ad866e)) (q (w 0x7fc26f82ad06ba 0x2fc06a80ef02ce 0x6d416580fb0446 0xcdc0c581c70076) (w 0x22ea077c07f0b2a 0xd7427380fb8b2a 0x1943ca4223880e 0x7c405182ed0976))))) (q (q (q (q (w 0x203c07f8021009a 0x139c2038223017e 0x5640da82370596 0x165419b818b038e) (w 0x2220f8c0ef00fe 0x2ac0f8876f07da 0xcdc0c581c70076 0xdbc08c41f181de)) (q (w 0x1e2a08cc2cb01b2 0x46407781f10c02 0xcdc0c581c702b2 0x9a404840ef846e) (w 0xadc41b80768123 0xcd41af411981aa 0x3bc165826302ce 0x71c07781188317))) (q (q (w 0x70448341198316 0x20dc19e83e103de 0x62c04880ef0596 0x70407f41f18232) (w 0xb2c0f880a3009a 0x7c61ef81190122 0xb2c02681ef06c1 0x7be0c5809101de)) (q (w 0x17c11bc39b0631 0x45c04080f284c7 0x7c444283350146 0x4640f780f701fe) (w 0x3ce07780910596 0xcd40ff84fb0dc2 0xb2c0778091110a 0x14bc36b40ef83de)))) (q (q (q (w 0x1fc0c581b501de 0x54c03640ef81e6 0x7bc07f80f701de 0x2440c581c50232) (w 0x3dc05583ed0596 0xb2c048811903de 0x13405182ba80db 0x24603682cb03d6)) (q (w 0x1134114811704c5 0x3dc01680ad0102 0x1f9c0ac82cb0122 0x3be051827900da) (w 0xb2c3f3815901ed 0x45e3f3836a81e7 0x28a08cc1ad0675 0x55418580ad002e))) (q (q (w 0x7be18186688317 0xd7a08bc2cb022d 0x54c07741f18622 0x7a4165830a8453) (w 0xfec137426380da 0x71413184670156 0x98e07982cb03a6 0xa4c147829d0c91)) (q (w 0xb405581c5031a 0x203c131426980da 0x98e07982cb04d2 0xbe4444843d0451) (w 0x5640e2807505ce 0x3cc1838313038e 0xb2c0e3815901fe 0xa435c415984c6))))))) (q (q (q (q (q (q (w 0x1a2411186568053 0x2fc0da803b005a 0x1fc06c81c501a2 0xd4c03681c702b2) (w 0x7a40ac80d9056e 0x3ba01dc06d0596 0xc1c33486491022 0xb2c15d82e90626)) (q (w 0xd7432b41598d12 0x16540ac80bf1126 0x1a241fc803b00fe 0xa40e0813a82b3) (w 0xa405183528053 0x7c40b3806d02b2 0xa6000803b0596 0x163c0cc81cf08d9))) (q (q (w 0x113411b805f0236 0x3bc05680a30572 0xc0c0e0830b0102 0x6140d381a9030e) (w 0x7c40b3806d0012 0x6000803b0596 0xec15d81c101dd 0xa4c16580d1101e)) (q (w 0x5b2000c0010052 0x11b421380a30276 0xc0c0c5830b015a 0xb2c0f8816702aa) (w 0x10a004c0010076 0xa636e86d700a6 0x634161810102c2 0x1fc18180090002)))) (q (q (q (w 0x10e165806d0352 0x1b40c683030051 0x4040b0800900fe 0x19e2014c0010596) (w 0x4040b080290362 0x45c06882cb00da 0x7ba014c0430002 0xa4016868904b6)) (q (w 0x2fc06880090086 0x60368001022e 0x54c189832d037d 0x1fc42c583f7005a) (w 0x3c07981170576 0x3642d8840f0eba 0xb2c01d81f10002 0x224a000c06d00fe))) (q (q (w 0x1a2432b835d080e 0x2fc011807f0b2a 0x404880d901a2 0xd741b6400980da) (w 0x1e1a011c3ff1192 0x63401181bd09c6 0x24840c182550a5a 0x6a40f581f100ee)) (q (w 0x28c0048185034e 0x36403681f3009a 0x1fc0008091017e 0x240d485310596) (w 0x84a000c07f00da 0xaec2b7831b0c22 0xd1413980d5027a 0x6a425180df0486))))) (q (q (q (q (w 0x261658291038a 0x1dbc00081e30e85 0x2432b82930b1a 0x7fa011c04d0096) (w 0x1fec3988345107e 0x3440f1876f009e 0x8c00087430526 0x13843b582cb09be)) (q (w 0x16f436b402389ce 0xd1413580d50053 0x8c016c6570602 0x139c270876b0012) (w 0xb2011c2cb09be 0x1c22016c2cb0012 0x1dba01dc2731212 0x2164398847703c6))) (q (q (w 0x14e025891c8087 0x195c0e281a703ed 0xec021870900a6 0xb43b582cb01aa) (w 0x1dba01dc0010e86 0xa442c6804380f2 0x1dc0e3891f0cae 0x38c016803b068a)) (q (w 0xb600087430596 0x6b43b580dd0e11 0x7fc0c086570362 0xb2c016804d04fa) (w 0xaf43db8298805b 0x10c01dc2cb0b56 0x43a180e30522 0xa0c14c405f831a)))) (q (q (q (w 0x195c08c876f0076 0x1f340c681ed00be 0xee01684fb03b2 0x3c202fc0231215) (w 0xffc3b38277081a 0x364014406d87f2 0xb2c014407f8596 0x16cc07580e08053)) (q (w 0x207c22785fd0bf2 0x16ac01480bf056e 0x124c263852d038e 0x1b403f8767036a) (w 0x7d40e385950046 0x12c02f870904e6 0xd543df40298596 0x38c014804280bf))) (q (q (w 0x76401687cd09f6 0xa601d80010e86 0xbc4021c05f0f65 0xb14398876f050e) (w 0x37438482730416 0x17e00087430b2a 0xa44162827d0b19 0xa402f865680db)) (q (w 0x76401687cd0076 0xb6148858c8053 0x1b5a01dc2650c51 0x1edc14d80ab055e) (w 0x78c3b785ab057e 0x1d0c06882930596 0x1da014c0290002 0xd0a02fc10d044e)))))) (q (q (q (q (q (w 0x2e4186407f85d2 0x1fc15f40818156 0x34414982cb0b56 0x54439080f680ff) (w 0x20403f40918b2a 0xb2c0268091009e 0x1044023407f81a2 0x6443d28296808f)) (q (w 0x25c3df87b30036 0xc6c2be82be8103 0x89c02f80770152 0xb2c040873f00bf) (w 0xa4c03f858d01a2 0xa4c03f858d0e42 0x17e149805e8103 0x52c297849b0be1))) (q (q (w 0xf2c0e380da8123 0x28e14982cb081e 0x2440ba80650be1 0x28c3c5840701bb) (w 0x1efc3d9801b0dca 0x204390805f0e7e 0xa4c068807f0b1a 0x165416581d9012e)) (q (w 0x37202fc0290046 0x1efc3d980f50036 0x53c203835d0b2a 0x1fe37281d90e2a) (w 0x170c040c0bf1125 0x20407b40a38596 0x23341f440dd8596 0x8b4113825f017e)))) (q (q (q (w 0xd6c06783330662 0x2fe16582a3028a 0x89c06fc31b00ed 0x12c33480810fd6) (w 0x2fc16580a301ba 0x13c2040c4070e7e 0xa940a580a3847e 0x5cc2b4828b033e)) (q (w 0x2ac17c829b0542 0x4bc06440bf8b2a 0x182c31383c31126 0x1ecc07a801b0322) (w 0x1fc05f80810f7e 0xa8c0ec835d080e 0x1fe372859501c6 0x1fc433482f90495))) (q (q (w 0x1fc3c580d90b62 0x1a2203fc2cb0dca 0xb6025804d005a 0x43a481e30f15) (w 0x2fe13e83008103 0x12c165827d02ad 0xad42de40c98362 0xb2c1808025048a)) (q (w 0xa5206ec5770b12 0x13ec06e40ef8596 0x324040858d0dba 0x32402f86888193) (w 0x2042ed80010e92 0xd9a064c3630552 0xa440e281a9005a 0x16ac16580c90022))))) (q (q (q (q (w 0xa0c3e440c98102 0x14a06ec0c90f0e 0xb2c06e870d04e6 0x37614982910d12) (w 0x1d9a053c0a70101 0x3ce064878709c6 0xb2c1a281ff031a 0x2042c6804d00d2)) (q (w 0x3ca034c0dd014e 0x1e1c08f80a78342 0x1b206ec0690192 0xc4077406d834e) (w 0x1b7401d826f00b2 0xb2c02f802d0d12 0x2042ed80010e92 0x1a22018c08100da))) (q (q (w 0xc40f681ad00b6 0x47c06e870d00da 0x2042d582cb00d2 0x4dc2a585a28063) (w 0x16f41708095056e 0xec2d5835b01de 0x8ac16581f503fe 0x14b428986dd04e6)) (q (w 0x16540da84c7095e 0x340fa80230926 0x1e1c04082cb04e6 0xc401583470192) (w 0xcbc3868081005a 0x1f2006c031005e 0xee1bc839500ae 0x8ea02bc00706b1)))) (q (q (q (w 0xe541c7803b03da 0x163415f827100ae 0xa4c068804f00b6 0x16ac165870d001a) (w 0x3601880c90102 0x3406480a70f0d 0x16142fa400d824a 0xd9c2a3854d0612)) (q (w 0x7ec0fa85ab04fa 0x3402d802d005e 0xc404085ab0596 0x1cdc41f8366801b) (w 0xa440e2802d0182 0x16ac165800d0022 0x11dc089400d8102 0x24bc09c842f058e))) (q (q (w 0x3641e580db0152 0xb6165808b02a6 0x36416585bd0da5 0x6cc024402f8002) (w 0x1d341a581b7053e 0x7f40c681b109be 0xf84141824703ea 0x1ac03981c70266)) (q (w 0xfe40a98743005e 0x6402580f701fa 0x42d880d90596 0x494007802c805f) (w 0xa4c3ae810b038e 0x1fc4000802f0d16 0xbe16585b101b2 0xbc00080b90da5))))))))) (q (q (q (q (q (q (q (q (w 0x2ec3694031801a 0x401780310d16 0xb2c2d880d90fe2 0x19f4368402f801a) (w 0x16f433e86488063 0x16c408587f10062 0xb2c15d81c7018e 0xf82018c00d01b2)) (q (w 0xfc4010813102d2 0x162c0188153022a 0x16c406c82cb03a6 0xacc0994031801a) (w 0xb2c010859d02d2 0x54c01885b101b2 0x5a407f4021801a 0x3c34b403b809a))) (q (q (w 0x49401d80770282 0x8408a840f038e 0x3406c82cb02a6 0x11dc36840218062) (w 0x78c03f803b8f7e 0xcc40a280f70156 0xba401780290046 0x16f402581250062)) (q (w 0x160c19f840f038e 0x16c416580d90fe2 0x342c585750796 0xbc28480308093) (w 0x1e403f802880af 0x162426f81b10162 0x94c20781fd03ea 0x38c0e38323048e)))) (q (q (q (w 0x12c018802f0596 0x1b92034c00d0b62 0x3dc05581e30076 0x1a42de8057028a) (w 0x36401782cb0096 0x2ac3df403b801a 0x11dc18486490b86 0xec19681bf0cf2)) (q (w 0x50401082cb0fe2 0x3642d8804907ee 0x17a010c031001a 0x113c174802f0bde) (w 0x3642d8804907ee 0x71c01680ab024a 0xc414982cb0eba 0x80a010c00d0042))) (q (q (w 0x4943ae8341023e 0x16c43f88021001e 0x36165800d01b2 0x27a010c22f11d5) (w 0xcf2016c5150a32 0x1c22017c0ad02ba 0x3841be40318822 0x1343d481f48077)) (q (w 0x494160803f05d2 0xb94147870501ae 0x28a024c6e70596 0x14bc1ae82a501ea) (w 0x6340c980490926 0xa8c14d82990036 0x7c373800d080e 0x14bc05182a48037))))) (q (q (q (q (w 0xfc09e82308093 0xd3c02480d7024a 0x6c2b482890516 0xb2c172828f0546) (w 0x7c373800d09da 0x6c432f401b8e12 0xfc026808d0ffa 0x1f0a01fc2cb00b6)) (q (w 0xaea024c6e70596 0x2ca02bc22701be 0x34403b865f0352 0x94024805701aa) (w 0xb9401f857b0ade 0x6c38886e70596 0x1b9c00d871109f6 0x6c27d8710804b))) (q (q (w 0x78c382403f8dce 0x163405f865e8093 0xfc0248715009e 0x6c3888025038a) (w 0xb9414786e70596 0x962e4803a8037 0xb5200dc01b02dd 0xf1c15083d307aa)) (q (w 0xb5201dc4ef033a 0x77201fc7090822 0x14b406182a50b92 0x1c0c18e8365007a) (w 0x1c542d58709008a 0x1c1400f843d03c6 0x1c5200dc03f0036 0x1c1421e81e301c2)))) (q (q (q (w 0x6e01f801b008b 0x10a01fc2df0d99 0x48a021c287003e 0x16ec2e987b3031e) (w 0xb7c00087030dce 0x6c05a86cd0d62 0xa1c01f87028093 0x6c00e80490536)) (q (w 0x1ec4380401b8062 0x13a43e940318036 0xf3c0d1403f8b32 0x16dc2dc821c8093) (w 0x51c28185d2809f 0x15b41008299031e 0x6c38082850b32 0x15c2cf804e80af))) (q (q (w 0xc405780b7050a 0x10e400d87010902 0xc416a83cf0882 0xdf4048870c80af) (w 0x172425c82e90252 0x17c438a870902ea 0x1c14022805d05ee 0xa1414c843d05be)) (q (w 0x27a022c01b0e02 0x16ec3d1856d0a06 0x11042cc80450e06 0x1c0414282990872) (w 0x1b3405780b70036 0xb5401883cf00ae 0x113c0b5401b8822 0x10e17f80428063)))))) (q (q (q (q (q (w 0x1c22022c00300f1 0x92410e401b8036 0xa64444809d0956 0x16d441085150a32) (w 0x15940cf829880af 0x16e0cd85d301f2 0x19c2a8826d0125 0x6a02ec1c90242)) (q (w 0xb7400d405f81d2 0x1b613a801a80d3 0x1b02039c1af0035 0x4c1a040798006) (w 0x6a005c0150016 0x13ec0a440158356 0xcc429e889080fb 0x6a03fc14502b6))) (q (q (w 0x12fc1b440818a4e 0x1494112408b86a2 0xa341758082811b 0x24603d86b68107) (w 0x30a049c4410371 0xfe142803f0f96 0x1efa04ac2e10035 0xa343f9883d0092)) (q (w 0x6a024c5990b76 0x1d400d409d85c6 0x147407c804e80eb 0x29e20883988147) (w 0x6a054c2730035 0x14a400d40b184e2 0x2fe291801a8167 0x6a060c21705cd)))) (q (q (q (w 0x16400d40c78456 0x326103801a80b3 0x6a06dc2090035 0x1b6400d405580aa) (w 0x37e133801a81bb 0x6a074c3290035 0x5fc00d40ef8396 0x3d611a801a81e7)) (q (w 0x6a066c0cd0035 0x57c00d40f782ca 0x14e029801a81fb 0xbf200dc07d0035) (w 0xa1c00f856d0a1a 0x3fe00186ba80fb 0x23c407c80a30481 0x140be405b80b6))) (q (q (w 0x1b94090803c8147 0x1b5c36e81e30786 0x7840cc8153089e 0x9742f840f981da) (w 0xb4c060410182f2 0x76c0758155019a 0x1b42060c5bb050e 0x26406080cd80d2)) (q (w 0x42e08486da8183 0x1ec4086c2010465 0x165400e828505a2 0x44e2e784390882) (w 0x1fc2fb80f90215 0xc35680e108f2 0x16ac2e4843d0866 0x1b4c0f186e5063a))))) (q (q (q (q (w 0x1fe08986cf0182 0xa6c05780b70219 0x10e42208595050e 0xb542e7807f0da2) (w 0x1fc20886d680ff 0x11042db802080ff 0x17642e9893d025e 0x1b5c2ad83c31126)) (q (w 0x78c1ff807f0b2a 0x32c010c0c10da6 0x187c2ca82b10006 0xa6c05b81a502ea) (w 0x13c03186230c6e 0x26416885d90882 0x1fc2e985650532 0x32065c0c10da6))) (q (q (w 0x1b2c06586cf0042 0x159402782990c6e 0xb442ec85d30882 0xc356807f0562) (w 0x204a010c0c10da6 0xa6415088ff07aa 0x1fe0ec86e10d4e 0x78c37280e10079)) (q (w 0x3ac04c80690da6 0xa1436780d70aca 0xa643d986d10042 0x22d40aa80e8807b) (w 0xcac03680a30dca 0x172034c0810042 0x78c19386e501c2 0x8400280690da6)))) (q (q (q (w 0x1efc066405d8102 0x1ab400180b50da6 0x20425b857100ba 0x1401e818d032a) (w 0xf6010807f006e 0xf601e84f30dad 0x49c05980ed01f9 0x8642fc85c70db6)) (q (w 0x176070806706fa 0x4ac2f082e9005d 0xbe2c985b50a5a 0x1b42034c09900e9) (w 0x144c09d87a305f6 0x17407b80670aae 0x26437280e10152 0x30436981e3064e))) (q (q (w 0x8401e86cb023e 0xf61ef83628043 0x16e106820500b5 0x15e2c9828700ad) (w 0x128a02ec0610041 0x82030c1cd0192 0x33c010406d813a 0x1fe04a802080eb)) (q (w 0x82023c0470edd 0x284023409585be 0x23e04786ec813b 0x1d32050c0ff0e85) (w 0x36c28840a3808a 0x3260b080208183 0x82065c13100ed 0x110404d40cd82c6))))))) (q (q (q (q (q (q (w 0x1ecc3f987a3127a 0x25439d409b8f7e 0xa143e5806c819f 0x36c0f3874c81b7) (w 0xccc0ef830481b7 0x18dc10a8261004a 0xba417a82f3015e 0xbbc01a829b10c6)) (q (w 0x28c0018327008e 0x36c39d82850e9a 0x9406d80ce804b 0xd60788046804b) (w 0x11a067c0e1008d 0x2f4063406780ce 0x36e0848046817b 0xf6006803d0551))) (q (q (w 0x3ca00dc0810035 0x13ec00440e18152 0x8e01181768013 0x75a00ac01500c1) (w 0x165c09f40618abe 0x22e220808a81d7 0x19203ec5c100f9 0x172402340658b42)) (q (w 0x3ce2d5804681e3 0x11a07bc5a9008d 0x171c02340f98b8a 0x426090804681ff) (w 0x11a085c601008d 0x17ac023410d863a 0x45629b80468227 0x11a08bc53d008d)))) (q (q (q (w 0xc9402341198626 0x48619180468237 0x11a092c315008d 0xc840234129862e) (w 0x4c618f80468257 0x11a044c089008d 0x17e40234127824e 0x4e62fa8046826f)) (q (w 0x11a09ec5f7008d 0x176c01940478be6 0x41e08380208067 0x8205cc0b90041) (w 0x16401040bb8176 0x15602a802080b3 0x82073c0e70041 0x1bbc0334021823a))) (q (q (w 0x4fe0f28742823b 0x39601a80e50e91 0x2e605d80b90d15 0xa6405b8289054d) (w 0xd43a440bb8542 0x5061fc83ff02e2 0xf320a2c06706e5 0x1c2009c013021e)) (q (w 0x160407f80f90016 0x3cc023400b8212 0x3fc07c8674821f 0x43e067810e828f) (w 0x496094812500ed 0x4a620a84110d75 0x11e01a80f7008d 0x3fe07f80f90805))))) (q (q (q (q (w 0x4e203dc00300f5 0xcf20a4c0670216 0xd8a085c27f0216 0x1c9a0a7c071008e) (w 0x49c042415183ce 0x2c0a4408582a6 0x4960848067024a 0x5e0ad801700ed)) (q (w 0x155c1c9813b0249 0x2b43a6412580ce 0x55e09d844c82ab 0x15401286fb0162) (w 0x4c408680770e4e 0xc36280750256 0x542012c32b0146 0x26c37d40b18546))) (q (q (w 0x15409d80df089a 0x1c9c08d812100ee 0x1cec14385bb0162 0xc3628075004a) (w 0xa62012c32b0146 0x2bc21c84410202 0x15b414d85d5016e 0x7c37d800d077e)) (q (w 0x17a00fc0030d8a 0x36c03b8675020a 0x45408b8067024e 0x7640798139027a) (w 0x16ec0588727003e 0x9403f873b050e 0x7e187832b0146 0x664093811301f9)))) (q (q (q (w 0x7c0a380b301da 0x1fc39d85bb119e 0x1b1403a832b0146 0x55400fc30f0006) (w 0xe4454801e804b 0xc9c012807f0e76 0x224092401f8132 0xe613d811f004b)) (q (w 0x1a0202fc0350d2d 0x4ac03b409b825e 0xec00f40a384a6 0xf6c10784ae8077) (w 0x2be208834b09da 0x87447f81b300c5 0x22c1a480af0a2a 0x1bc4276834b0822))) (q (q (w 0x4da01dc03b003e 0x454023408b8242 0x45c04540b181f2 0x2bc22083d68117) (w 0x23fc016834b0692 0x13b41a581b30692 0xb603a87430282 0xb435b88f50e85)) (q (w 0x3d2016c01f004e 0x33c01640af80ce 0x11c051813c805b 0x11e01a80f701e2) (w 0x4fa051c1d1003d 0x7c016851b0342 0x18c220804e805b 0xb4421485d90ba6)))))) (q (q (q (q (q (w 0x27e04f886280c7 0x27c38e40f18e46 0x2bc07883ff00ca 0x24f403185130a32) (w 0x55a04fc2d1121a 0x156054807500aa 0x2cc07f809d0805 0x138427680af017e)) (q (w 0x194014409d813e 0xffc0318513015e 0x15040a24029801a 0x2741b1802909c2) (w 0x2ec0c982a68053 0x1104168801d121a 0xffc031c2d50872 0xa6067802900f2))) (q (q (w 0x33407380830ebd 0x1540b880470e3a 0x54c01a81d900ea 0x3605883df001a) (w 0x340b88433014d 0x33c01a815300ea 0x7c01d802d0052 0x340948062801b)) (q (w 0x1b4006c099003e 0xb600f817b0053 0x10a426f84e10049 0x4da012c12704da) (w 0x4640d08025023a 0x146c01680a30dd2 0x34044801f0052 0x146c0cb8038804b)))) (q (q (q (w 0x34012801f00da 0x1fc375400d864e 0x242400f40258106 0xb62c281888053) (w 0x1b2019c24d0065 0x15c1da40398052 0x11401c801f0052 0x7e254800d801a)) (q (w 0x32014c4fb0019 0x128400640398102 0x11606e800c8077 0x32023c01f0479) (w 0x384006405581de 0x18e00f81c280af 0x32032c2db0019 0xdc0064005800a))) (q (q (w 0x7e00f82cc806f 0x3203cc08d0019 0x6c00640098012 0x1ce039800c8037) (w 0x3200ac0150019 0x4ec065400d807a 0x2b4002813502e2 0x16e473805a807b)) (q (w 0x50a040c09900d9 0x3140364083820e 0x1cb2036c0950222 0x1fc0f187190086) (w 0x1c6414280c48087 0x1b402181e30113 0x19c067814e8087 0x2a036c109006e))))) (q (q (q (q (w 0xdc03380cf00f2 0x23a005c06d0ae2 0x2dc3f0406783c6 0x14005406d869a) (w 0x10e021800b864e 0xf60ae81530079 0x104357879b0dd5 0x254034807b004e)) (q (w 0xed2020c8b500ba 0x24405a80990f7e 0x2c020c07b0082 0xf4035812c80bb) (w 0xb2400080d902a6 0xebc2bb80648003 0xb2413f85450312 0xdc043807104a2))) (q (q (w 0x1c4017800501ae 0x14013800106c6 0xb2419580d7006e 0x17402188b50192) (w 0x524085802c8003 0x408c82c901ae 0x19c021805d0192 0x2c021805d001a)) (q (w 0x159c01881368003 0x184155814b05d2 0x16541ae840701f6 0x302002c00109ce) (w 0x2e07f84030076 0x1cd401d80f90181 0x3b403b800b000a 0x49c01c80fd0276)))) (q (q (q (w 0x14b409b80db006a 0x1600081bb007e 0x2e0a98085002d 0x105402a834704b1) (w 0x20404780810d6e 0x20402d86b6801b 0x1e6c43f400d801a 0x2d405080e50f62)) (q (w 0x20402080cf0d6e 0x43a006c00d0002 0x53200bc11501f2 0x31c03f8115022e) (w 0x15c02885510502 0x1cc02a80a90052 0x1942016c0cf0072 0x6e42db85d30246))) (q (q (w 0x7401686af049e 0x10409482d50882 0x3419380030132 0x18a006c0e30007) (w 0xb6000872306ba 0x12c01580bd03f1 0xae001800100e6 0xd5c06383790065)) (q (w 0x154c067800100a2 0xc9c015828100ae 0xa403980a900aa 0xa14275402b8072) (w 0x1bb438c87430e92 0xc040800102a6 0x1c6402483b4805f 0xc600080810dda)))))))) (q (q (q (q (q (w 0x1c64002c2110009 0x20400080cf0dda 0x9601286e88067 0x1600080cf0009) (w 0xbc29a80751061 0xc16786ed0e32 0xc9c0f180810002 0xc9c0128032805f)) (q (w 0x1fcc11987be8067 0x30c10d82870b76 0xc9c0178033000a 0xae00085950056) (w 0xb2c0048053065d 0xc01480a900aa 0x14141bf807c8053 0xb5c16c82390c96))) (q (q (w 0x1cb414385bb0f7e 0x93c168807f0206 0x6403a80590042 0x1cb200cc0030102) (w 0x50c03f810305fa 0x141406a82e9089e 0x11c06f82570bbe 0x10e422080e9003e)) (q (w 0x165444485b51042 0x8600080030102 0xf0c1ae809b1125 0x1cb400587bf0e92) (w 0x3c3a1807f01ca 0x56c01080cf0282 0x1a2c48c8173002a 0x165401386ed0032)))) (q (q (q (w 0xac01483270546 0xc0408001001a 0xc0a9805e8017 0x1bac2dd8062801b) (w 0xd7416a807f0872 0x165437886f70822 0x4007800d0046 0xa1c10f40158006)) (q (w 0x16543b38731077e 0x3ac39b40198002 0x13c010c5d30246 0x1e943da84410442) (w 0x64208824f05aa 0xb4449e80c300fe 0x34011c3eb0002 0x2c0f1800f002a))) (q (q (w 0x40158029064e 0x2405c400b8132 0x1c64037800a8013 0x24005402b8102) (w 0x75404080030056 0x26040800b0156 0x1ec414d82870435 0xae04c800b0156)) (q (w 0xa1c03f80230dd5 0x3c00680290536 0xc9c00580ab03c6 0x264000802b0012) (w 0x3a402681328013 0xb2c054801b008a 0x1d4074400b8006 0x1da00dc0030152))))) (q (q (q (q (w 0x4e09d80ed0026 0x6e04080890035 0x34414980990015 0xc00483270036) (w 0x1c6405280310017 0x2e040800b0dda 0x37c174844f0105 0x7c07482570bbe)) (q (w 0x2084444893d00ea 0x400185950b6a 0x22c00981988037 0x39403a80b9002e) (w 0x4400d80cf0e86 0x204001829301a2 0xc9c00580990002 0x15a005c009004e))) (q (q (w 0x34a008c0550502 0xe001815301ee 0x93c16a85b70125 0x1c8c208802d00da) (w 0x24f401280050e3a 0x33c00881770b2a 0x78c0078003000e 0x4004800b064e)) (q (w 0x840dc40038132 0x7422087b5009e 0x64208824f05aa 0x25c061801500fe) (w 0x3400380cf0022 0x240f18001001e 0x264001800b064e 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h14 h26 h28 h33 h42 h56 h58 h60 h62 h64 h94 h100 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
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
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475552 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1023,(R u42 Z2227 42),(R u120 Z3299 120)⟩,⟨(R u7 Z341 7),Z1229,Z2472,Z3823⟩,⟨Z598,Z1568,(R u37 Z2703 37),Z4000⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R u121 Z2939 121),Z4130⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1097 u30 30) u150 150),(R u37 Z2278 37),Z3386⟩,⟨(R u1 Z401 1),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2519 121),Z3920⟩,⟨(R u7 Z710 7),Z1595,(R u120 Z2780 120),Z4040⟩,⟨(R u26 Z882 26),(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57),(R u26 Z882 26)⟩⟩,⟨⟨Z158,(R u7 Z1149 7),(R u62 (R u42 Z2346 42) 62),Z3495⟩,⟨Z496,Z1391,Z2594,Z3952⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1698 65) 101),Z2858,Z4066⟩,⟨(R Z943 u3 3),(R u57 (R u42 Z2070 42) 57),(R u57 Z3123 57),(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z306 7),Z1199,Z2414,Z3651⟩,⟨Z540,(R u94 Z1534 94),(R u60 Z2649 60),(R Z3974 u14 14)⟩,⟨Z796,(R (R Z1791 u3 3) u33 33),(R u57 Z2923 57),Z4102⟩,⟨(R (R Z991 u28 28) u148 148),Z2188,(R (R Z3233 u64 64) u191 191),(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1053,(R u60 Z2233 60),Z3317⟩,⟨(R u71 Z361 71),(R u57 (R u26 Z1244 26) 57),Z2483,Z3866⟩,⟨Z628,Z1581,(R u37 Z2714 37),(R Z4005 u100 100)⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u121 Z2943 121),Z4142⟩⟩,⟨⟨(R u65 Z67 65),(R u94 Z1119 94),(R u101 Z2311 101),Z3425⟩,⟨Z436,(R (R Z1362 u28 28) u155 155),Z2541,Z3930⟩,⟨(R u7 Z719 7),Z1603,(R u120 Z2795 120),Z4045⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),(R u121 Z3037 121),Z894⟩⟩,⟨⟨Z179,(R u71 Z1165 71),(R (R Z2378 u106 106) u126 126),Z3522⟩,⟨(R Z514 u3 3),Z1426,(R Z2618 u179 179),Z3959⟩,⟨Z768,(R u42 Z1723 42),(R u120 Z2896 120),Z4071⟩,⟨Z950,(R u121 Z2102 121),(R u121 Z3144 121),Z950⟩⟩,⟨⟨(R u71 Z320 71),Z1213,Z2430,Z3668⟩,⟨(R (R Z569 u28 28) u140 140),Z1553,(R u60 Z2656 60),Z3982⟩,⟨Z800,(R Z1839 u164 164),(R u57 Z2927 57),(R Z4107 u100 100)⟩,⟨Z997,(R Z2195 u171 171),Z3246,Z997⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1072 u69 69),(R u60 (R u42 Z2237 42) 60),Z3325⟩,⟨(R u71 Z369 71),(R u121 Z1276 121),Z2487,Z3900⟩,⟨(R Z647 u69 69),Z1585,Z2748,Z4011⟩,⟨(R u26 Z869 26),(R u101 Z1933 101),Z2999,Z4152⟩⟩,⟨⟨Z87,(R u7 Z1135 7),Z2325,Z3445⟩,⟨(R u26 Z454 26),(R (R Z1366 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),Z3941⟩,⟨(R u71 Z736 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2829 u56 56),(R Z4053 u100 100)⟩,⟨Z906,Z2011,(R u121 Z3041 121),Z906⟩⟩,⟨⟨(R Z190 u100 100),(R u71 Z1174 71),Z2383,Z3548⟩,⟨Z522,(R (R Z1446 u90 90) u124 124),Z2639,(R Z3964 u14 14)⟩,⟨(R Z780 u14 14),(R u42 Z1729 42),(R u120 Z2907 120),Z4078⟩,⟨Z961,(R u42 Z2126 42),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z961⟩⟩,⟨⟨(R u71 Z328 71),Z1220,Z2437,Z3752⟩,⟨Z577,Z1557,Z2663,(R Z3987 u100 100)⟩,⟨Z804,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2931 121),Z4116⟩,⟨Z1006,Z2219,Z3257,Z1006⟩⟩⟩,⟨⟨⟨Z35,Z1077,(R u60 Z2243 60),Z3372⟩,⟨(R u1 Z389 1),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2499 57),Z3910⟩,⟨(R u94 Z697 94),Z1590,(R u62 Z2770 62),Z4035⟩,⟨Z877,(R u101 Z1939 101),(R u60 (R u57 Z3003 57) 60),Z877⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1143 7),(R u62 (R u42 Z2335 42) 62),Z3470⟩,⟨Z467,Z1386,Z2590,Z3947⟩,⟨(R u71 Z745 71),Z1641,(R u120 Z2837 120),Z4058⟩,⟨Z924,(R u120 Z2053 120),(R u62 (R u57 Z3111 57) 62),Z924⟩⟩,⟨⟨Z290,Z1184,Z2401,Z3632⟩,⟨Z529,(R (R Z1472 u30 30) u157 157),Z2644,(R Z3969 u14 14)⟩,⟨Z790,(R Z1761 u100 100),(R u120 Z2911 120),Z4088⟩,⟨Z970,(R (R (R u42 Z2140 42) u58 58) u170 170),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z970⟩⟩,⟨⟨Z334,Z1225,Z2462,Z3773⟩,⟨Z594,Z1562,(R u120 Z2680 120),Z3992⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),(R u121 Z2935 121),Z4120⟩,⟨Z1019,Z2223,Z3261,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1046 u5 5),Z2228,Z3300⟩,⟨(R u7 Z342 7),Z1235,Z2476,Z3824⟩,⟨Z599,Z1569,(R u37 Z2706 37),Z4001⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u121 Z2940 121),Z4131⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1098 u30 30) u150 150),(R u37 Z2281 37),Z3388⟩,⟨(R u65 Z415 65),Z1341,(R u121 Z2523 121),Z3924⟩,⟨(R u7 Z713 7),Z1597,(R u120 Z2783 120),Z4042⟩,⟨(R u26 Z884 26),(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57),(R u26 Z884 26)⟩⟩,⟨⟨Z160,(R u71 Z1158 71),Z2359,Z3500⟩,⟨Z499,Z1392,Z2606,Z3953⟩,⟨Z754,(R u101 (R u65 Z1703 65) 101),(R u120 Z2888 120),(R Z4067 u100 100)⟩,⟨Z944,(R u57 (R u42 Z2074 42) 57),(R u57 Z3124 57),Z944⟩⟩,⟨⟨(R u7 Z316 7),(R Z1205 u56 56),Z2415,Z3661⟩,⟨Z546,(R u94 Z1540 94),Z2650,(R Z3975 u14 14)⟩,⟨Z797,(R Z1813 u100 100),(R u57 Z2924 57),(R Z4103 u100 100)⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2191 u171 171),(R (R Z3234 u64 64) u191 191),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1054,(R u42 Z2234 42),Z3319⟩,⟨(R u71 Z365 71),(R u57 (R u26 Z1245 26) 57),Z2484,Z3868⟩,⟨Z635,Z1582,(R u37 Z2716 37),Z4007⟩,⟨Z859,(R u37 Z1913 37),(R u121 Z2944 121),Z4146⟩⟩,⟨⟨(R u65 Z68 65),Z1125,(R u101 Z2313 101),Z3427⟩,⟨Z440,(R (R Z1363 u28 28) u155 155),Z2548,Z3938⟩,⟨(R u7 Z720 7),Z1606,(R Z2804 u126 126),Z4049⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),(R u121 Z3038 121),Z897⟩⟩,⟨⟨Z181,(R u71 Z1167 71),(R (R Z2380 u106 106) u126 126),Z3524⟩,⟨(R Z515 u3 3),Z1428,(R Z2619 u179 179),(R Z3960 u14 14)⟩,⟨Z775,(R u42 Z1726 42),(R u120 Z2902 120),Z4072⟩,⟨Z952,(R u121 Z2106 121),(R u121 Z3149 121),Z952⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1215 120),Z2432,Z3670⟩,⟨(R (R Z570 u28 28) u140 140),Z1554,Z2657,Z3983⟩,⟨Z801,(R Z1842 u164 164),(R u57 Z2928 57),(R Z4108 u100 100)⟩,⟨Z999,Z2214,Z3251,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1073 u69 69),(R u42 Z2238 42),Z3327⟩,⟨(R u71 Z370 71),(R u121 Z1277 121),(R u57 Z2490 57),Z3902⟩,⟨(R Z649 u69 69),Z1586,Z2753,Z4012⟩,⟨(R u26 Z873 26),(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60),Z4153⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1137 7),Z2329,Z3446⟩,⟨(R u42 Z455 42),Z1378,(R (R Z2565 u58 58) u178 178),Z3943⟩,⟨(R u71 Z739 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2830 u56 56),Z4054⟩,⟨Z909,Z2029,Z3105,Z909⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u71 Z1175 71),Z2388,Z3608⟩,⟨Z523,Z1447,Z2641,(R Z3965 u14 14)⟩,⟨Z785,(R Z1735 u33 33),(R u120 Z2908 120),(R Z4080 u100 100)⟩,⟨Z964,(R u42 Z2132 42),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z964⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1221 120),(R (R Z2456 u64 64) u176 176),Z3754⟩,⟨Z579,Z1558,(R u60 Z2667 60),Z3988⟩,⟨Z811,(R u101 Z1889 101),(R u121 Z2932 121),Z4117⟩,⟨Z1008,Z2220,Z3258,Z1008⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1080,Z2256,Z3382⟩,⟨(R u1 Z392 1),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2503 57),Z3914⟩,⟨(R u94 Z698 94),Z1591,(R u62 Z2771 62),Z4037⟩,⟨(R u26 Z878 26),(R u101 Z1940 101),(R u57 Z3010 57),(R u26 Z878 26)⟩⟩,⟨⟨Z141,(R u7 Z1145 7),(R u42 Z2340 42),Z3472⟩,⟨Z477,Z1388,Z2591,(R Z3948 u100 100)⟩,⟨(R u71 Z746 71),(R u94 Z1647 94),(R u120 Z2839 120),Z4059⟩,⟨Z926,(R u120 Z2057 120),(R u62 (R u57 Z3112 57) 62),Z926⟩⟩,⟨⟨Z291,Z1187,Z2404,Z3635⟩,⟨Z531,Z1499,Z2645,(R Z3970 u14 14)⟩,⟨Z791,Z1765,(R u57 Z2919 57),Z4090⟩,⟨Z973,(R (R (R u42 Z2141 42) u58 58) u170 170),Z3211,Z973⟩⟩,⟨⟨(R u7 Z336 7),(R u120 Z1226 120),Z2463,Z3810⟩,⟨Z595,Z1563,(R u120 Z2686 120),Z3993⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),(R u121 Z2936 121),Z4121⟩,⟨Z1020,(R u42 Z2224 42),Z3262,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1049 u5 5),(R u60 Z2229 60),(R u120 Z3310 120)⟩,⟨(R u7 Z343 7),(R u57 (R u26 Z1239 26) 57),Z2479,Z3825⟩,⟨(R (R Z621 u5 5) u14 14),Z1579,(R u37 Z2710 37),Z4002⟩,⟨(R u65 Z845 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z4140⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1100 u30 30) u150 150),(R u37 Z2285 37),Z3390⟩,⟨(R u65 Z418 65),Z1355,(R u121 Z2525 121),Z3926⟩,⟨(R u7 Z714 7),Z1598,(R u120 Z2791 120),Z4043⟩,⟨Z887,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57),Z887⟩⟩,⟨⟨Z161,(R u71 Z1161 71),Z2370,Z3505⟩,⟨Z503,Z1393,(R Z2615 u179 179),Z3954⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),(R u120 Z2889 120),Z4068⟩,⟨Z945,(R u57 Z2076 57),(R u121 Z3142 121),Z945⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1209,Z2418,Z3663⟩,⟨Z547,(R (R u94 (R Z1548 u90 90) 94) u126 126),Z2651,(R Z3979 u14 14)⟩,⟨Z798,(R Z1814 u100 100),(R u57 Z2925 57),(R Z4104 u100 100)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2193 u171 171),(R (R Z3235 u64 64) u191 191),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1058,(R u60 (R u42 Z2235 42) 60),Z3321⟩,⟨(R u71 Z366 71),(R u57 Z1248 57),Z2485,Z3896⟩,⟨Z637,Z1583,(R u37 Z2719 37),Z4009⟩,⟨Z864,(R u37 Z1914 37),(R u121 Z2945 121),Z4147⟩⟩,⟨⟨(R u65 Z69 65),Z1129,(R u101 Z2316 101),Z3430⟩,⟨(R u26 Z443 26),(R (R Z1364 u28 28) u155 155),Z2560,(R Z3939 u14 14)⟩,⟨(R u7 Z722 7),Z1614,Z2806,Z4050⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121),Z902⟩⟩,⟨⟨Z184,(R u71 Z1171 71),(R (R Z2381 u106 106) u126 126),Z3525⟩,⟨(R Z519 u3 3),Z1437,(R Z2620 u179 179),(R Z3961 u14 14)⟩,⟨Z777,(R u42 Z1727 42),(R u120 Z2903 120),Z4073⟩,⟨Z954,(R u121 Z2109 121),(R u121 Z3150 121),Z954⟩⟩,⟨⟨(R u71 Z322 71),(R u120 Z1217 120),Z2434,Z3690⟩,⟨(R (R Z572 u28 28) u140 140),Z1555,(R u60 Z2661 60),Z3984⟩,⟨Z802,(R Z1843 u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4109 u100 100)⟩,⟨Z1000,Z2217,Z3252,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1075 u69 69),(R u60 (R u42 Z2239 42) 60),Z3328⟩,⟨Z386,(R u121 Z1279 121),(R u57 Z2493 57),Z3906⟩,⟨(R Z651 u69 69),Z1588,(R u62 Z2758 62),Z4016⟩,⟨(R u26 Z875 26),(R u101 Z1937 101),(R u60 (R u57 Z3001 57) 60),Z4157⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),(R u42 Z2330 42),Z3449⟩,⟨(R u42 (R u26 Z456 26) 42),Z1381,Z2588,Z3944⟩,⟨(R u71 Z740 71),(R u94 Z1634 94),(R u120 Z2833 120),Z4055⟩,⟨Z917,(R Z2035 u56 56),(R u62 (R u57 Z3106 57) 62),Z917⟩⟩,⟨⟨Z287,Z1177,Z2389,Z3610⟩,⟨Z525,(R (R Z1469 u30 30) u157 157),Z2642,(R Z3967 u14 14)⟩,⟨Z787,Z1757,(R u120 Z2909 120),Z4083⟩,⟨Z966,(R u42 Z2135 42),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z966⟩⟩,⟨⟨(R u71 Z332 71),(R u120 Z1223 120),(R (R Z2458 u64 64) u176 176),Z3756⟩,⟨Z581,Z1559,(R u120 Z2674 120),Z3989⟩,⟨(R u1 Z814 1),(R u101 Z1890 101),(R u121 Z2933 121),Z4118⟩,⟨Z1017,Z2221,Z3259,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1083,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3384⟩,⟨(R u1 Z396 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2511 u33 33),(R Z3916 u100 100)⟩,⟨Z700,Z1592,(R u62 Z2773 62),(R Z4038 u100 100)⟩,⟨(R u26 Z879 26),Z1957,(R u57 Z3011 57),(R u26 Z879 26)⟩⟩,⟨⟨Z155,(R u7 Z1146 7),(R u62 (R u42 Z2341 42) 62),Z3488⟩,⟨(R (R Z491 u90 90) u106 106),Z1389,Z2592,Z3949⟩,⟨(R u71 Z748 71),Z1657,(R u120 Z2841 120),Z4060⟩,⟨(R Z938 u3 3),(R Z2059 u100 100),(R u57 Z3116 57),(R Z938 u3 3)⟩⟩,⟨⟨Z293,Z1193,Z2406,Z3644⟩,⟨Z535,(R u94 Z1528 94),Z2646,(R Z3972 u14 14)⟩,⟨Z794,Z1773,(R u57 Z2920 57),Z4092⟩,⟨Z976,(R (R (R u42 Z2143 42) u58 58) u170 170),Z3231,Z976⟩⟩,⟨⟨(R u7 Z339 7),(R u120 Z1227 120),Z2465,Z3820⟩,⟨Z596,Z1565,(R (R Z2697 u100 100) u124 124),Z3994⟩,⟨(R u1 Z830 1),(R u101 Z1896 101),(R u121 Z2937 121),Z4122⟩,⟨Z1021,(R u42 Z2225 42),Z3263,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1050,(R u60 Z2231 60),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z344 7),(R u57 (R u26 Z1242 26) 57),Z2482,Z3854⟩,⟨Z626,Z1580,(R u37 Z2712 37),Z4004⟩,⟨(R u65 Z847 65),(R u37 Z1910 37),(R u121 Z2942 121),Z4141⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1102 u30 30) u150 150),(R u101 Z2304 101),Z3424⟩,⟨(R u65 Z424 65),Z1358,(R u121 Z2529 121),Z3928⟩,⟨(R u7 Z716 7),Z1600,(R u120 Z2792 120),Z4044⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),(R u121 Z3036 121),Z891⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1163 71),(R (R Z2376 u106 106) u126 126),Z3506⟩,⟨Z512,Z1425,(R Z2616 u179 179),Z3955⟩,⟨Z764,Z1712,(R u120 Z2892 120),Z4069⟩,⟨Z948,(R u57 Z2080 57),(R u121 Z3143 121),Z948⟩⟩,⟨⟨(R u71 Z319 71),(R u120 Z1212 120),Z2427,Z3665⟩,⟨Z557,(R (R u94 (R Z1551 u90 90) 94) u126 126),(R u60 Z2655 60),Z3980⟩,⟨Z799,Z1819,(R u57 Z2926 57),(R Z4106 u100 100)⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2194 u171 171),(R (R Z3236 u64 64) u191 191),(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1060,(R u42 Z2236 42),Z3322⟩,⟨(R u71 Z368 71),(R u121 Z1274 121),Z2486,(R Z3898 u14 14)⟩,⟨Z638,Z1584,(R u101 Z2742 101),Z4010⟩,⟨(R u26 Z866 26),(R u101 Z1932 101),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),Z4148⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1132 7),(R u101 Z2317 101),Z3443⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R Z1365 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),Z3940⟩,⟨(R u7 Z723 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2824,Z4052⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121),Z903⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1172 71),Z2382,Z3545⟩,⟨Z520,(R (R Z1442 u90 90) u124 124),Z2630,(R Z3963 u14 14)⟩,⟨Z778,Z1728,(R u120 Z2906 120),Z4074⟩,⟨Z958,(R u42 Z2124 42),(R u62 Z3166 62),Z958⟩⟩,⟨⟨(R u71 Z327 71),Z1219,Z2435,Z3691⟩,⟨Z574,Z1556,(R u60 Z2662 60),Z3986⟩,⟨Z803,(R u37 Z1880 37),(R u121 Z2930 121),(R Z4113 u100 100)⟩,⟨Z1002,Z2218,Z3253,Z1002⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,(R u60 Z2240 60),Z3352⟩,⟨Z387,(R u26 Z1296 26),(R u57 Z2497 57),Z3908⟩,⟨(R u94 Z695 94),Z1589,(R u62 Z2762 62),Z4034⟩,⟨Z876,(R u101 Z1938 101),(R u60 (R u57 Z3002 57) 60),Z4161⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1141 7),(R u62 Z2332 62),Z3469⟩,⟨(R u42 (R u26 Z460 26) 42),Z1384,Z2589,Z3945⟩,⟨(R u71 Z742 71),(R u94 Z1636 94),(R u120 Z2834 120),Z4057⟩,⟨Z921,(R u120 Z2051 120),(R u62 (R u57 Z3110 57) 62),Z921⟩⟩,⟨⟨Z289,Z1182,Z2394,Z3613⟩,⟨Z526,(R (R Z1470 u30 30) u157 157),Z2643,(R (R Z3968 u14 14) u100 100)⟩,⟨Z788,(R (R Z1760 u100 100) u106 106),(R u120 Z2910 120),Z4084⟩,⟨Z969,(R (R (R u42 Z2138 42) u58 58) u170 170),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z969⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u120 Z1224 120),(R (R Z2461 u64 64) u176 176),Z3757⟩,⟨Z593,Z1560,Z2677,Z3991⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),(R u121 Z2934 121),Z4119⟩,⟨Z1018,Z2222,Z3260,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1089,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3385⟩,⟨(R u1 Z398 1),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z3919⟩,⟨(R u7 Z707 7),Z1594,(R Z2776 u56 56),Z4039⟩,⟨(R u26 Z881 26),Z1958,(R u57 Z3012 57),(R u26 Z881 26)⟩⟩,⟨⟨Z157,(R u7 Z1148 7),(R u62 Z2343 62),Z3491⟩,⟨Z493,Z1390,Z2593,Z3950⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1692 65) 101),Z2843,Z4064⟩,⟨(R Z940 u3 3),(R u57 (R u42 Z2067 42) 57),(R u57 Z3118 57),(R Z940 u3 3)⟩⟩,⟨⟨(R Z298 u69 69),Z1196,Z2411,Z3649⟩,⟨Z538,(R u94 Z1529 94),Z2647,(R Z3973 u14 14)⟩,⟨Z795,(R (R Z1788 u3 3) u33 33),(R u57 Z2922 57),Z4094⟩,⟨Z982,Z2170,(R (R Z3232 u64 64) u191 191),Z982⟩⟩,⟨⟨(R u7 Z340 7),(R u120 Z1228 120),Z2469,Z3821⟩,⟨Z597,Z1566,Z2700,Z3998⟩,⟨(R Z833 u145 145),(R u101 Z1898 101),(R u121 Z2938 121),Z4123⟩,⟨Z1022,(R u60 (R u42 Z2226 42) 60),(R u120 Z3298 120),Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
