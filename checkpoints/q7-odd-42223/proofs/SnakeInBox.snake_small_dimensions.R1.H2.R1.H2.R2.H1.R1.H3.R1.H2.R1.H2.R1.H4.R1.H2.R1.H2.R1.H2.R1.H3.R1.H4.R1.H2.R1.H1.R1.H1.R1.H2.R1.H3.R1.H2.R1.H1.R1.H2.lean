import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2445874 : Store4 := (node (node (node (node (node (lf 155653) (lf 1433647) (lf 1810525) (lf 3187075)) (node (lf 3288473609) (lf 101717107875993) (lf 9076870068535266394310) (lf 102265856147496)) (node (lf 101165338640520) (lf 1630403) (lf 811059) (lf 1835203)) (node (lf 99517145063557) (lf 1695943) (lf 3260687) (lf 99517145063557))) (node (node (lf 11074084997) (lf 3557187619) (lf 1008927826794610844) (lf 12483354682)) (node (lf 29139004465171) (lf 1548349) (lf 1925227) (lf 13892943916)) (node (lf 121506572230805) (lf 8412670172895966150788) (lf 1728691) (lf 1835087)) (node (lf 100616656707747) (lf 14430150867) (lf 3391797) (lf 100616656707747))) (node (node (lf 1122313) (lf 11363464594523139899412) (lf 15101313232) (lf 85772107743256)) (node (lf 117110136316053) (lf 12685058205) (lf 7315693613) (lf 125356405981236)) (node (lf 12819095703) (lf 1044945627757707400) (lf 17114816699) (lf 2080992)) (node (lf 828755251310133384) (lf 9003002017000365523092) (lf 3547567) (lf 828755251310133384))) (node (node (lf 112711552966797) (lf 1396146124410372118) (lf 1603340847750348836) (lf 92369446043676)) (node (lf 118209782161559) (lf 17114325167) (lf 17114718383) (lf 109963645616186)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 1148555359906676926) (lf 29140078370853)) (node (lf 129205167055019) (lf 5839069209) (lf 3391845) (lf 129205167055019)))) (node (node (node (lf 1335429) (lf 7449600047) (lf 6241755165) (lf 3416479)) (node (lf 114358941221000) (lf 12416524441) (lf 9076870068535266164902) (lf 13892911144)) (node (lf 50031738724379) (lf 55530505183301) (lf 2007267) (lf 2080963)) (node (lf 125906229502117) (lf 14027432137) (lf 3277079) (lf 125906229502117))) (node (node (lf 13221601413) (lf 12282405043) (lf 123710025162911) (lf 1105999)) (node (lf 46732801187861) (lf 4094124077) (lf 16040960235) (lf 125355869110316)) (node (lf 121508719730837) (lf 7896134315035445444742) (lf 16443416757) (lf 2080975)) (node (lf 127005338427555) (lf 14430134419) (lf 3522869) (lf 127005338427555))) (node (node (lf 92919001391241) (lf 101716973625493) (lf 6913024035) (lf 100065759117336)) (node (lf 117110136283269) (lf 1564735) (lf 130307900350637) (lf 12214362166)) (node (lf 18144022470681) (lf 745551) (lf 1007677) (lf 18144022470681)) (node (lf 1044936279962452104) (lf 5839151127) (lf 3342663) (lf 1044936279962452104))) (node (node (lf 647185) (lf 105015642742935) (lf 9003074085041039229124) (lf 13087506460)) (node (lf 6715326495144419672198) (lf 140200551833759) (lf 9372022478413690945710) (lf 117660227125306)) (node (lf 29140078338053) (lf 14832771277) (lf 3260675) (lf 29140078338053)) (node (lf 1417261) (lf 598041) (lf 3408231) (lf 1417261)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 123709890928845) (lf 3383707)) (node (lf 5570224147) (lf 105016045559979) (lf 128108608659625) (lf 125355600674856)) (node (lf 102814874558611) (lf 117111747322053) (lf 2023651) (lf 117661166649416)) (node (lf 8412490009117514285188) (lf 123709085524113) (lf 3490077) (lf 8412490009117514285188))) (node (node (lf 73735) (lf 12282388643) (lf 140202699579551) (lf 14362001415)) (node (lf 99516339626131) (lf 4094074909) (lf 16040943843) (lf 102266661453876)) (node (lf 990895282651873428) (lf 40136939708425) (lf 17114783927) (lf 126458065109076)) (node (lf 8486322024707362447494) (lf 121510330785989) (lf 3473719) (lf 8486322024707362447494))) (node (node (lf 6198790635083801870468) (lf 9002857885867424759972) (lf 15772475619) (lf 10201194520)) (node (lf 30238650343447) (lf 1432179319744348190) (lf 130307497500845) (lf 13893025846)) (node (lf 15235063971) (lf 1695949) (lf 140204578824415) (lf 15235063971)) (node (lf 58827831877675) (lf 1108007568553951430) (lf 3342667) (lf 58827831877675))) (node (node (lf 1187975) (lf 9076653869361651925142) (lf 9003074083391570215076) (lf 116558702215196)) (node (lf 1677910025) (lf 12752224440) (lf 15906709713) (lf 17047175226)) (node (lf 99517145063587) (lf 15906480325) (lf 3482023) (lf 99517145063587)) (node (lf 103915460010125) (lf 14967087323) (lf 3309935) (lf 103915460010125)))) (node (node (node (lf 1089541) (lf 1369121227842879504) (lf 1008927827197329612) (lf 11543830572)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 15638241449) (lf 102266124582956)) (node (lf 981886983952621714) (lf 125908377247941) (lf 2056403) (lf 17047289928)) (node (lf 56628003282983) (lf 1728595) (lf 3522857) (lf 56628003282983))) (node (node (lf 1122439) (lf 1482805) (lf 123710025212113) (lf 15301927012)) (node (lf 99516339658901) (lf 12685107357) (lf 1941613) (lf 13893009460)) (node (lf 4228112407) (lf 114912455598217) (lf 2056315) (lf 126458199326806)) (node (lf 1333088032240467976) (lf 1098999269653364932) (lf 3440955) (lf 1333088032240467976))) (node (node (lf 95118293082253) (lf 9002857885867424645268) (lf 1876069) (lf 15033630744)) (node (lf 100615582834835) (lf 17114325179) (lf 16040943847) (lf 125356540198966)) (node (lf 1351717) (lf 1925327) (lf 140203773386943) (lf 1351717)) (node (lf 129204227498147) (lf 1108007568553853078) (lf 3277145) (lf 129204227498147))) (node (node (lf 1433735) (lf 12416639157) (lf 1612349146651181094) (lf 17046929436)) (node (lf 828746454143238280) (lf 565315) (lf 15973810384) (lf 14228676692)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 3227913) (lf 125906229436579)) (node (lf 1062952877763674276) (lf 14967070931) (lf 3391859) (lf 1062952877763674276))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719403) (lf 6241869853) (lf 3219847)) (node (lf 9731940489) (lf 12416622761) (lf 9076870068535266394278) (lf 13087604776)) (node (lf 101165338624136) (lf 1728707) (lf 1666398938913718322) (lf 15302418532)) (node (lf 125906229469349) (lf 1827023) (lf 3293455) (lf 125906229469349))) (node (node (lf 13221568645) (lf 3557187603) (lf 123710025195735) (lf 1597575)) (node (lf 29139004497941) (lf 33539064504365) (lf 7449976939) (lf 116559775957036)) (node (lf 121508719730843) (lf 1630279) (lf 9224480056518695862450) (lf 1835215)) (node (lf 100617059377319) (lf 14698586323) (lf 3424565) (lf 100617059377319))) (node (node (lf 79791760533807327459983364) (lf 1387141674136010772) (lf 15101296848) (lf 92369177608216)) (node (lf 99516339626117) (lf 12684992669) (lf 7315497005) (lf 126455917625396)) (node (lf 14966579351) (lf 1044949476249747592) (lf 16846250171) (lf 126459138850916)) (node (lf 1044936279962468516) (lf 1098999269653250196) (lf 3178821) (lf 1044936279962468516))) (node (node (lf 918820095555379332) (lf 1396149973036613654) (lf 128108474425541) (lf 94568469331996)) (node (lf 118208171532435) (lf 17114325151) (lf 140203773485287) (lf 12482895930)) (node (lf 55528357437477) (lf 1679437) (lf 1148553160883421374) (lf 55528357437477)) (node (lf 129205167022243) (lf 712729) (lf 3457381) (lf 129205167022243)))) (node (node (node (lf 1597573) (lf 11745452199) (lf 123709890978005) (lf 3441021)) (node (lf 1543675923) (lf 833265998702641304) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 32437673615379) (lf 55530236715013) (lf 2007251) (lf 13422420040)) (node (lf 125905692565637) (lf 15101206733) (lf 3326231) (lf 125905692565637))) (node (node (lf 11074183301) (lf 12550840499) (lf 140202833862815) (lf 1695879)) (node (lf 86321931657363) (lf 4094124061) (lf 15906726115) (lf 126455380754476)) (node (lf 121508719730829) (lf 8486430125394151096454) (lf 134705476960436) (lf 117661971955796)) (node (lf 127005875298467) (lf 8043744303020015894674) (lf 3359031) (lf 127005875298467))) (node (node (lf 110511187435657) (lf 134702591025301) (lf 15504023779) (lf 102264782405656)) (node (lf 6641530511650192507012) (lf 34638576148527) (lf 15906676941) (lf 13087719478)) (node (lf 11208532131) (lf 876623) (lf 893021) (lf 11208532131)) (node (lf 1400875) (lf 5839052823) (lf 3195211) (lf 1400875))) (node (node (lf 647199) (lf 135802505322647) (lf 9003074085041039229092) (lf 109961632350236)) (node (lf 7896026205551422750854) (lf 9371806279240076607646) (lf 16040960233) (lf 15033909306)) (node (lf 55528894341157) (lf 15906513101) (lf 3326211) (lf 55528894341157)) (node (lf 59926672416811) (lf 1549285556453179416) (lf 3457383) (lf 59926672416811)))) (node (node (node (lf 1597587) (lf 1071961176664260774) (lf 123709890928797) (lf 10201653272)) (node (lf 10134659219) (lf 105015911211163) (lf 15638257865) (lf 17047027752)) (node (lf 120409073885339) (lf 125907840344261) (lf 2023635) (lf 15034024008)) (node (lf 8412526037914533249156) (lf 14027399313) (lf 3375401) (lf 8412526037914533249156))) (node (node (lf 188423) (lf 12282388627) (lf 8265145767599913156766) (lf 14362402902)) (node (lf 117108525670547) (lf 4094009373) (lf 16846282987) (lf 13087703092)) (node (lf 990895282651873420) (lf 4899528713) (lf 16577781975) (lf 17047388244)) (node (lf 8486322024707295297670) (lf 121510330785941) (lf 3522871) (lf 8486322024707295297670))) (node (node (lf 7379454313395251101828) (lf 9002857885867424759956) (lf 15504007331) (lf 13892780056)) (node (lf 47832447000599) (lf 12819325111) (lf 1067481769849749676) (lf 116560447045686)) (node (lf 11476983971) (lf 1794253) (lf 140204578693311) (lf 11476983971)) (node (lf 102816082665643) (lf 999917328870719638) (lf 3195219) (lf 102816082665643))) (node (node (lf 1302673) (lf 9076626847213796245654) (lf 9003074085041038983332) (lf 117658213859356)) (node (lf 10330320810210796666888) (lf 1556668) (lf 130857723298000) (lf 13422362691)) (node (lf 125905424130211) (lf 13758931085) (lf 3514795) (lf 125905424130211)) (node (lf 130304812884133) (lf 14832853203) (lf 3342703) (lf 130304812884133)))) (node (node (node (lf 1409359877) (lf 1466419) (lf 1008927827197329564) (lf 12080701492)) (node (lf 12013756563) (lf 9224227824150619963546) (lf 128108474212521) (lf 13087637548)) (node (lf 1286173) (lf 125908377182341) (lf 2056371) (lf 14227767375)) (node (lf 56628540153895) (lf 5839167571) (lf 3244337) (lf 56628540153895))) (node (node (lf 1237127) (lf 1387141674136125476) (lf 123709958095056) (lf 15436144742)) (node (lf 117108525703317) (lf 103916399665309) (lf 7315742821) (lf 116560312827956)) (node (lf 10671579287) (lf 128106595131529) (lf 1007675) (lf 17047404630)) (node (lf 1333091880732508168) (lf 990909030104334484) (lf 3162431) (lf 1333091880732508168))) (node (node (lf 112710479126669) (lf 1499191) (lf 1603340847750594628) (lf 125354526933016)) (node (lf 118207768879251) (lf 12819292335) (lf 17114718443) (lf 126456051843126)) (node (lf 29139809902627) (lf 1794243) (lf 1148555360443678942) (lf 29139809902627)) (node (lf 129205167038635) (lf 9076798001593970114710) (lf 3318163) (lf 129205167038635))) (node (node (lf 1433759) (lf 101717107974297) (lf 1612345298024710182) (lf 94569274638376)) (node (lf 84122707067016) (lf 581699) (lf 15839592656) (lf 14362001475)) (node (lf 99517413531813) (lf 647239) (lf 3162383) (lf 99517413531813)) (node (lf 1062944631225090188) (lf 16846151899) (lf 3539315) (lf 1062944631225090188))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 6241820749) (lf 3375485)) (node (lf 14026940557) (lf 12416622745) (lf 8781695141208057757862) (lf 109962437656616)) (node (lf 1269787) (lf 1859779) (lf 2023669) (lf 15436636262)) (node (lf 125905424130181) (lf 1958095) (lf 3326223) (lf 125905424130181))) (node (node (lf 10000375941) (lf 3959873587) (lf 140202833862875) (lf 13422362631)) (node (lf 46732801155093) (lf 33539064504349) (lf 7449960547) (lf 117659287601196)) (node (lf 103914386137229) (lf 98530627489893313900199942) (lf 16443547861) (lf 15301640271)) (node (lf 127005338443943) (lf 14295916691) (lf 3473717) (lf 127005338443943))) (node (node (lf 92918464454789) (lf 103915996995749) (lf 1859683) (lf 94568200896536)) (node (lf 117108525670533) (lf 103915996946589) (lf 15906726117) (lf 17047126068)) (node (lf 14966841503) (lf 1044949476249731208) (lf 16846119099) (lf 17047519332)) (node (lf 1044928033423917192) (lf 1761367) (lf 3227975) (lf 1044928033423917192))) (node (node (lf 918828891648401540) (lf 105015777091751) (lf 128108474179749) (lf 100066027552796)) (node (lf 118209782145171) (lf 140200551866551) (lf 140203773485231) (lf 13893058618)) (node (lf 29139809902597) (lf 6241755205) (lf 3227907) (lf 29139809902597)) (node (lf 837765199746654370) (lf 696393) (lf 3539301) (lf 837765199746654370)))) (node (node (node (lf 1204359) (lf 12819226795) (lf 123709890977949) (lf 3473789)) (node (lf 1812111379) (lf 94905178124558541550665770) (lf 15638257893) (lf 117659019165736)) (node (lf 10404368998033204142098) (lf 55531042021381) (lf 2007219) (lf 13893173320)) (node (lf 125906229436549) (lf 14027432081) (lf 3490073) (lf 125906229436549))) (node (node (lf 13221666949) (lf 12148170915) (lf 140202699612375) (lf 14227767303)) (node (lf 99516071190675) (lf 33538661785629) (lf 16846266603) (lf 17047060524)) (node (lf 846763051944411276) (lf 8486466157489704943750) (lf 17114783975) (lf 15034122324)) (node (lf 6715398561535624495238) (lf 1744981) (lf 3408183) (lf 6715398561535624495238))) (node (node (lf 110512261177481) (lf 103915996881045) (lf 15772459235) (lf 13087473688)) (node (lf 7822230220957683957892) (lf 34638576148511) (lf 15906676909) (lf 109963377180726)) (node (lf 11476967587) (lf 876635) (lf 892989) (lf 11476967587)) (node (lf 32438747504683) (lf 122609976533143) (lf 3244363) (lf 32438747504683))) (node (node (lf 647215) (lf 7010591510958326464662) (lf 8707908163813707907236) (lf 10469629980)) (node (lf 1253401) (lf 12819341497) (lf 16040960209) (lf 125356808634426)) (node (lf 55528894275589) (lf 14027432077) (lf 3350935) (lf 55528894275589)) (node (lf 59926403964965) (lf 1794139) (lf 3539303) (lf 59926403964965)))) (node (node (node (lf 1597603) (lf 26941189365801) (lf 123709890863261) (lf 10470088732)) (node (lf 10403094675) (lf 7010609527555859234970) (lf 15638257833) (lf 98967589650476)) (node (lf 837756402579759250) (lf 125908377215173) (lf 2023603) (lf 125357748158536)) (node (lf 1368103) (lf 15101206673) (lf 3408169) (lf 1368103))) (node (node (lf 319495) (lf 12550824099) (lf 9371954918371161129118) (lf 1835015)) (node (lf 117110136283283) (lf 12685107381) (lf 16040943787) (lf 109963242962996)) (node (lf 990895282651824268) (lf 4899512329) (lf 16577781943) (lf 15034138710)) (node (lf 1384489) (lf 117112149942421) (lf 3359035) (lf 1384489))) (node (node (lf 86321394720901) (lf 9002839869819446395028) (lf 15772442787) (lf 116558433779736)) (node (lf 47832447049751) (lf 12819325103) (lf 1957999) (lf 117659958689846)) (node (lf 12013854883) (lf 1925325) (lf 140204310388927) (lf 12013854883)) (node (lf 129204361732267) (lf 1108007568553951382) (lf 3342675) (lf 129204361732267))) (node (node (lf 1433745) (lf 9076653869361651826838) (lf 1892455) (lf 15033663516)) (node (lf 101715094462613) (lf 1556664) (lf 15973843176) (lf 13423370312)) (node (lf 99517413499043) (lf 15906611405) (lf 3547567) (lf 99517413499043)) (node (lf 130304812884109) (lf 16846135515) (lf 3482023) (lf 130304812884109)))) (node (node (node (lf 2483200005) (lf 3691421747) (lf 1008927827197264028) (lf 12214255623)) (node (lf 7748434236364146507923) (lf 9224218816401005428890) (lf 15638012073) (lf 109962706092076)) (node (lf 51129237069845) (lf 7822338331541218279556) (lf 1859795) (lf 14228774996)) (node (lf 56628540203047) (lf 5704933395) (lf 3309873) (lf 56628540203047))) (node (node (lf 1368199) (lf 1387141674136125460) (lf 15101313244) (lf 2080775)) (node (lf 99516071190661) (lf 103916399599773) (lf 7315742765) (lf 117659824472116)) (node (lf 12819095707) (lf 1044949476249747652) (lf 17114816747) (lf 15302656100)) (node (lf 92919941079177) (lf 1098999269653364884) (lf 3277119) (lf 92919941079177))) (node (node (lf 112711552868493) (lf 1396149973036711974) (lf 1603340847750594596) (lf 126454038577176)) (node (lf 100615985504407) (lf 12819292319) (lf 16040943791) (lf 17047142454)) (node (lf 29140078338083) (lf 1925315) (lf 1148555360443678910) (lf 29140078338083)) (node (lf 102816082649251) (lf 712789) (lf 3514795) (lf 102816082649251))) (node (node (lf 927837191354318982) (lf 12416639145) (lf 1612349146650951718) (lf 98967321215016)) (node (lf 101165338640532) (lf 680003) (lf 1007715) (lf 14362894422)) (node (lf 95119098552453) (lf 909391) (lf 3211535) (lf 95119098552453)) (node (lf 1062952877763674252) (lf 14967070875) (lf 3252619) (lf 1062952877763674252))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 6241820701) (lf 3391869)) (node (lf 14026940553) (lf 101716973658265) (lf 9076843046387410583718) (lf 11274936360)) (node (lf 32437673631771) (lf 1613893) (lf 2056437) (lf 2080835)) (node (lf 99517413499013) (lf 123709085556937) (lf 3227927) (lf 99517413499013))) (node (node (lf 11074117765) (lf 3691405331) (lf 140202833862871) (lf 13422878792)) (node (lf 29139004465157) (lf 4094124085) (lf 8255299691) (lf 15033794604)) (node (lf 121506572181645) (lf 127008023060679) (lf 16443547829) (lf 2080847)) (node (lf 127005875314855) (lf 14698602707) (lf 3506485) (lf 127005875314855))) (node (node (lf 92919001325701) (lf 103916265447573) (lf 6913040483) (lf 98966247473176)) (node (lf 117110136348821) (lf 851282596235411612) (lf 15906726061) (lf 102266795671606)) (node (lf 999903581552459926) (lf 647245) (lf 1007725) (lf 17047535718)) (node (lf 1044936279962468488) (lf 5839151175) (lf 3260743) (lf 1044936279962468488))) (node (node (lf 918828892453707908) (lf 101717107859607) (lf 130307497435301) (lf 102265050841116)) (node (lf 118209782210711) (lf 140200551833775) (lf 140203773452463) (lf 116560715481146)) (node (lf 55528894308389) (lf 14027432133) (lf 3252619) (lf 55528894308389)) (node (lf 1053944579064422562) (lf 696345) (lf 3359079) (lf 1053944579064422562)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 121510733455517) (lf 3539325)) (node (lf 1812127763) (lf 94905178124558541550665754) (lf 128108608659657) (lf 15033761832)) (node (lf 102815008792731) (lf 97926090784102505085681668) (lf 2056439) (lf 116561655005256)) (node (lf 6641602578041397330052) (lf 15101206729) (lf 3277083) (lf 6641602578041397330052))) (node (node (lf 13221798021) (lf 12148170899) (lf 140202699612319) (lf 14228185172)) (node (lf 117108257235091) (lf 4094074925) (lf 15906726059) (lf 100067638165556)) (node (lf 990878240020267148) (lf 1646665) (lf 17114783959) (lf 125358553464916)) (node (lf 8486322021408760414342) (lf 6241820741) (lf 3424567) (lf 8486322021408760414342))) (node (node (lf 110512261243017) (lf 6936804533563976614036) (lf 15369789603) (lf 109961363914776)) (node (lf 1237015) (lf 1432179320012783646) (lf 15906480301) (lf 12214460470)) (node (lf 12013838499) (lf 12175328519692063703106) (lf 1711434935858593852) (lf 12013838499)) (node (lf 32438613270563) (lf 135804653068439) (lf 3293515) (lf 32438613270563))) (node (node (lf 9961593105864873607174) (lf 9076653869361651925158) (lf 9003056068993060733092) (lf 13892812828)) (node (lf 1677910037) (lf 12752224440) (lf 16040927441) (lf 126456320278586)) (node (lf 95119098552483) (lf 14832738501) (lf 3449251) (lf 95119098552483)) (node (lf 95119232770189) (lf 6241869851) (lf 3285391) (lf 95119232770189)))) (node (node (node (lf 873787397950718084) (lf 26941055115281) (lf 121510330736797) (lf 11275395112)) (node (lf 12013707411) (lf 9224227824150620029098) (lf 15638241481) (lf 100067101294636)) (node (lf 981871590655615122) (lf 117111478853765) (lf 2056419) (lf 126457259802696)) (node (lf 30239724216359) (lf 8265082710607389065360) (lf 3457321) (lf 30239724216359))) (node (node (lf 581639) (lf 12550824083) (lf 9371950412022486253726) (lf 1835143)) (node (lf 86321931657349) (lf 12685107373) (lf 9224444023324234498218) (lf 12080242740)) (node (lf 2080595991) (lf 114912455614661) (lf 16577650871) (lf 125358687682646)) (node (lf 1333091880732508196) (lf 121510330671253) (lf 3391803) (lf 1333091880732508196))) (node (node (lf 95117487743109) (lf 9002857884217955877012) (lf 8634112179769926238370) (lf 117657945423896)) (node (lf 84023517438318590189256710) (lf 12819325087) (lf 1648378493627121710) (lf 15033876534)) (node (lf 8338730055520019054755) (lf 1794255) (lf 140204310257855) (lf 8338730055520019054755)) (node (lf 102815948431523) (lf 1108003719927611542) (lf 3178841) (lf 102815948431523))) (node (node (lf 1302663) (lf 9076653868811560468630) (lf 1612349146651181126) (lf 126454307012636)) (node (lf 101715094462601) (lf 1540280) (lf 15973843152) (lf 1597519)) (node (lf 125905692565667) (lf 14832738445) (lf 3178761) (lf 125905692565667)) (node (lf 846771849111306380) (lf 14832853147) (lf 3359091) (lf 846771849111306380)))) (node (node (node (lf 10000343173) (lf 3959857203) (lf 995415378645057692) (lf 12214919222)) (node (lf 1220629) (lf 9224227823600260169882) (lf 1049465172316979368) (lf 11543371820)) (node (lf 85837127663781805736280084) (lf 8412634141899923931268) (lf 1859763) (lf 14362001487)) (node (lf 96218610196643) (lf 102157552558725185994768402) (lf 3375413) (lf 96218610196643))) (node (node (lf 1630343) (lf 1387137825643986964) (lf 123709958095056) (lf 2080903)) (node (lf 117108257235077) (lf 12685058221) (lf 7315693645) (lf 15033860148)) (node (lf 14966579355) (lf 936859236700815496) (lf 17114816731) (lf 15436873830)) (node (lf 128105521160329) (lf 1098995421161226388) (lf 3350935) (lf 128105521160329))) (node (node (lf 95118293049477) (lf 1396149973036711958) (lf 1603336999258325028) (lf 17046896664)) (node (lf 118208171548823) (lf 17114325175) (lf 17114718439) (lf 13087752250)) (node (lf 55528894275619) (lf 1925339) (lf 1148555360443547838) (lf 55528894275619)) (node (lf 129204361715875) (lf 712777) (lf 3375461) (lf 129204361715875))) (node (node (lf 1187857) (lf 12416639129) (lf 128108608413863) (lf 100066832859176)) (node (lf 828746454143238280) (lf 1614019) (lf 1007667) (lf 1835075)) (node (lf 125905692598437) (lf 1712335) (lf 3244303) (lf 125905692598437)) (node (lf 1062952877763625100) (lf 9224371956933029675162) (lf 3449251) (lf 1062952877763625100))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4a3a4c3150771 0x5a3a5c73507be 0x69c0e3435d86ba 0xb0c179474d892a) (w 0x14f429f83608e9f 0x1d4e30485a08ea3 0x1f23aac2e300f9 0x1c3438982e3072a)) (q (w 0x1d6617087578c4e 0x1d643adc4410e25 0x15b42b547598ac2 0x15bc2d1456b8006) (w 0x1d7e1ca84408ebb 0xd3c2b285fd0b99 0x33c12f45cd8006 0x1d8e10e823c8ec3))) (q (q (w 0x178a3b2c3a707b5 0x1da62d287678bea 0x159600185670ac9 0x6422b3c15108ad) (w 0x16aa3b5c0070022 0x18442f3476d8c22 0x117423c85df0edf 0x1dc622381630336)) (q (w 0x10fa3b9c28305e1 0x18243034775872a 0x102c20883608c0f 0x7f40a681e68eef) (w 0x87c11e477983fe 0x1df63ae860a8ef7 0x157a3bfc1670475 0x1d5c3ad478185be)))) (q (q (q (w 0x1d5e3ac84e10abe 0x10f41c5840b06c1 0x1d2c1ee870f0882 0x14bc388870d0dea) (w 0x1d5e3ac84db0eae 0x6ca3acc2a105e5 0x5ac11d475b82a6 0xbca3c2c2af0f07)) (q (w 0x1640444787856e 0x1e2e0b0823a8f13 0x15b6037856d0b09 0x1640ff45c98b92) (w 0x11e428082608f1b 0x1e4606382568f1f 0x140a3c9c28505e9 0xe941de45f78bee))) (q (q (w 0xe841e84795815e 0x1e662ba85a88f2f 0xd823cdc3e30e21 0x11e23cec415081a) (w 0x17fc2d7479f8336 0x1e8e1d083d48f43 0x120a3d2c44b0905 0x11e2248c44b0922)) (q (w 0x15d42d945e78bce 0x8bc05a82528aeb 0x1e9e1d083d68b67 0x10723d4c307077d) (w 0x180c2e547ab86be 0x172e037834f0afa 0x164a3d6c13f022d 0x125c36047af8eda))))) (q (q (q (q (w 0x1b7c31080168f63 0x1ed61d2809c8f67 0x110a3dbc0af002d 0x111c22f47b9871e) (w 0x1be637c80168f77 0x7023dec2890381 0x2b412947bf8506 0x153a3e1c22f0f83)) (q (w 0x13ea3e2c2b1080e 0x1f2626687c7871e 0x147422787b7077d 0xe8c1de47b78a4a) (w 0x1f3611682508f97 0x9423e7c2d90531 0x18242f047d182e2 0x1f4e2b885a48bc3))) (q (q (w 0x1f213ac51504e9 0x87412e42d785ae 0x1f5e3b4845e8fab 0x5c17f83010681) (w 0xb7c298855c8fb3 0x1f7610e823e8fb7 0x1f7e292831508dd 0x171a306c5f50c19)) (q (w 0x138403e45c78bde 0x1f8e0ba82568fc3 0xf623f2c44b08d1 0x8d400b47e7884e) (w 0x52c0e447e9846e 0xb843aa47eb838e 0xb5616a82d68eab 0xf5216bc1d70539)))) (q (q (q (w 0x14bc2af47ed8a32 0x14c413847ef884e 0x15ce2b985908fe3 0xf6a2c8c44f08d5) (w 0xc5423443db864e 0x1fd610e867e8fe7 0x8ea3fbc4e109f1 0xff421a47f98ed2)) (q (w 0x4f408a47fb827e 0x1ffe223845c8ffb 0x1f2400c38b0881 0x157c27082e30ebe) (w 0x185440087510ab6 0x14bc213866f0cd2 0x20061c9807c8ebf 0xcfa3afc75f0ce9))) (q (q (w 0x124c033832d0052 0x185402584f90112 0xa7a401c66f0cd2 0x6bc1638011022e) (w 0x9fc14484930a2a 0x13e42ae8213050a 0x1f417082f305ea 0x185426384af1006)) (q (w 0x1ddc26d84f70cde 0x19a41c784430822 0x190421584250cde 0x19c41ef866b07c6) (w 0x1d7c339867507ba 0x200e18883b88eef 0x141c28c87510822 0x201e1c78440900b)))))) (q (q (q (q (q (w 0x19ac33888050eee 0x19cc1ef83dd0cea 0x19e433786690ebe 0x1d7e16f855c8cdf) (w 0x11a23bbc0bf077d 0x20262628805889a 0x156a405c3a30771 0x1144240480d884a)) (q (w 0x131427d480f89b2 0x204e26f84f89023 0xca240ac4270ab5 0x1d44240855b084e) (w 0x11ba40bc4df0a5a 0x20662258315091e 0x16f240dc3190771 0xbd22dec5810bde))) (q (q (w 0xfdc08b481d8512 0xabc11d4095812a 0x208613f82f4903f 0x6da411c19b0371) (w 0x143412c48258336 0x66c12e424f849e 0xa8c10f878a84b3 0x153c27e845c904f)) (q (w 0x15c430585e31053 0x15be2d185a50ade 0x79a2c6c5dd0b19 0x200a2eec20b02a6) (w 0x7fa401c5190a0e 0x65423d482b80c2 0x20be18c8470905b 0x9c2418c49d09f5)))) (q (q (q (w 0x3841eb427181c2 0x20d61bb81fe9067 0x9ba41bc1cb0519 0xe2427d426f834e) (w 0x27606d809c9073 0x4622b8c5710b2d 0xd9c1dc413f827e 0x146428384431077)) (q (w 0x146428383b8907b 0x21060638252907f 0x94a421c2c905e9 0x111c23b48458182) (w 0x15f62be806e908f 0x97a2f1c60d0bc5 0x1f4c2cb460d81a6 0x1dee153877a8b2f))) (q (q (w 0x207a3e9c1670fb9 0x178c22e4849843a 0x140627f85010a9e 0xeee1dd850b0785) (w 0x14a412a8521077d 0xefc29082568787 0x144c1dc484b8a52 0x213e10e8260909b)) (q (w 0x93a428c5d1069d 0x114c29148538506 0x137c24048558a5a 0x17f42bc48578a5a) (w 0x216602781c68af3 0x90242dc0590269 0x71a42ec21f054e 0x1b7c3a8485f809a))))) (q (q (q (q (w 0x188403e48618a82 0x219613e82f490c7 0x156a433c44b10ad 0xc04195875109be) (w 0xe2c1ea83d10076 0x21a6297837f071e 0xbd2435c3e50e25 0x21be144886d85be)) (q (w 0x106e21083530835 0xa342a781ed1091 0x18442dc860b0b3e 0x97c2d785ab0bfe) (w 0xbdc09480f9019e 0x1bac03e853b0092 0xb2416c82e105c6 0x21bc36b821d103a))) (q (q (w 0x18dc15784010512 0x10861d6841b0e46 0x16be26f848d0f49 0x1cfc260852d0e7a) (w 0x97412c854f032a 0x18442ff85ab0c16 0x14ec413859f0b46 0xb7c37586d7044a)) (q (w 0x1e9615782c905b2 0x16be39f852d0b5d 0x21be12e8259032a 0xbd2438c49708d1) (w 0x1004210868f0f4a 0x6540cd85ae90e7 0x21d61ee87348b5f 0x48c17948778862)))) (q (q (q (w 0xeb420d8877028e 0x8742d78261019e 0x125c1b483968247 0x1f427084f509ee) (w 0x22402081b8828f 0xd3c1f6841906d2 0x1bc2c285bf0ba2 0x1bac165814700fe)) (q (w 0x48c17982b90256 0x18d425c84c3097a 0x1c8c31b87210dfe 0x10043d283ad0836) (w 0x4e42d086090b2a 0x16ac43785af04c2 0x584424859f0c22 0x21cc13f86d7043a))) (q (q (w 0xbca091c4210d1e 0x14ec37581478572 0x48c39e43ed8a9e 0x106c15783ed0982) (w 0x182c20087a5075a 0x1b5c42485a30bfe 0x1a3c0b0887304fe 0x48e1f386590842)) (q (w 0xfb6239850908d9 0x10861c2837f09f1 0x1f4236c0490205 0xa2417a82e305c2) (w 0x3e2239c4990842 0x11cc2c2c03b0072 0x11ce14482f70252 0xb1c03e81290b09))))))) (q (q (q (q (q (q (w 0xbdc16c82e105c6 0x193a094c28905ea 0xe3c094858587ca 0x168611c837f072a) (w 0x15043a88415058d 0x158c28785608b5f 0xdd426d83608ac3 0x109c1ee86568ac7)) (q (w 0x7a42d084410ba3 0x21be02480888f4b 0xd6427b847309a5 0x4ac4378129070a) (w 0xbdc16c82c7082a 0x16843d2828905ea 0x48c1f381e90472 0x10ac319807c8253))) (q (q (w 0xf742208383084e 0x11ce3aa855e86b3 0x1f22d0c0e10201 0x2192174c2e705d2) (w 0x16bc17947a585be 0x194c16f85d10abe 0xf9c0f482390c9a 0x20822e8c5310246)) (q (w 0x17462e8865385be 0x219617f83010679 0x153c15c853b0dbd 0xdd420f836105e6) (w 0x13ec1f885590972 0xe14200838f0882 0x1e74330487389b6 0x10541b046618d06)))) (q (q (q (w 0x150415c82990226 0x86c365866505b2 0x209c3c588490d8e 0x1986157866102c2) (w 0x90c11e81610fe9 0x198615786610152 0x1f9a3fac3e50d09 0xf7406787110a5e)) (q (w 0x8740cd832b04c2 0x189c36687170dea 0x18442d587f507ca 0xe1426d86610b3e) (w 0xf4428c855a8b57 0xf74388852f084e 0x1c3431386f50656 0x8743c5466187ca))) (q (q (w 0x51e16c81468e1b 0x19823f3c43909ed 0xe2c40b45ab8b56 0xf418083811026) (w 0x1234225848310ae 0x1a42330c4df0a5a 0x15ba3fac16b02c2 0xf9438a88178982)) (q (w 0x8ea42bc2af1092 0x130443bc5010ade 0x1fd442b86d910f3 0xabc20085ab0cc2) (w 0xe3c43984f88b57 0x109c1ee87368cc3 0x198424b88170882 0x8ec2d185ff0c16))))) (q (q (q (q (w 0xe3c1578401075a 0x48c09485d10b56 0x13ec1f885628b47 0x1a0c24b844109f2) (w 0xe3c0b087f50d12 0x17fe1ee86d48ac7 0x168c10e8441084e 0x4a42d5838f0ac6)) (q (w 0x11ca091c1230ba2 0x11041b483910ea2 0x1f2094c52f084e 0xcf2239c2dd05b6) (w 0xf422b1c36f06d2 0xb1a2d1c3f307e2 0x12a41b045ab85a6 0x174627c84fb06ea))) (q (q (w 0x125c3a287f510f1 0xfc42e882af093a 0x1ca4384838f0882 0x1c62330c4010e82) (w 0x48c330875187ca 0x198606d83d48247 0x8fc2cbc597036d 0x205e26d84f6847f)) (q (w 0x76425b4857898e 0x1d86164876090e7 0x18dc3a087550e9d 0x10843e483930836) (w 0x1f26266849709f6 0x157a43cc0cf04c1 0x14bc21387ed8fda 0x21f63aa82f290f7)))) (q (q (q (w 0xbda3e4c3ad0f91 0x131c27b487f8512 0xe3c1c184409103 0x18e409487369107) (w 0x13542f348858e06 0x13dc308819b088e 0x133c2cf868d0e72 0xd8411e849d0926)) (q (w 0xfc415880a90ba2 0x87409484410ce6 0x221e1c788570f3a 0xd66038807906b1) (w 0x221c22084270df9 0x107a442c38f110a 0xd6444248878236 0x220c1c787c907ba))) (q (q (w 0x17d42f5847886b3 0x96427b85b109aa 0x1d3c3ce82c9098e 0x18442f348858336) (w 0x8ec27b859f09aa 0x19e420f82b1099e 0x59c0cd8447110a 0x127424986930e8e)) (q (w 0x1c241c7821d0ba2 0x22161f884408bcf 0x220c1ac87450bce 0xd663e483ad071e) (w 0xf543aa80f70f11 0xfcc1fa83f10abe 0x3de16182f70a5e 0xb8426783770ef1)))))) (q (q (q (q (q (w 0x3dc179841905b2 0xf741f387350cb2 0x1d04391863710ae 0x3de1d6841b0586) (w 0xb0c07b839310f9 0x106c31b87230e82 0x1a9207bc3ad06b2 0x1a84353812907ba)) (q (w 0x3dc356869b0c32 0x124c40940f78246 0x1b5c09485fe86b3 0x1b74365861f0da2) (w 0x1e7433340f781ee 0xb6417941298dbe 0xb241794419856e 0xc8617f83208bcf))) (q (q (w 0x2241bb8059083d 0x174643285d08ccf 0xa6236fc4cf09ed 0x1fa23c4c3f507ee) (w 0xfdc3c4812d00be 0x1f2610e82588f13 0x19623f4c1670d51 0x146c14a481387ce)) (q (w 0x17bc2c042958536 0xb3c2de806e8537 0x12c4428666859f 0xd5c20f45818722) (w 0x144c1ec435186a2 0x138c2ae435787a6 0x6fe0df833e87a7 0x21aa1ecc4df09e9)))) (q (q (q (w 0x12e427b45bd81ee 0x219614582f68ccf 0x1d5417080590ef1 0x220e161879d0e12) (w 0x1d5c220851910d1 0x1c641ee8711084e 0x554291475787ca 0x21a61f286cc82ab)) (q (w 0x3de2de80f70ead 0xfb22dec39509ed 0xdd427b4757899a 0xb7c3a0488586d2) (w 0x222607b82c305e6 0x222e32181670cb5 0x40a446c4db0ab9 0x9f417b488f809e))) (q (q (w 0x13dc25a81fc9123 0x131c449c059072a 0x1b94310812908e6 0x4a616982c30236) (w 0x56444584cd03f1 0x1dec11d81cb014a 0x17042da85a9051a 0x87c302860f0c22)) (q (w 0x11ca2d4c2a70a76 0xb4c16188831126 0x12e439482df0c7e 0xbdc13f85a90a9e) (w 0x224416f82c90802 0x4a4153853b0586 0x1b9443141298e9e 0x3dc09488888b53))))) (q (q (q (q (w 0xe406680f88253 0x336006803b000a 0xb7c23985810ea1 0x9fc06683510836) (w 0x9fc17a8239075a 0xd461f3865e819b 0xddc0fe458185be 0xfc42af460f86ea)) (q (w 0x109c32b475187ea 0xda41ee83e70882 0xd442988751083e 0xeb406685810836) (w 0xf741f38656819b 0x3dc09480cc8b03 0x4a616f86ac819b 0x14c42d7888d0f39))) (q (q (w 0x1a6c11c86ad0d4e 0x4a609482f30d42 0x9fc17a85ab05ed 0x16ac1f386448b57) (w 0x19a094c1290472 0x40c1bb85ab804a 0x4a22d7c04910de 0x33609180f7019a)) (q (w 0x17da07bc543052d 0x18442da41238c22 0x16d6147859f0253 0x7e22fbc4d508f1) (w 0x34c130461183b2 0xa6e14d806e81a7 0x1e7629983270901 0x11e2431c4270879)))) (q (q (q (w 0xe0c3fd4883888e 0x25609080948ff7 0x6ba090c3010655 0xe1427441af807a) (w 0xca618083288657 0x10ca196c3010659 0xe0c21b43858706 0x10de18284568867)) (q (w 0xc7a22bc3050acd 0xc0c1d5431f85fe 0x10d61c184348757 0x6ca274c8750e59) (w 0xf40d641b3807a 0x6c601e81b0835b 0x3a22b3c20b0eb5 0xec07540e98076))) (q (q (w 0xe5e1bf839681d7 0x14a028c03900a1 0xbfc18e40538072 0x16ce29485b2863b) (w 0x35a3adc5251031 0xdc19240d78066 0xc60188042806f 0x135a021c2f9061d)) (q (w 0xbf41cf430f86fa 0xc9624e885e85fb 0x1eda1cfc4111079 0x10842e844d7860a) (w 0x17461ad87888843 0x1ba001c5690005 0x15ec03745698afe 0x1be2c1806e8af7)))))))) (q (q (q (q (q (q (q (w 0xbf21a7c5cf069d 0x175417e457f8ba6 0x160e2fc850285fb 0x17aa281c5fb0a05) (w 0x18242db45cf8bea 0x160e30485828b6f 0x16ea2ccc5c10b31 0x18042bd45bb8c02)) (q (w 0x15fe301857e8af7 0x161a2e0c5fd0b89 0x17bc00145878bfa 0x1be2ed806e8007) (w 0x162a1a7c5db069d 0xc1400b458b8b7e 0xbfe17f8016860b 0x5a181c303002d))) (q (q (w 0xd6c00b43018602 0x16fe37b801686b7 0x5a2e2c6f5002d 0x1a0c00b45d38d36) (w 0x176e38480168bab 0x5a2f5c703002d 0x1c1400b45ef8cd2 0x17e637e80168beb)) (q (w 0x5a2fdc6b3002d 0x193400b45fd8d96 0x5e38080168c03 0xd82009c01306c1) (w 0x541b0400b8016 0xd863118360802b 0xde1bd82fb006d 0xca2090c3810241)))) (q (q (q (w 0xe0419642fb8702 0xcb601e85668653 0x16fa180c03f0601 0x18ac1b043818c52) (w 0x159e31385c486c3 0x17522dfc6190ba5 0x18fc2ed45c58c2e 0x175631c85ea8ba7)) (q (w 0x17d22edc6150bdd 0x18cc2fc45eb8c76 0x17d631786f88bdf 0x17f22fcc61b0bf5) (w 0x184c30045fb8c3e 0x5e31b80168bfb 0x64a2e8c2bd0ba1 0x131c26680150016))) (q (q (w 0x18a300c1fd03ee 0x4c2fa46038052 0x121428884888c13 0x122610e825e890b) (w 0x184e2838519077d 0x1f3a30ac52508e1 0x11404446238a82 0x18ae2a082968c53)) (q (w 0x88611082230ac9 0xc441c3841106f1 0x276057809c86f3 0x222317c5250e91) (w 0xd6a326c04b0726 0x148a334c237046a 0x482341c525089a 0x1a6e1ab83d50a66))))) (q (q (q (q (w 0x1964359c3e90e25 0xf7c1f486568d97 0x1bd43cd864e8deb 0x197c1f487188deb) (w 0x1be62a283fe8def 0x196237ec7530b59 0x17ba380c73507c6 0x52381c5fd07c6)) (q (w 0x12da382c1d701ee 0x13ea384c4e308a2 0xe542214749872a 0x141c28c83bc8f13) (w 0x4ec04c80ea8f37 0x8940cb825c8133 0x11ac1b8831c8277 0xb2c09d431d88de))) (q (q (w 0x182600a86088277 0x1ece00a80130f65 0x1ede00980150b7d 0x4d409980b10231) (w 0x8b40ba82508f9f 0x4c00585f884a3 0x2c3db4819802a 0x1ece00587b28f6f)) (q (w 0x11ea41ec1510a45 0x1a9242fc19b088e 0x17ea43ac73702c6 0x1b4400a800b0026) (w 0x222e0b1845c9113 0x169235cc6b91031 0x5843f448198b9e 0x182600586088fd3)))) (q (q (q (w 0x1712438c31310e1 0x1a2400580150026 0xc0c18285228d13 0x224e164855c911b) (w 0x182244ac19508f1 0x113c23846098e3a 0x225e13c82f68e3b 0x148a1edc53307b5)) (q (w 0x8bc2fd4899874e 0xb0415f86629137 0x1fc616f87f0913b 0x1a9a44fc3e90e1d) (w 0x172a162c675058a 0x862450c6350dfe 0x89412c459d8b3a 0x114c0d584829147))) (q (q (w 0x156a452c4930a6a 0x219a453c4db0a7a 0x1cd4389873f064e 0x1c4c19387349153) (w 0x1d043dc87189157 0x228639088a0915b 0x11a2457c33709e5 0xb2c2b448b18a16)) (q (w 0x52408f48b3859a 0x1294091411f820e 0x1a9c1618674894b 0x22de15f82f6916b) (w 0x222a0c4c1890ead 0x15c441148b98982 0x22ee3c581610b4a 0x11e426a889304b9)))))) (q (q (q (q (q (w 0x13942ae48938336 0x142428e83be917b 0x23062138796917f 0x149418a88bf08dd) (w 0x1b7e1c686de9187 0x8f2462c1e302ad 0x1e6a463c0a3054a 0x10f2464c61306de)) (q (w 0x233620588cb884a 0x1044467c38b0885 0xef4016831e91a3 0x16c246ac3b911a7) (w 0x66c12c847d0b9e 0x6642e4803691af 0xa620ccc47908ee 0x35a23cc2370222))) (q (q (w 0x97400181390b12 0xae408b400384c2 0x1b1a08bc29f052e 0xc6c17f429f8a76) (w 0x236629083bc8b93 0xf0c117822d0b91 0x62c1ae45c984aa 0xac1f648db82ee)) (q (w 0x48c2cf48dd8636 0x238637e826091bf 0x1dfa069c19b01a5 0x59c3ff477f843a) (w 0x239618b877691c7 0xee2473c4510a45 0x135444a48e98742 0x23ae2088860912b)))) (q (q (q (w 0x66c411833108f5 0x23be28983be91db 0x98a478c4cf0f65 0x157a131c1bb0f5e) (w 0x14641d480e90282 0x1ebe21383d106ae 0x23c2479c3070771 0x1ba2478c6e510ae)) (q (w 0x1b84403842707ba 0x23d637586f107ca 0x109c3cb88070241 0x96436348078a5e) (w 0x1d7e2ae875f0592 0x66c13083cb08f5 0x1dbc3af85310d8e 0x22e428085df0eda))) (q (q (w 0x1274223868102c6 0x23c421086ed0d32 0x110426d87e7098a 0x104420588610f66) (w 0x11d440386e90802 0x1b9c31086e50de2 0x110c375838f11ea 0x1b82340c6eb071e)) (q (w 0x201c374868107be 0x1bc447a86e708ea 0x192a340c6210dd6 0x21823afc6e907c6) (w 0x137c372855d073e 0xf7c37448078a5a 0x156a47bc42711e3 0x1b8447b877511d6))))) (q (q (q (q (w 0x201c3aa839506b2 0x1a0437784df0a5a 0x1b9431088f50dce 0x1102340c6f10dd6) (w 0x1d541ca84f70ab2 0x201e25c86e50c42 0x1b8443087ef11e1 0x1104372838f0716)) (q (w 0xde41ee86e68fdf 0x1ecc03e869900ba 0x1bb426d84e10982 0x1b841c7849709ee) (w 0x188437284b907be 0x1d243f084f486f3 0x109421386e906f2 0x1b9431087ef0856))) (q (q (w 0x1bc434088070972 0x5142ae43798dd6 0x188626f852d0ab6 0x219a340c5250fe5) (w 0x18844004749891a 0x1144241462186b2 0xa0c0e147e189b2 0x1364228879c8fdf)) (q (w 0x7dc26381e68f3b 0x59c23047f383fe 0x201e050823c9003 0x109c430c52f07a1) (w 0x139c170855c90cf 0x23ae158837889cf 0x139a478c4db0fb5 0x14dc3d344e78a5a)))) (q (q (q (w 0xafc12b48f581c2 0x1846263861091ef 0x23e6009800b0195 0xc0c18088670bdd) (w 0x23ee1b08013002a 0xc0401d852f0ec9 0x19721adc35b0bde 0x1f023b2c2590c1a)) (q (w 0x1f323e0c22f050a 0x22623e6c52702f2 0x55a44cc53f0a5e 0x19e20abc20d041e) (w 0x207a47ec6f10556 0x23fe10f853b0b6a 0x1952136c27504d9 0x64a13ac0a90146))) (q (q (w 0xc020c9c0070022 0x7c08049018462 0x6ac139490381fa 0x136424542318462) (w 0x1340e4427388a2 0x241e02781c8920b 0x1572195c4a90655 0xbfa484c2e109c2)) (q (w 0x242e1de83b9016a 0xc82486c2b905dd 0x8b43e8490f86e2 0x5c40c085d28fa3) (w 0x244e1b884fa9223 0x243248ac1850391 0x12c4291490d85a6 0x70c01081c68963))))))) (q (q (q (q (q (q (w 0xef41b7831e922f 0x6041814919877e 0x148412a491b82e2 0xe1248dc3a51236) (w 0xe162ae855b028a 0xc26184830b0b99 0xf42022c0450391 0xfc17d430b8a42)) (q (w 0xc5424d880485f7 0x1444282846a8b9b 0x15c0108088900b 0x5400985d280af) (w 0x104400a491d8e52 0x178c2a7491f8816 0x248604380508bc7 0x247214ec1db0539))) (q (q (w 0x174a394c7290016 0x4d4098805f0222 0xfc090491d857a 0xca601f83288243) (w 0x1eca301c3730c05 0x1a843db46e58dca 0x1c2629e87088d43 0x2723cec4930f39)) (q (w 0xb0c3c6409d8752 0x1ece26588708f1b 0x20ca3dbc2351189 0x14bc40a48338a6e) (w 0x173629285cc902b 0x1c12438c21f118d 0x14942e44705846a 0x231613e890c8b93)))) (q (q (q (w 0xc22463c5291215 0x87445d42f985f2 0x14f429f86e48613 0x11543db46e58a82) (w 0x149445f84688f6f 0x22c628e88b09177 0x12da37cc1130df1 0x242e0ed84c709b2)) (q (w 0x66c3e9881908f5 0x138427a490d888e 0x173c476845e9247 0x16b42d885e10ae2) (w 0x111c10e819b04c2 0x139c0d648ed82ce 0x120428b84530fb6 0x1592242c52d090a))) (q (q (w 0x1982492c16502b6 0x15409a46618752 0x3de25780f6924f 0x153a494c0cd0da5) (w 0x1df629d885d0efa 0x1df242ec4c508d5 0x24ae15784c102d6 0x63a496c4130dad)) (q (w 0x24b4494492f82a2 0x24c603785f09253 0x192244dc22d1135 0x1abc17b828507ce) (w 0x24a649686d31252 0x1b5a496c4db0ac1 0x1d5436e443f887e 0x187c49ac2f31267))))) (q (q (q (q (w 0xbe436649378da2 0x172c36d810b06b2 0x118422e8365088e 0x1b24260892b07de) (w 0x42e34b86cf0c3a 0xbe621f84250dad 0x22221b2c4c5102d 0x42a17cc36505f2)) (q (w 0x21417c86d902d6 0x73c082813300b6 0xa3414781d1039a 0x167c2d281290ece) (w 0xa7c164821f0ef6 0x24a40a382f30d8e 0xabc04f893700fe 0x42e35786dd0d2e))) (q (q (w 0x148c02d84ab1111 0x15641d587cf09ee 0x109c2ab8553084a 0xbcc36b8775072a) (w 0x226c12586dd028e 0x42c06180c70162 0xbdc49b80731252 0x73e3b387fe8217)) (q (w 0x21409883fd087d 0x24dc494810b026a 0xaa40b588fe8497 0x14a41f386d285f3) (w 0xa0c324819104ae 0x1b6417c86af050a 0x2224008809b06ca 0x1b1c164824b0232)))) (q (q (q (w 0x1b7417b814705e6 0x4c402d8085020a 0x1cc0858927026a 0x16e4948697126e) (w 0x1f3c1fe87750dad 0x1b4409e893500b2 0x26e02d89290c3e 0x26c09980591265)) (q (w 0x24a430f86d105e6 0xb243a7409b80b6 0x92e02c89348217 0x42c14742f9826a) (w 0x167c0948133020a 0x1b4404f877b0496 0xa9c10f829f0c3e 0x24a402d809b0d5e))) (q (q (w 0x187c36882f90d8e 0x1b7202dc92900b6 0x13d202dc05b028e 0x18aa04dc4f906d6) (w 0x16443e410b85b2 0xb5a125c2c30266 0xaf408985450cd2 0x29e053822085af)) (q (w 0xefa17cc3550f55 0xee21d5c317018a 0x180221fc311082e 0xb52300c1fd099e) (w 0x20ba315c00f00b2 0x1c12268c17709a2 0xb5c15e80610c56 0x52315c00f0012)))))) (q (q (q (q (q (w 0x3c00482d7098e 0xaf40eb862b03fa 0x18ac26781fc85af 0xb5e16b82bd03ae) (w 0x18ae0b387f911c5 0x1692364c283116d 0x22c13041cf839e 0xe0c22087228da3)) (q (w 0x59c0dc437f86fe 0x1c1629787ae8707 0x15a2391c1e909a5 0x9c22bcc0310af2) (w 0x14a442042718a6e 0x54e0a981ac8f57 0x5e40c683a50605 0x29e05382428f5f))) (q (q (w 0x1e423e7c2851089 0x170401b47918a52 0x11442a1890a8b83 0xfee1fd8522902f) (w 0xb61dc802d0779 0x92a417c023063d 0xac09a424b86fe 0x183e03081f70c1e)) (q (w 0x4b409a83f70231 0x211615786ac9083 0x21562a0823510a9 0xb5203ec37f00f9) (w 0xdfc3aa42d586fe 0xba61bf82e88eab 0x52239c37f08e5 0xdfc009401586fe)))) (q (q (q (w 0x2e1bf800a8027 0x23ea310c37f0c41 0xdfc47c487d86fe 0x23e61bf891e9137) (w 0xb5a300c37f0c01 0xe8431742d786fe 0x19ea47dc41306ff 0x1e9a3f4c7f50fd2)) (q (w 0x14fc34447f5819e 0x247e26f84829217 0x1f2493c14b0359 0x157c2ae843109c2) (w 0x542b342e985d2 0x137c24984f28acf 0x24ae1c984209253 0xc9c26f84930909))) (q (q (w 0x5400585ea9267 0x137c3ed49358026 0x4c00a82fe926f 0xc6449dc3611273) (w 0x5400b493d8636 0x17ba49fc0130016 0x25060058013002a 0x4d409782b90231)) (q (w 0x226e44d83be9287 0x2c00983010f2d 0x24024a2c41111f2 0xe8421f49018466) (w 0x251e49e846e887f 0x24024a4c53d0d05 0x147c0d38487122e 0x245e15386e6890f))))) (q (q (q (q (w 0x122a4a5c2a70dd1 0x25124a6c4e308a2 0xf9c44f49458816 0x253e3aa8560913f) (w 0x7024a8c42d0abd 0x254e02380ff0056 0x40a4aac04b00f9 0x1a0c49e49578096)) (q (w 0x21f6005887c92b3 0x17522e8c5d10df1 0x17560058013002a 0x156a37cc0130bf9) (w 0x24624adc53f085a 0x257e1df895d8046 0x258618d818b0c29 0xf4a4b1c43100f9))) (q (q (w 0x14fc4a843d38a7a 0x25961c9835892a3 0x1dde292831b0eed 0x259e29e853f0029) (w 0x1be24b4c38b0875 0x199237cc00b002a 0x258c2af405b80b6 0x2ac05b85f48ccb)) (q (w 0x8c629a823092c7 0x8ea4b1c0bb12c5 0x17e2053c925014e 0x4f409645f9816e) (w 0xe44aa48419082 0x6340bc8016924b 0x5c40c0801692ab 0x148448088328303)))) (q (q (q (w 0xc5424b833c9067 0x22e622388b89203 0x29e0538223100d 0xd02111c4091141) (w 0x201e02783150936 0xefa450c16b0485 0x17ea4b5c919005e 0x5e42e245fb831a)) (q (w 0xa418f496d831a 0x17ee0bc85fa92df 0xc2a054c0a90ec5 0x6342f5430b8a2a) (w 0x66c441497182f2 0x44414e80129107 0x37c1ab4237846e 0xe6c1ce80d692e7))) (q (q (w 0xe7646988e88737 0x952469c5291235 0x135a48dc22f015a 0x1ebc1df4975817e) (w 0x25de18a884b0f5f 0x1ebe18a87af0eb5 0x25e605e818d049d 0xf524bdc22f0b7d)) (q (w 0x13ea072c3a901ca 0x5e42c8497d899a 0x9be29a826e8b23 0x25b2445c4471115) (w 0xc8c416496d8306 0x25fe28884b6905b 0x17e24c0c4b90ffd 0x241403e45f98156))))))))) (q (q (q (q (q (q (q (q (w 0x68c0e14905893a 0x4a4c1c49d120a 0x105411bc2370a86 0x151423c4985881a) (w 0x4444c2813088f3 0x4c0058566930b 0x261e1b4841e8acf 0x25ba0a9c20b02a5)) (q (w 0x14b44a6420b86e6 0xf4e29683d2929b 0x16424adc52f12b5 0x14dc07245918a4e) (w 0x17e605c85f881cb 0x8da268c44f09a1 0xa9c3be4237857a 0x121e28a84868efb))) (q (q (w 0x23fa4b7c2bd1309 0xb5c48e48ff8552 0xba629882e8923b 0x13423d7c5250f5d) (w 0x249419f44d18a4a 0x2c00a888c930b 0x262e2db828e9313 0x1edc25b82110361)) (q (w 0x1bf43e441b183c6 0xbc17f47b78efe 0x1fae24e87ea931b 0x126c3ef89751185) (w 0x113442e449b862a 0x25d6105813490bb 0x231a4c7c51311a9 0x31400b4991805a)))) (q (q (q (w 0x31409a49938166 0x32405a8016818b 0x265e2658468932b 0x1e424ccc93d127e) (w 0x150c34142bb8576 0x130c25e88509337 0xaee11582ba897b 0x230a261c7990485)) (q (w 0x21c0288021003e 0x14618a8341067a 0xb41dc83111275 0x3400285fc805b) (w 0x8840ae881e8bfb 0x237c3bd42218aca 0x150c14e4565843e 0x1bec31885ca853b))) (q (q (w 0x230e293831c8b97 0x13da3d6c3fd0f59 0x1c7c2e545518aa2 0xd8400989888b97) (w 0x132c24b84f291bf 0x72404384f89277 0x11024c4c1830932 0x1ae24cec38f084e)) (q (w 0x10bc2af499f8a7a 0x159629d8564885f 0x1b1e10e821f0d8d 0xf52418c3931061) (w 0x9da4d0c3a7085a 0x68e29881a305ce 0x1de63bc805900f9 0x2c606180b10ba5))))) (q (q (q (q (w 0x24f2061c5590ee9 0x103c49f49a3885a 0x24f44cb49a5882e 0x130e26185ec932f) (w 0x14bc453894510c5 0x24c418749a7884e 0x103c46f493186fa 0x10fc1d0899b06fe)) (q (w 0xe941d181189353 0x239e29e88e69357 0x1d6c0bc818d0601 0x20f64b3883c935b) (w 0x14fc29e80130231 0x26c641e8190935f 0x26ce0c681790605 0x25f24dac0230391))) (q (q (w 0xd7c269497d8932 0x14b448f49b786a6 0xe0a4dcc495123f 0x8340f249bb8102) (w 0x78c14b41e58522 0xa460ed81fc83c7 0xb643aa80551081 0xa8c11d4007800e)) (q (w 0x203202ac21f02d6 0x165c40f42a38a7e 0x165e0b0821d0336 0xe841d283170e05) (w 0x1caa406c3bd0776 0x8c08143e187c2 0x1f8e11687e29083 0x117a120c7d70481)))) (q (q (q (w 0x111c48688230662 0x16943b3857102ce 0x15d413043318fa6 0x109c45345038a06) (w 0x111c0cd85028faf 0xbfc18183b88a07 0xd8400a800b0026 0x147422a802c9047)) (q (w 0x22f629e88bc805b 0x243618b83111271 0x213249cc6c70475 0x204498484d8a0a) (w 0x14f4258855c937b 0x6fe0df833c8963 0x30e3aa80c30b79 0x98412e813901ad))) (q (q (w 0x246442083be84bb 0x178e26085e29083 0x22e24dfc369072d 0x36c1eb45e38bc6) (w 0x121c13749c18752 0x614022426f892a 0xa41b98320808b 0x4fe1fe813e8643)) (q (w 0x20a207ac0f507ad 0x226a1b9c5e10c0e 0x121e20883fd8816 0x20a629f853d1269) (w 0x31244dc2bd0265 0x2cc4b740c580be 0x104c16b80c50bd6 0xa9c35586770dde)))))) (q (q (q (q (q (w 0x2ce15082af0562 0xef41df840b1279 0x93a33bc949018b 0x14bc2ae424f8192) (w 0x25261f187388ddf 0x1d1c4ce83e90e2d 0x7942b049499292 0x131426d84b70fce)) (q (w 0x19dc06285110a1e 0x5e40c683a5118e 0x18ec2e4824512e2 0x24d2062c2f7057e) (w 0x1dd426584c5084a 0xbd431d87550186 0x23e426284708187 0x17ac22780c3076e))) (q (q (w 0x31412680c9016a 0x1d5417a40c385ee 0x1cfa062c441072a 0x16ac08141e59292) (w 0x1564492864d110a 0x10ac17a82e10eaa 0x107a2d5c7b9018a 0x13e4442849f0186)) (q (w 0x15641ca87890b5e 0x31421282f50eaa 0x79432e873f0b56 0x18ec17b82c1057e) (w 0xf7439840c38e8e 0x30e061852903cb 0x1ce43a384270189 0x30e31d873f0186)))) (q (q (q (w 0x30c14289490cb9 0x3161c789008187 0x15822d5c22b0215 0x42e08582d9096a) (w 0x1a02061c0c30e7d 0x44c09845eb892e 0x19de1d083bc8cbb 0x20c23bac0471229)) (q (w 0x1d424e84f90656 0x1d54332432b8726 0x15bc3c546658a5e 0xa9c11d45018a02) (w 0xe7c41448f9843e 0x1304280439f8e7e 0x2456215843c8a03 0x252626284db09e9))) (q (q (w 0x1d1c46688d1126a 0xf7c38b496f8e7e 0xf74398896f092e 0x1cfc4d3874692df) (w 0x334431874692e3 0x1cc439f80c30d86 0x25bc39c897192e2 0x10043dc871692df)) (q (w 0x1b6c424856f07be 0x234449a84db0fb6 0x13043a3839f119a 0x30c361816b0166) (w 0x1ce40f287430e7e 0x2422059c96f12e2 0x136c26381d512fe 0x109403e89351052))))) (q (q (q (q (w 0x10f448a87890716 0x1aac39f863b0886 0x253a0f2c7470166 0x136c26387e70b7a) (w 0x1cc42058411126a 0x18ec3a381e5019a 0x1aac39f80c30d86 0xb7c43d40b38166)) (q (w 0xec00686370ba6 0x30e30f800f000a 0x9fc13682df0c7d 0xe401d810083cb) (w 0xf401d81e4873f 0x1400680c30e06 0x1c0a061c61f001e 0xa1407c41e5873e))) (q (q (w 0xec30d85f9073f 0x4022dec039001e 0xee01c803b050a 0xa0c2fe80d30c2d) (w 0x34e061800f050a 0xa8a2fcc49909f5 0xd82151c52d09be 0x342e988cf1196)) (q (w 0x46230fc00f000a 0xb0c179813105b2 0x250a31dc077001a 0x342e9863b00ca) (w 0x1dc038800f000a 0x19630f835f06aa 0x258c3dc83e50c4d 0x1c0a032c065001e)))) (q (q (q (w 0x174c032861f8e0a 0xfc0078005001a 0x18ca032c0c304b6 0x1314279463b87be) (w 0x16f41f385fc8c7f 0x19420985f5019a 0x5c0078005001a 0x1960078005001a)) (q (w 0x8743c1816b039d 0x1db406981e48b7b 0x3c002800d0bbe 0x1efc30b40d38c66) (w 0xe43ff888b02b2 0xacc2de861b007a 0x3400780650bb6 0x45a01cc0c3000a))) (q (q (w 0x86c11285a905b2 0x30c03c807700e2 0x3c002800d0ba6 0x16f430d803901a6) (w 0x12bc05988150c72 0xd7c4a684db098a 0x174c061803f007a 0x176c15984b90c6e)) (q (w 0x14006800f00ca 0xf61ef86268073 0x30c12d803f0c3d 0x3c002800d0ba6) (w 0x218c31d403f8c6e 0x18dc2e987b90c4e 0x196002800d001e 0x188a038c2c905e1))))))) (q (q (q (q (q (q (w 0xd6a03bc22b056a 0x102c1f885f507ba 0x18dc00780050ba6 0x186203cc00d00ca) (w 0x174c29e84c70072 0xe60078005001a 0xe427b838f0079 0x14f426d88150c66)) (q (w 0x3c002800d0ba6 0xec01f40398c6e 0x10442fa80cd0c36 0x19403c803906c2) (w 0x3c002800d0c6e 0xb642a086ee800b 0x3e24680b2801b 0x48201cc74d0165))) (q (q (w 0x11d40d7403b88ea 0xfe23a8328807b 0x2ca032c44b0165 0x11d421b407988a2) (w 0x34e23a84568187 0x2ca090c4df0165 0x120c05941af8902 0xca624580b283cb)) (q (w 0xcb20d9c4750365 0x124c059432d88ea 0xd8624780b286b7 0x127a21bc5350165) (w 0x1254059444b88ea 0x115e29980b288a3 0x2ca240c52d0165 0x114c05941a7834e)))) (q (q (q (w 0x120e26c80b288a7 0x2ca245c4e30165 0x6ac0594327864e 0x11fe23f80b28357) (w 0x2ca0d2c1a50165 0x1d6c05941a98352 0xd661ac80b2891b 0x2ca247c7090165)) (q (w 0xf640594493914a 0x125645580b287b3 0x2ca24fc7490165 0x1e7405944d98fc2) (w 0x138e31080b289bf 0x2ca296c4750ec9 0x9cc05944e789ce 0xf6e1ed80b284e7))) (q (q (w 0x2ca299c8170165 0x21540594485890a 0x16a649b80b28a6b 0x2ca2edc9330165) (w 0x1f9405945fd9252 0xf4e1e980b28c2f 0x2ca30cc9650165 0x8c405944918922)) (q (w 0x186e3d780b28463 0x2ca0d8c4750361 0x247c059461f901e 0x188e47380b28c43) (w 0x2ca313c9b90165 0x9bc0594633935a 0xcae23a832a84df 0x1582059c2a30165))))) (q (q (q (q (w 0x1c0a151c4e105c2 0xc0c180801710ce 0x15c03e4475800a 0x43c30781ff03a6) (w 0xaf41b4837500be 0x9fc4814057800a 0x1f215ec83301c2 0x1426b407d800a)) (q (w 0xb5600282d489af 0x11ca31bc0050ea9 0x1434d4473800a 0xc0e00283028c73) (w 0x1f621aec00506b9 0x14182463b800a 0xbfe00282fe860b 0x2232334c0050cd1))) (q (q (w 0x142e4469b800a 0x1aae00288da8b93 0x231a271c00509c5 0x1412546c3800a) (w 0xba600282e88497 0x234a2e8c0050ba1 0x144bb46db800a 0x186e002861a8e0b)) (q (w 0x2642384c0051305 0x144824717800a 0x126e002849a8e63 0x1a39cc0050ef1) (w 0x144c64007800a 0x1d0e002890c8e7f 0x19923a3c0051365 0x14a43e74005800a)))) (q (q (q (w 0xe8422b85228ccb 0x81404085788e93 0x1f2409c88250706 0x15e60cd821d04c2) (w 0x32a3a6c0c10ced 0x1e9a0c9c1930056 0x37413647558076 0x1d6e31b855e81bb)) (q (w 0x15e23b2c49710d5 0x167c3b687bb061a 0xc362d287670ae2 0xbd2156c2ad1141) (w 0x124239477988e6 0x124080479d84de 0xa6616a82988f5f 0x1ee6074814105e5))) (q (q (w 0x8ea3dfc2d71325 0x11da152c21f054a 0x23cc23047cf8646 0x18dc217807c8fb3) (w 0x5c0c0824e885f 0x4842ad41818b66 0x18cc05a861a8fc3 0x8b411780168c67)) (q (w 0x94612889948fcb 0x8f400e808b0441 0x432045c2af1272 0xa3c0e8808f0446) (w 0x22c2cf8129051a 0x18d414d85690b1e 0x14ec15787210dfe 0x26c269410d8dd6)))))) (q (q (q (q (q (w 0x124403c822187b2 0x120431384510242 0x6540cb819d0d1e 0x22c1f785b4832f) (w 0x1bfc31a8569021a 0x1bac29d82af0e42 0x1a3c02487bc8117 0x196447f815902c2)) (q (w 0x65c04580d1026e 0x1a9c12f87d5032a 0x1bac3a0821d04b6 0x20c0e4408b80fe) (w 0x19d4098812f05da 0x27c08e81050932 0xa3c0ac873d0d1e 0x24e43c1878b047a))) (q (q (w 0x22c2d687530b6e 0x1a9c15782c90802 0x14ec31b821d04b6 0x22e3a082d90dd6) (w 0x126442e87cb127d 0xd8c202872d0a4a 0x15ac20083ef10a2 0x7b40e8808d0a9e)) (q (w 0x18d429d828d051e 0x181c2db87210dfe 0x5a40ac87830e7a 0x1e2c347881f02ba) (w 0x16b43a9823d013e 0x23635382af043a 0x1572068c6770e95 0xbd2086c4810242)))) (q (q (q (w 0xa240e4804905aa 0x24f420b83ba823b 0x103c32e412f927e 0x1264292885d025e) (w 0x4bc052872c825f 0x196405186750572 0x8f424c811d013e 0x207c0ac87830e7a)) (q (w 0x16b43a9878b0d1e 0x1bac10e86a7055e 0x194310408d811a 0x14643ec40a5801e) (w 0x157408ec72d0a0e 0x15bc04583af0802 0x29439e84c108c2 0x1d9c3a084810242))) (q (q (w 0x58438682590b4a 0x87435382af0d1e 0x22e04687d5032a 0x1e142d2876708b9) (w 0x1cf422284c102d6 0x1d0410e80a50c4e 0xa2442c40a5832a 0x24fc45e807c825f)) (q (w 0xf541c486370862 0xdfc1d084211256 0x1c0440989a10e5a 0x1e9c3964137825e) (w 0x4dc435874b0076 0x1d0209bc0cf0e82 0x5a63a5815d8a5e 0x5a4097815d0e01))))) (q (q (q (q (w 0x16f209bc499026e 0x24fa0aec2af0982 0x22f427081978136 0x1cf40ca8136833b) (w 0x1f5404580a502ba 0x1a9c10e808d04be 0x23622783048117 0x141c28c83b90e59)) (q (w 0x43418383af0802 0x13040ae84610a02 0x1d042d2876702c2 0x982052c2af0e1a) (w 0x1d2c0b4872d0fea 0x125c3b2819b0076 0x874052873d001e 0xabc386859f0eda))) (q (q (w 0x1d2c0b48754826f 0xd041e2803e82d3 0x5a4197831507d6 0x412e41d18e5a) (w 0x7441f283dd0062 0xa6c2bb85d70b12 0x33c09c80f10af6 0x98410b82150082)) (q (w 0x18d40cd85970372 0x1db40b0821d0e42 0x1c342d285710b3e 0x22a43a04001855e) (w 0x4dc00083dd07ca 0x14d43a040318592 0xac3be818f0dd6 0x18bc1df8401013e)))) (q (q (q (w 0x12e4262893f0746 0xc5424685eb0f66 0x1940b081b50472 0x149416481370002) (w 0x1a9c04580310e5a 0xf4c4ad899881e3 0x3c43a587410242 0x194018872d0a4a)) (q (w 0x22c16481370002 0x29439e40018d4e 0x1a9c04582c90002 0xebc08e810c8003) (w 0x11842b787410802 0x882018c5a50ece 0x11443a0812107a6 0x22c164873d02ba))) (q (q (w 0x296000868f0d4e 0x4341e9853f032d 0x1d0424c80f18242 0xb24000868f014a) (w 0x2bc1df411d8116 0x61401f863b0742 0x13c24d880702e6 0x24fa09bc3150a4a)) (q (w 0x24ac00283890a7a 0x14bc3a8819d0842 0x126404582c90e82 0xdfc000868f014a) (w 0x1a3c24c81370e02 0x476052811d0002 0xb2408e881d0d95 0x476000868f0116)))))))) (q (q (q (q (q (q (q (w 0x4de1b783690689 0xb243a0852f12a1 0x136c29e86ee832f 0x65c49f819d8e82) (w 0x4020e8c2c90626 0x61400b828901b6 0x24fc26283ed02e6 0x13c24c83450712)) (q (w 0x204c43581d1032e 0x22c08e872d09d2 0x6000868f014a 0x1962045c4cb1071) (w 0x11cc13740a5903a 0x4760d3827d064a 0x28c0c2c1470ce9 0xabc41382430dd6))) (q (q (w 0x99c0e2419782c2 0x32c073801f0e12 0x24fc1f880e507aa 0xfb428b84cb1352) (w 0x1bac0ac899b0fbe 0x8f43bd82430436 0xdfc29283bf013e 0xe8429b8239062a)) (q (w 0x231433a40e7893a 0x15412186eb0146 0xabc073873d02d6 0x1ffc08e40558cb2) (w 0x24aa073c4c102d6 0x1bac17482e50ea2 0x14dc2a7877d0a72 0x4da08ec4010e82)))) (q (q (q (w 0x10c449f807d009a 0x24c07289a10346 0x237428f815108ea 0x14dc2f583ed0b9a) (w 0xc541df837f093a 0x1c041d085250d96 0x1baa09bc8130e5a 0x24fc29d875105b2)) (q (w 0x12e426284cb0a9e 0xdfc2008741026e 0x14dc15780e70e7a 0x1d7430585a50ece) (w 0x1b2c409872d00aa 0x73c2ed40558e02 0x1cf42608741032e 0x24ba073c68f02c2))) (q (q (w 0x12e42f583ed11ba 0x90c3ae860b023a 0xdfc29283bf013e 0x5840738497062a) (w 0x1cb41d080550d1e 0x8e440987010d96 0x436b86a7055e 0x194c36b40558cb2)) (q (w 0x63a080550002 0x1afc13d886d0e81 0x1d3439640558002 0x1072073c401080e) (w 0x614375411d86de 0x1d0435382a90566 0xa1416082f6826f 0x65e00086bf030b))))) (q (q (q (q (w 0x19841ff82d90ff9 0x14fc21683a70abe 0x14bc4a4808b127e 0x1d941f2871309d2) (w 0x22e3a0872d0836 0xc543f2809d0e95 0xefc3bb83f712aa 0xe8c29383bd0b92)) (q (w 0x1e5408e83be813b 0x2742e48955074a 0x149c0cb82850116 0x1baa045c0010d7e) (w 0xb2416c8259044a 0x3fc1128878813b 0x6e415a80410dd6 0x2742f2859905e2))) (q (q (w 0x1b5c3a0819b1172 0x435f828500aa 0x1a3c045873d02c6 0xd6c17d40ff8d4e) (w 0xdcc310832901ce 0x6e40c885950296 0x33c1cf80410042 0x58c260813704c2)) (q (w 0x1a9c347808b0e7a 0x95428b81210902 0x65c33a82850a36 0x150437582250a0e) (w 0x435f80ff021a 0x39e02a86d70e82 0x1c4c1f2896b0e59 0x39c0ca862106b6)))) (q (q (q (w 0x146c283851904aa 0x22c142810d0a2e 0x435f874101fe 0x97c06780fc81cf) (w 0xb2416c86eb044a 0x15436b874101ce 0x39e00086bf050a 0x101c18383bb0e59)) (q (w 0x17841b984610802 0x13040b180e70b5a 0x65c33a808b0e7a 0x22e09b86a70d1e) (w 0x40a073c2b505ed 0x3c427c8637010e 0xbd2078c4510242 0x47623680ff8c6e))) (q (q (w 0x1afc3a0808b050e 0x21ac396408b8002 0x435f808b0182 0xa1c02787ea8323) (w 0x135429c855c832f 0x176c3b8809d0bc6 0xdcc39a85ad0a5e 0x65c347816307ba)) (q (w 0x4dc3a080550dae 0x101c05e80ad002e 0x30439680b90cea 0x130400086bf0116) (w 0x13a202ac1910d4e 0x1ecc42e80151132 0x3043f28741092e 0x1cf422789550a4e)))))) (q (q (q (q (q (w 0x2f4056801700aa 0x21ac00086bf0116 0x1afc04580c10e5a 0x100440640558002) (w 0xb043d5408b8d96 0x30c24a40ad8506 0x1d0c3f285a31132 0xbe41df8315062e)) (q (w 0xf8c40683a10a5e 0x1d0438086cb07d2 0x14a402a8659132a 0x2e608d80010d7e) (w 0x2f612a82ed04ad 0xc443a1883d0ea2 0x14a41de83bf05f2 0x1e0407440c3845a))) (q (q (w 0xb4039842d1342 0x259c4848523000a 0xe8400883b70622 0xb8c074402d8a5e) (w 0x14bc3a889a105be 0x13dc2ac83d4826f 0x14bc16f82e301d2 0x12742f1868e81d3)) (q (w 0x1dc37584fb0a76 0x46c00086bf0f5a 0x6462fe86a70566 0x181c1e885e90f9d) (w 0x157c26a85390a9e 0x111c07481910ac2 0x10741c483750bfa 0xb41dc8401026e)))) (q (q (q (w 0x1b2c1d0852f0186 0x46c29480550e02 0x8b400886a70566 0x30e00086bf0172) (w 0x8b40b8828304a9 0xe841d1838481d3 0xdc427b41378a32 0x30c39e419186ce)) (q (w 0x125c3ef40c38e82 0x5e422781978d96 0x435f80c30172 0x15436540b980aa) (w 0x16444ca83be8187 0x30c18a84971162 0x130439e84b90a52 0x435f80b90d4e))) (q (q (w 0x1e4428f81968173 0x2e433a82c100aa 0xefa061c0010d7e 0x435f80c70a52) (w 0x65c18a86ca832f 0x19d40618955074a 0x15400086bf0172 0x1f9405689b08187)) (q (w 0x10fc1d0852f0756 0x1d041f487130e02 0x196405c86750a52 0x435f80c300aa) (w 0xaa404585e2815b 0x8b4375868f0a76 0x2b43c882bb10a6 0x19d416080c70a52))))) (q (q (q (q (w 0x15400086bf0172 0x22e35380c30e7a 0x1f943a080070219 0xb0406387910a36) (w 0x435f80b90cea 0x1cfc1df40078116 0x2b62948521045a 0xbc17f81911079)) (q (w 0x4dc31189a50782 0x22c29484810242 0x30c003876b015a 0x1afc05c8675018e) (w 0x602003c7410002 0xb04003828301d2 0x14a405c8675018e 0x1cb2000c0010d7e))) (q (q (w 0x15432c800107ce 0x1e21687408003 0x241a02ac0650bd5 0xb0c43f408b893a) (w 0x18dc3a040ad8002 0x30e0fb80b980b2 0xb0c141817b05de 0x3bc12f41818002)) (q (w 0x16e43ae87a10ef6 0xa0c35f82a7051a 0x2b432c81cb05ee 0x224436b82250a76) (w 0x3be16480010586 0x3bc00082c30185 0x2e605c80008187 0x1ffc49f800707b5)))) (q (q (q (w 0x7f425c84cf098e 0x1cf41f487130172 0x33c2d2876702fe 0x183439a83a904be) (w 0x56447c859f0eda 0xb2407781810d7e 0xb0c44886d7044a 0x5bc00b80ad0cb2)) (q (w 0xbcc00080c302fa 0x1d02003c0010586 0x1e00386eb028e 0x2b600084190e81) (w 0x71205cc53f085d 0x21404381fb0bba 0x136c49f80b90187 0x248c27a880506ce))) (q (q (w 0x133424c875712fa 0x1d04056800102fe 0x19641c486b281df 0x18dc05c881d127e) (w 0x13d427d84db0186 0x1d0405680011246 0x2961f480a48187 0x1dca0c0c36d072d)) (q (w 0x18dc0524191857e 0x30c24e87130e82 0x173c2fb84f6814b 0x1f540fd85b1010a) (w 0xb240e08195065a 0x1e9440e80490dae 0x1d041f486590512 0x1cf422884470002))))))) (q (q (q (q (q (q (w 0x30c24e871301de 0x1b2435f40a5814a 0x1d2a052c001014a 0x1d04052852f1062) (w 0x1c02061c74101fe 0x29429780c30512 0x242400240a58e82 0x10043968701109a)) (q (w 0x116c2a787c5060e 0x16943ae87670c16 0xaac29d865910e2 0x18dc08684470972) (w 0x131c267893f0a7e 0x1afc40e80c38002 0x1c33a86370322 0x3bc39e80ad0dd6))) (q (q (w 0x3fe3a08001014a 0x7d40e484f10111 0x19620c8c2f70092 0x1cc4389819107d2) (w 0x1cc03a80a50002 0x111c44a407381fe 0xe4c30c84f9038a 0x1c4c3b7849d009a)) (q (w 0x196443883e90b3e 0x1cc14182890d7e 0x1bac003867501fe 0x3bc39e8741015a) (w 0x20c44c0861880e7 0x24fc29789a080eb 0x136c1c4870101c6 0x248c27a84fb00fa)))) (q (q (q (w 0x1c4c24e80750186 0x1c33a865907d2 0x5c077873d0e82 0x16943b3816f02fa) (w 0x40bd86bf11f2 0x2b4375807302b2 0xf6449181b2800f 0x1d63d2849d025e)) (q (w 0x2704057803b01e1 0x21ac3a5872d0a5e 0xa2417b81f300ea 0x5bc0be8017000e) (w 0x1e3a0800100e6 0x1d0201cc79d0071 0x268449f40738ca6 0x1c4c3c78389019e))) (q (q (w 0x13ec1f2819b09aa 0x1d941ec894909ea 0x14bc003868f099a 0xc342ed40758002) (w 0x1cf40b3886b07ca 0x1a3c390863500ea 0x1dbc3b680ed000e 0xf7439a87410b3e)) (q (w 0xac403986d70152 0x60203ac72d1026 0xa1417b4085810a 0x30e00082bf014b) (w 0x1afc1f380e38cb2 0x1cb203ac72d00ea 0xa9c4c540ef9026 0x1bac2d681050a76))))) (q (q (q (q (w 0x51c164809d0496 0x7a445a82f3019a 0x874003868f0002 0x1d0433a86530dae) (w 0x3c607780750e5a 0x3c435f82c50149 0x3bc03a800103d2 0x3fe0c2867481e3)) (q (w 0x2ac4d7813f0ab5 0x18dc125885b0dbe 0x4840a382f305c6 0x1afc3a080cd0902) (w 0x40f488b501fe 0x3bc03a86750e5a 0xadc17b407581e2 0x7a445a82f681df))) (q (q (w 0x141444940f18002 0x1dbc1df86130e82 0x9042cf83070eda 0x3c415880a30efe) (w 0xf8c14587350742 0x1d411c8167043a 0x1b5c22380070d1e 0x34c44c40f18cb2)) (q (w 0xefc1b782f9083a 0x5c1d285290d86 0x34e03a8001030e 0x26943b6809d0961) (w 0x5d422f80d30bbe 0x1d0429788f702b2 0xef418383170fca 0x1a3c0008529077e)))) (q (q (q (w 0x1c041d08447000e 0x34e03a873d0dae 0x1cf406980f10d7d 0x3c628288ee81a7) (w 0x1042f685990705 0x157426a80fb1106 0x66c04e8261019e 0x3c410e80070d1e)) (q (w 0x23e437e80750c26 0x1a3c0b384190dd6 0x15e204ec001000e 0x16643ee83830036) (w 0x177c2f2876d0f32 0x1d0404e830708be 0x111c390863502ce 0x1c347819b065e))) (q (q (w 0x30c35f409d81da 0x1cf436b80d3013a 0x41698786813b 0x19d4051811e8187) (w 0x135403f89a50332 0xb7c3ed82e9033a 0x152c3a083bb0c26 0x15cc3b3845f060e)) (q (w 0x16941f187010ede 0x23e4315859f0b4e 0x1c8431a8167043e 0x111c003868f00ea) (w 0x196406186eb065e 0xafc12940d380e6 0x3fe29482790452 0x19d437582d30e9d)))))) (q (q (q (q (q (w 0x1afc06982b1054e 0x1d4000809d01fe 0x1efc375409d8e7a 0x415882a70cea) (w 0x1d3c33a40d380ea 0x2406540ff8002 0x20b41eb41058022 0x14dc049809704ee)) (q (w 0xa3410082d0812f 0x170c0e581e70b76 0x64012804303f6 0x64c08280970196) (w 0x67407f811b023e 0x12fc2a5874105be 0x9041cc87010972 0x4a43b785730c56))) (q (q (w 0x169c29d821f0aca 0x30c12186eb0b3e 0xeb435f816701a6 0x111c003868f00ea) (w 0x27404f873d065e 0x6632c825b0002 0x14a413c82bf04a1 0x62012c0750002)) (q (w 0x6604e802500e6 0x220c0dc81391379 0x1db43b7857104c2 0x167c2d284bb040a) (w 0x1f4c315823f0f6e 0x18d40b3821d01a6 0x1c347819b013e 0x24fc2678834804b)))) (q (q (q (w 0x14bc01689a111d2 0x5d430887b90e82 0x265405a87010fca 0x14a415f80c10192) (w 0x6436b80250d7e 0x27439e80750002 0x1cd407086588033 0x1d41ef83e902d2)) (q (w 0xfa407140258e26 0x23b2016c0190e26 0x940b486d7019e 0x1c4c003868f00ea) (w 0x1cf400c802d0d7e 0x9618a84d68033 0x17ac3ab818b0e02 0x42668497062a))) (q (q (w 0x641e2874b00ea 0x1ed43fd8638805b 0x36c05785150a5e 0x24f2021c3a11382) (w 0x1c744ad896710e6 0x1ce26881770a4a 0x1cc3cb84db1345 0x1334292871d0a5e)) (q (w 0x5c3a0844f02ee 0x6400087770086 0x1d401687350742 0xcbc021c6cb0076) (w 0x34c261847a80e7 0x111435f8159013e 0x17ac0c487571176 0x1cc3898497062a))))) (q (w 0x6400084cd00ea 0x22ec00f802480e7 0xc542f5834100a2 0x13340218097892e) (w 0x1cc19180750002 0x21c0070032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835180),(1,421964425521693604898524719820097372340228),(2,1148555358362779792),(3,1835177),(5,128657491853445),(6,140203706212539),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,123156175143044),(12,15302656103),(18,8449631219985866236036),(22,15033229399),(24,765114651134512621972699447332),(27,179226167279687),(28,828762948092764262),(29,13423403111),(30,819747502366670951),(31,14362927207),(33,15033229350),(34,8560320675682312134789),(40,70126147105811485945036952),(41,900812294115631236),(42,1062975420436652134),(43,66800715541046731430125701),(45,103366307266588),(50,15369789542),(55,14942214005766452543494),(56,12617973823),(58,1835220),(59,140200283381914),(60,15772442726),(62,11678236816),(66,123159329702029),(69,905324691513966745),(70,125909316288644),(74,121506639339669),(75,8707894644217055068328),(76,117659959255191),(77,15973810381),(82,12617949337),(83,983017480915942727563469889542),(84,11363577188362450542621),(86,1835195),(88,1144013822027341973),(89,140202833829990),(92,1148553159607959696),(94,9002871395016837988500),(98,1031448024021803206),(102,14831755317),(104,9003020035247367061652),(105,123155302031413),(107,10256777031044749778962),(110,7010591510957521100953),(114,122060220588179),(115,12550865077),(116,1098977826223448212),(117,963870386419851410),(119,12550865069),(120,135803981824148),(122,74356870952116175166972053),(123,8744815141316982169778),(133,9408897945562712072370),(134,140204511314022),(139,619035913110464153747476168850),(142,1148519071391883412),(144,17114718310),(145,1860053722890649650),(148,3383611),(155,9408947493957122302163),(157,1396148323769245737),(159,122608030015634),(163,17114292381),(169,100067035119783),(170,75566940623001156505100451),(171,8338788606713825362083),(174,463926290647785517),(204,487302628405056773691409991461559163027462),(210,96218610196582),(212,96218475946086),(213,100616522457190),(214,819750800968704162),(215,9076870068534930620518),(216,41543162098845212495303009005561208935),(217,819750800901554279),(223,7674750867053080944809),(241,75566534551416262752616611),(242,9076870068534930358374),(261,125357748953229),(280,828762947690086502),(283,8043699253277296402579),(295,7859159753297432445061),(300,11437445230550093021225),(305,18740379562070184911093768),(310,855785096552431766),(312,7932955736791659724953),(313,1108014714238320742),(314,954846687443263509),(328,8707921652069984215180),(330,855787295844155546),(332,9224218816401005297808),(334,8670816494189718904986),(335,102266796204086),(337,17114579119),(338,1387141124380196893),(342,11363649242107526488084),(350,118209782374553),(359,23576378033472625478598662),(362,12819325072),(363,102815948365981),(381,14362935495),(382,15052948535398095282194),(383,108312768168068),(384,109412279795844),(385,116009349562500),(386,124805442584708),(388,31132053712092665978626056),(389,122060220711091),(391,201218077835310),(398,604184865318429938479321612420),(399,1026932878649892996),(400,125358554259597),(403,118210990497894),(404,9076870065234516426854),(405,1144024817613283431),(408,31133566426172603503026196),(423,14942340130748496445506),(424,17046896725),(427,122060220711062),(428,140201692831846),(429,15638012006),(430,129203489095812),(432,128108474212454),(434,140203505000656),(441,15385071001765033771044),(444,12482740282),(447,1031445275377049801),(448,89070240825423),(449,10920927384338228887560),(461,10256772556582583205911),(462,604183656060519391477901131976),(477,120960574849172),(481,7859195782094451409044),(489,140203504681062),(492,140203572133990),(496,963886874127573017),(509,74357940935343790536409266),(510,332154474597802043831574482511605695479960),(524,17114292397),(528,1044956624216260809),(537,1144036915530088606),(538,1144037465621479582),(539,16577388646),(549,1049464070926041191),(552,15637749862),(553,15235047526),(555,16577650790),(566,828755250437587089),(569,12819292304),(572,8080529691580627656851),(575,128106460668006),(576,17114783846),(577,16040943718),(578,9408911461859823255654),(579,40546200512427007303658990048097042584),(580,1396149973036736534),(581,140203773485158),(582,1031441426146426982),(583,1148547663123529830),(585,1071967224515027046),(591,140203102093414),(594,15237560105068705497138),(606,15053034105989635784749),(619,8449631219985530691716),(620,1108014716520022118),(623,129207046316134),(625,1148555357423255654),(627,140204511191142),(640,30528771416424066939428900),(641,302088503152099492075334344726),(662,767568767338502252786396577833),(665,129205167038566),(680,1148555909528281296),(688,140203706269886),(689,1044956623343788230),(690,441397847418904596),(691,1053962173263970376),(692,14610172612439680614406),(693,15089733908562725355524),(694,15089787958356128956422),(695,11400574281843770621988),(696,3481897),(698,3547447),(700,28319894873788744829501001505161031357174101622788),(702,14462598659850004201478),(703,14499546213186808733714),(704,14362542165),(705,1878068121400131634),(706,109961364021272),(707,3252503),(709,3350807),(710,3514649),(712,1062977070777671843),(715,3800277006303952740393),(716,3547433),(718,1819481190579929104),(720,968375087236587656),(721,1108007019066613958),(724,140204511256678),(725,1148521271623327914),(727,547232368295934573402723131537),(729,959370087072440467),(731,3416379),(735,774708206148550700),(736,218258830065735),(738,756693807639068712),(739,3285319),(740,8449568153646822359188),(741,529870376669163829950157144080),(743,3481959),(744,549711573879821040705686708372),(745,139648849559684),(746,1053967671761666148),(752,3416421),(753,36876037982439517922369577),(755,1540159),(757,1062975421309165769),(759,963859390498111574),(762,954852191243370580),(764,129757741711529),(765,8449428540408032542774),(766,1148547661311844454),(767,117659958681654),(768,65893393955512056905269388),(769,108312365498509),(771,3416445),(772,1053962173800874068),(775,7564011842070027411589),(778,8707894651364685938852),(779,9003074085041038983270),(780,140201222611046),(781,8449568162992671064166),(783,1108014716520284262),(788,936841640957542533),(789,32644797613770723155132457),(791,1031445275242807497),(793,8449568162993879294054),(795,17114325136),(796,999917328870736022),(799,1071985919501574352),(806,110511187435660),(809,17114259609),(816,1108007568553484435),(818,959370086871089305),(819,15973613677),(820,120409074065540),(823,1277980),(827,1098999269787607188),(832,8707908163813708046537),(833,75566940582470409327886514),(836,1053962173263708200),(845,75566940622974765004636292),(848,1053962173263740972),(853,1058471818124632210),(860,1053962173263806516),(867,102266795630643),(869,15034024088),(872,11437229051169768382483),(877,7859263336088862007444),(879,130855642439825),(882,140204578537530),(887,1148555359906619582),(890,14362935448),(891,17047290008),(892,1053962173263577112),(897,963859390900879492),(898,73752924564655372798173332),(907,9003002017000365400226),(913,1067481769849749549),(916,139653681987788),(920,7416419875631530279070),(924,584378427639960482473712009373),(927,108312969625746),(929,1053962173867958469),(931,1031440325292630162),(932,75566866754954021261688934),(933,15034138824),(935,12752101533),(936,1148553159742546110),(937,3416373),(940,1556541),(941,1148555360443547792),(942,3449141),(943,117660227665978),(944,1396220897979195442),(945,1387141674270367764),(947,3481957),(948,2924853),(949,1026915284316102803),(950,3383607),(951,3383655),(953,104466222588073),(954,8560320675682312200325),(955,1031441426750316677),(956,12349530256),(957,169328750534676),(959,11363649245956488470569),(964,15101296785),(965,11363464594523139973161),(966,1062944630822379665),(967,108210298332287598609088534),(969,12752167065),(970,1098999269652897939),(971,1108007568553976006),(972,3547445),(973,138003474981012),(975,13208364209366475661353),(977,1108007568553975958),(978,17114259625),(979,1108003720128938134),(980,1098995421160833093),(982,122606016749714),(983,828755250437603473),(984,1049449226176331828),(985,1099004218328064201),(987,31133566376635756515336233),(989,1603338098971279396),(992,1098981675319369875),(993,9002857885867424555155),(995,129757943177417),(996,11437445230550093045801),(997,1098999270056042644),(998,1031427681110368419),(1000,9002857885867424686243),(1001,11363649243207575085076),(1002,1396149973036736550),(1003,1148553160682119383),(1005,140204511707319),(1008,1148555360443547750),(1009,9002857884217620324500),(1010,123157450481796),(1012,1026915284315185189),(1014,9408947485160425111702),(1015,1044934630695026852),(1016,1148519072331612310),(1017,56826376494404445089841292),(1019,140203303501999),(1020,1607818055877279780),(1023,1603340847884836900),(1024,13134568224770857803817),(1025,1130524467044917449),(1028,1099007517265797316),(1029,1098999270056042692),(1030,73752592523262044281176212),(1032,129208187396304),(1036,2941237),(1037,9003042553245503996109),(1038,12752068761),(1040,12752183449),(1041,9003065071243976417484),(1042,10920936392637465042980),(1045,8707786544080223502493),(1047,1026932878649893001),(1051,94906986175694842307764274),(1053,9003002017000365629645),(1055,138003474981060),(1056,604183655802242449299259728020),(1057,1507391),(1058,139649519951925),(1059,1612349146651205702),(1060,1387138925357015076),(1061,7859195784293474664596),(1062,135804451725508),(1063,1396146124611698710),(1067,140203504828589),(1070,1099007517265797284),(1071,13208332683067693391913),(1072,1148539965200285894),(1074,846776797584752792),(1076,109963377287222),(1078,17114267831),(1079,936841641494454412),(1080,1387141124380139545),(1082,8412679162495584509989),(1083,3984951634065189412900),(1086,9408893443614365548630),(1087,12617851033),(1088,130857655992493),(1089,13208364209366676987945),(1090,15973720269),(1091,995415378645057565),(1092,1053962173263822902),(1095,905324691513876628),(1096,12617965737),(1099,12617965749),(1101,8117409660680814149772),(1102,103915995889692),(1103,14228717593),(1105,11437445230550361497641),(1107,140204243247326),(1110,17047453768),(1111,8781713156154645340357),(1113,119686534117683002794442758),(1115,12349513901),(1116,1603338098971090985),(1117,8707908163812835491988),(1118,1148553160681832623),(1119,124808865546388),(1120,9408947486809692741830),(1121,574473397570472579474476269700),(1124,138003005153428),(1130,73752887702699021317013704),(1131,33249260383967548939845673),(1132,1098999269653110932),(1134,8707908163812835106949),(1135,75566940623005555088785586),(1136,1391642524783001622),(1137,13134568225872584024105),(1138,9002970490153102155909),(1140,1098999269787607236),(1141,102258474131485),(1142,31133566426172603503026198),(1144,140204511682743),(1146,968391031162069145),(1148,169328750534692),(1149,8449622213886928822429),(1150,139650460254269),(1152,1031441426616492230),(1153,101165338640517),(1156,140204511772847),(1157,9408970009754893353000),(1159,1067478470241067140),(1160,1144013822497169554),(1161,127557309145285),(1163,954865381221572661),(1164,73752887671172173986431108),(1165,9002839869818506780819),(1166,9371936884178422046868),(1168,941344691298836612),(1170,905319193217540233),(1171,819750800968704165),(1174,140203504943294),(1176,4095654591214802567174),(1180,11364032118995359801380),(1181,1071982619355881673),(1182,1053968221517553861),(1183,128657894621388),(1184,1053962173935091798),(1186,74357571995958167096451285),(1187,604185469892033728732838142116),(1189,963872580610531381),(1193,6789163018731874599045),(1195,905324690440093841),(1196,619044377030187124733630783666),(1197,140203706245335),(1198,604183655802242449300132102281),(1199,73752887671172173986431113),(1200,8707894651364685750405),(1203,140204578537635),(1204,123709958095053),(1205,73752887671172173986570388),(1206,1031423831544315944),(1209,999917328065093785),(1210,68916889186254535148150932),(1212,8449455563656138006661),(1213,6678527593585029709868),(1215,9224484556820459643050),(1218,62871559102898838361587865),(1219,995415378645098652),(1220,8781681604567632257169),(1223,74660172399252997414682824),(1226,1008923426667380885),(1227,604185469892033728732838142157),(1230,140202833797321),(1231,9408970000958800429108),(1234,1053965472939810973),(1235,140202833797333),(1237,959382731590189211),(1242,8560176560494236434565),(1243,130307430506668),(1245,89464237132503169294974993),(1247,1008927826593251472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2445874,get4 s2445874 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2445874 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce01d88f50d95 0xfc416e82df0869 0x5c04980e504ee 0x22ec46e851f089e) (w 0x125c1bf83150bd6 0x66c36b853700e6 0xb439a8043032a 0x1a3c0008019099a)) (q (w 0x1d0200bc075000e 0x5c266800f07b2 0x133c49f40198002 0x23a2016c001098e) (w 0x6403a831f083a 0x10c442883a8087 0x10e01684f700ea 0xa3449f81cb091d))) (q (q (w 0x43400282c90dbe 0xb4021850709ce 0x1b2c4ad80bb017e 0x167c094853b0e96) (w 0x34c09081370002 0x1dec3a0848100ea 0x1600b821f013e 0xf6431b84b90061)) (q (w 0x1d04002835b0c32 0x1a3c0b380d30ef6 0x6439e8017000e 0xe242fe4005813e) (w 0x21415f81fe8063 0x259c267803109ee 0x48424081370a46 0x114c06487e50a52)))) (q (q (q (w 0x44ca8175002e 0x1d0403a80050d7e 0x1405686ea800b 0x26944df8880800b) (w 0x25aa018c0750002 0x131c299878d1356 0x4b44d28031027a 0x6400b8075026a)) (q (w 0x43a782c3000a 0x82c01883ba8087 0x6403a804300b2 0xeea018c001000a) (w 0xc424189a512ea 0x1400c801700ea 0x1072018c0010586 0x4843a5888512b6))) (q (q (w 0x34401880170e82 0xefa018c00500ea 0x4dc1ac8485066e 0x1d43a081210902) (w 0xc41ad8007000a 0x20dc2474005802e 0x1b7c2cf893f0252 0xb429d82a711f2)) (q (w 0x1bac36382c90c6e 0x3408685a912b6 0x5c00087410242 0x14a435f81670a0e) (w 0x6439e8075000a 0x1d2a000c0070d1e 0x5c3a084e709c6 0x600080050a0e))))) (q (q (q (q (w 0x161bd837d08ed 0x438584970f8d 0x94340400787ca 0x14bc3934017892e) (w 0x66c13080cf0f4e 0xec47a86cf043a 0x5e1d08777002e 0xfc1ef80970e15)) (q (w 0x1c38d80170e3e 0x194c3674007836a 0x1a7c0b088490e4e 0x121a003c007099a) (w 0xdfc47d83a11012 0x1c7c2928497062a 0xf8c000871b0e16 0x1c32883e707d2))) (q (q (w 0x142f687990aea 0x23ec1fe40078472 0x202401f83a106fe 0x5e2928315018a) (w 0x1c6a00cc99d0e4d 0x1f1c265801707ce 0x1c2c07684990472 0xfa00bc00107d2)) (q (w 0x13c1c783430032 0x269c39340198932 0xf941ef871b0e3e 0x5c32880190e16) (w 0x1e00386870002 0x4385899d0e3d 0x47200bc3e507ba 0x28c34386510512)))) (q (q (q (w 0xac43b1877f013e 0x1d3c3c486368033 0x106437140258826 0x1e94343816711f2) (w 0x9433680190d9e 0x13040b5845c8033 0x1c6c00080190d3e 0x17b43cc8727002e)) (q (w 0x1c9400285e90bc2 0xf9438d4007800e 0xf7c38f852f1182 0x66393803b0e16) (w 0xfa00bc0170e4d 0x5c38d80c5133a 0x1c22387250032 0x220a003c0010e4e))) (q (q (w 0x25a200cc77f1032 0x2cc3eb887d128a 0x1c9c38f8457084e 0xf7c1f280010e36) (w 0x2c1c04025800e 0x2016c0150026 0xe1c00040318826 0x1ce20a80008087)) (q (w 0x203ac4110001 0x109c00040858716 0x27621280008127 0x2056c42b0001) (w 0x10e400040b38852 0x3161c780008187 0x2065c3910001 0x102c00040d1872a)))))) (q (q (q (q (q (w 0x38e206800081a7 0x2072c4230001 0x10ec00040ff8886 0x43621e8000820b) (w 0x24ea000c4410001 0xa24236411d8712 0xe61448038823f 0x1402097c353132d)) (q (w 0x24c2ad413782c2 0x5a606284fa827b 0x5d62978093114d 0x60c0c680c11241) (w 0x123430d8341067a 0x5de1b08633062a 0x5f62b080d10c6d 0x60639381210002))) (q (q (w 0x61604280750209 0x10820c4c3a10739 0x22e4343418b81a6 0x215c27c869f093a) (w 0x414069802d09b6 0x17a42f08185018a 0x1c9422380050e4e 0xe8443040058302)) (q (w 0x1c2c1ef803b0b96 0x1ac0348727000a 0xd2c1a4834700da 0x34c01640058302) (w 0xc5424b81051012 0x142928185018a 0x1a6069810c800b 0x229c29783df0e3d)))) (q (q (q (w 0x6143938069005a 0x3fa002c0050e16 0x18da016c0c50316 0x40c17a806b8096) (w 0xf8c32880c1050a 0xf7c385406d8e4e 0x1c9a036c71f00da 0x16002806d0126)) (q (w 0xc9c26f87430679 0x1c9a036c0c501ca 0x1c2c062800706b2 0x1600286b7004a) (w 0xd62003c1831235 0x48427b4025818a 0x62e06580008303 0x1600280170e35))) (q (q (w 0x259c29185551311 0x11bc18e8371076a 0x8b4074844f0b22 0xa0c02281c30366) (w 0x149c31b82e105be 0xfe41fd40178306 0x3a602c82d4808b 0x15a20c8c08501fd)) (q (w 0x140374193800a 0x65e002857c80df 0xd3a0cec0050ad9 0x1445941a3800a) (w 0x6660028198834f 0x12f20d9c005059d 0x142bc41c5800a 0x1d40698888800b))))) (q (q (q (q (w 0x74624087e0839f 0x148a0f3c4830c7d 0x1b20f9c229086e 0x115c19383d106b6) (w 0x1bdc39d806d8742 0x20fbc3e301da 0x25414e41fd818a 0x22e40ac86ad04ae)) (q (w 0x9642d685e106e6 0x225c17986dd0592 0x151c378822b056a 0x100427f85490a76) (w 0x17843d487ba812b 0x7e42f481590492 0x1b7426a84b51106 0x22dc263889709ee))) (q (q (w 0x178a102c529057e 0x25410286ad0566 0xc403a86790e52 0x31445685290802) (w 0x7f405980e50742 0x52407940958e76 0xf5c0cc8041019e 0xc8c03f8537067e)) (q (w 0x220c23b807d0dba 0x13dc18384d509ba 0x16343b384b908be 0x169c2d2856f0ede) (w 0x28c15882430b3e 0xc403a86790e52 0x1b140b388ad0802 0x7f407280b3012a)))) (q (q (q (w 0x1d1406283a1088e 0x7dc31e86f70e76 0xfa41f380ed0e66 0x34c39440f387c6) (w 0xdfc404814980ea 0x1cec24b8199862a 0x14941f180ed0dee 0x34c31740f381e6)) (q (w 0x21744a341f78746 0x3cc39942058a4a 0xfc421040f387ce 0xd6c110c0ff0002) (w 0x4dc3624223818a 0x131c14282a10d5a 0x83c27a82f505e6 0x30c31c80df00fa))) (q (q (w 0x120c26c84f901a2 0x100403a80d30e52 0x200211ec3a108ae 0x15c43b381b9066a) (w 0x1fa4356878b0b4a 0x12e4263821d108a 0x14a427a81950d8a 0x1ca40c4848309b2)) (q (w 0x3fc086808501ca 0xf9439981b5047a 0x1c641ef873b08ae 0x20bc07d423d8e8a) (w 0xb1c1e680bb0776 0x7840ea82f304e6 0x14a425b820d02a6 0x1ca40c480790a0e))))))) (q (q (q (q (q (q (w 0x21422b80e50186 0x1224164821283c3 0x167c356876d03aa 0x59c158823b026e) (w 0x25741e1423f843a 0x14a4142896b0206 0x8fc03e42418182 0x1e5c06780df08fe)) (q (w 0x30c33c87290c72 0x115c200803101a6 0x78403e423f8742 0x34411f810d0166) (w 0x6d4278808509de 0x90436287450dba 0x131c35641e18742 0xac424184f7026e))) (q (q (w 0x1d406986790e52 0x78407f84010062 0x1d1411e82410d8a 0xf9439983a10dba) (w 0x78638c83df0e76 0x3c07f81e70291 0x1aac0a5818e8293 0x1ca4102866109b2)) (q (w 0x19422b80d30186 0x2141d08777001e 0x1f40d484d88297 0x39405985d3127a) (w 0x115c086879511d2 0xe843bb8525001e 0xc020c7c14901a2 0x8143cb866102f2)))) (q (q (q (w 0x63c06980c30296 0x19400787770292 0x1ccc22b83a103c2 0x1c641ef83e50e76) (w 0x3cc32f81b50446 0x52e26e84f48293 0x18e426280df00fa 0xe8406980c30e52)) (q (w 0x52a0c7c0d1010a 0x2cc49e807d098a 0x63c08688e901ca 0x1ca20a5c52501a2) (w 0x3fc03a80d31022 0x80c10c414b8296 0x69c1998263051a 0x7a4053847d0b36))) (q (q (w 0xb1c3a985b70b9e 0x14ec17985ad0b62 0xbac47e82610d8a 0x6c410d822d0de2) (w 0x36c1e785d30d06 0x1c1c31e81b5019e 0xe843bb86dd0336 0x135422680310cf2)) (q (w 0x137403e807f0966 0x34c39484c509ee 0x405980ff00ea 0x1ab41588308831f) (w 0x20c14281fb0d8a 0x63c07d80fd0082 0x19e436e8465076e 0x137403e84b50062))))) (q (q (q (q (w 0x34c39484c509ee 0x405980ff00ea 0x22402083088107 0x1b1435680670562) (w 0x185406080af0d56 0x137403e8083077e 0x1ca422684c509ee 0x1d406980b30cf2)) (q (w 0x1b7407f80010062 0x20e1d087770a4a 0x174c287814d096d 0x30c05787290f2e) (w 0x23a41df861501a6 0xe843bb852509ae 0x1f40ef84b6831f 0x36c06f850f0ba6))) (q (q (w 0x30c39486390f2e 0xbd206dc3a101a6 0x146c287815701ea 0x1ca403e81df096e) (w 0x19dc07280b30ba6 0x119406d810d0f2a 0x13bc068818f08c6 0x52c04184f1010a)) (q (w 0x1cec1d085250eee 0xec1f283df0e66 0x3cc32f81490e32 0x31424b82208107) (w 0x178a041c08301b7 0x1ab406fc2a10a76 0x39c45b82f70de2 0x100406686c5050a)))) (q (q (q (w 0x206442f40e581fe 0x59c15880370476 0x176436285c7043a 0x19e419783eb012a) (w 0x31407f87330062 0x48c1e48260806f 0x8ec2a3859f0eda 0x8740b382b10c56)) (q (w 0x3f204ac4470336 0x25436280c1050a 0xdc1e284330286 0x39439980310cf2) (w 0x31407f800107e2 0x257407840378cbe 0x27c3d380fb0a0a 0x1b144768331019e))) (q (q (w 0x1ccc39d83a10482 0x1c6401d83e507be 0x5240418745006e 0xde079865f0dba) (w 0x3f448180af0ba5 0x23d401d827f0462 0xf9439d873301c2 0x3cc32f871907be)) (q (w 0x16842194083806e 0xbd416d82dd124a 0x3140fe80ff01a6 0xdc079865f04fe) (w 0x11cc13840e58106 0x9fc08082bd0096 0xf7439d80f181c2 0x197c04180e50e66)))))) (q (q (q (q (q (w 0x1cfa041c03701e6 0xf8c39540e5829a 0x1314265860881eb 0x14bc049855e8247) (w 0x52e24e81688293 0x13da0a6c4ed02f9 0x344000415781a2 0x5f6049800082d3)) (q (w 0x17432a864d0e1d 0x1cac20f83e307be 0x407f8093013a 0x63e08d805d81a2) (w 0x6a626784c70c11 0x14f445e81d512fd 0x6a427b80850c12 0x6c627082a3013a))) (q (q (w 0x6c403e80ad0001 0xf7c39541df8c6e 0x1c3c29f814903c3 0x24b404280c50c12) (w 0x18dc0d8807d015a 0x51c33841b183be 0x1de20efc9170562 0x63c0d8420381a2)) (q (w 0x21220c7c74f0ce2 0x24c399421982c2 0x88e01d83570437 0x88a118c5e704b1) (w 0x343994223819e 0x1e3c11284d50dce 0x1db40cd822304c2 0x5a40d8400d8ede)))) (q (q (q (w 0x86435187330126 0x36006859f0d76 0x416083a7130d 0x24c17b83d1021a) (w 0x14bc44f8655050a 0x3601d800d0e66 0x1cca0d8c70f03c2 0x5ac42442238c6e)) (q (w 0x8fe20c8732847b 0x6a404e814d0001 0x3440c0414d8e66 0x606164863704b2) (w 0x34442b873900b9 0xbcc170863705c6 0x53411f82bf0e66 0x53604983d080bb))) (q (q (w 0x6a615a82d90ee5 0x8fe13c886d0e65 0x92e08683690001 0x86c00080d10445) (w 0x34345828305ea 0xf7c395823f0da6 0x1274210421b865e 0xbdc06f86e684a3)) (q (w 0xa1402e86a301ce 0xfc4128868b0802 0x1c3c06280ff0002 0x1fda06fc72f0436) (w 0x3140be4253893a 0x976059800082fb 0xf8c395817d0e65 0x195410d870f04bf))))) (q (q (q (q (w 0xdd426940df81be 0x78210dc8a7020a 0x1c3c27b821b0126 0x1e4c111861901a2) (w 0x37c39984810242 0x18dc1e9405d80ba 0x26c27c84d301a2 0x41210dc3d90242)) (q (w 0x1824111838d110a 0x24c4ad88a70ac2 0x484240865501ea 0x176399805d01be) (w 0x127c00788af0c2d 0x139c27140df8242 0x1314304853f0447 0x19429387b301be))) (q (q (w 0x48c1ec40df80ba 0x48406f82fb12b6 0x1740078733093e 0x48e04e81d081bf) (w 0xb8400b82e30e61 0x5e0c1849905ea 0x3fc24b809d0841 0x18dc06881b10316)) (q (w 0x1ccc00b868b05ea 0x8fc369805d01be 0x1c3c00683e0802f 0x1760be872a801b) (w 0xa1432a825f0019 0x1b4c00b82830d16 0x13ca006c0df047e 0x17d200bc46906ce)))) (q (q (q (w 0x1f3429387c312f2 0x6c6042860881bf 0xb7c260818f0d45 0x1aec153821f0c56) (w 0x26ec412418f801a 0xb3416585711262 0x66c31584a30b4a 0x1b4c00c877f0f6e)) (q (w 0x18b410f82a7031e 0x3435d81670e66 0x354040819c831f 0x98441283830be6) (w 0x1db42b8830f0e56 0x169416482090dde 0x1dfc3db84d50b3e 0x874399862d0032))) (q (q (w 0x1aec0b386d30336 0x1b9c2a081df001a 0x1aec399818f0976 0x2ac2e940d5801a) (w 0xa1c00340b7816e 0xa1c3ba40078a4e 0x113c045831c831f 0x60c293818f0ba6)) (q (w 0xa1c24c83ad000e 0x82606085c883bf 0xa1c0c181df0e66 0x174c472884083bf) (w 0x95436d891b045a 0x77c14380c10a52 0x97e197896a847f 0x13c06082870205)))))))) (q (q (q (q (q (q (q (w 0x1b6c0ef825f0e32 0x8fc29480c1050e 0x8fc1f28732847f 0x1274062834484bf) (w 0x99e48784fa84c7 0x314133802f1369 0x1c64027849d04c6 0x8fc0ef828704be)) (q (w 0x13e06284f8805f 0x1cea0efc02f06a1 0x8fe1f183bd0742 0x1f44488824f0ba5) (w 0x1cc2127c5290b66 0x3143f7825d033e 0x1bdc1f1873b093a 0x93c126802f0cbe))) (q (q (w 0x2d406485d30506 0x9420cfc1df0e66 0x1bdc11f80c501a6 0x1ccc294819f0cbe) (w 0x1c5a017c02f03be 0x1cca0cfc5290022 0x8fe20781df819a 0x8fc394841703bd)) (q (w 0x4b444d80b10d8a 0x1ca2058c2d7056e 0x44408985d30c1e 0x16415b80b10526) (w 0xa420efc2d705aa 0x31407f423f898e 0x174c23c8728849f 0x7fc0fc805f03b6)))) (q (q (q (w 0x174a12fc2d71056 0x1ca416b811100ae 0x7bc05840578226 0x77c02b82b7052a) (w 0x1e3416a825e83bf 0x2c20efc2b703be 0x4b2058c057024e 0xfc405885d101d2)) (q (w 0x77c1ba872907e6 0x247402bc2b700ae 0xdac044807c8163 0x183c00f81ff03a6) (w 0x44408785d30056 0x7e16b80610266 0x16402f86690531 0x1ca42a281131136))) (q (q (w 0xadc02b80b1003e 0x174c02f823e803f 0x7c1aa835f046e 0x1bc433c82b705ae) (w 0x7e15382b1108a 0x15e14282830c85 0xa2422881a50385 0x186153864680bf)) (q (w 0x21408281450865 0x32c03e40b186a6 0x43e1d2830281d3 0x4461d0852f0299) (w 0x1de2021c04301fd 0x44e14081c10092 0x11cc0a2c28105e9 0x9a440e414d8092))))) (q (q (q (q (w 0xa040808113034b 0xddc0584113829a 0x17ba0e0c0670163 0x9b205fc0af017e) (w 0xa040de804908e6 0x4940e041bd8226 0x2244101886f03e2 0xa040de80f90056)) (q (w 0x3e2015c4730226 0x1e9438c40f98502 0x6f62d780fe824b 0x23d41ef87a50e75) (w 0x174a01cc0390076 0xe409241c18f4a 0xe43d287328073 0x40614081008073))) (q (q (w 0x71a01cc49d0071 0x4961408101034a 0x49206ec2dd01b9 0x80c43740398072) (w 0x496089828103e2 0x2dc089824d058d 0xb7c23981a1024a 0x224407c814505a6)) (q (w 0x496013862881f3 0xa0407c826905e9 0x1de4068812481f3 0x49614081130382) (w 0x14ac08280450865 0x21bc05880670256 0xac448847304d6 0x5443d282f50406)))) (q (q (q (w 0x53c0b7817302e2 0xe41d681130012 0x2607c828101ba 0x1fc407c802b04d9) (w 0x494119828101b2 0x38408040098012 0x13ea004c14d0012 0xdd44a0402b88ce)) (q (w 0x6f409380fe8073 0x11602480890206 0x1d0a024c2fb0651 0x13e419e89b70952) (w 0x2c624e80c50296 0xbd431b855902d1 0xe94072829681b3 0x3761de879b0776))) (q (q (w 0x191435280f10d39 0x2402070c3dd07ca 0x3960628177007e 0x41206ec03101b9) (w 0x2742af40f1818a 0x3e629882df0a7e 0x93c35283df0d39 0x1a84080c14900ea)) (q (w 0xb7c28387db09b6 0x49629e88f08227 0x1a92080c2df0201 0xdc41dc412787be) (w 0x21408285190aa2 0x494350810100ea 0x3e635180f90226 0x1ab2080c031049d)))))) (q (q (q (q (q (w 0x9e417a40f981f2 0x3e41f380e08227 0x3e614280e681c3 0x1b42092c0930d59) (w 0x740dc4145844e 0xd6c10d401b8036 0x53625c84b6803b 0x4840c2895b0d41)) (q (w 0x53e2978093114e 0x1d40a8c0d30d41 0x1e5c01d814e82e3 0x1a9419780930a5e) (w 0x1ab41f286a307be 0x4960928104829f 0x18dc0a44177810a 0x49435681a181a2))) (q (q (w 0x5dc0c48507024b 0x259c3564177865e 0x1e5418c85bf024a 0x5dc292877711d2) (w 0x17c2092c1270742 0x143446c41278346 0x68e116897a82ef 0x12920a7c14f0d39)) (q (w 0x54408241a5894e 0x5460498175030a 0xfc02a41bd818a 0x31435089010996) (w 0x7dc24b8809037a 0x19ea02ac525062a 0x1a5c01f80950162 0x1a9402a86a901c2)))) (q (q (q (w 0x40433186ad037a 0x53c02a801d029e 0x2b4074401d8d5a 0x1d8a02ac10d01fe) (w 0xc1c04f845b0ed2 0x256289884d077a 0x14a418b80c9077d 0xa1406089568163)) (q (w 0x148405881a281d3 0x3140a886ac8163 0x53c1f186a4829f 0xefc1cc8502829f) (w 0x125c1ad833b0d52 0x19ec01682250a76 0xad444780cf0d32 0x30433280fd0206))) (q (q (w 0x2c40a78645050a 0x1a5429480e10d2e 0xe84075402d803a 0x119427d40b1874a) (w 0xefc12085c9098a 0x435081430162 0x49407e807501a6 0x14a407082850182)) (q (w 0xfa434e40e18d3a 0xb407080eb8c8a 0x24b200ec01d0d2a 0x34406186ad0c6e) (w 0x494075401d803a 0x76016869d003a 0x5c409283e90c89 0x76016869d003a))))) (q (q (q (q (w 0xf74352817d0d59 0x7435183e50d3a 0x5240c58636803b 0x8d40f1402d8126) (w 0x124c02440e18a86 0x12622981ab086e 0x3ae062849709f5 0x496298852f0da9)) (q (w 0x1d6a0a1c87111d5 0xadc00e414f8316 0x5c645186b082a3 0x68e2a082d90ab9) (w 0x14fc35c80751005 0x1af4362802d0a7a 0x1ad41f386bb07c6 0x5fc00e41ab87d2))) (q (q (w 0x14fc04e814e82ff 0x2c0098300829f 0x34c35c41bd802a 0x71e266801c8383) (w 0x62437a41d389f6 0x62607f824f010a 0x720efc5290e91 0x132c00b41e38dbe)) (q (w 0x7be0888654802f 0x202a0f8c2250c95 0x116c37c830701a6 0x7fe25c84cf098e) (w 0xbcc20c81f10301 0x60615f852903fe 0x16041f2817d0c9d 0x7432f81810caa)))) (q (q (q (w 0x17a42ba85e11172 0x60622388830bda 0x193c01d83e503dd 0x39432a41ef82fa) (w 0x197a072c5810dea 0x60432d80e503de 0xe0a2800281cb 0x72028c49700a1)) (q (w 0xabc32580ef81de 0x96c0da828b00c2 0xb2429640618c8e 0x167c17a86570eda) (w 0xb0c00e878b03de 0xa2c320865f05ee 0x191c10e825b036a 0x195a0a2c0e500c2))) (q (q (w 0x98423e81ef0796 0x8740cd876d0ede 0x60632f80e50c8e 0x133401f80970de9) (w 0x1e2c13a801d03de 0x197c0c0859f0ec6 0x184323821d036a 0x6204bc14501ca)) (q (w 0x191c04b865b00c2 0x1c412c406181ca 0x51c37640718eda 0x177c47180f30cde) (w 0xa9c158854d00e2 0x1cda038c21d0542 0xfa41f1871502fa 0x64072c745012f))))))) (q (q (q (q (q (q (w 0x96c11c828b00e2 0x392038c061036a 0x10641bc40e5888e 0xafc0798231044a) (w 0x25c2f088b9003a 0x17b42f4857501e6 0x396072879f0356 0x1c0c37481d70b55)) (q (w 0x4440be803a828b 0x19bc1558145028f 0x212c06480c7016a 0x116c3ff830702b2) (w 0x3cc00e854d001a 0xf9c0d585e11172 0x111c44185e907c6 0x3ca0a2c2a100c2))) (q (q (w 0x1c40728145012e 0x1bc2ce407180c2 0x44402886f480df 0xec0be803e80a3) (w 0x17444f405180a2 0x6d407983e700a2 0x1841f1807100c2 0xf0c3a383be80bb)) (q (w 0x18629282850182 0x1aea002c01b0009 0x354471401b801a 0x17a41ee85e10036) (w 0x1ad2038c25b1106 0x1f4a04bc6bd07be 0x1e642ba8599000a 0x66c44181670bda)))) (q (q (q (w 0x6e40b081d2800b 0x31424b83430082 0x66c1ef83dd0e1e 0x1041ee872e8083) (w 0x213c1e5847c8083 0x167c072c76d0ede 0x3942c941458f16 0xf7431680050082)) (q (w 0x66c1ef805d01da 0x1d442b85d48083 0x606062824f01a6 0x60400c854d11c5) (w 0x74e12d85df006e 0x1dbc44181810e89 0x606062890103a6 0x2582072c19b01c9))) (q (q (w 0x8e0298023117e 0x3fc42b83f11279 0x2c41de41d38002 0x1584058c0c3015a) (w 0x11c423581d309de 0x16c42e7879f088a 0x8c07d80cf109e 0x19ac05381a700fe)) (q (w 0x6d412d82c90e9e 0x149426686f30336 0x3b431280050e2a 0x8e02e84190dc2) (w 0x74c16180d100c5 0x11c40fd81f90632 0xa3422281cb12c2 0x16b41e385b70b06))))) (q (q (q (q (w 0x27c01187c911ae 0x23e4153877b02b2 0xdc20c86e10a76 0x133429280e50b3e) (w 0x60431280050e2a 0xf7c10e80ed04b6 0x512002c05d0082 0x66c002801d055e)) (q (w 0xccc2e04005843a 0x6e409c81b3034e 0x15c442787c908fa 0x167c2d2876d0ede) (w 0x5843c58215042e 0x8740cd82af0b2e 0x2740ec88228047 0x7ec2b083b7017e))) (q (q (w 0x14c30184ef01f6 0x11ac03f831903a6 0x25840ac806f08e2 0x1cac0dc81bb0a4a) (w 0x3ac38883e50666 0x1d3c20c86e90276 0x96c2d28571006e 0x742668631036a)) (q (w 0x1d8c0b280028083 0x19ca001c21d0476 0x10400182b10e9e 0xb2422284490e6e) (w 0x220c23e80cf0272 0x1dbc42787c90f3e 0x174076819b0eda 0x18c4011801d0df6)))) (q (q (q (w 0x3ea020c03f000a 0x18dc02985610162 0x11ac0e980d109de 0x1cac29289610c2a) (w 0x1c443cf83e5088a 0x13342d880eb0b9e 0x56c04f87370006 0x24e43bd801902b2)) (q (w 0xdc20c86e91296 0x8c00e80410b3e 0x96c00286fb0c62 0x174076819b036a) (w 0xfc401c4003807e 0x407f84f706ca 0xbd406c863701a2 0x17412d8037050a))) (q (q (w 0x6645b801c800b 0x178445c8023850a 0x1439b88830bd2 0x16001805d0d7a) (w 0xbd4060806b0205 0x1c541ee800d0073 0x17a42f088b9006e 0x22dc00e83df04b6)) (q (w 0x153a020c05d050a 0xbdc15080d90cce 0x1e3a031c745018a 0x18c302876d0796) (w 0x13f438a824f0802 0x1043cf888308fa 0x66c00283df050a 0x215c35c404180ba)))))) (q (q (q (q (q (w 0x1c445c8075003a 0xfc42f485e10d8a 0x31412788830002 0xc02080970d82) (w 0x11940154041800a 0x43c02983bf01a2 0x17240818179031a 0x36c1ee800d0182)) (q (w 0x1741428005036a 0x882002c0410a4e 0x25c3d8802b818a 0xc0208459000a) (w 0x1612d80368007 0x142c28c817511bd 0xc8c18583d10b46 0x14bc2d885cf08fa))) (q (q (w 0xb243f640378126 0xdc1308259019e 0x24c086800106d2 0x874001819b0a5e) (w 0x1d444cf4005800a 0x5c201bc52f0292 0xda401b82c905b2 0x1b14049810d0002)) (q (w 0x1ad201bc0050006 0x6c28c83e5005a 0x14bc049811107a2 0x173c23e83230d8a) (w 0xc0cd80370b62 0x1b940d04005800a 0x24c000810d06d2 0x6da016c0030106)))) (q (q (q (w 0xa342a781ed03d6 0x16c42db86070ae2 0x8940cd82590b5a 0x210c01bc2a90a76) (w 0x22dc086801d0802 0x1740168093050a 0xe0018083000a 0xbfa002c2171261)) (q (w 0x1f043e680610636 0x191a016c28501be 0xbfc1df40418356 0x18e0c185c880c3) (w 0x4f2035c6db0481 0xafc00e40718a5e 0x29e161801c812f 0x72058c17b0039))) (q (q (w 0x5bc00e40bf830e 0x36e267801c81b3 0xb1a06fc4c70039 0x132400e40e583d2) (w 0x4f60fa801c81d7 0x720a2c1d90039 0x7a4033415b83b6 0x5960ea801c80cf)) (q (w 0x7202cc0590039 0x7a443a416f90ae 0x5ee3f9801c82e3 0x1daa0c0c7e30039) (w 0x7a44db418783d2 0x69e4b0801c8343 0x72022c1e90089 0x2fc087401d8c02))))) (q (q (q (q (w 0x6ae04e8068817f 0x2fe0c080bf04ad 0x51622a8145096d 0x18aa0c0c03101fd) (w 0x6c369821d01aa 0x6760ce81c481ab 0x19e20ccc5250331 0xf9c39980a30202)) (q (w 0x1a4a0d9c0ed0dee 0x1b740b380ef04fa 0x1d8c1218143055a 0x6fc0e141438e8a) (w 0x211c0ac83070646 0x135410887ff08b6 0xcac27c84b900fa 0x20c349849d0296))) (q (q (w 0x167c2d2876f0ece 0x97408086790286 0x1b43a28447018a 0xf9c39983e30e76) (w 0x1b60d980ed0dee 0x1ccc03684970331 0xf8c1f386f70e76 0x1a4a036c01f01da)) (q (w 0x1b4362802f01e6 0x226044847280db 0x64205cc0b9083d 0x94402a40f380ea) (w 0x19f20a1c0c504a6 0xa920ccc289050a 0x197a0d9c8eb02ce 0x20c349406d80da)))) (q (q (q (w 0x1b2017c02f0377 0x20c34986dd0012 0x20e018866e8013 0x35c2b2858b05f9) (w 0x424083808f088e 0x364175828f00be 0x3942e980b30a76 0xe8431c86f10cde)) (q (w 0xb5404f80bb015e 0x254c07e87330e76 0x6541f283df0f5e 0x4a424487d5019e) (w 0x87412d859f0eda 0x1b1400f80ed0012 0x1c641648289005e 0x160c08482fc811f))) (q (q (w 0x16dc22383df051e 0x122417585ad00be 0x14ec06781410ad6 0x1bc407e80a90142) (w 0x5b40af809f0cde 0x1d8c05380ef02b2 0x18f4047823d0476 0x2410e825b0e0e)) (q (w 0x1c6401786c5003e 0xa2417a82c905ee 0x50416a82ea80bf 0x70c07e811f041e) (w 0x8ec3b18159013e 0x7c004821d04b6 0x7e144802f0d8a 0x5fc0b980b701c9))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc07e81c305aa 0x12243ea80cf032a 0x126400f859f0eda 0xbd4164805f0e8a) (w 0xbc362828905ee 0x1274015401f8012 0x7e03681bb003e 0x19ba015c0a70cdd)) (q (w 0x48c00f402f8176 0x1b6069868880bf 0xa8c06880850171 0x14bc0498001021a) (w 0x424083819c811f 0xa34147854f039a 0x27e29d85b90c16 0xeb404783dd0d19))) (q (q (w 0x19ba050c01f0582 0x21b400440a78582 0x2a613c800984b6 0x51c0e881851215) (w 0x1a32057c09302ea 0x7c05780b387be 0xe205bc0a10d16 0x1a141f1864300ae)) (q (w 0x7c057868d016e 0x19ba01cc0a10d16 0x27400f40a1818e 0x2de06a868a815f) (w 0x1b4a05cc19905e9 0x21a436940bb8bfe 0x35e1f380f4819f 0x22f206cc165096d)))) (q (q (q (w 0x52077c53105ce 0x77402a81ab00ea 0xad42d582d901c2 0x2d406485ee81c3) (w 0x56c0c387ac816b 0x37403a89410216 0x95c382880d0356 0x14a42d580e1016a)) (q (w 0x8ac03b81a9056a 0x9203bc6f505b2 0x13042d287670ffe 0x142012c2ad02d6) (w 0x484028c6f50286 0x68c0a780250e6e 0x52437a80770082 0x142012c54105b2))) (q (q (w 0x4940ae873703ee 0x19bc05180250902 0x10437a81510572 0xb640a480d700ee) (w 0xbcc07683e30a82 0x27c0b7402585b2 0x19bc4a088710eba 0x1540c0840100ea)) (q (w 0x18dc170807f0196 0x252c10f82f30592 0x9437486fb0c62 0xf8c07686f501ae) (w 0x5bc01b868c80ef 0x1d44a082230286 0x1b5404e85530802 0xb7c065818b00aa))))) (q (q (q (q (w 0x35c164863705c2 0x9437480ed0dea 0x27e179807f87c6 0xc3c2018409024d) (w 0x5bc155805d0bc6 0x50c39b866f0d1a 0x1b540288101018a 0x35c25083d301de)) (q (w 0x1bd402a82010df6 0x94374853b01da 0x1464484405d87c6 0x35c294884d0772) (w 0x28e07686f500aa 0x1bd406b805d0e85 0x45202ec0a301da 0x1f2c1ff819f018e))) (q (q (w 0x17429f809d0746 0x1bd4012805500f6 0x17606b852901da 0x50c39b85e30d19) (w 0x25c1e9853b00a2 0x1d404f89410542 0x35c02e840101a6 0x9437480ed0dea)) (q (w 0x5ba028c07f07c6 0x1dc4a080e5018a 0x35c069803100ea 0x1041f180250dea) (w 0x252018c0ed00a2 0x5742238165029a 0x1414289862f0e6e 0x13941e986d50a22)))) (q (q (q (w 0x17629e80ef117a 0xa9c02e80431281 0x15417080250dd2 0x1bd402880410062) (w 0x961f180d701da 0x1bd4012809d01e1 0x5f4012c03101da 0x14f424580708063)) (q (w 0x34c03a85668087 0x44401d8043021a 0x940498031113e 0x1d440d402587d2) (w 0x96012801e8063 0x1c42018c5250061 0xeb41ee801f011e 0xa142e440438236))) (q (q (w 0x3ac0d340518182 0x17615a80f680ab 0xef2038c1350cdd 0x2fa03bc3a301a6) (w 0x1ee29483bd02ee 0x1c5203fc3df0e6d 0x23e06683e5049e 0xc2049c093003d)) (q (w 0x20240de812f0a3a 0xc5406284971202 0x1872018c52503ee 0xd60198035109e) (w 0x235204ac0851225 0x27628985050186 0x246446480d30015 0x27e28c85070f36)))))) (q (q (q (q (q (w 0x79a02ac44d00a9 0x12640c740a3801e 0xb6293802c816b 0x1205fc2af026d) (w 0x14c400f4005840e 0x32e297801e818f 0x7a06ec53d003d 0x120400f40e18a7e)) (q (w 0x3be2ac801e81d7 0x7a078c121003d 0x138400f40f589b6 0x3f62ab801e81ef) (w 0x7a080c2df003d 0xb8400f410785b2 0x42e171801e8213 0x7a056c0ad003d))) (q (q (w 0x157400f41118ac2 0x47e2af801e822b 0x19ba00fc55b003d 0x4ac33740ab8156) (w 0x16602c866e8243 0x19ba071c0e30cdd 0x4c4337407380e6 0x496099866e8247)) (q (w 0x19a093c12d0cdd 0x46c07240678236 0x8340ab807c81cb 0x142407a84b7022a) (w 0x13da08dc5070a0a 0x37c27b412981ea 0x13404a83448257 0x13624e80c500fa)))) (q (q (q (w 0x7c194809305f5 0xeea03cc0790906 0x200204ac02f0106 0x13a096c1670ff2) (w 0x164092412f86b6 0x32c04987a2824b 0x4ce22981548263 0x14a409983b30179)) (q (w 0xa142c040bd845a 0x221c053809305ee 0x249c0d680bd001a 0x45400f810907e2) (w 0x25a05ec0f101d6 0x30c27b82f30e46 0x540d681090222 0x3c405e80e101ba))) (q (q (w 0x2f60788885001e 0x37409ac1bd035d 0x4de075851701c2 0x4dc0a0c0c3003d) (w 0x3c405e888509f2 0xd6c1a240bd81d6 0x40408f4143818a 0x29c17b411f818e)) (q (w 0x526084807c828f 0x17520a6c03905ed 0x4d20a7c0e101ba 0x4d609b805f01d6) (w 0x3ac00f80c309f1 0x1274027415588a2 0x221c060806a82af 0x42c0a4406b814e))))) (q (q (q (q (w 0x1ae035887e8293 0x56608881690291 0x2c60c187230161 0x21ba0adc08d1185) (w 0x52407280d1027a 0x56a09ec87f020e 0x22c48d80470412 0x3c2023c5270392)) (q (w 0x10842b3408b8006 0x56e1f2800107e2 0x56a0afc097112d 0x56e25484ed09d6) (w 0xc2fd416586ea 0x81400480f112da 0x34c0058013011a 0x6439184eb09aa))) (q (q (w 0x51a0b6c4a906ea 0x594006416f910e 0x1820b6c16d02cb 0x2c00a80130606) (w 0x18606980c10a52 0x34c0e7808b0d11 0x5b413c828302ca 0x5961ba84d50952)) (q (w 0xca40b6c4510179 0x6f40b280eb026a 0x540058013060a 0x6ba0b9c37501a6) (w 0x57c21b8723001e 0x54009830502e6 0x5941ba800b037a 0x22417a417381a6)))) (q (q (q (w 0x50c17d861f09e2 0x95434d8021004e 0xecc1d883a50092 0x8a421b81f303be) (w 0x12b4294816504f2 0x9ca010c1730956 0x840b9861f02da 0xd6c23f8078804f)) (q (w 0x1260138173095a 0x25ac05e82830391 0x4cc1ae80c912be 0x22629482fb0742) (w 0x79404481570179 0x13140b280270092 0x840b984ab095a 0x3ac291402181d6))) (q (q (w 0x8bc2558529074a 0x860b984ad0042 0x9e27c80c302b1 0x227c2c2404982ca) (w 0x3260b2812e8113 0x45405e8265028d 0xd7c2568079110e 0x1144010816506ea)) (q (w 0x1e607580c90092 0x5400983050651 0x17a064c00b037a 0x57c05e80c907ea) (w 0xdd407580790e46 0x124228800f02ca 0x2c424c80468093 0x182023c35f0342))))))) (q (q (q (q (q (q (w 0x11c443806b098a 0x8c1428375028e 0x17e0a48110808f 0x178a035c0370ebd) (w 0x1ae03586d9053e 0x240a4809301d2 0xbd415980390592 0x100400c800105ee)) (q (w 0x5940ab80c50092 0x1e607380310106 0x2c62f1853b06f1 0x2c432d83e30e6d) (w 0xa8404b8039056a 0x1aa01cc28505e6 0xf8c4a0406b8566 0x100403580df0df2))) (q (q (w 0x1ae04180d306ea 0x1ac32183e30d19 0x100401c82c9020e 0xa1413c803102ae) (w 0xe60b2804900f2 0xe4035c09303f9 0xdc1f3864a8073 0x10040d0888700b6)) (q (w 0x924093405b86ea 0x4c02c817b0232 0x203cc887002a 0x37c03c80b187e2) (w 0x34024837500b6 0x31414282790072 0x16c1f3864280b7 0x42c08381490212)))) (q (q (q (w 0x5940ab828505da 0x16e01c82c9001a 0xe41ba81a102dd 0x29a02dc05b0032) (w 0x125c27c4079910e 0x3140b2805b017b 0x39e1ef894080b7 0x176115810700b9)) (q (w 0x3ac3468093003d 0x32c3cb40e982aa 0x17435a410b8126 0x46629d837907be) (w 0x11c144813d05e9 0xf141ef86f50d0a 0x5ac43b41278106 0x1af402386f48267))) (q (q (w 0xec085868d0266 0x1004159812701d2 0x12a425680830972 0x1fa023c3750e46) (w 0x1c540aa803b0216 0x12b425480470d22 0x17ba023c3750e46 0x4c2b3810b07be)) (q (w 0x37c0de800b002a 0x34c1ba804700ff 0x34c1ba807e808f 0x2fc08c85e280ff) (w 0x4661ef871481d3 0x8435a40e981d2 0x3a408c80bf07be 0x20c15980470802))))) (q (q (q (q (w 0x861ba807f0e46 0x1cdc43b80490d79 0x3ac00f809302e2 0x12a425684b90802) (w 0xde2024c3750e46 0x178c35e853b00ba 0x42c0b8873710ee 0xacc01080490076)) (q (w 0x12e4200807f0e46 0x86023808306ea 0x7e04980cb003d 0x427680d100bd) (w 0xf943958093008f 0x159a024c02107be 0x7a02ec0e101ba 0x1c3c1ee871102b6))) (q (q (w 0x1ad202fc37500ba 0x12402f407f819a 0xf9403f40218042 0x42c073404982ca) (w 0xdd4058860900ff 0x70400d40b1898a 0x1c3c069856681cf 0xec02480b101d3)) (q (w 0x13141ba84ed01e2 0x7c0f040498042 0x3a402483f501a6 0x1261ba8021098a) (w 0x12430481bd00fd 0xdd401084c501d2 0xeb41f2805e8043 0x32c1e840218042)))) (q (q (q (w 0x2f2024c1bd0126 0x21da02fc021018a 0x12c0b381490eb2 0x314011833f0d72) (w 0x4c00582ff037a 0x12743448703002a 0x2c00a8013009e 0x12e420087230baa)) (q (w 0x2e02f802106ea 0x16c01c807905e5 0xa2a009c02106ea 0x5617a8115018e) (w 0x20c06b83dd0ca9 0x41c14582f701ca 0x20a00ac0150202 0x2614190802900ce))) (q (q (w 0x3140a481090c9a 0xa403381208073 0xa603e89850c9a 0x20c1ee80b70e5d) (w 0xf4008811701ca 0xa8428a80290426 0xbd4179811504fe 0x5402380ad0072)) (q (w 0x17c06283750026 0x2c25780df095a 0x841ad803f093a 0x2e01080c509f2) (w 0x1a3405f80130d79 0x1cdc010840102ae 0x2c4a080df00be 0xfc40fe400b86ea)))))) (q (q (q (q (q (w 0x2e010800b0023 0x146407080dd0091 0x2e1ba800b003e 0x13ac01080c50841) (w 0x2e01080110016 0x2c00080ef09ed 0x4e10580708023 0x28444e808300f5)) (q (w 0x4e0098094802b 0xbea014c0f10229 0x45200fc1af003e 0x211c07840398292) (w 0x42c088832309aa 0x2b44b9403d8126 0x52409b80288093 0x1af2025c0eb01e2))) (q (q (w 0x13e088809307be 0x13e027824f0d69 0x12a02dc16900f9 0x3c427c809b01a2) (w 0x1354045404b88a2 0x19e049811080bf 0x13da03cc0a705e5 0x1fe082807b8016)) (q (w 0x34427b800b01fd 0x17c17a81490117 0x286012865b050a 0x9432d82850011) (w 0x943c9865a8013 0x6406880448163 0x28434880b10292 0x196c14280090db2)))) (q (q (q (w 0x3bc0824009804a 0x4600880fe8033 0x4e041802f0025 0x1cda022c64d0895) (w 0x50427b40a18216 0x2c6442800b029e 0x644068814f0071 0x11a01cc0b101fe)) (q (w 0x13d427c809b013a 0x17c01c80eb0896 0x24360808f0e5e 0x175201cc6d90d22) (w 0x34c00580750252 0x1cbc01c80c5049e 0x2600486c1011e 0x40441080250cb5))) (q (q (w 0x28439740098012 0x1c5401d83e507be 0x43201cc0090096 0x37c06d85d5015e) (w 0x2401c814b0016 0x1340568104808f 0x2c25480f70e46 0xe40a58157018a)) (q (w 0x262004c009008e 0xe608680fb0126 0x11e07a80c30255 0xf2026c07500c1) (w 0xe201ec1310ec2 0x25407f81230672 0x2194041802f0026 0x51a009c02b002a))))) (q (q (q (q (w 0x2040374015850a 0x374026879a805f 0x40441040398182 0x2ac09f810c809b) (w 0x18602c8071024a 0x3440a9812b0191 0x38c039801d00be 0x16417b828b00c2)) (q (w 0xac12d81070292 0x7601582f301d6 0xac08380610291 0x190c06682f300c3) (w 0x74037c68b0cfa 0x114013401d8056 0x16417b828b00c2 0x1354179802b0292))) (q (q (w 0x1bc015825b0006 0xac12d8013003a 0x1fc05786f88027 0x7606881e30256) (w 0x5240a3828500be 0x51a013c02b05e6 0x4e009802700ae 0x460a480d10021)) (q (w 0x3341f2824f0085 0x24c1ee86bc804f 0x9e013805f0222 0x444387809303c1) (w 0x9c06a805f025e 0x4412d82f30542 0x1a12013c0130012 0x19f406683e5049e)))) (q (q (q (w 0xba013c0270d16 0x1f540db81b9059a 0xca2015c25b006a 0x4bc08a82fb0a2e) (w 0xac0ca819b01d6 0x15c409d805f007a 0x167c2d2876d0ede 0x59c10e81b311d6)) (q (w 0x39a015c2f302a2 0x13c0888075008e 0x4401583ad00be 0x4e0048013004e) (w 0x46c08a824f131d 0x37402380df01ea 0x3cc05680af0d12 0x43407a806c8057))) (q (q (w 0x44079802b0222 0x522009c0270026 0x190c02f82f3003a 0x4e00980970046) (w 0x3ac06e84830229 0x3fc05781b0803b 0x100409683af021a 0x87405f82af003a)) (q (w 0x93a013c4c102ba 0x1ad402f80c500f6 0x24013801b07ca 0x86402f804e8037) (w 0xc1c23085e50f32 0x5400d8083012a 0xae00481630982 0x9c017c0790c8d)))))))) (q (q (q (q (q (q (w 0x6242838028804f 0xbc004815d01d6 0x4401580270106 0x22a013c0090026) (w 0x6a015c14900be 0x20fc014401b8f26 0x3ac0968401060e 0x13040ae821d017e)) (q (w 0x30c27b402f8566 0xbd4142804f0016 0x6c017805f0222 0x19c2c0401b8012) (w 0x4bc37a402f80be 0x10040c4403582ba 0x27a01ec0090bc6 0x3ac00e8029025e))) (q (q (w 0x91c325853b007a 0x14a417982f5056a 0x44404980350c8e 0x6c017865500be) (w 0x4c01382b30056 0x24c059401b8012 0x4bc0888685003b 0x19f40ae80f10022)) (q (w 0x9c142814c804f 0x4c004801b0c86 0xbd413f80ba8027 0x334086401b8126) (w 0x9c41086d2804f 0x11c127401b8036 0x3cc1ef88890d9a 0x2bc17a827f0daa)))) (q (q (q (w 0x3d40e740298126 0x444086804d0057 0x1aba00dc01b0052 0x8c008801b1042) (w 0x3cc02386f88037 0x1604062865501fe 0xa604980af0dea 0x195407080750df1)) (q (w 0x9c08f810d01ea 0x191c08080290222 0x4c00d864902be 0x5600a86ae8037) (w 0x1b5412783df0d99 0x4340498821004f 0x130415788770802 0x52014c00902c6))) (q (q (w 0x6c00980291042 0x24c01340158022 0x13443b8401021a 0x9e15981630982) (w 0x9c02687930d5d 0x4c0048011002a 0x13433f40158036 0x1bd200ac013002a)) (q (w 0x3fc08680c50126 0xabc43b8401004f 0xa632181630982 0x40401481130c8d) (w 0x4c00480150c92 0x1952004c0250036 0xec37a80250216 0x9c00580cd0296))))) (q (q (q (q (w 0xa24141804b0082 0x2600882f50012 0x149c004400b8a4a 0x560c180088027) (w 0x2200dc4990011 0x11340044027838e 0xbe24b80088053 0x2201ac1790011)) (q (w 0xc74004403d831a 0x11608e80088083 0x22025c9590011 0x194004400f801e) (w 0x1e0038008809f 0x2202bc0a30011 0x5c0044059816a 0xb60168008802f))) (q (q (w 0x22030c0630011 0xc400440638bf2 0x15602a80088063 0x22028c0510011) (w 0x2bc0344009811a 0x19e470884880cb 0x3ac02780f1003d 0x3c400b8136803f)) (q (w 0x5e00f8507009e 0x31402280570269 0x13c078800f002e 0x2bc071810c801f) (w 0x3140178420802f 0x221a00bc017049e 0xbc2b1800107e2 0xfc00b824f018a)))) (q (q (q (w 0x5e018800f00d6 0x7e01280890ca9 0x18c27c80210031 0x6600b814901a2) (w 0xec37a810b003d 0x2e200fc017001e 0x860da801b0032 0xf7c35e809302b1)) (q (w 0x1ad4010867d00be 0xbd2010c6af002e 0x6600d82890032 0x4442e280470f29) (w 0x3d406e8055028a 0x2c03280f30d12 0x1a1401383e50d16 0x362005c019002e))) (q (q (w 0x9602e85670052 0xa601480dd01b1 0x1f401283df1282 0x9c27b80d1010a) (w 0x4440578093015a 0x96007800309aa 0x214444802900f9 0x13dc05780ad01a2)) (q (w 0x16a013c0270222 0xac08640298092 0xa436a83dd0da6 0xf7c36a402b81ee) (w 0x9c0158093005f 0xec00580250d9a 0x2e008800f002e 0xa200ec01d0221)))))) (q (q (q (q (w 0x3dc1ef868d0126 0x3c01d8685003a 0x2441cd857e803b 0xd340d285870792) (w 0x4e400281970326 0x19c3b680330f92 0x5842cf8207042e 0x8642cb819b0006)) (q (w 0x5c00e800f043a 0x64005801101da 0x42c06740038042 0xbc00780170076) (w 0x7c00b80030d9a 0x221a001c01f009a 0x32c086824b0b46 0x30403040058126))) (q (q (w 0x6c02c80090082 0x1c00a8013002e 0x7c0018285029a 0xefc07e804a800f) (w 0x43c12282f50002 0xf40168053010e 0x1440818077006a 0x5c1d680390182)) (q (w 0x600182850026 0x1ba2004c0a50005 0xbd41ef82c9006e 0x3e401182850086) (w 0x101c00b803b000a 0x40068009014e 0x21a40078003036a 0x6d4000800d002e)))) (w 0x2a4001801f000e 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h28 h44 h52 h56 h58 h59 h60 h62 h64 h80 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445874 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1129,Z2329,Z3866⟩,⟨(R u7 Z340 7),Z1428,Z2641,Z3983⟩,⟨(R (R Z597 u80 80) u108 108),(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57),(R Z4090 u48 48)⟩,⟨Z904,(R u101 (R u71 Z1997 71) 101),Z3386,Z904⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1244 57),(R Z2381 u126 126),Z3908⟩,⟨Z446,Z1500,Z2700,Z4007⟩,⟨Z685,Z1763,(R u121 Z2944 121),(R Z4118 u48 48)⟩,⟨Z945,(R u121 Z2093 121),Z3564,Z945⟩⟩,⟨⟨Z141,(R Z1313 u58 58),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3939⟩,⟨Z482,(R u96 Z1538 96),(R u62 Z2771 62),Z4028⟩,⟨(R u71 Z748 71),(R Z1868 u108 108),(R u121 Z3144 121),(R (R Z4152 u48 48) u63 63)⟩,⟨(R Z1017 u88 88),Z2168,Z3620,(R Z1017 u88 88)⟩⟩,⟨⟨Z293,(R (R Z1365 u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3960⟩,⟨Z529,(R u96 Z1588 96),(R u120 Z2841 120),Z4053⟩,⟨Z875,(R u101 (R Z1904 u69 69) 101),(R Z3261 u128 128),Z875⟩,⟨Z1064,(R u44 Z2232 44),Z3776,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),(R u62 Z2349 62),Z3875⟩,⟨(R (R Z386 u80 80) u88 88),(R u96 Z1437 96),Z2645,Z3989⟩,⟨Z609,Z1724,(R u121 Z2932 121),(R Z4102 u63 63)⟩,⟨Z908,(R u120 Z2049 120),Z3427,Z908⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1265 121),Z2415,Z3919⟩,⟨Z459,(R u62 Z1509 62),(R u101 Z2729 101),Z4011⟩,⟨Z697,Z1813,(R u121 Z2982 121),(R Z4131 u63 63)⟩,⟨Z956,(R u121 Z2106 121),Z3570,Z956⟩⟩,⟨⟨Z184,Z1328,(R u57 Z2503 57),Z3943⟩,⟨Z486,Z1553,Z2786,Z4036⟩,⟨Z759,(R u37 Z1879 37),(R u64 (R u62 Z3162 62) 64),Z759⟩,⟨(R Z1022 u88 88),(R u44 Z2174 44),Z3651,(R Z1022 u88 88)⟩⟩,⟨⟨(R u7 Z306 7),Z1384,Z2588,Z3967⟩,⟨Z540,Z1598,Z2858,Z4057⟩,⟨Z881,(R u101 Z1933 101),Z3323,Z881⟩,⟨Z1076,(R u60 (R u44 Z2243 44) 60),Z3786,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),Z2366,Z3881⟩,⟨(R u1 Z402 1),Z1475,Z2677,Z3993⟩,⟨Z631,Z1749,(R u121 Z2936 121),Z4106⟩,⟨Z913,Z2055,Z3456,Z913⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1276 121),Z2427,Z3923⟩,⟨Z472,(R u62 Z1519 62),(R u101 Z2738 101),Z4018⟩,⟨(R Z701 u80 80),Z1822,(R u121 Z3038 121),Z4135⟩,⟨Z968,Z2148,Z3577,Z968⟩⟩,⟨⟨Z188,Z1336,(R u121 Z2525 121),Z3949⟩,⟨Z499,(R (R Z1578 u32 32) u63 63),Z2798,Z4040⟩,⟨(R u65 Z847 65),(R u101 Z1889 101),Z3251,(R u65 Z847 65)⟩,⟨Z1032,(R Z2217 u108 108),Z3670,Z1032⟩⟩,⟨⟨(R u71 Z319 71),Z1390,Z2592,Z3971⟩,⟨(R u44 Z555 44),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u120 Z2897 120),(R Z4064 u63 63)⟩,⟨Z892,(R u101 Z1937 101),Z3335,Z892⟩,⟨Z1119,(R u101 Z2304 101),Z3824,Z1119⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1206 u32 32) u56 56),(R Z2376 u126 126),Z3902⟩,⟨(R u65 Z424 65),Z1496,(R u120 Z2686 120),Z4001⟩,⟨(R Z651 u69 69),Z1755,(R u121 Z2940 121),(R Z4113 u63 63)⟩,⟨Z924,Z2064,Z3515,Z924⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1288,Z2463,Z3928⟩,⟨Z478,(R u96 Z1529 96),Z2753,Z4024⟩,⟨(R u7 Z722 7),Z1857,Z3105,Z4142⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2164 u108 108),Z3593,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z287,Z1340,Z2541,(R Z3953 u48 48)⟩,⟨Z522,(R u96 Z1583 96),(R u120 Z2833 120),Z4044⟩,⟨Z864,(R u101 Z1896 101),Z3257,Z864⟩,⟨Z1056,(R Z2221 u108 108),Z3729,Z1056⟩⟩,⟨⟨(R u71 Z328 71),(R u96 Z1421 96),(R (R Z2616 u52 52) u59 59),(R Z3979 u63 63)⟩,⟨(R Z593 u80 80),(R u37 (R u1 Z1666 1) 37),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z4086⟩,⟨Z899,Z1957,Z3353,Z899⟩,⟨(R Z1124 u88 88),(R u101 Z2313 101),Z3835,(R Z1124 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1132 7),(R u62 Z2339 62),Z3868⟩,⟨(R u71 Z361 71),(R u96 Z1431 96),Z2642,Z3986⟩,⟨(R (R Z598 u80 80) u108 108),(R u101 (R u65 Z1703 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4092⟩,⟨Z905,(R u101 (R u71 Z1999 71) 101),Z3388,Z905⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2409,Z3914⟩,⟨Z452,Z1505,(R u37 Z2703 37),Z4008⟩,⟨Z688,Z1765,(R u121 Z2945 121),(R Z4119 u48 48)⟩,⟨Z948,(R u121 Z2096 121),Z3566,Z948⟩⟩,⟨⟨Z163,(R (R Z1314 u28 28) u58 58),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3940⟩,⟨Z483,(R u96 Z1540 96),(R u62 Z2773 62),Z4029⟩,⟨(R u71 Z749 71),(R Z1869 u108 108),(R u121 Z3149 121),Z4153⟩,⟨(R Z1018 u88 88),(R Z2169 u108 108),Z3632,(R Z1018 u88 88)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1366 u28 28) u59 59),Z2570,Z3961⟩,⟨Z532,(R u96 Z1589 96),Z2843,Z4054⟩,⟨Z877,Z1905,(R Z3262 u128 128),Z877⟩,⟨Z1067,(R u60 (R u44 Z2233 44) 60),Z3780,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1167 71),Z2356,Z3876⟩,⟨(R u1 Z389 1),(R Z1444 u124 124),Z2646,Z3990⟩,⟨Z611,Z1728,(R u121 Z2933 121),Z4103⟩,⟨Z909,(R u120 Z2051 120),Z3430,Z909⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),Z2418,Z3920⟩,⟨Z467,(R u62 Z1510 62),(R u101 Z2732 101),Z4012⟩,⟨Z698,Z1814,(R (R Z2998 u124 124) u126 126),Z4132⟩,⟨Z958,Z2112,Z3572,Z958⟩⟩,⟨⟨Z185,Z1330,(R u121 Z2516 121),Z3944⟩,⟨Z487,Z1564,(R u120 Z2791 120),Z4037⟩,⟨(R u65 Z840 65),(R u37 Z1880 37),(R u64 (R u62 Z3172 62) 64),(R u65 Z840 65)⟩,⟨Z1023,(R u44 Z2179 44),Z3663,Z1023⟩⟩,⟨⟨(R u7 Z315 7),Z1386,Z2589,Z3968⟩,⟨Z545,Z1605,(R u120 Z2886 120),(R Z4058 u48 48)⟩,⟨Z882,(R u101 Z1934 101),Z3327,Z882⟩,⟨Z1080,(R (R u44 Z2245 44) u48 48),Z3789,Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1177 u88 88),Z2368,Z3896⟩,⟨(R u65 Z415 65),Z1487,(R u120 Z2679 120),(R Z3998 u63 63)⟩,⟨Z635,Z1750,(R u121 Z2937 121),(R Z4107 u48 48)⟩,⟨Z914,(R u120 Z2056 120),Z3508,Z914⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1277 121),Z2430,Z3924⟩,⟨Z473,(R u62 Z1520 62),(R u101 Z2740 101),Z4021⟩,⟨(R Z702 u80 80),(R u44 Z1827 44),(R u121 Z3039 121),(R Z4139 u63 63)⟩,⟨Z969,Z2150,Z3579,Z969⟩⟩,⟨⟨Z190,Z1337,(R u121 Z2529 121),Z3950⟩,⟨Z503,(R u96 Z1580 96),(R Z2804 u126 126),Z4041⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),Z3253,(R u65 Z849 65)⟩,⟨Z1051,(R Z2218 u108 108),Z3699,Z1051⟩⟩,⟨⟨(R u71 Z320 71),Z1391,Z2593,Z3972⟩,⟨(R Z567 u28 28),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u120 Z2906 120) u128 128),Z4079⟩,⟨Z894,(R u101 Z1938 101),Z3337,Z894⟩,⟨Z1120,(R u101 Z2307 101),Z3825,Z1120⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1235,(R Z2378 u126 126),Z3904⟩,⟨(R u65 Z430 65),Z1497,Z2689,Z4004⟩,⟨Z652,Z1758,(R u121 Z2941 121),Z4114⟩,⟨Z926,(R u57 Z2067 57),Z3547,Z926⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1310 u28 28) u58 58),(R (R Z2482 u108 108) u128 128),Z3930⟩,⟨Z479,Z1532,(R u62 Z2758 62),Z4025⟩,⟨(R u71 Z742 71),Z1860,(R u62 (R u57 Z3112 57) 62),(R Z4146 u63 63)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2165 u108 108),Z3606,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z288,Z1341,(R (R Z2562 u52 52) u58 58),Z3954⟩,⟨Z523,(R u96 Z1584 96),(R u120 Z2834 120),Z4045⟩,⟨Z866,(R u101 Z1898 101),(R Z3258 u128 128),Z866⟩,⟨Z1058,Z2222,Z3756,Z1058⟩⟩,⟨⟨(R u71 Z330 71),Z1423,(R (R Z2618 u52 52) u59 59),Z3980⟩,⟨(R (R Z594 u80 80) u108 108),(R u37 (R u1 Z1672 1) 37),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4087⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),Z3382,Z901⟩,⟨(R Z1125 u88 88),(R u101 Z2316 101),Z3841,(R Z1125 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1137 7),(R u62 Z2346 62),Z3873⟩,⟨(R u71 Z364 71),(R u96 Z1432 96),Z2643,Z3987⟩,⟨Z599,(R u101 (R u65 Z1704 65) 101),(R u121 Z2930 121),Z4094⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),Z3390,Z906⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1248 57),Z2411,Z3915⟩,⟨Z456,Z1506,(R u37 Z2712 37),Z4009⟩,⟨Z695,Z1787,(R u121 Z2980 121),Z4120⟩,⟨Z950,(R u121 Z2100 121),Z3568,Z950⟩⟩,⟨⟨Z179,Z1319,Z2488,Z3941⟩,⟨Z484,Z1543,(R u120 Z2780 120),(R Z4033 u63 63)⟩,⟨(R u71 Z751 71),(R Z1870 u108 108),(R u121 Z3150 121),(R Z4157 u63 63)⟩,⟨(R Z1019 u88 88),Z2170,Z3645,(R Z1019 u88 88)⟩⟩,⟨⟨(R Z296 u69 69),Z1372,Z2583,Z3963⟩,⟨Z535,Z1592,Z2847,Z4055⟩,⟨Z878,(R u37 Z1910 37),Z3321,Z878⟩,⟨(R Z1070 u69 69),(R u60 (R u44 Z2237 44) 60),Z3783,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1169 71),Z2359,Z3877⟩,⟨(R u1 Z392 1),Z1469,(R u120 Z2674 120),Z3991⟩,⟨(R Z621 u5 5),Z1732,(R u121 Z2934 121),Z4104⟩,⟨Z910,(R u120 Z2053 120),Z3437,Z910⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1270 121),Z2420,Z3921⟩,⟨Z469,Z1517,(R u101 Z2734 101),(R Z4016 u63 63)⟩,⟨(R Z699 u80 80),Z1817,(R u121 Z3036 121),(R Z4133 u48 48)⟩,⟨Z964,Z2117,Z3574,Z964⟩⟩,⟨⟨Z186,Z1331,(R u121 Z2519 121),Z3947⟩,⟨Z491,Z1565,(R u120 Z2792 120),Z4038⟩,⟨(R u65 Z843 65),(R u37 Z1885 37),(R u64 (R u62 Z3173 62) 64),(R u65 Z843 65)⟩,⟨Z1025,Z2214,Z3665,Z1025⟩⟩,⟨⟨(R u7 Z316 7),Z1388,Z2590,Z3969⟩,⟨Z546,(R u96 Z1633 96),(R u120 Z2888 120),Z4059⟩,⟨Z884,(R u101 Z1935 101),Z3328,Z884⟩,⟨Z1083,Z2276,Z3792,Z1083⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1183,Z2370,Z3898⟩,⟨(R u65 Z418 65),Z1494,(R u120 Z2680 120),Z3999⟩,⟨(R Z646 u69 69),Z1752,(R u121 Z2938 121),Z4108⟩,⟨Z917,(R u120 Z2057 120),Z3509,Z917⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1279 121),Z2432,(R Z3925 u48 48)⟩,⟨Z476,(R u96 Z1527 96),(R u101 Z2742 101),Z4022⟩,⟨(R Z704 u80 80),(R u44 Z1833 44),(R u121 Z3040 121),(R Z4140 u48 48)⟩,⟨Z970,Z2152,Z3589,Z970⟩⟩,⟨⟨Z284,Z1338,(R u121 Z2532 121),Z3951⟩,⟨Z512,(R u96 Z1581 96),Z2806,Z4042⟩,⟨(R u65 Z851 65),(R u101 Z1892 101),Z3255,(R u65 Z851 65)⟩,⟨Z1053,(R Z2219 u108 108),Z3706,Z1053⟩⟩,⟨⟨(R u71 Z321 71),Z1392,Z2594,(R Z3973 u48 48)⟩,⟨Z575,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128),Z4080⟩,⟨Z895,(R u101 Z1939 101),Z3339,Z895⟩,⟨Z1122,(R u101 Z2310 101),Z3830,Z1122⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1239 57),(R Z2379 u126 126),Z3905⟩,⟨Z436,Z1498,(R u120 Z2692 120),Z4005⟩,⟨Z659,Z1760,(R u121 Z2942 121),Z4115⟩,⟨Z935,(R u57 Z2074 57),Z3550,Z935⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1311 u28 28) u58 58),(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z3937 u63 63)⟩,⟨Z480,Z1534,(R u62 Z2762 62),Z4026⟩,⟨(R u71 Z745 71),(R Z1865 u108 108),(R u121 Z3142 121),(R Z4147 u48 48)⟩,⟨Z999,(R Z2166 u108 108),Z3610,Z999⟩⟩,⟨⟨Z289,(R (R Z1363 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3955⟩,⟨Z525,(R u96 Z1585 96),(R u120 Z2836 120),(R Z4049 u63 63)⟩,⟨Z869,(R u101 Z1899 101),(R Z3259 u128 128),Z869⟩,⟨Z1060,(R u60 (R u44 Z2226 44) 60),Z3763,Z1060⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1425 96),(R (R Z2619 u52 52) u59 59),Z3981⟩,⟨(R (R Z595 u80 80) u108 108),(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4088⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),Z3384,Z902⟩,⟨(R Z1126 u88 88),(R u101 Z2317 101),Z3854,(R Z1126 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1139 7),(R u62 Z2348 62),Z3874⟩,⟨(R u71 Z367 71),Z1434,Z2644,Z3988⟩,⟨Z602,Z1712,(R u121 Z2931 121),(R Z4101 u63 63)⟩,⟨Z907,Z2048,Z3425,Z907⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1251 57),Z2414,Z3916⟩,⟨Z457,(R u62 Z1507 62),(R u37 Z2714 37),(R Z4010 u48 48)⟩,⟨Z696,Z1799,(R u121 Z2981 121),(R Z4130 u63 63)⟩,⟨Z952,(R u121 Z2102 121),Z3569,Z952⟩⟩,⟨⟨Z181,Z1326,(R u57 Z2490 57),Z3942⟩,⟨Z485,(R Z1551 u126 126),(R u120 Z2783 120),Z4034⟩,⟨(R Z754 u80 80),(R u37 Z1873 37),(R u64 (R u62 Z3160 62) 64),(R Z4161 u63 63)⟩,⟨(R Z1021 u88 88),(R u44 Z2172 44),Z3647,(R Z1021 u88 88)⟩⟩,⟨⟨(R Z298 u69 69),Z1375,Z2586,Z3964⟩,⟨Z538,Z1597,Z2850,Z4056⟩,⟨Z879,(R u101 Z1932 101),Z3322,Z879⟩,⟨(R Z1075 u69 69),(R u60 (R u44 Z2239 44) 60),Z3784,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1172 71),Z2362,Z3879⟩,⟨(R u1 Z398 1),Z1470,Z2676,(R Z3992 u48 48)⟩,⟨Z628,Z1734,(R u121 Z2935 121),Z4105⟩,⟨Z911,(R u120 Z2054 120),Z3446,Z911⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2424,Z3922⟩,⟨Z470,(R u62 Z1518 62),(R u101 Z2736 101),Z4017⟩,⟨(R Z700 u80 80),Z1818,(R u121 Z3037 121),Z4134⟩,⟨Z967,(R u44 Z2128 44),Z3575,Z967⟩⟩,⟨⟨Z187,Z1335,(R u121 Z2523 121),Z3948⟩,⟨Z493,(R (R Z1577 u32 32) u63 63),(R u120 Z2795 120),Z4039⟩,⟨(R u65 Z845 65),(R u37 (R Z1888 u5 5) 37),(R u62 (R Z3183 u58 58) 62),(R u65 Z845 65)⟩,⟨Z1028,Z2215,Z3668,Z1028⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1389,Z2591,Z3970⟩,⟨(R u44 Z550 44),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u120 Z2891 120),Z4060⟩,⟨Z891,(R u101 Z1936 101),Z3333,Z891⟩,⟨Z1108,(R u37 Z2285 37),Z3823,Z1108⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1194,Z2373,Z3900⟩,⟨(R u65 Z421 65),Z1495,(R u120 Z2685 120),Z4000⟩,⟨(R Z647 u69 69),Z1753,(R u121 Z2939 121),Z4109⟩,⟨Z922,Z2059,Z3512,Z922⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1280 121),Z2434,(R Z3926 u48 48)⟩,⟨Z477,(R u96 Z1528 96),Z2748,Z4023⟩,⟨(R u7 Z716 7),Z1845,(R u121 Z3041 121),Z4141⟩,⟨(R (R Z992 u28 28) u52 52),Z2161,Z3591,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z285,Z1339,Z2537,Z3952⟩,⟨Z515,(R u96 Z1582 96),(R (R Z2830 u56 56) u63 63),(R Z4043 u48 48)⟩,⟨Z859,(R u101 Z1895 101),Z3256,Z859⟩,⟨Z1054,(R Z2220 u108 108),Z3725,Z1054⟩⟩,⟨⟨(R u71 Z327 71),Z1393,(R (R Z2615 u52 52) u59 59),Z3975⟩,⟨Z580,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z4083⟩,⟨Z897,(R u101 Z1940 101),Z3351,Z897⟩,⟨(R Z1123 u88 88),(R u101 Z2311 101),Z3833,(R Z1123 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R Z2380 u126 126),Z3906⟩,⟨Z440,Z1499,(R Z2697 u124 124),Z4006⟩,⟨Z675,Z1761,(R u121 Z2943 121),Z4116⟩,⟨Z944,Z2086,Z3563,Z944⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1312 u28 28) u58 58),(R (R Z2485 u80 80) u128 128),(R Z3938 u63 63)⟩,⟨Z481,(R u96 Z1537 96),(R u62 Z2770 62),(R Z4027 u48 48)⟩,⟨(R u71 Z746 71),(R Z1866 u108 108),(R u121 Z3143 121),(R Z4148 u48 48)⟩,⟨Z1016,(R Z2167 u108 108),Z3613,Z1016⟩⟩,⟨⟨Z290,(R (R Z1364 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),(R Z3959 u63 63)⟩,⟨Z526,(R u96 Z1586 96),(R u120 Z2837 120),Z4052⟩,⟨Z873,(R u101 Z1901 101),(R Z3260 u128 128),Z873⟩,⟨Z1062,(R u60 (R u44 Z2231 44) 60),Z3775,Z1062⟩⟩,⟨⟨Z334,(R u96 Z1426 96),Z2630,Z3982⟩,⟨(R Z596 u108 108),(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),(R Z4089 u48 48)⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),Z3385,Z903⟩,⟨(R Z1128 u88 88),Z2325,Z3861,(R Z1128 u88 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
