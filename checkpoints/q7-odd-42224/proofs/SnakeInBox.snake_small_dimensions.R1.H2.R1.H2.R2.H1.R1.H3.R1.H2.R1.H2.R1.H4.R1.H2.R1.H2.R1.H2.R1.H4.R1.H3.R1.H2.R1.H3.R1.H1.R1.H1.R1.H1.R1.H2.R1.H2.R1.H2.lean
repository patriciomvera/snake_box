import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2462620 : Store4 := (node (node (node (node (node (lf 286739) (lf 1794253) (lf 508967238280806448) (lf 126456320278586)) (node (lf 18143619751945) (lf 120960574963908) (lf 17249050845) (lf 131955757547606)) (node (lf 128655344124075) (lf 105785658228184424664121374) (lf 3211583) (lf 128655344124075)) (node (lf 35738356244511) (lf 7315742819) (lf 1695768) (lf 35738356244511))) (node (node (lf 10537279629) (lf 15906480325) (lf 1007667) (lf 16912449600)) (node (lf 4228112407) (lf 123159866687688) (lf 9445881518900173848766) (lf 139654083887216)) (node (lf 7449468967) (lf 141302345490649) (lf 3178833) (lf 7449468967)) (node (lf 4362469408) (lf 62129722662989) (lf 1278031) (lf 4362469408))) (node (node (lf 5435957261) (lf 53331750363153) (lf 8523800663) (lf 125357748158536)) (node (lf 123705863954589) (lf 68725987057749) (lf 3178761) (lf 123705863954589)) (node (lf 35737416605713) (lf 1876069) (lf 3244399) (lf 35737416605713)) (node (lf 125908377247941) (lf 130307900350637) (lf 647208) (lf 125908377247941))) (node (node (lf 5570224147) (lf 102157552558725185994768402) (lf 8255135803) (lf 1695864)) (node (lf 56627600613411) (lf 123709890863261) (lf 3277083) (lf 56627600613411)) (node (lf 1531963) (lf 531485236082262054) (lf 14227767303) (lf 1531963)) (node (lf 43985364631620) (lf 69826438324327) (lf 117659287601196) (lf 43985364631620)))) (node (node (node (lf 13154484360) (lf 128657491869900) (lf 132507192074449) (lf 139650460008506)) (node (lf 17593863929864) (lf 531476438915366934) (lf 69826438225983) (lf 15033368672)) (node (lf 59926672416805) (lf 140202833862815) (lf 3178821) (lf 59926672416805)) (node (lf 69823216705583) (lf 16040960235) (lf 15301640216) (lf 69823216705583))) (node (node (lf 647185) (lf 8707854109071898083468) (lf 549504032302579762) (lf 14227767363)) (node (lf 10671579287) (lf 8255152219) (lf 141304358904033) (lf 10671579287)) (node (lf 16040452267) (lf 9445746397715736690848) (lf 3178845) (lf 16040452267)) (node (lf 811075) (lf 62129722466349) (lf 15033663584) (lf 811075))) (node (node (lf 5436088337) (lf 101553901283135817486237712) (lf 2089207) (lf 14227767375)) (node (lf 2617548835) (lf 12839492374438441861196) (lf 3162383) (lf 2617548835)) (node (lf 62126769446953) (lf 59380406698020) (lf 3252619) (lf 62126769446953)) (node (lf 56630687899719) (lf 132507057823917) (lf 15033172008) (lf 56630687899719))) (node (node (lf 151738241974293) (lf 1744981) (lf 17114816747) (lf 17047347326)) (node (lf 10847144907794593103878) (lf 139103053717661) (lf 3326241) (lf 10847144907794593103878)) (node (lf 549471593488007194) (lf 8781695141208057757862) (lf 16107044871) (lf 549471593488007194)) (node (lf 114912455614661) (lf 110621361574202983892762670) (lf 11543707692) (lf 114912455614661)))) (node (node (node (lf 581639) (lf 7315529805) (lf 9445818464107209818288) (lf 1695808)) (node (lf 10537361549) (lf 9076798002144061571270) (lf 572024230268092478) (lf 15301804132)) (node (lf 486415151055273996) (lf 53332690051153) (lf 3227975) (lf 486415151055273996)) (node (lf 17114325179) (lf 1941613) (lf 16912449560) (lf 17114325179))) (node (node (lf 9961593105864873607174) (lf 778319) (lf 2056403) (lf 15435874371)) (node (lf 53328528793625) (lf 6376087579) (lf 3162371) (lf 53328528793625)) (node (lf 26941189365801) (lf 7181475939) (lf 3211615) (lf 26941189365801)) (node (lf 55531042086981) (lf 68726792233005) (lf 1278072) (lf 55531042086981))) (node (node (lf 10805715081) (lf 132506252353737) (lf 8523849851) (lf 15034081376)) (node (lf 6644129827) (lf 139103322218715) (lf 3293455) (lf 6644129827)) (node (lf 132503030849709) (lf 1062977070778040516) (lf 1277959) (lf 132503030849709)) (node (lf 127008023060679) (lf 139104127590605) (lf 16912449576) (lf 127008023060679))) (node (node (lf 47830836387863) (lf 50583239802900) (lf 16846119099) (lf 126458065109076)) (node (lf 22542538801160) (lf 53332690034775) (lf 3211559) (lf 22542538801160)) (node (lf 2072763) (lf 132506789404901) (lf 1277976) (lf 2072763)) (node (lf 647245) (lf 140203907735727) (lf 12482797626) (lf 647245)))) (node (node (node (lf 40134926082057) (lf 7315496973) (lf 974931) (lf 15301640256)) (node (lf 4228128799) (lf 119311441764553) (lf 9445881521099734106334) (lf 138553901154406)) (node (lf 4228259887) (lf 53332622934048) (lf 3244363) (lf 4228259887)) (node (lf 4362584112) (lf 68726792478821) (lf 12483526714) (lf 4362584112))) (node (node (lf 1695919) (lf 1827023) (lf 8523817079) (lf 17046683715)) (node (lf 53330676293657) (lf 1810525) (lf 3252619) (lf 53330676293657)) (node (lf 62126769446959) (lf 15504023779) (lf 3178861) (lf 62126769446959)) (node (lf 125907840344261) (lf 132507057873125) (lf 12482723880) (lf 125907840344261))) (node (node (lf 3422724115) (lf 6107603027) (lf 8523833451) (lf 15436734566)) (node (lf 55528357404707) (lf 123709890928845) (lf 3277079) (lf 55528357404707)) (node (lf 3959840803) (lf 1892455) (lf 524295) (lf 3959840803)) (node (lf 1646665) (lf 1957999) (lf 11543273516) (lf 1646665))) (node (node (lf 14362591383) (lf 121510330785989) (lf 8389607532) (lf 139652204838996)) (node (lf 58827831877675) (lf 69825498701855) (lf 3195179) (lf 58827831877675)) (node (lf 2072733) (lf 128108541542600) (lf 524312) (lf 2072733)) (node (lf 876623) (lf 62129856946225) (lf 116560715481146) (lf 876623))))) (node (node (node (node (lf 548883) (lf 1794255) (lf 62129789599792) (lf 131953878499386)) (node (lf 17593863946260) (lf 120960776315076) (lf 1153060609606910172) (lf 14362280022)) (node (lf 1417261) (lf 105785658223678075989245982) (lf 3277119) (lf 1417261)) (node (lf 69823350956091) (lf 7315742763) (lf 14227767320) (lf 69823350956091))) (node (node (lf 112710479126669) (lf 13758931085) (lf 811091) (lf 17046683712)) (node (lf 6375596055) (lf 1794139) (lf 9408965512754617893054) (lf 16912449656)) (node (lf 7449600047) (lf 9445746397716005191888) (lf 3211601) (lf 7449600047)) (node (lf 565315) (lf 62129722662957) (lf 1695900) (lf 565315))) (node (node (lf 2214731785) (lf 62127843385361) (lf 7986798679) (lf 13422755912)) (node (lf 123705863938193) (lf 68725987057741) (lf 3178765) (lf 123705863938193)) (node (lf 62126769446957) (lf 55531981545509) (lf 3285391) (lf 62126769446957)) (node (lf 15369609413) (lf 139104127639725) (lf 1695784) (lf 15369609413))) (node (node (lf 3025491222364862709779) (lf 14430150867) (lf 17114833147) (lf 16912449615)) (node (lf 56628003282983) (lf 139103322218653) (lf 3326235) (lf 56628003282983)) (node (lf 549473243359494186) (lf 531481387455791142) (lf 14362001415) (lf 549473243359494186)) (node (lf 40136872591368) (lf 69826438291503) (lf 123156845821996) (lf 40136872591368)))) (node (node (node (lf 73735) (lf 1679437) (lf 141303419347177) (lf 548928)) (node (lf 1270064574955216914) (lf 531472590289027094) (lf 572024230805094494) (lf 138553498501216)) (node (lf 216197523944275980) (lf 140202699612375) (lf 3195205) (lf 216197523944275980)) (node (lf 69823216705567) (lf 15906726115) (lf 15435874328) (lf 69823216705567))) (node (node (lf 253959) (lf 1695823) (lf 2056439) (lf 14362001475)) (node (lf 14966841503) (lf 6241869851) (lf 141304224686305) (lf 14966841503)) (node (lf 12819226791) (lf 9445746396616225063072) (lf 3195229) (lf 12819226791)) (node (lf 1613893) (lf 68726792429645) (lf 15302099044) (lf 1613893))) (node (node (lf 2951695242168969035784) (lf 101553901350691461298487312) (lf 16577781975) (lf 14228774996)) (node (lf 2885984291) (lf 12839492372788973043788) (lf 3211535) (lf 2885984291)) (node (lf 62125695639569) (lf 55531914428452) (lf 3187075) (lf 62125695639569)) (node (lf 98530627489893313900199942) (lf 139104396091597) (lf 15301640232) (lf 98530627489893313900199942))) (node (node (lf 1237015) (lf 51132995624981) (lf 17114816731) (lf 117661971955796)) (node (lf 15503581351) (lf 9298167940976811344028) (lf 3178789) (lf 15503581351)) (node (lf 1126004372998013082) (lf 9076843046387410583718) (lf 983047) (lf 1126004372998013082)) (node (lf 128107668906121) (lf 132507192090855) (lf 138550008840236) (lf 128107668906121)))) (node (node (node (lf 1122313) (lf 6241755205) (lf 9445818464106941382832) (lf 14227767360)) (node (lf 990879889489084556) (lf 9076798002144061571222) (lf 572022031244836926) (lf 138553766936676)) (node (lf 1062946280693907596) (lf 53332690051105) (lf 3342663) (lf 1062946280693907596)) (node (lf 17114325167) (lf 62129722712165) (lf 17046683672) (lf 17114325167))) (node (node (lf 1302673) (lf 909391) (lf 1859795) (lf 16107044931)) (node (lf 53330676293663) (lf 14967087323) (lf 3187075) (lf 53330676293663)) (node (lf 35737416622125) (lf 6778806307) (lf 3277151) (lf 35737416622125)) (node (lf 11953868503918762827842) (lf 110016824881924623630630988) (lf 16912711804) (lf 11953868503918762827842))) (node (node (lf 11879587985) (lf 132506252353681) (lf 8389615723) (lf 15301640271)) (node (lf 3615787041520735256611) (lf 123709890977949) (lf 3326223) (lf 3615787041520735256611)) (node (lf 132503030833297) (lf 129757943210210) (lf 327687) (lf 132503030833297)) (node (lf 117661570236615) (lf 130307497500845) (lf 17046683688) (lf 117661570236615))) (node (node (lf 10256777031044749778950) (lf 46734747664404) (lf 2072701) (lf 131955623329876)) (node (lf 26391030841352) (lf 69825498701915) (lf 3227943) (lf 26391030841352)) (node (lf 12550774941) (lf 128108608659657) (lf 327704) (lf 12550774941)) (node (lf 745549) (lf 140203773485287) (lf 109963645616186) (lf 745549)))) (node (node (node (lf 9740205152083120300038) (lf 14027432133) (lf 974899) (lf 15435874368)) (node (lf 6375612447) (lf 123709622509769) (lf 9445881521099734106302) (lf 139653412798566)) (node (lf 7449485359) (lf 53332622835744) (lf 3260747) (lf 7449485359)) (node (lf 4362584096) (lf 59930565189677) (lf 1278016) (lf 4362584096))) (node (node (lf 113261375897744) (lf 1958095) (lf 8121147495) (lf 13422420040)) (node (lf 53330676293649) (lf 53332555817045) (lf 3285391) (lf 53330676293649)) (node (lf 35737416605737) (lf 15772459235) (lf 3195245) (lf 35737416605737)) (node (lf 125908377215173) (lf 139104396091627) (lf 524328) (lf 125908377215173))) (node (node (lf 5570207763) (lf 5704933395) (lf 8523833435) (lf 16107044943)) (node (lf 55528357437477) (lf 139103322218709) (lf 3326231) (lf 55528357437477)) (node (lf 3959840787) (lf 61029808365607) (lf 548871) (lf 3959840787)) (node (lf 44535120453701) (lf 69826572574827) (lf 11543371820) (lf 44535120453701))) (node (node (lf 18143619768341) (lf 990910679573217476) (lf 8389607516) (lf 123159664394326)) (node (lf 10994736874783114616866) (lf 69825364451415) (lf 3309867) (lf 10994736874783114616866)) (node (lf 138550948757660) (lf 131957033582792) (lf 548888) (lf 138550948757660)) (node (lf 876635) (lf 62129722499121) (lf 117660227125306) (lf 876635))))) (node (node (node (node (lf 1161964990027153414) (lf 1925327) (lf 62129655382064) (lf 12483231802)) (node (lf 13745371906056) (lf 1761367) (lf 2089087) (lf 138552827412566)) (node (lf 59926672416811) (lf 140202833862875) (lf 3309887) (lf 59926672416811)) (node (lf 69823350956079) (lf 7449960547) (lf 14362001432) (lf 69823350956079))) (node (node (lf 112711552966797) (lf 15906611405) (lf 811059) (lf 13422362691)) (node (lf 6375858207) (lf 6376104027) (lf 141304359002353) (lf 17046683768)) (node (lf 11879702695) (lf 9445746397716005191840) (lf 3195219) (lf 11879702695)) (node (lf 581699) (lf 68727060930637) (lf 14228357204) (lf 581699))) (node (node (lf 5435957257) (lf 62128917192721) (lf 17114783975) (lf 138551887888456)) (node (lf 123156108132508) (lf 68725718556749) (lf 3195149) (lf 123156108132508)) (node (lf 62125695672337) (lf 59930162274341) (lf 3309935) (lf 62125695672337)) (node (lf 15369674949) (lf 139104396091621) (lf 14227767336) (lf 15369674949))) (node (node (lf 46730922074131) (lf 14698586323) (lf 16980599019) (lf 16913129596)) (node (lf 10846892702916925472774) (lf 139103053717709) (lf 3178785) (lf 10846892702916925472774)) (node (lf 549473243359494170) (lf 9076870068535266394310) (lf 15033171975) (lf 549473243359494170)) (node (lf 43985364631560) (lf 110620845065368920025317422) (lf 125355869110316) (lf 43985364631560)))) (node (node (node (lf 188423) (lf 5436448837) (lf 9445818464107210014928) (lf 13422362688)) (node (lf 1270064576834289691) (lf 531476438915268630) (lf 572024230805094462) (lf 139653010145376)) (node (lf 486415151055323172) (lf 8265145767599913156766) (lf 3227973) (lf 486415151055323172)) (node (lf 11732417495893935505438) (lf 16846266603) (lf 16107044888) (lf 11732417495893935505438))) (node (node (lf 647199) (lf 663631) (lf 2023651) (lf 15033172035)) (node (lf 1318945) (lf 6376087635) (lf 141304291885296) (lf 1318945)) (node (lf 16040452263) (lf 1859683) (lf 3244381) (lf 16040452263)) (node (lf 55530505183301) (lf 68726792429613) (lf 15436316774) (lf 55530505183301))) (node (node (lf 10805715085) (lf 132505178579145) (lf 2023655) (lf 14362001487)) (node (lf 2886000675) (lf 12839492374438441812044) (lf 3244303) (lf 2886000675)) (node (lf 62126769446929) (lf 59380406452260) (lf 3219847) (lf 62126769446929)) (node (lf 98531217785703672605851654) (lf 139104396091565) (lf 16107044904) (lf 98531217785703672605851654))) (node (node (lf 17044108140563) (lf 51132995510293) (lf 17114816699) (lf 123159530176596)) (node (lf 15436464295) (lf 9298167940976408625308) (lf 3195173) (lf 15436464295)) (node (lf 1532077) (lf 9076870068535266164902) (lf 16912449543) (lf 1532077)) (node (lf 8560262142083443769540) (lf 140203907735787) (lf 139649520484396) (lf 8560262142083443769540)))) (node (node (node (lf 22541666230281) (lf 7315497029) (lf 9445818463007429755056) (lf 14362001472)) (node (lf 2214846491) (lf 9076798001593970114710) (lf 140204578824415) (lf 139653278580836)) (node (lf 1433647) (lf 53332555735073) (lf 3162443) (lf 1433647)) (node (lf 17114325151) (lf 68727060930667) (lf 1277992) (lf 17114325151))) (node (node (lf 1433745) (lf 1712335) (lf 137455464104146) (lf 983107)) (node (lf 35736342700049) (lf 16846135515) (lf 3195139) (lf 35736342700049)) (node (lf 35737416622121) (lf 7181492323) (lf 3318163) (lf 35737416622121)) (node (lf 11953940561512800755778) (lf 110016382146554406048989228) (lf 17046929534) (lf 11953940561512800755778))) (node (node (lf 14027202705) (lf 1728595) (lf 8389615707) (lf 15302516836)) (node (lf 24741763391523) (lf 139103053766869) (lf 3227925) (lf 24741763391523)) (node (lf 97318457409680) (lf 127558718603460) (lf 11543085063) (lf 97318457409680)) (node (lf 126457663258823) (lf 139104127393965) (lf 102266124582956) (lf 126457663258823))) (node (node (lf 10256777031044682629126) (lf 50583239688212) (lf 68727732019293) (lf 14228062292)) (node (lf 26391030824968) (lf 53332690034719) (lf 3309863) (lf 26391030824968)) (node (lf 1417373) (lf 132506789404873) (lf 11543085080) (lf 1417373)) (node (lf 876621) (lf 8855513644349823500462) (lf 12482895930) (lf 876621)))) (node (node (node (lf 13422952585) (lf 15906513101) (lf 1007715) (lf 16107044928)) (node (lf 2080595991) (lf 123709622493385) (lf 9445881521099733975230) (lf 16107110512)) (node (lf 4228243499) (lf 53332488618016) (lf 3293515) (lf 4228243499)) (node (lf 35738289045536) (lf 68726792478765) (lf 1278019) (lf 35738289045536))) (node (node (lf 1187857) (lf 1712209) (lf 8121147479) (lf 116561655005256)) (node (lf 10625756950164884619280) (lf 68725987057755) (lf 3326211) (lf 10625756950164884619280)) (node (lf 26941055115281) (lf 15772475619) (lf 3309933) (lf 26941055115281)) (node (lf 14295834821) (lf 132507057873069) (lf 548904) (lf 14295834821))) (node (node (lf 1812127763) (lf 6107619411) (lf 8523833403) (lf 16107823216)) (node (lf 1315106069726666786) (lf 123709890928797) (lf 3195163) (lf 1315106069726666786)) (node (lf 1564839) (lf 61029808136231) (lf 13422362631) (lf 1564839)) (node (lf 40136939708425) (lf 69826572574823) (lf 13892943916) (lf 40136939708425))) (node (node (lf 13745439023113) (lf 120960776315090) (lf 68727664902236) (lf 125358687682646)) (node (lf 10994736881380318601250) (lf 69825364418591) (lf 3326251) (lf 10994736881380318601250)) (node (lf 1564735) (lf 1925227) (lf 13422362648) (lf 1564735)) (node (lf 12175328519692063703106) (lf 62129789829200) (lf 123157785346106) (lf 12175328519692063703106))))) (node (node (node (node (lf 1613965) (lf 1925339) (lf 132507192107241) (lf 138550948364346)) (node (lf 17593863946248) (lf 531476438915366982) (lf 69827243663423) (lf 125359358771296)) (node (lf 59926403964965) (lf 140202833862871) (lf 3350935) (lf 59926403964965)) (node (lf 69823350956063) (lf 7449960491) (lf 15033171992) (lf 69823350956063))) (node (node (lf 385041) (lf 15906480269) (lf 679987) (lf 1695811)) (node (lf 12819112095) (lf 6241869907) (lf 141304359002337) (lf 139654889193596)) (node (lf 12819243183) (lf 9445746397716005126304) (lf 3293523) (lf 12819243183)) (node (lf 680003) (lf 68727060930605) (lf 14362574934) (lf 680003))) (node (node (lf 3288604689) (lf 101553310987325458780586000) (lf 17114783959) (lf 139651399532616)) (node (lf 123156108116112) (lf 12839366271999406669900) (lf 3326221) (lf 123156108116112)) (node (lf 35737416572945) (lf 59380406698052) (lf 3342703) (lf 35737416572945)) (node (lf 1630279) (lf 132507057823949) (lf 14362001448) (lf 1630279))) (node (node (lf 151738241949714) (lf 14698602707) (lf 16980599003) (lf 17046683727)) (node (lf 10847144907794660253702) (lf 121510330736797) (lf 3277089) (lf 10847144907794660253702)) (node (lf 549473243359428634) (lf 9076870068535266394278) (lf 15301640199) (lf 549473243359428634)) (node (lf 43985364615176) (lf 110621361578709332567638062) (lf 131952938975276) (lf 43985364615176)))) (node (node (node (lf 319495) (lf 6241787981) (lf 9445818464107210014896) (lf 647232)) (node (lf 119859250970779) (lf 122610110881943) (lf 572024230804963390) (lf 131956697071716)) (node (lf 486415151055323148) (lf 1843297) (lf 3211591) (lf 486415151055323148)) (node (lf 11732696719070832476190) (lf 16040943787) (lf 983064) (lf 11732696719070832476190))) (node (node (lf 647215) (lf 647239) (lf 2056419) (lf 15301640259)) (node (lf 35736342749209) (lf 8255168603) (lf 141304157569248) (lf 35736342749209)) (node (lf 1450033) (lf 6913040483) (lf 3277149) (lf 1450033)) (node (lf 55531042054213) (lf 59930162339885) (lf 16107405424) (lf 55531042054213))) (node (node (lf 11879456909) (lf 132506252353741) (lf 2056315) (lf 15033172047)) (node (lf 3422871587) (lf 123709890978005) (lf 3260687) (lf 3422871587)) (node (lf 91882494582086001678942224) (lf 130307497681093) (lf 196615) (lf 91882494582086001678942224)) (node (lf 98531217821735768159698950) (lf 132507057627309) (lf 983080) (lf 98531217821735768159698950))) (node (node (lf 47830433718291) (lf 50583239802948) (lf 16846250171) (lf 125358553464916)) (node (lf 26391030841380) (lf 1826911) (lf 3227941) (lf 26391030841380)) (node (lf 1532061) (lf 9076870067985174806694) (lf 17046683655) (lf 1532061)) (node (lf 7969930299079227113608) (lf 140203907735783) (lf 12482773050) (lf 7969930299079227113608)))) (node (node (node (lf 40134926016521) (lf 7315628109) (lf 1007735) (lf 15033172032)) (node (lf 2214846487) (lf 123709622509781) (lf 140204578693311) (lf 15436021862)) (node (lf 3288719403) (lf 53332622934096) (lf 3195211) (lf 3288719403)) (node (lf 35738356162593) (lf 62129722712109) (lf 11544002604) (lf 35738356162593))) (node (node (lf 1695889) (lf 1695943) (lf 2023543) (lf 16912449603)) (node (lf 53328528744465) (lf 14967070931) (lf 3227907) (lf 53328528744465)) (node (lf 62125695688745) (lf 6913024035) (lf 3342687) (lf 62125695688745)) (node (lf 11953940565911115702338) (lf 110016824868412175078228012) (lf 11543085096) (lf 11953940565911115702338))) (node (node (lf 1543675923) (lf 5839167571) (lf 8389615675) (lf 15435874383)) (node (lf 55528088969251) (lf 121510733455517) (lf 3227927) (lf 55528088969251)) (node (lf 131953275027600) (lf 129757741859012) (lf 12482723847) (lf 131953275027600)) (node (lf 126458200178887) (lf 9298240007368015970476) (lf 11543248940) (lf 126458200178887))) (node (node (lf 14429708439) (lf 119311307530437) (lf 68727664902236) (lf 138552693194836)) (node (lf 32438613270563) (lf 69825498701911) (lf 3326247) (lf 32438613270563)) (node (lf 2072749) (lf 132506789388489) (lf 12482723864) (lf 2072749)) (node (lf 745551) (lf 1974385) (lf 13893058618) (lf 745551)))) (node (node (node (lf 147339658526733) (lf 14832738501) (lf 1007699) (lf 983104)) (node (lf 4228112411) (lf 119311374647496) (lf 9445881521099197104318) (lf 138554572243056)) (node (lf 4228243495) (lf 123710025212121) (lf 3342667) (lf 4228243495)) (node (lf 35738289045536) (lf 68727060930661) (lf 13423050824) (lf 35738289045536))) (node (node (lf 2214731789) (lf 62128917192777) (lf 8523800679) (lf 117661166649416)) (node (lf 10625756967207516225552) (lf 68725718605909) (lf 3350935) (lf 10625756967207516225552)) (node (lf 62125695672361) (lf 128658297356515) (lf 3211631) (lf 62125695672361)) (node (lf 15369576645) (lf 139104127639781) (lf 13422362664) (lf 15369576645))) (node (node (lf 3422740499) (lf 5839151123) (lf 8255266875) (lf 983119)) (node (lf 1368103) (lf 139103322218701) (lf 3244315) (lf 1368103)) (node (lf 135252682260630) (lf 531485236082262086) (lf 1695751) (lf 135252682260630)) (node (lf 44535120437257) (lf 69826572574767) (lf 116559775957036) (lf 44535120437257))) (node (node (lf 18143619768329) (lf 118761551708356) (lf 8389492828) (lf 126458199326806)) (node (lf 128654538801323) (lf 105784551419033653416149022) (lf 3178801) (lf 128654538801323)) (node (lf 35738356244527) (lf 7449976939) (lf 647192) (lf 35738356244527)) (node (lf 1695949) (lf 62129789829168) (lf 125356808634426) (lf 1695949))))))
set_option maxRecDepth 524288 in
private def p2462620 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14923d2c25704b601d23d1c2bb0f3209cc3d08525049206d418d8331060610a4037815909711e86138821304e51e7e25d852f05911e763c784c9099e14a429982ff04ae1b3c138821305911e6e27880e88f33069c0d182728f2f02bc0c0819a8f2b1dbc264850903691e4e09a817f03311e4631184a50c39062e22e878b0316020a3c7c259054a09c20c5c45d0146062a3c6c4c909961424053825b04e209cc10981b48f17026404d848e8f1308cc118848a8f0f035407a434381ae029c12d8429068609ca3c2c5c304111de63bc86a28f070524077478187ba10fc245477f87260cc41a442bb84b20aec138477d87b60e4c1ff418b8316123a176c1b905d91dee0c1854a8ef305e42d8477783720dcc1a84775869203bc19680df06cd1d860c187608ee7037c035815e8ee31844104476f801a002c042476d830a061c25e476b88ba060c37147698b2e16b439e85aa8ecf036c1a44765817216a23b1c0b9033d1d8622e875c8ebf060c0cc46e388821b8a3aec43f07ba12323a9c4bd0a2207323a8c32f06c51c5e0d7871685e70bcc17c86ca8e0f005405b8088866f03dc19b80d28dd3096c138454d8562022a2a5c13b0331152600c8706839f08bc26981ce8a77050c202453581b603d2295c5c10b7a1ad2293c139072a1b2a283c4510e92066c0cc847b01360a9417f8047097e14da216c33b086905ae0c8816a86db0ccc214436986d210b41b644b3813212ca0ebc23703ad074e11b81d283ab08dc0ea41cf845e073a0e6c22f0399072e11781ca839f06940e741cd834a07320e5c1a503950016283800489fb141c27e44f78a0e13da274c50709d1138e28384e289b7141c26d44c78a0e131a130c53504c107f629a81fc806314d401844f38a9213ca277c54909dd135e2a484d689ab152426a45118a921442266c54d099914962a686e8814f1534053451d8a9a14ea285c54d0a5513462a6850a898b153426244c98a961322130c52704c11336292826083fb14740fe403189a200c2264c4c9006112f62668030800b12f400244b3845a12ca37cc7510ea5145e1198516866b06a419a46c18bee1b021fac4a50df103a600780e881cb003c07240e7801e039a130c1a704c10f9e11983e6849308b412441b5834606d21f2c23307c90fa611983e8860708c418142ff84620bfa180c231060106de0d181b68367068c0d9401b8016006a0e7c011039d073600881cc839700440e54247845a091a125c22d049501d6006807480e70034039418d83220632186c23b07e904a611c830c81ff04a407f46c987ba0cbc1b04543889607441b244cf899e00c20c6c44908da128a0a5c48d07fe04dc24583ff014a052c2a1818c896b0bfc0fe86c90a61029e25a800480a7014c0534153860e094414d832282a3054c0a8803a89bf022c0b444b78116001425b84de8a2f07f41f285170a9a14fa3adc45108ed1d6601884c90a961392380c3f3093513b62a684ec8a871c0401844cf8a86133a360c6c10b311d5e1ba83ef08250a4e223830705360a4c24e475584ae09ba3a9c413082a08941c482088d6301ac14444a183261ac224fc4a10856127a3a8c23b046a104a3a7c47b083e09ba3a6c25705151d2e11f840485db0ddc1a842eb85da0804175474588a211ea1c7c3390e8903fe1c780fe85e3097417882868e93114424744b18a9612c4002450d8a9214323a3c19109351d1622283ef06c9147e28f81fc8e87037c0af474181da057a39fc2dd053a0a0a39ec0db0ddd0cd619a83370d5d1cee20f82708e3f06bc38f473983561cde1c883568e6b03841b1473383920d8a27fc4ff0061132e26580308e630cbc1af472f88c61c82396c0310a42152c264472b84ae09c2111c22306ad1ca609d81a08e4f0dc41a94725803203d2391c23f06391c860bc85b48a3314640fe471f865e0d1a38ec1af06991c6e06f80ee8e3302e404147178696108c139471582920682389c1af04e91c4600c80888e1f050c0cc451b8a5e12ee0fe84bb0a351c36054808e8e17006404241bf837e0d52384c47d083a0d22383c23f03c91c161a4841d08f112ce02480ef01ea047c01884c90966139429080bd0032091a381c031031e1c0626785430a051bfe1cf84788383070413d46fd867206ec1b983548df70f2c20646f987da1bde1dd840c8deb02b40cd46f387720cec1a846d788c61b5a378c3cb04111456259851503f91bbe1978348818f114423c40c5818a00cc06346ed84ae0a22249c1e3008a0782248c493082e1242210c42108f51bae0dd83508dd3145c0fe46e7894e1b96183844709390a4e21882928dc70bdc24746e1821604441c180fc8dbf0b0418e422186720d4210fc221043e120a36ec3f100751b6e23184828db3111436bc3ef093505ae236816a8dab1144369c3ad08f11b4622b847a824f0cbc1a540a7824e029c01d46cf84ae09ca26ec54d09b913e62a684f88d9b10cc13d46cb806207f426586c98a9a145a13bc43304ee0d52363c2dd04f91b160e282808d8707141ab46c185c20b4c10446bf84c60a4235ec39108f1134e28984bf806212fc26946bb87920d4a35cc0b903351ade12983268d6b001401884b50a9a132a25cc005096f12e425b46b384ce0a52358c19500751abe00281fd096e152428c46ad88ae11e227fc4c90a9613fa355c0c3018200ea354c1bb04f5) (q (ReplayFast.packedGroup 6 0xcbc3cd41898a4a14c428f84e9031610e428980bf03121c44041848f05fe095c367806f0f5512d622b879308f211ec1608217057e1e343cb878f0f46144c13587a70f5212a43da84390306066c247807b0f8600442ad828b09691f0e3658507034a0a2a3dac56f0c721b2a3d4c5690c661b2a3d3c5650c5a1b2a3d1c1470f2b02d40d0478f8466193c32d87790952199a3c6c457073a0dfc3bc83b7083212a420dc5ed02ea16d220cc5af02ea179a1dbc5a902ea178a0e7c3b70ede106c20c843d0876058c139818109921e540e785210032092c0f2477f8d1e1a1c25486948ef310e40c1848c8593032c16487788a37146c163477988ae11e426dc3a70ee502763cc851f0a2a136c28481b504e61b3c213825b013a01d23b9c5d702ea166a3a1c08109d51c6616283a508ed1c5e0d381a304dd0cce19987b489df0ce41b983528593032422b85a508f20e9c0ba85de8193052422b86ff0592068405a879308f211ec1d383a5072a0afc1ad8513010203cc07a800f019212f427780dc8a271dbc3cc86ca8753176c2aa85d90d950d0e329862f0ace1b2a065c0cb0685099e1338434870b060c0cd434381ae17420e8c14d0341035e0bc85948197032c06b862081f305643e140d78ef2032c2c886770ee6181c07c80d70f2e16cc1a186a70ef607421a1c5b3068608642c880650cc618dc2b683850d160ea419382510c8a006407a80f3019212e43c981a1086f02d425e43a985de0c1c34286ed00d601f403d80f3033e11243a143858f6e16421a1c5910b66199421e843b0d0a1a641f787870d1602e40d08219827607460ba85ea81af032c2c886070f2e1de406586770ee603e42c886070cc618dc2b681d101ae11740c1848f091a0bbc10c813502420d0c079868b00320c9c1288644843311740c1848f0f1e12341db84cf0f3a136438c876b070a01d206bc779019619dc2c886070ee603e435380d70f2619dc2c887a7076e198c2b684c9098618dc0cc85b302fa05d42f58449021a0ea43c6410d81aa03dc086810b0432007a06bc56d0cc6181c1fb81d1086e1a2c35383b70f26198c31b856d097e12f426585130efe035c38b864504a20c9c17783070d0a095c14386ed00de073425c832f02b210a221bc3b701721c6438887a3026a0d0a0e8c665086e106421c843d08761e8435386850d320fbc0e8871101721a2c3c3c3070d6e128424f41d18d4e0fbc34283b707ee198c2b6864506ea07441b2842f09320c1c34580b905761ea207cc5910c0e198c31b856d0d3e0b240a485b302ea1e4c0cc81a10bd6060c05a86a7097a03e403280810f0e12e207cc6630c6e15b422480f88eff107c22f84610f42147a3b9c0cb0b2219dc30387730f2e18823b9c6210ee61a7c3bf87a7827617ac0ba85b28eff06840cc80b903061a2c25486a68ee718841fb86630c6e15b40a48793095a06842d980b502ea12f42f5844901f2019404084b909d703d406480f284db06c40d7826d09d5062e21c818a868702e43d3427581d203ca06bc0d70f860d0a012c025045103e609f81a1016a1e4c16484c9098603e43bd80310a8a1dfc28484bf0a9605f413a851f04b209cc0da83a980321c2c1cbc77301e509d61d4827481f304fc0fa839701f21f1e00f810e8eff04fc1d180db07fe1bbc3bf83e88f8b10ec1af43a180ba05a2036c06500da020a1c9c3a107260d1428f800504b6019413947c382b612e2396c72d048d1f0633282088197032c325c1790b4914a6325820881971ebc294877901961eca3d8c3c50905032e3d880ca8db31ef436c47bf827a03d2378c24f064d0f561e683d50de11ef61e283d10de3197410446d98d1e195437840cb81961b623ddc43d0dd91da62d783c50b551b6639784830a720e440bc81770e5e16d425985af0a960f140be86d90ed1032e3d880cb00ca05dc0bc853909661ee42a8859d0b420b243c981a1016a020426580f501aa029a3dbc0b90341032e0bb87b90f6e14e41db80ca8f6f05e418787b70a711ee609f81490bad1ede3b281a08a5314a43d947b581ae0d223d9c1790b311d0e0be8742876f00541db45298a521eba1c2c15b04b610a413887a1070a0c4c292819f028e04d4265479f8f421e7a3d7c1790ae114a629487af0f6312cc3bd85388f5f05e42d484a70b691eb600c80f08f4b003400580868a5314a429cc1790b3514a605c81a1027612ca275c24906390ede05a80888197052416480cb06b708b411984028593060405787ac819705243cc82c903e61e84213841f04b6032c0cc4275880a083c106827481971dbc0bf84cb09ba022c0b480a70196033407742c9876e1dbc1ad8259059209d43c981490ede1324267852909b21e94385435b82921e641388273059211841558199029205fc2648031099613ac27a8529003206bc39280f30192029c07480dd02b610a40b4835b020e0ffa294c5210a1206d41238405074612ce0bb81790b2d0b26164852f0f26133a1dbc76f0292106c20b8419087609c413987a10e2a06640a4817f099200c429485390a8a0b240fd82ab07d205a41ff840309660d1408383b6813b028404e81648f5b05240cf47a98f52132426785210a660924181831a8f57147c28a80050a1205641b681b48f5304d43d3c17f033d1e8e05c82bb0f32132426584cf097a1424290853309b21e943d087a308be) (ReplayFast.packedGroup 6 0xf1c1dc87c08eb31d6405e47bd8256057a3cec3cf077a1f023c3c46d08d211ac3d54369846e08ec1b4414b8f12052a09cc14d02711b8e118879c8883110437143df84660f7a037c00d00dd0bce11882f28963068c258426d834e09b21d0c5a1074114ae2a9852a82631154098433782b20cda3bbc4470f0d1c9e19c872687ab0ce43bb42ed878e0bb219ec37506790f0e1e183d48f6b0efc3de47ab8bee0822330c66104111ea633482088803012402384008f4f090405d831c8f370cbc399478f8a12149a371c2f70dc6107c143474788a2122a094c46d0e8d02ae24d8499015604a23c6c3a7018d1e2e21f818507c6123236bc39f018d117e30981430bbd022e26784e10d96022c22f8164815302a403c45a3860a11ac24e42678b460822113c46b088e099a111c22704451426229839908f112c625885090365150e25284450dad01761b8805c867b0fac19e8542871f0dc41c74787860e12a424c4045808a010c18d4779814e1dce27880e48edf114c1ce84788e8714c418047078572137a36fc2c106311b7603280a68d6b0afc3654657857a115423d452788f611e410b82bd0a3113f605d86ca89d3051c05d81a089c706140c386ca89bf06ac14044db872a136a09cc1390a4e1b2c26dc45308f1134e0de828287bf0f7c1ed86ca89870ae423d43838992130c00f41ef88b207ba1b6c257050d0cc6131827a83df116c36540138696004c0f742ff83920d7a164c3a307fd0aee1318434825b02cc0cd412b825604b424d41ef835607ba138c36106be038c26981ca812b0e6c04a426d84ba097c357406f80e201bc35a424583760d54219827e839f0eb43b3413d868e108c1374131857e11ea05bc245016e1b7a086c2c10da1032625f83b1073a0afc28f40b1858211ea02ec3390d75001602e85770bf217d42f88557019617bc058841f08a6115406484750e9e09c410a80650a3e16640028175021903263d185f50be2155c23f82c50b3214540ba84c3019104362ea813b0e860682064c5d5027606840cc80af003e1b2c08e810e816301742bb85f90bde1e8c2fa85f10aae032c23d8479057e0b142cc81750baa04ec1ce83ad0342066428a851f015e1424365811f01e603bc00c808101aa06d4002825b04e50256198876680bb032c058805d0b0615e422b847b058a0afc160857108f204342c68095073a0b2204ac7930afe15ec28f84fd02620604064854b0336056407d809502cd04c62bf857b0a4a14c42c387930a9e1b2c01e814703420664021817d030603cc2c9830101be1604224815f00d61eec2c2878700ee1b72064c1810192066a086c2ff0ae1017602e80cb0c261e5c2b086490f461e4c26484c308ae11e423d8217099618a415d839d02761b2c0d082a7055604340ad813d02d20204098410d821a029a09ec15b00c605a403f8131820e03d207cc15906d903de090811b01dd032604a8164812f025c04240bf8236145a04fc331068d0176065845700ba11ea04ec3ed08d2126202ec0cb04da03241c8845705820afc16280f9075a0e740e7860f0c16156428f809d017e005409e84eb01ea041c002815b00ca05a402e8084813b146404e80650972056407b8169013e058a04ec51f013a026404a816702ca03dc0ad8004817f147c27484c70a3212fc05f8131013a019408684b8813b020c388809c839f1e8c3c9879702761dec1a181a10706196c213822f045a073a213c233045e0cb419c87c50cad0e0e289808109d603cc00780310d9613d42a281a5035203a41f387c4839f0d5c1a981ab06ee078431d40f9819609b43b982c5057e0b0406484570f461e4c3cb81cf02ea16842a8859d01f20e820e7c2c5057e0b0422b85db0aaa17641d480f9897a133c1c083830732138407c80650972022c0e743a18aa2167436541cf82b205a207cc76f039e12f426784e1074203e421443a1884e096c26f40c98192136a136c6ad019506261608744816306242bb85f90bea17c406585ef074202c43bc86030e0e1de430182170b32138c0ba826c8ef30e9c2ea871382ea1662383c74508f61d3c304845308aa0854254818b0bfa14f609d87b684db0e742ea40b18f4617d42f8839f07320eac30184e30e8a11ec3a7860908aa12a429285fd0a4602e413680b089c71e8c2fa85f10aae0b0415f85fd095218241da84b58d9602bc0c3819a876b04d40c28198874306242fc80cb0742180c063847f0c120b0425485fc874317bc2bb85f50be2155c0a483ff0f4611e423f81a10332114c22a82c5015e048c3654189819606242c185790afe153c2bd84570f2611e423d82c1042e0afc2c383a10b1a12a42c9843903061de40cd819906fe1e2c0a386ca8743115c2b8847905ff0e9c164c1750ae9062606582c9031219cc32486290ac2115c30987930f2e1e8c23c847b097e085c17f851f057a0a9433684a90cf210e40c1874885ff115c23c839d0577177c135c1750b49062e1da81fd0a79062622b84b50c3a183c305855908f211ec1608217057e166c30b84a90c4610e415d851f09c60624032826b000a056421480d102d2058c04f808a831307f429e85190a4a147c21c8189004e00540448085008e13ac07980f503160ed4083800502b60e8215dc39d049305d42eb40b185761cac38387130a4a148c2988249063a0c5c0588302831712e40ad825b0852))) (q (q (ReplayFast.packedGroup 6 0x1a7c0a481990687060c06ec08b0c0d01b6036845101ba1734319858d0f461d141da80c7058a0afc1a1851709190d0e319865b0ad2060c2718603073a05b42f3426f8faa123a06ec0dd0b2a1e340c5c1750b6d006e00d808681bb03740a4818b04de0662040c08109d61b72137c187030a114438c878d04d21c543a284db0f4602b415c82bf000a05b41d4418b8292062c0cc425982ea17a20c5c1830f1a09ba06ec57308a201b40c4814903161e240cc8341061e061c0c2878d029206840d480f301ea13ac07484f109da03720d4c00b0fa1062e228880e80db0624187806d04b2062c2e8856d0c6e198c34f814907ba100c1ff82110352107422c845b06c2149407187f9034106a61ee814907fe100c108875d0f021e2c0c3872d09d61e8c20586e283170d0422881a90b9a15a432d863308f2062c1ce837f0bce12340b681830c05062e22884790f461d1410b82bf09c6152c0c541a988a206a43ae878d03061fd20d4c3dd08a205243ff87890eba06140c381a90e320ffc1ca87a30d6a1d12137c5e902da181212cc5910b1a15cc1ee845103120c3c0a487ff0f121d743c58403030e1f7c0d0406d90220d0c0c4830f0ba215b431b86630d261a7c0a483dd0d921df420183ff01c60384108825908b61464292839309721fe4036878284b308443ae8781030e1e0c1a2839304b20a94137434388a20d0c2e685690cb618cc347878b08a211e43a287a30a120eac15f84b48687114436b85cb08f21e743a28715072a0e940c28187057e02d41a148118b2211442c6880f8dfe1622406c38b067d1fe605787f890170b8c32c480980de0a22232c46508ce00da403c0190fd9201616882669007026c3ac4437815e10da13ac4eb04e9200600c80f28f0705243c180f501c61cb600a80190e591ffe005800f01e51f561da819b01361f52164c143059106a60d281a906bd1ff612b81008ff716e40b785948fe705b42ba4189831217240c487f30fee152c2f147f9816a132a3fbc1750b511fce0c481830bfa1fc60b785a88f3f1ecc303452b82e2022e0b785b280eb154c2958159011500360068074870b0e9c1ff4189870a1fc43cf87f30a7a06242e847f58b6e05b42dc47f38312060c2d9860702e617aa3f8c3850d721e7a3edc7db08211e7e0c48590870b0e140bc85a88e771e7c39d43858fd605e40b880b9070a16623f7c1490b9d1fb609d85348fd71fac2b9451786fe145a3f5c7e902ee066409d85748fd3060c0b885768fc3047c1b047d78ede1f5a27fc50d0365053e27f814e8cff084c3f0453b874608fc29d42f985f219fa3f3c233046212423f2c1ab06991f8e1dd852886d302cc1b447e1842e0d323efc0490eb11f7619781ce83db06ec1bb81ec8fb708f418e47d98a7e0f9a3eac1990336051c3ac47d385ee0a1a3e8c0430eb11eae0e4859e8eef0034008828c8ea7072428b471b830e04b2380c22f0ea51aae00680110e9a158a33fc0b3063119a61e287268ccb11a4380430b88d60c2c251440f878e0ee43304055881a0154207465d85de127a05fc37f017d195623184a709311946328843b087a19fa328c68308861a5a313c4690859184610981e0831b06440af415784d2055c0c645f785be17da172c2e50bef0f4436d45dd87de1dda2e1c2510959157e25384a90d3d13f61f78371071e10340e3823d03c912b61f78375081912861f8803a85ab04ac076423b8cda0b8c2d242398142021a11bc4430cd508d61f78366845702e404342098a6e0c0a0ffc26303fd00de01b820880a700dc0294205806e12820a8c03702a100ee01b803a840700dc35541ff85321aa20c6c6770b660b9c16b87c082af0ba416a82e504cd044e0ee835e806f00dc2e1410183920a1a01cc3a508fd00de308823b040608140ff8161006e08dc1fb803902ae10bc0c6847907220e7c1d386550bba0d5c0808007022507fe11b81490476080c0c6847307ee189c2af822b046a08e40ff87870cd212b423c83a5072a06640d083b508f6061c05682b9064e194415e84fc847708dc30881490406063411c823b08f20e9c2ee819902fa05b42fb81830cba19a21e1c3a708f1080e30886650f5605f438d8669040a080c0ff818307851eae11b879d8292066238dc2390476118c32ec4490945196605680ca8b0301ac146440b8dba132a1e4c0e301e50f0e0b887aa846f0f0c30885c30ca208dc3348203040a07fc1e4813b0fa217721e4c203040a07fc0cc81830f5605bc1334237846e197411a8239047612a4208849f025e05f40cc43c38c22170c101820503fe099c0ba85dd0a7a16021b4c0bb097d08de32e82030722170c1b4840b046e0f243da85dd0cca184409d87d4846f170c32a86110fa6177406d8655072208dc11d813b0dde1964077876701be0cb4226836e86d3170c3ed83910cba080c1b483c30fb21e721b4c6110caa0e442ee80db02761bbc32c871b06d11f6e1c882030f6a19943ecc479031b080c102823903fe08ec22b84510f56063433447d782821b2a3eac23904760664063817d093e19a23e9c203040a07fc3e8c17504cd1f3e160847e8f9b01fc07947cb8d4a1a24254869c8dd30194374421d88260874207429583aa0a52376c48f0246122a26cc0310a8901f612b872b0dda09bc03e834501e901d626784d900e91f261d582c308fd1f1600c80868f87) (ReplayFast.packedGroup 6 0x5d41d4404d8262196c026401b887a1a0438a85c68007009422b847b08f20b143d280030cb61c542e04003850a02140a6810b0e2a0fec26481a50006068c260800d03c2006a042c131009b18cc2fb8418804b115c22482690952044c372849d0936168c17783ef07da1944355847b08f20ae41628391019a01340d080ad000a165409885c70f76021403d81a50d9e04440d585b7004a1e12066c22f06da1932026c253026200f41348189018601342ce85a70b5a099c06685c3045216ac0dc859e831300f41fb8005029e16f42fb4165805617d40b280758bfa02e43db811900ea029436f40758582007c03a416582fa008c01581650312009c091811f02320c3c224818d0c0617c42fa813109b600e420185250a46091c40085b8831b09a4254849b07da1b04045c08b03410596011802b02fa026405080a50f7617ec37284a902c9062601585f50aae11240be801f0e0600f405a811302cb046c301411d8892127417783090f7600ec03587bc82371c542dc41138952127424d8309094104463b785f70f2a1b2a085c13109b600e436581390f29008e011801f0d49008e015817d0b62181422b802301a702c434440238c0a05d42248457003e09a42f480d307860c3c3e5869d093a126c2d183ef07e20fb418486970406198401d824f05c2008c195829f0b9e1f7434883c7037208a2069c5e9061e0a141e180d2805700ac0b785a0810b10f41b6402b805605b2036c07b00fe0212015c02b032e02d40578161003e01b4217844f08da11bc238856f0f521c0c08f811108f20e9c1d686a10d2a0bb4400864680db0e5c0158197017202d40578161003e01b4142843d0d5604c43b780c90e06045408e816f0b6a1674292851f0a62131c18087c70f760db41d383ad00d6071c2d785ab031a0e3c076406d8056065c05c80b5015e05840be801f02de01b42ce8551074e1c0c08e81310ede0324085410f8c56158c365410b8a3e131c3e340ff81fe126a082c027031d039e00c84ea805700ac0d040c9858a0322069c7cb0dca1a0a015c16d027600ac2e740c9876211fa015c0d3034205b400f8143028204ec0b081310ede043c23d847f082e10741d883ad02120414085874f005602840d180870dd207f428c80c909ea151428681b501ce0f9c089410f82221dbc098816102fa0b1408580a1014a1eec087411188da174a087c2c100db05840b787350b6a16bc03685a88217063c381855b0a0101d60c780750a05034e08c81a0819b04c428486cb058a0eac23f40c98262108406986ae80eb04c423d847f0e9e1c5c2298215097501b625486e480730b1401c40478b6a16a42d785ad0bba169a00fc0750e5a10e4036819b015e0664023801f05c602040c4830f0ada181c31b845d091a123c08d8659086e1fe403284b909ba05642a6816480eb1cb421c806d033602bc0568199008e007c171808104d211443a280c7091a0ae415f82c502360dfc002851300ca01d42dc406d803e1cb421c82e30102060c2ab85f10c0e1d1415f82c500da061c3b785f7072501b600f818300da1752045c0ad000a16e2036c01f03061c4a00fc2e301161cb421c801f033602bc0cc804708a21d14063848d057e0b1408d837f00d9007e396843905c6007c040c78908a2198a00fc16d019202d40c28187003e1d143b782bf058a01b60b783a0803f05b40648197016a06140c381610e5a0b8c0c4830f00da15b431b85d1086e1fe428880810062151427c851d098a10e41a286e30916007c0fa87a107ca108c12d8257001a1c2c0e580a6803f007c087837f0766036c08580ef019a1b82087c111021e03541c380fc819306140c382e303421e9439481410ba217042de87450192031a32cc7e70f3210e41a286e3091d0b8e0c4826902e205dc23986590b2a16e417181830dea032a32cc4730cb2060c3bd819b1016165a32cc4730b32175417186590e51156e2ad852484df1fac137454788ce0b442a3426f8afe15ec2a78783061e16443c0826e8f370f1c1dc80368f03060c3cd857685fb160c3f585910afe15ec2a787810f060c3c137c4510e5a10e4036826f05f91e6e0b785708f031fa43c047838312160a3c0c589030615dc3f986d50b211cd62fd816f0b4d072e0e5873485930f74164477d828617320c5c18b0b2905b60b7816d0b2d1d7e0c1870e817f031c3a28217054a02fa3aec2bd0e011cee06387450ede085c28d472d8b6209641cb86050ef6173a380c3b1073a147a36bc7b70d110e5e0b785b0810b0e5c042424b8992148412545818b02057a364c3c706a11ad6152825d050d009612783cf0049151e25587b089ef0a9436540118022003c1b140d789ee151a036c6b501ae01b235ac1490332060c03687b302e201b61fb806d0872173c1fb806d0872052435a875f0c091ad61fb806d08721a8c3c6816d0bd119960cd8199008e200a03ac5c100e917de09987d680eb16f403a434588a20d122f3c22d0fbd170e22187fc8aa70044380451788861e6a283c4a90b8513b625385f68617111c185418d8892063225ac4450cc9116e1e287c28817002c0078553029203ca108c3ff0806084412343a580ee00ea17ec451091a062418782fd0332046c28342fd8e8a0afc16284510e9212340cc819b05fa046c3eb8047029d0e4e0d080b509c50d1622c845b083e1cea036c06d0ba2)) (q (ReplayFast.packedGroup 6 0x2dc22480ed076e175420c84a9060e02143c98797004a1272015c17502de042c00180d1050a10f4355819b033204c405780b501ce115c23d82c5005601ec2ec80c50223053c08b811080f70a1401580b5015e04c4355876f026617dc28981a500f61d32073c5f10bea008c2ea40d182ea05bc00180d101ce046420c85d90bb61554062411980061c3c2e640d1816e1724254811901a20c1c2e341198b8e12a422485a3060e1b940c484690f09045600c85348223058c0b3815b02b212da087c3c706ee1032085c5b102ea17a42e780ed8006152a073c5d50e1e180a06ac43d02620a143558269000a0ae43aa847b08fe1c5c10a845308ae17d436540b780061ae2042c1930892081410180850d6e0b4c05b8469006d03460c98449040a080c35b82b905a602dc227847a8197130c00240c5800606643cb808a816f12641f6803705c21bc2045c039026204e2011c0c9026217da001c023003e000c39086a680f3087c1e88220809b0f2c1334035855605a2011c04d006a008a03ac44905aa057a01ac17d00f205e403a80350eca1c542ca4035803e112439784a70b46127408e82ef006a1eec035815f0e82037c25a803709661654276814301a616aa03ac449003e1cbc0be80d5093a126c17785af0a860fc403a407981161fbc03c84a70dad01e6045817d050a007c39787ef089212743db8689061201e43f7844902be173c00f872f0256037c2d181770bd202dc33084b501d902de27680d30d21022e00f872f02fa022c035869d003e11243978257050a12942a1849d0ca20bbc144408b8892057c34e84a50a860b52011c04d04ae000c0be80b7087a1124062802301961eec045810b000616cc31b86630ada039c001801f02fe0342085c0b503a1034626584bf0dc61b7429b815906021184158842901a205a2073c16f0c0d032e035815f0ba2037c0a487cd0e29031600185b3018a000c0be80cb08d211ac3e0842f0d3e112414282690abe0624177849501ce01ac3dd40e782be174406f814d02ea0bb42f586930276034a062c0030b66000c0be80c501971a2c05c81a1000608642e840c58d3e1124089855f006a127424d82ef07de01d63dd806b0e81013603a804d02f2169a026c075009a05f400f872f0dce03140bc8764818b05f400f872f0dce111c0b0800304d205e406280cb057205dc240849d05de0c642e487290bc5035625285ae81a7036c07740cd81aa038419b4075809a058400182690d0a01d423584690f8203342e880d30e290336001816108d611a43e08269019a034e05680b9019616cc170868a819b000c2e8817d04d2068409d85eb019a1a7c23584690f8206342d94075809a05840bf818100ea02e4187800304d217440d0813b0bd603360ba80c505d6032a03ac0030d0a111c31b86630ada05f4134868b0dca0c1c2af84a307b201d405680b5032e1fe426485210ba2032c15c86e90422039c05340b780061a8a045c0b900eb1c542e8404d80061e7c001852a805708c40664023814202943dd401b8c9a043a001c01f0056008c001844f0056034c00d807508e6006c1fb804d095e000c234844f005605f400f85570bea1e1c2fe80b905821c8c2f984770dbe02dc1c8839f05de02942ff849f0e060f5408a830c809b006c0698003089e00ac026807582fe0604134847b057201d400280ad0e2901d620585c10b7a042a026c00308d200ac360802b01a609a402681190115013601585f10bea155c00d810b0132046a00dc04d00ea05fc0c0801a80eb013401585f500e90136069800300560444301818102ca16bc2e6820b0ad209a41708005015a01340d04111800605f4069846908d600ac0e5817f030200dc01284a9089e10bc134820b049e04942ca87a3026211ec23c83a10b3a15442d0811105720e4428485970b560874176829f064508762548309092a063a092c24f0952113c215842f04d20b840c482ef092a04940af806b0f76171c00280ad08f20e44208812f03410496170824f029a05d4176803d000a080c09286bd082100f62db86d30b950096254846908d60c1c24f83f107de00941d2803d04a600dc2548307093e0fbc012806b07b20a14227820b031a15442d085950b5a10ec23c813108f60e8415c8381064e09c405687c4839711a413485990d8205d42dc85d5000a02b4394418f82a210420c6c4a9060e062612782e103190536170824f053e0cac101812501d6087420883c706f1034e0a68003089e034a0b2c46908d600da0a6c17d0056000c302817f030205340b2830f003e11a4235842b0cc21a743e5824f0b620b840c68309031201e40af4189889e04c40c48478831b127c19383f1040506261c8846b08d21984127865f0ad618d418484950822054409285e900761c0401e84be829b000c0be814d02cb113c23c85b1074e09620a6c307061e007c234846b0cc21a743e5849f07de0fc401283a50b62021610182e10d6d0096183842b08620a4c14a40038056007c00180238c1205fc0c0801f0c12115c31c86670ade04c423d82c50222106a001c023005605f40b2817f0302000c00dc457026211ec16082c50c9e18b42b28111076d000e00180b5015a009422b801b026211e426d8039074e021200dc26908f60ae400285cc8007068401284570006006c355813108f611e4162804d029a050c1ca80858742) (ReplayFast.packedGroup 6 0x920f5c4b50049075e256802480bb017401241d5844200920e8c33d0049073e3938024839b150c01241cb89de00920d4c775004906363ab802481d703ac012418987e600920b5c3eb004905a6222802482cb1134012416386e600920acc3750049054e1b78024829f0d9c012413986d60092095c365004904961f78024823b0ce4012411b86b2075a089c35903a904461b8802482170d641bd40ff87721032078c00304dd035e06b83e881ab115c1e1404380860792068c4a50db502261bb86ea810f115415e8476804b186c3188025010e1a6404785ad02de1802043c1790b59009634d80250ce2002c2d640258c36000c2c5401f874e136c23c847f080a115418a801e801b11ec3ae8478800f18840038613058211ec22b816f0bdd001e1248621000e0034012862103760a0415c82e705ae1dc419d80870eb60342043c391074e1bac1bb861c801b001c07885790c420c3c306801902de17bc22b847b057209f414082a103560a140f3831506220904044808701aa015c307800d0016188c22886ec81ab0354078c43901a1035606a874901a3002c31140258206186401283ad0e121c1c1a6400781a2183431082630c2a10f412a860b02de1dbc2f7800708ae188c23d847905ee1d1c37682c3057a0e9c3a9828681a3188421981d901a206ec1ab8391018e001c31140d18c42098c30a843d04aa040c307860b0c3200943ee83ad012a0d343848213057a1494003850f0c4607343e940bf8ede03240988518815716ec30d873d0c3102460b7859a811f060c045c4510e5a10e43a4848d0332031c1fc80be8107112c15d407784de160a036c099035101ae23f82c30a31019e222823480b704fc06940598892160201ec08300ce016c02c8428804b18642eb80db0b75002e0bc800b02f2001c351869102ea17a40b7810b0c09001e003800b82261b140b78113086610c41318265038a0a0c01e873f004a002c102802100d500f60e28355054202ac0f5803704460022012c433038a0d54089828304ca10c40b784490e7e002c03580210446009401b803d06f501ae04980090186007201ec3f3096a0c84251400b81da0244019801d0011001e0b78175000e03441878269001617842ba85d70bd617642ed85e50b6e175421e8457023211e41cc83ab0a361e4c3d1825d054a03e4404400b800e0344224800b007a1a4c2e88591023604ec39286450e7e06ac1a6812707220e8c34c85070d3d00f601e85ff0b72011e06d83ad0e0900f6068830f0892121422b803d027606843c9819908f205f40c083ad0b12159c317867d016a01b421e808a801718842f786190b7615e41d6845701b6002c3f2873e8017036c1d6860d00321cf437f861b0c3a0fbc0e980f1039e037c196836e800f002c131816f02260a0413e8299000e05d408880470bd616dc092814d00d5011e02385cb023a16e2023c111008e05f4224813b01fe068406f80ad02be024c03b828f0e1a023c24e82070616089c25783ef067d011e095854b008e15ca095c5750d72178a08fc13b0ef903fe07f85d70c3216ec2bc81150c1903fe07f8138823b042c2e840ff81de03fc06d811e81ff15d43db85e28017044c00580fe811f11ac047400b889209540b78175022204ac09c8125001604740a6c5090ede179209cc5b90ba2115c01e400b827201ac005811f8b1214f4343406b8aea178c2f585d50f2e1e8c16182bd0f260ea2005c13b0e52036c07a8199008619fc077800b02fa026406f811f02be01ac14580b7051208bc27b41398cf6178429e85848257105c21e867d0d0a1b4c2f0411385720ba416e82d705ce05bc0ba812b086610c41318279006e044c055c44906ae0ee41c484af015504ae17382d7089204ac313803682570ba416e82b902de05d4089c113024b046408ec68b0bd6174429e85908237036c2e8411988f6115c2ea85ff022f0eb423f41138c421b442f741118c42175c2f7861902170eb435640ff84fa0a040de82a081db099404740e7887a1cca06ac0990471034613182970d8d031611984d907cd022e045822f04620a3205bc1a5034e0a2a045c4cf097e14cc045847b08f21c0412e82a50511022e20f845506020a22042c44908da03fc0b5407d80d60bbc146407b838a1b22011c51908aa149a00fc20f0a35000e011801f0006174c2da854b02ea17b2012c449040a044a011c003004a008c3b2819a808f1ae42e4402382f2008a015c7b50db20eec3474025804605e42d8802302f2000c01285af0f3a1652012c449003e008c25381790e5e00942cf82510056169c21e859500f616ac02383ed07760274208850709060bbc09784b30b5a0ae403e873c808f021425386db0966036c023407b84a201ec1bb83f4808f0e441e586ef04ce16b418283ef0ca90096224801f02f2011c2ca8019004a1fb4259402587ee129c3b485ab09fa01ec2d680250139011e1fb84a7061e1cbc2d38047060e027403d85ab0e3e0e4404284828057129c183802b013a021616f880480f713b42a38266805712a40a9402585de170a011c003004616cc0ba85eb0a961744011c00304d2042c012859d0aa216840cd8199026202b405780b50116008c0b6859908ae11ec15c800502210096085800302de00ac01287a30336066405680af026a0352012c00302ea00942a585e0804b000c3ce817502de)))) (q (q (ReplayFast.packedGroup 6 0x152c0be849d089e11b406542218b8a086629e8582840304ec0d080ad0a9605f424f849d0812113c26182ea82ef184c094c26b0bbe17143bd80f58bf205bc2d2407985b60862033c583002605dc33a85c50c2609ac2ef85610c52019c33c832300f1019e13585df0276004c03380df01ea200431e40f582d2004c08e822105da0ee41928528802709ac2ef866f0026011c2e2409d81be0cb40a940138b061714309866f0cea19dc009812904d6177c09d87b700f219e4397816904320b6c1258221100e18f2009c26b0bbe160c2e2861302761edc13585df0b8a184c09d866f01b60ca431e832f0252094407a8679013a046c39e8391075a004c33b84490db60a5416882bb04010276128829b05b2111c170809d0572045c33b82d1057614a207ac66f04d6177c36a83008027004c07a43298cde09ac2ef86130b8a201c2c1420381be071c0a94129865217e4339866f04d6177c1d18613047217141ff83d9025219e436a8202865319cc337826b0bbe0e8c2e280db027e184c377875f02ca19e42a580d507fe05f433b83d90e5e126a110c12502b2088402a846b08d214a2096c18102590a4616c8290864f020c3a4432588d6086410e82db02fa1ae2180c64b0ced09c601687b084970f2c3f142038cee1dec0b885f88403027429441d5888e0b6424e41d187720f1c2944177840619da03cc61300ee01e43378177030617e40e885df0daa05c433b41d182ee184c0c185f902e616920bbc6130c52074430980790cde075431e80190fda05dc2ef41d5851e184c21c825102b209c418081d5089e119c246803707b21bea0eac483079a152c2ef407980f218a410181d1811619da03cc11107ee15840c2818700f218f400c82030cee114423d80c70f46085c1c8824b03ce06ac0ea4079822209440e88677005a0a3c03c832683a3094410081d9023a1584314874500ba0bb42ef852902760744194866a8403061c0c281110ac218a410082a3064e19dc22884790f46075c1868324865310e404581a1030a061c15b80b5018e142c2a982170d6a0b1a193c02d051e1ec413882d10a510c9602e85de864711440458185030e13a40eb800c8643099416786a8863f000c311416b82ca10d207fc16b01fd08660b48218862306cc286818c861f1d240cc819b054a026c0a38230803f007c0d0406b874e1d6a00dc01b00d5008e00d8022844f006c113400d8036003200fc01b003d02fe00d80be80db006c036430d80361c02184c01b0d5d0c1e00d873a8497006c12543058036138a15bc01b0ff10a1e00d843684ff006c33241ef803607ba13dc01b06d109b600d875884b3006c3c7424980360e0a123c01b04d901be00d806e8467006c3b6423180361b2a117c01b0a3507f600d81fc845b006c28a41f9803612ea0fbc01b0a4907c600d851e83af006c25f41c38036132a018c01b006106f600d84c8831b006c28c4151803612f2040c01b066900be00d8702805b119421783d103860d5a014c5750006175a00dc2490cbe07e40fb81f1005e00b4014801b0872199c00583a0803708bc11680810c76006c0d581e0810306f400dc01b046208bc116831705720a0412a8263050e193200dc01b0102199c158830681030c14191865e8037197c188801b02a20b64040866682a30c3c326831100360544186863a82a308cc32d83110036096432982510102199c16e824702b206340eb8169024a04bc0a883910b82176c06d81a884670c1433182590ca608cc116839f07f9096613d865b0cbe0adc31d820704fe0964326427f84f206ec131827e856f08cc117822d084e078439c83fc84f70c4413d83090c7509ee13c81bb06ee1bcc13d803705aa1b34176427b85660adc13d43098b820c242bf4081860a020200dc1f903ee07c4017802d005210e421e801b0ccd0c46183830f06220c8418f803686430c1c32f83050642199c191c43901010c86224809c863f0994167827c8623093c16a82e0861b08c4117822d06190c3e117822d04f215fc31d81e500321702186c28703c209540d5827e84930924307430185760c02185c29704f909662218231045e096200dc2d900350c26117822d04dd0c1e32d860f06b605242e0430583f207dc0f8802f005a00a40bc83a086030b4401b42f7801e1de2126c443020102160c88084821f0934087423b852608ea150c30f0541087e194821e85d70c9c10f42e3864a087a170c323043d0b7e195821e8183030410f42d385a6087a168c2d1043d0b3e167821e852f0a5c10f429b8536087a129c253043d0946128821e85bb0c2410f42db860a087a16cc307043d093e127821e85ab0b6410f42c585c2087a15dc2df043d0ac6254821e853b0b7410f40c38186087a14ac31f043d0a4e16d821e851f12ac10f4285894e087a13cc29d043d09c60b586f6849309242bf426f80320792123c32f048d09661438423048d09260018648848f08bc119835e8473117c339406b8a1201aa11ac4890631089e3a282bd05861c6c2fb421f8fee087a110c24d03ad087e2e487f10bfa161c30b80030cda178c2d4877b00161a32033c111023a019a10ec169024a126a10cc125093104a6224812880ab126c02a820480b3197402c408388721cb2012c083004902ae1ac80aa80cf019c012407586b201d203cc079004908561ac880c840f1bf401242038cd2) (q (ReplayFast.packedGroup 6 0xa207ec1070d5a03f2041c11d01050486090858c802b00543df41218ce6000c30e410980321eb4079810908f103be12883770829039623c865708f613a410b8230817701b42bc40a5828a08e2029c2d903aa0a6c029408b834204bc0524089878e086a041c163037d01b603680778f5e1642036c45100da153c2bd865708f6031c2b8800d005201dc041808b0335020e04181970626123a03bc2c3010606640d080bb06260c141bf8746801b01dc2288227001a09ec0d0406d8fd61644036802908a2153c2bd80770ae20224045c18302e615da044c08304fe123a03bc4510f160614045406d80ee1fac2c886d50b12031c1c8878d0b1a114423d82690af615cc18382a5054e01b42198263011216140e7824d0af901b63f585910a960ed4394854f00da061c2f380770daa1624228847b057203942be84df03cd039613c86a881c704740b540e184ca05aa067c28f0f6102de06d8126814f0a9411740a5857212043ed408788761cc2038c225006d0186001858880b31aec014404983061d1435c82b90441010e024804280970a4c198844705b20a1435f81e905c10046197834b0392124c28b832f01b2036c0e4843b06be048400881d104be13d40d380b70062028c126404583920934146825d00e208c201fc2970d7d006e197843b0022054427981d70a6e08c41cd86ef01b2039428b836107c20c0a000c0010266006c06d80e301dd006e21d800102660cbc0918291033d000613581ad035e068c197843b002200fc1af836103b607743f6800109e2012c18e8059008a0b2c29781f90736006c3774045875a1c1400dc0d901c9000621d826b065e00fc1af81dd0fda076c1b0801b035a06bc0d18011008a000427a80610852033c053805f010d016602c831c80c302941308061010f08ac2b9400188760cbc008826b034606bc0d6801b007e0d7c0ed804503ba1fb41b0808708520294266800101c90116285804503ee114c22c82cb063a0c5c059827b0411029615682a7062d021e06780e4808b0abc1548316807f09ac0d681a3065e10ec008853b007e036c04a813b01de14d41ae80e1002e077c125831b0166012c062824909f21dec370403f807e0a44135853b033610ec04381fb065e004405284f3008a0314244848706320c6c15381db08521d4406781d0808b10ec19782f5008a0c6418d82a9054e076c21480cf0ea102962a0823307cd021e3d3824100b30a9418d4045814a011418d404b816602ec0e1403f8a7610ec13581a3035a01640d7832f0022021c1cd853b08760cbc008826b034606bc0d68059010e0f8400d86ef01b200fc28582cb009602cc0a6831880971e9c00883e103ae054429b84f306060c5c022c1db03a100fe21d801109e214c40ce8303038600fc0a080bb04820114025419d887602cc0e881db06360536052819a810f07dc0fc819d0a7e14bc0a083e705960be4118405982060d041d686d5010e053402c401b84d6068c197843b03920bc40f887dd075a1bbc00d80d9046b13cc0e841f18876145c19781c906be0484178826b035a06bc0d180110a7607c404a843b0a760cbc008826b034606bc0d681c906be0bc428b812103e20e6c37780d9046a142c16587a704bd08d6090877283e307dc0fc81f10a7e14bc13d83e7059608d4220425f887607241af81210022074417b84f504be00c414580a3020106760fb81f903e214fc297827b07ce0b2c0ce87a7060909ae197834b01b609ac148c0b90ae5048e09187e084d70cbc1a3834b02120682125c32f00221d441af812105e60f9c062853f05ea07da009c0c10025090e21986c2846f0a0411b82828473090c202423784c60a820ffc251043e07fc1bb86f88443098c185421f84f20c82029c053043d085600182fc84170a141724201823a0d541ab811107ad027e1a3809f065e0fa20c6c45308aa06320f6c297066103d623680f483a30d7c1b1812101c905fe224843505260a1402a8215069e0a020bbc27909a500a625985b70bae17a42f580290bbe17642aa859702da002c2ea85ed08ba060c21c808f08f212343c5874507c2085c187411b84a209e4103811b03d903d6158821c81cf072435a828b049a07dc0388742815312cc2d9409183ee1d0a042c29704c6111c148407d85d60b8c128829e80eb09e412882de800f001c2cd4041812217ba01fc03f00820c6a033c29d0b6901660fb87d880ab0a4c2414005800a19cc309826b0472177c314864b003e19da009c0c3007500160098005078a19dc1c8847908ae03d2002c05900ce088411b866b0c2605dc33c801304d6177c00283770b8a18f40e484490a9605f424e807d00e9001633a81770cf20164224805507da1714309826b0bbe0164033822102ee19e4224813b034202b42a5817d093a01d42c180a90172021416d85a5000a0b14294405982ee19e4009842f08d607441a98059044219ac0338013085e05dc33c846908d614a4176863d0392082c135846308da17e433b844f046e112430985df0ac218a42e28479027608040d0854b073a0bc427480b302fe08c202cc2210cd6019c009842f02ee19e4234846b0a520bb431e81c9046e0bbc24b84950cea016412680df0846039a10dc35104361032110c61304d6177c0bb86790496088416c424b8c9619d430981770cf209ac2ef86770b8a112409d81a1015a) (ReplayFast.packedGroup 6 0x2050c095051100463778010813f064400d409b820e000204ac313014d0246158801a80cf087c13c81bb06ee1bcc01b807b0866019a045c2d90035021e1ed8384805700ac22d869e810b0994233816a80f30b5c000406785aa070202fc1750c4101761fb80490f95016e2dd80030b8901560b9860c80a704ec0aa861c809b187c025c0070b750126396861e801701242e380010b7605e42e887fb0316012c2e285bd0016006c3b58183064e0bec1834049800216ec3fd81790ba2012c2e2804d003601242b9404d809617140058000809716ec0018572807b01e400d4031853a0002014c1c901e9009e09f83a70e95006e00085d3002a1a9c31c859300ce1a843118003030e041a00ac179000100461d180db00b603dc04a833301ae03a2000c0270b5600f42da80310b621b542d98029002a10ec000848f08ba0152000c029007a16d402683e30002012c056859b004e16ac01885b10daa16cc16485af051e04d411d85a500ea167c2ce82ef01360b8c1758297047a169c2b8801103920bec05a81ad04de006a026c001009602b42cd80270b5600f42da80310b621b542d98029059216bc14781350476169403a859f002a0cbc21d849105fe0bbc2d3829705c500562cd80270b5600f42da80310daa00542d9404b8b36009c2d5803d0b6a00c436a85b3033600560c180548003009c2d580310aa216c409a859b005200f42da85710b2a000419780db0ece04ec05b8763002a0ebc0d9850d046500f601880270b56166c09a85a5007a014c08b85b3009a0e441d1804b0b5e055c1f685710172022a026c031004e16ac026802880a700f401880270b5600a409a81170b6608ec025804d8e7a165201ec2b9007a012c02982b9006216c401385ab00520cbc21d81350b4a167439e8349068e03640d58213009a07b416381d90b4e14b43d5823480a700c42d880270b5600a4197859b026a16740008347009b084c0d983110a1a14b43b782ca809700c401385ab0746014c2d7403d807a16bc02e85b3026a169401385ab0b3600a42d8803105720134131804b0002167c14c827c8097021414b804b022501762cd8127006100f615482a30572014c01e84790b6500f6252803c80a700c401385ab07220eb406885b2809b0a9c1548029004e16ac19785b1087610a415281f3057200c409a85510b4e040402682bd0b660a2402f805307220e8c06885ae80a70d241a380d90961013615481f305460ae401880270b5600a4197859b026a167402685af0746007c166852d09fe0d1a026c031004e16ac158803d0da616ca01ec6db07760132018c0530b2a16c42cd84b30b6615c4018802908a21e2c01385ab00ba0eac1cc843b0b3a15440c1830f0e8900c62da84b30b66009c2d5805d07560e641cf85b10b3600f409a85a500520cbc21d859d0aa211242ca816d0b32115c3d1847b0f2e1e4c1178031018a0a9415382ab09f6021c1b080f901f6071c06f8167010a05f42d386b102bd0176259805d0b6500f605485710b3a024401385ab0b3616c4284805d08ea05ec26a813500520cbc21d855101721ae401e8123014203942ca405d80ba11e2048c47b00bb115c029c16d0b31009e01381350b4a05b42cc80a90d5a0e443618027026a16940b685990152115c23d82b908661b12013c59b004e165429e8570804f166c01385b3005204d42ce801f0b5e027c09a85a50b6a033c158805d010a044c128805303fd007e0a1801e80bb16c43b7843b026a16942ce85a70236167c3d580f508f611fc20f845507620174048828a81eb1ad4117820f0c21033e09a85a5085e113c23c81c50e6d027e01385b3026a1694014859d0f1a1d1418385af05720a94153822100bb16c421d81350b4a169c08d81010b3d009e2cd8029026a00b411d80cf0b5e009c2da876100ab05c42cc4027805200b409a85a5004e082c1df826704ca00b40bf4027850a015200bc027002e09d2014c029013e12ca014c5950b66027c02e859b02da00a42cc409f8b2a01742cd854b02fa027c0b881cd0b32060c2da409f8b3601742a5857102fa16cc0a0853d01ea16d406386d50722073c2d5405d8b3616bc04f805d0b32049c0b885b2824f050c09a859d003d017602e8594813f16542d7816d0b36166402ec149026a16942a8871503321e4c0c181810ae21edc3d182b7050e00c40de84d109e6151429082750032167c108820707d216ac0fa837f0366027a014c59d011e16d435683910f26017409285ab0a1206340cc8147025a049c1588195040a094c014412d88ae11ec3568217025a195c1d0418d8b3a023c2da845708f61ab410b87930aa205f40c081270cae13a411841878276007a0c2c3a7028604c401c84db033206843e781f903fa02642738545017a009c1f48400824f0ac4092821d03d6127c235826705ba049c1278028826b166c0018570814704d41e4409181460242033c18500ce02e431140678e421a9c03385d30d2a16d4023810680cf0c7c33c8067038a0a0421982650f360d5a033c6230006019c33c41858b6a174c3118729020d05ee12c87c9031905d62c880030ced05ce2be80030c79058e337806180c21862081c103040100a60c7802880bb01740144119820604620aac1030f7105461e08028829b040c0aa414587a600a20a0c10302f504ce1de8028824f0f3c014410782ea))) (q (q (ReplayFast.packedGroup 6 0x35407983d90bde037c0af80e8804b0004010802700be004409080c5004a00b4001857b08f2115c2bb818502d900b604d80d50081009e000805f018a047416087cf0e9e06ac09940218872000406780c500be02ec305855908a2008404180550032009c090871901360354029806b074e029404384eb057e0c2402e8065012d009e2288165023a044402c810901be04e40e380070356036200bc1990e2a136c0988039013208b40fe84e509ea005c05e4025872204aa010c5bb00b601b2008c0ff022202440088251021e035c0b840118022047407f8091011205aa008c0fd023a03fc0488070801314340304001800204740088009000300042bd81a3034a01ec31280070b7900760d181a5000e1892008c0b701b6021401b4009805a04bc00840078032078a000c007023a059400e8025001201ec047869f0ba216440458000803b015c310401b8ef60372004c11d01f60382003c079004a01ec00385cf0d3a190c04d80270001001e03c802504d2001c2c68579003e026a003c09b000e000605380ab023a059401880c1086201ec11081d30002045c01081030236054c075815d0076049400d40018156002400e805100660002060c0ab0501001e003800a811f023c07380f9025e03da047c0ab006e0304054407981c6026c0538079011e1e3430140e3823a044405580d88023038c008406780ce004209ac40f002103be077801082671cdc008408381060042081c103002104be1218010805b00b400840898112004206bc0d7002104ae0e58010825309dc00841278de6004208ec11d002104460888010821f043c0084119848a004208bc22300210456138801081ef10b400840ed87720042073c1510021036e1df801081b30d5400840d386ee0042030c0610369034603081b681870f1c00840c1828a004205bc3d1002102ae0e2801081530d5c008405980b2004204fc1b9002102760dd801080f7081c0084025802203f408e811101fe01ec0b5812b004a081c0e9408b802204fc08e8645016e00642a483d9040603ca03cc5ef01aa1872003c53d000d01861a0801080bb156430583df02960ffc09b81ee8023026c02e80610daa004202ec01100ba05a2023c13500f200da008c00b008e0044045809d0a7a14e204ec4b3008d022e3d780478016011c04580110a7a026a045c04d0021011e2b98591008e0182000c28101da0002023c047013501fe02d857280eb041c03f40118016018404d80110276011c03b8003018a00c400a811502ee1912008c16900c2026c06d83ad002202440458031013a094403a80c1018600ec08380ab01fa027a04ec5790022022c01883ad01b6183439e80fd01fe08840e987ad013a1d9a045c091075a036c062873d01fa03fc045860d04a2027e0ac8413025e06a2045c3ad01b61c72008c0530c3a036c1c283ad002101fe08b812680c3186404d85890b960184045872880c31a4404f809b0b9604ec2c4816300c218bc2b3853d044219f421e818703421a3c056876f014e17fc08c86ad0ef61e4c10b8095045e1dfc14382a700ea13cc144864100fe039c13a409f802a1a4a045c003018a02e401840718256022c0e9405d802a015e1a181990ba204ec04d402b84f200c42694005802a0fdc002805700ba00ac310803101a10176002839105721d6a02bc2cf000a0e4415c801502e61d6c33b403d800602a2002c17b007a1e6c0388057026600541c8805d000a027c0bf4005800a09440488413025e0e2c07e814f01be04cc00a809f01a61a4a04fc391057211fa02ec3910572005402e405780e204cc00a879b000a0e4415c815900ae017623f85d080af11fc0bf4005800a06043cd403d85660ad40b7400582f60894002816b006219bc3208091011619f401e85c305de05ba01ec091044a03f401e81290b9600dc0be81330a961862002c0150062089407b813306fa0174002809102d605ec045863f087a0ae431e87550e560e4404f870903620244045863f04ae157431280d902de0bbc14480570612115423e40f7844a05ac0bd8037056605ba002c031012203dc0d7800481ef0e4415c813d0009027e32286930cee06bc09e408b811603dc096403f811603dc01f405d844a01740c18661071a0e24024817901e2027a0bcc0150d460e4415c81790c09060e0248181856a0acc0bd816e82ff1cf4349417b871208940a1803682e702ec001817282f3115c23e41758b1e000c30f41738eb618820b8c09102d600f401b416f812203c4096416b81f603e401b4169802a18820b3c1c903c5027e04f812881d303a404f801a812f006404b871082bf054c04581d282af0bbc04585c30c2905560a387708127030c0a182ea8003024c00040c181820002061c0c30001051e162800082870b4c0004021804200020a0c2e9000104d617380008037128c00d412d8932006a094c49b0035049e24f801a824b0b7400d411b8312006a08bc1930035041e1f8801a82030fb400d40ff824a006a07ec169003503ee235801a81f311a400d40f7888e006a078c449003503a6236801a808b1ddc02240e78886039a072c0fd01f5035e08880fe80570d0401540d1842a02a2067c0f1015103160548612816f100c1ff823f074e1912009c013000102d616d801a8153026c2e282190252006c00282b1050a19dc00081210c52007c08340a782de) (ReplayFast.packedGroup 5 0x314006810d058202c42bb874f02da00243d385730e52152c059801a800b00040078005000601dc2bd82690a9e026c00f858d00ce15f40068113007e16140e4843b0ede03d42b9847b0e52152c20e80990086048c136400f800a09a4018809b0056029c00a8221001e191430386850ba2000400c8003039215b40098793050e14340b381e5041a0342007c0010006026c0028031014e0034015822104d210ec3b78017003a04ec394854b0f4602bc01080190e4a200405184eb001e0a1c15b81d7097200bc00d84f902b61ab423d80e5006a0c32010c00108761e8c394876f0aba17cc31f84570d5a1e4c066847b0762091c03780a0802f000421d80290da216e2002c00700ee0004003854f0af6026c00182690876003400f858d000a15f432b876f0ae61ca4274854b0166006c23d82b90042005a00dc001083a115c091802e802f000400180b30a9e15ec1618315004607e411881e109aa135c2708793024607240468425084601cc0348016800b02740698119024e04a40024013804e000a003c0030172026c394800a800b011c14040038006005401686208007000430e800d0036024400380c5013603c400180550226055c03a8013000a0094175807d04a6093c1d286b3006d00960a18154800b040407c816e8007003404882510006001406180ed006e03ec05a816f05d6041c009400384a2034c04880ef081a0404083814d009e00943b881470005009605a8092803714e40264007800200342bc861d00360244033860d022600fc30a80f1039200c42dd800703560a04141843304aa10c4094824d05de02a4203812c8037187c006804b0c3a1e440a08114801b003404d8039023e0054019802500361742019c0bb001a026c01c803d002a1a7c2e68729017200ac01940398c3a16ec0298169004b00041ee8384801b0004024800d018a033c0b4807f08a2156430580bb0136029c02080bf0196033405684b904b6019413987110011003600a802500ae00940068067013600ce00080bb018e0ec43b7874508a21e2c0188269087e088405380290e5200743d1877b012a17cc02285fa805300042de85bf0052171a012c001001a019c00a8269087e182c310860d01361d1415c82210c2a072435a8306801b0034012809b002a02ec05c80278e521742012c169001b02ec01280b90f4a026c29e85bd00190096239804b0091007600e857a804306ac11b401780c60202004c0c9001202fa001c09f045100060008003002305d433a4003802a008400080c500be01fc01380110242009402a8033000605242bd80168067000403f8011024201540b2811d0af2026c00c8053070a)) (q (ReplayFast.packedGroup 2 0xc018800f026a04bc060400f800a00c413280c080130014015400780060042002c003000e163a001c005000600f400487af00bd00260028003007a15cc04d8729015a003c2a58099018a03242bd81310ede07f4282822d09ca002400681050179003e0b084570195002600080030876001401e854f0af6) (ReplayFast.packedGroup 1 0x1c001858f0002003400180090c860014089803f0d06002c00783f7021600640e48031018204a414181ab03c5003e001869d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462620 : (runProg 6 (evenMask 217) (s2462620,get4 s2462620 0) p2462620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h52 h58 h64 h66 h90 h91 h92 h94 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462620 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u101 Z1891 101),(R (R Z2883 u64 64) u184 184),Z4060⟩,⟨Z557,(R (R Z2168 u74 74) u122 122),(R u94 Z3200 94),Z4143⟩,⟨(R (R Z1075 u69 69) u81 81),Z2406,Z3608,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1556,(R u37 Z2706 37),(R Z3950 u76 76),Z1556⟩⟩,⟨⟨(R u66 Z284 66),(R u101 Z1937 101),(R u57 Z2925 57),(R Z4077 u96 96)⟩,⟨(R u7 Z722 7),(R (R Z2274 u76 76) u124 124),Z3262,Z4164⟩,⟨(R u7 Z1148 7),Z2467,Z3689,(R u7 Z1148 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2765,(R Z3969 u14 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z338 7),Z2029,(R u57 Z3011 57),Z4108⟩,⟨Z788,Z2341,Z3351,Z788⟩,⟨Z1196,Z2541,Z3821,Z1196⟩,⟨Z1755,Z2786,(R Z3988 u84 84),Z1755⟩⟩,⟨⟨(R u1 Z402 1),Z2086,(R u57 Z3124 57),(R Z4127 u124 124)⟩,⟨Z921,Z2370,Z3446,Z921⟩,⟨Z1447,(R (R Z2616 u52 52) u179 179),Z3921,Z1447⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z2817,Z4009,(R (R (R Z1839 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R (R (R u66 Z87 66) u74 74) u82 82),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2891,Z4064⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z2193 u44 44) u171 171),Z3231,(R Z4150 u124 124)⟩,⟨Z1089,Z2418,Z3632,Z1089⟩,⟨Z1568,(R u101 Z2729 101),(R Z3954 u76 76),Z1568⟩⟩,⟨⟨(R u7 Z306 7),Z1957,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4085⟩,⟨(R u71 Z742 71),(R u37 Z2284 37),Z3298,(R u71 Z742 71)⟩,⟨(R u71 Z1171 71),Z2486,Z3742,(R u71 Z1171 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2769,(R Z3973 u14 14),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u7 Z343 7),Z2034,(R u121 (R u91 Z3038 91) 121),Z4114⟩,⟨(R u1 Z814 1),(R Z2353 u14 14),Z3382,(R u1 Z814 1)⟩,⟨Z1200,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854,Z1200⟩,⟨Z1773,Z2792,(R Z3992 u84 84),Z1773⟩⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u26 26),Z2117,(R u121 Z3142 121),Z4131⟩,⟨(R Z943 u27 27),Z2374,Z3475,(R Z943 u27 27)⟩,⟨(R (R Z1472 u30 30) u157 157),Z2643,Z3931,(R (R Z1472 u30 30) u157 157)⟩,⟨Z1845,Z2832,(R Z4014 u124 124),Z1845⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1908 37),Z2909,(R Z4069 u96 96)⟩,⟨(R u94 Z686 94),Z2217,(R (R Z3235 u64 64) u191 191),(R Z4155 u124 124)⟩,⟨(R (R Z1102 u30 30) u150 150),Z2437,Z3645,(R (R Z1102 u30 30) u150 150)⟩,⟨(R u91 Z1592 91),Z2753,(R Z3958 u76 76),(R u91 Z1592 91)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z4093⟩,⟨Z765,(R u37 Z2291 37),Z3317,Z765⟩,⟨Z1183,(R u57 Z2493 57),Z3752,Z1183⟩,⟨Z1729,Z2773,(R (R Z3977 u14 14) u124 124),Z1729⟩⟩,⟨⟨(R u71 Z365 71),Z2054,(R u57 Z3106 57),Z4119⟩,⟨(R u1 Z830 1),Z2358,Z3388,(R u1 Z830 1)⟩,⟨Z1212,(R Z2588 u122 122),(R Z3897 u14 14),Z1212⟩,⟨Z1799,Z2796,(R Z3997 u84 84),Z1799⟩⟩,⟨⟨Z500,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3150 121),Z4135⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2383,Z3500,(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z2674,(R (R Z3939 u14 14) u76 76),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u37 Z1873 37),Z2841,Z4051,(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨Z161,(R u37 Z1915 37),(R u57 Z2921 57),(R Z4073 u96 96)⟩,⟨(R u7 Z713 7),Z2251,Z3258,Z4160⟩,⟨(R u7 Z1137 7),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665,(R u7 Z1137 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2758,(R Z3964 u14 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z3000 57),Z4101⟩,⟨Z777,Z2329,Z3322,Z777⟩,⟨Z1191,(R u121 Z2516 121),Z3810,Z1191⟩,⟨Z1750,Z2780,(R Z3983 u84 84),Z1750⟩⟩,⟨⟨(R u1 Z395 1),(R u57 Z2070 57),(R u57 Z3116 57),Z4123⟩,⟨Z871,Z2366,Z3427,Z871⟩,⟨(R u57 Z1253 57),Z2594,(R Z3909 u96 96),(R u57 Z1253 57)⟩,⟨Z1818,Z2806,Z4003,Z1818⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z2148,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4139⟩,⟨Z1032,Z2392,Z3519,Z1032⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z2697 u84 84) u124 124),(R (R Z3945 u76 76) u96 96),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u37 Z1880 37),Z2863,Z4056,(R u37 Z1880 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u101 Z1895 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z2169 u74 74) u122 122),(R Z3205 u122 122),(R Z4144 u124 124)⟩,⟨Z1076,Z2408,Z3610,Z1076⟩,⟨Z1557,(R u37 Z2710 37),(R Z3951 u76 76),Z1557⟩⟩,⟨⟨Z288,(R u101 Z1938 101),(R u57 Z2926 57),(R Z4078 u96 96)⟩,⟨(R u7 Z723 7),Z2276,Z3263,(R Z4165 u124 124)⟩,⟨(R u7 Z1149 7),Z2482,Z3690,(R u7 Z1149 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2766,(R Z3970 u14 14),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u7 Z339 7),Z2030,(R u57 Z3013 57),(R Z4111 u124 124)⟩,⟨Z799,Z2343,Z3372,Z799⟩,⟨Z1197,Z2551,Z3823,Z1197⟩,⟨(R u66 Z1757 66),Z2788,(R Z3989 u84 84),(R u66 Z1757 66)⟩⟩,⟨⟨(R Z410 u137 137),(R u121 Z2093 121),(R u121 Z3132 121),Z4128⟩,⟨Z924,Z2371,Z3449,Z924⟩,⟨(R (R Z1469 u30 30) u157 157),(R (R Z2618 u52 52) u179 179),Z3923,(R (R Z1469 u30 30) u157 157)⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z2824,Z4010,(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1905,Z2896,(R Z4065 u96 96)⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z2194 u44 44) u171 171),(R (R Z3232 u64 64) u191 191),Z4151⟩,⟨(R (R Z1097 u30 30) u150 150),Z2420,Z3633,(R (R Z1097 u30 30) u150 150)⟩,⟨Z1569,(R u101 Z2732 101),(R Z3955 u76 76),Z1569⟩⟩,⟨⟨(R u7 Z311 7),Z1958,(R u121 Z2935 121),Z4087⟩,⟨(R u71 Z751 71),(R u37 Z2285 37),Z3304,(R u71 Z751 71)⟩,⟨(R u71 Z1172 71),Z2487,Z3743,(R u71 Z1172 71)⟩,⟨Z1712,Z2770,(R Z3974 u14 14),Z1712⟩⟩,⟨⟨(R Z360 u136 136),Z2035,(R u121 Z3039 121),Z4115⟩,⟨(R u1 Z817 1),(R Z2354 u14 14),Z3384,(R u1 Z817 1)⟩,⟨Z1201,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866,Z1201⟩,⟨Z1787,Z2793,(R Z3993 u84 84),Z1787⟩⟩,⟨⟨Z493,Z2124,(R u121 Z3143 121),Z4132⟩,⟨(R u91 Z961 91),Z2378,Z3488,(R u91 Z961 91)⟩,⟨(R Z1499 u89 89),Z2644,(R Z3933 u124 124),(R Z1499 u89 89)⟩,⟨Z1864,Z2833,Z4015,Z1864⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1910 37),Z2910,(R Z4070 u96 96)⟩,⟨(R Z700 u74 74),Z2219,(R (R Z3236 u64 64) u191 191),Z4156⟩,⟨(R Z1125 u82 82),Z2439,Z3651,(R Z1125 u82 82)⟩,⟨(R u91 Z1597 91),Z2754,(R Z3959 u76 76),(R u91 Z1597 91)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121),Z4095⟩,⟨Z768,(R u101 Z2304 101),Z3318,Z768⟩,⟨Z1184,(R u57 Z2497 57),Z3754,Z1184⟩,⟨(R Z1734 u2 2),Z2774,(R Z3978 u14 14),(R Z1734 u2 2)⟩⟩,⟨⟨(R u71 Z368 71),Z2057,(R u57 Z3110 57),Z4120⟩,⟨(R Z833 u145 145),Z2359,Z3390,(R Z833 u145 145)⟩,⟨Z1224,(R (R Z2589 u82 82) u122 122),(R Z3899 u84 84),Z1224⟩,⟨(R (R Z1813 u67 67) u97 97),Z2798,(R Z3998 u84 84),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158,Z4136⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2385,Z3501,(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R u94 Z1534 94),Z2676,(R (R Z3940 u76 76) u84 84),(R u94 Z1534 94)⟩,⟨(R u37 Z1875 37),Z2843,Z4053,(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u101 Z1932 101),(R u57 Z2922 57),(R Z4074 u96 96)⟩,⟨(R u7 Z714 7),Z2254,Z3259,Z4161⟩,⟨(R u7 Z1139 7),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666,(R u7 Z1139 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2760,(R (R Z3965 u14 14) u96 96),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z3001 57),Z4103⟩,⟨Z778,Z2330,Z3324,Z778⟩,⟨Z1193,(R u121 Z2519 121),Z3811,Z1193⟩,⟨Z1752,Z2781,(R (R Z3984 u84 84) u96 96),Z1752⟩⟩,⟨⟨(R u1 Z396 1),(R u57 Z2074 57),(R u57 Z3117 57),Z4124⟩,⟨Z877,Z2367,Z3430,Z877⟩,⟨(R u57 Z1254 57),Z2607,Z3911,(R u57 Z1254 57)⟩,⟨Z1819,Z2808,Z4006,Z1819⟩⟩,⟨⟨Z547,(R Z2164 u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4140⟩,⟨(R Z1046 u5 5),Z2394,Z3524,(R Z1046 u5 5)⟩,⟨(R (R u94 Z1550 94) u96 96),(R (R Z2698 u84 84) u124 124),(R Z3946 u76 76),(R (R u94 Z1550 94) u96 96)⟩,⟨(R u37 Z1885 37),Z2875,Z4057,(R u37 Z1885 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u101 Z1896 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4062 u124 124)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2170,Z3211,Z4145⟩,⟨Z1080,Z2411,Z3611,Z1080⟩,⟨Z1562,(R u37 Z2712 37),(R Z3952 u76 76),Z1562⟩⟩,⟨⟨Z293,(R u101 Z1939 101),(R u57 Z2927 57),Z4079⟩,⟨(R u7 Z725 7),(R u37 Z2278 37),Z3292,(R Z4166 u124 124)⟩,⟨(R u71 Z1161 71),Z2484,Z3699,(R u71 Z1161 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2767,(R Z3971 u14 14),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u7 Z341 7),Z2031,(R u121 Z3036 121),Z4112⟩,⟨(R (R Z807 u76 76) u96 96),Z2346,Z3373,(R (R Z807 u76 76) u96 96)⟩,⟨Z1198,Z2560,Z3824,Z1198⟩,⟨(R u66 Z1758 66),Z2790,(R Z3990 u84 84),(R u66 Z1758 66)⟩⟩,⟨⟨Z444,(R u121 Z2096 121),(R u121 Z3136 121),Z4129⟩,⟨(R Z938 u27 27),Z2372,Z3469,(R Z938 u27 27)⟩,⟨(R (R Z1470 u30 30) u157 157),Z2641,Z3925,(R (R Z1470 u30 30) u157 157)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z2829,Z4011,(R (R (R Z1843 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1906 37),Z2906,(R Z4067 u96 96)⟩,⟨(R (R Z623 u5 5) u14 14),(R (R Z2195 u44 44) u171 171),(R (R Z3233 u64 64) u191 191),Z4152⟩,⟨(R (R Z1098 u30 30) u150 150),Z2430,Z3635,(R (R Z1098 u30 30) u150 150)⟩,⟨(R Z1574 u27 27),(R u101 Z2734 101),(R Z3956 u76 76),(R Z1574 u27 27)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z2936 121),Z4089⟩,⟨Z758,(R u37 Z2287 37),(R (R Z3312 u96 96) u124 124),Z758⟩,⟨(R u71 Z1174 71),Z2488,Z3745,(R u71 Z1174 71)⟩,⟨Z1724,Z2771,(R Z3975 u14 14),Z1724⟩⟩,⟨⟨(R u71 Z362 71),Z2049,(R u121 (R u91 Z3040 91) 121),Z4116⟩,⟨(R u1 Z823 1),(R Z2355 u14 14),Z3385,(R u1 Z823 1)⟩,⟨Z1202,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3868,Z1202⟩,⟨Z1788,Z2794,(R Z3995 u84 84),Z1788⟩⟩,⟨⟨Z494,Z2135,(R u121 Z3144 121),Z4133⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2381,Z3489,(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z2645,Z3935,(R u94 (R u90 Z1531 90) 94)⟩,⟨Z1865,Z2834,Z4016,Z1865⟩⟩⟩,⟨⟨⟨Z158,(R u37 Z1911 37),Z2911,(R Z4071 u96 96)⟩,⟨(R u7 Z707 7),Z2222,Z3251,Z4157⟩,⟨Z1129,Z2450,Z3661,Z1129⟩,⟨(R u91 Z1598 91),Z2755,(R (R Z3960 u14 14) u84 84),(R u91 Z1598 91)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u71 Z1988 71) 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4097 u124 124)⟩,⟨Z775,(R u101 Z2310 101),Z3319,Z775⟩,⟨Z1187,(R u57 Z2499 57),Z3756,Z1187⟩,⟨(R Z1735 u2 2),Z2776,(R Z3979 u14 14),(R Z1735 u2 2)⟩⟩,⟨⟨(R u71 Z370 71),Z2064,(R u57 Z3111 57),Z4121⟩,⟨Z865,Z2361,Z3415,Z865⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z2591 u82 82) u122 122),Z3901,(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z1814 u67 67) u97 97),Z2799,Z4001,(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3166,(R Z4137 u124 124)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2386,Z3505,(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z2679,(R Z3941 u76 76),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u37 Z1876 37),Z2855,Z4054,(R u37 Z1876 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u101 Z1934 101),(R u57 Z2923 57),(R Z4075 u96 96)⟩,⟨(R u7 Z716 7),Z2260,Z3260,(R Z4162 u124 124)⟩,⟨(R u7 Z1143 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668,(R u7 Z1143 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z2762,(R Z3966 u14 14),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z334,Z2011,(R u57 Z3002 57),Z4105⟩,⟨(R Z780 u14 14),Z2332,Z3327,(R Z780 u14 14)⟩,⟨Z1194,(R u121 Z2525 121),Z3816,Z1194⟩,⟨(R u66 Z1753 66),Z2783,(R Z3985 u84 84),(R u66 Z1753 66)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z2076 57),(R u57 Z3118 57),Z4125⟩,⟨(R (R Z889 u2 2) u26 26),Z2368,Z3443,(R (R Z889 u2 2) u26 26)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2613,Z3915,(R u92 (R u91 Z1372 91) 92)⟩,⟨Z1822,Z2811,Z4007,Z1822⟩⟩,⟨⟨Z548,(R (R Z2166 u74 74) u122 122),(R (R (R Z3183 u30 30) u58 58) u190 190),Z4141⟩,⟨(R Z1049 u5 5),Z2401,Z3525,(R Z1049 u5 5)⟩,⟨Z1553,Z2700,(R Z3948 u76 76),Z1553⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4058,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u101 Z1901 101),Z2886,Z4063⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z2191 u44 44) u171 171),Z3226,Z4147⟩,⟨Z1083,Z2414,Z3613,Z1083⟩,⟨Z1563,(R u37 Z2716 37),(R Z3953 u76 76),Z1563⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1941 101),(R u57 Z2928 57),Z4082⟩,⟨(R u71 Z739 71),(R u37 Z2281 37),Z3293,Z4167⟩,⟨(R u71 Z1163 71),Z2485,Z3704,(R u71 Z1163 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2768,(R Z3972 u14 14),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u7 Z342 7),Z2033,(R u121 Z3037 121),Z4113⟩,⟨(R (R Z810 u76 76) u96 96),(R Z2351 u14 14),Z3380,(R (R Z810 u76 76) u96 96)⟩,⟨Z1199,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825,Z1199⟩,⟨Z1765,Z2791,(R Z3991 u84 84),Z1765⟩⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u26 26),(R u121 Z2102 121),(R u121 Z3137 121),Z4130⟩,⟨(R Z942 u27 27),Z2373,Z3472,(R Z942 u27 27)⟩,⟨(R (R Z1471 u30 30) u157 157),Z2642,Z3927,(R (R Z1471 u30 30) u157 157)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z2830,Z4013,(R (R (R Z1844 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1907 37),Z2907,(R Z4068 u96 96)⟩,⟨(R (R Z651 u69 69) u73 73),Z2203,(R (R Z3234 u64 64) u191 191),Z4154⟩,⟨(R (R Z1100 u30 30) u150 150),Z2435,Z3644,(R (R Z1100 u30 30) u150 150)⟩,⟨(R Z1579 u27 27),(R u101 Z2742 101),(R (R Z3957 u76 76) u124 124),(R Z1579 u27 27)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z4091⟩,⟨Z764,(R u37 Z2290 37),(R (R Z3316 u96 96) u124 124),Z764⟩,⟨Z1182,(R u57 Z2490 57),Z3746,Z1182⟩,⟨Z1726,Z2772,(R Z3976 u14 14),Z1726⟩⟩,⟨⟨(R u71 Z363 71),Z2051,Z3105,Z4118⟩,⟨(R u1 Z825 1),Z2356,Z3386,(R u1 Z825 1)⟩,⟨Z1205,Z2573,(R Z3895 u76 76),Z1205⟩,⟨Z1791,Z2795,(R (R Z3996 u84 84) u124 124),Z1791⟩⟩,⟨⟨Z497,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3149 121),Z4134⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2382,Z3491,(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2646,Z3937,(R u94 (R u90 Z1532 90) 94)⟩,⟨Z1866,Z2837,(R Z4050 u96 96),Z1866⟩⟩⟩,⟨⟨⟨Z160,(R u37 Z1913 37),(R u57 Z2919 57),(R Z4072 u96 96)⟩,⟨(R u7 Z710 7),Z2250,Z3253,(R Z4159 u124 124)⟩,⟨(R u7 Z1132 7),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663,(R u7 Z1132 7)⟩,⟨Z1614,Z2757,(R Z3961 u14 14),Z1614⟩⟩,⟨⟨(R u71 Z322 71),(R u101 (R u71 Z1997 71) 101),Z2999,Z4099⟩,⟨Z776,(R u101 Z2313 101),Z3321,Z776⟩,⟨Z1189,(R u57 Z2503 57),Z3757,Z1189⟩,⟨(R Z1737 u2 2),Z2778,(R Z3980 u84 84),(R Z1737 u2 2)⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2067 57),(R u57 Z3112 57),Z4122⟩,⟨Z868,Z2362,Z3425,Z868⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z2592 u82 82) u122 122),Z3907,(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z1817 u67 67) u97 97),Z2803,(R Z4002 u96 96),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R u91 Z538 91),Z2145,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4138⟩,⟨Z1028,Z2388,Z3506,Z1028⟩,⟨(R u94 (R u90 Z1544 90) 94),Z2685,(R Z3944 u76 76),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u37 Z1879 37),Z2859,Z4055,(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R u101 Z1936 101),(R u57 Z2924 57),(R (R Z4076 u96 96) u124 124)⟩,⟨(R u7 Z719 7),(R (R Z2273 u76 76) u124 124),Z3261,Z4163⟩,⟨(R u7 Z1146 7),Z2462,Z3670,(R u7 Z1146 7)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z2764,(R Z3968 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z336 7),Z2028,(R u57 Z3010 57),Z4106⟩,⟨(R Z782 u14 14),Z2335,Z3328,(R Z782 u14 14)⟩,⟨Z1195,(R (R Z2537 u81 81) u97 97),Z3820,Z1195⟩,⟨(R u66 Z1754 66),Z2784,(R Z3987 u84 84),(R u66 Z1754 66)⟩⟩,⟨⟨(R u1 Z401 1),(R u57 Z2080 57),(R u57 Z3123 57),(R Z4126 u124 124)⟩,⟨Z917,Z2369,Z3445,Z917⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z2615 u52 52) u179 179),Z3918,(R u91 (R Z1393 u89 89) 91)⟩,⟨Z1831,Z2815,Z4008,Z1831⟩⟩,⟨⟨Z551,(R (R Z2167 u74 74) u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4142⟩,⟨(R (R Z1072 u69 69) u81 81),Z2404,Z3545,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1555,(R u37 Z2703 37),(R Z3949 u76 76),Z1555⟩,⟨(R u101 Z1889 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4059,(R u101 Z1889 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462620 ok2462620)
