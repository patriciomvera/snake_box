import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2449577 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227987) (lf 286725) (lf 286725)) (lf 8264866511433774596240) (lf 106115557138589) (lf 8707908163813707907236)) (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (lf 127005338443943) (lf 40136939708425) (lf 15906726061)) (node (lf 10256777031044749778962) (lf 3288719403) (lf 52232641372183) (lf 1728691)) (node (lf 414348759850500108) (lf 29140480991253) (lf 53332690034775) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 8338730055520019054755) (lf 69823216705591) (lf 9076870068535266394278)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (lf 468400752277372936) (lf 1794253) (lf 16040911023)) (node (lf 13745439023113) (lf 1071953480082866342) (lf 5973401673) (lf 17114783927)) (node (lf 2080595991) (lf 34638307581975) (lf 140202699612319) (lf 3211535))) (node (node (node (lf 9740061028098951421956) (lf 92369446043676) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 55528894275589) (lf 106115557105825) (lf 15638257893)) (node (node (lf 14161207443) (lf 1835104) (lf 14161207443) (lf 14161207443)) (lf 10994736874783114616866) (lf 14832738501) (lf 17248886961)) (node (lf 101715631349909) (lf 12953460911) (lf 6376104027) (lf 17114816699)) (node (lf 35736342749209) (lf 106115288719529) (lf 123710025212065) (lf 3277089))) (node (node (node (lf 9887797112474236461060) (lf 1376296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905692565637) (lf 125907840344261) (lf 8255299691)) (node (lf 86321931657349) (lf 59926672416805) (lf 15101206729) (lf 679987)) (node (lf 87421711769747) (lf 3557187603) (lf 9224371956933029675162) (lf 572022031244836926)) (node (lf 88521357631641) (lf 549471593488007194) (lf 6913024035) (lf 3326271)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 851282596235411612) (lf 1892455)) (node (node (lf 2214731785) (lf 123157382692916) (lf 2214731785) (lf 2214731785)) (lf 127005875364007) (lf 3837319128084159971336) (lf 15906480301)) (node (lf 118207768879251) (lf 3154468903) (lf 4353854988144777674774) (lf 1040503)) (node (lf 88521223348365) (lf 3557064724) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 55528088969251) (lf 69823216672799) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (lf 128104447402149) (lf 1679437) (lf 140203773452463)) (node (lf 48930482233365) (lf 35737416622121) (lf 53332287234073) (lf 1144050110474928310)) (node (lf 6375596055) (lf 531454995955236886) (lf 1144037465621479582) (lf 3326223))) (node (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 125905424130211) (lf 141300197695649) (lf 15638257833)) (node (node (lf 15944596496403) (lf 125358687682646) (lf 15944596496403) (lf 15944596496403)) (lf 129204361732267) (lf 14832738445) (lf 1071986469257216176)) (node (lf 6789122479188201341064) (lf 106114751766673) (lf 6376087635) (lf 8188166236)) (node (lf 35736342732825) (lf 106115288703129) (lf 123709622460577) (lf 3309863))) (node (node (node (lf 112711552868493) (lf 139649252048936) (lf 112711552868493) (lf 112711552868493)) (lf 1368103) (lf 125358017388676) (lf 15906726059)) (node (lf 702645114753925252) (lf 97318390292621) (lf 1008921229187940496) (lf 2007267)) (node (lf 102815008776339) (lf 3959840803) (lf 6241869853) (lf 140204310388959)) (node (lf 123705863954585) (lf 1126003273486450858) (lf 15369789603) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 3615787041520735256611) (lf 69823350956091) (lf 4353927054535982596166)) (node (node (lf 5436088337) (lf 102266795671606) (lf 5436088337) (lf 5436088337)) (lf 1035927981531652258) (lf 128107668906183) (lf 69826438324327)) (node (lf 100615985488019) (lf 7449468967) (lf 8191327264458147414166) (lf 8523800679)) (node (lf 8117414157133615939724) (lf 9002857885867424759972) (lf 12913153249393756520478) (lf 3326211))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 1581121) (lf 57731273498665)) (node (node (lf 1812127763) (lf 125357211287616) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123428) (lf 6241755205) (lf 17248936169)) (node (lf 396334361072533512) (lf 35737416572945) (lf 123709622509721) (lf 1007707)) (node (lf 10805829783) (lf 1107986675685277862) (lf 53332690051153) (lf 3211543))) (node (node (node (lf 92919001391241) (lf 125354795368476) (lf 92919001391241) (lf 92919001391241)) (lf 99517413531813) (lf 1153027620096835744) (lf 128108474212521)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 102816082649251) (lf 53331750395977) (lf 1007735)) (node (lf 7969822190145161576584) (lf 12953460905) (lf 14832853203) (lf 884828)) (node (lf 53330676293661) (lf 833265998702641304) (lf 9445746397716005126304) (lf 3244331))) (node (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (lf 56628540153895) (lf 179227241021511) (lf 7315742821)) (node (lf 30238247673875) (lf 97318390243469) (lf 1522266157846519826) (lf 2023651)) (node (lf 1286173) (lf 12148170915) (lf 12839366271999406604316) (lf 1153061709118554334)) (node (lf 123705863938201) (lf 1126002723126591642) (lf 59930162520101) (lf 3342663)))) (node (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 11476983971) (lf 69823350956079) (lf 4353927053985891008550)) (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 26940786647049) (lf 8560262142083443769480) (lf 16040943847)) (node (lf 963857191877664914) (lf 16040468655) (lf 9076798001593970114710) (lf 7986798647)) (node (lf 2214846491) (lf 9002857885867424645268) (lf 140202833862871) (lf 3178765))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 55528894308389) (lf 35738289045536) (lf 7047258185)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034107016) (lf 14027432133) (lf 16040730801)) (node (lf 88520954929289) (lf 106114751783085) (lf 123159866687640) (lf 8523833403)) (node (lf 14966579351) (lf 1107986125593821334) (lf 436900847076180000) (lf 3244315))) (node (node (node (lf 756688309946753156) (lf 100066832859176) (lf 756688309946753156) (lf 756688309946753156)) (lf 125906229469349) (lf 55530505183301) (lf 7449976939)) (node (lf 10182836931262867980292) (lf 1053937981860438178) (lf 1513262256791060496) (lf 1007699)) (node (lf 50031738724379) (lf 1466419) (lf 16846151899) (lf 572024230805094494)) (node (lf 53330676293649) (lf 279255615845777434) (lf 6913040483) (lf 3260721))) (node (node (node (lf 253969) (lf 126455380754476) (lf 253969) (lf 253969)) (lf 96218610196643) (lf 15436677319) (lf 7315693613)) (node (lf 47832447000599) (lf 8707709976289488486540) (lf 119861130453138) (lf 2056403)) (node (lf 51129237069837) (lf 12282388627) (lf 123160135155868) (lf 17249067201)) (node (lf 106113677861009) (lf 103916399665325) (lf 468429893160960036) (lf 3260747))))) (node (node (node (node (node (lf 141839281831940) (lf 3277139) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773776) (lf 106115557073053) (lf 9003056068993060733092)) (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 127005875314855) (lf 3837319128084159971396) (lf 130307900350637)) (node (lf 10256777044239291965458) (lf 3288719399) (lf 4353854988144777773126) (lf 9224480056518695862450)) (node (lf 88521223397517) (lf 3557179428) (lf 69825498701915) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 69823216705583) (lf 8781695141208057757862)) (node (node (lf 14027202705) (lf 123157785346106) (lf 14027202705) (lf 14027202705)) (lf 468400752277356552) (lf 1925325) (lf 17114718383)) (node (lf 18143619768329) (lf 1450033) (lf 48934106505241) (lf 16577781975)) (node (lf 4228112411) (lf 279253416822489110) (lf 140202699579551) (lf 3244303))) (node (node (node (lf 9740205143287027277828) (lf 98966515908636) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 88255274378863047984037892) (lf 141300197728433) (lf 128108608659657)) (node (node (lf 14161240211) (lf 1867876) (lf 14161240211) (lf 14161240211)) (lf 10994736881380318609451) (lf 15906480325) (lf 15638077617)) (node (lf 119309428007061) (lf 106114751766697) (lf 6241869907) (lf 16846250171)) (node (lf 53328528793625) (lf 106115288719513) (lf 123710025179297) (lf 3178789))) (node (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436549) (lf 125907571875973) (lf 7449960491)) (node (lf 99516339658901) (lf 216197523944275980) (lf 123709085524113) (lf 549504032302579762)) (node (lf 102815008792731) (lf 3959873587) (lf 1810525) (lf 141304358985967)) (node (lf 106113677910173) (lf 4501284809600976371738) (lf 13060772241828668530722) (lf 3350935)))) (node (node (node (node (lf 10872832132) (lf 3211615) (lf 10872832132) (lf 10872832132)) (lf 2885984291) (lf 35738356244535) (lf 61029942616135)) (node (node (lf 3288473609) (lf 125356405981236) (lf 3288473609) (lf 3288473609)) (lf 819750800968704162) (lf 3837319128084159954952) (lf 130307497500845)) (node (lf 100615985504407) (lf 4228243499) (lf 122610110881943) (lf 974951)) (node (lf 121506572181645) (lf 134702591025317) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 29140078338083) (lf 96111964126363120197550110) (lf 1908841)) (node (node (lf 1812111379) (lf 1572928) (lf 1812111379) (lf 1812111379)) (lf 128105521160359) (lf 5436448837) (lf 1144045712696983726)) (node (lf 396334361072549908) (lf 35737416605737) (lf 6510288921) (lf 2056315)) (node (lf 6375858207) (lf 531458844581478422) (lf 1144037465621446814) (lf 3178773))) (node (node (node (lf 92919001325701) (lf 109961632350236) (lf 92919001325701) (lf 92919001325701)) (lf 99517413499043) (lf 869298094524989600) (lf 128108608430249)) (node (node (lf 29138736029715) (lf 126458199326806) (lf 29138736029715) (lf 29138736029715)) (lf 102815948431523) (lf 15906480269) (lf 1153052362329948336)) (node (lf 7969714099905612644488) (lf 12953460909) (lf 8255168603) (lf 999532)) (node (lf 53328528777241) (lf 101716973658265) (lf 9445746397716005191888) (lf 3326247))) (node (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (lf 30239321546787) (lf 1630279) (lf 16040943787)) (node (lf 810731505810817156) (lf 130303739125925) (lf 1728595) (lf 2007251)) (node (lf 120409073901723) (lf 3959840787) (lf 6510321741) (lf 9445881521099734106334)) (node (lf 123708011454623) (lf 1126003273486450842) (lf 15772475619) (lf 3342661)))) (node (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 35738356211759) (lf 4353927054535982596134)) (node (node (lf 5436219409) (lf 109963377180726) (lf 5436219409) (lf 5436219409)) (lf 1384489) (lf 119310502125705) (lf 69826438291503)) (node (lf 118209782145171) (lf 7449600047) (lf 9076798002144061571222) (lf 8523800663)) (node (lf 8117414155484147122316) (lf 9002857885867424759956) (lf 12913288357382577635358) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 100065759117336) (lf 22541129293829) (lf 22541129293829)) (lf 24741763391493) (lf 35738356162593) (lf 7047274569)) (node (node (lf 3422740499) (lf 139650862661696) (lf 3422740499) (lf 3422740499)) (lf 8560081976655523119240) (lf 7315497029) (lf 16040927441)) (node (lf 88520954929301) (lf 11215841098488869093392) (lf 119311441666201) (lf 1007675)) (node (lf 14966595743) (lf 1107986675685277846) (lf 53332690051105) (lf 3227927))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 95119098552453) (lf 1153027619828400288) (lf 15638012073)) (node (lf 29138736029701) (lf 129205167055019) (lf 53331750395921) (lf 974947)) (node (lf 7969822190145161560200) (lf 11879653521) (lf 16846135515) (lf 2089087)) (node (lf 35736342700049) (lf 864792845495894168) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 918820095555379332) (lf 1409068) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540137507) (lf 179227241136199) (lf 59930565189677)) (node (lf 47830433718291) (lf 6936768500368374268044) (lf 14698602707) (lf 2023635)) (node (lf 18143888236565) (lf 12148170899) (lf 123709890977949) (lf 1153061708850118878)) (node (lf 106113677893777) (lf 106115557187765) (lf 59930430971941) (lf 3162443)))) (node (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (lf 12013854883) (lf 69823350956063) (lf 128108608413863)) (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (lf 216195324652584968) (lf 8560262142083443753096) (lf 17114718443)) (node (lf 963870386419851410) (lf 11745452199) (lf 1777753) (lf 7986667575)) (node (lf 2214846487) (lf 1499191) (lf 123710025162911) (lf 3195149))) (node (node (node (lf 40133852274697) (lf 1245208) (lf 40133852274697) (lf 40133852274697)) (lf 55528088969221) (lf 4362469408) (lf 7047258153)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 1400875) (lf 14832771277) (lf 17248919785)) (node (lf 101715631349911) (lf 11879702701) (lf 119311374549144) (lf 8255266875)) (node (lf 999887088878043286) (lf 106115288719541) (lf 436900847076114464) (lf 3277083))) (node (node (node (lf 900803498022609028) (lf 102265856147496) (lf 900803498022609028) (lf 900803498022609028)) (lf 125905424130181) (lf 55530236715013) (lf 7315742819)) (node (lf 86321931657363) (lf 1053944579064422562) (lf 14027432137) (lf 1007667)) (node (lf 50031738707987) (lf 3691421747) (lf 14967070875) (lf 572024230805094462)) (node (lf 87045020344130017658339344) (lf 549473243359494186) (lf 7181475939) (lf 3309873))) (node (node (node (lf 385055) (lf 139649520484396) (lf 385055) (lf 385055)) (lf 100616656707747) (lf 15436792007) (lf 7315497005)) (node (lf 47832446984211) (lf 8707709974640019669132) (lf 1761367) (lf 2056371)) (node (lf 51129505521685) (lf 12550824099) (lf 121510666272924) (lf 141304358772929)) (node (lf 123705863905425) (lf 103916399665309) (lf 134705812644005) (lf 3293515))))) (node (node (node (node (node (lf 1204357) (lf 3342675) (lf 1204357) (lf 1204357)) (lf 8265006124671624741008) (lf 103915996946589) (lf 9003074083391570215076)) (node (node (lf 11678236816) (lf 1474612) (lf 11678236816) (lf 11678236816)) (lf 127005338427555) (lf 3246987285079943315464) (lf 15906676941)) (node (lf 87421443301523) (lf 4228259887) (lf 4353854988144777773078) (lf 16443547829)) (node (lf 121506572230805) (lf 3557179412) (lf 69825498701911) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (lf 24741763391523) (lf 69823216705567) (lf 9076843046387410583718)) (node (node (lf 7674638256168252833928) (lf 125356808634426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121824421) (lf 1925339) (lf 140203773485287)) (node (lf 48930482233367) (lf 26941189365801) (lf 5973401625) (lf 16577781943)) (node (lf 6375596059) (lf 531458844581576742) (lf 1144037465621479638) (lf 3260687))) (node (node (node (lf 9740205152083120300036) (lf 100066027552796) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 95119098552483) (lf 106115288670369) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 1884262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218878664867) (lf 13758931085) (lf 1153052362330144976)) (node (lf 119309428072601) (lf 97318390276241) (lf 8255152219) (lf 16846119099)) (node (lf 53330676293663) (lf 101717107875993) (lf 123710025113761) (lf 3211559))) (node (node (node (lf 95117487743109) (lf 125355600674856) (lf 95117487743109) (lf 95117487743109)) (lf 6641602578041397330052) (lf 125907840311429) (lf 7181459499)) (node (lf 99516071190661) (lf 486415151055323172) (lf 14027399313) (lf 2023669)) (node (lf 102814874558611) (lf 3691405347) (lf 6510321755) (lf 141304358887647)) (node (lf 123705863954589) (lf 138001260044443) (lf 15504023779) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (lf 2886000675) (lf 35738356244527) (lf 61029808365639)) (node (node (lf 5435957257) (lf 126455917625396) (lf 5435957257) (lf 5435957257)) (lf 1035923583082487970) (lf 114912455614661) (lf 1067481769849749676)) (node (lf 118208171548823) (lf 7449468971) (lf 122609976533143) (lf 974935)) (node (lf 6936696433977169445004) (lf 103915996881045) (lf 52232909938719) (lf 3285391))) (node (node (node (lf 13221798021) (lf 85772107743256) (lf 13221798021) (lf 13221798021)) (lf 55528357404707) (lf 96114251527134608856825886) (lf 7047274597)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (lf 128104984289445) (lf 6241787981) (lf 17248936173)) (node (lf 396330512580509704) (lf 26941055115281) (lf 5973286937) (lf 1040507)) (node (lf 3468267126628559306774) (lf 100617327796375) (lf 1144036915530088606) (lf 3227925))) (node (node (node (lf 110511187370117) (lf 1277980) (lf 110511187370117) (lf 110511187370117)) (lf 125905692565667) (lf 1153027620096901296) (lf 15638241481)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (lf 129204227498147) (lf 8707854109071898083468) (lf 1153052362061512880)) (node (lf 7969822190145161576596) (lf 11879686289) (lf 6376087579) (lf 999516)) (node (lf 35736342732817) (lf 106115288604825) (lf 8302034753247350751392) (lf 3162411))) (node (node (node (lf 112710479093893) (lf 102266124582956) (lf 112710479093893) (lf 112710479093893)) (lf 56627600613411) (lf 56630687899719) (lf 9224444023324234498218)) (node (lf 810733704834072708) (lf 103915460059277) (lf 6107619411) (lf 2007219)) (node (lf 120409073868947) (lf 12282405043) (lf 6510321693) (lf 1153061709118619886)) (node (lf 88521223381137) (lf 1126003273486385306) (lf 15504007331) (lf 3211591)))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (lf 11476967587) (lf 35738356211743) (lf 4353900032388126785574)) (node (node (lf 10805715085) (lf 1490998) (lf 10805715085) (lf 10805715085)) (lf 26940786663461) (lf 8560262142083443769540) (lf 1648378493627318318)) (node (lf 118209782210711) (lf 11879702699) (lf 9076770979996205891734) (lf 8523800631)) (node (lf 8117414157133615890572) (lf 9002839869819446395028) (lf 140202833862875) (lf 3178761))) (node (node (node (lf 22541666164741) (lf 102264782405656) (lf 22541666164741) (lf 22541666164741)) (lf 55528357437477) (lf 4362584112) (lf 7047274537)) (node (node (lf 5570224147) (lf 1638472) (lf 5570224147) (lf 5570224147)) (lf 8560118005452542083208) (lf 7315628109) (lf 16040927409)) (node (lf 84122774184073) (lf 11215908654132681342992) (lf 123709622395033) (lf 8523833451)) (node (lf 10671579287) (lf 9076626847213796245654) (lf 53332555735073) (lf 3277079))) (node (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 125905692598437) (lf 9445602263833815416992) (lf 1049465172316979368)) (node (lf 29139004465157) (lf 129205167022243) (lf 53331750363153) (lf 974899)) (node (lf 1269787) (lf 12953460881) (lf 14832853147) (lf 69827243663423)) (node (lf 53328528744465) (lf 864792845361676440) (lf 9445746396616225063072) (lf 3178801))) (node (node (node (lf 918828891648401540) (lf 117659287601196) (lf 918828891648401540) (lf 918828891648401540)) (lf 10846928735012546469922) (lf 127008023060679) (lf 7315742765)) (node (lf 30238650343447) (lf 8707709976289488486564) (lf 14430134419) (lf 2023603)) (node (lf 51129505521691) (lf 12550856883) (lf 123709890863261) (lf 1148555360443678942)) (node (lf 123705863938193) (lf 106115557187757) (lf 486445941139456068) (lf 3195211)))) (node (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (lf 15235080355) (lf 34638576148527) (lf 131407143526567)) (node (node (lf 14026940553) (lf 109963645616186) (lf 14026940553) (lf 14026940553)) (lf 468400752277372964) (lf 876635) (lf 16040943791)) (node (lf 1253401) (lf 16040452267) (lf 6510288983) (lf 17114783975)) (node (lf 4228128799) (lf 34638307680279) (lf 140202833862815) (lf 3326221))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 29140078338053) (lf 106115557171377) (lf 57731139051561)) (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (lf 32438747504683) (lf 15906513101) (lf 17248919729)) (node (lf 119307817394327) (lf 106114751783081) (lf 123159866572952) (lf 17114816747)) (node (lf 1318945) (lf 101717107974313) (lf 436900846807679008) (lf 3326235))) (node (node (node (lf 900812294115631236) (lf 105564391079976) (lf 900812294115631236) (lf 900812294115631236)) (lf 99517413499013) (lf 1459208065542299652) (lf 7315742763)) (node (lf 99516071190675) (lf 1417261) (lf 15101206733) (lf 811091)) (node (lf 10404368998033204142098) (lf 3959857203) (lf 14698569883) (lf 572024230804963390)) (node (lf 87046200935750735069642768) (lf 549473243359494170) (lf 6778806307) (lf 3211583))) (node (node (node (lf 148437157003280) (lf 100067638165556) (lf 148437157003280) (lf 148437157003280)) (lf 127004935774371) (lf 1646665) (lf 13429720636300764741676)) (node (lf 47832447049751) (lf 8707709976289488437388) (lf 52232641470487) (lf 1859795)) (node (lf 144131132739452940) (lf 12550824083) (lf 123160135041180) (lf 17248821441)) (node (lf 123708011454617) (lf 103916399599773) (lf 9003074085041039229124) (lf 3342667))))) (node (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 864795044787617948) (lf 9003074085041038983332)) (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 127005875298467) (lf 3837319124235667931144) (lf 15906676909)) (node (lf 100615582834835) (lf 7449485359) (lf 4353827965996922093590) (lf 2023543)) (node (lf 121506572230797) (lf 29140413874196) (lf 53332690001951) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 29139809902627) (lf 69823216672815) (lf 9076870068535266164902)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 92919941079177) (lf 15705260236) (lf 140203773485231)) (node (lf 18143619751945) (lf 35737416622125) (lf 6510288969) (lf 16577650871)) (node (lf 4228112407) (lf 531458844581576726) (lf 1008928926708973726) (lf 3293455))) (node (node (node (lf 84122371432581) (lf 102265050841116) (lf 84122371432581) (lf 84122371432581)) (lf 99517145063587) (lf 141300197695665) (lf 15638257865)) (node (node (lf 1220629) (lf 2080894) (lf 1220629) (lf 1220629)) (lf 102816082665643) (lf 15906611405) (lf 1153052362330144944)) (node (lf 119309428007049) (lf 11879686313) (lf 6241869851) (lf 8255283293)) (node (lf 18143888220177) (lf 106115288703145) (lf 141302345441489) (lf 3227943))) (node (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 8412526040113556504708) (lf 112163609419908) (lf 16040960235)) (node (lf 99516339626117) (lf 97318390292645) (lf 15101206673) (lf 2056437)) (node (lf 120409073885339) (lf 3691405331) (lf 53332555816989) (lf 140204578824415)) (node (lf 106113677910169) (lf 846779546229620890) (lf 15772459235) (lf 3195205)))) (node (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (lf 3422871587) (lf 35738356244511) (lf 61029808136231)) (node (node (lf 3288604689) (lf 139650057355316) (lf 3288604689) (lf 3288604689)) (lf 1035927981128999074) (lf 110514274869385) (lf 1957999)) (node (lf 118209782161559) (lf 4228243495) (lf 9076798002144061571270) (lf 974903)) (node (lf 8117414157133615939732) (lf 6936804533563976614036) (lf 69825364418591) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275619) (lf 96114251522628260181950494) (lf 57731273498697)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (lf 6789194545579406164104) (lf 7315529805) (lf 16040960177)) (node (lf 396334361072549896) (lf 35737416605713) (lf 123709622509769) (lf 1007723)) (node (lf 10805829787) (lf 828762948696850582) (lf 1843297) (lf 3326229))) (node (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (lf 125906229436579) (lf 1153027620096901280) (lf 15638241449)) (node (node (lf 15944596496389) (lf 139653278580836) (lf 15944596496389) (lf 15944596496389)) (lf 129205167038635) (lf 1712209) (lf 1153051262549885104)) (node (lf 7969822186296669536392) (lf 106114751733905) (lf 14967087323) (lf 8188166236)) (node (lf 53328528777233) (lf 864792845495992472) (lf 9445746397716005191840) (lf 3195179))) (node (node (node (lf 112711552835717) (lf 105564659515436) (lf 112711552835717) (lf 112711552835717)) (lf 30239724216359) (lf 179226167279687) (lf 1941613)) (node (lf 1237015) (lf 130303739125901) (lf 5839151123) (lf 2056439)) (node (lf 981871590655615122) (lf 12550840499) (lf 6241755165) (lf 1153061709118619870)) (node (lf 106113677893785) (lf 9224218816401005428890) (lf 1876069) (lf 3227975)))) (node (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 12013838499) (lf 69823350956087) (lf 4353927054535982366758)) (node (node (lf 14026940557) (lf 117659958689846) (lf 14026940557) (lf 14026940557)) (lf 26940786663433) (lf 8560226109437932765320) (lf 1648386740300103726)) (node (lf 819742003801809042) (lf 11879702695) (lf 9076798002144061472918) (lf 7986798679)) (node (lf 1302559) (lf 9002857884217955877012) (lf 123710025195679) (lf 3211529))) (node (node (node (lf 40134925950981) (lf 105563317338136) (lf 40134925950981) (lf 40134925950981)) (lf 29139809902597) (lf 4362584096) (lf 57731273269289)) (node (node (lf 3025491222364862709779) (lf 117661166649416) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8560118009301034123400) (lf 7315496973) (lf 17248936113)) (node (lf 119307280507029) (lf 97318524526761) (lf 123159866687688) (lf 8523833435)) (node (lf 14966579355) (lf 1107986675685179542) (lf 436900847076180048) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 99517145063557) (lf 1613893) (lf 1925227)) (node (lf 10182728842672787832836) (lf 837765199746654370) (lf 1513254010118275088) (lf 1007715)) (node (lf 32437539397651) (lf 7084346957107568115856) (lf 14967070931) (lf 69826438225983)) (node (lf 53330676293657) (lf 1531963) (lf 1859683) (lf 3244337))) (node (node (node (lf 918828892453707908) (lf 125355869110316) (lf 918828892453707908) (lf 918828892453707908)) (lf 10847144907794660253730) (lf 14362935495) (lf 7315693645)) (node (lf 47830836387863) (lf 8707655931444491223180) (lf 14698569875) (lf 2056419)) (node (lf 51129237069845) (lf 12282388643) (lf 123160135155916) (lf 17249067233)) (node (lf 123708011454621) (lf 106115557187741) (lf 486445941139456036) (lf 3244363)))) (node (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (lf 15235113123) (lf 34638576148511) (lf 9076870068535266394310)) (node (node (lf 11879587985) (lf 1523770) (lf 11879587985) (lf 11879587985)) (lf 468396903785332744) (lf 181426532859980) (lf 17114718439)) (node (lf 18143619768341) (lf 16040452263) (lf 53332287348761) (lf 17114783959)) (node (lf 6375612447) (lf 30239992635415) (lf 140202699612375) (lf 3162383))) (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 55528894341157) (lf 106115557171361) (lf 7047028777)) (node (node (lf 10403111059) (lf 1753174) (lf 10403111059) (lf 10403111059)) (lf 32438613270563) (lf 14027432077) (lf 17248886993)) (node (lf 88520954912905) (lf 11879702697) (lf 1794139) (lf 17114816731)) (node (lf 35736342749213) (lf 101717107974297) (lf 436899747296051232) (lf 3178785))) (node (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 125906229502117) (lf 1459221259950268420) (lf 7449960547)) (node (lf 99516339626131) (lf 59926403964965) (lf 14027432081) (lf 811059)) (node (lf 10404369013426501148690) (lf 3557187619) (lf 16846119067) (lf 572024230268092478)) (node (lf 87046201075363972919820304) (lf 549473243359428634) (lf 7181492323) (lf 3277119))) (node (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 44535120453701) (lf 15906726117)) (node (lf 10256632915856673923090) (lf 1433647) (lf 47834326425623) (lf 1859763)) (node (lf 414348759850500116) (lf 1482805) (lf 1826911) (lf 141304291655872)) (node (lf 123708011454609) (lf 106115557138605) (lf 9003074085041039229092) (lf 3178833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x234e460851d117d 0x23562b385810b71 0x235e28286e1074d 0x9c430986df0749) (w 0x236e10a800a91b3 0x23763248283056d 0x237e12382570015 0x23860fa81e50109)) (q (w 0x238e128825f0ca9 0xccc3cf88290fa9 0x1ccc3a548e580fa 0xc3c9879091cf) (w 0x23a619184348f23 0x1fda475c66f0e95 0xc24f8787104e 0x23be1ad838491db))) (q (q (w 0x1e1a478c35d0705 0x1e2600187878f12 0x1f43c2882b0f41 0x27436748f38006) (w 0x23d632783530572 0x176447bc2350bed 0x23ee27b870291f3 0x10da47ec3c70899)) (q (w 0x139c2e848ff83a2 0x23d612c88f49203 0xb6a481c1d7086d 0x241617e82f9042a) (w 0xe0a483c35d0709 0x1a1c2ff49098472 0x236638c88d89217 0x17fa486c3230d9d)))) (q (q (q (w 0xe92487c68704be 0xd2c228491184e2 0x245610c82909227 0x29248bc23f0705) (w 0x8c41c1491980ce 0x24762b685b89237 0x247e0f381f90109 0x1e4e03e87930f51)) (q (w 0x19c17e47a98fe2 0x19bc2b187509243 0x22e632788b89247 0x1c6430986df0751) (w 0x249e0b183ea924b 0x1143cf88290f29 0x79c229404580fa 0x88c2ff492986a2))) (q (q (w 0x1ad4357892b853a 0x18d445d492d8646 0x24c62618466925f 0xfba499c525116d) (w 0x9c4309493582ca 0x24e62bf8758926f 0x16e249dc1c90875 0x2fc08b493d8b0a)) (q (w 0x1914310493f836a 0x20ac3fa49418bca 0x250e03e849f0f42 0x5ba4a2c4210eb9) (w 0xd443664947836e 0xf241e5885c9293 0x22e645c885e90bb 0x17e24a5c4e10ba9))))) (q (q (q (q (w 0x12624a6c5d90c5a 0x20ac3e7494f89c2 0x95432882b28f9f 0xd1c1a8886e92a3) (w 0x254e06e839290df 0x20ac3db495586e6 0x144a4abc7b10f6f 0x1df436749598e3e)) (q (w 0x256e343834b09c2 0xe424aec3710721 0xcf4042495f848e 0xcf413f82b692c3) (w 0xebc37a83b692c7 0xe924b3c27f12cb 0x25ae387896986b6 0xe1a4b6c7210ed9))) (q (q (w 0x21bc15c496f86b6 0x9ec1bb83b490df 0x25ce37783ea92e3 0x1ccc3a649758766) (w 0x25e633c874a92ef 0x1c8c28a497b8e5a 0x1d041f8497d88ea 0x260629a88c092ff)) (q (w 0xeca4c1c2830569 0xd1c15c49858e42 0x92c1cb498784a2 0x262e2f285fc9313) (w 0x2a4c6c2490569 0xae24c7c37d06f6 0xbd24c8c34704aa 0x9fc04249938596)))) (q (q (q (w 0xadc10982b8932b 0x266633c8750932f 0xfaa4cdc27f075d 0x16143ae499d835e) (w 0x268616583ee933f 0x22ca4d1c6f90a25 0x1c7c3b749a58842 0x9641ca49a78b32)) (q (w 0x26ae1fc83ea9353 0x17fa4d6c7f5093d 0x11d428c49af8bd2 0x26ce16383e89363) (w 0x26cc4dac9270109 0x26e636d874c936f 0x26ee38a8421074d 0x26f618f8319056d))) (q (q (w 0x26fe351833f0d99 0x1bb43738067136d 0x1b5436d875c9383 0x271639c83da9387) (w 0x1d7e3b086d10ebd 0x1d860db855b0b51 0x271e32c865f0be9 0x1dd24e4c72d0e95)) (q (w 0x11da4e5c3eb0ab6 0x1e124e6c47b0c96 0x17642fb49cf9056 0x43c23a851493a3) (w 0x1e0c3f9849e93a7 0xd541a080848f07 0x275e37b876c93ab 0x276634f82830c41)))))) (q (q (q (q (q (w 0x276e33f85e70bf9 0x10d24eec33f0109 0x6f421b49df882e 0x278e085808493c3) (w 0x279634c85eb0c3d 0x1b344ea859d0ee5 0x1eaa4f3c69f0e3a 0xc06b87811052)) (q (w 0x27a604f80848f57 0x1f7a4f5c25b0569 0x10bc3efc7a51042 0xdbc1c8442f80fa) (w 0xf3422949ed87e6 0x5ba4f7c1f9069e 0xfaa4f8c0bb0aaa 0x6d40b749f386ea))) (q (q (w 0x18c4138829c93eb 0x17dc36b874a93ef 0xe3c376839893f3 0xe6632282b0871f) (w 0x1892488c7191221 0x179439184750c86 0x27f608783b493f7 0x180c261802108cd)) (q (w 0x27fe12d82b50bfe 0x180a500c35d1235 0x14b40964a0388c6 0x86416d4a05807e) (w 0x10741d24a078636 0x1c417e4a0984de 0x127c3c687f89417 0xa8a3fcc8090f1b)))) (q (q (q (w 0x9ec1d84a0d8466 0x284632986ce941f 0x17fa09cc139055d 0xf141d94a138c8a) (w 0x4c250bc10f142b 0x286e0e58a19807e 0x145250ec10f0765 0x72421b4a1f821e)) (q (w 0x1fde3fb849e9443 0x1812511c6410bfd 0x97c1cb4a25898a 0x28a605c83b2944f) (w 0xec2515c1d10875 0x136c3674a2d8506 0x28c6195843a945f 0x1f2519c5d90c21))) (q (q (w 0x3e409547a18f42 0x286e2948a1a946b 0x28de1a483390109 0xe9a51cc46d0c29) (w 0xa8251dc0f90e36 0x3c44794a3d84d2 0xd6c1c14a3f81ea 0x28f60188a3c9483)) (q (w 0x290e2ef85e111d9 0xe3a522c6ef0761 0x1ccc4bc4a478802 0x292626a848892f3) (w 0xee2525c35b0751 0x19bc3a84a4d84d2 0xdbc1fc8396949f 0x294e068838494a3))))) (q (q (q (q (w 0xe3a3fec7fd093d 0x15b43a64a55878e 0x16a52cc73314af 0x4fe04c801d027e) (w 0x145428b84f30b51 0x259e1e0896694b7 0x6342a884c90aed 0x1a7c30f4a5d831e)) (q (w 0x15c15b4a5f8e3a 0x1fa641387e894c3 0x298e41487810005 0x2704532c1ed0329) (w 0x270637386ed136e 0x1d72532c06714c9 0x16042814a678e5a 0x1a84310458189da))) (q (q (w 0x29a637286e90502 0xb62535c165031d 0x179c3554a6d8cd6 0x26e41c24a6f8bca) (w 0x1c842ff889894e3 0x114a44cc6f10dca 0x179452f4a7386a2 0x29de396874c94eb)) (q (w 0x27aa53cc6d50709 0x12842bc49eb809e 0x19342fe45798afa 0x29ee4dc891a8afb) (w 0x188253ec9b90705 0x180253fc2810d52 0xfaa303c6070dd2 0x29ca540c37507ee)))) (q (q (q (w 0x1bbc3b84a83879a 0xd3c4b047718ee6 0x25861188a408ee7 0x219a497c92f10bd) (w 0x219e497863f0c66 0x24be11f823110c9 0x2a1626084bb0929 0x15462a8854f0a1d)) (q (w 0x15e2543c68f0eb5 0x129a544c1ef03fa 0x1b3436784c70cce 0x2a2e13f83b08ccf) (w 0xecc1d8810b1329 0x2a3e2b18a76951b 0x180612a85e50c01 0x1dba548c2cf07d1))) (q (q (w 0x1c7c2cc852f1346 0x2a4e1ad89089347 0x1b2a54ac6a30ee1 0x15ea54bc69b0d02) (w 0x6f4228457b82e2 0x191c34f86cc9533 0x2a761fa84509537 0x246254fc6890d95)) (q (w 0x1614450491989ca 0xfaa451c8a31152 0x24422a9c5530aaa 0x1bec1f34aa186b6) (w 0xfb616383e787da 0x1852551c7790899 0xe842834aa58a02 0x1e9641087a4954f))))))) (q (q (q (q (q (q (w 0x10b43efc7df00f9 0x2aae018814a9553 0x144628886f30a2d 0x181a28bc6a50ed9) (w 0x1efa556c68704aa 0x76c3dfc79f1052 0xf3422541db80fa 0x1efe3df807c955f)) (q (w 0x2ac63bc869f0d8d 0x1bd41bd8a6d0ed9 0x27540b183e707d6 0x1d041fb83410ef2) (w 0x2ad634082fa9567 0x250a55bc3f51225 0x114255cc58f0b16 0x181a559c3f71566))) (q (q (w 0x131c3654abb8d0e 0x1a6c3b64abd8976 0x2a463a18a90957f 0xff45484ac186ea) (w 0x25da562c3751587 0x43c2884ac78ac6 0x2b2e2b1874c9593 0x2b3626384c905f1)) (q (w 0xeca567c6fb0edd 0x1f0208ac727022a 0x20723e0c7d91042 0x127c34a87f51056) (w 0xc3c387b88fb3 0x14c48c478782ba 0x24663a183e88feb 0xb6a568c2cb07d1)))) (q (q (q (w 0x5741f04ad38cd6 0xd3419d808495ab 0x174435c877095af 0x205433e4ad98b3a) (w 0x1fce24f87f31052 0x90c3c088290f85 0x44c1d947818006 0x2b76396874895b7)) (q (w 0xbe256fc6df0bed 0x1bdc3104ae18d12 0x2b962f4822095c7 0xbd2573c57f0ee9) (w 0x9c414f42cd859a 0x2bae02482ae95d3 0xc823c2c7850005 0x3e41d44aed8502))) (q (q (w 0x2bc61e0844a95df 0x1e22215c7df0855 0x1f7e1b0835f046e 0x1c84579c7410ee9) (w 0x2bde3bc8a9c95eb 0x273e00189cf0f61 0x187a3d2c7a500f9 0x184a57cc72308ea)) (q (w 0x1de42294afb8bb2 0x6160c289f095fb 0x24524f8c31d14d9 0x192453449158636) (w 0x243e382890e94d3 0x258a4adc64d12b5 0x193c4c849638782 0x26ee1b189ba9323))))) (q (q (q (q (w 0x26ca4cdc3751335 0x18b44e84a6d86ea 0x1806322860093a3 0x2bda53fc71d14fd) (w 0xf344944af78696 0x25d61ba89749253 0x272a47cc63111f1 0xdd44db49cb8e8a)) (q (w 0x279e3bd89e6936f 0x2aca546c3c51519 0xff44e04ab395ee 0x1e2e3c580029383) (w 0x1f2001c78f0005 0x1e7c03e478f8f46 0x1f63d3807c8f3f 0x13c224fc7fb093d))) (q (q (w 0x201427847a39006 0x13c640084f08f4f 0x1f322f1c8130bc5 0x20a440d47cd9052) (w 0x1e7e414879e8ff7 0x1f9a3cdc82b0f35 0x20ac40347e79056 0x1e1641587849003)) (q (w 0x1fba401c82b1359 0x209c3d647ef904e 0x1ece41387b28f5b 0x13c23e3c8270f8d) (w 0x20843c544f1904e 0xe40880028f17 0x127a03ec81100f9 0x1f8c3ce449f9022)))) (q (q (q (w 0x1ebe3f187ae8f3b 0x1f2a3dec7e30f79 0x1f8c3f047cb8fc6 0x1f8e1fe89b68fc3) (w 0x129a402c7791565 0x204617c88078d02 0x1f0c3fb86770485 0x1ca121ca630f12)) (q (w 0xb1c04247c3804e 0x206e16784a69027 0x189a410c16d0015 0xe9a311c6230de2) (w 0x1cbc3fb462786b6 0x1d443a585690ade 0x20a60b183e6904f 0x1e44415c5dd0dc5))) (q (q (w 0x16143fe878d0f46 0x1bd44b947a38b06 0x26b63a083ea92e7 0xfaa4dbc0490149) (w 0x2bde3a28ab39042 0x2bfe1af83610f11 0x2a060b387451501 0x2c0617782eb005d)) (q (w 0x2c0e02984e50149 0x1c0a4bfc37512fd 0x1c8c23c4b058bce 0x20e2583c5110a26) (w 0x20f2584c52b0a4e 0x20e2585c5210a5a 0x1582499cb0b1266 0x1b9c1f54b0b8e8a)))))) (q (q (q (q (q (w 0xdf454884a6961b 0xb2c48c84a69523 0xfa4165828c961f 0xebc1d986ef0e4a) (w 0xd0c55743af86ea 0x28dc08583ae955f 0xf0c557844b0672 0x17ac336433987ea)) (q (w 0xff449043af8d4a 0x139c3bb86ce9243 0x15b40e8817e955f 0x2c4638a83a482ff) (w 0x17fa589c2350545 0x11ca498c6031262 0x89414f47a98f52 0x9ac51f4b1584d6))) (q (q (w 0x1ee63dc815c962f 0x2c5a58cc80f0b21 0xd8c4dd83a504de 0x10d258bc4210e2a) (w 0x1f4c1604b1b8656 0x2c7e3318b1d8006 0xe4a590c46b0a21 0x1a52591c37301be)) (q (w 0xc34331807d1046 0x2c9639c875b07c6 0x842593c035053d 0x4c2594c2bf0bc2) (w 0x250a595c03903aa 0x1852596c5830b12 0x9c43188b2f8bb2 0x1fbc2384b318e32)))) (q (q (q (w 0x1c4c4cf4b338f1e 0x2400380e8933f 0x2cde077812c966b 0x2ce639c8411133d) (w 0x1e0e26b87830ffd 0x2cee2ec86310bed 0x2cf620c841b0f1d 0x187a59fc2310711)) (q (w 0x14125a0c46b0d1e 0x10445104b438afe 0x2d1e10c83b8968b 0x2d2623086430bf9) (w 0x1d722bec4610af9 0x133c2de4b4b884a 0x2d3e3478620969b 0x2d4639c85891695))) (q (q (w 0x77a5a9c0b10f0d 0x67c3ae41df8f7e 0x6a45a54b55833a 0x15345a94b4b8e72) (w 0x273e4e7810296a7 0x2d5e19881d30871 0x1ce45aa8b4b0255 0x2d6e405859096b3)) (q (w 0x2d76194840d0869 0x7045afc40f086d 0x2d8e191829c96c3 0x2c9621089111649) (w 0x2d9601a801b0545 0x203c26b85930b79 0x2d9e3cf87a50ffe 0xe5c1c7836d07a5))))) (q (q (q (q (w 0xdb41dd839296d3 0x2db62f0861496d7 0x2c6a5b7c03f053d 0x4c1504b718822) (w 0x282c2534b73853a 0x69c0954b758496 0x2de6073800a96ef 0x2dee1b683bb0721)) (q (w 0x1e825bec2290bed 0x10ea5bfc429084e 0xc8c2284b8183ae 0x2e1627085d09707) (w 0xa725c3c2690c25 0x108c192875b0622 0x71c0984b898e72 0x13742e841c78072))) (q (q (w 0x112c1dd88949717 0x23025c7c421171b 0x252e29588b51296 0xec25c8c36b0f11) (w 0xe9a5c9c36d0776 0xd8c1ee4b95883e 0x2d663848b58972f 0xa8a5ccc1c1086d)) (q (w 0x1dc25cdc0350476 0x12dc0304b9d8b32 0x89415f82e505c6 0x2e863268466973f) (w 0x113a5d1c1d30f1d 0x9ac14e4ba58776 0x2b644ea4ba7844a 0xd45064ad988a2)))) (q (q (q (w 0x2ea65d38789141b 0x2e425d5c1030255 0x1c8c4d84bad86d2 0x179432185fe9363) (w 0x2df62ee8b7c975f 0x112a5d8c121053d 0x1222178ca4705e2 0x6841ee4bb3807e)) (q (w 0x2ede1d083dc976b 0x28da3fcc7f90ae1 0xeec1b6844b022a 0x22d25dcc421112a) (w 0xfc2434bbb8a5a 0xbc61dd82f0977b 0x2d660e38b590f25 0x2efe38484110eb5))) (q (q (w 0x2f0619881d30875 0x2f0e382825f16d1 0xcd25e2c08f0261 0x10843ad4bc78fb6) (w 0xda415f83e09793 0x2c0778b469797 0x39c1b687210256 0xbd444a80c701be)) (q (w 0x1014191840b16d2 0x75c426843b086e 0x1ddc460852b0ada 0x230c12f88c70e0a) (w 0x19643388873177e 0x1d2c337874d0cea 0x299a5a3c8ab0e66 0x231c3848b698822)))))))) (q (q (q (q (q (q (q (w 0x15942a088c10eee 0x1e4c25a8b470ffa 0x2d845e0874b0e9a 0x2d1e39988ab16ba) (w 0xc1c5b98b171719 0x1e4c211875b0622 0x2e361a58b511656 0x1d6c2c28bb9117d)) (q (w 0xd8c4884bb98eb2 0x19645dc8872979b 0x22525dcc7330cea 0x63c1788155172e) (w 0x2e345c780c7032a 0xf6a178c4010696 0xaf411282331722 0x3625c4c4231712))) (q (q (w 0x4bc15180a9002e 0xe459581d5065a 0xbc44398b890f26 0x2ee43fe87f70f5e) (w 0x15b42b2884d0802 0x2d44473874d096a 0x2304463852b0e12 0xdfc5a3877d0ef2)) (q (w 0x89c3c242f18e66 0xe0c5c4c7a1168f 0x34c198832916c2 0x75c1c2843b0196) (w 0x19644e44b8d86ba 0x23043bb88c7177e 0x1e9a5c6c733171a 0x1d6437187910b0a)))) (q (q (q (w 0x32c06982270f4f 0x241c1c186590cb6 0x230446387091392 0x2e34455877d0ef2) (w 0x2e361ae8733093a 0x1e8406580d3168d 0x2d845e089070706 0xb025c7c35d16ba)) (q (w 0x151c1f083dd0616 0xc3c487d30fee 0x32c0698227096a 0x241c1c189770e96) (w 0xe1ae87331402 0x20ec1788885171a 0xdcc1b88b7885e3 0x1882185c391071e))) (q (q (w 0x2de639285ed050e 0x106421a4b8d8c8e 0xcac5c04b918652 0x2ee61d082a0972f) (w 0x4c2178c2f1113d 0xda41f04bcf8866 0x2e7634f8b9c97a3 0x1daa5e9c2690761)) (q (w 0x18525eac69b0e7a 0x3d45ca4bd78dba 0xd8c5044b9586c6 0x2f6618387d89413) (w 0x23120ccc19907b9 0x1c2c46388bf173a 0x2e6a5edc7090e1a 0xdac3c48035179e))))) (q (q (q (q (w 0xf7e16083df07c2 0x17e2415c3691055 0xdac06c8019002e 0xb041ef83e10dbe) (w 0x151c4608bdb1056 0x250c2b485650a86 0x12d439986710cf2 0x1f43e9878f0f5a)) (q (w 0x1c3430988c487bf 0xfc45a8b67175e 0x75c21d8131052e 0x2d9e5d788c49057) (w 0xa5c01f8613116a 0x2f6c0e4893b0262 0x202441588c10ae2 0x2f045b08b5d0f4a))) (q (q (w 0x5dc5e887889013 0x101442680cf0192 0x2efc40480c71786 0x127432c865b0cba) (w 0x1e3c439867d04be 0x1f440c866f096a 0x22ac5b08bc116ba 0x2a404c8c30e0a)) (q (w 0xa8a40cc0e701be 0xf84091882b85be 0x1e1205bc36b016e 0x49c4154b9f973e) (w 0x2e7c1b580b707c2 0x24ec2a18547141a 0x19d419589430876 0x1e841bf83df1012)))) (q (q (q (w 0x1ccc3a5874d096a 0x2f045ae879f0f32 0x252a05bc8ab16c2 0x2dc1b5c51b0a5a) (w 0x268c46340b785e2 0x3e458b88b5117e 0x4ac01a803f01de 0x244c43943df8262)) (q (w 0x250c404c6750f33 0x28243a684b50aca 0x2e9444a870f172a 0x2132415c8e70e66) (w 0x268e3a6894b8ada 0x2cac4158b178802 0x15a40ef4b9f8e66 0x2e5446083df1286))) (q (q (w 0x2edc15041df9412 0x4c43fc808f0a8e 0x77c01c81c7025a 0x10c439984b51012) (w 0x2e9444a874d06c6 0x89417143df8e66 0x28340ab81790f12 0x5e615e832507c2)) (q (w 0x231c0cb89d515f9 0x8960e38b590f26 0xc940bc8a0d1759 0x1fdc44a83bb044a) (w 0x15a433a81df0ffa 0x213443984b5038e 0xf7c20083ff0e9a 0x1ccc5cf88c117b6)))))) (q (q (q (q (q (w 0xa7a0bcc8e70862 0x3641ee80170742 0x63c3d780f102aa 0x75442687fd025e) (w 0x20ac2b685650072 0x5e4063837f0e66 0x22541b18809096a 0x231a06cc8e7174a)) (q (w 0x21320e3c42115b2 0x5540bb81df831e 0x36446081c707ba 0xd8c0bc80c70e66) (w 0x1ccc3a68ba5112a 0x1ff45e5879081b3 0x3242b481770cea 0x213443984b5019e))) (q (q (w 0x36420083ff0e9a 0xdac39988e702f2 0x10da05bc2f1016e 0x16e2064c40f0332) (w 0x20ea06cc19b0352 0x2e3c45540b7816e 0x21320ccc88502f3 0x21cc06888090806)) (q (w 0xc50089070e96 0x1ccc1788199110a 0x1db205bc83b016e 0x6520ccc69b0e7a) (w 0x176c47b422580ce 0x2de05b889e857b 0x297a178c5e5121d 0xc5c1ab436b88ea)))) (q (q (q (w 0x188436286c709ce 0xe8638e85e50d3e 0xa2a1efc57f0ee1 0x1884363824f0682) (w 0x179434f871d0bfe 0x21c59245db8e0a 0x65444a807506c6 0x2064053815d16d6)) (q (w 0x98c127800b0f7a 0x19d45d7857d0ffa 0x21345a8874b0cde 0x29dc2b5856d0aca) (w 0x21cc38287330e12 0x176a03ac5e5121e 0x231c3bc8ba511d6 0x1ccc5cb88ab00ea))) (q (q (w 0x17944878873116a 0x16542534075918a 0xe845c286850cfe 0x2dc446343a18eee) (w 0xe8643988ab0742 0x22542bf81c714cd 0x2e945ed8b85118e 0x13841d0877d13ce)) (q (w 0x179448780751182 0x20ec46188b5118a 0x18d431f863b0c56 0x11842534075816e) (w 0xe845cb88c0838f 0x1f621d0c8731156 0x1d643a584230cea 0x29dc2b7856914ce))))) (q (q (q (q (w 0x2f6c4f3857f118e 0x23043be84e1170a 0xe84200884d14ae 0x23142f2890f10e6) (w 0x1d441d88c3116a 0x18d431f863b0c56 0x202203ac733016e 0x28043a588730806)) (q (w 0x295c42687790006 0xe865c788ab0e66 0x89c32c865b0f4d 0x32c06983830e96) (w 0x29dc1c285650006 0x1ccc1d088c70e12 0x2804439400386ba 0x23040bc895b0743))) (q (q (w 0x221446188b50006 0x18fc31d80751076 0x1e3a001c89f016e 0x1b8a03ac41f083a) (w 0x98c00540b78cbe 0x10761ff844e82f3 0x19740ae87bd0ff9 0x2c42edc3db07ba)) (q (w 0x17a448747a787ba 0x1ef612f8aba8f5f 0x23da404c31f0515 0xcb451f482b8cf2) (w 0x140c5a0875891ef 0x16143ac495b8e26 0x100c22849e78e26 0x1c543ae4a5f8696)))) (q (q (q (w 0x1a9c3b64ad9882e 0x211e20088468d4f 0x1d0c3bb8721157d 0xd3426f8a9e957f) (w 0xd941b38784953f 0x3dc07988f286cb 0x1fdc2c6878e964b 0xddc1bc800a8b1b)) (q (w 0x2d6626786c89683 0x142427787890b19 0x13bc476458d8a0e 0x19cc15e4b8f89da) (w 0xecc14489e2857b 0x2e7e1e186738762 0x4c25d6c6db0eb5 0x45a067c035019e))) (q (q (w 0x1fbc3fb4baf8362 0x2e225dfc46f176f 0xdd41d94b89846e 0xdbc1fc83909787) (w 0xd4c4ee4bcb84a2 0x2f3e10c82d893bb 0x2f461be816507d5 0xe1a5edc37b15a1)) (q (w 0xc6c5e74bdd8482 0x2f7e26d84cc979f 0x2f863c287ed08dd 0x4025f1c31f0ed9) (w 0xe943c581a70f6a 0x71421b41018752 0x122a5f2c4150f17 0x15fc5834be7807e))))))) (q (q (q (q (q (q (w 0x17943124b0781de 0x2fae260860697d3 0x2fb61b883bd141d 0x10e25f7c4af1285) (w 0x11b43084bf183ae 0x2fd60e885ba97e7 0x2cea5fbc02d08cd 0xc643554b3b8472)) (q (w 0x141218cc6cf0d8a 0x3e428f8a3b0dc2 0x2fee39b875897f3 0x14425fec6dd0c21) (w 0xc42444bff81de 0x300e39b89429803 0x300a602c45b15fd 0x2fdc2fe4c038e6a))) (q (q (w 0x296c380811497ef 0x15fc2de4c078a2a 0x6e405c81169813 0x18a208bc5150a1e) (w 0x1c7434f877713ae 0x2b3e56783b293af 0x10ba605c4570be9 0x1eaa606c5850b0e)) (q (w 0x2a407f4c0f8032 0x304e0e5891c9823 0x1f7e1c487df0709 0x305620c841b1285) (w 0x2e1a60bc45f0915 0x19c43fb4c198d1e 0x6c40d98ace9837 0x1bec0dc8984959f)))) (q (q (q (w 0x275435a876d0ee2 0x307e56f8382983b 0x1e1457f80cb0709 0x2bfa610c7a10f1e) (w 0xe241c18c2381a6 0x309e0688388984b 0x46a614c6d70be9 0x76421d411b8372)) (q (w 0x250a616c3311857 0x2f942098c2f83b2 0xe0a618c4350876 0x1fda14ac3a5052a) (w 0x1d2c25a8c338aca 0x1cc43a64c358e9a 0x25a261cc565186f 0x30ee38a862504d2))) (q (q (w 0xa561ad82950869 0x141a5dccbb9025d 0xd943d04c3d8dc2 0xdc41b9800a987f) (w 0x141c37083a89883 0x1c6407c852308da 0x98425c84669887 0x1a1c2fe85ff0d9e)) (q (w 0x9ac4794c458696 0x15ac401426f84de 0x11b42844c478aca 0x250c33d83329893) (w 0x1d343a8872f0e62 0x1d2a625c79f0faa 0xccc626c72f0cea 0x15942b587fd189f))))) (q (q (q (q (w 0x1e4c3cf87d51896 0xe0a625c413082a 0xd1c3634c518412 0x31560de813098a7) (w 0x23604680890b79 0x315e34f871d0ed9 0x31662cc87770ed5 0x29d2614cc290e95)) (q (w 0x13142334a758c82 0x180417e8c5b804e 0x2be262ec68704aa 0x317e2f289fb1012) (w 0x522630c1e30109 0xd1c5054c63820a 0x1a642f5862098cb 0xd441e382b098cf))) (q (q (w 0x1a642f58af898d3 0x31860f98c6098d7 0xcca178c64105e1 0x8bc3c44c6d847e) (w 0x31b611c8c6c98df 0x31c61c186df0bf1 0x1e14639c0cd0709 0x31d6117824115fe)) (q (w 0xec263bc6df1211 0xa0c3928c79878a 0xc1c181861298f7 0x24c0d5878e98fb) (w 0x31fe18285bf0b72 0x32060a981b1029d 0x260a641c41714cd 0x15b453e4983878a)))) (q (q (q (w 0x298c3f2845c94fb 0x2e7e3928b9e94c7 0xe0c642c6db0e95 0x8fc644c679190f) (w 0x15a42b78c1a9917 0x26e43c48c1b8e96 0x33406a86db06be 0x306a646c3890706)) (q (w 0x306e36d89b915fe 0x1fdc61bc569186d 0x1e2441386770ce2 0x90460d8385019a) (w 0x29c260dcc8d045e 0xeda647c56d01a2 0xd3c19e80850216 0x160c2dc43b7879a))) (q (q (w 0xd6c48b45678ace 0x1cbc338874a9923 0xd8406583869927 0x1a041664c958472) (w 0xdcc1e48952859b 0x1c14127895c92a7 0x132e2658a2492bb 0x26aa512c1af13d1)) (q (w 0x124c23b49ab86de 0x325e3968a568927 0xa3264cc0d11075 0x186c23c4c9b800e) (w 0x53400e81508c37 0x327602e8150803b 0x327e2ca873f0edd 0x23ca0dac1b50231)))))) (q (q (q (q (q (w 0x10cc1ed820b0602 0x15415c4ca183b2 0x329602b82b89947 0x214653c1110765) (w 0x32ae202838e9953 0x1db2654c3791951 0x10045b54cad8d46 0x125c2618468995f)) (q (w 0x32c61fd839288d3 0xae24afc37112bd 0x32d60278cb384b6 0x1c4420c86930eb5) (w 0x32e61068274996f 0x1e220dac0bf0369 0xa0c1da4cbb8456 0x13c2318496997b))) (q (q (w 0x2f5e5eb8506997f 0xae2507c377141d 0x7c15b4cc184a6 0x6d44bf4cc38562) (w 0x72c2b685be998b 0xdcc06f83948397 0x33263a0876c998f 0x1b1a665c72d0eb1)) (q (w 0x116c4764ccd8cde 0x13542454ccf88b2 0x334e6498c3499a3 0x28e631785d91471) (w 0x33561fe81650325 0x16fa66bc4d50b79 0x146226ac4d503b2 0xac266cc4f50226)))) (q (q (q (w 0x1ade14186230d6e 0x1882597c62f165d 0x143a66dc5ed04fa 0xdd45454cdd8e02) (w 0x45608a808499bf 0x3386040805b12c5 0xcf4670801f0561 0x2fa2670c96304fe)) (q (w 0x19444f54be98c8a 0x16142c18bbe93d7 0x14642488512977f 0x338e39381b48923) (w 0x2baa605c66f1815 0xdd41d84aeb84a6 0xd3e1a78ca299cb 0x2fa6141872517d1))) (q (q (w 0x339e37886e50bfd 0x2bda5fecbfd0a0d 0x2bde1be8009000a 0x18be2ec862f0bed) (w 0x17e206bc01701ad 0x310a674c45b0482 0x102c5e64ceb84e2 0xe0c06a8b46979b)) (q (w 0x12dc0c04b47870a 0x33be16783ee99db 0x95e07282570729 0x30fe01c8035187d) (w 0x1e3a678c2190519 0x10ec2068cf383b2 0x5940054cf5886a 0x63e0ca818f00d6))))) (q (q (q (q (w 0xeba3e1c4c50f85 0x191c63543af8e7a 0x33663938cd898d7 0x2d222bec6850af9) (w 0x17945114b498bca 0x287e3938a1e9447 0x2a2a62cc71f18b1 0x1de46564cf78e42)) (q (w 0x32d63288cb499f3 0x2baa65fc651197d 0xda45944aeb868a 0x294e1ae8a529653) (w 0x319262fc64318bd 0xf046704c658d12 0x274e29989d299c3 0x2c3a4f5c9eb13fd))) (q (q (w 0x1c5c5fe49ff86f6 0x2dd62028b74961f 0x235a5fcc71b17f1 0x14a452448d78e36) (w 0x1b063608c1c8a53 0x292639e873f094d 0x274a567c721159d 0xd1c62e49d38e4e)) (q (w 0x14a601d852897fb 0x2c2a360c7210d81 0x1a643364b0b82ce 0x2d3a60ec2cf0d02) (w 0x1a8c3634b4f84d2 0x33ee1fe83ea98bb 0xd6c38c82710751 0x18f631e8b1299fb)))) (q (q (q (w 0x772589c9c31221 0xf0c1d947bf8f7e 0x8dc113878899ff 0x32c60718cb09a03) (w 0xe241c18c2319a5 0x340e2b587509847 0x1b6c1c14d058cee 0x341e11c8c230472)) (q (w 0x40a684c6311055 0x24623dac7a50f6a 0x59c1f549198cd2 0x19fc2ff4d0b8e8a) (w 0x17fc2608ba09a1b 0xd7448b4ba18c0a 0x343e37b876e922f 0xb4e3a182d307d1))) (q (q (w 0x4ba688c07d1045 0x1d62689c1d50072 0xbf268ac75d0626 0x78c4ea4d1780d6) (w 0x272268cc44d089e 0xd542284d1b8cde 0xe0c16f874a9a3b 0x1b1a16fc35d07c2)) (q (w 0x33e225ec6cd097a 0x1bec67c4d1f8e82 0x348e22480029a43 0x2682692c08b0261) (w 0xff40b38745131e 0x349e06a8afe9343 0x2c42694c36f0725 0x1a2c2534b118842))))))))) (q (q (q (q (q (q (q (q (w 0xbe434488109a57 0x34b61ad8a3a9023 0x267a695c6831a55 0x1c44ff4d2f8e5a) (w 0x27fe00389a107fa 0x1f6214ac70f0529 0x1b4c1d24d318962 0x18ec46146d38dbe)) (q (w 0x204269ac8611a67 0xff400389a113fe 0xb2c4148ad70596 0x1b541d1481187fa) (w 0x2b5c57043a38756 0xf4c1c843ab82c6 0x26861b18b109053 0x27fe1b380f10751))) (q (q (w 0x31a2570c3bd0721 0x250a588c64f04b2 0x2a41d44d37865e 0x34ee13889a09a73) (w 0x32ba69ec2dd0d19 0x13fc30a4d3f81c6 0x350e33c89d09a83 0xbf252ac25114a9)) (q (w 0x345a6a2c2530046 0x9c41d14d1784a6 0x35260ec87929a8f 0x352e382825f14a1) (w 0x250a615c32f1855 0x102c47f4d4d8126 0x35463938a1c9a9f 0x354e1b683bf0725)))) (q (q (q (w 0xe521dac1070769 0x14626aac36d077e 0x3bc2844d578df2 0x356e10c828a9ab3) (w 0x291a108c5dd0421 0x3941c745dd81c6 0x357e0718d529abb 0x112a693cd270711)) (q (w 0x25926b0c3c303de 0x289a671c3b119c6 0x3ec3c24a278e0a 0x35962b787509ac7) (w 0x64a6b3c4051abd 0x23ca6b4c0e700d6 0x11b428148f38412 0x16e02d82ae9ad7))) (q (q (w 0x285a6b6c7910fe1 0x10d250bc72706ea 0x104421b4d6f8816 0x16e425685bc9ae3) (w 0x5744ab81029ae7 0x13cc58541038162 0x255e065879082bb 0x30762f587431839)) (q (w 0xada2acc5590e05 0x181a6bac09d0146 0x35de345826108ca 0x200a3b0c7610a25) (w 0x1b4452b4d798aca 0x9542f2890a9af7 0x35f663f84369217 0x164a6bfc66f0bfd))))) (q (q (q (q (w 0x18826c0c5bf0a82 0x1c5c45f4d838d3e 0x361e109828a9b0b 0x25926c4c7171199) (w 0x88c6bf4d8b84d2 0x36361828c209aff 0x4ba468cd8911a1 0x341c4614d89834e)) (q (w 0x1a8c0424d0790c2 0x1dbc3b685a31b1f 0x364e38488c69b23 0x334a1b5c64706d5) (w 0x29d26cacc2318de 0x12226cbc8bf08ea 0x21cc191868716b2 0x18fc01f8a310876))) (q (q (w 0x19046cb846b116a 0x364c4628a750d3e 0x75c295870d0e16 0x230445588611a0e) (w 0x27e04f835696b3 0x341e34f86470d89 0x232a6cbcd971189 0x23226ccc47714ea)) (q (w 0x1c3445f4d9b9212 0x14bc56585ca9b3b 0x1ddc2708d9d0b32 0x36646cd4d9f8da2) (w 0x3666386870b0daa 0x1c2c462869f0ee1 0x230a6cdc5990eee 0x366c6cc49099212)))) (q (q (q (w 0x2d665ac8d931b3e 0x21826ccc69f18b1 0x17a43814b5996b2 0x1de434f896c9b37) (w 0x227c563800292db 0x23144b68894958f 0x364c387870b16b2 0x100c51b8a0a92db)) (q (w 0x21cc11181e30cde 0x28041c18ac70e96 0x213444f86d10daa 0x1cfc46084a7191e) (w 0x364c4b687410e7a 0x174a4b6cb59023a 0x2cdc28c4ac78a5e 0x23143bd8b9c966f))) (q (q (w 0x1c2c4b68b591b3a 0x1c0a4b6c8611b26 0xdd41dc4b5989ea 0x367e2588482973b) (w 0x330e1418cc31681 0x1b541c18d7f0e95 0x6840814d7f8da2 0x368638788948207)) (q (w 0x230c32285e51b05 0x29e406980cb1b2a 0x25b436887070506 0x1c2c4628da11b26) (w 0x2b8c62c4a799182 0x18a44e6862095c7 0x2b8e3248ae2939b 0x1c1c4b68a791b3a)))))) (q (q (q (q (q (w 0x364c4b682830d3e 0x29e634f8ae292db 0x23124b6c96d1b41 0x25b64b68ae38e16) (w 0x232a62cc59f0edd 0x234646887110e26 0xa6a5ecc65917b1 0x19144f54a4d949a)) (q (w 0xf14141896493d7 0x14e02980849b2b 0xf7a650c1c51941 0x9ec4c64da18d1e) (w 0x368e1438624931b 0x369636280a30d8d 0x1fd61a681ed0fe9 0x1bfc354c6a91399))) (q (q (w 0x369e1418a8d010a 0xeba46ec9dd11b9 0x7b404243af859e 0x43402880849b53) (w 0x5726d5c14d02a6 0x167c3b5415d8b3e 0x19246294dad8e7e 0x36be0878bc298a7)) (q (w 0x2f426d8c4cf0915 0x167c3ba4db38e82 0xd543674db58e7e 0x36e62d180849b6f) (w 0x316228bc73d0a2d 0xa0c1db4c598e7e 0x36ee0858984876f 0x1f8a6dec4e51535)))) (q (q (q (w 0x43c6ca4dbf8fea 0x370e4b6883a9b83 0x35fa6e2c03d0911 0x120a6bfc5e50c82) (w 0x2b5c22b86c9099e 0x88c439866f1576 0x19041c1891b0e96 0x168c31f85270d3e)) (q (w 0x287c28988b508d6 0x43c6bf86eb13a6 0x1c1c6ce88951182 0x364c38786d10daa) (w 0x1b544844d7f9b86 0x36626bfcd7f1b8f 0x166408789590df2 0x35fc44a8d931b3a))) (q (q (w 0x14f24acc70f1b86 0x36744ac8d9306d6 0xf8444f436b8bca 0x1fcc511865d1382) (w 0x158c2b2856b0156 0x21cc42687ab0cde 0x1d341118237044e 0xe0c48d8d7b0e96)) (q (w 0x1b544608385018e 0xdac2f7896d0da2 0x14c441d436b9b8e 0x25b44ac8d9d06d6) (w 0x1b46015860286d7 0x23c236ac0ab1941 0x27ac5a049598446 0x27ae37686ff0506))))) (q (q (q (q (w 0x2372650cdb90edd 0x36540858da700a2 0x218c1e28d930e0e 0x25b4386883d06d6) (w 0xdae1b5886091bb 0x1bfc3ba850d0771 0x192431186210dee 0x23746c987070d3e)) (q (w 0x1c3c44a836b0506 0x14360b280c486d7 0x368a1b5c36b15c5 0x1d8406247078bda) (w 0x1d861bc84f50226 0xeca3d3cbb50f4d 0xa241dc4145828a 0x25b64da88dd8e4a))) (q (q (w 0x2bfa232c465005d 0x51452e49b5806e 0xdd40838165018a 0x2b8e070800a94bb) (w 0x4f41d94bb581b6 0x34543ec87589af7 0x189437f83b09aff 0xf1414187250c92)) (q (w 0x10d411b86d49b27 0x35c4478890707ba 0x227c1ae87390822 0x367659c88869b33) (w 0x368e43a8b3910d9 0x29740ca806b0015 0x35fa6d3c811176a 0x31345188db98b66)))) (q (q (q (w 0x15942b58da710e6 0x1cb453b81450ac6 0x370e1ba8537021e 0x15942b586591afd) (w 0x27242c289e71b8f 0x370a6e4c72d14ee 0x218446387250c12 0x371e6e389c89b87)) (q (w 0x231c6cccd9910c1 0x15ac6dc4dcb910a 0x29dc5188c4d0aca 0x182443088730e5a) (w 0x26d43fb4db987fa 0x246c15185650ad6 0x29ec626832b0462 0x21a445e887b0c7e))) (q (q (w 0x250a4dac3fd1b72 0x19d40e281d91a2a 0x28c42b2856b0b66 0x21ac3968a770e96) (w 0xff44da888f10ae 0xe0a435cdcb1b86 0x19643ec49b59a4e 0x2132693c5650ad6)) (q (w 0x29642174db9992e 0x10dc0d584d50652 0x74448e856d1456 0x36e443488bd10aa) (w 0x325c42144d58a36 0x21ac26a4843911e 0x2cc1c244d58736 0x1e2a059cc1101fe))))))) (q (q (q (q (q (q (w 0x349c66540ff8836 0x16145c88a771392 0x182446388bf10c2 0x31ca26ac4d50a66) (w 0x34044da478b86c2 0x6fc0e6878e90d7 0x10dc1988b3c9823 0x2302639cc110876)) (q (w 0x89c3d544d589aa 0x13bc1c28383046e 0x13544554d278dc2 0x73e0e78cd689ab) (w 0xec26e1cc971091 0x260c111838306b2 0xa0c39280570c96 0x1bfc4e64983878a))) (q (q (w 0x1c943ac868f0762 0x14da4e6c5850506 0x22926e5c9831b82 0x1c946724dcd9836) (w 0x36726e7c3c50506 0x223c6e7887f1b82 0x364a6cec4d51b96 0x13544c18dc108ee)) (q (w 0x1352444cd9d1112 0x1ce44e649839b9e 0x370445689831136 0x22bc45984d5078a) (w 0x1cb43ad44d59112 0xdb439283b09113 0x2a456c4d5077e 0xfec4b68a5d008e)))) (q (q (q (w 0xdb46bd80e30292 0x2872023c725077e 0x135439283bf06da 0x232459c88a492db) (w 0x14da4c1cda312f6 0x346b64a1d92da 0x2c46184710422 0x141428486e109de)) (q (w 0xfa415d88bf0b0a 0x1c14111804701de 0x32c41c78a5d0dce 0x1c94304851b07f6) (w 0x9a407183bf06da 0x34bc45f4047850e 0x34be208889e94bb 0x11f40238a5d94ba))) (q (q (w 0x22b426a896d143a 0x11e45588c1118e 0x22b621b81d11099 0x2fba50ec0471b71) (w 0xcc41948bef8e5e 0x1d343a885bf0b0e 0x23542b6891d0876 0x233442a81d10a36)) (q (w 0x25b40238a1d10d2 0x6fc0e6879291ab 0x30dc6268a310ffa 0x235646a88c092db) (w 0x22bc45980471b85 0x93c0bc404791aa 0xefc516804682f3 0x11e39284d506da))))) (q (q (q (q (w 0xee41f4831b0519 0x213469788fe89ab 0xee410c83e8915f 0x2356197843a9167) (w 0x2876429846d1095 0x1efa26ac8b309a9 0x30bc51848b38112 0xff46d34c2f989a)) (q (w 0xdd40a28c2f10e6 0x3fc2b1856b0aca 0x231c53b8d991722 0x2ca697c727021e) (w 0x141434888030f62 0x3fc4f3856b0aca 0x1cb453b85851a4e 0xa8a059c8c5117e))) (q (q (w 0x250c11c8331011a 0x1ec666586910fe6 0x2ca6b6c6ef0fc5 0x146c6bdc39b023a) (w 0x231c0238d2f02e2 0x35f2697c88510c2 0x15b4515878b10d6 0x36e4434885503a2)) (q (w 0x210e69788430a36 0x10d421b83310f7d 0x22ac42188c090d3 0x33c618d8cf09087) (w 0x34be1ba83e90762 0x1a1c6becad705f9 0xefc1b68d509b27 0x210e45f88431b3b)))) (q (q (q (w 0x15946d1cc2d1285 0x332c53b86910ad6 0x16145c880ff118a 0x230443080471086) (w 0x2852421c8c71156 0x369e0878a158e4e 0x2592453cb69114d 0x7846d44995932a)) (q (w 0xdd45b4889e9b53 0x7b40a44dc39b4e 0x285c44f4dcb80a2 0x1d6434887fc9b9f) (w 0x213c60187930ace 0x1c046d34dd19ae6 0x10d26d3c7270a32 0x1ce41ee8d710daa))) (q (q (w 0x1b5600b835d0822 0x1b6439c85051141 0x227462488a09ba7 0x229c6e9875d0822) (w 0xe1436a8382914f 0x161444386d586ba 0x3742451c8a71146 0x73c07f84370832)) (q (w 0x229e45b884f03a2 0x10ec2de8d731a99 0x32dc0e8841b0d22 0x13b450e875d0eb2) (w 0x229c28285090db2 0x35465d8332914f 0x1f41c283830fb6 0x73c3708419167a)))))) (q (q (q (q (q (w 0x10ec28280ff086e 0x232c42981d10f16 0x73e453888d1176 0x14dc6d3857f1b85) (w 0x214e421804708f2 0x194c0ec8b4d0d89 0x1a3c348866f1286 0x332c65b80ff1392)) (q (w 0x1cb453b856b0aca 0x14cc45f88c50b0a 0x76466b48a78a36 0x15ac2b286911286) (w 0x29dc6658cb701fe 0x35a50ec8b70e5a 0x30d41c183850f5a 0x1b6427787590d22))) (q (q (w 0x35e50e85050dc2 0x1cb453b8dc71995 0x312444340d781ae 0x5c406b888d1106) (w 0x1f6c62740d7839e 0x73e2c4807d165a 0xcbc5468d6d10e9 0x10ec65b81cf010e)) (q (w 0x325c25a85b3109e 0x232c396874b14ee 0x228c1ba80d70b0a 0x229c42980ef021e) (w 0x11c28d811d0efe 0x212023c8430526 0x3846e5814903c2 0x11c45540d78096)))) (q (q (q (w 0x1b746c58614808f 0x3941ca41cf8a06 0xdb450a88428f5b 0x2236023853710a7) (w 0x32c40a486e50289 0xf146dc836d01c6 0x210c429805714ba 0x260a0a2c047111a)) (q (w 0xe3c38283fb080a 0xdb41e288df072a 0x43c08381371b72 0x11e0238843028a) (w 0x4de12c87050729 0x9d2023c0471155 0x1efa0a2c7850f8a 0x10dc21a808f064e))) (q (q (w 0x11e02388c09087 0x212429c6e50765 0xabc19bc337068a 0x2a42834345848a) (w 0x11c463488d89de 0x228e40e8696808f 0x52c1dc8c9b00b9 0x1c04041807f03c2)) (q (w 0x1c9c23c8a1f14b6 0x16a428948a7821e 0xa3437c87450106 0x13561ba84d49197) (w 0x2aaa4c1c3310f1d 0x28c45268a15837a 0x21cc50ec32b0462 0x15943d84a4d8e4e))))) (q (q (q (q (w 0x29dc3a58585096a 0x2e4431a88750e5a 0x285415147b181fe 0x285619582311462) (w 0x18d450a8a4d0f61 0xee446584d48f63 0xff440883750e4e 0x4743d880b31197)) (q (w 0xdd430480470736 0x232c43940b382e2 0x285405988d30c12 0x2ce6dc80470c6a) (w 0x234c0b886091af5 0x147469385048f63 0x1ec464b884f0b0a 0x47405980ef021e))) (q (q (w 0x1e1461687a08167 0xe241af8361046e 0x31c5c880ff070a 0x24c2de40b38166) (w 0x250c0ec843b0f63 0x32dc66580ff0d22 0x147453b856b0aca 0x218250ac72d0b0a)) (q (w 0x2ce1df88850166 0x3662526c23911e1 0x2ce1df88850166 0x22aa52dcd991109) (w 0x1345a040b38166 0x229c6a8814f1557 0x2ce44578887021e 0x229e304804710fe)))) (q (q (q (w 0xdd46a88a15117d 0x2ce60598d99115f 0xdb452ecd5114b9 0x2cc4578b39114e) (w 0x2ce05988ae914f 0x296c20880e31159 0x2ce45380b3113e 0x22aa453c5d91a11)) (q (w 0x2aac23c40b38166 0x43c6038d51029e 0x2e4463948ad8e4e 0x21ae3c5886a915f) (w 0x2cc46048af915e 0x159425a8c2e8167 0x29dc07f8b9110f2 0x21e608788cb1392))) (q (q (w 0x21403581e10329 0x20441fe8a650016 0x31dc2fc41e190e6 0x29dc2b181e08bf3) (w 0x1d8443c88dd143a 0xdd40238727021e 0x213444280b3117e 0x7840598dc883c3)) (q (w 0x30bc43940b3992e 0x15942b589c103c3 0x213453b8cb10ac6 0x2e4407f83bf06ea) (w 0x161428e891c8ec3 0x35443b081d1117e 0x2ce0598375077e 0xefc52e476194b6)))))))) (q (q (q (q (q (q (q (w 0x2184059876106da 0x12d42b281e08167 0x29dc4088b9101fe 0x325c4268bb51392) (w 0x36e20f0c0b314b6 0x218405981e101c6 0x7862ae84f88167 0x1412059c0b31155)) (q (w 0x2cc4604761834e 0x21e608383b28167 0x73a465c4e50931 0x25c457141cf9ab2) (w 0x27061e2810f115a 0x22d250ec6531195 0x29762848a5b88da 0xf1445680db1381))) (q (q (w 0x141436c89cc915b 0x11b40e749c18b0a 0x22b46dc41cf8c66 0x11e05980470e4e) (w 0x11c45f8a151189 0x365407789c0808f 0x37041e288d3117e 0x230445580b3008e)) (q (w 0x374083814e808f 0x22b63928a2c8167 0x1d32469c1c516bd 0x2d745c449c18e56) (w 0x11e02388c6939b 0xe241af8361181d 0xd843d54a158706 0xe246748a2d86be)))) (q (q (q (w 0x1e82555cc770706 0x2b8e626874d188e 0x184a286c4f50a19 0x1ec23aac6e30eaa) (w 0x1b4c55247b1811e 0x9c431a8b131a8e 0x187c10988088da7 0xdf428648098c4a)) (q (w 0x2ce612e800a8a1b 0x10e25a6c1c51a91 0x337221cc331039a 0x11c44a4b5f8dea) (w 0x2e2612e8396808f 0x29dc21b85b31905 0x264a023c047082e 0x2eb41d249938496))) (q (q (w 0x22aa5d6c303060e 0x9c457d4047808e 0x24942358bfe95f7 0x2ffe13886350c2e) (w 0xdf40b28cef094d 0x303e1b78cb0980f 0x181a47dc37d11f5 0x31c4774c2f88c6)) (q (w 0x20942698792988f 0x1d72269c6950fb2 0x8ac1c14b07960e 0x9546734c4f95fe) (w 0xf2c12c839098e7 0x2c46f8d5c98ef 0x320e1e5895f12aa 0xe3a519c62d1465))))) (q (q (q (q (w 0x31d44da4c9b84a2 0xe5263ac7a10f1e 0x2302658c37301ba 0x21ac4c14047808e) (w 0xc0c47949838876 0x10d421b8969011e 0x1e1461587a091e7 0xf413749698456)) (q (w 0x394131838e807b 0x11c4634c2b8016 0x189c05488f2808f 0x34dc61848f3802e) (w 0x32aa66ecbe5189a 0x14ac41d4cab81c6 0x1cdc2c1875c9a13 0x22c0098c209a4f))) (q (q (w 0x35762f385fe9a93 0xd363f1834d1241 0x35b611c82310fe5 0x34da6bdc08d025d) (w 0xc3c3094d37989a 0x369e18e86aa9b33 0x11ca31ec32b0c79 0x1216242848b0c66)) (q (w 0x24126e0c8111031 0x19c43a4431d863a 0xfc31f82a2920b 0x13d408985129b87) (w 0x372634386ce9b8f 0x352a6c9c2611b25 0xe426e8c8111032 0x26ba6e9c3f904be)))) (q (q (q (w 0x2d3c3ad49af849e 0x74c3d04b4f9342 0x34de1938d369bab 0xdb4083885312a9) (w 0xfa410c800a90a7 0x1b9437380e50762 0x214c1b68391071e 0x974125800a9baf)) (q (w 0x376e1288caa9bb3 0x253e23d8653129d 0x54a6eec66f13a1 0x328c0424ddf80a2) (w 0x312651c65313ba 0xac20b0c11102c2 0x194c4ee8ca304fe 0x10dc0cf88689bc3))) (q (q (w 0x1d0c25348699722 0xfc1504c07980e 0x379610682769bc7 0x27da5d1c1c11745) (w 0x37524fbc32b046a 0x15cc5854dd58382 0x27f639389fc9617 0x376a434c8690eb9)) (q (w 0xd941d34ddb8796 0x37a60e6843a9bcf 0xaba6f5c3610709 0xc6c6ad4ded80a2) (w 0x17761e485dc9ab7 0x1c1a52ac3ff14a9 0x1c7428b47078e4a 0x37be3908bc28a2f)))))) (q (q (q (q (q (w 0x36b25cec7211739 0x1c7c6da4dad8e3e 0x23761ba88dc9b6b 0x371a4d7c705135d) (w 0xdac3134dc78e4e 0x35a62028d688c4f 0x36ba485c6411215 0xf2c12b4daf8786)) (q (w 0x301e1fe8c0684af 0x2ca4c9c3f91325 0x1c5c51c40b3877e 0x287602a8a1c9473) (w 0x31da493c375124d 0xefc4294c778e0a 0x374e3828dd290a7 0x113a0b0c37902c1))) (q (q (w 0xdac5254df18ef2 0x29e638f8a789497 0xeda339c7250ce5 0x18c457d43b78e4a) (w 0x2bee1df8dd68c63 0x1ada001c2930005 0x1c846c846b78c92 0x297638b8a5c9b23)) (q (w 0x1b4a691c2931a45 0x1c9c6d746d38e26 0x374e1b78dd29b5f 0x18c26ebc7211519) (w 0x1ccc16f46318e32 0x2ffe38c8bfe85bf 0xe9a4b4c23d12d1 0x37ce0d281a11386)))) (q (q (q (w 0x66c5aa86db074d 0x1436089850c9beb 0x37de1cb86d11261 0x11e20f0c0c303c1) (w 0x1c9465e4df98a5e 0xef44564cbd877a 0x37f633b85f49bf7 0x37fe07282630729)) (q (w 0x32e2700c4b50bb5 0x32e61ed8a39196e 0x184201bc0370079 0x8ac476403d8eae) (w 0x285c456894e9c07 0x14d629a83c500ae 0x1c1c4a7c02d0015 0x17943208a230bfa))) (q (q (w 0x37a61988de88e0f 0x140a686c5e71a19 0x3052702c54109da 0x13b42824e078cee) (w 0x30f661e8a3a9c13 0x2c1e39c8b071375 0x324c61b83610485 0x90411f83851392)) (q (w 0x32c3ef4e0b845e 0x2d3a3efcc251a02 0x3e461e4b4f8e2a 0x19642ef8610987b) (w 0x383e3a287029c1b 0x13663cf87ff09b1 0x384633d86750ff9 0x29dc62684b50ff1))))) (q (q (q (q (w 0x15947084e139392 0x12d42a08bd89c2b 0x181a5ecc9c914ee 0x24fc2b04e178d0a) (w 0x1fc2d6493f8a32 0x386e01f863c9c33 0x24f25fcc58517f1 0x376457d451f8a3e)) (q (w 0x227c43983f910a6 0x22544bd84111076 0x31ec42f493d882e 0x18b431d86391176) (w 0x8bc12148bb86ea 0x8e42fc4c7b8472 0x200c5ad8d7e8bf3 0x8e44578aaa96b7))) (q (q (w 0x11b401e81ce9557 0x22fc46285210bb2 0x21841e28a17115a 0x221445d83751556) (w 0x1c2441d889f116a 0x105c44a893d0822 0x15c4c3403d9186 0xdd429a8d349177)) (q (w 0x22bc50a85f89557 0x2aac29a88610472 0x227c44a888506ea 0xf441d84170822) (w 0x20ea01ec8c3127a 0x1c243a98431008e 0x299201ec03d008f 0x29b45ed8085176a)))) (q (q (q (w 0x1f040ee4535924e 0xc1c0478b550666 0x7763ad8435086e 0x23923e0c6530d99) (w 0x10dc0e681bf175a 0x250a493c709086a 0x2e4461b8677037e 0x1cb43a58c93086e)) (q (w 0x10e6461803d0872 0x9d249ec97b1185 0x32dc65c8a3906d2 0x1ade35b8c52942b) (w 0x227c5e586e519c9 0x231451c8a1504d2 0x225445a84770d6e 0x1a3c45f886104a2))) (q (q (w 0x1ff43e587090eb6 0x19bc33b86710ad2 0x1ade396874b14ee 0x22ee1e586531175) (w 0x249c44a8d9d0d6d 0x21cc43083cb1176 0x29dc0bd8e0a8d6f 0x1adc4428437191a)) (q (w 0x2a35bc8c3127a 0x10e435b4927820e 0x21a221cc83b007a 0x10e401e85af0e5a) (w 0x77235bc709008e 0x11c2d7893d0e12 0x1cb435b8439007a 0x11e2308e16807b))))))) (q (q (q (q (q (q (w 0xe220eecc4f0f11 0x2fdc2ff4439847a 0xaae15583b88d6f 0x21a6035825d1af9) (w 0x285666a8071180d 0x3782532c74319dd 0x13c0174aab877a 0x9e613c8220809f)) (q (w 0x2eb659e8ba311a9 0xafe1b482bf1389 0x10ea1b4c741134d 0xb0c1084bcb9a4a) (w 0xb0e33d87508423 0x1db2335c66b179d 0x87c3814bf793e2 0x1db41f484f913e2))) (q (q (w 0x2f463a08d0b17a2 0x39c65cc263072d 0x18fc6f14cef8e0a 0x376634488689a4b) (w 0x251a5c4c0e71711 0x97c17a49478ab6 0x23842ba89009bc3 0x174435188e09c17)) (q (w 0x166426e85750ee2 0xc8c21d48e18eee 0x2dde0ce8b769c2f 0x874381855709f1) (w 0xee45f1828d0012 0x11210ec7210ede 0x2e2a022c08b0656 0x14ec2e744f98aea)))) (q (q (q (w 0x2b2c0014b85970a 0x27864f080029717 0x2b861b6825115c1 0x2f8e342864d0d89) (w 0x239270ec7410edd 0x2b1a70fc78f0fbe 0x2b1e3bb84e10b32 0x125a710c5a10edd)) (q (w 0x1c6c61e449780aa 0x13cc2cf893e987b 0xd6c1ae8890927f 0x146424884789c47) (w 0x38962728a108923 0x19244ee8d750d99 0x32b40424e278d3e 0xfa41fd816e995b))) (q (q (w 0x16545854e2992fe 0x326e1de8c9a9617 0x2aba637c24118dd 0x21425383530d0a) (w 0x772557c6a30d36 0x1fdc715c3850196 0x1d2c3a886db0ad6 0x34c3a58731189a)) (q (w 0x1d32642cc85070a 0x309436d87f70aca 0x19d41708e2d8706 0x2bfc7154e2f8cf6) (w 0x1fdc3988c349c57 0x38ce17088f09c63 0x2e0271ac6791185 0xac2642cc851c5e))))) (q (q (q (q (w 0x15fc2844e2f8492 0x3444774e3781de 0x2b6e1bc8ada9c73 0x357271dc573094d) (w 0x312c48146838d06 0x35760eb843b065e 0x23142368633161d 0x1a5c23b826913ae)) (q (w 0xd94412847d0752 0x443d08793008a 0x4bc1978327082a 0x1d4c21d84370256) (w 0x1c3c45f852501f2 0x34340e38df6904b 0x71e12c864f0c06 0x17d439884b10ff1))) (q (q (w 0x18b42ec87510e96 0x23140e388c31c6a 0x1bc4379871d1616 0x31341b788c117a2) (w 0x71e42683fb10e6 0x158c36c8b431709 0x1c1471a87510e96 0x20940de81c9038e)) (q (w 0x22fc07c8525189a 0x1c3c439811d06d2 0x24fa0e3c8c1112a 0x129c23c873f0ae6) (w 0x21340de84f9158e 0x29e45ea8a21086e 0x22fc134871f0b32 0xd8c2058a3b074a)))) (q (q (q (w 0x1c3c08e81c7113e 0x22546ae88c1112a 0x38ec48041c790e6 0x37e227cc1f51c16) (w 0x44c6e38cd9197a 0x1b9c4d3411386da 0x101c08988df0722 0x4545ea836909f2)) (q (w 0xef467b87210b32 0xb644bf411386da 0x2ca42c644f9957e 0x11433d82e108da) (w 0x227c3998b610e96 0x4ac097801109f2 0x3bc0da88c504d2 0xc9c1d98dfb0762))) (q (q (w 0xef467b843b065e 0x1c8408e8bed06da 0x22fc292870d189a 0x6d427c404590e6) (w 0x4dc71a44f99bde 0x13e444f87330e96 0x1140e4884d1032 0x10c408e811317da)) (q (w 0xef467b872110e6 0x19ac714404586da 0x1db456d83b10b3e 0xdb439087410ede) (w 0x19bc47a8e348227 0x10dc08f8384826f 0xda444f840b074e 0x13e644a835b0e1e)))))) (q (q (q (q (q (w 0x31342098ba31049 0xe140698e2b1a5a 0x23041ad84f9117e 0x22540e38d5d110a) (w 0x4dc3a541c790e6 0x1fc089889f0e66 0xdb41de8cf7022a 0x129a089c1c710e6)) (q (w 0x16645ea8c9f11c2 0x4744838c99109a 0x4de1b4889f0e42 0x137c1b4c6850d9d) (w 0x167c34d8d91094e 0x1c843a0876f0eda 0x227c71988e689bf 0x322c461864f09be))) (q (q (w 0x23040eb843b0646 0x21cc0898885026e 0x2fdc4bf4113838e 0x2b8a09bc7210e82) (w 0x4dc44f873316c2 0xc1419783b3036a 0x21cc08e89031702 0x11446044df8e42)) (q (w 0xdb41de8bed09be 0x11608981c70e42 0x1db464f859d155d 0x193c39087410ede) (w 0x151c33d87f88227 0xb7c4bb8a530e96 0x227a26fcc4d0e66 0x230c2d784df0226)))) (q (q (q (w 0x2302089c8731916 0x1144428113190a 0x2302022c873038e 0x21cc6ae81138eee) (w 0x2cbc24085f4838f 0x230c71a812f0bb2 0x22d415c86330c9e 0x9a43858aab0092)) (q (w 0x3bc46288df0016 0x37ec56d8a0f0762 0xd4c03f87211bde 0xef41b68cf7022a) (w 0xe544d788188093 0x38d438282590c9e 0x29643a5884d0cde 0xef4024889f0e66))) (q (q (w 0x12629581d706da 0x34c06585651c05 0x2ddc6b985b91c5a 0x241a26fc1d70356) (w 0x1e3c2178e2b01a6 0xc9c4818c4d09be 0x14ac0eb843b065e 0x297450e808489bf)) (q (w 0x65e2178c0d032e 0x1d343d0867b1af1 0x65c3998b610e96 0xecc462847b01de) (w 0xcbc19389031bf6 0x313445f85390876 0xdb41de804919ee 0x75c29584df110a))))) (q (q (q (q (w 0x225439087771182 0x4744398045038e 0xc9c21a40458ea6 0x30920cbc4130093) (w 0xfc20e3ce2b047a 0x87e004821f128e 0x189a26fc0af0dc5 0x2352092c437024a)) (q (w 0x10545cc44f983a6 0x1dde68886968b1b 0x1852412c19d1b11 0x2386386846d0c66) (w 0xae2465c64d1195 0x1582480c2590c9e 0x2664452493f8e7e 0x21b63a6873310da))) (q (q (w 0x21de6498c4d10ed 0x18ec11a867913f1 0x8962028224914b 0x1aa24d3c71d1011) (w 0xa4c02242818502 0x30dc703874a8d53 0x35324ebc72d1bd2 0x16fc257872f0356)) (q (w 0x30dc3a8874d1826 0x14ac2b68b81060a 0x2fbc3a64a1d83ae 0x16e40d585bf0ea2) (w 0x276253cc1d70a56 0xee24ecc7210c92 0x1c843b686fb1ab2 0x2afe3278dc8955f)))) (q (q (q (w 0xfaa1a2c27b0689 0x30d2176c3f105da 0x3f45994ac7989a 0x522585c5050a06) (w 0x24082826701ba 0x1c746c14105800a 0x1d6a594c64904cf 0xc3621183db061a)) (q (w 0xec216ac2d507d1 0x17c426f44238e42 0x1d2c120822f0f56 0x1ccc478890714b2) (w 0x652597c36b06ba 0x21a40358d69035e 0xef44d44869880a 0xfb463049a986da))) (q (q (w 0x15ac3fb43ed87fa 0x1d725a1cc4d0ea2 0x69621283dd034a 0x109637386ed1365) (w 0x1d3425a8e0d0fe5 0x16142844b858e96 0x1d6c5ec84349733 0x2f66396870914ce)) (q (w 0x2f625f7c7430e05 0x33ac45f4bf78822 0x321640c884c981b 0x2a482c72f1209) (w 0xfec4244c9f92ba 0x26261b889889093 0x21ba65ec6371bc5 0x3122437c223047e)))))))))) (q (q (q (q (q (q (w 0xf941d54c498afe 0x64e1fe80710326 0x1b8a1d5c69f1991 0x1ce45e443e58e66) (w 0x344600b8c209793 0xe0a353c73d0d4d 0x2e45d74d2d9c46 0x93c5d041338266)) (q (w 0x82458f4ba1800e 0x26844e2875b0152 0xc3400b84211376 0x82c0558b1c963f) (w 0x27141ee875b0cc6 0x37f2186c30d002e 0x13bc2768b8f199e 0x2ebe3718ce9138b))) (q (q (w 0x145264ec01d1939 0x22b2084c4f50212 0x30ba661c6491986 0x17945094c2f8ca2) (w 0x33a62a186e29427 0x1d2c25a87f90be2 0xdac4bb8c931a9b 0xad26acc73306ba)) (q (w 0x37aa6aec0570c96 0xd7c1c14d798196 0x9c43da4d83844e 0x1a6436347a98f52) (w 0x24c1514d898c8e 0x37260ea80390b7e 0x308a6f1c08b0875 0x308e3968cd318de)))) (q (q (q (w 0x4c26f5cc6f1849 0x10641af83891a92 0x28841c2843b0836 0x22ca6a4c1c901a2) (w 0xa74151819d061e 0x38543a548b3886a 0x1a142534df78e9a 0x5d47004df98cfe)) (q (w 0x1d2c3a680b10a8e 0xe9c1ee80c9086e 0x1ccc20583630e1e 0xde46e58dd68193) (w 0x375a0bac3c5020e 0xf141bb827b1bda 0xefc1b688789bdb 0x37f650e88fe90f3))) (q (q (w 0x21e2614c6791851 0x247c0a44e018dca 0x37402b8e0392ce 0xb62703c3bb020e) (w 0x343a18ac2e7062a 0x6ac2824d0f8de2 0x38363378adc9c17 0x133c3618a990b79)) (q (w 0x1b1c36587710afe 0x38562288c610d46 0x2924a2c7391289 0x15943a440a5803e) (w 0x3941cb4e298e62 0x22c0098d8c9c57 0x4c421b843b034e 0xd7c1c481d70256))))) (q (q (q (q (w 0x30b44e64013870a 0xd2c2018e148257 0x34c21c49cd8ef2 0x2b1e0e38ac68873) (w 0xbe26c6c35d07c1 0x31841f682c70306 0x38b613d8e2e87db 0x3582659c04b1965)) (q (w 0x34846eb4e2f87ee 0x2bf439089ef123e 0x34861e083510ef2 0x3222719c71f1941) (w 0xfdc68c4c898472 0x38d663787f69a33 0x38ee02b83cd0571 0x4f648f813d12cd))) (q (q (w 0x181271ec37507d1 0x1ce41864e3f84c2 0x52451e8964861b 0x112c1918a370216) (w 0x1ce458f4a3d8786 0x3906208830c963f 0x904476856914e1 0x35e41c2838906be)) (q (w 0x390e06886710cee 0x39161ae8d590705 0xfaa62ec33b18b9 0x391e004837b128e) (w 0xfa41f3837d128d 0x1db43b78e4713e2 0x34c5ee4e478e82 0x35ee0ea8d7a97bb)))) (q (q (q (w 0xa7a574c03f15d1 0x10da724c29d0116 0xd0c1e84e4b8336 0x1b12726c451089e) (w 0xfcc4d64e4f8cfe 0x182439449ad86de 0x238e30488e28e53 0x11e2320c6411189)) (q (w 0x182414744798c12 0x1aae30486aa851f 0x231223dc60908f5 0x17ac46245e58bca) (w 0x187630e88c48bd7 0x231234fc69f1189 0x1894462461f8c3e 0x188631088c48c4b))) (q (q (w 0x2312311c6231189 0x182414846298c52 0xa36304828c8523 0x231248ac6091229) (w 0x190c46246478c8e 0x1c9639288c48c87 0x231232ac6090ca9 0x1914462464b8c96)) (q (w 0x192632488c48c8b 0x2312391c7231189 0xa0c462471d8e3a 0x17b62f688c48507) (w 0x231234cc6991189 0x1a8446246a58d4a 0x11d623a88c48d43 0x2312143c2871189)))))) (q (q (q (q (q (w 0xa24462427d84fa 0xa1614288c48513 0x23124bec97d1189 0xe6446249fb93f6) (w 0x2a6e54d88c48733 0x2312300c6011189 0x18244334a7f94fe 0x2bb657688c490cf)) (q (w 0x2312534ca691189 0x2e344624b7996f2 0x2ac655888c4971b 0x23125a4cb491189) (w 0x256c4624b9f973e 0x29d653a88c492b7 0x231262bcc571189 0x319c4624a239446))) (q (q (w 0x31ae63588c498cf 0x231262fcc5f1189 0x30ec4624af995f2 0x2ff65fe88c49877) (w 0x231218cc6090631 0x274c46242f185e2 0x26c64d888c493a7 0x33c260ecc1d1189)) (q (w 0x36544624cf18c12 0x341e68388c49b2b 0x23124c5c98b1189 0x182446845178a2e) (w 0x242e48588c491a3 0x2312629cc531189 0xebc4624dbd9b7a 0x27ae4f588c4875f)))) (q (q (q (w 0x23124a0c9411189 0xedc46246738ce6 0x237646e88c4876f 0x1352404c8091189) (w 0x182469744d58c12 0x2fa65f488c49a5f 0x2312456c8ad1189 0x336c4624dfb9bf6)) (q (w 0x1c1e38388c499b7 0x23124f2c9e51189 0x389c4624b4f969e 0x876304821c9c4f) (w 0x2312248c6090921 0x2ca4462426784ce 0x27664ec88c49653 0x2312661ccc31189))) (q (q (w 0x284c4624d5d9aba 0xa0614088c49427 0x23124d3c9a71189 0x362446243ab8756) (w 0x18263048da6918b 0x2b1a6c4c67f0d55 0xf7c5574ac78e5a 0x194c272849687bf)) (q (w 0x2f743988c7a892f 0x26e43a687510706 0x2abe6498d791916 0x369e2c48b550b71) (w 0x2d84688840d0091 0xd741c1822b070a 0xb7c2a38e108093 0x3446399874b12ee))))) (w 0x24c4f90091 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990894183341555753),(9,3579064702804546494484),(14,7969822190145161576581),(27,22064925534484117701410825),(30,125352848924696),(34,9408614189640874000409),(35,1044961021390299300),(36,292766414929240089),(39,60755754320510517085569157),(41,905319193217540233),(45,4056937535863762914958918949142660),(58,1783460091014864912),(62,222654191878160),(70,436900846807162889),(79,7084346957107568115873),(82,62870636617056572025176197),(89,7969817698090406273160),(91,4501537039771236974642),(100,4362559543),(103,3246811622151735681029),(107,55617007930405251917725829),(108,436899747295649815),(127,69825498456095),(128,2393537275542229060697059556999172),(129,3320801272524366372887),(130,4624845003556936266237876657873032),(132,9076770979995400216723),(137,17249067104),(138,7932928714643804110992),(139,609131789255712101706524459157),(141,1004420376862843026),(146,3283813213184631152665),(149,240180014842887025074968444946),(153,100066363891861),(155,77380661137087606228795546),(156,455615133428830169469295992983),(158,8006756223334684565657),(159,109961968525449),(162,16322195845417702990692356),(174,9408830389920846012573),(176,7748456757111532191891),(186,77075773269958246540673171),(188,125906229436562),(191,436884899929210900),(194,121506639339669),(199,544750443698950703900913803412),(201,75868212671551152474792084),(203,35737819275309),(204,140754603131115),(210,4686022498751911182367),(218,117658147291287),(227,218256615251993),(229,436897547735506969),(231,455617247167162834287646662729),(237,19344510362924130330935312),(238,1787958192144269316),(239,8117414157133414563868),(240,14363025563),(264,49515893028487522547644576202355933219),(270,42540468498610011122597282454575431783),(271,75566239552129320743100572),(274,66497598579369994469146769),(289,2211045117288815011800500217724932),(299,9002826357370692771973),(307,1148545463496261734),(311,16624242828372074685399044),(316,68310876637340193592213667),(318,92919941062758),(320,77078097816448050262253670),(321,100616656707686),(322,96218475946086),(323,100616522457190),(324,100617059360870),(326,783718705347706983),(327,819747502366670951),(328,819750800901554279),(330,292768064330965033),(341,74357534922304591219728534),(350,481942341511651369),(351,571991241496305699),(353,6174646317),(358,8670816488142069334179),(361,1058449279075893423),(362,9224430486133851701411),(367,32439150157850),(374,9224214307853240057997),(376,125906229502054),(389,9002857885867424645277),(390,314472435577827226393774432277),(394,1053939631060721826),(396,77380624464303882124263527),(398,4848080273700389191806966281101452),(411,97318390276254),(412,7121285486199130292377),(418,55617339989819574940057736),(422,75566571431390861570900125),(423,70125113998062017867710609),(434,216057726263300),(436,9445777926760882086064),(437,974901),(455,846777897163456660),(460,69217792367483099658092646),(464,94561959845929),(465,34088551759894),(469,1153061708849700966),(471,9408902456309097799782),(474,74355727132375418844422291),(475,7121267468501817434214),(495,5192928279892701695534523709317190),(498,531478637602889778),(499,103366643761306),(502,584366036150313937223810293917),(526,9445602261634590810272),(529,1148519072331612326),(530,1103485275349573805),(533,19345137664825822487494672),(535,38083487868852574695440400),(540,29140078239749),(562,69218567076679453313663109),(564,586853704731460055642573701252),(570,118210990497894),(572,13423403111),(573,14362927207),(578,98530701312902803938115592),(584,74357535088955371765809255),(585,119311374540937),(587,905332389907341457),(591,222658218901580),(606,1153052362061488304),(613,9003042556543501631629),(617,274854729019146898384798203934),(618,619044375517414482605505691751),(620,3542139695506580029456),(623,4501537032620585689107),(632,1787978535861379090),(636,35737148006417),(646,7932942225441276723347),(648,999917878962077846),(651,140754603040870),(655,4685909894469454659609),(660,3837359656632313913361),(666,619036517499586987516205703321),(680,9076793500193768792262),(681,995415926790119602),(684,74357940935343790536409266),(691,4685909893919765954589),(700,15034196124),(701,121510666272797),(702,1099004218328064201),(704,4353868500592994476102),(710,35737819144217),(749,20272937941218944043462400363630657554),(750,869294244891959449),(753,14905446649199623692322),(754,15369789542),(757,15772442726),(758,15235047526),(764,468429891147571241),(768,8707894634869326946406),(771,1062977070777794724),(772,1144045712696500327),(781,128106528039079),(782,131406874599526),(783,9076870068534930620518),(784,9076870068534930358374),(785,1071984267951915110),(786,9076843043636752203878),(787,34088551882774),(788,9076870065234516426854),(791,486445391383437348),(792,495452590638030889),(798,3726571101399275610120),(800,15638241382),(801,128108474212454),(802,128108473950310),(803,15638012006),(804,15637749862),(805,128106594902118),(810,1049464070926041191),(819,9445777922363506688176),(821,131403183644839),(825,6789226075723727503462),(833,9003069581441411424420),(844,16040943718),(847,17114718310),(848,16040452198),(850,140203773485158),(851,1153061708850094255),(852,1148512474321395737),(853,1144045712696524903),(859,73753182904656193365049544),(864,9408888922420270260401),(872,73753035317191151377883269),(873,4685936913316762279977),(874,572010483352559669),(899,73753182891128349166551142),(910,17114783846),(913,16577650790),(914,16577388646),(916,1144050109400924263),(938,2576158204948905274243567503949862),(943,69826371108926),(944,35666780062882019517390879),(952,140754603065566),(953,106114751733918),(955,4649079464410648657936),(960,30224768984008544149979140),(961,3911115112128210075664),(962,216056316706820),(963,27202085455049552476389380),(964,218255339962372),(965,3557007379),(966,220459195646028),(967,217706389553168),(968,224852409729028),(969,224853215133712),(972,1153027620096704556),(973,3219725),(974,3350797),(975,213858098855952),(976,215507366297616),(977,172883715516359266454637735780497504747524),(978,220455168622608),(979,2474723869777703130305468794372119),(980,1744463027303781914697658664108048),(981,1254504710997364850692),(982,73751264213560904868110469),(983,1044961019779457187),(984,436900846807425041),(985,3252503),(986,25993897577256564964868112),(987,3219739),(988,14610226646838981910546),(990,1044961020786155693),(991,29015916919841163728584720),(992,9445804936813304217769),(993,108312365498509),(995,3252519),(997,3350823),(998,3186987),(999,3219755),(1004,4095654622005155168302),(1007,218256615219225),(1008,3350847),(1009,9224214310602019152016),(1011,3219781),(1012,3252549),(1015,3252551),(1017,4021867644610805334060),(1018,905318643394617489),(1019,217710416576588),(1020,3911142140323983622172),(1021,3187055),(1022,224307486343244),(1024,3219805),(1025,216061149134924),(1026,1148524020402225309),(1027,130306759295149),(1028,609136625364764877852272533606),(1032,102815948365981),(1033,842268249550995600),(1036,99516675235989),(1037,981896881503576235),(1040,986391133604241540),(1042,396351403905458184),(1043,26575994909),(1044,4949383369092322121448492430033048),(1045,468429893160771625),(1057,29016618026728600356749336),(1059,7121294495048188510236),(1060,7084401007450525270044),(1065,846777347407552659),(1070,833265447134036008),(1075,109962437927015),(1076,71334740739902204357542021),(1077,218256615219229),(1078,125356809224284),(1079,574459795051730762488013561893),(1083,15302230123),(1084,1107986125795041427),(1092,69826908110910),(1094,4353827965996116385811),(1100,77078134754982088820949046),(1105,1765480330611736622),(1106,6778363945),(1107,56631627194409),(1110,828762948696875110),(1111,571992890361061405),(1113,2109608302914132157939473117839384),(1116,1049448671051579432),(1117,905323042515001497),(1122,9445795944457456451686),(1125,8449581673792694001800),(1128,139652338999399),(1129,53330676506655),(1130,35737148063761),(1131,3468384250457521315862),(1132,4058752127206357917737),(1133,94019318333572),(1134,842273747377504358),(1135,99517145063570),(1136,463924643527991334),(1137,8597083557791538651239),(1138,1807988108998335512592),(1139,884795),(1140,11878801470),(1141,1941626),(1142,3911115109376611991556),(1143,3691421716),(1144,3959857188),(1145,292173496603562474859313479701),(1146,77379960349964539975245969),(1147,1115653860228999157785186401443844),(1148,486445391383207977),(1149,75566940623001157109244051),(1150,9445602263833614090409),(1151,53330676531229),(1152,8449437547608025669768),(1153,53330676531225),(1154,7181475932),(1155,3959857172),(1156,125347882745897),(1157,1099004214770999398),(1158,1153051262549884977),(1159,1044961022799421613),(1160,463904850171019305),(1161,1153027620096811168),(1162,100067035111527),(1163,55529297059885),(1164,1067482316921069746),(1165,29140413947945),(1166,436900846807285789),(1167,106114550341785),(1168,71333523232275341860118673),(1169,1941725),(1170,4058752127205888016406),(1171,824247802519543940),(1172,1153027618821628057),(1173,4949492321115697447237826419957798),(1174,604186980938614244832480403494),(1175,1026913077574344741),(1176,73753035317191153793925252),(1177,117661167190105),(1178,75564800543957036473491603),(1179,35667370430758769427669033),(1180,1004372544080232558),(1181,35737349365785),(1182,15301861421),(1183,9408839397670125191322),(1184,9076870066881837711462),(1185,3911115109377417396240),(1186,572022030170808375),(1187,122606016749714),(1188,9445804950007913652393),(1189,10469777501),(1190,56631627382820),(1191,108312969625746),(1192,69218419556783805007446152),(1193,9002880406064584663187),(1194,9002857885867424555155),(1195,15089675361768039424004),(1196,11073445941),(1197,40878466949001495932560044426695204946),(1198,1031427681110368419),(1199,9002857885867424686243),(1200,30240126902313),(1201,8560158545546373832840),(1202,101167352037526),(1203,869295345141883030),(1204,240180014621494573192085487634),(1205,34088551882790),(1206,2804197858471418601501),(1207,30240126828564),(1208,9076626847213192241302),(1209,135802304028826),(1210,6936818046012461629590),(1211,753723),(1212,6778478637),(1213,8523653165),(1214,7969961829224621981798),(1215,1148520721598988442),(1216,119310501748832),(1217,19647000130797662296588317),(1218,1148519072331612310),(1219,8560118012050081652872),(1220,9002857884217620324500),(1221,9003074085041038983270),(1222,70126146975197199200444552),(1223,12550824068),(1224,1031425481348817032),(1225,8707705475438841536675),(1226,6789226070776260771984),(1227,8560118009301034098824),(1228,6778748973),(1229,6899911046515867852950),(1230,9224218816401005355167),(1231,572024229395619902),(1232,69822948237350),(1233,10469982305),(1234,9371810715761507786807),(1235,631419546071901722800456769638),(1236,9003042532902391062676),(1237,1126002723327942810),(1238,1148524020402397338),(1239,1062977070777671843),(1240,8191322758109136601190),(1241,9224218816401005469869),(1242,218256615178269),(1243,62870636635070970534658181),(1244,753715),(1245,69822948237334),(1246,8818588603513530818696),(1247,9445881511201578803369),(1248,2056284),(1249,69825297104947),(1250,2150192940044241323002223600615428),(1251,499958389490360388),(1252,1040492),(1253,77078097870493995442331826),(1254,77077728732925247171076184),(1255,25993897523213369436422148),(1256,59380540940324),(1257,7933045818130055766118),(1258,12953460894),(1259,38387305937407403442380829),(1260,1148542162075721830),(1261,1099007517265797316),(1262,11879653534),(1263,69823350890544),(1264,8117405145530139918377),(1265,824254399589310608),(1266,1108014716520284262),(1267,572024230268117079),(1268,97318457319582),(1269,8449437548707738624102),(1270,9002880405515030405284),(1271,1153027618821578897),(1272,131403183644834),(1273,1126003273486491802),(1274,981870491076845714),(1275,3800484178484351311913),(1276,59380608049188),(1277,1031442525658071142),(1278,7932928714643804045465),(1279,531454995149824019),(1280,32439150157865),(1281,73753035317191153861034117),(1282,328785314464317460),(1283,128655344099495),(1284,531457195314110505),(1285,71334187369106840803901597),(1286,3837138964855463813125),(1287,1107986675685204131),(1288,9445795929614049476777),(1289,9003074083387744747622),(1290,66498963701488990584733843),(1291,968376736504160409),(1292,3246955742287815188500),(1293,3578997135614385790996),(1294,436884902210936857),(1295,7969961829224420925593),(1296,35738288889881),(1297,1099008066819752038),(1298,97318457319579),(1299,8449455562006669402260),(1300,9076626847213796106387),(1301,53330676416541),(1302,1955584570788981940228),(1303,9445795942808457650352),(1304,35737148137504),(1305,531485236082286662),(1306,3247018800379179769876),(1307,106114751766686),(1308,463926292795432998),(1309,391847256133091353),(1310,3914970574274283236284032768344105),(1311,16624427273292065200537604),(1312,3691421732),(1313,3800475185030400983044),(1314,1130504673822130342),(1315,7121271974300132548756),(1316,17114816716),(1317,30240126844950),(1318,55529297059881),(1319,1941596),(1320,9002853380617992962196),(1321,32439150026777),(1322,869294245496037524),(1323,8188076061),(1324,6510043165),(1325,109958075703367),(1326,7379161551928392605718),(1327,1153027619090071709),(1328,70125113957525223174881433),(1329,2804229396312455528452),(1330,8670816494189718904986),(1331,69826907979838),(1332,134701919838310),(1333,66497856896837421186056339),(1334,9224218816401341014189),(1335,1144045712361414830),(1336,6174449684),(1337,1153027619828342944),(1338,140203102093414),(1339,1040476),(1340,240188176235921611682650202128),(1341,50581092016169),(1342,53329871011869),(1343,9408884436961980653670),(1344,986394433817075869),(1345,1153027618821636249),(1346,8560284664479895593158),(1347,1076430138118160446),(1348,121508988199065),(1349,9076626847213796319401),(1350,9076622340864785719440),(1351,1810559),(1352,8043699253827991871635),(1353,55529028624425),(1354,140754602934447),(1355,9445881512850846253229),(1356,1153027620096835617),(1357,9445881498006969516134),(1358,9445602263283522707616),(1359,1153052360249286801),(1360,463904850171043881),(1361,1148524020469530800),(1362,292185285143130409415026720791),(1363,292180448849484069200078495783),(1364,38083524784860919274651664),(1365,7416415375880193605790),(1366,1044961020786090153),(1367,55531511652377),(1368,9408902454660233035878),(1369,75565944246598154432299140),(1370,8670816486492600565900),(1371,1153027620029702304),(1372,38387305910397901178519568),(1373,1044961020786090148),(1374,1153052361323290800),(1375,9445764404414980137129),(1376,1058449279075934381),(1377,1058448728716058781),(1378,1058448729051603101),(1379,572010482547138585),(1380,8191327264457341984921),(1381,1810554),(1382,8154384221869138354346),(1383,9445881484811621900447),(1384,9224218816401005453475),(1385,1076462577201275042),(1386,5719941592802364574673127533150226),(1387,11879686302),(1388,572024229194113079),(1389,1108003718182658195),(1390,8523710556),(1391,486445941139071012),(1392,9002857885317668905129),(1393,4501442428440773115920),(1394,8449410519962276364451),(1395,1148555360443678815),(1396,31435871668052554829561881),(1397,6789181034780523896965),(1398,8781442908838841098342),(1399,4353823444802960932889),(1400,7121289989798959063200),(1401,1148553160883421371),(1402,1148548761762881719),(1403,120409141239955),(1404,8781695138458540515430),(1405,6936818045462571679897),(1406,1148524020201029792),(1407,218256615301124),(1408,71636086715060426458071173),(1409,7416383839136856023180),(1410,75566940623006105582846130),(1411,4381532852081638324510356417241143),(1412,109961364119641),(1413,19608181976366408559500213862661472272),(1414,1103485275349598362),(1415,33249297426088779860983830),(1416,1031430429688012966),(1417,4685936917165052977193),(1418,3837170490052855488520),(1419,869298644079034465),(1420,14757827656764711682078),(1421,35738289020969),(1422,32038231518424479794610180),(1423,314472435467128747553007640597),(1424,999917878961684551),(1425,9002857885867424587923),(1426,26295833830209098598187012),(1427,3837107435809445978117),(1428,1148542161136173158),(1429,3579064689608527872017),(1430,38387305919409498479771664),(1431,454916892638224408),(1432,463926291654434857),(1433,3763460089245669244944),(1434,89620667891861),(1435,4990022472863264961691461588516872),(1436,815246651384152210),(1437,486445391383273513),(1438,1783495275789672464),(1439,29140078370836),(1440,12282388612),(1441,1783484832576913453),(1442,571992890763616281),(1443,14499379560206500601874),(1444,9003074083390160969830),(1445,572022027821768727),(1446,1842025578270933025),(1447,4990047234985534171455081400459319),(1448,572022030372134943),(1449,28713242729567838944813060),(1450,572024230804463647),(1451,292768063391211537),(1452,75566940623001156840734867),(1453,21103969179243074555277377280701726750),(1454,35738087710761),(1455,999917878962077875),(1456,35738087579673),(1457,797194311400996900),(1458,3837233542096906035205),(1459,9003074083389892231270),(1460,572022030170857531),(1461,9002880406064719110292),(1462,4353900032386247475235),(1463,3837251552646923583513),(1464,571992890763747369),(1465,468400752277372933),(1466,584378428746742609997659922589),(1467,396351403905458196),(1468,1071984266945257574),(1469,9002880406064719110308),(1470,486445941138989091),(1471,1765480877145907216),(1472,53330676416537),(1473,1153027620096704561),(1474,302093036734698111710867800108),(1475,6161744005855139651682),(1476,73751411787513495148535941),(1477,837757501822681129),(1478,1071967224515027046),(1479,3911101602428839280644),(1480,69823350825001),(1481,1107991623487627430),(1482,531457195313979417),(1483,436884901003075609),(1484,38387748641263419956707350),(1485,3837377657284981891077),(1486,1148520721598955670),(1487,7121267469050499432550),(1488,73753182891143744879763619),(1489,1783461189653897241),(1490,9445602263833748349088),(1491,3837170491702391414819),(1492,982955825293259964260374749202),(1493,5638727773255976118991888419291154),(1494,119688341907611624004755481),(1495,166077403320548737723493462577566722703394),(1496,31433584114150981452881941),(1497,31435318297265438485454873),(1498,89070979195029),(1499,179777265418316),(1500,2109588495269298967992738181750792),(1501,13422501913),(1502,31435318265738591692202009),(1503,38387305919409498479984711),(1504,35736879570961),(1505,1107988325019869334),(1506,3246847647099859902472),(1507,14905257468874591666192),(1508,572022031244550199),(1509,3246919708542524096529),(1510,463906499706937385),(1511,128654404575399),(1512,42540468488706490808336763201992884381),(1513,1107986675685277735),(1514,1153061708850094302),(1515,292185285143085369019565654038),(1516,69825834000446),(1517,1126003273486409891),(1518,454892702778204165),(1519,8707854107422362206348),(1520,3173164278886158188548),(1521,9445804948358646309065),(1522,53330676473887),(1523,31435318297265438351237145),(1524,1031433178601300070),(1525,8707908163813372436644),(1526,1107986125795172515),(1527,74357940975877835846017202),(1528,436884902143983641),(1529,35667370430758769427931209),(1530,3579091739247529959453),(1531,69825834000443),(1532,4685909891718998056985),(1533,572022031244836955),(1534,8449509609050152968294),(1535,67103352950386161659338793),(1536,5054876298941544603718),(1537,4686026979260921790480),(1538,14647169698224553762867),(1539,8043699253277296402579),(1540,1004356049123803168),(1541,1067461420562292834),(1542,7895670374445172989977),(1543,9002853382267797217433),(1544,1783461189653897245),(1545,436900846807261209),(1546,38387305887873854989656080),(1547,6571758233337705054108547213754372),(1548,8818295833249102749794),(1549,6778429469),(1550,129205167038566),(1551,486445941139087396),(1552,16019964363487499526471684),(1553,4685927911614461452306),(1554,218256615178265),(1555,29139474292761),(1556,57181383196717),(1557,69217939977471083154710674),(1558,53330676359185),(1559,8707894637617837539461),(1560,32040113293503725050454064),(1561,1783483733065310284),(1562,217711490449505),(1563,745501),(1564,794715),(1565,4990047234988153631631546293608501),(1566,3247018808627530489881),(1567,16624611794784794387357705),(1568,12148170884),(1569,3800421132487614578713),(1570,633899053149431891902145765549),(1571,9999671349),(1572,67401968339036117913903126),(1573,29318849486141356111101968),(1574,876589),(1575,1787958192144408580),(1576,29140413898787),(1577,9445804952204587901030),(1578,725127920196157448),(1579,140754603163750),(1580,1153061708849963223),(1581,13423386765),(1582,9445881513402212671661),(1583,69218936178212807294337126),(1584,106114550341789),(1585,55616491376532992417751176),(1586,7564011842069960360093),(1587,1108014716520022118),(1588,8560158544446459527332),(1589,129207046316134),(1590,91882088771732427979923472),(1591,1787984580960362514),(1592,468429891147571236),(1593,9113754549483296104617),(1594,3726481018960361005072),(1595,8449455562006669369497),(1596,9076622340864785825945),(1597,2211045120615058174746155374755844),(1598,4353900032388126613551),(1599,119687235224578136406892576),(1600,7969822189595405746312),(1601,1098981675319500953),(1602,99516675170332),(1603,7248191524),(1604,55528894341161),(1605,6778429485),(1606,55528894267421),(1607,53329870954521),(1608,55529028624429),(1609,876645),(1610,454892702174224403),(1611,8523620381),(1612,83566440718357),(1613,6936800029964013740180),(1614,534850550051423522048869318800),(1615,8449455563656137949316),(1616,77380661420849020255191184),(1617,7416419875631530279070),(1618,70125113957525223174865049),(1619,9076626847213796188307),(1620,9076626847213527654544),(1621,6789217065776431997081),(1622,9445881521099733450896),(1623,9002880403315805626516),(1624,9002839869818506780819),(1625,70126146975193350909665413),(1626,8449514110450958409861),(1627,572024229798092847),(1628,73752924452054386326274181),(1629,14646953510047129419780),(1630,3800358068347996520473),(1631,8449545644995675234437),(1632,70124486732196270763475077),(1633,828762948562657382),(1634,77076917049169904617586839),(1635,9002839869818506813587),(1636,1153061708850118843),(1637,69826908110942),(1638,1153052362061250669),(1639,32040260867454665727688722),(1640,31435650374687562141933576),(1641,217711490408545),(1642,66497819940297229112336524),(1643,3579091737048036671505),(1644,999917328065290387),(1645,9076870068531105128550),(1646,29319771881897334705340461),(1647,9076640358562769789097),(1648,70125077104573321095487640),(1649,6789226075724600008856),(1650,1107988325019869350),(1651,1112518865903722660),(1652,4501537032623471943730),(1653,3800421132487614603289),(1654,4021804581567745728538),(1655,8449455562006669271173),(1656,94019519832167),(1657,14610258191279034998814),(1658,14610258191279907536926),(1659,9408668240540568248489),(1660,1148555360443310255),(1661,9224214307853240082586),(1662,463901001746030614),(1663,9076667379610442473622),(1664,1787958191875989522),(1665,7248552013),(1666,6778789965),(1667,9445881513400602271846),(1668,10201342041),(1669,986391685037965469),(1670,1099007517265797284),(1671,140754602975454),(1672,224304331923501),(1673,3579064689608527888401),(1674,572024230804963375),(1675,71333560125763489614766213),(1676,1153027620029792413),(1677,1941631),(1678,1153027620096704657),(1679,1148553157863235759),(1680,1148524020133863577),(1681,77681601346929351757856809),(1682,328789163828887577),(1683,572022030372397118),(1684,9002857887516893552788),(1685,130307497607341),(1686,102266795630628),(1687,619044375517414483156268286055),(1688,33551602663467881345884206),(1689,15301681193),(1690,15302197353),(1691,3320756242576816054302),(1692,4353679326865300561939),(1693,572013781484757033),(1694,1067481769849749549),(1695,9002880403315805626521),(1696,292185285143130405016711774231),(1697,56631627194404),(1698,71333560125763489614700677),(1699,463904850170945558),(1700,4685869347227119624217),(1701,1031427131153162388),(1702,2474746157535036035953698183356444),(1703,436884901942714397),(1704,968375087236792473),(1705,9002857885317668741268),(1706,9002835366218879410324),(1707,9261373532570748764310),(1708,3726674680892707086364),(1709,100067035119783),(1710,60755311598653848641806438),(1711,9002857885317668774041),(1712,7121289989798958964889),(1713,14499532685342140456964),(1714,7248388125),(1715,9002835366219483422873),(1716,8117382639083049926789),(1717,35667112131297494145056841),(1718,32947139699608022897991717),(1719,35738087776304),(1720,69823350923296),(1721,436900846807654432),(1722,8560230603689764896913),(1723,1044961021390069893),(1724,3556974611),(1725,3579091737044815364113),(1726,8707709974639616966796),(1727,314473646569893875051563532364),(1728,7099155351487940967603626408411166),(1729,3557105699),(1730,14362271847),(1731,819750800968704165),(1732,9372022480062891016295),(1733,101167351906343),(1734,549471593689333786),(1735,140203772854416),(1736,9445881521097653280912),(1737,8449455557607280443525),(1738,824251650810232934),(1739,1148543812550574166),(1740,35667370430758769427734575),(1741,75566940623002805772632227),(1742,118209782390937),(1743,31435502800738821360656454),(1744,140754602025055),(1745,262472608100382515612715655198),(1746,1153052362330144913),(1747,38387896309796549945917471),(1748,95668317429913),(1749,534855083523274103454310801556),(1750,1153061708313092311),(1751,968380035307593881),(1752,7711207445555250233352),(1753,1148521271623131283),(1754,140203706245335),(1755,9445795942808658911377),(1756,10470023265),(1757,9408668240540568117401),(1758,9445881494157000843366),(1759,75565280159305701902229657),(1760,842272647731716245),(1761,328789163828871193),(1762,31435318297265438485454865),(1763,999917878961954963),(1764,257520848017082000808675057681),(1765,55616823408919120069165201),(1766,1026922973514604573),(1767,968374536541249594),(1768,1031427131153162397),(1769,1031427131354554541),(1770,1765446791144415257),(1771,9408663734191557648528),(1772,61964385046268110909448325),(1773,815246651652546713),(1774,130299040931876),(1775,65288783422205408773832849),(1776,71335072812825127842848938),(1777,35736275525641),(1778,10847144907794861588519),(1779,14499672300780288917508),(1780,35736879603729),(1781,1787984580960264210),(1782,77075773301490041740353689),(1783,1148520721666203798),(1784,1148524020469530784),(1785,4686004453566807531547),(1786,4686004453566807547935),(1787,224308560142381),(1788,15906676954),(1789,824258249557876838),(1790,53330676260889),(1791,73752924434039987816833157),(1792,1103482526167670931),(1793,477900472504128582490527006856),(1794,4353850486194484994118),(1795,60755643703105816869675155),(1796,4353854989794112364566),(1797,35666558697446785321000982),(1798,15905841244),(1799,74357940935341590908985522),(1800,224307687669805),(1801,572009935274352668),(1802,5192928279288607819719765582946392),(1803,11878801440),(1804,1144036915530088593),(1805,3726571101399275610137),(1806,1153061708849987771),(1807,16020075098002834229239824),(1808,9445881521099733950623),(1809,102266795630643),(1810,9445795925764081000593),(1811,633902375924278152090449223782),(1812,7248552027),(1813,73751411787513494544523397),(1814,70126146975197199670255779),(1815,7121285486199331594393),(1816,217710416633932),(1817,9445881521097653207184),(1818,32040260867456313921413138),(1819,8227927965295285297222),(1820,30240126771225),(1821,70125113998057619821199513),(1822,1126003273486491818),(1823,73753182891143743201976453),(1824,314472435688507690836031741973),(1825,490947888277594137),(1826,454916342882410524),(1827,77380661402802734029439132),(1828,468396903785332753),(1829,35738288906263),(1830,633883637721706632420661657752),(1831,9445804951658792001744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2449577,get4 s2449577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2449577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321a5b6c46f16d9 0x15b43a84e518462 0xa2e18b828a9ca7 0x9e61bd82d104f1) (w 0x113c22681e7146d 0xc5c0d889e89cab 0x392c47949e9889e 0x392e40983e891e7)) (q (w 0x1bb438e828318f1 0x10ec11888b298f3 0x22b61e288ac9caf 0x1dcc72cc10b12c9) (w 0x1e5a72ec3cd1cb7 0x10e02180610f36 0x2bf2030c3c3089d 0x1a7c3b647978786))) (q (q (w 0x103c0df84368f37 0x33263908cc895fb 0x21272fc05102a1 0x19243114e219c42) (w 0x398e34f876a9cc3 0x37fe1df836d1bfd 0x21e2072c0e51971 0x11d40844cb98e42)) (q (w 0x38ae12e8e2a9ccb 0x2752691c3c91a45 0x32720f3c44d03ce 0x17941334c9d8216) (w 0xf3453042678c82 0x130425d849a94c3 0x399e18986968937 0x39a61e083511985)))) (q (q (q (w 0x108a402cc611009 0xdd42114e6b84d2 0x39be0fc8b9e9cdb 0x522738c0510571) (w 0x15bc1614da99b52 0x17fc18b8d869ce7 0xc5e13385e51562 0x11326c3c73f18ad)) (q (w 0x7e46ef4e7587e6 0x39de1b183e49bbf 0x18a273cc6511405 0x9f45944e7b8d1e) (w 0x19246344b298bda 0xe52123c24704fa 0x391a73ec36d0776 0x20163bc8d1f100a))) (q (q (w 0x2ea415080390f1d 0x31a61348c689753 0x2f62672c72519c9 0x1cfc3814e7f882e) (w 0x96468d8a129d03 0xed61bc83b49d07 0x37ba652c6531949 0x23cc1d34e85820e)) (q (w 0xd6c1b58a41070a 0x3a1e1e28e8491e7 0x1dba744c3fd1b65 0x3a2e0d9899d0dea) (w 0x3a360d881af12e9 0x23f2710c73f1c41 0x36f247ec34307fe 0x259a6dece251bba))))) (q (q (q (q (w 0x4e648f827f0272 0x37761a583c91545 0x38960f783c90895 0x3232745c7411d15) (w 0xffc6ee4e8f8472 0x209421b83349d23 0x4bc4e7807b00f2 0x2d3e2108b4e80f7)) (q (w 0x3952683c4db1a0d 0xd845314e5587ea 0xe0c1c4801906be 0x3a4e643867718e2) (w 0x34da71ace350fe5 0x29dc2b2856b01fe 0x34c6278c209d2b 0x14ac21d832f0026))) (q (q (w 0xc1407f8bad03ae 0x3fe0eb843b1206 0x29e25d6c16719f5 0x10ec3a683050e62) (w 0x29e60eb8903185a 0x186409785010b25 0x1a5c03c808b0f62 0x1f6c41182090666)) (q (w 0x290c0e38c25101e 0x38c43c6849f11da 0x240c182856b0aca 0x4c0698d790876) (w 0x4e0eb852b06d6 0x1cc425781c70fe5 0x1d342df8c7f155e 0x10ec48180130ea2)))) (q (q (q (w 0x30ca009c52b03ae 0x35aa03ccc7f0ad6 0x14b45d945938a42 0x29861a88a608c33) (w 0x18620bdc17b0709 0x11d431246198c7e 0xd442284aaf8e46 0x2fae2638bea9767)) (q (w 0x23020fbc1f71181 0x1df4460477b8ef6 0x7d60fa88c08efb 0x23020f8c1f11181) (w 0x137446045758aea 0x16662cc88c089bb 0x23022cac5951181 0x167446045978b2e))) (q (q (w 0x166e2cd88c08b3b 0x23022e0c5c11181 0x138c46044e189c2 0x171e2e388c089c7) (w 0x23022e2c5c51181 0x172446044e789ce 0x14be29788c08b93 0x2302298c5311181)) (q (w 0x7f446045c38b86 0x15ce2b988c083fb 0x23020f5c1eb1181 0x79446041e983d2) (w 0x7fe0ff88c083cb 0x23020fdc1fb1181 0x172c46045d58baa 0x173e2e788c08b97)))))) (q (q (q (q (q (w 0x23022e8c5d11181 0x174c46045cd8b9a 0x15e62d785788ba7 0x16aa2d2c5af0b49) (w 0x16bc2d345ab8b5e 0x16a62d785a88b4f 0x15da274c5af09d1 0x16bc10245778b5e)) (q (w 0x80e2d78202840b 0x14e2100c5af0401 0x16bc29e45398b5e 0x14de2d785368a7b) (w 0x2ab22d7c5af0efd 0x1de454a477f8c9e 0x2a5626d8be29183 0x2f224a2c7151289))) (q (q (w 0x14cc7324aad8e2a 0x2f8e1e68dde9793 0x2e62530c65314c1 0x1c5c6b547138e26) (w 0x30961e181e69733 0x4e2619c3cd1985 0x1c546f94139879a 0x31fe03f8e26989f)) (q (w 0x164a574c63715d1 0x6746fa4cc38e2e 0x69639c81a4833b 0x2c2a18bc641062d) (w 0x1c440e7471b8e36 0x2c1e38a8b06839f 0x2c7a585cbd11c8d 0x7f42ea4b1f8e2a)))) (q (q (q (w 0x1a843664bd19302 0x2b226b5c08513aa 0x13843674ac98b32 0x14c27184989bbf) (w 0x37ce299859b010a 0x12526fac2591961 0x1dc224ac4750a5e 0x4cc1ca4e278b3a)) (q (w 0x7fc2e941338276 0x7ac042413b89c6 0x1664298850e89c7 0x39960de8b8a9c8f) (w 0x157e2ae855f0e05 0x36422abc5570ab1 0xb345ba45598e7e 0x1732166c24b080a))) (q (q (w 0x1abc7134b758b2e 0x3a5e3be845113aa 0xe7e36f839f0c29 0x2132030cc2500c1) (w 0xa0c4a04c259932 0x1400482649283 0x2626e85d4800b 0x2182132c2130519)) (q (w 0x227a74cc88504b2 0x97455a4e9b92ee 0x206c532800b030e 0xfec2538811180e) (w 0x389c56b418786de 0xcc44a14a658226 0x10d421b8541033e 0x1fa43fb419f94ce))))) (q (q (q (q (w 0x129a22ec45d0663 0x19fc34284771b5a 0xc5c4d3869f156b 0x2c124d3c5e50ef2) (w 0x1c747314b058e7a 0x34760ff8d1c980f 0x1c0a727c6991c9d 0x2c8a731c36d0e4a)) (q (w 0x7ac6b54e9d8802 0x2c0a6b5c77d03fe 0x7a45ba407780ee 0xa1425380530aa2) (w 0x27ec62f849908c2 0x31ac3918475092a 0xa16323898109c2 0x2e8224ac07f1939))) (q (q (w 0xa246f94b038bd2 0x43c4fd84750a22 0x2212142c2851302 0x236c67f83f11a5a) (w 0x1c140268223000a 0x6dc37686e50dce 0x126c5f5834b0372 0x129c33385ad0afa)) (q (w 0x393c2ea85d30a9e 0x13842f281fd0efa 0xd5a026c2851302 0x36fc144853f1c32) (w 0x227c31086c91afe 0x10443478659112a 0x22ac3ae8759082e 0x19bc2bf86e70dca)))) (q (q (q (w 0x85610a894e86af 0x1d0c3368c1d000a 0x1a6468689db0cfe 0xd5c2e640058bca) (w 0x1d4c4c0828503e2 0x7c6270872d0bca 0xa165e087df1679 0x12d42b181f11076)) (q (w 0x22bc42689c914ee 0x18ac455870917b2 0x221431f88b50c6a 0x7c61498d350e0a) (w 0x30b420c841b1c3d 0x3fc48181d70876 0x37dc43943579076 0x213444a87931b7e))) (q (q (w 0x105c20c841b185a 0x2fdc5ec88af113e 0x7c41ab849b8e5a 0x22ac3738705110a) (w 0x22d41498d350c6a 0x1d1425341f18c7e 0x126c44f85cd8e86 0x7c42be88ab17ee)) (q (w 0x34d42f2863f116a 0x2b8a24dc6350526 0x2f6420c841b185a 0xbc443988db8e5a) (w 0x22ac24d8ae3910a 0x126e31a82931a6a 0x22145d0c2f110e5 0x126c1ab8ae297d7))))))) (q (q (q (q (q (q (w 0xa4c69a86351156 0x12d4702857086af 0x74c4e488011666 0x10ec20c841b1baa) (w 0x1c2449d852517b2 0x253c24780b28937 0x1c945c6800513ca 0x105c2088895113e)) (q (w 0x10d44ed8d0d0d32 0x29dc24d883b1302 0x19fc45f86c90646 0xd5c2708c6b0d32) (w 0x18ac31f88b503e2 0x22ac31a82931a6a 0x1fd4457884c8167 0x2dd44878085110a))) (q (q (w 0x10dc58d81bd10e6 0x129c47486c90d42 0x272433789810166 0x13844558a770ac6) (w 0x22d40f8857d06ae 0xa4c69a85e50c7e 0x8521abc62b0c6a 0x157c38183f109ee)) (q (w 0x227c39283750e8a 0xd5c20b8411112a 0x272433785ff0bfa 0x2cc25388ab0c56) (w 0x18fc45a81f10afa 0x18d41498d350bca 0x1f7c7088bea842b 0x2f044e48b3d0f26)))) (q (q (q (w 0x2f6420c841b06af 0x129c29f82151076 0x17940f8857d0166 0x18d431f8d35116a) (w 0xd5a059c8ab0526 0x7c620d84190a7e 0xcac635849b117d 0xbc42be8873094e)) (q (w 0x2cf43ef88850e0a 0x11f42f28bc114ee 0x1c144c541f183e2 0x1f7c245888508ae) (w 0x12d43378b3d09b2 0x1cb43a689c91782 0x7c445a8bbb007e 0x2f6432084190836))) (q (q (w 0x15d42b9818683e3 0x21a466a800a830f 0x856253868900e2 0x8521abcbd91155) (w 0xfe44088d0b1032 0x126e64989d6842b 0x2212142c2851155 0x129c1428575042a)) (q (w 0x126c42683fd1a16 0x227c20b889506ea 0x307410ac8ab0822 0x227c05981f11186) (w 0xd5e45583570822 0xd5c2b8c97b10e5 0x22ac41d81f11186 0x1c1451141f18166))))) (q (q (q (q (w 0x22cc72b8223110a 0xd5e1958a3112da 0x342c5da8193094d 0x21341fe88110a6a) (w 0x243c60e8885115e 0x158c25a835710e6 0x1cb43a5866f14ee 0x106444a889f06ea)) (q (w 0x19042f284170822 0x7c45ec811d007a 0x2b920f8c0b31156 0x2d5470f435784f6) (w 0x10d421b808f060e 0x19643f948018e5a 0x15043a588b3896a 0x330c5d548e98e5a))) (q (q (w 0x22d40e98bbb014e 0xac2be883b0016 0x1b9c26680c7176a 0x137403881930dee) (w 0x2b1404384a70fc6 0x227c34a879f1022 0x104420c841b112a 0x1d743fd8687082e)) (q (w 0x205c40a884d0f66 0x14fc2b285690a86 0x12d432c88b30cfa 0xb742b188e91392) (w 0x29dc2f7872d06d6 0x205e40f86948f67 0x2e436482ab12e9 0x13740c986ef02ca)))) (q (q (q (w 0x345c25387e30016 0x2b141ba853f010e 0x1fe459e83fd1022 0x213444a889f068e) (w 0x10444308c231bd6 0xa146bc8e43082e 0x19bc33886771002 0xf453b85631392)) (q (w 0xb7421887b31186 0x63a05cc68f06d6 0x2b0c253418f9022 0x1ece4d98a248557) (w 0xb1c58080990109 0x1ecc17e82f30986 0x1ac37381630556 0x2c12e8b891ad2))) (q (q (w 0x2064685818f142a 0xaae40883fd06de 0x127c47685e309bd 0x130e3928940893f) (w 0xe120c7cbb5031d 0x17c41b086e3015e 0x113226fc36b18de 0x15415945e387ea)) (q (w 0x1ece3a087e280ab 0xf6c0d180ab0f0d 0x89c6b6865d1b1a 0xd3442647e3802e) (w 0x227c1c2872b019a 0x2cbc57f84df0f12 0x19c433b80131c62 0x1924461822f0482)))))) (q (q (q (q (q (w 0x19bc11188610c9e 0xf147388dd69003 0xd344268dfd1076 0x23a61a3874106ea) (w 0x14400583791519 0x37b41e282b90096 0x13f408149418e42 0x197432d8d8d0dc6)) (q (w 0x38d43d8808b025e 0x15942b580cb11ca 0xe1421d840d081e 0x75c64789030e9a) (w 0x1ccc4a0883b1a12 0x2004474889f06ba 0xb74337822306d6 0x22543a98861068e))) (q (q (w 0x1c7c2cc876e8207 0x20063298dde89fb 0xaba474c8e7113d 0x11b451c82691802) (w 0x295c0fe49758a42 0x275e0fe84529367 0x276e455834b0226 0x11341ff8a531109)) (q (w 0x22ac1a589db1076 0x294c41d49db8226 0x285647e83cd110a 0x1dc4190859d0109) (w 0x285443082710d3e 0x289613481130696 0x28ec4428e911075 0x1b8c0bb84f1120e)))) (q (q (q (w 0xb0432e86650e9e 0x21c03e878f0fa6 0xaec184820d144a 0xf6c0d0815702b2) (w 0x1c3c1d383a507ba 0x55e16e873306c6 0x21841ff886b1109 0x1df403a8a151a3a)) (q (w 0x3244558157010e 0x22d42368dc482b3 0x1b2c3268641099e 0x5de34386a318ba) (w 0x6ec58e81551b19 0xea430980ef0bbe 0x1dc4347869f04e2 0x1996504835d0b3a))) (q (q (w 0x22fc45a852102ed 0x230462e85990c9a 0x55c03a8665010a 0x1e5c46188950d0e) (w 0x8dc11c8227019a 0xe0c483886b1076 0x2184442835d14a6 0x227c50a83ff0e66)) (q (w 0xb7454e845308a2 0x129a03ac34b0efa 0x171454b86cb0d12 0x21435188c10b2a) (w 0x55e1a5877d03d6 0x21320bbc689100d 0x22141b58a5f00ea 0xd2c0ab845107fe))))) (q (q (q (q (w 0x172422940758efa 0x19960fb84508b93 0xf440fe83ed1b71 0x227c1fa844d08a2) (w 0xdfc1cd82931a76 0x2a7468f891e8e9f 0x296442648078696 0x28960fe81ef142b)) (q (w 0x296403a815913b5 0x227c5128a5f109a 0x4c20acc431100e 0x114c20181bd184a) (w 0xf44296803f089a 0x231c38f81591076 0xa4c1a586870e9e 0x5661bf839b0c6a))) (q (q (w 0x5660ac896110e5 0xf244aa80e5193d 0x23da3a7c36f07e6 0x32f458a8233064a) (w 0xc96138803f15d2 0x201e1e48a2508a5 0xd042d18d571c65 0x1c7c40389d506aa)) (q (w 0x1d3c44f8d3b118e 0x29644e6884c91ef 0x114404a8075139b 0x1d631a8d3b118e) (w 0x29440638a991431 0x1a1c17e8075113e 0x88c191887307fe 0x14b45748cbd064a)))) (q (q (q (w 0x9c431a88f71076 0x22140778479116a 0x2ba203ac8b502b2 0x281406383970446) (w 0x227c1f9874f1076 0xd641ad8363110a 0x9c438580750752 0x5644424075916a)) (q (w 0x1d645a80750e0a 0xd9c37180b50751 0x231c3968691199e 0x2df42fa853f1b5a) (w 0xd2c363866f02ee 0x18c4415868f10e6 0x22d413886350e16 0x230c2ec82930caa))) (q (q (w 0x138424c407580ea 0x24a453d886082b3 0x15b41fa8873010a 0xfcc4428c8f1076) (w 0x230a32ac3f7109a 0x194c326892f1a86 0x15b452788c50d8e 0x21cc42683410d3a)) (q (w 0xfd41fb8655110a 0x6bc228465587e6 0x19a4042865507ce 0x2bb232ac66f11d2) (w 0x19a4337865513a2 0x38ec36382230d1a 0x136c16e85ef0ca6 0x285444f465589ca)))))))) (q (q (q (q (q (q (q (w 0x1a361e6844c8cd3 0x2e2417389350015 0x1a76408836f072e 0x299c21b85b31c25) (w 0x250a415c70914ee 0x1d6c5aa8659060e 0x1c2421b8435011e 0x27243a684b50e5a)) (q (w 0x1fe2462c72d1156 0x19d433d8e11169a 0xfec3828d5e91ef 0x5c441d8e57110a) (w 0x330c24249298656 0x121645a8bbb007e 0x26bc40c8a6b0015 0x33bc22f84850c9a))) (q (q (w 0x22143f387ef07f6 0xa146ea8ba309b2 0x7c44948bc1141a 0x23dc2b285410a86) (w 0x106c0de889506ea 0x2c6c5188b9113be 0x25ec337867b1186 0x2cc19581711392)) (q (w 0x492142c5630862 0x294c6ac4125882e 0x1ea242c35d0706 0x1ec40a2812f154a) (w 0x23943eb840b0116 0x31f46378b61086e 0x32c0698239045e 0x75c1c283830876)))) (q (q (q (w 0x18b42ec84851a12 0x1ee1ae836b023a 0x239c095840b0205 0x32c5b0843711e2) (w 0x21cc1ae81d7070a 0x193c44c876e8207 0x1f8c2ed88610816 0x1ccc3a688e7096a)) (q (w 0x35e448388f10446 0x1a1c1ae8b6114a6 0x40c2ca88731186 0x231c39f8d8700f6) (w 0x1044462407b8a7e 0x1ee29f843100f6 0x37446a580bb128d 0x2e246d9800a8257))) (q (q (w 0xfa454f881a890b 0x156c1fc874106de 0x241420989428bb7 0x15b447f8be5186e) (w 0xe2c30e87028fcf 0xdbc26a83b3173a 0x18c462b438b8e82 0x944430838b112a)) (q (w 0x1a3c461874107f2 0x1a40bb8d7c8717 0xb3c25382c7010a 0xfac2ad81b707d2) (w 0x18761fc874106de 0x2c06180bf0715 0x1d943b4861d04ba 0xdbc1f5812b17b6))))) (q (q (q (q (w 0x2252061c3f90e82 0x37f441d88530fce 0x21c25488c30226 0x2a440b2812b109a) (w 0x92c12e800b0ab6 0x1d041f482c7010a 0xe2e0db836f07f2 0xe2c3f3c7791155)) (q (w 0x30c2ed8e4a8717 0xdbc1fc87410716 0xfc45a40c3836e 0x9a4147897d053e) (w 0x254c19085c31076 0x22ac51b845116d6 0x34d43848a670936 0x218446388c30afe))) (q (q (w 0x2ec0b280bf109a 0x97412582510016 0x16a42d6812b0446 0x1be437381b70ab6) (w 0xdbc1fc82c707d2 0x2ec155816e851f 0x1c543ac4185830a 0xc7c05f83b9112a)) (q (w 0x974147800b0d1e 0x1bbc395898914a2 0xfe416383e90dce 0x6dc0c2857f06de) (w 0x1142147c8c70ab6 0xaaa190ca3703fe 0x299c24d884d030e 0xe2e461870910c2)))) (q (q (q (w 0x326c1dccad91129 0x231c39683f90716 0xa3c04283211156 0x614095857f07f2) (w 0x4ae0db855b0b52 0x30e09580c30c39 0x15e40f188190319 0x1704489412b8b52)) (q (w 0x1d144d684c90256 0xb2c1b783eb0b9a 0x4ae06183f907ce 0x2120c2c3f91225) (w 0x614147c1eb03fe 0x30c1fc83e7058e 0x20ec6848c12830b 0x16a40d9844f0792))) (q (q (w 0x4ac155884d030a 0xfe44d683eb0e8a 0x4ae061857f06de 0x16e442685630555) (w 0x20ec68481d7143a 0x299c20b8895077e 0xee20c2c8ab0e12 0x1d0446381850766)) (q (w 0x6e41f589730e56 0x22ac2bf836f07f2 0xf46fe884c8643 0x6142a78dd30556) (w 0x22ac2bf88c70b52 0xee656b86ca830b 0x6142d6c7411355 0x616061812b0642)))))) (q (q (q (q (q (w 0x24ea190c70914cd 0x213417e883b0646 0x374434584cb15f6 0x2254570838b04be) (w 0x1d042e688c7082e 0xfe41f586f70dce 0x231a1c5c8ab06de 0x4ac0c2838b0642)) (q (w 0x30c2d6857f0186 0x7242928a348187 0x320c528883b018e 0x22d2095c3f904a2) (w 0x230c236890f0c9a 0x9c431a86310c2e 0x1b94385812b10c2 0x3e4492412b912a))) (q (q (w 0x20ec0c2c2710c6a 0x301c47e8ddd10c2 0x22543b8868f07f2 0x1dbc38f88bf0e42) (w 0x21321c5c0c30e82 0xe2c455812b090a 0x1c8438f868f117e 0x343c5ed87710dca)) (q (w 0xfe43a08c070ede 0x129a095c0c306de 0xaac6e0869d157a 0x1b941b783f9175a) (w 0x136c471438b8dde 0x208436586c7094e 0xb9e12e82eb05ce 0x8c68d8e1705f9)))) (q (q (q (w 0x2ec41d800b0392 0x21341738a5115f6 0x2f6c56086ab0716 0x29b41b783eb07d2) (w 0x1b9427d87290dde 0x2ee09588c707f2 0x320c173ca211075 0x5040a185ce85d7)) (q (w 0x29dc2b182eb07a6 0xe446e0884d192e 0x10c4061836f14a2 0x1c9c44a841707f2) (w 0x231c37280bb117e 0x30fc14f41418256 0x351c4888cb70352 0x34d443082711626))) (q (q (w 0x88c12f8251007a 0x225420b872d0282 0x231c05d88bf0e4e 0x38ac41440bb8256) (w 0x13d4568800b04ba 0x3bc23585190df2 0x24446a388bf073e 0xdbc1fc88950da6)) (q (w 0x218421880b30e12 0xefc173884c8283 0xfe452883911b82 0x14bc23c414386de) (w 0x2cb445f8dc719b2 0x27445ab86771572 0x92c00588c3007a 0x50c111825d04be))))) (q (q (q (q (w 0xc843ad86910282 0x1cb44308cb70e12 0x143428f88be8283 0x75c1558dc10ac6) (w 0xf424d8215109a 0x97c125800b1186 0x2254560843104ba 0x57a0a1c3f9082e)) (q (w 0x8c0be800b014e 0xbf44c987bb00be 0x10ec6f483230f4a 0x21340e48c371a36) (w 0x2bec0638dc11076 0x106c44a814314a2 0x218465b8141082e 0x50639683f907ae))) (q (q (w 0x370420b82eb1099 0x9445708a51112a 0x2ec06183f90282 0xaaa05dc12b118e) (w 0x31c0be40c3951e 0xbb444a81551936 0x288417e841700be 0x30c42681c91a36)) (q (w 0xdbc1fc8251068e 0x50624d8a2080bf 0x21840a080c31099 0x1c14461803d00be) (w 0x4ac46380bb0dce 0x30e6fd88948177 0x1cb46fe88eb1001 0x5f668584a682bf)))) (q (q (q (w 0x22d40af884d18ca 0x34d431c8251068e 0xf4461836f07f2 0x4ac46382f1183a) (w 0x1b9c1cb415f8176 0xdbc1fc825100be 0x1b9c1a683d280bf 0xdbc1fc8397071e)) (q (w 0x2fc41948b2c842b 0x85411181431b92 0x61c0eb8d090b72 0x19bc33b805f10c2) (w 0x37042b18749120a 0x47439684310556 0x105c061886080bf 0x17c4268a210282))) (q (q (w 0xbc4461803d02be 0x2ec09588c706de 0x11347468a3680bf 0x2ee1fc83bb089e) (w 0x1142061c3c91ca9 0x158c3a4866f07da 0xd2c39683f90556 0x17c455812b118e)) (q (w 0x1a3c31886a08287 0xfa42e684dd0772 0x57e68e8085058e 0x200c5bf8a870771) (w 0x8042b380870142 0x20ec38a815f0a56 0xd2c22881bd109a 0x31459c8a508143))))))) (q (q (q (q (q (q (w 0x6c40d786e70df2 0xfe422880a1133a 0x2ec44a872d06de 0x50c09588c70186) (w 0x17c455834b1326 0x16fc2b38782818b 0x31c2958b2b1436 0x28406281bd03d6)) (q (w 0x1cb41b783f908a2 0x20ec09588c70696 0x22ac05d88950186 0x2860a1884d00be) (w 0x15b40af81eb08a1 0xdbc1fc88610142 0x22ac05d88950696 0x230c0a1884d00be))) (q (q (w 0x19bc47e88c30ce2 0x1d2050c05f1156 0x1b3c05082f10c9a 0x16fc45f84cf095e) (w 0x6f42b6852b0a3e 0x19bc47e886108a2 0x30c41d8143109a 0x4ac46380bb112a)) (q (w 0x17c455834b07f2 0xb1c6f088c28143 0x34740f5808502be 0x23f443084510142) (w 0x22541b783f90cde 0x17c455834b0176 0x2864e488c680bf 0x23a402fc12b00be)))) (q (q (q (w 0x30e2ca876e8177 0x28ba062c73f1bfa 0x18e469a88b5068e 0x118445a412b8bde) (w 0x97c51187bd0c66 0x4ae09588c30e0a 0xbf417d833b05b5 0x97c3de87af098a)) (q (w 0xc7417c41438946 0x61e6eb883a82bf 0x8c04a818900e5 0xf1c52a82fd083a) (w 0x6c61a583ff04a2 0xd2c2288d1d02ad 0x85634f8c5282af 0xbc409581b11a69))) (q (q (w 0x4ae05d866f0c56 0x2ac4347875b118d 0x289420e41b18d8e 0x191c5dd883b0792) (w 0x2ec337834b0362 0xb6e02f889f0e66 0x22d4049845b0915 0x6c411d86470546)) (q (w 0xcc178834b1186 0x1f4c3e3807d1bca 0x197458e82c10fa2 0x684058820d0612) (w 0x19bc16e83db07ba 0xb6c1d283a70e66 0x2ec06488ab0256 0x17c44f83630e1e))))) (q (q (q (q (w 0x4ae2678c088067 0x1b2c3b88d09037a 0x377434f815708a2 0xcc21088c70696) (w 0x227c06488ab07fe 0xce05d866f00be 0x55e0ab8d091399 0x21840ab8d3b118d)) (q (w 0x17c44f88fd100e 0xd2c01980bb0cde 0x55e06488aa8067 0x225402f889f0066) (w 0xcc1ff81568067 0xce02f889f112a 0x375c0288b87055d 0xf434785d9118e))) (q (q (w 0x1c2c55f86cb1186 0x55e31983471076 0x1c143bf8dff08cd 0x139c6eb88c7007a) (w 0x20ec45d836d09ba 0x2b3c0dc85ce8343 0x4541d980850a76 0x2d14463872119ee)) (q (w 0x227c1de81a1023a 0x686273836d00be 0x16443ac8559118d 0x129c5c2846d117e) (w 0x203c32b8c930cb2 0x2d746f487a51286 0x137427381a110c2 0x2bf452c803305ba)))) (q (q (q (w 0x158c202884d186e 0x22d4319874d096a 0x17c44f87330e16 0x33c60b420d8176) (w 0x14c421d883b052e 0x17442e581bd0a36 0x16443ac88c70b32 0x2e14309846d117e)) (q (w 0x1f9464986590cb6 0x1e7c26c8943101e 0x2bf45ae8de90f4a 0x1d3425a8563186e) (w 0x39ac30940cf8e66 0x2d1434785d9118e 0x2afc0ab86cb1186 0x218412883bd068e))) (q (q (w 0x18cc52c820d019e 0x17c44f82dd116a 0xcc1b680bb0cde 0x836202884d0e16) (w 0x1dba14bc3471421 0x2b5c37b82db8b3a 0x1b3c18c8ce70bfe 0x230c382825f0c9a)) (q (w 0x12d43fe86571926 0x37a461b874d0f26 0x218452c8afd16ba 0x1ccc05d866f052e) (w 0x1014426805f113e 0x29642704297841a 0x1014426820d052e 0x2b4a106c05f113e)))))) (q (q (q (q (q (w 0x1b1c15880830432 0xd1c3298aab05ea 0x19bc02f8251077a 0x206210cc0330176) (w 0xa5e513864d0f5e 0x234c4a18c931186 0x29646168565109a 0x1ccc3a68b5d09c2)) (q (w 0xbae1df8caa85cf 0x10ec29f83230599 0x2d845e081bd1286 0x92c175883b0006) (w 0x1b2a166c89f16ba 0x7d40f288c71b1e 0x10ec2b284110646 0x2f040de8943086e))) (q (q (w 0x2d7441d800316c2 0x357a176c563113e 0x21a400582ed1c02 0x230c33882cd1032) (w 0xb9c2b1866f052e 0x2ec399874d096a 0xdb4106821910c2 0xa5e02f889f0066)) (q (w 0xc6437b80c3094d 0x19342ff814319ce 0x324c461870504be 0x37a461b89430cae) (w 0xa5c4268a5915fa 0x2d743a684b505ce 0x2ec337821910c2 0x227c019836d0e66)))) (q (q (q (w 0x231a061c20d00be 0x1c9c3ac883b018a 0xe4445f8591077e 0x2e14382825f08da) (w 0x324c32c84a71186 0x1e944a1880f0cae 0x37a461b80cf09ba 0xdb416e8a5915fa)) (q (w 0x12d45ae8033041a 0x22d4319870b0e9a 0x17c44f87330186 0xfc62a40c58176) (w 0x31c41d80031776 0xdb43828a271ace 0x2c943da40cf916a 0xa7c097845b04da))) (q (q (w 0x2f0401f81bd129a 0xc1118b611776 0xe6c6a983971076 0x2d7445a863306da) (w 0x11b43da4143913e 0x6f4267812f0912 0x2d845dd8bc1007e 0x21e441d800305da)) (q (w 0x2c05381430dca 0x19c4166881910d2 0x31442680cf1186 0x2d743a68563096a) (w 0xe6c39980bb0cde 0x83402f889f0066 0x31606188b50c66 0x2064033827b00b5))))) (q (q (q (q (w 0x3a202dc3bd04a2 0xdb402d80cf9452 0x13a40d0405b877a 0x55c4268097097e) (w 0x158c02d811d1bb6 0x227c1b687330e9a 0xef406188b500be 0xbf464d8d450dca)) (q (w 0x8340198ae1068e 0x19bc062886104a2 0xd1c158405b8176 0x9441de82830c92) (w 0x30e5fb88c6812f 0xee426e8517094d 0x1dc452b85950b3a 0x2ec33780c30d3e))) (q (q (w 0x16c02f889f0e66 0x29243b640c5909a 0x187a074c69f1a0e 0x21437b85a308ee) (w 0x1a7c62e876d1b4a 0x13740d982048287 0x1d342b182ed0006 0x1cf46b384a7153e)) (q (w 0x31439986e70e7e 0x218446186710cee 0x25c061869f0ee2 0x16c019805f113e) (w 0x315c05d866f1156 0x16c02f889f0186 0x22ac02d82f11156 0xeec1a5844c80b7)))) (q (q (q (w 0xce019805b07fe 0x16e1858b2311bd 0xf9c4f6895f0629 0x26740d786e70e86) (w 0xdbc226844f0ee6 0x28e4461405f878e 0x333c07d85068177 0x1d2c64986d90e62)) (q (w 0x176438586790bea 0x9cc23685210c5a 0x225401988730176 0x25ec46340bb9186) (w 0x14842c281ce8187 0x230c0198570818b 0x218470d883a82af 0x6be1de83bf0343))) (q (q (w 0x231c3908bd31471 0x230c0198873035e 0x6be05d815706da 0x22ac5c9826911c1) (w 0x55c4638721035e 0x2ee46185d90176 0x21320d7c157118d 0x15b41f4820587f6)) (q (w 0x332421184fd0cd6 0x231c3958733113e 0x19e44bd874b0ea2 0x22fc461803310e6) (w 0x22aa106c36d0176 0xeec1de83bf0342 0x230c0198873041a 0x25ec35488c68343))))))))) (q (q (q (q (q (q (q (q (w 0x12ec2e9420d90e6 0x144446f84a70266 0x4242a88bd516be 0x86638f85310b32) (w 0x8642bc83fb10d9 0xf446380330ac6 0x337210ccc83023a 0x65c71485f508b2)) (q (w 0x9b631685d90cf2 0x14442e788df0265 0x14c42cc810916be 0x27dc430821904da) (w 0x11f423c803310e6 0x1c7c46181a1112a 0x22fc08e803d118e 0x337472341098176))) (q (q (w 0x1d2c2fa873108b2 0x4243758679032e 0x47401e88c70e3e 0x22fc01988730bb2) (w 0x225423e84790176 0x426461862d0342 0x2184084820d1075 0x230c019887313ee)) (q (w 0x23a2084c1a1112a 0x19e44e8822313da 0x21841e3803310e6 0x11f405d88bf00ea) (w 0x225446181091156 0x13f446341338342 0x2ec45f897b041b 0x21cc46181330dce)))) (q (q (q (w 0x304c42642198066 0x143c08b857f148e 0x18bc11182190a7a 0x4cc37286eb0cf2) (w 0xcc439883b0a5a 0x21841e384791186 0x22fc0d0889500ea 0x424455847d0176)) (q (w 0x1ccc58b868c822f 0xf1c1a88e75113e 0x22ac03a8861022e 0x22fc0d088950212) (w 0x45c4eb847d0176 0x1d44308351078e 0x68444a81091156 0x2ee23e80bb117e))) (q (q (w 0x42632983510ccd 0x218401988a710e5 0x17542e9854f0212 0x22d44c084e103fa) (w 0x2662084c8c30176 0xcc43985d50ac6 0x22d427089811186 0x194c4df41178176)) (q (w 0x4cc51888608267 0x6f40f481fb010a 0x22ac01e88c7022e 0xcc43984e10212) (w 0x42608e80bb116a 0xcc43988a71185 0x2141118dbc822f 0x15c4ee81330572))))) (q (q (q (q (w 0x45c43086530796 0x4ce05d88b51186 0xa441b981071309 0x32944cb82b711be) (w 0x15c1e586530106 0x4140de843a8343 0xc8c02b83cb11be 0x36ea082c3511156)) (q (w 0x11a4362421986da 0x184c30a868f08d6 0x9a410c8291000e 0x15c0d08105056a) (w 0x1c2c01986530796 0x22d4461862d0bb2 0x4ce09980830176 0x4cc0d0c11710c1))) (q (q (w 0x26f470382908267 0x38ec4cb86cd11be 0x194c02b835114c2 0x22ac1e4811710c2) (w 0x22d409988c7007a 0x1952099c11d0176 0x29844cb82910d46 0x230c019887306a2)) (q (w 0xf2c32981330212 0x231c05d88b500ae 0x1a8c666421982ae 0xadc111829113a2) (w 0x15c3298ca5132e 0xe54372876c84db 0xa4407183711492 0x41451582b5109a)))) (q (q (q (w 0xc8c4ee833f0d72 0x231c10c88ab04da 0x194c1e5805702ae 0x136c08488c30066) (w 0x68405d88b50266 0x55c6eb88c6820b 0x4141b6811710c2 0x2ec45a813309ca)) (q (w 0xd4402288aa820b 0x2184082883b0066 0xcc0224109835e 0x6bc43081051076) (w 0x10040e5884c8267 0x133c2708d09089a 0x41441d80bb116a 0x4cc45583c70212))) (q (q (w 0x88c634410590c2 0x19bc34789d10c26 0x1c2c08286cf0d9a 0x194c461862d0bb2) (w 0x42405d88b510c2 0x174a05dc1331156 0x166409d88c109c6 0x166c2e9410589c2)) (q (w 0x45c05d410983d6 0x45e1f988048177 0x2182099ce2713a9 0x1cac62b413b914a) (w 0x231c46186790e96 0x2ec0198873127a 0x19fc6c384a68177 0x179438280e90afa)))))) (q (q (q (q (q (w 0x22d20abc71d0176 0x99c13481571a4a 0xcc439832b0176 0x6be46d81f08343) (w 0x21cc21881a1118e 0x317c45a41a18066 0x32bc45f84730c32 0x35fc40c85850b62)) (q (w 0x30d42b2884d0fde 0x12d43848705192e 0x218453b872d0e96 0x137448641cb918e) (w 0x88c45a86b71b86 0x190438285e50bfe 0x17341f442198176 0xc4f883f304db))) (q (q (w 0x2d242708d6b0d8a 0x253c1b981cb0432 0x158c2ff898b135e 0x1d2c53b8c4d0cde) (w 0x1904382803310e6 0x22ac08e80bb0bca 0x2184463872d0342 0xdb41dd81148397)) (q (w 0x2ac418b8da50682 0x55c23b8dad1bf2 0x22ac0e58a750d3e 0x2ec32087050342) (w 0x12e435b41a190c2 0x1c14074898b0d8a 0x1a7c05d85e50c82 0x6843828e828397)))) (q (q (q (w 0x55c23b42198176 0x231c53a869f1b5a 0x9645098df90432 0x68605d87050342) (w 0x288c498868500ed 0x1b3a03bc5e50c82 0x41c0a4809d1a36 0x231c127838d0016)) (q (w 0xd540fc879700ee 0x2e7c0308d3f1bfe 0x2ec320870506da 0xcc0d0883b0792) (w 0x108433781b080ef 0x19044d388c71392 0x1c143a7889f0e66 0x225438781a11076))) (q (q (w 0x1de05d825900ee 0x55c4638c970099 0x3a7442682590c82 0x1c14131824f0016) (w 0x68441d83c90176 0x275402e8c62809b 0x13403b83550882 0x98c00580dd12aa)) (q (w 0x2ec382824f04b2 0x1360d0883b0792 0x288c33781570141 0x17605d8705009a) (w 0x1de4638595180d 0x1eb437d89c914b2 0x37e4426805d1262 0x13451185dd0cde))))) (q (q (q (q (w 0x1c143a783c9113e 0x20ec05d85e50c82 0x2ad40e5404d8342 0x2ec53a871d0d3e) (w 0x9640d7886080bb 0xcc4398d1b0bfe 0x2ec2f286410e0a 0x174463804d1156)) (q (w 0x7c446d88aa80bb 0x32c413e800a8143 0x9641e58e791aba 0x231a0abc5e50e0a) (w 0x288c6fc80a11b0e 0x134382803310e6 0x20ec02e815710c2 0x3a020d7c0bb0342))) (q (q (w 0x1c740e58df909ee 0x2c1b985e50e0a 0x2ec0d78263049e 0x6bc05088c6835f) (w 0x13402e815710c2 0xcc43981a11076 0x724415404d8176 0x20ec44a8417086e)) (q (w 0xac12b853f1352 0x1bfc25c8467094e 0x181c68685ff0632 0xcc43982590c9e) (w 0x2ec68d87530e0a 0xc6202ec8ab009a 0x181c68684571b62 0x25b4142884c8143)))) (q (q (q (w 0x19ec65b81a18e9a 0x2dc444f872d1392 0xcc439805d10c2 0x68202ec8ab009a) (w 0x81457b41a18e5a 0x12e427084a7192e 0x3434303800b0632 0x6844308259185e)) (q (w 0x1c144e4867b196e 0x19344d7804d0ea6 0x22ac019887300ba 0x68605d8d1b0e5a) (w 0x240c41d83cb1961 0x3434005831909c2 0xdfc4308e99185e 0x26bc02687530e0a))) (q (q (w 0x346c05d805d0c9a 0x22ac0d0889f0822 0x104401988731636 0x17645581a1113e) (w 0x17fc363831f14dd 0x193c58883511a36 0x174382875304b2 0xf244eb41a18176)) (q (w 0x346c05041af80ba 0x1d4c3828bbb007e 0x68443086350176 0x6ba050c8b5009a) (w 0x28441d85dd1346 0x1d62050c05d0e5a 0x1a3c2708611177e 0x17fc36386cf0bae))))))) (q (q (q (q (q (q (w 0x2724626866f0cf6 0x28423e872d0e22 0x218431a803310e6 0x2ec382804d0342) (w 0x6be6fc89ae8143 0x225469d83e9113d 0x34ec44a41b196f6 0x10f41f983b1113e)) (q (w 0x1bfc14682d90362 0x17fc67389af0dee 0xd0468d88610e0a 0x1c140198d0d0142) (w 0x17402681a10176 0x44608889648143 0x6c61a089d504ca 0x139c3678d890d99))) (q (q (w 0x994088808514ae 0x1bc435b41118362 0xc7c26e84e11726 0x272433786c70d9e) (w 0x1c1474e884d0222 0x2c0d887530e5a 0x28405d8263049e 0x1741dd804d0342)) (q (w 0xeec74e884d14ae 0x2c02e872d0e0a 0x2ec0508263049e 0x136c4f8826c8223) (w 0xc8c45a86c70d9e 0x20ec6fc829d15d2 0x227c1f9874f15ee 0x44444a82711a76)))) (q (q (q (w 0x93c131800b06e6 0x1c1401980a10446 0x68443086350176 0x20ea050c05d009a) (w 0x227c45f874f1886 0x1c141388d3b00ea 0x17402681a110c2 0x2ec050864d116a)) (q (w 0x113474689d48223 0x6c61dd83f3174a 0x39f41118d8b053d 0x286409780c701de) (w 0x1d342b18003037a 0x22d441d8bbb007e 0x158c2e841cb8776 0x3140e7874d0afe))) (q (q (w 0x367436188bf0a42 0x21344d988b508a6 0x19340d881cb1a7e 0x22541dd87050142) (w 0x68443086350222 0x13402e80bb0e5a 0xa3471081ae80bb 0xd441a083550d82)) (q (w 0x2e4c1dd804d0176 0x28602e88c70e42 0x26cc365820109b9 0x33e439f8df9094e) (w 0x1c8404286a30d4e 0x2ec0d8889f0e66 0x10044268453159e 0x231c1dd80a11546))))) (q (q (q (q (w 0x295c0ff411180ba 0x2a8c200884d0222 0x227c39980a108a6 0x17446383bb0362) (w 0xea419287828143 0x1d444dc85bf0cf6 0x18d41388c4d186e 0x15b4480883b10c2)) (q (w 0x2640fc884d1a12 0x21c1aa81f303fe 0x1b2a04cc1bd0e16 0x23042ca85c51bf2) (w 0x29640f580850d46 0x10041f9884d113e 0x21cc05d8099089a 0x13402e88c70066))) (q (q (w 0x19a204cc0a1112a 0x110463081eb1d16 0x231c04c834113aa 0x343c495409980ba) (w 0x167435786b50223 0x114c19189d50266 0x218431a827114b2 0xfcc426889f14e6)) (q (w 0x1c1404c8df10802 0x2ec026805d118e 0x44204cc0a1112a 0x2754191859d1d2e) (w 0x1dc4687892c8223 0x129c26d84988267 0x168c2d0847b0a72 0x32f401888b50266)))) (q (q (q (w 0xa741118d0d0542 0x17446387050222 0x18d41e4883b0176 0x1341e3886104e2) (w 0x275419180a1112a 0x3032088c099087a 0x227a03ac8b500ea 0xea41b1845107e6)) (q (w 0x4ce138870b01f2 0x2e2a082c52f0209 0x45c0d0c89f0e66 0x44409988bf0e3e) (w 0x193402e88c70066 0x21841e4883b00ea 0x28444a8099078e 0x3852088c0bb009a))) (q (q (w 0x29643a5884d0cde 0x45c684889f0e66 0x231c019871f020a 0xf2441d807500ba) (w 0x28444a83c710c2 0x44421f8445009a 0x382c61f40758132 0x249409786e10626)) (q (w 0x149407c83a90746 0x4440de8075117e 0x218441d863504e2 0x225404c83c70792) (w 0x1d6026870b0142 0xea40cb858d187d 0xcac31a82710542 0x1c6443986a910c2)))))) (q (q (q (q (q (w 0x174463804d0066 0x26607c80751156 0x1ddc3d08d631249 0x2e9c62684150112) (w 0x2c6c0cb82a116e6 0xcac31a82710876 0x13840f485d28143 0x394c2ca8ca31302)) (q (w 0x19bc6fc82791262 0x2c42689af0bd2 0x231c1b78257181e 0x964658864f00ba) (w 0x4161e580bb0e0a 0x414088c0c9113d 0xcc43980a110c2 0x17404c883b009a))) (q (q (w 0x340a04cc0751156 0x1cc43fe80a19c22 0x313404387931bee 0x1d04656819717ca) (w 0x22fc38f80c9113e 0x21cc02e88c70132 0x168c03a88ab0066 0x1744638099117e)) (q (w 0x32470e889e820b 0x1c7c03a88ab022f 0x1744638099117e 0x5e42ff4105820a) (w 0x1bf427984f51bf2 0x166408b41338e0a 0x26445f871f020a 0x1d4455805d118e)))) (q (q (q (w 0x1cac56585d08133 0x6f43b8876f0d66 0x21cc082c32b0876 0x1c8403a88ab0066) (w 0x1744638099112a 0x45e05d864f10c2 0x6be5cb8d9d1075 0x193c4308099112a)) (q (w 0x21cc03a88ab0176 0x166408b41b18066 0x45e02e88c70362 0x367439587411715) (w 0xcac21d81bd0ede 0x1aa441d41b18e42 0x33dc08a83531282 0x6c44308259077a))) (q (q (w 0x231c05d803310e6 0xdb403a88ab00ba 0x6c604c8895022e 0x21820e5c3bd11e9) (w 0x16646c881cb035e 0x231c0d8859f1bf2 0x2ec04c889500ba 0x1d4455803310e6)) (q (w 0x17f425c86c4835f 0x6bc37b876703f3 0x6c42cf8df9094e 0x1c1408b8133160a) (w 0x2254390836d0176 0x45e02e88c70132 0x330c13486dd11c1 0x15fc3b3852107be))))) (q (q (q (q (w 0x11b46c28099112a 0x1cfc253857d116a 0x1bdc02e88c70e7a 0x22fc02680bb0e0a) (w 0x1dc44634133822e 0x6c6099805d035f 0x30b40e2840d1285 0x10ec58d86750b02)) (q (w 0x14843a5832b020a 0x22ac439864f10c2 0x361404c88950e42 0x1d43a0889f0e56) (w 0x22d423684a90066 0x1cf439f84a70afa 0x1c1437b805d118e 0x45c45f804d0176))) (q (q (w 0x27c00141058266 0x13044308cb90d9e 0x17f412c894f0972 0x1a8c08289af0bfe) (w 0x1d046fc84a70362 0xcc37b873f0e7a 0x17446380bb0e0a 0x27e04c889500ea)) (q (w 0xc082c575094d 0x24ec09b8595109a 0xefc41d81b503ae 0x6f43b7821d0762) (w 0xa4c195828d0876 0x1c841b680bb0e0a 0x1744638099112a 0x21cc04f804d022e)))) (q (q (q (w 0x4ce03a88ab0066 0x218402281cb030d 0x26bc1b680330266 0x1c843b686a30d36) (w 0x225402e88c7013e 0x2ec03a88ab0132 0x1dbc71b821c808b 0x22d423685210e42)) (q (w 0x1c14022864f0c9a 0xdb402e88c70176 0x361445f8099112a 0x11604f804d022e) (w 0x1dbc1fd894b0b29 0x1ccc44f8b0b0ea2 0x1c841b687050e96 0x1744638099112a))) (q (q (w 0x37e4337809f022e 0xce05d80450066 0x1004657895d1031 0x255461540458e0a) (w 0x112026c95d0e0a 0xf2402640458776 0x1d60fa808480bb 0x193c43983471281)) (q (w 0x2d1c3c288610456 0x88c63a87a11186 0x230c4ba88be8133 0x18ac32788b51b22) (w 0x375c4a08ca50df6 0x21841918093078a 0x21c0e68de90876 0x103446388950132)))))))) (q (q (q (q (w 0x2bf41ae84110816 0x326447880170446 0xcc4428907019a 0x26418083d8813f) (w 0x5c1ae88f3112a 0x241c0668c9911e2 0xf7204cc033110a 0x5cc04c88c70e72)) (q (w 0x27c21a8437011e 0x221457e835d120e 0x20ea04cc89f0066 0x42c0a4409f8092) (w 0x15c6b78895078a 0x10ec41d80c7037a 0x22141ae8049070a 0x21cc4ee83230066))) (q (q (w 0x35c49840bb868e 0xf1408586ff0dda 0x231c390809f151a 0x23c444a84110446) (w 0x21cc05d8d6f086a 0xd1c1a9833f13ba 0x193c01988850646 0x1a6c6b888c6813f)) (q (w 0x12e424584a7024e 0x2afc3638457099e 0x21cc03d86870efe 0x22d43278bbb0092) (w 0xcc442835d070a 0x1b54421830c80f7 0xd741b58411034a 0x45e20588f28177)))) (q (q (q (w 0x2ec4638941112a 0x23c4111807b1076 0xd7445a8633070a 0x27c3278033110a) (w 0x25ac44a407b909a 0x88c159894104d2 0x15c3278033110a 0xcc44288f11076)) (q (w 0x2c5da81748177 0x25041e2898d04b6 0x213405d840b112a 0x2ee41d80570c9e) (w 0x2ed413f81071b51 0x263465982b70016 0x23cc44a4133878a 0x2ec46384110266))) (w 0xcc442883b00ae 0x1ec426809f0c9e 0x177 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,990894183341555753),(2,604185772123488610947104571494),(4,9445723876418326364256),(9,311992930234601781033416589337),(14,7969822190145161576581),(25,2097333),(27,22064925534484117701410825),(30,125352848924696),(33,188188647669256628425568886788),(34,1031430429822328989),(35,1044961021390299300),(36,292766414929240089),(38,1031427681110368409),(39,60755754320510517085569157),(41,905319193217540233),(42,70125113921492577663877265),(45,9002857885867424686237),(46,1031430430157873305),(47,9445602263834016784553),(48,1153027620096893081),(58,783714856452989024),(59,9445858986051112845408),(60,119687567288489461315674144),(61,633894518496746432718661181468),(62,222654191878160),(70,436900846807162889),(75,824258249222332518),(76,1153023766100975645),(79,77379701861352079469584443),(80,1837521980321538093),(82,62870636617056572025176197),(89,105561639952425),(91,4501537039771236974642),(92,779192561973076021),(93,633894517352751041682138693656),(97,17046478893),(98,55617339782617703767531593),(100,4362559543),(103,609122116668419425675882176644),(107,55617007930405251917725829),(108,436899747295649815),(114,73752924452054386326315141),(116,9445881518900039458918),(127,4685909879623766089753),(128,2393537275542229060697059556999172),(129,77072599961549324469764121),(130,1053963823470583904),(132,77379222417164391754752096),(136,12482781239),(137,17249067104),(138,7932928714643804110992),(139,35738087776309),(141,1004420376862843026),(146,4685873850826881409049),(149,1004417622379003936),(156,58337423097463289532391577),(157,11275116589),(158,8006756223334684565657),(159,109961968525449),(160,4685927894021470134297),(161,5192928282312508986930902555009126),(162,16322195845417702990692356),(171,8449514108801221075046),(172,8560262138234951237728),(174,9408830389920846012573),(175,591806674035692040015498813580),(176,7748456757111532191891),(187,15906586797),(188,125906229436562),(189,418863905759305757),(190,8633995064186697564317),(191,436884899929210900),(194,4058747614810167648281),(199,544750443698950703900913803417),(201,75868212671551152474792084),(203,35737819275309),(204,140754603131115),(206,572022027553349663),(207,2576158205552999150080870182141993),(208,102265320046633),(215,140753462083710),(227,218256615251993),(231,455617247499204227614418591817),(237,19344510362924130330935312),(238,1787958192144269316),(239,8117414157133414563868),(240,14363025563),(242,88521357631584),(243,9445602263833815294105),(244,88521357598816),(245,106113677910112),(248,864760954289389609),(251,106113677893728),(252,633899053370824349284533289165),(253,88520954880096),(254,106113677860960),(257,7084274890716363227233),(258,103916399665180),(262,1153058957989757024),(264,49515893028487522547644576202355933219),(266,9445881513398253199462),(271,75566239552129320743100572),(274,66497598579369994469146769),(289,2211045117288815011800500217724932),(291,869294245227552870),(306,783718705347731559),(307,140203101831270),(311,16624242828372074685399044),(316,8338770590665645785251),(318,92919941062758),(320,77078097816448050262253670),(321,100616656707686),(323,100616522457190),(324,100617059360870),(325,819752450236145826),(326,783718705347706983),(327,106114550341728),(328,819750800901554279),(330,292768064330965033),(341,990894734506827933),(350,481942341511651369),(351,571991241496305699),(353,6174646317),(361,1058449279075893423),(362,9224430486133851701411),(365,9445881521099733459040),(367,32439150157850),(373,6752323577629012893849),(400,8523595838),(402,257522660704686531363129729047),(408,178677753790540),(411,97318390276254),(412,7121285486199130292377),(418,55617339989819574940057736),(423,70125113998062017867710609),(427,69217755483002701450870947),(434,216057726263300),(436,9445777926760882086064),(437,974901),(455,846777897163456660),(460,69217792367483099658092646),(463,35667149065308140458106903),(464,94561959845929),(469,1153061708849700966),(471,9408902456309097799782),(474,9076626847212990832787),(475,7121267468501817434214),(476,9445804952206936744094),(498,531478637602889778),(499,103366643761306),(502,584366036150313937223810293917),(529,1148519072331612326),(530,1103485275349573805),(533,19345137664825822487494672),(535,38083487868852574695440400),(540,29140078239749),(558,3911115109379162546180),(562,69218567076679453313663109),(570,118210990497894),(572,13423403111),(573,14362927207),(584,74357535088955371765809255),(585,119311374540937),(586,534850550051491080441796223129),(587,905332389907341457),(589,4685927894022946627613),(591,166077403320543785660809668695388919603204),(606,1153052362061488304),(609,1071982617677865062),(617,274854729019146898384798203934),(618,619044375517414482605505691751),(620,3542139695506580029456),(622,14027432032),(623,14647264293610085326885),(624,14027399264),(627,14026940512),(628,941364485729419361),(632,1787978535861379090),(636,35737148006417),(638,1153061709118365792),(660,3837359656632313913361),(663,119311441666144),(664,119311441272928),(666,619036517499586987516205703321),(667,119311374549089),(670,119310434631777),(681,995415926790119602),(683,9076897086833958805682),(687,9076897086833690034331),(696,11543765093),(697,121510732996704),(698,121509793472608),(699,121510666272865),(700,14832336993),(701,121510666272797),(702,1099004218328064201),(704,4353868500592994476102),(710,35737819144217),(713,4353895523839958990921),(714,140202699612256),(715,122610244640864),(716,140202699579488),(717,122609976205408),(718,140202699120736),(722,1144036915530088545),(723,1004422578033639521),(724,1144036915529629793),(725,1144036915261194337),(727,141304291393633),(738,122609573568608),(739,141301808504928),(740,77379259283622694468583520),(742,16845996219),(743,9445732885817342558304),(744,9445732885816805687392),(745,9445732883617782431840),(746,9445723876418527690848),(750,869294244891959449),(753,9445602263284059603117),(754,15369789542),(757,15772442726),(758,15235047526),(764,468429891147571241),(768,8707894634869326946406),(771,1062977070777794724),(772,1144045712696500327),(780,360328107062009881),(781,128106528039079),(783,9076870068534930620518),(784,9076870068534930358374),(785,1071984267951915110),(786,9076843043636752203878),(787,34088551882774),(788,9076870065234516426854),(792,495452590638030889),(798,3726571101399275610120),(800,15638241382),(801,128108474212454),(802,128108473950310),(803,15638012006),(804,15637749862),(805,128106594902118),(818,9445602263833278390368),(820,12483526753),(825,6789226075723727503462),(833,9003069581441411424420),(844,16040943718),(847,17114718310),(848,16040452198),(850,140203773485158),(852,1148512474321395737),(859,73753182904656193365049544),(872,73753035317191151377883269),(874,572010483352559669),(899,73753182891128349166551142),(905,4685909892270431715350),(909,2069038538899434169059723526389776),(910,17114783846),(913,16577650790),(914,16577388646),(935,9003042538400351953049),(938,2576158204948905274243567503949862),(943,69826371108926),(944,35666780062882019517390879),(952,140754603065566),(953,106114751733918),(955,4649079464410648657936),(957,141304358510688),(958,17248559200),(959,125907236135081),(960,30224768984008544149979140),(962,216056316706820),(963,27202085455049552476389380),(964,218255339962372),(965,3557007379),(966,220459195646028),(967,217706389553168),(968,224852409729028),(969,224853215133712),(972,1153027620096704556),(973,1153061709118619750),(974,3350797),(975,213858098855952),(976,215507366297616),(977,172883715516359266454637735780497504747524),(979,2474723869777703130305468794372119),(980,1744463027303781914697658664108048),(981,1254504710997364850692),(984,436900846807425041),(985,9408681751339114668176),(987,3219739),(988,14610226646838981910546),(990,1044961020786155693),(991,29015916919841163728584720),(992,9445804936813304217769),(993,108312365498509),(995,3252519),(997,3350823),(998,3186987),(999,3219755),(1004,4095654622005155168302),(1007,218256615219225),(1008,3350847),(1009,166075907614465588697128258145053869047829),(1011,17249067072),(1012,3252549),(1015,3252551),(1017,4021867644610805334060),(1018,905318643394617489),(1019,217710416576588),(1020,3911142140323983622172),(1021,3187055),(1022,224307486343244),(1024,9445795925764081000544),(1025,216061149134924),(1028,609136625364764877852272533606),(1032,102815948365981),(1033,842268249550995600),(1035,1783486482448433198),(1036,99516675235989),(1040,986391133604241540),(1042,396351403905458184),(1043,26575994909),(1057,29016618026728600356749336),(1059,7121294495048188510236),(1060,7084401007450525270044),(1070,833265447134036008),(1075,109962437927015),(1077,218256615219229),(1079,574459795051730762488013561893),(1083,15302230123),(1092,69826908110910),(1094,4353827965996116385811),(1105,1765480330611736622),(1106,6778363945),(1107,56631627194409),(1110,824256599686324326),(1111,571992890361061405),(1113,4095668131704727093292),(1116,1049448671051579432),(1125,8449581673792694001800),(1128,139652338999399),(1129,53330676506655),(1130,35737148063761),(1131,3468384250457521315862),(1132,4058752127206357917737),(1134,842273747377504358),(1136,463924643527991334),(1138,1807988108998335512592),(1139,884795),(1141,1941626),(1142,3911115109376611991556),(1143,3691421716),(1144,3959857188),(1145,35738289102901),(1148,486445391383207977),(1149,75566940623001157109244051),(1151,53330676531229),(1152,8449437547608025669768),(1153,53330676531225),(1154,7181475932),(1155,3959857172),(1156,125347882745897),(1157,1099004214770999398),(1159,1044961022799421613),(1160,463904850171019305),(1162,100067035111527),(1163,55529297059885),(1164,1067482316921069746),(1165,29140413947945),(1166,436900846807285789),(1167,106114550341785),(1168,71333523232275341860118673),(1169,1941725),(1170,4058752127205888016406),(1171,824247802519543940),(1176,73753035317191153793925252),(1177,117661167190105),(1179,35667370430758769427669033),(1180,1004372544080232558),(1181,35737349365785),(1182,15301861421),(1183,9408839397670125191322),(1184,77077581113938311294255257),(1185,3911115109377417396240),(1186,69825297080375),(1187,122606016749714),(1188,9445804950007913652393),(1190,56631627382820),(1191,108312969625746),(1192,69218419556783805007446152),(1195,15089675361768039424004),(1196,11073445941),(1197,40878466949001495932560044426695204946),(1198,1031427681110368419),(1199,9002857885867424686243),(1200,30240126902313),(1201,8560158545546373832840),(1202,101167352037526),(1203,869295345141883030),(1204,240180014621494573192085487634),(1205,34088551882790),(1206,2804197858471418601501),(1207,30240126828564),(1208,9076626847213192241302),(1209,135802304028826),(1211,753723),(1212,6778478637),(1213,8523653165),(1214,7969961829224621981798),(1215,1148520721598988442),(1216,119310501748832),(1217,19647000130797662296588317),(1218,1148519072331612310),(1219,8560118012050081652872),(1221,9003074085041038983270),(1223,12550824068),(1224,1031425481348817032),(1225,8707705475438841536675),(1226,6789226070776260771984),(1227,8560118009301034098824),(1228,6778748973),(1229,6899911046515867852950),(1231,572024229395619902),(1232,69822948237350),(1233,10469982305),(1234,9371810715761507786807),(1236,9003042532902391062676),(1237,1126002723327942810),(1239,1062977070777671843),(1240,8191322758109136601190),(1242,218256615178269),(1243,62870636635070970534658181),(1244,753715),(1245,69822948237334),(1246,8818588603513530818696),(1248,2056284),(1249,69825297104947),(1250,2150192940044241323002223600615428),(1251,499958389490360388),(1252,1040492),(1253,77078097870493995442331826),(1255,25993897523213369436422148),(1256,59380540940324),(1257,7933045818130055766118),(1258,12953460894),(1259,9445602261634255102048),(1260,1148542162075721830),(1262,11879653534),(1263,69823350890544),(1264,8117405145530139918377),(1265,824254399589310608),(1266,1108014716520284262),(1267,572024230268117079),(1268,77378373745326615963164823),(1269,8449437548707738624102),(1270,9002880405515030405284),(1271,1153027618821578897),(1272,131403183644834),(1273,1126003273486491802),(1274,981870491076845714),(1276,59380608049188),(1277,1031442525658071142),(1278,7932928714643804045465),(1279,531454995149824019),(1280,32439150157865),(1281,73753035317191153861034117),(1282,328785314464317460),(1283,128655344099495),(1284,531457195314110505),(1285,71334187369106840803901597),(1286,3837138964855463813125),(1287,1107986675685204131),(1289,9003074083387744747622),(1290,10469777467),(1291,968376736504160409),(1292,3246955742287815188500),(1295,7969961829224420925593),(1296,35738288889881),(1297,1099008066819752038),(1299,8449455562006669402260),(1301,53330676416541),(1302,1955584570788981940228),(1304,35737148137504),(1305,531485236082286662),(1307,106114751766686),(1308,463926292795432998),(1310,3914970574274283236284032768344105),(1311,16624427273292065200537604),(1312,3691421732),(1313,3800475185030400983044),(1314,1130504673822130342),(1317,30240126844950),(1318,55529297059881),(1321,32439150026777),(1322,869294245496037524),(1323,8188076061),(1324,6510043165),(1325,109958075703367),(1326,7379161551928392605718),(1328,905329639316308121),(1329,2804229396312455528452),(1330,1148548758742868064),(1332,134701919838310),(1333,66497856896837421186056339),(1334,9224218816401341014189),(1336,6174449684),(1337,1153027619828342944),(1338,140203102093414),(1339,1040476),(1340,436899745752227865),(1342,53329871011869),(1343,9408884436961980653670),(1344,986394433817075869),(1345,1153027618821636249),(1346,8560284664479895593158),(1348,121508988199065),(1349,9076626847213796319401),(1350,9076622340864785719440),(1351,1810559),(1352,8043699253827991871635),(1353,55529028624425),(1354,1153052361860161737),(1357,9445881498006969516134),(1360,463904850171043881),(1363,292180448849484069200078495783),(1364,38083524784860919274651664),(1366,69826370822199),(1367,8560307181928007909478),(1369,75565944246598154432299140),(1371,1153027620029702304),(1372,38387305910397901178519568),(1373,1044961020786090148),(1375,9445764404414980137129),(1376,1058449279075934381),(1377,1058448728716058781),(1378,1058448729051603101),(1379,572010482547138585),(1380,77076990962255236231798880),(1381,1810554),(1382,8154384221869138354346),(1386,5719941592802364574673127533150226),(1387,11879686302),(1389,1108003718182658195),(1390,8523710556),(1391,486445941139071012),(1392,9002857885317668905129),(1395,1148555360443678815),(1397,6789181034780523896965),(1398,8781442908838841098342),(1399,4353823444802960932889),(1400,7121289989798959063200),(1401,1148553160883421371),(1402,1148548761762881719),(1404,8781695138458540515430),(1407,218256615301124),(1409,9003074083391234547875),(1411,534855084482621865781197496375),(1412,109961364119641),(1414,1103485275349598362),(1415,33249297426088779860983830),(1418,3837170490052855488520),(1420,14757827656764711682078),(1421,35738289020969),(1423,38385571736290644273176597),(1424,999917878961684551),(1427,3837107435809445978117),(1428,140199075274854),(1429,3579064689608527872017),(1432,463926291654434857),(1433,3763460089245669244944),(1434,89620667891861),(1435,4990022472863264961691461588516872),(1437,486445391383273513),(1438,1783495275789672464),(1439,29140078370836),(1440,12282388612),(1441,1783484832576913453),(1444,9003074083390160969830),(1445,572022027821768727),(1446,1842025578270933025),(1447,609136625364445089288950341687),(1448,572022030372134943),(1449,28713242729567838944813060),(1450,572024230804463647),(1452,75566940623001156840734867),(1453,21103969179243074555277377280701726750),(1454,35738087710761),(1457,797194311400996900),(1458,3837233542096906035205),(1459,9003074083389892231270),(1460,572022030170857531),(1461,9002880406064719110292),(1462,807172572763133256171920867363),(1463,3837251552646923583513),(1464,571992890763747369),(1465,468400752277372933),(1467,396351403905458196),(1468,1071984266945257574),(1469,9002880406064719110308),(1472,53330676416537),(1473,1153027620096704561),(1477,837757501822681129),(1479,3911101602428839280644),(1480,69823350825001),(1481,1107991623487627430),(1482,531457195313979417),(1484,3800452665933491224649),(1485,3837377657284981891077),(1487,7121267469050499432550),(1488,125906228920364),(1489,1783461189653897241),(1492,17281079596588255268336518619606491154),(1494,9224358427989453938845),(1495,166077403320548737723493462577566722703394),(1496,31433584114150981452881941),(1497,1153027620096778400),(1498,89070979195029),(1499,179777265418316),(1500,2109588495269298967992738181750792),(1501,13422501913),(1502,31435318265738591692202009),(1504,35736879570961),(1505,1107988325019869334),(1506,3246847647099859902472),(1507,14905257468874591666192),(1508,9076766468696171503718),(1509,3246919708542524096529),(1510,463906499706937385),(1511,128654404575399),(1512,77379369959587935748825184),(1515,292185285143085369019565654038),(1516,69825834000446),(1517,1126003273486409891),(1518,454892702778204165),(1519,8707854107422362206348),(1520,3173164278886158188548),(1521,7969862727489610219665),(1522,53330676473887),(1523,31435318297265438351237145),(1524,1031433178601300070),(1526,1107986125795172515),(1527,74357940975877835846017202),(1529,35667370430758769427931209),(1530,3579091739247529959453),(1532,4685909891718998056985),(1533,572022031244836955),(1534,8449509609050152968294),(1535,67103352950386161659338793),(1537,4686026979260921790480),(1538,14647169698224553762867),(1539,1153061709118423142),(1541,1067461420562292834),(1543,9002853382267797217433),(1544,1783461189653897245),(1546,38387305887873854989656080),(1548,8818295833249102749794),(1549,6778429469),(1550,129205167038566),(1551,486445941139087396),(1552,16019964363487499526471684),(1554,85772107948053),(1555,29139474292761),(1556,57181383196717),(1558,53330676359185),(1559,8707894637617837539461),(1560,32040113293503725050454064),(1561,7121267467952061620326),(1562,217711490449505),(1563,745501),(1564,794715),(1565,4990047234988153631631546293608501),(1566,3247018808627530489881),(1568,12148170884),(1570,633899053149431891902145765549),(1571,9999671349),(1572,67401968339036117913903126),(1573,29318849486141356111101968),(1574,876589),(1575,571991241227755547),(1576,29140413898787),(1579,140754603163750),(1580,1153061708849963223),(1581,13423386765),(1582,9445881513402212671661),(1583,69218936178212807294337126),(1584,106114550341789),(1586,7564011842069960360093),(1587,1108014716520022118),(1590,91882088771732427979923472),(1591,1787984580960362514),(1592,468429891147571236),(1593,9113754549483296104617),(1595,8449455562006669369497),(1596,9408942960117233688678),(1597,2211045120615058174746155374755844),(1598,4353900032388126613551),(1599,77380661123569110362497126),(1600,7969822189595405746312),(1602,99516675170332),(1603,7248191524),(1604,55528894341161),(1605,6778429485),(1606,55528894267421),(1607,53329870954521),(1608,55529028624429),(1609,876645),(1610,454892702174224403),(1611,8523620381),(1612,83566440718357),(1613,6936800029964013740180),(1616,77380661420849020255191184),(1618,7416419876731041906841),(1619,9076626847213796188307),(1620,9076626847213527654544),(1625,70126146975193350909665413),(1626,8449514110450958409861),(1627,572024229798092847),(1628,1148518522441375891),(1629,14646953510047129419780),(1630,3800358068347996520473),(1631,8449545644995675234437),(1632,70124486732196270763475077),(1633,463922444504809545),(1634,77076917049169904617586839),(1635,9002839869818506813587),(1636,1153061708312830135),(1637,69826908110942),(1639,32040260867454665727688722),(1640,31435650374687562141933576),(1641,217711490408545),(1643,3579091737048036671505),(1645,9076870068531105128550),(1646,29319771881897334705340461),(1647,9076640358562769789097),(1648,70125077104573321095487640),(1649,6789226075724600008856),(1650,842274297670320230),(1651,1112518865903722660),(1652,4501537032623471943730),(1653,3800421132487614603289),(1654,4021804581567745728538),(1655,8449455562006669271173),(1656,94019519832167),(1657,14610258191279034998814),(1658,14610258191279907536926),(1659,9408668240540568248489),(1661,9224214307853240082586),(1662,463901001746030614),(1663,9076667379610442473622),(1664,1787958191875989522),(1666,6778789965),(1668,10201342041),(1669,986391685037965469),(1672,224304331923501),(1673,3579064689608527888401),(1674,572024230804963375),(1675,71333560125763489614766213),(1676,1153027620029792413),(1677,1941631),(1680,1148524020133863577),(1681,77681601346929351758094377),(1683,572022030372397118),(1684,9002857887516893552788),(1685,130307497607341),(1686,102266795630628),(1687,619044375517414483156268286055),(1688,33551602663467881345884206),(1689,15301681193),(1690,15302197353),(1691,3320756242576816054302),(1692,4353679326865300561939),(1694,1067481769849749549),(1696,292185285143130405016711774231),(1697,56631627194404),(1699,463904850170945558),(1700,4685869347227119624217),(1701,1031427131153162388),(1702,2474746157535036035953698183356444),(1703,436884901942714397),(1704,968375087236792473),(1706,9002835366218879410324),(1709,100067035119783),(1712,7121289989798958964889),(1714,7248388125),(1717,8560226105037402456160),(1718,32947139699608022897991717),(1721,436900846807654432),(1722,8560230603689764896913),(1723,1044961021390069893),(1724,3556974611),(1725,3579091737044815364113),(1728,7099155351487940967603626408411166),(1729,3557105699),(1730,14362271847),(1731,140754602909798),(1734,549471593689333786),(1737,8449455557607280443525),(1738,824251650810232934),(1739,1148543812550574166),(1740,35667370430758769427734575),(1741,75566940623002805772632227),(1742,118209782390937),(1743,31435502800738821360656454),(1744,140754602025055),(1745,262472608100382515612715655198),(1747,38387896309796549945917471),(1749,534855083523274103454310801556),(1751,968380035307593881),(1753,1148521271623131283),(1754,140203706245335),(1755,9445795942808658911377),(1756,10470023265),(1761,328789163828871193),(1764,257520848017082000808675057681),(1765,55616823408919120069165201),(1766,1026922973514604573),(1767,968374536541249594),(1768,1031427131153162397),(1769,1031427131354554541),(1770,1765446791144415257),(1771,9408663734191557648528),(1772,61964385046268110909448325),(1773,815246651652546713),(1777,35736275525641),(1779,14499672300780288917508),(1780,35736879603729),(1781,1787984580960264210),(1783,1148520721666203798),(1786,73752924434039987212853395),(1787,224308560142381),(1788,15906676954),(1790,53330676260889),(1791,9003042532902390931589),(1793,477900472504128582490527006856),(1794,4353850486194484994118),(1796,4353854989794112364566),(1798,15905841244),(1799,74357940935341590908985522),(1800,224307687669805),(1801,572009935274352668),(1809,102266795630643),(1810,7121289988699447337113),(1811,1153061708312600672),(1812,7248552027),(1813,73751411787513495148503173),(1814,70126146975197199670255779),(1815,7121285486199331594393),(1816,217710416633932),(1818,269902968419188923580549472274),(1820,30240126771225),(1821,70125113998057619821199513),(1822,1126003273486491818),(1823,73753182891143743201976453),(1824,314472435688507690836031741973),(1826,454916342882410524),(1828,468396903785332753),(1830,633883637721706632420661657752),(1831,9445791439210440949862),(1832,59377185038377),(1833,7248551965),(1834,9445602263284059578521),(1835,2109608302914316656910355944144920),(1836,828762947891486873),(1837,58337460022481032725184665),(1838,7121267468501817540761),(1839,65288783422205408773849233),(1840,1071965574308085862),(1841,75566866754951270469378150),(1842,837753101762240545),(1843,1648386740300103743),(1844,106115154387046),(1846,1148520721666203814),(1847,7121267469051036377190),(1849,5167751197),(1851,531478637602889783),(1852,73752924623202166678782085),(1853,9076816006643677257830),(1855,69825834000439),(1858,9408681751889541537939),(1859,9408681751338846199955),(1860,1148520720927793299),(1863,55528894308381),(1865,468429891416006692),(1866,572010483352477741),(1869,1523804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2449577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ce01980491109 0x40c09bc6d5118d 0x4cc43986871002 0x221404f807b0176) (w 0xf9203dc84d0066 0xd741b587ab015e 0x27e0198885113e 0x1d4c7228c930025)) (q (w 0x2214430807b1186 0x390446340af8066 0x5c117809f015e 0x17641c288f1122e) (w 0xdac430807b1186 0xcc442889f06ba 0x1f34160407b8132 0x151c33e8d8d102a))) (q (q (w 0x239c25a87e3093a 0x2934113873312ee 0xe145ae88f11236 0x227c1ae809900f6) (w 0xee203dc033110a 0x18cc5f940998b3a 0x130c49e8872813f 0x22543ad868f0172)) (q (w 0x7c4208886111e6 0xcc442843106d6 0x31fc33940af8e66 0x276414183c50dfe) (w 0x276437b879a8173 0x1dc205dc71d10c2 0x129a04cc1770132 0x26439e810389ba)))) (q (q (q (w 0x21cc3b8859518ae 0x45c44a80bb1402 0x221405788c70d3e 0x190448440998066) (w 0xcc44280e90286 0x293446140af8e3a 0xd743b880af0d0e 0x2be34f8033110a)) (q (w 0x221405c88610742 0x45c44240b98066 0x85443040bb8066 0x12443980af02ee) (w 0x225405c883b1b0e 0x4dc01988850176 0x1ec01988850132 0x2a4c44a407b913e))) (q (q (w 0x29aa04cc033110a 0xf2c6fa40af87f6 0x641c440b98e0a 0x58404240bb8036) (w 0x3a608380db1b96 0x37fc15a833f0521 0xf2c003804b1966 0x17d2099c2590e0a)) (q (w 0x200c45141378cf2 0x5863be85c88287 0x4563938a8b0229 0x5ce32d8659013d) (w 0x38d20bac0571179 0x19dc3388c370f16 0x12c46678a62830f 0xe142fa8751019a))))) (q (q (q (q (w 0x1b6c36b872f0e62 0x8ec59341a58e96 0xd2403282fc8363 0xfac0b48084836b) (w 0x9ac3c241cb86fa 0xd946f383a501e2 0x28fc3f78b6c81e3 0x7c607c80f50f1e)) (q (w 0x7d611b80d312dd 0x33920ffc37316b1 0x38c2100c3c10506 0x19c41c18c71180a) (w 0x1e3458c4215990e 0x87620b88f28433 0x1d2a11dc77d13ad 0x34c424542578cb2))) (q (q (w 0x11c43f7881684db 0x1d7c36c87350a06 0xa162c2851d133e 0x9b214bc0910b6d) (w 0x188c3158285011a 0x16dc134868f08d6 0x1b64281860f09a6 0x3f44e183a50622)) (q (w 0x1cdc3af873511ae 0x1614387851d133e 0x1040008276811b 0x1f24258848b006e) (w 0x1f438d8c030f2a 0x18ac2db808d0f3e 0x11ac307862309a6 0xe9428182690622)))) (q (q (q (w 0x1b6439b87350d1e 0x1d7c4e180fd01f6 0x147438788d7133e 0x279a000cbf90b0a) (w 0x1d5201bc6d70c1a 0xdc28140419a82 0xea2046c5850dba 0xe7428240418082)) (q (w 0x192443240fb8dc2 0x1a5432c85f70c82 0x2c543c240fd8c56 0x8ce14c83350466) (w 0x17fa136c6590d29 0xa5c2dc42858bca 0xa6612d8e78852f 0x18d404680fb0081))) (q (q (w 0x161428e870f04e2 0x3e40ed42b58002 0x135c23885bd0e26 0x250c3ff87f10d22) (w 0xb062c2879f0f26 0x250a166c33d123d 0x76c26880f91c12 0x16e414b85b70cb2)) (q (w 0x161428e870f15ba 0x42138429082e 0xbb6423889a85cf 0xbb617683f31091) (w 0xbc62c2870f1995 0x22aa17dc3510895 0x9ba180c001082e 0x16d4277848b0032)))))) (q (q (q (q (q (w 0x4bc6bd85050752 0x18fc01f80f9025a 0x10a4430883b05ce 0x14742c2800101f6) (w 0xf241e380198e1e 0x21ca096c30105e2 0xaac46187d9057a 0x227c026863f056a)) (q (w 0x15942b588610032 0xbb421382e70ac6 0xbc40008421082e 0x2974534426f825a) (w 0x318441d805b01f2 0x147413782fb03de 0x105c176847d0b0a 0x4b418080010842))) (q (q (w 0x10202dcc97109a 0x2ccc046860b0c1e 0x161407d84270852 0x135c2578adc8083) (w 0x1e7c3ff85b700b6 0x16144428427052e 0x15b400084290a3a 0x35ec0208508811b)) (q (w 0x200a096c58501f2 0x183c23887ed04ae 0x2edc23842578752 0x13fc37180370cbe) (w 0xa5c2b5856504ae 0x1cb4442805b0082 0x1474665800101f6 0x20ea01bc70f0b0a)))) (q (q (q (w 0x332c09688ab0792 0x221402d851d0e1e 0x16e2c28001082e 0x38941f5816313a9) (w 0xdbc60788ab0dce 0x3ee176884d113e 0x20ec07c80370e25 0x105c28e805b01f6)) (q (w 0x23444280010842 0x16046b982c0806f 0x105c2c2804103b6 0x3f2020c4270852) (w 0xa4c31182770412 0x11ac30787c91046 0x1f400c82690dba 0x4b452585050a12))) (q (q (w 0x1a3c41d80f91af6 0x10a42c28ccb192e 0x1c3c28e8001084e 0x20440c74019806e) (w 0x127c5c78cc280b7 0x8f41158385189a 0x16c4398c911482 0x213444f83f703de)) (q (w 0x158c2b585651156 0x4210841705ce 0x332c396801906b6 0xdc64b870f0b0a) (w 0x3ee1e682fa811b 0x290411880fd90c2 0x7bc2b1805b10e6 0x213444f829707ee))))) (q (q (q (q (w 0x325c04680411156 0x108420b85851996 0xdc387851d0002 0x16e2000c019023a) (w 0xf200cc29703b6 0x117a020c11d1ba6 0x2eca046c74b0966 0x1e24608412d8efa)) (q (w 0x17b413e8aae831f 0x95e1348a4a8413 0x260a0c3c1870349 0xc9c3c741a59822) (w 0x1e2467a826f865e 0x9de47888d30456 0x3234120822f030d 0x7ec0f48084830f))) (q (q (w 0x313411e88ec83d3 0x137c61a427d8712 0x15ac3a58671042a 0x30ca10ac74d0c72) (w 0x12c00542b5876e 0x285215ec37906ee 0xb063bd889f176a 0xb045da8db9118d)) (q (w 0xf1411d837506ee 0x4e41d684530292 0xf1415e8351055e 0x110c29b823a857b) (w 0x329415e83c51aa2 0x3ea160c3c50886 0x384209ec2c1027a 0x9d447385410f96)))) (q (q (q (w 0x21ec5eb874d0a12 0x88445482c50e66 0x11b4290820704f2 0xa4c46688bd0016) (w 0x1df2160c2ff11a2 0xad41e282e7818a 0x21c44bd88b885db 0xbb40058221058a)) (q (w 0x42c04282c10526 0x1bc44b280ef020e 0x12c0288dd7151a 0xac431582af00ae) (w 0xaf41e289fd1cba 0x2322176c39b056a 0xb1443a897b0c9e 0xb04176800b0442))) (q (q (w 0x3bc083810b010a 0x375c54689650de2 0x18ac02b804b00a2 0x397415889fd055e) (w 0xaf415a83c50736 0x2f8c4f1814c8583 0x26da162c91f078a 0x2c15c80230d7e)) (q (w 0x42c09a8773010a 0x247c13d83c5020e 0x4f4160827f058a 0x14408a88be85db) (w 0xaf41e282ed02a2 0x4f4160827f123e 0xbb417382b485db 0x54402b88b5078a))))))) (q (q (q (q (q (q (w 0xb0413f891f078a 0x329445a42e7827a 0xb9c1e2810b0ee6 0x11b42908bd685e3) (w 0x1dcc15c862b05e2 0xb9c077810b026a 0xb1413483c505da 0x1c2c09e82c104fe)) (q (w 0x1c2c5eb4135856a 0xb9e290846d0c66 0xb9c0778985118d 0xb0413482bd078a) (w 0x542176c135056a 0x5461e2898502ea 0xf1408587731949 0x247c09a82ed02a2))) (q (q (w 0x4f4160827f057a 0x4520a8c2ed116a 0x5d61e2810f1cbe 0x4d40a887791199) (w 0xb0413f891f02ea 0x4e209ac2bd027a 0xf145394139859a 0x184a09ac1350272)) (q (w 0xa9c4b241398dae 0x380a09ec135078a 0x41c4b24151878a 0x34840614175878a) (w 0x91412488731186 0x8ea061c1350016 0x43c46388bf018a 0x30c01481511a42)))) (q (q (q (w 0xad41e288b502ea 0x194c09a82a9055a 0x84c72d89968187 0x14da0bac135078a) (w 0x26dc4f785c7092e 0x43c3b9808508f6 0x940a882c50216 0x4d415a802d0052)) (q (w 0x960618963123e 0x261411d8c97118d 0x259409a82a5078a 0x41c0a880db109a) (w 0x5d4012800b06f2 0x2a012c3c50186 0x9409e8107003e 0x15c4463401f826a))) (q (q (w 0x39640428cf71186 0x85c1228249054e 0x9409a8051003e 0x39644ee401f878a) (w 0x961e2827b1c5a 0x3302016c6331169 0xc440a240c38096 0x4f62988ac8826b)) (q (w 0x4f40a8ca59113d 0xf1445f810f1bde 0x1b546e7413d88f2 0x28c65f4175918e) (w 0x28b41c140a3996a 0x85e00f88aa8427 0x35c426813d02e9 0x2b6c4b8800b110a))))) (q (q (q (q (w 0xf144b2827f0e4e 0x22fc0878d951b3a 0xa644614175842e 0x354437686ff1682) (w 0x5d60ba88bf078a 0x231c06b813d1099 0x1c9c56d89710016 0x14cc08e803d04fe)) (q (w 0x17bc30a846b143e 0x17644b28269042e 0x43c6ca862d0e16 0xf146a8870102ea) (w 0x7ec4ca40d7917e 0x2d04289801d0b36 0x354438080d70a62 0x22fc393810f078a))) (q (q (w 0x15c4c08158803b 0x1c043798a8c81af 0x259414089e2821f 0x13ec1e28dd70dfe) (w 0x4f61418725003a 0x10d20acc7050079 0xd1c6524175861e 0x35e32980d683f7)) (q (w 0x114c22681f70811 0x9266718972842f 0x9ee3be828f08a5 0xae2140ccc51bdd) (w 0x3e427842a78ca2 0x17ac5f740b5816a 0xab60898c568553 0x29dc24d8b91033d)))) (q (q (q (w 0xad608984fc833f 0x2aba104c64b0411 0xaf614385ed0c8e 0x27a160c3751159) (w 0x314209aca39026a 0xb166bc814506be 0x184430a831104e9 0xc4c1838434859b)) (q (w 0xbc60898a9a85db 0x1a5a17dc7410559 0x31f40ba430185da 0x366a0bac5d90c26) (w 0x1df4400430786ee 0xc2e0f589d48613 0x1132186c9e90899 0xc2e3be844f0616))) (q (q (w 0x114218ac63f16dd 0x18d449b431793aa 0xc8c15043198e1e 0xcd61b38d38863b) (w 0xcee0088017053d 0xcf639787310fed 0x330a19fcb1f11e1 0x3bc31343498afe)) (q (w 0x15c153434d8292 0x16240d642a78796 0x8421b3c0f5189e 0x1e3c3e7878518de) (w 0x292c4b581a70f42 0x198405b421186b6 0xdc63a082b4816f 0x137c2f88ce90fed)))))) (q (q (q (q (q (w 0x19c433b838314ee 0x169a1c5c72d1392 0x1fca0dbc55b036e 0x394c2df872f095e) (w 0x39240f8438d94ae 0xd9418982290752 0x11bc3f680f10f0a 0x9c43188b3113fe)) (q (w 0x26ea078c63b0e1e 0x10a41b341f18f4e 0xdec16a41c38386 0x1ce45a742298e86) (w 0x21f401b888685ab 0x153411e8786806f 0x1d745a883830162 0xdac4dd83dd057e))) (q (q (w 0x2252058c73906b6 0x1d215fc8bf0002 0x8f41c1407583ca 0x2d0c3a581dd0db6) (w 0x1c8438f889683cb 0xe46187827486cf 0x4da1cac3131b31 0x164a09bc5d90c72)) (q (w 0x13bc03e85070352 0xc4416681450f92 0x6a6385846d0c22 0x25ec71488770285) (w 0xb3616e85ef0cf2 0xe760e281d90f41 0xb321d0c5410b79 0x2fea166c13708b2)))) (q (q (q (w 0x15142db43a38b06 0xd9413a43a58a96 0x150c2db420f841e 0x1cbc40143658a92) (w 0x313440143a5874a 0x116c10786e306ca 0xe94240863d0c26 0x1164166861108fe)) (q (w 0x1c2c31c85d9026e 0xe842df420f8a4e 0xd940e28cf286cb 0x1f1c3e58c4d0ffa) (w 0x184423f8459041e 0x149c09b85d9059a 0x9d20e2c70b0c72 0x19e44fc8cdd045a))) (q (q (w 0x7143e2839d06ca 0x184c23f84810c7a 0x1c2c29382cd0c22 0x4dc22c85d90c72) (w 0x17641ca8434826f 0x1c2c31c8137064e 0x2de05b8802826f 0x166428786f90569)) (q (w 0x1aa20e2c5310e3e 0x3dc4a1420f85ba 0x11b45cc850909da 0x1224048812e81ef) (w 0xcc422f40918076 0x9d65298dcc845b 0x1ff2166c3f50849 0x2fd2031c0630f3a))))) (q (q (q (q (w 0xfd443943278ada 0xd2e1a588728663 0x21ca1cece3f10e5 0xa5c3d043a19576) (w 0x15ac16143a59a2a 0xb0e61c819719ba 0x2d5433d85411a6d 0xc844ef8a77086e)) (q (w 0x1c3c20b872d1392 0x1b6455388e0874f 0x11b4290870f0dae 0x38446b287fc876f) (w 0x31344218793186e 0x1d821e9c435065e 0x27ac1d843d98b0e 0x4e21edc7250506))) (q (q (w 0x265c14841398e16 0x35d4040809d07bb 0x27636684bd09d2 0x10a1efc25510e5) (w 0xb8c172800f096e 0x1cc40508c30801f 0x21ca021cc4d1bee 0x93443940a1921e)) (q (w 0xb8e2708bd0849b 0x174a172c3550d91 0x26046b582e30a9e 0x290444243e589c2) (w 0x313c0ce81ac87eb 0x3662c4842901b2 0x1ccc4738c3903e1 0x29da0cec42106c6)))) (q (q (q (w 0x38ea0cec19d0ad6 0x31ca0d6c65104aa 0x1c2c51941f18c9e 0x10764c7870284ab) (w 0x1fe2212c68710e5 0x1c240cf443d8a82 0x1b220cfc6710cee 0x239221fc35309ce)) (q (w 0x32dc0df808f033e 0x277c3ad84371166 0x1cb438484171cfe 0x2f620cfc5691392) (w 0x10663968cb70832 0x3a546fb8b4d0875 0x332a220c4190e5a 0x7642d98c150cb2))) (q (q (w 0x15ac38484350876 0x98c3218a0283b3 0x97e12f88728887 0x301a22cc64715f1) (w 0x7e2234c1130b32 0x15ac3f141f98d0a 0x2140328d9288e3 0x1d041f5816b1042)) (q (w 0x13843238d6a82d7 0x1d6c1348e7a88e7 0x24e45ff447f9342 0x1df422844858e5a) (w 0x40619a81008913 0xcec24bc3350f55 0xcec2f087aa8937 0x33f41c280a90632)))))))) (q (q (q (q (q (q (q (w 0x127e1ad82710c6a 0xcec5dc8305147d 0x2f82090c121023e 0x230a251ccbd16e6) (w 0x1f45e344af8c62 0x1e443f5808c8967 0x24c50c848b0676 0x2862046c03f011e)) (q (w 0x23409084b30866 0x3d41388635064a 0xcec5e2408d860a 0x1fc43c28793006a) (w 0x3d4046846f0fda 0x18d413884a3060a 0x13843268498806b 0x21c02c851b1776))) (q (q (w 0x1fc43c28793001a 0xd4296846f0fda 0x178423584a3060a 0x185c46c80f50dae) (w 0x1c3c4ff89250632 0x17bc13886350526 0xd202cc83b095e 0x236436b84af0bde)) (q (w 0x185c4ff83190bc2 0x1c3c0c280590a56 0x9c431a89251076 0x30b425a8942806b) (w 0x104c3a58c390e9a 0x1b5c1388925034e 0x236402cc3190bbe 0x88c5b1408d8c6a)))) (q (q (q (w 0x3d620085dd1c4a 0x295c24f88511116 0xd408e808d1162 0xc6436b82710c62) (w 0x174442408d8c6a 0x23604680351156 0x22ac42684011109 0xc6436b808d14ae)) (q (w 0xcd46808c34811b 0x1c3c04688ef0706 0x177c36b86df04e2 0xc418e408d8632) (w 0x6166c085bc8243 0x18d446c80590119 0x23631a88d880b3 0x185a18ec0331109))) (q (q (w 0x484367432588da 0x2604270864d0932 0x25844398687116a 0x9c41928059006a) (w 0x231a090c70f0c6a 0x185c36b85010eb2 0x1c3c0898cfd0632 0xc9602c82710c6a)) (q (w 0x176419281211185 0x193436741218632 0x8dc080432589c2 0x17841ad838311de) (w 0x474138870f0632 0x11ec09080350203 0xcee3be80328243 0x10ce090888500b2))))) (q (q (q (q (w 0x231a090c1211109 0x22ac089808d082e 0x48421980590066 0x48427d81008243) (w 0xdc44474101806a 0x2345e6841710fe 0xdc608080590242 0x1212219c0590ef9)) (q (w 0x16409085310e1e 0x12ec2534485806a 0x173c2e9873d0e7e 0x1214447859909fa) (w 0x7f408081210a62 0x2204219803500b2 0x2692080c10106e2 0x14c45ff43718816))) (q (q (w 0x14c42cc8bfe8867 0x121601a80590242 0xd402c84330241 0x105c3a788aa8243) (w 0x1c1444f88c71186 0xc6436b8759119e 0x23408080350e1e 0x4842bf84850c62)) (q (w 0xd44d088c6806b 0x213a01ac271090a 0x1992046c82d01f2 0x167451b808d0806) (w 0x2363bd87710b32 0x1d3432c856f0285 0x4063998c370e96 0x280422884011061)))) (q (q (q (w 0x234416887303ee 0x1dec3b8859d13aa 0xcb43bb4121906e 0x2344398c4d1752) (w 0x40409089ff1156 0x26845048bcd0d1e 0xd8c1d48911083e 0xd431a88c704e2)) (q (w 0x23638782711342 0x23c411b8227092d 0x3d44478121920e 0x28241b8810110aa) (w 0xc720a1c11d1342 0x47409088ab0ef6 0x18d404681430202 0x26845048bcd006a))) (q (q (w 0xd8c38782711222 0x2ee2080ca59011b 0x1f9a0a1c0390f62 0x198c56a4319979a) (w 0x1ddc3db849d0e76 0x107c1b181430f42 0xa7c3ed82328287 0x48c03e87a10542)) (q (w 0x15fc0a1812383aa 0x27fc29583190ee2 0x28245e680350d1e 0x244420f83a91342) (w 0x18d4138808d06c6 0xa82119c1010e1e 0x2260ed8089011e 0x48a0edc2331075)))))) (q (q (q (q (q (w 0x2da091c2710c6a 0x2034405856b016a 0x3e40c285bf06ca 0xe40498bb8816f) (w 0x16c43a486590eee 0x1ccc0918143016e 0x76c41f89ff0a56 0x28245e680350202)) (q (w 0x244420f83a91342 0x18d4138808d06c6 0x2f34455408d8e1e 0x3d40908884816f) (w 0x1c3c31a8271109a 0x23408080b7023a 0x231c0cf8a76811b 0x21cc155884d0226))) (q (q (w 0x3d61798872816f 0x406188831312d5 0x2c2090c2c710e5 0x8f44ab40b18842) (w 0xe0c4838d110456 0x50e25c898a8247 0x21ca091c35d0245 0xd7c13e41859326)) (q (w 0x19ec0ee833c833f 0xa84170874a83b7 0xe7a119c03f062a 0x24446a380ef1642) (w 0xa7e1ff887284fb 0x21ca163c40510e5 0x100c43942e187fa 0x946128887285e7)))) (q (q (q (w 0x21ca18cc34710e5 0x974439426184c2 0x92e125887284bb 0x21ca122c24510e5) (w 0xfe4439425384a6 0xd1e3448872865b 0x10221b2c68110e5 0xb74203437185ba)) (q (w 0xbf617e8872873f 0x21ca17ac2f510e5 0x1a443943f98d16 0x1be037887280d3) (w 0x21ca038c07110e5 0xbdc43942f985f2 0xb5e16e82d685ef 0x21ca16cc2dd05b1))) (q (q (w 0xb2c43943438686 0x1ae03588728597 0x21ca167c2cf10e5 0xbbc43942e985d2) (w 0xb26164887285df 0x21ca032c06510e5 0x2544439406780ce 0xffe4c3887287fb)) (q (w 0x21ca201c99110e5 0x282c439440594da 0x10265628872880f 0x21ca20fcac110e5) (w 0xb744f8443395ae 0xce619c8872890b 0x21ca24bc92110e5 0x204c4394499959a))))) (q (q (q (q (w 0x127e51b8872893b 0x21ca251ca9110e5 0xb745e744af8f7a 0x12fe6228872896f) (w 0x21ca262cc6510e5 0x2bac43944cb9356 0x134e5ed887289a3 0x21ca26bcd7710e5)) (q (w 0x352c43944e3944e 0x13b652a887289d3 0x21ca277c81110e5 0x1fd443944f19216) (w 0x13fe6c9887289eb 0x21ca282cdd310e5 0x345c43945079bb2 0x14466ed88728a1b))) (q (q (w 0x21ca289c53510e5 0x1a0c43945178efe 0x147e57088728a33 0x21ca29acc9b10e5) (w 0x34ac4394539957e 0x89611288728a8b 0x21ca1a2c34510e5 0x64c43942cd859a)) (q (w 0x151e67d88728327 0x21ca2a4cbfd10e5 0x3934439454b947a 0x154660e88728a9b) (w 0x21ca1d7c3af10e5 0x317443943ed87da 0x156e56188728ab3 0x21ca2b3c60110e5)))) (q (q (q (w 0xcdc43945719d12 0x161e5d68872866f 0x21ca2c4ce2b10e5 0x1ecc43945919caa) (w 0x166e53288728b27 0x21ca04bc09710e5 0x6d443940418082 0xbae1758872836b)) (q (w 0x21ca0afc15f10e5 0x5dc43945ad8bc6 0xee61dc887282ef 0x21ca02dc05b10e5) (w 0x374443942ab8556 0x7ee0fd88728b63 0x21ca10bc2dd042d 0x2adc43940c38186))) (q (q (w 0x6b60d6887285bb 0x21ca0f8c1f110e5 0x1b44005416b82d6 0x156a2dac6fd017a) (w 0x389c04245b786de 0x664378866d0592 0xd942cd86cb09ce 0x224a2dcc73d0d36)) (q (w 0x20cc1b3809f01ae 0x66c3fd86270d2e 0xccc47287d50382 0x1c841b587530526) (w 0x23cc42c419b811e 0x137403884cc8667 0x161c4dc84a70ac6 0x34b41c18457108a))))))) (q (q (q (q (q (q (w 0x8e42fc866f191a 0x66c19982951676 0x16e421a843718fa 0x1bbc37a85d90226) (w 0x324c38f847b0e42 0x66e645836b0c5a 0x58c1a38433080d 0xb842c38547094e)) (q (w 0x2904420885b0446 0xa5642c81870192 0x125c1f481630939 0x2eba199c2e10a8e) (w 0x18b41b5835b076e 0x212c42788450bb2 0x27146d08502876f 0x18b4290846d013e))) (q (q (w 0x306415844978bb2 0x35c32983cf0d9a 0x12761b5837f09c2 0xedc03a853b0ba5) (w 0x18b43b486a3030e 0x1c7c39081131926 0x16fe1a384a6899b 0x17063b886cb0b2a)) (q (w 0x1702266c113099a 0x15cc08245c18226 0x61c2e883b7020b 0x17043b486a303d2) (w 0x44c649862d099a 0x173a266c71f0e42 0xf3c0a384a70ae6 0xedc15882b300ea)))) (q (q (q (w 0x1acc309818704d2 0xdfc34787690d46 0x88c24e84cd09ba 0x8bc218871f08f6) (w 0x1c8404c82950632 0x324c0cd86f50dde 0x322c2ec81130b72 0x129a03ac36b0c5a)) (q (w 0x137403a87710b2a 0x88c117849d099a 0x66c38f847b0862 0x1c8404c82950632) (w 0x44c2dc86f50dde 0x1d6645862d0bb2 0xd7c056849714c5 0xe0c1b386770176))) (q (q (w 0x29044e8894d0712 0x44c1b58c9300ea 0x20945e087a880eb 0x12041628437025e) (w 0x5d412a86131baa 0x3a4c180852d013e 0x61c3c2881f0f56 0x2ec1af80ad15fe)) (q (w 0x29044a683890706 0x18b464985d91916 0xe44309409986d6 0x31b205dce67015b) (w 0x10d421b8c7d011e 0x1f5c40f87c50176 0xdac1b08aff0f0a 0x8bc12085d90c5a))))) (q (q (q (q (w 0x12c419e408f8472 0x17642fa87510e96 0xf7415b40bb8c5a 0x1a8c2d08084828f) (w 0x6643b6876f094e 0x66e130800a82eb 0x8ea0f3c1e7089d 0x7f424a829593aa)) (q (w 0x10e5a68042856f 0xb166698d050679 0x2252180c231184d 0xfb4228436786b6) (w 0x10941fb82310696 0x37ac16243918462 0x1024170817c876f 0xede6bc83b682fb))) (q (q (w 0x241c4bb847111cd 0xf3e1ae873311e2 0xec47243dd9872 0xc1450c813116ee) (w 0xfb609082f48077 0x193c1e08ce104f5 0x13741b4448186a2 0x25dc23888f086d3)) (q (w 0x11c61ae88e70e66 0x31340ee81db1869 0x9c40d841db83ca 0x1d2a078c63b01e2) (w 0xbb445987770e5e 0x30e453c858d185a 0x1cbc6b6838283bb 0x7963a689b90ea2)))) (q (q (q (w 0x349c2c18d150855 0xce41ba8e6e892b 0x12763768b0c892f 0x369c40187a30749) (w 0x1fdc57f836b0a56 0x8441398694899b 0x1f43c2842b1046 0xe8c18983a5052e)) (q (w 0x369c2668d270b06 0xb8a03ec36b0a56 0x399c48842118efa 0x1c8416d43a3806a) (w 0xe9618c880085b7 0x10ae350812115d9 0x368a0d6c3430359 0x109451144cd9872))) (q (q (w 0xd8409387aa8b07 0x246c51882a30022 0x466c18231167e 0x49e3df81c70f1d) (w 0x367a008c32b0021 0xa8e70287f9095a 0x128c19b806905f9 0x4840b68169010a)) (q (w 0x1a61be83e907d6 0x8dc24d8bc1147d 0x23cc67e8413044e 0x1c2c4778a4104e2) (w 0x2fc4fa41698c6a 0x134c1f584d502d6 0xdd43a08721080a 0xc842a088b2817f)))))) (q (q (q (q (q (w 0x5b64e4872d0eb6 0x3a4a11bcba31795 0x313422e436189be 0x10e40ed445d8962) (w 0x56c3c844399af2 0xb7c11e822b0ff2 0x56e47889771a22 0xb1224dc71f18b1)) (q (w 0x23c4399874b09be 0x1c241ae838a8947 0x1df414782dc895b 0x139c34f86cc89ab) (w 0x215a26fc62b0c5a 0x168621883cd10ba 0x21322dcc62d0d3d 0xcac02141f783ee))) (q (q (w 0x33b22e0ca31032e 0x34442645c38ade 0x25bc5d88a4a8b8f 0x2132113c22704d6) (w 0x443145c985e6 0x28840df83d28b97 0xbc20dfc197086e 0x124c0a442f189c2)) (q (w 0x19ec4e4414d829a 0x7344a143d3982a 0x30dc7398d36839b 0x6fe0df84150876) (w 0x124e170806b09fd 0x2252036c06d08c9 0x142c08d44658586 0x1d7a08dc1530292)))) (q (q (q (w 0x345434986d7072a 0x258443040198032 0x21820a9c8950293 0x1d5c55044ff9236) (w 0x6606c80590032 0x36aa06cc07b1155 0x242285c1e90a62 0x18e409a81a901e6)) (q (w 0x2212048c46d1472 0xb2433640f381a2 0x6a6231839c826b 0xb26090828f0a99) (w 0x4521cec421160d 0xcfc48341158782 0x1ce423f433f86b6 0x2ca23fc6f30dfa))) (q (q (w 0x1c1a059c8c70862 0x274c37584f31bf2 0x175e39284751792 0x383a2edc72d13cd) (w 0x1c45ef45dd86ea 0x1b2424686228bc7 0xb922f5c3410636 0xfcc0e542e589ca)) (q (w 0xb9433685eb05ae 0x329c14542d78d32 0x393c3648d2313aa 0x1d0c63389e5091a) (w 0x129c34c82d70dde 0x26bc4c5800b06e6 0x15f422180a10526 0x129a050c5e50e0a))))) (q (q (q (q (w 0x15f42bb80a10cfe 0x268a050c5e50e0a 0x22fc0008895008a 0x1cb418e86ad08b2) (w 0x22fa145c5e506fe 0xb5e1cd800118be 0x1c9402285dd0cd1 0x2c27b82d7112a)) (q (w 0x110c050828b135e 0xa4c382833b116a 0x179431f88c70c56 0x3582022c6351a66) (w 0x227a050c2f30696 0x14fc540828b879e 0xbce4638c97109a 0x195c25384610bc5))) (q (q (w 0x27242b1856b0fe6 0x2b1c2128c3914ee 0xf3e64b884d1076 0xdd47178355173d) (w 0xf3c0508a01113e 0x225464b884d05e6 0x286463829305ae 0xaf434785db117d)) (q (w 0x258419842bd96f2 0x227c02385cd07d2 0x20246ad821b0842 0x1c8c23a89fb1876) (w 0xaf444a8001117e 0xa4c44288b50142 0x18fc31588c70bca 0x114699863b0c6a)))) (q (q (q (w 0x1b84392895a8143 0x22fc4778385112a 0x146c2978c990afe 0x2a3c2ea82e30ba2) (w 0x1df427084730bca 0x1b844ad421b8e5a 0xe441e887250706 0xc2bf88bf1a32)) (q (w 0xb8c2e8851b0a5e 0x11cc2f282930baa 0x2134396877d09c2 0x213408288850436) (w 0x13843be8e4f0436 0x1140508885116a 0x231c31a863f0c56 0x11605988ab1a66))) (q (q (w 0x36da050c8eb1445 0xeec18540b389ca 0x6560ca884c820b 0x134a10dc2cb07dd) (w 0x342c42642bd8e82 0x39b425b897e85af 0x1a8c183828c85c7 0x251c0b78af50aba)) (q (w 0xec40858cf112fe 0x1d041ba8e850766 0x1bec52242f38e42 0x225423a8be8860f) (w 0x231a185c861117e 0x378c09743918b32 0x34c6f58c211746 0x8bc2c683850196))))))))) (q (q (q (q (q (q (q (q (w 0x189c209835b0706 0x44c03a8174879f 0x1d0404384c5055a 0xc14450878f05c2) (w 0x10ec21b8e451bd6 0xf3c07c811f10c6 0x32c2c683830446 0xd6c0b88a93070a)) (q (w 0x324c6a6874c80eb 0x22742c98892823f 0x44c17884df00ea 0x18b42dc859b08d2) (w 0x1fe425885f50c72 0x1cc44638c7b0ea2 0x47c39586d70e5a 0x5c4722838317ba))) (q (q (w 0xdac6498c8b1af2 0x166c08186ca80eb 0x40e38e869f0332 0x322c3a98113011e) (w 0x1d2c337835b1926 0x8dc59e408f8db6 0x23c46384190642 0x37ac121853f0a82)) (q (w 0x35e411c82410702 0x26e41af8c931916 0x273a047c6db0e96 0x22c749812f0122) (w 0x2e8c136843b0c5a 0x35e46f58c21103e 0xdac20c838901a6 0x2445e08c208123)))) (q (q (q (w 0x106419087590836 0xdac1c480d30e96 0x26408981028123 0x14fc2a08091118e) (w 0x23c1c480d10ff2 0x26e43a5866f0cee 0x1b6c36f835f06b6 0x171a047cc931916)) (q (w 0x1d6047838500ea 0x5142a0861316b5 0x1d6c53b87590836 0x231c3968419024a) (w 0xe9436481130d1e 0x8fc29283190ca6 0x138411782410472 0x19dc33780751776))) (q (q (w 0x17cc6bc85f10ce2 0x23e11c886106d6 0xe140658deb0175 0x1a52048c74b0db6) (w 0xab446340bb85da 0x2443a5872b0e5a 0xbc44634091876e 0x150421d87590646)) (q (w 0x1fdc094862d0176 0x3a4c4dc881f067a 0x35e46f583890706 0x24404786710cee) (w 0xedc03a852d1776 0x44c463407586d6 0xc9416d8432811f 0x129a048c1130e82))))) (q (q (q (q (w 0x11c37b84631566 0x97c2ff8519095e 0xcb4382864d135e 0x1b2430482f48177) (w 0x194c1288097083e 0x50421d88610646 0x158c155884d0392 0x129a04bc32d118e)) (q (w 0xaac2b985750b6e 0xf404b874c8207 0xdb427080bb1186 0x44c463872d110a) (w 0x5044304097863a 0x31c27485351186 0x25c45a8bbb0076 0x288421d8417112a))) (q (q (w 0xcb418e8113118e 0x2214081884d0392 0x2c58180b68077 0x138c1df80dd112a) (w 0xf40ac85890082 0x44c463803b1076 0x2214196836f063a 0x44c463872d11d6)) (q (w 0x17bc0b6403b863a 0x1d342088709007a 0x10d2020c89f0e72 0x10640e981c111ca) (w 0x10444f8411086e 0x158c020811d13c2 0x227c20887390e9a 0x2134170805a812f)))) (q (q (q (w 0x1f1c05682c080b7 0x218445986df06be 0x22bc61b817b1822 0x10643a5839b0bde) (w 0x227c21d872d0e9a 0x16c38484350822 0x6f4396874d0ac6 0x10d4208889f0876)) (q (w 0x2b62d9843c80b7 0x1cb43a681d91c25 0x2ee06b88b4816f 0xb0450b8cc308f6) (w 0x150c72b8861003a 0x12d405680b71872 0x104444f843b0e9a 0x20ec02d8675086a))) (q (q (w 0x732056c72d0e96 0x19d405680b7986e 0x12d420c883b00b6 0x10ec396874b0e9a) (w 0x213202dc4350836 0x14146078675016e 0x16c4428705077e 0x10ec208841b113e)) (q (w 0x12d420c883b086a 0x16e396874b0e9a 0x266c426810f01d1 0x41c61b8c39087e) (w 0x2c44f83d30d1e 0x32cc5b483210eb2 0xf143278ab91c5a 0x19d41978861003a)))))) (q (q (q (q (q (w 0x12d433784190656 0x1c24396874b0e9a 0x64c25340ad8646 0xb845da8d0b0a26) (w 0x2de1ba84ef0812 0x23940f880871519 0x15b401d88af10c2 0xdd420d80b7109a)) (q (w 0x16c056804102da 0x1064337874d0ac6 0x17bc39687090e96 0x16bc01d40419076) (w 0x227c47983a7063a 0x10444a80c9082e 0xa9a020c7530862 0x17a44d789310d7a))) (q (q (w 0x2e4382831d0016 0x288a02dc88504b2 0x16c0998cb30d7a 0xc7438283cb04b2) (w 0x1104201405b910a 0xb423d805701ae 0x741e284fb07b6 0x218402d821d112a)) (q (w 0x1043158753008a 0xe9c0b6402d9076 0x1cb4384874d082e 0x206401580ce8083) (w 0x10444a89a9077a 0x17fc3038ce70dfe 0x9643a5866f135e 0x4742f7872d0c9e)))) (q (q (q (w 0xae4428705005a 0xc742d7803b012d 0x2f9a01dc4310ea6 0x2a056c8b51776) (w 0x19344d78819015e 0x117c1fd80ad19de 0x213444f84d90fd2 0x283420d8b3d037a)) (q (w 0x2c6c518896d16e2 0x158c25a803b0656 0x22545e0874d06da 0x10643a580410cde) (w 0x16bc0158861008a 0x1d4c2188885063a 0xae01685ef0e5a 0x1f7c5d18b3d086d))) (q (q (w 0x49a020c4191782 0x101a022ca210382 0x2b61ba817d05c2 0x1f0c17b82cf0c11) (w 0xf7c18c85170d92 0x138446a864f084a 0x35242928bbb0616 0x104430875302e2)) (q (w 0xb40e980870056 0x2e627c802c815f 0x10941ef83190159 0x227c057884d0172) (w 0xac02088610822 0x74c21b8895005a 0x11421b40af805a 0x2cf2022c02d0056))))) (q (q (q (q (w 0xb40158045038e 0x239449d884c808b 0x109404b841b015a 0x2bc022831907be) (w 0x104430821d112a 0x1d3204bc02d0056 0x25c396870902da 0x17bc10e80af008a)) (q (w 0x2b444a40458056 0x1ec21283df0632 0x16bc07f8417109a 0x10c4022890314ae) (w 0x104430872d0ea6 0xae20c802d0056 0xf403a803b127a 0x14d2015c02b1186))) (q (q (w 0x22c4308131018e 0x30e468289431782 0x103444a8b811926 0x14ac0eb840f0816) (w 0x44c6fe884d058e 0x221418e802b118e 0x44c48188c300ea 0x1d418e802b118e)) (q (w 0x58c283402d9186 0x154c1f5800b0aee 0x1d041b782c71b66 0x227c01dc4ef0556) (w 0x44c6fe884d005a 0xc74442802b118e 0x2a016c8c300ea 0x1fc02884d1068a)))) (q (q (q (w 0xf14141813d076a 0x88c1fa403d8e3a 0xc6432482b907fe 0xac463803d112a) (w 0x31bc16282fa8083 0x231c0648a41113e 0xcb444f40458056 0x21341c78a5900eb)) (q (w 0x94428880dd0226 0x29c0228885063a 0xac463803d112a 0x1ec594800a80f7) (w 0xac46380410096 0xacc05482568083 0x2c025825311de 0xc643248b29008a))) (q (q (w 0xac463803d112a 0x230c02083cb110a 0x11203dc02d1076 0xf2c442807b014e) (w 0x231c01e88950082 0xb441d88c30056 0x1060c3884c807b 0x231c08b889f0ae2)) (q (w 0x353c03a40458056 0x374089884d071e 0xc741e582510a22 0xac4638045110a) (w 0x213427a88b4808b 0x44c3998a571472 0x375c134889f01b2 0x741bc83b51d0e))))))) (q (q (q (q (q (q (w 0x11444a83c50e42 0x18b401588c70862 0x1c841e28a0e808b 0x9a447088b480eb) (w 0x12c12982af03f6 0xf1400e80750016 0x1dd203ac3190bb2 0x80c253811b0e7a)) (q (w 0xbdc035802300de 0x1c7c0e28db502ee 0x20c18f8a39117e 0x245414888b50102) (w 0xabc0fd861b04d2 0x2c02582530186 0x168c57940238632 0xbda037c71f010a))) (q (q (w 0x46c2cf809502ee 0x227c3a0806f0eea 0x225418c850b1a9e 0x1ee01588c70e3e) (w 0x1aec6a78185113d 0x1ec07680330226 0x225401588c7109a 0xc6412282b9000e)) (q (w 0x221408b889e80f7 0x44a040c51109de 0x10c444f80d91a9e 0x1ba04ac02b118e) (w 0xac463807b00a2 0x1ac4650406f8596 0x9a415782b100a2 0x1c7c037868f0c26)))) (q (q (q (w 0x231c3a082450632 0x87c57940518056 0x1a3c11086f100df 0x1c2c51c809f04d2) (w 0x1ee1bd87410bb2 0x14413c86a300dd 0xdec03d88bf0e3e 0x213404a87410596)) (q (w 0x9140fd88b50102 0x22542ec870b0046 0xac463804500ea 0xba011c4310c5a) (w 0x94c035850d1816 0xb840058bb50096 0x45c44f804109de 0x225401183cb110a))) (q (q (w 0x1764022831900ea 0xac463803d0c5a 0x8e461802d1076 0xbe01582390131) (w 0xc74089803b1109 0x2d7446984cc8077 0x227c47386770ce2 0xbc18e81130076)) (q (w 0x2184461802b118e 0x2b2c112402f8046 0xefc1b6867303da 0x2934442403d81c6) (w 0x3243998895007a 0x84c1c4403d913e 0xec0058239001a 0xbc01e857109de))))) (q (q (q (q (w 0x20ec01588c702e2 0x8c43088c3005a 0x324c6828062805b 0x5fc0c08015186e) (w 0x7446f484cb02aa 0xac46387410ada 0xc74089856d1d36 0xb44268e8f110a)) (q (w 0x2184461802b118e 0x2ec41d40158046 0x149428e852108f6 0x83c41d402389f6) (w 0xbe01588c7005b 0x231c0898c8b0639 0xee00a88c30056 0x266461c801b08b9))) (q (q (w 0x4dc33c8c2913f2 0x230c00a862d0076 0xb61e2802c8037 0x276414186ff0846) (w 0x5401588c70036 0x5464888c28037 0x44a01dc01b112a 0x231c01d831d08ca)) (q (w 0x4ec00d80150056 0x249a00ac0151186 0x37fc1d883b3050e 0x44c06c401b877e) (w 0x218431f829c8077 0x12e43648323054a 0xa144c588b50446 0x19042be868504d2)))) (q (q (q (w 0x364253876304ce 0x1b9c39e87410e7e 0x179401588c70862 0x1a14511403d802a) (w 0x10600a829d0446 0x109432081430d91 0x11600a83230656 0xac463826904cd)) (q (w 0x18fc0228041002a 0x11634f88c68083 0x57442640518056 0x28ac253889f0ac6) (w 0x19fc47387510656 0x11dc35b866f084a 0x1440208a750c82 0x542f2802b118e))) (q (q (w 0x10c21d4041916a 0x25ac02d4043832e 0xcbc107883b1896 0x276413488950086) (w 0xac463826709e2 0x10443086450bca 0x11a423b4041802a 0x54020804394ea)) (q (w 0x10601e802b118e 0xaa406080bd0295 0x260444f805706fa 0x119408b883b03d2) (w 0x130c44a8a7f041e 0x1c743528cdb0016 0xa64321802b118e 0x14602080150bca)))))) (q (q (q (q (q (w 0x129a031c71d0ee9 0x1be2a28b49075e 0x10432180510009 0x2bca002c01506fe) (w 0x1192028c69f0e3a 0x1442ca855706ea 0x15f438e8005094e 0x231c00a80410bca)) (q (w 0x23ec4a740058056 0x160c037898b049a 0x231c38e8005084a 0x190c01e85e50056) (w 0x282002c0150082 0x227c39988f10446 0x28c2002c015000a 0x218427585030b66))) (q (q (w 0x1d3423289d91cc6 0x11ac28e870d0e66 0x29d45d081131b2e 0x542f2802b118e) (w 0xc744428041007a 0x2a028c89f000a 0x55c41d4075850e 0x1040028885041e)) (q (w 0x1ee01588c7002a 0x1418e82c30225 0x86a040c02b118e 0xcb403785b50abe) (w 0x1c0c321825f09d2 0x1be2f2871d06de 0x78449d820507d5 0x7fc03a409586de)))) (q (q (q (w 0x6c41d809513f6 0x20443088950656 0xdbc381806f00f6 0x14442844300a2) (w 0xac463871d0082 0x1601e80150bca 0x7440eb800f0535 0x25fc21d8c2d0576)) (q (w 0xeac57a8113036e 0x3e34f832b0e3a 0x3c00dc4650559 0x99c34f845904d2) (w 0x179401588c70462 0x143828885007a 0x6a007c47d002a 0x83c41d82c1007a))) (q (q (w 0x3c430802b118e 0x83c63c883a801f 0x45c44a802b118e 0x143828885113e) (w 0x2804430401b802a 0x2214007889f0036 0x3e00a80050e0a 0x10c008ca2b0021)) (q (w 0xac463863f0656 0x143828885007a 0x10600788b5002a 0x65c5f289691481) (w 0x10c1348385066a 0x22541ad836b04ce 0x83c00d883b0582 0x231c007804110c2))))) (q (q (q (q (w 0x1c14442803d0056 0x101a007c015000a 0x2c1fc806d0136 0x156c2c98db3094e) (w 0x6e27782e10b0e 0xb8400d8db30335 0x2764430401b89de 0x45c4838471112a)) (q (w 0x10c020cc390bca 0x221401588c7007a 0x14600a80050e0a 0x168c6d984930015) (w 0x227c03184ef05c2 0x11dc34f884d00a2 0x231c01e800f14ea 0x18a028c0150056))) (q (q (w 0x1440e8891d0afe 0x22d434f80430a4e 0x5401e802b118e 0x14742c0838c8087) (w 0x315c089856d03a2 0x231c53a8d9708d6 0xdac01e85ef0056 0x3c0028705110a)) (q (w 0x104028c0150086 0x44c0028705110a 0x231c01e801518ae 0x6dc2a340418056) (w 0x44c020889f00c6 0x231c34f845918ae 0x1bb401e85e50056 0x1444268043001e)))) (q (q (q (w 0xea002c015000a 0x3e01588c70862 0xac46381130639 0x2dc1958e568077) (w 0x47401d81710aea 0x165425380050c6a 0x44c0cc87410ede 0xac463800f0e42)) (q (w 0x5cc04888b4807b 0x21ac41387f70cea 0x1a1401e884d186e 0x1dbc2ca84a70952) (w 0xad408988bf0332 0xec3a0870b002a 0x231c0078721000a 0xb84426403d8056))) (q (q (w 0x33c415a82808083 0x10c401e83d51cda 0xac463800f0e82 0x14430803b06fe) (w 0x34040d28168807b 0x23bc20a84130152 0x145508a4119fa 0x218401e88950087)) (q (w 0x3340c7403d8076 0x223406b8a5a80a3 0x13f445f847b0046 0x290400b822b0f56) (w 0x3c3a0870b11de 0x44c01e820f1076 0xac463803b000a 0x8ac20980508047)))))))) (q (q (q (q (q (q (w 0x23cc01181bf002e 0x8e01d88ef1482 0x1c01082910565 0xe942ac836908ce) (w 0x44c21283190a2e 0xe6c01183df0c9e 0x1400a802b118e 0xb2c1ab4021807a)) (q (w 0x129a011c3df06ea 0x1dbc4ee859506d2 0x193c089819905b6 0xf401088950e42) (w 0xac463800f0e82 0xc9c426400f802a 0x8629c8587099e 0x83c16c80251075))) (q (q (w 0x15fc0db897f0042 0x33243b7849b0d46 0xdd43a08721001e 0x54327802b118e) (w 0x231c01682e28043 0x323c41d402d8056 0x161c4428941109a 0x272c016832d07be)) (q (w 0x543b2859f036e 0xdd43a08721001e 0x221201dc02b118e 0x213401ec83b191e) (w 0x5ac2c38941065a 0xdd43a083df0046 0xac10788c68047 0x94659882080a3)))) (q (q (q (w 0xb4028883b078a 0xec3ba86a30046 0x1c8400784a70042 0x193c01588c70e82) (w 0x1fc2d34021802a 0x14441d8a8d142e 0x1a6c3368af5059e 0x5425285e70cfe)) (q (w 0xdd43a08721001e 0x2a011c02b118e 0x3a1c1e280251966 0xccc42640258c9e) (w 0x20ec0288dfd07be 0x3c0108685004a 0xac46383750e82 0xba010c023002a))) (q (q (w 0x8418c83531bae 0x861ba802b118e 0x2c17380a31169 0xecc13480ef020e) (w 0x11ec1e283b1141e 0x546eb801d09f6 0xac4638721000a 0x9dc19b82ae8047)) (q (w 0x53c640888d075a 0x22d429b80c708da 0x96c0258299070a 0xddc442800b001a) (w 0xd64376836d06f2 0x13ec28e80230dfe 0x1c2c00a83c5003a 0x8444f800f000a))))) (q (q (q (q (w 0x115c0458cd0801b 0x18cc32783a111ca 0x118c027401d8526 0x10dc206801d116a) (w 0x31c612806b11a6 0xd74024843b070a 0x342444f8005110a 0x96c007883b03ae)) (q (w 0x39c50a4023802a 0x5401187051352 0x3c0068021113e 0x96006802e8047) (w 0xb61de82c712b9 0x34c065878111e1 0x17bc442835d070a 0x2cd2017c89f002a))) (q (q (w 0xbc38289a9005a 0xa4c00a8207004a 0x96006883b0042 0xb6007802102a1) (w 0x5543d8857f127d 0x158c47284a709d6 0x11c3718d8d0cae 0x1944399801312ee)) (q (w 0x1034105801d116a 0x1784469843711e2 0x2214017835d0876 0x14385802b118e) (w 0x3c0eb889f0526 0x331a009c01507be 0x21340098705077a 0x8400a83df005a)))) (q (q (q (w 0x3c0068d091076 0x14401180250016 0x2212006c00d1076 0x1431a800f0022) (w 0x303c17940118656 0xe7a009c3bf0e0a 0x4c1278d5501c6 0x37fc65c804d0016)) (q (w 0x20ec0088705077e 0x231c218832b1702 0x218400780150056 0xbf2008c005001a) (w 0x20ec0c48b810646 0xbac1638003072e 0x158c382836d04be 0x21341ee874d110a))) (q (q (w 0x227c3998a59084a 0x34430800f002a 0xcb405f40138022 0x68c217401d8b62) (w 0x7943a883290b86 0x15b40e88a2b11fe 0x34ba010cc39185a 0x6c1708bb507aa)) (q (w 0xdd43a0872109de 0x84426401b803a 0xf5c00e88850036 0x3443080110026) (w 0xac46384310736 0x360078005002a 0x2a8420a84131305 0x16ec0f88ae68023)))))) (q (q (q (w 0x312c3a880930cde 0x5401588c70ada 0x3c0e8800d112a 0x9cc309868f10c2) (w 0x542f787810bc2 0xac46387410e16 0x28ac00281d10022 0x23bc06a80cd11fe)) (q (w 0x3c442884d1482 0x9ba009c00d112a 0x245417b401b9976 0x15c3e183fd003b) (w 0x22d42128517010e 0x6c009863311ca 0x309406680d50446 0x23bc52083230826))) (q (q (w 0x5451588ff17ca 0x21340e8801110c2 0x3c0068895110a 0x11940074011800a) (w 0x14340054013801a 0xc6427782e10ae2 0x10c4308013084a 0x225400a802b118e)) (w 0x460088885001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,990894183341555753),(2,835649),(4,9445723876418326364256),(6,1499201),(7,786497),(8,12550832193),(10,1867841),(12,11601985131855335637184769679861059513225297756184),(14,584362711161498060632718368812),(15,106115154387097),(21,1040449),(25,2097333),(26,60480052191273),(27,7896026217644439642164),(30,98966247841821),(32,103916398542876),(34,16040050790),(35,1044961021390299300),(40,92913094991897),(41,905319193217540233),(42,70125113921492577663877265),(44,495452590369595433),(45,1044961018973986868),(46,1031430430157873305),(47,9445602263834016784553),(48,1153027620096893081),(50,79724056453164),(51,86321394720812),(52,619041353202865438335719071788),(53,86321126219820),(56,112710479093804),(59,9445858986051112845408),(60,119687567288489461315674144),(62,95043827597866265205142410061897157710224954306478084),(68,2109529069008961982502910709432344),(70,56628808704041),(71,17248010336),(78,42540123653067608339101475412367958113),(79,4353927053985891147849),(82,62870636617056572025176197),(88,38386973706857394091696156),(89,9445795942808189149329),(90,14647120164125271072791),(98,55617339782617703767531593),(114,73752924452054386326315141),(120,31133566484728744641896473),(121,98957992861717),(122,6936768498718703976492),(123,160630891546948053393114602613965475487760),(125,869298093518225561),(126,869298092914188328),(128,61026586763311),(130,869298094457921632),(132,77379222417164391754752096),(136,12482781239),(138,7932969247040450404496),(144,102816082649132),(145,32439150157849),(149,1004417622379003936),(150,869298093518225504),(154,75566645439072129009442860),(156,554003234286264358),(159,109961968525449),(163,574459795531526292528778248295),(164,92362668154925),(166,64684873982274299883602068),(168,12483043357),(169,100066832850989),(173,32040076336955836193939484),(175,591806674035692040015498543148),(176,8006828286427287388256),(185,4353922552585622577225),(187,15906586668),(188,125906229436562),(202,8117414157133011845148),(206,572010482949873692),(207,27203635085147181099941906),(208,102265320046633),(212,73753182891143743537193004),(214,8449514115398290841644),(215,140753462083710),(216,3837377653436489867269),(218,71333744647242472825593900),(219,122609909063777),(225,572010482681241625),(229,9224218816400736805008),(231,455617247499204227614418591817),(237,3579073703406194540548),(238,2555858462975556279318625590255641),(239,8117414157133414563868),(243,1153027620096901273),(245,106113677910112),(248,1112518865701904428),(250,247727119315181573),(251,106113677393948),(252,77380255538428507475165389),(254,106113677860960),(256,869297544702009446),(260,968384432145981542),(262,1153058957989757024),(264,990902431893364832),(266,549494686386561077),(267,633883637647928663325278994477),(268,32040076422541273759055902),(275,3837170494450901999641),(276,129205234262179),(278,3911160153072286081028),(281,36876074749801035976720409),(285,869295894964674656),(291,869294245227552870),(292,611599205820410789887447711896),(293,99516876611628),(294,125905155678252),(296,99517145063468),(298,60480052568134),(302,99516876365868),(303,125906229436460),(304,125905155432492),(306,783718705347731559),(314,1026922973178863641),(317,869295894964846688),(318,4503229787091758822713750058360873),(321,100616656707686),(324,100617059360870),(325,6862625694065388494876),(326,783718705347706983),(327,106114550341728),(328,819750800901554279),(330,869295893756715104),(331,436900847076179985),(332,9003042556543233237125),(335,106115557138476),(337,19608263130766042024916703137822720028),(347,534850550383536985615069552736),(350,1148521271623180332),(351,117659959025761),(355,103915996815404),(356,42539210835692791474109199806106435628),(357,102815814148140),(358,1103488024128643116),(359,129205167022124),(361,1058449279075893423),(362,74357498213433237096063031),(363,986391685037965340),(366,1153027620029595692),(367,32439150157850),(370,8781713156154645291153),(372,97318255829036),(375,130303604662316),(378,8707709976289287110700),(379,8707655929794820931628),(380,8707709976289286914092),(382,8707709976288884260908),(384,238715522013962265),(387,138001058816166),(388,8707768532430694457440),(390,9445602263833815343255),(394,328785315336847385),(395,1153027620096704670),(396,11879653420),(398,2097204),(402,9445795941158921568352),(406,103916399665196),(408,106115557187628),(412,7121285486198257819692),(413,12953493600),(415,571989591960494124),(417,106114751733804),(419,15906480172),(420,1004359347591594057),(421,12953460780),(422,455610297135174820400791478325),(423,70125113998062017867710609),(432,119990389093255471486795829),(434,15906725932),(435,12214247475),(436,9445777926760680521824),(437,974901),(440,851282596235280429),(453,572022030640521266),(455,846777897163456660),(456,122609975935072),(458,4353900032388126728239),(460,69217792367483099658092646),(462,65289927305007551975219255),(464,1044961020786016300),(465,110621361551683333334122537),(476,9445804952206936621100),(492,35666890743346461774700575),(494,436881603005063196),(495,125905424130092),(498,633895425892231583163510210656),(499,103366643761306),(502,71333560175304735185993772),(508,130307497500716),(510,69218419556781605782618156),(513,1031425481080111148),(514,9224218816401341014060),(526,75566940623001156505264260),(527,1058449279075934252),(530,15906676780),(533,6899875013320399175724),(540,436898645435326489),(568,29319771805329543030603797),(570,118210990497894),(572,13423403111),(573,14362927207),(575,522470543092505875709088456759),(576,69218382739862348811665504),(578,131403116462125),(580,869298093987987552),(584,74357535088955371765809255),(586,21103969179240354066210741961038741520),(587,7121285486197787639852),(588,8154384221869138329644),(590,134702792401050),(591,106114751643692),(593,55531847245877),(598,69825766842421),(601,2361403943108284235792),(606,1153052362061488304),(607,633899053149431891902145765420),(617,1126003273486327852),(618,869297544097431596),(619,1044961021389742124),(622,14027432032),(624,14027399264),(625,8449455562006669197356),(627,14026940512),(628,1031427131152957484),(630,869294245227429932),(639,92362533912621),(651,125907236102188),(652,9003069581441411350572),(655,9002857885317668872236),(660,3837359656632313913361),(664,119311441272928),(668,9445764404414980104236),(670,119310434631777),(676,8449509609049883983916),(677,3914970574273803589410167196057641),(678,633883637721706632419789176876),(680,129205166456876),(691,8707894634869057962028),(697,121510732996704),(698,121509793472608),(699,121510666272865),(700,14832336993),(701,121510666272797),(702,1099004218328064201),(712,9445602263284059414572),(714,140202699612256),(715,122610244640864),(718,140202699120736),(720,869296443176157224),(722,1144036915530088545),(723,1004422578033639521),(724,1144036915529629793),(725,1144036915261194337),(726,9445602263284059602988),(728,1031427131153031212),(735,130307833151532),(736,436884901674197033),(738,122609573568608),(740,106115556016156),(741,7895963138110584709160),(742,16845996219),(743,9445732885817342558304),(744,9445732885816805687392),(745,9445732883617782431840),(747,8449577170192060063846),(749,69826371133527),(754,15369789542),(771,1062977070777794724),(780,360328107062009881),(783,9076870068534930620518),(784,9076870068534930358374),(786,9076843043636752203878),(788,9076870065234516426854),(792,495452590638030889),(800,15638241382),(803,15638012006),(804,15637749862),(850,140203773485158),(859,73753182904656193365049544),(905,4685909892270431715350),(910,17114783846),(913,16577650790),(914,16577388646),(953,106114751733918),(957,141304358510688),(958,17248559200),(960,30224768984008544149979140),(962,216056316706820),(964,218255339962372),(965,3557007379),(972,1153027620096704556),(984,436900846807425041),(988,14610226646838981910546),(992,9445804936813304217769),(1004,4095654622005155168302),(1008,3350847),(1017,4021867644610805334060),(1019,217710416576588),(1020,3911142140323983622172),(1025,216061149134924),(1028,609136625364764877852272533606),(1040,986391133604241540),(1075,109962437927015),(1079,574459795051730762488013561893),(1092,69826908110910),(1106,6778363945),(1107,56631627194409),(1125,8449581673792694001800),(1134,842273747377504358),(1136,463924643527991334),(1139,884795),(1142,3911115109376611991556),(1143,3691421716),(1144,3959857188),(1148,486445391383207977),(1149,75566940623001157109244051),(1152,8449437547608025669768),(1154,7181475932),(1155,3959857172),(1160,463904850171019305),(1162,100067035111527),(1164,1067482316921069746),(1165,29140413947945),(1167,106114550341785),(1169,1941725),(1176,73753035317191153793925252),(1177,117661167190105),(1185,3911115109377417396240),(1186,69825297080375),(1188,9445804950007913652393),(1191,108312969625746),(1196,11073445941),(1198,1031427681110368419),(1199,9002857885867424686243),(1200,30240126902313),(1203,869295345141883030),(1207,30240126828564),(1209,135802304028826),(1211,753723),(1212,6778478637),(1214,7969961829224621981798),(1216,119310501748832),(1223,12550824068),(1227,8560118009301034098824),(1232,69822948237350),(1236,9003042532902391062676),(1239,1062977070777671843),(1240,8191322758109136601190),(1242,218256615178269),(1244,753715),(1245,69822948237334),(1246,8818588603513530818696),(1248,2056284),(1251,499958389490360388),(1252,1040492),(1256,59380540940324),(1258,12953460894),(1262,11879653534),(1270,9002880405515030405284),(1273,1126003273486491802),(1277,1031442525658071142),(1279,531454995149824019),(1280,32439150157865),(1282,328785314464317460),(1283,128655344099495),(1284,531457195314110505),(1289,9003074083387744747622),(1292,3246955742287815188500),(1297,1099008066819752038),(1304,35737148137504),(1311,16624427273292065200537604),(1312,3691421732),(1313,3800475185030400983044),(1317,30240126844950),(1321,32439150026777),(1323,8188076061),(1324,6510043165),(1328,905329639316308121),(1336,6174449684),(1339,1040476),(1342,53329871011869),(1345,1153027618821636249),(1346,8560284664479895593158),(1348,121508988199065),(1353,55529028624425),(1354,1153052361860161737),(1360,463904850171043881),(1364,38083524784860919274651664),(1366,69826370822199),(1390,8523710556),(1391,486445941139071012),(1399,4353823444802960932889),(1400,7121289989798959063200),(1404,8781695138458540515430),(1412,109961364119641),(1415,33249297426088779860983830),(1429,3579064689608527872017),(1435,4990022472863264961691461588516872),(1439,29140078370836),(1440,12282388612),(1445,572022027821768727),(1448,572022030372134943),(1449,28713242729567838944813060),(1458,3837233542096906035205),(1459,9003074083389892231270),(1461,9002880406064719110292),(1469,9002880406064719110308),(1473,1153027620096704561),(1477,837757501822681129),(1481,1107991623487627430),(1482,531457195313979417),(1485,3837377657284981891077),(1487,7121267469050499432550),(1501,13422501913),(1502,31435318265738591692202009),(1505,1107988325019869334),(1526,1107986125795172515),(1549,6778429469),(1551,486445941139087396),(1559,8707894637617837539461),(1563,745501),(1564,794715),(1566,3247018808627530489881),(1568,12148170884),(1571,9999671349),(1572,67401968339036117913903126),(1574,876589),(1581,13423386765),(1583,69218936178212807294337126),(1595,8449455562006669369497),(1602,99516675170332),(1604,55528894341161),(1605,6778429485),(1607,53329870954521),(1609,876645),(1610,454892702174224403),(1611,8523620381),(1612,83566440718357),(1620,9076626847213527654544),(1625,70126146975193350909665413),(1630,3800358068347996520473),(1643,3579091737048036671505),(1647,9076640358562769789097),(1651,1112518865903722660),(1653,3800421132487614603289),(1662,463901001746030614),(1663,9076667379610442473622),(1664,1787958191875989522),(1668,10201342041),(1673,3579064689608527888401),(1677,1941631),(1683,572022030372397118),(1684,9002857887516893552788),(1686,102266795630628),(1690,15302197353),(1694,1067481769849749549),(1697,56631627194404),(1704,968375087236792473),(1709,100067035119783),(1724,3556974611),(1730,14362271847),(1747,38387896309796549945917471),(1751,968380035307593881),(1761,328789163828871193),(1764,257520848017082000808675057681),(1788,15906676954),(1790,53330676260889),(1794,4353850486194484994118),(1798,15905841244),(1809,102266795630643),(1814,70126146975197199670255779),(1818,269902968419188923580549472274),(1820,30240126771225),(1822,1126003273486491818),(1831,9445791439210440949862),(1832,59377185038377),(1833,7248551965),(1836,828762947891486873),(1840,1071965574308085862),(1842,837753101762240545),(1844,106115154387046),(1851,531478637602889783),(1863,55528894308381),(1869,1523804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2449577 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37f402885b11099 0x3c00a8c771076 0x2a009c01106de 0xaf441d80dd01ca) (w 0x1642e081dd09d2 0xac463801310c2 0x3444a80050bde 0x4400a836f0e0a)) (q (w 0x193c02d4005801e 0x37f441d8a3110c2 0xcb41fd884d03a2 0x54008837f000a) (w 0x3444a8111001e 0x2e4c18683b2800b 0x23b2006c3bb06da 0x231a007c0d5019a))) (q (q (w 0x1445540118b2a 0x5638289a88027 0x396200dc25b185d 0x10940f840218786) (w 0x9632680468047 0x393a015c3190a71 0x174009402d8c82 0xee1f9805e805f)) (q (w 0x23ea021c3510611 0x14b450c40478e8a 0x12e38b809e8093 0xf92026c70d02e5) (w 0x7c240404f8efa 0x166384875880a3 0xe2a02dc521039d 0x1c6413e405d8e12)))) (q (q (q (w 0x18e3a088c680bf 0x231a036c721118d 0x1cf4463406f8e3e 0x1ee39f88c680eb) (w 0x231a03fc71d118d 0x1a8c46340818ef2 0x22e2d188c6810f 0x231a048c59f118d)) (q (w 0x1dec46340958d4a 0x2662ce88c6812f 0x231a04dc76d118d 0x1dac463409f8ede) (w 0x28e3a985aa8143 0x16a2053c7530b49 0x59442640a98ea6 0x2be0c1884c815b))) (q (q (w 0x213205bc1631099 0x1c442640b982ce 0x2ee071884c80e3 0x213205ec0df1099) (w 0x100442640bf81b6 0x30e1fb884c8183 0x2132064c1ef1099 0x39c42640cb83e6)) (q (w 0x34e070884c819f 0x2132035c06b1099 0x19c42640d78316 0x3660f1884c80cf) (w 0x213206dc5731099 0xb1c42640dd8aea 0x3860c8884c81bf 0x5ba071c18d1099))))) (q (q (q (q (w 0x5c403940e582e2 0x39e0b8857880e7 0x26a074c17106e1 0xd941dc40ed810e) (w 0x40e4ee87c081ff 0x6ea06ec0dd094d 0x18c1f54107816e 0x446056800a821f)) (q (w 0x2a628a81b90151 0x121a089c04109a5 0xf9a08bc46d0a46 0x46e05b80e105d2) (w 0x47e2bf80ef1361 0x1ce41f18b530eb9 0xc444e387d8824b 0x4a605c83ea824f))) (q (q (w 0x4be37486e50c49 0x1134228891f07a1 0x1ec03a84a68263 0x41606081048267) (w 0x129a09bc06d013d 0x1de047813300ee 0x194c270877d1291 0x7dc06084548277)) (q (w 0x506036809a827b 0x2861c8806f0141 0x20ea0a1c391035d 0x52e44a81459c72) (w 0xa5208ac3590229 0xada0a7c3c30042 0x2b40ef4155803e 0x9fc1248cde82af)))) (q (q (q (w 0x4841f4415986ea 0x1ac069819482bb 0x59604b845282c7 0x59e02280810135) (w 0xd540b4c08108a5 0x9841fc81b482d7 0x12ec05282fc82db 0x11da032c065098e)) (q (w 0xe3a052c61f0142 0x4cc0b3416f8176 0x1df42e9417180fe 0x42c083417383fa) (w 0x20c407c8508820f 0x24c5b2417590fa 0x45c255822d1286 0x14442b803f0c32))) (q (q (w 0x222c2ef830f10fa 0x184430b888901f2 0x163c2c58b0f04aa 0x1c24319846d00b2) (w 0xfaa049c8830e5a 0x57208bc041016e 0x18c08b415d80c6 0x5f6065808482f7)) (q (w 0x113c06c849f0899 0x36036800c82ff 0x5920c0cc970181 0x12f40b8416586a2) (w 0x2bba0c2c0450307 0x2dc04241878e1e 0x2b4071418987d6 0x26c03781b68317)))))) (q (q (q (q (q (w 0xc5a0c6c063035e 0x1120c7c0b703ee 0x113a0c8c68f006a 0x1a3c0a041938192) (w 0x6663768128832f 0x2e407082ef07cd 0x2dc3b9844a8337 0x68e1e680c903be)) (q (w 0x77a0d2c34315e1 0xb2c00541b5818e 0x2b42bb849900ca 0x19c0ca80e30172) (w 0x214090849880cb 0x10405c80b70aee 0xfac035898e836f 0x6120dcc04101c6))) (q (q (w 0x30c0964185812e 0x19d40ad412d83ee 0x6120adc8e70cf6 0x8ea0ddc3510c92) (w 0x42c5e141bf8786 0xf0c030829501d2 0x4dc1c881188383 0x259c1d8830706f2)) (q (w 0x1b40f5828f04fe 0x46604b83c1003e 0x4de04086470305 0x502076c06301d9) (w 0x3a3c43e41c580c6 0x72661b800e838f 0x9a40d78c491cc1 0xdac1ad818701f2)))) (q (q (q (w 0x736008809e81f3 0x9441e580df02dd 0x5ec0ae808481bf 0xf0c0bf40418082) (w 0x5ee14f800c82df 0x5fe2e481f70f31 0x1fc03a80950135 0x25c549831c80eb)) (q (w 0xc7204ac8c30026 0x25443041cf812e 0x7461a581be812b 0x11420e9c013112a) (w 0x306c0ebc1f70b92 0x25c0bd88310696 0x74c41988c30026 0xddc67f4095812a))) (q (q (w 0x860858021051a 0x2544618c89039d 0x16fa04ac8610026 0x306c18e410b81fe) (w 0x4c04b88c303ae 0x22da0bdc0130696 0x18a41348315030e 0x4dc04d84770dee)) (q (w 0x64447c8adf00fe 0x8d431d8679012e 0x18a41348314830f 0x26c23b88930dee) (w 0x23e403f8045026e 0x2641c889d5030e 0x4c11a8679012e 0x23e402241379186))))) (q (q (q (q (w 0x25c09b8187835e 0x4de46180130cf2 0x248c69e853b0011 0xa3c04284e70d96) (w 0x1bdc23b86290512 0x61402281670c8e 0xe444ea88f900ea 0x19e408e80970132)) (q (w 0x4dc03688c30026 0x25c0c3809502f6 0x230c0bd86790026 0xdf4072400990c2) (w 0xcc416483e907ce 0x4ea03ac09700c6 0x30c2284095810e 0x306c43f40e583ee))) (q (q (w 0x1bd40e68074826f 0xb242a683e903d6 0x1d603180970662 0x73a09dc3430b59) (w 0x19e40bdc9d1047e 0x274411f831c830b 0xf3403a86790376 0x25c1a880e50076)) (q (w 0xec0c2813a8077 0x20ea01dc1bb012e 0x9d418e40759776 0x230c01d83cd1076) (w 0x4c04b835103ae 0x19e40bd81ba81cb 0x230c009800901ca 0x6bc008810a81cb)))) (q (q (q (w 0x42e04b83510d96 0x17140858033042d 0x114c0418087035e 0xd4401d80e504f6) (w 0x2400980971186 0xf0408c81648077 0x24009803b01cb 0xee3a382148013)) (q (w 0x42e1ad886f0705 0x394a045c08b013d 0xd440b441198cf2 0x5ac01080848277) (w 0x861e1806d123e 0xd042294165810e 0x27c0d9817c82d3 0x18c06180ed08a2))) (q (q (w 0xb44242417b8102 0x32c1f4818d0312 0x5ec22886f512e6 0x61604080630186) (w 0x8d443f885706a2 0x322c6a1811912f2 0x61e00980091186 0x113a0d9c0c10899)) (q (w 0xf1c0d9877301b2 0x20408c88610182 0x230c0c380130012 0x169a08cc8c3114e) (w 0x1ee37d807b1aa2 0x1140f381c501d1 0x7c44a41878102 0x1bec5cf41b390c2))))))) (q (q (q (q (q (q (w 0x3644ea81828377 0x26a0e6c0450102 0x3640be41cf80c6 0x61e1e1818682fb) (w 0x11432483510305 0x4c08c81838102 0x73c473885a83a7 0x19e403f8081008a)) (q (w 0x46400988c303a6 0x30400688948233 0x230c4528118801b 0x5be2e4816e8233) (w 0x64c2268343105d 0x1e620c9c0810b92 0x3240e9c5c90102 0x73e37a81ce83b3))) (q (q (w 0x77608c81d90025 0x153437a80cb0081 0x1062e4808102f6 0xd0c1e084a3106a) (w 0x230c0ee8831105e 0x64c00480130232 0x1b1a0c9c1190026 0x306c2d041e1810e)) (q (w 0x79660d883083c7 0x64c00988c303c6 0x164452c813683c7 0x4c08c81e98102) (w 0x78c0f288c30012 0x6ba0c9c8c30326 0x594041814100f6 0x1bd40ae407b8042)))) (q (q (q (w 0xd2c0c881310136 0xcc403182930102 0x71c52c81370107 0x46400983c303ba) (w 0x20ec0c988c30012 0x4de1a5844c8137 0x29f40a0c5c90102 0x7a40a0415d8472)) (q (w 0x64c04d815d1062 0x46400980091186 0x57632481cc8137 0x228209bc5c9026d) (w 0x24423d889d01f2 0xf44253815d0206 0x6bc08e88950082 0x204365834701fe))) (q (q (w 0x36404280870696 0x71442d40418196 0x16f426780410782 0x21404381af0afe) (w 0x74c0de80d90196 0x10629580810946 0xd2c036817b113d 0xa4c11c83d111e2)) (q (w 0xf9a020c11d0082 0x1040094091815e 0x2404d88c30232 0x10608c80130282) (w 0x26c0208c8f0011 0x37c4304009910a 0x20401940419076 0x2600480130137))))) (q (q (q (q (w 0x218206fc08103cd 0x20418e40f9878e 0xfac05b89d481ff 0x1c940e040b788a2) (w 0x272400441038efa 0x5f208cc8c30cf2 0x349c3ec415982b2 0x5762108a09155a)) (q (w 0x25144dd847f023d 0x4f208fc4750842 0x4f63be83c706a2 0x5ee042812107cd) (w 0x22054c0a90a1d 0x15c085419394ee 0xf3400288c30ca6 0x85445a40058026))) (q (q (w 0x2439688c3000a 0x221452b8040800b 0x1cb408e81b3000a 0x46400988610012) (w 0x230c1ad805c800b 0x1ac08840418012 0x4a02ec19503be 0x306c442406b8676)) (q (w 0x1222085c8c300d6 0x71e0fb81c18696 0x7dc08c85c90381 0x2d2c092410b8216) (w 0x75a092c9bb0842 0x1df416e41c18efa 0x9740678396839b 0x24604882f883a7)))) (q (q (q (w 0x1720eec4ad1109 0x3d202ec0130b92 0x17344f68071088e 0x92c16581130dce) (w 0xc7444280130b92 0x3d4642805c81eb 0x42c00941e3910a 0x172408d849e8217)) (q (w 0x1b9c16681888237 0x17320f2c5c90dda 0x6dc0dc80e300e2 0x38e08c810b00ca) (w 0x77c03880b9094d 0xd2c2a880e3032a 0x230a071c1190b92 0xd2c22541b79526))) (q (q (w 0x6dc44283c90373 0x225406481190b92 0x1408541df9076 0x10ac042400583be) (w 0x20ea0efc0d90196 0xf0c0dc4005800a 0x4642e4883b0192 0x4840484005800a)) (q (w 0x364065849f010a 0x2f400540918b92 0x11240f2839303a6 0x3d40f1836f0196) (w 0xc7444281190b92 0x198c22d812481eb 0x57409388b504d6 0xd8c556811f1342)))))) (q (q (q (q (q (w 0x15942b580f5113e 0x1c240db81930ac6 0x18ec0048001117e 0x17a08fc10b1186) (w 0x1ec429e857f0eae 0x32f423e86930966 0x47c13880f10c62 0x10c408c88c30c76)) (q (w 0x70c00088bf0a56 0x1408e810b0012 0x2b7433782fc80bf 0x464004856301ae) (w 0x3c6623889481af 0x227c07881df01c5 0xd0c00488c3095a 0x225402f811910c2))) (q (q (w 0x13b41238c8481c7 0x218408c80e3110a 0x2252071c89500be 0x124415840418082) (w 0x251413480ef0afe 0x1b9437589a11376 0x2c07a895f113e 0x94406780bd01ae)) (q (w 0x10444280f909da 0x17c430834301c6 0x172444a8001117e 0x608580090232) (w 0x2b74482867700f9 0x42c256872d0232 0x1ee2020c8c30012 0x324c461405f816a)))) (q (q (q (w 0x17240ac81a480fb 0xd843fb40b58782 0x1cb446186710076 0x42c2b585650012) (w 0x230c31d8239183e 0x2e6c18181b08077 0x10433b84951286 0x1d244828da71b92)) (q (w 0x2f45f6800a8083 0x147c27686e5019e 0x227c0ee81190b92 0x46400488c3016a) (w 0x2d60008005023a 0x31c1d986e516d5 0x250c6898b2b01de 0x2d4404282ff00fa))) (q (q (w 0xc44f80d90196 0x158c2b2856b01ea 0x14ac08e81190b92 0x2438480050216) (w 0x64c442836d0776 0x1f605a88610002 0x325401d84ad0081 0x218469a807d0472)) (q (w 0xe6c218872d016a 0x2438488c30002 0x4c002810b0a56 0x42c2b681928003) (w 0x162f780018002 0x2004c6510001 0x1c14000403b88c2 0x1f612c80008083))))) (q (q (q (q (w 0x205ac64f0001 0x179c00040cf884a 0x38e2f4800081af 0x2078c6070001) (w 0x17fc00040f58c0a 0x4662fe80008217 0x208fc6850001 0x1934000412188c6)) (q (w 0x49e2fd8000824b 0x20acc24f0001 0x180c000415d84c6 0x69633f80008327) (w 0x20d8c3fd0001 0xe8400041b78806 0x77600287f28387 0x20efc57d0001))) (q (q (w 0x257400041e3897e 0x7ae673800083d3 0x20f6c4d70001 0x5e400041ef9262) (w 0x7c64d7800082f3 0x20f9c6b70001 0x146400041fb8a2e 0x80e54a800083ff)) (q (w 0x2015c02b0001 0x5400042059202 0x6e00d8000802b 0x2103c8cb0001) (w 0x288c000420f9bf2 0x8562a480008427 0x210bc6410001 0xe64000421b9c5a)))) (q (q (q (w 0x87e4fd8000843b 0x2110cc5f0001 0x1794000422596ce 0x8be5098000845b) (w 0x211accb30001 0x143c042378532 0xb60168000800b 0x2017c02f0001)) (q (w 0x93400041f983f2 0x8fe19280008473 0x2011c0230001 0x97c00042418ace) (w 0x91627180008487 0x20d6c1ad0001 0x984000424787be 0x14602880008493))) (q (q (w 0x2125c3690001 0x6a4000424d8bae 0x9601280008353 0x246a000c16d0001) (w 0x30e421c416d86ce 0x94631f8bbc849f 0x21fa129c5cb10b1 0x8ba12ac87d073a)) (q (w 0x2024112422f848e 0x1c8c116864708ea 0x96610b81f284af 0x95c12c425b845a) (w 0x96611784a1045a 0x8e44a780471a59 0x191c11281190446 0x20844b94047845a)))))))) (q (q (q (q (q (q (q (w 0x88c11c8d2d0662 0x96c0d48225008e 0x12841168259006e 0x91c19880688353) (w 0x89664b85c880d3 0x82450380690015 0xbd462d8027043e 0x91c1a1824105fa)) (q (w 0xd2c17a4027894a 0x11d410f88091ab6 0x662034c22d0c8e 0x316c17e4209992e) (w 0x34b20e1c1c304bb 0x85c1a581c30446 0x1a429e8255044a 0x1bac37280270412))) (q (q (w 0x6c2013c1a9044a 0x664503812f091e 0xbf417a8c5b192e 0x192412383430482) (w 0x49c3104069894a 0xbf40af82f91ab6 0x127c0518561015e 0x325c0cc800301b2)) (q (w 0x894013806904a6 0x8b40d486e50dd6 0x11c12d4027894a 0x1b9c3778259006e) (w 0x20ea013c4a1004e 0x11e4428037849e 0x3640bd4027804e 0x1a605c819b0196)))) (q (q (q (w 0x9e02380cf004d 0x792051c3d10371 0xd0c11782fd00ce 0x24405185c9048e) (w 0x19e01380e70b92 0x19c01385631d35 0x28e24e81f280cf 0x158c706804700cd)) (q (w 0x58c20e4027804e 0xcc43a280c90332 0x1c8c013822d192e 0x85c16a406789e6) (w 0x21fc43e8723045a 0x14c1038084815f 0x87c4be831f021a 0x14cc3238af908ea))) (q (q (w 0x256444f4053845a 0x325c2e481c30197 0x36605782170696 0x7941c380c700c9) (w 0xd2c0e181f30446 0x436198822d042e 0x2214250889506b6 0x3640338a8901ce)) (q (w 0xafc01384f300a6 0x2e410b80a280cf 0x12841168c970186 0xe142b181b48147) (w 0x2e444a835b0e9a 0x1cb464b80c90186 0x13cc02980a28173 0x2254058889e80a7))))) (q (q (q (q (w 0x2c605780a3992e 0x9c03382bf00a6 0x2e44424053819e 0x9c02982bf0162) (w 0x14e1178256804f 0xbd401d82cf094d 0x88412383430482 0xcc402986e709a6)) (q (w 0xd0c12e824080cf 0x2440dc40b9848e 0xcc405c83d1192e 0x227a05cc02700ce) (w 0x2bc073c895067e 0x2be01381770172 0x25bc00580c70315 0x70c03882230472))) (q (q (w 0x85c1a5810d03da 0x2254064835b0662 0x9c0338885192e 0x1bac0544067815e) (w 0x1c8c299847500a6 0x2bc013806701b2 0x9e0138177057e 0x31c0d14053808e)) (q (w 0x30c53b83850ac6 0x13fc44a835b192e 0x9c442889506b6 0xafc01380b100a6) (w 0x11ac12888b4804f 0x2024110845710c2 0x84c0f8811900fa 0x104116883b042e)))) (q (q (q (w 0x14e6848723004e 0x9c0298181005d 0x1d141b78702805f 0x239c253889f09e6) (w 0x104116811f034a 0xbc3378723004e 0x542013c013057e 0x60a017c5c90662)) (q (w 0xd2c3634053804e 0x11410b8081019e 0x2214430896100cf 0x5c2029c02700a6) (w 0x1f602280810406 0x2252057c03b01e1 0x9c04d405380a6 0x7ba013c01300a6))) (q (q (w 0x14e11c81130dce 0x2c606180db00d1 0x4c0138d1b0085 0x4b205cc01300fa) (w 0x172410a40d9804e 0x49e0ad889e821b 0x2e40138885021a 0x29205cc01301b2)) (q (w 0x1fc1168045011e 0x23c0fc813280ff 0x1fc373822d008a 0xd2c06786ce80ff) (w 0x129a052c77d09c2 0x2c61a383650162 0x1384027802d01b9 0x13e323877d0422)))))) (q (q (q (q (q (w 0x14a06cc0db01b9 0x9c0e34053845a 0x2e444281530b92 0xd4411d40b98026) (w 0x51406ec3cd01b7 0x221405c8027112a 0x524052410d8026 0x4be44a86470026)) (q (w 0x1b9416a82dd113d 0x54c0a281e303fa 0x1df40978217112a 0x70a097c22d0026) (w 0x85c1a58145819e 0x9c086812e82a3 0x1da05cc8850172 0x1fc2708203005a))) (q (q (w 0xb60228217011e 0x55a022c0270172 0x9c0354077817a 0x2f41224027808a) (w 0x30c16b404586e6 0xa2c430406b86ea 0x39a4035807f910a 0x4c64b853f004e)) (q (w 0x8e4088849c811f 0xd1c0f680f10232 0xdc20f84a70076 0x30c323822d110a) (w 0x30e403f40b98026 0x48412480f0821b 0x23c05c810c8223 0xf401380131cd2)))) (q (q (q (w 0x91c1a1821c811f 0x1fc09182830782 0x14fc442889f1076 0x1fe013801300d6) (w 0x127407084c10231 0x7b4029800b015a 0x85c0388347045a 0x107c25383470122)) (q (w 0x1fc0478885006e 0x14e00980c3004e 0x4c0138e690219 0x1732029cc9700a6) (w 0x63c05b849d03be 0xdd40fb822d0efa 0x684430407f8186 0x7dc0138e6900fe))) (q (q (w 0x2b4075407f80a6 0x65407082fd0052 0x129c06c80710236 0x30c0fb80b1083e) (w 0x2e0c6e1402980d6 0x218401482310efa 0x7dc44288b51076 0x1c610080298186)) (q (w 0x158c0018e6910c1 0x7dc03f807114ee 0xe0098053004e 0x191c4308b3f0149) (w 0x9c73488851932 0x1352038c00300a6 0x281407788dd0602 0x22d441d88611932))))) (q (q (q (q (w 0x227a03fce69110a 0x221403f8c99120e 0xc029802700e2 0xdc03340038026) (w 0x4c001802d110a 0x5340698b408007 0x11ac38980ef19fe 0x14742ed868f0c3e)) (q (w 0xf0c392822d117e 0x934029c0c9004e 0x13c0018647004e 0x542027c07d0006) (w 0x9c24b85c90196 0xd746d7889e80e3 0xe6c0d9891b00a6 0xc0388217004e))) (q (q (w 0x5ba027c885009e 0x280444f40538efa 0x18406181b300e3 0x13c029839b0efa) (w 0x13e0018027110a 0x1c940b3816b0375 0xc064804f0786 0x40c0e8404f804e)) (q (w 0x13c0018027192e 0x14c0c3806680a7 0x4c0018027009e 0xe4c0f48c848007) (w 0xdb402083bb0182 0xc0138013009f 0x2dac05e817880a7 0x325c19d406796f6)))) (q (q (q (w 0x27040b3407d8026 0x1f401687250ada 0x9c00180530026 0x9e06180b68007) (w 0x127c032800101d5 0x27cc08b8189015a 0x61988375080a 0xb61b980bd0725)) (q (w 0x21fa029c0d7094d 0xc43e8857011a 0xec03484a680cb 0x7fc2e481930216) (w 0x15201dc2470012 0x79408980558522 0x91c01d86e7059a 0xee00180090686))) (q (q (w 0xa8403c86910859 0x1e2401c81d50fba 0x4040d38a3f0f0a 0xd45508cfd13fe) (w 0x18d40fa822704e2 0x4a201cc0030e16 0xd1c05740698b92 0x14a03cc2470012)) (q (w 0x173401d86ff00d2 0x2b74087403b80f2 0x8dc085898f0cde 0x792029c2470012) (w 0xd0c00482cd00aa 0xfaa02ac003048e 0x155402a80530dfe 0x44c01d85630aee))))))) (q (q (q (q (q (q (w 0xe443080790b9a 0x93c2e4843107ae 0x22544428d091076 0x292c02f83e08077) (w 0x290c139820b1cee 0x35e400b856b000a 0x25dc0468b951872 0x227c6968733120e)) (q (w 0x93c44a835b0076 0xc385883b110a 0x1bdc37381de800b 0xd1c0488001002f) (w 0x1724035841f094e 0x1441d8885049e 0x2c18d8ca88077 0x86c17a834f0562))) (q (q (w 0xd0c1e0801b03d6 0x11c4430401b8012 0x30e4111866f0036 0x227c478890711ce) (w 0x93c2e480050076 0xb5a002c83b110a 0x2a00dc36f0182 0x34a40ae844900ee)) (q (w 0x3040208c85072e 0x129a01dc36f0066 0x960ac8229004a 0x574224818b0015) (w 0xe5c69485770992 0xdbc0208c850076 0x9401980c10036 0x20200dc0c10036)))) (q (q (q (w 0x19c44f8895033a 0x10406080330036 0x12141724005800a 0xb4c48c8e3d0312) (w 0xdd406182290e86 0x38c0e9800a8037 0x9602280410dfe 0x2040318445016d)) (q (w 0x784042403b830a 0x2fc02e404593aa 0x16ec08985630016 0x136c04487570b9a) (w 0x227c3648083099e 0x23418981a70d1e 0x2a8467e8271006a 0x44444288610c6a))) (q (q (w 0x33c1a58125112a 0x6b4064811d0862 0x31c2a540538006 0xce444f835d070a) (w 0x2214430863500a6 0xc06481ad0b92 0x15606480fc80a7 0x108400580bf0699)) (q (w 0x227c09d8235132e 0x15c1a88885112a 0x218409280c9079a 0x6ca005c0550186) (w 0x2212005c00b0736 0x156005889512c2 0x29c225810713a9 0x37c0648daf00d6))))) (q (q (q (q (w 0x1c4442405d8786 0x154005805d00bf 0x154061805e80ab 0xea005c0530016) (w 0x30c06f8081039e 0x84040816880a7 0x8600183c3003e 0x462005c00b0009)) (q (w 0x1bb41bd810b129e 0x1abc1aa81cb0dfe 0x614031803b010e 0x310201dc0c300a6) (w 0xf241c7839302ba 0x15602080c10176 0x42002c0050016 0x47c2e884a71392))) (q (q (w 0x1df43378923034a 0x7dc005c04309c2 0x494052404390c2 0x10e002804280bb) (w 0x6c0138017094d 0x17c092806b06ea 0x5e3be816d03ee 0x221200dc063004d)) (q (w 0x14021805d002e 0x9e09e8860802f 0x27542e88597041d 0x1a3c36286cd1246) (w 0x1df40928895006a 0x9c00181f709c2 0x160028017020a 0x325c07f4017807a)))) (q (q (q (w 0x5c002802786fe 0x3a40768146802f 0x7c06f83510102 0x112021c003079a) (w 0x19bc39580b30116 0x49403787510e9a 0x1f843f8405f8102 0xe540d3846f085a)) (q (w 0x9c448883a90c2a 0x26e436b88950006 0x18d452c856d0e9a 0x17a031c0030e16) (w 0x17e002856d14ee 0x3a44de818d07e1 0x24540a386f50dde 0xd44040804301be))) (q (q (w 0x2402f82bf14c2 0x5c0d68057079a 0x264308003000a 0x18545548501052d) (w 0x1b6428e831307b2 0x18c48883a90dae 0x29642b689b90e9a 0xc13880350c6a)) (q (w 0xc6c28431057e 0x17c23e8009112a 0x2040e24009800a 0x29dc52c889f02ca) (w 0x24001801f0ada 0x140138017000a 0x1fdc11e89b48013 0x1e2c33a835f11da)))))) (q (q (q (q (q (w 0x8fa00bc9c9070a 0x5c02e402793aa 0x22140798009000a 0x142b4856f1076) (w 0x67c1c2401794ee 0xa3c00540438f16 0xc04430400b812a 0x20ec442805d0016)) (q (w 0x2e00b8009000a 0x5e0848923004d 0xfb2013c0090675 0x2a02bc28f088a) (w 0x1df400b400b804e 0x244c0821109c2 0x5cc2a7857a802f 0x8442708125150a))) (q (q (w 0x11ec0048981000a 0x160058003002e 0x2641e8a531141 0x512005c0c901f5) (w 0xd0c00bc247016a 0x1464b85c9004f 0x28c061800a80bb 0x221464b805d008e)) (q (w 0x2c2404680388017 0x221444a88611076 0xc00580050862 0x22466b89428073) (w 0x109c34885650ad6 0xd400c87570852 0x21842938aa104e2 0x219c44288b5112a)))) (q (q (q (w 0x2c38880050862 0x325c0018039023a 0x93c01780168017 0x7c1a888851076) (w 0x3da00bc00b000a 0x161429486930d22 0x2a445f846d0bb6 0x24400086f90dde)) (q (w 0x107c25384a9068e 0xdc086802f00d6 0x1c4423c853d1076 0x325c29388670016) (w 0x5c4428005116a 0xf7444f40018006 0xf0c06288bf1b5e 0x22144308c970002))) (q (q (w 0x2c0028017116a 0x1401340018006 0xac462d801c8017 0xd4412381fb019e) (w 0xc00283cd016a 0x50400583d0802f 0x4ac0d740198b92 0x6f40be80870d96)) (q (w 0x204067834b08a2 0x14584801d8b92 0xb7a013c03d0002 0x11c013402f8156) (w 0x29c406a81da804f 0xde2b68c390f16 0x1444185270039 0xe60408a82803b))))) (q (q (q (q (w 0x215c032819100a5 0x32443e801d0072 0x79c35a803a803b 0x20402981850186) (w 0x76c017885a8077 0x30e448d8385047a 0x32401c803b0706 0x7600e81d906ce)) (q (w 0x21f404185a10b21 0x21c48f402f8102 0x2d41a88039013a 0xc0408005079a) (w 0xe41d188568073 0x26e433d8803103a 0xbc61c8c4d0ea2 0x21f42b68a5910fe))) (q (q (w 0x4c2017c003003a 0x1a5a01dc33107da 0x340401a881f0202 0xec448885b0006) (w 0x33439783830446 0x2964538874d1372 0x33c1a580010ada 0xbc00e80810072)) (q (w 0xbc01b8001004e 0x760138001003a 0xf0c00f808100f5 0x4013801d0006) (w 0x2e2e4800a8003 0x70200bc01f002d 0x224a00ec34b0002 0x23bc1c284e7022a)))) (q (q (q (w 0x20e442f80d10056 0x1ca00fc77d000a 0xc7c14882f7000e 0x6dc15983c1122a) (w 0x133c273848b0062 0x91c363824b08ae 0x1df405a81fb0056 0x1e001834b019e)) (q (w 0x400f863310c2 0x1a00fc003003a 0x7c45b88630c66 0x221400e8001000a) (w 0x7e00280750006 0x7c00bc01710c1 0x15040d58218803f 0x1b1c34780590eb6))) (q (q (w 0x272462684b50cde 0xc385872d0e9a 0x21841a880b50efa 0x14200fc01f0002) (w 0x1c0054027800a 0x1444188570c66 0x9c0a540078006 0x15bc0ee400b8002)) (q (w 0x29dc4e4804d0ad2 0x1c00e800b10be 0x1400f84fb1266 0xe12003c0030002) (w 0x224c068804b0dbe 0x2272005c0031066 0x24a00ec83914a6 0x11b461e81750eae))))))))) (q (q (q (q (q (w 0x1c2c441883110fa 0xc00284fb1266 0x8ac00787f8805f 0x313453b8a4111de) (w 0x1fe2007c9c90cf6 0x1d642c5800f0016 0x19bc33d86c70d1e 0xbc4e48a77189a)) (q (w 0x1df4002870b0e5a 0x2d41a880270006 0x344021400b8002 0x19d433d8e050ff2) (w 0x1cb44e4846d0e9a 0x2c42b885f105e 0x13ec499870b0002 0xc0038005003e))) (q (q (w 0x2e2d080da800f 0x994078402790ae 0xd043618457029e 0x174426781610906) (w 0xf0c02d857f0b9e 0x2724337800f10b2 0x11b453b85631c0a 0x374433885f0a42)) (q (w 0x5c0fe870b000a 0x1c00180270efa 0x22d2003c001003e 0x32641c4400f800a) (w 0xb740eb80570446 0x33c3be83310b5a 0x399402440178696 0x75c41d872d01a2)))) (q (q (q (w 0x3c3be834b002e 0x5e44280070002 0x7dc5c580050051 0xd9c0e4872d0526) (w 0xe2433a867b06be 0x5c1188e510706 0x5e0038001110a 0x1df414982dd00c9)) (q (w 0x7e0fe834b037e 0xd2c0e681bf01cd 0x55200fc01f03fa 0xa8a013c0050a62) (w 0x228444e846d0a42 0xf0c03080270186 0x1df4385800506ce 0x19ec33a81c90006))) (q (q (w 0xe2453b835f1392 0x221411883831402 0x40018635003e 0x42a003c017000e) (w 0x26404f86f70dce 0x8c12384e7008a 0x33c04b80b50056 0x6471c8858802f)) (q (w 0x1c00b882f110a 0x3b426a40198002 0x75c529885b003f 0x5c417801900da) (w 0x400380970696 0x4b40934017910a 0x400b88850296 0x2184003800101ca))))) (q (q (q (q (w 0x137408f86ca802f 0x221c05083230266 0x9c46758191197a 0xc441883110fa) (w 0x388c64c83848033 0x25c09b834b0b5a 0x25c1e8801902da 0x400380170526)) (q (w 0x1be459b4019800a 0x8e1c8820d01e6 0xd6436d801b1715 0x7dc04b817f1236) (w 0x22140038001002e 0x1b404b801e8037 0x15bc0268e34803f 0x30dc538874b0012))) (q (q (w 0xe241c280230db6 0xc0688d79007e 0x11e400f801d1076 0x1403a806d012e) (w 0xc0441d40098006 0x64442801b0012 0x260008007002e 0x6ba005c2930015)) (q (w 0xc47086dd0692 0x5c0a18886802f 0x2c42b82710322 0x21f40028883012e) (w 0x25c541400b8006 0x66430801783fa 0x4cc25380d70269 0xee427384dd010a)))) (q (q (q (w 0x6bc0088099019e 0x225400180350d1e 0x524008c0970032 0x216200cc00b002e) (w 0x5c008801902da 0x400480070016 0x2c0fe80208017 0x600080070012)) (q (w 0xe3a003c25d01e9 0xb40f48179190a 0x325c00080410182 0x1a004c00101f2) (w 0x10400280cf0696 0x406080250486 0x1cb4119883a800f 0x1c138800f0c6e))) (q (q (w 0x325c0018009112a 0x1cb452b800100aa 0x260198000800f 0x2003c0070efa) (w 0x13c003c0070136 0x2e3968a570002 0x81400a813f08a5 0x1c1dd800506a2)) (q (w 0x65c09c400f8002 0x3c4338a570e56 0xe6c0028081001a 0x2c0368b9304d2) (w 0x1df40018001000e 0x130012 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h33 h42 h56 h58 h60 h62 h64 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449577 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3701,(R u1 Z6 1),(R u1 Z6 1)⟩,Z806,Z1538,Z2590⟩,⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,Z950,Z1822,(R u120 Z2783 120)⟩,⟨(R Z515 u3 3),(R u7 Z1132 7),Z2188,(R u121 Z2944 121)⟩,⟨(R (R Z676 u30 30) u142 142),Z1296,Z2383,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,Z859,Z1566,Z2642⟩,⟨⟨(R u71 Z369 71),Z4057,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨Z548,(R Z1177 u95 95),(R u60 Z2231 60),(R u121 Z3038 121)⟩,⟨(R u7 Z716 7),Z1358,Z2424,Z3384⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3960,(R Z162 u3 3),(R Z162 u3 3)⟩,Z884,Z1646,(R u120 Z2674 120)⟩,⟨⟨(R u65 Z428 65),(R (R Z4133 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1046 u5 5),(R u101 Z1936 101),(R u120 Z2903 120)⟩,⟨Z584,(R u120 Z1217 120),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨Z764,Z1425,Z2465,Z3472⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z3990 u42 42) u106 106),(R Z269 u5 5),(R Z269 u5 5)⟩,Z909,Z1750,(R u37 Z2714 37)⟩,⟨Z477,Z1089,(R u120 Z2054 120),(R u57 Z2928 57)⟩,⟨Z626,(R u57 Z1245 57),Z2325,(R (R Z3236 u64 64) u191 191)⟩,⟨Z785,(R (R Z1472 u30 30) u157 157),(R u57 Z2503 57),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),(R Z1551 u126 126),Z2594⟩,⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,Z961,(R Z1843 u164 164),(R u120 Z2795 120)⟩,⟨Z523,(R u7 Z1141 7),(R Z2195 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z689,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2392,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,Z868,Z1572,Z2646⟩,⟨⟨(R u1 Z389 1),Z4064,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1000,Z1905,Z2850⟩,⟨Z559,Z1187,Z2241,(R Z3050 u124 124)⟩,⟨(R u7 Z723 7),(R (R Z1365 u28 28) u155 155),(R Z2432 u103 103),Z3390⟩⟩,⟨⟨⟨Z179,Z3965,Z179,Z179⟩,Z894,Z1651,(R u120 Z2680 120)⟩,⟨⟨Z441,Z4141,Z441,Z441⟩,Z1053,(R u101 Z1940 101),(R u120 Z2908 120)⟩,⟨Z593,Z1222,(R u37 Z2287 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z770,Z1432,Z2479,Z3505⟩⟩,⟨⟨⟨Z289,Z3998,Z289,Z289⟩,Z917,(R (R Z1763 u97 97) u106 106),(R u101 Z2736 101)⟩,⟨(R Z488 u106 106),Z1105,(R Z2059 u103 103),(R u121 Z2932 121)⟩,⟨Z637,(R u57 Z1253 57),(R u62 Z2339 62),Z3254⟩,⟨Z791,(R Z1495 u95 95),(R u121 Z2523 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z833 u145 145),Z1557,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z343 7),Z4034,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z969 u67 67),Z1852,Z2817⟩,⟨Z531,(R u7 Z1148 7),Z2218,(R u57 Z3010 57)⟩,⟨Z702,Z1336,(R Z2404 u39 39),Z3327⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z875,Z1606,Z2651⟩,⟨⟨(R u1 Z398 1),Z4073,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1018,(R u37 Z1910 37),(R u120 Z2890 120)⟩,⟨(R (R Z572 u28 28) u140 140),Z1199,Z2256,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z736 71),(R Z1389 u95 95),Z2437,Z3424⟩⟩,⟨⟨⟨Z184,Z3974,Z184,Z184⟩,Z901,(R Z1656 u95 95),Z2689⟩,⟨⟨Z452,Z4161,Z452,Z452⟩,Z1060,Z2022,(R u57 Z2919 57)⟩,⟨Z597,(R u120 Z1226 120),(R u101 Z2307 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z774,(R Z1444 u124 124),Z2485,Z3521⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,Z926,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u62 Z2758 62)⟩,⟨Z496,Z1114,(R (R Z2086 u33 33) u42 42),(R u121 Z2936 121)⟩,⟨Z652,(R u121 Z1270 121),(R Z2351 u42 42),(R Z3261 u95 95)⟩,⟨Z797,(R Z1499 u95 95),Z2548,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z849 65),Z1562,(R Z2620 u179 179)⟩,⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,Z982,Z1869,(R u120 Z2833 120)⟩,⟨(R Z541 u67 67),(R u71 Z1165 71),Z2222,(R u57 Z3014 57)⟩,⟨(R u7 Z707 7),Z1340,Z2414,Z3372⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z879,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z415 65),Z4108,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1022,(R u101 Z1932 101),(R u120 Z2895 120)⟩,⟨Z577,Z1210,(R (R Z2272 u106 106) u124 124),(R u57 Z3118 57)⟩,⟨(R u71 Z749 71),(R Z1393 u95 95),(R (R Z2458 u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3982,(R Z188 u67 67),(R Z188 u67 67)⟩,Z905,Z1724,(R u37 Z2703 37)⟩,⟨(R Z465 u42 42),(R Z1072 u69 69),(R (R Z2035 u39 39) u56 56),(R u57 Z2924 57)⟩,⟨Z609,Z1235,(R u101 Z2316 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z778,(R (R Z1468 u30 30) u157 157),(R u57 Z2490 57),Z3548⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4012,(R u7 Z304 7),(R u7 Z304 7)⟩,Z944,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u62 Z2771 62)⟩,⟨Z503,Z1126,(R (R Z2112 u97 97) u106 106),(R u121 Z2940 121)⟩,⟨Z661,(R u121 Z1277 121),(R (R Z2378 u106 106) u126 126),(R u120 Z3299 120)⟩,⟨Z801,Z1531,(R (R Z2565 u58 58) u178 178),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3703,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z808,Z1540,Z2591⟩,⟨⟨(R u71 Z330 71),Z4022,(R u71 Z330 71),(R u71 Z330 71)⟩,Z952,(R Z1839 u164 164),Z2786⟩,⟨(R Z519 u3 3),(R u7 Z1135 7),(R Z2191 u171 171),(R u121 Z2945 121)⟩,⟨Z680,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2385,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,Z864,Z1568,Z2643⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2841 120)⟩,⟨Z551,Z1182,Z2232,(R u121 Z3039 121)⟩,⟨(R u7 Z719 7),(R (R Z1362 u28 28) u155 155),Z2427,Z3385⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3962,(R Z163 u3 3),(R Z163 u3 3)⟩,Z887,Z1647,Z2676⟩,⟨⟨(R u65 Z431 65),(R (R Z4134 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1047 u5 5),(R u101 Z1937 101),(R u120 Z2904 120)⟩,⟨Z588,Z1219,(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨Z765,Z1426,Z2468,Z3488⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3991,(R Z270 u5 5),(R Z270 u5 5)⟩,Z910,Z1754,(R u37 Z2716 37)⟩,⟨Z478,(R (R Z1097 u30 30) u150 150),Z2055,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z628,(R u57 Z1248 57),Z2329,Z3239⟩,⟨Z787,(R Z1473 u157 157),(R Z2511 u33 33),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3752,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z817 1),Z1554,Z2600⟩,⟨⟨(R u7 Z340 7),Z4028,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z964 u67 67),(R Z1844 u164 164),Z2798⟩,⟨Z525,(R u7 Z1143 7),Z2203,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z696,Z1329,Z2394,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z869,Z1574,Z2647⟩,⟨⟨(R u1 Z392 1),(R (R Z4070 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1005,(R u37 Z1906 37),(R Z2858 u103 103)⟩,⟨(R (R Z569 u28 28) u140 140),Z1193,(R u60 Z2242 60),Z3105⟩,⟨(R u7 Z725 7),(R (R Z1366 u28 28) u155 155),(R Z2433 u103 103),Z3412⟩⟩,⟨⟨⟨Z181,Z3968,Z181,Z181⟩,Z895,(R Z1653 u95 95),Z2683⟩,⟨⟨Z443,Z4142,Z443,Z443⟩,Z1054,(R u101 Z1941 101),(R u120 Z2909 120)⟩,⟨Z594,(R u120 Z1223 120),(R u37 Z2290 37),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z771,Z1434,Z2482,Z3506⟩⟩,⟨⟨⟨Z290,Z3999,Z290,Z290⟩,Z919,Z1765,(R u101 Z2742 101)⟩,⟨(R Z490 u106 106),Z1109,Z2064,(R u121 Z2933 121)⟩,⟨Z641,(R u57 Z1254 57),(R u62 Z2343 62),Z3258⟩,⟨Z794,(R Z1496 u95 95),(R u121 Z2525 121),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),Z1558,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z344 7),Z4038,(R u7 Z344 7),(R u7 Z344 7)⟩,Z970,Z1853,Z2824⟩,⟨Z535,(R u7 Z1149 7),Z2219,(R u57 Z3011 57)⟩,⟨Z703,Z1337,(R Z2408 u39 39),Z3328⟩⟩,⟨⟨⟨Z153,Z3943,Z153,Z153⟩,Z876,Z1614,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z401 1),Z4078,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1019,(R u37 Z1911 37),(R u120 Z2891 120)⟩,⟨Z573,(R Z1205 u56 56),Z2258,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u71 Z740 71),(R Z1390 u95 95),Z2439,Z3425⟩⟩,⟨⟨⟨Z185,Z3975,Z185,Z185⟩,Z902,(R Z1657 u95 95),(R u120 Z2692 120)⟩,⟨Z454,Z1064,Z2026,(R u57 Z2920 57)⟩,⟨Z598,(R u120 Z1227 120),(R u101 Z2310 101),Z3211⟩,⟨Z775,(R Z1445 u124 124),Z2486,Z3524⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4008 u42 42) u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z932,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2760⟩,⟨Z497,Z1123,(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨Z653,(R u121 Z1271 121),Z2359,(R Z3262 u95 95)⟩,⟨Z798,Z1527,Z2554,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z851 65),Z1563,Z2630⟩,⟨⟨(R u71 Z366 71),Z4050,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z991 u28 28) u148 148),Z1870,(R u120 Z2834 120)⟩,⟨(R Z545 u67 67),(R u71 Z1167 71),Z2223,(R u57 Z3015 57)⟩,⟨(R u7 Z710 7),Z1341,Z2415,Z3373⟩⟩,⟨⟨⟨Z159,(R (R Z3951 u42 42) u106 106),Z159,Z159⟩,Z880,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z418 65),Z4109,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1023,(R u101 Z1933 101),(R u120 Z2896 120)⟩,⟨Z578,(R u120 Z1212 120),(R (R Z2273 u106 106) u124 124),(R u57 Z3123 57)⟩,⟨(R Z754 u95 95),Z1421,(R (R Z2459 u64 64) u176 176),Z3446⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3983,(R Z189 u67 67),(R Z189 u67 67)⟩,Z906,Z1728,(R u37 Z2706 37)⟩,⟨Z467,(R Z1075 u69 69),(R u120 Z2049 120),(R u57 Z2925 57)⟩,⟨Z618,(R u57 Z1239 57),(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z779,(R (R Z1469 u30 30) u157 157),(R u57 Z2493 57),Z3550⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4016,(R u7 Z314 7),(R u7 Z314 7)⟩,Z945,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u62 Z2773 62)⟩,⟨Z509,Z1127,Z2170,(R u121 Z2941 121)⟩,⟨Z665,(R u121 Z1279 121),(R (R Z2380 u106 106) u126 126),Z3300⟩,⟨Z802,Z1532,Z2582,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,Z1543,Z2592⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z4025 u42 42) u106 106),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z956,(R Z1840 u164 164),(R u120 Z2791 120)⟩,⟨Z520,(R u7 Z1137 7),(R Z2193 u171 171),(R u121 Z2981 121)⟩,⟨Z685,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2388,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,Z865,Z1569,Z2644⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,Z997,(R u101 Z1901 101),Z2843⟩,⟨Z553,Z1183,(R u60 Z2233 60),(R u121 Z3040 121)⟩,⟨(R u7 Z720 7),(R (R Z1363 u28 28) u155 155),(R Z2429 u103 103),Z3386⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3963,(R Z164 u3 3),(R Z164 u3 3)⟩,Z891,Z1649,Z2677⟩,⟨⟨Z436,(R (R Z4135 u42 42) u106 106),Z436,Z436⟩,Z1050,(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨Z591,Z1220,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨Z768,Z1428,Z2470,Z3500⟩⟩,⟨⟨⟨Z285,Z3993,Z285,Z285⟩,Z911,Z1757,(R u37 Z2719 37)⟩,⟨Z480,(R (R Z1098 u30 30) u150 150),(R u120 Z2056 120),(R u121 Z2930 121)⟩,⟨Z631,(R u57 Z1250 57),(R u62 Z2332 62),Z3245⟩,⟨Z788,Z1493,(R u121 Z2516 121),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3753,Z35,Z35⟩,(R u1 Z823 1),Z1555,Z2606⟩,⟨⟨(R u7 Z341 7),Z4029,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z966 u67 67),Z1845,(R Z2804 u126 126)⟩,⟨Z526,(R u7 Z1145 7),Z2214,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z699,Z1331,Z2395,Z3324⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,Z871,Z1577,(R u60 Z2649 60)⟩,⟨⟨(R u1 Z395 1),Z4071,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1009,(R u37 Z1907 37),(R u120 Z2887 120)⟩,⟨(R (R Z570 u28 28) u140 140),Z1194,(R u60 Z2243 60),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z728 u143 143),Z1381,(R Z2434 u103 103),Z3415⟩⟩,⟨⟨⟨Z182,(R (R Z3971 u42 42) u106 106),Z182,Z182⟩,Z897,(R Z1654 u95 95),(R u120 Z2685 120)⟩,⟨⟨Z446,Z4146,Z446,Z446⟩,Z1056,Z1957,(R u120 Z2910 120)⟩,⟨Z595,(R u120 Z1224 120),(R u37 Z2291 37),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z772,Z1437,Z2483,Z3517⟩⟩,⟨⟨⟨Z291,Z4001,Z291,Z291⟩,Z921,Z1773,Z2748⟩,⟨(R Z491 u106 106),Z1110,(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨Z644,(R u121 Z1265 121),(R u62 Z2345 62),(R Z3259 u95 95)⟩,⟨Z795,(R Z1497 u95 95),(R u121 Z2529 121),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z843 65),Z1559,(R Z2618 u179 179)⟩,⟨⟨(R u71 Z362 71),(R (R Z4041 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z971,Z1865,(R (R Z2829 u39 39) u56 56)⟩,⟨Z538,(R u71 Z1158 71),Z2220,(R u57 Z3012 57)⟩,⟨Z704,Z1338,Z2411,Z3351⟩⟩,⟨⟨⟨Z155,Z3944,Z155,Z155⟩,Z877,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2656 60)⟩,⟨⟨(R u1 Z402 1),(R (R Z4105 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1020,(R u37 Z1913 37),(R u120 Z2892 120)⟩,⟨Z574,(R Z1206 u56 56),Z2267,(R u57 Z3116 57)⟩,⟨(R u71 Z742 71),Z1391,Z2450,Z3427⟩⟩,⟨⟨⟨Z186,Z3979,Z186,Z186⟩,Z903,Z1658,(R Z2697 u124 124)⟩,⟨Z457,Z1067,Z2029,(R u57 Z2922 57)⟩,⟨Z599,(R u120 Z1228 120),(R u101 Z2311 101),Z3226⟩,⟨Z776,(R Z1446 u124 124),Z2487,Z3545⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4009,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z938 u3 3),Z1799,(R u62 Z2762 62)⟩,⟨Z499,Z1124,(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨Z656,(R u121 Z1274 121),Z2370,(R Z3263 u95 95)⟩,⟨Z799,Z1528,(R (R Z2562 u58 58) u178 178),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z853 65),Z1564,Z2633⟩,⟨⟨(R u71 Z367 71),Z4053,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1885 37),(R u120 Z2836 120)⟩,⟨Z546,(R u71 Z1171 71),(R u60 Z2229 60),(R u121 Z3036 121)⟩,⟨(R u7 Z713 7),Z1353,Z2418,Z3380⟩⟩,⟨⟨⟨Z160,Z3952,Z160,Z160⟩,Z881,Z1643,Z2663⟩,⟨⟨(R u65 Z422 65),Z4113,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1025,(R u101 Z1934 101),(R u120 Z2900 120)⟩,⟨Z579,Z1213,(R (R Z2275 u106 106) u124 124),(R u121 Z3142 121)⟩,⟨Z758,Z1422,(R (R Z2460 u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3984,(R Z190 u67 67),(R Z190 u67 67)⟩,Z907,(R (R Z1734 u33 33) u42 42),(R u37 Z2710 37)⟩,⟨Z469,Z1076,(R u120 Z2051 120),(R u57 Z2926 57)⟩,⟨(R Z621 u5 5),(R u57 Z1242 57),(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z780,(R (R Z1470 u30 30) u157 157),(R u57 Z2497 57),Z3608⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4017,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z947,Z1818,(R Z2776 u56 56)⟩,⟨Z512,Z1128,Z2183,(R u121 Z2942 121)⟩,⟨(R (R Z673 u30 30) u142 142),(R u121 Z1280 121),(R (R Z2381 u106 106) u126 126),(R u120 Z3310 120)⟩,⟨Z803,Z1534,Z2588,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,(R Z1550 u126 126),Z2593⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,Z958,(R Z1842 u164 164),(R u120 Z2792 120)⟩,⟨Z522,(R u7 Z1139 7),(R Z2194 u171 171),Z2999⟩,⟨Z687,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2389,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z866,Z1571,Z2645⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,Z999,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2847⟩,⟨Z557,Z1184,(R u60 Z2240 60),(R u121 Z3041 121)⟩,⟨(R u7 Z722 7),(R (R Z1364 u28 28) u155 155),(R Z2430 u103 103),Z3388⟩⟩,⟨⟨⟨Z178,Z3964,Z178,Z178⟩,Z892,Z1650,(R u120 Z2679 120)⟩,⟨⟨Z440,(R (R Z4139 u42 42) u106 106),Z440,Z440⟩,Z1051,(R u101 Z1939 101),(R u120 Z2907 120)⟩,⟨Z592,(R u120 Z1221 120),(R u37 Z2285 37),(R u62 Z3166 62)⟩,⟨Z769,Z1431,Z2478,Z3501⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,Z915,(R (R Z1760 u97 97) u106 106),(R u101 Z2729 101)⟩,⟨Z483,Z1103,(R u120 Z2057 120),(R u121 Z2931 121)⟩,⟨Z635,(R u57 Z1251 57),Z2333,Z3251⟩,⟨Z790,(R Z1494 u95 95),(R u121 Z2519 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z825 1),Z1556,Z2613⟩,⟨⟨(R u7 Z342 7),Z4033,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z967 u67 67),Z1848,Z2806⟩,⟨Z529,(R u7 Z1146 7),Z2217,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z701,Z1335,Z2401,Z3325⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,Z873,Z1579,Z2650⟩,⟨⟨(R u1 Z396 1),Z4072,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1017,(R u37 Z1908 37),(R u120 Z2889 120)⟩,⟨(R (R Z571 u28 28) u140 140),Z1196,Z2254,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z733 71),(R Z1388 u95 95),Z2435,Z3420⟩⟩,⟨⟨⟨Z183,Z3972,Z183,Z183⟩,Z899,(R Z1655 u95 95),(R u120 Z2686 120)⟩,⟨⟨Z451,Z4157,Z451,Z451⟩,Z1058,Z2011,(R u120 Z2911 120)⟩,⟨Z596,Z1225,(R u101 Z2304 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z773,(R Z1443 u124 124),Z2484,Z3519⟩⟩,⟨⟨⟨Z292,Z4002,Z292,Z292⟩,Z922,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2753⟩,⟨Z493,Z1112,(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨(R Z647 u69 69),(R u121 Z1268 121),(R u62 Z2349 62),(R Z3260 u95 95)⟩,⟨Z796,Z1498,Z2541,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z845 65),Z1560,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z364 71),Z4042,(R u71 Z364 71),(R u71 Z364 71)⟩,Z976,Z1867,(R (R Z2830 u39 39) u56 56)⟩,⟨(R Z540 u67 67),(R u71 Z1161 71),Z2221,(R u57 Z3013 57)⟩,⟨Z705,Z1339,Z2412,Z3352⟩⟩,⟨⟨⟨Z157,Z3945,Z157,Z157⟩,Z878,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2657⟩,⟨⟨(R Z410 u137 137),Z4106,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1021,(R u37 Z1915 37),(R u120 Z2894 120)⟩,⟨Z576,Z1209,(R (R Z2270 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨(R u71 Z746 71),(R Z1392 u95 95),(R (R Z2456 u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,Z904,Z1712,Z2700⟩,⟨(R Z462 u42 42),(R Z1070 u69 69),(R (R Z2034 u39 39) u56 56),(R u57 Z2923 57)⟩,⟨Z605,Z1229,(R u101 Z2313 101),Z3231⟩,⟨Z777,Z1447,Z2488,Z3547⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4011,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z940 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u62 Z2770 62)⟩,⟨Z500,Z1125,(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨Z659,(R u121 Z1276 121),(R (R Z2376 u106 106) u126 126),(R u120 Z3298 120)⟩,⟨Z800,Z1529,(R (R Z2563 u58 58) u178 178),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z856 65),Z1565,Z2641⟩,⟨⟨(R u71 Z368 71),(R (R Z4056 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z994 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2837 120)⟩,⟨Z547,(R u71 Z1174 71),Z2230,(R u121 Z3037 121)⟩,⟨(R u7 Z714 7),Z1355,Z2420,Z3382⟩⟩,⟨⟨⟨Z161,Z3959,Z161,Z161⟩,Z882,Z1644,(R u60 Z2667 60)⟩,⟨⟨(R u65 Z424 65),(R (R Z4132 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1028,(R u101 Z1935 101),(R u120 Z2902 120)⟩,⟨Z583,(R u120 Z1215 120),Z2276,(R u121 Z3143 121)⟩,⟨Z761,Z1423,(R (R Z2461 u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,Z908,(R (R Z1737 u33 33) u42 42),(R u37 Z2712 37)⟩,⟨Z472,Z1083,(R u120 Z2053 120),(R u57 Z2927 57)⟩,⟨(R Z625 u5 5),(R u57 Z1244 57),(R u101 Z2322 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z782,(R (R Z1471 u30 30) u157 157),(R u57 Z2499 57),Z3610⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,Z1819,(R u120 Z2780 120)⟩,⟨(R Z514 u3 3),Z1129,Z2185,(R u121 Z2943 121)⟩,⟨(R (R Z675 u30 30) u142 142),Z1288,Z2382,(R (R Z3313 u124 124) u126 126)⟩,⟨Z804,Z1537,Z2589,Z3689⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
