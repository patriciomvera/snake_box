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
private def s2481022 : Store4 := (node (node (node (node (node (lf 1204357) (lf 3288719399) (lf 123710025113761) (lf 109963645616186)) (node (lf 99516071190675) (lf 531458844581576742) (lf 15906726117) (lf 99516071190675)) (node (lf 6375612447) (lf 1153027620096901280) (lf 16577781975) (lf 6375612447)) (node (lf 125906229436549) (lf 9076798002144061571270) (lf 102264782405656) (lf 125906229436549))) (node (node (lf 40134926082057) (lf 35737416605737) (lf 59380608049188) (lf 1884262)) (node (lf 118208171548823) (lf 106115288703145) (lf 140203773452463) (lf 118208171548823)) (node (lf 35736342700049) (lf 57180510822408) (lf 884828) (lf 35736342700049)) (node (lf 1035927981531652258) (lf 6510288921) (lf 109961632350236) (lf 1035927981531652258))) (node (node (lf 112710479126669) (lf 11879653521) (lf 9076870068535266394310) (lf 139653412798566)) (node (lf 101715094446217) (lf 1126002723126591642) (lf 1007667) (lf 101715094446217)) (node (lf 106113677861009) (lf 15906513101) (lf 17248821441) (lf 106113677861009)) (node (lf 8560118009301034123428) (lf 14967070875) (lf 126455112319016) (lf 8560118009301034123428))) (node (node (lf 11879456905) (lf 12550824083) (lf 128108608659657) (lf 11879456905)) (node (lf 51129505521685) (lf 35738356211759) (lf 9224480056518695862450) (lf 51129505521685)) (node (lf 55528894341157) (lf 15101206673) (lf 3277119) (lf 55528894341157)) (node (lf 59926672416811) (lf 1576329145255452702) (lf 1474612) (lf 59926672416811)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 8302034753247350751392) (lf 126456320278586)) (node (lf 99516071190661) (lf 828762948696850582) (lf 15906676909) (lf 99516071190661)) (node (lf 10805829787) (lf 125907840344261) (lf 1040507) (lf 10805829787)) (node (lf 56628540153895) (lf 9076798002144061472918) (lf 117657945423896) (lf 56628540153895))) (node (node (lf 92919001325701) (lf 106114751783085) (lf 9003074085041039229092) (lf 125357748158536)) (node (lf 118209782210711) (lf 864792845495992488) (lf 17248919729) (lf 118209782210711)) (node (lf 88521357631641) (lf 8560262142083443769540) (lf 572024230805094462) (lf 88521357631641)) (node (lf 216195324652584968) (lf 6510288969) (lf 126454307012636) (lf 216195324652584968))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 9076870068535266164902) (lf 918828891648401540)) (node (lf 7969822186296669536392) (lf 103916399665325) (lf 2007267) (lf 7969822186296669536392)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 3211535) (lf 7084274890716363292816)) (node (lf 8560118009301034107016) (lf 6510321693) (lf 102266124582956) (lf 8560118009301034107016))) (node (node (lf 7674638256168252833928) (lf 3557179412) (lf 128108608430249) (lf 7674638256168252833928)) (node (lf 121506572230797) (lf 69823350956063) (lf 974951) (lf 121506572230797)) (node (lf 99517413499043) (lf 14698569875) (lf 3318163) (lf 99517413499043)) (node (lf 95119232770189) (lf 140202833862871) (lf 125356405981236) (lf 95119232770189)))) (node (node (node (lf 11074117765) (lf 16040468655) (lf 9445746396616225063072) (lf 117660629778496)) (node (lf 810733704834072708) (lf 1107986675685179542) (lf 69826438291503) (lf 810733704834072708)) (node (lf 14966579355) (lf 112163609419908) (lf 17114816731) (lf 14966579355)) (node (lf 100617059377319) (lf 5973401673) (lf 139648178307096) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 12953460911) (lf 9003074085041038983332) (lf 125358687682646)) (node (lf 18143619768341) (lf 1531963) (lf 1153052362330144976) (lf 18143619768341)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 1153061709118619886) (lf 123705863954585)) (node (lf 468400752277356552) (lf 119311441666201) (lf 100066832859176) (lf 468400752277356552))) (node (node (lf 1433759) (lf 12282405043) (lf 57731273498697) (lf 1433759)) (node (lf 155033153011739) (lf 106115557138589) (lf 2023651) (lf 155033153011739)) (node (lf 15235063971) (lf 184724396580880) (lf 3277083) (lf 15235063971)) (node (lf 102816082665643) (lf 123709890863261) (lf 117659287601196) (lf 102816082665643))) (node (node (lf 14161207443) (lf 6936804533563976614036) (lf 15638012073) (lf 14161207443)) (node (lf 121508719730837) (lf 1581121) (lf 8523800663) (lf 121508719730837)) (node (lf 95119098552453) (lf 6174736404) (lf 3342703) (lf 95119098552453)) (node (lf 6936768500368374268044) (lf 140202699579551) (lf 109963377180726) (lf 6936768500368374268044)))) (node (node (node (lf 13221798021) (lf 1071953480082866342) (lf 15772475619) (lf 1638472)) (node (lf 87421443301523) (lf 101717107974297) (lf 17114718439) (lf 87421443301523)) (node (lf 35736342749209) (lf 15436677319) (lf 8255283293) (lf 35736342749209)) (node (lf 127005875364007) (lf 5973401673) (lf 100066027552796) (lf 127005875364007))) (node (node (lf 900803498022609028) (lf 12953460909) (lf 531485236149411878) (lf 126458870415456)) (node (lf 88520954929289) (lf 1126003273486450858) (lf 1153052362061512880) (lf 88520954929289)) (node (lf 123705863938201) (lf 1925339) (lf 1148555360443678942) (lf 123705863938201)) (node (lf 128105521160359) (lf 14967087323) (lf 109962437656616) (lf 128105521160359))) (node (node (lf 5435957257) (lf 12550856883) (lf 7047258185) (lf 5435957257)) (node (lf 120409073868947) (lf 35738356244535) (lf 2056403) (lf 120409073868947)) (node (lf 1351717) (lf 14027432081) (lf 3260715) (lf 1351717)) (node (lf 129205167022243) (lf 123160135041180) (lf 139649520484396) (lf 129205167022243))) (node (node (lf 1946361877) (lf 9002857884217955877012) (lf 16040943787) (lf 1946361877)) (node (lf 8117414155484147122316) (lf 106115557171361) (lf 7986667575) (lf 8117414155484147122316)) (node (lf 125905424130181) (lf 531476438982516758) (lf 92369177608216) (lf 125905424130181)) (node (lf 8707709974640019669132) (lf 123710025212121) (lf 126456051843126) (lf 8707709974640019669132))))) (node (node (node (node (lf 1335429) (lf 4228259887) (lf 123709890961617) (lf 117660227125306)) (node (lf 99516339626131) (lf 531458844581576726) (lf 15906726061) (lf 99516339626131)) (node (lf 4228112407) (lf 1153027620096835744) (lf 16577781943) (lf 4228112407)) (node (lf 8412490009117514285188) (lf 8191327264458147414166) (lf 105563317338136) (lf 8412490009117514285188))) (node (node (lf 1188972293469110281) (lf 35737416605713) (lf 6980149284) (lf 2080894)) (node (lf 118209782161559) (lf 106115288703129) (lf 1144045712696983726) (lf 118209782161559)) (node (lf 53330676293657) (lf 468422745127460872) (lf 2089087) (lf 53330676293657)) (node (lf 1384489) (lf 729161) (lf 117658213859356) (lf 1384489))) (node (node (lf 95118293049477) (lf 12953460881) (lf 9076870068535266394278) (lf 95118293049477)) (node (lf 6789122479188201341064) (lf 106115557187765) (lf 8188248114) (lf 6789122479188201341064)) (node (lf 123705863905425) (lf 14832738501) (lf 3350935) (lf 123705863905425)) (node (lf 8560081976655523119240) (lf 9224371956933029675162) (lf 139649252048936) (lf 8560081976655523119240))) (node (node (lf 14026940553) (lf 1482805) (lf 128108608659625) (lf 14026940553)) (node (lf 121506840682651) (lf 35738356211743) (lf 16443547829) (lf 121506840682651)) (node (lf 95119098552483) (lf 1008921229187940496) (lf 3350935) (lf 95119098552483)) (node (lf 59926672416805) (lf 123710025195735) (lf 109963242962996) (lf 59926672416805)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 9445746397716005191840) (lf 139650460008506)) (node (lf 99516339626117) (lf 1107986675685277862) (lf 15906480301) (lf 99516339626117)) (node (lf 10805829783) (lf 112713432342661) (lf 1007675) (lf 10805829783)) (node (lf 1324114369164197927) (lf 9076798001593970114710) (lf 123155503644696) (lf 1324114369164197927))) (node (node (lf 110511187370117) (lf 11879702701) (lf 8707908163813707907236) (lf 126457259802696)) (node (lf 963857191877664914) (lf 833265998702641304) (lf 17248886993) (lf 963857191877664914)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 572024230804963390) (lf 106113677910173)) (node (lf 468400752277372964) (lf 5973286937) (lf 139648446742556) (lf 468400752277372964))) (node (node (lf 148437157003280) (lf 3959857203) (lf 9076870067985174806694) (lf 148437157003280)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 2007251) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 14832738445) (lf 3260687) (lf 11208532131)) (node (lf 1400875) (lf 6510321693) (lf 105564659515436) (lf 1400875))) (node (node (lf 10134659219) (lf 29140413874196) (lf 15638241481) (lf 10134659219)) (node (lf 121508719730843) (lf 34638576148511) (lf 974935) (lf 121508719730843)) (node (lf 125905692565667) (lf 119861130453138) (lf 3342687) (lf 125905692565667)) (node (lf 130303739125901) (lf 123710025162911) (lf 102266795671606) (lf 130303739125901)))) (node (node (node (lf 13221601413) (lf 11745452199) (lf 15504023779) (lf 123158187999296)) (node (lf 1237015) (lf 1107986125593821334) (lf 201219084509230) (lf 1237015)) (node (lf 999887088878043286) (lf 125358017388676) (lf 17114816699) (lf 999887088878043286)) (node (lf 127005875314855) (lf 729175) (lf 92369446043676) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 106114751766697) (lf 1892455) (lf 126458199326806)) (node (lf 18143619751945) (lf 549473243359494186) (lf 1153052362330144944) (lf 18143619751945)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 1153061709118619870) (lf 123708011454623)) (node (lf 97318121824421) (lf 123709622395033) (lf 102265856147496) (lf 97318121824421))) (node (node (lf 11678236816) (lf 12550840499) (lf 7047274569) (lf 11678236816)) (node (lf 102815008792731) (lf 106115557073053) (lf 2023635) (lf 102815008792731)) (node (lf 11476983971) (lf 14027432137) (lf 3178785) (lf 11476983971)) (node (lf 129204361732267) (lf 123160135155916) (lf 123156845821996) (lf 129204361732267))) (node (node (lf 7748434236364146507923) (lf 9002857885867424759972) (lf 1049465172316979368) (lf 7748434236364146507923)) (node (lf 6936696433977169445004) (lf 4362584112) (lf 8523800631) (lf 6936696433977169445004)) (node (lf 125905692598437) (lf 720916) (lf 3187075) (lf 125905692598437)) (node (lf 8707709976289488486564) (lf 1144036915530088606) (lf 117659958689846) (lf 8707709976289488486564)))) (node (node (node (lf 7231862348606289805445) (lf 1450033) (lf 15504007331) (lf 1753174)) (node (lf 100615582834835) (lf 106115288719529) (lf 16040911023) (lf 100615582834835)) (node (lf 35736342732825) (lf 15436792007) (lf 999532) (lf 35736342732825)) (node (lf 819750800968704162) (lf 48934106505241) (lf 102265050841116) (lf 819750800968704162))) (node (node (lf 900812294115631236) (lf 11879686289) (lf 64878166204454) (lf 139653010145376)) (node (lf 119307817394327) (lf 1126003273486450842) (lf 1153051262549885104) (lf 119307817394327)) (node (lf 106113677893777) (lf 15705260236) (lf 17249067233) (lf 106113677893777)) (node (lf 128104447402121) (lf 14832853203) (lf 117659019165736) (lf 128104447402121))) (node (node (lf 3288604689) (lf 12282388643) (lf 7047258153) (lf 3288604689)) (node (lf 981871590655615122) (lf 35738356244527) (lf 2056371) (lf 981871590655615122)) (node (lf 29140078370853) (lf 15101206729) (lf 3178801) (lf 29140078370853)) (node (lf 1053937981860438178) (lf 1826911) (lf 100067638165556) (lf 1053937981860438178))) (node (node (lf 3556974613) (lf 9002857885867424645268) (lf 9224444023324234498218) (lf 3556974613)) (node (lf 8117414157133615890572) (lf 141300197728433) (lf 17114783975) (lf 8117414157133615890572)) (node (lf 99517413499013) (lf 64877092331542) (lf 94568200896536) (lf 99517413499013)) (node (lf 8707709976289488437388) (lf 123710025212113) (lf 139650191573046) (lf 8707709976289488437388))))) (node (node (node (node (lf 1335443) (lf 7449485359) (lf 123709890896033) (lf 123157785346106)) (node (lf 86321931657349) (lf 531454995955236886) (lf 130307900350637) (lf 86321931657349)) (node (lf 6375596055) (lf 1153027619828400288) (lf 16577650871) (lf 6375596055)) (node (lf 8412526037914533249156) (lf 9076798002144061571222) (lf 1245208) (lf 8412526037914533249156))) (node (node (lf 92918464454789) (lf 35737416572945) (lf 59380608049188) (lf 117661166649416)) (node (lf 100615985488019) (lf 101716973658265) (lf 16040960177) (lf 100615985488019)) (node (lf 87046200935750735069642768) (lf 468422745127460872) (lf 69826438225983) (lf 87046200935750735069642768)) (node (lf 26940786647049) (lf 5973286937) (lf 123155772080156) (lf 26940786647049))) (node (node (lf 112711552966797) (lf 7084346957107568115856) (lf 8781695141208057757862) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 2023669) (lf 7969714099905612644488)) (node (lf 123708011454617) (lf 15906480325) (lf 3326217) (lf 123708011454617)) (node (lf 8560118005452542083208) (lf 1810525) (lf 98967589650476) (lf 8560118005452542083208))) (node (node (lf 11879587985) (lf 29140480991253) (lf 15638257865) (lf 11879587985)) (node (lf 103914386186389) (lf 69823350956087) (lf 2023543) (lf 103914386186389)) (node (lf 99517145063587) (lf 14698602707) (lf 3178833) (lf 99517145063587)) (node (lf 97318390292645) (lf 140202833862875) (lf 117659824472116) (lf 97318390292645)))) (node (node (node (lf 13221568645) (lf 11879702699) (lf 9445746397716005126304) (lf 1572928)) (node (lf 702645114753925252) (lf 1107986675685277846) (lf 1067481769849749676) (lf 702645114753925252)) (node (lf 14966595743) (lf 125907571875973) (lf 8523833403) (lf 14966595743)) (node (lf 96218610196643) (lf 1777753) (lf 125354526933016) (lf 96218610196643))) (node (node (lf 110512261111941) (lf 106114751783081) (lf 9003056068993060733092) (lf 139651399532616)) (node (lf 963870386017198226) (lf 864792845495894168) (lf 17248886961) (lf 963870386017198226)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 140204578824415) (lf 123705863954589)) (node (lf 468396903785332744) (lf 123709622509769) (lf 94569274638376) (lf 468396903785332744))) (node (node (lf 1302673) (lf 3959873587) (lf 1908841) (lf 1302673)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 2007219) (lf 7969822190145161560200)) (node (lf 11476967587) (lf 8707854109071898083468) (lf 3293455) (lf 11476967587)) (node (lf 163830319906859) (lf 761885) (lf 1409068) (lf 163830319906859))) (node (node (lf 10403094675) (lf 3557064724) (lf 15638241449) (lf 10403094675)) (node (lf 121506840682645) (lf 69823216705591) (lf 974903) (lf 121506840682645)) (node (lf 125906229436579) (lf 6241853461) (lf 3285391) (lf 125906229436579)) (node (lf 97318390243469) (lf 140202833862815) (lf 105565330604086) (lf 97318390243469)))) (node (node (node (lf 11074183301) (lf 16040452267) (lf 15772459235) (lf 125357211287616)) (node (lf 30238650343447) (lf 106115288719541) (lf 16040943847) (lf 30238650343447)) (node (lf 1318945) (lf 127008023060679) (lf 16846250171) (lf 1318945)) (node (lf 127005338427555) (lf 5973401625) (lf 94568469331996) (lf 127005338427555))) (node (node (lf 110512261243017) (lf 11879686313) (lf 61029942616103) (lf 139652339056726)) (node (lf 396334361072549896) (lf 549473243359494170) (lf 1071986469257216176) (lf 396334361072549896)) (node (lf 88521223381137) (lf 1794253) (lf 1153061709118554334) (lf 88521223381137)) (node (lf 92919941079177) (lf 123159866687688) (lf 105564391079976) (lf 92919941079177))) (node (node (lf 1187857) (lf 12148170915) (lf 7047274537) (lf 1187857)) (node (lf 102814874558611) (lf 103915996946589) (lf 2023603) (lf 102814874558611)) (node (lf 15235113123) (lf 114912724066449) (lf 3277089) (lf 15235113123)) (node (lf 102815948431523) (lf 123160135155868) (lf 125355869110316) (lf 102815948431523))) (node (node (lf 1220629) (lf 9002857885867424759956) (lf 16040960235) (lf 1220629)) (node (lf 8117414157133615939732) (lf 4362584096) (lf 7986798679) (lf 8117414157133615939732)) (node (lf 99517145063557) (lf 1761367) (lf 3219847) (lf 99517145063557)) (node (lf 8707655931444491223180) (lf 1843297) (lf 123157516910646) (lf 8707655931444491223180)))) (node (node (node (lf 1122313) (lf 35737416622125) (lf 1053968771944571042) (lf 1835104)) (node (lf 118207768879251) (lf 106115288719513) (lf 17114718383) (lf 118207768879251)) (node (lf 35736342732817) (lf 1646665) (lf 999516) (lf 35736342732817)) (node (lf 1035923583082487970) (lf 5973401625) (lf 105563585773596) (lf 1035923583082487970))) (node (node (lf 86321394720901) (lf 106114751733905) (lf 531485236149411878) (lf 126459138850916)) (node (lf 88520954912905) (lf 1126003273486385306) (lf 1007735) (lf 88520954912905)) (node (lf 123705863938193) (lf 14027432133) (lf 17249067201) (lf 123705863938193)) (node (lf 128105521160329) (lf 16846135515) (lf 123156577386536) (lf 128105521160329))) (node (node (lf 5436088337) (lf 12282388627) (lf 7047028777) (lf 5436088337)) (node (lf 981886983952621714) (lf 35738356244511) (lf 1859763) (lf 981886983952621714)) (node (lf 55528357437477) (lf 123709085524113) (lf 3260721) (lf 55528357437477)) (node (lf 1053944579064422562) (lf 69825498701911) (lf 102266661453876) (lf 1053944579064422562))) (node (node (lf 3557007381) (lf 1499191) (lf 1941613) (lf 3557007381)) (node (lf 2214846491) (lf 869298094524989600) (lf 17114783959) (lf 2214846491)) (node (lf 125906229502117) (lf 531476438982516758) (lf 98966247473176) (lf 125906229502117)) (node (lf 1433647) (lf 141302345490653) (lf 105565599039546) (lf 1433647))))) (node (node (node (node (lf 10872832132) (lf 4228243495) (lf 9445746397716005191888) (lf 125356808634426)) (node (lf 99516339658901) (lf 100617327796375) (lf 15906676941) (lf 99516339658901)) (node (lf 6375858207) (lf 9445602263833815416992) (lf 2056315) (lf 6375858207)) (node (lf 1368103) (lf 9076770979996205891734) (lf 109961363914776) (lf 1368103))) (node (node (lf 110510650499205) (lf 11215841098488869093392) (lf 9003074085041039229124) (lf 123158724870216)) (node (lf 118209782145171) (lf 106115288604825) (lf 16040730801) (lf 118209782145171)) (node (lf 87046201075363972919820304) (lf 110514274869385) (lf 572024230805094494) (lf 87046201075363972919820304)) (node (lf 57727649128457) (lf 729113) (lf 125354795368476) (lf 57727649128457))) (node (node (lf 918820095555379332) (lf 1466419) (lf 9076843046387410583718) (lf 918820095555379332)) (node (lf 7969822190145161576596) (lf 106115557187741) (lf 2056437) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 13758931085) (lf 3162383) (lf 123708011454609)) (node (lf 8560118009301034123400) (lf 794717) (lf 100067101294636) (lf 8560118009301034123400))) (node (node (lf 14027202705) (lf 3557179428) (lf 15638257833) (lf 14027202705)) (node (lf 121506572230805) (lf 69823350956079) (lf 1040503) (lf 121506572230805)) (node (lf 125905424130211) (lf 14430134419) (lf 3277151) (lf 125905424130211)) (node (lf 97318390292621) (lf 123710025195679) (lf 123157382692916) (lf 97318390292621)))) (node (node (node (lf 10000375941) (lf 11879702695) (lf 9445746397715736690848) (lf 109964048269376)) (node (lf 810731505810817156) (lf 9076626847213796245654) (lf 1957999) (lf 810731505810817156)) (node (lf 10671579287) (lf 125907840311429) (lf 17114816747) (lf 10671579287)) (node (lf 100616656707747) (lf 6510288983) (lf 126454038577176) (lf 100616656707747))) (node (node (lf 92919001391241) (lf 11879702697) (lf 9003074083391570215076) (lf 123159664394326)) (node (lf 1253401) (lf 864792845361676440) (lf 15638077617) (lf 1253401)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 9445881521099734106334) (lf 106113677910169)) (node (lf 468400752277372936) (lf 123709622509721) (lf 98967321215016) (lf 468400752277372936))) (node (node (lf 1433745) (lf 1378133375436881971) (lf 7047274597) (lf 1433745)) (node (lf 1269787) (lf 106115557138605) (lf 2056439) (lf 1269787)) (node (lf 12013838499) (lf 1712209) (lf 3326223) (lf 12013838499)) (node (lf 96218878664867) (lf 123709890977949) (lf 109962706092076) (lf 96218878664867))) (node (node (lf 10403111059) (lf 101716973625493) (lf 128108474212521) (lf 10403111059)) (node (lf 103914386137229) (lf 96114251522628260181950494) (lf 8523800679) (lf 103914386137229)) (node (lf 99517413531813) (lf 753752) (lf 3309935) (lf 99517413531813)) (node (lf 130304812884109) (lf 140202699612375) (lf 1490998) (lf 130304812884109)))) (node (node (node (lf 13221666949) (lf 16040452263) (lf 15369789603) (lf 139650862661696)) (node (lf 47832447000599) (lf 101717107974313) (lf 17114718443) (lf 47832447000599)) (node (lf 35736342749213) (lf 14362935495) (lf 16846119099) (lf 35736342749213)) (node (lf 127005875298467) (lf 6510288983) (lf 98966515908636) (lf 127005875298467))) (node (node (lf 756688309946753156) (lf 106114751766673) (lf 64878568865895) (lf 125359358771296)) (node (lf 84122774184073) (lf 846779546229620890) (lf 1153052362329948336) (lf 84122774184073)) (node (lf 106113677893785) (lf 1925325) (lf 1153061708850118878) (lf 106113677893785)) (node (lf 97318121824393) (lf 119311374549144) (lf 1376296) (lf 97318121824393))) (node (node (lf 2214731785) (lf 12148170899) (lf 57731273269289) (lf 2214731785)) (node (lf 120409073885339) (lf 851282596235411612) (lf 2056419) (lf 120409073885339)) (node (lf 8338730055520019054755) (lf 15101206733) (lf 3309863) (lf 8338730055520019054755)) (node (lf 129205167038635) (lf 121510666272924) (lf 126455380754476) (lf 129205167038635))) (node (node (lf 29139004497941) (lf 9002839869819446395028) (lf 15906726059) (lf 29139004497941)) (node (lf 8117414157133615939724) (lf 4362469408) (lf 7986798647) (lf 8117414157133615939724)) (node (lf 125906229469349) (lf 64877494992983) (lf 85772107743256) (lf 125906229469349)) (node (lf 8707709976289488486540) (lf 436900847076180000) (lf 125356540198966) (lf 8707709976289488486540)))) (node (node (node (lf 40133852274697) (lf 35737416622121) (lf 7248609381) (lf 1867876)) (node (lf 100615985504407) (lf 101717107875993) (lf 140203773485287) (lf 100615985504407)) (node (lf 53330676293661) (lf 57180510879817) (lf 8188166236) (lf 53330676293661)) (node (lf 1035927981531660455) (lf 794713) (lf 1277980) (lf 1035927981531660455))) (node (node (lf 95118293082253) (lf 12953460905) (lf 64878568857638) (lf 139653278580836)) (node (lf 101715631349909) (lf 9224218816401005428890) (lf 974899) (lf 101715631349909)) (node (lf 123708011454621) (lf 14832771277) (lf 141304358772929) (lf 123708011454621)) (node (lf 6789194545579406164104) (lf 14832853147) (lf 125355600674856) (lf 6789194545579406164104))) (node (node (lf 10805715081) (lf 12550824099) (lf 15638257893) (lf 10805715081)) (node (lf 1286173) (lf 69823350956091) (lf 1728691) (lf 1286173)) (node (lf 55528894308389) (lf 14027399313) (lf 3195187) (lf 55528894308389)) (node (lf 1417261) (lf 1576312652513853470) (lf 105565196386356) (lf 1417261))) (node (node (lf 86321931657363) (lf 34638307581975) (lf 7315693613) (lf 86321931657363)) (node (lf 4228128799) (lf 1153027620096901296) (lf 17114783927) (lf 4228128799)) (node (lf 125905692565637) (lf 122609976533143) (lf 100065759117336) (lf 125905692565637)) (node (lf 3288719403) (lf 123710025212065) (lf 1523770) (lf 3288719403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190e2338193038d 0x19160b28175000d 0x191e169813f0605 0x192609e812d00a5) (w 0x192e28785110675 0x89c2a385730ab5 0x142c28d455b8096 0x193e23e851a8c9b)) (q (w 0x9a2328c33907ad 0x92c13346538492 0x5460a8841c8cab 0xbd20aec15d0841) (w 0x92c134441d8246 0x19660af82668caf 0x196e244817d0851 0x14a32ec47d0a3d))) (q (q (w 0xc0a32fc133028e 0x54c0d046618472 0x19960b082668cc7 0x99a333c03f00d1) (w 0x150c2a7466982b6 0xfc0fd45438096 0x11f41e285208a9f 0x19b623686288cd7)) (q (w 0xdc2337c0d30575 0x11543154671879a 0x99c0ac81c88ce7 0x19de1e6851c8ceb) (w 0xcea1cec39d0c49 0x1a33cc3d1079e 0xf6c293467b84ba 0xf2408f83f68cfb)))) (q (q (q (w 0x19fe11f84b8823f 0x1a0615182a50b69 0x1a0e2da81450b79 0x1562336c66d0b71) (w 0x108a2a8c5510ada 0xd6c1984559889e 0x95c04082748d0b 0x1a2627e83848d0f)) (q (w 0x8e41ad85410975 0xe4c1b9468b8912 0xcbc19e83128d1b 0x954139468f8662) (w 0x5960b282728d23 0x71a349c22d00a5 0xa4234ac22d0322 0x64434bc28909aa))) (q (q (w 0x9ae124826a8d33 0x1a6e0c7825b051d 0x14720c6c18d0385 0x63c003469d8a16) (w 0x1a8623f851a8d3f 0x14041c346a38a12 0x64c0e246a5862a 0x163c18a85888d4f)) (q (w 0xa32354c4e909d6 0x59c0e246ab89fe 0x98412f80068d5b 0x8d40b981c88d5f) (w 0x1ace0ea81f28d63 0x72235ac19100a5 0x104235bc1c70296 0xaea35cc35b0766))))) (q (q (q (q (w 0xa342e346bb8212 0x1afe09c80c48d7b 0x14a360c1d5057d 0x96c33d46c381a6) (w 0xfa427e85328d8b 0x1b260bb82768d8f 0xaea365c1eb01ed 0x5dc13c46cd8592)) (q (w 0x93416c82b48d9f 0x1b4e0ea82b68da3 0x1b0a36ac4170851 0x74415c46d783a2) (w 0x1b6433780528db3 0x1b76260851c8db7 0x1afa36fc2490b61 0x4e430946bf8766))) (q (q (w 0x8bc25c46e1826e 0xe941b946e3893a 0x16418f43a580f6 0x142428d40598642) (w 0xc6c23483168dcb 0x28c18a838688d3 0x19410880528dcf 0x90c11880528dd3)) (q (w 0x1bb611780528dd7 0xe02377c09f00a5 0x14da378c3e306ca 0x13ec25c86eb07da) (w 0x140ed46f38932 0xb5c08982c1015a 0xefc26a84ff0542 0x103429983050606)))) (q (q (q (w 0xc5a37ac3e50266 0x192c220852f07d2 0x1a37bc49909f6 0x14a37cc17f02d6) (w 0x1bee086806580ca 0xbbc2a5856d0ac1 0x94c13942ef8096 0x138c15185618586)) (q (w 0x1bfe15383048dfb 0x36a380c141047a 0xcea381c06d077e 0x9b2382c34908ee) (w 0x133413d470780f6 0x1184223427184e2 0x9ee2098501062a 0x19a2384c0a3051d))) (q (q (w 0xc34216470b8496 0x84c0a981dc8e1b 0x1c4602281fa8e1f 0x6fa389c4710975) (w 0x1ec1b940b98172 0x1c5e02280fa8e2b 0x10a238cc07501f5 0xa7c146471b88c6)) (q (w 0x190238fc0a30e3b 0x28c146472189d2 0x1c9605183868e47 0x17ea393c4d9099e) (w 0x117c214472989da 0x1cb60be82788e57 0x1cbe0bb82a104e5 0x372398c1930515)))))) (q (q (q (q (q (w 0x88417b41118222 0x15262a4804a8e67 0x1cd611b822900a5 0x1cba39bc24904cd) (w 0xb2c139472f89c6 0x1cee1c883728e73 0x1a39ec4c10a3d 0x1d06042873f80fe)) (q (w 0x9c23a1c4cf0515 0x131413b474585a2 0xa26144828d036a 0x14823a3c50b0d41) (w 0xb2413c474988fa 0x1dc134474b84a6 0x1d3e15082708e9b 0x142c3a8c3cb0a39))) (q (q (w 0x1d5603e83708ea7 0x17c00480bd0071 0x2f614d869880bf 0x1d5e27d84990881) (w 0x3ea3acc035038d 0x14aa3adc03f026a 0x35407a475d8a12 0x9ac00380750ebf)) (q (w 0x9ae0ac816302e2 0x76a3b0c1d502ad 0x1b74134476388f2 0x1d9e03d83708ecb) (w 0x1dae1e28769874e 0xdc23b6c23f0609 0x104c3ab476f878a 0x1dce284851c8ee3)))) (q (q (q (w 0xf523bac4bf04d1 0x1db219ac3d9066a 0x14f41538335026e 0xf66385860487ab) (w 0xf623bbc46b084d 0x4dc29e8301058e 0xf661ea85bd066a 0xf6414e87370be9)) (q (w 0x162c1ea85bd02b6 0x99a1eac76b0c26 0xce41e943d98dba 0x10c4264842a8ef3) (w 0x10c6153876c8857 0xf54264c39f06dd 0x131429743d5878a 0x1054258842907f6))) (q (q (w 0x56430a846d0902 0x92429d87370cca 0xf3c19d84970c96 0x19423bdc3d507a2) (w 0x1f41344651866e 0x9243bd859d0efb 0xe8c1b8477b8bda 0xf3c2bb807d0eff)) (q (w 0x192c29a84970676 0xd5c1fd86ff0b0e 0x14ec1e2835b080a 0xf3c37a4405847e) (w 0x11c425d83490676 0x8fc29984fd076e 0x1bd629d865f081e 0x144c32583d105ad))))) (q (q (q (q (w 0x14c18186f50f03 0x14ec24e84970cbe 0x133c29a46f5847e 0x14ec37a85358a6e) (w 0x6e438282188a6f 0x14c24e86e3096e 0xffc1dc83ed060a 0x14de11f853b0a6e)) (q (w 0x11b413381610b19 0x1bd624b833a8dc7 0x12ec25c87838692 0x1e1629d83b90dc6) (w 0x76c33181670385 0xb5c1db82c10066 0xf3c1df84d509fa 0x192c19d848d0a66))) (q (q (w 0x125c37184bb0692 0xc0c29a840f0932 0x98c29b804f028e 0x92411f853b03be) (w 0x15fc12487850afe 0x1a2202c405047e 0x51437f448d805e 0x14ec3bd823f080a)) (q (w 0x14a202c3d50ed6 0x1b8e207853787da 0xa3237fc0a30195 0xfa4051838509be) (w 0x13fc1c683930c22 0x1d41b8477b853e 0x1a7a3c3c0cd0f0b 0x1b14146828b0136)))) (q (q (q (w 0x1a7e14f84ff0052 0x136c029809f0519 0x13fc29a8533093a 0x1e2e32585328f13) (w 0x1e24120848d0696 0xf143c3840307f2 0x100e34f829f09fe 0x100c1ff81430f11)) (q (w 0x1db2201c77b053e 0x100e14f8403028a 0xc14246c23d0d25 0xc02349c3ff07da) (w 0xf440c882d70cbe 0x136c289864b0516 0x160c14d86930a66 0x101427f853b0806))) (q (q (w 0xf543b581df04c6 0xdc403e85768807 0x14c424b833b07a2 0xe4c37583030f02) (w 0xfa41dc83ed0b12 0x77c1e2826307fe 0x1c2c2c044058a7e 0x14fc20285330a26)) (q (w 0xf543b585830af2 0x76a202c4ff0806 0x24412c82c10006 0x1ac16b86510e06) (w 0x18406680cb01e2 0xfe41f682110dc6 0x13fc299853107f6 0x14fc0a28301060a))))))) (q (q (q (q (q (q (w 0x98c3c0406b853a 0xa74180806b03be 0x77c131853f028a 0x144c38585fc80d7) (w 0x1672078c4030b6a 0x125c19d83d10eaa 0xee43088393078a 0x13fc299853107d2)) (q (w 0xf54202806b01e2 0x1cda035c3d50a76 0x16d42f680f182b6 0x1baa108c06b0806) (w 0x14fc1d9840f07da 0xfb429a43f9828a 0x19cc2dc44058dd6 0x163c1ad86f28ca3))) (q (q (w 0x15e422e84550b0e 0x1702339c44d0a7e 0x1946328845d08a6 0xcea349c6790b25) (w 0xaec06b869f87a2 0x91c2cc8513058e 0x1c2c33487370bd6 0x1b7a371c69302b6)) (q (w 0x1f4136826902b6 0x1b8e24b86df8dc6 0x3c62dc80f10be1 0x1c0e25883fb0a69) (w 0x199434985bf0902 0x1c0a332c53f0cd2 0x1994260851f08fa 0x1baa260c53f078a)))) (q (q (q (w 0xb1c15d830301a6 0x19a428785eb048e 0x16c42cc86df0e16 0x1bac25b46658a7e) (w 0x14d429f83fb07da 0x14fc33486930902 0x15fc0a2866487f7 0x130423983fb0492)) (q (w 0x3c41d1876f00fa 0xd5c37b40f18dc6 0x14fc22f84130de6 0x5840ad85be87f7) (w 0x11fc39e82668983 0xfec26087370bee 0x1e0a078c3c501e2 0x103c25c84bb0772))) (q (q (w 0x1a0c23583b307f2 0xfd40ad84c10af2 0x16621fcc35b0a7e 0xdc4181807d058e) (w 0xfb42f986eb0726 0x5141d9840f07d2 0x924125857f0bd6 0x3c41ad83f904ce)) (q (w 0x1ac201876b078a 0x1ae1ea82110a7e 0xfa4207833f0f15 0x19f2078c53f09fa) (w 0x11041c48211891e 0xf5628083150826 0xfe61a1833f0651 0xe02201c4e70e41))))) (q (q (q (q (w 0xcd21c0c3bb0772 0xcea1ddc137028a 0x12e425d834908ea 0x13060c8828a88eb) (w 0xa9c01a823f0ce9 0x18fc23586690b86 0x1484284847f0b22 0x19961e286dd0a3a)) (q (w 0x1ad233ac3a306dd 0x19f6146828b013e 0x19941e286750c59 0x1a0e1e287728ccb) (w 0x1992006c00d0859 0x185a332c3c50ee6 0x1dac03586650ee6 0xf141b7406b878a))) (q (q (w 0x1a4e0eb82b88ccb 0x10c07486af057d 0x1b7628a833a81d3 0x14d236fc39306dd) (w 0xffe1ff865f093a 0x194a078c3ad01e1 0x120c25b46e380fa 0x37c1eb46f7892e)) (q (w 0x17540af84208e07 0x11c4235847d0b5a 0x101423a84b7089a 0xd6c1e78679092e) (w 0x1c2e1c98754880b 0xffc2cc80f10be6 0x8e437b83c50cf2 0x12e2390c54106b6)))) (q (q (q (w 0x166a39bc4650932 0xb14181473d8cf2 0x1bdc03e83ff0e7a 0x9a42a0835b0472) (w 0x1c8412483c50d3a 0x1c863aa85948def 0x3c42e88393080a 0x15041e286f707fe)) (q (w 0xffe34185d881e3 0x7bc181440581e2 0x1bde0a3803300d2 0x1d923b5c3130665) (w 0x1ec2bb476f878a 0x1dbc33c877b80fa 0xd243b583b30edf 0x1dae1ad84710976))) (q (q (w 0x103c1d680ad0225 0x85c153865f00a6 0x70c0e483bf0772 0x1dac000817108ea) (w 0x12e434584830dee 0xd6c11c84710976 0xd43b740ad8a82 0x11c425d8483015a)) (q (w 0x2b62a0823906b6 0x1a41a5803f07ad 0x1474284860a8227 0x1a7418182c50d17) (w 0x8e42a083c50776 0x1dae24584b68def 0x1dbe11c85410609 0x1dbc09f877b0ec9)))))) (q (q (q (q (q (w 0x1bdc1e282630556 0x2b60788405015a 0x199a078c03f01e5 0x13b42f9440586be) (w 0xefc15d466789d6 0x10c35743bd877a 0x1bde1df83bd01e6 0x3cc3b7c6d703ed)) (q (w 0xcd437b83d30696 0x1e0626486048ef7 0x1dec3c1c34907a5 0x1b4a37bc3350dee) (w 0x39c04280070d5e 0x39e19a86f700fe 0x39c1e2869d0f01 0x8e419a82d3080a))) (q (q (w 0x174a369c0ad0776 0x1732264c3c50992 0x1a7434546d38da6 0xb4c18180e70a7a) (w 0xeec19a83c50472 0x132405686d30062 0xe9c2c540e7815a 0x139c39444c9873e)) (q (w 0x8e409d84048d17 0x1ca61e287848da7 0xaf615e84db056d 0x38c095805303a2) (w 0x4ae19a82d30dee 0x4ac37bc7670b01 0x13241e2869d0e52 0xcd436987298472)))) (q (q (q (w 0x15ea369c0ad01ce 0xbf23bdc4c90ece 0x1ca409d80330556 0x1dec11c82d30da6) (w 0x98c056833501ce 0x15b42a540ad878a 0x79c3a080f281cf 0x14c06982bd03aa)) (q (w 0x1b4e04980c68a97 0x1ca628083150711 0xe0e1c184d30711 0xe263aa869d0b35) (w 0x1dee1d3877d0aed 0x2b603580ad0c19 0x1e0624481730855 0x3cc0fd80d50df1))) (q (q (w 0x151c2b985528df3 0xe8c1cf86268aa7 0x154e2a9804a8f0f 0x19923c4c69d0bd5) (w 0x4aa3c5c0ad0f0e 0x3a2076c13b01da 0x19d430740e9859a 0x198209dc0ad078a)) (q (w 0x1504181478d858a 0x1e4616282390f1f 0x3a40fb47938776 0x3a633c81d70a2a) (w 0xe24323c5410c8d 0x1e2c11c83c50f26 0x120c07443898276 0x8dc2a540e98cf2))))) (q (q (q (q (w 0x3a616280e90452 0xeec074877d0b41 0x180211bc3a30492 0xe241d182370d3a) (w 0x4ec3c580ad078a 0xe2603e8764846f 0xeec1e280e90b32 0xf1409d82370f12)) (q (w 0x1da42c140e98f16 0x1e4209dc0e9078a 0x1a742ff4237827e 0x15da11bc237078a) (w 0x9243bd87550ece 0x3a43c5813b046e 0x1da42bf413b878a 0x3a61e280e90276))) (q (q (w 0x2b42e783a30cc9 0x44a056c06b01d2 0x1c19f80e98016 0x38c06a83d303f6) (w 0x8ec01f81d50e0a 0x1b6c15c82bb077a 0x38e12c82cd0a26 0x17f2089c4890855)) (q (w 0x2b41e280e30d3a 0x38c341861681c7 0x3a607481fa81c7 0x61209dc1d5000d) (w 0xcfc09586f901d2 0xd240fb8711029a 0x3b416983d30696 0xa6c14e84c90f0a)))) (q (q (q (w 0xf1413180ed05fa 0x8e41698259077a 0x3b61e286f681d3 0xeec095c29d05f9) (w 0xb4c1e2869d01da 0x1b8409540e981d2 0xb4c074839f0992 0x38c11c80ad01c6)) (q (w 0x3a624b853081c7 0x964076c5150d25 0x96416680ec8257 0x6161e2869c81db) (w 0x38c33c80ed0bfa 0x8e43234237815a 0x1672071c0e3046e 0x8de07183c50712))) (q (q (w 0xc0c29f83890b55 0xd2c0fb81d10cbe 0x9641de83d70692 0xd2619a83c5058a) (w 0xd2434e83890b35 0x14ca1a4c683078a 0x8e41a4434b89b6 0x1414054828c8693)) (q (w 0xe4c1d385888153 0x38c1a4823687af 0x6142e440e3815a 0xeec14e8301058e) (w 0x6143b4857a830b 0x14f41ff4185878a 0xe9c1b84185830a 0x141405186bc846f)))))))) (q (q (q (q (q (q (q (w 0x9642e5829d04fa 0x172c0c287208693 0xf1403580ad01c6 0xb5c1a485d10726) (w 0x98c1dd829d0602 0x2b407185cb030a 0xf1411b434980d6 0x172c0c2859500fa)) (q (w 0x8de03580ad01c6 0x8dc2bd85410691 0x38c2e58185066a 0x1552035c06b015a) (w 0x1022056c55d0ada 0x1a72071c3b306b6 0xc42024185878e 0x2641b48072846f))) (q (q (w 0x1c19d80d300fe 0x7540eb86af00a6 0x7cc388804303a2 0xae204cc2cd03f6) (w 0xfc04c43358a2a 0xaf204cc2cd03f6 0x120c19d80d70d96 0x7c21a4c2cd0916)) (q (w 0xda616680f70dae 0xaf415c80d70db9 0x10c0f583bb8d5e 0x1fc042813a83d7) (w 0xb3401f875b03ee 0xb343b780f68277 0x10c0f483ba87ff 0x26409d83ff008a)))) (q (q (q (w 0x75415c4099859a 0x2661a480988277 0xd2611d822b00a5 0xfb420684a70a69) (w 0x35428b82ba8777 0x10c003833b0d5e 0x1c440fd81d503ae 0x1a21ffc2cd03e6)) (q (w 0x23c19d80090682 0x7c406b80d508ee 0xb341b480fb01ee 0xb3402281ea83e3) (w 0xda61e6838883d7 0x3dc00a80d5011d 0x7ac0f8438981f6 0x35c15b41eb87fe))) (q (q (w 0xe2402281e90676 0x96416680ed03d6 0xade053828c83e3 0x110a1c4c48b03ed) (w 0x105c0ab43ff89ae 0x129e29d86b8880b 0xdc22a5c07b04d1 0x2622aac3c7073e)) (q (w 0xf1c3b9409980d6 0xf1c34e860b0abb 0xc0c29e861d0132 0xc0c2a0860d05a6) (w 0x7aa04cc60d05a6 0x15520f5c26304d6 0x15b62fa826b80f6 0x7ac15545cb8afe))))) (q (q (q (q (w 0xb4c13182fd0b96 0x172e0c2861c83d7 0x172c2c0826b0c09 0x183403581eb0c17) (w 0xb4c3c741eb8132 0x7ae0f5860d0c8f 0x197e2c883db0eb9 0x7c232bc07b0cad)) (q (w 0x7ac04c806b04c6 0x7c603d877483d7 0x191c0f580990c15 0x144c29c40998c1a) (w 0xf343aa41eb89fe 0x39e073804a8c17 0x1102323c09706f1 0x167a349c501062a))) (q (q (w 0x102a04cc3690132 0x1ae629f869d87d2 0x1d8a35ec53d0609 0x84c33146cb842a) (w 0x196e271865a8cc7 0x1ac234ac29b0d29 0x96436c46b188da 0x108622784208daf)) (q (w 0xdc236cc3950c8d 0x96436d46e18726 0x1bce29f86f28db7 0xf5233ec29f0cf9) (w 0x151c02543d588c2 0x12e2a6804a8a8f 0x151a127c55f049d 0x15d412745478ae6)))) (q (q (q (w 0x12e2b4804a849f 0x1b622a2c5630a89 0xb3436d454d89f2 0x158e241833a8abf) (w 0x112206cc0d9000d 0xafa222c44509a2 0x94034444984be 0x96428982b8804b)) (q (w 0x145c06c82ba8ad3 0xe641d5858881b3 0xeac1ce85868757 0xeae28b83c2873b) (w 0xcea1e1c4c70575 0x15aa2b9c1d5066a 0x4041ef805b0a86 0xf7e3ae82f505e6))) (q (q (w 0x12ea2a7c2cd0a9d 0x10422bac3610a76 0x70236cc3610a76 0x16f2060c1c30182) (w 0x110236dc63708b6 0xa0237bc4fb093e 0xd1418846f989e6 0xbca382c42d0852)) (q (w 0x20c06e47218442 0xcea06ec0fb01ee 0x3ea3adc38506ca 0x15440e647638116) (w 0x46c2d240d181a2 0x56c13641cd8246 0x1d9618487768aa3 0x49a3b3c48f0885)))))) (q (q (q (q (q (w 0x40429541278aa6 0xb6c179476981fe 0xb7417a42db843e 0x944156476f8232) (w 0x9d23bbc27904e2 0x17ba3bdc251052a 0x6b23c2c4c3049a 0xb7c39041ad8042)) (q (w 0x1e2e04580068f13 0x24c146478f8106 0x1e4e1ad840c8f23 0x10e21bcc4eb06f1) (w 0xeb435c4795830e 0x1e5e1ab840c8d73 0xe34264869d07ad 0x94414a828a8d3b))) (q (q (w 0xa0e17582828f33 0xd32175c4e9086d 0xfa429a434d808a 0x14c01f80dc8f37) (w 0xc023cec3ed07ca 0xeec375479f852a 0x118421443bb8606 0x1ae42f847a18826)) (q (w 0x13b4333868b0bea 0x1d140f682fc8d73 0x1d163c785a483db 0x1e8e16882cf0b29) (w 0x7b23d2c0210641 0x14ec31f41ed852a 0xb542e947a78c6e 0x48417b47a98b4a)))) (q (q (q (w 0xdec1ef47ab844a 0x139c16f82f50162 0x187429d83df8c46 0xb6c28e83c706e6) (w 0x1dda3d6c3a70a16 0x18323d7c4e302fa 0xe9c1b947b18f5a 0x1ed612a80068f67)) (q (w 0x18720f6c1ed01f5 0x14741e387b78a82 0x17823dcc50b0f62 0x15742c847bb8cae) (w 0x1ef62a0853d0b16 0x110a3dcc7b90b09 0x1efe281841b032e 0x87e10f82e705e5))) (q (q (w 0x2623dcc7b90bfd 0xf1c30e40998472 0x14c424e879c8f83 0x1ddc26284c70a66) (w 0x187c2cf842302b2 0xf343d980750f5e 0xb542cf47778f82 0x1ee41e685cd0eee)) (q (w 0xf1c1ef83728eef 0x1ddc30683a705b6 0x62c24982ea87bf 0x6bc02585570ade) (w 0xb641d383730166 0x8843c4872105ee 0x18343d582db0ede 0x2ce285851d07be))))) (q (q (q (q (w 0x7b43c284ed0bdd 0xfea0c5c5cd0b3e 0x17dc2fa85f9063a 0x13b427486b90d16) (w 0x93404a828283db 0x7b63cf81ec812b 0x19da07ec0fd0569 0x1d40c542838a16)) (q (w 0x193423f850b0f46 0x1e120c5c2830f66 0x167c16881ed0f3e 0x1474141850b078e) (w 0x142c3dc80b30316 0xb7407e82f48167 0xbb41dd859081fb 0x1eec05985848317))) (q (q (w 0xab413840b38b0a 0x2ce05985fe83db 0x166c16ec0790ce1 0xf7e29d879a85d7) (w 0x12c21fdc4130cb5 0x18f436d835b0932 0x1a2abc44d0c52 0x105c00b85a90106)) (q (w 0x1ebc32d81130826 0x1134141861f02fa 0x184a338c45b08aa 0x147235cc53b0f5a) (w 0x1eb430a476f878e 0x1e6e04180fa8eef 0x18d41ad83ad0821 0x9123cec63b0c5a)))) (q (q (q (w 0x12c42598361041e 0x13ec20984990886 0x11342ab861d0c42 0x11f422a845d08b6) (w 0x17343c48622848b 0x139c10884b08f47 0x185c309835b0f26 0x113412287a30c1e)) (q (w 0x84623e850b08ba 0x1ec428e83c70c9a 0x184e059850b0ce2 0x185e29d876f0b15) (w 0x185c338c7890b21 0x14d230bc5830a16 0xc542c4837707b6 0x1a7424c87570d52))) (q (q (w 0x15ec30bc6170ce2 0x163c2c184130cb6 0x1134309858d0b0e 0x2cc22a845d08b6) (w 0x19c62a085ca8c27 0xf6c1d6854d0c61 0xd6c3c985f70822 0x17de31486db0f3e)) (q (w 0x12cc0b682310335 0x126427d84290886 0x18e234ec4e30826 0x146c23e869d0776) (w 0xeee285844d0f3e 0x1a7627384eb0f39 0x149c2d5879b000d 0xf6c121848f0092))))))) (q (q (q (q (q (q (w 0xd6c3c984bb0962 0x5b40c087650c3a 0x3ea354c4e30852 0x1c1888083068e) (w 0x6040b686a90b42 0x1a7427184270852 0x12c411884a28d3b 0x194431c835b0976)) (q (w 0x11f434e8413082a 0x17dc1dd82830a36 0x11343388661030a 0x142c22a845d08b6) (w 0x1e4c0c5865e8777 0x13b43b7858b0ce6 0x161c3de879f0afe 0x2cc22e86130776))) (q (q (w 0x155c3d1418b8a16 0x146c2d3847d05aa 0x142c30a87770506 0x116c22e8455030a) (w 0x1e4c1f2833a8777 0x105432886390612 0x5f432d81130826 0x91428d4113889a)) (q (w 0x142c22a86b90226 0x9161e687728227 0x196c20986410b52 0xc2419d455785aa) (w 0x11043788329092a 0x104c1ad83ad062a 0x13ac201862d0c6a 0x146a2c5c4e509ce)))) (q (q (q (w 0x44c2ab87b10422 0x62c0c2850b0776 0x44e059844d08aa 0x11f4293848f0961) (w 0x146c1ed858b0b56 0x15041ad87930de6 0x16942d385a10b52 0x61408982d10506)) (q (w 0x115422e845b089a 0x44e0c5850b0166 0x15da108c6170b05 0x15ec10882d10506) (w 0x161c2c784130cb6 0x116c22681130b1a 0x62c059845508ba 0x2cc3dd85848167))) (q (q (w 0xe541b840b38bfe 0x29c1b386a48227 0x62e3c585a0814f 0x196a108c78b0b31) (w 0x85c0cd4371882e 0x57623f815c8337 0x145429d84ff01d1 0x8ec1ac876a81d3)) (q (w 0x94414c828e86b3 0xa340cc86ee851f 0xcca1ddc29d0516 0x57c211444d86b6) (w 0x155e12c828c8a83 0xaea2c1c2410dd9 0x4ea2d2c26101aa 0x5dc3a7413b84be))))) (q (q (q (q (w 0x184e20984468bef 0x185621380190621 0xa3230bc3270189 0x123c3ca434b8696) (w 0x10fe0c3843e8c83 0xd2e085810d0695 0xdea32fc07704d9 0xf1c1fb4661812e)) (q (w 0xe6c1bd43a18742 0x12ca1cdc4f7012e 0xd8429b43f7846a 0x14c229bc4b70a6a) (w 0x14ba338c49909f6 0x1dc2339c3e90a76 0xd1c188469d88be 0x66c34946a58026))) (q (q (w 0x1c420cdc41304f6 0xa840e046a9846a 0x106434946b9847e 0x117c1fd4693892a) (w 0x140c14f828a87f7 0xe8c1b946ed8326 0xa7c04f80ca8de3 0x1a9e14f86a68de7)) (q (w 0x1c461cf83c90ea9 0xdba1ddc5030775 0x27c148474f879a 0xa9c11e822d00a6) (w 0x138c0b68690847b 0x1a4612986cc8523 0x1b360bc8167000d 0x44a3aac5090ea1)))) (q (q (q (w 0x240654113879a 0xec0654757818e 0xf9428885328077 0x43e08780aa8ed7) (w 0x7223b8c0330391 0x2941464777806a 0xb5413840a580a6 0x29612e80a48f2b)) (q (w 0xc4a3cdc49d0a61 0xb2c13a4345868a 0x59612a81648f3b 0xb43cfc1790391) (w 0xb9c2488528805b 0x1bc087449189de 0x70400581c680df 0x95c0418276821f))) (q (q (w 0x147e1e6851e8f47 0x10ea3d6c5130a61 0x35407c47af88a2 0x2a402940f9859a) (w 0x13c01c86948153 0x1ec400581c08f63 0x1a5634a8191045a 0xe2e26f82870715)) (q (w 0xa2a309c4630c25 0x140c30947b184b2 0x406c46138326 0xf8206cc261000a) (w 0xafa3dcc5430ad6 0x5d413b42bf83ae 0x134438241758112 0x114421147bb898a)))))) (q (q (q (q (q (w 0x1f060a9819c8f7b 0x1a3e1c3b30899 0x3d402187c581aa 0x1bda3e3c2cd01f6) (w 0x119434946f78832 0xde61c983788d27 0x1caa3b2c4870ec9 0x1414392472b8826)) (q (w 0x19ce27e86728e4b 0x1e6a3e4c4ff0981 0x11bc016479b8a7a 0x1146228841e805b) (w 0x1d321c5c4d50715 0x11840cd474d8496 0x1aa624586a88337 0x1b9a34ac29b0d29))) (q (q (w 0x97c2b946e78762 0x1f2e27a837a8ae7 0xd2a29bc53b0a6d 0x1414373434b89fe) (w 0xeae06b83aa8dcf 0x75c241849508f5 0x1d9e0c387668f9b 0x92427b81890509)) (q (w 0x154e2a98124850b 0x1e723e7c29d0519 0x4e43af479d810e 0x3ea3afc0810596) (w 0x11dc19a47d1807a 0x145c06b82ba866b 0x1f4e240842888ef 0x1a224c5150891)))) (q (q (q (w 0x12c2b747d583b2 0x15be0b682788097 0x5723ebc1850be9 0x11f437247d988b6) (w 0x1f7612183028fb7 0xd0625c83410965 0x7da3cdc4db0f35 0x1abc36047df808a)) (q (w 0x35e16680d70a2e 0x1be2357c3370ef1 0x13e421d46c185da 0x15ca22bc4570312) (w 0xc06b82cd008a 0xc06b85628ae7 0x158c1a481f68ac7 0x15cc19d844901a6))) (q (q (w 0xb3400180d703aa 0x67e107819e81af 0xaf406983490711 0x35c16681d50ae6) (w 0x7de12686c081af 0x3ca1c4c3c706dd 0x5f43a5444983d2 0x1414391456389c6)) (q (w 0x94414c82748ae7 0x94414c82768d83 0x10c04280fa8df3 0x1b0604386c08e47) (w 0x1b02396c4e30e59 0x96438f46c185aa 0xb64179471f8a0a 0x11941ad83288ef3))))) (q (q (q (q (w 0x106428a87cc8fc3 0x18c03381c68f9b 0xc2c1aa833280cf 0x11f42144027804e) (w 0x1274029433382b2 0x14cc29883f106ab 0xc5c34e86328fc7 0x1f9632c86308d3b)) (q (w 0xf7a3f3c4bf0d3a 0x126433943df8932 0x90c1af84748fd3 0x1fb623e872a8fd7) (w 0x103a32cc4bf0cb1 0x96414947ef875a 0x64c08786c48fe3 0x99c199851a821f))) (q (q (w 0x18ca199c4bd097e 0x19ca319c4e909d6 0x11a422143ff87fe 0x119c1ff444b8896) (w 0x64c34b43ff8932 0xc40294469853e 0x1ab60c786ac8063 0x8da3f9c197088d)) (q (w 0x103a11bc23b026a 0x13643f1835b0286 0xfa41c18319070a 0x112a3f1c0a3075e) (w 0x19f402984dd0942 0x160c321444b8326 0x1dbe25e876e8c87 0x10b23fac13500a5)))) (q (q (q (w 0x119c1fb47f78612 0x504097805287ef 0x1fee1a183d28ff3 0x12ea3fec5130b49) (w 0x64c11e47ff8486 0x31400e8320847b 0x12fc1d1826900ea 0x13ac31a868b0146)) (q (w 0x117427381f10b22 0x170c3b7863b0b16 0x1a2c051845f08d2 0x7c42c884eb0c6a) (w 0x8dc2af458b89ce 0x162c32c863e846f 0x28c234458b89ce 0x20063b7863a8cb3))) (q (q (w 0x19642e1858b075e 0x18d40f885910d16 0x20022c5c4e709d6 0x1f43ba465989ce) (w 0x162c32c81390b56 0x162e27381f10b22 0x99a2c8c1f10b09 0xd3c18f4659897e)) (q (w 0x18ba3bac4b50d17 0xcea317c4eb0ede 0xfc40038053004e 0x1bdc1b28199032e) (w 0x29c230827b0e52 0x9e05183150dce 0x11f41f883490ee9 0x19a428d83850ba6))))))))) (q (q (q (q (q (q (q (q (w 0x126422f83330996 0x1dbc3c3862708ba 0x12fc27280a3004e 0x104c2c8858b097a) (w 0x1dbc2fa40278c5e 0x9e27680270667 0x1dbc36d85410c6d 0x1afa013c0270346)) (q (w 0xc9c003809b00fe 0x12143df842b061a 0xc9e230849f0dee 0xc9c33c8139094d) (w 0x56c2e8869d0cce 0x162c274865902b2 0x13ac25f877d0b46 0xc9e27584bf0fca))) (q (q (w 0x121634484d90fd1 0x162c19383e90146 0x13b42c880270bde 0x18bc1d987e6804f) (w 0x13ac27481f10b12 0x1872193c0270b16 0xebc2c2449f8ede 0x7c40138327093e)) (q (w 0xc9e00b842c804f 0x27c225802f0c85 0xa7c2c584e508d2 0x13ac2c480270b76) (w 0x164011442d83e2 0x1dbc2de40238642 0xdfc1494321804e 0x110c26b84dd0a72)))) (q (q (q (w 0x139424c8467088a 0xc840c9842d0b16 0x1ca190c4ed0666 0xebc242407381aa) (w 0x15e42dd80a307d2 0x9c2c584eb03e2 0x64c1ff40278642 0x162c1908027085a)) (q (w 0xf7c333402789ca 0x9e2c58321004e 0x13b42fc853b0fc5 0x13940f8858f0c66) (w 0x13a43b786390806 0x106c3f94027804e 0x64c128828a83e3 0xf741bb4321852e))) (q (q (w 0x64c28187b08667 0xffe1ee837887bf 0x100e0408089000d 0xa4c15c82130339) (w 0xa4c0a982b8885b 0x3540788052888b 0x10b6222842c81e3 0x1c2a225c0570aa5)) (q (w 0x8942a943c98792 0x1f02242c2f305ea 0xae414582138426 0xd240fd449f84b2) (w 0x9442b944a78912 0x1a25fc299097b 0x1c72272c18102da 0x1a5a2c5c0a30a0a))))) (q (q (q (q (w 0x4a43fa45918d6a 0xbc09a80c28bf3 0x30c0948052826b 0x4d60148085026a) (w 0x168a2c5c2510b15 0x138c13b46278eaa 0x1314146462f82ee 0x10b612c842c8c67)) (q (w 0x127a31cc15f0ca9 0x127e16584c5098e 0xa32321c55d0c39 0xd7c19846558136) (w 0x164c0ae85948cb3 0xe1437d802c8cf3 0x1a5c26f86c50322 0xd405180cb051a))) (q (q (w 0x11c432c402d853e 0x17a438885a68cb3 0x118c36686a68bd3 0x20404d80c888c7) (w 0x9dc04487048d13 0x1a34ec17708da 0x1a3c14f86ad061a 0xcbe14f8689065e)) (q (w 0xc82344c5030e61 0xe7c1c443218a06 0x1a9e3de863e8d1f 0x17aa039c36700e5) (w 0x1fea356c2e505be 0x3ec079801b077e 0x274039401b8086 0x9e2039c07f04c2)))) (q (q (q (w 0x21c129807309ca 0x1ad60bd8006877f 0x174235fc17b04f1 0x5a435946cd8e42) (w 0x62422a843c8d67 0x35415f833a887b 0x94c3ce42bf84c2 0x28605083828db7)) (q (w 0x1a37bc5090985 0x10da0b1c17102c6 0x20413b4171889e 0x1da42a946fb84ae) (w 0xdb61b687728e23 0x161238ec0870f29 0x81c21c47158e2a 0x16b406b878e8e53))) (q (q (w 0xa5c3c847318b26 0x1b3e27186ce8edf 0x9ca3bac4890975 0x1e3a3bec2c902fa) (w 0x1b523c3c2750522 0x1d9c29446d582da 0x169400341f783ee 0x26c31986868ecf)) (q (w 0x54c003463384a2 0x131c044828b0572 0x9441398271098a 0x5a400341538c66) (w 0x191632285ad02f6 0x2600480170899 0x11362d982cb0b25 0x1c721c8c39106ed)))))) (q (q (q (q (q (w 0x1c742e8468782de 0x18c42ac86a302b2 0x1c20b869c8f23 0x1a1623886848d3b) (w 0x1a1c2e747958636 0x1e7631485a10d46 0xecc01a846f065d 0x1a8c34385d68f7f)) (q (w 0x142431e86770b52 0xecc01a86848d0f 0x190c25e862b0636 0x1f0601780cc897b) (w 0x1a1406480a30635 0x14a342c3b3006a 0x1dc623885830ee2 0x160c3b881910381))) (q (q (w 0xf4407d47e388e2 0xbd408084848fcb 0x1b7415f4485843e 0x1b761e783d1057f) (w 0x3d23f3c1870351 0x3da3f4c0d50dba 0x1fce15e81d10c92 0x1fd62d687310e95)) (q (w 0xafa080c1010aa5 0x3e636e80f9008a 0x1eac10f824f0a91 0x1cc407c8644849f) (w 0x164c2d682d50fea 0xafe124854a81f3 0x14aa2a4c5050e11 0xf4438b4485890a)))) (q (q (q (w 0x54c31986448aa7 0xb2c27183be8dbb 0xefe2cc85db0be6 0x1c262c286ed0c41) (w 0x4ec38bc723000d 0x140c0f847238b4a 0x1cc627f855683e3 0x1b523f8c4ff0fe1)) (q (w 0xfd426446d589c6 0x5d615281748993 0x1eba359c2c90d65 0xcc32c47af89ea) (w 0x19be12c866e8cb3 0x18ca1c8c4f50721 0x138c3be46338532 0x8f6281823c8efb))) (q (q (w 0x54a199c4f10665 0xb343f441538532 0x2ce0d180b289e3 0x3c23e3c0d70f8d) (w 0x96c22240f1859a 0xb6282802c888b 0x1df2391c2cd0e45 0x13fc33e477d84a6)) (q (w 0xcce1c783328fd3 0xb21c7c4590849 0xd4197402d8762 0x109627b843c865f) (w 0xbd4179805b0201 0x1824286852b0203 0xcae018832a887b 0xc9e13c83270e09))))) (q (q (q (q (w 0x1a27bc2970d11 0x1fd607d852b8086 0x1fee2ff850d0f09 0x19e23c3c4e30f0d) (w 0x156233cc2c90596 0x68c33c815302b2 0x127c36d415388aa 0x68c21981530b4e)) (q (w 0x18cc0034153848a 0xb5424fc17b02d2 0x5742e485598e3a 0x57624282df0b36) (w 0x181c319c2df0909 0xfd40a9815d0c0f 0x91427384550c86 0x1d434641538a12))) (q (q (w 0x6c42d1815904ee 0x1ccc174844b0ae6 0x1b6c2ca82210e42 0x94432183f50efa) (w 0x6c20aec4e3043e 0x56411087330896 0x21c36082770b92 0x94417482df0b36)) (q (w 0xfd40ae8485043e 0x142427184e70c86 0x54e22a8153048a 0x35c0aec4f10d69) (w 0x11c4004832e8cf3 0x1912004c6850766 0x1a8c13885ad09e2 0x164c2df80870272)))) (q (q (q (w 0x10da197c2b1089a 0x1e441c881010a4a 0xfd4248879d0b3e 0x12462db84e70c86) (w 0x1244229844f0c51 0x16dc25f831b0012 0x190c28486770866 0x20434e400982a6)) (q (w 0x5d418d82770f7e 0x138c2db84bf02ee 0x190c21982510012 0x3c2004c58502a6) (w 0x157c36b8007027a 0x9c4263817b0cde 0x94406b878f04ea 0x18cc2c040f185aa))) (q (q (w 0x139c351857b01e2 0x3c62bb850907ea 0x1e1c16587890b01 0x3c42c683fb0af6) (w 0x94432182450aee 0x3c4344857881e3 0x572078c2510b1e 0x1c7406b80870272)) (q (w 0x1d820a9c5d70b52 0x1c20d819702d2 0x21c04080890b2a 0x127c138415d84a2) (w 0x5a635185950592 0x440bac66501f5 0xa2a008c2710272 0xe4c0088183032e))))))) (q (q (q (q (q (q (w 0x9c428182510ba2 0x4e416582710cf2 0x5740d1864302d2 0x1a8c0a985730d46) (w 0x4612282510c86 0xba422587e70515 0x8843908733043e 0x56433c85d502a7)) (q (w 0x4e4165850304e2 0x442d3863d010e 0x914128864307ea 0xb7c16d843c8023) (w 0x18cc2e4415d8c12 0x1424319859a82d3 0x1a8c0b485590307 0x44303850909ce))) (q (q (w 0x914284864307ea 0x1b92008c4e701e2 0x140c0a981590fda 0x1df436d85a90b2a) (w 0x54a0cbc4e304a2 0x21c0b4827702b2 0x5740c1850307f6 0x91400884e3032e)) (q (w 0x94432183f50a12 0x9da008c0f109ce 0x1702044c0890302 0x18bc34340f1897a) (w 0x9442d485c1010e 0x164c3c3832e82a7 0x94415883df089a 0x3b423b833a82bb)))) (q (q (q (w 0x1a5a0b4c259059a 0xe440498525087e 0xc343e1418386f6 0x1e52015c46b0056) (w 0xa7c01a871f0d12 0x6400341978766 0x1cac21381f1043f 0x1f4a16dc41308be)) (q (w 0x122c1a6432f882a 0x13cc0fb434d86ae 0x93e12784c283ef 0xd462a3856506a1) (w 0x138c0bb82970e71 0xb242ca43df84b2 0xb342e2441b8596 0x173221ec41b0b2e))) (q (q (w 0x1d6a21fc59f059a 0xb2c2d1444d87c6 0x91420d44918c06 0x16ca24fc2990dba) (w 0x127c30484bd89ee 0x161414c80090022 0x13c6351825105be 0x21c3af80d70fe9)) (q (w 0x914279c5990272 0x15fc35685c70592 0x13c617286a309e2 0x116431586ed0b71) (w 0x149612c844f08b6 0x151e2848677087d 0x4e406b87410f8d 0x186a2acc5c50b2e))))) (q (q (q (q (w 0x1ef40af85b70e3e 0x28c393842c8acb 0x1894282871f075e 0x159621983190aca) (w 0x159438485410b6d 0x108a2b2c2590a4a 0x163639d84c304ca 0x19dc2ac85650c32)) (q (w 0x151c27385250a12 0x1a8c16f85850bfe 0x58c354452589e2 0x16c42f9833b00e6) (w 0x15042c685150a2e 0x166409c82cd0e46 0x171c22c82450a12 0x15fc2f885db0d5a))) (q (q (w 0xb9427386a30a4a 0x1fca0b1c61f09e2 0xd34185800701aa 0x5a406b82cd008a) (w 0x1a8c2bd82450aee 0xb942bf82df0b02 0x3c424f84bc82d3 0x94414c80090022)) (q (w 0x13ca24fc2df0d46 0x1a8c2e382c90cee 0xc74172849f0d5a 0x127e0b181690a12) (w 0x1562278c259032d 0x1cfa279c5090cee 0x1141a680fb0616 0x35c23b85258676)))) (q (q (q (w 0x4ac2a085930272 0x9640cb843f0b9a 0x34c1f94541848a 0x136402286e701ee) (w 0x11dc11b80e30676 0x164c3e68139059a 0x113c22d85c10b5a 0x65c27982450a82)) (q (w 0xb7c2ff852304b2 0x145c29242378d46 0x35c16687230a2a 0x171c12285990272) (w 0xb9411b86ad0d46 0x58e24f816302d2 0x4614c80090021 0x190c34181630c3d))) (q (q (w 0x91425e815282c7 0x94414c80110012 0x2b4092415385be 0x81402d8769044e) (w 0x2b629482f305ea 0xcea080c2050201 0x1f840f880070616 0x1b9c053831506ca)) (q (w 0x11c425c40a78d26 0x5a603e826c824b 0xbca0f8c3c50755 0x139c3ae85290202) (w 0x190c12283f50a12 0x139c056410182c6 0x186c0c18618815b 0xa7c38f81970e12)))))) (q (q (q (q (q (w 0x139c2f785ff04b2 0x12d20b1c2e505be 0xcec2c1848f0902 0xf6c1f183eb0a4e) (w 0x3ac160418388da 0xcec28a81d90572 0x1022075c25f079e 0x1cc00380eb0306)) (q (w 0x1f0c18484f10be6 0x11b41ad802b006a 0x3ae09c838d0a12 0x3ac2f8871f0c49) (w 0x1804016860281d7 0x1c7c2d1402d8bd6 0xe8c01680eb0b32 0x40432181630726))) (q (q (w 0xb9416f858509ce 0xa4362402d848a 0x88c10e871081d7 0x139c12282f305ea) (w 0x190c1fa81638a12 0x9140564183805a 0x190c1fa80ad8a12 0xb60c1802d0346)) (q (w 0x186c0c1c27b0c41 0xddc2938187086a 0x112c1ed81a90362 0x994110873301c6) (w 0x130c2db83730272 0x40432183f50b3e 0x139c17382e90b0a 0x1dcc1e28245005a)))) (q (q (q (w 0x2407841978a12 0x1784008829902ba 0x1a004c245063a 0x16642ed875f0daa) (w 0x1b9423e81970012 0x11ac1228773078a 0x161432181010056 0x39430b400985ca)) (q (w 0x132c21682c10e4a 0x84c214842b098e 0x96428280a30526 0x1204226833a81cb) (w 0x105c0a580e5090e 0x29c0398293000e 0x16ec09c80a30a0a 0xac23583b30b26))) (q (q (w 0xdb413640f184b2 0x161432180f102b6 0x241c98101005a 0x57612282e50bde) (w 0x105c0a5847d01c9 0x141400382930a36 0x29c09c80730146 0x3c400885970bca)) (q (w 0xecc284802d04b2 0x190c080802b08d6 0x161408083bf0b0a 0xe4c0ae824505ca) (w 0x58c16f85ff0012 0x38a004c64307ea 0x167c1bb813907b6 0x29e27385850c86))))) (q (q (q (q (w 0x3962d880f10b65 0x61c31084550875 0x28c28283d50526 0x1a078c4e704b2) (w 0x171c2cc80d700e6 0xecc284861b01e2 0x3942ff80f185ca 0xb43b983c5014e)) (q (w 0x161432181010056 0x29e17282df0012 0x3942ff802b01e1 0x40401680a70726) (w 0xb7c00485850c86 0x1772004c24505ca 0xae16f86ad02a6 0xbd41ed811501c5))) (q (q (w 0x139c3b983c50eba 0x190c1fa8484814f 0x171a071c50909ce 0x2405340e581ae) (w 0x1862004c6430b0a 0xbdc22581b108ba 0x56c17382e90442 0x13940438278814f)) (q (w 0x94c2cc82cb0ebe 0xf142f084e30022 0xac17281010ee6 0x2401685b7014e) (w 0x58c2c2864307ea 0x46122864307ea 0xc3c003807f01f5 0x11dc19d834d068e)))) (q (q (q (w 0xb3406b825901da 0xb7c17285b30b62 0x4e43b980ad078a 0x190c1fa85930b5a) (w 0x4401685850202 0xc7c02c83508057 0xba432183f508ba 0x1c5a016c61905ce)) (q (w 0xb3406b813900e6 0x1ce2e785a10c4a 0xb2053c3490b99 0x1a7a016c02b0012) (w 0xb3412c8073077a 0x168430085f101da 0xb41c983a30b9e 0x161432182df05ca))) (q (q (w 0xac07180110012 0x18542144009848a 0xae0f482788023 0x74413c86490891) (w 0x94c34882bd098e 0xaf4263802a805b 0x1a2015c2530d22 0x139c12740738066)) (q (w 0xac4056c2e905ca 0xb9c174855b04c6 0x3e2071c2f70a12 0x16b423b855f098e) (w 0x1543d585930b62 0x38c131843d04a6 0x38e321824505ca 0x3b407d80450675)))))))) (q (q (q (q (q (q (q (w 0x164c2d885ad08ee 0x1ecc03a80ad01db 0xf142848263087a 0xb9407181150ee6) (w 0x2b61588253048a 0x1f12071c7330b6d 0x9e407a818102da 0xdcc16584e300ea)) (q (w 0x1a8c1e2859f0c3e 0x94c12283a70ee6 0x2b605680e3022a 0xac0e886c30b31) (w 0x9c40fd81f3052e 0xa5c2cc402b82de 0x8d401582710a9e 0x1d41b9402b82de))) (q (q (w 0x1b9423e85cd0056 0x2b413182e5087a 0x17ba015c245074e 0x1a8c2cf861f07be) (w 0xac12280ad05ca 0xdcc03d85e08057 0xac071c3a7015b 0x3c60d1855a8057)) (q (w 0x3c435186cf0c3d 0x14aa078c2cb04a6 0x8842db40f98d66 0x35407880f90b9a) (w 0x1d416580fb01ea 0x11f410283730b3e 0x1dcc3728529078a 0xbcc02d821b0a12)))) (q (q (q (w 0xbd408c811b022a 0x38c27383a70056 0xac16f85fe8057 0x9dc14b87fa81c7) (w 0x11b40bb842909ba 0x187c2db84e709c6 0xdcc03a855b0d46 0xf1423e82050166)) (q (w 0x14243b986e50a52 0xbcc02d802b015e 0x38c17a8119022a 0xe9c05684e7074e) (w 0x174436586728057 0x14a056c5d90ba6 0x131429882b9042a 0x1d2c29d851301a6))) (q (q (w 0x1734311802d02de 0x94c1e3861d0b3e 0xdbc02a80750836 0x7b2016c02b074e) (w 0x144c3fe855f0c8a 0x106c2c985c30b5a 0x38c11282f681c7 0xbc40578055005a)) (q (w 0x167a016c0750056 0x1534056817b0ece 0x39c2b383c707c2 0x94c20d82b9029a) (w 0x9c413a84c706de 0x9f42ad81a3055a 0xbc405782f705de 0x106c12982b10056))))) (q (q (q (q (w 0xb601683a700ea 0x144c02ac53b0d8d 0x2b62ec85d30ba2 0x5bc13882970bdd) (w 0x39e03a841b015a 0x38c2de813d01d9 0x38e20d82530b26 0x1e9c31b85130d8d)) (q (w 0x2b439686310c7e 0x6940d3842304a6 0x106c17883c501c6 0xe84073836f00ea) (w 0x2bc17b8379016a 0x40c08383a70056 0xe9c1b9802d05c6 0x38e10182f6805b))) (q (q (w 0xe9c16e402d805a 0x186a016c02d01cf 0x153428980ed80aa 0xf1c30e83e10c46) (w 0x88c2a1856b0056 0x3c61d382e306de 0x3b630e80ed0c45 0x19cc29884ff0be5)) (q (w 0xf7c31f40f98a76 0x5761e380ec82a7 0x17ec2d5847f02a5 0x141c289851b0b86) (w 0x41c1bc815c82a7 0x54c15882ef0206 0x88407883a706de 0xbdc016802b0446)))) (q (q (q (w 0xe54330402d81c6 0xb6073802c81c7 0xdac365815509c1 0x11dc2d285310572) (w 0x1143b140e78a26 0x3c619d800707a2 0x4ec0eb84770b4a 0x40e31d85d90b56)) (q (w 0x1f1c07b806d0f15 0xcec06b83d1008a 0x145c31d85d90b56 0x1b620d85130a2a) (w 0x14c1b980410e31 0x85423c833b07a2 0x34c27e83e90a72 0xb2c23b82bb0572))) (q (q (w 0x18742cf86230c36 0x46c08a82530056 0x35e1d3802d0246 0x1d1400386af0fa1) (w 0xff407d410783b6 0x7ac298808b007a 0xf6365800700a6 0x54e0e680550b45)) (q (w 0xf627f84450079 0xae40ef81150bde 0x1694057837500de 0x55612982bb01a6) (w 0x14c27f8445020d 0x169406981550bea 0x1bc15c81df022a 0x2bc1ba82530576)))))) (q (q (q (q (q (w 0x111407481da820f 0x41c0e6859909fe 0xae40ef81230236 0xdd412982bb00de) (w 0x3a60158623015e 0x3a4083c2cb0b3d 0x13ac07182ef03fa 0x46c158802b01ae)) (q (w 0x35e01681210232 0x35c074c5130c45 0xac05640d78056 0x4ec078861c82ab) (w 0x169423b82b903ae 0x54c129806d0836 0x46c091806d02aa 0x1532078c02b022a))) (q (q (w 0xac17080f10f72 0xb409181210232 0x8442a940f181ae 0x1f920aac5f50676) (w 0xfc003833b0116 0xae40eb81550abe 0x106c23b85a50276 0x153a0aec06d04a6)) (q (w 0x5ec3c1801b00c2 0x5743a2800701f6 0x75c0aa855f007e 0x11dc2d280ad0276) (w 0x94c036841b0572 0x48c015806d02a6 0x171a00dc1150236 0x169415c85d3007a)))) (q (q (q (w 0xf612982bb01a6 0x157c01f878b02e9 0xf409d81d702aa 0x106c15c84770b4a) (w 0x14c201ec25300da 0xa5c10984990a76 0x166427f87310fe2 0xdd4037803d039a)) (q (w 0x3c417781fd0036 0x48408c82b1015e 0x106c15c82bb074e 0x46c09180d700da) (w 0x94c015802d022a 0x106c03682b90206 0x45408d812301ae 0x6e129802b005a))) (q (q (w 0xdda016c08b0d7d 0x160c039403d89d6 0x1804324879280c3 0x125c304873d0736) (w 0x14cc29a84fb093a 0x166c2a683db0a76 0x6c2f5860305ba 0x1e12036c3a700aa)) (q (w 0x199c036806f8a16 0x6c2ff406d80aa 0x1cc16c87d680e7 0xfb41aa406d80da) (w 0x1ce29d85330a62 0x180c056c3db0079 0xe9c29d86c70a66 0x35e036801b09fe))))) (q (q (q (q (w 0x3c61e383a706dd 0x6c06b81038c0a 0xedc23885b681af 0x167a08cc0b30db2) (w 0x86c25d8119027a 0x18208cc3610a76 0x13419d85bb0082 0x4541b083a7007a)) (q (w 0x164c3b783788243 0x1b641db81210b46 0x46417b81150166 0x147428d83c508fa) (w 0x1dac1ed84970506 0x1cc36385330a62 0x13fc12880af0a76 0x1b406b85cb0a16))) (q (q (w 0xac311406d8036 0x1f7a036c06d01af 0x1274324411985aa 0x11ca090c535081a) (w 0x6641a084b7090e 0xedc2088649041e 0x4620a9c3d106ae 0x48208cc48b0692)) (q (w 0xfa40aac35707a2 0x5520b1c53b02bb 0x58c301854d07b6 0x17ac32586770b36) (w 0x16620b7c53b0a0e 0x144419d816305ba 0xb642f741758a1e 0x5be036801b02de)))) (q (q (q (w 0x65e325816305d5 0x172405981150e65 0x1c3c14b81190b66 0xde40498293051a) (w 0x1cf40aa83db07da 0x65c30186770b36 0x141c26780af0c96 0x14ec26d83a70a1e)) (q (w 0xb740b1859e834b 0x143c288833b074e 0x14b42c18536834f 0x11c42ba41a987da) (w 0xd2c0a486e9076e 0x14d4090840d080e 0xd5c19d41218a76 0xf1423e81a90242))) (q (q (w 0xa5c3e4851d0a36 0x144428382f1015e 0x16fa090c4db0a1e 0x12da0a4c5ad0d42) (w 0x2cc324820f0c9e 0x54c08c87650292 0x4661e883570e1e 0x11f425b821b05ed)) (q (w 0x16ec05981150a36 0x464149809306f2 0x5541ed83ed0a5a 0x131c26b80af07a2) (w 0x136c2878507099e 0x4661ab81210a76 0x69c08c82830b3d 0x144400d833b034a))))))) (q (q (q (q (q (w 0x1b60b7806d0a1e 0x172c036801b0205 0x176a00dc0d700da 0x7c419d406d8ada) (w 0x554269849706de 0xf6c2cb85330a6a 0x179404b837905ba 0x1774289853b0d8e)) (q (w 0xe9c00d82d9057e 0xafc2f040978bde 0x1b600d809700da 0x1b1c29980ad0bc9) (w 0x6c03684ff0a76 0xa0c2cb4097874e 0x6e42c18340815b 0x24c149828d055e))) (q (q (w 0xf6c1f6852d06f2 0x14ec0b181550bca 0x143c19d84db09fe 0x144c2ee80ad0a22) (w 0x1b417880af012e 0xe9c38a406d8036 0x179a036c06d015e 0x6e00d806d01e2)) (q (w 0x6c04bc26b0c39 0x1a00dc0d700da 0xac076402d805a 0x1b600d82f50246) (w 0x1e5a056c53b0be9 0x6c20e40d787a2 0x45429d80d681db 0x166c30283e905ea)))) (q (q (q (w 0x144c325841d0c06 0x186a036c01b00da 0x6c17a40d78d8e 0x8040f080d081e3) (w 0xad415982f30a36 0x6c27680950502 0x256036824d0a16 0x17cc2cc815d0675)) (q (w 0x35c2878511012a 0x25600d841d0c3a 0x34628584ed0f09 0x1b400d841d015a) (w 0xedc205406d812a 0x38c2f740958f26 0x1b603680ad89d6 0x1061e8804101b9))) (q (q (w 0x169407381d50059 0x94427f85130ad2 0x143c08c833a805b 0x4f4020833a81af) (w 0x35c2988073092e 0x1dac1f483ed005a 0x55437a402d89fe 0x13fc3b5802d0a6a)) (q (w 0x3b430e859f0a76 0x1061e286de805b 0xb403640738166 0x5d40688196805b) (w 0x1b629d83a70d8e 0x3b42fa80d10c09 0x344036861a81a3 0x1b62cf80ad0596))))) (q (q (q (q (w 0x2b6243846b0961 0x14ec1f481970a65 0xe9c27f86050922 0xcea068c2cb01da) (w 0xfa436381550a1e 0x35e29d84ff0ed6 0x1e8c270817702a1 0x125c1f680ab00e2)) (q (w 0x13dc07c8533051a 0x35c2dd8121052e 0x94427f827d015e 0x1b543a240718a76) (w 0x18dc0bb846d04ee 0x142c28d847d08fe 0x16f414b87a901da 0x3b412880d100e2))) (q (q (w 0xdcc058837a80e3 0x6c03884eb05ea 0x6c3904071874e 0xfa40d385328163) (w 0x13fc05887a90a76 0x6c16a86cd01da 0xbd408a80728163 0x2bc16580710162)) (q (w 0xb4036859f0036 0x17841d28618805b 0xd6c1f487ee80db 0x1a3430d40718a76) (w 0x6c17a811500e2 0xb403685e100f6 0x3b404b85e68037 0xcb200dc02d0036)))) (q (q (q (w 0x13e4330402d8066 0x92412585ea8067 0x6c08d80f080db 0x1c61af87128037) (w 0x152039c0790225 0x187200dc01b098e 0x186c00dc01b01da 0xf6c332809480ab)) (q (w 0x454057853b007a 0x6c1d3805501e2 0xac31180ed0c3a 0xae0b381c08037) (w 0x12ea02ac25d056d 0x874179407b890e 0x12c249409585c2 0x13ac229843a8097))) (q (q (w 0x5dc23681c8812f 0x7fc0f0855a8163 0x146c15980fd05e6 0x1d1c2d940d18a16) (w 0x376236877481af 0x38e12882970d91 0x1eb2073c51509c1 0x1d5c01d40ed8932)) (q (w 0xd9c04e83868077 0x119c0878688813b 0x4c1a3831281e3 0x3f61e0811081f3) (w 0x1552081c4130e35 0x81c225410f80ea 0xbcc0d581b101fe 0x223)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,8523358232),(6,73753035317191151377784965),(8,73753182904656193365049544),(13,532505),(17,9740349293663300681752),(18,62870636635070970534658181),(19,974901),(21,70126146975193350909771939),(22,70125372288515545213771921),(24,905319193217540233),(25,48384350543897),(29,534850550051423522048869318800),(30,6308954199),(32,1810519),(37,567514579031277584),(42,1108003718182658195),(44,57180510822417),(47,109961968525449),(48,62871558972274656884695180),(50,97318457319582),(51,8560230603689764896913),(53,14831583285),(54,102266795630643),(55,12214779963),(56,9445795925764081000593),(57,5838708761),(61,9445777926760882086064),(68,73752924434039987816833157),(74,35737819275309),(75,56630687899686),(76,869289846576250933),(78,9076770979995400216723),(80,8191327264457341788313),(82,9076626847213527654544),(83,11879563308),(84,7932928714643804110992),(86,9445804948358646309065),(88,8449437547608025669768),(89,990894183341555753),(92,455615133428830169469295992983),(94,869295345141883030),(96,70124191552762045392953493),(104,2398355985198087471120),(107,837761896446009384),(108,120409141239955),(110,9445764404414980137129),(113,9003042532902391062676),(114,6899902028320287932460),(115,74357940975877835846017202),(116,16845856894),(117,824257149442138249),(118,1153061708850061499),(120,1040432681274704041),(124,15302434957),(126,122608030015634),(128,125352848924696),(129,9003074084491282948260),(131,103916399665180),(135,1220705),(136,2109608302914132157939473117839384),(143,436900846807556125),(146,9445804936813304217769),(147,29016581061176261829951504),(149,1058449279075934381),(154,55617007930405251917725829),(157,1126003273486409891),(178,9002857885867424686243),(180,3557064733),(184,64878568857701),(193,1031442525658071142),(194,794683),(197,60452969431751204641767452),(198,70124191579785292424700040),(205,69823915659915026832359586),(207,1035927981732987047),(214,3837251552646923583513),(251,4990047236500343923828955613192247),(271,108312969625746),(286,8523265057399088947353),(290,1040413),(312,846777897163456660),(321,483357),(322,463901001746030614),(324,455617249491790398782950244489),(327,9076622342513851834518),(328,1031427681110368419),(350,103366643761306),(365,73753182900152591858458770),(375,38083487868852574695440400),(400,127005875413161),(403,4949482416688578001972811191959716),(405,534852968530387177594783252633),(407,1099007517265797284),(409,8523620439),(410,1067482316921069746),(416,1153052362061488304),(418,130307430326404),(420,11879686302),(428,1153052360249286801),(436,434205),(440,1044961019779457187),(448,9076793500193768792262),(449,999917878962077846),(452,794712),(453,8191322751510859112615),(455,59380406493220),(456,56631157776457),(461,463918595274367001),(462,117661167190105),(477,8523265057399155925136),(481,1103485275349598362),(484,53332152852509),(491,14362542169),(492,6174449700),(507,9445804952208480247977),(508,8560284664479895593158),(509,127008962420909),(511,69825498636310),(513,99516675203221),(514,8449410519962276364451),(528,59380540940324),(530,60480052191273),(533,1062977070777794724),(534,619044377066945490596765434006),(536,1153027618821636249),(543,103916398542876),(552,59380540940361),(555,463918595274367017),(561,69823915515782244624121992),(564,1040432130579177622),(570,9445777922363506688176),(571,986391685037965469),(582,106114751733918),(595,8449455557607683244172),(607,118209782390937),(608,9076626847213796319401),(612,10201342041),(626,125906229436562),(655,8188166173),(666,140754603065566),(674,3350793),(676,7932928714643804045465),(677,3557179417),(678,51682885427225),(680,29140078370836),(682,794644),(683,1107988325019869334),(686,1040481),(688,9002880405515030405284),(689,1031427131153162388),(695,73752924452054386326397076),(697,968375087236792473),(705,11879653534),(709,968374537346687129),(712,6789226070776260771984),(756,1026919681556775009),(763,8449478083853298245780),(764,95668317429913),(773,5906014237),(777,1040457421293019305),(787,963856090687873110),(796,55529297059881),(800,1076452128082165863),(803,4353854988144777551897),(806,884795),(808,126457260343401),(809,3691421716),(810,9076626847213796139155),(811,3959857177),(812,972888033719558289),(813,1044961022799421613),(814,15905800284),(815,29139474292761),(817,126456052408487),(820,29140413947945),(821,1941725),(822,1049448671051579432),(824,140754603163879),(826,753737),(827,999453),(829,100617327755396),(830,9076622340864785719440),(831,9445804950007913652393),(832,833265447134036008),(833,1810559),(837,114905945145417),(838,712724),(839,97),(841,129208120172745),(842,70125077104573321095487640),(843,101167352037526),(844,828762948495548566),(845,9076626847213192241302),(849,8523653165),(850,13423386765),(851,9371972879435638054948),(853,1148519072331612310),(856,1031425481348817032),(857,8707705475438841536675),(859,8560118009301034098824),(860,8560158544446459527332),(861,9224218816401005355167),(862,1148524020201029792),(866,12282388612),(872,549474892626976794),(873,7969822190145161560087),(874,1062977070777671843),(880,6174728212),(881,3691421725),(882,1040492),(883,8523364151435908800665),(885,12953460894),(887,824254399589310608),(888,598036),(889,65288746528717261757423752),(891,8523792434),(892,9002835366218879410324),(893,9002839869818506780819),(894,8449478083303542390937),(895,65289927187904618030112904),(896,1153027618821578897),(897,121510666272797),(898,73753035317191153793925252),(899,3557064729),(901,50583373783069),(902,73753035317191153861034117),(906,10201268277),(911,968376736504160409),(912,35738289020969),(914,7969961829224420925593),(916,4353927054535982309423),(917,1099008066954502308),(918,8449455562006669402260),(919,8449478083853298319529),(921,35737148137504),(922,106114751766686),(923,9445881510651823202480),(928,89070979195029),(929,1130504673822130342),(931,6778478637),(932,1941596),(934,32439150026777),(935,720925),(936,8188076061),(937,6510043165),(938,8523620381),(939,7969822190145161576581),(940,70125113957525223174881433),(946,1099004218328064201),(948,572024230804463647),(950,1153027619828342944),(952,7416419875631530279070),(953,1040476),(955,70125113957525223174865049),(956,35738087776304),(957,9002880406064719110292),(959,6174613524),(960,1044961020786090153),(966,1153027620029702304),(972,1107991623487627430),(973,1148553157863170223),(975,70126146975193350909526149),(976,9003074084491283210404),(978,468422744657436697),(983,463926292795432998),(984,1107988325019869350),(986,99517815996548),(987,17248559200),(989,9113736533433572950148),(990,56631627423780),(992,65288783422205408773832849),(997,56630755123222),(998,129208119943341),(999,9076667379610442473622),(1002,1058448728246075524),(1004,6778363945),(1005,1941631),(1006,1153027620096704657),(1009,7416419880579332604062),(1012,9408663734191557648528),(1013,77379812740001846319915153),(1019,73753035317191154129772708),(1020,106114550341785),(1021,102266796236918),(1023,9445795942808658911377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481022,get4 s2481022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e24084870675 0x45614c82510ca9 0x107a004c01b0011 0x54003411988fe) (w 0x79410681da8237 0x48e129872e8243 0x15c20a4c3cd0cb9 0x63c01541518a8a)) (q (w 0x54e014879e8057 0x1c043fc879b0fd1 0x8fc29e86bd09fe 0xec437f41558536) (w 0x1fe405d80bc82bb 0x58e12c82b88177 0xaaa0b7c3cd0e15 0x5d618183010466))) (q (q (w 0x18820cbc4810961 0x10cc18c41a588be 0x6a621984a2834f 0x18820d5c4330635) (w 0x106431041b18826 0x73624c86208373 0x18820ebc4410c41 0x110c31041d9888e)) (q (w 0x68621981a083b7 0x198a0cec4330339 0x119431041e18866 0x7a6230862083cb) (w 0x11ca0f5c5030c41 0x119c31041ed8866 0x7f6280862083e3 0x18820ffc4fb0c41)))) (q (q (q (w 0x125431041938326 0x80e25086208403 0x1882102c49b0c41 0x6643104211862a) (w 0x6560ca86208333 0x1942109c7370c41 0x1e84310421d8866 0x8961dd86208447)) (q (w 0x1882113c6710c41 0x1a4c31042378e56 0x66e0cd8620849f 0x188212fc3fb0c41) (w 0x1f3431042638dce 0x67e219819e84cb 0x1882135c4690c41 0x8f4310427b87ee))) (q (q (w 0xa5e1908620847b 0x1882156c4330859 0x184c31042af88c6 0xad616d86208563) (w 0x18820fbc1f70c41 0x40c31040f181e2 0x3b607686208207 0xb6238835f0059)) (q (w 0x3962f580e50b31 0xa4a15bc3cd0a41 0x42c032429383d6 0x442032c301041e) (w 0x1a5a085c2f702b6 0xa9c2468111813e 0xafe14e8300841f 0x32a160c7f90195))))) (q (q (q (q (w 0x73429742cb805e 0xa641288088859b 0x276108809c8113 0x4be17f812f0dd5) (w 0x1a16dc2a70eb1 0x8fc07842dd882e 0x136c3e742df8536 0x1fe414480c285c3)) (q (w 0xa261288299017a 0x1c320a0c1410f81 0x67414542e388de 0x94414a827685cf) (w 0xbae0f587b085d3 0x862185c4710eed 0xa0415981870396 0x2e405e41cb849a))) (q (q (w 0x197a05cc7f90322 0xbb40fb421982be 0xa0611f82da83ef 0x1872159c23f0605) (w 0x14fc30e413f827e 0x4f609e861c85b7 0x187209cc1390c39 0xf4430e42ed8a76)) (q (w 0xc561ab861c8627 0x187218cc3e90c39 0xf9c30e431b87ca 0xc861f6861c863f) (w 0x1872196c3eb0c39 0xd7430e434786b6 0xd36200861c8697 0x18721a8c3610c39)))) (q (q (q (w 0xeb430e43558766 0xd6e1d7861c86af 0x18720a2c1450c39 0x4cc30e435d879e) (w 0x4c6098861c8267 0x1872096c12d0c39 0x50c30e4147828e 0xd86208861c8287)) (q (w 0x18721b5c4070c39 0x103430e436d8816 0xde6204861c86e7 0xd8a1c3c40f0c39) (w 0xfd41e9436387ea 0xe861fa83b4872b 0x2b21d2c46d0f01 0xec404e40ad86a6))) (q (q (w 0x5061538140813b 0x182140c4710501 0xa740974061809a 0x3c615380f086a7) (w 0x26205cc2a70171 0x13bc1bb409985e2 0xd540a2836086ef 0x1bac10284b88757)) (q (w 0x4340a383ad80a6 0x12ea1d7c36b06c2 0x1bac23a43b3868e 0xc41a58330876b) (w 0xd2e1d8832d00a6 0xca21dbc1770df5 0x1612194c21106ae 0x11b41b843bb8036)))))) (q (q (q (q (q (w 0xef618f837886e3 0x67215fc353057d 0x26c147414b8296 0xb360ff82cc851f) (w 0x65a1a9c1470fb9 0x4cc1d641978402 0xef2100c7b7028e 0xcec01883810262)) (q (w 0x66c1988309032a 0x7f410883290306 0x7941aa8347049e 0xe0c0cc834a832b) (w 0xd5405181830422 0xb1417f4183832a 0x93e23883b2832b 0x342194c1450609))) (q (q (w 0x16e3bc82f500b6 0xcc2068c351070d 0x7ac14742f5868e 0x4cc0a38052851f) (w 0xd261a484b6828f 0xe021a5c4c704f1 0x4821c1c1fd0422 0x145415e856102ca)) (q (w 0x123435d8109098e 0xa8412982ff0602 0xe641ee83768213 0xdb419f8386875b) (w 0x4cc1968386867f 0xb3618d82cc8767 0xcf6213833d0961 0x10da09ec13d00a5)))) (q (q (q (w 0x26c15743bd88a6 0xa941db42af84d6 0x26c14443b789c6 0x8bc0d040818102) (w 0xa40a98089038a 0x5dc27182a50006 0x414104804a82a7 0xdec3d7843700b2)) (q (w 0x142c28f40598722 0x141426080a8820b 0x71601a862c8153 0xbaa104c3150621) (w 0xca20c9c29b0326 0x5e417142898f6e 0x8b611687f885c7 0xbae153823f05f9))) (q (q (w 0xbf612484ed0ded 0xaca194c3470961 0xd1c1b042b38f6e 0xf061518300877f) (w 0x4c60a1813100a5 0x1a078c23d01e1 0x43c144423d8052 0x2e414380c3053e)) (q (w 0xa7c075823f037e 0xbec1d0828881d7 0xc2c075829f0ae6 0xbaa143c29f05f6) (w 0x1eda05dc2870176 0x19b2143c0f1075a 0x55c0e785cf0d46 0x188c0d18287000e))))) (q (q (q (q (w 0x1a5c04d809f00a6 0xbc3f4867d09a2 0x7040df80350052 0xbae075829f041e) (w 0x1744351846d0c61 0xbac0038157039e 0x26c04f80530c46 0x1fa433e869709a2)) (q (w 0x15240df8029005e 0x3ac14f820f0382 0x50437780c682af 0x92063c7f9053e) (w 0x1c0e4800f0956 0x27c05b848d00a6 0x1fe40c7829f0136 0x2ec0ab8191018e))) (q (q (w 0x31c03a86f0801f 0x9605d81570322 0xd401780a90c49 0x196431240b7853e) (w 0x1bcc05180530356 0x3c414f80b70196 0x55c0c887f901d6 0xa1c012c0250176)) (q (w 0x16841e482888283 0x1c040807f0bc6 0x1d5c01a81b70282 0x1fe40c7829f0196) (w 0x2ec0ab8191018e 0xe4c1bd4025804a 0x3c012407f89d2 0x961cc87ca801f)))) (q (q (q (w 0x19f43dd80590c7d 0x32c3ab802f0376 0xe6401280930d56 0x3ac14f831d08a6) (w 0x2ec0ab81910ff2 0x9600780f109d2 0xa7c35581c50195 0x27c246830a805f)) (q (w 0x3c012802f053e 0x55c0c880eb0ff2 0x155416d402f8176 0x1d4012802f0c5a) (w 0x2ec0ab8191018e 0xb2c0544025801e 0x18d2017c29f0146 0xbc00780250a7a))) (q (q (w 0x2ec0ab81910ff2 0x8b405c400f81d6 0x9414f876c804b 0x6d434b400f801e) (w 0x30a012c00f053e 0xbe14f80bd0ff2 0x20614f80bd0581 0x188a05cc02d0741)) (q (w 0x3c0d982890eaa 0xa7c14440bb853e 0x16aa065c00f0366 0x63c06587410aba) (w 0x19ea05dc02f0176 0x32e0078015031e 0xa7c06586ab0175 0x2e4144402f805e))))))) (q (q (q (q (q (q (w 0x26c08d80c68173 0x3c0c8802f031e 0x87c02981ab0172 0xbc04d809f0146) (w 0xa7c0c8818f0366 0xe82017c00f01e2 0x12340e3828908e2 0x2e6017829f0222)) (q (w 0xa7c088848d0511 0xffc31640bb805e 0x31c1d686a6818f 0x31c3138634818f) (w 0x43c0668137018f 0x2e4040809302b2 0x59c07881550176 0x71c238829f001e))) (q (q (w 0xbc14f8111091a 0xa040aa80c68197 0xbc078800f02b2 0x4dc05d80810126) (w 0x2ee05c829f019a 0x3c05d8179000d 0x32c05c80810136 0x20404d80cb0236)) (q (w 0x1a5a040c00f0172 0xa7c01780810146 0x26c0058006805f 0x206007802f004a) (w 0x1fc05b87bd0c61 0x2040a7816702b2 0x9404980a3001e 0x160a007c0f1005e)))) (q (q (q (w 0xa7c0c7802b0222 0xa7c3558622804b 0xbe2aa835a8057 0x3242c585df00fa) (w 0x28c09a859d0052 0xa7c34c800f053e 0x154003407f8146 0x1414051869b00fe)) (q (w 0xa7c02a407f853e 0x1f8a040c61b0a0a 0x15cc26f8385021a 0xec400a85050146) (w 0xa7c014815d00fe 0x137c0d38724816f 0x28c14f857304d6 0x1a6c0408007016e))) (q (q (w 0x186c14f85050146 0x186c03f8075005e 0x47c0c2859a805f 0x1fc09a800680ff) (w 0x1a6c0d3838b07b6 0x15cc38f850500aa 0x9ac14f86970322 0xbe017861b0146)) (q (w 0x17e436282e30bd1 0x137425f803502ba 0x1a5c0c88573099a 0x15630d80a3053e) (w 0x15430c83a9005d 0x13a4227843a805f 0xa7c34b8187005e 0xbe30d80a304d6))))) (q (q (q (q (w 0x1d5c19681430b21 0xbc1ad86c5070a 0x28c14f857309be 0x1dc2017c61b0a0a) (w 0xbd200cc02d0032 0x7aa02ac03506aa 0x1fe34b828d0296 0x18202ac47100a9)) (q (w 0x51c182406186be 0x11bc0e440818f6e 0x2e60dc80e6816f 0x84a05dc2ed044d) (w 0x144c05d40c785da 0x3263db824e8177 0xbfa065c1330dd5 0x32c17f406580ca))) (q (q (w 0x6b2065c7b70602 0x1bac18140cd88ba 0x3ae22e87a481cf 0x2da078c01b0201) (w 0x7da05bc2a5006a 0xccc2f241018a1a 0x46e1a38208821b 0x1ca208fc12d0279)) (q (w 0x17405a412d8416 0x17fa00fc01f0646 0xb142e6405d8e9a 0x4f611c85cc826b) (w 0x10e20a0c131070d 0x1adc0d0414389d2 0xd8c033804f00c6 0x1732031c4b90682)))) (q (q (q (w 0x196c2e6406782e6 0x5560b585cc829f 0xe1a0abc3470755 0xd5410081570772) (w 0xd1c0a0415d868e 0x5ae27481708283 0x1c320b8c4890b99 0x17320b9c18103d2)) (q (w 0xd642e6417982fa 0x616243833c82fb 0x63e27181770fed 0x16e12682d900b5) (w 0x6b61a381e50401 0x15ba0d9c3a30b0d 0x1edc18141b584aa 0xd1c23584ba836f))) (q (q (w 0x13b413e806e8373 0x6ee1d3857c80df 0x17320dfc1d10b99 0x78c28d41c18d66) (w 0x33601080cd035e 0x17320e2c2cf0b99 0xb4c2e641c785aa 0x73e11a85cc8393)) (q (w 0x17320bfc17f0b99 0xb242e6417b82f6 0x78e24585cc83a3 0xb5a0f4c4830b99) (w 0x7ec2e641f783be 0x7ce0f985cc83f7 0x1732022c0450b99 0x7e42e641f583ea)))))) (q (q (q (q (q (w 0x1260ef804883f3 0x17320efc2330b99 0x10c2e641d583aa 0x7be0f785cc8087) (w 0x1732100c2290b99 0x8ec2e642098456 0x79e0f385cc8417 0x17320e9c1d30b99)) (q (w 0x1ac42e6403f807e 0x4ae09585cc841f 0x1732109c7350b99 0x1cb42e6413b8276) (w 0x8a62b185cc844f 0x1732115c4a70b99 0x3742e6422d874a 0x5d60ba85cc81bb))) (q (q (w 0x1732119c27b0b99 0x2642e6423584be 0x8e613285cc8133 0x173211dc3710b99) (w 0xd242e64195832a 0x9563c685cc849b 0x74612981d104e5 0x97e2f6801b0afd)) (q (w 0x188a132c46d065d 0x641a2426b8d7a 0x660268071005a 0x16002825d05cd) (w 0xc02026c01b0b0d 0x1bac1444071825e 0x9ce0f1833a825f 0x20213dc2490bdd)))) (q (q (q (w 0x8fc236829b0d2a 0x1ee18a807a8503 0x11540c484ed0875 0xb0626683c2850f) (w 0x55a162c44f0231 0x73c12741578f6e 0x1edc3ed84b28593 0xb3e10280808597)) (q (w 0x952165c1f10596 0x16ba169c7b7028e 0xb5617882a70d02 0x167a16bc6390bfd) (w 0x138c0da413f827e 0x59e0b3818c836b 0x1b8c0c6c1c90b3d 0x4e609c859e8393))) (q (q (w 0x31a166c2cd0c45 0x1a8c31140c7868e 0x113c179821b018e 0x16ca063c4590b72) (w 0xb9416c86230176 0x2ee22785b1018e 0x188c17680ed01ad 0x113c05d81eb0d46)) (q (w 0x138c27282768177 0x35e00d85b4818f 0x32076c06b0bbd 0x2e26684dd0016) (w 0x11ea006c04d0c1d 0x51c0ba404d83a6 0x6640ed41d3837e 0x2a614d80a88437))))) (q (q (q (q (w 0xad216cc32d00a5 0x98c26583650226 0x2760f58211013a 0x1faa131c6830165) (w 0xcc41b080370706 0x1edc10883570306 0x1ffa01bc347035a 0xa54065418386be)) (q (w 0x3ee07d859e835b 0x167a108c4db0695 0x1edc1a942e388ee 0x12c02b81ae85cb) (w 0x99c0ad81c88097 0x136c3a140578492 0x72618c8622835f 0xb9e285824b0985))) (q (q (w 0xbb43114027804e 0x8de243823685d7 0x42a0e6c1cd0c45 0x7840fa410b8442) (w 0x1e64032828c85db 0x188a032c29504a2 0x47c2cf428d8636 0xac41ba8316823f)) (q (w 0x11bc0c742b1805e 0x4860a68120831f 0x222071c4e301c5 0xa74088408989c6) (w 0x48e16181228223 0x65a06ec1cf01b9 0xb0c084414d834a 0x32611f80c88213)))) (q (q (q (w 0x9205bc177016d 0x6c40b9402588da 0x54e236815282e7 0x2ea0a0c3550281) (w 0x13d41de40bb88b6 0x5763db815c832f 0xc9a140c00f0501 0xe641bb42c389c6)) (q (w 0x42e00d810a85eb 0x6202cc4f500b1 0x13fc31140198482 0xbee27e86228483) (w 0x188a185c50f0c45 0x7fc31143198a22 0xc6e29e862283ff 0x188a18ec4970c45))) (q (q (w 0x80c3114323893a 0xc9e1f886228407 0x188a196c3ef0c45 0xc8431142db85b6) (w 0xcbe29a86228643 0x188a198c5310c45 0x14bc31143338a66 0x6a629181a8867b)) (q (w 0x167a06ac0d50b3d 0x1142cf40d381a6 0x21e043859e808b 0x167a041c0830b3d) (w 0xb1c2cf42d185a2 0x4de09b859e858f 0x167a077c0ef0b3d 0x2142cf408b8116)))))))) (q (q (q (q (q (q (q (w 0x10e021859e810b 0x167a01fc03f0b3d 0xd742cf41298252 0xc4e189859e868b) (w 0x167a0e3c1c70b3d 0x3dc2cf40f581ea 0x3ce079859e81ef 0x11a06dc0df01b5)) (q (w 0x37c048404781be 0x23606f808c8123 0x73206fc0df03ed 0xcc20cbc48f032e) (w 0x7a412641f78646 0x4962c181248693 0x1a046c0030119 0x1a21a5c08b0106))) (q (q (w 0x354003403f807e 0x4ee21f813a86a7 0x34c07b81e70579 0xca60f2832883cf) (w 0xb417c80f900c1 0xc2c19d40198032 0xb440d6402d8632 0x3e6120833280c3)) (q (w 0xcea0d6c2d10195 0xbac1acc02d059a 0xd1c3db867e86bb 0xb44183435f88e2) (w 0xe9c0d94307827e 0xd8e12083308367 0xcf60e482fb0679 0x2a21b2c1c9065d)))) (q (q (q (w 0x35407a40a9848e 0x6fe0df82b8848f 0xdc6021808501f5 0xcc21bbc2db0609) (w 0x9aa1c1c1cd0636 0xcf418b426b8486 0x724199438583ae 0xd6c19080a08717)) (q (w 0x7fc01683828143 0x5143db83868743 0x176c323857c874b 0x10fc06982ba8753) (w 0x6fe07481be8577 0x14a15dc0e90575 0x51a068c13101a2 0x80617f83010402))) (q (q (w 0xdda17fc24100c9 0xd041d04301847e 0x94c0df4341839a 0x34c09f80e68757) (w 0x123c21281cc81a7 0xc0c1a684b681cf 0xec614680f8875b 0xd021dec48f06c5)) (q (w 0xb1c159434185b6 0x7c41a042b3827e 0xe8c3054341847e 0xf1e19081408787) (w 0xf62104c209014e 0x88417b855101c2 0xbde14e828881c3 0x4bc06f809f0aad))))) (q (q (q (q (w 0xdaa097c29d057e 0x72405543c98cd6 0xa2c0d7825d01f2 0x4cc0a38191017a) (w 0xb6c14d800f0482 0x2f634181568157 0xcc20c8c0e903ed 0x11440ac81ff0422)) (q (w 0x14a0d7c0e7071e 0x4ea0fbc3ab0576 0x71c0fb413b81d2 0x846074836283ef) (w 0x1782198c45b0845 0xe3e30f833102be 0x7dc166817d0675 0xbac12980e90472))) (q (q (w 0xcc430f417d839a 0xd4410584ba8473 0x94c0be81f703da 0x82c25c42cd85d6) (w 0x5f40fb81ed06a2 0x18020fbc2eb04a6 0x39c32681f7035e 0x6be0e382eb0c3e)) (q (w 0x1144326817d0bd5 0x5f630f81af0be2 0x3d406786d10bfd 0xe8c1b783c50a32) (w 0x11f416685ef0c32 0x564138829902fa 0xe3c04381c70472 0xfc02940cf8272)))) (q (q (q (w 0x29c12683230062 0xd841c3866b0642 0xbac0678355068e 0xc62db860d0272) (w 0x183401880bb0231 0xeec30640318c3e 0x15e2018c031007f 0xd541df40bb81ae)) (q (w 0x14602883c6819f 0x35e185831d0679 0x1440a083230499 0xc8c197417d868e) (w 0xf3433a8618835f 0x7343a4832883ef 0x93424784368473 0x13a4290847d08fe))) (q (q (w 0x7dc1a380510472 0x187c01883cd08b6 0x7de30683bb05d6 0x33a138c1e503b5) (w 0xcec098832b0686 0xa3418e83230356 0x11f40be84b70392 0x14411c80a70a42)) (q (w 0x19d42dc8355068e 0x7dc01882eb079a 0xc2053c1f70176 0x187c053847f056e) (w 0x29e0e682328063 0xcca05dc28d0665 0x5f60e482fb01d2 0xd1c0e680510249)))))) (q (q (q (q (q (w 0x46622c811883ef 0x186c1c980590c31 0x107c23e82c9014e 0xaec0df805280b3) (w 0x78c1ac41bf887e 0x16422780a703d2 0xc4c19d405985d6 0x4e41b68345014f)) (q (w 0x35e06b835b0392 0x8ce1a383c9049d 0x19d42f8805b0c01 0x8cc0be80d7079a) (w 0xd6c0e481a3039e 0x1641758375005e 0xeec30f80310c1a 0x6ac0e640598c1a))) (q (q (w 0xd1c0288055024a 0x35c08c861881af 0x35e30f803105d6 0x1802092c2eb03ed) (w 0x8bc0a041f78e8e 0xbac0be81f70466 0xd6c0e4861f0232 0xeec02c803101ae)) (q (w 0xb8407c40318c1a 0xddc1098321013e 0x35e0e282fe80b3 0x4fc16d813d0605) (w 0x5f60188119831a 0xb6c18180570bc1 0xcbc0e4858880af 0x51c2be832302de)))) (q (q (q (w 0x15a0fbc2db028a 0x5f401881f7027a 0x1dfc0ab85b880af 0x15e41e6807d00d6) (w 0xc417880570b5e 0x5141e0405782fa 0x9ca03ec1c505b6 0xeb4146817d83d2)) (q (w 0x39c09e81e9865e 0x71403e857905b6 0x187a02bc03100ae 0x16dc02b82338fb2) (w 0x80414e85ee80af 0x80601882db031a 0x5a211cc13d05ed 0x8e42ed415f82be))) (q (q (w 0x187c03e820102be 0x634181407d8062 0x95416b415f827e 0xc416d80d70afa) (w 0x4f40af81f70c3e 0xb6c03e857f01ae 0x16203ec0570062 0x15e4120829d028a)) (q (w 0x1f3a02cc2db0b62 0x27c088819d04b6 0xc403e8058813f 0x15e2db823300ae) (w 0xdb41a381c90739 0xaaa03ec38d06c2 0x4461828303038a 0x9ca0b4c0730bc9))))) (q (q (q (q (w 0xd34191824d0692 0x84c08881c5828e 0x2bc16d8321051a 0x51c09e811083ef) (w 0xb6c0fb832f0646 0x5a20fbc0af0062 0x724181813505ae 0xc84109815f01ae)) (q (w 0x8640af420185b6 0x15c16d83210426 0x52210cc61f0062 0xc8c2ee824d0a16) (w 0x51c1a682190322 0xc84109815f0402 0x7dc06b82410c3e 0x52601882db00ae))) (q (q (w 0x17920c8c0e905ad 0x7b403c83570dc2 0xdcc25d8387078a 0x7340f18315028e) (w 0x57c0c8833b0646 0xc6419780d70c3e 0xb6c0fb80f90616 0xc40a4813d0062)) (q (w 0xb6c0e2407980ae 0x16ba07cc28d0642 0x35c0a4c5ff0e9a 0x57c07c811104aa) (w 0xc409e80af05b6 0x44414a814881af 0xc8c0a3808105a6 0x4f406b832f02be)))) (q (q (q (w 0x2bc01882db00f2 0x15e2db823300ae 0xae415e826101b5 0xb6c074813503a6) (w 0x35e191835e80f3 0x36e09f82c70605 0x4cc26a80bb00f1 0x4d40e981750572)) (q (w 0x65203cc0e905b6 0x15342f240bb83be 0x15f42ed83db0392 0x3e623f842102c2) (w 0x3e419982fb02d1 0xd0421081610afa 0xa9c03c847f01d2 0xb6c11f80db0212))) (q (q (w 0xc8c07c832e80f3 0x1e405d80810512 0x8fc1a082db0212 0x6ec035807c80f3) (w 0xa9c15082db05e2 0x7bc0de806880fb 0x161a034c24d0972 0x179205dc589032e)) (q (w 0x2ec02e85e3032e 0xd4403480190177 0xa8411f82db00a6 0xc41a081ab054e) (w 0x9fc1be40198642 0x15fc2c381cb0f5e 0xea42f240698b12 0xc8c06b806900ba))))))) (q (q (q (q (q (q (w 0x57c2ff83db0032 0xa8415382db02ea 0xd04274861f047e 0x19ac1b940198062) (w 0xcbc05d824f068e 0x57c15382a10032 0x66018823f05b6 0x724197848f02d5)) (q (w 0x142c1a0807d0032 0xb6c30f80790bfe 0xc8c0f440198062 0xb6c00c814705f2) (w 0xd0200cc031047e 0xc402b8019058a 0x142c03440198c3e 0x414301405d8b02))) (q (q (w 0x187c274805d00e6 0x11f41ce832f07b6 0xcbc0e4834d096e 0xc1419180d7027e) (w 0x1e400c80810512 0xb6c30f823f0682 0xc0200cc0570062 0xc400c829b0156)) (q (w 0xbec1c5401980ae 0x6634780188063 0x10fc0fd8043000d 0xc9c19940578276) (w 0x9ac04f805280bb 0x1a614e82410ff2 0x18a039c2310609 0x8fc15086b90c82)))) (q (q (q (w 0x1c410880de80c7 0x892038c31b039a 0xa74038407989b6 0xb4417f85ee80e3) (w 0x27e19184b280fb 0xbec18c832d0665 0x1edc0f5812e8157 0x11fc37280188177)) (q (w 0x8fc18340d78c3e 0xca06fc7b70542 0x8540d44033874e 0x4162ae801881f3) (w 0xd4a084c7730031 0x10e07d80f50086 0x422072c0e5000d 0x4f40db40f5879a))) (q (q (w 0x422088c13f0213 0x3d409f80d7031a 0x6600c80f10c1a 0x35e09e87b702bd) (w 0x22e0bd808b04f1 0x7ac0cc820504e1 0x6340f3821281e3 0x66082801881eb)) (q (w 0xec2013c0270bfd 0x62082c2db0632 0x138c00c41098612 0x4ce0bb8018825f) (w 0x6209ac46d0031 0x53c00c414982e2 0x57e20a8018829f 0x620b0c4170031))))) (q (q (q (q (w 0x10bc00c41698856 0x5c6214801882d7 0x620bac4270031 0x121c00c4177861e) (w 0x646186801882f7 0x620cac46b0031 0x60400c416d82da 0x65e10780188303)) (q (w 0x620d4c6fd0031 0x17dc00c41b78eca 0x6f614880188377 0x620e2c2290031) (w 0x8ac00c41cb8e0a 0x77e36a801883a7 0x620f1c2c30031 0x8b400c40118022))) (q (q (w 0x2b6056801883cf 0x6206ec0dd0031 0x38c00c40b18162 0x7a615a801881c7) (w 0x62089c1130031 0x69400c41ed880a 0x66e0cd8018834b 0x620f7c2350031)) (q (w 0x6c400c41f78446 0x40e08180188363 0x62044c0890031 0xabc00c42018476) (w 0x83e1db8018840b 0x620a6c14d0031 0x61400c415382a6 0x2de05b8018830b)))) (q (q (q (w 0x62012c0250031 0x55400c417382e6 0x63e0c7801882ab 0x620dcc1b90031) (w 0x89c00c417982f2 0x19e03380188423 0x620bfc17f0031 0xa0400c416782ce)) (q (w 0x1ee03d80188427 0x62063c0c70031 0x48c00c41b5836a 0x85613280188247) (w 0x6210cc2b10031 0x8dc00c409d813a 0xde01b80188447 0x62005c00b0031))) (q (q (w 0x9ec334401985ba 0xdb41a882d8844f 0x8a63db81a5075e 0x8ae30c83a701d5) (w 0x40e09781330205 0xc6c0a4813d0965 0xe82116c1cd034a 0x8ce0e6831b015a)) (q (w 0x32634787db0191 0x32411ac0090c19 0x8de2a585848193 0x8da11dc0c90465) (w 0x4942f0825f0492 0x32634780c90476 0x1792092c68f0565 0x1774019810103fa)))))) (q (q (q (q (q (w 0xce0d885db0afa 0x7c4019806d046d 0xa9c1654033824a 0x8d43478033047e) (w 0x73417583848067 0xb2036c1ff0362 0x6c40e682eb030a 0xcc036c06d098e)) (q (w 0xce34781f10192 0xd1c09e81490975 0x53405340c98f6e 0x1edc0ab834702ba) (w 0x9ec11b40a783ca 0x66c00180368203 0x6343478110806f 0x92433485b68223))) (q (q (w 0x4440aec5ef024b 0x8d4019c0330bc2 0x6360d2806c830b 0xbac067866b0651) (w 0x183400d8585039a 0x6c2c28139031a 0x1a3c0c280330c1a 0x8fc144401b848a)) (q (w 0xda0c2c2a70067 0x5341ae403783ca 0xbac0368347015a 0x6c036c1cd034a) (w 0x1f6c081401b8d1e 0x12407b40ad8036 0x78c0b980d305ca 0x4fc05780b304a6)))) (q (q (q (w 0x19ac11187b705a2 0x40e09781b102e2 0xdc03a868d0b11 0x94c0d481e304f2) (w 0x6b201bc12f0362 0xdc059418d8546 0x6c40b881030cd6 0x634168813f025e)) (q (w 0x36c09082bc806f 0x1edc1a3814d01a6 0xc4c06a80f681a7 0x5d4008821f0d4a) (w 0xb9402440118362 0x44335817b01f6 0x4bc065826f01a6 0x6040b682d1027e))) (q (q (w 0x16dc01b84e70ff6 0x20c123401183de 0x460d28010806f 0xd2a024c0090b69) (w 0x4411a40cb837a 0x46347801b015a 0x1c3088041006d 0xc4c05c833a8037)) (q (w 0xdc06c81fd06ce 0x1c12b812f0036 0x914008401b8012 0x95c04182108023) (w 0x1a3c008806c806f 0x51c1ad82288023 0xa341a2836c8083 0x96416382e2815b))))) (q (q (q (q (w 0x6440bf81688173 0x3543ea833a81b3 0xb04084819102c6 0x7940fb8169098e) (w 0xb1c06980b9058e 0xcd40bd833a81a7 0x2e4163825901a6 0x36e13185ae81a7)) (q (w 0x40e09f82df01a6 0x2cc2bc86570b65 0x34c08183bb00d6 0x157409f801105be) (w 0x5406a808e81a7 0x3d407d80f703f6 0x4ac19d8313008a 0x2e4163813f02fa))) (q (q (w 0x14a41038126802b 0x6c40ed848f003e 0x2d40d28769030e 0x3340c382930126) (w 0x142422e8021002a 0x7ac2be85af0bc6 0x6cc12c83bb09ce 0x560d987150326)) (q (w 0x5409f82df01b5 0x7e0d98714802b 0x157400880d3002a 0x5612283bb0c1a) (w 0x7ac0d882030435 0x116347806c8043 0x2740864015802a 0x5405380150022)))) (q (q (q (w 0x1edc03580ce811f 0x23c2ae813705e2 0xea047c233002a 0x28c1ad8041009e) (w 0x7a2020c29d001e 0x129411280a5099a 0x75c10b829d0486 0x6940f581b103b2)) (q (w 0x10418b81d7059e 0x7ac0d881a500d6 0x157409b829d05e2 0x23c00a80110bc2) (w 0xe0c13580788083 0x4dc020829d03d6 0x8e2020c011002a 0x5400887550176))) (q (q (w 0x1c411640798082 0x54008804100f2 0x86401a8204802b 0x11400a82348083) (w 0xb440658274802b 0x1c6128812f052a 0x2cc0ef81070035 0x1dcc37283c508fa)) (q (w 0x47c097817303ca 0xa5c02481b101e2 0x3ac006401b80e2 0x157414b80490036) (w 0x440388585074e 0x66403f400d802a 0x5b4003828f0136 0xa6404480870df2))))))))) (q (q (q (q (q (q (q (w 0x944097800d0082 0xe22006c011002a 0x6e006806d0992 0x84003809b00fd) (w 0xa640068251034a 0x1be40b680410112 0x4bc008801b010e 0x914022400d802a)) (q (w 0x20c13a400d801a 0x1bc2ee401184ae 0x131c0db40158bb6 0x364003401b89ae) (w 0x860a4819503be 0x13740b0808b000d 0x1dea020c037025e 0x27c0294045821e))) (q (q (w 0xc6c03940498dd6 0x3414e800f00d2 0xa6c3db876c801f 0x1b60ca80c880d3) (w 0x4042db813f00d1 0xcea034c68f0bc2 0x1c1c2c2401b8036 0x1a403685e102b6)) (q (w 0x37c2db40698d1e 0xdcc18f811280db 0x12c425c866b0dd6 0x6542f78425091e) (w 0x3409f83470f6e 0x1a3c034806100da 0x65402883b480c3 0x2b416d8157068e)))) (q (q (q (w 0xd5409f80bd05b6 0xab2030c68f00c2 0x1a6006824101d2 0x141c0c1805d0091) (w 0xbec290851d08fa 0xf2c3b9831b032a 0xe5c1b7404980c2 0x18402483cb0c36)) (q (w 0x17637581b88093 0x1c63b983cd00c1 0x2ac018830b0035 0x17200dc04905b6) (w 0x182018c3b30cd6 0x1c400d83d70e9e 0xd1c3db80308037 0xc6024835502ae))) (q (q (w 0xfe41d283b90e05 0x1840ab8347032a 0xc40d5804906aa 0x17c200dc01b001a) (w 0x194c13483510152 0x161c2dc807701ba 0x11a018c7b70036 0x85c0d081f50006)) (q (w 0x65c0e1829b03c2 0xd3c1a88325003a 0x37403384b300f6 0x4f40a487b7026a) (w 0xf0c018401d801a 0x72018c1110d1e 0xc431285bb08a6 0x1784088868f0036))))) (q (q (q (q (w 0x7600d81b3001a 0x178400e81450131 0x6c00f401d8d1e 0x6c109401f8bc2) (w 0x28c1a8803a8063 0x1ac0ae8361053a 0x1edc00d82f1030a 0x7c30d835b028a)) (q (w 0x762f0868f003a 0x178c2be839b0bb5 0x17ba01dc00d0036 0x1a3c018803b05fa) (w 0xca018c01d0b6e 0x1a2c1b9403385aa 0x1dcc1e282f507b6 0x61410e85b90732))) (q (q (w 0x343db81450036 0x76347801d0062 0x74018c22b0b09 0x95400a403b8036) (w 0x51409e82f70f6e 0x9a00ac0d706d2 0x1edc13d82bf058e 0x17840ad826706d2)) (q (w 0xec00e868f002a 0x760bd84b6802b 0x32019c1a30065 0xd942f2403b812e) (w 0x16bc0c480e70076 0x6c2f182db0066 0x10c2019c00d0bb6 0x16201dc14505b6)))) (q (q (q (w 0x11e01d80af0dc6 0xb419d815f0099 0xb61a8831500a6 0xa341908149049a) (w 0x34212848f065e 0xa34190802c8093 0xb60a4832f096e 0x1361ad80a101a1)) (q (w 0xc8c026816f0be5 0x17cc1cc803c809b 0xb402683db0392 0x11c02485f1027a) (w 0x46400d82db034e 0xec092802d801a 0x89c2d8403d8066 0xcc01d802d007a))) (q (q (w 0xb6347801f002a 0x7c0168145001d 0x1c0a00ac68f002a 0xd6c1b6833f0702) (w 0x62a00fc1c905f6 0xa840dd81650022 0x54168812f0036 0x54c00c81ca8023)) (q (w 0x4cc097801b026a 0x3400a85b7041e 0x6c00885b8805b 0x157403680148023) (w 0x6c0184033848a 0x63400a40338066 0xce2ae8033048a 0x6c2dc81230c01)))))) (q (q (q (q (q (w 0x460088753002a 0x6c099813500c5 0xcc18d84e9002a 0x4422985b7001a) (w 0x2c13b4011801a 0xc14027805f0072 0x4d411f80b10102 0x4bc00d81330542)) (q (w 0x16dc005c31b002a 0x6c01880330022 0x17bc0068287005a 0x4bc16880448023) (w 0x14243a880150022 0x38c02f8304805b 0xa5400d823f0162 0x50a018c0150022))) (q (q (w 0x8743a88507077a 0x6c18d807d0062 0x9043cc818704fa 0x3400a8011005a) (w 0xd3400e833a8037 0xddc1b1832f0616 0x41416d82310646 0x4400a82950036)) (q (w 0x1404682e8803b 0x2c00e814b033a 0xa54128828b025e 0x44120806505a2) (w 0x3400a801b05b6 0xcc00740058066 0x6c0088005028a 0x102005c03f000b)))) (q (q (q (w 0x1832007c14f038e 0x4b41774011800a 0x2a00ac00d0a16 0x31a00dc023015e) (w 0x83c0a982a50f6a 0x42a00ec00d0016 0x340ad845501c2 0x62404a804a8047)) (q (w 0x115417980ff084a 0x70a016c00d0442 0x19c014801305da 0x3e2009c00b001a) (w 0x1a9418881f5066e 0x3b41bc4029801a 0x4c4062837f0012 0xd5402a81670356))) (q (q (w 0x12d41758029006a 0x4c003811b01ba 0x19c0e781e70d1e 0x2c0028149026a) (w 0x115c3084013801a 0xd542da85ed0c1e 0x2c002800d06b6 0x4e421f80428053)) (q (w 0x17b403786e30bfa 0x1434780ed0bbe 0x17b2018c0090016 0x1417585b50092) (w 0xd617580488067 0xc401cc5b70bde 0x1b4a018c0130d1e 0xa437182850272))))) (q (q (q (q (w 0xaa42ef85b50bda 0x24002800d0016 0x1b8c09d40298d1e 0x16bc2d8805b0b66) (w 0x392019c68f0066 0xd42ed836905ce 0xc400180290066 0x3427480130d1e)) (q (w 0x15c10581be8007 0xda4013814904b2 0xa600485e10027 0x44001800702fe) (w 0x52410481b88063 0xa2019c00b05d6 0xc008803102aa 0xdac0e481aa8007))) (q (q (w 0xbac1a3835500aa 0x124a014c00b001a 0x10dc04a801b02a2 0x18642f784530746) (w 0x340d1800909d2 0x160c33581b88037 0x2c17580510052 0x6e004801b0053)) (q (w 0x6c011c0230b6d 0x1784008868f0037 0x8f406140318006 0x6bc1bd81310126) (w 0xe4c30c839107b6 0xbc14f80250052 0x1a3c00482eb09d2 0x1782012c00d0016)))) (q (q (q (w 0x4434780250046 0x7d2001c0030062 0x78404881f301de 0x73c0f380c1002e) (w 0x2c006814900ce 0x2401a4017826a 0x4434785db0b5e 0x39200bc003002e)) (q (w 0x9a41258369010a 0x5c00580750ca6 0x6c2f040178006 0x4434780170037) (w 0x9b40ac8012802f 0xc03a85e10012 0xba009c0170022 0x1784011800b0d1a))) (q (q (w 0x4434780170026 0x372001c00300ea 0xe4009c1e70236 0x1a3c004800105d6) (w 0x1a3c00d80030022 0x10fc03440178022 0x4c04d8369004e 0x1784005800105d6)) (q (w 0x4434780030012 0xac0054001802e 0x42f080090046 0x1a3c00b809b04ba) (w 0x600580030022 0x2a001c4550019 0x142fe40138532 0x5e0d3800c800b))))))) (q (q (q (q (w 0x3200dc0bf0015 0x67c006402389d2 0x9e08a800a804b 0x2a014c0890015) (w 0x54c006402b841e 0x100c005400d8016 0xc605b800a805f 0x2a01ac1410015)) (q (w 0x4a400540398df2 0xf6043800a8077 0x2a01fc3710015 0xe341b7400b803e) (w 0xf1407e8395070e 0x77401f80f30672 0x83401d84ad095e 0x7e40e981fb02ee))) (q (q (w 0x3c0b586a5000e 0x6d40e281490042 0x4bc0e38041006e 0x3e0008179007a) (w 0xac100800d000d 0x940f6401f8002 0xbc00981c103aa 0x4bc12981c503a2)) (q (w 0xa0c007401382f2 0x7c0a48013000a 0x6c00540058002 0x180431281c503a2) (w 0xe8c1758033002e 0xa0c1b78393073e 0x5e409783cd0012 0x16002800f0002)))) (q (q (q (w 0x160c19d831f0069 0x63c2548555045e 0x1d40e581710062 0x854006801d0032) (w 0x4bc0158133026a 0x17ba005c5b70002 0x240058733005a 0x1a006c011000a)) (q (w 0x5b40048241004e 0x4400680290072 0x6000812f007a 0xb439080150ced) (w 0xc3998117023a 0x400280090046 0xb0022 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h33 h56 h58 h60 h62 h64 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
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
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u42 := (R (R u33 Z4085 33) u106 106)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2481022 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),Z2470,Z4053⟩,⟨Z469,(R (R Z1363 u28 28) u155 155),(R u120 Z2780 120),Z469⟩,⟨(R u7 Z714 7),(R Z1655 u95 95),(R u121 Z3039 121),(R u7 Z714 7)⟩,⟨Z910,Z2217,Z3944,Z910⟩⟩,⟨⟨Z161,Z1193,(R (R (R Z2563 u49 49) u58 58) u178 178),(R u33 Z4093 33)⟩,⟨Z526,Z1431,Z2850,Z526⟩,⟨Z775,(R (R (R Z1842 u34 34) u35 35) u164 164),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z775⟩,⟨(R Z969 u67 67),(R u42 Z2236 42),Z3968,(R Z969 u67 67)⟩⟩,⟨⟨Z288,(R u120 Z1227 120),Z2641,Z4161⟩,⟨Z586,(R Z1499 u95 95),(R u57 Z2925 57),Z586⟩,⟨Z801,(R u101 Z1934 101),(R u120 Z3310 120),Z801⟩,⟨Z1018,(R u101 Z2317 101),Z3994,Z1018⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1280 121),Z2676,(R u71 Z366 71)⟩,⟨Z665,Z1558,(R u121 Z2945 121),Z665⟩,⟨Z882,(R u120 Z2057 120),Z3610,Z882⟩,⟨Z1080,(R (R Z2406 u39 39) u45 45),(R u33 Z4020 33),Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1148 7),Z2483,Z4060⟩,⟨Z480,(R Z1388 u95 95),(R u120 Z2792 120),Z480⟩,⟨(R u71 Z733 71),Z1750,(R u62 (R u57 Z3106 57) 62),(R u71 Z733 71)⟩,⟨Z926,Z2221,Z3952,Z926⟩⟩,⟨⟨Z181,Z1210,Z2589,Z4108⟩,⟨Z538,(R Z1442 u124 124),(R u120 Z2900 120),Z538⟩,⟨Z785,Z1865,(R (R Z3233 u64 64) u191 191),Z785⟩,⟨(R (R Z991 u28 28) u148 148),(R u60 Z2240 60),Z3975,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),Z2645,(R Z296 u69 69)⟩,⟨Z596,Z1531,(R u121 Z2932 121),Z596⟩,⟨Z805,(R u101 Z1939 101),Z3384,Z805⟩,⟨Z1022,(R u42 Z2342 42),Z4001,Z1022⟩⟩,⟨⟨Z386,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2683,Z386⟩,⟨Z687,Z1563,(R u60 (R u57 Z3001 57) 60),Z687⟩,⟨Z895,(R u121 Z2109 121),Z3756,Z895⟩,⟨Z1108,Z2414,Z4028,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1165 71),Z2487,Z4071⟩,⟨(R Z491 u106 106),(R Z1392 u95 95),Z2824,(R Z491 u106 106)⟩,⟨(R u71 Z746 71),(R (R Z1760 u97 97) u106 106),(R u121 Z3143 121),(R u71 Z746 71)⟩,⟨Z948,(R u42 Z2225 42),Z3959,Z948⟩⟩,⟨⟨Z185,(R u120 Z1217 120),Z2593,Z4141⟩,⟨Z547,Z1447,(R u120 Z2906 120),Z547⟩,⟨Z791,Z1869,(R Z3259 u95 95),Z791⟩,⟨(R (R Z996 u28 28) u148 148),Z2258,Z3982,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1265 121),Z2650,(R u71 Z330 71)⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),Z1538,(R u121 Z2936 121),(R (R (R Z621 u5 5) u9 9) u45 45)⟩,⟨(R u65 Z847 65),(R (R (R Z2035 u38 38) u39 39) u56 56),Z3446,(R u65 Z847 65)⟩,⟨Z1051,Z2370,Z4009,Z1051⟩⟩,⟨⟨(R u65 Z428 65),Z1335,(R u120 Z2692 120),(R u65 Z428 65)⟩,⟨Z697,Z1606,(R u57 Z3011 57),Z697⟩,⟨Z902,(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z3825,Z902⟩,⟨Z1123,Z2427,Z4038,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1177 u95 95),(R u121 Z2525 121),(R u33 Z4079 33)⟩,⟨Z520,Z1423,(R u120 Z2837 120),Z520⟩,⟨Z764,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u62 Z3166 62),Z764⟩,⟨Z961,(R u60 Z2231 60),Z3963,Z961⟩⟩,⟨⟨(R Z189 u67 67),(R u120 Z1223 120),(R (R Z2616 u49 49) u179 179),Z4148⟩,⟨Z577,(R Z1495 u95 95),(R u120 Z2910 120),Z577⟩,⟨Z797,(R u101 Z1901 101),(R Z3263 u95 95),Z797⟩,⟨Z1005,(R u101 Z2304 101),Z3987,Z1005⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1274 121),(R u60 Z2661 60),(R u7 Z341 7)⟩,⟨Z644,Z1554,(R u121 Z2940 121),Z644⟩,⟨Z864,(R u120 Z2053 120),Z3522,Z864⟩,⟨Z1067,(R (R Z2381 u106 106) u126 126),Z4016,Z1067⟩⟩,⟨⟨(R u42 Z453 42),Z1339,(R u101 Z2742 101),(R u42 Z453 42)⟩,⟨Z703,Z1644,(R u57 Z3015 57),Z703⟩,⟨Z906,(R (R Z2193 u41 41) u171 171),Z3940,Z906⟩,⟨Z1127,Z2462,Z4045,Z1127⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1137 7),Z2472,Z4057⟩,⟨Z472,(R (R Z1364 u28 28) u155 155),(R u120 Z2783 120),Z472⟩,⟨(R u7 Z722 7),(R Z1656 u95 95),(R u121 Z3040 121),(R u7 Z722 7)⟩,⟨Z913,Z2218,Z3945,Z913⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1196,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u33 Z4101 33)⟩,⟨Z529,Z1432,(R Z2858 u103 103),Z529⟩,⟨Z777,(R (R Z1843 u35 35) u164 164),Z3211,Z777⟩,⟨Z970,(R u60 (R u42 Z2237 42) 60),Z3972,Z970⟩⟩,⟨⟨Z290,(R u120 Z1228 120),Z2642,Z290⟩,⟨Z593,Z1527,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),Z593⟩,⟨Z802,(R u101 Z1936 101),Z3328,Z802⟩,⟨Z1019,Z2325,Z3998,Z1019⟩⟩,⟨⟨(R u71 Z367 71),Z1288,Z2677,(R u71 Z367 71)⟩,⟨Z682,Z1559,(R u121 Z2981 121),Z682⟩,⟨Z891,(R Z2059 u103 103),Z3613,Z891⟩,⟨Z1089,Z2409,Z4022,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1149 7),Z2484,Z4064⟩,⟨Z483,(R Z1389 u95 95),(R u120 Z2795 120),Z483⟩,⟨(R u71 Z736 71),Z1751,(R u62 (R u57 Z3112 57) 62),(R u71 Z736 71)⟩,⟨(R (R Z943 u3 3) u17 17),Z2222,Z3953,(R (R Z943 u3 3) u17 17)⟩⟩,⟨⟨Z182,(R u120 Z1212 120),Z2590,Z4109⟩,⟨(R Z541 u67 67),(R Z1444 u124 124),(R u120 Z2902 120),(R Z541 u67 67)⟩,⟨Z787,Z1866,(R (R Z3234 u64 64) u191 191),Z787⟩,⟨(R (R Z992 u28 28) u148 148),(R u60 Z2243 60),Z3979,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1242 57),Z2646,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z597,Z1532,(R u121 Z2933 121),Z597⟩,⟨(R u65 Z840 65),(R u101 Z1940 101),Z3386,(R u65 Z840 65)⟩,⟨Z1023,(R u62 Z2345 62),Z4002,Z1023⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2685 120),(R u65 Z415 65)⟩,⟨Z688,Z1565,(R u60 (R u57 Z3002 57) 60),Z688⟩,⟨Z897,(R (R Z2112 u97 97) u106 106),Z3757,Z897⟩,⟨Z1112,Z2415,Z4034,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1167 71),(R u121 Z2516 121),Z4072⟩,⟨Z493,(R Z1393 u95 95),(R (R (R Z2830 u39 39) u53 53) u56 56),Z493⟩,⟨(R Z754 u95 95),(R (R Z1763 u97 97) u106 106),(R u121 Z3144 121),(R Z754 u95 95)⟩,⟨Z952,(R u60 (R u42 Z2226 42) 60),Z3960,Z952⟩⟩,⟨⟨Z186,Z1219,Z2594,Z4142⟩,⟨Z557,(R (R Z1469 u30 30) u157 157),(R u120 Z2907 120),Z557⟩,⟨Z794,Z1870,(R Z3260 u95 95),Z794⟩,⟨Z997,Z2267,Z3983,Z997⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1268 121),(R u60 Z2655 60),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z628,Z1540,(R u121 Z2937 121),Z628⟩,⟨(R u65 Z849 65),(R u120 Z2049 120),Z3469,(R u65 Z849 65)⟩,⟨Z1053,(R (R Z2376 u106 106) u126 126),Z4010,Z1053⟩⟩,⟨⟨Z436,Z1336,(R Z2697 u124 124),Z436⟩,⟨Z699,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3012 57),Z699⟩,⟨Z903,(R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u58 58) u170 170),Z3866,Z903⟩,⟨Z1124,(R Z2434 u103 103),Z4042,Z1124⟩⟩⟩,⟨⟨⟨Z87,Z1182,(R u121 Z2529 121),(R u33 Z4087 33)⟩,⟨Z522,Z1425,(R u120 Z2839 120),Z522⟩,⟨Z770,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z770⟩,⟨(R Z964 u67 67),Z2232,Z3964,(R Z964 u67 67)⟩⟩,⟨⟨(R Z190 u67 67),(R u120 Z1224 120),(R (R (R Z2618 u35 35) u49 49) u179 179),Z4152⟩,⟨Z579,(R Z1496 u95 95),(R u120 Z2911 120),Z579⟩,⟨Z798,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z3298 120),Z798⟩,⟨Z1006,(R u101 Z2307 101),Z3991,Z1006⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1276 121),(R u60 Z2662 60),(R u7 Z342 7)⟩,⟨(R Z647 u69 69),Z1555,(R u121 Z2941 121),(R Z647 u69 69)⟩,⟨Z875,(R u120 Z2054 120),Z3545,Z875⟩,⟨(R Z1072 u69 69),Z2382,Z4017,(R Z1072 u69 69)⟩⟩,⟨⟨(R u42 Z456 42),Z1340,Z2748,(R u42 Z456 42)⟩,⟨Z704,Z1647,(R u121 Z3036 121),Z704⟩,⟨Z907,(R (R (R Z2194 u35 35) u41 41) u171 171),Z3941,Z907⟩,⟨Z1128,Z2463,Z4049,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),Z2476,Z4058⟩,⟨Z477,(R (R Z1365 u28 28) u155 155),Z2786,Z477⟩,⟨(R u7 Z723 7),(R Z1657 u95 95),(R u121 Z3041 121),(R u7 Z723 7)⟩,⟨Z914,Z2219,(R u33 Z3946 33),Z914⟩⟩,⟨⟨Z179,Z1199,(R (R (R Z2567 u34 34) u58 58) u178 178),Z4106⟩,⟨Z531,Z1434,(R u120 Z2889 120),Z531⟩,⟨Z780,(R (R Z1844 u34 34) u164 164),Z3231,Z780⟩,⟨Z982,(R u42 Z2238 42),Z3973,Z982⟩⟩,⟨⟨Z293,Z1229,Z2643,Z293⟩,⟨Z594,Z1528,(R u121 Z2930 121),Z594⟩,⟨Z803,(R u101 Z1937 101),Z3359,Z803⟩,⟨Z1020,Z2329,Z3999,Z1020⟩⟩,⟨⟨(R u71 Z368 71),Z1296,(R u120 Z2679 120),(R u71 Z368 71)⟩,⟨Z684,Z1560,Z2999,Z684⟩,⟨Z892,(R u121 Z2102 121),Z3689,Z892⟩,⟨Z1103,Z2411,Z4026,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1158 71),Z2485,(R u33 Z4065 33)⟩,⟨(R Z488 u106 106),(R Z1390 u95 95),(R Z2804 u126 126),(R Z488 u106 106)⟩,⟨(R u71 Z740 71),Z1754,(R u57 Z3118 57),(R u71 Z740 71)⟩,⟨Z944,Z2223,Z3954,Z944⟩⟩,⟨⟨Z183,Z1213,Z2591,Z4113⟩,⟨(R Z543 u67 67),(R Z1445 u124 124),(R u120 Z2903 120),(R Z543 u67 67)⟩,⟨Z788,Z1867,Z3251,Z788⟩,⟨(R (R Z994 u28 28) u148 148),Z2254,Z3980,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),Z2647,(R u71 Z320 71)⟩,⟨Z598,Z1534,(R u121 Z2934 121),Z598⟩,⟨(R u65 Z843 65),Z1957,Z3388,(R u65 Z843 65)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u53 53),(R u62 (R u42 Z2348 42) 62),(R u33 Z4003 33),(R (R (R Z1046 u5 5) u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u120 Z2686 120),(R u65 Z418 65)⟩,⟨Z691,Z1566,(R u60 (R u57 Z3003 57) 60),Z691⟩,⟨Z899,(R u42 Z2130 42),Z3823,Z899⟩,⟨Z1114,Z2418,Z4035,Z1114⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1171 71),(R u121 Z2519 121),Z4073⟩,⟨Z499,Z1421,(R u120 Z2833 120),Z499⟩,⟨Z758,Z1799,(R u121 Z3149 121),Z758⟩,⟨Z956,(R u42 Z2227 42),Z3961,Z956⟩⟩,⟨⟨Z187,(R u120 Z1221 120),Z2601,Z4146⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1470 u30 30) u157 157),(R u120 Z2908 120),(R (R Z571 u28 28) u140 140)⟩,⟨Z795,(R u101 Z1891 101),(R Z3261 u95 95),Z795⟩,⟨Z999,(R (R Z2270 u106 106) u124 124),Z3984,Z999⟩⟩,⟨⟨Z334,(R u121 Z1270 121),(R u60 Z2656 60),Z334⟩,⟨Z631,Z1543,(R u121 Z2938 121),Z631⟩,⟨(R u65 Z856 65),Z2050,Z3472,(R u65 Z856 65)⟩,⟨Z1054,(R (R Z2378 u106 106) u126 126),Z4011,Z1054⟩⟩,⟨⟨Z440,Z1337,(R u101 Z2729 101),Z440⟩,⟨Z701,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z3013 57),Z701⟩,⟨Z904,Z2170,Z3868,Z904⟩,⟨Z1125,Z2435,Z4043,Z1125⟩⟩⟩,⟨⟨⟨Z141,Z1184,(R Z2537 u97 97),(R u33 Z4089 33)⟩,⟨Z523,Z1426,(R u120 Z2841 120),Z523⟩,⟨Z772,Z1818,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z772⟩,⟨(R Z966 u67 67),(R u60 Z2233 60),Z3965,(R Z966 u67 67)⟩⟩,⟨⟨Z284,Z1225,(R (R Z2619 u35 35) u179 179),Z4153⟩,⟨Z583,(R Z1497 u95 95),(R u57 Z2919 57),Z583⟩,⟨Z799,(R u101 Z1932 101),(R u120 Z3299 120),Z799⟩,⟨Z1016,(R u101 Z2310 101),Z3992,Z1016⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1277 121),(R u60 Z2667 60),(R u7 Z343 7)⟩,⟨(R Z651 u69 69),Z1556,(R u121 Z2943 121),(R Z651 u69 69)⟩,⟨Z877,Z2055,Z3548,Z877⟩,⟨(R Z1075 u69 69),Z2388,Z4018,(R Z1075 u69 69)⟩⟩,⟨⟨(R u42 Z459 42),Z1341,Z2753,(R u42 Z459 42)⟩,⟨(R u7 Z707 7),(R Z1653 u95 95),(R u121 Z3037 121),(R u7 Z707 7)⟩,⟨Z908,(R (R Z2195 u35 35) u171 171),Z3942,Z908⟩,⟨Z1129,Z2464,Z4050,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1146 7),Z2482,Z4059⟩,⟨Z478,Z1381,(R u120 Z2791 120),Z478⟩,⟨(R u7 Z725 7),Z1658,Z3105,(R u7 Z725 7)⟩,⟨Z917,Z2220,Z3948,Z917⟩⟩,⟨⟨Z180,(R Z1205 u56 56),Z2588,Z4107⟩,⟨Z535,Z1437,(R u120 Z2895 120),Z535⟩,⟨Z782,Z1848,(R (R Z3232 u64 64) u191 191),Z782⟩,⟨Z989,(R u60 (R u42 Z2239 42) 60),Z3974,Z989⟩⟩,⟨⟨(R Z295 u69 69),Z1235,Z2644,(R Z295 u69 69)⟩,⟨Z595,Z1529,(R u121 Z2931 121),Z595⟩,⟨Z804,(R u101 Z1938 101),Z3382,Z804⟩,⟨Z1021,(R u62 (R u42 Z2341 42) 62),Z4000,Z1021⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u120 Z2680 120),(R u71 Z370 71)⟩,⟨Z685,Z1562,(R u60 (R u57 Z3000 57) 60),Z685⟩,⟨Z894,(R u121 Z2106 121),Z3754,Z894⟩,⟨Z1105,Z2412,Z4027,Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1161 71),Z2486,Z4067⟩,⟨(R Z490 u106 106),Z1391,Z2806,(R Z490 u106 106)⟩,⟨(R u71 Z742 71),Z1757,(R u121 Z3142 121),(R u71 Z742 71)⟩,⟨Z945,(R u42 Z2224 42),Z3955,Z945⟩⟩,⟨⟨Z184,(R u120 Z1215 120),Z2592,Z4140⟩,⟨Z546,(R Z1446 u124 124),(R u120 Z2904 120),Z546⟩,⟨Z790,Z1868,Z3258,Z790⟩,⟨(R (R Z995 u28 28) u148 148),Z2256,Z3981,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1256 u9 9) u17 17),(R u60 Z2649 60),(R u71 Z321 71)⟩,⟨Z599,Z1537,(R u121 Z2935 121),Z599⟩,⟨(R u65 Z845 65),Z2011,Z3390,(R u65 Z845 65)⟩,⟨Z1050,Z2359,Z4005,Z1050⟩⟩,⟨⟨(R u65 Z424 65),Z1328,Z2689,(R u65 Z424 65)⟩,⟨Z695,Z1579,(R u57 Z3010 57),Z695⟩,⟨Z901,(R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u58 58) u170 170),Z3824,Z901⟩,⟨Z1122,Z2420,(R u33 Z4036 33),Z1122⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1174 71),(R u121 Z2523 121),Z4078⟩,⟨Z503,Z1422,(R u120 Z2834 120),Z503⟩,⟨Z761,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3150 121),Z761⟩,⟨Z958,(R u60 Z2229 60),Z3962,Z958⟩⟩,⟨⟨(R Z188 u67 67),Z1222,(R (R (R Z2615 u35 35) u49 49) u179 179),Z4147⟩,⟨Z574,(R Z1494 u95 95),(R u120 Z2909 120),Z574⟩,⟨Z796,(R u101 Z1892 101),(R Z3262 u95 95),Z796⟩,⟨Z1002,(R (R Z2273 u106 106) u124 124),(R u33 Z3985 33),Z1002⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1271 121),Z2657,(R u7 Z339 7)⟩,⟨Z635,(R Z1551 u126 126),(R u121 Z2939 121),Z635⟩,⟨Z859,(R u120 Z2051 120),Z3505,Z859⟩,⟨Z1058,(R (R Z2380 u106 106) u126 126),Z4012,Z1058⟩⟩,⟨⟨Z452,Z1338,(R u101 Z2736 101),Z452⟩,⟨Z702,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3014 57),Z702⟩,⟨Z905,(R (R (R Z2191 u35 35) u41 41) u171 171),Z3939,Z905⟩,⟨Z1126,(R (R Z2458 u64 64) u176 176),Z4044,Z1126⟩⟩⟩,⟨⟨⟨Z159,Z1187,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u33 Z4091 33)⟩,⟨Z525,Z1428,Z2843,Z525⟩,⟨Z774,(R (R (R Z1839 u34 34) u35 35) u164 164),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z774⟩,⟨(R Z968 u67 67),(R u60 (R u42 Z2235 42) 60),(R u33 Z3966 33),(R Z968 u67 67)⟩⟩,⟨⟨Z287,(R u120 Z1226 120),(R (R (R Z2620 u35 35) u49 49) u179 179),Z4157⟩,⟨Z584,Z1498,(R u57 Z2922 57),Z584⟩,⟨Z800,(R u101 Z1933 101),Z3300,Z800⟩,⟨Z1017,(R u101 Z2311 101),Z3993,Z1017⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1279 121),(R u120 Z2674 120),(R u71 Z365 71)⟩,⟨Z652,Z1557,(R u121 Z2944 121),Z652⟩,⟨Z879,(R u120 Z2056 120),Z3555,Z879⟩,⟨Z1076,(R (R Z2404 u39 39) u45 45),Z4019,Z1076⟩⟩,⟨⟨Z467,Z1358,(R u62 Z2771 62),Z467⟩,⟨(R u7 Z713 7),(R Z1654 u95 95),(R u121 Z3038 121),(R u7 Z713 7)⟩,⟨Z909,Z2214,Z3943,Z909⟩,⟨(R u7 Z1132 7),Z2465,(R u33 Z4051 33),(R u7 Z1132 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
