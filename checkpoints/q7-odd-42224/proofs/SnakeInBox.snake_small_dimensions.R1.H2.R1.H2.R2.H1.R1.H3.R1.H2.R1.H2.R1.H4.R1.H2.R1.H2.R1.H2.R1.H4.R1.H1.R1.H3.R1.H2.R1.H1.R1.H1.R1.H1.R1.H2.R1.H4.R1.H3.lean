import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 98966515908636) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 100344827939109294114897932) (lf 139104060407996)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 132503030800529) (lf 123709622509769) (lf 3178773)) (node (node (lf 972878684850667668) (lf 15435874383) (lf 972878684850667668) (lf 972878684850667668)) (lf 11585104751532957909018) (lf 69825498701855) (lf 3195211)) (node (lf 1368227) (lf 9371810785588751483038) (lf 8389500973) (lf 3408255))) (node (node (node (lf 1105927) (lf 94569274638376) (lf 1105927) (lf 1105927)) (lf 8707709974640019669132) (lf 1827023) (lf 17114800369)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 9150593986187843240136) (lf 3359011)) (node (node (lf 6241361947) (lf 139652204838996) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 6510338141) (lf 3408215)) (node (lf 99517413499043) (lf 5704818693) (lf 69826438291503) (lf 12214919222))) (node (node (node (lf 110512261243017) (lf 139649252048936) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 8855446076609906966672) (lf 1144052860462170304)) (node (node (lf 116560313385109) (lf 123158187999296) (lf 116560313385109) (lf 116560313385109)) (lf 855785096552431766) (lf 68725987057755) (lf 3178801)) (node (node (lf 4228112407) (lf 16644964464) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 7449927719) (lf 3514795)) (node (lf 100617059377319) (lf 5436416069) (lf 13577312605488510795824) (lf 15033491552))) (node (node (node (lf 1187975) (lf 139649520484396) (lf 1187975) (lf 1187975)) (lf 62126769446953) (lf 1761367) (lf 3482023)) (node (node (lf 963857191877664902) (lf 13422420040) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288703145) (lf 121510733455517) (lf 3244351)) (node (lf 6510092317) (lf 96114251522628260181950494) (lf 7315742763) (lf 3424627)) (node (lf 828755251310133384) (lf 876635) (lf 16711884985) (lf 102264782405656)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926672416811) (lf 14832738501) (lf 14093884496544902529118)) (node (node (lf 1812111379) (lf 13893025846) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 119311441666201) (lf 3277079)) (node (node (lf 1269787) (lf 2031695) (lf 1269787) (lf 1269787)) (lf 104466222637226) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 29140078338083) (lf 4362592305) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 581639) (lf 105564391079976) (lf 581639) (lf 581639)) (lf 3288719399) (lf 62128917192781) (lf 17114734785)) (node (node (lf 29139004465157) (lf 123157785346106) (lf 29139004465157) (lf 29139004465157)) (lf 103366442524836) (lf 6241869907) (lf 3424553)) (node (node (lf 121506572181645) (lf 16644751446) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472885) (lf 15101321425) (lf 3490139)) (node (lf 1368103) (lf 14228750533) (lf 132507192058031) (lf 12886007872))) (node (node (node (lf 9887797112474236461060) (lf 105564659515436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 6107619411) (lf 1135043461647171776)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552431766) (lf 68725987057749) (lf 3473717)) (node (node (lf 14966579355) (lf 17047683198) (lf 14966579355) (lf 14966579355)) (lf 35738356211759) (lf 925799) (lf 3424615)) (node (lf 127005875298467) (lf 119310502125765) (lf 974931) (lf 16107233392))) (node (node (node (lf 1433735) (lf 109963242962996) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 12618104419007622332438) (lf 3211529)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280873) (lf 123709890928797) (lf 3375425)) (node (lf 6510092305) (lf 106115691372719) (lf 1958123) (lf 3449251)) (node (lf 32438747504683) (lf 1925325) (lf 8389615707) (lf 10201194520)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (lf 11068532857727317475340) (lf 8707854109071898083468) (lf 14093884494345342271550)) (node (node (lf 82814444134824463330082835) (lf 126456051843126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 123709622493337) (lf 3195163)) (node (node (lf 10404368998033204142098) (lf 17046683727) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 140202833862815) (lf 3244369)) (node (lf 29139809902597) (lf 581699) (lf 139104127393965) (lf 10470088732))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 62128917192721) (lf 16980517089)) (node (node (lf 83417800140907063963435012) (lf 138550948364346) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 6107586587) (lf 3244331)) (node (node (lf 990895282651824268) (lf 131956428636256) (lf 990895282651824268) (lf 990895282651824268)) (lf 139100905971885) (lf 1925283) (lf 3211615)) (node (lf 30239724199971) (lf 98531217785703672605851654) (lf 8855513644349823500462) (lf 1695751))) (node (node (node (lf 112160656195725) (lf 13892943916) (lf 112160656195725) (lf 112160656195725)) (lf 35737416622125) (lf 1531270608053633044) (lf 3227907)) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974297) (lf 68725718556749) (lf 3408183)) (node (lf 4362330141) (lf 69823350956063) (lf 7584145449) (lf 3285391)) (node (lf 1384489) (lf 972891882211819656) (lf 679987) (lf 16912539772))) (node (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 122060287959190) (lf 3326221)) (node (node (lf 84122774184073) (lf 138551887888456) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184537) (lf 121510330736797) (lf 3547567)) (node (lf 2617548835) (lf 140200686117023) (lf 68727060930667) (lf 3391869)) (node (lf 10994736874783114616866) (lf 128657491869900) (lf 8523833403) (lf 123155503644696)))) (node (node (node (node (lf 4630618117) (lf 131951865233436) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 778319) (lf 140203706269886)) (node (node (lf 29139004465171) (lf 139650191573046) (lf 29139004465171) (lf 29139004465171)) (lf 29140480991253) (lf 136904298930377) (lf 3522845)) (node (node (lf 119857371906203) (lf 126458065109076) (lf 119857371906203) (lf 119857371906203)) (lf 103916399665325) (lf 8265145767599913156766) (lf 3424597)) (node (lf 3020201989) (lf 5704851525) (lf 69826572574827) (lf 11543830572))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 132505178579145) (lf 16712081601)) (node (node (lf 117110136316053) (lf 12885549120) (lf 117110136316053) (lf 117110136316053)) (lf 11437512780695877238806) (lf 14967070875) (lf 3391789)) (node (node (lf 516127) (lf 131956831289446) (lf 516127) (lf 516127)) (lf 9298023808194401697948) (lf 7315431461) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 1035945575865442438) (lf 62129856946257) (lf 14228185172))) (node (node (node (lf 647185) (lf 126455380754476) (lf 647185) (lf 647185)) (lf 35737416605713) (lf 990910679573102740) (lf 3293443)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184567) (lf 105181121531399715726917660) (lf 3359035)) (node (lf 4362313753) (lf 69823216705583) (lf 598057) (lf 3457393)) (node (lf 101716168335497) (lf 745549) (lf 8523800631) (lf 92369177608216))) (node (node (node (lf 401425) (lf 16644472884) (lf 401425) (lf 401425)) (lf 132504104607917) (lf 123709622509781) (lf 3260687)) (node (node (lf 119309428007063) (lf 14362001487) (lf 119309428007063) (lf 119309428007063)) (lf 9150449853405433495704) (lf 53332690034775) (lf 3227975)) (node (lf 11208532131) (lf 140200551866543) (lf 7584194605) (lf 3506557)) (node (lf 129204227498147) (lf 5167947789) (lf 208915598884956) (lf 138548666662936))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (lf 1053937981860438178) (lf 14027432133) (lf 2089087)) (node (node (lf 14026940553) (lf 12214362166) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497320592) (lf 136904298930391) (lf 3195157)) (node (node (lf 7969822186296669536392) (lf 15436734566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11585104751532957843482) (lf 69825364451415) (lf 3244363)) (node (lf 1400995) (lf 9371810785588483047582) (lf 68726792233005) (lf 3441023))) (node (node (node (lf 73735) (lf 98967321215016) (lf 73735) (lf 73735)) (lf 8707709976289488437388) (lf 1958095) (lf 17114800353)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 169328347742228) (lf 8265118743802991411352) (lf 3227943)) (node (node (lf 10478164980977407000588) (lf 123159664394326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139100906021021) (lf 6510338129) (lf 3424599)) (node (lf 99517413531813) (lf 97926090784102505085681668) (lf 110620845065368920025317422) (lf 12482723847))) (node (node (node (lf 900803498022609030) (lf 98967589650476) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040452267) (lf 5839167571) (lf 1144052860462039232)) (node (node (lf 116560313417877) (lf 126456722931776) (lf 116560313417877) (lf 116560313417877)) (lf 104465954168998) (lf 68725718605909) (lf 3375413)) (node (node (lf 6375596055) (lf 138554572243056) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 61029808136231) (lf 3391845)) (node (lf 127005338443943) (lf 4899512329) (lf 16175194289) (lf 15435874311))) (node (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (lf 62126769446929) (lf 12618104422856248672326) (lf 3514795)) (node (node (lf 963870386419851398) (lf 13893173320) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115288703129) (lf 139103053766813) (lf 3277119)) (node (lf 4362280977) (lf 106115691405495) (lf 7449960491) (lf 3506547)) (node (lf 828759099802173576) (lf 12175328519692063703106) (lf 16711876792) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 11068262641749675245580) (lf 15906480325) (lf 14093884496544902529086)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 136903762043033) (lf 3408153)) (node (node (lf 32437673631771) (lf 2031823) (lf 32437673631771) (lf 32437673631771)) (lf 104466222637210) (lf 105785658228184424395685918) (lf 3490125)) (node (lf 3557072931) (lf 175926223028272) (lf 139104396091597) (lf 10200743943))) (node (node (node (lf 1122439) (lf 11274838056) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 53331750395921) (lf 16980582641)) (node (node (lf 46731190509573) (lf 126456320278586) (lf 46731190509573) (lf 46731190509573)) (lf 103366442524820) (lf 6241869851) (lf 3457321)) (node (node (lf 846763051944411276) (lf 138552827412566) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557073053) (lf 1013431976714764496) (lf 3277149)) (node (lf 30239321546787) (lf 1630279) (lf 131407411994799) (lf 1105987))) (node (node (node (lf 95118293082253) (lf 11543273516) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715651750) (lf 1744981) (lf 3162371)) (node (node (lf 30238650343447) (lf 139650862661696) (lf 30238650343447) (lf 30238650343447)) (lf 104465886920854) (lf 53332555767837) (lf 3506485)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 35738356211743) (lf 843849) (lf 3457383)) (node (lf 127005875364007) (lf 114912455614601) (lf 974899) (lf 2031623))) (node (node (node (lf 1433759) (lf 12080242740) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 12618104422856248573974) (lf 3178765)) (node (node (lf 1677910025) (lf 126457259802696) (lf 1677910025) (lf 1677910025)) (lf 136901614280857) (lf 123709890863261) (lf 3408193)) (node (lf 10625612833327407104016) (lf 106115691372703) (lf 16040943787) (lf 3187075)) (node (lf 32438613270563) (lf 1794255) (lf 8389615675) (lf 13892780056)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 11068532859376786243596) (lf 1695823) (lf 17114718431)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 136903762026697) (lf 3244315)) (node (node (lf 10404369013426501148690) (lf 17047347326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187757) (lf 140202699612375) (lf 3342673)) (node (lf 3557105701) (lf 680003) (lf 1080994218401956012) (lf 11274616839))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 101553310987325458780586000) (lf 16980517057)) (node (node (lf 83418980732527781374738436) (lf 139650460008506) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 3260715)) (node (node (lf 1302559) (lf 16644833376) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 892997) (lf 3277151)) (node (lf 56628540137507) (lf 127008023060679) (lf 9372026984762365821102) (lf 1105999))) (node (node (node (lf 112161729937549) (lf 116559775957036) (lf 112161729937549) (lf 112161729937549)) (lf 35737416622121) (lf 12544200348022960848916) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 14362001475) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297269) (lf 68725718556701) (lf 3424567)) (node (lf 4362330137) (lf 34638576148527) (lf 6912811049) (lf 3309935)) (node (lf 26940786663461) (lf 972891882211803272) (lf 1666398940255895602) (lf 17046683655))) (node (node (node (lf 1140957193) (lf 123157382692916) (lf 1140957193) (lf 1140957193)) (lf 97318390276241) (lf 118761685827734) (lf 3162383)) (node (node (lf 119307280507029) (lf 139651399532616) (lf 119307280507029) (lf 119307280507029)) (lf 136901614182553) (lf 139103053717661) (lf 3178821)) (node (lf 2885984291) (lf 105015911309487) (lf 8389501035) (lf 3416479)) (node (lf 10994736881380318601250) (lf 5436448837) (lf 2072701) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 16644276252) (lf 2483200005) (lf 2483200005)) (lf 6936768500368374268044) (lf 909391) (lf 17114833145)) (node (node (lf 46731190509587) (lf 105565599039546) (lf 46731190509587) (lf 46731190509587)) (lf 169328347856932) (lf 123709622395033) (lf 3178785)) (node (node (lf 119859250970779) (lf 131955623329876) (lf 119859250970779) (lf 119859250970779)) (lf 103916399665309) (lf 9371954918371161129118) (lf 3490133)) (node (lf 3557072901) (lf 46734143692805) (lf 69826572574823) (lf 12080021511))) (node (node (node (lf 92919001391241) (lf 131952670539816) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 132506252353737) (lf 16711950529)) (node (node (lf 117110136348821) (lf 13893107776) (lf 117110136348821) (lf 117110136348821)) (lf 11437512784544503480342) (lf 122060556427418) (lf 3440941)) (node (node (lf 778271) (lf 16644882534) (lf 778271) (lf 778271)) (lf 9298023808194401632412) (lf 195720318058532) (lf 3408225)) (node (lf 96218610196643) (lf 1646665) (lf 62129856946225) (lf 14362001415))) (node (node (node (lf 647199) (lf 131952938975276) (lf 647199) (lf 647199)) (lf 62126769446957) (lf 120960776315028) (lf 3326211)) (node (node (lf 118209782161559) (lf 2031683) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 123709890978005) (lf 3391803)) (node (lf 6509797401) (lf 69823216705567) (lf 7583899689) (lf 3482023)) (node (lf 6789194545579406164104) (lf 876621) (lf 7986798679) (lf 94568200896536))) (node (node (node (lf 663569) (lf 138550545711156) (lf 663569) (lf 663569)) (lf 132503030833297) (lf 119311441764553) (lf 3293455)) (node (node (lf 119307280490633) (lf 14362992726) (lf 119307280490633) (lf 119307280490633)) (lf 9150449853405299277976) (lf 69825498701915) (lf 3342663)) (node (lf 11476967587) (lf 140200551866527) (lf 68727060930637) (lf 3539325)) (node (lf 129205167038635) (lf 7315628109) (lf 1711436586065690716) (lf 139648178307096))))) (node (node (node (node (node (lf 286739) (lf 102265050841116) (lf 286739) (lf 286739)) (lf 1417261) (lf 14832771277) (lf 69827243663455)) (node (node (lf 936845489248239752) (lf 109963377180726) (lf 936845489248239752) (lf 936845489248239752)) (lf 3691421747) (lf 123709622509721) (lf 3211543)) (node (node (lf 972878684850667656) (lf 16107044943) (lf 972878684850667656) (lf 972878684850667656)) (lf 11585104749883086422042) (lf 69825364418591) (lf 3260747)) (node (lf 1351717) (lf 9371806279240076607646) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (lf 1433647) (lf 1712209) (lf 17114800321)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 103916265447573) (lf 1794139) (lf 3309863)) (node (node (lf 86322065875085) (lf 126458199326806) (lf 86322065875085) (lf 86322065875085)) (lf 106115557138605) (lf 1585320401457348688) (lf 3490135)) (node (lf 94569275629730) (lf 117111747322053) (lf 110621361574202983892762670) (lf 12483354682))) (node (node (node (lf 900812294115631238) (lf 100067101294636) (lf 900812294115631238) (lf 900812294115631238)) (lf 12819226791) (lf 6107603027) (lf 1144052859925168320)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 68725718605853) (lf 3391797)) (node (node (lf 10671579287) (lf 139654083887216) (lf 10671579287) (lf 10671579287)) (lf 35738356244511) (lf 13208400242012120989734) (lf 3424613)) (node (lf 127005875314855) (lf 12101424440460528091144) (lf 1085498367919390896) (lf 15436144742))) (node (node (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (lf 91882494582086001678942224) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 123709890928845) (lf 3326271)) (node (lf 6509764625) (lf 106115691405487) (lf 13355992209000642732074) (lf 3539315)) (node (lf 828759099802157192) (lf 1695949) (lf 8523849851) (lf 10201096216)))) (node (node (node (node (lf 1327238) (lf 10469629980) (lf 1327238) (lf 1327238)) (lf 11068532859376786292772) (lf 14832738445) (lf 14093884496544902398014)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 123709622493385) (lf 3424537)) (node (node (lf 32437539397651) (lf 16912449615) (lf 32437539397651) (lf 32437539397651)) (lf 103366643761306) (lf 123710025195735) (lf 3178833)) (node (lf 29140078370853) (lf 869299194305118384) (lf 139104396091565) (lf 10201653272))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 62127843418129) (lf 16980582625)) (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 6376087635) (lf 3522857)) (node (node (lf 990895282651873428) (lf 139652339056726) (lf 990895282651873428) (lf 990895282651873428)) (lf 139101174472861) (lf 1925351) (lf 3342685)) (node (lf 30239724216359) (lf 56630687899719) (lf 140203773485231) (lf 13422362631))) (node (node (node (lf 112710479126669) (lf 109962706092076) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 1531274456545771588) (lf 3187075)) (node (node (lf 47832447000599) (lf 13422362691) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719541) (lf 68725987057741) (lf 3522869)) (node (lf 14966579351) (lf 69823350956087) (lf 843817) (lf 3359083)) (node (lf 6715398561535624495238) (lf 972891882211819716) (lf 1007699) (lf 2031751))) (node (node (node (lf 1695919) (lf 13893009460) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 119311441649815) (lf 3195149)) (node (node (lf 1677893641) (lf 131954818023496) (lf 1677893641) (lf 1677893641)) (lf 106115288604825) (lf 139103322218653) (lf 3440961)) (node (lf 10625756948515482959888) (lf 140200686117047) (lf 1925291) (lf 3219847)) (node (lf 58827831877675) (lf 1925327) (lf 8523833451) (lf 116558433779736)))) (node (node (node (node (lf 1409392645) (lf 123155772080156) (lf 1409392645) (lf 1409392645)) (lf 103915728511147) (lf 663631) (lf 17114718399)) (node (node (lf 29138736029715) (lf 16644489270) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 119311307448473) (lf 3277083)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187741) (lf 140202699612319) (lf 3375445)) (node (lf 29140078338053) (lf 1613893) (lf 1135037413930401964) (lf 11275395112))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 101553901283135817486237712) (lf 16980385985)) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (lf 11437512784544503578662) (lf 14967087323) (lf 3309867)) (node (node (lf 253979) (lf 138553498501216) (lf 253979) (lf 253979)) (lf 139100905906333) (lf 892965) (lf 3318163)) (node (lf 56628540203047) (lf 963883583378350214) (lf 9372022478413690945710) (lf 1695879))) (node (node (node (lf 253969) (lf 117659287601196) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 1531274456545656852) (lf 3260675)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719529) (lf 68725718491165) (lf 3506487)) (node (lf 6509813785) (lf 34638576148511) (lf 925769) (lf 3342703)) (node (lf 22542605918217) (lf 647245) (lf 8523800679) (lf 17046757502))) (node (node (node (lf 139277) (lf 126455917625396) (lf 139277) (lf 139277)) (lf 132503030833321) (lf 999917878962077846) (lf 3211535)) (node (node (lf 101715094462601) (lf 14227767375) (lf 101715094462601) (lf 101715094462601)) (lf 7084382990303170461848) (lf 139103053652125) (lf 3227973)) (node (lf 2886000675) (lf 105015911309471) (lf 68726792478765) (lf 3441021)) (node (lf 102816082665643) (lf 5436448781) (lf 1711436586065690716) (lf 131951596797976)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488486564) (lf 1712335) (lf 17114833137)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 169328347856916) (lf 136904298930329) (lf 3244321)) (node (node (lf 1286173) (lf 16644735060) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 9371954918370892693662) (lf 3539285)) (node (lf 95119098552483) (lf 5704884293) (lf 69826572574767) (lf 12080701492))) (node (node (node (lf 110511187435657) (lf 16644374568) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 123709085524113) (lf 16175079617)) (node (node (lf 98966516727957) (lf 116561118134336) (lf 98966516727957) (lf 98966516727957)) (lf 93696104730988573316399126) (lf 1810525) (lf 3457325)) (node (node (lf 2080595991) (lf 138553901154406) (lf 2080595991) (lf 2080595991)) (lf 9298023808193998979228) (lf 1892455) (lf 3440993)) (node (lf 100616656707747) (lf 44535120453701) (lf 7584210993) (lf 14362402902))) (node (node (node (lf 647215) (lf 16644407340) (lf 647215) (lf 647215)) (lf 62125695672337) (lf 118761551593620) (lf 3350935)) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 123709890977949) (lf 3440955)) (node (lf 4362313745) (lf 69823216672815) (lf 1925227) (lf 3359091)) (node (lf 828759099802173604) (lf 745551) (lf 7986798647) (lf 98966247473176))) (node (node (node (lf 9731940489) (lf 139650057355316) (lf 9731940489) (lf 9731940489)) (lf 106114751733905) (lf 136903762043093) (lf 3326223)) (node (node (lf 119309428007061) (lf 15033172047) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 69825498701911) (lf 3424585)) (node (lf 1351843) (lf 140200551833775) (lf 68727060930605) (lf 3359103)) (node (lf 102816082649251) (lf 6241755149) (lf 208915598770268) (lf 92369446043676))))) (node (node (node (node (node (lf 548899) (lf 105563585773596) (lf 548899) (lf 548899)) (lf 26941055131685) (lf 15906513101) (lf 69826438225983)) (node (node (lf 1543675923) (lf 12214460470) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 136903762043081) (lf 3227927)) (node (node (lf 972878684850651272) (lf 16107823216) (lf 972878684850651272) (lf 972878684850651272)) (lf 94905178124557991190806554) (lf 105784551419033653416149022) (lf 3293515)) (node (lf 29139809902627) (lf 1581121) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 3288719403) (lf 53331750395977) (lf 17114734817)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 6376104027) (lf 3326247)) (node (node (lf 121508719730843) (lf 131955757547606) (lf 121508719730843) (lf 121508719730843)) (lf 106115557138589) (lf 15101321433) (lf 3539287)) (node (lf 98967590576290) (lf 13691846853) (lf 140203907735783) (lf 12885426183))) (node (node (node (lf 24740957888517) (lf 102266124582956) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 5704933395) (lf 1144050660901912768)) (node (node (lf 30238247673875) (lf 16644571200) (lf 30238247673875) (lf 30238247673875)) (lf 101167352037526) (lf 53332555767885) (lf 3424565)) (node (node (lf 12819095707) (lf 16913465468) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 130857387475110) (lf 3457381)) (node (lf 100617059360931) (lf 114912455614661) (lf 1007735) (lf 16107044871))) (node (node (node (lf 1302663) (lf 105565196386356) (lf 1302663) (lf 1302663)) (lf 97318524526761) (lf 12618104422856248672278) (lf 3178761)) (node (node (lf 1677910037) (lf 117661166649416) (lf 1677910037) (lf 1677910037)) (lf 101716973658265) (lf 139103322218709) (lf 3350935)) (node (lf 6510092313) (lf 106115691405471) (lf 15906726059) (lf 3252619)) (node (lf 1400875) (lf 1794253) (lf 8389615723) (lf 109961363914776)))) (node (node (node (node (lf 872488965) (lf 13892812828) (lf 872488965) (lf 872488965)) (lf 11068532859376786292748) (lf 15906480269) (lf 14093884496544365527102)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 3691405347) (lf 136904298930389) (lf 3522841)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 140202833862871) (lf 3211601)) (node (lf 3020234789) (lf 565315) (lf 132507057627309) (lf 10469212167))) (node (node (node (lf 1368199) (lf 11274936360) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 62128917192777) (lf 16980582593)) (node (node (lf 46732801122309) (lf 16644522042) (lf 46732801122309) (lf 46732801122309)) (lf 103366241058964) (lf 6376087579) (lf 3195179)) (node (node (lf 990895282651873420) (lf 126458870415456) (lf 990895282651873420) (lf 990895282651873420)) (lf 103915996946589) (lf 1892515) (lf 3162463)) (node (lf 56628540153895) (lf 98530627489893313900199942) (lf 140203773452463) (lf 13422878792))) (node (node (node (lf 112711552966797) (lf 11543371820) (lf 112711552966797) (lf 112711552966797)) (lf 26941189365801) (lf 1531274456545771540) (lf 3195139)) (node (node (lf 47832446984211) (lf 1695811) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974313) (lf 68725987057693) (lf 3359031)) (node (lf 14966841503) (lf 69823350956079) (lf 7584145481) (lf 3211631)) (node (lf 8486285992611741450374) (lf 972888033719779464) (lf 1007667) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 116560312827956) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 122060287959238) (lf 3244301)) (node (node (lf 1261021641035644936) (lf 16644636744) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184553) (lf 139103053717709) (lf 3522881)) (node (lf 1335331) (lf 140200686117039) (lf 1941613) (lf 3375485)) (node (lf 58827831861283) (lf 1925339) (lf 8523833435) (lf 117657945423896)))) (node (node (node (node (lf 2483134469) (lf 126454307012636) (lf 2483134469) (lf 2483134469)) (lf 130304812884139) (lf 647239) (lf 17114587327)) (node (node (lf 46730922074131) (lf 138550679928886) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 136903762026649) (lf 3326235)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 140202699579551) (lf 3391829)) (node (lf 3557138469) (lf 46734412161093) (lf 1957999) (lf 11543085063))) (node (node (node (lf 79791760533807327459983364) (lf 123156577386536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 123709085556937) (lf 16712081633)) (node (node (lf 117108525703317) (lf 109964048269376) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503578646) (lf 14832853147) (lf 3375405)) (node (node (lf 253975) (lf 139653010145376) (lf 253975) (lf 253975)) (lf 9298023808194401697964) (lf 565285) (lf 3342687)) (node (lf 88858040197222780681601030) (lf 1035941177416278150) (lf 1974385) (lf 14227767303))) (node (node (node (lf 385041) (lf 123156845821996) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 120960776315076) (lf 3285391)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 105180088500219139439820828) (lf 3522871)) (node (lf 6510092319) (lf 69823216705591) (lf 925737) (lf 3408241)) (node (lf 10920688686960707141640) (lf 630851) (lf 8523800663) (lf 85772107743256))) (node (node (node (lf 139273) (lf 131953475846196) (lf 139273) (lf 139273)) (lf 106114751766673) (lf 122060220711062) (lf 3244303)) (node (node (lf 119307280507017) (lf 14228774996) (lf 119307280507017) (lf 119307280507017)) (lf 9150449853405433594024) (lf 1826911) (lf 3211591)) (node (lf 10699336765825203077155) (lf 140200551866551) (lf 8389533805) (lf 3473789)) (node (lf 102815948431523) (lf 6241755205) (lf 208915598884972) (lf 16644243480)))) (node (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486540) (lf 1695943) (lf 17114833121)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 136903761928345) (lf 3277089)) (node (node (lf 1946378253) (lf 138552693194836) (lf 1946378253) (lf 1946378253)) (lf 103916399599773) (lf 1843297) (lf 3359063)) (node (lf 99517145063587) (lf 46734412128261) (lf 69826438324327) (lf 12214255623))) (node (node (node (lf 110512261177481) (lf 138549740404776) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 132505178546321) (lf 1144052860462170336)) (node (node (lf 116558702772373) (lf 117660629778496) (lf 116558702772373) (lf 116558702772373)) (lf 105015642742935) (lf 53332555817045) (lf 3522861)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 7986864231) (lf 3490145)) (node (lf 127004935774371) (lf 5436416071) (lf 62129856716849) (lf 15033171975))) (node (node (node (lf 9961593105864873607174) (lf 138550008840236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416572945) (lf 120960574849172) (lf 3449251)) (node (node (lf 819742003801809030) (lf 17046683715) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614297241) (lf 139103053766869) (lf 3522875)) (node (lf 6509797393) (lf 69823216672799) (lf 7449976939) (lf 3391859)) (node (lf 792726454291169416) (lf 876623) (lf 7986667575) (lf 100065759117336))) (node (node (node (lf 11879456909) (lf 102266795671606) (lf 11879456909) (lf 11879456909)) (lf 132504104607913) (lf 119311441764505) (lf 3358995)) (node (node (lf 828746454143238280) (lf 15034081376) (lf 828746454143238280) (lf 828746454143238280)) (lf 11585104751532957909034) (lf 53332690001951) (lf 3162443)) (node (lf 11476983971) (lf 140200551833759) (lf 8389501005) (lf 3383707)) (node (lf 129205167055019) (lf 7315496973) (lf 16980353213) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2296096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae2588cb0d161f2a7c2fc4b0d8992113a585c5cd089d2c2606580c712f52c1e0c98a3a960b0cbc1544b03853e2c062e8844e88ef13dc23b4aff8bf62bf654f844e95f706f44e84277819a177c15b426984ee09a4037468f8aee17da346c7690d191996332868e8ceb19d402f4af981720aaa57bc0bb05551aae37686d315a1198633086aa95eb071416146a98ed21aa2579c0c514dd1c5e31689368e071c0c1f1468b8d161c5a578c44308992bbe06d847295db122c2f14aeb815a2ba62658ae787321152572c0db05892b8e19f82c295c3110c496412f821204ba56fc0db15bb0b6c1624adb814e114256cc1bd05851c16395865787c6195c3824ad7818a291a111c04f04450d4e0d6835305692b56143899695a7036c1634ad18bba06bc15a4acf84b615f45654acd8bd60d5c2ec8a6d94da17da565c5eb06822b262fb8ac793060e2a562c025004e0ae2561c3710bf127162e785cb13892b0605382a28e3f1dfc38f4abf86c60c2a371c31105511a0602f83610cf21d4437140b3801202cc325876b0d011436286846e957b035c0374abb869a0e2a4d1c9a30db11df63be877f0d852ae6367876e84df09bc037458b8a5e00322c2c5850b160fc237fc3b308dd193632686ff07c52ade06d8a46956b166c27e860e95670adc15a80cf036a06cc4bd4ab18bca17da557c28705422ab64c385f695571da43ba4aa9829212e428d4aa78886119a308c0a7053a1744228460f8c22171c3074aa58be20bfa551c5cb0b9e1832550c19310f1091e123823d03c52a7e3ba87198ed21c62541c27115052a762ec8357056d2a6e0fb83089533173c2fc4a97951601bc54ac11506ea0c2a545c1f515152a4e22284c308a52a460f38308951f1c041f14a8d851a0d041804a5f8176297a545c37306112a2619982aa950f0a1c150437986f20dec0374a8586ae232a541c19d03b52a0608a830c94ff07dc1864a7d816e297a1b3c4730f790d961b2836694f713f4306426784ce01ba53cc2e7016a0aaa53bc379061129d60e08373058129ce2c085fc94e3082c109856103e529be19f82c494db18341b8c9bd0edd0dbe1b7837100dd29ae0f1817903c929a61b182c494cf11c43f74a65933e1142531c323061529861bb82c494bf13cc22d4a5d8a620fc252dc99f054129661988a5783420aba4fcc1a113f1295650082a294a718b441f4a518ade1712527c1a3149b09d40f24a4b838a0782524c1a313f1291e1d98472837706ec0064a458bca290e2c085f69483134c51fc5eb0bf10f3e1e7840293f7068c4fd4a2d842628b42fb4a3d8926178a0ddc19d04ce06ec0ef43cf87a20f3c1d2844094770a1414f4a39837a00321b3c36700dd28de0de82c0946b1d043bc4a33837a0b1a518c26d0382078a517c41d083e0f4234cc6650d3128b63bb86bd8eb61af2515c26d00dd1d0e3b987429453067c1544a27925e15244984a259282288e2a4893a94430b9c50fc49f0bc5100e1e883cf08060ea232fc65f0e79287624f8a1b85e2178a50cc44308a1285e2878470942b1a14509c76d0d211ae63b986b89417282c3634a118f920032507c7a912c528363e6800c94171da435d49c7938e1c5a504c4bd08b5281e13881a305c2076a502ca0504e209d44624a05909209fc42d4a038f3a0032500c9690dd527fe3cc800c93fb1db435749fb864a0aa24fcc331055127de21d83d093eb0bcc173887893e7127c24a891c93e30bcc17688c693df1ee447b806e93db1ea400647458ed21d124f5c7a500191ace34a87510d6527a632f871908a915062a0860a93cf09fc0f149e58cbe1d1429d49e390ce21ec317887893c3245c49086231239277e17582e71079277624f8489125127164e2838a93b710241d349d982fa0aa24ebc3570c19275602f83e30cea274e3b6870093a30b0c163814b01c1273e24789cd89d2116a273c4e708b51cfe3a0873e93970bac4e4c4970bc51dc63b889c78ee61cea4e2c60b135726ac3be47498ed21d2236bc6650dad270e0b0880a938317fc15549bf82120c024dec77f0ef926ee0c1800c9373051406f49b7822e12ea4dac7830da71da436949b3838a0b0c2a3852d049216ca4d8c467135f1e0c4d6c7690e4526ae3bf86e893530a744d3c6650d991b1607786c50d171dcc34549a58ba617e43ae89a38efe1dba4d0c9a10eea197c3638719053614dc22649a18bf217f42e785350a660a6c226899f8cc61b2a4cec4d30bf1199e3ae85d28073017c01c86730ed6199a4cdc0bb055d266618d82ae8cfb012c111465d80be197433e4997831a0a6a4cac04b0109264e0cb829a93230a1c4c7c1930535263622185d29317122c4734989850e17ec14e898792de1dd2331c6630e352616143829c93071bac4c0c7730ee125fe0d0800c92fb1ba4367c77f0d9d25ee004805f0c9e1db433a46538012194632986508e8f1d6c3a34979850e0a6a4bbc285053525d6142829c8ddf199437749738ee61c5a4b8c00907c619443b3870292df197c363496d8bd617da32dc0090cba196a4b5c6cf056d25a63b986c492cf017c13286730ed61b024b2c1a30551258e0cf800c92c307140f1495f907621dc4aec2e90bc5256e44f88a512b30e64226495782f600324aac5df019a11a24a9c4e309ea0fc24a8c0d109fe0d2c23385d1056d253e457885d12820d044a6c25b0715) (ReplayFast.packedGroup 6 0x58c33c4be786822f4c37486cf17ce23cc2ad894497a72f7c5e94be786820a345188277018a2f9c5f4c16712452f9e2398be5876e2f8e297872897c3095c1c583010db61baa4dfc9bf02592f7e12b838a976b0ac45da49f98bc227e43af4bdd82b220725edc48711e12f6617c89f914192f5e0ac880497ab05644084bd382ce215a5e8c62f0fc52f3e0ad8806979b156c4a14bcb82b2206a5e4c1591787059c40a4bbd895e19425dacbb5177a2f0a5e3c62f0c5a23025e2c62f10912f0e3fc87e30c5e1fda5e0c1e912f52ef65de88c7128e206c31a815b12652ef65de8807177f18bc40e4bbd977a232431d815b12692ef6317862d02b623025ddc8c505ca21da5dacbb50fbe05644014bb5977a2eec3ff880510361f5c3fe881d04ae0a341a0838b0dd21b3c13b8ad11026205c30d8bb5103d2ef65dd881b0ffa202c40e862b0ab620625ddc1590ff21fdc5dcc62d176f05843f84bb594622ece0628a9c9763176415a4baf851a06b40f482b50b8e0bfa5d6c82f105625ea071c14501c52eae0c58ba991aa23f43df897a969f09542b889d48cfb0c7c33e4b41833a06f416382c301ae0dcc037803b04e6076a557c36306260b5c1c68b4104d12a3e13882ed07191ee6142876b053a1ed64b486d08f230ddc1874085807a10fc042477f822e2d3a3b9c2890516194a3b6c57710751dae14282b68ed30a1415a47678bd62aba3b2c5df17511d8e3e0800c8ec31f44006475f8f1a00323adc7a100191d663dc800c8ea31ef4006474d8f2200323a5c7d500191d063ca800c8e6b1ebc006472f8f6a0fc2394c03100190ee620f83b8876b107c1da43b7883e0eda373c7b500190ec620b83b0875f105c1d743b187220ec21d7c391075d1b9637386e48d4f1b9c35346978dce1a5a338c6e70ce10f8e39a83e280bf1cd402f40098e6a002232ac7510ca91a8e3b386a28d0f1d9c34346f98ece1be2392c76d151d193e3b6864e8d071db4341466d8eda19b2339c76b0ce51bc63b5872e8d5b1bc435646bf8de21afa33dc7690cf51bf63b486fc8cef1dcc33b46db8ee61b6a259c741096510063a084008e171d0439247078eb61d62350c75b0e9515963bf856482ef1dfc0bb40918efe02422e9c7630ba519fe3b285d28cf71d842e946778ebe174a2b2c74d0ac912ce39484b288031c2c20043e38e0e0f8a0bbc6a102ed024633f809080bf19ec02f46738ce6017a32cc67700bd002632c80088cab19540044ab38bb62aca4d9c2cf13652c260128b0892a3177c4a846af88361aba01cc02300712d3e1b18b4e953b121c5234a31851a2a722d8c2d5146106de01381b681a7009406941b9804e06e221ac4150869168e20d85a28b4b106c2d245078832141a284c4190a110e8e1c783a2806f008c01b43b180520ec21d7c029075d10ce20a84328a17106428540d5804a0352022c02b0089010e01580428883107422040e1805a0382071c02d01c5037e01680de839f00bc0e7451b884616c20e6c02f03991086210851a8b67108c2d945198842146228ec4210a3916d621185b49553108455449b9805a26e25d4c443019a119a5d3c6890cf319e402f4b3d89a62cf25d2c4c90bf12e8e14582890322194a5d0c0a71309274e28383e313a61cc2327c64f00112e7e36d87730f012e760f3856f04392e6e049812c973328fc084877b06021b7e37886de8db31dfc36c4b97818204c2135c27b04d601ba5cac11106092e4e4c28b918d86199e3bf8666931b1ea40be800c8e9f00f44c64701815e194608880090ca21a4a21ec43d0a551abe1f185a30e021db43a7469189ee11ba002c76d0d221abc088800503e12e3e06e82c4971b0b5c1624b0196020a725c5c98705452e26016802f05952e1e287861896870b6c5a14b8595fa17e25c1c7a916b52e06016802f05812aae3bd86cd8de21b344c746c795561b1a5bfc1930fb12df60e4800c952f0c7c54b4b7b8a0a140c4ea469b8d36017a1dec525077a118a0b5c05f02d61a6e339876b0d350e160328063070925ae3bf896a967b02b459e4b79815a26125bbc35712892dd62f285f888eb0ecc23a46798ea219e25b9c60b03522dc62cb8546881b04ac206805296df0a145684aab955628fa4cac8a9116613f4453498d887e26523aec77f0eba26325b6c0ad16d70a1414e871b8d8e1b2c3b487410eea1c6c5b4c44f08aa173429985fa83f70c7c0fd830896cf1bc4366897496cb110c2274b638846107c2a34b618f8a003259cc3ab16c110262f28b38880b102420283cc86d30dac1b4806e96c30e541e64b5f805e00c42a34b5d850a265a515c27d14552d6e51c82c286ff0df41bf806e96b3036c0824b5781260a725aac03b01092d4e142899296a30dfc5a04b4f862a0c2a51ac71b146a17f25a6c5f9169717342264b49888611a25a3c02d00192d162e385f896870b0c0e0806f1683035c1624b3f81b607141634b3d96720a7259dc0c508e12ce63638aab0bf12cde06284f708e12cd60ce81f704352cce01f81e296630afc0f14b2f889213e42314b2d8bca1832595c04b0261192e3b5864b00111bd63b386f4965308a415a4b278082078a391c49f00820f4a32fc65f0e452c9649f85dd11312c8e49685df11312c862418470963f0a7458ec99f089d2c6e2f58b19899e17e2384c70907c52c5e0d482ca962b0b4c1624b13850a)) (q (ReplayFast.packedGroup 6 0x164448383f099630d7c1ae8674995f1dcc3814cad859a0aa2655c289051606446544b17867e2c5a654c65318b1329e0bc82c2994b0a54223867689b3325422783f709b1328e1a38bde9943323c1468882993f06141574c9d859a0aaa64dc33106661ffa395c429098e14921fbc44f07ee114226cc6570e56136264cc393071e114264bc25306860e2a64ac445094e113a649c13902761832648c41b08321822647c3930ccd31ce2f8850118e532062f883590b3a182a1b3c367107e320441e4c8d8cf61e0a645c62b1075322663f8828990f15544164c85985e20d2641c549107132063ec862f190220a2624c347189132063168c7f82ce20da63ec9a7175f065c150436786ce1fe44a38557128618e45d788c898f712642f14c7990be06843b04c7783520b0a1b3c36718dd31d62cd85d50c1112fe22284bf089d31ce1ad860c98e305f45064c6f941a15345e84c6d8bae24a2634c52f14190d9e1b38c6898d71bac4b4899098d31fb4317862d17fa22f2633c2d9058d31961048aa4989f24bc627892488db11b41634c6392d20a8a630c8bb07e1313e2218c4e98bf15644744c5d804a008c0774c5b8aaa227a06ec0dd08e531661a783510cb1315e2f8834714f5315643683f098a70b0c163814b01c131460ac8814987722241f8436786ce30ec317862d0c56155c4628167126110862ad889e81bb0374210846e989f0284265844e989b17c453d4c4b85a6178a624c5f1150930fe16982a898771f8461f8c3a988f18244d78462988b15643f34c43897e131c3844c3f8c5e186c31587e30ff61fd41a3826107161bac4b48b7f12f130ee3ee87df05a61f84317862d0c361f8c3f887fb0be20d1c61d87ef0bae13f430687870e162a9c06282c5058e091461f853d039e05e415482ad18830ccc05f4c3f8fbe1fcc0e4875e987b167432c4c3b85a618ac61787e70ab61fd253dc5d714f530be24385e2950b17542cd860a86cf0d9c542891f0ff230bc4584c398cb21be41d84c378ab223c261ac327055530be4a388c90c4a18ec31c8935128630d44a5890d0f9e30bc3688c3712d22b52617c357051a30ba61bc0a7051a0d5c2f88b9b0bb21b4436989690db625cc0ad8783053e0594306860b030e140427d8599186614846104c35928e278c46482e5051a18944a583570c72250c2f8863b126a176461786d30f06183427e892b17b7156c5ed85e2985f09dc5688a31125624f40628a9d0ab623c2542c367150a226c31788ae950b0d9c5428c2e9867017c33c86b50d2a07c40888306986313ec28089d4985f231c616c6331857155c4a04bd18a5e24ea542c367150a2f42614c54d125d024622380c70121309e31589309843111c2274a85950a3082612c62f1847186c4654c21851a18bc5e3861b0c56231446585d90be2308436987830ab6183430588b709ee13f42cd88bf14ce230a542c62f0c362a12610c27715a228c445f88c3018a2a742ad88b6973717640d6859d056a26d430547998aae1fd21b3c367128e24743fb88af06821e64053898512d21bac1c5826102ce250431889328f330d9c45787f7128e2e6c42e8bcb06822f7c37489bd0db21b3c3cc8949183b187c5ecc16712652e6e1b3894710f20ac41c38bd886cf0d9c5cd891f0ff222c40538341130a25a4375838b04c22ebe0b389430c6e24d25cdcbaf050a0d045cd8c1d18422ee44cb885298430d044b486eb17be0e2c1308c1f8c56216a60ec7db181f2f7c5fcc6eb12d2265a5dcc0a705392e6e5cd862d0c3618ac5dc8bfc8d67044435981f097730a14053829d0d861b3c0b38bf9126d2e6e5cd8bb90fad2e6e1a08285066a186c31587fb0fea17c41308abb0dd21bac36c896906020a740848b9a86cf0d9c6074c1b927a14bc3b04c198ac6305e02f87530b4530560d082a89827188c608c1671269303e4fc8c0d926a302e31b8c098aae250a4fcc1670ff10d9e1b389f9175d299e24386fe93f330143ee87ed13f2186c3fd85f10bb20d0453386d30f0618ac3fa861b0ff6182c2cd8bff8fe614bc3af4a678c561fd430d87fb0be2176431687f10fd21e2c1a0828d15a228c415a87f3018a06b453387870e1605a40ab865d0df6302422184fd17fe118a604c0c50fde2a74603c55b0fcd299e30d87fb0c5a1fc430684f709fa299a602c62b0c5a300e0b38c018aae24c25ffc55b07612ff60b3891697f7155c4a24bf9851a0d0451880c515a209dc491892f12622a742ad88e897ef10a44ea4bed8ab223b25f0c563176b002435a81f086cf2ed41b38baf8fc218b45f84367823a0a341a083670fb62f845ef4367975e0d9a5f5c55b17a718ac43b4baf86820a34316861b0c562f4c37486cf0db226f413b8baf17da1e644268be78ab6216a5d7c92d128a121c2ad88f28f330d045d7828d0bb217c45188ac50c16183406380cb17d50d9e5fb8be7005a00c43cc87a504ae0a341a0838b0dd21b3c13b836697ef04743ed87e104ae0a341a0838b17c31ba436789bd0c5a1fc430d87fb0bb217c4518860d17c2050c27e84fb17eb023450ac111142a03525f3c62d0c3618ac5f38bf097e7059c4394bf182ce22a25f3c34117a61ba436789bd17ce2fb45f7c167126d2fb61a0828d15a209dc2ec85f114622b1415a860b0c1a031406380cb035a2fac42a8a9d10b12fae20d85f1023a2f8425781110d2a) (ReplayFast.packedGroup 6 0x129c2af83fb0e1136ee15a81d3053536de2ec85e5050a36e415a81d305361b0c4b789bd0eea36da6dcc5e50da21b4c4c087831b6f17e42908b2c9b6b1bac6d9c969131d36c64b9844c9b5f0cfc1c64dad8716055c1a4816913a91aae1a686ab0b3609844e2465f93021c8227fc65f0a4913e627f84f913a9369e04981851a01367e0498a089b2f0a8c14d80a30ee5363e049809f139a20126b6c6750cb2193c3b98095053935ae2be85fc9acb132458ec0a7163a1dec3ba89a70e322c0258ec0a7153217e45dc85cd16392fc62b987028ee3188c4594421884222a45f8889f09321dc26b1ca6505452fc65f888271ad6365a5f8c421115218dc2ad88ac92b7123c2f147718c6e363c456442192b61f846b1889b05b218e44568bf10ee2359421088a49acb024c6b24bf197e235b26b2c0a70142219461acc35100910866b288271b5210826bec34f06a227525f8c51f17e211844ad87e11ac222c42668d9f115a15ec2148d7d0ef21cfc292899502ce2bca6becd610bfa22c2579c62511351dc64ad87e11b3a1dc444f8d61116213046cf88ad17e2112427c85e90a3e189416c88b31afa2bcc68d878112e62c346d488a495e7358445885b90bea1dbc57985e29afb147c292873915e635f23b8cd61116213046cf88ad17e213e42f4842f0ee214926b6cd6d1aca209a2b8c5711b4d36ae12a8b4f13aa369e2f385f69acb35ac6b24d6d9b4e22cc3108d6c9b530b6451e4da79ac6226c31c88ad17e213f42eb8d61116217944ad87e10f462274450816502aa34b4558876f137a18246d2c59d0b3227525d1c2a317460a726d1c443162313245884d6392b6358a6b2c95b0fc2359416c8d9c9b43110c0538b0c9b3f256c3f086391b3b059c44d4d9b934e0a6a6ccc52d0b651dc63b885f89b2f0b746b2c95b17e211843d289d097e3359445686391136256c3f0863717e1365667085731561364e16c8d9188fa178a6b2c8a71b22226c16c8d650bc536464ad87e117e2120c6c7c5e305ba36362ab88269b0f0dc4558495b85be256c690c49d0bc5256e6b088b11152361c24b88a50992122c453849f113e362c31088ad12b61dd4690495b8992256a069c08701a5256e38c895a9b17229c22188a9099222cc4ca85e50bae17e43b787750ef21c7c38c8d898e7e0ef42264d8785be178a32fc65f08c534b66b085771161053e23882c7048a053c1c043e787ce12d46964d85853a360e049845a9b03260422d84bd0bf135fe16f8ae49afb22a42f182d905be358c44d4af39152358445888b30bca26f438f8487092617844538995114a110c53d85d715e6119a6bdc2eb143d35e619782aa9aef0b7c1634d758aee2ac26b9c0b9055932b61928cac9ae314bc4f54d6f88e605360a6846e9ac33584317889b0c5a22a46b7882705e6358a6b7c62b1adb155c456414d829a037a6a9c6d50da61c2c3c18d529ad706f44f549b185860b1c19f80c51362183a6b4c6730cd601226b3c0b908b535962438c5a9ac3178c316862f113622a46b0889f093e358e0b387e09ac318ac6afc5551159271e4e3844c97ef17b45fb4d5d8df61be432e8c590b3a183a6adc44308c52fde2f789d4886310c45fb4d59819a355e13b85d108cd355611886809aa7119c2e68a7a931f0a144c74d518886113c23189730e41353e05387b89a9b065c1514d4b8b120fc24adc4430896256a355c261069a1aac55d4d49859e2bea6a3c1810bc607740f084930102010a4e0c2d31381276e4ed845a9a8b19ec3ba4d43933e0a7257ec0a109a62bf45204d41930617da69fccfb109134f623e846e9a770ba4698441188721042140c23f050134e600f8ada9a6f066c14f4d0784ee341c3b24d358bb202b469a428182fe080a137c28104dd34d61a687b89a670a141a682b69a63068c18c82a89a5f25a44b986109a5b0e9c22b4d2b8b9e182a55ec2d706d20b0c16281cb157934a616882c69a4f0a3c148864e9a4b1c744d38bb89a4717e454f8b649a4315dc2fe4d1f865e30fc68ec1a10eb1346e2eb84fd0c1134662bb81931a2f17dc68ac9870535344e22a84bf072e2752688c6c717411a2e34580ee9a1f333442b8c3f1a1b06843b14d0b8602023434bc2ff0602158408886970e11342622284c319ea17e2683c70b0da9341622184c90bea1dbc3ba871f0e32113c67f80a710f9340e26489e993d217d2680c2d3055933ee1978cfa99ff110c2eb84fd161a039c2334cfd86ae0a3462689b504ed33ee61f8cf9834227b267bc1a1142127a64f4877499eb1dd438c844c99a323f46684cf391d20ecc4914cf18b02211a677c44708a133860b18ce099db13dc5964ceb8bd6290a09ac345026933a6146867699cf0a4c33b4135826a0c02672c22d0d5d0d4e146835286ab0a34065835499c71e3c40489d4972b17442238b9499c3337466fc15313a93376129834f0715336e3ed8c150ebd33662af89d499af15cc2fb4cd58fa6237c4ea4cd38f8e23644ea4cd18f7e23544ea4ccf90320cbc42d4ccd902a0cbc42b4b8f93021a3a134c38d171e09a2382c70509ad332e19383250ffd04f609e8300999313442bd85f4998f105420c8524998b0e4c1c7844c9987050409e830698bb317464c89d49983058c32c4cbf87ee1c2265ec56303e10d561aa82b69977243c1f84cb9868e32de130838a996b064c5604cb38b1a))) (q (q (ReplayFast.packedGroup 6 0x22c42f28385006635c4413889d11421b3c4de8b2d0c16157c291824d15761bac4b48973130217e41fd84a70cae1ccc07481a903c2061425f897710c912fe6b888271ac212fc45840e9884221fc30385d9070a2cbc6b088b105760ad406680cb01d217444538507161a36444524523884221fc30385d9070a00cc6b888271ac222c40f281e303521da443284bf834633c21e1c42110fe181c2ec8d61116217941c280331ae2209c59785f70ede1b3c1e1824d03c606a425f889b069a03ac15d44bf9ae2209c1c28033078609340f281851ac222c430385e50bee1dec4d3876f165e18ec25f8d91114a2b043628865113e121c4ae44bf9152358445886070bca180c597842110fe229c4ca80cd097d0f0e6b088b10c0e17942fb87750e321dec377876f0e3e0e14597842110fe2aec44d863b0c7222a44568523114a33fc26488a7163a21945eb8c2f1a060f0c44f46079166181c579477188fa2572346c47d08b51a2e2f385750bed181e59781671be90e16597842110fe1a2c1c2889b0c0e1a3445387a5114a37dc4328285177225bc3b847a58c0e147c22586231b1e22ca346c42110fe2cbc0668607070a226c0ac88050d1a03bc04989cf084221fc2ef86071ac222c41c2889b0d162cbc3d1889d1142025c052862311660d341c58dbd0dd2196c367828f04ed1a36303838511361a2c210887f0d1a1dc6376838b069a1dc2303c3851bc2226a1c2cdef070a18e469688ac897f1764367871f137a119c2358d1b0ba20eac2cb82b90352150c2a388aa870b30d459781551ac222c41c285e50bee1dec4d3876f0d9e108443f85d9165e1e8c44e88a102ca056c4028327065621944238285053a0a6c05180e703121dac1ae8d6c870b35c441384bf114a0e1413f88ad0a4735c441382ef147a316a25fc63b115235844588d71104e0e1413f88ad0f4a228c31288b3084221fc2ec85e504fa09b4037813304e2211c2be868b165e1e8c44e88a1099217d43b787750eee1de44de87190e0e1cfc0b28d57097e029c4f544bf897e148c304872b1b49148e30385230b81355e6b88827070a09fc4568b2f0c7622a46b088b10f4a228c31288b30bca09c4423857d099217d40b2876f137a108443f85d904fa09b403781330f4622744508d57165a182c27d8da501ce36761ce8d029aaf2cbc210887f0ede1dec36786650ed603bc4f5cbd710c90e1631d8d71104e0bbc1c684210c4a22cc6b8882705de0cfc6ab88a7070a367453589ea9b3b2cbc0728c2f00851a2e6fc88a91b3a2cbc3458865084221fc1428bb912de1dd46b088b10c6e188c4568d75116537e66ce8b2f0d1621946b08d65116137866f088a89bef35c44138b0585d2357a345cb2f0d16229c6b8882705d22c1444d81671152357e24185e2960b1a2c4538d71104e0ba4617889f0d8b18e46af468b9b3a2cbc210887f019a2c1444d86c510ca2f5c3458bd7088635844588b0d186b18ec4544bd79ae2209c1778c35165d1b160668285014e1b145dc4b05960a22b4210887f0c4222cc1a686371aad2c166ce8b2f084221fc06685df1ae2209c12d88470712353c43282e903462c145eb4df58c4622a26cec8a51b3a22a43118df3916622944548d8f92b62c86210887f0bb22294454848f1ae2209c5978d611162227445082ef05d2226c432834d050a37a44538d8f0f720a7406286c3164237c64de8cec9bd30a142ec85e5019a09dc3dc86d10da6027c4c08783156217e4596860b094e0fec2af87049b3b36746f0889b1b2228f4312824d0a3e2cbc453889f0f4a0ed4210887f019a177c6f88d71104e03946b088b10f46227445088b3132a355c1158df3115618e44568de91bea119c2e882b90352078c2a3852d0b6601940214df58bca1c844d689810f062ac42dd8d1a9be717941d6846b0e4226b44c087830bf2346c0b284c1099a167c4ea4d9d9ae2209c59782ef1b392d3e131857b169d37c6597815511522cbc0a9863b1135273e4e788a49bdf18944594ded898213343924deb835a06ac4bd4d718a9a35c26f4c5e50daa1b4c385873f0f06119c68d8165089216646d28431099a14926f3c1d501dd367e14e8d9f0bf130d604980a11869145e1e385c481bf145c06f4d579ac222c42f28603084221fc59780cd0bbe1184454899514f61e243c386d70e16355a6f2c5d108d1378e23e8d6e9bc3059c5974ddf8c1626d415d4d719ae222aa6eec097014a193a6edc4c313a9375605d89cc9ba7173c2fb4b2f965e376a6c6cdbb0ef617e2597cdd511363634459842110fe374c4138b2f113e1f846d98d7b10c936ce0d7834d0bb21da46d986d09bb7375444d842110fe3634459834d1ac222c42ec85e51ba6209c3f08b2f113e22746bd88651b761dec3c485f70bf2182c59683fb0abe129c2bb898f0d5e25bc3768cdc9b770a1437789a70dae36ec1c54d8d9b1a18844564d8d9ba636326ecc4c10bf9375e4c085f69bab1f841788b2f143e227a6e9cb2f113e1f846e8c2f3143d362e1798aec965f1f842ac8d8b104d197e2f48b2f0cbe17e26c5cd8b0c42357a6e7c1a31609362e6c58dcd85e6178a6e5c6390aee22b26c5cd611162122c24e84971b1622926e4c0b70201371e3758981174937162608dc38bd217e26e0c57b0bf936fe2fc85f707f613043814dbd8dd6260437489bd0bca2cb43058ab10bf2) (ReplayFast.packedGroup 6 0x20ea763c31f15353b162ab8bec9d87122c24f83b49d8336d41c54ebf90ba188c4304ebd8b8e17da75dc7d30c461efa75cc8cb0c46230275bc8990c46223a75ac7f10c461fea759c94912663ac631389409d5f153c41d4ead86ae2ec2755c96913022a6414e40a981521dca53fc31f022e29fa754c09718413a5674a82a8948725bc3ba8a429a2313246884ea7832a1dca752c96f0eea2912749c4c91d253a8e26484549d4316040cb82a312de1dd45584e9f8b02063c5164e9d8c1a08e43044e9b877a223274cc55911093a5e4b98b029d2716040cb8e929d2b05f43ad4c3b89e2138461d4e938bd62a1c4c385fa9d2318e444a4e8f82f61d6a746c1170615159e2b383089d1715fc744c4cd0bf93a1e2f288a3156217e42bf8e8589822752691c4d31a453a0e1698e819c6e162a73fc0b51c4939f60c881870ca51a6e34d816c9cf7166426c4e7995462b426d5c2d31add34ce2ec8d329977163c2c38cba9a93132c0568443163d326601d80fe89b3326426c4b95888a2e525a0c00b1a911be60058b408123025c04843bd899217942fc876f137a346c38f84430bae13f423187750e3211343bc873f077a29ec11c8aa70282106c012852500f6196437c83b107e619cc386859b0869344e1318daa99e333c468944d9883213626a3c17d1a8d2e562e68b949c33175c70c4e3d8bae38f24fdc2e113f537ae1778d909b4b106c6d24431882a10c227cc41909f135660138dea988f177c6ac4b7b88322dea618c5d7188d28be20c8c30879f28bc1e7414585aa0512325c38f0c9533564888cd499a724146694ce3901a338a1b3c1d106cd2d0616d8b40975b1e4c5d6430785260c1a590c2dd16412bee0058afa8447163c1114d098bd23422048c291012139de16e85e2857b176415e424985ba092273ac2f319fd363e6fc8d8e9ce702ec3ac4e71816a1d7a659c589196539be48583f0877300c41dc43b780620eda183c5eb03d60c1a736c38b068639ae0b486589cd305fc0e74e5d864e3972733c2771ccb1b5c33f4e6386821ee261ac5eb068230d2730c1a10e95397e4c385fc9cbb0ba472dca290e95396603d80790b81395e56c8a0c862f0e3418b863e9cab31a449d4e53837a2832728c1dd033a2832727c02d006211ca726c7bd15f61d42725c1c518a50ed601883b48b631f1457d8b608087019402185b09c930d8c16141c183820dcc16143e79a7a0f9c06e441f883e1e02723c5e5110221241ab8a4506e229ea722c3a708bd390e71b800c96432c842f14dbf914636fa720cad90ebd38fe1978af69c7b13f453d85cd08c5052e163814b058538c618d8e3088d311a438585d295ff110c26980a115fd38ee51c82c69c7328a43b044dd89ba12ea5a6c97313022d32718ce310bed276e4ed845c9c6f00b401782c69c0f061415645af8b5e185255fc2c3147300bc51c427d8afa2ac20a2c363062a0b1416181c11c0e09f40378145157d26c62eb89b09c6b17541a785a10c1538ce0b087d68b73132427e85e50eea1cf43c185f50a4a16e468d4e318bd603a2717c093055938b60cf875e9c57283c1544e2994521d8a68fcd1f10a536166c282c29c4f067c4ff4e2586360aaa711c0a11c43134c5c24e1f833e1d2a70ec31d0615386e40183330552067c3ad4e198be2315c1468c8c9c2f27943ba4e15833e2842709cc27126938460cf87629c1f30bc4464e0d9286186c4a24e0b8c56246a704c85f0c36218264ec3271939381e18a838c9c0b29ac4f64e039c0218e431789429c03231431588c89bff36f46fec8cb1bf718844624df98c6e18ec4624df7927218e44614df58e360a826f9c8bf0c72249a6f7c8bd0c5e247a6f3c57f0e1137864f6863914212f1e5e389349b971c7c55342038ace080a6e1c5010c1936f631286391289363e4608639126136160de87509ac306f43b14d57865e0a9a20fc98114890af6146835705790ea61f2841d083e0ea41e64d2d8d2e2ac267fc04103c933c61c9838f08a5335e0b4838905fe05cc113897a915f0c7419488af068e231a62dc14501c130d61468ad117e32ae42fc4b5f83920b1a597c0b70d192bce2698b648103077404081e084930714597824905852746056809f0fd909262f189d10492170e0e2861515e6170c0f149d1838a151c5af83b5093e27425ebc5e516312cbe2f18b21038a091e57981e3048e170c0e286158a5a0b0c30a85b296430714236854695e700ac2c54a4b805a162a407c80f07e1271e4e385248b0b242c2c249eb8766151a4e7c845031a2092397c72f0019266e6f382b8932b0cbc4cd48a783260a2c04a829e9147179c66b48a1885e1492164c2ed04fa09b41b4806f01ae0b22262c4c51b85227e151829b013202a42e782891532194c2fb84c509aa2fc2379c1970b02374c14d464b8c961bcc1d1480585b6292a3d2c2db01ae04123d1c2db020d1b162e58d848c0f062c0cd87730c9e148e04c829c897f062c329422384ea088a210c0e9115d103623d846e87871034096438586e2182a074cd71104e2cbc210887f070a181c2ec80e905de0ba444d8865069a03ac6a78167164103a66b088b1078603a46e5889a81d30f0c6b088b10c0e17943018385165e108443f87a3113a228407486e90ede2aec0b380770bf222a46f9815307f6130c31b8dab115903a6303842110fe0d341e185d91ac2)) (q (ReplayFast.packedGroup 6 0xd433085d51b2a15547914d959b2a230a791cf27147a3c8c794c62f05b2225a793c8b70c5e23c2792c62f12553c8e45f8b47116d37de4c08d9e9b2b18bc49e46618aae198401a8d951bee22f278fc559116d37de462862b1192029c2e485cb03260a7c36586370cc62c344604d958cc200d42ea8df70bae19846ca89270ab2292c4764d958c7219826c1c1930b92172c0538559053e23c447486cb0cc62c3263bc639112530b62ac88ea980b18cc4a04661806a231c48e8661185a251a4d4c07f02611b16036823b141919862e480a70b962ee43658663161a24cc4b787750be600d44638ab10c7a3b7a06ec1c9141900d62e58c0501ba242446d87cb006a365448e403582ce03744998c050b8e172c01a84bd09d217e440d877b013e26a201ac5d701ba24a40b3893308f23014362896f0eea2dd42eb80dd1252059c49984790baa24ec60285f315620fec01a8d830cc100d623c8033006a23bc1d989f71dbd19862e5829d180a25bc376816319ba1b2433086c3137a03740b3844b0bb2225407281d1070e0a5c17d85d50f9624240a981590cba1cb43aa84d707c2129c5508d530b46183c19f838918ee075a670cd53126103762ac8c0502ce175406e8ce1125d36565dc896f0dda1dd45ba84d109863652670c637153b354c49c4a4b94962a7206ecc0502ce175c2ec86030b96064c6a9829b12de1bb43ba8ab1114615fc78f89230f7e235447e888f11d233cc6708487094a0372790c637124d3c7e31b8c0d8a5e2842602c167180a30344a34cb38126029c6594c05980a3c5a78ec55911cd3c6e2ab8c269e3314bc3b14f178baa3952789c947126a120c4954f0f8a5a39ba756c9250d1a24626a9c5c70b96346265dc91d103613cc4a34cb392561a3448f4b478a5e11ec5a38a46993b0e6456d4bf985e627225b1c4fd1aa52a7e245846e872f0e5c226491386661faa487c1631ad9242e2f88300920f01044ed490388860ea247fc0cd1a9d01b60368f1691f70ba415648f7875a118a471c4ab169d233e22189a4917713045a7488982e225ea436c5771d7921460b882b8906305cc5da40a981520a8a3f5c0b5119d108e73e8773013a0a7220ec2871a31104e0be81a480db152403643a9873215dc2268a9f0be9023e4e28bf9071501b6485808f07521fac17982df00da20c21d4c3a91176242c483863702ce23fa1d4c90b0c72241a047c9071216023c31c88ba811f242c0478907083a108c1d485c5049a09d431586370c42214448788ff1226160477c8d47067e059c44487eb16c6240c16280db082623ea1d4c90b120e3c4c4188cb310da242c48386370c4223fc489855911c628f41d48c9d11ed32ce4188cb30ab2238a659c90b120e18dc6bd88ff02ce1faa64ecd65077a1fac24588fa96c707145b1499985a20ab24cac18d0545233e16882aa901f0c7415547b188f211ba373c0bb133116560b4865c87db068c4ca43eb835e0aca1f2c28d1d59073605d8c9c836736bc53d406d80da1534481406d80da2d8c29781cc811f023c2a68f16811f15bc48383eb106216546598cbb121618dc310863911fe244c45d81b307ca21b40478ab10ede1b3c0d48bb11112071416e890308260fb447d4413877a23dc51e8f1887db30bc78c43e58c7222ec31b88ff07d60fb41f2832f02c2203a0d9c90b036621b40d182e9055106ce4858639117618844898ab10ede1b3c04781a91e1d023e13a8621122618e445d863711fe2d8c48181b3011e22220d9cf01033a1b9a047c5e515621dbc4de8e350baa1dec4d386cf0eea233c3d884131a8e0a145d8897702ae34cc33d81b300f2066c047897a9e33152c4714f17920614bc3734f1584b22752789c62b121d3c3e5d88889037a1b9a5d8c285069a2ec22cacf0f07da0f942ca4f118e4a094412c86749e1f241c315890a9e1b282c1064f07863a3bd2782c257031a0832780c2dd03b9351e55d898315612e5e17282a88e473c142978407880e15244814407880e14c4783440786463c0427a8601081e102c203872308ae178424b8d468e473c343918b969e1b15247844f0b8a9621a2784c55511d53c1e19183f1022e060c1864f058a5e3c0e2a4893c9e030c6c77a4eff9b2228f41da4efd829607040374efb8932120c1da4ef987163bde4c18a449deb0ba45144ef3923621dc3fa8d6512613bc615180af0ee53b5e76b88929dc728044ba4ed78a922242581c0b5054d0aee0c9887485670aec2e582b294ff1e043054a5d814e13242fa877b0eea269c38c8b0284cf175c43841f794ba07dc53f831f04ce3b8c76b4a8185b23922133c31f14fe07dc52e8a811a9630241334b07933e2c1a777c6cf137a34cc776cb370c1908f611e85b29dd715644794ee985be2b4a773ccc5013a193a772c0a70fed3b8e6a58cba950307dc52e831f1dad099e41f8a8104cd2cd6066850684cf002c59a827304cd3b8641d819310ed3b7e4a08577128d3b76274852a84770c7c11d8a9a9db720dc13089309daf05f41104ed1928a3b644a1423b9da2002c76b814704d608ec03782730a5e3b2a76cc5e514f53b5e0fb831f06193b5641b8873111e3b044604ed3850a09da768ca5d03ee0c7c0be821a94bb29fc52e4ecf918a22dc2a788c29a9716446a54a5d809e2972766c1a113293abe4168eaf10713b2e6418ec98a9a155c49c4c839906) (q (ReplayFast.packedGroup 6 0x2e2673b81c51a492c460a680350b8e172c5888b89184a3adc7bf8eb91eae27845dc896f0dda1dd42fc84d109863df43108623126220dc65b857102c60d241a58cd09eaf3d5c2f14f7f8c76189449b4f4f9262354c41b4c25971230943128f4f1aca3dea7a7cb11029a3d3c41285df1b2220d27a7c03502ce155c6ff4d839b223d7a612c51f171217cc588814d006a210444c85df125a30bc6c1803517b722642ef8d9112592e26588814d006a309430d8621107e392c5ed8e0c9623171c2e58b8916223d3c31086231262346441b4f4f96222e2401a85c70b96210449b86371e9d2c467bf862116223e167628f83990e20ea7bfcb89006a3dfc4204f818bb624b27bfc0350b8e172c0b38d191bfd2e265888035184a186c310883f11e2156c7064b11829a00d45888f7f08961c5c2f98f7d0c4a18843118b891d713df642089370c6e2fea38bcf7d0e2e252a7bfc035147a27827bec61b0c4624d2588c5c90b8e3df40538b111e8b309430d862502ce2322612c03512963d146124f7d829a00d451e89210c4a3dee0b388bc9ef317744754f778ab223927aac48709323d527bac9a7132d3dce48c85db12293dc649e85dd112d3dbe11789d49ec317744124f599eb23d827b6c8bf0bb6230a7b5c8eb0bb6239a7b4c5551ecd37de4b48df69ecf22142ef88e69ecb24e42ed89269ec724bc2ed89229eb317747ac4f619122177c4924f5f9126177c4934f5d9126177449c4ce199c224aa7adcec510753d662ed888c9eaf11f42478f559246177c4474ce18bb624f24a9c197032620820a6c95301ca0a5c2e385cb0c3618943108623029a33246088ef319c2245c7a5cbb91e4725bc7a54ce1829a254c30d862502ce33220a6cce105ba254c312861b006a172c0a688811bfe23242ee85df118622fc2bb8ebd0ef6269c14e8093013e3c8c346414d99c20b744a986230c42178407281671262223c2ee85df125e248c2aa88e919e605345234f5384761d6a7a5c7750d1d3d1e2aa88f0999300d42e485c71d72232479b88bc97132e2441b883f1aca20ca5c4c5c70b96059c3df88d511fa245c49a893117722cf44b788150dda1dd40b18cb70bee17e42b88cc9067e04e42be84c313aa215c64b842104762e22670c9530c4a186c01a85c70b9633844148dff1a322322670c9530c46338463f4f4384761d02670c9530c46188430d8167139b338449a49538bc200d42e58f431296254c31b89450aee3af43bd89a717720a744908093013e273440f4953806a3d1c17789529e8700d47a382ef1e86232a1d3c33509e6180422b8591074d3d1e7a58f469e9f34644a24f4b806a21042e385cb0c5e36f468c894a9633171c58c4f47806a3d1c420803512963d2c7a74f5184761d2a7a7c03512a72fbc465406d80da254a77ec06d1df928ae0368a2a9a9701b46a541f780da07da11dc06d04750b2603682c8828b01b40a24abd80da2af2137c06d04dd09a603682688df301b437c43f180da0fc2557c06d155d0da6036836886ff01b41bf437980da0de21b7c06d06dd2d0e0368b4284d701b41354a9780da2a5a1b2c06d06c926ce03689b280df01b40374f4d80da08ec0064f4b8c6e3d266a989449e8f00d44658f45806a3d0e3168bee9e8301b411d89ec9e7b09541c543a98b92171c26483a89e7701b411d87609e6b22042ef88be9e5f14bc3a54f178aae224a6c1cd831241392e44b85df12552e265c4800c98ef15fc38240359e2e176401a8c770bae223423e888b090e3cbc442403598ee175c2ea8035124a11f42418919125e029c79a8e4b12793cd62e485c71621392e2ea803518ee175c4928483125e3226317861582ce230a01acc77006a175c0728615090620d416e8e4a8c2b3cd40538f3d05ba322463b860301ca3d042438b211e72108479d86150b6e363c701898509921c6a30ac1c50c8a010c30a4f41814e175c2e485c712462c444954f3598ee3cd423e8f3f8a5e1d6279ac0e518ee3cf479a85d71246059c6f94f3585ba07142eb8d251e693cf66448c77006a175c2e485c7106a20dc41f847d10663cde0538b10991317cc6448e1302ce380a644c0e518ee322416e81c51a4a18bc2eb8f351e6e121c79c84211e76155445b4f3b814e17244c281670d9623a43318c9c9e730b7459081c10b853cde2eb862f1246059c45f4f35922a121c798c55511c9349623e8c52991331dc01a85d70b92172c41a847d090e34944194c778bb2172c6448c7711163cc43168897177225bc3ba8ab10aee3cce31b88929e6317646448c771116029c2e485c7111e3cc458888969e63176463b888f0c5e059c4404d938aaa221263bc5d518ee00d46c94d259a4a20b263bc5d90bae00d463b8a4b191239dc419882d1e5f17242e58d259a4a3272644c5d90baa3224796c8911e5714bc3ad4d939cee20e2644c0351b2639dc41d86370c723222794c2dd1b21364e2ea85d90bae00d463b80e50aaa364c44888851e3f0ecc6b74d939b2620e44758d9585ba28f26c9ce77168e20b263bc8351cee223225ac52d076611bc20284b51cdd19863628420806b3c5c33080351b2a3c7c2ec8c770bae364c6f94f1f8bae175446188bf168e3c7a793c5cb0813102414d4f23900e380627084f10a5a31826cacd530cc200d42eb85d91b2a3c8c7004f258c562312791cf251e5236426cac5d90bae) (ReplayFast.packedGroup 6 0x26454e8b191ebe3116310883a974b18843118930963302645d28c869177171c2e5829b163225bc3ba81570bee22ec2fc4ba581322cbe2db8ec49633171c2e5829b12de055c0b486ed0eea0e2c2fb85f90ae20d242bd8e8492a702dc4ed4099953a16bc04c8d2512a63dc46a986211eb927362e38ba492a7186c54e4099953a16bc6228f4f0b8e172c30d862112a6026441488c91a3223124a9c3b30916184e2a3861308dd026654e85af1e9e1884622861b0132188c4e640998916291c06286210c36180c14b85c70b9602647068ee1053625bc3ba8b190bf2206425e84c9165e246a04cc1a90b96155c417882b0f26209441f886d0ede1dec36789a7056605a40ab829d05360d241a086590036254c0c580e90ca602647a187fc81eb03d42014f5f8c423b127a7cf4f0c36392c6a986211ebd3d8e75b85df12453d3e41285df1069311630d8621188916be01a85af0fee3d8c16d8f4f01b6394c163496184de25827cac3f9003235a27b9c2db1f653d8e2d78f631ed73d1441e4f6584f61d3a7b1c5af18d13d3e6348f8e9d6b0c7c7ca45af953a3d3c2d78fa50c3618842d78603006a1fe475a87f5006a0b746c88f2b8fda0ea4670cc2f0fcd16be31185ae961f171c2648b0f1e5516be2d78f63006a3eb4310861b1eca33847d8849f092e3dac1d48f729f6738dc1bf8b429f6316bc30d8ce10c4200d47d682dd1eca3d8c1dc89c91ee60ea47b58faf8082100a2d7cfaf038a0b743108e771d8616bc2a34faf806a0b7430d87f9038a172c31087f510da1dec4d3829b030a0784040802b06fe0b0a7a7ca9d0c463d3a7d6c7ef0bb61fca7d5c2df15d93d3e54e86211e9d3ea601e810699af055c66b4f5b807a01ba7a7ca9d0c363ea462282df139232747a78f5b193a3eac6a983a910653eae4168d5311e13ea662282df143d311601a87d9188a1fe2592c5570fb12a7654e8b249e5717244ac4b259e562c947d0c5d50bb22242797c8cb0bb22202795cf2f0bb23caa591cb230bb2175c4464b3f8ff617643ef4a9d806a2a747d089490fee17542eb82db12762cfc4944fa7893a39da7d1c2491f013e8601a8fa11f463e962458e769f4700d41248f6c9f430b747c081c51e4e39dc123cec3048e151a58bc38b162e075a7cfc91d1f3712f4267845b016e206a5b8c1a907562dc254eca9d1292175c2ea893b107a00d43fb8f9b1f3b27747a54f9b92522adc7a54f8d86460cd42108ca310b93d264618aab8a5e27b254ecaab0c6e147c54e88411e921c5a54ecaab1f1a18dc2ea8f9b127a2a7441c4f9b95563e3431b85d71f36292c7c18aab1f1a18dc2eb8f9b14963b127cdc9271256354c41a4f998c6e1fd27c6c62d15553c9e3fd85d70fdd31166a987f4980f232c2eb88be9557301c62285c70b963e344e48f271242210449b894b09922aac2fc4f27988a301c7c68aed1e4d3e5e67a8b749e4f175c4e4892b106a248c48a84c903263c9a7c6c0350fe21fec3fc85d70fde36447c64c078c5631146038aed0c563e5c5fd88409f2f175c41a8557124d301e01a87d90ff61fd42eb87ef185e301a7cacb2b152d3e067c085d50bae24927b6c7fb0baa1fca622c03505be1fec3f88f6d0ff231147c6c7ed09922dfc7934c45806a0b7c3fd85d70fde17543f987d9168e31127bacf750ef53db601a82df0f331f6431587989b0707dc3af414d8b2213d43004035829a3db449d8d83006a25243138f8c9f27062c32d4f9195b22d827b0cf19125d3cde0fb8a0c9c93138c27a8e6e9487290c4c9414585aa05140178e489b0705346c18f371eda3d8449d85dd112a0b541b68e569f1f24a42ed893a88bf059c49743c988b60f2422f43a5874a0fc27c6c14d1f1715244a04f8992de1dd45abcedf0bed12d623d84b508b510162e5847b076611bc296851310da39bc3bd83a5080a269c5ab84589f0f15544774f7f8a9623ba7b6c14d18d13d867b0814d107910d621a85249ec33d847b6814d006a25247bf862912813dfe0a68d53128d3db601a814d1c9a25227b0c14d1ec2251c41e8f370a3e00d46a98eb28f63143c3d84f698392314a7b0cf370c3e360a7abc55710793d5611d8e429e9715644774f458a9a24ea726c5571c993cde0a68bd9118d3cc67468e6e9c9b18744a04d83806a05344a44d259ec220e2664c94b1242251449b83a911e507660ec83d0993b30dc41f4b89971223ca612c9150bbe222a5edcc5f106d27364e68836971315644204b119efe3ae230bc621127105365c485cb162200d40a686171eae27845dc86cb0cc617242f18f55193a23cc31088ec971334942e385cb162200d40a686171eae3cda588cd250c2e053401a80e5052e147c6b28b111242222c31085df1de624546178f309623185c0a6803517b618846c18617029a28f46c88f688c2f34942f98b11029a30943128e4d199218940728a3d17120edc7b68d3d0c2e2e0a726cc250c4618840728d25006a0a5c2e385cb1c9a3bcc0b38f379e962782726cf370bb603940a68b111b22393279bc14d1b2203945888b890b6130966928b11029a00d407285c90b8e3d144658f7f184a3cdc4904f819f0224fa7a2cd25006a171c2e58f45124235945dc893712de18dc3ba868f12893d1601a8f45128a3df631b8bee9e8b053469283870be616dc4ad86449a4b00d47a28716984b364449685db127e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c0a580f712c101fe123893316320b6c0e28ad3048e247449987cd05b60714250804103c601fc4b080d70b5d01fe12389290886252427e87cd05b607144a0823d0756118c4d687830b72315c4a3842106463bf4163807f01e6037c098423d8a8e14b411e424785b60714123408b9a4a31a40458bdb10e6219c0b0880097b7022c24b849f17b6232c45f88c1117a22dc40384fd088602b4265844f0e321cf445088c50c56358e1de88c897b7125c24f8bdb108224b447989211ac6207a5edc497093e2f6c491883711d2245c40a8d63888602b46b14f358bca348a6b1c1930732358a5edc497093e29bc5ed8f1d077a3a160b0881097b72fac3158bda97d7058440e4bdb893e3b14537c1610ff9022e24b849f05be03940458bdb14de21cc5f5887c97b7232c45f8829118222f445b83bd1f1e2322537cb8917b629bc7428c6b906a0ef44194a6f85623edc53780e918d618ac79a4a6f86460c7c4958a6f10bd3ede4168fb59ee220fa045c49f1712022c62fc837093e317a7d9ce9d0d5e18227d8c62b1f5b15544984fa59e9a215a7cfccb9140225e2045c497093e022c5f5c87110de0ef4434882317d621ea045c497093e0b7c04588bf105222f445b84fd08863e5446484c91b123b6419f82c5018a2a9c3908db1873236c26c4c4430f021e1c4b9870b1b113e5645b8f8f8c56156c462408b892e127c045883510663de41de883e9ef320b47b8c62b1ec7155441d46cd8b32310a045c497093e0ac4072808b01d20a1c1a38c6b0c563cd478e8ed90d9a1e22635cf3d124e31ac65c4f3d850e17c427e8c570f121e1c37789a70dbe1c2c66e8cb9026a05a448287c7123619e4553868901a6261279ac347050e17c449588dd0f9e243448f8be798ae1e2437789a70dbe0e2c4c28979013a02bc66b408b85be38dc24b849f1e6a022c79e8f631e9a21343158be69ec73cec42f4f3d89fa081412b8f3d067e3d7e1c586e91ebb1bac4de89691546265a537c4fd11ba1f3c486891f1b961ba4375871f137a25a45538997018a29bc5514dcb84ae13f41c5833f02d20b1465480c51b95022e16f892b01163d6642a823b0ea1022e54a891511a623e43dd8e37040a095c0c68f3d067e0dcc1c5808f00de1ba43758071137a25a44cb82a301160a2455180af0c9e140433a859d1e9f18ac4934f3d85860c2429682809e6b125c24f8e859e3a0ef47bb49b790f224741de8e84935726ac62b451d89e6191c54a86010a3a26dc2c24ca9831a095c36186e9132e0a8c1c5808b051202bc6544f2b815a179459e85d117093a164a38335064621742108e49831a3922726c5e5099217e43bd89a70ede26f414d82a301160a24057864f0ca619d462c85011659392e04e8cd69c9325e45008ca29aa717c4143834706021b7436c86db12de1ba43c0829b19ba31cc73e8e6a9a4b122c6344d0b833e283209ec13d1a1533265148a0c98db00d4411855b10ed309649085d712292e3647985d711cd2a763a585d70ea1290e636894884cf00d4133887c8b97036c5198b6089df022466b404d809a04c21d4c4ef0a5a0fc21b6c1f70ea102665358a0c806b00d41d487f70132172c7c7893b0baa17744a4836d11292736210874f8e9e21721b6c36d01b62e32436ca0d03920b0a3a7c6c51035172e1d48c688b5f03741634485928a175c49343a9806a026431284850c5e18e431d83870b5e0ea4245847d0fea172c3fc43a99e4e16242c8849f092e33242eb89151be60ea447345af8b5e02622e5cf2b0fe1171e06d8a688b5f189401a84850bc5164649b85d7124516264a585d71255121617882d9167d101642e858f0b0e39ba04cc0990b5e22542ef8929006a1fdc54e840508fe1224242891d11de24cc58789470c3a12d62aa8940880b026454e8603096a3acc7c38099153a12d4499861f128e180c759886d0b5e22542ef89290bba24ec01a87f7076601042028402896b162404c85c70b96251c25a8a4310b912d604c85af112a177449d886d0a3e192454e85a7128e177c49480350fee1f342e385cb04ea12d459e8b0f103623bc523874f13d603640e1806e896b02642d788950bba24ec4a385df125200d43fb85c70b9624747cd85f90ef6269c14e8093096a276a2c4ca9d013216bc44a88c70f96242430e89410b22162442e45918b96065c2bc825b0536055c0b481610d9225bc35e87470dda084c29d8d191f29162604c8a9d0c3a25042d788950bba24ec2ef8929118e16240b0881b066a27322c4c5910b1239bc289846f07663e1a58cc1611035273606f860090db026441e8f4b013220f42d788950bbe24a401a87f7153a180c2e3848910da251c6a9898f1d6625bc3ba85f9139a3e7a436c099107a393454e40df8a5a392204cc5af153a026406f86211eba21b42aa8b1890db00d44368f5913e30bcc617486d8fbe17743f940df813216bc01a80df0fc627c45768f3481bf02642d78a9d01be30943108d8b10d922ee080810701b200ec037486d806a1f9c2aa87f481bf30941d984870c42186c01a85cb0c46291c61782f30fd21f943c587df0ff21fc43fa88bb10da066c0c5877b0dde269c0b48157053a037c3f6809d0c9e19d468cc3491e79037e06f8d3c984b00d468c82f3139230946928f670c36392c3018623161e3d8a692c0351ba234663ef85df0fdd2c667bc88848133) (ReplayFast.packedGroup 6 0xef45ba892913ba1dbc3ba80db076e23bc4de871902d2073c5968477072e14720e7c33f15bd026604782db008a13bc0e780c5005a035c49d89dd09fa0584553881b0e3e26b439c878318ae1084191809900de0dcc1848b2b83fa283204cc4fd0f96236c48480710132250455a8c750e562caa04cc04104de0262595c5ed0bde35f20e7c1cf011d11de2e684768a3b182c71a859f145d13be047844b0942036c0e7c2db1c75023e022808f108224fc28e8949011f011404788c3118e127c2a588b6811f023c41b81cf008a2e4449741cf9266023e0478045039e20e441e848b093e125c41a882d106613f422183ad08c626b43c18c570842352463541cf811e01140e7849f092e372c24f84ef16562f6c1688e7f0842315c1de8787127a23c438583ad1de12cae24f848b1e3913be24f89131a9210842778c570f0e1c2c77881611f9113be489848b09dd073e02281cf127627cc59541cf9c86073c122c3bd128d073e721808f05a2011448487cb1276251c49489dd0bca132406d88ef1a520b14122833f16ea073c3b7877502f226f438c8e35165a182c0b482ad0a02167c0498cf09c87023c4898b189a930b4418e82ab055203cc69481791c85023e022808f118e20a4461849f0aa622da047c045011e24cc49788371723127c2a988e894ff167c33b8a7e9603134c795423d972225e2047c045011e21e443a849f1e15023e022808f047a2c025f3c0ad1a92173c6d1423d847a27cc5f384971066372e48c855311c932a6213852497cf27cc49d883d1657154c477423d88962f9c2458c6b17ce127c2458b2b191a154c11e4c8d877a24f2595c7bb11f2234c4958b2b12492f9e48488db0f9624ec41e8947165717942648b750ede1dd44de87191c6a055c0b48e4d0cea19640c381911cfa3b9c2238b0c811f01140478b019292210449f851d893e154c479408f808a023c41e849f0c563aba047c045011e14724d8c81b092e204228ecb19093e270c0b08553102d13be0b0881282ff25a44b98b00811f01147ea808f01f205fc21085f1068e0a1c62b87890dde269c36f83010212147424b84ee8a3b27cc08e85f3094232ec7c680b7025905fe07c84fd13e60c8c0bf82df165608fc19f8a8a82ff0c8c28e84a081f324a424b8914811f3f54022844b011e127c4ee890911b61f2c4db80f9084217c41a3828717cd03e64ee84fd008a127c4d8885d15160cfc0bf80f9047d2a2e12b8f5e93631f3454b8f651855023e22582b101ca128404780e91362112c492862b1e7926c67e982870be2315c2218c8c811f023c3e185530f59023e22584a105be38dc1918a95047e0dcc0378071067e023c46b8901124a2a2c27e8dcb1eba32a2047c44b09420b7c71b8323152a08fc1b9806f00e20cfc4d8820504ae0e2c04786e90dd616844de8969132e173c5518a7b0a02392a11fc309058608fc73449b18646154c46688e113613f56022848b09123d564778553127511de23b860c9657125c2d74a8b9276216416f8f549363112c25082df1fa626c42a9884c9363110c27e8e3704762a2c54b81cf00e20b0c16389b1067e031407985a1154e2cac390871f135a12f44b987390f0614942268a7b07e6055c5fb4fd38aa6239a7e8ce9d0a4a324c7e7c07b02d53f361c5825f0d353f2e66e8fba9f8717c41438c97026a1a6c1a38079071505fe0bf8fc29f93205c1d6880a82ff0c8c0bf4fc782d219e27adc02b1eb505fe165817f06113f16271812c9f870b2c184823f039d3f060b0874c98d731ac41f4e4385a2390a7dfc4cb015a2d9277ec52f140526a616d82c71c6e3bf407989a89f7b021c0594ae3838a2b8c53d4fbb82a2057432c4fb99cfa02a27dbcf8f11513eb642b8f8f84761d8a778c4fd1ab5392e4698e4a9873105c61c4e4b91f2215432c818d1de2265a71ec7d511663d3443045af8b5e214a458c9bd0e3e0e4471e88d289bf00940148b490f7502a6054829a8753137c1d448a5897a0e023f5c92b18ae22c2277c4ef106516be11d87588b1b26f462b44ef91ea23443db88a5050e17c41a38979130a0c041c5819109dd0e06300858d0c8d072e4bc898507160644725407f99ae0e2a022c07f05a201140e282471a5203cc045cd0b0559011603f808b1266231c0228b1881bb036c06e8d28808b01fc04589491266244c4a3804513ba0ef44f940459226251c463893312920b44022891d08fe2bdc73f8929065e108442e80ff883e315a022c44b05a202d425080db1a520b1407f81cb1cfe01141c0408b8916125c3f5808b0c5616bc46588bf1182358c45e45af8c56125c24f848b0b5e24dc49188e9122e205449a84430bca349626985f912b31dd438c89588b5f127c5c4862b092e3a1424f848b0b5e2f6e1de8bea81171fac24b849f0916022c46588bf118222f445b8807118a13f422184cb073210bc4e3408b893e1fac0458fad11d1022e0458bcd82c2207a045c49f1386127c24b808b15a73b14419408b89162b4c5e6808b0ab220d25e6c2d105560c740748347179a03145ed88350ab6249a5edc4fd189a26bc5534bcd85a20aac1988d011a522df60e481a495a70b4471b80f316fa34a23f5c7eb016a0cbc68085b98a5e0692031ca4510a5011603180448b5f3c7441a423d877a23c2045c3bd179a20fa03fc08b048e1f34463807f092a23bc25a82db038a)) (q (ReplayFast.packedGroup 6 0x3d24464844309fa132c6c48c4d11363efc227886701262d2e175880e92a303f453780fd16962542722c80313622074409880b069a3d225a5c1611695363605689749697127c2ac880a8b2b055c2ca495181fa2c621f9cb4b0c150e06012802705650bde0b0880281fb03f424b893301fa125c46380fd092e326417b883d092e0e041a683f31212236c3e589471db21e243c087870dde1b5c4c0870b17be254442e8e451b1a1082722c3531576097c7434d8d892e1b124dbc1691d0d0e0624b889485ef03f424b8c9905ee26ac1c0883c93570ccc57b4381993203f424b847f112a13cc1c083f3064610844d58f8c87e711fc24b892887030fcc43c84fd069a2a2c1c0885c87e70d344388285181e0e0442a42f789e602dc24a849705ee0ccc3008131081e391207ec11d193203f41f9888f106e230448b834d136e122c49184431b1a24d47d78873016a0aac6668db184ae3be26c6c49f1d3220da4dbc93307e70fcc24f848b193226dc4148825105a20cc41a834d1e923ed24dbc3f3093e122c07e811d193203944db88b90f4e22f445f88b7088613f46c688c90bca13246c48fd11b621cea6c6c3f3093e326407e8f95136f127c2458d8d069a3abc78e80b51eaa3d0c48f8ed9136e1e227a1c34d1e863d5648a892b0bca1324155832f0bf2215468ecd1d0ef53c7678e8f431eba21ba7a1c3bd186d3abe24f8e998c563b126e3c02516c62b126c6c49f1d31317e7a1882087e720f41f988c689433f3c29243f387e6326425043f381fa317c1f94d1d8dde2f7a62fc0b5123a371c15549b78dde2f7c429832f1a3a0a9a1f9c8c707e63d2c48e89dd10f226dc27e83bd1516251c42e80df81be0e02621c9470b4317942648d8c87e732647aa83bb1d5e247427e88950886242446d87cb10f224ec5b78e790da62d8c38a87390f06034453d860f0bda16840b4865d17ee310c29283f3089903f607e8c5f1f393ebe142834d0bca36ec33f4f9d81fa24ca7b2c1171f8903f62f080fc9ebf15644144f5d869a247c6dd87891db13d2627e84c91b123b6279ec6c3131d03f607e8c749e57212467cccf9055d03f641e8c9901fa12861a6889481fb3e7423084a11ed6326417b80fd13e6326444a8efd0d8a1084785c4431c313bf66e385b9055d014e0988601081e014a6acc2b5056e033c6ac4b7196e2183a773cf5310893b460d08a0c9b8f0c6c199832f0842251c42e85f11b8e2f7a73cc6cf137a39e2757c9dd11dd39a61a6834710fd392e51e89da9c87006c0b880b29bdb37b433a4e3b85be2722702c289051602ca6e5c5eb0479326664c8045129135460c2897895df0b6c4b1c963008235424b1c0b902060ab4016896295bb0ee420147a58f4a342c0f247a58f4a09ba519c54b11d101160228add05b6178c5194ae38aee24c2519c933118e2bbc56e82db008a251c2f28dcb146624a41de8ae3072e24726e5c93b146624a458c89471b9603141de891d016e13f43e682db020e00ec02088ef16860eb419f846b135e3b626e5c3bd123a02dc16d810095df231c56e8aef05b63a02577cb1915ba2bbc0228a3314fa0ee47d74aef9efe24ea519c2db01b62bbc51987289b0b25e4361896f0db21bb47e14a2d8bca095c2c08a2d1df20d441a780750d3508f6143823c9aa302e44ed49c18172270422d4d49877a22fa694c32110852b7656e8c9985be01142f14c8d934e117404982a298eb0afc7a44c6b97ae1dec4d4c6ef134e26a200ac18d04ae05a433a89fd002a1dec52240158002269c35f801505452b7615f8e5494ab063452a8bde90cb219462b887081330d1c04c4ab590b22a9e11d8b6094eb3bf443a49c3955211c24d4cfcb0a473ee41458522829f036c0a782c489df251c1de8928884f1b1442e440781b604021cbc78113023e6c5ba4015802a29c215fc54d1079072e4c08bd681ef06340b48e4c81330a1c37789a70dbe072a047c67b0db90116022808f127e026424f80f38a9623ca04cc949011f0264079808f05b6011449784ef093e23a43e082db01ae03dc15f826f0a9e24c215fca6b0ec5073e2a588ec81e7026404782db008a073c0798a3316c2125c24f82bf09fa024c3ac87350a9e0eb45088d510c5613243b042bf89161d420e7c099093e023c16d804514ea00b406b80f7039e3b3c1378e04839f29d404c808f008a0afc0e78497093e2b7474283bd072e18ac5f54397938605842a78818857f29d40628099092e122c0478045057e24644928443191a13f423389ad0f06315c210862b1272101c5b042bf94ea03dc06b802d0132125c24f808f05b62b7415f88e50a9e0e5a15fc49f05b60afc56c83bd0e6a153c508862b0ec10afe06b802d05b6031427e8aa7135a1e0c62b8421038201bc038844301ee127c19f82bf14f62ad430785ed0bde16840f1826f1da223b419183ad135212f40ab84ff084e334a56ec0f701ae122c16d8d85005a0afc0f1826f15b929d604782db146627b404782db146601145b08099011e29d407482db1466125c24f848b0ea21d6439a8c57075a1e1c3858ef095bb15244934a7585b6326453a8add06ea38dc0374099813224ca5c8c38b00f2094434d451d803602ca277ca330ec511de0cf87588133231c04c8045127627cc7bf4397923609bc5358758839f058440b4099811e011404c88db0f9624ec4a385e50992) (q (ReplayFast.packedGroup 6 0x179459e880701ea0d5c44d882909923d0446488491eea17e2237c09901be11bc385472b9e82201a385c5f31c0511be04c81b590521ea42a881b481eb026445e809b0e56232426480f5117e13f42218ed91e921e043c388b712e61c2c39f8b3881eb026445e872b01be026c64c8ac311921324414888101ca03d427b8b0708de15641d988b696771b4459d876a960f23244618b0716dd03d62f28285167a13243d388b9165a1e243c386d70e7e1dac3b481ad01e91cae06f809901361cac561c0f710cd1cae06f80990be6380c04c8c990136037c395882909ee13f445f8f250aa2308456188c2990715344614c218ab620a25b8cb630ed52a26367871f137a2dc2395c88110521ea478b81b58b16230a04cc1611932026441980df013603940da883f0e5603dc411472b89921794412834d0bf21dbc3bd87750d9e26f44d387191a662ec4305815712ee08dc0b48171184106d604c80df013606d427b84fd106a18ac7b8882d0dfe320a36acda517ee182a0dac0df01321ff40da8a89104506d606f80991932209441981b50c56055c0b4883b069a1e4c4158f631aba1b54369873f0f061cac6c44d5d907220b441d834d0f2620ac4178bb1176606a441a8d5d0e721cac6c487870e163bc41d58c390a8e08946cc4d5d8e3e26f47788d5d07613626307860d0bde36925d9cbb31a6506d604c88331932209414280df069a1e4c415882f01ca18ac41d859b0c1e1e243c087870dae1cfc6998bb1036a055c0b486590d0e35e43958bf70ced35e6221844701a930863c9882f0cb21a1c2d08bad01aa02bc5b245a1813a308204cc1610131061e734831d06123a3c1544099830e026406f809b0b422b5e07b88008b4320442d0881d0b5f18ac2ab8818830f02641a680df013616bc0c3891f15ae2cb46bc80f710dd35e648f834d169736ec3bd852116e92b5e1a687890dde2f7c4298dbb10de02d41758d78830f16bc04c834d01be2b5c27e8187169621c405a82eb1ea92d2e04d8187169603dc27b88750ab21bfc4344d53852203525a5c4f7165e13245a58b07960e1b425a5c34d16760faa0c3c4fd0b4224ac2d0850109f613dc04d8187127a156437f88f0830f0d341428c0f10be2dbc36987831e7603a42f881870c1516861a685a0967314942268ef1084a2ce256bc0990b5e2b5c06f834d01363a64597c0f710f526d62f883e5136a183256bc6b3069a0a14607885f01be24343e788dd15ae29d679d80e88d670d346dd8789165916be04c834d01be026c35985af01d217c453a87890c1a315c27b89151c16362465c4a758dde18ac65c891a8b5f1acc06f8099169621bc142834d181e16ba359c0df0d66155c5448bd28d6729d427e850109f6106404c834d01be03941428b2f01d217c46dd87890c16061c1c08a310cfe0e4c2238a151aa5061e2f8834d050a303c36886cf12d21b6c374898512ee0c0417f8cdd013a061c2b186b2973717c41a68285181e32e47cf8b9b0b321ba40c381910d9e1b64647838114620c0417f808d17692cbe27e80df01362cbc7a784f71e86153437f862b12713d0e2ac862b11d93bf642d823b14212cbe1a68285181e13f47ac84f701363bf437f8b2e9dfb15441a68285181e2ad253ac0df01320d3453a80e90be218343c486ef19463d0c6dd8f5d1dfa2f4a7aec333066a210a7a1c34d0be218343c486ef1971307e05a82eb020129d604c80df183e2d2c3158a7510ed3cfe4218a038476280a53ac55114e92d2e05a8b4a983f037c60f823b0c56155c5084b718ed22dc47784f35882e106c47c8ef1135e183a6e3cdc70f75307e1a68a8b0aae307a78bcb6f0b361b4c3c1860e8133037c64c888b1006026c64c8f1701323c7643180f785d6178a04cc8970992179444388830f3e17e43bd86ef0132337407b44238bca13242fc877b0dde33744d3865908463932773c62b112503de07480f71dcd3c5e3158f169dfb02d417582aa951302d41758a889c4b02d41758e249d5f111c58f4e9989922cb43c08b0793022dd256bc5f10c1a02643c44ac38dfe22da06fc0df18e9128637f88c281eb04dc25040df82c2206c41e80f501be13bc48e40df923a2c1c07e834d016a0ccc2a6893b01be3bf207ac83d01fa0d3404d891d01ea251c2f284c9101e2cb427b8f4509922dd42ac876f08ea23ba523c4270841203e561894681eb03f4583809b01ea13dc7a285590dfe23ba07ac34d016a153449d855911de0ecc40786d30f0618342f880f50841203e407842115ae28c2407c3b3016a03d652380f5101d362637486cf167628c24a8c5f11dda28c223ac9bd0d9e0ecc23a80c512a1310e59b8a30898f131c3574b07907a2c1c07e834d123a310c43c4b07907a03f41a68b07066a356643c885d050a303a583c0fd069a21e41428c0f10ba153406f893a92a30adc3488aa28e7b3cfc48c40fd9932225204dc09b092e24cc04d849712a2231a04dc0fd19321cf44608815160e122c4918837111e0d3448b87bf11aa23f46b1893509a62dd479a815d02a21dbc3bd80ab01361b3c3778d591f960a3c3294d63893e3ec44744b0792661cf607e8c9912a2220445e8807118e122c24f88bf116e2c1c4338d6309fa132c6c487150e321c7c39e8ef1077e14926b1c33f06ae226c6b182eb063a0aa4184817b13d92c1e45e882911023efc0568b069b13) (ReplayFast.packedGroup 6 0x111c4634a1582e206e2223c44712f700544328333163121961738cc8888f21e422386b301ca219419a8b1890cb0d3443284cb1212236c3e5885d10360c8c21085f10a4626f453d88a490cb0a141a68ad712f62dc4068886510b925ee0b0885d1036065c1918977084222943614447888e21e2058c2b501620ada223c6b3069a0a1448488db0f96058440d84471252110c5b880cf01a2219442e8a6512f61b0c3748a89174e10824bdc6b3069a26f46268b4a90cb1f2c46d8909069a2192452c5f1050a0d3436786d9137a34cc1808c730c1a02342578a148a471b0c4ba8157013a25ea223c6b301ca111c42e88a50a452e9e2f8808f00fd299605783a114ca2ce2342c5cd0131148e42e8461069a058440d87cb11b62424142899f0a461b0c37487150b42055c34286d10db62a2403f84208d0b34cc3428bb080ff17c403f89788d0b1f2c46d80e501aa1a14327817112f22d2e54484208a471b3c5d88d33050a267c0728b4b0a45267e05783a11672267c22a4b4b850a2b5a291c13708c21f2c46d89091695111e23087cb11b624241a6819712ee1b0c365896f0d9e26f433186ed1a660e2c0ab8b6f04b2094404e84470b420fdc2914b6f8716055c12c8251174e035256bc09d1d5d06c656b80d503622e9a5a5c0d515ae1a240d88fc6967302bc69b4b3786663a12597c2e714521d62341c33307e702d468582a68163273c058844f0b9a35e43058689046e19e2058c9cf010e035434286890d0619e40588237003a0fca583c09d19dd2b5e32a8689026e0352544c5f31e6d29be4bc877d18ad273e20d84190c1d2196432897b8d861ba44ba8977071602bc0c4825904a225ea432c4fd069a1b3c38f89bd15122ec4778860f0a8624ea3c3c3231ec91ace07e801505e632642f1849f110a155477340fb81f60ab2291c52117ee183204dc77303120a6a00ac09b002a148c43980f7126516be13085771a8d148e2d7844b002a230441b8c99111e0d343df88d511fa1e1c49a85e51b661acc6dd877b0f122ac45ba860b0abe0fec25387030e0a148c4b786ed196e337435745af802a326404d85af139e29bc4324ac39a1a0aa2537c917126a17944608837111e0d3446a82971b7636cc3bd878915622dd4305855f07f6130c5378ce51d8129be460883704c23b524e7c0150b5e026c3c3886581ee21ca3c3c0150b5e230441b8c99111e0d343c347eb8aaa23a23c3c62b1db63b022d7c0151265164e64188288a3b261c4ba438589fa228200ac01501bf20a44f6852f1905026636789bd1dda1daa00ac01514de326400a8825069a164c41f80df0132112c04d80e5023a0e1441a8ed90f12269c36b851d1c4a03a451880c5183d14763c9882b10460a1414d8d33176225d428bc171019e14721c2c0b7107e179464c882501361a3425e80f7104603d40e9c76f0bf1005606f809b002a074c0b08ad683a700542c980df0136326478e834d03a62cbc1c286e9137a3b6407b8870870b026c06f8593002a326404c8f1d069a074c59785e5023a2f7c1c280e9192e0e2c0ab825f0a2e16bc1758e3e8b5f0a341a688710f3621ac43284fd0cea1e244da8a1313fa1b5c36f81ab14620bfc18080cf1585145e07b8842870b389479f41d39932026c04c80df0b26005478e834d016e1a3427884e101ee315443d81d30dd20ea4296887483a702dc34684e109e231542ae886b0f3612f4727834d17be210c1c58cdd04c216543aa8f4d01d217941a68c350bf2168c1c240158b26326400a81d3069a32642c9801503a636d40b089cf1039074e3cf8883110e225c6358802802b164c04c844b1932039408e81d3069a0d1c1a8834f1cd2225c7a9888711061e7c00a896f02d21dd474341d38a2e026405b811d0b26037c225809b193203943c3828503a61ba437586cf12d20e046998bb1035616bc142829b12ea06447de45af91ba179464741d3850a04745ef89cf0f9e243449585af09fa03a43f585f1136a325c1c581570f1206ac0e98169134e1b5c36f82a30cf2017c69982ff0602021c34a86b5158704441f081f0939f36dc1c545af9e7616ba3c3c897111a179476c8d810f01145e04c80b7023a164c06f844b01363264072868d1c9e12f428b834d068e0d441a78e69112e17942fc877b134e3d3400ac88711061e7c42289cf132e005470282a28a2f026405b80df0d1a026c22e85931932145c3c3880f01d217c407a8f3c901f393c7a64787850a16bc37486eb01ea25a42f2899710bd16be5ef838b1b6e217a28bc4bd0f3e221c44b8c3b0bca2dd42ae876f0ef626f43778b2d0c1632dc5ef8cdd071613dc2cb8893108a16541268d3d0b0e1d542d1853d0a2e0eda2c9c5930132026c53e8a6e8b27037c04c809b14fa05842d7440b8816164a1d4c6cf1cf22cdc1f540f5869a3bba06fc099193203d41d480df107a22544a3892910f20d3476c87890dde2c641a68bdf10ba10c67668a0c885710c42d186af0eaa10ac32e43a9875220f2385c17d0e810ea606f809901ea026c64c83a888eb1b3c4de82b7166e2cb21d4c895128e21e41a685e51f36203c59684f7069a02e45ba89db0ede11d47a243838752116a032c065070503d664c80df01ea20f2237c77517ad03d644a8947069a2d2c35940df82c2026404d8a7d1035026604c80df01362b0c04c8c9911020a1445e846f1192)))) (q (q (ReplayFast.packedGroup 6 0x23f407286e90ede2aec5ba8ab109a620546668e25172208244548c93051a181e5cf8aa4819f127c47483ad088617941a687bf11aa23f4367871f137a2d2471a80d1019e181c69180ab02ba2acc1478ba88c0f0d343df88fd01ca20546668e25172222a467486ea8ba700540318c99111e07dc49982f3126a245c2f182850bca1efc46a88fd0916127c49188e90886269433f85d30cf6130c26889a70cc61dd4451839914ca1c244bb8b071f2516161a686cf137a15045d8451782a202a21cbc19d037e077a0fbc015072e37340fb44ef9f5a205225acef50ec50e5e0318d6303ed0db64a686eb12d22d4a0fbc063126503f6752899280c7018c00a8bf9118e018c00a8c9901fa07dc1b689cb112a12d44a3834d12520e5c76c44b58896251c1a682e702c203e4664881b1db239fc19787890f02108442e86ef0dbe2604146838b18ca2ac21b6c47f096907de03181f717f200520fbc0fd00c632641b688790896039444a834d11b61f2c4a3892902c23b643c489a70dae07dc4bb436d90f2018c64c80fd06da22541a68285128e11d42f28285098f1b0c3b78d9e86db21e423f844b01ca22541a682851b8e236c4a380f902c20db207ec063002a2fe44bd80fc896b0b9c4b140fd90f2018c00a8bf901f9091644888930a9e22120fbcbb11a6607dc4ba40fd81fa018c53e8b1881fb0394031844b01fa11fc1a682851b8e236c07c816113622dc4067824506460cd4210885d18ae29bc0ca81890f1202cc5b3424581fa0d34031844b08fe03e45b880cf092a23bc46d8909050a371c2f989b1197602dc25a8245183e1082122c6010f0e16120fbc0871c8502a633a86590c0e02a20d8c1950312193a031c1b1117a3264445834d03ee247c00a891d048a21bc6c589151db21e044c08b2f02c220441978062848b06c445e8c9911160d340fb891f11a21edc072828502c2091448a836d9db21e244d386d712ea0a6c15a85171a65091664c81b1111622f414281f7123e24741a688f511a21edc24582450dd21dbc1c5815702d236e45948e86848b22f448f85e501e906c60fb8015048a0bcc0d888c9077a2bb445f41b1802a09140fb836d093e06c426383bd13e2257443844c7893e257443d41b1848a0db464c80e5098e13bc1de81b1111913be0fb824506da131c00a8041093e0bcc64c889712560d345b880c50209131e4f8801486db09140fb80e50d0a0db427786850d6621ec4958443098e386407444c79c4a2f6a1f9c16101610db60fb83f3048a1a1407281610d660db40d88beb076a03a418f84c68d67122c5b74685802a0bcc64c8897077a2bb4446424587e607dc64c88c7048a251c44a8161077a27d2277c161088f0ef4058424581ca091444a84471632058418f86b287e700541f982f309de2d2c0fb84ef1192352400a81f707e613bc64c8881050a232426482f30d0a02b438d8bd71bea2ebc3ba818510921c6457588b700822934322468589de00541f982f3151213bc40381f707e632644408a75119213241cc8c351e82226c1ab8a3f0ede1dd438c8685089930d646488491843065c59bc5811c2e291253ac8c9091635224fac0e5016313245ba81570eea1c64662834d0bca1dbc4de860b139e1dec37786cf07022aec0b4822d016219d42e88d27161a007422644ef83ee0fcc64c801516de058424f848b01ca391427789f514ea06c6264834d050a0ef46e38ad711f2234c5ba876f0ef61b3c4d38d33176205a40ab8975015e06c253ac3bd10e23bd43a849f59d86127c24580e513ea0db453a84c693eb21ec77a8760898f217c495890d0f9e23741a684c689df3a6c44b43f383ee005464c88c702c213bc44a80e508c2206c1f98b3716050fce40d844713ea0fcc43c4ba7850a2cf25a5ce2b10cd2c0e4fa881b10f2068c5814b378d8a1ace4a385e5099217e421088a50edd111e1428947099210240cb885c83ef1acc0fb88bd002a111c1798b4b0bc6122c48a8ba7166e21ba5d3c34d050a3a14191833501d2214c62b87890dde1b7c1c58aa5040e29ba5a5c1f7002a111c3598ba7117a2cbc437834d091624545b880cf1d0a122c48a88bd165e21bc142834d11ea23443db8b4b01d2307e62b8a6f0f12066c03fc6ef134e1b7c03f4b4b9c1617cc3918758955725bc4bb4a89985e22da0fbcba703ee111c24f85238c562aac76741f782c2005422382f30d6607dc2f180e50916127c761852316960ccc5444523869a0a146e3836d01d20c8c190880d1012204c3ff84c7898e148a53cc871185e21a20fbc447002a07dc77a8a791f8107de0b086b3002a111c0fb8dcc974f111c5b7cdcd002907de24f81f7169721a431588b18aaa21da0fbc48b01ca07dc074836d9e1617c41a682851b8e23e446988a50d861ba44c2897902ae0e2c057809d02d2335c36e86d31a6606c45d841f79d86127c245836d116207dc544c62b1016271e2aa88189163131c3618b52898f0d345b880d109fa3cd422182851b8e1b3c38f89bd11622ec47788a7b0c1e06a42f685ef0b2e08dc2a18547085623ac1cc8555098e271a0fbc49f0be62a240fb862b0e6a15545084a89909a18ac2aa885a86db0d3424582851b8e23e440988d315121dac367836d0a462152544c49f0916239c47c834d01ca0db442a8197073225dc365896f0cc61bb45838b6e86db17cc1b64447923a) (ReplayFast.packedGroup 6 0x2e8436189bd04c906c6414867302ff029c3d388b5117205fc3c081b10e3a269c5dc89750b9e0a2455188810c161404100859d1052064436646738996201c2d0c5f304f515b602688c68a43013445e88c70be6380c2ab88291182018c3f180a7118e2b0436586c3137a198c0d884cb100e17cc13284a1913609ee39189ec84cb17c4290860c83631e9c45c844f0b9a183430585010b3a16640d888b702ca33c2100ca7b0c162a1445f85971642230a0d8c44f16ca173445f860d150a121c27b84a0809b018c0268ad680ff1a2c78a404d809a2acc2b681b104ca23f446a87bf126a24c403f833f068e0d441a780e904f606140c988370b42215c0c4819502c608046b645a197920c7c0fd82231d1a0fc213dcac102c608064b7877516ea134c40a84c315620fec1a380e9069e0d44668868b1f5901fe2f289310f821efc46a88fd014e2f242d088370ce62e84560897501d20614447820110ae09d403f892f0cfa0e2c0b1815312ce38d43c08981156215bc13d467d8bca1ba437589bd1d56182c268859f03361b52100c67317720a2456085e50f7e235447e8201032a2c7426184d10e061a2c3b7877b137a1bbc305838b02a608b448746738bca1b0c4b789bd0dda1dd4305838b15622dd4116816302a60fec2af84c319a116863df88d511fa108c65a427b952e09ec33e44238bca1b0c4b789bd0dda1dd43058cdd02c62ac45ba81530cea0fec2af84c30e490996559804d0ada059c0d8c0630fe21fe40d8833f069a0d441a787df04ca0b7472042658f161f943f484230fb106c62648b750eea1c643bd86ef0ede26f42f2878b0fca1fa4596860b0a0222940e8838b0b4205a41168e4d0cea19cc36081b104c922962648b750ede26f459685010ef61bbc3c587e50fd21f6466e842382d2108a397c549125d1b564b48eab053a130c65746cd82ca35b2211c4231c9917be2a487f288470644211456d809a16dc32244f592ea033c4bb404d809a245c031899683fb03345b8404d956617cc031804d0fe207f470984f5066a2f2227ac85709de03a41918c5089df2e841a3896f0dda25320fec04d1566309c031804d0fe22acc0fe833f068e03a427780c1179113be5e4834701d20cfc1a6888f0616045c42b830903ce1efc46a88fd02c6316410086c90d7a13bc14083f1058613d416e8601106e15bc78244ef8ada0c22100cbb91d4e2b020fec063009a1fc405387bf11aa23f45e481fd11522e842f882870d861b2c0b181530db226f4331830119021834257865d0daa1cdc283839d143107f608e85f309de029c12d894d0dd21bac4de896912e62ee42e88aa31cf627120a6cf8f102901360b3804c8183053411d81fb14c6045c397407f838a3c02026cab300c601fc1a380e9009a0c8c719404d9c660d1c074834d0fbe0cfc1858117152a0c2414b80c10ebe002c10081fd00da0fc4026806e80ff2acc03185ef0fc205843eb8b2f023a1b345bf818b00fe261436189bd114a29bc3ef407f8f161f943f480af013a194c03f878918e63204735407f850e01fa537c5f1189a2ca43f746cd8be229bc4bc8f9f0fde1b0c3ec89bd114a2ca43ef45ef80c638cc03185ef0d9922962c688a496532a1430587f30b2e2c82366c06315661f6c31587f5129a1bac4b4825b0f161f943f48b2902fe0a741518289051627140ca865b0d992ca63ed819716512d2e391875e965302bc3c587e50fd2055c0b48b29165f18ac3fa4b2984b62534375896905361dcc61e89c4963325a474b4ad797fa1fb2559c06317b21fda53ac28b15ad28262e685ed09b1265e0b387ec8bdf17cc6c142078bde13ec306406380c62524103871b139621f238dcc9900c622644658949040e2fe44208937050a1c6c3bd89a71b76264c19f834110c222cc5e68ec70e951c6e38d80631292081c4a58c991132232c49b899714ea133c504881e94eb232c44c899710c228fc4598f511799265e142891111be1f4c3458997099a130453286eb12d2264a532c15714c9265e34582851222237c3e985f90bfa17a42c18bf91082265c12b896f0dda36b2504c0630e3625241038497016e282453a4a7d892e116a53ac94b147e38f24cfc28d0cf5081e03189371196326444c871b12962524490899f10fa29f43ba876f0db21b3c175891111be1f4c559886114ea16040ab83410bd60a3456582b702d20bfc18082510cb207ac103808d0ca60e844f24ab395662f32583ce6105512ace7308a89816a355a53ec4c90bf217ac53ac8b31c4a2f324cfc71b00c6252c49089370992232c64c8899133e1bac4b48981169a25dc29cc5390bf9267e14284c9133e2b5c48888df0fa6055c53a876f0ef61b3c4d3897712ea062c0678653069239aa53ac285099226862fc85cd1341258e12f896294cb3c446d64889911221824fac9930b02397a4d8cf5110c1033e00d876b010e033a4b1c25319a9222654d874a8e37018c38d88891b9a258a4bdc09d1a862c1a4b1c8410c562fea444c49f11e618ac3c3c55512891c6e0318948819f0e2c3b4807904522222031c01500c6033c2e9cbf9126507de361876f12ee14d455840cf80c607dc49a88c11932005449982f30ba621cc6c58923019e178a359c39f0156114a342cd271565033e44789171d8612d42f2834d0d0a26f4067860b125e165c2a381bf0ec51a162f2834d0f7e)) (q (ReplayFast.packedGroup 6 0x32ac56043af835e0d342f280b10a3e274c66e816302a6197437d873719e22cd43b78ab10bf213444ea855f0c161e243c286d70d420fac2a280cd0aa60eba59ac6cf1cf22cd41f54cf1898611142fc876f0d9e0fac0738b8493a7179437486eb0d9e26f473c898107d6182c2fc80cd0196167c26884c313a533be410832f03560aa2674c6e919cb337409d8fcc99af33dc1544cc59c4a205a1cdcb1d09a2029c697839b0dab26042b886d499773d3440e4caf9e06250a64cccf710b517be2f787f4988331046644961941a06f40ee40f1838a1f34163814b01e22582635c0b5020d07961dc89f681b3010424d81e504de03640824c65865e10d262fc03b020d31567408fa71275313624d8101020e035c7ad4c3d9a4220f261dc18f041930d62698cf513391e963e688ef1282126c02087a496070cbc5814a8990ba3b445444c3383462a22613c4d10e4923de22188f6983f0cbc52287da97f7071473b848318a52f6e73b8efb13652ea626185f8972b28340bd830896df342c41e4a9195220832559c82706361ff21e6c43b09360f32517c179141912b605a82ac835706ac104c1a31c4d06ae5b7882082ff3b4442e40b181622e54301838708960134439817f126a018c5c887f082ff02c40d5888f02fe24ca03fc25100fd06ae0588603070e112c0268873172a018c3f88ab317920c6c454811d0bca235447e828d03561ba437586cf0db226045188355060217e42fb80c70956134434b41ab8162180c1c3844b009a21cc5ca80630fe22acc5e4831b11520a342f281ab10ae1efc47e838b02a6094412c865d0e6e0824368878104ee2cb45178507095a130c5c242098bca1b6c4c08aa5041217da0bfc0b10c060e1c225804d10e6018c3f88b950356215c77b8603070e112c02680b110e62e5403187f102fe20dc559838b049a38441748d6103b92ace1a38ab311512e5605889330c060e1c225804d016221cc0bf8a79896a20da0bfc0b1070e180c03187f108960134439817f14f224d45c8c333179129e6301838708960134058887300c61fc453c817f035636c442b4b7f82c619d20d5c32f179105fe05889330c060e1c22580b114f205fc49a8db101622dfc3b1408d8ede023436781ab07c92dfe05888570c060e1c225817f126a2dfc07480630fe229e45e4811d0bca013443988d50f7e23f40b781a1187e223c146808d16ea17dc26884c317221ba436786d9027a28c25c8c56f071609345c1c1830439023614685e50ede1b3c36c89bd14620d4c1aa8aa506022cb43058163011a158c2578c3296ff0e1c30180b114f2112c0bf89351b62180c1c380b100c61fc47d68bc894f3180c1c3844b009a02c4439834711520d34447833f00c61fc44998a7915670c6c5e44a7985a630fc16181790ec5138e16e8a7880db04a4271806d1a9607e4110427b84f638ca4bfc34d112d0fce18d8e3884030cbc4bf82a88163180c1c3844b02fe02c403189f88163180c1c3844b04020134559806307e60cfc1a6816701621f7c1748e4096df06843a04b67868e3d3421043f3899217943018387089608040268ab300c6059c3c580b10fd20ba41de85f90fde1dbc3bd8775185e26f4377871907e61f9c30581690716055c3ef8597045a2c843f9859f1c5a38bc6784b29845208b46ef4ad79dfa20624d7c9af154502c6100804d1566018c3ec80b1067e0d341a387df01d20b4c1618e33088f0c6c1328c3f02f239c2058c17f009a08045598063009a1fe426481610fae2d9c22382d30fbe2b5c0b080b0888f05843eb8b29088e1f7a5b3c7f9065e2dd468e87da96530aa41328e71034236c43ed4ad7877a1fba058c46101612ace03181670fb9280e501880094a3179437486eb137a260430585f50b2e294253dc2cf1cad29661cc86439c2e17d2100c64302ff05fc0ac8200944f18ac5134a49867e0d341a3888f094303a418e8a7a840329242508201102a0ccc25a8a5894f7243c1844a59894229645244a6f8aae20da52ccf1b106d29262508932945f029404b80e7056e0acc2e7828f0c1608dc5d449c5859e38a2487c2d3187e38dc4ab48a58c562412366cc5f0ff91b062b6883c8ce7003c6b4464782de28322dcc2cf14911686664883c8adb0b3c6644521871e14ea250c16702fd113e16e84610aaa29e2100c17f009a2fca0bfc06304021fd4315817e84f70ccc13d8434840301340bf80630fe21f7410085570fb238cc13dc3331dea39c2100c04d02fe018c3f887dd04021f6413d843585d20aaa100c20104f70ccc7194201855e080452c875e84cb0b4c155420183a215442dc87f282ff018c3fb404d809a22f40bf806311821f8c6b288c883df19745178713086906c62bd8da482ff01342f981b103de05fc031804d04ca09ec0c9882911360d5c440833f040109ee46087e3179e17cc227827b1051113e3d4818d1e9a2122132c5b70c8d07be0f785f3009a06c20f7c17f067e013446088bd03de132c40388c70aae20a42d0889b06ae2204100c2dd170507be02688c102fe018c45e87e3014e2c64463878115821b0c36586d90cc6155c4148bcf0be604742508b65117e3aa422a844f0f4e22d445c835719020d6c44082dd185e22dc1cd81650cea33c4509864f03de2e520bfc5f3009a05fc0d8ce030ad905fe031804d118214843f188bd0ada05fc0c981b11136) (q (ReplayFast.packedGroup 6 0x36420f7ccc703dd2e0647f8de88c1f1764307468587021a1204cc035013103d601a80f48857177c733441b883610aa32fc4c10cbd292652489368b0b00d42c24a7f8baa29fa11ec035047926d601a8dba84d32e0413440f185b603c2339c357136901ce03986728f7300d43dc4c399a7631a2036c33500d9030619180c092f70a2c4bd468385ce1a0a5edc63717b523fe2ef88fe956f00d473148f7806a353a2edc5db11ed00a60148c3888f711ec55b45c785ae171a6cfc3271d291dae01a876a8ed300d43b4432197ee19040ec8b73064236260ec87f69a5300ec0ed4ce5863a34a2190c2db0642332443c80ad1aae3392190c31d064221e442e80ad1aaf253437589691a99352604e8c3385160a725fbc34d067e07643fb88950aae20f416d8c32972b17345fb48af867e22bc1688b95055134d669382b697ef0fdc5fb4c3d893630f267bccf712121f2c46d83f30ef5190630181d9070e190267bcedf1561339642e86f9141932560a98c9518b931ae0ac874e98672bd45114ac785ce30ca13ec25b158e09f2581c81b160621e262ac2e718aa02c261ec04118d52d0e16d8b8116852ece672860c96e707647ab486d867e0d3444a82d110d91b3636688269677058c6ed8b74965313442bf85f4960314f47654ab9957228c20ecc0b10c5a0762504c555127127ae17982e90fb91bfe1a68d5712e9183e36789bd16e5157e1a685e515762ca42af41d99a92076226cc5e50aee2ac43b789bd19221dec3c587e50fbe0d341f9c51719ed076661e80b107e607644a1887709b20394053860f12722fec449834d11fe25d449386c312d2120c308cdf11675183e05385e50162183c449834d11fe25d449386c3090603d2307cc3d0c1e02c226ccc3d016213643fa460f9b06073a302c7dd09b312746e641d987e630f40588b0101ca184443d8d890a9224f45fd8897050a13642aa88f1093231ec0ec86051a0e183c49587890dae2eca302c0b10a3e13dc50486ff125507662cb86051a0e24ac1d986ff13d614a40ec44d9850a02c42aa88f1093213643c486d704ee2ecc49544d9850a029c058851f0c1618342cc84f70dfe24ac22180cd04ee34d4368897309b12fee16e8bfa94130a1405380cd04ee34d436889731411362661e833f069a225c16e82c3038a3c0a6c1c4991ced18465808c3d0c220b746c14b7f82a62dfa6c1c5770bca2ac43b7877b137a1bbc4d38c911b120d341a788630f3e220c6c14611960215242bb85e5187a02c4558876f0ef61dd44de86ef134e1c6464886111b1136661428bb88c2303941a6834f1b3231ec5fd8863110a0e643084d998f86235c43a8d8395822ee40cd877319812c0661e80b10a3e2c0417982dd0ff21e2c3f487dd0fbe17942bb834d050a2ac459e8cf6960302c45808d210ff1145e37789a70716098c12a8516960315242bb85e5187a02c428f8ab10ede1c7c4de8c911b06178c24e848309be1f745fd8b010fbe0d3467b4d838bca15dc558876f137a324461e80b10a3e1fcc3e18875093a366467b834d1b05366659e82851b0739dc44841b78d4606da1f9cc3d03a202c430182e91b060fcc4a187c7120a05646cc8ccf1dea28426ccca450ede1b3c38f89bd1b3224e45ed85e31126120c4938d4b82a6352a6ccc5e5187a02c42a588ed093230bc73b8927112603341a682b31692150c30543f39b0630f405883f301d20d1c2f88c3d05d202c428f86030a92366449e8bdb0bc6225c789828d0886399a6ccc0e9068e17c46c5c68f0ede1dec4de86ef1b13182c2de838a87e70ba42a48c7b05d236241f98bdc9b1334ec30185770aaa23ac5ed884d110a096c6a34d83987a0ba40588d831a421fd26c1cc3d05d202c46908c3d05d202c463d8d798aaa1f9a6b1c6d704ed30f6058862d187935864c786c30d9e2ec40d6834d1d821834305825f0286305a2afc16312cd108e0c98ac112de108c3ba834f06a2157c0b188a309a2376a6aec76f0ef626f43778b2d02c6337428286589aaf02643614c31882e106c20c8c309a9703341a685e51df2291459482590ede196436786a304ee0acc14781b8997b194c32886b1060608cc65e4b7396e60aca61ecc3d1a9318dc0584d4382761a6a660c1531981280665b8a01158130f661e89431a6f155c41f4c3d9d9630f46064d3385a631ec7624d238ede1dec4de86ef19ca2cb2678c28d0bca1b3c36c89bd06a60c043058b2d095e1aba61ececb187a155c67888231a4620bc41587930bca1db4558876f0ef626f44d3860b17722b042ce815302c60a24697c19b1ad9348e1a8834f0eda2ac43bd89a717722b04144828b0336058c5d64cf1816233c429e81590ffa20bc3c985e50eda17dc3b7877b0d9e1b644de86ef0c160e2c2ce825b04c6054c677805f05a61a9441286cd01d20f941468d1d85fe34360ba81b899e30d3441282d318f63e0a65accb70dd625a465a4c3d987a32ae2ab882e987b3b2c058851f0aae1e4c3ec8cab187a33c467b876d156133de2f2876f0ef626f4377860b165a0e2c2ce813b04c61a6a678c5e5015a134c59e899d1d561744144828b0ef61dd40ae81510dd6269c38c838b0546114c12a801f175930f6058882305d630f2655c33f069a209416f82c303921d02501ca0310852cd624e80f693a710cc2e046fb803e1dca2afc5e50bf21dec4d381631772) (ReplayFast.packedGroup 6 0xa4469381130156114c00c812289c707643fb893b08da0f362f281d91212236c3e687cb0fee00144a080b109a626740a8815d0ede1dd436789bd0e32182c3068e350b3e3eec343821912520f3441e8b6f01b23dfa1e6cad11aa60faa10cc67508861a143598b7a824304840ec8c688243076449d87f710f20b4400280b10242152c3d2412183b23daa029c3cd069a180c0298b3f10c62254175844680a70cfc30180530fba21e46bf826680a70d1c21085d7067e0014301805305a2086409040538bae0d1c210833f000a180c3fb805305a604821e6c34708420d340ec88790fee225416883cd08db39fc40d43cd83b21fdc43681d9068e10841a688950fee22bc4a385e5067e0b445728929000a02c449d83b908da0f3441e446d88860b4469287a4879b17944ce877b0dde076448487cb1f9617940ec8005128202c41a8834d0d0e26743b7871f08861fdc7108c3501a60e545a483ad079a23ba223cb3f112a2bb4591412182420b0c23684e315ca290c223881289c71fdc22387d688db2edc57281611245048609087dc8433014c5728a430c6e1212029c7f50c6e1fda002c46d006a0764427821900a610843e58909174217c427782870d8605640a986d9137a2a941808c810c1618342578b7f0b320012236c46d10f207642eb85d910c620042aa84e2909f08641a38420908f0714165421988da180c10c80350baa1764133887910c621d479c8219006a2006236844f8aae208a10cc219108e11b402981d910f2206c05386c51aae217210cc847043211b42db8603067e0d3442780350baa099c43c880110c621d4191830b0c5a2aa42278c6d14ce21a2427c33f108e0864236805303b221e440d80a706460c240f3884f0d8a21740cb85791e1a0a8a427c25b084d211e0ac80528d9722742f88ca08d570b3c57a468386661802250c6a30cc511b6341846d094231a2341c46d0942288a320c5d90d9e26f469582768943155c10c805303b2176441282e902b2386a236c05308da08642ab883d059e03942258c41011511b62ab821900a616dc30181d905a617542eb862d09422f241998641185e321c0e28e7708da26ca320c8391dea2d82250cfa310690c8619f83470941061e19f834d030d086602980e50b6e180c1c38641006a17542ec821910f2218c43a855710462fec32242198b6e19042ec8603070e086459188950aae20941748d5f0c8908662db86410baa39542db86410bae180c1c382d304320c841538835185e3e0a190c2d30b6e19042ea86031f0230bc78442198c0616dc1c38d330c89014e3018053006a176410c832110f216e64318fab04cd0c8610c80530bb2180c1908b23112a122c07b43218432014c2ea86030b720c822ddc5bb112916e610c80530c0616e210cc053006a1f742ec87df0fee0b4c301806504323db2123c2471ced16ee19085b99d0613b2203c48b080d13b67c083318916312a190ca4301ba24ea153cbdb0c890866124855b0fb10486572826680cb3c9c67087f680a716dc3208bf70662014c03281210dd21bac36c89bd12d207643fb881b107a1a0c190887882f705ec34d420383560a9a090c1d90b6e19045fb80b10a3e0484198805300ca206c4a68203112a07041c58d1900f216ea101c3350716213c4238797108a098c12a828d0be21a6c2dc89ce80cb07642db864117ee04841988053112a206c19181c10d8a0db442e405380ca014c19885b717ee19040ec80b108421fdc40d828d0be213b410186e90db226f430586cb066602d44df420399721082029c331024202c42db8bf70c820764301805300c905ee09b8c930b9e0ada029c3870fee206c02986c51ab1014e19184ed016a014c1848601055e1b14595817b0405019609081d91129014e19180b50c0204c4157812d0432045403280528cc70a342f88d1d07c90cc6355812117ee076444a84210f96242414685f10aae0cc437486cf0db226f41f282ff190231240ba81b90d463eea198c5570d56076409088950b6e2fdc320894f0716198c43c833103811b2e0ec8b9b10f10e7e1cf84548d571b2c37589690242076444a8d8d03b2048444a85b70c8221e418e81c10d563952365cbf712260e2c331c15104aa098c056812117ee076444a87cb11b624244ba86c30d9626f433185bd172a182a53fcd270ced12ce22284b292272fdc1c5826104b607642db864119ca070641e87f710ca21e2090cbf71b1204840e08a7f0dd21bac36c89bd12d2244c190cd4903b210843e588db0be20a1c4c289790c1a0bfc18080af02e60c82489c5b70c82076440d891310f129fe5fb8b0303820484058851f03b20e2c13182550b75273e4e788470f2e29fa2ddc4210f9624242dd4b0396e604846c48bf703b20e2c12d85be94ff17c46a145bf960621720e0cd8916e604842db8bf70c82076405885f31036244c43c8f3710ba355c04982db038231347c345bb8d3629fc2f882870c1a16e65cf8134864304fc5de41219b1216dc0ec832116e6048437486eb137a25a42108c4918aa2de443c41218b6e19041908bf70716096c0a8807916e6076421087cb11b621742f885b910f20a1c056829d0d861b2c36c89bd0602182c090810f023e16ec2df8da5073a10026a1c60d14ff0e2c03c8d428b870b742e145ed8bda29fa6a7c0351b9519ce2ec867280e7008c0394d3b85be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c30180f500c60344316887a81eb180c2ec82671a76218a068c605104638ec43185af015718dc43b4053802a0114029803503b20e1c301806501a2222c055891f04320d3401a81d9131e25bc376862b196e246a055c03503b2034444588f50f6e02ac07a82199b9a20ca07ac5e5069a00d44c785af136a1b0c3bd87890d9e228c6b0876a815700d40ec8603070e02ac38d40d1806a076430183870e363e9c31b88330aae246a029c01500a621ba032c48b093a099c0314045802a1f7409187d901a2011407a87f900ca1fcc01a81d90fda18b43f8862b0fea39dc3ef8383012625d436189bd18ae05843f08b4b0fad03d600a80450ff2034409187d90fba00d40ec87ed1cee01943f9862b0fea1fbc6f183b31af10196315806481bb179413d80f5097a074a022c7dd0246034401a81d90fda037410c87df050a179402287ef01ea131a13dc5e5006a1a3404986fe843300d43f884d91f31037673b87d881a31f7406887f90c561fd401a81d90fda08645ff40d18fba00d40ec87ed091e1fc423e87ef02461f6402282dd15f61d7a022c7dd006a1fa43f2878b0fbe0d345b88ed901a21e2437789a70dae13d200ac603070e0a5c029804501ba24743fb82d105ce277c44a80150bb2018c13d89410c62251c14b8053008a03743fb82d1112a0d3448e89df1b6221742368431103511b614b8053008a03743fb85e5123a0e1c1738015017211b46c086ea88db1794022829700a6037448e87f705a2277c1c382e7002a09ec30188950bb2018c1a689090f96057466e815100be1d4c6b384bd09b613945ba8e6f0ede15744de860b0a9a168a148ce6515a109ee3018387112a176403180b90b5e09ea06ec2eb0fda0bac06e87f905d21e6206ec2d305d60ba43ec80dd0fe21f7c1a68db102c21f6c3eb8ecd0ebd037617582e90fb20b4c06e427b89ce251a022c27b052e014c148891d008a22542ec846d0c060e1c0318491017220f4483810688db0a44022838704f60a5c029891d0172180c44a85d900c612442a6893b08b6136c2728f0e888f0d345fc8824879b061c4bf429184f6272414843318bb20e2c6a386e90afe15cc6784291852e014c13d80451116180c1c385d91a42018a13dc045052e014c3f687f70bc60a443ec87df069a123c3f8833104f61fe2198c48f0fe211f43f78ed902c21e043eb89810176307c21a42918bc60a443fc848f0fe205844d587d685231f7c1a687e90fca1e2c06e87f10bc611f43f78ed901f31e243c086ef130233740ab89b681bb1f7c31b85af0fe9011614b80530c060e1c06e80f90522247441e8aef08fe1244521804485230a5c02980f901ba272c30183871066091c48c85d500c602ae31b80aa81f3037414b80530fda1fdc3ec8c4b08fa2d043af40dd852e014c301838703a203e41488331123a251c05c854d1276005406e8a4309ce018a00ac60308fe1244521801486630a440e8829700a6180c1c383cd0c5a0054198849713810cc61988c24879b0a5c02980f90522272c48f4291852e014c07c87ed0fee1fe45ff8b2f0c5a1fc410c8a5f1c65086624981138a9e1f9a07cc1d1052e014c1c3854d024608642db80f9123a02e4156893b0c06044c06e89291486217412b8185127624243e585e503a22df42c08a451d3e0b0c3b7877b067e26f435f860b165a083411985630a0a01d460b40f98c0618dc00a85d701f2312a10cc5f30c060e1c10c864481f3122c07c42198246153414b80531856086424e80b918f6276a10cce831231048e2a68bfe82430fec34b411381723b4415640ab8a92246a032c53d0bdd014e30180530baa176403288790b761fda032c0530bb2175c002860300ca2f4c08984470c5602aa032c0530bb2180c03285b90fb9019602985d900ca044e17582d30fbd019602985d90bae001430184470156044c31b8c4b00ca091c6bd848b106a15645c640658ff21fc45878064822713b47b640ab8fea0cc4493405383b2014c0558946811f182c30685a307c2158c2838aa50886023a058c28d0d9e1b644de83e5154a182c11b85630cc6168c35387548157076405880050c622502029c1d90242225448488db0f961fdc43c80050162147c02985e501561084146821913be048c40d81131a4602d42fc84bd09a20f3442e832f025a0424451830119e21b6c37487811765048e0918290843302ac21081d90242225414685e512121f2c3fb88790162147c0298219052211b441e85bf1df2291412c82510ede1a6c36c813488db02c40ec87f70f962424148881b0bca236c28f80051a4617e42688a89079b328c3458cf10dd10a4614685e5000a26740a8815d0ede1dec36786d9137a1bbc1f28aa50c162aec1148c18843302ac21081d90242225448487cb0fee21e4058851f00a60f3440d8113107a30f47bf4113851a06bc56886730d9e33a2055c1d90242225448488db0f961fdc43c805305fa044c4ef829101560862148c1d90fee225408989df1212236c3e581230433206c6d8842682471794269899d02a205743b7877b0eea1b3c4de8e790dde1c6456883eb0c1638d47e582910b3e1a1c10c80d482270bf40ec890911b61f2c3fb84e30a7a11b4055c5e50162147c00284d3133a05440ae876f0ef61dd44de86ef0d321c64305860d157608b433c805f0cea1ccc34a87530b460f842838443134a) (ReplayFast.packedGroup 6 0x179427684db17d2139c24d44db869a08da063c51f018e238446688e7110a0ed61a68b80818f179401a84db018e155427383b51922221c3c482851ac5139e1c98883050a10aa1dac51f17023cca063c4e70336062c26d83b50bca223447c88d30f7618dc49385770a920afc55889250ca61dbc063860e89cf147c2f280350aaa136c27784e71e660a145c0897709eb323c36144ef8aaa3c8226dc555069a3cca13dc17b076a005426d827b02a113b60b388fc84f700542aa8167106e24c42a5892f038a09ec2a344e7806a324447c8c310f1217446cd44e585ba2bd2271c2dd15b21d8a26dc17b00f2123c26cc4d91cee20b226cc555091e18dc25ace771075128e1a783510bca00d462c805f1b2e1d4c361896f137a1dd455888a30afe168c5bd86088937059c5c0888e890b15ec382417b802a05ec153c5570ab20a9a23fc9bd0d9e254207cc0f910f601e400a847f107e0ba44ad8c1088ff03e461b44319bca09da1f3cb41001903fe23e880e81f301e400a80f901fe11f421885e307ce0ba45f943e7904620dc0b083e70ff910c623e86370862178c4af82e906eb155443440ff81fe03e403c8015076a0dd423f8c7f088e2fca23fc5e508da11fc438886310ea0d3406686370c1e21dc3b7868e88ff123c4ae446d891e10c6411815908610dd61ba854b105a21a4223c01502b22f240b384b51246223c18d8ccd019a108455c8a4487e70c6c57b43758a92152c153c63711d903fe07c807906ea03fc4348015054e05421bac47d06ea39dc41140ff81f201e400a854b07e6111c07f8bf305a6092441b88350ffa33bc57b8a45156616343b740ff907221d44928817125e0b7457b831b065e108407f8858888f111c1248161106d111e0b0892e886337543fe43f381ca0fcc5fd882305a63da43a043f381ca20e416e85b0854f123c62540f980f2156443488e1119a1eb41538885069a16bc476863711d203e40b08ed91016239c05d847d13b50a9e03c82d3002a0fcc4748161054e202a1f9c48f02b2375440543e78176276a0a7c14f10ed0dd623e8c4a854f005457b831b08420d1c6d881671999053e6ea8818827711f41f34079802a0394301838700f200d402681d90a3e1edc47a88d1123e04ec419814f12320794445834d1702245424182a712ea25dc04a80a30316194c15f83738c6e246a15fc5771a8e095466042a7806a1b0c4b4861083cb00d4301838717f601320a7c03503b2152c472413b806a04ea03cc01500f22fcc0a78079002a0394301838703ca17542ec895d09460dcc48c888b057e0a9a1b9c5d9046e00142ea8167126224bc15fcb2104f716a42e141e580f200540ec8bfc829f01e40f2814e84df21a42ac882283cb00545fe8c9d03ca005211bc167111d07962e4817b105a20dc1cc84c91f2d05ee2ac815182ce23a20a7c1d911ca1564419413b83b23dda03cc63700f204ec029848312ba21bc002887682770764082c8e501eb155448d40798c6e01e2078c159002901e603c85d901e221dc41d8d33112503c600280d98aae20ca03cc1d915a5014e3018c25000a121200ac603070e005402288790fee00d438d80f1128218c413d8045128e179400a887901e225040298185006a180c1c387f70e361f3448487cb11b62a840cb883d10ba010413a81df01b206a444a834d17621b4436786d313021ba43c18ab10bf2228c55d8b2d0c16324c2bf8079094e08b44ea405380a601143fb80150c060e1c07a80f1128103d643c80350c621c6a078c04501a328342a48bd080a700540228879006a180c1c387f70e36147c48487cb11b6251c2f28053112a0d34142897708121b0c4b789690d9e26f43ba817b0ed2182c558815d02a2131426a823719b1014e13d80d1008a1fdc16d8041002a21e401a8603070e1c6c0298491027607944fb80f5029e0ee407887a281eb01143fb801510f200d430183870e36014c24887cd020a03d20f2c045128e005443c80350c060e1c3fb871b0a3e079207ac0450fee0b6c00a8879006a180c1c380f50e3504ee02287f705b6005443c80350c060e1c38d833f01eb03d457a8a2481a300540228879128e00d430183870fee1c6c28f89090f9620f409d881b1b0a10845068a2d01a104ee00a8045107a251c2f2887912121f2c46d89a90ef61e2455885f9098a0fec01a88a3113e25bc3768cdd02ba35f44ea813b1659041616d837506e609bc037803b1662041213dc04503ef23bc2a58e5483cb33dc4a0417b806a1bac368878115761da403c822902f5036624d804113ee0b6c40280d9077103d624d82db00822b7c57a81e481a308ec42e4053808a3954022891d000a250400a8879006a180c1c387f70e36014c318894680a7011400a88790bca014c44a858503ed014e02280530a7a24740028941002a21e401a8603070e1fdc38d82db01a203d402089f716b20ee207ac0451efd034602287f7002a21e401a8603070e1c6c24d8f7e80a70afc022c04500a62fe400a804500a6034407a80350c060e1c38d827b14a50e0e4de8e9c84f7155c01a8603070e1c6c31b862d128503d6022805317f20054022805301a200d430183870e3603d431b80d1006a180c1c3871b0a3e09ec4178793105620ec3b68ab10ef638ec22383f284f7155c10ccc0d127103d600a804500a6034401a8603070e1c6c31b8b0081a3)) (q (ReplayFast.packedGroup 6 0x180c48f858903b10e9e078801506732ff430181d902ce164213ec6371d9503c6316827d0c1e09f407883a7079a139c0cb885f0316066c03c8d83112e0d3446e890d002a00d414b838709de108419c84e90b3109f603c83a7079a360c078827d0ace005403c84990a3e18dc46c8893076a037449345678c6e241213ec079074e0f346c1801501e2126428f827d1cd214062f280351b1509f601a85850a0209f42b345858bca32445c787808acf159c18f8159100603742e14567908a212c1da80dd10a914061a688870f3e220c0ac867310060c7c42244a1854e35721e6c0150c6e03c414b83cd128623643e3890510763b842f2845708420d1c1438121132210240b18cdd02a61b0c4b7865d0db21dd41808ab1114612ac6f3445791b21f1c482845702b2136456b445791b21f1c482867302b22b5a1e6c0f11a6e005401a85e5079a10841a38d8a879b155c4178793105605643fe831f104219cc13e43a781e200d40ec891f06e603c400a81e58bca00d40ec88d111ea1edc072868f0ede1dec36789a7074e20cc2a4891903ca222c1a6876b01ce25d21d3c6ef09b632da078c62d01e105ee2ab883881e305ec07882bf815621ec2f2879b10d601e400a868f0ede1dec36786d90dde113c0e88d830a92218c1a685b11a320afc250842081e3005431b83cd01e2056466742cb854a116a078c3cd074e108400a80f110be0cbc5ee40f180f212644ae85f1068e03c422b826105960e2a22bc7fd065e20821e6c3a700f212641c382051baa0cea1d3c0790c6e126418d80f1048a207440c858104b6351c625880283fb0b4c63d417b8c5a07dc0bd8421068e005431b815903fa247c408891b065e09f442941fd80f218dc0fe8d830b090b2e5c786ea848b0c6c18c87fe82f700540bd85d903b221bc18d8bd482f703c40bd81f790de0014055417b80f2126418d895d0c6e20442c2880282a317c4085850115460c0203cc07903ed03e65b18277135e311a07ac63101a303444a040c19a161b9a03cc01501ca05ec07a83a702a205ec0608079002a0b2c315824504920f342aa8927126221dc07c8892879b115c4424245879a091422b8555124e24c407c887688af21a447380f911d10f3607282dd0bdd0b2e316807882a303d40bd82e91b2201e4315801500f205ec07a862d02a20f341658420879b3c1c508415180f218b400a855502a103d60bd80790c560f3407a800503b207f42ea82491271102e002840b03b105ee0bd8f7900f10c8643780350641102e01a8bd2879b239400288ec8597249c498816119fa206416588928643180c026886e85970b4c4d541878b22076448b405380a6076448d40c180f200541a3842101ca061c19080c105960e9e23e8d9105ba35bc5f183b68597180c1c387a510de00145e940c1867e0d340c383a70be6039416580c11dce1c8c3ad43a78c061f3c190c5f305d20c841e6418781ca1e8c0c3880110d200d40ec88e508fa18ac2b38e4f09e60e9c191800d0c02115c298840a900315542ac8c8a8f4b00d43d24187867e180c1908e1d030e26e431685e113851e8e1a6833f0f46039440082cb0c5a030411b42cb82ce056440240c181820b2a402c62d1029200630187cf84ce1f3a2b3c15910150b2e279832314c618041848c5b0ace0a0416547cf83b2180c1c3886f0f4b18b402647a38c0618b40b38a488f3317940b3838b02a6058c12886790cba1ccc34c850714d91bfe5428e3512cd1ace26086988d4f2f7c6078a8b14aa1bac144828b0a06028c4c0865b15621a662c185750e111a5e26184451709022e16780bb0115181e1a385e50da21b4c36d89810f060c044518ab116ea056459684af18ed08b64b3822d044e181c30546958886179437486eb0db226f44b9898119ce2cb43058a19148a141404b80a519791a1e635801489b3065c77c825102a6136203cc0791caa01e47bf4685863e07ec7984673869e29140cb877b134e365c6604663863616822e4ccdd0b911846002860f8c6e250a302c47d111e037443945ef9c6e2bec006412182b20a1c01a85e50dd2323c09045c9854e33021f9c2d307e5170e4018809101a2e0440945bf891e35ba090c287068e00d42f286e90dd61b644de896913020c045968985156228fc09f84af012a04822ddcb67108916e62dc88390ab623aa2dcc54f0aa220b2218c0cd086116c655d825b02b2280a218c6cf0e3e10c22d4c0350099161600288771a6620ea26dc9a702c63164153cd971cfa02545d141fd800a07642ec8892818f21bc13381d880f300540638079182103e601a81fc80f3031c153883f01f201e400a84e70336062c2c28421107e136c44b834711ba243401a8159103a13a431b89430b33054c0b1858d0d861b3c4de876b19022c222c6c3470f9e237448689851ada32cc2ce8d190c821ba22c2c0c701f201e4153883f09ce065c42f801509df1f440ac8cba89cf123c00a84e708420d1c2f8828712f21b0c36784db112e09dc04c892a89cf1f440ac881d0c6e250c391800c89b7123c73b42a7818e30da09dc2f50bc5031e03c80c708fa393c00a80e502762f946f1413b80f2031c23e801502760a9c73b8c7e854f01e4063813b054d136652282590ef619644d38d96854f11f426c427b872a32343bd413b8c060a9c09d83b7002a059c78c40c781f2005413d80c70937) (q (ReplayFast.packedGroup 6 0x179448487cb11b601e41dd801502c633740a9865d0cb200a439b8755018e2ca44518b3a818f1dbc3ba871f137a1c645a4808f0192039c149865307422862055cb85134a0a4c6ee40538c0601345218929088600542f2807907760d1c1a8834f0842388c3a782570a9a29140c7876f0ef61c7c37786ad02c600a45a480c501d62c5a026c01502ce005403c80e500a6013424380c71cee02ac3168de30766289a055c14f009a03e403c8015090e031c06e80ab1821053e03c8053009a121c00a80ab12ba2fca07cc07900a601342438e77002a08dc055c07900a6013406384871cee257400a80e50b7e18dc1d98ed70156037465740ab90ea152405540c780a6013403c848712ba0e1c063840b0c5a0c82063c0c700a6013403c848712ba099a063c053009a01e4243895d002a07dc01a81d9123e07941b9404d80f2031c07c862d00a6124c4ae8015009a0d340b3814e81e30334078414f8be6384c4918873019a1dac36786e902c61b444b487b912ee34640a9809501462eaa026c04d01f218b416540f9802a01e4029804d018e124c4ae818702ce053c31b80f9069a180c59181d3050a0564132892b09ce207413b818b0336065c27486d110be25a427781630842054c2c64265869a17946c541d3802a01340298079018e124c4ae8167057e053a0c3c04d002a225c11b805300f2031c249895d009a218c31b88930aee2ac43bd89a70dde220c3cf8887002a056440181870716058c0a9825506ce19620c3c8830f3e221c3d080150ce616ea0a7c9350b0a21ca07cc943124e21dc46c89050769031e301804d1646076400a888b122a0d3406680c70c5a061c078c4fd01f1031e00a83cd0672180c0268b2303b2245446888f51116014c03c80150a3e12641da895d018d013602982490c063e040ec807900a60b7451e801501ca2bec0788d83030e01341528264827705f45b04053802a059c029813b1e31014e029862b1d9504ee3168053829e01e402981d310f600d40ec891f168e04ea0e9c015029e30440a7807900a6121c00a8611123e37545ee414f80f2014c0a781d304ce2d1c00a814f05ea31fa133c015070e0c840ec803517e5074e0a7827d00f2014c243814f1896005407282671bc60ecc05d81d30d1909f65e4801484cf005403c8053090e16240a7c07900a6292c13e4053829e014c2cc413b8ace20fa029c07900a6053c0268493002a03941c3813b029e005463f8603029e0e1c029831d0c8a16dc29e826703b2164400a83a702ce05643df88d511fa128455888a316ea15fc38284a7165a1e2437789a70b910e9e00a83470842059c5f481930f7e235447e87c1094619cc038885702b22a5c40a431d829e005463f814f05eb00540b38c2881c32a54070414f802a014c03c80e5070e053c17a8c7a829f053c605883e829f09f429e85e500f2005431b84990c06014c13382bf029e20bc3c9882b106a1db425a8ab102b21dbc3bd87fd137a269c18e8b2d0c16058c282859d19820d9e6cb818b1a5d0c763ca882b0f2620bc00a867316ce20820a7c5e5002a155c3e3890508ae10841a381211322058c66e81530d8625bc02f89bd0eea1d4c30588a30b45014e03c80530926053c62580151822005463f80150596059c1a6801502b236c440a88571d9a1d8a165c2370029053e00a8053052e11b400a80790c6e124c14b855702b2053a029c015079a0b2c19c860316460764445863700a607642d78832859703c400a80e5187e0b4c62981790eb2180c54e81d8854b39cc74240f180f20054072838701e20ea41658487054a39dc4ae840b0642378c1d98167144d0a961d482cb054a0e1c078840b064218ac03c8b471d950a9600a816701e2005407283a9063a01e416584870be620dc2f185ff054a1a341b342cb875203c400a82cb074e2fcc0b38923111e0d3406684470f6a1daa223c97712ea065c04f8857066a20521d3c01501e22e441d442cb80f2005416580f11cee124c19c42cb802a111c03c83a709260ea451e85ff0595111e0b383a90be603c400a883710e6064c7098f9f02b210841918814809b180c1c38267009a031e30180c6830f180c0c343a981e2005460883a909b6111c00a80f100f2124c73b895d02ce1812223c0790752136c2498e77002a03c4223849b17e5161649188d511fa0ed4447444780f20ea426d84931cee03c422344db80f200541d480f1070e0e9c243895d0b0a0c82250c0350bca1dbc4de8c910ef6269c41b89230f7e235426d84a08b0b07642c2803518962fca1d4c0f1075216661e489348acf153449e43a9875201e407885670b322d1c078801502ce16c22e1cbd7013e2e2a2d8cc29106d16661e485e5002a20dc49187bf11aa23f40c985990d4e056442b8815063e1084143899102421024361896f02c633740a986d90eea0c0455888a3095615fc668459991fa23543df8015068e19cc2108857063e31421d4c01501e230441d480f10b2321cc1e4c16700290ea603c860301e2159c249844b18960ea459185908753005403c80f10ace124c0728c2f1bc60a941d983c903a712f40b385e5106e223c497834d0752074a2c8c01518fe059c00a892311aa23f444780cd069a36c442b831908420a343038a308acf03c430183870b5200540788bf30ace16266258bfd0b0b07642ec82368acf01e424383a6879b) (ReplayFast.packedGroup 6 0x5c0a7868b030e3af40bb880911060afc18d80e082ef08c411c87090c9a195c338870d0e66079428486b70d721c7c3ab84630b820efc18e4017846208e4221857d0ede1dec3ba87770e3e1afc38c8707041e08342e0801707ea0124335866d0de21c3c183831d1a1228641df850901ce11920b7c0210f961e7c3c982d316b5025e19f82a50afa0bf40cf829505ea1a041858235046204240b7814f0d16061c2fb87250c9a173c2e6870f0cd6079435b86bb0d721c643ab830708a2024c04b80a512e2327c0bb41e5841e083400b804882df08c411c857d0ede1dec3bb87790d7e1c1c107820d0b82005c1fa80490cd61bc428581e50c9a179c2b2409182b20e240b3816302a60cfc1a4816f0bbe02442be8223029e1a2c0c385f719c60c0c2e7831b0e4e1c8418486650dae1afc4b981e718ba2b1410780a51ad1088e2ef80cd08c20d240b3816302a600543b7871f0eca137c5a4867907221ccc28483d907c2088a048c33f07120d240b785df019a118400a815904ca0c2c184810903ce160404842238bbe110c230834902ce058c3b7877b0eea1c7c33287190eca137c1818c9516fe17a426180a51a4e2692048c01503a6058c0a98091029e1a2c2fe84d113aa334c1118cd481231dbc3bd86cf0e3e1afc26f820f041a33045bf80170122349c428416f802a05640b3816302a6067c6608b7f033e197433c87330a1605bc2be829505ea0c2c184810903ce0cc4113814f0d16061c3924227851e00042be805f0ea61dbc3bd87750eee1b3c35f87190e0e083c1068d6902e20f6c26883f507f217042d2853f0572039c22a416f833e09940e9825f06160c24113810903ce05bc1988699029e07943bc43318122053c3458c270bf902463b7877b01221afc329820f002e0832140c56b05010c865d282ca863b015c11c89d2860f015c11c85c1078210ca02ac2fd067e0c2c1848c5b03ce0afc107820d0e12005c02a4303802a0d2c3b280cd0a122d2439883910e490bd646d88d50c46237a02ac6710dca015402442cb92662e1c494429586360a5440f405580ae01541b042bf91b62c5444142af974a2252152c265061209f45d28eb2852b2054149c623103509f644c890f1291099e2c185fc84cb0c6c40f88190c42206a12fc93704b3251431b8948845b02941cf42278ec6188c50642238c421f2a0fbcebf10ad07962f484c30965076634b83f713a9074e46d88df0c4223620cfcebb0f95061e2688dc0829f17a45d441218df62b0207ccc910bca243207ac29303d62a9206ec19f055d03261438b92818f023404dc0af032a0a8a046c09b0ca501e61738041149d014e1688ae4802b01340298005009a03d2002c015009a2f64026801511b61f2c4848947011a21e4063885d006a1794064800502b2206c362842102420a1c1c5815302c6140411640058192013400a88db0f9624244a3808d10f2031c42e803500f20014246855702b2250440d843b09d21b1421089910d8626f4676852a8193013400a88db0f9624244a3808d10f2031c42e834708421b145e540c78ce61362055c56d065e2f2a046c04d000a01e424680151baa2f2a002c04d000a014e1e48932800b013448e894700a621e402688db12121f2c00a80350846029c7508005128201e421d85e518d224ec04681591036031c1c580ab02a6058c21086ff0efa2612063c015014e00d402689090f96236c375867d18c502ae0268426811b013446d89090f96005401a8423107a00144a080a71d42217413a8603067e0d1c21081591036023418f81fb009e163c10f85c503ea16d2046c04d067e0d1c342842080a7013448e8005128201e421d8947002a014c2308481018e02ac44a81591036023441e80c910ba1a1c0d1832f0842088c06e893b076614b42868e6e81bb0a34026883d000a250442e8275002a05642ec85e51212236c06e86e90dd6294436786d91302329426184d106aa34b206ec28d002a179402689090f962aec0a981630dfe259c3c482270dbe0bfa064c5d9002a179402689090f96236c5228ef904a22dfc3bd87750dde1c643cc84c3088a26941478d271bba0372046c015009a22540ac85d9000a179448487cb11b636c43a78421011a0ebc5948b7511460cc4261825304be337a055c0c708c2013448e800512820054634893b0baa056440d854d107a0b3c0648421015621740d1827512c102ae2f2804d12121f2c46d8015148a3be4128877b0dde1e645bf84c3088a02aa06ec3a11525032641e82cf0cc5031e026833f069a2254634893b0a9a023e53d883c80a701344a3851f00a6180c0268a43002a22541a681591252033400289090f96023c0e880c70e9e10841468a311a0e1b3c28286e90abd031e00a80cd069a013448487cb148a352c3b786cf0c8210c42a182b2811f013400a8895069a056440d883d1b62031c52340538c06013452189290886005428f80050bca24243e588db00a620f41678e231036168418d832f084221741a38a451df209443b7877b0eea096436c89bd0cca1c6459681530a062dfc32e8a130e6e1d540648111052a3aa404b808f0bda134464a40c988860c0c18381ed1bba32fa029c053009a147c00a81591b621d3c21080c78c060134521801502b224a43e588db0a9a031c37486eb137a26045968ab10a0614cc34a40c78c0601345218929000a)))) (q (q (ReplayFast.packedGroup 6 0xc6c21085eb02ce24cc197885d0c4e250412d857d159101fe03f8946825f271441b408f9452284203fcbd900fe1b0400b80150a3e3acc313826107161bac4c0808f084217ac5ab408f86ee023a03fc947025e110c00b889500fe17ac0c8c28d085501fe0b387cb11b6242400b8015084201fc3b28eb304ce06442e782770da21b3c4c086e904c906460c885f684cf15f44e6419182ce058c0668017002a1dbc3bd86cf0dde09dc159838b051e054c1148b7f0cba377439b86970a1101fe3e588db1212005c39387210dde26041c5815300fe1d3a097c947002e06442f58167002a242446d87cb1036225449489331d660a342878627159e217409782670db20c0417f810909ba39bc2ae827d0dd626045ab427d8f96242468c8b7f13fa191c0f84267802e1ba43b782658716054c12f412f8bd613ac0278b570ede1b640978300832310840c8894717b2225428f8017002a1f3448488db0f963acc1bc80710e9e096c2be838b0dd21bac36786b913023af40a781870ae217dc38485cf0ce20adc15a81e501963dba0c8c81b061604541848191153628320c8c017002a06441c581670485097e0c3814f1a25090e42e825b1d65064600a86eb0d7226044a3890911b6217404b814f0d161c2433881670f9a079c1658eb30486096c2be806f00e2079203fc097029e01fa0bbc5571081005e0bb8015002e06444a44259832e084a122c8a90682223a112c5570ff9088e2b582430a3507ee30d89408323059c38b417782ee06440ddc61b17b106460bb8017182105de00b861f00ab188c4a34017802a015400b87d3122221f446f8d65126e05dc1a18345174225bc0ec825881e703cc49f4177802a005c02a887d1aca24dc459894912221f4c0c882b10c6e251458e84d3103e06ec4208177136106ee19f82dd0445064600a801700aa21f46b2893711be24443e9889906920d2c6cc896f03b218dc4a2416f8a9a20da099c6eb032226040c386d4802f005c0998d6502de01541328281067e138c53741778afa00540bb81b782a6058c6aa4177831a3c145058ac082df005c0998d6500aa2e94140413380aa005c5f940c98bd60322093c775029e1f2c484816e802f188c00b41198aae20b200bc267006a04642218139163a134c26884c308c2091428f82650562015419f8015070e039446d87cb1212206c0b1812704560d0c2108133036e316c185831f10ba15f400b857102ed06de42382fb14c104ce00a82650a3e099c01a82450232110c58e84c309a2134c09c87cb11b624240b182b1024e0d0c21081b7044a16dc28d8132836f08ac40d890911b60cfc2ae81fb10ba15f40bb4133927609140998551107904ce49d811908c20ee413387cb11b6091448481630f9a2c74261826505620cfc30c84f70a2214a42938139024e0894037813311de00fc1e8413387361c842ed4127802a1a040b7896f1741046631182451eae0cfc28f82cb1252143c3e689090f96005417a824504ca15544778481036e0fbc2d6856b04be06ec099834508420c243c881270231097e3e68265067e0d0c21083090f222f2c093c115024e10f403741bb84ce06ec12f8ba083770994158801502c61a020dbc50f048a1554477848104ca31a413e893b03a2165c3e689090f9616dc13382b100aa17cc19f83871cde146c252850d044a090c1d581b7068a10841848791022e12dc19e852b079606ea0dbc035002a05bc4b7874917722e8414483610a8a06dc370416f8eea05ba13ec437179613ac295426780aa099a132c05504ca0a4c1a5834904fa0a546b28d9912de1dd42b88187029e058c668429580aa09945f9429390c63594447427d80aa099413e428190f23594499427d81ca112c779827d1aca2e94499427d8c4221e2075c5e90bce03aa133c62310f10996122851f002a099475b889484cb01541a4834b0c46236c3e5890910f2366412fc96f03b31dd40ec40e191f20382122c6270c462502113c2cf12c9088e56c874a83b3053c0b7c571030e03ae0b189d480ab015419f842106860d141a0816f002a2fbc00a889912920b4c46f87d512221f4c2108d5f125a110c57e881f040221840ec884104ae18dc075894483b32264111894882df01542108341067e05bc31181d9044e1884601422782de188c63f822385a62afa0ecc3410c4608da0cfc2e91b9d03ae2be80ea82df2f6444a80150a3e023c75940eb8bd617dc3ba87190ef61afc0b18b7f0cda03ac107816f03c903ae2f581ed03d637740ec408f8aae023a02ac055121213b400a86231221038646987bb13a9025e268826680ab00540ac816700aa0cfc1228889048a07dc3a78a9b0123188c3b140558712059c0b1815302b2005404b809100aa0c6c40f8293179101560708581067e0394230830b18b60afc17e819f0d0208c411a84430446053c3458ebd0bfa134439280550e621adc35d85090e3e1aa438c846701ce03ac50c853703ad088e3bd86bf187505be26883f90899038617e819f0d0208c411c8205067e0a5417a830904fa05bc2be80e1029e1a2c0c387250e121c3c33881e50d721d5c2ad831c82df0abc75982d305860a0419040e18eee1c1c3bd86bf041e08340c280e10b82156c1fa843303ca19c438940e1855e30fc75940978712059c0b1815302b20bf419f801501ca0244152857d012e1184221816f0d02) (ReplayFast.packedGroup 6 0x188c05540cb86822adc01280cd019624ac49388f911a606da0b1c16304fa02aa0c4c6210155058e04580ab0c46059c7c740ff822202ac07686030c42188c07f842102ce1c5c44788d511fa1efc12289310bd6054c0db809301ce1a343b584bd17e103fe05580ed0c46022c07f8bc8822302ac045862317e6067c5e440f383463402076c603002e059c4f040ab983a2f640888947011620f407980ab10f2005c48e88db12121f2c301851f1d6605640a9881b0d8a10842f581b70126039c076818902c624a20c4c7cb1212236c00b881b0d8a10840db809501460a1c2f5851f03760c040c48a3f0ae217dc25584848313206c3628421050e17ac17f803511b61f2c3b7877b0e3e269c0c489790d2605cc329416389d21ec423c850f0756116476e8395084a0f1c34788ef0eea1bf41e24111811620f407980ab10f2005c48e88db12121f2c301815902a6058c0b3881b12663acc362862708420d0c6608b7f142607dc04980a3012a194c0fe89470bd6236c48487cb1252044451f85f70af60642088c287006a1dbc3bd86d9134e04444bc41fd89d21ec423c850f08b23b741e38f8683ef251c2f58f89130904460b98667060a112408840f3928e20f40458895002e247446d89090f96180c0ac815302ce206c4998eb301e61b1421085eb06820a341f68879036e1dac05180950da225a436d898112ee0c0417f8a3f02e612ac32841d9863226ec18641bb850e17ac01a86dd0db21ba43b7838b0bee2d3c224867a836f0a1c2f5898501821b0c4b786d90dda1dd4180838b11c617da0cac5eb1e4626120c8c2870bd600d432e86750e5a193c26b84490956353c33f81730dbe0c120c4c81b0d8a10842f58301022212c4257846682ef027c4ba40c1947e261c4c2408b811609f45e5808b81160304075c62318fd03060b380c1011603ac16e8623147a1fac5d240eb8116005c3118bfc81173074060883d02ce21744a3808b10f2065c2c080eb024f10842f58aad12f103ae4a382fd10ba022c43c81970b02236c48487cb0562180c07581270d9225bc35e86ed041a06dc1c54127832e16043798d970ef61bbc35f838b041a08c466040eb8c06090a045c01701162472060c0c10c363074060c167018205dc30180eb08423adc3118191126903ae30187170c063adc075862310ad03ae00b813305fa188c43980eb174a049c4a680e71dc503ae3df88fd11aa058c0a98349071219d44fe81890d9225bc35e8775174a1a2c2be85fd0bee03ac1fe820f042605cc0f9418992ee06240ca40c1912a24cc4a3885d018210845678eb08183005c44a893301e6251c42e891d107a24243e58603018221e401a82851d66090c2be8127069233043518549032e264c36186c90d9e1af415c8d0d041906564bb81951ad9049e093894c8323215c5678ba482ef188c41b413386360ba41548af708ed049e4be876a81e7247406280cd125211e450b4055833612fa00bc055002a005c5f740e9890e3c7a00bc055002a06ec4a4851f01e621f400b884102661c5a00bc01500aa005c074892d01e621f447f8899037625144a480e517f6360c49f854f11e503ce02a80150a3e252438b8055002a06ec4a280f3108203a4496894911be244400b8cb70dd21bac4c0814f030e15c439281271132156c0fe88f2824f1bdc3678017019a049c2ad83eb076103ce02a80150a3e252438b8055002a252417480e9125a06ec4a280e502ee22645fd8d8301e505de02a8017002a064413b88b31a622182074c055002a06ec4a2801702ee21f40748cb5108104ce0538055002a251446f89110fa6005c65b8133140103a60bb80e900aa00544a484831ced03a602a801510fa25240dd889901d218b44a540e99b3225bc376801711ee032c02a8015128a237c48887d301d105de02a8015037625144a48b0502ed06ee00a80551efa2522097c0a115e501560ac805480ff0a14143887e80ab01fc0dd8054824f177c21841218ab220ea03fc61f00ab01fc02a8c1080ff01fc22580e5024e2fcc6b280a711aa23f43df812f1de60484375896912e626045608bb9030e174469c86d4824335943df88fd11aa005c1c5815304aa0764660896f0e322ee42e8812115b504be3108280824f01fc311862710f2206c4a087cb11b62424053851f002a049c375896913022b045d0818708421b540ca86c503ed049e46d8017071625340a9825510ba049c4b78ba10cc103a668c81d880ff03a4609807e81d301fc09780e904fa005c311862104ca10842f581671a1e099c498426585a638dc1bb831b0612255c61f40e9825e01fc00b829301d220243c7880d100603343108819196e1ba437586cf13020acc2b88187029e06b43928b7e81d30a4c03f82650c4208dc00b816703221f0449880e904ee3e9214ac57715950a4e097807f04ca2fa4310823703a2005c0b389311db60a4c1c586e90d9e156c4748cf3090e11cc06282b30352184a149c9310aa224ba147c377058509f63118bc8832317ac0c8412f825e09945e1412f80fe09f400b812f02ce188c66686211262096c2be838b130638c2097c62302ce04ba0c8c443032109de12d857d07161ba437586cf1302374c13b427d80fe09f418d842102ce18841328ccd12622b3c447427d80fe09940b38a7884cb188c03fc07f04ca251a133c57d1a822f7a132c0171036)) (q (ReplayFast.packedGroup 6 0x6e0be801b154a0c04305856302e602245da418982fa006c1ab8a3107ca2a94305808702e22f820a9c3a508b904ce14285eb15961a3c3b7877b0db2145c09a81ba8223075450a40eb85be036c53040b18c5a186c05840e98616085418740c98c36018a058c5a9119502666c78df9118a188405887e3013203a46ff85a910ce03ac0648cf881d70cbc5e740c99bfe37e44628621016203a42d48867013203242f080bf0f520802064c8b511721e9c7018d8f1bfe37e4462862101621f8c064888101d222f405288bf0b52219c6b780eb12ba0ecc2c940eb916e178c1748f5e81d337e4462862101621f8c0648f2f110202646ff8d8f1c0603a443380eb113609dc1ab88bf08fa378c3b88829022202ec4038b1b08fe1dba088c47d13b60ecc64140eb93da1884058831903420aa42f083191e5e22043f187a903b22a6c55489b9067e11c407888be81d323147018df91b1e37fc064862101621f8c79780e911360264462862102a61caa074c881050a179413b8357117e11f423a84c6819337e4462862101621f8c6c78bcf118a37e46ff80990c4202c467d88670b5203ac4628e031bf2363c6ff809901d233ec43386210b523d0444d80b11cee219c41481930fc61ea408880c90019044614380350bca1e9c45c88b508120a6c25e84cd09821b0c4b7868d0db226f43ba8111117d03a604c8cfb10ce23146fc86211bfe16a47a080b11b1e380c3f180e901d7178423e849301d622da088cc7302fa346c0b28cd9156103ae4f68f6915f6230c2a9882881d333ec433889b050e1e9c45c88b501d2024c060829d099a1b0c4b786d9137a1dd4451818881d333ec43380e9009e27b42988c6109c2116a074c89b050e27b422d84bd09c213c42048c61030a07e42c38220814b17642f284fd088603c43b2835f06ba0594390867512e62c340528a7e813302640748880813303ac6fc88c50c4202c43f180991b1e04441f98bce822303ac6fc88c50c4202c43f180991092363c121815b0636201a074c0eb1bf2231431080b10fc602647018d8f05620444403831b026622f412888bf01d23bd44f640e98c4202c4414854d0ab2230c07488b682670c6c22580bb15ee04cc2f088290a9a116c70088c2822302c408840eb909237fc701886701d622040b1c28501f903ae4338df9118a18846ff85a91092380c07584931cee20a40c68a4504f62cda075cdf9118a18846ff8d8f1092380c45b80eb117e29143b789bd1db2152c19f88c30ab2139441440eb916e16a423e8e771ebd02c611b81628133026413288c50c56226c4248dff1bf202c4414822d10ce2b544b7877501d5090e6ff8e030bca23143108d8f1bf222f42d484c904a2219c45f82d3187e30bc0c281b7116d02c631080b10b52219c5078c3e81630394058422d931a30fa058c2dd1b222bec4f64099918a226c6ff8e030bca18846c78df91102090c14683570fc609dc45f822d0162219c2d4847d0132131a116cd8f1bfe226c46286211bf2090c3f188811e5e2124701822d04ce22f2116c7a7116a056c116426791363cbc1334265918a18ac44d88490c4237fc6c78e030f4e22d419b833b046e04743f1826511023cbc058822d04ce22f2116c357051a17942648b750ede1dd436786d9137a1c641aa835315a20c0417f80f50c162cb475484af03da194411686ae8163363c6ff82370fc609dc45f888106ae23143108f2f1c0617944148771117a13245ba876f0d9e26f4058854107c909de67e888084cf22041ab8849148a391c3b788bf0d9e26f423e8c4316590996462862b066e21246ff8d8f1c060b4c13388bd147a22dc5228d9104ca22fa133c8c50c560cdc16988491bfe380c2f28d8f0992094413388bf0eea30bc38c88b715ce369c0db4267918a18ac07542658ede26f476c833f0a96230c3558f5e84a3363c1de8dfe846f08dc4e588bc84873cbc03142379af622dc12182370aaa37e211bc8b70732230412885231192132407b848b117e110c22687190eea08dc2bb8dfa84a30bac0318c07080e3cba121c093016a201c4f68b3511822ba438c877504862324611860300c617546038f2f118607247744243846e2f5c2bb8dfc846f2ac475c85f70bfa17ac267889b1c4a201a119c5e70ae617d20fec97313022da20fbc4fd08d504fe1ad8301027e18320ddc26304aa1a6a0dbc58114b1067e14389928323005449080170ff5032643380bd066a232404987a7117222d405b823b0fc6226c54386c312de1b644de877501922dd4451876707f60622064c11d150e25bc3ba8035089622e445a8b7511461d9c1fd8705095203220c4c0350bca0a1c0be8c7309821c240b2865c82fb0d6417f82330c15058e031803510cd054e01a85b71b1e37e4031811182b61f8a07fc015178a2172076c4971c9503ae464884919d6226a065c0cb1c6e003406580bb02fa0ab2065c0eb05a60b3c41e80cb0176116c2468f4a81d70b4c49982d10fee07340b388c6819713c427083f10a62283400682d31c6d02ae1a4825107150246055861b0117022c07580aa811701fc04580ab05ba039457d8167012202aa045c0ed00fe3ca4055407f8222022c10280ff02c6108403f8191031208dc1a08c110bd6032c0a981670146025407388d511fa1efc49189310ed606ec36886cf05fe25a44c086e9053615c468c88308323) (q (ReplayFast.packedGroup 6 0x1ba081c103022216e449c4103819e2244031893b05e2172c49283bd0469033e0238875050a1324031893b017a2db45b58817019e08d45ba83bd0ede249436c86d108120bc42458101018a28c4455831504ce04b2067c4c9022224e44c082770bfa22ac2be8ab480c7011c43a81111272240446b87c31186040c4488063127a132453a8b6d102e2dac057810d12de1b4c4bb80cf0dd6260429c8b4c819f044449c804710ea00d448088d70f8605a40ab8d19019e19641a0808d04290436376877502ae097c0864063808e21d401a851f0276018a081c04710ea00d428f80631276047c0bd893b05be112c05e820111d6127c08180db15b9080646184c902f624ec16f80bd02c2041c40b848b124a110c4ac84c9022224e405e87c504ee17f4455857d04f505ee0238875006a147c0318111127208040bd427b9d6a216213bc4c9147d071e0e382c284cf04240238875032e0aec14c885910722a3c55a833f121622aa116c345068637b451f420185b61f1401d8266817b02f449d41fd80aa1c0a0ecc48916b1030e4758111141102f605e891903b207f424f80c3008227c456e40c39232011c43a80350a3e032449e84c90126030c4558287147e1dec4d38200818720e40238875006a147c064893d1232132404981111272030c55388590afa06345c585fc8187011c0614201808e0a7443a41fd808e21d401a851f019224f4264809303fa173c2e68b1e83fb13244758111127210bc0fe873b0a4a13dc1db8da3153e24920ecc0bd12321fcc0238017118618bc49e8d6510e906561778c2e819318bc064415182a237ac41c415182223b2205ec93b017a22ac0a888c3002a24fc08f8093008e21d40ec80b7102e133c0604151927602f44558093022224e402388750c5e065449e40bd82a2224402382010fe6059c461822d062a02f2116cb6112760b641b18ad9047d0546023887502a22164116893d022224e42be82010fe6024c4ba8167127625bc4618775156208d6312893e845b08043f98c89127508060a888590126044449c804710ea02dc40b8235112224ec100822d1279080628e8200845b011c43a8891050a147c01a861b045a1c6a11acb61016e205c04981110a3e011c43a87c504ee20e416d823484ef011c43a811112720634151896f0eea080449e893b0c5e0a4a11ac035037a0a3c38d8a8106c628dc06b8a2b062d08b642c804710ea205c08889390c5e24f41008c7d0ef5054649d8aa7102e011c43a8035017a08b449e84cf16c2024c0888939008e21d42bb85fd0ef6269c1518975057608d2088c111054a230a086c571030e053c6d640479276011c4618015127e09dc02388c3021a059c0b08cc50fe5043649d810d1396054213bc623125d097646181d982ce1fca0a8c04711861fcc22f80471186005449f8623127504ee30d893a821b043449d80471186005449f811f8c3624f2086c919021a24ec02388c3002a24fc00b87f304f6224445583410bd617dc08f877b12721bbc13b8cb710710436086893d023e15dc49c411f808e230c088c93b002a0442086c93b008e042e46180150c3624fa07ac5f113ad011e02382e51275011e07a8047054a24e409d832510b20ca449e8327102e0c44455827b11220d5c085892f04020dc476c410b84f6224409d831111560d5c08580470bbe0c9442c8329127a0a9449c857d051a0c9c40b811f123202e4248810c823f177c2f5828d09a6233a086c101018a2ac44b5876e821704ec3f98327102e0abc0ad892e808f011c07ac93f0c4a24ea023c13b064a2164194893d054a24e418888ab0bd609ec448828d064e205c48088d70f863e841ab804704021dbc36c89bd02a22a940be83010c1607b4087841b0bd608043b786d90602043c4de860b01ea05443bc877b0d7e133c2be85bd02be047c6d282b303b1011e48088d70f860d5c2be85eb051a2ac456682430ede1dec3bc810b021a043c36c89bd0d7e141c55280f502fa1cc4399873703da196c3928679008e135412e842d0567100400f8212855f18ec49d42a58c7224ea14fc4c9036d0a4e0b088c284f724ec169827b027704ec154427b84f609f6497863b0c460a7a13dc51f04fa246413d8311064e0ca419288ab102e24f442c85eb099618e449c82010eea1c64625829311d6056c3f9848b12062492149c49f090e313c3f9427d8f8a09f41498c4b08fa0f9a14fc93f002a230a149c49715dd09f641c82d304f90a0651e88ea84fb28f4616427b9186005449f8617002a24fc00b87f302f609de5108621141223aa133c37f1f21099616d81bd1a523dca121c301134617da11ac8390df22242116c62f0c5a032210acab511550446310893e81df17945ba83830edd025e2fc86b30bed02562ab809880ef0254619405f8132231a01cc68b012e053c3814013819a029c14280350e2a1c74367871f134e199476982b916920a7c0778139046a266c00980770072017c1d686a5022108062678d6a83b317c41808aa5021604345e041d583aa18e40ec41f9883e3b620ecc1d91235072e76c81cb0f0107660ec82f11479076631789430c4a251424b83871b1e076469d889312a6206426789db017221dc7708285081107664a183871b1e18944a284971be63b643c0898103b2254c40c41d992862f5c4a241d597f206ee31c891a82830ae415a814101a9) (ReplayFast.packedGroup 6 0x2bc1248933008a24dc31081cd04ce21cc45485eb130a25bc3ba82ae815f24cc12487f1047e011449b862112620ac445482f304ce21cc14381cd006a17ac3f888fd11aa1efc4e485e3122e122c24f892311d20eb42218d45088602bc04e8287006a17ac2b8814f030e195c4b8867f08d208f434481730dbe330c06942af839a1a3c49842a59f1e0a06140829990e60a0e1338932850324cc12f82990506223c16f828085330a0c42b8293126224cc3f8888f039a155c2a4883702aa09244608b11150203f414388a885070a0c149c9330b6e097a141c285039a215c498857d05061fc4499899312de1dd455889370aae024431288c0850724cc1418c01106d0a0e17989310503178c24f87ea84fb0bb4593427b85d62be2133c76302f609ec41b82670fe22884519427b8aa2097e6c78ba504bd099e7b0854904ce24dc135c0151b1d099e7b08625118208540b7425f802a24da124c015126e08560e88090837b078c006408181023dca041c1c51add01f617681bd15b2033c0348a6b00fa020c5aa41f78a9207820eacfb7102907360e68932806f00dc024866d0cd1038e07183c2839b1c5c00a8bc6839336440afc1d105de0bcc46287f5002a02444a240c38392125c249848f0fea23b417780c51b22249c066889314d222b41c38e031bfe057c0e688770186072e0aa82c682bf24c46c889271032057c0ec41c985de178a0afc15f09262fe473b87f5019a224a0afc4fd0baa179447683ad039226f474e86090b3e057a0e4c76f17ad05f670a86e281870eb46c78dff09fa175470185e5118a056c14382510cbe030c3b78a3f0bee13340e481f70e4e26b436f8783027e05f4304859f0395072640c83ad0baa241446c80c5019a224c16c81d50f121e1436f86a1027a0cfc1ac82c1039206a42cf854483ab13f42ea8e9d0c12167c0e440c39c06094448d8dff1b1e13f41d685d50bca1c7c4de81f70c1a030c062833f03aa0b1444941d59bfe175470185e5118a2eec17782d90bc220ec44981af019a0a1415c8df70da1072e26084cd02ca334a0e4c8d9120a1c9448d80c5120a1f1c09b867502ca1fd417884971b91057e26784fd03962f5c32f813902be1de4669873f195105464a081d50fe9002e00583e6823f002c7a6410d80160852077c00b1175039e0058a2a819f002c16440c980160722037c00b155d01a6005836880cf002c1b74061801609aa018c00b06c900be005806e805b134c2fe402b90b60cac1728c99055100864408e9111250036006800b805e097c124800b0042153c39a40218042039c064806104be03bc22087cd006200ac24f83d08043002c01080cf0e690086005825f0f9a0434177862f0ec21d7c0a8874b01de03243b1802d00d2019c03087ab0f66008408f8a3d0ea202944f7410d84be03bc0e8800b019204343b1402f84be03bc0e8800b01921d8c0348031005e04ec2b485b302a2043212fc00b0e82155c3e6800b1422378431080150e9509762ac8734849303bc3e442238a7a088a123c53d0e5d011e61c8046847f091c0234235872e011a10ac58b008d080623d804683c72d7c02341e195ea011a0ecc249008d072655e80468387070c02341bf837e011a0e3c1c9008d07161d98046834716ac023417b8a5e011a0aac1c5008d04ee2a380468223169c023410b8a5a011a081c53d0771033e2aa87c901de033a073c00b01ce042c3ca80c90ec6040c086c9ed02221e343e682f3001627b400a874b0f9200b40348061005e00ac3d587b3004227240f181e10c361d64141818503461f443ce8aab02190446005801501221d2a081c00b01921d8c07387cd005a0184018802b0f561ecc01081110f7a04ec3d783cf0926127c3ac875f02a21f54052810282a318943e6413b8f9a039c1f486250f9201a4018802f0b66153c2a387c482230324073811f02221eba08fc7cd00c200c40158487079d044607385550f9103263e680c90c761ea2064c00b01921f32085c0e70aae1f22081c62f0fa1039e3e6800b0b6e03bc3ca85590f5e10e4073849f09261d7c3ac80171bc103be00580ef020627b400a87d4820718843e640ef8f9a00bc01582ef13cd039e018802b07a1033e2ac8794818713f407a402d805a030c3d4402d8f9a00b4005875f02ce1f04064c0150c461d2a016c7a1005e00b46bb87cc81871e84017802d18ce1f32023c93b008e09f205ec04103b1011e02380c880c717c40c4401b8be2006a023c0470fe6030c6e8893a808f1854067891900c612f40238875006a040c05e893d1276189449f8b750ede1de438f873f02ca0554073810b0776054449284fd03ee03bc014410b80c612f40888939076e23ac450838509ee34f4492410380c612f40238875127618bc312893d127e03045ba88ab0ef6269c4ba889105b20d8c0ad8817062a051411f40cf808e21d400b8d65118624f4317893a817b011c43a809f014e02f2064c1111d9502f648c84f3102d018e0888ecb019224f403187f3008e21d449d80cf0c4a24fc05e81111272359475689190bca235c3e182ef0aee17dc14085e50ede26f468d87790e7e0e1426684c102ca05546d240cf80c60972064c93b0c5e042a031c93b017a018c53e891880c7011c43a893b00c624f401a851f0191018e49d806305e202f406788910206127c3e28fa902020da406b8b61038e))))) (q (q (q (ReplayFast.packedGroup 6 0x2622152c4cf08110a46083803d01910a3e47982b3052222cc712881f051e0a92159c78711e50abe123845a852318ac4a585810bd617dc3ba8291054b272c49042918b020e64148818513c90a4614784ad103d0a3e3c38399048218ac265894b0b0217f43ba87190bc611342458ae0809b0be4026882883fb0e8c37a80b0800b00140fe4097800a025a116c0050459029600280a4802700140094039800a00e2141c0050d31093600289708477001428b40a9800a02a2110c00514c901ce0028072838b00142ca416b800a05aa0d8c0050d3506760028e6c830700146df4173800a35a20b7c0051b5904f6002813c82a700146584129800a2752092c00507c503e6002864c81c3001432b40cd800a1c92065c0050ce902c6002870280ff001432c406d800a1a0202ecee51239016e31780b080b3016c06f80b500b601644f6832f1dea231a02dc0b500b2005c00a87fb00b61fe430d87f680b7016c05a80170ebe08ec3f081a1065e01740368c3f0fed01b63ec85eb0ade01b46eb86d080db1f7c146834115a205ea02ec0171dea1fda02dc0b5002e1d7c11d87e1065e016c03687f900ba09d43fa824d044e0a543ef405d80ba01fa036c1a100da1a0a03fc017016a1fda02ec0b5002e1d7c0d080150ff60cbc61f805d0c361fe202ec01704761f843ef8341002a1fec0c18221025208ec3f085eb0fbe0a343ec8125009e05ec298828307e2110c25d85130fdd016e05a80170ebe06841978b8280b31f6c00b8848800b2424148890d00b223d400284c9198e1cec4c08b4500b6016447a8291121a06c40b787e880b701fc435805911ea0b94175828e80b3032c470805900b601740ce88f90fd2106420b8909052203e423580cd110e01fc005886a80bb032c484807f10d602e424b89da80b7242403f886b00b61dc4417405b819605ca02cc0cb11c21554482890900fe21ac1ef83dd07aa017402d805902a6038423e8c4b0c42221c2ec891082a724242eb86211221032e484807f10d6032c6bd87e88197054c47c80cb12120a4420c8417038a221c06680f908d50716484849300fe312c435415381ca2424249807f10d62574417854d121201fc4358493185e07146d540cb9212124c03f886b000a0f7c1ee83d500ba016c02c82af01c20a9445c8161101a02ec065868d110e13842ee8152855f01fc43585df1896221a152c90900fe21ac1728c2e800b0a44484821f039a22e400289108533071420642938a960432148c90901822292147c8b9002e1fa20a9c10b02a5018e2ec8062845708ac18342838bba0a42121c5eb048504fe2f8813e81e3177c078428185da317a07ac5d901e902f616b80bc828718cc0a1427d8a3e1912133c51f0c7d097e28f86488493147c28c404589020112123c4e90089091631e8044848318dc022423d893a011210fc63b008907562478044839b188c02241cb8c6a01120a1c61d0c62050a0b9c55911c105360e28de280ff05340b9807f120906762ac882e83131264022407f995601fc48680c58c3618bc316814280ff07442f980c505e60bbc16e87e91172005403f8910818b062401a819d0fd217cc06281b111e9031620c84171b2223e407c846b018a03340e5888681f3053402289ad0f0603e40b389110c4a22e20d8c14d008a17cc00b84c91172331c3128739122226f407c419d806a05be0b785e2831306242a489048313242431b81738c7218840a1416f8832105c20a84970916127447a88f9008a132422184fe829b2424311863b1222005445c414784fe09f20a1c133002a00d438d804502ce1fea099c8c702130264060c00d0a9205ea057c1391b8501167b0804502dd01c624b82df020d019e2f5841c808b24cc0338603008a2c42033c293126e019c40a81cd00e222a42f58931015e21cc1438b3d122e03043bd89a7130a027c2e987f0818335d40e640af85020114460876305c20c9460a40719266099c439804511820a041898067102a09c40e688d50f7e0bbc31c838d12622c4419f8363006217944478071174e245c0578093013e1fc424b8c5e815f179401a89750f721b0c4b789bd0eea183430584c50bee050c0d84067850204740ea8281008a2304195806710e60b845614067839a019c36c876f018225b2033c281008a230413880af00ce04ca060c1cd0aee097c49940af839a02bc3f88281008a23041388093130a03044b7877512da0424099c281008a23041958271071a0bbc499410987f615bc14381cd0bd60a04195811d11fa235419f82ff0602079c2b084ab043e1c1409e804b11ee01a444740af85020114460832b023a09c40e68ac7151e21cc19f814d115217ac143806701261d8c4c2819d0d8625bc36c877505fe2e744b64067850e07342f5833f05020cac10288d50f7e02bc025806700d224dc44780d3097a04b4084814704860c04017856f0dba09044b78d510439034e14385eb006a28fc06084090ede1b3c36c89bd031102be14385eb026204ac25e8b98808b24cc022824917f21fc2022c28310e600d41c382490fe21c6c0e680af1262011448b893305e6034c0998815005a1dec4d38d8d111e0a3c123815482670a9402240d3839a2b8c057c299126609243f88035070e188438d4045849224cc02289370c4202bc122888f115224cc1338873039a092447e88d50f7e24c42bb8132815f) (ReplayFast.packedGroup 6 0x24c4938ed903a901ae3fa803b112601ac18a8421013a05443128b76813b01ac18a8421065a250c3fa803b1126023c43b811d070e36f404e821e80d70e1c10f8e030c4a25142f2808f10ee038c3fa803b11260a1408e838702be132404e84211dfa0ef42fc89270ef6122c4d38baf012601ac14080e700620e3204ec4c90bca0a143fa803511b21f1c1ab8277077a1dbc3bd87750d9e1b644de89a70e320c04156813f040e2fd415e8175013a3a4c1508ae7140a061473a88ec813b027438040e38fea00ec0af81bb02a202dc24b833f050204040e48a8f01c5023e0af8327011d074e4a087f5002e380c462821f1b7a074c38c846e83a71fd4050815f002e231410f8e03025e249c6178ae911d905e6462894102f2224c7018dbd0bca2e9a0bcc8c5007620ec0e980ad1282064c7018dbd17ae0ef43bd8927134e171c0bc41d3843e2502077cb6b112501ae176806b01dd06be0fa8012831b086c00941738fee047e30d862f0ff600543f141038da225a46c640f9820624a2065c5571d8a121c6f940ab806e01c204bc11f0025022e4a28015013101c64bc80d3098200ca036c35703f101263ae8928806f0a14152403392de1dd436186d90d9e0a142f28357147e25b451884cd0279008e2be8d1680231b1c4bc400f8116004a003c1af0219000e34581728003095c377815702d20e2c35689a715aa06340008b5d03ae009c036400182d2063412b8007045a000435e89791c92261c00140078066008c12b816702d20e2c0b0818d015608c41a780070eee1b2434589950536024c008828b05122a6426084cd0992093446888db110601c43f240078046063435e820b041a00dc2ad800f07fe15d4024866f0cd619c40e987731a2a03e42f480968003008c12b815702d20e2c0b0818d045a032c03f86bd13fa00040038773053625bc3ba8015000508b60b4825702ae008c0c6838b0d9225dc4bc801500d9000e1c581570046032c4fe8001038a0584345800300da001c0b9c0970bd20a0c0b74007819627f400383d702e629c2001c03512f217ac14384f50459000601180030002004400782a30d9225bc35e877514e21a2c11640378416083400783ff006d0abe3f78017122907560ea82ae851f239426488f0812b025431c87f4812b0ef43f782ef185e35e2045c0950c42022c147855702c22062162c0910fb1022e1678095058a022c3ec82eb1ae50b161678095042a0b5471982e91ae5025616282370fc60254414815b100e0b5605d8c64812b0b1404a42cf83420032165cc4510810b2611b87e2858b0c941728c1500190ab6146835715490626162818884df13242fa418984de21f400a89e3055a21a42438871092621bc16487dd031209bc43e801510ce179468285770c7221da164c869093e0ab2137c26f0fba188443b82ad093e0dd2137c62510ce005c10a886f055a124c137427984f2004a163c31300250b1645886390c42219c00a887c855b0ab4433801510fa188443b844f042a27ac2f142ad8c72178c43b82ef089d06de2f284c9031e06da124c96f0eea25b211dc15702d2032a0f1c14b1129052625c8149049105762a6810c8153269c377823b02ba34641a580a883bb02e417382c080c7018c4bc41bd8bce17a405840ff84120ab2009c85d058a0b3c009862503c5004e07f81bd10b6004c42e82cf04fa077466589ff1dea0b1a0eec2c502b60b3a009c01303b9078e0b388488027217400982ef0595004e42182c901fe217c42e81e3108a0b14167879705aa214c0098c2f10a9078e0f181dd90920b140ee82ca83c7217416c81e310a628f4164c1bd0592216a16aca3d10b9078e07f885f10ba189443082d9059e0ef442a81e3185e2132009c0131b4103fe2f980fe859f217410f885d109200540e68860858b1f6c16282cb904206f42ab885a8593155442642c78aae208207fc85d10be03fc70441bd837a2172162c85d05e6078c50f884c83c721742aa81bd10b5077600a821510c106f6310863910c2005442441a7907a0b846644179950e10820a5c83d1ca6052a002c57f0009052e0f1883d02f2052c72a81a710ba0b5472841a7840a0b542a588ef03ba06f465381a683c72dbc0bc883d02960b540ee414b907a05e40738e53107a0b540a54179918e02040bc87f683b705540f081bd85aa0dac03480e7166505e600a809112910206638883d1ca600ec463801512920b6c040416b99362072081c0db0379035e4208d7b1dd502f61688b51002a252406b8d7b11e61d2c2a581e280fb33d413b401b92f2006c4c2403b807602f4149807d0e6902f608682db008202f451e849f0206100a01dca0d00760a4c477810d02f2051c7c540cf93ba262c477403b94720b6c06781db007601a45a140c7848a250201cc981018e00e203dc07b02d50b060208495020d01ee03d8524857f218c6cf880280cb01942f142bb8992029c52e85cf14b62c2a147cecd001908f6583886082b300d458940fb8576248407d87fb02b2207c05d823d1196059c123894903aa116a0acc0fb0ff605640ad828e8577252407d87fb002e232c72e8b1102b6207a147c8cb043e252211ec32705c2396a07dc94905ce28844798e1f047a21842aa8945149a03ec2f1423d94420b9c147401f847a178a00ec01f003a0a8a063cd49018d0a0e1418e888573228c09442b38bd6)) (q (ReplayFast.packedGroup 6 0x15403f40e3943e202a04cc21f0132202c03289c681332efc07181d9147a200c4088c2f0c4a287c40f80990fad038e0328549103100a627c8d5b08ce04dc01440a5870e0a14010409990261e3c40480a480cb16dc032809881af060c74581bc80cb188400a80650ff6059c12040658c4216dc06b80650312038c07d40658b6e0194071c015013318e404c40658b6e37fc31080d705e60a5c1c3806481af035c31085b701c618e404c8015108235ec0c481431296263c4b786ed0eea188400a88df0fa6090445181571d1637144b1816e8007071400140e38c7218842db8099002a2e2206bc6210b6e18e404c801511320b7c032801501f6035a06cc7f9002e247a065c7f90fda13242218a35089902fe3f3801711c90166023883a801f03cc007808b017e0bac17280cb0fda016416440cb8116003c05f82e51ef6003c05f82eb05ca086407940bf81e6003c07180d9017e0644065813f01e9032e007808f040e1d64317800f0c7200ac08f80bf01c60a5c0658899112e0afc2f285550436383c44240cb8c5e003c31c802b011e081c06c80bf032203cc04581f50ec2032c2aa8118819718e404984c90aee30bc2f180cb0e321dd42ab85f50bca2102065c4c916ca032c41a411f81b2003c05f819101161fb408f821705921fe43fd8095164902fe06c80e301e6003c31280f5028a02fc10c87ec817f03cc00780171a3e02fa0a2c0f3001e04fe69f80be81eb220444580170fbd036607180f30116039405a80d9041208b4164801501f60bdc7b9813f04ca003206cc0e501b218bc30d80d70591036607180e5001e036444b8c79107e01f416481ab01ad0366072800f01ea0b2406b86210056003400780d9028a080c21085eb01e6024c0458da30aaa03fe06785e281af005406b40f5801e0e1c04781d5040e03fa071c0e30842054411340e381c603cc007808b01ea0b2410e87ed00b30164719421d81c603d4164800f01e6022c05a8e8501c603d416482330c36003c310802b043a0d0404582770ef61bbc65b85eb01e6024c6d185551af6033c4ae882c843b03cc05a8beb011503d607180f30126003c045808f0c4a18bc1038e71043a1d643a585f10ec21ca43a68a411b461dbc3a889bd09161a4407a421d811e336a10bc11f0fea075431081908407054415441d5813218e401540e381ca03cc00780bf01c6089a079c0f305ca087207fc5551af61cd2079c1d5001e03cc07f8217106503fe007808b132e003c2ac8d7b11c903ce0ea80ff01e6080c11a85591af6221211acd01028a35ec12e4203802e003c0c88173035718840b5c557005503ce07f81d5002e05ac3ef80f30fb105ae07f816b104a06ac680416b85d603fc0ea8015143e03ec310804701e6364a07fc1d5002e05ac10180e3011603fc6bd8e3281ff07540b58233002e03fc3ec87e70c42155402340ff83aa05ac17580ff002a20b42aa82ca840710d43ec82eb040505ae0fc8151084208cc158808b02c218840b54233802a003c045819105d608f40718bcc83ab022c1648f2b01c62f3a007c20b001a003c04581d5045a2f3c164422d811e2e5a113c2070019003e00780150e9603ec420854d02f507e60fc800c801f022c30d800e82d7038c401816b044e333a045c1cd0115089e1308294843b023c155421b8aee2bfa10cc059017d022e120821f0182022a10bc20911f5082e0a2800c83f7082c4a181fb1289082e4a18a1112820a5c00a8bbb0c06022c19489d8802727ec00940e981d2004a103cc150025081611a801283f3295c00940f381e6004a0fac227002501e603c801283ab3b3400941d384d2004a037c06f002501860308012839f2a0c00941c9940e004a025c04b0025069610b8012834309c4009417d840a0692027c04f0025057e10e801282a30c6400941458342004a09fc2730025048613a801281df0cac00940e7863e004a071c32f0025023e192801280db081419b402b9282246c4a1809d01ce25140458941002a00ac4498c4b00da23b424380e280db011c090402b92820b94023883b0056108407787f5011e004c0db806d11da30bc49340ef808e20ec46c87c7014a249c2f1848717d900ae17286e301de004c015808f1032056c3fa40ef808e081420940e79282189448d88c51282005c3fa8047107615646bd88ec813b25040e68941043e022a047c32505c6335a03eccad002501ae6988012808f2504002c06b118a022c10a87f502be00144e4891a800b057c035808b118a08543fa8a1f11da073404e85e3047e122c44989270886023c26488d90f8e0e64226871d0e32269c3ba8233008e21dc4bb8d090bfa25ec00240478992113438c87750bfa01f42c08421008e004a04ec06b0116057c46282150fea287c0e7408f80d6231400a8e0c80d7027404787f5070e01ac40c817910ee28840e7821881c70944493408f81c621dc04e80e5011e074c40c40e3813a03940e98819043e0e1c70180e30842344404e40e3813a029c1c38e0309920514077409d870e057c04e842101c6224c0be8877050a380c6de821f01ce056c40c80fd012d039e0dd8bf90fe9038e04e8421028a038c40c409d837607240af809d112600ec2f740e38076030c3fa409d870e37fc04e881906ae0544061c15b043d02760dd81c901860e1c04788771b7a0d5c51886d10da625a43c18e03130a) (q (ReplayFast.packedGroup 6 0x71c0c984c9002210840fa811b02d625040b0822501b20184025808482d70194075892717ce2b5a079c0f301be05ac41e807501ce251c44a84c9025e095c0c7858114e62b2c0b0877b0dde1afc1c5820d067e079c6b88171830e0c22079c0e701be06f411580e700ea037c0de8065045a20fc02c876d104a03cc26485fd050a1dbc3bd86cf0dde269c3b481691a32055c4bb8b391a9205c45d6422d80ca039c06f81bd0aae250c44988d90f8e009a115c947107a225446d87cb004f263c4b786ed0eea05a401340f390561e4c41f876d104a05141a4834b0ef6269c0b480f28453153408f4227843e251a050c0a109a60e644f441fd811e069a0bfca1d0fb105ae032816b009904be00780790fed039e0868549025d036607380d8825f04bc759411b8122048a06cc17f03fa00ba04cc1290132036408d420f816a0aaa0fdc20f009e04a2028c40f00a105f6083817d1eb607ec65341fd83fa089607381150615088e7c3894081bb02ec06e800c843b07d409f82230611086e0a4830a827f07d409f412b8ede1dec4d3801a823b15240414051823a014204cc12b013104b609680988097012c04c42198646026210bc333013108561938098816b02d404c404f809e0262107c4f10131045e08b8098822b045404c42078c06099a102c6030b6504fe30c813e8407145409f41fd86f604fa0fdc37d027d0446088813e83eb0ddc09f41f18c5204fa0ecc61d027d03e616b80f8833b055c0ce41d5870234d20e6c38f03f9053e104814e8377003c3a740438076010a00fc1cd003d06c6032840481d703ac00f4079801e01e20bdc1bb00e90016032800480eb05ec45e400392ee25bc3768d190eea1b2435e809104b62534109834b00ea000c0d8413d92ee25bc3ba86c30db21b3c1428035068217ac0088a8d12da0adc255857b0279071e477806511d902460b38015027e07340708015012204fa0e2c7cb00ca1f1a013c8a302ae009a0acc94700ca3022048cc2b0121049e46d806511b1009e7458dc5024d006e4de86d9050e00d400d4025804a009c0ac879e82ff05fc09f418d958a0ad4114823a81cf039c04c4187863602620bdc91d00ca246c00a813f0aae20cc10a87ed05e615540bd417f835e29da0bdca1f11c905b601a85eb050e323a04fc09f1329053e04781a1031904e67df8aeb019d03464638acb112901e603c80d0826305fc1544079941a31bc41e80791efe05ea094c1310131020621085eb093e27cc2218129112a127c63780808253177c4cf412782de094c094410382060f92092c2491309043e0de8aa10b860264038877f024d01c644a81bd154201c204bc099012e1082038c03701321f2c46d8071148d038e76280651e950366270809880c70a14031898481470364464407b85fe0c040f8810f00f5023603b82a301460232070c0650b6e09140d58eb28137019472a407f81263532016c02d00af1fd403287f6805b1fe42be825b0fca1e2c01c86eb0eae0e2c09c802d0ef6269c35f809b1a920234337805702c205a403f82310472079421485c080af00b43bd89a701361f943c58d49011a1c4434e87750e321afc12d80390dd60e2c09c87570afa112c02b816d00fe134c4e8823101c6114c10783f90455015e016877b0d7e096c2be807504b100b612d878b0fca00e4375838b02721d5c2be80150ae217f40c3814f005a038409284c90d3e1d4c0b680571cb215242d2403992d200e20dec18910f106d601a85d910c506ae00a88c6823320f407bc06500b102ee05d8098818720f4026c0c305d60132061c0f71066030c41480170fb204646bd882c8187030c4ec81ab02fa003a0d5c0c3172d03de061827b009a1c2c154404d85a60b9402681b51051030e0d5883d01ee20cc4e480c3105200540dac2c5027d06ae0618829002a04fc41e82eb0589030e41e8327013206ac301801f01861f620d5c625027d03de41e80f70356087c41441ab907a0054097c1cd027d03de41e8119105a03dc41480171af61f6207bc119105a20f403281ab107e003c02c857d099217f43ba871905ca0c9c04c80f70fb204bc64240f78c4a03da0d5c83d065220a400a81838c3604fa0a2c4c90bf9046608c883c820b071c3a0401f820a007c0328059093e2fb2082c13f002a019400f8a1b118903de032801f020a112c02dc02b0be607ea00fc105089604fc00a801f00b618bc11b818880f7049435a401f827e007c0a88577020a179413787790e7e1dd438c876f137a1c7c2aa84c901ee06240c18145006a005407280cf09be324c27e8fbf1d3a01ea0a2c145003d064602082050019060e00f806504fa122c50d41518a92306a00fc13f003e005417982f1036903de00a80e50592087c0a88555019e03da0a8c3bd1af63d1a082c151020a04fc2ab80151c050546082813f002a37bc09f8015032218bc0828bf9107d04160328151093e125c0824151827e00540a8826b030622f409f8557002a06465fc88288307087c0a8c5f3028b019450d827c82870bc44e440b7816e026209fc94900ca03044a240ef81de026209bc065023f152402c411980ca155402c40fb848e0262071c5d10b9a2ab414e4023850e17ac01140d780aa035a04cc81b00ca2064112809905e60bbc3eb8807042a005440f409980ca206404c8807002a207c10a87d70aaa038a079c9771a92) (ReplayFast.packedGroup 6 0x407b816303c501b6000801500be0186319805880ab082c03e402d83761082014c08f001e069a011c2d90295002e0a1800a803328340c081ce802f00243ec82ef0fed00364a380651285002e032817902f5002617682f110790006086822903e20002002c1bd03c6017451d4003816e0b02000c13301ce058400180010266001410b8009002e037403a4009842e0a5c0e881c11dea0032002c00303b200040e881bd0006001406281e2800b04cc004800103a2016412d8579037a065c001836d16a60cfc1a086c908421af410c8a908007039c0998003000a059c02b400581ce002409980010006001409381c5128e07440f1800b0032077414981c6803304cc0028127038a251c0e881e3001602d403a84c914e61dd400c81870842008c0e3804113be00a2011c4c914e61dbc36c828d0bd60d0417f81eb0b02090c3ba871907322b9c14f8d09011206640ab8650803300144a38127038a07440f18865001706f45a9828512de27d43768775099a13044518220800704cc00081d101ce000c00c81e305d2008c0058a3d0aaa059c3f3400b85d203d42aa80bf185e002a011c00103a200640f18dd10aaa22142a4823e8033000c099800901ce16dc00080190046097c05d8435030e108456789f88047000c00c80bb000207444ef80230aaa0b044774023817603b200cc003052e04cc004825b0af2039c0008075002e00643fc87f70f1605142aa89eb0ef602fc61786ef0d7e0abc68c816907162b2c065823b067e10841ce866d02e2079c0f2401980ea000c09980090af2039c00081d113be02d400c81870842008c4a3896d0aaa1dd447780410053041c04080ce804707444ef8a211c0e0a341a082b10af21554478828f0f5a23340a285eb0ede15240b486d90e3e178c17f848b019e07a40f686431ece110c1ce80288033000c00081d113be083a001c133001200040e881bd0122000c0f1801917f21f7c2aa8d950fcd0066004801900da00040e880e7037a000c0f18133012201d401682f300aa07d40fb40198002039c00481bd000601d40998091005a07440f18197003210842a48023047e225a00cc1d103c60bcc2db805501d607d400c81e080ab0bcc2aa8579112e22140a28041093e1dec08389a700fd000e0cb8133012215e41588b530d861b243678747004a14842aa800311e2251c6e887f88013000400480c103b2011a00cc21b0439002609980910012251c00080050ff215546e888f0801304cc00080e7018200140e8812f024e07140f181bd050a00d400480550ae615fc29a829b0d8625bc36786ed0eea3714066801880ab04bc0de8035000a07440f18285038a049c03084cd0982015414d896f12d21dd4451807280c304bc0de800503a2078c14285fd00c23452039c0cd0dd61b4400cc01902dd015609781bd0316066c00281d103c6133c039876f0ef61b3c4d3805512e901ce267896d1399018609781bd0316066c00281d103c617f43b7877b0d9e269c4ba816100ab04bc0de800503a2078c0e281270166021c3b583411399002609781bd000a07440f18285038a049c02b8047024213240048535053625bc3ba89a08013132401a81d103c60a142fe876f0ef61dd436789a70e32055c4bb8d49167206140c585370012195457886a50d12050406a81a90ed6077c1a480411efe06e200cc3890319000600c8001030620f2029c559038d006600085570031009e2a6809a8033060c0ec8940800300040ae80911051000600c80c30032208c06f80e7107e1f643c9882b000220f403280f70eda009c26785fd0ef602a471d8824804f006441f883d00ca1db400080f70fb2208c06f8027032e38ec41187931056000c41240278002006441e87d9107e037c71d80650eda03dc41180e7104a1b3401a879310560d04565813d12da0954131819b03161dbc3bd815704761b3c4d38bad03aa021c4ba401982b20004013801900a61fdc02b82d30aaa28f43f34053804e006400080b913320b4406f80bd025e038c24a817c809b24a403289268033048c01380df0002039c09782570b0200642108acb01a201946bd8d931125006612b858102c2063c225818704f6225446d87cb00321dec37786bf17be083419f81e702e100662c0818f04ae1a2c6ec8e8b04421bac35c87430426156429d80190399009e06f800101ce009c08d80e7037a064c2ab8127038a013421082870bd6264400886c312de133426086d90dda1dd409a8169192e0ae2026c55701ce07d471d8941009a038c2a682010216044409f8149061603a418781a5035e171421c8e6f087e080c017404d83ea039c2c080e30a9a0804088813f02920c3c0f38f050d761af44b787770de5009e0de8557024e07140138039912a0194449400181e6037c03a80010fb2052c073883f09920194026818905be03dc3b685fd0ef61bbc4d38039104e07d41618549020900e66a481690f2620ac143897902ae2ce40c58055175a09540ce400181e6037c03a80e7000206f401c80a3128e0194015855b1af623c201cc12f031e095c26485570b0229cc015805702c21dec3ba806505a2055c37786bf0d5a1c641c58213041a0cfc1188053058624a40d48af103ae0e74039400181e6037c03a80e702b2064c2648557024e071403082570b0229cc01c877b0dd61afc000838b04620832030c5570ab2)))) (q (q (ReplayFast.packedGroup 6 0x74a012c153035a1da2009c01f0246000400a80070212007c005800f0312064c00284c9002210840378557014a1022003c01f03a2000400a8c7500261fdc002815b004e001426480010bca17e43bd89a70ede1b3c00f80130fee22546cc81bd000e0092013c027037a0b3400580ef026100ae00280010bca15fc6ce4027800a004c6b287f6804b002c00083e50059004e00f81d1000200540098c74803f112c00480048027002c03c81bd1542001426480010bca0ef42ac85f91252033c3bd89a7131e225416b85c701b61084543809302010016002801f01162472002c001002a04cc10f800b000a01e40de8001002a04cc009806f112a0a140e589470bca2cf43a740138842002c0028079037a00944a3800100262a844bc896f0eea35d401f4025800200540e5813280271f2c46d800b000a01e40de8001002a04cc0f183570396251c1228edf025625b2002c001002a04cc10f80270002005409980250aae002c0098001003e0054099802f006206ec0de87f7014e0094158802b0d861c540028537143224a4022811c8057000400a8133004a1524018800b0026000401781bb037a0a1401585d90562179402380488063000400a8133048a088a017c02b0be6000400a8133048a3b7c3fb8421005e06f40538124805f00bc000801500a204ca017c001002a04cc01e801380020054099821f0026009e0008015026601440f1401380020054099821f0026000400a802f0265004e000802b0bca009c0058013001e2e9c0c4401380020054099800b107a004c02c81bc80271fdc0008015026600c40094027800200540998421004e01462ab8024807f00540638132804f00ac269803f037a02b44c282b30d8615dc2b9857f0db205b407b802703c500fe26980010be20054099800b001e04bc0618209011e078c0d0805d0bf602843b788ef0d9e1b641f282ad0352079c0e4814f02be00fc028405d8002005409985770049009e14380010be2002c1ab8103055a08bc013402b80020054015405985c201aa00fc001003e014a017c557018d009e0ba807a803f007c012c21f018d007e2ab8001003e009400a8828804b007c10f883c803f009c000802f004a007c0d58041003e002c1768a0d0a92017a029c015026500c60008177130e35d2017c0270b6e009400f8222804b000400a8025005704cc0e58226804b002c0998029037a00ac0058027000235d43b7877b134e009410f82c703c61fdc4ba8177012603ec09481fb025a012c08b8115006200bc2a480531cdd00960de86cf004a26f436c8001036a002c21086cb00c6087c0f1402b843e052a013c001002603dc0d54013848a0162004c001001200742f280130232030c41987d90aee009c0de4013803a002400080150266002c009800f01ee06f402e80731116155402e82ef11ca076c02e88e50aee00042f2859b032a00aa039c01301ee155400980f70002002c0078009002a04cc00e81bd00ba1fb417781a111ca30bc0058001122a056c07880ef1b5d01762bb80010bca0254013c0a7057614dc681401380020054099800b004e004c0de4027923a00243fb81e3003a0174013406d899217940b28b190e761e0405781ee804f00042f28285004e340c751853514b5009e29b853305750076005801d001e06f401380c51835009e09b801d9caa251c08f8001002a18cc09940098002005409980e5001204642db80271f050026000801d002a04cc004806d01ee01cc39e800b00f206f42bb80010bca1554137876f0eea26f438c807d0272178a03ec00b0342000407781b301fd01ce09b806d8002005408685490a9623bc00581330342002402c8147145e33fa00ec01d0219017e0df81ce803b152c00080150266002c02f85b700f206f40728549003a06840c8805b11dd007600e8f8480bf0164319800c80b7155406288f080a709b40e181ff0346092a005c00b0219011e0228082805724546c38d1a801715240054003907a005c00187f6804f155c00ec17f1079002e00e800b01390076070800b8016000400a805f003a250402382e5004e17cc0158a3d1f09009e00e8001002a01f200ec027003a056c02b4027804e002c000801500be019401ec215034d0076000801500be002c00e89410286016a00ec0270016000400a805f0232043413f82e300ca152c4778b6f19fd002e000801500be06f40cb801d00e600f400580570b86087a005c00b00bd00f6000801500be25040de801d00e6014c122854d128216040cb8001002a017c5eb877b0eea269c3a2809f16ba1fdc01c806d019214ec071803d087e0e544f983d280db00045eb877b134e027c3fb83bd01f1014e4a0800100e600740de8197002a017c0f18285054a091200ec1bd0002005402f806d00e601fc00e817b000203f40718da90149007603f81bd00e601b42c08197038a049c0008a450ef6269c35f805300ae229c04680fd1842067c3588289003a156432583db07f2084c108824f03e5014e0008a450ef6269c5ae80390a9a005402f8053123a02dc16b89f3052101fe0de807300da000400a805f00fe087c000801500be35940db8057143a071a03fc1bd00e601b4000801500be250403f8039048a00041de8d650fee153407c407f82c6000203ece03128101d60bd891c80e7000400a800d1c06000400a8c0500bd01b60de806d001a) (ReplayFast.packedGroup 4 0x42c0104023806a001426684c1000217942b980b11f661df41534021800e155c03a80e3000a002c0008941021e06c473783a5009e104200fc00700ea001400084f709fa0a6402640098026002409b814a8013004c0a580050012008c00dca3d00ca00040158f848027004c0a8800c80270e1c00980210a923cb2009c0050002002c0018013005206f4086854901ee07143a7842106ae02ac06984c10066006c03b876f01ad004e0ac8013001603bc00f81bd001602ec0fc401f800a000400583870326007c01081c50049007e0338014803b001403a85570011000e0868003003a05cc319803b16010076001810d003a001c3f687f700ae0b6451e8112803b000c00580ef000a000416b806f0026050c05b8026802700b4086400380260434001854900ad000e086802d0286002c003812f003a007c0018f7e803f0014000800b003d00b6003800500ea1544004402b82aa010c77f813b02160812013c20704f20e34034836b00960262009c5f3002500960558014803f050c038401d923e1fe40a18946802b002c04b4007800e004e0ae801c800f000400a800500161794264801f000e0194084800f031200d40c980131a22155c053855902ca0aec2108b19024e07140158573058e1b443c0806d1d3a13f427d8927019a009401c82d906c6)) (q (ReplayFast.packedGroup 3 0x3012005c10d1efe00340de8003128e00140008bd70ef6269c0bb87f700a6005c41e80410002014c0058018801b043400080530016003c2a681fc8007000402980070006234446d8127028618bc006854905b2001c00d88d0801b002c007818911060a1401a87e50002001c4688393072223742f286770aaa1c842a488cd12aa05344694003800600442ab800c802318bc602400d8006030403040038016004c0018055128e062400682d9000e247c51e805a80130b6451e80650055000e004854d00060024009800b00aa06f40c980110029000e25e80130012000c003800b01c6155c03a81c500aa06f400f8da90046) (q (ReplayFast.packedGroup 1 0x1f64001815b0009002e086800b0a9200e2005c10d001a06f40008053001604dc3178003000200140c9803702b1002e086854d021a0004029800b0a92) (ReplayFast.packedGroup 0 0xe0074005810d0a9a052c07b85490002014c0a581430012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296096 : (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) p2296096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h16 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h113 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3962,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,Z1931,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1227,Z2254,Z3412⟩,⟨⟨(R Z595 u80 80),Z4122,(R Z595 u80 80),(R Z595 u80 80)⟩,(R Z1470 u30 30),Z2392,Z3663⟩,⟨(R u113 (R u65 Z853 65) 113),Z1603,(R u50 Z2771 50),Z3882⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,Z1127,(R u101 (R u71 Z1999 71) 101),(R u128 Z3295 128)⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,(R (R Z1313 u30 30) u58 58),Z2270,Z3477⟩,⟨⟨(R u16 Z656 16),Z4139,(R u16 Z656 16),(R u16 Z656 16)⟩,Z1535,(R u16 Z2439 16),Z3718⟩,⟨Z895,(R u50 Z1732 50),Z2824,Z3906⟩⟩,⟨⟨⟨Z187,Z3998,Z187,Z187⟩,(R u71 Z1169 71),Z2061,(R u128 Z3312 128)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4072,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1388 u89 89),Z2332,Z3545⟩,⟨⟨(R u7 Z722 7),(R Z4162 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1554,(R u52 Z2601 52),Z3763⟩,⟨Z948,(R u52 Z1830 52),(R Z2883 u64 64),Z3926⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4016,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1200,Z2170,Z3335⟩,⟨⟨(R Z541 u73 73),Z4103,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1431,Z2362,Z3609⟩,⟨(R u16 Z774 16),Z1579,(R u37 Z2710 37),Z3837⟩,⟨(R Z1020 u116 116),(R u37 Z1885 37),(R u128 Z3097 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1080,(R u101 Z1936 101),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4040,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1244 57),Z2258,Z3427⟩,⟨⟨Z599,(R Z4126 u60 60),Z599,Z599⟩,(R (R Z1495 u89 89) u125 125),Z2406,Z3670⟩,⟨Z869,(R u16 Z1614 16),Z2788,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2025,(R u128 Z3299 128)⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,(R (R Z1336 u89 89) u122 122),(R u37 Z2281 37),Z3510⟩,⟨⟨Z696,(R Z4144 u60 60),Z696,Z696⟩,Z1539,(R u128 Z2469 128),Z3739⟩,⟨Z917,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2839,Z3910⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4002,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),(R u57 Z2076 57),(R u128 Z3316 128)⟩,⟨⟨Z497,Z4077,Z497,Z497⟩,(R Z1392 u123 123),Z2341,Z3568⟩,⟨⟨(R u71 Z746 71),(R Z4166 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1558,(R u52 (R u50 Z2648 50) 52),Z3787⟩,⟨Z958,Z1846,(R u57 Z2921 57),Z3932⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4022,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1210,(R Z2194 u44 44),Z3352⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,Z1435,Z2368,Z3614⟩,⟨(R u16 Z778 16),Z1584,(R u113 (R u101 Z2738 101) 113),Z3861⟩,⟨Z1025,(R u101 Z1892 101),(R u57 Z3111 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3971,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1101 u30 30),Z1957,(R Z3236 u64 64)⟩,⟨⟨Z410,Z4045,Z410,Z410⟩,(R u57 Z1251 57),Z2262,Z3443⟩,⟨⟨(R Z621 u5 5),Z4130,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1527,Z2418,Z3691⟩,⟨Z878,(R u37 (R u1 Z1672 1) 37),Z2799,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1143 7),Z2031,(R u128 Z3304 128)⟩,⟨⟨Z461,Z4063,Z461,Z461⟩,Z1341,(R u37 Z2294 37),Z3521⟩,⟨⟨(R Z704 u80 80),Z4149,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1544,(R u121 (R u113 Z2532 113) 121),Z3752⟩,⟨Z928,Z1788,Z2855,Z3918⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4007,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1184,(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1423,Z2346,Z3574⟩,⟨(R u16 Z761 16),Z1563,(R u52 Z2654 52),Z3823⟩,⟨Z970,(R Z1869 u116 116),(R u57 Z2928 57),Z3936⟩⟩,⟨⟨⟨Z334,Z4026,Z334,Z334⟩,Z1219,(R (R Z2219 u105 105) u123 123),Z3380⟩,⟨⟨Z574,Z4112,Z574,Z574⟩,Z1439,Z2373,Z3620⟩,⟨(R u1 Z814 1),Z1589,Z2755,Z3874⟩,⟨(R Z1046 u5 5),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3118 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3976,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1121,(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z446,Z4049,Z446,Z446⟩,Z1296,Z2266,Z3458⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4135,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1531,Z2430,Z3710⟩,⟨(R u50 Z883 50),(R u50 Z1726 50),Z2808,Z3902⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,(R u7 Z1149 7),Z2049,(R u128 Z3308 128)⟩,⟨⟨Z482,Z4068,Z482,Z482⟩,(R Z1365 u28 28),(R u101 Z2317 101),Z3528⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4158,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,Z1549,(R u50 Z2560 50),Z3758⟩,⟨Z940,(R Z1817 u97 97),Z2862,Z3922⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4012,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1196,(R Z2165 u105 105),Z3325⟩,⟨⟨Z526,Z4095,Z526,Z526⟩,Z1427,Z2353,Z3589⟩,⟨(R u16 Z770 16),Z1568,(R u52 (R u50 Z2663 50) 52),Z3829⟩,⟨Z1004,(R u37 Z1875 37),(R u57 Z3012 57),Z3940⟩⟩,⟨⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4031 u60 60),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,Z1223,Z2250,Z3386⟩,⟨⟨Z582,Z4116,Z582,Z582⟩,Z1445,Z2383,Z3645⟩,⟨(R u65 Z840 65),Z1594,(R u50 Z2766 50),Z3878⟩,⟨Z1056,(R u37 Z1912 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3963,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1072 u69 69),(R u101 Z1932 101),Z3211⟩,⟨⟨(R u71 Z367 71),Z4036,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1232,Z2255,Z3413⟩,⟨⟨Z596,Z4123,Z596,Z596⟩,(R Z1471 u30 30),Z2394,Z3665⟩,⟨(R u113 (R u65 Z856 65) 113),Z1604,Z2773,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3981,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1128,(R u101 (R u71 Z2000 71) 101),(R u128 Z3296 128)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2271,Z3501⟩,⟨⟨(R Z677 u30 30),Z4140,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1536,(R u16 Z2444 16),Z3719⟩,⟨Z901,Z1734,Z2829,Z3907⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3999,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1171 71),(R u57 Z2067 57),(R u128 Z3313 128)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4074,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1389 u89 89) u123 123),Z2335,Z3563⟩,⟨⟨(R u7 Z723 7),Z4163,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1555,Z2613,Z3776⟩,⟨Z950,(R u52 Z1834 52),(R u128 Z2894 128),Z3929⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4017,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1202,(R Z2191 u44 44),Z3337⟩,⟨⟨(R Z545 u73 73),Z4104,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1432,Z2365,Z3610⟩,⟨(R u16 Z775 16),Z1580,(R u37 Z2716 37),Z3840⟩,⟨(R Z1021 u116 116),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1097 u30 30),(R u101 Z1937 101),(R Z3233 u64 64)⟩,⟨⟨(R u1 Z395 1),Z4041,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1245 57),Z2259,Z3433⟩,⟨⟨Z602,(R Z4127 u60 60),Z602,Z602⟩,(R (R Z1496 u89 89) u125 125),Z2407,Z3677⟩,⟨(R u50 Z873 50),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2793,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3985,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),Z2026,(R u128 Z3301 128)⟩,⟨⟨Z458,Z4060,Z458,Z458⟩,(R (R Z1337 u89 89) u122 122),(R u37 Z2285 37),Z3512⟩,⟨⟨(R Z699 u80 80),Z4145,(R Z699 u80 80),(R Z699 u80 80)⟩,Z1540,(R Z2483 u80 80),Z3746⟩,⟨Z919,Z1765,Z2845,Z3913⟩⟩,⟨⟨⟨Z287,Z4003,Z287,Z287⟩,Z1177,Z2117,Z3317⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,(R (R Z1393 u89 89) u123 123),Z2342,Z3569⟩,⟨⟨(R u71 Z748 71),Z4167,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1559,(R u52 (R u50 Z2650 50) 52),Z3789⟩,⟨Z961,Z1851,(R u57 Z2922 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4023,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1212,(R Z2195 u44 44),Z3372⟩,⟨⟨(R u16 Z551 16),Z4109,(R u16 Z551 16),(R u16 Z551 16)⟩,Z1436,Z2370,Z3615⟩,⟨(R u16 Z779 16),Z1585,(R u101 Z2742 101),Z3866⟩,⟨Z1028,(R u101 Z1895 101),(R u57 Z3112 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1102 u30 30),Z1958,(R u128 Z3245 128)⟩,⟨⟨Z440,Z4046,Z440,Z440⟩,(R u57 Z1253 57),Z2263,Z3445⟩,⟨⟨(R Z625 u5 5),Z4131,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1528,Z2420,Z3696⟩,⟨(R u50 Z879 50),(R u37 (R u1 Z1677 1) 37),(R Z2802 u114 114),Z3899⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u7 Z1145 7),Z2033,(R u128 Z3305 128)⟩,⟨⟨Z462,Z4064,Z462,Z462⟩,(R Z1362 u28 28),Z2299,Z3522⟩,⟨⟨Z705,(R Z4150 u60 60),Z705,Z705⟩,Z1545,(R u52 (R u50 Z2553 50) 52),Z3754⟩,⟨Z932,Z1799,Z2856,Z3919⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4008,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1187,(R Z2142 u58 58),Z3322⟩,⟨⟨Z514,Z4087,Z514,Z514⟩,Z1424,Z2348,Z3575⟩,⟨(R u16 Z764 16),Z1564,(R u52 Z2657 52),Z3824⟩,⟨Z971,(R Z1870 u116 116),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3937⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4027,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1220,(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨⟨Z576,Z4113,Z576,Z576⟩,Z1440,Z2374,Z3632⟩,⟨(R u1 Z817 1),Z1590,(R u50 Z2758 50),Z3875⟩,⟨(R Z1049 u5 5),(R u37 Z1906 37),Z3158,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3977 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1123,(R u37 (R u7 Z1974 7) 37),(R u128 Z3291 128)⟩,⟨⟨Z447,Z4050,Z447,Z447⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2267,Z3469⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4136,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1532,Z2432,Z3713⟩,⟨(R u50 Z884 50),Z1727,Z2811,Z3903⟩⟩,⟨⟨⟨Z184,Z3995,Z184,Z184⟩,(R u71 Z1163 71),Z2054,(R u128 Z3309 128)⟩,⟨⟨Z485,Z4069,Z485,Z485⟩,(R Z1366 u28 28),(R (R Z2325 u105 105) u125 125),Z3530⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4159 u60 60),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,Z1550,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3759⟩,⟨Z944,Z1818,Z2863,Z3923⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4013,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1197,(R (R Z2166 u105 105) u122 122),Z3327⟩,⟨⟨Z529,(R Z4097 u60 60),Z529,Z529⟩,Z1428,Z2356,Z3591⟩,⟨(R u16 Z771 16),Z1569,(R u52 Z2666 52),Z3830⟩,⟨Z1017,(R u37 Z1876 37),(R u57 Z3013 57),Z3941⟩⟩,⟨⟨⟨(R u16 (R u7 Z343 7) 16),Z4032,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,Z1224,Z2251,Z3388⟩,⟨⟨Z587,Z4117,Z587,Z587⟩,Z1446,Z2385,Z3651⟩,⟨(R u65 Z843 65),Z1595,Z2767,Z3879⟩,⟨Z1058,(R u37 Z1913 37),(R (R Z3183 u30 30) u58 58),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3964,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1076,(R u101 Z1933 101),Z3225⟩,⟨⟨(R Z386 u80 80),Z4038,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u57 Z1239 57),Z2256,Z3424⟩,⟨⟨(R Z597 u80 80),Z4124,(R Z597 u80 80),(R Z597 u80 80)⟩,(R Z1472 u30 30),Z2401,Z3666⟩,⟨Z864,Z1605,Z2781,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,Z2011,(R u128 Z3297 128)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,Z1326,Z2276,Z3505⟩,⟨⟨Z683,Z4142,Z683,Z683⟩,Z1537,(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨(R (R Z913 u66 66) u114 114),Z1749,Z2832,Z3908⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4000,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R u128 Z3314 128)⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,(R (R Z1390 u89 89) u123 123),Z2339,Z3564⟩,⟨⟨(R u71 Z742 71),Z4164,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1556,(R Z2620 u49 49),Z3778⟩,⟨Z952,(R Z1840 u44 44),(R Z2908 u116 116),Z3930⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4018,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1205,(R Z2192 u44 44),Z3339⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,Z1433,Z2366,Z3612⟩,⟨(R u16 Z776 16),Z1581,(R Z2722 u49 49),Z3841⟩,⟨(R Z1022 u116 116),(R u101 Z1889 101),(R u57 Z3106 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3969,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1098 u30 30),(R u101 Z1940 101),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z398 1),Z4042,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1248 57),Z2260,Z3434⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,(R (R Z1498 u89 89) u125 125),Z2409,Z3689⟩,⟨Z875,(R Z1653 u80 80),Z2794,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),Z2027,(R u128 Z3302 128)⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,(R (R Z1338 u89 89) u122 122),(R u37 Z2287 37),Z3515⟩,⟨⟨(R Z701 u80 80),Z4146,(R Z701 u80 80),(R Z701 u80 80)⟩,Z1542,(R u121 (R u113 Z2525 113) 121),Z3749⟩,⟨Z922,Z1773,Z2847,Z3915⟩⟩,⟨⟨⟨Z288,Z4005,Z288,Z288⟩,Z1182,(R (R Z2138 u44 44) u58 58),Z3318⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,Z1421,Z2343,Z3570⟩,⟨(R u71 Z749 71),Z1560,(R u52 (R u50 Z2651 50) 52),Z3801⟩,⟨Z964,(R Z1865 u116 116),(R u57 Z2924 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4024,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1213,Z2205,Z3373⟩,⟨⟨(R u16 Z557 16),Z4110,(R u16 Z557 16),(R u16 Z557 16)⟩,Z1437,Z2371,Z3616⟩,⟨(R u16 Z780 16),Z1586,(R u113 (R u101 Z2745 101) 113),Z3868⟩,⟨Z1032,(R u101 Z1896 101),(R u57 Z3116 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3973,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1104,(R u37 (R u7 Z1962 7) 37),(R u128 Z3246 128)⟩,⟨⟨Z443,(R Z4047 u60 60),Z443,Z443⟩,(R u57 Z1254 57),Z2264,Z3446⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,Z1529,Z2424,Z3707⟩,⟨Z881,Z1712,(R Z2804 u114 114),Z3900⟩⟩,⟨⟨⟨Z161,Z3991,Z161,Z161⟩,(R u7 Z1146 7),Z2034,(R u128 Z3306 128)⟩,⟨⟨Z478,Z4065,Z478,Z478⟩,(R Z1363 u28 28),(R u101 Z2304 101),Z3524⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4151,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,Z1546,(R u52 (R u50 Z2554 50) 52),Z3756⟩,⟨Z935,(R Z1813 u97 97),Z2858,Z3920⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4009,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1191,(R (R Z2143 u44 44) u58 58),Z3323⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,Z1425,Z2349,Z3578⟩,⟨(R u16 Z765 16),Z1565,(R u52 (R u50 Z2659 50) 52),Z3825⟩,⟨Z973,(R u37 Z1873 37),(R u57 Z3010 57),Z3938⟩⟩,⟨⟨⟨(R u16 (R u7 Z336 7) 16),Z4029,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,Z1221,(R Z2221 u123 123),Z3384⟩,⟨⟨Z580,Z4114,Z580,Z580⟩,Z1441,Z2375,Z3635⟩,⟨(R u1 Z823 1),Z1591,Z2762,Z3876⟩,⟨Z1051,(R u37 Z1909 37),(R (R Z3179 u58 58) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1124,(R u101 (R u71 Z1988 71) 101),(R u128 Z3292 128)⟩,⟨⟨Z450,Z4051,Z450,Z450⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2268,Z3471⟩,⟨⟨Z652,(R Z4137 u60 60),Z652,Z652⟩,Z1533,Z2433,Z3715⟩,⟨Z891,(R u50 Z1729 50),Z2815,Z3904⟩⟩,⟨⟨⟨Z185,(R Z3996 u60 60),Z185,Z185⟩,(R u71 Z1165 71),Z2055,(R u128 Z3310 128)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4070,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1367,Z2329,Z3531⟩,⟨⟨(R u7 Z716 7),Z4160,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1552,Z2594,Z3760⟩,⟨Z945,Z1819,(R u52 Z2866 52),Z3924⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4014 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1198,(R (R Z2167 u105 105) u122 122),Z3328⟩,⟨⟨Z538,Z4099,Z538,Z538⟩,Z1429,Z2359,Z3593⟩,⟨(R u16 Z772 16),Z1571,Z2700,Z3833⟩,⟨(R Z1018 u116 116),(R u37 Z1879 37),(R u57 Z3014 57),Z3942⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4033,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1225,Z2252,Z3390⟩,⟨⟨Z588,Z4118,Z588,Z588⟩,Z1447,Z2388,Z3654⟩,⟨(R u113 (R u65 Z847 65) 113),Z1597,Z2768,Z3880⟩,⟨Z1060,(R u37 Z1914 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3965,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1077,(R u101 Z1934 101),Z3231⟩,⟨⟨(R u1 Z389 1),Z4039,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),Z2257,Z3425⟩,⟨⟨(R Z598 u80 80),Z4125,(R Z598 u80 80),(R Z598 u80 80)⟩,Z1473,Z2404,Z3668⟩,⟨Z866,Z1606,Z2783,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),Z2022,(R u128 Z3298 128)⟩,⟨⟨Z456,Z4057,Z456,Z456⟩,(R Z1335 u89 89),(R u37 Z2278 37),Z3506⟩,⟨⟨Z688,Z4143,Z688,Z688⟩,Z1538,(R u128 Z2467 128),Z3724⟩,⟨(R (R Z915 u66 66) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2837,Z3909⟩⟩,⟨⟨⟨Z264,Z4001,Z264,Z264⟩,(R u71 Z1174 71),(R u57 Z2074 57),(R u128 Z3315 128)⟩,⟨⟨Z496,(R Z4076 u60 60),Z496,Z496⟩,(R (R Z1391 u89 89) u123 123),Z2340,Z3566⟩,⟨⟨(R u71 Z745 71),(R Z4165 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1557,(R (R Z2645 u116 116) u123 123),Z3780⟩,⟨Z954,Z1845,(R u57 Z2919 57),Z3931⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4019,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1209,(R Z2193 u44 44),Z3351⟩,⟨⟨(R u16 Z547 16),Z4106,(R u16 Z547 16),(R u16 Z547 16)⟩,Z1434,Z2367,Z3613⟩,⟨(R u16 Z777 16),Z1582,(R u101 Z2736 101),Z3854⟩,⟨Z1023,(R u101 Z1891 101),(R u57 Z3110 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3970,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1100 u30 30),(R u101 Z1941 101),(R Z3235 u64 64)⟩,⟨⟨(R u1 Z402 1),Z4043,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1250 57),Z2261,Z3439⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,(R (R Z1499 u89 89) u125 125),Z2414,Z3690⟩,⟨(R u50 Z877 50),(R u37 (R u1 Z1666 1) 37),Z2795,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),Z2028,(R u128 Z3303 128)⟩,⟨⟨Z460,(R Z4062 u60 60),Z460,Z460⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2291 37),Z3519⟩,⟨⟨(R Z702 u80 80),Z4148,(R Z702 u80 80),(R Z702 u80 80)⟩,Z1543,(R u121 (R u113 Z2529 113) 121),Z3750⟩,⟨Z926,Z1787,Z2850,Z3916⟩⟩,⟨⟨⟨Z293,Z4006,Z293,Z293⟩,Z1183,(R (R Z2140 u44 44) u58 58),Z3319⟩,⟨⟨Z509,Z4082,Z509,Z509⟩,Z1422,Z2345,Z3572⟩,⟨(R u71 Z751 71),Z1562,(R u52 Z2653 52),Z3820⟩,⟨Z966,(R Z1868 u116 116),(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4025,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1215,(R (R Z2217 u105 105) u123 123),Z3375⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4111 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1438,Z2372,Z3619⟩,⟨Z811,Z1588,Z2753,Z3873⟩,⟨Z1041,(R u101 Z1901 101),(R u57 Z3117 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3975,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1111,(R u37 (R u7 Z1971 7) 37),(R u128 Z3247 128)⟩,⟨⟨Z444,Z4048,Z444,Z444⟩,Z1288,Z2265,Z3449⟩,⟨⟨Z635,Z4133,Z635,Z635⟩,Z1530,Z2427,Z3708⟩,⟨(R u50 Z882 50),Z1723,Z2806,Z3901⟩⟩,⟨⟨⟨Z163,Z3992,Z163,Z163⟩,(R u7 Z1148 7),Z2048,(R u128 Z3307 128)⟩,⟨⟨Z479,Z4067,Z479,Z479⟩,(R Z1364 u28 28),(R u101 Z2311 101),Z3527⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4152,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,Z1548,(R u52 (R u50 Z2557 50) 52),Z3757⟩,⟨Z938,(R Z1814 u97 97),Z2859,Z3921⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4010,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1193,(R (R Z2164 u105 105) u122 122),Z3324⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,Z1426,Z2351,Z3579⟩,⟨(R u16 Z768 16),Z1566,(R u52 (R u50 Z2660 50) 52),Z3827⟩,⟨(R Z991 u28 28),(R u37 Z1874 37),(R u57 Z3011 57),Z3939⟩⟩,⟨⟨⟨(R u16 (R u7 Z339 7) 16),Z4030,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,Z1222,(R (R Z2222 u105 105) u123 123),Z3385⟩,⟨⟨Z581,Z4115,Z581,Z581⟩,Z1442,Z2382,Z3644⟩,⟨(R Z833 u49 49),Z1592,(R u50 Z2764 50),Z3877⟩,⟨Z1054,(R u37 Z1910 37),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3979,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1126,(R u101 (R u71 Z1997 71) 101),(R u128 Z3293 128)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R (R Z1312 u28 28) u58 58),Z2269,Z3472⟩,⟨⟨(R u16 Z654 16),Z4138,(R u16 Z654 16),(R u16 Z654 16)⟩,Z1534,Z2435,Z3716⟩,⟨Z892,Z1730,Z2817,Z3905⟩⟩,⟨⟨⟨Z186,Z3997,Z186,Z186⟩,(R u71 Z1167 71),Z2056,(R u128 Z3311 128)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4071,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1384,Z2330,Z3534⟩,⟨⟨(R u7 Z720 7),Z4161,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1553,(R u52 Z2599 52),Z3762⟩,⟨Z947,(R u52 Z1824 52),Z2869,Z3925⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4015,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1199,(R (R Z2168 u105 105) u122 122),Z3333⟩,⟨⟨(R Z540 u73 73),Z4101,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1430,Z2361,Z3596⟩,⟨(R u16 Z773 16),Z1572,(R u37 Z2703 37),Z3835⟩,⟨(R Z1019 u116 116),(R u37 Z1880 37),(R u57 Z3015 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4034,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1226,Z2253,Z3401⟩,⟨⟨(R Z593 u80 80),Z4119,(R Z593 u80 80),(R Z593 u80 80)⟩,(R Z1469 u30 30),Z2389,Z3661⟩,⟨(R u65 Z849 65),Z1598,(R u50 Z2770 50),Z3881⟩,⟨Z1064,(R u37 Z1915 37),(R u128 Z3200 128),Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296096 ok2296096)
