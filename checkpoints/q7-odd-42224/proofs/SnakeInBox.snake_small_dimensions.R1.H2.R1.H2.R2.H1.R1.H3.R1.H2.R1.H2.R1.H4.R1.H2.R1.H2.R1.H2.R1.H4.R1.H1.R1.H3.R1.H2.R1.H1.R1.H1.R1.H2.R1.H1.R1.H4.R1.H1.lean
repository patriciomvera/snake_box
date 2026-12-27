import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (lf 155653) (lf 4362477615) (lf 6510272597) (lf 3162411)) (node (lf 5570207763) (lf 864792845495992472) (lf 123710025195735) (lf 3318163)) (node (lf 120409073885339) (lf 140200686117047) (lf 7449960495) (lf 1376296)) (node (lf 106113677893777) (lf 181426532859980) (lf 141304358772929) (lf 106113677893777))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 8255168603) (lf 3359031)) (node (lf 46732801122309) (lf 106115557187757) (lf 123710025212113) (lf 3359083)) (node (lf 121508719730843) (lf 175926223028272) (lf 1007735) (lf 105565599039546)) (node (lf 3557072901) (lf 15906513101) (lf 3482023) (lf 3557072901))) (node (node (lf 42334217805837) (lf 169328347856916) (lf 68725987057749) (lf 3473729)) (node (lf 10256632915856673923090) (lf 139100905971885) (lf 196820501119046) (lf 3375485)) (node (lf 6375596055) (lf 1613893) (lf 8389615675) (lf 6375596055)) (node (lf 127555698237576) (lf 123709085556881) (lf 3293455) (lf 127555698237576))) (node (node (lf 2214731789) (lf 11437512784544503480342) (lf 123709890928797) (lf 3342667)) (node (lf 84122774184073) (lf 69823350956063) (lf 1024109) (lf 98966247473176)) (node (lf 53328528777241) (lf 40136939708425) (lf 1153060608667254972) (lf 53328528777241)) (node (lf 3288719399) (lf 120960574849172) (lf 3326235) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 35737416605713) (lf 6510272537) (lf 3326251)) (node (lf 15944596496403) (lf 1531963) (lf 140202833862815) (lf 3514795)) (node (lf 1286173) (lf 105015911309471) (lf 8523735087) (lf 102266124582956)) (node (lf 123708011454617) (lf 5436448837) (lf 141304157438144) (lf 123708011454617))) (node (node (lf 9740205143287027277828) (lf 797232803100295312) (lf 104576584825608357357961242) (lf 3506487)) (node (lf 117110136316053) (lf 103916399665309) (lf 1013431976714698912) (lf 3441009)) (node (lf 8117414157133615939732) (lf 175926222913568) (lf 1007667) (lf 1572928)) (node (lf 3691372583) (lf 15906611405) (lf 3178761) (lf 3691372583))) (node (node (lf 112711552966797) (lf 103366442524820) (lf 68725987057693) (lf 3178821)) (node (lf 118209782161559) (lf 9298023808194401632412) (lf 1908936) (lf 3473789)) (node (lf 14966595743) (lf 5704884293) (lf 8255135803) (lf 14966595743)) (node (lf 1342130966965370923) (lf 6107603027) (lf 3358995) (lf 1342130966965370923))) (node (node (lf 3288604689) (lf 12349530262) (lf 139103053717709) (lf 3244369)) (node (lf 720660063086346376) (lf 69823216705583) (lf 8389500973) (lf 1245208)) (node (lf 35736342700049) (lf 12101424440460528091144) (lf 14093884496544902529086) (lf 35736342700049)) (node (lf 4228243499) (lf 1761367) (lf 3178785) (lf 4228243499)))) (node (node (node (lf 4630618117) (lf 4362477609) (lf 5704851481) (lf 3522861)) (node (lf 46731190509587) (lf 105016045559963) (lf 1144036915530088606) (lf 3424613)) (node (lf 10478164982626875818004) (lf 140200551833775) (lf 7449747505) (lf 105565196386356)) (node (lf 29140078370853) (lf 6241755205) (lf 3227907) (lf 29140078370853))) (node (node (lf 110512261177481) (lf 3691421747) (lf 122060556427418) (lf 3440955)) (node (lf 1237015) (lf 139100906021021) (lf 1153045214430625952) (lf 3359091)) (node (lf 2214846491) (lf 141300197744817) (lf 8523800663) (lf 1753174)) (node (lf 1333091880732508196) (lf 6510223437) (lf 3178765) (lf 1333091880732508196))) (node (node (lf 385041) (lf 12617949332) (lf 105180088500219139439820828) (lf 3260743)) (node (lf 117659959279767) (lf 35738356244535) (lf 7449960491) (lf 3383707)) (node (lf 12819095703) (lf 13691846853) (lf 208915598884956) (lf 12819095703)) (node (lf 11068532859376786292748) (lf 1744981) (lf 3211543) (lf 11068532859376786292748))) (node (node (lf 11879456905) (lf 101717107974297) (lf 1826911) (lf 3359063)) (node (lf 1269787) (lf 96111964126363120197550110) (lf 7315497005) (lf 1277980)) (node (lf 87046200935750735069642768) (lf 114912455614601) (lf 115457101795695841518534718) (lf 87046200935750735069642768)) (node (lf 7449600047) (lf 5839052823) (lf 3211559) (lf 7449600047)))) (node (node (node (lf 1122313) (lf 97318524526761) (lf 1794139) (lf 3424565)) (node (lf 29138736029701) (lf 104466222637210) (lf 6510338081) (lf 3408231)) (node (lf 88521223397525) (lf 9371810785588483047582) (lf 1657385143260282928) (lf 105565330604086)) (node (lf 2751766533) (lf 6241755149) (lf 3326211) (lf 2751766533))) (node (node (lf 15944059559941) (lf 3691405331) (lf 53332555816989) (lf 3350935)) (node (lf 47830836387863) (lf 106115557073053) (lf 23891312676) (lf 3252619)) (node (lf 2080595991) (lf 9445602264933595545760) (lf 7986667575) (lf 2080894)) (node (lf 1333091880732491784) (lf 5436416017) (lf 3162383) (lf 1333091880732491784))) (node (node (lf 1433759) (lf 11437260579116744491030) (lf 139103053766869) (lf 3195211)) (node (lf 1677910025) (lf 35738356211759) (lf 8389501035) (lf 3539327)) (node (lf 53328528793629) (lf 179226167279687) (lf 141304224522429) (lf 53328528793629)) (node (lf 1062952877965025420) (lf 6241820693) (lf 3522841) (lf 1062952877965025420))) (node (node (lf 14027202705) (lf 106115288703145) (lf 69825364451415) (lf 3277149)) (node (lf 50031738740763) (lf 106115691405471) (lf 15906472108) (lf 100066832859176)) (node (lf 123708011454623) (lf 936859236700815496) (lf 140754602934462) (lf 123708011454623)) (node (lf 1450033) (lf 122060220711062) (lf 3408169) (lf 1450033))))) (node (node (node (node (lf 17314234372) (lf 35737416605737) (lf 5839167561) (lf 3195179)) (node (lf 1812127763) (lf 833265998702641304) (lf 140202833862875) (lf 3342687)) (node (lf 102265185861787) (lf 140200686117039) (lf 1040495) (lf 138549740404776)) (node (lf 123708011454621) (lf 1794253) (lf 141304224555201) (lf 123708011454621))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 6376087579) (lf 3408183)) (node (lf 83418980732527781374738436) (lf 106115557187741) (lf 123710025212065) (lf 3285391)) (node (lf 103914654638229) (lf 175926223028256) (lf 974931) (lf 1523770)) (node (lf 10773132750418941878276) (lf 14832738501) (lf 3514795) (lf 10773132750418941878276))) (node (node (lf 9887797112474236461060) (lf 1387137825643986964) (lf 53332555767837) (lf 3506497)) (node (lf 10256777031044749778962) (lf 139100905971869) (lf 196820501119014) (lf 3391869)) (node (lf 6375858207) (lf 5167980613) (lf 8523833451) (lf 6375858207)) (node (lf 32438747504683) (lf 123709085524113) (lf 3326223) (lf 32438747504683))) (node (node (lf 3288473613) (lf 104465954168982) (lf 139103322218701) (lf 3490125)) (node (lf 101715094462613) (lf 34638576148527) (lf 893005) (lf 100065759117336)) (node (lf 35736342732817) (lf 44535120437257) (lf 139104060407996) (lf 35736342732817)) (node (lf 4228259887) (lf 14765695124) (lf 3391773) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 4362477613) (lf 5839069209) (lf 3391789)) (node (lf 29138736029715) (lf 11585104751532957909034) (lf 140202699612375) (lf 3539297)) (node (lf 18143888236557) (lf 140200551866551) (lf 1958062) (lf 105564659515436)) (node (lf 123708011454609) (lf 6241787981) (lf 3162371) (lf 123708011454609))) (node (node (lf 9740205152083120300036) (lf 864788446912544912) (lf 14967087323) (lf 3522871)) (node (lf 117110136348821) (lf 139100906021045) (lf 1153045214564941984) (lf 3457393)) (node (lf 8117414157133615939724) (lf 106115691421881) (lf 679987) (lf 1638472)) (node (lf 1324087980348211239) (lf 15906480269) (lf 3211529) (lf 1324087980348211239))) (node (node (lf 112160656195725) (lf 12617973941) (lf 68725718556749) (lf 3227973)) (node (lf 118209782210711) (lf 9298010295745849426076) (lf 1908904) (lf 3506557)) (node (lf 10671579287) (lf 5704818693) (lf 2072701) (lf 10671579287)) (node (lf 1417261) (lf 5704933395) (lf 3424531) (lf 1417261))) (node (node (lf 5436219409) (lf 12752183446) (lf 121510330736797) (lf 3342673)) (node (lf 828750302635278484) (lf 69823216705567) (lf 7315497005) (lf 138548666662936)) (node (lf 53328528744465) (lf 128106595147973) (lf 14093884496544902398014) (lf 53328528744465)) (node (lf 7449468971) (lf 5839151175) (lf 3244321) (lf 7449468971)))) (node (node (node (lf 2483200005) (lf 3288670225) (lf 6510157849) (lf 3178801)) (node (lf 46732801122323) (lf 104466222637210) (lf 1843297) (lf 3457381)) (node (lf 10478164982626875817996) (lf 140200551833759) (lf 7315529777) (lf 1474612)) (node (lf 3020234789) (lf 7315497029) (lf 3252619) (lf 3020234789))) (node (node (lf 110512261243017) (lf 3959857203) (lf 1810525) (lf 3522875)) (node (lf 30238247673875) (lf 106115557138605) (lf 23891640388) (lf 3391859)) (node (lf 2214846487) (lf 106115557171361) (lf 8523800631) (lf 1835104)) (node (lf 10920688686960707141640) (lf 53331750395921) (lf 3195149) (lf 10920688686960707141640))) (node (node (lf 148437157003280) (lf 1499191) (lf 123709890978005) (lf 3342663)) (node (lf 1253401) (lf 35738356244527) (lf 13355992209000642732074) (lf 3408255)) (node (lf 1318945) (lf 14228750533) (lf 1711436586065690716) (lf 1318945)) (node (lf 11068532859376786243596) (lf 51132995625029) (lf 3277079) (lf 11068532859376786243596))) (node (node (lf 14026940553) (lf 106115288719529) (lf 69825498701915) (lf 3227993)) (node (lf 32437673631771) (lf 96114251522628260181950494) (lf 68726792233005) (lf 138548935098396)) (node (lf 106113677910173) (lf 114912455598217) (lf 141304358756543) (lf 106113677910173)) (node (lf 12819243183) (lf 52232641372183) (lf 3227943) (lf 12819243183)))) (node (node (node (lf 13745036271621) (lf 106114751783085) (lf 6376104027) (lf 3473717)) (node (lf 46732801155093) (lf 12617998490) (lf 6510321745) (lf 3424615)) (node (lf 103914654638235) (lf 1581121) (lf 1657385143260282928) (lf 116560447045686)) (node (lf 29140078338053) (lf 100344827939109294114897932) (lf 3350935) (lf 29140078338053))) (node (node (lf 24740957921293) (lf 3959840787) (lf 68725718605909) (lf 3375425)) (node (lf 47832447000599) (lf 139101174472877) (lf 195720318058532) (lf 3449251)) (node (lf 4228112411) (lf 9445602264933595480224) (lf 8523849851) (lf 4228112411)) (node (lf 101166882300040) (lf 6510223377) (lf 3211535) (lf 101166882300040))) (node (node (lf 11678236816) (lf 11437512784544503578662) (lf 139103053766813) (lf 3244363)) (node (lf 2214797333) (lf 35738356211743) (lf 8389501035) (lf 85772107743256)) (node (lf 35736342749209) (lf 1638599) (lf 140754468831452) (lf 35736342749209)) (node (lf 129754989961356) (lf 5704818709) (lf 3195163) (lf 129754989961356))) (node (node (lf 7674638256168252833928) (lf 106115288703129) (lf 69825364418591) (lf 3211615)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 1957999) (lf 105564391079976)) (node (lf 88521223381137) (lf 1044945627757707400) (lf 140203706269886) (lf 88521223381137)) (node (lf 35737416622125) (lf 14899929238) (lf 3424553) (lf 35737416622125))))) (node (node (node (node (lf 872488965) (lf 26941055115281) (lf 5839167513) (lf 3244331)) (node (lf 82814444134824463330082835) (lf 864792845495894168) (lf 140202833862871) (lf 3408225)) (node (lf 119857371906203) (lf 140200686117023) (lf 909359) (lf 98967589650476)) (node (lf 106113677861009) (lf 1786060) (lf 141304291885280) (lf 106113677861009))) (node (node (lf 40134926082057) (lf 106114751733905) (lf 6107586587) (lf 3424567)) (node (lf 99516339658901) (lf 139101174472891) (lf 123710025113761) (lf 3375473)) (node (lf 121508719730837) (lf 1441187619047604256) (lf 974899) (lf 116561118134336)) (node (lf 30239724216359) (lf 15906480325) (lf 3547567) (lf 30239724216359))) (node (node (lf 9887797121270329483268) (lf 1387137825643986964) (lf 68725987057741) (lf 3522881)) (node (lf 100615985504407) (lf 139100905906333) (lf 196820500791334) (lf 3416479)) (node (lf 10805829787) (lf 5704851525) (lf 8523833435) (lf 10805829787)) (node (lf 58827831877675) (lf 123159329734856) (lf 3457297) (lf 58827831877675))) (node (node (lf 2214731785) (lf 12752191671) (lf 123709890863261) (lf 3178833)) (node (lf 88520954929289) (lf 34638576148511) (lf 892973) (lf 102264782405656)) (node (lf 53328528777233) (lf 4899512329) (lf 2089087) (lf 53328528777233)) (node (lf 7449485359) (lf 14295793812) (lf 3490077) (lf 7449485359)))) (node (node (node (lf 1409392645) (lf 3288702993) (lf 6510256201) (lf 3440941)) (node (lf 46730922074131) (lf 11585104751532957909018) (lf 140202699579551) (lf 3375461)) (node (lf 51129505521691) (lf 140200551866543) (lf 7449976913) (lf 1409068)) (node (lf 7084274890716363292816) (lf 7315529805) (lf 3187075) (lf 7084274890716363292816))) (node (node (lf 92919001391241) (lf 864788446912512144) (lf 14832853147) (lf 3359035)) (node (lf 98966516727957) (lf 103916399599773) (lf 9445746397716005126304) (lf 3482023)) (node (lf 8117414157133615890572) (lf 106115691421873) (lf 1666398940255895602) (lf 1736788)) (node (lf 1384489) (lf 1712209) (lf 3227913) (lf 1384489))) (node (node (lf 112161729937549) (lf 103366442524820) (lf 68725718556701) (lf 3162439)) (node (lf 100066162573463) (lf 9298023808193998979228) (lf 7449976939) (lf 3539325)) (node (lf 12819095707) (lf 11953868503918762827780) (lf 1711436586065690716) (lf 12819095707)) (node (lf 26941055131685) (lf 6107619411) (lf 3490067) (lf 26941055131685))) (node (node (lf 82209907429036952849055752) (lf 106115288719541) (lf 139103053717661) (lf 3424597)) (node (lf 828750302635278472) (lf 69823216672815) (lf 8389501005) (lf 102265050841116)) (node (lf 53330676293657) (lf 110514274869385) (lf 14093884496544365527102) (lf 53330676293657)) (node (lf 4228243495) (lf 6376054855) (lf 3326241) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 4362477585) (lf 1549291054145634376) (lf 3375413)) (node (lf 29139004497941) (lf 12752224443) (lf 6510338141) (lf 3539301)) (node (lf 10478164980977407000588) (lf 7084410014100092207262) (lf 202317522370640) (lf 138550545711156)) (node (lf 29139809902597) (lf 5167947789) (lf 3285391) (lf 29139809902597))) (node (node (lf 109961364504713) (lf 3557187603) (lf 53332555817045) (lf 3244351)) (node (lf 47830433718291) (lf 106115557138589) (lf 23891640356) (lf 3424627)) (node (lf 4228128799) (lf 7121298999747529801888) (lf 974935) (lf 138553498501216)) (node (lf 1333088032240467976) (lf 5436448785) (lf 3244301) (lf 1333088032240467976))) (node (node (lf 1302673) (lf 30239992635415) (lf 139103322218715) (lf 3424585)) (node (lf 18143619768341) (lf 35738356244511) (lf 1941613) (lf 3441023)) (node (lf 18144022470681) (lf 1630279) (lf 208915598770268) (lf 18144022470681)) (node (lf 103365905588364) (lf 46734814781461) (lf 3408153) (lf 103365905588364))) (node (node (lf 11879587985) (lf 106115288719513) (lf 69825498701911) (lf 3342681)) (node (lf 32437539397651) (lf 106115691405495) (lf 139104127393965) (lf 94569274638376)) (node (lf 106113677910169) (lf 128106595131529) (lf 140754603065566) (lf 106113677910169)) (node (lf 16040468655) (lf 103367511432038389123694614) (lf 3260711) (lf 16040468655)))) (node (node (node (lf 22541129293829) (lf 106114751783081) (lf 6241869907) (lf 3506485)) (node (lf 29139004465157) (lf 12752216218) (lf 6510321697) (lf 3457383)) (node (lf 86322065875085) (lf 35738356162593) (lf 202317522141232) (lf 123157516910646)) (node (lf 3557138469) (lf 14027432133) (lf 3416479) (lf 3557138469))) (node (node (lf 42333143965709) (lf 1482805) (lf 51133398294557) (lf 3408193)) (node (lf 47832446984211) (lf 139101174472861) (lf 195720318058532) (lf 3187075)) (node (lf 6375596059) (lf 9445602264933327044768) (lf 8389615723) (lf 6375596059)) (node (lf 127555698294953) (lf 12396644407632368042000) (lf 3244303) (lf 127555698294953))) (node (node (lf 1187857) (lf 11437512784544503578646) (lf 123709890928845) (lf 3260747)) (node (lf 2214797321) (lf 69823350956087) (lf 7315742765) (lf 92369177608216)) (node (lf 53330676293663) (lf 1753287) (lf 140754468831420) (lf 53330676293663)) (node (lf 1433647) (lf 12544200348022960848916) (lf 3244315) (lf 1433647))) (node (node (lf 1543675923) (lf 101716973658265) (lf 12913153249393756520478) (lf 3244383)) (node (lf 10404369013426501148690) (lf 106115691372719) (lf 909419) (lf 116559507521576)) (node (lf 106113677893785) (lf 1044949476249747592) (lf 141304359002337) (lf 106113677893785)) (node (lf 35737416622121) (lf 14430027926) (lf 3457321) (lf 35737416622121))))) (node (node (node (node (lf 1409359877) (lf 3288703017) (lf 6510272585) (lf 3309867)) (node (lf 1220629) (lf 864792845361676440) (lf 123710025162911) (lf 3490145)) (node (lf 119859250970779) (lf 105015911309487) (lf 8523735087) (lf 100067101294636)) (node (lf 123705863905425) (lf 1679437) (lf 141304291655872) (lf 123705863905425))) (node (node (lf 9740061028098951421956) (lf 864788446912544936) (lf 8255135771) (lf 3473719)) (node (lf 117108525703317) (lf 103916399665325) (lf 1153045214564942032) (lf 3408241)) (node (lf 8117288054694580748428) (lf 1441187619047604256) (lf 1007699) (lf 123158187999296)) (node (lf 3691323431) (lf 13758931085) (lf 3383707) (lf 3691323431))) (node (node (lf 95118293082253) (lf 169328347742228) (lf 53332555702301) (lf 3547567)) (node (lf 118208171548823) (lf 7084401006900703232156) (lf 1612353545167224870) (lf 3441021)) (node (lf 12819112095) (lf 4899512325) (lf 8523833403) (lf 12819112095)) (node (lf 1342130966160048171) (lf 5839167571) (lf 3490065) (lf 1342130966160048171))) (node (node (lf 3288473609) (lf 104465954168982) (lf 139103322218653) (lf 3211601)) (node (lf 101715094446217) (lf 69823216705591) (lf 8389501005) (lf 105563317338136)) (node (lf 53330676293661) (lf 5436416009) (lf 14093884496544902529118) (lf 53330676293661)) (node (lf 3154468903) (lf 120960574849172) (lf 3522845) (lf 3154468903)))) (node (node (node (lf 2483134469) (lf 35737416572945) (lf 6510256153) (lf 3457325)) (node (lf 29139004465171) (lf 11585104749883086422042) (lf 1144037465621479582) (lf 3391845)) (node (lf 10477894764999764770828) (lf 140200551866527) (lf 7449976881) (lf 100067638165556)) (node (lf 8265006124671624741008) (lf 5436448781) (lf 3195139) (lf 8265006124671624741008))) (node (node (lf 110511187435657) (lf 864788446778294416) (lf 14967070875) (lf 3391803)) (node (lf 116558702772373) (lf 139100906021037) (lf 1153045214564843680) (lf 3539313)) (node (lf 1302559) (lf 141300197744825) (lf 1040503) (lf 138552693194836)) (node (lf 26940786663461) (lf 5436448841) (lf 3326217) (lf 26940786663461))) (node (node (lf 253969) (lf 12349513876) (lf 68725718491165) (lf 3227975)) (node (lf 117658348617879) (lf 1564735) (lf 7315742763) (lf 3359103)) (node (lf 14966579355) (lf 117111747322053) (lf 208915598884972) (lf 14966579355)) (node (lf 11068532859376786292772) (lf 5839151123) (lf 3178773) (lf 11068532859376786292772))) (node (node (lf 11879456909) (lf 101717107974313) (lf 139103053652125) (lf 3490133)) (node (lf 828750302635262088) (lf 69823216672799) (lf 8389500973) (lf 105563585773596)) (node (lf 53330676293649) (lf 128107132035271) (lf 14093884494345342271550) (lf 53330676293649)) (node (lf 7449468967) (lf 6376054807) (lf 3309861) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 91880723694654925561987088) (lf 1549285556453179416) (lf 3391797)) (node (lf 46731190542357) (lf 104466222637210) (lf 6510338129) (lf 3359079)) (node (lf 10478164982626875768844) (lf 9371810785588751483038) (lf 202317522370608) (lf 102266795671606)) (node (lf 3557105701) (lf 7315628109) (lf 3293443) (lf 3557105701))) (node (node (lf 1155085) (lf 3959873587) (lf 68725987057755) (lf 3277119)) (node (lf 30238650343447) (lf 139101174472885) (lf 195720318058532) (lf 3539315)) (node (lf 6375612447) (lf 9445602264933595545776) (lf 974903) (lf 2064508)) (node (lf 1333091880732508168) (lf 6510223433) (lf 3326221) (lf 1333091880732508168))) (node (node (lf 1433745) (lf 34638307581975) (lf 123709890977949) (lf 3162443)) (node (lf 18143619768329) (lf 69823350956091) (lf 893035) (lf 3473791)) (node (lf 35736342749213) (lf 5839069255) (lf 141304224653533) (lf 35736342749213)) (node (lf 129754989985965) (lf 6241820741) (lf 3424537) (lf 129754989985965))) (node (node (lf 14027071633) (lf 101717107875993) (lf 69825498701855) (lf 3359067)) (node (lf 50031738724379) (lf 106115691405487) (lf 16913375436) (lf 98967321215016)) (node (lf 123705863954585) (lf 1044949476249747652) (lf 140754603065534) (lf 123705863954585)) (node (lf 16040583343) (lf 14899929286) (lf 3375401) (lf 16040583343)))) (node (node (node (lf 22541666164741) (lf 106114751766697) (lf 6241869851) (lf 3522869)) (node (lf 46732801187861) (lf 106115557187765) (lf 12986944728738600452128) (lf 3539303)) (node (lf 121506572230805) (lf 1441187619047604256) (lf 202317387923504) (lf 1490998)) (node (lf 3020201989) (lf 14832771277) (lf 3449251) (lf 3020201989))) (node (node (lf 24740957888517) (lf 169328347856932) (lf 68725718605853) (lf 3440961)) (node (lf 47832447049751) (lf 103915996946589) (lf 7449665575) (lf 3219847)) (node (lf 4228112407) (lf 9445602263833815416992) (lf 8389615707) (lf 4228112407)) (node (lf 127555161366664) (lf 123709085556937) (lf 3260687) (lf 127555161366664))) (node (node (lf 1140957193) (lf 11437512780695877238806) (lf 139103322218709) (lf 3293515)) (node (lf 10330320810210796666888) (lf 69823350956079) (lf 68726792478765) (lf 94568200896536)) (node (lf 35736342732825) (lf 1646665) (lf 140754468700348) (lf 35736342732825)) (node (lf 3288719403) (lf 14765695172) (lf 3277083) (lf 3288719403))) (node (node (lf 1812111379) (lf 106115288604825) (lf 12913288357932669026334) (lf 3277151)) (node (lf 102815008792731) (lf 106115691372703) (lf 8523735147) (lf 117659019165736)) (node (lf 123705863938201) (lf 1044949476249731208) (lf 141304359002305) (lf 123705863938201)) (node (lf 3288719401) (lf 122060220711062) (lf 3522857) (lf 3288719401))))))
set_option maxRecDepth 524288 in
private def p2296178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1542330c66107011e56120879501bd21e642d88778eca0c8a43ac2a704a121ce0cb81b890e320bc426c84d096921be118825e90db1164218486b88c20f82434c52910cf154c34984b490cb0b4411b831f0eca216a431c231047d218605b80b30ebd1f6e0cb87da8fab0d1425945fd8faa17f242fc54f10bb1e9428f485b817614e412e429381fe0a4a309c2230436016a10bc2170c26014a42cc54f10af1a4c25947dd8a9a1a4e3ee86928bb313842a745d78d76175a2d2c5a50bb116ee2dd805286af0d5c260414f829e041a42ac63f0c4a20da429c04903b516762ce863c8b4316842fe468f80a6199435e85b88b3b167434747638ec606e22fdc6bb0bf5214619387638ec617ea32dc65b0701213e0af8322909b1d742fc484b81920ff2424c3450979211e27284b4908b0844194484381e2054c0954841819209dc133467981ca06ea32ec6790b2b0e042ca865c907f0694171825a907b069c262483b8ec6175a3c7c1770f1d20e60648268906f14dc0d3825a906b082c27488328fbf150417385330fbe153a419c54105a220c62a7876d06411a3e34784b4905f069c0d847a18a5214943d0482d834e06d232bc3b107760e0402186570d7a16c2415c09b048d19c63688670905310b40824827853e092a31bc05305e6173e2df86a30c6d028e00180a30b161af42e7482589020fda411c2dd06411e4e3c9862c8d9f1b3c368861483eb01d40fa805a8b1b163432b83809043140c23a856c903f097412d80bd03521d7a40ec21510370eec28f48198a76153a40bc7790a9d205635d86c690270534081456f8a66140c3a0456d8ade14842b648118a8e0a2a407c5250a5215aa406c5290972202e3ab823e9013065c38948078a820b442a8876d064919b635d866c900b14cc173825c900714a42a848018bca016c07f8309052d1ffe1e4843b07b91ff628185148ff713542b147f98afe157232cc65907011fde055801c8feb0a9c14b45e5860e0a522d1c5a30bc90c36186830f00b51fce2be87f1890a15e23f7c4670afa157a2cdc0a700390be62cd866085ef0bdc17c47ed88ea15aa0a2c1450535086610c805a8fd711b43f4c2b10abd1a4618682948b3f167c34884b88fcf13bc2aa47e588ce1f8e161855e8f4f1e9c1a947e18846107c24f47df8ad61e7436047bf85ea099a00ec46d07c5000600e80010e011ef616082508bc71b142f1401b8f96091a000c01b00021ba23d3c3a50746156a000c0070012019400087bf00ce1dce12386178ee6185a328c6a30ca11dce2ce87a68b4f14ec277854e84c71dcc25e40018002019c02e80090016001400c826287ff11341f8c5410aa1098e3e080b10f7a12e4386868d0b4e1a5c07681bb0432016c0a4814704c61c7c29b84c507e20d541ff87308f7f006c3df86e88fa7074c3e9854e8fbb1ab436447bf8f7e1ca20dfc219037d1f6e11882428f7f006413f87cd0f7d0be617c805a8fb307cc0a3805a8faf0bf413147d58b42186a2f3c5a50bcd1f4e364860f8d5a183a3dfc7bf0e191f4610e805a8f9f1a9c3aec6c50d1d1c2e13e824a86fb0df41bd839d06a51bd622481168c1712141fd45f58ba2176e35f85da80a31b14305404f88660f8a000c7bf0e160004004800b0eb9000600e801b0dba1bd4028804f000209540048007001617d43e186f68e17006c38586e88f93087c13c81ba8ee71dcc34747c38f86090a385c051003a1efc027801b00020954058805d0012001c00580190f92090c385875d8972013c028801b003a000412b806700ca1d7434747cd843e06ea3e4c00900161f0e30d85a10d2612e2385c7c30e1606ec10f87288e171f0c38587c903751f2e3a1863c8f93087402d817501d91f1e35f86028beb1bec2fa82b304951f16160824a8f8709f413f87108f8309f438947bf80ce002400580050f7b13940e984bb0c1a1eee35d86908f730adc2af45f584f609f437d40c184fa1c02000c001018206ac2e986a30be91e863d083208f6f18842fb47b5829e04123d9c3a306a11ec628284fd0f5f014c1c085bb0d7e1962067c26504d2054406747ad88c20f8a3d5c46d0abd1ea63b683288d0f1a2434347a78c7a0ca23d2c6c30d4d1e8e3ce86a48f4315a43cbc7970d9d1a6e35d869a8f3f117c1f1462b8b4a18aa3cec6d10d9d052e34d86bb0da903360a580cc8f37057c19447998daa189635d86248f2f1b4431d461f8b4a187a3cac6170d8a17523c9c6d10d811e4622685508f1f061c02d46b18d6214b23c6c053005616e435e85a88f1702ac1284789855209423c3c4330a99170e029859b0b851e160c8823e8f07067411f478184661dfe0cb823e8efb05b4191477b8466154c12087798e8e1b1a337c5a30cdd1dde11982408eeb1db419147738d8a18f23b8c16d06461dbe2a8876d8c7a1b0e36286c28ed709e419b47698d1a1d9e36886968ecb18ec310c6d10c411d8e35d863e8ec3045c088803f01ea03cc3afc00300a6163c35f85ba8ebb167431e831e8b27000c2c8c5930b211d6e11f8759896a1d5e30d87558d5a1a4a3a9c233047d1d4611882408c8b1694322474f80060e042c886b90cb51d3613e824e8e97117c2ad4749856e15723a3c59f0c311d162a0854e8b33000c2cd85988e871b1430b46138b721af43094741834e130a39fc1a90a0a130a39ec7230e1a0b4439dc20b0641) (ReplayFast.packedGroup 6 0x269641b8765064d23be10888ee8f671ecc1f147638ec60ca24d1c5c90d8d268616d899f82ba0c8a4cec20b09d20c943b6854e93370684121499984620b7412e4997854e092a4cac34106f116ce0888117027601142d985ba8c4f172c313499386a20f7a423c5290ad1137626e8846932309c4134498f879a0f3c3a7498d8326081c2728870931708e42c749898a9a14f429f86608f531ea42aa46ed856a1bb24c3c819130b1e9428b496789c2065c415861b0e861d1c2e6863d0d8e259a4c1c2cf04c926064ba84ef12ff1d54364854e92fb14c423a856692f7153c3d2851492f313840cb89778a9e1de411f497589de211a4b9c28d010603ee145828d099e03ec2f0c5e10cc11e6e108879a82ab03cc0aa81108f63147c28b83bb07621ec23b8c4410ee125c611b82e7106e1e6447f42e585ca0b8c2cb442981ee10a24b3c21112ce145a4b6c2d512da0c8a4b7c3bd0a3925b6098828c907f08dc41f4955846e02dc4aa48d9816223624b5c16d065125a60fe82df0641259e4af854f0aaa0ca4190853d0a7e112c0ad81f10f5d25963ae89638696066425c4961846e20da4afc20f12bb05a4194465d89fe15a2228c65d08a104e609c828c92b713f4260495982d2165a4abc01f033206e24aac2e504b91a3e28b851f03de1a3c1de495385ae2382177c2ef05da16ea4a8c1970969253e340865a929b09b4125494b859e09aa4a4c109015d251e0b38322928b06c400481b68a03163c2c985bb0a02196a4a1c2370d6125060ad82d5064510d60fe82d3064110a61e4843508e610a248dc5470282246a49fc135026e15aa49ec54708ee246a49dc54705d224e62838568926b247c49a84b8926f0f2c358493586921932499c5c90da924c631d892f8f3a24aa496c09b121924ae16b88fe92530aec48849278f2e0c8a492c23311c5248e281852f0acd248620786e8923f135c25a491d89fe135c28b491b85d615aa116c05900aa08b248cc7a30a2d245e3e5823e922b0b5c4274913812a057c30b458d83a6073c02181c50b1a16c2083c107024d244619f833905fe184a486c77705ae243230bc6170eed243e3bb816d121b1f2c191490b858a158a484c5cb0c35241e0c88772920b0b7c17085969207151c16b87ec8f9f1f3c28b49018ff612d247fc54711e90dee1bd88fd868212e247dc54705ae23e6190879711e923de16180ae8fdb14c43f648f58a5e140c2b448f38a6e20f2478c4050e6123be01281b891db007c0da4085879602cc0424205840a00ec0e941a58a660694283825b0f3215a2475c57d11d3103c39948e791a61e1631e87430f09239604a824091c7026c12048e184220c8246fc4e510912376442856a91b70ec43d748d986aa0fe246bc4d111ab000c30381c68beb03ec2fa80c291a7080c19048d1859e15e2467c4230b21211e0c984b48da3081c28f46c58326211a35fc20b0a3d08a602a82288d7b14cc12d46bb8892059c08846b9840213643d746b7896215cc25446b584d20994062830700b600b4359c22103751ab617a82a104ea0cd444586128d57087c13f83348d4308c433182410d3b1d0c311468986160a72340c2350b250a4e150821b04460bdc149805a8cef15542a7843f089e14f432d4673885a0a6a331c23104b9197e118825a8c73164c276865a8c1318e430445ed8c7217b22f0c6390bc116de31c85b68b5f18e42d743818d020e02029c68100a5000e34080028cb31ae433945f38d7217ca327c6b90c9d193635f86588b1f1afc2c745b38d7e16ca2dcc6bd0b71180635e86008c8f1af432645ff8c8e17fa308c6470c21172635d85c88b8b1aec2e246558d7619522e3c6c50b8d18be362862e87371a241cd45c18d1217022dec6890b7901b6356806c8b9b1ab435545cb8d5a1a72269c6d109a510a63688428810b1b44042452d8d6e14b22e4c6b50a59171e359852c89a71a8426944298cee10a21cdc66307350e0632f8380810b172404245c58b9602122e0c5cd010901b62e2806c8b7b171c03640538b82014a2dcc5b900a5165e2de80528007165c001481f8a6a207a39fc5370e7d201611b8804919b047c41448cb890a12aa464c5d30b7f16fc0294889889a22222e7c1950b250bc62b4851703fe159c28b81430426173c178458f8b1e000a463c62f0d8a1b4a462c4710af518ce32386328c5b1b4431647d980ea1f62461c4830af123063bb88bf8c2a1ac636886b08b2303ec00185910bb922f61e184a89177071c17cc38105f2182245cc47107ed180e35f8603038d22de13a8266916b10ac2bc48b38aa222c63bc8246915f12142bd48ad84ee099234bc6d10d2e1302455c03301dd2006156880091530c2c14a48a788f611e43d745e980a616e435e85e89113027c44448a58a06130a351c53b0aa1173e2e780528b7f1a8c2df48a3846220da450c27f067d227e3ac8242913b090c2fe81b0912f0d5444b46198a76186244dc15100b50e8e01980ec873f0e8c1cf837691330bfc17e805a912f0d041bb489590d21d6a449c2310f091f4611287d086270c44189805a912300b403d488f8626222a446c3b70a3d222e062826691131864120481581620fea30cc619102a1542443c0b1110b11c41fd488384660912440c53b0ad5162e35e858b0005192e35c864a8b5b1ae42d647d784e61f5a43fc21f066d21f62a0887b8892)) (q (ReplayFast.packedGroup 6 0x98406b81d50fb21be437d82ad03aa07e416781db075204b4043811f0dee02940b8c2850495047e19081198f961d4206bc1ad04c20e1c535811f055a0c64084817103aa076c0fc822d09aa0ea41d08875052a0a6c0438119014a07cc18680f100ba035c37387250d6e103c39340d7859e035c25a86950f7619142ff86a9064e06c42e289b507a5171643886e287a723bc0ad868e81af066416780d70dc61c6c20786b70e39035e0d383210c7618f431f86410c421d7436185fb0b9a20dc25981b70a3e08e41b18a2b0b32035c4c4417190120ab418c8a6b02e2076426a885307a517060d382310bfa27f21e9ca710e2105c6156831914d60a540fc8171059e1f6438888e10c7a1d0c361823f048e29a4401426194b60e120b8c70f09c221c2099c0a50491035e220844b09c2084406b868d0d2a1eec31085ff0d5206dc4a2851f14ee0ef206bc4410876112c270821104c2035c42881b70bee17ec31086a904b2147c28b8133077a140433580850bda05c2130c199069612f206bc0d70d5e147c1de86690cce29dc2d68593131618a401483cb0166170206bc6450c560c9c25983d314ee0ef428f86a50d5217142c585a90052035c12cc2610a4a09622e2c239010a171401481330b5a17ac0b84a778cd2199c2d68593131600a4059825890a729c44294a7594b22542535ca5b14d6242439b4a73875204aa538c2cf052929be3b3879d0982248c1aa88b894db221c2b547b7905e1edc4514a6b86320ab40ed4a69810e10cc09648538b3a2382110c1d50433088410c471989c21cda388c7110e32214c4f64a678a761fb2531c23110b50c6652d8318921313d41c2431980920e1208fca5b023e298c1c241f383e60c62429c231121220da18cc2930631047e15687b310a60f7c08f829a90a70ab41a883a510a529961568294897b138425e4a63869e11ac1ef4a15942a09023b9c09502be1dca4dbc9b70ab92986290854e8d7b0b9c35e4a5f8e861b0c401824094bb02743404a5b855a040414d4a598a061f3a44dc19b0d0101c619f833903e601c444d4a57888a15522f4c5e902e12666407883690a321440db49098c561a5224bc533133108be29b81a70fb62424262408d8a5e125a042c08d0109089e1138057045d279610a89e48e8314dc3a046b584ee1ad2214c5490851021611c808492b70f241e585990ca619841ac895a94ab216c296c62b0a5917f62fe823e94a70b44350487790ee197a528c2ab0abd293e3bc855481db015401680d101d929262748a4888ff1a0c23f431d8a260c72526c413080e1ba4425873094971a6c36a88fe93070bd413248218f3a260c410487f857621fa524c6c30aa90d1e1a183470e9d291e134815104c92916272819d113d290e22b843090af0f941f183410866215a3d9c7b307c9229e0de88a7045529061888264947f13844bfc97f147528f6023812a927314bc16f8938930f13844c3469389c21a4c51dc4e10969236e270853b11b528e629788a491b71534261c52f0a061b043b384c289a70d4c1bb431d91b6144426941df82de0c7414581df0ebd159e15582b70e460b5c39444978d921734360879d0a061ff424b856694331eec25a48a7837a01c40e0487b8a7621ea298c53b0a62138450c84ff0a0e153c42f86c1075e0ee43ce88a70ad528de22f89928f170afc3c54a35832e08d40458242946727441ef4a3189ca067425a4a2f833a2252502c43f140927ae123823f011e027429488030b26153c21f844f13d528b60ce84ef142a08fa47ec8fd07bd28ae2c586490699031613b80c501d928a60d086810b1e289e0478240944b065c25e46478c8e1992511c75d12e9282630f89ee8d730b6c35c84371411288629e84df0a9d1ae62a885550a7e1ae2349c6931031133611885330a7602ec42d86a10c46189404a86c30daa20642a888810ad2106c1cb84cd08a100d602b8034943f1e5c3be4a1d842a1ae627386b8809f09040278550943715a43cc8260943324642b44a178112164a3d6c0ab0f592856294854e942723d4281891893ff08c4322861f0c5627fc1904a11832e283e3ac877e941b065c4384a0b886e155242bc8570aa9282622289e4940f10dc502c53f0aa1280e2228a0189ce15524ffc25b035e08fa4fec211036127ee190832913420b640b787ae93f314ec27082110a9e1db441149f7841e05bc19449a785ba269c28182110f4127d6103885c809f021c02749f3848e08fc04c868093e3118425549ef8b76165c2c7868101160902426c4e1032e213443949ed89c2254242ec85d0aa927ae26d865a901b065c25e880d12fd27a62dd8195046a163a4f3c2df05c21eba4f1c4d913c5279610086b90f5e278e29e854e93c3085410080b90c6d277e28384ff0f5d217e270885e898314bc26049dd8a620d5e281835693b705b442249d98a7617624ebc81905ba1dd24eac0a9049d274e1bc89d1868212ca4a6c2b31299273e27a85628983140c26049cd8b7216c402149cb81520f8a4e4c5430a8a1eba4e3c81504b9271622c83e2938715142b348db8776236a4e0c2c10ab926fe0f48636937b059c04f832913771f2c12049b989ca145a3bfc2310efd26de1d4855e936b05b419349b3844a0cfa4d8c197097126be04d86a0935b067412349ab813e091a4d4c34107bd269e10882dd10aa208a067c26f019d) (ReplayFast.packedGroup 6 0x24e407180a70de2251c31d879d120615ac4a5c8850e6124e6391872d119a1cdc0a48731101e240a466c72305ae1cb446689470c761e7448181490e612336396854b0ff103a60bd872d04e21c4c38080e9010e029c247c6f102ce123c39b853b10f61b04366879d0c8a187c49c899f0652091c120820f13d1123e38980870a4a1c34157829505360c244668aa681d305ec39680e901921cc424784750e6e14ec491880f8da61b0c54186a28a6b14ec23a892281d305ec39680e90e62123c39b872d04e21c4c23a87010a6a1b4c3ae86c30d4610cc1f08341136114d629d8922891f05ec39682710e0210ae1b686f102ce211431e87430eba0d743898a4d1012254412384b9011e02741c9c39314550db6158853482930324074c3fd06b60fec1f183e508560db4247814901d1077e361887a82f71ca40bd80e304e21c04389880f03be1c8a407c2710e261c040bd80e3010e252c40786f09297021c06b870d0322091c3a3863f1296234a0bdc72904e2100438087310e26032455b872302f61bc404f880f888609ac0b382cf06120c1c191805b0c7618f402e879d0bc61d0c08b8241048e003c294880f0d0224e423b859682f71c042008731019205ec1354ab78e26077e20087310a8e0b5c0ef48dd81ae1c320bdc4010e620324206872b04e21c4c167817b0e46151c0efc1df0db223720efc2330c8a187c31981df064523762a388dc956b1264191417b86120c1c02d802f02f52ace48385fc8d2f140c34b4219843206ea2f8c58f0be206aa558c0c904ee09a245fc8bf0ea5019603285e8886b151c11985fd086a25b42f482d700d20c82557c2c5154d2ab62a086b09557083c4824aa982ae058c2cb45cf8b9e21424cfc2e1133d2146428823e954f161c2af41df8ea61ddc190819503bd25ce4a989078f961d4a45bc4010e591eae4a38797120514d62c387aa8a4b080c48341df8126077a09cc13912e505ee0bd80e889d713ac02081d281bb037437485250a6a14bc29b8739116e1c7a552c723154725e438648b78602032445b497981ae1bc20bac18502ea016a3dfc0c90f7d149629289789543122c2ba445b88b61bc254fca7d07c52a7653e8562818f03ac07780c7005a016a539c2d904020c82292c0dd0dd2149413b88390a691496394853501ba1ba40648701047a2024292823f0e8e18fc5394a9b88ba0e1254cc31311592a3e3e5831e83bf05740ef402f805e016a4c2c9850a9d2a1e16b8722950710cc22483e310d7029c378446f89ea11bc2b140dd95061cdc29280dd0e5a238c3a38a8681bb2a0c39b80dd0a4a1c644354a838a6e1c7c06e852f0e7214d424280d3047a15f409187f10e5a0c4c208872b0786129c2318455070929962be85749313021c1f0486b93121b34363861f0f7609042598087012a0d0443586f081bb0374541445b88b611bc1c240dd951e299406e85370e3e09cc18082648a6b14d439844bb8eae12ea532ca651532021c42bc54b0e32215a54cc54b0a4214941208a978e8e1b1c54ac7190a9d2a4e204873094cb1ca4399873702da034c11e8525003a2994120870d0c361d5454983df07c60d0425984d50ac60b140564a9394fa1cda3fcca5d07c5037606e870084871fc439840dd8486037454785810a6a1fe439849798a6e1c7a3fcc7f10a6e0c0438f42438e66103c39680dd048625e439b42438a5e1ce411e8525003a2024121861b0eaa1b1425a87f90e191f0e2af89b708b20e12091c57d090a117c3cf855f0956048c05640dd81ba1cdc4bc870081bb1ca438087c3151e08f42be880915261cb404d84050e621fc4167852504861d1c31f861b0b42084443980dd063d2a4e292845f0e9608fc26a861b0eaa2a464d484ba8f871f0c541c7331377103c39647c38e021f0c394873315061cda3e1c701047a1ca4404854b07a226ec52e87c2951f14bc39c412f825e123a546c20b12d52a2e0f387ae8ff3135415d87f895070844290852512d618f43a18a8295130b143d54a858e8e2a12543c521150b1b1c2ec4a838d86013a532c20b033a2992540c3df09ea0d4253fc4ed08a100760438095003a1bc253ec45908d20e1253dc7470d8e276253cc6f114ef035c39146198c3208fa3e1c52507c60f7c04383410f8529ce4a588e094d3104439549bb8a4a02544dd879a94cb149448bc917065125e6290852512f1297639686f108da1cda52dc2af0ac51c9e161872694b317cc48249af82de085419445ef84e609920d1c0bb135d000e00185ef034527f62a8828d064226d620f8a1c931313845304871869212ca273c4e710cb113c2aa485382120412428ca5d048d1c9e05287268f4308cc4bc47858f421e1419048038a0608444c347d9814a09423e7c271049d1e260c882468e4f09c4126471d85a2251a388c2ab04991be601485ad0b2d1b9e05587888d7b05bc2e14259834e096235bc2370d79199e152855c8c53065c0da45fd85ae0c8a2fbc64d03f608242dd45ed84de092a2f5c15f10c9171625983d70a990f4e13c824a8633082c1424293846228c40ce880a850b13943e78a3084c30c843b685a68443145c0f9c5030e71047e52c84b481af0ab453882ad0632035c4548a6b03aa076c0fc84d50e7214ec50940d7855a0c6406b829303a9035e13082ad063229940ea87d901ae08840ed80ff14e5035e53282ad0632))) (q (q (ReplayFast.packedGroup 6 0x15a42b5891b0846020c28084e309ca22ea280c8490a3e06641dc83af0a01171e29d86c10d9a1e74322856911020c841918507026e08542f4443b813610ec459809b0876154436686c70c3e19b447187ff002e1a020a0c2dd0c7618fc31087670b8e17ec12c883d07e605021fcc6c313c60fe2214c15f08511e463b687908fdb08444b488e106520b842f447ab94b206aa3ccc21111f11cbe47b824a8e4b082c4dc471b88061cc238ac163128904ce15f81328d7f10ec2a844258a06261a08fc19309ca047a1e5c425079603f226ec4dd0391125e24b87328bef05a42dd45f5846e1c8a24bc40f0636159424b45d385ae29da2e8c1e103ca286a2cdc26f04c914262f68700893b00144e6449984de1f1224bc0010dd1111e2d7866a8853113428443f98e86297c120843b129d0f660ce87728767249416b87470c7e1cea1c9c8e3113620aa089c9a1022504be2708554822717dc4fd408d8f0613bc527408181021ac2000c0010e71013e190832314e601a401ec15704110006399872900020fe4061803d00020234027871307a2034c38f82dd0e6e1cc455a8a670db2187c315839310c5013e046803d009e1c541d9870e809f0004046803d0e3e0b741188737110e14ec11886150d82013a01ec03d00020fe4061c27d13a900f6389800110420b74061873108ea2aa40b387ab128e21dc31d863d0c421e742f18743092e1fb42b680bd017e150c2a281ef0ea202742c785930b76177432d80fd088e00f408940c390420b7400080d30b361bc44a3863b0c7a18843a1849701620fa43a88087011e02741f1858f08b217441fd812f01850e4e24b875100fa0e4a104c5bb0b2e28a44284001811a082438d872500021cbc1d9c53b05ba29b42a88495093a249c440420980020234394871f0e6e110416e8a6d0d4504ce3e086f102661c4a0fdc4e5142501b627283b70d7d010633080090b3100063968729104207ec16e83f901a61c2c16182ab05821bc4391870d02ce151c11b87ab128e18ec32086210c5a1e742148805051a204449e80f50386071406185d10ba619342c785bf00820ecc000820900d907ee389890b10420b744cf83e909321c340fd83d9093a046224cc6f104620b740698a830e4617d430a863b0ea22adc19083231342024c2c7816f093216ec0f087988beb151c11882dd0c4218b43ce8497051a24f42b58083084617d20fdc2dd03f6185431d87511342024c52441fb85ba034c310879d092e0674431861d0e8e19bc31f832106462684464820903f6126404983cb0ad60f741a489c891930c844d0820903f623240614ab78142266a555c2c302652a0e2a58a6a933f059c4cf4a498c2a18ec3a88321014208240fd875e87f31ccc1fc872892e70ca4524863c829b0a540a6829a87f30fe4046897315062aac380871f0e6e1cc438982dd14ce1b643228ab7128e1bc255bc2dd11a61e2c3864a838e022aac1fc808d1505221e310879d04ba221c4404a838e3e1cdc54183e901a61a8c36086cd0bfe050255ac167156d2aae1fc89730e2626c60548a9e92e7023455587010e3e1cdc16e89b112e52aae380808d0e3e0b7411e8aab02ce0c8c31e87431012218a555c3f91553166c3784a6d8d821b343ce8645156a2202513c9df139215a24ffc359098105360a68104936327fc36684950d45225e1d688968f33151c35b87990ad525ce16e89ff0db22202473c54705ba08c4473895312e6069427f863b032a18843168805051a0a2c04188d487f30fe4394476f834e1ada1fcc7010e5a10043b7882105ba1cb40698731136218ec31085c708e211dc1fc49b185ba251a4cfc72d0e26266604f811982320c8a3b7c6f10ede1c024a2c209064d22fe46e87228edf208416e872d117e1dbc3ec43f9834e0fa441b8259047202c406183f90ba20d544c584c50ed2258a466c54714da201245fc70110420b7439687131012228c31183db8e861d743ed83db09712216389870d0462239a410c08d0e3d1f4e04f87508d7b057435e45098eea1a8a1f5c20304c105063b3862105ba069c41b85c704b21d0411c81410a12030c2e885d307d6163a3b7c2a905860afc39187370e1a151c46984410edd171e310879d13310fae2df820f12890e4e00980a2802b091c11f84b9096a08d400a8392811b023439c40a784ee2752046c08d014e09dc4ea80a7156226c4399408d8e660fac39b853b0e32023440c43eb87d61ca218cc50306310fae38980a704ee1f4c4d8873110421c8c2a3823312061b4c36b85c70b960fac26048218b0e20843468a31101f1c3415787c28fa72ac405344358ea618543a3862d0c7e10d2382c53b0406169c27787d304c21b3417082df0c8a0ca403085e88b9f08cc45f45358a521d6a247c0c910960d54260869b0daa2214491442b855e1c12074c6450c3e03a20a4c1910036234a053c0a70e6503a607485cf046a289a074c96915520c8c5558328814f1ca4074899f08561c8c16b8149014e1bc441c87ab0e61052639181490e62240c1e888cd101e1cda215c99f0856021c05480a70e02123c389442b933e03a4215873710721cc44078534885703a441c8701133e0f44388842a956f1dd443d4a4d907226c24f4c2ab049526c6485872c933f1cb407489399072242e200873081d303a4394417b88da242a074c17b0e5a03a4391854705ae) (ReplayFast.packedGroup 6 0xfa408f871f0a66125c16e8069021a00e420880d90e4624ac36c86d70c8a18ac2e588a512aa1adc0d485c30ca627fa06cc6f108ce0b0c2818aa304161fec48c850305ba23d42b6852908e21c943d586a48073047c38f82dd00d200e439180af92561e5c427403980d2057c084811f0e3e0b7406983d100721b6432280ae807301a40af81090a0608841f4811f0e3e14cc24b849305ba034c47a856d0a52150c2a2830704ba096c05b80b301b206a423e867d0cf619fc2c9864d0b7e00e41da8215114a16f4321430787a2188431d80af864e082c38680af10e9065629986210f3a211c42d411f80d2043408f870104de034c1e8872f049d047e08f89a70e3d047e2978211023e23ec391411f834a125c11083e9032a0c24183805b00ba124c108811f1546140c034821102be1044193863b0c821a5c2e683590c8e0e320cac195021908864788068834b0b5c391810d059e06561558294821b14bc3f6410b89c21f52041c41100d314bc3f682210106069430280690c7618f4316879d0e861ba43788701124e043438940698c0a0694041810b092e124c11087ed0de21cec0ca871f0e461e642fe832114e601a40a44195858a0c8419187090e0e085410082370a8e17a40ca839a8c0b0694041810b04421fb438f86f105621e6406b870d0a031cec31e83f38e860e3e0ce8862834b0fcc1c7808304421fb424b87230dd21bc411b854702fe119c280863b0c5a1e742b481a50586029409480f1051914064a98722871f020c11087ed071e0fca215c52904b90e3e37486f1071e035c44243f382161c7a1c7c2b10fb1020e21587231262020c215810b0e3e08843f6873d06420c8c1f9871305821e620d2c8e70e25020e110842b0e46151c10883210c761e742b4810b0e3e08dc316828b09a20a343108805010618f40d28497092614041c781c70c0a25942c9442b885618f43a1810b0e3e1f4c085871f0fda1c4c15589a70f3110ae110842b06420c8c1f9c1570402085404f810b092e124c110871f0ea2170c30a86830f3a0fca215c2210fda0c84108820b08561e621f9c6210a060fcc47a47998e0204ce374870b0e25042e11086e902161e64099863b0c7a18b43ce87431042043645e87230a8e08cc3bb856b051a028408648218fda1c9e37887270e2504ce11081330f32042c24b849306420854100814887372084384414986460e6c39141338292042c37482210642082c09948218a8e253a099c1330e191e66374810b04421fb42a586f10e4e1c4c535870d0e7618f43c2c75d14610e6e2f488210a8e08cc2b58195918e25b20a4c78502161ba424b849304421fb439187010de2151c393871312a610d4119863b0c7a0654316879d0e860a342b588bd021b04f4467410b8292042c31d879d12561c8a085c7ed02920884190820b0646055c03487990e461c342a384990e2608cc04f82410c2a1874316879d051a15a408680f70216143c28889df06920e6a3ccc70102921c8c2a382210f31253e2b5882186460c8403488208a470f1c2914945840e047a291c52312b513360d184cc8f5714bc3d548778a7229522e7c0dd0b9d0bb606e8876834b0bb40d246978a5e1a5a24ec05f09391a8606e86a0924f09f455541a38a72068a48ec0dd14a511be162846e92370a9c0eb47bf84ea1efa331c0dd0cc5197e06e865e92170adc1e948f7874e0d423c2c1490fda0884374854b0e021bc4393871314d61c3410885030f0905263f682210dd223dc0a448f9805a06ea215c2ab085523de13b88f704961c4c04f88e3116523de15582af0e261c3404f88e38e7618f43a189ac90e3138c438426b8e1a238c38941498fda0524380870d04220c8431e874311c61c4c04f826a91c709c43e24149829209c44f441498e021c4c04f8148917b024c3c7c23504810e3628b851d071a0ef2008c0110089088616e82d70fda1ba4391871f11c61c4c110878f0de2035c414478f8e021fb416b872305ba1c7c4718713059e1e3c24b4851842a21060b183288f1f0424420873108061cac3c7882986321c323c7c033055e179414b878f018a041402d8829085e22f2332c61f0bce2144120810f001e1a02110c2d70e460b3c11083578de20ac414a42218dd20b7438f88e30e26027c110863d0e8609ae404824684430b7438f82cf04d6084437482dd0e3e238c389832902c603a417082df0b72199435782110aca140c1108357071a1472135c6e90e62032413543578d5e1a7c108849709260d5c4b748e38ace2326138824a8fdb1fb439b48bb931609721f9c56d0d2e14a42a2825d07e611f2459c6b50e1922960b48215064d10a62148aa284c3082c13041338de204cc389489b8f3a23d23f6c7ed035a111a3f6c7ed0e6d20f628189870422111a3f6c8030e011b3e36789248f57188434b88d904b917de0ad85f68be708c4471403d8c8a187c1908323042a080401e44478a06138429d8819084a1b0410a82010ece1e74452856905ba1eaa0d5c5f30355052e47a814b13b90e3e0c9820305ae1394469863d0c7e190402885fb0b9a08140e981b90a3e00fc1c78029088e0ef234ec8a30d3a1dfa011c2110c8a17fc07487ed004621ca3f4c4670fd1167e2a8859f0d8d208609b85e88fff056c4ac4501846e151c10883210c7618f432086210c5a1e743ae85cd123a20fc402828b051a)) (q (ReplayFast.packedGroup 6 0x43a01cc87b012a22c2011c9a90281006e00d82d700721cac00082df004500e601c8713015e07cc39140af80721c4c000801b05621bc415780fb0e1900e6000872b004602bc00d80390e5a0b7e22f83df146e0e942b140af80360b0c37882ab0e46159c057800085af0004143c72b08221cb209bc2d7026d098616b826083e70b5c000801b03e61bc4162870d04c30674483873a841f102c39541fb8dce1bc208fc533023d04de50f890281f7082c1ec40d58f5a1bc2062c437009f13cc26f8660806b09bc055824e80371cac000801b0047104c399401b8e6e0004249801b0e460b5c011872d01aa1c4c01a871f0a6608dc027885b0e62047c062404f85ae14ec31186210c4a18bc361863b0daa0a344f188190d462454440842314fd00d6000873700361c8c02780d50e26008c39680d30aca0c6c01a40d585ae03ec2fe8941064205a42708693040220640d08a090d9900d613780348107034c067403584961eb41648265148e0c5c01a8218809f006c39184930e6e1cac3808083009d03163d6863b122a1bc2027c0010a761c4c4048411009e07cc06285ce8107006c39182d70e6e00041f5870d0e560094011872d03f60c8c31e863f0d86175c351843305be0f8c04380df01620d6c1fe402394d2000200dc4930e6e14ec000801b0e3e0b7429980230e2604dc1188731110e185431d88630ea20c8c19081a101aa056c0b485d113dd008e000871f0e6e008c041872d041e1c644eb40838e3e0b7400084290e6d008e16e826080371cdc00d80230e26037441e40238e6e09bc01c872d132e1c3427785a70d8e008c3dd8a3280371cdc380801b13f21c7a00dc0010e021cdc14383eb0e1a020c3898809003625e2041c7010e6e000414383eb0e1a1cac041872d041e0a9c191863d0d86206435184d508660f7c47b81da850f0004069831b059e0da4143826486d30b3c1b4870081b3064c06c43698e6e14ec4c083438e1a0b86153829485bf00042058730841f1c340fdc15f061103ee07d81f382be025448640fb84660b5c06e853b0c7618f4316879d0e861b0c14688810eee20641f8813d0846022c07d414b812a1a8208cc15f012a04620a4c35b07ed04de16e84cc8037057c04a801b0645047e3ce8621119903a647b83e081b3080c3b140c58a561d6c30c84db083a1142027c34309da2032013c0b11295008e2298a9a8003047c38985650dd20d8c013804f0046037418d800110121c04062819d0e1a1c7c16e80d90e46124c49588fb0db208541008645007a052206cc0dd0636000422f8a8314b61bc426a803d0d2a28ca027c73703f6008c08f8808804f008c374811f0e2603742b2831b00020d8c0ce870d004e117c540817b0de2296c39182d7007a1b644954027823e1c4c011819d0e1a2024380872b0dd203742b2831b0002124c39b871910321b04363879d0caa1eec027871f05be1ad4398872305ae009a027c6cd0c3e191406e82dd009e171a011c11f0e26008c3918753125e1852011c0e9023e1c4c011871f05ba0d8c06e856506361ba4000845f10c6186c3a387550c7e1cec38682af1201008e01180d9018b1ba4019811f0e2603742b2831b000209dc0628219105103160bb80c481b3008c09b86e905be1cc439580d90e46151c0a540d98046047c38980d90dd104de374811f0e260b5c39180d9863222ca011c0d900461c0410888e10c8a04da06cc11f0e26008c38080dd0aca0c6c37480010926084406c81378d5e1a7c34a856503e6132c260851d112e12e2011c72b0e02047c389836301ba159418d86e9000203a422f849300461a5447e40e981d21cdc0d681fa81d3047c389873701ba159418d86e90002124c38080e90de210d4391870511b903a608f87010e6e14ec38980e90d9a1b6440c8551140a0e5c06e89e313d61d1c31f8969041e279c3d78881026e0c8a107c20f10810b7e1ad884a81b30b7c17086450bfe03a406c832886c700e439640278a76037444085690a6211ec23c85070a2208545138597068616b425e81a1004e0fb41b4426381ae1b9208fc039023e1cb4374827104c60302184c78b0de10c1e296883684c7159418d871f0a66000405489f9060d05060c984e504c6234a08fc0390aca0c6c08f86e90e5a1c7c054853300020504183c79f0e6d050637480390e5a0504054874d0e01050608f86e900721cb4054871f0a7614cc16e814112d2208c191820f02a603ac05882590c46189436186d513c6153c2a88881127e13b420d87ae844313940c9863d0c7e19043ae85fb0b9a12dc0dc83630a3d047e01c811f0dd21cb4053870083f714bc223411f847a00e440186e90e5a1cdc054826b049a1c442b387230a8e080c0fd40fb872e03ea06cc065037101a638682a7119100e601c80dd023e03640348723124a24b42a383b304661854316879d102224ec2b485f709fe180a08fc0d9150d00e601c871281b3047c06c803900d21c4c378809b01ae238c386411f859e03641ab810c81b301a404b80390e26036431d863d0f3a1d0c120852911ea00e4389806901b218f43a185e3021a0a24167811f0e1a0abc14a411f85c222f404b815f07261774482803b021e045c21e80fc81b301a40af832300d2057c1948215120a01a404b80390e26057c08682cf04161c34157829701e2199434f864f082210144ff40398442) (q (ReplayFast.packedGroup 6 0x1ae2148c7470c7e2a32121c38d0e4507460e481d0832b1c7c39b870d032a20d4391419580ae1c7c386872d0dce0636149871282d30c8c3b2866282a302c405d860b0e6104360d0859281fb0c2c1b140d589160fea02bc05705ad02ce31d863d0c421b0c12e85290bb1025e41d832280af03f406a88e9012e015c0af83230c7a1b0c059857d0e6e11341ff855514be1c8c274871306160652059c8eb016503f647480d501fa043420281690e620c44242850b0ae904360af80570e6e0c7c2a08723080a0c2c12140fd91e2035405987f3090a29940fb815f063603f418a81510c1503f602b8291031a0abc155870d0726082c54740b382be015c38f8737089a0c8c18f863b0c7a14a4290853d0a7e150431085e30d8609741b4810d016e02cc2f080fc8523115421882910abd0db601f801a863f1e4419140d581aa23ac18f88e8837f0ac418581be863f1bc41b680d50fde1fa41628723124a1d1c31f80570e1a082c18f815311e2119c46543b3833a21220a3c7f3090a232c0a38a6503ee0c521cbc23104661c5a1b6c71311d203542be87e50de1035639b80d50e261bc404d836d0c7a1d0c361882b124a043439183f9033623721b6c05706460c8439d815b04021c341b68747124a29da1c9c7130be61c7a1c6c5410bb10e1e41b862711e50986185826481ab035439b80570de20aa43918541057e1c3410584e91061096e3ba854e81ab1cdc06a850911521c8c2a0805704220e1c19040d5880a1cdc02b80d50a821dc4378871f0e621ccc11b8485106a1c3412d82610c5a0a340788a4307090e1e31e83718d862a52130c0570c761b04190894106e1096e2a0846500922a5436086cd0c5a191414688430645035639182950e6e1c7c02b830d00ba2a8c10584e9064218ec31e862100a21b0c53080d5021a278c2a786610a5216dc12e825b04c202dc5454371821a03544f2436f84161c321b4c15f012e044202bc05705ad0bce23182cd89ea156a0b4c40f02d1077601d878c80af101402b41bf8abe22d40c641ab8d5214620c6c9b70709015e02b82cf081e1cdc0b4c7310fe61cca0a0c1930361048637984650e69046e221811080af0b5c02b88e8820b056c0b489be804f15040134057880a0e5c02b89670e01015e1678493062e1cc424284110e560e3408281ad09f60e5c12981410a960b3c18d80d3070a142c20c882503ba015c02c835502360b5439182950d120404216818d059a12a41b78371037d046e06e800102361d1c34d892505e6131c0d58634823718fc3638368820b0e341678383077e142c0ee805700b20e1c16a8723052a1a240828121023612a21c3c38707060e5c04d838d04a60e4c378810502be1a241d98723042a185a1c9c3870136094c00084650952054c1d982150652185c31e872305e61d0c400863507261c321d9c09b0002165c31b8541124a185c21d874707371b1c4f2439782821c4a1c6c71f02820b6416d87130be61d1c1b6c63f0d8e03541b4c9e3021a1ebc4f2895c8283050416bc0010e7105060a0872305a20b3c474871f0e46150447884930a960b5c10887190a9e1e941f4831709f6145a1b1c579085e1ed2130c1d1039e003c021414182820b3c0af831882830c9c226814104c225ca193c2cf06330b7414a43178e6622bc39842dd85521bc2130c20b0281065622685e3022203c43fa870c82832a8c2268097059e1c340ca86cd0bce0504088419595461134097414181e21fd209bc12f0d9a1914422410d8896280206ac53f0d7d009e11988c0800304341b18a7d0001006e12d825d03522182000c001063615940868027154d0006013801b0e3e0b74000810d06c6158c06a87130462046437885010e1a13d406b83850e4627142a380870482226c30a40d5821a009c1b1856300361c7c16e800101aa1c3427a83850f5a1bc40af83230c761e7409b8731090223d429487aa826f140c0ca40d580361c7c10588230c8217340a04027804e1c4c00d871f05ba000406a81190de1009e00d871f021a0aac39182370a8e0b0c378853305ba000448a863b0c421e74402885b004e15aa011ca930e65006e086836307a2152c2b2831b00361bc452e8023026e2abc386413780461ccc000816d021a0d8c00d86f10aca0c6c09b8713033a2acc1b68722826f006c378810d0fee0d8a011c10d06c6006c37880230e26037409b870d0ba6035c2378723070a151c11989c5010e1ddc30a862d0f3a0a342b580f108e221b209bc02306321c4a06ac10d05620b1439182610e19008e1b180d5003700040af802300361c4c04a890d0e4604341b180010aca0c6c2c380fb101d006e08683630aca0c6c00d870d058229f4553401b8002057c084810d06c6006c2f687010406064c194863d0eba29f42b184d51521006e399810d06c6006c000856705560c8c391863b0a8e04dc3ce87310a5e15ac23883fb0196040c4368a7d034b0f7c1a78384804704341b1845f0002057c08480d300461c4c04a80fb121a1c343918a5b09ea0e1405689c480470434011821104161c0424c870c80470694086836308be00040af83270c821734011870d0582158c26a85030a2d008e0d2810d06c6117c01183170e45008e15585ed00461c0218bc00102be0694498832685c30c2438642df85c21c8a16bc59b0e0107ce06980ac8283140c39240af81fa) (ReplayFast.packedGroup 6 0x63c33180990116188c31786c3051a0fc420f859080c71c7c39b8027006a018c05987130246046453c40b38e6e0c6c2c483230c7a1b0c38f8151016e1cc429c80b2816f034c24283fb019a090c153829a80c71c7c39b80b70e6600d40cd871305a21c8c07e803505a21c8c3a8861d0e8e168c31f86c706521ae403186f512f102de01a87010e3e054418d80d303360a0438982d10e4602dc07ec09512f102de11887510f2a1d1c00c863f065207e40dd402780ae1cb43808035016e009c24c8a890f861c4c37882af012a1c8c07e8733121e00d401380570e5a03f439982cf152615e42458a7d059a0e1207ec7c3055e2a2417983850906230c409886c804f02dc02b872d0e0200d439b80970e26009c07e815302be056c0b686f10e66118406b88cb0e461cc42a08233031e021c0ca828d01e2049c0238313020d0656119854101ba18c4316863b0d820c842a78a1d079a1722083c8c30af21224083418f846615043bb81470c2a1d1c316863f0d8e0a3419089b50a9d03f601a8701016e009c39b80970e26048c39180d701f9009e02b802702a605b4399815f0de2035c3918737059e230c04b87130af2122405780870e5a1bc439980d708c2041e1c28049020d02be2a08a850eed009e0c787310e6e025c38981950de2025405782d5004d02be07e8722801f16543a785df001e02ba0cac2cf031e1cc439b80970e26015c06b872305a60b5401380990116065424981090aee1cdc27d871906d208543af40278a8203743bb86170e8e1b1c2a78a1d079a009a0c7c737012e1c4c129818f0de2025416785650af21fc423887330892297c0a3863d0d0a26bc194849f0402144c31b855502761b342f386ba831f1cdc02b872d059e025c389831b01a615e43f8848b091a1ccc06b872305a60b540d480870132022c1c2846b0092063c02e875e831f063c08341a98eee051c30b8747088a10dc1cd412384661504191863b0c7a18b43a186c305160a343bb83f10a9e133c03f841f013218e204bc5ed04de0afc12786f1010e057c1348265148e02c416782190032025c06f40b7806a02dc38f80570e5a1f0c157872305a22a2437882c102321c4a05bc71f006a02dc39881a90e261cdc11880bb006a06fc0af815b0de2048c06b8a630e46188c31085410c5e1b0c31d89fd0a9d06fe39b816905b6048c37880950ea21d1c31f86c70652281450e886513c906a602b87370e3e1cc405d8539019e057c0cd80b30645066e16782d105bd03ee1078730816f1cdc38f8035016e1c4c07d87330e32066a0d2c0950ea1048e0918034833705b4118875b0342066c0b482ed0efa06a432088610b9a20720cdc2310eb6068416c82db062a18f432087430b9a20744f7412385a229da07dc0570e5a054424288d102d204640a989f10de102de39b871f00ae1cb438c830902be03ec3998449016e155439186cd054e1914538894681f7054424288d10209033e184872c816f0b4443e876d128d020e123861b0eaa28ea01ac0b7006a1c0407d8731019e020c2be819481071cc402b872d0106048c0cac4090e65048e18d845f0abe0b1c07ec0fd0d11033e07d80350de2057c3868701016e034c39b80cf0e260dbc27483290ee618f40cd87430d860d8c33b40fb806a1bc43868701016e048c0ca80fb0afa1ccc02b872d063617b42ac826f14820f7c13284130ae6229c395836b07ed065601a86f10e1a03ec01a80b70e02048c0ca873304de290402b872d08261cac53e81a50a162a820cac70104de2904242850b14c9048e378815f0e1a0c6c39b820b09d20ca431e87430d86048c38980951429051e1f887790eed048e2f6826f04c20b2205bc195006a1c3405b86f081f703ec38940b782461ccc549871f02461ccc546863d0eba015c39684e5016e021c4e883e4816f02dc54686410b9a01b4272863f0bae18f42f1863b0ece188410585370a3e1cfc40e81be816f2a3432085cd09ca18f42f1863b0ece1884105815f016202dc1fe83550a6e1ec4262881d0872051a0dfc15f01be126c08b803f0f1a00ac16d88bb0b55051e12b825506da045a091c20b02be015c396871f01a615f40a8874b08be13542af814705561c4c0918231012a1cc41c7819d0c361e54350860f05b20b6c0df414780ae1cb422f857d0e3e0c6c39181470bd61cc20cac0350e1a1c7c37881950e6d06fe0e9840b007e07720cac4ef02be082c41a83290f5218f4224844f087e0144361873313c629840a886610166182416c82db0b8600ec0e84105864618ec31e86210d862984215854e806b0654380870d006a041438981bf0e6606740f4872305221d4a0f4c2b1115106fe0ce80570e5a15f43a581bf09aa1c8c3ac8752820b0b0c2f64035832a1c043868737006a1c4c0ce84ef020a1c8c2a088170ea5041639b82890e1a00d4389819d09de094c2b2836f03d2186c3a3860f0c7e073c1948105064107a60ce84ef145a27cc36686450c220ca419081cf03d21ffa1b1c68106c50da63d483290c7a190436185cd0a9e278c28d853f0716114201ac057006a1cb20cac1950e1a1c7c1c68713071e0da41488732871b015c3fb872c86d3015c39681090a96297438f831b0afa1fac3f181470e461c4c39882d114c60fcc311436384820c7e0458592862b0b6c16c89af062a1b3430f8751013227ba18ac96b135e))))) (q (q (q (ReplayFast.packedGroup 6 0x21ba05cc02101710fce168823710f10ebe05583ae87db0eb428689d287d70c244ca43e18522156a1ecc5cd0eaa12dc059851e809f013c52b43cd8ffa1e8c47f43c58a7626020a2c279066e0ce40a287d0878703d407b874e878308dc168885511c10e0e1c184f684ab236412a43bf8646157a1dcc1790316016a07cc5410ef5017e25d88628017065c29a87810466185430d862d0b42183c3aa8873039e074c51280fd0016070c24e805f05aa163407c828c876b112430c43b381ea022408843af858e0f8a1d4c6510cfd0e9e1a6864b0cb50e960548250872709a41c9422980b208a212ac25509890e6e16f83f686c30c240c5836a84df09bc1328a4711321f4401881ba80ef0d8c03b8360872b0b341c64393859a15821c7c0a905220f8a1c6c32307090e2e148855e83bb14cc0ee401b8a6e006a183c537060d05062a081408057151c01540978a8e025a11fc27f047d0e2627283b2829f09cc0a7436f892616121b6c49307890dae257873286d312a43994367895a1cca1b1c4ab0e650d86253873286a712c43994187830e1cca0c5c18b0e6505de0bb873282f305e4399433188ae1cca191c4550e650c7e229873283130624399431787821cca18ac4a50e650c261e1873285ff128c39942f389421cca176c4870e650bae244873285d3120c39942df890a1cca169c45d0e650b36231873285930efc39942c788c21cca0bfc17f0e650aa623387328523117c39942898afa1cca140c5810e65060e0c1873284d3160c39942638fd61c8a12dc1170009095e3a28722815b0424056411789c2045a127c5410f41090e434889e847f05d433c87d68263087c159876a80fb08cc2a080dd07e2051c30c86c10c4218b43ce807c81031504419814104b604c40404235805a2a62117c241047e023c08640b387120d3405983bc843308dc556420f8326237a100c2a502b5053644c833c827f09fc198888b0fa1019e0d3823101ba097c451813f105e18a40f180670df1035e06b814c83e708dc16889a483d30e941d483de813302644cd412384fe0a940918339044a0bda0efc4e110cd07762a3807c837f0aec35685e502e901fe2a3807e836f11041f841a9842200da0cdc2a50abd065627489f4831f0bd414a415b84fe048a042c0f501090546079828c829f0cfc19c82ff0fa1052e13b88f91531050614687930a9d03162a880c50a9d022e045878e827b10bc0a7413b874e0d4a093c4490fcd048e19f8337030a0bda08ec97509de1f7208cca6703be1b4a03fc02b00262044146856909a201fc46a407d8056004c1738805102215a403e88d6822f065c067410f93c6281427387af13ca2102083c0bb029503f627881d3072a12da06dc0050e710356020861b0eaa28c2067c53512fd02e610981b6816f1f6c30d87550b42065c117882d06c212e205ac2a90ddd02ce3258668815f1b7c13186da814704d4032409785d60a3409e856a8103085410085e880c72814190832302ae2792020c2330f0500de0b38328806b0204051402b85d20a2c0f58568804f081c0a0402385a2258200ec26d04c9003e1d783b9144d002625f8514800b00d401380050afa003c011871300ae1cb400e80570e5a29f42be87130012015c39683e300ae1ccc0b68713006e1c8c015810903e500ae396854b0de229741628563121200ac30b81f907c604740ea4037855e22a2004c0570e5a15f4399854b0e3e00243918037010e02543fc403785a2243a004c0570e5a29f415780d30ac6242424580090861003e00280350582003c0438250801f00d402b872d000a1c0424c871f03360b04013857d0e6605b4191863b0c7a188431685e3001e1c8c11b885b0e62033c01b852104ba02c402080d50e6100de14680f1005624242b181db086600dc08b40418582242454e402b891621b2007c4990582034c37384090e620a6c0a68009819a0352002c0050e6e00d43808063012e1c4c004815f02b61bc406b872301b6063a004c0050e6e00d43808063012e1c4c09183230e4618f43a186c301fa1cdc05a8240800b00d43808063012e1c4c002815f0de2035c39182d30ffe002404c831e80131cdc2a08a970eed0016013831b0b121cdc01a870100c6025c389825303961594057809501661cc400486cd13c62814007800506521dcc31e863f0e86297c2eb8241089e037c11a8040800b1cdc0e580090d9a278c502800f012a02dc10a8107027602e404a8795048218742d1810f0222102c1cc80050cc216bc01540b98e6e02d62948a94801f025405b80b50172041c19487730c7a178c52f844f001d002604a80b70c8a00244f08328820f080410a863681671cdc04b8713015e025405b872309260b3c2b283e9090a0c5c1fd84fb016202ca05bc77705aa051c30b8747089e10fc1cd40b387d2124c04b871304a6072c144873700121b3450289e30d5e025402b87190bb2155433b8529089e19643ca82410cc218742db85a3082a02cc1b3851a8167080410a86370276043c002804480130254322861f0b4a179c19482470482037c1008215046a002431b858b027616c4088810f089e0112057c737012e1c4c37880af0132035c391854105a60b5454a86cd0c8a187c194821513dd02be06b80af0e45018e39b80350e3e018c02b872d02be056c0b686f10e66054406b87230a820b4411b878b0e26) (ReplayFast.packedGroup 6 0xb3c16883430e4503861838387078e0d541cd873080d31154117823d04d61cdc03487230f9e029437880a90e5a1134253873907fe09c418986c70cda02a4396808704e220e44c8873106ba03841e3840307ba0fac395422f8f9e02a43968271127104b609686f083fb27ec0fe87ae8333093435b412185ea1dda08fc2770e2501f638f871310120664378807d117d031609086f0802708c40098776811b0b9c08f4081863e0b4a031c3af0de1017e13d829f067100f6118854b094e1ca439c8719022e001401e872300c60674431850104160234062805f0c360b6c16c89170a7e14f41c8860f0f5e01840e9403d84620b443a28081007a1b32031c7290a961c6411882f90d9a237437880630cee1d1c11742f9836a2a8a0e3c28b051a071c07b82f8818f061c063441b831222820e1c28b051a070c20d44ab8df6015c37e412182120482254c0dd0a661c3a253c0010e5111de1f180ab81561bc21bbc7a706ed0e36220855482ff133c46a40eb82fe1bc2038c07101d50c760e68477063905561b88155071a157a252c21f06e20cfa0a1c14300d5018e31f86c714e6139c08782db00c50ae615c86f089470b1c37844a18a56149c40b82408487113404f82428933059c2924439840e0644275418383061bc21d3c31f01ad055616682288113081c01b86410b9a18fc2fd863d0eba01442f1805703261394036895701fa12dc0138437039e08141a681ef09a2192451583a70c0216e4044843902aa072224bc7810e45124e232833a888b0a8414b41e3888a145c0f081e30cbd124613483e0891b0a241f042fd8312118a10dc27506e210ac0ba82fd04360cda1c4c1f7030d05b63aa83888277065c0b680570422276c3b1863d004a1d0c09d448789c2064c24341dd84f211ba09dc75d002902fe05f81dc809f1af4027407b827601ea244c3650971121e2ce89da868b0d2c1a242d385a60e121bfc6c30eba13844e8837e817302e412f448585820e2a15dc2bb0e19120e4e0870c8453273c38641cb839608a206bc0d70e191206488870c826304c438641bf837e1c3223dc9090e1911e652d870c82f705ec38642278396089a239c87f0e1911be3e2870c88cf1aac38644658c261c32231c6ad0e1911863e6870c88bf1ef4386445d8f921c32023c0470e19086e10d870c88af072c27c42c5858a1c3210fc21f0e1901360e5804c8457072c11541db83b61c320ecc1d90e190126024870c859713d438641d783ae1c3215fc1cb05950abe157870c854f0a9c386422384461c3215cc2b90e190ab6156870c85670afc386425985661c3212ac83704aa096222ac94d0e19114e4cb870c88a3246c3864201949628e2091c1230401112e0d088d4888f06ec0de8033099111160f781f10cbd07560ea870c8877150c32e4007834e1d040cb869f0c3e18ac2ff87db000e019a15dc2bb0f850b06160870c886f081c4dc43f189ca1b421dac899066d0cc60c884e500831d64020424d8c461d0c3e941e58b1e05ba09cc51f03ca1452090c331024102d605a824c80fb1d4c03e84370271066611883b482731d1c36386150c5a1884118853b05ce0fc43a28805088a04e2062c4e912ed013e51080c50a7e013c4fd40b9834e066405c84e110c207fc2828516886b24cc4914121870a0b34090442d846e0b9c408442b92521c32214c4e11119108e1e3887685430a84386441f88660d8a200ca73041218ea1e9c44907a50c4e189826487a7059c3d442ef8b1e0bba1bfc5410f0e0f7a1b8c2bb0e190d161a283490a450bd63a386c70e8909de04a89ac84bb11cc4e1416f82ba05bc2dd421d841a206a0b2c0750e3d048e10e812282b305940ac821684131d9c39f41dd85b609720dac61f0c8a00f44288a7305b60822009c1dd0ea5001e0038013036901ae28b806b0a2908e611c8936827704ec1bf406b80d6085a139c08b0be104be224879b0c7a1b0c097426f904e1c8a130c1a713da1da451c42358a7a13f44c241c187a61c020d5c4c313b101d638081ab00ea070411a872d0bde1ba4167830105ea1c8c38987390d9e23fa11ac1c10e0206ac03a86e904c217bc38982f50e460c0439c854711320b3c39b82350db21b4c30f86330eba28c43868233051a03c413788e50de109be15d846d030228f2130c701035617bc18087390a760bd4391854b046a0dc43694235859e0c0447f8738838306ac38081c104e606f413784c883831c040d587d10e0209cc52341ab8e5201d40a5c6e901b7000406d40a7875a06aa03ac2350e020da41f4835d027e1ca4053872300ea0f440008739153200b413b81c1029601e41bc8341065a1cdc3d384010511029e09f872900021ce413b826080eb04fc39480010e722a6401682770e1a1cb40dd826100ea1c8c20f88ab014e021c11f8712883f04fc39480010e7209dc54c802d038313240e042358e0204fc39480010e7209dc11a86b315311076138888f05ad106e07b80f30f5d0da65588730865b13842a0885880ff1d4c03f8776847f08cc522414f89220da20a6c18901dd04fe09f823f029e09dc0a687d1065a222a11fc21d047d04fe13b813f037600b444c88ac829b09dc0dd823f005a05320c3c18702ee016a20ac18706120daa209c29107fb09a42af40b587fa0a7c05a43fd8dda1c8210ec21d02e906a63e581a88333066447643f981ba)) (q (ReplayFast.packedGroup 6 0x1ca4032800302c713bc1018193089a04dc3f38a2302c6055c36686c70bf21a9c30887bb036203f4107868e8193032413b81350e6d03261bd87290e26032410881f3032e0c0c16782ac86f70dec3964389832e26aa1bdc72900ca1c4c0cb89ab0c3616843aa873108061cac108887300320d74265837a86df0a2414e433186ba0de2196c289052903fe13b81f307820d8c1c4830280cb019407f86fb0dba001425580630ded09363a280ae81ff0194394824d04ee0aa437480ff05330014389424d8e5209343898005022e1baa126c24d00c61cb2126c72903df015c3744135822e1c4a051c277058a0e2a032c70100ca028c09a873705320cc439141358e261cdc13b82a901ff0b0c2af40a380ca028c38180c584ee04d2051c0650e52000c389819701d6031406980a2818b065c3a980c5049a1c8a062c197048e1d4c043872304d603fc02d8047018a04b2051c2110c361d1c2d0863f037206c4470832903da028a09ac2a906dd0196069832d0e26000c39487010406064c2778a23004618f42fc86a70652009c0dc8517026a07bc032432d822e1c02110c54104660374270832d04420f54250447985d60eba23bc2d50bdd11ae1b0846a8193032419143eb8a820882151c18305020b7c1518338851f0b7c151829482d70eec0b5828f0fc216421c3c4a310d60faa18bc4a3062e0c244c942f785be0ac6181833b05d6119214cc2a904ee0ac20bbc36302ee040a080c101070e0bdc14c446f8a3213ec225446d877e0cea235c3bf06050e461548390861b0b1c1d74071831201c40a642558ece188412a4181856a09ac07f846500b6060419d4049861a012409643b585aa00720b9c48102e6060423283b487570eac0254225831626ca09ec225077d04ae1b3813d02550bee4db8456852f0b3c1a140ff85f6093407f829683b3012c0ec4469814a0922172c74f0786152414642e385c60b9450b876088bf07cc181444b85aa0c0221ac2d505020cf21f3c4a303060f9a217c2a306690fae1f580e687ff0c3c23b43f7815609421f3c3e707d723dc096439f873e134a176c2ed06010f060f98304877f0be417a805a875f0b5418143a58e260adc3cc439b84fe05f419f4391857a1582158c2b10abd0c8e0f983fa83370c8c0cd84a6870f011c0954383832e202c51240e790d6039a1bec4e10a9a126c28a41438a061b0436487670f3a173439f8923028623d20f4c1e913250dbe162855e863f13ec16783008627065c3ac407f8d821b3430f807e862326dc22b855c857f07cc1fb410982120afa025c1090095040e0848102825704ac378412982521bc2159c2b30de10b1616286f085530aa4378417382e61bc2023c0470de1049609286f083030604378417d82fa1bc2187c46d0de10ac615886f085470a8c37842c385861bc215ec2bd0de10ad615a86f0814b0294378404980921bc2186c46b0de1040608086f081ff03fc378430b8aca0dba183c57b0e710c162ba8738860715e439c43018aee1ce2175c2eb0e710a06140873885f70c3c39c42f9860a1ce217ac3030e710bb6188873885d3122c39c42df85f61ce216ac3010e710b4e2b9873885130c2c39c42638afe1ce2033c19700cd095629b825484b714bc21a40e381c60d4a11ac19d0895064626c8234817f14e405f417b84da260a0a2c29f028901861ca855e809f218c3a3863f14e61b1c30d860f04620014105873b03a6245c16d8061009e17a2005c1eb11ad0016000873904b6015c39682d3091a1354144800502f6080c0c886f10016098a0c8c0010e720014169825b00ae1cb4246817b09aa06443ac814e84b71cdc000825b0e71054616a815081cf039c37841fd93c626840fe42d7918a1ce2163c2e90e71032e06582ed07f505ee02b872d01a604ee37482d708b2000439c8005027605ec23c86f1058e1c8a09dc6e900021ce400282d708b20b7c39182af0abe04ec14442df8dd213540008739000a0f443c081970c361d1c31f895f0b4208444ed88ef12ae0f6216bc38505961ba4169848d05ad0b4e000873902760012163c211122508a62348228855b1c7c3db870084ef0a2439c41fd9406281c0fe416d813e01d40c88723110605b430d407f8f3a18b411980dd00fd09ae3488738849b0ab4378400d801a195a110c9a30a9d07ce16f8738829f02543c440e7858e0f9a071c289029d038612c821f03a901a639488330e3d008e1018a230c7a0c8200bc203044200da001c0690e3e000c060827b0e52005c01183a50e59008e001827b094e1ce401180e1058211ec0718289077d038e070800304f61ca4034871f01c61c8c060821108be02940f981670de1038e00180e1058209ec2538739004611ec1e8827d08be038c073829b0ce610bc52883fb0512132c1ae840d06fa1caa070c0e10e460a9c01181b78706035a070c737000609ec25387390e52030403480e10e3d008e001827b0e520304034871f0046005e15382c10e46084400b4023800609ec2538739036e008a125c44d154506de14a845103b601bc1864023800609ec25387390e520304034871f0e46008c310863b01c21cdc24182890e3a1f6437840e18046188c36182d1046e15040db80e0802f1cdc38c8832800708f4237873704960acc37882590e520a9c39180690e3e0b4411b83c10a8213841968a3f0282005c07a8002845f) (q (ReplayFast.packedGroup 6 0xb5419e83390212072c1b7830d10a5010e374800903121c040c980430e2609ec05480ef0032288c2fc8207034e06ca021c4ef0e02064c021402f802200bc02687190e02002438f83b510121c4c04a8313048d0136017873700760164389805f0012013439182370e0214dc0d3825f06fe188a02fc0b101760c8c3984059805e1cdc00884e10e020c4c0d2402f80120a04374818900b21c7c13a802f0869016639b84e10e0200f438988090087283c380403b8022002438087370e5a00ec021805f09de1cb414080590e460b7c18181f311e1017e00887010e6e1cb401d804300120134391871900b31504396844d080a154c36387bb0e6207cc140810b08d61caa026c25905020b7c13583b90561010e2268009050200f4374818900861c8c2a0811c80870b7c02f403b8e02009600f87128043258c033401f832e1384121401180120a040c180110076128c00f82b5015604b4074835306120b24026401f80760f44008800905021c4c380873700b21c7c03886e909de06741038a2f143221343068021004a007c0e98399008616d43258681069a0e0a038c4a3030621ac13a80e706a605341ce837306a1016627787130e02002412988930c361d1c3aa86c700b2034c14182a304ad016637480e70682289201dc03b00121cb438f80590dd21044395807b11e1016600482d504ea099201dc009050200ec39680590dd229a403d806591e21cb202cc2b5014a09ec038403b80221c4c380873709de2842008c0110012060c15c84a305020d8c1a982eb08ca0c5c236401180120a0400882b903061c7c16a833b005f11e423240118076002414080110e5a1cdc0178723046e150402c806500f707cc140846a80cb0a1c01d405980121cc415c81830502108c16782b0805f0b7c0c0401180761cdc00481830572004439187130502138401781f300b2026c20f80f8805f1384389800903060ae40088723005e016650886fc805f1384118809b080a03e401786fe80770024140803d00761ba415c871f00a709d40b9403d80061ba201dc7130e021cb4404873704621c6444a802f87ae0e0a008c28105ed002601781ad02ca1ca401781ad029600240088291139600440048729031a09dc1f0854b0146058c06482cb0e2604ec1c282c700a621b2008c02f035a059402c801100121ca4129803d0e261ba439b84ef00760c8c05880cd106a1c8c0fd815f020a0b3c14e403b802200243948059007a1c4c39b86e90e6202ec277883504161c8c0fd815f020a1ea419482d905b6113c21f863d00a21b0c4f187af070200ec30381d080b300bc0d68165002200243948059064602c43748737000a1c4c170815f0e3208bc082405980220024394803d0e26058c374873105c2057c05d84e107e6041414b8722807b094c01e4011801200bc0d68075007a1c4c054808107c5002602c87290e5a015c374807b005e0164394872d00ae1ba40d680750e3e002413b82930f8200443d38065017a1ca4396805700b21ba413b8415001200bc1158446817b09dc18281f70605019601981ad00ea0bac068831506610046396871b0e55002601780590e521cb402b86e900f6015c37480d9018a000c389871f0e621f4c30a80dd04620f1c35882090c4202fc3a3863f10a200242e1842108fd00263e9861501ba08c41e386b10412188405f809f08061d1c31f861b0b9a1d5430e866f0b4619c442885c30b72165c33585b10012135c27187af087a109c08a801107b900261e380dd096a12cc0868349017a0ef41fa800907f10166394872d03de1cb4032805903e600bc1f483690e521c7c39b803d0e261f040a4872b006614dc0b8844d09de082c3f3885d0d821b3436386c90ece19143dd85cd09661c941a484fb07da0c1c1aa82cf098a0c9438a81570d1d05c607580a5115505260f9835f0291016601781ad00ea1cdc39484ef005e082c01e87130f821cc438f8171089a1f9c20186cd0e5619140bb805902a60c9416787e70d92173439284fb060d016601980d101da016411581ba82ef0bac06881530f51034606883a282e314e41e384ef014a05c4391823707d505c616e824880cb00bc394806501ff07bc396406580ca03660d68074814f09f4159846880cb000c389803d8e6e00f438f4053852205da017c70100ca1ca402980ff0dd2057c01780a707a203640b1c73704ee121206cc4e50406064c06c83290042009400f83d90c81043e0b882c10e6d03fe032872900a6029c27080ff0dd21c7c3cd863d0d86288c3a2872305120d0a07fc4e10422029c12988330e4603fc511863d0f361ba207fc2a702e1029e14c86e880a700bc02980a7071e1cda053c729005e014c053871281930abc1c540a78422065c39b827707c2135450c863f0d52238418f851680a700bc39480650422045c27087130152000c0c98023144618f42fc88510652009c0dc815302ae07b400c8053021e03bc30386cd0d8e09c430887bb00d213740e7402f8e521cb40f780c90e5a1ca4032802f04ee000c0b18736805f06c4064872d0e52000c39b8227005e01ee1ca80fe805f000c101820f0e5600bc02dc98d0e3d00be00184e50406107401784fb0d8a132c1ae87bb014e0dda017c2ed030e00bc02d8309099601ea107c4e5041e1eec35484030e6207cc1e0830309f607dc28c8187075a0daa0d8c0c90e5a) (ReplayFast.packedGroup 6 0x218c12081a1011e166433a8014805f158c22c80d6805b0d6c39583b7080e127c45c8730805313542ab8a32804f08c40b38443013e26643e989bd05a20b6c30e861b042a168c3378755023621c42dd85b30bb60d2c1e583dc80471ca401186e900320b14013830f0ac621ac4e2847a804f00140538019058a1ca4004872d0e26116c2b1840105960e145518723116e1cc4174881505a224740b480a10126079200cc729003200140d680da80331cdc00480050e5200f4389801909c211242aa86cd036a005a00cc03d0e261ca400484e1004e0f440148019015d00a63948009004e21ac42b4027807a1c4c270872d071a1b3436386c90c3e179c3dd85cd103a009c0b3809f048621c437a81a1008a16d445e810c804f1cb401e8713154608843914017835a0592002c0050e01005620b80bf07de207c1dd849e80230b043e14005802a1ca40048011002e022439480570e5a00141ff8712802f1ca400a80570e5a00442a580050e26034c08782c1005a08a400b873114fa158c23d82e9065a10c40818055045a012c0ea4017802a102400440158e52009c00a800909ca059c0c982030652005c3b1863b0c7a190431680510eba173410281cf03a603f428b81eb09a200fc01485ab0b521f1c2c7864d0b72072411d854902a100560088015047a009c374872700b500563948027005e00243898015013e1262017c729004e002438981930406139450c863f0d521834469832907e210dc0e9815d076207c424e88730f0a17e2013c03d004d00b616083f6804f0044013872d0e5200b400480150e2500b6554813b0dc1009e01e872900121c4c01381a90711009e3948011004e002412982c5005a116c2b1402d84221c4c0cb84d508f6286420c863f0d5226bc47083290a2e07c40ae816f0c6e24d43ab8780804f1c4c0cb85c10e3d0046380873700221ca4013812f0011009e00887290012121c011c0570e5a00141708712802300443804019819e068406e82330a821d1436086cd0c3e00d4120401180221cda00ac211032e059c01b87630c7a1d0c3ae84b906ca0052008c6e9026a006400880a90f9d006609a8729001200f410184ef003201a43914019840613bc1e9871f00321b34322832711a500662778a211416280c0898a230c79004600880750e521cb400480230e26006439b4023822e1cda008c0110e521c0439680090e6e1c7c220803d040613bc3f3883307a61b343228321059e0c64391401180121ca400887128033084401e819309ca110451180230fce04dc1e981950bf21b340ae83b1004e06e430881ed093a074a008c7370e021c7c3bf87470c7e1b1c4fb81fc80130024008802d005e00ec1408225077e0062017c011001200bc01dc2a5056e1c8c0218370805f00241408011005a006401783bf03160cfc11182fb0e9100661408019060100be004828100220b7c1df818b005a0cfc03c806f0076088c02e82d5059e1c8c3808713072e00ba01dc2a9025500b60088009005a09e401d8041054a1c8c021c0d50e250106004801105020c4401dc01100120a040aa402d80220024140802d05aa09d41d7830d04da117c37482eb0076010c15e82a506660104032849108ae0e84071404180220a440204043802200241408311007501060048281075e0bcc01d82d508be132c1ae839f0e261cb40b6872a80770024140801105aa0c341d78371008211ec2b0402d805a004400482810076010c15b82828087157c166828308ae1d22016c01100120a0401683710abe0c0c020c28105d60bfc249403b801209ec0168009031200ec380871f0e26081c2728a0c80770044004828106e20ac2016c01100120a0401683950f7100b61418009059e09ec380871f0d3a1c4a008c0110e6d006619c833702f207d2008c01100120064140830280230044004801905020be41df87d1031600b401d873100821014396808106ce01cc0dd4041835a059405d82df0e4608dc2a083bf03160b3c13c832b00861c4c311810703461a84317872d010e0a3425180f1025100ee14082bf06c20d6a016c009077e00440d680750dd2017c004801100320efc14084150e560be43e8841b005a09fc16f87230a820bd406380770e3210cc09285530d8e1eec085872d01520424230401980ce016417581f3002200243e881ad0502059439880bb007613bc03d84050e5a028c0208279067a054c17f837f0baa06ec0de801906ea262406f40418e26067402040a380b207cc07d407b835a05941408723028a063201dc1f30012004402c80670e6206b40b2853905d61f44140813100761c4c04a8405034a185430d875500f61c8c2058219079e1c6425a80f9096606842278a2a80f70a8414a407184b20702033c00905be1c8c2a083bf031601640f98011035a0a04398840b02ca1cac02183090c460d4c38c86c30f0d0166175801100120a04033805903121ba2033c009002207cc23b83bf00bf062c374827f01d901663e8833d04fe1ba201dc18305720cea017c4e50326286429a86310c1a0a2c21c81c50385004600487010e6e00bc01d80590e3e00440bd87230a822602008c0110e6e00bc01d84ef0e021c4c189811e80b31c0402f853712ea069c346862104be14a44c0404d853e0a52021c2cf05be17d442d403b805e1cdc01d801100121ba4021871f05aa0074140818904ea)))) (q (q (ReplayFast.packedGroup 6 0x140008729004e003c10f8446802302b41f1400f800a005c1e28005002e14ec008872b00021ca427281650a6600540e0802d053e206439186c10d8e0b9c11b862d0f3a1eec0a0828b0876025c01580f501ee003c1a3885f039a12f2008c005002e0f1400c83d1002e0d7c00880050a76176436387bb09ca140c51f842512f612cc0cf820d0165006600b8005078a005c3968165000a14cc29d85d90d821e7451f842511ea08e40cf820d05dd00460b28017000a14ec00885d8802f00144a28737000a00043948029002900360028503046e151c299862d0ece1e74006828d098215c41e480f306b20ea423e4011800a14cc36485cd0d8e1eec360879d0ece14ec27285031476248c39f85170a2a097418e400d8a8e250a005c2690ccd002615483fc800b0014006800b0012115438f4009801600240028011002e00640218023046e00bc43e4043802e00244dd800d001602ac002825904a100be0d385370d821b3436486210bfe173405c4019800a0034038800a802f003401e800b8e26005c008800d000a0024005809502c2112427085550d9a179c08880f101f21c8c16f84448017002c008800d049e2a92005c01700161c8c0068aa28017004400484e10e8a1b3430f808b04660264360858f0d961a1c36485cd0c5a18842a08005001a037418d816512aa078c03585bb001605aa00bc713002e045c008401780321c4c374800500421c040068005002e1c8c16f82a1005d005e002800d0012004422484e10aaa1b2c34386c90b9a1b04316854b0636150411980410e56005c1db81390a2a010c27d815905ae127a021c31b059e0efc146805d01e6085a00cc00d000a002402182b900421c04374872d043e05f44358019066a01241b683bf008e2242021c00d000a002401087010dd21034395804180661182010c0270dd100460108737000a098c0068009002226ec01e403f83ba1c02017c46704d605d2010c021005e1cda01dc1a70462065c3ed889d0c2a186c3b387550e82143c25a402f801a001413182ba80431cdc010872d12420022010c02f0e2600ec069803f00421cb201fc00504c6003410d871e8043027c3ed80b70c2a186c31085a10eaa008201dc00d000a009c3808263094a11cc0c283be806f0ae402940358572087c1cd402f800a00bc00687370572116c2af402f84c61cda013c27f0e01008e39182df009900360048005001a008c013802f076a016a017c02d0dd200bc391829f038100be0b084e50e6e059409384490a8208dc36086cd0d9228fc3b385e70b9a067c39f83b3043a0b8c2c7814101e616ea016c2b50381009e0028027004500a6485870080470054389800d004628c434a861f029e1ba2011c0050e2603541478722802b008c389400d8012003400a872b081a1cb40548028802b00340048713002a00b451882070f761aa400b402d802a1c4c00680050012098c39584e51462081c4c683b70f761c7c354846e802b1c4c0048a310f761b1c00a81270e6e1c0400282630e2600540918723047e021c04f800d00531ecc396401594621eec35486c709ca0034002800902fa0054380827f0e561cdc214874503f21c8c16f842e802f1cac2148736802b001400a8700801b1394002800d04f6005c18d80090e02064c014873714761eec36381270e8a029405a4029800a0034013c2630e920adc17d400d802e0014004800d0e2628c43dd86c7024e1c04103898d0e3e1cdc131844b09f60a12006c017000a0024272817d0e26067451886950f76184436386a90052094c16a827502ca009c39b82070106064450583f1001a074a014c05b0e01009e13182bd0671005e0d684e50012001400b827f027e034c38f8537004e1c4c1d28737024e1b0436387670f7612cc061872d068a08641374027827e1c7c00b819d146208c434a87bb0c3e1b1c1228127010e027c39b8a9f0e59006643588aa802f005413f817d0e6e005c38982b50031005e0ce8083010e22aa00ac17d04fe098c15e8339027a0e6a002c729000a005c004801509ca082c1e98736800b00140d6814b002a00240138005002e00a44d8872c805306b40b2870b05561c8c105816705a20c9432085cd0c7a1d742f1863b0ece18b411b844309ca12d439f84b3033e1c9410e834909fa1d8404882e4804f1c4c00a8005035a008e1498164802f005c002872900460b0c013805707ee1cb2013c2c3047a04ca011c005035a059439480150e26005c28082cf05a20d5c3914017800a06b40b28729000a06b40a58017004602ac00a84e50e52002400281ad01821c2c16e872305a21cdc3a285410d9226742e6815300da22ac39540238e521cb402b86e90e5a005c39480150416002400281ad0182029401182dd0e461cdc220840d100e1cac0a988aa8047005c0028019835a03042344017802a00140d6871302ca067439484e5009e1cda00ac005002e1ca400480190046005416082af0e460b440b387131332251c396863d0e861ddc0438a9e802b1ca40118019002a03fc114838502761c4c01e8537045e00240b380270e461c741f982370c761cc431082e9138d009e09d8713007a094c008800906860a6c16980cd07f62a4a00ac7290012008c0b3801901a6000c38982310802009c39687c3036a1a2c34a80290ac610cc016835f005e1c8c38e82d10c7618f40b486210e86) (ReplayFast.packedGroup 6 0x5200cc005094e09d40018153093e0eb41bc80e504cd005e0078005094e11543898075032e1efc00ac3e50e46021c4414011832e00240018039000900360078005094e0dc40c7400780021cb438f800d0e2600140048011032e00ec2b78503012a1a7c34c80070bfe1d74244882c80230014253800f0e02087c0088021002a13240de401580221ba400284a70042003c020870080230054006800901a629f40084015801a1c4c00487370006001443d86cd0c3e069437486c10f3a14ec38080150e460b9c47a4015800a129c007821f00060a84185815a8027101c398400d800a129c007807104b21c7c006873712e21c8c22987c3065e0a52006c005094e003c0048003089201c40d388da8017123c0024009800a129c00782b90006001400680090026002c1878455154a1c4c11980dd00ea20243fd84b514ea1a3434a81ff04261e7430f893d013228d43af40138e3e0014009800f12e22a92009c71f001a003c552801309aa01c4389800505ce08cc00188ff079a1b641dd861f0c56026400d40138012003c005830f0572158a004c73700260014297853b0012094c18d800f08aa1c4c27089ed049e00ca009c07500131cdc007800d001201c438980050026138401787170e8a1a4c0d584250d9a06840f0861f04e5004e004831b000a140c27080030a76003c0a1854d06fa1a943ce84951245002639b800b001e0ae400483f70e2500261278008801b00343748013001e000c002830b006d004e006831b00261bac37180050a76003c01e871304c213840a1824c8027003c0018005007a1cdc0098701061600d2009c003000a003c03e400d8dd22aa4005c0010e5900260078aa48003000c20780090e3e1ba400283d100021ca413a8a4d0005002600183d1002a003c01e871310120f6c00286990add000e009872d002e003c004800500021ca40c4800b003a1cdc1258003001a006200ec2a104d20aa41c8810108f5002e007800900060064389801f0016005a00cc00f0012000c389800500021ca400b82fd0e3e08c40c480270e02008c39b853b11122a8a00bc00f000a00240018723002e202438980190e6e29ec3a94019801e001400087290056003c00480030e46005c389800500021ca40c484970c2a188400e871f04ea006400f8736803b005c007800900061c4c00282e71145005e007800900061c4c00280010e52062401381650e020b9c01187370e3201fc3a2400d9012001429d81de80130024006802e80131c8c012871f02ca1ba40048005001a0074389809b002d0076391854b000a00043948183001e0ae41368719003a1a3435280050a0628ec28b81f9035e0cd41678200803b001400087290e461e7400288ff059e0072012c00f001a2a8c004854b0e321ba439180250e26026c09040258e4600242a580050e3214ec01280430d1a1b042e24025800a0004394800d0059005e53d87768013003c00280010e52003415c80090e6d003600b8031001a059438f8025000a00040bd8728802f00c400b84e1000a113429d854d0d821d9c2b740178062003400280010e52003c380801700521c4a00bc0170dd100c6006800b8016003c00280010e521cdc23d82690335002e00280010e52002c39b400d8e46003401880250e4600c4226800d000a151c00980010e52003c12c803f0aa61b04021871f04da252412440438c421dbc002403f89c200c6391800d000a0004394800f0dd200c40cb84970c2a186c3aa84b5001e00140008729006208cc31684d50e6e0dc4134839312c6101401f804309c6135c002854700021ca400787310e3e032c232833b059e0f0c1464043800a0004394800f02f2062c23281d8807f0374002862d0c42003c042883f02fe10b2018c71304b21cdc1348060801b003422680310e26027c0a34031800a0004394800f007a1c0412c821f08221cac22e80e103ae00c41d5400d800a0004394800f0dd200fc49286150c3618b43aa840502ca003427184d7046600142a3800f05ce066421681e7038d003600282e70faa003201fc713007e1cda015c2b9001100a613c8452803309a42154013800a129c00980630031004e007801308aa0066015871280270064009800f000a13840158713007a1c7c0148723046e0b9c3a287df0d8211c43108255008500a6007802b0e260064014854b05420e9c00782a107be0d3c022845103b6088c0254045801e06da014c019001e00ac389825908aa1c7c00284e1001e00f40148723046e0b9c3a286c10c420234021c85b0e6100a600783a7005100ce281868d0f761e7435482f0805f003c551402b8026045c00cc00f003100a600783df03d223dc0ed40138e0200140098029094e00cc007827f08c100a600284a7001e0014374816500e21c4c00c84e1002e2a8c391874505ce01fa00bc00514f60692009c013094e0012009c013001e00140c4827f027e005c06184a900461c640b287370e2608c44ec86c10d8e18b43ce87bb00521c8c173842d1276050421d80f5046a12d2014c005001e062413f80230e6e14ec1508467059e23d2011c2690949004e0028001001e004c39480198e6e0dc42094013801e1ca40388713001e00144ec86c10d9a187c00982a102ca1ba43a881a5010e0f9a009c7130c421e743168005001e1c8c0098164802f003c15c80eb070d005639689210e02)) (q (ReplayFast.packedGroup 2 0x3600380110e6e000c549800500ea003c25384550e26003439184970a8e29bc30a4011801e0014253800708aa1c4c03a800300221ba400a872b06b6212c0094015800e003c00284a708aa1c4c03a80110dd2000c004887b0d961a1c366861f032e112429d859f0682005c398835d08ea0464167801908c6) (q (ReplayFast.packedGroup 1 0x343744003800a003c2538503000601d422a8713032e00240df87230a8e08cc005873108ea25f412d86d90da6187c3ae824512a2247c04e84e3131d) (ReplayFast.packedGroup 0 0x10e5a001c00887370006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296178 : (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) p2296178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h50 h56 h58 h60 h64 h66 h73 h113 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u52 := (R u56 (R u51 (R u50 Z2648 50) 51) 56)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z1191 56),(R u44 Z2224 44),Z3517⟩,⟨(R u1 Z396 1),(R Z1443 u124 124),Z2409,Z3756⟩,⟨Z635,Z1586,(R u56 Z2810 56),(R (R Z3996 u60 60) u124 124)⟩,⟨Z798,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3300,Z798⟩⟩,⟨⟨Z158,Z1220,(R u37 Z2290 37),Z3572⟩,⟨Z460,Z1528,Z2463,Z3801⟩,⟨Z688,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2919 57),Z4050⟩,⟨(R u50 Z884 50),(R u101 Z1934 101),Z3335,(R u50 Z884 50)⟩⟩,⟨⟨Z267,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2341,Z3617⟩,⟨(R Z514 u3 3),Z1544,(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3873⟩,⟨(R u7 Z723 7),Z1712,(R u57 Z3112 57),(R u7 Z723 7)⟩,⟨(R (R Z1020 u82 82) u83 83),Z2052,Z3388,(R (R Z1020 u82 82) u83 83)⟩⟩,⟨⟨(R u7 Z336 7),(R Z1366 u28 28),Z2368,Z3670⟩,⟨Z574,Z1563,(R u56 (R u50 Z2764 50) 56),Z3942⟩,⟨Z771,Z1822,(R Z3208 u125 125),Z771⟩,⟨(R u7 Z1135 7),(R (R Z2165 u105 105) u108 108),Z3449,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1196,(R u44 Z2230 44),Z3525⟩,⟨Z441,Z1447,Z2418,Z3763⟩,⟨Z652,Z1591,(R u51 Z2824 51),Z4001⟩,⟨Z803,(R u37 Z1906 37),(R (R Z3316 u120 120) u124 124),Z803⟩⟩,⟨⟨(R Z163 u3 3),(R Z1231 u120 120),Z2299,Z3578⟩,⟨Z482,Z1532,(R Z2483 u108 108),Z3828⟩,⟨Z701,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2925 57),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u51 Z935 51),(R u101 Z1939 101),Z3351,(R u51 Z935 51)⟩⟩,⟨⟨Z293,(R (R Z1335 u82 82) u89 89),Z2345,Z3632⟩,⟨Z529,Z1550,(R (R (R (R Z2694 u114 114) u115 115) u120 120) u124 124),Z3877⟩,⟨(R u71 Z740 71),(R u50 Z1729 50),(R u57 Z3124 57),(R u71 Z740 71)⟩,⟨(R (R Z1049 u5 5) u17 17),(R u57 Z2070 57),Z3401,(R (R Z1049 u5 5) u17 17)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1391 u83 83) u89 89) u123 123),Z2372,Z3691⟩,⟨(R Z594 u108 108),Z1568,(R u56 Z2768 56),(R (R Z3957 u60 60) u124 124)⟩,⟨Z775,(R Z1841 u52 52),(R Z3233 u64 64),Z775⟩,⟨(R u7 Z1143 7),Z2170,Z3469,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z1200 56),(R u44 Z2238 44),Z3534⟩,⟨Z447,Z1476,(R Z2434 u103 103),Z3778⟩,⟨(R Z675 u30 30),Z1597,(R u56 Z2869 56),Z4019⟩,⟨Z875,(R u37 Z1910 37),Z3321,Z875⟩⟩,⟨⟨Z186,(R u57 Z1239 57),(R (R Z2325 u105 105) u125 125),Z3593⟩,⟨Z493,Z1536,(R Z2487 u108 108),Z3833⟩,⟨(R u7 Z707 7),Z1641,(R u57 Z3011 57),(R (R Z4144 u60 60) u124 124)⟩,⟨(R (R Z992 u28 28) u52 52),(R u56 Z2025 56),Z3372,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1339 u82 82) u89 89) u122 122),Z2351,Z3647⟩,⟨(R (R Z545 u67 67) u73 73),Z1554,(R u37 Z2716 37),Z3881⟩,⟨(R u71 Z748 71),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u71 Z748 71)⟩,⟨(R Z1100 u30 30),Z2117,Z3424,(R Z1100 u30 30)⟩⟩,⟨⟨(R u71 Z366 71),Z1423,Z2382,Z3716⟩,⟨Z599,Z1574,(R u50 Z2772 50),(R (R Z3977 u60 60) u124 124)⟩,⟨Z780,Z1851,Z3237,Z780⟩,⟨(R u7 Z1149 7),(R u44 Z2179 44),Z3500,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z141,Z1209,Z2276,Z3566⟩,⟨Z454,(R (R Z1497 u85 85) u125 125),(R u44 Z2442 44),Z3786⟩,⟨Z679,Z1604,(R u56 (R Z2882 u52 52) 56),Z4035⟩,⟨(R u50 Z880 50),(R u37 Z1914 37),Z3327,(R u50 Z880 50)⟩⟩,⟨⟨Z258,(R u57 Z1251 57),Z2333,Z3613⟩,⟨Z500,Z1540,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3854⟩,⟨(R u7 Z716 7),Z1655,(R u57 Z3015 57),(R (R Z4166 u60 60) u124 124)⟩,⟨(R (R Z996 u28 28) u52 52),(R u56 Z2030 56),Z3382,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1362 u28 28),Z2361,Z3663⟩,⟨(R u44 Z555 44),Z1558,(R u56 Z2755 56),Z3886⟩,⟨Z762,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3200,Z762⟩,⟨(R Z1126 u85 85),(R u44 Z2130 44),Z3439,(R Z1126 u85 85)⟩⟩,⟨⟨(R u71 Z370 71),Z1431,Z2394,Z3746⟩,⟨Z615,Z1582,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3982⟩,⟨Z794,(R Z1866 u108 108),(R (R Z3260 u123 123) u125 125),Z794⟩,⟨Z1182,(R (R Z2218 u105 105) u108 108),Z3509,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1193,(R u44 Z2225 44),Z3519⟩,⟨(R u1 Z398 1),(R Z1444 u124 124),Z2411,Z3757⟩,⟨(R (R Z646 u69 69) u73 73),Z1588,(R u56 (R u51 Z2811 51) 56),Z3997⟩,⟨Z800,(R u101 Z1891 101),Z3306,Z800⟩⟩,⟨⟨Z160,Z1222,(R u37 Z2291 37),Z3574⟩,⟨Z462,Z1529,Z2465,Z3823⟩,⟨Z690,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2921 57),(R (R Z4062 u60 60) u124 124)⟩,⟨(R Z885 u17 17),(R u101 Z1936 101),Z3337,(R Z885 u17 17)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1312 u28 28) u58 58),Z2342,Z3618⟩,⟨(R Z515 u3 3),Z1545,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3874⟩,⟨(R u7 Z725 7),(R u50 Z1724 50),(R u57 Z3116 57),(R u7 Z725 7)⟩,⟨Z1025,Z2055,Z3390,Z1025⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1388 u83 83) u89 89),Z2369,Z3677⟩,⟨Z575,Z1564,(R u56 (R u50 Z2765 50) 56),Z3943⟩,⟨Z772,Z1831,(R (R Z3209 u122 122) u125 125),Z772⟩,⟨(R u7 Z1137 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3452,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1197 56),(R u44 Z2232 44),Z3528⟩,⟨Z443,(R Z1469 u30 30),Z2420,Z3764⟩,⟨Z654,Z1592,(R (R (R (R Z2855 u103 103) u115 115) u117 117) u120 120),Z4002⟩,⟨Z804,(R u37 Z1907 37),Z3317,Z804⟩⟩,⟨⟨(R Z164 u3 3),(R Z1232 u120 120),(R u101 Z2304 101),Z3579⟩,⟨Z485,Z1533,(R Z2484 u108 108),Z3829⟩,⟨Z702,Z1633,(R u57 Z2928 57),(R (R Z4111 u60 60) u124 124)⟩,⟨(R (R Z938 u3 3) u17 17),(R u101 Z1941 101),Z3352,(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1336 u82 82) u89 89) u122 122),Z2346,Z3635⟩,⟨Z538,Z1551,(R (R (R (R Z2695 u114 114) u115 115) u120 120) u124 124),Z3878⟩,⟨(R u71 Z742 71),(R u50 Z1732 50),Z3158,(R u71 Z742 71)⟩,⟨Z1076,(R u57 Z2074 57),Z3405,Z1076⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1393 u83 83) u89 89) u123 123),Z2373,Z3696⟩,⟨(R Z595 u108 108),Z1569,(R u56 Z2769 56),Z3958⟩,⟨Z776,Z1847,(R Z3234 u64 64),Z776⟩,⟨(R u7 Z1145 7),(R u44 Z2172 44),Z3471,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1201 56),(R u44 Z2241 44),Z3545⟩,⟨Z450,(R (R Z1494 u85 85) u89 89),Z2435,Z3780⟩,⟨(R Z676 u30 30),Z1598,(R u56 Z2875 56),(R (R Z4031 u60 60) u124 124)⟩,⟨(R u50 Z877 50),(R u37 Z1911 37),Z3322,(R u50 Z877 50)⟩⟩,⟨⟨Z187,(R u57 Z1242 57),Z2329,Z3596⟩,⟨Z496,Z1537,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3835⟩,⟨(R u7 Z710 7),Z1644,(R u57 Z3012 57),(R (R Z4150 u60 60) u124 124)⟩,⟨(R Z993 u52 52),Z2026,Z3373,(R Z993 u52 52)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1341,Z2356,Z3651⟩,⟨Z546,Z1555,(R Z2722 u49 49),Z3882⟩,⟨Z758,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z3183 u30 30) u58 58),Z758⟩,⟨(R Z1102 u30 30),Z2122,Z3427,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z367 71),Z1425,Z2385,Z3727⟩,⟨Z602,Z1579,Z2773,Z3978⟩,⟨Z787,Z1857,Z3247,Z787⟩,⟨(R u71 Z1163 71),Z2188,Z3501,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z152,Z1210,(R u37 Z2278 37),Z3568⟩,⟨Z456,(R (R (R Z1498 u85 85) u89 89) u125 125),(R u44 Z2446 44),Z3787⟩,⟨Z681,Z1606,(R (R u56 Z2883 56) u64 64),Z4041⟩,⟨Z881,Z1931,Z3328,Z881⟩⟩,⟨⟨Z261,(R u57 Z1254 57),Z2335,Z3614⟩,⟨Z503,Z1541,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3861⟩,⟨(R u7 Z719 7),Z1656,(R u57 Z3106 57),(R u7 Z719 7)⟩,⟨(R (R Z1017 u82 82) u83 83),(R u56 Z2031 56),Z3384,(R (R Z1017 u82 82) u83 83)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1363 u28 28),Z2365,Z3665⟩,⟨(R u44 Z559 44),Z1559,(R u50 Z2758 50),Z3939⟩,⟨Z764,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R Z3205 u122 122) u125 125),Z764⟩,⟨(R (R Z1127 u82 82) u85 85),(R u44 Z2132 44),Z3443,(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨Z386,Z1432,Z2401,Z3752⟩,⟨(R Z621 u5 5),Z1583,Z2806,Z3984⟩,⟨Z795,(R Z1868 u108 108),(R (R Z3263 u123 123) u125 125),Z795⟩,⟨Z1184,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3510,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1194,(R u44 Z2227 44),Z3521⟩,⟨Z410,(R Z1445 u124 124),Z2414,Z3759⟩,⟨(R (R Z647 u69 69) u73 73),Z1589,(R u56 (R u51 Z2813 51) 56),Z3999⟩,⟨Z801,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R Z3311 u120 120) u124 124),Z801⟩⟩,⟨⟨Z161,Z1225,(R u37 Z2294 37),Z3575⟩,⟨Z478,Z1530,Z2470,Z3826⟩,⟨Z697,(R (R Z1630 u30 30) u64 64),(R u57 Z2922 57),Z4070⟩,⟨Z922,(R u101 Z1937 101),Z3339,Z922⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1313 u30 30) u58 58),Z2343,Z3619⟩,⟨Z525,Z1546,(R (R u51 (R Z2618 u49 49) 51) u52 52),Z3875⟩,⟨(R u71 Z733 71),(R u50 Z1726 50),(R u57 Z3117 57),(R u71 Z733 71)⟩,⟨Z1032,(R (R Z2058 u103 103) u120 120),Z3395,Z1032⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1389 u83 83) u89 89) u123 123),Z2370,Z3689⟩,⟨Z577,Z1565,(R u56 (R u50 Z2766 50) 56),Z3944⟩,⟨Z773,(R u44 Z1833 44),Z3211,Z773⟩,⟨(R u7 Z1139 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3456,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u56 Z1198 56),(R u44 Z2234 44),Z3530⟩,⟨Z444,(R Z1470 u30 30),Z2427,Z3775⟩,⟨Z656,Z1594,(R u56 Z2862 56),(R (R Z4014 u60 60) u124 124)⟩,⟨Z805,(R u37 Z1908 37),Z3318,Z805⟩⟩,⟨⟨Z184,(R Z1233 u120 120),(R u101 Z2311 101),Z3589⟩,⟨(R (R Z487 u66 66) u73 73),Z1534,Z2485,Z3830⟩,⟨Z704,Z1634,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R Z4137 u60 60) u124 124)⟩,⟨Z970,Z2011,Z3353,Z970⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1337 u89 89) u122 122),Z2348,Z3642⟩,⟨(R (R Z540 u67 67) u73 73),Z1552,(R u37 Z2703 37),Z3879⟩,⟨(R u71 Z745 71),(R Z1734 u33 33),(R (R Z3179 u58 58) u64 64),(R u71 Z745 71)⟩,⟨Z1077,(R u57 Z2076 57),Z3408,Z1077⟩⟩,⟨⟨Z360,Z1421,Z2374,Z3710⟩,⟨(R Z597 u108 108),Z1571,(R u50 Z2770 50),Z3964⟩,⟨Z777,Z1848,(R Z3235 u64 64),Z777⟩,⟨(R u7 Z1146 7),(R u44 Z2175 44),Z3475,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z1202 56),(R (R u44 Z2244 44) u60 60),Z3563⟩,⟨Z452,(R (R (R Z1495 u85 85) u89 89) u125 125),(R u44 Z2436 44),Z3783⟩,⟨(R Z677 u30 30),Z1600,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4032⟩,⟨Z878,(R u37 Z1912 37),Z3324,Z878⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u57 Z1245 57),Z2330,Z3609⟩,⟨Z497,Z1538,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3837⟩,⟨(R u7 Z713 7),Z1653,(R u57 (R u51 Z3013 51) 57),Z4151⟩,⟨(R (R Z994 u28 28) u52 52),(R u56 Z2027 56),Z3375,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z1355,Z2358,Z3654⟩,⟨Z547,Z1556,Z2753,Z3883⟩,⟨Z759,Z1765,(R (R (R Z3184 u30 30) u58 58) u64 64),Z759⟩,⟨(R (R Z1123 u82 82) u85 85),Z2126,Z3433,(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨(R u71 Z368 71),Z1426,Z2388,Z3732⟩,⟨Z605,Z1580,Z2799,Z3980⟩,⟨Z790,Z1860,(R (R Z3258 u123 123) u125 125),Z790⟩,⟨(R u71 Z1165 71),Z2196,Z3503,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z153,Z1213,(R u37 Z2281 37),Z3569⟩,⟨Z457,(R (R (R Z1499 u85 85) u89 89) u125 125),(R u44 Z2448 44),Z3789⟩,⟨Z683,Z1614,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4043⟩,⟨(R u50 Z882 50),(R u101 Z1932 101),Z3331,(R u50 Z882 50)⟩⟩,⟨⟨Z262,Z1288,Z2336,Z3615⟩,⟨Z509,Z1542,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3866⟩,⟨(R u7 Z720 7),Z1657,(R u57 Z3110 57),(R u7 Z720 7)⟩,⟨(R (R Z1018 u82 82) u83 83),(R Z2033 u39 39),Z3385,(R (R Z1018 u82 82) u83 83)⟩⟩,⟨⟨Z334,(R Z1364 u28 28),Z2366,Z3666⟩,⟨(R u44 Z564 44),Z1560,(R u50 Z2760 50),Z3940⟩,⟨Z768,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R Z3206 u122 122) u125 125),Z768⟩,⟨Z1129,(R Z2142 u58 58),Z3445,Z1129⟩⟩,⟨⟨(R u1 Z389 1),Z1434,(R Z2404 u39 39),Z3753⟩,⟨(R Z625 u5 5),Z1584,(R u56 (R u51 Z2807 51) 56),Z3990⟩,⟨Z796,(R Z1869 u108 108),Z3293,Z796⟩,⟨Z1187,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3512,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u56 Z1195 56),(R u44 Z2228 44),Z3524⟩,⟨Z440,(R Z1446 u124 124),Z2415,Z3762⟩,⟨(R (R Z651 u69 69) u73 73),Z1590,(R u56 Z2815 56),Z4000⟩,⟨Z802,Z1905,(R (R Z3315 u120 120) u124 124),Z802⟩⟩,⟨⟨(R Z162 u3 3),(R Z1230 u120 120),(R u37 Z2296 37),Z3577⟩,⟨Z479,Z1531,(R Z2482 u108 108),Z3827⟩,⟨Z700,(R (R Z1631 u28 28) u64 64),(R u57 Z2924 57),Z4072⟩,⟨(R u51 Z926 51),(R u101 Z1938 101),Z3341,(R u51 Z926 51)⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2344,Z3620⟩,⟨Z526,Z1547,(R u51 (R Z2620 u49 49) 51),Z3876⟩,⟨(R u71 Z739 71),(R u50 Z1728 50),(R u57 Z3118 57),(R u71 Z739 71)⟩,⟨(R (R Z1046 u5 5) u17 17),(R u57 Z2067 57),Z3397,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1390 u89 89) u123 123),Z2371,Z3690⟩,⟨Z586,Z1566,(R u56 Z2767 56),Z3945⟩,⟨Z774,(R u44 Z1836 44),(R Z3232 u64 64),Z774⟩,⟨(R u7 Z1141 7),(R (R Z2168 u105 105) u122 122),Z3458,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1199,(R u44 Z2236 44),Z3531⟩,⟨Z446,(R Z1472 u30 30),(R Z2432 u103 103),Z3776⟩,⟨(R Z673 u30 30),Z1595,(R u56 Z2863 56),Z4017⟩,⟨Z809,(R u37 Z1909 37),Z3319,Z809⟩⟩,⟨⟨Z185,(R Z1234 u120 120),(R u101 Z2317 101),Z3591⟩,⟨(R (R Z488 u66 66) u73 73),Z1535,(R Z2486 u108 108),Z3832⟩,⟨Z705,Z1639,(R u57 (R u51 Z3010 51) 57),Z4138⟩,⟨Z971,(R u56 Z2023 56),Z3359,Z971⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1338 u82 82) u89 89) u122 122),Z2349,Z3645⟩,⟨(R (R Z541 u67 67) u73 73),Z1553,(R u37 Z2710 37),Z3880⟩,⟨(R u71 Z746 71),Z1749,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u71 Z746 71)⟩,⟨(R Z1098 u30 30),(R u57 Z2080 57),Z3412,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z363 71),Z1422,Z2375,Z3713⟩,⟨(R Z598 u108 108),Z1572,(R u50 Z2771 50),Z3965⟩,⟨Z778,Z1850,(R Z3236 u64 64),Z778⟩,⟨(R u7 Z1148 7),(R u44 Z2177 44),Z3495,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1203,(R (R u44 Z2247 44) u60 60),Z3564⟩,⟨Z453,(R (R Z1496 u89 89) u125 125),(R u44 Z2440 44),Z3784⟩,⟨(R Z678 u30 30),Z1603,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4034⟩,⟨(R u50 Z879 50),(R u37 Z1913 37),Z3325,(R u50 Z879 50)⟩⟩,⟨⟨Z247,(R u57 Z1248 57),Z2332,Z3610⟩,⟨Z499,Z1539,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3841⟩,⟨(R u7 Z714 7),Z1654,(R u57 (R u51 Z3014 51) 57),(R (R Z4165 u60 60) u124 124)⟩,⟨(R (R Z995 u28 28) u52 52),(R u56 Z2028 56),Z3380,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z1358,Z2359,Z3661⟩,⟨Z551,Z1557,(R u56 (R u50 Z2754 50) 56),Z3884⟩,⟨Z761,(R u51 Z1773 51),Z3198,Z761⟩,⟨(R (R Z1124 u82 82) u85 85),(R u44 Z2128 44),Z3434,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨(R u71 Z369 71),Z1428,Z2392,Z3733⟩,⟨Z609,Z1581,(R (R (R Z2800 u114 114) u117 117) u120 120),Z3981⟩,⟨Z791,(R Z1865 u108 108),(R (R Z3259 u123 123) u125 125),Z791⟩,⟨(R u71 Z1175 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3508,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z155,Z1219,(R u37 Z2285 37),Z3570⟩,⟨Z459,Z1527,(R Z2459 u64 64),Z3792⟩,⟨Z685,(R (R Z1627 u28 28) u30 30),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4047 u60 60) u124 124)⟩,⟨(R u50 Z883 50),(R u101 Z1933 101),Z3333,(R u50 Z883 50)⟩⟩,⟨⟨Z264,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2339,Z3616⟩,⟨Z512,Z1543,(R u51 Z2613 51),Z3868⟩,⟨(R u7 Z722 7),Z1658,(R u57 Z3111 57),(R u7 Z722 7)⟩,⟨(R (R Z1019 u82 82) u83 83),Z2048,Z3386,(R (R Z1019 u82 82) u83 83)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1365 u28 28),Z2367,Z3668⟩,⟨(R Z567 u28 28),Z1562,Z2762,Z3941⟩,⟨Z770,Z1818,(R (R Z3207 u122 122) u125 125),Z770⟩,⟨(R u7 Z1132 7),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3446,(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z392 1),Z1437,(R Z2406 u39 39),Z3754⟩,⟨Z628,Z1585,(R u56 Z2808 56),Z3991⟩,⟨Z797,(R Z1870 u108 108),Z3294,Z797⟩,⟨(R u56 Z1189 56),(R (R Z2222 u105 105) u123 123),Z3515,(R u56 Z1189 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296178 ok2296178)
