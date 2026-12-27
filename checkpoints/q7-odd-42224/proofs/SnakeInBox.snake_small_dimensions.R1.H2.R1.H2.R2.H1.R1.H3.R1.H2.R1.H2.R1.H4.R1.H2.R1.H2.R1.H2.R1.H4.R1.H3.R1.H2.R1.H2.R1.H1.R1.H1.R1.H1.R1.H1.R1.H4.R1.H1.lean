import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (lf 155653) (lf 3691405331) (lf 1044961022799544484) (lf 10470088732)) (node (lf 1433759) (lf 139100906021021) (lf 131407344681134) (lf 12080971828)) (node (lf 10268876937) (lf 15906480325) (lf 1711436586065690716) (lf 13423370312)) (node (lf 95119098552453) (lf 14832853147) (lf 3522871) (lf 95119098552453))) (node (node (lf 4630814725) (lf 169328347742228) (lf 57731273498697) (lf 1695751)) (node (lf 1220629) (lf 1630403) (lf 811059) (lf 12483657786)) (node (lf 6241361941) (lf 6510223433) (lf 17249042656) (lf 13893173320)) (node (lf 127004935774371) (lf 105180088500219139439820828) (lf 3490133) (lf 127004935774371))) (node (node (lf 1122439) (lf 135802505339063) (lf 1117020815994978472) (lf 11543969816)) (node (lf 99516339626131) (lf 125908377182341) (lf 8121147447) (lf 109963242962996)) (node (lf 253981) (lf 1531270608053633044) (lf 3326217) (lf 16912449615)) (node (lf 1400875) (lf 1826911) (lf 3285391) (lf 1400875))) (node (node (lf 86321394720901) (lf 1414162721943142426) (lf 7315693645) (lf 11544002588)) (node (lf 10256524826167014998022) (lf 647245) (lf 1153058410315186360) (lf 125356540198966)) (node (lf 15235063971) (lf 1646745) (lf 3178789) (lf 138555109113976)) (node (lf 1062952877763674252) (lf 15504023779) (lf 3219847) (lf 1062952877763674252)))) (node (node (node (lf 1204357) (lf 12148170915) (lf 61029808365607) (lf 1409159)) (node (lf 9731940489) (lf 139100905906333) (lf 909417) (lf 1597608)) (node (lf 1269787) (lf 15906480269) (lf 141304224768237) (lf 14227767363)) (node (lf 125905424130181) (lf 53332555817045) (lf 3547567) (lf 125905424130181))) (node (node (lf 13221568645) (lf 846777897163571348) (lf 8121032805) (lf 14228185172)) (node (lf 46732801122323) (lf 46734412161093) (lf 2023651) (lf 1409103)) (node (lf 990895282651873420) (lf 5704933395) (lf 3227907) (lf 126457259802696)) (node (lf 127005875298467) (lf 139103053766869) (lf 3277149) (lf 127005875298467))) (node (node (lf 1122313) (lf 9076653868811560468630) (lf 7449960547) (lf 10201096216)) (node (lf 99516339658901) (lf 1630279) (lf 16712130791) (lf 123157382692916)) (node (lf 6509797401) (lf 990909030104334484) (lf 3260687) (lf 126458065109076)) (node (lf 102815948431523) (lf 15101321435) (lf 3359091) (lf 102815948431523))) (node (node (lf 112710479093893) (lf 105015911211163) (lf 130307900350637) (lf 10469531676)) (node (lf 12282175639) (lf 1695949) (lf 8389615707) (lf 12482797626)) (node (lf 1351717) (lf 15101239449) (lf 3309863) (lf 1351717)) (node (lf 12819226795) (lf 15504007331) (lf 3441021) (lf 12819226795)))) (node (node (node (lf 1335431) (lf 12282388627) (lf 9076870068535266394278) (lf 12214919222)) (node (lf 1812111379) (lf 105015844192414) (lf 1007735) (lf 14228455508)) (node (lf 102814874558611) (lf 778319) (lf 1153060608667254972) (lf 15301640259)) (node (lf 125906229436549) (lf 53332555767885) (lf 3408201) (lf 125906229436549))) (node (node (lf 11074183301) (lf 1499191) (lf 136904835916005) (lf 15301927012)) (node (lf 46730922074117) (lf 55530236715013) (lf 2056371) (lf 15302230116)) (node (lf 253975) (lf 1794259) (lf 3293443) (lf 14228774996)) (node (lf 128104447402149) (lf 139103322218701) (lf 3514795) (lf 128104447402149))) (node (node (lf 92918464454789) (lf 101717107875993) (lf 15906726115) (lf 13892780056)) (node (lf 117108525670533) (lf 1646665) (lf 2023607) (lf 138550545711156)) (node (lf 1335331) (lf 1843413) (lf 3211543) (lf 126458870415456)) (node (lf 1053937981860438178) (lf 1585320401457348688) (lf 3375481) (lf 1053937981860438178))) (node (node (lf 647199) (lf 9224227824150620029082) (lf 130307497500845) (lf 13892812828)) (node (lf 1677910037) (lf 1925327) (lf 1007675) (lf 13893058618)) (node (lf 1315106069256880132) (lf 1794139) (lf 3391797) (lf 1315106069256880132)) (node (lf 1071961176664260774) (lf 59930430971941) (lf 3383707) (lf 1071961176664260774)))) (node (node (node (lf 873787397950718084) (lf 169328347856932) (lf 9076870067985174806694) (lf 1105987)) (node (lf 10134659219) (lf 581699) (lf 1007715) (lf 16644374648)) (node (lf 981871590655615122) (lf 1827023) (lf 210014909153374) (lf 16644595832)) (node (lf 56628540137507) (lf 68725987057693) (lf 3260747) (lf 56628540137507))) (node (node (lf 73735) (lf 11437512780695877238806) (lf 128108608430249) (lf 16912449543)) (node (lf 46732801122309) (lf 125908377215173) (lf 1126035161941164210) (lf 100067638165556)) (node (lf 12819095707) (lf 51132995624981) (lf 3449251) (lf 15302516836)) (node (lf 1044928033423917192) (lf 121510330736797) (lf 3457381) (lf 1044928033423917192))) (node (node (lf 110511187435657) (lf 136901614280873) (lf 7315742821) (lf 126454038577176)) (node (lf 7822230218758660702340) (lf 128107132035271) (lf 25233924214) (lf 12214460470)) (node (lf 2886000675) (lf 1843401) (lf 3522841) (lf 136354743648356)) (node (lf 130303739125901) (lf 7181475939) (lf 3473785) (lf 130303739125901))) (node (node (lf 1433745) (lf 103916399665309) (lf 1957999) (lf 126454307012636)) (node (lf 10268893333) (lf 1053962173398220994) (lf 16980598971) (lf 126456320278586)) (node (lf 99517413499043) (lf 6376087579) (lf 3522869) (lf 99517413499043)) (node (lf 3557187619) (lf 13134568226422339960868) (lf 3539327) (lf 3557187619))))) (node (node (node (node (lf 286739) (lf 3959840803) (lf 1062975421309026468) (lf 1376263)) (node (lf 1695903) (lf 103915996946589) (lf 131407076245678) (lf 12215189558)) (node (lf 12416393365) (lf 13758931085) (lf 208915598884972) (lf 1695811)) (node (lf 125905692598437) (lf 14967070875) (lf 3359035) (lf 125905692598437))) (node (node (lf 9463472261) (lf 101716973740197) (lf 8121032807) (lf 1105999)) (node (lf 29138736029715) (lf 1728707) (lf 679987) (lf 1409091)) (node (lf 121506572230805) (lf 123709085524113) (lf 17249009888) (lf 116561655005256)) (node (lf 100617059377319) (lf 105181121531399715726917660) (lf 3539285) (lf 100617059377319))) (node (node (lf 1237127) (lf 9076653869361651925158) (lf 1925227) (lf 98966247473176)) (node (lf 117108525670547) (lf 8412670172896167502018) (lf 974951) (lf 12080242740)) (node (lf 253977) (lf 12544200348022960848916) (lf 3162383) (lf 16913129596)) (node (lf 163831125205026) (lf 6510338139) (lf 3441009) (lf 163831125205026))) (node (node (lf 95118293082253) (lf 1414197357163462698) (lf 8389501005) (lf 98966515908636)) (node (lf 100615582834835) (lf 745551) (lf 2056315) (lf 126456051843126)) (node (lf 11476983971) (lf 2039961) (lf 3260709) (lf 11476983971)) (node (lf 8707709974640019669132) (lf 15772459235) (lf 3375485) (lf 8707709974640019669132)))) (node (node (node (lf 1335429) (lf 12148170899) (lf 108203214782563847118798918) (lf 12080021511)) (node (lf 114358941221000) (lf 105015911309487) (lf 909393) (lf 13423149128)) (node (lf 32437539397651) (lf 1695823) (lf 1153060609606910140) (lf 14228676692)) (node (lf 99517413499013) (lf 68725987057755) (lf 3178821) (lf 99517413499013))) (node (node (lf 10000375941) (lf 828761849185206420) (lf 7047258185) (lf 15033171975)) (node (lf 29139004497941) (lf 55530505183301) (lf 2023603) (lf 1695916)) (node (lf 8117414155484147122316) (lf 1745107) (lf 3252619) (lf 136352864600136)) (node (lf 127005875364007) (lf 121510733455517) (lf 3318163) (lf 127005875364007))) (node (node (lf 40133852209157) (lf 101717107974313) (lf 7449960491) (lf 13087473688)) (node (lf 99516071190661) (lf 12027736546106338197510) (lf 16712130743) (lf 125356405981236)) (node (lf 794653) (lf 1728711) (lf 3293455) (lf 136353669906516)) (node (lf 129204227498147) (lf 1008928926708908190) (lf 3391859) (lf 129204227498147))) (node (node (lf 112711552966797) (lf 138001528610971) (lf 139104127639725) (lf 13087506460)) (node (lf 12282159251) (lf 1679555) (lf 8389615675) (lf 13087752250)) (node (lf 55528894275619) (lf 16711950537) (lf 3195179) (lf 55528894275619)) (node (lf 16040452267) (lf 15772442787) (lf 3473789) (lf 16040452267)))) (node (node (node (lf 1335443) (lf 12550824099) (lf 8781695141208057757862) (lf 12482723847)) (node (lf 5570207763) (lf 105015844126878) (lf 974947) (lf 15033761888)) (node (lf 120407060603027) (lf 909391) (lf 8255299679) (lf 15302418532)) (node (lf 8412526040113757855906) (lf 68725987057749) (lf 3490121) (lf 8412526040113757855906))) (node (node (lf 13221798021) (lf 1396146124410372118) (lf 128108608659657) (lf 15436144742)) (node (lf 46732801155093) (lf 55531042086981) (lf 1859795) (lf 15436447846)) (node (lf 778271) (lf 1728659) (lf 3318163) (lf 15033172047)) (node (lf 128105521160357) (lf 123709890863261) (lf 3375461) (lf 128105521160357))) (node (node (lf 92919001325701) (lf 136901614297257) (lf 15906726059) (lf 116558433779736)) (node (lf 117110136348821) (lf 12101532530700077023300) (lf 2039929) (lf 102266795671606)) (node (lf 2617548835) (lf 1745097) (lf 3227927) (lf 136354475212896)) (node (lf 1053944579064430763) (lf 1153045214564942032) (lf 3408249) (lf 1053944579064430763))) (node (node (lf 148439304486918) (lf 9224227824150619963546) (lf 139104127393965) (lf 116558702215196)) (node (lf 1261021641035644936) (lf 1794243) (lf 8255135803) (lf 116560715481146)) (node (lf 95119098552483) (lf 6376104027) (lf 3424565) (lf 95119098552483)) (node (lf 1466419) (lf 13134568226422340206660) (lf 3408255) (lf 1466419)))) (node (node (node (lf 1089541) (lf 169328347856916) (lf 1908841) (lf 1597575)) (node (lf 10403094675) (lf 680003) (lf 1007699) (lf 16912810108)) (node (lf 981886983952621714) (lf 1958095) (lf 210014909087838) (lf 16912449603)) (node (lf 1324087979878400006) (lf 68725718556749) (lf 3342667) (lf 1324087979878400006))) (node (node (lf 188423) (lf 1396180759362191382) (lf 136904835899561) (lf 16912539772)) (node (lf 83418980732527781374738436) (lf 125907571875973) (lf 2023543) (lf 102266661453876)) (node (lf 14966579355) (lf 46734814781461) (lf 3482023) (lf 15436734566)) (node (lf 8560118005452542083208) (lf 139103053717661) (lf 3506533) (lf 8560118005452542083208))) (node (node (lf 110512261243017) (lf 136901614182553) (lf 8389501035) (lf 136349643374616)) (node (lf 1237015) (lf 128106595147913) (lf 206716307161192) (lf 13893025846)) (node (lf 6644097059) (lf 2040033) (lf 3195163) (lf 138553766936676)) (node (lf 130303739076749) (lf 6778806307) (lf 3506553) (lf 130303739076749))) (node (node (lf 1695889) (lf 139100906021045) (lf 909419) (lf 136349911810076)) (node (lf 10268893321) (lf 6241755205) (lf 16846250171) (lf 136351925076026)) (node (lf 125905692565667) (lf 104576584825608357357961242) (lf 3359031) (lf 125905692565667)) (node (lf 3557187603) (lf 1062977070778040516) (lf 10200743943) (lf 3557187603))))) (node (node (node (node (lf 9518817198302440767492) (lf 12282405043) (lf 1062977070777794724) (lf 1376391)) (node (lf 1695919) (lf 139100905971885) (lf 7449976937) (lf 12483625018)) (node (lf 12416393353) (lf 15906611405) (lf 208915598884956) (lf 1597519)) (node (lf 99517145063557) (lf 9224371956933029675162) (lf 3522875) (lf 99517145063557))) (node (node (lf 10000343173) (lf 101716973625493) (lf 7047274569) (lf 1695879)) (node (lf 46730922074131) (lf 1859779) (lf 13651140118577370775602) (lf 1597612)) (node (lf 846763051944411276) (lf 1728595) (lf 3162371) (lf 123158724870216)) (node (lf 127005338443943) (lf 139103322218715) (lf 3359067) (lf 127005338443943))) (node (node (lf 1368199) (lf 9076653869361651925142) (lf 7449976939) (lf 100065759117336)) (node (lf 117110136283283) (lf 7822338331541218279556) (lf 974903) (lf 13893009460)) (node (lf 794655) (lf 1531274456545656852) (lf 3211535) (lf 123159530176596)) (node (lf 163834346430498) (lf 6510338079) (lf 3457393) (lf 163834346430498))) (node (node (lf 112710479126669) (lf 1414197357163462682) (lf 68726792429645) (lf 100066027552796)) (node (lf 10268893331) (lf 876623) (lf 1024123) (lf 136351656640566)) (node (lf 15235080355) (lf 15101239497) (lf 3309861) (lf 15235080355)) (node (lf 1062952877763625100) (lf 15369789603) (lf 3391869) (lf 1062952877763625100)))) (node (node (node (lf 1597573) (lf 12550856883) (lf 108203214782563847118798886) (lf 12080701492)) (node (lf 1204243) (lf 105015911309471) (lf 893033) (lf 1376335)) (node (lf 10404368998033204142098) (lf 663631) (lf 1153060609606779068) (lf 15033172035)) (node (lf 125906229502117) (lf 68725718605909) (lf 3342663) (lf 125906229502117))) (node (node (lf 11074117765) (lf 846776247694688404) (lf 66527500738633) (lf 15033491552)) (node (lf 46731190542357) (lf 55531042054213) (lf 2056419) (lf 14228488276)) (node (lf 990895282651824268) (lf 14698586323) (lf 3260675) (lf 138551887888456)) (node (lf 8486285992611741450374) (lf 139103053766813) (lf 3342687) (lf 8486285992611741450374))) (node (node (lf 1188963496369373188) (lf 101717107974297) (lf 109412288176133265261609002) (lf 109961363914776)) (node (lf 117110136316053) (lf 15503794375) (lf 2023655) (lf 126455917625396)) (node (lf 794649) (lf 1630359) (lf 3326223) (lf 138552693194836)) (node (lf 129205167038635) (lf 1843297) (lf 3539315) (lf 129205167038635))) (node (node (lf 918820095555379332) (lf 7010609527555859234970) (lf 139104127590605) (lf 109961632350236)) (node (lf 6715326495144419672198) (lf 1794253) (lf 1007723) (lf 109963645616186)) (node (lf 55528894275589) (lf 15101141145) (lf 3309867) (lf 55528894275589)) (node (lf 12819226791) (lf 1876069) (lf 3539325) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 9076843046387410583718) (lf 12483354682)) (node (lf 1812127763) (lf 105015575691422) (lf 974931) (lf 15302197348)) (node (lf 120409073885339) (lf 1712335) (lf 1720442135784570974) (lf 15436636262)) (node (lf 8412526040113757855876) (lf 53332555767837) (lf 3195211) (lf 8412526040113757855876))) (node (node (lf 7231862348606289805445) (lf 1396180759362289702) (lf 128108608659625) (lf 16643981319)) (node (lf 29139004465157) (lf 55531042021381) (lf 1859763) (lf 16644407416)) (node (lf 6375596055) (lf 14698569875) (lf 3350935) (lf 15034081376)) (node (lf 828755251310133384) (lf 139103322218653) (lf 3391845) (lf 828755251310133384))) (node (node (lf 110512261111941) (lf 136901614297241) (lf 9224444023324234498218) (lf 123155503644696)) (node (lf 117110136283269) (lf 12101532530700077023240) (lf 206716307161192) (lf 12214362166)) (node (lf 2885984291) (lf 2040021) (lf 3277079) (lf 138553498501216)) (node (lf 1053944579064422562) (lf 1859683) (lf 3424633) (lf 1053944579064422562))) (node (node (lf 1187975) (lf 9224218816401005428890) (lf 1067481769849749676) (lf 123155772080156)) (node (lf 84122774184073) (lf 1925315) (lf 16980599019) (lf 123157785346106)) (node (lf 99517145063587) (lf 6241869907) (lf 3473717) (lf 99517145063587)) (node (lf 3691421747) (lf 13134568226422340206628) (lf 3441023) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 7047274597) (lf 13422362631)) (node (lf 10403111059) (lf 811075) (lf 1007667) (lf 12081004596)) (node (lf 1286173) (lf 53331750395977) (lf 210014640652382) (lf 16913031292)) (node (lf 1324114368157466630) (lf 51132995575837) (lf 3391829) (lf 1324114368157466630))) (node (node (lf 319495) (lf 105015777091751) (lf 128108474212521) (lf 85772107743256)) (node (lf 86321931657363) (lf 125908377247941) (lf 991351) (lf 12080144436)) (node (lf 12819095703) (lf 1531274456545771588) (lf 3514795) (lf 16643981391)) (node (lf 1044936279962468488) (lf 139103053652125) (lf 3359079) (lf 1044936279962468488))) (node (node (lf 7379382255801213173892) (lf 1116994424628740264) (lf 68726792478821) (lf 138548666662936)) (node (lf 30238247673875) (lf 13490495625) (lf 25233924200) (lf 116560447045686)) (node (lf 11208532131) (lf 1843353) (lf 3277083) (lf 136354877866086)) (node (lf 846771849111306380) (lf 7181492323) (lf 3539321) (lf 846771849111306380))) (node (node (lf 1302663) (lf 103916399599773) (lf 909415) (lf 138548935098396)) (node (lf 12416393367) (lf 7315628109) (lf 16846119099) (lf 138550948364346)) (node (lf 125906229436579) (lf 14967087323) (lf 3408183) (lf 125906229436579)) (node (lf 3959873587) (lf 1062977070778040484) (lf 10201653272) (lf 3959873587))))) (node (node (node (node (lf 1106053) (lf 12550840499) (lf 1892455) (lf 1409031)) (node (lf 927837191354318982) (lf 139100905971869) (lf 909421) (lf 1376323)) (node (lf 828746454143238280) (lf 14832738445) (lf 208915598770268) (lf 1695939)) (node (lf 125906229469349) (lf 1810525) (lf 3350935) (lf 125906229469349))) (node (node (lf 11074084997) (lf 846777897163571364) (lf 66527500755017) (lf 14227767303)) (node (lf 29139004465171) (lf 1613893) (lf 2056439) (lf 13423181896)) (node (lf 990895282651873428) (lf 6107603027) (lf 3195139) (lf 125357748158536)) (node (lf 127005875314855) (lf 123709890977949) (lf 3195229) (lf 127005875314855))) (node (node (lf 1630343) (lf 9076626847213796245654) (lf 7315742763) (lf 102264782405656)) (node (lf 86321931657349) (lf 8412634141899923931268) (lf 7986798647) (lf 116560312827956)) (node (lf 237593) (lf 14295802005) (lf 3244303) (lf 125358553464916)) (node (lf 102816082665643) (lf 12913153249393756454942) (lf 3482023) (lf 102816082665643))) (node (node (lf 95118293049477) (lf 11585104749883086422042) (lf 139104127639781) (lf 102265050841116)) (node (lf 100615985504407) (lf 12175328519692063703106) (lf 8389615723) (lf 138550679928886)) (node (lf 8338730055520019054755) (lf 16711950549) (lf 3227943) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 15772475619) (lf 3416479) (lf 11745452199)))) (node (node (node (lf 1204359) (lf 12282388643) (lf 9076870068535266394310) (lf 12214255623)) (node (lf 1543675923) (lf 105015844192430) (lf 1657385143260479568) (lf 1695912)) (node (lf 102815008792731) (lf 647239) (lf 1139548160517701820) (lf 15033983072)) (node (lf 125905692565637) (lf 68725718605853) (lf 3375433) (lf 125905692565637))) (node (node (lf 13221601413) (lf 846777897163456660) (lf 8121032777) (lf 15301640199)) (node (lf 29138736029701) (lf 46734143692805) (lf 2056403) (lf 15033794656)) (node (lf 253979) (lf 14295916691) (lf 3285391) (lf 14227767375)) (node (lf 8486322024707295297670) (lf 139103322218709) (lf 3490145) (lf 8486322024707295297670))) (node (node (lf 84122371432581) (lf 136901614297269) (lf 16040960235) (lf 10201194520)) (node (lf 99516339626117) (lf 8486430125394151096454) (lf 16577781943) (lf 136351522422836)) (node (lf 1297089471254331416) (lf 1108007568218308758) (lf 3178773) (lf 125359358771296)) (node (lf 129205167022243) (lf 6510338141) (lf 3252619) (lf 129205167022243))) (node (node (lf 918828891648401540) (lf 9224227824150620029098) (lf 139104127590573) (lf 10469629980)) (node (lf 1253401) (lf 1794255) (lf 1007707) (lf 12482895930)) (node (lf 1315079680977813508) (lf 16711950489) (lf 3375413) (lf 1315079680977813508)) (node (lf 16040583343) (lf 59930162520101) (lf 3359103) (lf 16040583343)))) (node (node (node (lf 1597603) (lf 1482805) (lf 9076870068535266164902) (lf 1597447)) (node (lf 5570256915) (lf 565315) (lf 974899) (lf 15436415078)) (node (lf 120409073868947) (lf 1695943) (lf 210014909153390) (lf 16643981379)) (node (lf 1368103) (lf 68725987057741) (lf 3244363) (lf 1368103))) (node (node (lf 1105927) (lf 1396180759362289686) (lf 136904835915945) (lf 16644104312)) (node (lf 46732801187861) (lf 97926090784102505085681668) (lf 1728691) (lf 16912842876)) (node (lf 10671579287) (lf 1744981) (lf 3416479) (lf 15301640271)) (node (lf 1044936279962468516) (lf 139103053717709) (lf 3424613) (lf 1044936279962468516))) (node (node (lf 92919001391241) (lf 101716973658265) (lf 1941613) (lf 125354526933016)) (node (lf 7822122132367603810436) (lf 12101532530700077006856) (lf 206716307161192) (lf 13087719478)) (node (lf 3422855203) (lf 1745049) (lf 3293463) (lf 126459138850916)) (node (lf 95119232770189) (lf 6913040483) (lf 3449251) (lf 95119232770189))) (node (node (lf 1302673) (lf 103916399665325) (lf 1135037413930401964) (lf 125354795368476)) (node (lf 101715094462613) (lf 1925339) (lf 16980599003) (lf 125356808634426)) (node (lf 125905424130211) (lf 6241869851) (lf 3506485) (lf 125905424130211)) (node (lf 3959857203) (lf 13134550210374361710628) (lf 3506559) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 1387137825643986964) (lf 66527500755045) (lf 13422878792)) (node (lf 7748434236364146507923) (lf 1614019) (lf 811091) (lf 12215222326)) (node (lf 1946378261) (lf 5436448841) (lf 17249042680) (lf 13422420040)) (node (lf 100616656707747) (lf 68725718556701) (lf 3424597) (lf 100616656707747))) (node (node (lf 581639) (lf 105015777091735) (lf 1117020816129196200) (lf 11275534360)) (node (lf 99516071190675) (lf 125907840311429) (lf 8121147495) (lf 13087703092)) (node (lf 14966841503) (lf 1531274456545771540) (lf 3547567) (lf 16644694136)) (node (lf 1044936279962452104) (lf 9298167940976811344076) (lf 3359083) (lf 1044936279962452104))) (node (node (lf 7379454313395251101828) (lf 1531963) (lf 8389501029) (lf 11275567132)) (node (lf 30238650343447) (lf 8560226109437932765320) (lf 17249018041) (lf 123157516910646)) (node (lf 11476967587) (lf 2040009) (lf 3178785) (lf 138553901154406)) (node (lf 1062952877763674276) (lf 6913024035) (lf 3187075) (lf 1062952877763674276))) (node (node (lf 1433735) (lf 139100906021037) (lf 7449960551) (lf 1409192)) (node (lf 101715094446217) (lf 14832738501) (lf 2072701) (lf 13422362691)) (node (lf 99517413531813) (lf 14832853203) (lf 3424567) (lf 99517413531813)) (node (lf 3691405347) (lf 8707908163813707907236) (lf 10469212167) (lf 3691405347))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x622e0c689003116fe35280188b631c0400c45ab8e0e00622d3c7050031161e30b801885e70bcc00c42a185420062151c2a300310bae1758018853f0a7c00c42a5854a00622a0c5870a8101ce2d58072800b16ac002452d8b8214b22b1c5c10ac5159e2e785668aa7173c2a945958bc21652293c5e10a4d16962f085a68a8f179c2a345938b62164a2a5c5c70b8911362f8844c86f717c41bd44a58b9a12922a3c5cb094911362df844c86f716941bd40738a9601ca298c54700e5001629880048a5b14b400248038076207a180c00d06011f9e10687e687bf0a741ef41eb863607aa1ffc43507fd1fee23588028fbb08343ee47c784121f1a3f5c1fd0fd5066e01e819a833b00f40ce43c786220f1a15bc297056d013601c804c859700fc16540e1807603823dfc2090f7d0b1614f82c480bf010402f405d808201720d6c045035906be02281ae87970c641e542c3853e0b0a163c29f058d120618d848089070c6c24142cf85420b3a091c1230ff504ee18c813a813b010c04e485b8df2109c3764573899a0b3420745498a9201ca0f8c39f0ae506960d281f08a4f149c002458980a206d22c2c5890b09160e2f885828bab0f940b345c98be21722148c1c904dd0a3e27d826e8397072c0b3408185220204147459d907215ae3c885d08893175427284488ab717842ad856b021a000c0e245798bba174c2c485e70af2167440dc81b04350c1e182830703c11ede3db85048c2b1bc430a4857841a09f442b4859841a215e27d81cd04dd215625f87a08bbf0cec19e45438a8601ca2afc3e1099a10622a1c5430bbe157a3b5c5f10ed515ce05b857290a713942824851832e08d22a4c5c10a9109ce22b81e484db09cc258826c909f018c092484d816618f2425c0670302078a19dc49f06760fda1ffc18307c20ffa424c31b062e105a423c4790a2d211634584270d2d175e2ea85d30bae179c2f4859d0a0a126c19e484387c2103a2a7c0550a9d20c624b8495106115ce2b9821a9083139425e85378a6e141230ac615010d15ce2b984498892141241fc1730392077241ec1c902cd20ee08881269073139428c483780c604b2292c5df0a4a001241ac1a700b606f21bfc127024a0dfc18383be90670964117483184361e2e3c5833e905f13642e985e70b3a02dc40d8768905b0cac1a4459b89d60e6428242e78b360b9a415c20704ee08b22f2c4570a1d14de29b85e4905310a422f87f709b9209e259841887bf0f741ef8774904b0e4c19f482389360cfa410c1f50431207e06f80dd0a55207615688129037128c19f47b78b3e0cfa2dcc3f30f6e16e22acc45f0a0514fe29f85588a8b151403947858f0a086a40cc4731009205e0c6822c902b03ac12345978b2e0b9a409c3d707e52046156842b07f1203e1568344901b02cc1a0480b897e136e21384da8ed31da426c48098ed21372403c2bd080516662d4852f85ce14bc2cc480580d60792401c27f039a078a180c7f3031206ec1fe8401060200a4162480181d2091a219c3e1099a0b3421984148ed31da410d47ff886a06da11cc03b007a08e23fec76904311fd61d487f4832b02cc11041938326002c0ca47fb81360e0408c47f98852117c3b747f78eda140a2a7c189037502ee00280bb0a4a177c2a747f5865a0d223f9c189058210022f7c5ef0be215ba3f8c4bd09ad1fbe0fb82188893175c2f441eb889e12040f781eb04dd0e0e222844907e504ee09d838307951fb6059821b0a3b128c1a0451b8a3a124428d47b989e2098a2d0c497093a146229cc4bd09b1087e29c821f093a128c28283430b3f17a429ec5d70b3d14e62b985770a7214f42f485a10f711fae26282368fd3127428247e78fba021c3f2c10f051a09c23eec1c70fb91f8e166834e8b2b165417347e188ae1f7e27285028fbb0a2c13747db830e08aa3ecc5230a191f5e27882648fab072413a47d3852a09c23e8c76909b11f3e29c85d509b11f3606082288f971e442f147c987c20fea3e3c28502f208b23e2c18d0f8711bc1fe47bf82f21efa29bc5370ba613623e0c17f0f7f0a14113453b8b72135c29d85d88f7b0e7c3ddc4eb0a091ee61a1849b0a091ede2e385ea8f6b0ae420047b3833e083c12347b187ae107c1fb45b58bce16d23d7c175044d155e10482268a6714cc2ab47ad8a72175426b45518aa21eae2f0855a8f53082c05f82288f4f11bc28547a58bc215aa3d1c4b10a1d1c2e385801884b7096c12b86ce8f43108c26b479f8c521cc404345b78bae16da375c6eb0c2a00623cec07305ce15142f085948f370eec2864799899210c427045af8b6216ba3cbc20b018a08a22c0c53f0b011e5621d83fc8f27052c33647918be217ba3c7c4f9097104de2eb85d481db0f8421a8410813b04dc04e80ec8aff175c2bf478d8a7e15e23c5c7830aed1e261cf85048b931724252478781a608b22a6c58d0a6b01cc29a854c8f0b15e426d853f0bb91e0e29e85a08f0307dc10d477f8bce17922dec5f10b7915ee2f8857a8a57001403985270bc21512294c0050a5614a23bec3f50aea1dee2e385b88ef307d410d47778bce16723bac00505ce14a42e785968ee714e42b9477189d6140a3b7c50309ae1db62f285e70ba51dae2bd82368ed3174c2b8c5e70ae11d9e05b821a8ecb1bb437b86f3055a0cf217ac2f500311d8e21484230ead) (q (ReplayFast.packedGroup 6 0x24563fe84dc8b170d0424fc49f07e5149607c8246871f0e3c48a42b78a4a162c15b476d8eda1f7a417c395105d24a621484d6924f121c1f9492582d605b43188527014e086a491c16b0a51243648685028f971f2c28b49218efe0e4c429491f82d60862352c4630d492476104820b0dd5246e2f985b507e5246605280b10a4d245e1c6879c8b230fcc2c882d2922b13a428249138a0a140c17e838b0b2d15fe272857d0afe1dfc2fa89118a0a0f3c41c490f88be0fe2486c49907e5242e1108219015e18c2484c5450a62149c31880a30435241e26582530876138240dc25311c51e2e059878b0bda17a43c6853d10351e2e05987e90a0a217c24d878a920b16dc2f487de920305a4110445b88b62402481c6a50f3a2406273850291ff11ec3ce48fd87ce1202019c025006206ea014c029006606ea229c43b030606da0eac18100ce07940ee845303a923ee20e83f491f310dc20b48f78e26117c3e587de91eb083c26781a9049123ce0b4822c91e3143c25683fc91df126c28c48ed869a1052474c4ed11d123ae23e87130a3613b443348e989de1e72473c0c9045123961f384b891c323841ad814d0de9238e264843709c123861b1864691bf1bc41d483b70e15237612c88d291b705b410e429184260a4246cc215022209c246bc4c5016e192a46ac4f10df9234e0bf820704ee089a468c5710eee1fb2100c205049a091a0e7c1cf02cd07fe0ff82010a4d233e066882a8bd71dec2f58502919b0d1443c82a90f39232e33087cd0b61232633280cf0b9d231e14180c10459231612782050455230e1cf88408fef1fdc26c4537872614da460c56b0a3122fe06780c10b95080e10183db0a8d04be0978264917b0f641f948bb83fa037c11b48b9899e0fa40d484108b33082c2f343a18b320e8245bc6750182033c00c48b58736118c28048b3861a0c441e848b18416173a457c29b052e0cf211cc2390c1d221e1868313091d21f639b87110c5e1e723e2c68510fa18fc348869b110e1f14342868103ee02cc44d47c5883610a421186950d2e0f843e2867e913712f43b448878d2218fc443869b09ba17743c688970d02226c288850d09ea13dc43f84730cfd226e142867e910f221c34847e3899a1f8a443c63f09ba17743c6869b112e1a0444d80a1015a197c443867e913713742e987770ba21e44301868d09a612f4278889b0a4614641e688a0915b019c01a489b8ba21e4425e889a911721ec44584610b2922ae3a18017001a00542f848a987821462300c7310c011c5627b84f50ca2003438a486389ea13dc43148a78c62165a38ac65109ea13dc38a480582f2201400b437386e60cfc297c5a90a5d229606080cf0bcd223e44781fd0da9228e14282870cc10a9615182a5097116a619f82fb068114be29785a9074522861b9866a913f0a6c14b8340913b11bc287489b89e2224a1b9c32706e60cfa44cc3cd0a45225e059878086f70c9c1c483c306f5225627881350a31224e099851891230c4c1888514911f0a6c14e85c8911b13c41e28518911721ec1fc82b30b2921f643e869891130a9c01a487f8d1e21fa443c2870d1e049c09687c700d6019c2df820b022608b400a81db09ea143a442c4790821220e0c5822e91030534349487d90fa18fa43fc00d002e00542df487d829a0d6c349487b88b20f641fa4879864e0e2419f487789ea119c2874601801a1802387c00d0e1d00e601d803901e516462da859090eb1ddc40748638d8a218a439c14d10e3051c33a486f8db6005c00680150b9d21b6278871290d7093c434c205044d0b9e1c4839105cd1f9e18e88668e330b241694713898611f428b470b801a1c4a2b6c00d0e15157639f87e70e31071603985490ada15740e2810d04cd219e1e183c50f39209e413834e8e3b003438e486586520cfa431c017002a00342e64861819e03042f0485f8166086a42ec0190f9b082c3e6481f800a15b40e247e78a1a144427a84f708e6003238ec015002e16c22a8c10d0aa2038238cc50d0a2213d427b84730e151c5600b80150bcd1c4e00b80150dd51c3e00b80150b89180600b86008e17005c00a85e08a9b0c3c2a682988e0f13c428c4705898a08d2380c68d0d0e14aa36bc27d00c6077235fc70d0e6618ac29546a588b61e72344c4e50ba2174c3c8877f1072141409983730cd70f1c254c5350b59039e10681c902e6067c0b384a9048e090c073828b010e015c0da428f83920a3c00b43238646022a325c1f50c3e086c2b8857c8c67085410982f28c6307e40fd85288c0b13f4302827084db043c146826c8c53117c34a46178c2e188e10982748c3f07d411b461b83ea08d230bc4fd05e61814304c21504e9104e20984a9082d181608b82f28c0300542e541c7838e072416580868ac3149429485610b2e11940b845fd84fa1f9a00cc62d003117c631d85f08bcf17f42f345e18c6e17822e7c6110b9d173630685cc8b9718a438545c78c66172a2e2c6010b8d170631885c48b7f18142e045b18c1216fa2d5c61f0b610be631282f88b4f188c2d34587806e161a150c04705410b3e18b82ce859718942d54299861e0a6416542f98c360be200bc01705f1003600682f8802b005417c40198e1e00622f8c71d0031179e32580188bc31c6400c45cf8dae00622e6c6bf0031172e38a80188b8f19ac00c45c58e26) (ReplayFast.packedGroup 6 0x324319480180ce031c09647d189f2143a3cac78b0e61167e065822e8a030ab422f833d0b3e1402218c28711cd0b6e21882da8e0b104c39d4633840a0934114462389f21bc43818621061607dc44687ef0f0213c4132801d012224e20e8c207010a020c178826f04e20744091815f0459175e13d82288b870634415423f8222236411f809e8a9f0e4c15685d68a7703a41a744c987322102015c18100560792247c625010601ec16581c702e6077a227c1fd0e0911063c687ee8647107c29d4307862e021418d84b5040a082420781ae85b70c5c18d84c910850b660fa8704851f092c113426d825204b40888255819e0b2a11dc4cd104d08ce1de83ad002d07861f281e0843f05dc0b9847483c305dc3ca41dd827a068c0434151902210ac2db85c30642123a07fc2590f5d016614781c904fa0544005805901fd05460bc81dc801723ec27f827d0022002c31981c9051e188c41f890481ef0324117408b8476125c1194059907a016413e8011001618cc0e4828f0c4623ec341883d02a218a40fa84e5098a1f7c2f185ed0af61e443c688f911261de410c808f003a153a02cc1c9051e09f40f084cf03520fa447d84ff0fa20044005863301160c1c4b4801709f6113c2fe88b90832016416d832280b3084c13e8011001618cc0e4828f0c4620f40d487d111f613fc0458969060e005c27d85fd03c2113c45c8059043e03dc34880b30c7d087e0e4821307d206a40b3817901ff20f434040f7907a09f4008800b0c66072414786230116084c1f481a902ce1f4447d838702d21a54348868b055a087a02cc059100e110202cc0590645022e13e8011001618cc0e4821307d206a40b38179107a0a3c0f084cf04da1f443118013025204b406c80f7051609ac04381eb11721064400825501fe110416c808a81ef133c0d488f501ee090a4b5c5f30a2d25a618383be91f70044005863311f6257c13e828f107e1a6a4b0c4a1092608d247dc27d03920a3c0f048078996095440047d1851e201c41e88fa87d712f43e88220851f0044005863304fa01ac1f5828e907b068441e48fb84fa004400586330392188c4b083550d3223ec34d4967903a1ff60fa87fc91f71a5431484290edb1db43f8480784fa0044005863311f60a3c03581c9107e0a44256880712c224160ee8169120923ee47d896106aa147a47dc3eb04fa20fc1f5827d039223ec0b481dc91f70fac13e8011001618cc0e4862311f525963ac845f0ec123ee13e8963120914ee29d88fa92c713e43cd462382f6188c0f1480782f611c4403495b88561a52311c46912b50fae0e48011001618cc13e821300d6018c00b83eb0c4613ec09c85fd052a24b40f781db08a92586008800b0c6609f427c83bb0a1e257e239846b002d25760bc892a92b711c400b49058d2a1a6c482869691c7096447143058a160c1428647a38f4608b24acc5710efe1fa410d40b5816a18c23eac28908de13dc287463384fa045427e86330fa923261178227041223224abc18d1255250e08a8128927707dc3b448b1841222c2311c4fb0c4524be27e811504e123fe09c811a88cb02fc13c883a872f11941cb85068b1b04f4121816703d20a4a2a1c0c9128515062a0858c829f150c0a7483d84260fa40b9883c91f3131430f4885832e22121b9c89f06e5039e00880e68013003c0044051899e01420e7c3eb039d104e18b831b0825233649d88cc91430c44450437386220dca155c29705551f9e18887e690cf0c4c47f480585062012380c31110cd0ade14b82b683ab002c0ea40e784a2039a2a7c6030e010a3e109828e8603153c180434d84a60d32424c43510911ed621e87b4903b130426b400989fa0022210c4211039015621e805480a3094c02848c7899223e20e7c213039d153610588c686f713bc1bd403f807e153240ac4d11029244e2688912917f034c45f48a58192229238ec6ab0e391c2e378870a8adb1cfc2b6485b90b61bea48ec4fb125d2386103891c859f011c16746fb91c21bea191c063064524fe0658605830a08aa17bc1cd04e9045e235850a8013045c10a801300120bdc302893f04e9255610885e08b1306042c4454f887a153a4a9c4670a15068e10681a30516090a012c025037d244e19980eb069d0d36265834c8eeb09f4088812a8563117448942ab85560ac43ba413d848e04f41214951827e0d3a4a7c13b069d14562728514929b05d40c282a285bf010c02282468577082c060822a837b06dc01381bc80ab015415d82de9297115c1fd4949834e091a4a3c3df0a8d25160a5863c8f6b061c3da4599906608a40ba81850b311ebe10487ae9283033c4a0494384f208a24a0c1851065241622f8905127924fe0f481d08083010402281bc927b117c47dc3d711f51386270836b0a4124ee14d8297068524e613181550a5524de10789358352091a499c20f054101460d38051102b084440a4051886e069c02881bc869b069c21b88f908220d3425a824690930f840c4817705421052028c437034e01441a68247041e0a8401381b680a301040d38437109223e420a84ad096a0fa41238243054a04f40f78051010d1c3e338870e926312f4460c8c10a71105e39f846708da15b2166c4cd08720b3420b492f89f213f4455492d83d207b40b3455782fa155a19ac33501360e12495c2830f0d1176273845d0a05))) (q (q (ReplayFast.packedGroup 6 0x1a3c12585d10f22097c0194101850e201a04bc0970d5500ce3788085010621b4149873b099e00ca04bc05d0d8a025c37885d10f2215ec18b831b020212d40f984ab040a1b6c11a819708320f4a080c05d0d8a1a3c0128743012e1bc42e887910af61f0412586db03fa08dc11a80db032e035e11d83d2812f1aac012874304f60ba448e82070d1e021404188d302fe092c41581230fa501ee291850a80db09fc3ec405d80ba01b4328814d06a21cd2036c5dd00ba00943a1806d0ce21aac14484d30f1a17443c8858306d21cd431185230f3501b60a3814b0ca20da439a405d8bba1e3401287430e620174355827f05121bc433880b70f01017601282e90e620174378891d09a6174c3bb85dd0f1a1aac08086db09a201ec39c842900da02cc05b80970ca219c429d80d7064a0cf2036c4290bba174c2da878d0ba21e4410d806d093a1284493851680f71774355878d0ba21e44014873b00f61c4c338849d0ecd04062ee878d0ba215ec38240d7804a1d0c174891d070e227439c80a10ba616d43478121025a019c165848f107a115c409873a812f02cc32880a901721c0c310830b055a1c841b68735028a151429885270c62247a03dc0250e8622743d383b50a4501b62ee878d0ba21e4438186210616086c110849d02ae07ec0108529112614c202ec5dd0f1a1fbc0fb8781003a028405b80a90ce217442c180250e86017439a83b5024e04243eb405d8e06188418581450a8a24e43d5852709e604340aa826080671a3c18b831b034e090c25a841880531a3c18b831b099a0f8421a840e804b1aac014868f00ba1cfc01986db004a1ce422f83170636237437884eb0a06178c2bd825500661b6c347802900ba1cfc46e86f109d607f4012873908be140c2f1858304c609942f485b7042e1c0c31083d7083a24f426383f30b9200840aa8097000b00142b2816e80bb00cc36d80250e72117c21484c10ede127427384e902910096355805d0e7e009437882bb091a01ea012c0250ba61dfc3478029030e20ac3f0806c804b017439f80250976136203dc05d0e7e009425d84eb0fed01763478029030e00cc36d8025097613fc16d82590e76139438981e10bf2234c2c086f108a607f4428402589fe1a3c03d81c7087600cc01480d7030e096401281af03760404270805c835f1a3c21d8259030e009416d808505d206bc0b28401068e06fc16e82c483c30b6c347843b010a0bc41748477036e07840d741c78e7e0c5415d86f10e7e0c543478029030e035c355806d08ae1db2036c2770d1e1894041807b05d207940ef802b038e153403642bb80661b6c40e85d30efe17442c184c10e06188418584eb03fa04bc3b7836b0a09035e01986db00521c0c310830b01ae1bc427581fd05761ce4183873f062a130440e876f0ba2174c23183198b061dfc132812f0a0a0ddc4814315862e0c6c20d842310861cea183c68f030e10ec12c822b096a0824105830706020b2a15dc0d70de213ac01986db0d1e0c5c18d845f0a06178c2f4857b0f2204dc07a873f10da095639d88c703a7065c22740d789ca035a0a4c45f00661b6c3818621061610a407a85d10ba615ec2da877f046e2434283813105f61e7206bc02901ae1ce42e186aa81af00a401986db0d1e117c28185e9026e03d439f825901ad03d6214881c81af00a406b868e80670bc417782e900661c2c34780290496035e46986aa806700cc25d84cb099e1cfc39d8055884621b43d685f4806700a4102868f04960e2c39c81870456052420d803304aa067c0db40338d1e00a4125838b0e7208140c3822b029200cc07a82bb0596067c06b403388361a3c18b831500aa00cc39081a7084a1cea0a4c02904be0e2c39c80f50ca20814347824b030e08ac05084e505de0bc417481d3033e095438782bb0596035439881490f7a0e7c3db87350bd212541ad813709aa1cfa15dc3170632244a12ac2bb04a9074e07a82050d1e092c0c3822b044e021417882470132104c14180cf03a6175416544138ca20bbc17882e9028e1c3a06bc2050d1e092c0c3822b00f60b2c06b83e50f6a01740da40f5840a1a3c12581870456032c05f82cb033e091c07a81b48717139422f85030bc61e441c583d390da1cea1c5c4e506ce20a439f436f897e1dba1b5c26506ee1a92014c0290d890d9e34781a7086e104a014c0290db61394347836b08be0d9c39c88530bc61e44389873b034e10d4209436b89ca1a3c18b831b0fbe178c3c887130e76069c20988c708361db439f43678e0618841858367028a0e2c35243678d561a3c22f87390306115c27287350a3e1cfc1b7843b05b60d9c32884050e761cc4153871311a217ca014c4e50d1e021417482310afe1cd428f873f07a61e54281845708be1ce4355818308760b6c0f084df06d60d9c20281af00520b123cac4c50bc617b42bd878d0e0b208445c877887a70c5418c83d306de0d9c1c387950ca1147e27f83150632134c28f83d3070e21022bfc4c509ca05342bf86510c36065c1b1873f0e0a17442e987910efe2442090c0a105de0bc4174838702421c3c088827d024d22e600e87030c420c2c30f861b011e04c441fc1530a551c1626b841b08461c12095c0cf00ce04aa413c2a707f108ee18b8319063608ea2f2c3870bc914ee18b83190a75008e092802300bd02d605a8220900f) (ReplayFast.packedGroup 6 0x23fc2094069886e134c07484cf00d20844199836b013e044c00a83bd025a0c24044c5230a2101a6011843700bb1a0434281f70111013e27b84f5001a0ef4034812c804713fc011843709a603a4267820d09f2017402783e90352071c0b384b903260d2c1b3c55f0a460d9a1bdc2ad0b6a1ddc2ef880e862f119c03d405d841a0172027c4d90ba61ddc2ee878d009e174203bc2af0679013e27c820d099e1a0434686870c061a2c2df800700361054030812d024a0e1c1d683bd021221fc1bd844307ce0dac212832502d20cf410c82a9114d008e21b8077062e10dc07484cf05be091c1228107035606a40118293066e0a341bf8087009e17c422cc4e50a6d01de21b80e900ee0c5e0f98211041e0834044c6810d1a1a1c30186850b7e13c400d84d90ed2174418b85dc80ef133c16f8247048a041c0d581a901120a4c011c0770272008a044c28d09f2021c027808908b20a9201fc42f064200fa02fc3bf0455009e03b8107004e017a265c0bf0196178224bc0c90a8608ac1498027092d131e1ab874a892f01dc02f443788a60d8c21b867b06c6052c3a9443786c609440d384cf01d2091c21b8253091f014c08341518f021fbc05480b902a109ae08784cf041a0b7c0dd808704d606ac1214477817a031c2f84475817a031c2e5437f841a038c088837f013d1166088812488a70d8c34c4437899e02f40638253126a1782212c4cf09721054192804f00c2222419e41678352059c47a81cf04d2104a20ac4150fca021a20bc04f00c20b0e0968035077a0b0a20ac4cf03560a2c1244413804a049a207c5230f4d0f4e235807a81d70ccc075809f0276244a1dfc175030a17821c5c24b034e08141f481750b190c2e3d782290616089a1b5c4f511c90d9e27c81eb0a150d6601486808637044404f43178152160c3c6831582a20862177c09102a10a661db82d4809b0b4c16b82990a82013216ac00d002e0bba014c4bd005100fe01f82d4861700c42f042ff85fe0efa183c2c1031e100a180c4c30ebd0be602980c711590bc60c187c285df00542f342e984fe142a136c0c7017a178211dc2ef047505460a289388053054401484c50dc900a6014836304d90b7626184c50dc509b6262864482a300a425d82dd05d21c5c31a865b098609443ae81a701d2091c25a825306c2014c39583570e960bc43ac826d083605441ae875282a305440b481b482a30c841568493097605441fb84790b7610642c9871884db09440d3826d048d0bc621a830085df0ab42dc42e986c600a402882da82a310ac156849302a20fdc23084590b661e44380851a85bb1a641b180290c7d0b6e261865885970eb41de886e858b0eb41de856c857b11cc2b6426d896a069c20a81bd04d90aee22b83fd03061ad2138c42f08521c9a042c33701060212136c2111265098600a800d002e006212ac2c1057a0be400a8017053d03ce05080f284a7083c4aa423f8512227211dc4910ab108ce3a283b50ce50786286846b075a18020eec2890f4d0096012823283a700940ee4059804a0162005c02500150746012895e838f009447d41bf804a2012006c02500190056012801481cf00940734017804a005a0ddc0250bf9021e0128086835f1df410c41a387c20ff208dc125025a0e0408d41218776020c0e68660813716242f04029824212f434c84c30eba068c1ac872b03761d8424a8497035e217c2bb878300521d6421a809a837706bc09084bd0d32130c3ae81a306b21cac05984950922125c0dd86fb112e15bc2bb88310b061e0c1c38265101a00a408482a70eb210d43e4841707920cc427b8384837712f40908699098a1b940d784bb09861d740d183590e56125424b820d09f2217c2bb8783101a00a41538759086a0f843e484b90662105a0d7c4bd02421d2c1a881a3897a04840b7c14d0ea5055e140896282930ea41db856c82430484262835b029a1b7a090c4c302420d6c0a6875082430d6c25d888104a610dc0d38355097a048c1af88150242043437d80b3092a1e040a685770e4a1d3c3c18028821b069c129834d086e08340d188fd0219048e0a68744824321240db409b87c2026a08bc27f0fa10436476824681af15741d883a50ada13d408b409b892a125c059885f0aee1dcc3c185e906821f7c153894a812f1d7439584330eb102163a6867d07720eac455408387760ea41db870e80bb0ccc11f4033841a091a014c2ad1019009601280290e7e130c262873b06ce1b6a014c4bd004b00cc39f8025084610a439d80290e710096019873f004a1372019c3630ca20d6c0a68734804b1a3c18b831b0ba215ec019873f00ba1bc404b873b06ce231c0cb86db004a0ba448e87430d1e0214041829505b21b1412c88dd04f604340e8850e812f00cc39f847d0ba61ddc2e887910e06188418580970e6a0d541af87310e42145c28d83cf11d6126c154833c812f00cc1ad873e80bb00cc39f85d10f2215ec3478317063621b439d8367118e074c36d403380ba1b1404b80330db6026c37885d10af607f411a8197046e036c3c880d6813700cc01287430d1e0bbc042808305d22474103827b0a1e1aac0bf882b052a09bc138829103b2026c1368118821b00943a1827b040e1a3c17882e911a60432019c0250e861a3c17882e9049608143e080330de2247413d850f021b089c0c384748067)) (q (ReplayFast.packedGroup 6 0xd84075410182ea061400c40eb859e094426887b301d602fc065801881d7081407586050031029e02b802300161b24074875309b2174c3bb85dd0f1a17443c8875104a213441ab83610f661d141678725084e041c05087810dea08340ae8341055e040433a80a7101205040fc86be8203040405e8018820f094426887b301d6123c00c405781d2015a043c175030a172a02fc5af0bb5015e043800b0046015c1b082cf040a094426887b3099603ac02f405780ae021a03dc0a10455015e102800b04a2008c268835706c21ecc16f82cf00ae01ec1e0834f1226253415180cb045501ee08387490e4619cc21384d50e12189c39785d1004e1e441cc85190e9a13c403d86f2820f041c0a58678820f041c2fa813709aa109c3c941078a32146c2788313023601ec33386ed10b6184c37481068237146c18988390e3618e4396867d084e041e1ca802709a9015e10280c900ad021e04384c706c203a4043800b00460b3c08d81610782041a0b1c01d03ee13c42e8858305de09920b0c25109a20d5c1a787b3096e11d402b411b86ae1052083c25109a20d5c3d9847500ae136410685d10de61e443834101818e015a075c21101d5021e1b080230016040404380a101d213440a882cf020e046c21384d50ba2174c3c8877702ba0cfc1ca86630ed20f3c2d0415d864a126c454834e810f008c043800a82a3052c33d413b8932144c206411b8d8220bc33641078d9a20bc33c410181d20b3c1288087014202f40638101041e08340d482528203134416f8245048e067c2f082a305e606a41a7828d0795021e07484d1059e094402b81f3096e0844107820d069e0f0404383910712041c08086c10e56187438f85ab0dda1da400d84f109b20ce405489470ba5041e3ae86f909e22302080c2510202109c26a85d10f22041c38386ea820f094424740878202041c043848f0b55041e24785c6810f021c26d4101891e1782043c5d30bb61ddc2d788af1166041c0298587004d015e07484d104a20b7c122824701d6067c0f6810700a6015c1518951010d002e349845306fe002c34d839300460d84422844909a9002e00581010227052c32f407b849a081413d8229044e03e4100815d054901961b1875280c30f7423f854712d5002e005845280bb13e4174403f906e021a005c00b007e1d5426c862b0e661a22027c67309921d3201fc00b0d3611641bf40278bb616bc2e8879107a214640a2831d11d1002e074800b0d25009627c82810fb1004e0078111109e021a005c02309a20d5c1b082cf108a13742e88791001612dc106834f0782146427886bb02261bca005c357035613440098247004609140f681ad06ae1a043488113001619fa009c02306c2211426e85db0b5e0b3c1ab84d10206004c25b8211041e0d3c33f81ab078204ec1448127024a0e1c03383d1064216aa009c10300460d8442284dd0ba61ddc2e88791059e0d5c26986810d2220bc32f8151004a0194009402586ae1a441b08681105e197c0a8810300460b3c075810509a616fc02e804f09a21f9401f828b004e0182009c67f09a201ec009824902ca009203dc4af09ea0582012c4b90662074403d401381d6134411e811b002600940b18293027e04e41a784130966072a0b1c1e9125a077c259845102c30d3c09d8412804b05ec0b0815f03b612e42878325070e00943b2845509e2211a032c4d1001613e414080650492058c1374065850213e43f2801109a208f414580870326073c2098025022a01940964193850213e40c9816109720cc40f3812d10ee0196032801683cf0a0427c8317004906ae0a5866307ce19ca0b3c3ad024d046e08d81390249018614082cf000e021c20b8061024a00d409d8115057e0d3c00684b308ce10fc1fe403f849209bc0f381ac804f0a0427c802d024a04b408a83bd001a0c5c1e981928047133c0118027034e00fa07dc18b0031009e267802301d208040d5824d02ce0d841ab80fb086e1a4c07480270296110c3394027849a081412282a50526147c013822a8a3f02fc065849782961712152c24d040a0b7c13d84f90c6602fc06582a481f703ec0d58023099e093410280c901d20d841228497020d13ce275853681f7133c011803f81d20802011c023034e10dc267803f0d921ccc386862b09b217442ee85830f1a13cc33a80fb0dea047e0fb84f10f02047c13240fb84a200cc07d81b509c205a405a44f3807e008c12881a701d220540b3851f003100fe01184f3084a00fc21b44f3804613cc12881a701d220540b385cd0a3f031c24744f3886e008c01fc14509b2176c2c98251034e133c20380e906c22054123816703e61da405081070092014c01f85aa8047008c34944e1828214c2053c1fb014e1da226fc27f1139008e1b0802288ef20bc221c4590cf902d605a82188047008c21b868107ce0dfa212c14b0cc510560a5867287cf20bc32f402380460dfe1ab8690804710dc011806902a30a2433f411389b217743c685d10b061a3434386030d0a07dc2788150804710dc07480230142040c05e80c702ce06a426c81130ba6248423b41a98b9a24ec3754167899e24da089c4cf041a00cc27c82df03520a92011c437004601a622c869a804710dc26c85d10f2203a4267802300d20fa410781a911ea004c25c834b083211e428b84f10d09004e00984f509ee) (ReplayFast.packedGroup 6 0x10c2046c25711cd013613d814b0cce01341e7815c809b14e42e887910af600ec2e987770262008e17b8023067e0b2c111402385ee023c16f400189fe009c00080230c4e1c24397874b0a720584379814b04fe19cc0e380bd08ea172c0c7836105dd008e15f800106c2008c026814b0cf602343ac816b02da046c3958759055a18d438b80ef02e21de42b785770f221e0c4078341079e23ba0b8c0a90a5a15540a280e082371d640b6816b0c6a1c5c39e864b028a02a4295408d88de0a2404482c509ea046a026c36100460afc000802701de02340b8872b0eb20ab431a873d01de20842bb8783028a01320b8c1f509fe235c30f867b0afa0a242b8821d0fde028437d81c7017a0bbc2f0408d8c6a1cf4237808d104215dc3c1814b028a19ec14485310112154c1c381e6811b187c2be85711041008e1b082bf000213fc01380ef105e14e42e8857b0f2200ec0b882f705fe008c37f866d02c20a2437682f3038e02f406385aa804705a429c85d10af623e42e98777042e03bc174808d01520ca41a082a7055a06a401181c705f21702174c5390ba21e4417b82e885ff1ff429c42f786260c4428d42f389fe19b437681c7017a16ac177c053030207b2174c5390ba215ec01d814505bf0384165c5530a6105c629c85d10af60b6447c81f507da1ff40a98769028a02e405480e102e2158c2aa400180021ab2163c2ad035501362a4855501c2088c054834080030afc07783610d4e1ad429c85d10af620bc33086a90c0e1a8c0b086a1050213e447c85d3009a1ac40e881ab02d605b4000404d8d6a20bc33086a90c0e1a8c29c81610d420a0427c82c680031ad421685db0b261aa4303800106420132081c281020500062e985b50842179400041ab885a16d40d542c78fb20eb41de83170e390afe1b1800b0dba002c37280270d3e0afc161c6b904ae1f040bf82850b3e22c215fc6d90daa183c27f882f0a7219940b082890da6071c05e85cf0302031c03387fb059604b2150c66505420a1c3e682a582ea06142e742a18cca0a1c3e688c88243154c07040fb8cea22dc3e680fb045d046613f84f9096e0cb419781190242073428784730e1d0466137811904e9097638e88770d61094e0c582f480f301e414a424d89ca21041e78930848b219c4748516846b146c28c84ef10cd088e19480e083cf03840548864823304e408c41258196220a05ec4f9050202f410a811104ea0734092812700d60eb400a41dd842a044417b8014831f13e4140889d075a0ef4033818f0ff60032089c7cf0be9039641c88d5126101de2e8857b0076174c3bb80010a8a08dc0ff84a300ed022e05e80e4804f1a4c0138112807700ec01e808a804f0d5c01341cf821e049a0d7c4b10fb1059e12a834880d313e43ec402f805e0b1a013c69306c61a4434c806900160d8434586990d2214e42e985b50ba215ec34186870d1a009c0b380c9049a08bc1148169096206bc34a842d055a06ae3d881ce82cf0d8434c85390c061a1c346868102ce0584342416789f20a042e986910d1606bc34a867f00b2059c06380bd0b7d059e02c8699085a13e414080e50b7e019c3ec8387077a0eb41bd887f02d21fea072c21501c9041610385d681cb03940d540018262151429881dd0aa600040704027804e1a4a081c11502cd03f6103878e804f0d8c013409f88de0172013c00b04ba1a4434c824d0a72176c2c985d30b6a17443c8857b0d06180c343802701fa04140818361099a1a2c04f84b503e612c425b82070446083c11a8685032e13c44988517078211e41a784110592106c0f38695055a0e0c3f382d283cf079c33f409f86c21a2c005825d0d221a641268683004e040c04f8244849b0a1c0344245880e1a3434386910a72174c2e8857b0d2a10b447981cf855a16d41fc837b07ee0bf41c483d903230f6c4b085970ace067204fc6990d2214e42e887910af6002c341802704ba03f408181cf08b20f0434d8287045a06440be809e847b062c1164211825a143c184806e841f082410584b70956238415084f1069e0f0449841ed80ce0b0a0f3c40f006b019c0968125006a0e0417f41dd8ba61ddc45785d10af6149c0ff8329046e023c19f41d18d620ab4353409f899a0f840e8851708f2027c1a582a109720dac27b8015077a11b4044409f899a027c1a7855f008a0a8a0e8c4cd07c2127427184f1046a12e40cb833306960d9c37541cf899a0f8449885a10a36138c11a84790972065c1a5855e804f009c34b415d89e224c2013c02706c21a2a013c0fd02060b44167800b04ba009c34886990d2a202c2a78427055a0f5c2e885d30d361e443bb85b5050e0fdc210816908ae08b43d184ab070e057419e41cb8dca1b7422c86e6804f002c12e86910d32202c22c869b050e009c25381af8fb20ef41d6831710fd009e30186870d1a06bc25884b70fb20d3c1c383c1004d06be04f822d032205f42df41ad850a205a04fc333129e027a0d5c3330635013e23b804e83531d1c365882f0ced067e0b085388327127424c81ae82f707341f1845482cb09fc34e41638bba135a0b0c5dd0f1a1e040b187ee8237148c0ee410784ee1ada053c0830ce5015e22c86d0804717743c686f70c5e1c4439b81630f01002e1b1800b04a2015c05382050046038c07c8101045503ae27885168047015c011800b014e)))) (q (q (ReplayFast.packedGroup 6 0x196c321863f030e059a0c7c2850c81059e31f8643045e08b412581f301f2191205cc46d0a1d021e28b80870a31013602680b880d315c44ac821b071a229a026c04d00d200040b3814d0002059c05985210eaa1394349818f0dbe1de42b787730f2217a40d4c517090e1f7a0c7c4e5120e206c3a788f70ea1059e32786490bf6195432e84e50726214c2f185ed0af61e443c685170a321c4c23c83c50cb218fc1a686450ef20194410404d809a02e63a2800103510136000804d0caa02e4357828910e502e6000804d0caa18ac399887301721bd444b84f103ee15bc0a185830f22099428c83790cd502e608e86af0cea13e40e3862d02ce0eb408a80a90172143a0b3c69309f20164316826103ba059c0c082f482cf13e402c862d04c207743fd806705e900d623580348173019c0ec861681530eb44a1404d829a0132043c3c510cd01361078001009a0a244a2404d841e01a400081670c8e052c31e811d031e05a431f824d0cae05ac02687810ade1e4404381df0c8901362fd86490c9e02e40548529009a17e44468530809b07dc02641df89e2077a126c46f08760ff447883e3077a0eb416a418f89e21fbc2b7863f0f22021c0ef864482cf00044a28001041e18fc0b3818e841f000432041df8e26145c32c84790699072e1f183fc838f0ef40d5c4730a1d063e27c84ff038e143c239846b05aa0454094806703b218242f3415189f213fc0e3889d031e0ef41d681dd0bcd01a600080690246194a034c0690002067c32a87330e1a18ac3a9875501661da4272878b09b2128c1c6839b0ba217742e987910f1a1ddc3bf8221101a1f7c010863102a2165a0cfc14d0cb6116432e4139899e069c076406980d200040b7865a80d3000409c86550e8a02cc26c85dd0f1a225c37a857900d221ca0aec49b09da0dca09cc00109b2174c3bb813902ba067c0d48001105e053431e84d90002193c0b0864700d30a04034419f800213640cf81a9105e21342bc419f8002067c0d4c14d0ca5067e00084d90af202cc09c85d30eee05742ed85af116618fc0b08647050213e40cf864080d30e1c034419f82ce1f62009c013025a019c2f3416789fe071c27c83bd075a077416a85e708d60734425415d85360a5c384880d0c9105462228516827305342fd408f895e13f427d816680cb007430f808f107e186a005c1370a7100061ab8001001604e4032406189ca07d403081510ade178c41087790fbe214c00e80a9071a0e6c2b083df02a612942c082d882a307d42bd87910b920b64204851682731d143aa84e50c561ccc07784d9118604862e887911126053a011c1410045002e1ab800a821713c443685f90f1a161410d812f01c90406080822e80170d8c00540bf841602fc11540278f520062005c0010ea60004013800b02721b2412b810b0dea09ec10387af0f5224fc00c410b8dbe13642e887910b0615ec315873301de13c40fe87eb01b622540ae867504ca13840858120827300043a2800b0dbe13642e8857b0c561ccc07781f50c3e1da409880e5816e053a027c46b04fe00d60e681de804715142988925016900061ab8023000200d41b1874a806b09343a6402386c600d4000800b009e03bc0728023039503963b086e70da214e42e8814b0f2219f413c86fd01ca07f41e780f8809f03bc02784590dca06ac0a8814b0271013e3b086e7105e013c0d5813984fa067a011c0ef003f0e4c42981450bd214f445785e30f220bdc2bd803b0046151425181ff104a007c19e403586c60004013800b006903de4968139052900d60a5803480af02841174035835200d402b408b84b619ec07b86ce80af0d841078057011503de0bf80f68117022c0bf822f014202fc06480cb0b8a19f433d866d0a72155c1c985d310ea19da107c20f0116015c064822f0116061c0b486b50a7217442e9857b0f22116417b871b0e5a0b1c3ad408b8da21164367405784ae015c12d403581de083c0d5819f0116014c063820f01de06ac01a819e841f110c0a84035806a022a0cfc19f09ca0e4c22c85050df6021c2f141ab8d6e116435a419f8ec21c6c31c8741033e1bf2045c08b00b217c422c85e0806b060401a41a98dce1164372404d8f1a1614026400186c600020b8c42b07e503e629c85d10f2215ec01d85d30eee0514011c023046d021e27881f50af6160c3c888f904ca223428c809506f21542026c4f1062900060138001009a1b1c03b8287082901de12b87af0f52172c043859e809b0004013804d00ee096c3678285023501de026802700ee095c0bf8285045e03e40d44077800210941b080010d821af415f85390ba21e4417b857b0ba6013401380ef051205c436582ad035605a403b86bb03ce014c06381ec80ef10b415685390ba21e4417b857b0076174c2da84f1089e223428b8153070601dc29a82e683cf13fc0e380bd0b9905c6144846f01120ef4431840e82371ebc265822f0452082c1df404d857e0004013804d04b61b3c0a8828701921f341df822e809b009c077811b084a05c406d804d04ae1ebc0d48185041e08a405f84968353089c11780cb041d05c629c85d30eee17442bd87eb046e05c413d814b0ccd05c612b81f3127e128c3d78229014202fc19f83950b89046e08d80db0d3a057614380c904ae02341178185041d046e29c85d10af608dc0f9869d04ae) (q (ReplayFast.packedGroup 6 0xf3412881390fbe25940c1803f0df6042c3ae81a70ffd00fe429838709ca1e2433d863701ce09f4045826d05160a3401f41398e7a18d438b84e50bc617b4157879100461c4c28b87590eba11e409c41a3886a068a0cac6590272195a0acc43507c20aea010c73d0c6a1c5c2f685e90f1a14f442f819502b200843f6415983f22422045c20d09ca1e24429867b070e09f442b892f062a15b203dc07b09b2174c3bf84e50ba21e4428b81cf090a1f7a03dc08b028e0c2417487170c6a1cf436786b50cf605fc14183170df60c6c37281fd028608d42bd858300f6113c0ac87b8846b178c11a407b83fa13942bd85830f221fac13287b91072145c06e807a8637092c434431785d21ad4367808b028e0c24043c17f010e20aa137c71307ae246a107c059125e09bc46c81cd0bc215b4033820e8117139418482e9062e0bfc04541cf89ca135c2e887910a2e121c3b7419f82fe067a009c1cf0025022e32d86b50cf6022c367431789ca0ba43c485e30bd21e4409b85170912135c0bc865a84a713b4277849b04a50c56035826d02590c2634d84e505d21a6417fc4d9035317442e987910efe06a217cc4290edd0bd609680670bc10bce27287130bde1de20e1c4e503861c4c2f7889685af1de43b985e90469070e05984e508fa1c4c2f9877f038625620c8c3f3117a0642052c2ad0b220b4c250876b0b1d012e0a18544800b0ab440882d707e6162c02583db014a0012167c0b70046168c2fc8713093613b427781410f3a0acc1ce834280471e3401141df8f961f7a0bac1df02d205d2165c3a505a908a61448510809b197c33f8283059e0b2c02682290eea01ac0ee42ef828614c20c2c27d03090ba61ad801e85cf098c0ac819c859f19fc165882a857f00ec30742af8bc61e4441c82a98266053a135c059025a049c03381110b99070e45a838d02861a942a287a5120616542f185ed07ba11343c681c303f2217a126c0210c6108d627288b50a0a116c0a18916845704440938229874e0ecc0eec1dd09f60052113c8210c3e1de4098c13100c90516103814480d31e2c1cd80b311a20abc3bf845b00d1042e0fb810a841f0ecc09641d9885607620efc42b0456076605081d882eb10ac0ba41d988be0ab428185e90a7a16dc2c541af8d161a54314895b055a05d428181690bd2231429e85b70142162a0c5c49f0685061641b826b024d05e61ae801e82eb0ab422f85eb121d059e389856b10a9022e141808a82bf1a6c2df84f902be09ba083c3bf0d3103fe32f81850b8903ee13d8106809b01340bf8175030a16c2026c67f031605e42df401f803e000432a8337009a1b2407d81670d5d03ee00f8693066e013436480010caa1c3431586af01f61d4c26c85d10ba615ec3c8877701fe1d5411482c5028e1b7c0ef86f509e21fac22788bb0a3203740a98005003a228207fc01f01f61d4c000865509b2174c3bf870d0c561ccc27281431082140c1c686a481f70cdc026801f0d921a4c35780010caa096407f814701f5059e141887281f315ec3c8844f110a145a03dc44b06f2071200fc001066e0134173814d03b2007c03d8169066e0134000865d0cb608d407c8167045a0e1c0d740f98002076432d801f0cba18fc0a5863d09b217443c880a104b6092c32280f9070e009432384f1079e146207cc4d90ba61ddc19f84a301f1076600f8001029a197431f820f1289007e19b804d0002007c173419f80b22294415401f829a007a043c6b5057e19ea00fc01f07260004420865a803f05341c9807b02d200042fd864910a6178c1af87910c9a007c32288c5014220e41c988530bc61e4427283c30bd214f41a282a9010d01ee19b81d900f600040a6865c828b09dc0c6822680f70e4c2728337033e01341748001029a17ec177864f04b214142f185e906be1e4429e801f0c9a20e428b81450c8a0f0423c8205069a0b3c32c891308fe093403d88cc85df000431f42e980020b9e0a68642857f0164430419f800207640cf429b84f208ba0ecc1d9028e08a414d82bf0cea0a1c17380ff04b2250442e42e785361a4a05cc3bd017108a614d82bf03b208a41438870845307640a3822884cf099c16fc8a10a31099e24d85a911d1094e297882284530a6c3a981d90a72174c3bb85d10f2215ec31582bf0d5e08a436f81df0dea13c445d87eb0a3203c445041df840e077a114c29b057e1abc162869283bf19d431684f900b21f640e388b7075a08b413081dd04a50306114867f0d06197c3df80c103bd08a611482a08383070413342cb8cbe19fc02c80c18182033c2df42298452096407f886b058a00c4465422981fe09644198229030a05fc10585b0848b0bdc12242c7840a092c11442c5840a092c3e042bf809a1b2414dc14d03b1096e14387af114909360ba81850bcd08d61438944841f0a1c126820e83b301340ec80010caa190c11a863f128a093614380ff114908d602681d90002190c31f818f041f09642cc41df840a093c11441d98002195432185fb0c92148c32d84d90ba21e440c781d9070e0e441c4850d09c6021a0ecc65b09b2174c3bb85d10f22190c2fd8649031e076443c833f068a126c28b8713010e11e432c82b30552195c32683e10c7e10e42b941d98cb613640a285d30b6a1ddc2e887910bf6192405081d90cae10a419d887b067a0acc380823483b3) (ReplayFast.packedGroup 6 0xb342d5408d832e1fc42e8857b11f2174c2da8791011a04d428c851b093211e423e84870d66133416680ed03a20fcc358408d8fe217442bd88f90f220bdc01d800280f30a0433f80bd00b220042df403d850201e401e82070119014e02980c703020db40e3403d85020ed427f8681040e032401e8465025a08b4016815e8067007c1748021006a018432f86610066108c2148679009219da019c095003e0ba4010803500c214e42e8857b0cbe01cc01980b50cc60b6447c866109f20f3407080f30cee0ec41d28183009e1c3a070c1970a72174c2da85d10f22197c2ff866f000604d428c851b093211e423e84870cf20fcc16682ad0cd9000e3c8800281371ebc2e24073806a18f431f8095003e0ba40108061079a19040a8865701ea10a42e885d30af61e442da819f0c8623e416c819700d204d428c851b093211e423e84870cb20fcc16682ad0c9901a63c8864f0bf6000e03985350a9215a42d6855500d2067400180e0812b007c0108013006a199432283b505021a7c05e80590215018632d867b076a1ad4140806080f702f402c889d1002170203cc6630d3a0ed40f380c70369018605e805904da0bd201ec28109f2081c064850f025a08b4093802d03b6043c03c8210806b018404d802100f61a1437786a101c600f401a86ba80f7050403d806103fa13c407d85d109ae108c24485170bf216042c287eb04ca02dc04a85690a66038207dc57b0b061e4401d82f709c2159c43680b681c7191c34286a104ae05fc14287c1045e032c47040b783fa13c4173844e80f7018404d801300421b6432284d90da6174427887910a2e1224341869f006a0b0a030c2e900421ad403086cf050a01ea04dc09b0282018408980b70026007c1e682f7006a122428d8517093a13bc10d856f0af60f1c11c84a8806b02dc0098021006a1fc42ee878d0ef21a7c36a860f0d061b8c01180490dc101860a080b70026007c1e6802105d21b9431a873d0d6a07d446b877909c2151429a856f0aea1e342a985670b5a15ec3c8877b04460b6407184890a36018428b40e38f221a6439e871700d21d740ce804902a6056c3ac888b09de129204dc14102f2026a05ac20704ae04cc46987a90f5e16c2034c47d00d21c4a04dc2e90042026c03d84f90026007c32285fb0c92190c31f8641040e05fc116804f014202d444e850f0cae115c23980f508520b542e885d306e21e443bb85b501c6091203dc6990cb6046c3674049886a057201ec6fb0836108c21486f902ba1bda01ac4d70ba21e4417b85bd08fa1c4c03d851b007a04ea019c28104fe1982009c179003e0f34174865b002600cc26c864709e2193c2fd81208067008401981590c7d00ce024802080270ba432d8021003e00cc31e83b50502004c20d8423085218fc07d81950cae0a2c43b848080270084019863d0502007c1da84f905d2196c1e6863f0fe200d42e885dd0c861e443c686410fba016400941c7851207b20e1c27d041d06d613e826a8183228c060418b899e0e2a0bdc27d0455054614481508237095c08d413b892204ea0b2c4bf0645053e14481c681530a04054413984fa0772099c257127d04ae141812a81cf0eb43ea404184122572017c303005d004e320863d0c9e17ec0a780131126028424e821a806b092c12d8104806704cc01082e9003e04e40ac8033085e108c128841b09f201040b2827f01ce05ec44e846f03060ec41d28405006a003400a829e82f7094420d8763106a09c20b2c2510d6620d4353415d87c20bc20acc41b05d2196c21184290cb2195c1f082f10c8104e6174801f0c7e1a64217836d0d1504ce01081790091038e1ce82b30315026e13d81648067094427c87170c6a1cf4099811b0d9e1ad43ee80330eba120c1678759113a11bc1d883a502f615b2019c0e70c6e094410681a7099e00cc0e980e3013504ce13f86b4809318fc174865b0c9e17ec0a086410a6201241628642821720042e740fb841a13e431e8659032a195c1da828111b2069c26781eb109223c205cc25d01721ac2079c677113a1982072c1fb043501262fd8649016e135c2ee85d30f1a1ddc10d80490a3902d61d882ca809302d4126821a80430ba400f83cd004218e438d87410ec200fc26c85d10ba61e443bb80490166051c02bc25302860b7a024c021007e1b4402486e70c721c6c3a082e90ec213642e8857b00ae02c404b40db864e0f1a04bc04b01e207fc11b4057803e0f340a184d90ba61ddc2e8879104cd01261848021007e0ba43b084d90bba14fc102824b00ae1d7c0d384cf048e036c0a3867d0d6e05fc14181b5045e012407940578612092c010803f05d21d8426c85d30eee17443c8801f079a11f40b3886d0a361bf40a386b701f605740bf8056811717442ee857b0f1a089a03dc01f079a11f421184d70ba217743c8878d0a2e146c24e813301ca086a01fc021007d01a628d806189de0f1a01fc1790cb9008627282ff00f60ba438b86350e7a00fc059802105ae1b92010c2e90c6a1cf403d8717007e070c3ae84e50612069c26780210fbe117c4b280ed08f2145c2f98069012d008617485e30f2220e40998020807f0ba439e863500f61394184801f079a00fc37281f503e20abc3ef885312ca01840ac875c80c30ba439e86350e2e018419c82f2807f0ba432d86b50e7a18d403d8309003e))) (q (q (ReplayFast.packedGroup 6 0x111c1bb805a813b13ac26b85d10632174a049c0930b91025e144814f03c2142a019c27d0065025623481ca811b117c3a3408b87720eac130408782da248a040c20502fe0a3a03dc0cf047901e63ba806b027100fe2e887911121000e00486ad00c6194c03c86730d22000c03d86c7007e0ed43a387090c4e1cbc1e684bd0852135c2e885dd01161e443c686dd04a20aa428c85a10a3613c410d847d0de602840c2874880f70a1c03b40798012194c03c86910e8e1c24313872f0d5a01ec3638063097a008e214802302c501ee142807680f31d1c3a6806300d312f40344073801e001c2f3403f80c612f4000801f0ca5000e03184bd007e018c25e80030e9a01a627287f8807f00fc3a3406380c60d54015835b0012048a02bc20700ad018e01580090e960d440b74061840a255a02dc2fd0741015e13c878680a7131407c405180b222fc2e1404d80121b72025c0c301a2006201ec0090e9100ee0048690807313e426f4035818603442f3403390760ee41d581388057002401584c706c600ae004865306aa196a010c0d5018a179a004c003005602cc004814700410026015802905d2002400186fb0c6a1cf444b84f103ee15bc0a381430b061e443dc82650a2e14641bc804b08f6156a015c009000a000c35e86c30c161aec278802b097a136400f81670ba2174c1e686cd0af61e4428b8519028e11e40108681028603c402585350fd624642d686b9099e069c07686cb01b6080a015c00500061b3c1ad814d0d9100260028009000600d401584bd003e008405080b30cc60ed40da869c8057001401584bb0052130c26286cf0d721b34086802b000a0d62015c035000a002400180ef066e007c174867b00661ad41da828109f20164015803b0072178201dc2150222236413a81e9039a0a54094817b027e01ac19a856c80730a040c08067009e079423980a90ad900ae1da82810c6e13e40dd802b00c604a4096811104d2036401886d680670ba434c402b8502083449784f911b201640e188590bc20af401540058012001425e84d90ba215ec01a80390042028445182c7057e001425e800309b217440198009007200d401080a111460b1c01e80b10f220bdc2c1857b003e025c01d403d8dd213c4447403b858e020433286d30d3e0ed4278886d02fe15343e385170dc608b42e7847903e604ac0ea81a50212070201cc0350066001425e8003003e002427f80ef066e197c1da87c48067001425e84d90ba616d42e8857b0012081c13d8035006600840508105045a092c0b4818700760afc01c403b852e0a74388842907ed00e60198009000a00d40108003016212f426c85d10f2215ec00f80a105ee03c401c823703fe012a01cc105049609ec103822d054a199408883b5024d008625e800309b2174c3bb85dd0a7e00e444f80208067001425e80350012007c30186870042028432f81030099008600184bd09b217443c882f70ba61ddc00f83cd001213fc02b40138496133c4a440058012085c00180ef0026008437286350e2e1cf434c84c5003e00ec20384cd006a19ec14383b5006600f437d84f10d6a012406b80510eb2115c284846b08e615b41b883c906620e1404e87e3069e1cac164842b055a014c28b85f90be617dc2c087770b6a164c0c8831f0009014e156842b09e207f4262847b0916164405282d307b6037c06e858f0b060712028c17f050e143c3d184f509ee06fc430403d8cf60ed4143820709f2143c0f583b5050e00f41df8225107500f61438207099a08b443083e9034203f41a58418807700240098021006a19ec37284c5003e0ed43ae83cd00061a6439e87170c6a13fc01d86fb03fa13c443685f90be616043bb86b50fd622ec227817f0a9a06644018545003602c42d285e1007a1d6420e83d7056a151c1378345064e11841d1403d850e21dc23780e7037d00ee0098021006a1a6404386b4806b051c00140338d321ebc3e68861020e08ba010c00900060ba4262868304b2051c15040138006004c00482050d32092c01081470cf5008614387cd0615004e11880090006093c1ad8873023a0302004c0210052130c26284bd00261b3c35c86cd0d02002440d4013804212f4262803305ba1b9400986828067008425e84c3092a124c24884bb040a00cc3b0875d0d32069c1258815048604f41df803503160a4c2f081ef01da0b340de875912ca1cac20d823a806b092c0d381b7086a10e43ac872b0a020e7c33d81d9053500ce0108491049e00cc009869b06be06bc00487988067093c102802109861244180869706be1ca40ba8757120e00261ad85208007002400184bd098a130c01484bb00661b3c3ae86e501d208040d3869880670d8c004c003098a191425e865b00120b6a009c35b0a42238a004c0510c7d000e00f835d00420ba432d863f0c82000c21184290cb2012432b40038006191c009864505d2196c00f83cd0fe217442bd8791089e1fac44a8068800701cc00f82e9004200d403084f900660ed414080030836108c214842f00f201ec14084f90d661ac435380b900b6040c00480c70b6205dc0d081b8800700840198281003e0ed4039809505d2004c01a806109f20f3419b87f10ba2174c2bd87910b6a00ec17b803d11f20b640cb8079011a02f402c889d00a6170400181350a32146c24c847908fa121c1f985c7055a) (ReplayFast.packedGroup 6 0x5340a5864f0cde095c14380c90f9a04b43d7822f005a169a011c001097e0e1c011400180be000438f8063085a12f4019405f85ca0b84171807110fa1a3402486a88003017c00086c2806700cc26b405f800a0d4c397405b898a03aa02bc02b0465004e1d2801280970d4400940458762004a01fc3b5002500ae1d780128047136402f88b280030004015871f06ca008a019c5d10f220bda015c0bd0e7a10bc01580130d1a006c01484d70bb617642c9854b110e115c354803306a21cba01bc183007900ce187830d05a60a9c156806d0e6d006e00d806280570f34000402380121cba00dc01b093200a401f87a0803700a4211801b0b7a17443d0401b861e0c4c20540018052000400d814d0027004c349401f8ede1274404401983ea00a426b8967101217442bd8131046d004e00c801309a600aa009c7530032195400f8029097e130436486df040a03a4009401f81ce0066357801f0e661c3405e80090ea61d14439811d008a1d3c011817f03021b2400c80290dea13642ee809108810066357805900660062011c0450e9e21cc00f80bd0ea600243a286af0e661c34315842900960b4401b86c90506008c040881d0dbd00de214845f001200a405980b10ede17742e9816d02d612643c685b50efe0fcc051803705f60ada025c0bd0ea601143a7842910e6007c00487450e6618ac39284dd0bba174c3c685b50efe008c36480b10146116c414816b093213a415580c68047174c3bf86af003e0a0c02b892b0dea008c03380d6808b21cc08e80090e8a02f43a986af003e1ccc386818300961c94022842f0d92018402b892b0dbe1bd40f984c100b5012e3578183057210f4200809509660f94045804b0691011600487450ea61abc02286f500b209f4019804b0032019c1608093011620b2049c1cd08d2078a022c01f0e4a10bc399870d0c560342020c4e50edd009e0218044804708241058018803f1a4c00f86c90eaa009c01182850d5d008e00f86c904ae1ebc3d480230201009e3aa801f0d9200243a286af050a05fc01380d300820eec2a680930031009e43986548047007c36480cb004d007e349801f017a1d5401186750d5e03940118675016a1aba072c289077611ac239826109ee1f62011c0e50ea6008c02486ae804700a4315870d0e66008c3a740e780021952072c7530a4600a43d085d10f220394014800110da195437a80ab02ae19d2072c0290f4217743c685d10b7a108c315873304361de425081f9000211f432a840d0336159c17740e388fa00a407580dd8ad61e8200fc01f0e89001e00382a2815f001c17540a980fe179c03e800106d2038a01bc45d01461fa42828507043200dc274816b0ac101fe00485cb029a0d4400c407d897a018a01ec1a30079014e029803c8027004c01e4049809200f203ac36b007901ce076803c80df20f401e406d87fe00f2023c7ff00790116219803c8087069c01e4035899a00f2008c4350079003e1f0803c800f018c003807500fe01f400783510f3d003e19b80e4800f00d40088073000e003c0a68018806f02bc46d403581ba1844268804704be184403f807d008a010c149824903e608143068063097a13c430c8037113613642e885dd0b061e443c680350fdd011e03f807d00ea011c021861501ce018c25e806d0c7600243cf832b069e14e41e0859c80db010c008800f000e018c269807f00fa01d402380ef00e600243cf832b06a20d3c1e582ed06fa01b403780a9028e1712077c063097a00041b480e481cf134430840e58022001c00780e38012172a070c42306dd037e3f784f10069007e014801e81bb130400040b58a4602d206cc0d5045d00f601e80d906a21d4206dc457104d0096012853881b302f43ae84bd079a00040a6865880cb07f42e885dd0af6160c3c6812f1042019410d40d789d609cc28140d183ee00a4275876f08c60272067c0871215031e22f81708147028c07240918bba1e340fb885f0ba61dfc2e884eb03ee00a43dd845d0a060bf41d083ef06ea1722044c1f7101101ae08a8126806b00743dc82650a2e112c0aa8091103d00962728063097a06a200dc01b06a6030a00dc06309a6006c3218025006a197432082850fb21c542398088806b0094061801b0c86018c25e84e5006a190432a83990c7a034c14180410126179c105806b102e09c43b740258caa0e1c01280359082018a012c0c30cba0eec4a2401b80c6030c063863d00360e1c1dd88410cb9006e03180c30caa19242fd864f0a72058432380c70c7a12f4012801b0cae190401980590bce00d4160882c804b018c26986550c9217ec327853902c2191c063863d004a1972063c14b0ca901b627c806c8187002432940c187520a6205ec4d300c502ee1c78141120502e6102824b0fb5024e033812c80d718f406982830416205c32b838708ae117c32e850f0e2a01ac096401b8ba61dfc2ee878d0ba2195432786490bf602e43208647012612743f4853705620e6432986310c7a006c02c80330bcd024e2fd86490ba61dfc2e885dd0f1a193c10c821b02da05ac27282b10a06024c29440b9805207dc27584f30fde1e042cd850302da05ac05d809387de024a05ac3bb045102c622f80b0816700a449440b1805210a40c9876e814b13e42864033818600ca02dc4eb09ae1dbc2e885d30b061dfc13182650a0a)) (q (ReplayFast.packedGroup 6 0x17fc01586670fbe19f403284290ced009e20d816908ae0fc40138676800300a405e867b0016198c29c86690bfe0004332820d008100060058663017a19ec33485ff000100de039800900ba014c05240298cbe002c33180290cee05b405e867b0cbe00d429c86690bfe00dc01e80418056199a01ec0090ce619f404c84f900e602f433d85390ba616d433485ff00ea1e3c04183d5016a031c22b870f07e60a9c3fa803d03ea18c43328043008200cc31e404184a2149201bc0bd00d219ea014c0bd0cf6002c3318029006e012422b80410cf901960048673017a0072023c65f001602f433d86630a7219a42ff802b00de199a015c02b09e20052005c00b001219cc32f82570c7a00860a6804a8017002c32f4013819a031406a807f0041002e004867300ca02f433d80130cee011c22f806d0cce002c3b84047801219cc01880648027002433980650062061c00486730026019405e867b0cd217fc0368667008e015402186648027002433980bd0cf6106c214842f0cee004c3364045808a095c05f80c10135006e10580c50125005e2b880a30ae21dfc067801b072e005a029c081014d0016002805280b3016402940c78356014a061c30700a5007600e8052818304940294037806e014a037c06f00a502ee40c8052807300e4029409f813e014a05ac11700a501260248052815f0514029409d835a014a027c04f00a5026608c8052812f0b1402940958b86014a049c81700a502461488052811b233c029408b8f8e014a044c1d700a50206235805280fb11a4029407b8392014a03cc47100a501de237805280e709fc029406d84ee014a02fc18100a5016e0b98052808b05fc029402f80221b1a016c18d00a500962fd86490186009432e802d0c8e017c321806d008a016c31e83bb01a60cac1a9802e80b7052c02d4045808a016a036c6490bf600b4323805f0c8600940c7865c80bf018c0158538805b009432e805b00c6134c061889902ae2512015c02b0059016e061833700bd00960128062808b18fc03180450cba139402d85d30efe1f7c22b805302ce00da02dc53900c5011603184d31132030c036804500b60302036c06309a6226406185fb0c92052c31e828702ae190c323802d0a71019e0c1805280bb017402940658f5e1e5c07f80d90b89017e0258652800b001401f823e80b713d44a9403b80c6134c01d405589d607f4260876f08c60152029c0090d5a012c1ab814d0c8100be1a4802f025901461f282130971005e27384e9002d0116002850c807b00a41a480a10f0900ee44c804a8063228c33e402d89e201f42e88791005a00c428c402b8bba1e342e88583023d001e1978006804f003c1fe400b801617a200ec09f007222640154013830e0ae40078400801b0044009800c802b07dc2e885dd0b061e3413187ef0f02028c0aa8033003a14a2006c6f30d8e07dc01486270e1200ec278803d0dba00543a38429016600342e885dd0b061e443c680de802b005421780270e4500f6014805f09b1005601486270e121fc400085d10dba1e4442380148027004436380e30de50046356801108ae00f43a68285002500f6022801108ae02340c6803d0d210116028869101020112028c2830ce602f43a580110c4e1c2423184bf0f42174c3bf805a808b02f402886f30022115c231874b00a6011436e40118022018a022c4c103fa189c38480548023004402980450eda1d32029c42908461a443a3817f0079011614280110027142c28884f509ee180402283bd08290046008874d08e611ac30084f7012e19cc142850d0296004a008c0510de613ac03280bd0e96014c36e80110d22063412581b701c2010a008c4eb0a06178c3c8869110da0042029c0bd0e96014437984eb0982014c20d876e80a702f43a5806500a2019c37984eb0a0603842f1800f00a5019e05e874b0982018401a40658e8e014437984eb00c601f417c405184ee01443a6806509ee019a028c0510e8e018c214806c80a309dc02886730d2201c603b81470ca501b6031808d0ed9019e2868097082a004a032c2770e9a13e43a6850b060a11ac300401589a2005202cc05904fa081c45f806b00f201ec2e5406189ca008e06e87128033004c0228022801b02243634005801a0014004869103061ab2000c0010031017e000806480b7000405d405580020272019c00105dd00c600082a8805b00040b0401b80020ac200bc0010b2d00560218072801b018c00680050075003600284bd09ee13d427c80090c021bcc23680550079001627b84f5095a0954016801b0836001427a84f704aa13e42578169001a00541db8349002e018c342868103ee245200bc17d018a02ba00ac4f509ee09540068015002e02a200dc00509ea13dc12a84ad07f611b443f400d89ee13d42578031001a0edc1a4400589ea13dc12a84ad000a0fec20087f308da087c00d400589ea13dc12a84ad000a00b6201846d0047005400b800d01510016008843b031205dc0d881b3030e0d5c002401b802a02a2002c41b09ea13e400283b711be020c0a480c110c607dc0558808800b106c27a84f704aa13e425384af09620d2403180050d76173423e8099048e1ae402d856b09b90016050816907d5000603184bd00021d04188831302261452000c0010046006c361800500961cba011c0630d1a000400d86c30046) (ReplayFast.packedGroup 5 0x18357004a0024010800080070024000c00100c612f40e780630002139425e8489091a077a000c74d0d2200143798073000e000400180710d8d001e00286f30e9a003401f805900221b1a001c00f000e000c03184d30e8e1c24313821711320044000800b002d00463a680050de61a4400380030e8e018c05985dd0f1a004400a86270e12004c03980bb0c0201ac050801780c602cc2ee878d0066028c0438220802b01cc00184f902d2016c02f80a9042a0054000811104ea02240944015842e002c110401380e613e4040850e8023085c0038003000a1bcc009874c801f001c00180630e8e0014379874d002200bc05985dd0f1a003400780138032015c027800b1201003e3a680050de601cc052400d800e053400140078d221d3400286f300c6134c04f803900ce013c44c8018800b018c269825f000e22643a680050d22000c031800d0bea04dc42a8048801b1a440068002800b1d3403184f1097a1c243138691000a1d1c214802309ae174400a857b0b061b1c01980970ace02dc0264005828e0014000400d90da0122005c0ad01561b1a003c00d0e950006004867300960004007800b0062011432f4001800e19dc22f80bd0cf6002c00486730002001c33b841f097e05943b7816909d6199c046800f829a18f2005c6630016003c05e867b0bfe19a429c85d3000e19dc00b863d00120d5c339400f8012012c339400b8cc602f433d85390cd217fc33e8041006e002401d8672800f02f433d8001097e001c050800b08ae01dc33e8423001e007c331400f817a19ec00580770cfa0024339807900fa1c3c1968457000e00b4009853904120f942e9877f0ee2199c27e80af00da01ec028809104ea090407b400b800e0024339800b001e198c01683470805002e00380090ce602f433d86690bfe0f940098663001614e2003c0070cbd003e05e867b0a7219a42ff800b80160102003c0070cce002e05e867b000212fc0048673003a018433e4007817a19ec29c80070cc619a42ff802a800f00243398001017a19ec33485ff012a02e433386650846015433e80310116027403b801b0b8a12d40614001800e19dc0058663017a19ec29c85dd0f1a00043f78667006a174c2da80090ce6003c33e8099006e10a4013821d014200a444c8056805302d406d8348804f07cc250807507ea021422b80b4801f001c33b800b0cc602f433d80010161001e0058663017a19ec29c85dd0f1a00043f78667006a011c2e9877f001219cc00780650cfa086411081f3093a1fa40508503070e023c22b84b90186001a000c001004e02f433d800b0cc614e42e9877f0cd2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h56 h58 h63 h107 h108 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u24 := (R (R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u16 := (R (R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u8 := (R u24 (R u16 (R u7 Z342 7) 16) 24)
  have u80 := (R u16 Z758 16)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1251 57),(R Z2591 u122 122),Z3898⟩,⟨(R u71 Z330 71),Z1536,(R (R Z2856 u120 120) u127 127),(R Z3981 u20 20)⟩,⟨(R u108 Z587 108),(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),Z4080⟩,⟨Z902,(R u101 Z2311 101),Z3579,Z902⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2650,Z3918⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57),(R Z4001 u22 22)⟩,⟨(R u16 Z665 16),(R u56 Z2028 56),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4104⟩,⟨Z947,Z2351,Z3713,Z947⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1374,(R Z2699 u120 120),(R Z3941 u22 22)⟩,⟨Z472,Z1758,(R u57 Z3003 57),Z4022⟩,⟨(R u32 (R u16 Z761 16) 32),(R (R Z2141 u44 44) u58 58),Z3359,Z4128⟩,⟨Z1023,Z2382,Z3823,Z1023⟩⟩,⟨⟨Z284,(R (R Z1468 u30 30) u31 31),(R u56 Z2765 56),(R Z3961 u22 22)⟩,⟨(R Z515 u43 43),(R u37 Z1873 37),(R Z3100 u122 122),Z4044⟩,⟨(R u65 Z847 65),(R u108 (R u107 Z2258 107) 108),Z3488,Z4165⟩,⟨(R Z1126 u88 88),(R u121 Z2516 121),Z3868,(R Z1126 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1270 121),Z2607,(R Z3902 u22 22)⟩,⟨(R u71 Z361 71),Z1546,(R u56 (R u24 Z2866 24) 56),(R Z3986 u20 20)⟩,⟨Z599,(R u101 Z1941 101),Z3186,Z4085⟩,⟨Z906,Z2330,Z3620,Z906⟩⟩,⟨⟨(R u65 Z65 65),(R Z1337 u122 122),(R u56 Z2658 56),Z3922⟩,⟨Z450,Z1723,(R u121 Z2936 121),(R Z4006 u22 22)⟩,⟨(R Z702 u80 80),(R u57 Z2074 57),Z3321,Z4109⟩,⟨Z958,Z2361,Z3746,Z958⟩⟩,⟨⟨Z141,Z1393,(R u37 Z2712 37),Z3946⟩,⟨Z478,Z1765,(R u121 Z3027 121),Z4027⟩,⟨(R u16 Z771 16),(R Z2168 u122 122),Z3386,Z4135⟩,⟨Z1054,(R u107 Z2409 107),Z3833,Z1054⟩⟩,⟨⟨Z291,Z1487,Z2786,Z3966⟩,⟨(R u107 Z529 107),(R u101 Z1889 101),(R u57 Z3111 57),Z4051⟩,⟨Z864,(R u108 Z2262 108),Z3505,Z864⟩,⟨(R u71 Z1169 71),(R u121 Z2529 121),Z3876,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1277 121),Z2642,Z3906⟩,⟨(R u1 Z392 1),(R (R Z1602 u96 96) u127 127),(R u57 Z2919 57),(R Z3990 u20 20)⟩,⟨Z631,(R u37 (R u7 Z1973 7) 37),(R Z3210 u122 122),Z4091⟩,⟨Z910,Z2340,Z3653,Z910⟩⟩,⟨⟨(R u65 Z69 65),Z1341,Z2675,Z3928⟩,⟨Z455,Z1728,(R u121 Z2941 121),(R Z4011 u22 22)⟩,⟨(R u16 (R u7 Z710 7) 16),(R u121 (R u107 Z2102 107) 121),Z3325,Z4115⟩,⟨Z1000,Z2369,Z3763,Z1000⟩⟩,⟨⟨Z179,Z1428,(R u101 Z2732 101),Z3950⟩,⟨Z484,Z1818,(R u121 (R u107 Z3041 107) 121),Z4032⟩,⟨Z811,(R u108 (R u107 Z2250 107) 108),Z3424,Z4148⟩,⟨(R Z1072 u69 69),(R (R Z2456 u44 44) u64 64),Z3858,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z315 7),Z1496,Z2798,Z3970⟩,⟨(R u16 Z547 16),(R u101 Z1896 101),(R u63 (R u57 Z3118 57) 63),Z4055⟩,⟨(R (R Z887 u20 20) u22 22),Z2276,Z3564,(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1177 u88 88),Z2554,Z3881,(R Z1177 u88 88)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2646,Z3913⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),(R Z3996 u20 20)⟩,⟨(R Z647 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R u63 (R Z3234 u31 31) 63) u64 64),Z4098⟩,⟨Z932,Z2345,Z3666,Z932⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1365 u28 28),Z2683,Z3935⟩,⟨Z460,Z1752,(R (R u121 Z2945 121) u122 122),Z4017⟩,⟨(R u71 Z745 71),Z2124,Z3333,Z4121⟩,⟨(R Z1019 u88 88),Z2373,Z3780,(R Z1019 u88 88)⟩⟩,⟨⟨Z185,Z1435,(R u56 Z2754 56),Z3955⟩,⟨Z490,Z1850,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4039⟩,⟨(R u1 Z823 1),(R u108 (R u107 Z2254 107) 108),Z3439,Z4155⟩,⟨Z1112,(R u57 Z2493 57),Z3862,Z1112⟩⟩,⟨⟨(R u71 Z321 71),Z1532,Z2806,Z3975⟩,⟨(R u108 Z576 108),(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),Z4060⟩,⟨Z895,(R u37 Z2291 37),Z3570,Z895⟩,⟨(R u57 Z1244 57),(R Z2567 u58 58),Z3886,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1253 57),(R Z2592 u122 122),(R Z3899 u20 20)⟩,⟨(R u71 Z331 71),Z1543,(R (R Z2857 u120 120) u127 127),(R Z3982 u20 20)⟩,⟨(R u108 Z588 108),(R u101 Z1938 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4082⟩,⟨Z903,(R u101 Z2317 101),Z3589,Z903⟩⟩,⟨⟨(R u65 Z62 65),Z1316,(R u56 Z2652 56),Z3919⟩,⟨Z443,(R u101 (R u65 Z1703 65) 101),(R u57 Z2928 57),(R Z4003 u22 22)⟩,⟨Z685,Z2055,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4105⟩,⟨Z948,Z2353,Z3715,Z948⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1389,Z2700,Z3942⟩,⟨Z473,Z1759,(R u63 (R u57 Z3010 57) 63),Z4023⟩,⟨(R u32 (R u16 Z764 16) 32),(R Z2142 u58 58),Z3382,Z4129⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R u63 Z2385 63),Z3828,(R (R (R Z1044 u5 5) u22 22) u23 23)⟩⟩,⟨⟨Z287,(R (R Z1469 u30 30) u31 31),(R u56 Z2767 56),Z3962⟩,⟨Z522,(R u37 Z1879 37),Z3105,Z4045⟩,⟨(R u65 Z849 65),(R u108 (R u107 Z2259 107) 108),Z3493,(R u65 Z849 65)⟩,⟨Z1127,(R u121 Z2519 121),Z3873,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1271 121),Z2615,Z3903⟩,⟨(R (R Z386 u80 80) u88 88),Z1590,(R u56 (R u24 Z2869 24) 56),(R Z3987 u20 20)⟩,⟨Z605,Z1958,(R Z3206 u122 122),Z4086⟩,⟨Z907,Z2332,Z3632,Z907⟩⟩,⟨⟨(R u65 Z66 65),(R Z1338 u122 122),(R u56 Z2659 56),Z3925⟩,⟨Z452,Z1724,(R u121 Z2938 121),(R Z4007 u22 22)⟩,⟨Z703,(R u121 (R u107 Z2093 107) 121),Z3322,Z4111⟩,⟨Z961,Z2362,Z3756,Z961⟩⟩,⟨⟨Z156,Z1422,(R u37 Z2716 37),Z3947⟩,⟨Z480,(R Z1791 u43 43),(R u121 Z3029 121),Z4028⟩,⟨(R u32 (R u16 Z774 16) 32),(R u108 (R u107 Z2198 107) 108),Z3388,Z4137⟩,⟨Z1056,(R Z2432 u127 127),Z3835,Z1056⟩⟩,⟨⟨Z293,Z1489,Z2788,Z3967⟩,⟨(R u107 Z535 107),(R u101 Z1890 101),(R u57 Z3112 57),Z4052⟩,⟨Z873,(R u108 Z2266 108),Z3519,Z873⟩,⟨(R u71 Z1171 71),(R u121 Z2532 121),Z3877,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1279 121),Z2643,Z3907⟩,⟨(R u1 Z396 1),(R (R Z1603 u96 96) u127 127),(R u57 Z2920 57),(R Z3992 u20 20)⟩,⟨Z632,(R u37 (R u7 Z1974 7) 37),(R u63 Z3225 63),Z4092⟩,⟨Z912,Z2341,Z3658,Z912⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1362 u28 28) u31 31),Z2676,Z3930⟩,⟨Z456,Z1729,(R u121 Z2942 121),(R Z4012 u22 22)⟩,⟨(R u16 (R u7 Z714 7) 16),(R u121 (R u107 Z2106 107) 121),Z3326,Z4118⟩,⟨Z1011,Z2370,Z3775,Z1011⟩⟩,⟨⟨Z181,Z1429,(R u101 Z2736 101),Z3951⟩,⟨Z485,(R Z1839 u44 44),Z3052,Z4034⟩,⟨(R u1 Z814 1),(R u108 (R u107 Z2251 107) 108),Z3425,Z4150⟩,⟨(R Z1073 u69 69),(R Z2485 u80 80),Z3859,(R Z1073 u69 69)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),Z1497,Z2799,Z3971⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1898 101),(R u57 Z3124 57),Z4056⟩,⟨Z891,(R u37 Z2278 37),Z3566,Z891⟩,⟨Z1235,(R Z2562 u58 58),Z3882,Z1235⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2647,Z3914⟩,⟨(R u65 Z418 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57),(R Z3997 u20 20)⟩,⟨(R Z651 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R u63 (R Z3235 u31 31) 63) u64 64),Z4099⟩,⟨(R (R Z938 u20 20) u23 23),Z2346,Z3670,(R (R Z938 u20 20) u23 23)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1366 u28 28) u31 31),Z2688,Z3936⟩,⟨Z462,Z1754,Z2999,Z4018⟩,⟨(R u71 Z746 71),Z2126,Z3335,Z4123⟩,⟨Z1020,Z2374,Z3782,Z1020⟩⟩,⟨⟨Z187,Z1440,(R u56 Z2755 56),Z3957⟩,⟨Z493,Z1854,(R (R (R Z3076 u28 28) u44 44) u58 58),Z4040⟩,⟨(R u1 Z827 1),(R u108 (R u107 Z2255 107) 108),Z3443,Z4156⟩,⟨Z1121,(R u57 Z2497 57),Z3863,Z1121⟩⟩,⟨⟨(R u71 Z322 71),Z1533,(R u63 (R u56 Z2808 56) 63),Z3977⟩,⟨(R u108 Z581 108),(R u37 Z1910 37),(R u121 Z3149 121),Z4062⟩,⟨Z897,Z2299,Z3572,Z897⟩,⟨(R u57 Z1245 57),(R Z2588 u122 122),Z3895,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1265 121),(R Z2593 u122 122),(R Z3900 u20 20)⟩,⟨(R u71 Z332 71),Z1544,(R u56 Z2860 56),(R Z3983 u20 20)⟩,⟨(R u108 Z592 108),(R u101 Z1939 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4083⟩,⟨Z904,Z2325,Z3596,Z904⟩⟩,⟨⟨(R u65 Z63 65),Z1328,(R u56 Z2653 56),Z3920⟩,⟨Z444,(R u101 (R u65 Z1704 65) 101),(R (R u57 Z2929 57) u58 58),(R Z4004 u22 22)⟩,⟨(R Z699 u80 80),Z2064,Z3317,Z4107⟩,⟨Z950,Z2358,Z3733,Z950⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1390,(R u37 Z2703 37),Z3943⟩,⟨Z476,Z1760,(R u63 (R u57 Z3012 57) 63),Z4024⟩,⟨(R u32 (R u16 Z768 16) 32),(R (R Z2143 u44 44) u58 58),Z3384,Z4133⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R u63 Z2392 63),Z3829,(R (R (R Z1046 u5 5) u22 22) u23 23)⟩⟩,⟨⟨Z288,(R (R Z1470 u30 30) u31 31),Z2770,Z3963⟩,⟨(R u107 Z523 107),(R u37 Z1880 37),(R u63 (R u57 Z3106 57) 63),Z4047⟩,⟨(R u65 Z853 65),(R u108 Z2260 108),Z3495,(R u65 Z853 65)⟩,⟨(R Z1128 u88 88),(R u121 Z2523 121),Z3874,(R Z1128 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1274 121),Z2616,Z3904⟩,⟨Z387,Z1591,(R u56 (R u24 Z2872 24) 56),(R Z3988 u20 20)⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1962 7) 37),(R Z3207 u122 122),Z4089⟩,⟨Z908,Z2335,Z3651,Z908⟩⟩,⟨⟨(R u65 Z67 65),(R Z1339 u122 122),Z2661,Z3926⟩,⟨Z453,Z1726,(R u121 Z2939 121),(R Z4008 u22 22)⟩,⟨(R Z704 u80 80),(R u121 Z2096 121),Z3323,Z4112⟩,⟨Z966,Z2365,Z3757,Z966⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z1423,Z2722,Z3948⟩,⟨Z482,(R u107 Z1799 107),(R u121 (R u107 Z3039 107) 121),Z4029⟩,⟨(R u32 (R u16 Z777 16) 32),(R u108 (R u107 Z2205 107) 108),Z3390,Z4138⟩,⟨Z1058,Z2435,Z3841,Z1058⟩⟩,⟨⟨(R Z295 u69 69),Z1494,Z2796,Z3968⟩,⟨Z540,(R u101 Z1891 101),(R u63 (R u57 Z3116 57) 63),Z4053⟩,⟨Z884,(R u108 Z2267 108),Z3524,Z884⟩,⟨(R u71 Z1172 71),Z2541,Z3879,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1280 121),Z2644,Z3908⟩,⟨(R u1 Z398 1),(R (R Z1604 u96 96) u127 127),(R u57 Z2921 57),(R Z3993 u20 20)⟩,⟨Z635,(R u101 (R u71 Z1988 71) 101),(R (R u63 Z3232 63) u64 64),Z4094⟩,⟨Z916,Z2342,Z3663,Z916⟩⟩,⟨⟨Z87,(R (R Z1363 u28 28) u31 31),Z2677,Z3933⟩,⟨Z457,Z1732,(R u121 Z2943 121),(R Z4014 u22 22)⟩,⟨(R u7 Z723 7),(R u121 Z2109 121),Z3328,Z4119⟩,⟨(R Z1017 u88 88),Z2371,Z3776,(R Z1017 u88 88)⟩⟩,⟨⟨Z183,Z1430,Z2748,Z3953⟩,⟨Z486,(R Z1843 u44 44),(R (R (R Z3073 u44 44) u58 58) u64 64),Z4036⟩,⟨(R u1 Z817 1),(R u108 (R u107 Z2252 107) 108),Z3427,Z4151⟩,⟨(R Z1075 u69 69),Z2488,Z3860,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),Z1498,(R Z2802 u120 120),Z3973⟩,⟨Z574,(R u101 Z1899 101),(R u121 Z3136 121),Z4058⟩,⟨Z892,(R u37 Z2281 37),Z3568,Z892⟩,⟨(R u57 Z1239 57),(R Z2563 u58 58),Z3883,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),(R u56 Z2648 56),Z3915⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),(R Z3999 u22 22)⟩,⟨Z652,Z2022,(R (R u63 (R Z3236 u31 31) 63) u64 64),Z4100⟩,⟨(R (R Z940 u20 20) u23 23),Z2347,Z3708,(R (R Z940 u20 20) u23 23)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1372,Z2689,Z3939⟩,⟨Z467,Z1755,(R u63 (R u57 Z3000 57) 63),Z4020⟩,⟨(R u71 Z748 71),(R (R Z2138 u44 44) u58 58),Z3337,Z4126⟩,⟨(R Z1021 u88 88),Z2375,Z3784,(R Z1021 u88 88)⟩⟩,⟨⟨Z189,(R Z1442 u96 96),Z2758,Z3958⟩,⟨Z496,(R u108 Z1859 108),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4041⟩,⟨(R u65 Z840 65),(R u108 (R u107 Z2256 107) 108),Z3446,Z4159⟩,⟨(R Z1123 u88 88),(R u57 Z2499 57),Z3864,(R Z1123 u88 88)⟩⟩,⟨⟨(R u71 Z327 71),Z1534,(R u63 (R u56 Z2811 56) 63),Z3978⟩,⟨(R u108 Z582 108),(R u37 Z1913 37),(R u121 Z3150 121),Z4063⟩,⟨Z899,(R u101 Z2304 101),Z3574,Z899⟩,⟨(R u57 Z1248 57),(R Z2589 u122 122),Z3896,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),Z2594,(R Z3901 u22 22)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1545,(R u56 (R u24 Z2863 24) 56),(R Z3985 u20 20)⟩,⟨(R Z593 u80 80),(R u101 Z1940 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4084⟩,⟨Z905,Z2329,Z3613,Z905⟩⟩,⟨⟨(R u65 Z64 65),(R Z1336 u122 122),Z2655,Z3921⟩,⟨Z446,Z1712,(R u121 Z2935 121),(R Z4005 u22 22)⟩,⟨(R Z701 u80 80),(R u57 Z2070 57),Z3319,Z4108⟩,⟨Z952,Z2359,Z3743,Z952⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1391,(R u37 Z2710 37),Z3944⟩,⟨Z477,Z1761,(R u57 Z3014 57),Z4025⟩,⟨(R u32 (R u16 Z770 16) 32),(R u108 Z2158 108),Z3385,Z4134⟩,⟨Z1051,(R Z2404 u43 43),Z3830,Z1051⟩⟩,⟨⟨Z290,(R Z1473 u31 31),Z2784,Z3964⟩,⟨Z525,(R u37 (R Z1888 u5 5) 37),(R u57 Z3110 57),Z4048⟩,⟨Z859,(R u108 Z2261 108),Z3501,Z859⟩,⟨(R u71 Z1167 71),(R u121 Z2525 121),Z3875,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1276 121),Z2641,Z3905⟩,⟨(R u1 Z389 1),(R (R Z1601 u96 96) u127 127),(R (R u56 Z2880 56) u64 64),(R Z3989 u20 20)⟩,⟨Z628,(R u37 (R u7 Z1971 7) 37),(R Z3209 u122 122),Z4090⟩,⟨Z909,Z2339,Z3652,Z909⟩⟩,⟨⟨(R u65 Z68 65),(R Z1340 u122 122),(R u56 Z2664 56),Z3927⟩,⟨Z454,Z1727,(R u121 Z2940 121),(R Z4010 u22 22)⟩,⟨(R u16 (R u7 Z707 7) 16),(R u121 Z2100 121),Z3324,Z4114⟩,⟨Z969,Z2367,Z3762,Z969⟩⟩,⟨⟨Z178,Z1424,(R u101 Z2729 101),Z3949⟩,⟨Z483,Z1814,(R u121 Z3040 121),Z4031⟩,⟨(R u16 (R Z780 u8 8) 16),(R u107 Z2222 107),Z3412,Z4147⟩,⟨Z1067,(R u16 Z2439 16),Z3854,Z1067⟩⟩,⟨⟨(R Z296 u69 69),Z1495,Z2797,Z3969⟩,⟨Z546,(R u101 Z1895 101),(R u63 (R u57 Z3117 57) 63),Z4054⟩,⟨(R (R Z885 u20 20) u22 22),(R u108 Z2268 108),Z3563,(R (R Z885 u20 20) u22 22)⟩,⟨(R u71 Z1175 71),Z2548,Z3880,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1288,Z2645,Z3912⟩,⟨(R u1 Z405 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2922 57),(R Z3994 u20 20)⟩,⟨Z644,(R u101 (R u71 Z1997 71) 101),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z4097⟩,⟨Z917,Z2343,Z3665,Z917⟩⟩,⟨⟨Z88,(R (R Z1364 u28 28) u31 31),Z2682,Z3934⟩,⟨Z459,Z1734,(R u121 Z2944 121),(R Z4015 u22 22)⟩,⟨(R u71 Z742 71),Z2117,Z3331,Z4120⟩,⟨(R Z1018 u88 88),Z2372,Z3778,(R Z1018 u88 88)⟩⟩,⟨⟨Z184,Z1434,Z2753,Z3954⟩,⟨Z488,(R Z1844 u44 44),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4037⟩,⟨(R u1 Z819 1),(R u108 (R u107 Z2253 107) 108),Z3428,Z4153⟩,⟨Z1108,(R u57 Z2490 57),Z3861,Z1108⟩⟩,⟨⟨(R u71 Z320 71),Z1531,(R Z2803 u120 120),Z3974⟩,⟨Z575,(R u101 Z1901 101),(R u121 Z3137 121),Z4059⟩,⟨Z894,(R u37 Z2285 37),Z3569,Z894⟩,⟨(R u57 Z1242 57),(R Z2565 u58 58),Z3885,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1313 u30 30) u58 58),Z2649,Z3916⟩,⟨Z436,(R u101 (R u65 Z1692 65) 101),(R u57 Z2926 57),(R Z4000 u22 22)⟩,⟨(R u16 Z653 16),(R u56 Z2023 56),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4103⟩,⟨Z945,Z2348,Z3710,Z945⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1373,(R Z2698 u120 120),(R Z3940 u20 20)⟩,⟨Z469,Z1757,(R u57 Z3001 57),Z4021⟩,⟨(R u71 Z751 71),(R (R Z2140 u44 44) u58 58),Z3339,Z4127⟩,⟨(R Z1022 u88 88),Z2376,Z3801,(R Z1022 u88 88)⟩⟩,⟨⟨Z190,Z1447,(R u56 Z2764 56),(R Z3960 u20 20)⟩,⟨Z499,Z1867,(R u108 Z3097 108),Z4043⟩,⟨(R u65 Z843 65),(R u108 (R u107 Z2257 107) 108),Z3469,Z4160⟩,⟨(R Z1124 u88 88),(R u57 Z2503 57),Z3866,(R Z1124 u88 88)⟩⟩,⟨⟨(R u71 Z328 71),Z1535,(R u63 Z2817 63),(R (R Z3980 u20 20) u22 22)⟩,⟨Z586,(R u101 Z1936 101),Z3158,Z4079⟩,⟨Z901,(R u101 Z2307 101),Z3575,Z901⟩,⟨(R u57 Z1250 57),Z2590,Z3897,(R u57 Z1250 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
