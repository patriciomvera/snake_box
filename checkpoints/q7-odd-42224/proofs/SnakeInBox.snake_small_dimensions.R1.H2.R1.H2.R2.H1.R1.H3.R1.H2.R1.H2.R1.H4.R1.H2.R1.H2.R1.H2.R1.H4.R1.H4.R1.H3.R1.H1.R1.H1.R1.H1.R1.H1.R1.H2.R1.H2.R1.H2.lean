import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 16107880560) (lf 55528894308389) (lf 55528894308389)) (lf 15637995717) (lf 68727060930637)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 14430150867) (lf 1007715)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 139103322218709) (lf 1720442135784570974)) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (lf 1135012671697289372) (lf 13134568226422339960868) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (lf 125906229469349) (lf 1794255) (lf 139104396091621)) (node (node (lf 14027202705) (lf 12214255623) (lf 14027202705) (lf 14027202705)) (lf 15906250925) (lf 120960574963908) (lf 1728691)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387137825643986964) (lf 1008928926708908190) (lf 3252619)) (node (node (lf 53330676293663) (lf 12885450816) (lf 53330676293663) (lf 53330676293663)) (lf 4228341791) (lf 108203214782563847118569510) (lf 3522861))) (node (node (node (lf 1368199) (lf 3195245) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 14832771277) (lf 7584210991)) (node (node (lf 29139004465171) (lf 15301927012) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 6376087635) (lf 2015464)) (node (node (lf 84122707067016) (lf 11543371820) (lf 84122707067016) (lf 84122707067016)) (lf 9076653868811560468630) (lf 141302345490641) (lf 3244301)) (node (node (lf 106113677893785) (lf 15033983072) (lf 106113677893785) (lf 106113677893785)) (lf 1441187619047604256) (lf 16175145191) (lf 3440955))) (node (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 22542605918217) (lf 62127843418129) (lf 13577312605488510992464)) (node (node (lf 99516339626131) (lf 10201194520) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446929) (lf 68725987057749) (lf 16846119099)) (node (node (lf 10477894764999764770828) (lf 116560312827956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12550774941) (lf 6913024035) (lf 3473689)) (node (node (lf 11476967587) (lf 15302516836) (lf 11476967587) (lf 11476967587)) (lf 55531042021381) (lf 7449960547) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 131956428636256) (lf 55528894275589) (lf 55528894275589)) (lf 15638077577) (lf 68726792429613)) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (lf 129204227498147) (lf 14430134419) (lf 811059)) (node (node (lf 10256524826167014998022) (lf 14362574876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148170915) (lf 139103053717709) (lf 1720439936224313406)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 35738356244527) (lf 130307497435301) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 1925339) (lf 139104396091565)) (node (node (lf 3422724115) (lf 12885426183) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 120960574849172) (lf 974903)) (node (node (lf 48930482233367) (lf 14362673192) (lf 48930482233367) (lf 48930482233367)) (lf 1499191) (lf 53332690051153) (lf 3326211)) (node (node (lf 35736342732817) (lf 116561118134336) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405495) (lf 8781695141208057757862) (lf 3424565))) (node (node (node (lf 22541666230281) (lf 3260783) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 16107233392) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 14967087323) (lf 8389615723)) (node (node (lf 32437539397651) (lf 123156845821996) (lf 32437539397651) (lf 32437539397651)) (lf 11585104751532957909018) (lf 141302345375905) (lf 3260687)) (node (node (lf 123708011454617) (lf 15436636262) (lf 123708011454617) (lf 123708011454617)) (lf 17248559265) (lf 16175145189) (lf 3375425))) (node (node (node (lf 9887797112474236461060) (lf 3252619) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929636) (lf 15101206733) (lf 13577312604388730732592)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 68725987057693) (lf 208915598884972)) (node (node (lf 10805813397) (lf 126455917625396) (lf 10805813397) (lf 10805813397)) (lf 12953493661) (lf 15369789603) (lf 3244315)) (node (node (lf 8338730055520019054755) (lf 16107823216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15369609413) (lf 16846266603) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 138553766936676) (lf 125905424130211) (lf 125905424130211)) (lf 127556637982856) (lf 110016824881924623630434348)) (node (node (lf 3288604689) (lf 10469212167) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 51132995510293) (lf 2023651)) (node (node (lf 118207768879251) (lf 131951865233436) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 9298167940976811278492) (lf 17248952545)) (node (node (lf 14966579351) (lf 13893058618) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 1062975421309026468) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855876) (lf 7315529805) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 1695879) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 1108003719927611542) (lf 2023607)) (node (node (lf 84628054144109948558278664) (lf 131952670539816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11437512780695877238806) (lf 53332689952801) (lf 3514795)) (node (node (lf 53328528744465) (lf 126456722931776) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309471) (lf 1908841) (lf 3359031))) (node (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 909391) (lf 1974385)) (node (node (lf 29139004465157) (lf 92369177608216) (lf 29139004465157) (lf 29139004465157)) (lf 26941055115281) (lf 1810525) (lf 1007707)) (node (node (lf 10404369013426501148690) (lf 138550008840236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9224227823600260169882) (lf 9445746397716005126304) (lf 3490067)) (node (node (lf 8265006124671490523280) (lf 16913031292) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 680003) (lf 15638241449) (lf 3506497))) (node (node (node (lf 253969) (lf 3375485) (lf 253969) (lf 253969)) (lf 10920940892388331913224) (lf 15101206673) (lf 141303419117745)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497320592) (lf 68725718491165) (lf 208915598770268)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (lf 16980123805) (lf 1876069) (lf 3490077)) (node (node (lf 55528088969251) (lf 123159530176596) (lf 55528088969251) (lf 55528088969251)) (lf 125908377247941) (lf 68727060930667) (lf 3244369)))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 12175328519692063703106) (lf 132507057873069)) (node (node (lf 10805715081) (lf 11543085063) (lf 10805715081) (lf 10805715081)) (lf 26941055082509) (lf 12544200348022960848916) (lf 2056403)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (lf 1387137825643986964) (lf 6510338079) (lf 3162371)) (node (node (lf 35736342749213) (lf 125356808634426) (lf 35736342749213) (lf 35736342749213)) (lf 34638576148527) (lf 61029808365607) (lf 3309867))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 5167947789) (lf 62129856929895)) (node (node (lf 7748434236364146507923) (lf 1753223) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 189122443157588) (lf 17249001705)) (node (node (lf 10330573015638421438472) (lf 102266124582956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1107989974220161190) (lf 12986944728738600517664) (lf 3227913)) (node (node (lf 88521357631641) (lf 14227767363) (lf 88521357631641) (lf 88521357631641)) (lf 1441187619047604256) (lf 62129454227497) (lf 3506487))) (node (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (lf 8486285992611741450374) (lf 1958095) (lf 62129856913457)) (node (node (lf 83418980732527781374738436) (lf 102264782405656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695672337) (lf 68725718605909) (lf 16980599019)) (node (node (lf 1286173) (lf 12080144436) (lf 1286173) (lf 1286173)) (lf 16980123835) (lf 6913040483) (lf 3277079)) (node (node (lf 2886000675) (lf 1753295) (lf 2886000675) (lf 2886000675)) (lf 1728707) (lf 1908905) (lf 3211591))) (node (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 1728595) (lf 1007735)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (lf 3557187619) (lf 123709890977949) (lf 8255299679)) (node (node (lf 4228112411) (lf 13893025846) (lf 4228112411) (lf 4228112411)) (lf 16979959965) (lf 13134568226422340206660) (lf 3424547)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 1468216364241534982) (lf 68726792478765) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 55528088969221) (lf 16913186940) (lf 55528088969221) (lf 55528088969221)) (lf 13356277897) (lf 68727060930605)) (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (lf 10994520702001000833058) (lf 14698586323) (lf 1007699)) (node (node (lf 17044108140563) (lf 10469629980) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 123709890928797) (lf 1720442135784570942)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (lf 1135012671294636188) (lf 130307766132963) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (lf 125905424130181) (lf 1925327) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 12214919222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218149) (lf 120960574963860) (lf 1126035161941164210)) (node (node (lf 1253401) (lf 11274936360) (lf 1253401) (lf 1253401)) (lf 169328347742228) (lf 1004422578034032798) (lf 3260675)) (node (node (lf 18143888220177) (lf 13087801408) (lf 18143888220177) (lf 18143888220177)) (lf 4228309039) (lf 128108608413863) (lf 3178801))) (node (node (node (lf 1630343) (lf 3309933) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 14832738501) (lf 7449960551)) (node (node (lf 46732801122323) (lf 15435874311) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 6376087579) (lf 2097384)) (node (node (lf 87971199107208) (lf 13892943916) (lf 87971199107208) (lf 87971199107208)) (lf 1531963) (lf 141302345490593) (lf 3162383)) (node (node (lf 123705863938201) (lf 15301640259) (lf 123705863938201) (lf 123705863938201)) (lf 175926222913568) (lf 1908967) (lf 3522875))) (node (node (node (lf 24740957888517) (lf 3424627) (lf 24740957888517) (lf 24740957888517)) (lf 57727112241189) (lf 62128917192721) (lf 13577312605488510992432)) (node (node (lf 117108525670547) (lf 13892780056) (lf 117108525670547) (lf 117108525670547)) (lf 91880723694654925561987088) (lf 53332555767837) (lf 1135045110511911098)) (node (node (lf 10478164982626875818004) (lf 14362771508) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16980074669) (lf 106993846205060452603936802) (lf 3490073)) (node (node (lf 11476983971) (lf 15435874383) (lf 11476983971) (lf 11476983971)) (lf 11953868503918561476612) (lf 7449960491) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 138553498501216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127557309087940) (lf 59930162339885)) (node (node (lf 2214731785) (lf 3539327) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 14698569875) (lf 679987)) (node (node (lf 10256632915856606773254) (lf 123155772080156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12148170899) (lf 121510330736797) (lf 17249050865)) (node (node (lf 12819095707) (lf 12482797626) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 1062977070778040516) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 1812127763) (lf 12886007872) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 1108007568553951430) (lf 7986798647)) (node (node (lf 48929945346057) (lf 123156577386536) (lf 48929945346057) (lf 48929945346057)) (lf 11437260579116744491030) (lf 53332690051105) (lf 3350935)) (node (node (lf 53328528777233) (lf 14362869824) (lf 53328528777233) (lf 53328528777233)) (lf 106115691372719) (lf 9076843046387410583718) (lf 3473717))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100616656707747) (lf 663631) (lf 1080995317913600174)) (node (node (lf 29138736029701) (lf 16912449543) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 14832853203) (lf 8389615707)) (node (node (lf 50031738724379) (lf 125355869110316) (lf 50031738724379) (lf 50031738724379)) (lf 11585104749883086422042) (lf 1153045214564942032) (lf 3293455)) (node (node (lf 7084274890716363292816) (lf 16107044931) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1153027620231053472) (lf 16175145189) (lf 3408193))) (node (node (node (lf 9887797121270329483268) (lf 3449251) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89464347790445215167578120) (lf 16174948557) (lf 141303419363565)) (node (node (lf 117108525703317) (lf 125354526933016) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 68725718556749) (lf 208915598884956)) (node (node (lf 14832378013) (lf 131953475846196) (lf 14832378013) (lf 14832378013)) (lf 16980123829) (lf 15772475619) (lf 3277083)) (node (node (lf 1351717) (lf 16912449615) (lf 1351717) (lf 1351717)) (lf 15369674949) (lf 9224444023324234498218) (lf 3440973)))) (node (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 131956831289446) (lf 99517413499043) (lf 99517413499043)) (lf 127557309087880) (lf 110016824868412175078228012)) (node (node (lf 5436088337) (lf 10470088732) (lf 5436088337) (lf 5436088337)) (lf 26941055131685) (lf 12544200349672429731908) (lf 2023635)) (node (node (lf 100615985504407) (lf 138548935098396) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 9298167940976408625308) (lf 17248952513)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 4362592311) (lf 1062977070777794724) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 5436448781) (lf 9298240007368016167084)) (node (node (lf 12013707411) (lf 14227767303) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 1108007568553853078) (lf 16577781975)) (node (node (lf 10330573015638421454868) (lf 138549740404776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437512784544503480342) (lf 53332555800609) (lf 3547567)) (node (node (lf 53330676293657) (lf 131954281152576) (lf 53330676293657) (lf 53330676293657)) (lf 864796144299262110) (lf 62129454243941) (lf 3408183))) (node (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (lf 127005338427555) (lf 1712335) (lf 62129856946281)) (node (node (lf 46731190509573) (lf 94568200896536) (lf 46731190509573) (lf 46731190509573)) (lf 62125695672361) (lf 53332555817045) (lf 1007675)) (node (node (lf 102815008776339) (lf 100067638165556) (lf 102815008776339) (lf 102815008776339)) (lf 12953542837) (lf 1153045214564843680) (lf 3178773)) (node (node (lf 1335331) (lf 14227767375) (lf 1335331) (lf 1335331)) (lf 811075) (lf 1974505) (lf 3522881))) (node (node (node (lf 385041) (lf 3391869) (lf 385041) (lf 385041)) (lf 1044928033423917192) (lf 16174948497) (lf 8892402629997261095088)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 105180088500219139439820828) (lf 17249050861)) (node (node (lf 4228128799) (lf 12214362166) (lf 4228128799) (lf 4228128799)) (lf 12148121757) (lf 59930162520133) (lf 3522845)) (node (node (lf 29140078338083) (lf 125358553464916) (lf 29140078338083) (lf 29140078338083)) (lf 125908377182341) (lf 62129722712109) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 1695949) (lf 139104127639781)) (node (node (lf 11879456905) (lf 11543830572) (lf 11879456905) (lf 11879456905)) (lf 11068262641749675245580) (lf 12544200349672429617172) (lf 2056371)) (node (node (lf 118209782210711) (lf 102265856147496) (lf 118209782210711) (lf 118209782210711)) (lf 169328347856932) (lf 12913153249393756454942) (lf 3187075)) (node (node (lf 53328528793629) (lf 126456320278586) (lf 53328528793629) (lf 53328528793629)) (lf 34638576148511) (lf 108203214782563847118798918) (lf 3326251))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 7315628109) (lf 7584211051)) (node (node (lf 1220629) (lf 15033171975) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 1794139) (lf 17181884648)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (lf 1107989974220161174) (lf 12986944728738600452128) (lf 3326217)) (node (node (lf 106113677910169) (lf 14228676692) (lf 106113677910169) (lf 106113677910169)) (lf 175926223028272) (lf 132506789404901) (lf 3522871))) (node (node (node (lf 11342585993) (lf 3506545) (lf 11342585993) (lf 11342585993)) (lf 8486322024707295297670) (lf 1712209) (lf 62129856716849)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 51133398294557) (lf 16980599003)) (node (node (lf 18143888236565) (lf 13087703092) (lf 18143888236565) (lf 18143888236565)) (lf 12550840493) (lf 7181475939) (lf 3375385)) (node (node (lf 3422871587) (lf 15033172047) (lf 3422871587) (lf 3422871587)) (lf 1859779) (lf 7449976939) (lf 3227975))) (node (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 6107603027) (lf 974947)) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 139103053766869) (lf 8255168575)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (lf 864793395117523100) (lf 13134568226422340206628) (lf 3178789)) (node (node (lf 24741763391493) (lf 15034138720) (lf 24741763391493) (lf 24741763391493)) (lf 15503909063) (lf 68727060930661) (lf 3391829))))) (node (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 125359358771296) (lf 29140078338053) (lf 29140078338053)) (lf 15637995657) (lf 62129722466349)) (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736874783114616866) (lf 14295916691) (lf 1007667)) (node (node (lf 30238247673875) (lf 13892812828) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 123709890863261) (lf 1720442135784439870)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 130307766132901) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 1794243) (lf 132507057823917)) (node (node (lf 1204243) (lf 12482723847) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 117112082825364) (lf 2023543)) (node (node (lf 18143619768341) (lf 13892911144) (lf 18143619768341) (lf 18143619768341)) (lf 12148056213) (lf 1843297) (lf 3285391)) (node (node (lf 35736342732825) (lf 12885549120) (lf 35736342732825) (lf 35736342732825)) (lf 4228309023) (lf 9076870068535266394310) (lf 3375413))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 15906480325) (lf 7449960495)) (node (node (lf 15944596496389) (lf 15436144742) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622125) (lf 8255135771) (lf 2056315)) (node (node (lf 87971199090824) (lf 116559775957036) (lf 87971199090824) (lf 87971199090824)) (lf 11584834533905444192282) (lf 141302345474257) (lf 3211535)) (node (node (lf 106113677861009) (lf 15302418532) (lf 106113677861009) (lf 106113677861009)) (lf 17248559295) (lf 15638257833) (lf 3277119))) (node (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (lf 26940786647049) (lf 12396644407632502292496) (lf 13577312605488510795824)) (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (lf 91882494582086001678942224) (lf 68725987057741) (lf 2072701)) (node (node (lf 10478164982626875768844) (lf 123157382692916) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16980074653) (lf 15504023779) (lf 3522841)) (node (node (lf 15235080355) (lf 15436734566) (lf 15235080355) (lf 15235080355)) (lf 11953940561512599404548) (lf 109412288176133265261609002) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 126459138850916) (lf 95119098552483) (lf 95119098552483)) (lf 114362498449544) (lf 68726792233005)) (node (node (lf 3288473609) (lf 10200743943) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 1744981) (lf 13651140118577370775602)) (node (node (lf 87421443301523) (lf 125354795368476) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 139103053717661) (lf 17249050849)) (node (node (lf 14966579355) (lf 13087752250) (lf 14966579355) (lf 14966579355)) (lf 4362592315) (lf 1062977070778040484) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 8412526040113757855906) (lf 5436448837) (lf 139104127590573)) (node (node (lf 5570224147) (lf 1597575) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 999917328870719638) (lf 2023655)) (node (node (lf 48930482233365) (lf 125355600674856) (lf 48930482233365) (lf 48930482233365)) (lf 11437512784544503578662) (lf 53332690018385) (lf 3449251)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 9076870068535266164902) (lf 3506485))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059377319) (lf 647239) (lf 1080995317645164718)) (node (node (lf 46730922074117) (lf 16912539772) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446959) (lf 14967070875) (lf 8389615675)) (node (node (lf 10404224882845128286226) (lf 126455380754476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124557991190806554) (lf 1013431976714698912) (lf 3326223)) (node (node (lf 8265006124671624773784) (lf 16107724912) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 565315) (lf 1908965) (lf 3440961))) (node (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940888539839889416) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 99516071190661) (lf 126454038577176) (lf 99516071190661) (lf 99516071190661)) (lf 132503030833297) (lf 51132995575837) (lf 1711436586065690716)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 12953428125) (lf 15504007331) (lf 3326235)) (node (node (lf 24741763391523) (lf 16913129596) (lf 24741763391523) (lf 24741763391523)) (lf 14295801989) (lf 1941613) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 138553901154406) (lf 125905692565667) (lf 125905692565667)) (lf 127557309071496) (lf 132507057873125)) (node (node (lf 5436219409) (lf 11274616839) (lf 5436219409) (lf 5436219409)) (lf 59926672416811) (lf 12544200349672429731860) (lf 2023603)) (node (node (lf 118208171548823) (lf 94569274638376) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 1826911) (lf 17248821441)) (node (node (lf 1318945) (lf 14362820666) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 1892455) (lf 3244331))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 6241755205) (lf 9298240007367613317292)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 10330573011789929414664) (lf 98967589650476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 93696104730988573316399126) (lf 53332287299617) (lf 3383707)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 57731273498665) (lf 3424567))) (node (node (node (lf 11342520453) (lf 3441009) (lf 11342520453) (lf 11342520453)) (lf 127005875298467) (lf 1695943) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 68725987057755) (lf 8255266875)) (node (node (lf 120409073901723) (lf 102266661453876) (lf 120409073901723) (lf 120409073901723)) (lf 12953542829) (lf 1153045214430625952) (lf 3211543)) (node (node (lf 2617548835) (lf 14228774996) (lf 2617548835) (lf 2617548835)) (lf 1614019) (lf 16175145129) (lf 3547567))) (node (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (lf 1044931881915957384) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 105181121531399715726917660) (lf 17249050845)) (node (node (lf 6375612447) (lf 13087719478) (lf 6375612447) (lf 6375612447)) (lf 16980025517) (lf 57731139018789) (lf 3178785)) (node (node (lf 55528357404707) (lf 126458065109076) (lf 55528357404707) (lf 55528357404707)) (lf 8412670172895966150788) (lf 68726792478821) (lf 3227987)))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 1794253) (lf 130307900350637)) (node (node (lf 14026940553) (lf 12080021511) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786292772) (lf 121510330785989) (lf 1859795)) (node (node (lf 6715326495144419672198) (lf 105564391079976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 169328347856916) (lf 123710025195679) (lf 3195139)) (node (node (lf 35736342749209) (lf 131953878499386) (lf 35736342749209) (lf 35736342749209)) (lf 4228341815) (lf 108203214782563847118798886) (lf 3391789))) (node (node (node (lf 1122439) (lf 3457387) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 100344827939109294114897932) (lf 7584211047)) (node (node (lf 29138736029715) (lf 15033491552) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 6376104027) (lf 17181884648)) (node (node (lf 720660063086346376) (lf 11543273516) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107986125593821334) (lf 12986944728738332016672) (lf 3178765)) (node (node (lf 123705863954585) (lf 1753155) (lf 123705863954585) (lf 123705863954585)) (lf 175926223028256) (lf 15638257893) (lf 3359035))) (node (node (node (lf 11342651529) (lf 3539313) (lf 11342651529) (lf 11342651529)) (lf 1384489) (lf 62128917192781) (lf 62129722695729)) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 68725718605853) (lf 16980598971)) (node (node (lf 51129505521691) (lf 12080242740) (lf 51129505521691) (lf 51129505521691)) (lf 12550840477) (lf 6778806307) (lf 3408153)) (node (node (lf 87650737709102135901454371) (lf 15034081376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1613893) (lf 7315742819) (lf 3342663))) (node (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (lf 58827026571307) (lf 5704933395) (lf 974931)) (node (node (lf 7822122132367603810436) (lf 105563585773596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959873587) (lf 121510733455517) (lf 7986733119)) (node (node (lf 4228112407) (lf 14362787894) (lf 4228112407) (lf 4228112407)) (lf 1135012671697354924) (lf 13134550210374361710628) (lf 3227941)) (node (node (lf 55528357437477) (lf 15302574180) (lf 55528357437477) (lf 55528357437477)) (lf 8486466157489704943750) (lf 62129722662989) (lf 3424597))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 15637979273) (lf 68726792429645)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 10994736881380318601250) (lf 14698602707) (lf 811091)) (node (node (lf 30238650343447) (lf 116558702215196) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 139103322218653) (lf 1720442135247568958)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 128108474179749) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 1925315) (lf 139104396091597)) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 990909030104334484) (lf 974951)) (node (node (lf 13745439023113) (lf 116559507521576) (lf 13745439023113) (lf 13745439023113)) (lf 99517749035156) (lf 53332690051161) (lf 3293443)) (node (node (lf 53328528777241) (lf 13893107776) (lf 53328528777241) (lf 53328528777241)) (lf 96111964126363120197550110) (lf 9076870068535266394278) (lf 3391797))) (node (node (node (lf 22541666164741) (lf 3244399) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 15906611405) (lf 7449927727)) (node (node (lf 29139004497941) (lf 16107044871) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688749) (lf 104576584825608357357961242) (lf 1024123)) (node (node (lf 32437673631771) (lf 14362705964) (lf 32437673631771) (lf 32437673631771)) (lf 11585104751532957909034) (lf 141302345474209) (lf 3244303)) (node (node (lf 123705863905425) (lf 15435874371) (lf 123705863905425) (lf 123705863905425)) (lf 141300197744801) (lf 15638257833) (lf 3350935))) (node (node (node (lf 9887652997286160605188) (lf 3539315) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 10920688686960707141640) (lf 12396716465226540220432) (lf 13577312605488242360368)) (node (node (lf 86321931657349) (lf 14362542104) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 53332555702301) (lf 1711436586065690716)) (node (node (lf 10537361557) (lf 125356405981236) (lf 10537361557) (lf 10537361557)) (lf 12953493677) (lf 15772459235) (lf 3195163)) (node (node (lf 15235113123) (lf 16107044943) (lf 15235113123) (lf 15235113123)) (lf 14295867589) (lf 16040960235) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3293535) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 131956697071716) (lf 99517145063587) (lf 99517145063587)) (lf 1044949476048404616) (lf 110016382146554406048989228)) (node (node (lf 5435957257) (lf 10201653272) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 46734814781461) (lf 2056439)) (node (node (lf 100615582834835) (lf 126454307012636) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 9298167940976811344028) (lf 17249050817)) (node (node (lf 12819095703) (lf 12482895930) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 1044961022799544484) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 8412526037914533249156) (lf 6241787981) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 1695751) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 1108007568553951382) (lf 2023639)) (node (node (lf 10330320810210796666888) (lf 126455112319016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512784544503578646) (lf 53332690018337) (lf 3482023)) (node (node (lf 35736342700049) (lf 125357211287616) (lf 35736342700049) (lf 35736342700049)) (lf 105015911309487) (lf 9076870067985174806694) (lf 3522869))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 778319) (lf 1076488969238724782)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 9224371956933029675162) (lf 1007723)) (node (node (lf 10404368998033204142098) (lf 131952938975276) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325099) (lf 1153045214564941984) (lf 3457297)) (node (node (lf 8265006124671624773776) (lf 16912449603) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 581699) (lf 15638241449) (lf 3473729))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929608) (lf 16175079633) (lf 141303419347153)) (node (node (lf 117108257235077) (lf 131951596797976) (lf 117108257235077) (lf 117108257235077)) (lf 132503030800529) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (lf 16980123821) (lf 15772442787) (lf 3391773)) (node (node (lf 29139809902627) (lf 14363033684) (lf 29139809902627) (lf 29139809902627)) (lf 15369543813) (lf 62129722712165) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 138554572243056) (lf 125906229436579) (lf 125906229436579)) (lf 745549) (lf 139104396091627)) (node (node (lf 82209907429036952849055752) (lf 11275395112) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 24741897609229) (lf 12544182333624451366932) (lf 2056419)) (node (node (lf 118209782161559) (lf 98967321215016) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 6510338139) (lf 1157563658807279808)) (node (node (lf 18144022470681) (lf 123157785346106) (lf 18144022470681) (lf 18144022470681)) (lf 4362592287) (lf 61029942616103) (lf 3260715))) (node (node (node (lf 188423) (lf 3506535) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 7315497029) (lf 1957999)) (node (node (lf 14161240211) (lf 1753095) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 53332287332377) (lf 16577650871)) (node (node (lf 10330573015638421454856) (lf 100067101294636) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 855784546461073558) (lf 12986944728738600517712) (lf 3178761)) (node (node (lf 87046200935750735069642768) (lf 1695811) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356162593) (lf 62129454243881) (lf 3473719))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 1827023) (lf 62129856946225)) (node (node (lf 46732801122309) (lf 100065759117336) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446957) (lf 53332555816989) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953542813) (lf 1859683) (lf 3227927)) (node (node (lf 2885984291) (lf 1753167) (lf 2885984291) (lf 2885984291)) (lf 1630403) (lf 16175145129) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915941000) (lf 8855446076609906966672) (lf 9445818463007429755056)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 123709890978005) (lf 1153060609606910172)) (node (node (lf 2080595991) (lf 12214460470) (lf 2080595991) (lf 2080595991)) (lf 16980025501) (lf 59930162274341) (lf 3391779)) (node (node (lf 55528894275619) (lf 131955623329876) (lf 55528894275619) (lf 55528894275619)) (lf 1630279) (lf 59930565189677) (lf 3277139)))) (node (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (lf 99517145063557) (lf 1925325) (lf 139104127639725)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786243596) (lf 117112149942421) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 11274838056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387137825643986964) (lf 123710025162911) (lf 3227907)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 108203214755541699262988326) (lf 3457325))) (node (node (node (lf 1237127) (lf 3178861) (lf 1237127) (lf 1237127)) (lf 30239724199971) (lf 14027432133) (lf 62129856897071)) (node (node (lf 46730922074131) (lf 15301640199) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 6241869851) (lf 2097398)) (node (node (lf 87971199107220) (lf 13087637548) (lf 87971199107220) (lf 87971199107220)) (lf 1107989974220062870) (lf 12986944727638820388896) (lf 3195149)) (node (node (lf 88521223381137) (lf 15033172035) (lf 88521223381137) (lf 88521223381137)) (lf 1441187619047604256) (lf 15638257893) (lf 3391803))) (node (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 53331750395921) (lf 62129722499121)) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (lf 62125695639569) (lf 53332555767885) (lf 16846250171)) (node (node (lf 18143888187405) (lf 13893009460) (lf 18143888187405) (lf 18143888187405)) (lf 16980074677) (lf 7181492323) (lf 3424537)) (node (node (lf 11208532131) (lf 15301640271) (lf 11208532131) (lf 11208532131)) (lf 55531042086981) (lf 7315742763) (lf 3162443))) (node (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 12470404363979179180050) (lf 974899)) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405347) (lf 123709890928845) (lf 7449862207)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 1135012671697354908) (lf 13134568224772871192612) (lf 3211559)) (node (node (lf 29139809902597) (lf 15436791910) (lf 29139809902597) (lf 29139809902597)) (lf 14027382981) (lf 62129722662957) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c343857a947328e4138478d90d61e322ddc5bb0b192f163858a3a947328e43c64bc382320cf23f1c7e308312f060d283bc977f04e43c788590ec12ef6412878a9777045c2584bb98bb21b025dbc5b9008a09c25dac4b7036604ca5d9c5590bfe15ea5d8c57d0d0e125a5d7c38506712eb61ee849a97571a3c5d4c5cd0d752e9e08b833a974b033c24b4ba387d2162a5d0c24b067107ee0fd82708fcb2024392c4190e4a1f921ccc23907320cb25cfc81d0ec52e761f7858e97370cf419c8101070a2e660998b9787722e5651c875e8e5b1ea43d5872d0e5e21dc4148b938dde1a042bd4b9185ee028a531c305067906f60de8a62971f045c19e4b8d8aca1acc1fd85bf0b552e2e35685c309992e26355823d06592e1e2d885790b0215641038201129a171448a4b8594960eea5c1c03700720cc25c0c57b0d021ba25bfc5b5047a09a255dc6850cfe2aea0abc6a306a2120c0c4815696fb172438986bc96f706cc54b86e896f314042544231819e0c8a116c22d001608c25bbc09304d20ac438dc0770e861c6c3f684648f8b1d2442587c48ea7173c111827281b3001c06c871910da1d4a5bac56507d616fc2c74b7387260eea5b8ca5516c921fe43f88810f492dbe51e887085d30ba40424b6d81de12923efc71b0fbe10625b5c2f706352da62ac857a96cf21bc38e4b658d8e1ba25b1c2f706422954374470990d621da266c3fb16261a742d541d18d520e4c31e85b7143d07360e6807903a106360c684cd0a411c1e38486790e0d2d86369834696bf19fc342870496bb1a04342857d16b728c418d4b598d1e1b025abc8770ffb21ac3fe4b0583062c125aac6a9073a0cba5a9c479095d2d4634286ea969f0fac2c54b4d88f6136424c4b4b8c7a198225ac3fb09692d262b4858c8ee31f8420c47318e621dc25a3c221064d2d161fd8968968703ac5a0c50d167f12042514b3d8c7a199a59dc16706a12ce62ec86c285370a6c14f85df050d2cde2e986ba966b1a742514b3388d21552598ca7f10e12ab613a81df04ed20be556882e965f0ea419d4b2d8bb22ca2595ca6b092d2ca635886c0964f2b5c1e14b0b80862c2a592c63d0b392c8e2be88290e5e1eac1914b218aca162a58fc62d0b191dbe43a876e963b0f0c58dcad70645072e2a58555030e072a58cc2eb04ed2c5e22284430ded2c56577841108260fa423b4b1387f61acc2584b118d8e18243744b0f8d9a1baa586c6830dd52c2e3608b098d5a1abc1fe4aff95fe2b8a583c6910b192c162a481ce95db0a7c57686e89607216443c4b0187d6163a57fc41308220f9c23b4afd95d6005257dc31f15f328c42be4af78d2a0cfa57ac81d10f52bce0c2808495e31cbc3d54aef88a6115420947738e661dca576c8790f3f21643cf4aeb87aa0f5c2084ae990a6209643a882495cf0f240a14ae58906128a571c413082210fc1fa4ac78d3a15a456384a495c30fec2d54adf8eaa1d9e43787668f3b21d43ce4add8d5a1b02527ca4f10492b6e3578ad98b9a1b0256bca230f951e4e43787928a3b14742674ad5949e1dba569c5590afd2b4638586c2937726ec00a4acf88de104a566c70d0d852b2e38786c2959311bc2aa4ac781be0052413c86b104d26364c688a700292b162e686c28f2f1dac425879695871abc3604ac192ae1c3c4b64abf8ba208841394abd93560dac4b145998b321c0a2cbc5970e051e0e425878295772a141dd4ab98d621afa55bc38714812ad653f88148f6304043d88330956728f43c44ab18ade1a8a557c6af0d7d2ab6440885095570e7438247b182661ec4440875a955318fc31c8aa780ee10643a2886f0fc12a9619c833d031e047a551c695064d1cd639a87b095430f7425247358e6a1f241de4a9f8a06128a54ec5c90d752a6e28084a295331ab42de86bc952f292c1e1481b903a206a2c3c587094921ce29c887310ea205a54ac48109612a4e1c983bc952316c453b4a8f9492214a546c7cf15171cbc42b8a769513198c3808a8794fe2142542ca6f0e052a0e1e08a6f94de21fa419c86b10651eee39987ba9503173c2c64a7f910221fa53ec83310d6221253dc305067529e636e86a294ef18f43314a75834a0f0a539c8850f6b21ac3da4a7189061a8a537c8810f911ebe39987ae94db120425547a78f4e21d43ae4a6b90021eb2534c0df090a128a533c4ef0dd529960f5827694c7071c042485f90be1a3239bc077009a1d0c436873694c31aac2ce868906611d363ee872b80ee1cac3a64a5f89d214e2051c1f9063501be03780a294bb081c18d4a5b8b9218942c64a5984020c6a52bc2f70dde0c7452aca2710ed2006398880094a70bdc18e4a4d83662932528ca4b0779293e43a87ca949b0ef43758a4b8f96292643a88728917122c3514a478d5615640fe823d0af61674522c823148722044174a418d560b3c11e83b9065a28fe3e48a3d91021ec251dc5d50d7928e643587cc946f05940b180630292051c51ac00700ee1c7443787448e43001c38fc7210e3d28ce2bd8a318f5628be42c8828945b0bd418e47d38e661f4a3fdc8750ff528ae00384190e3e21a43f14a298a021bda513c72d0f51289636686e888eb11d41778674944721d43d34a218e8621b43d14427884e005250fc23d0b3a1a241964a1d848618fc2ce44e788ba139c29f4a1b87d6128250cc2d70775) (ReplayFast.packedGroup 6 0x2d60c480b50241240634c84a291bf26fc4ed88bb146922f616685f1154d22d617a886b063a22b651187b29103159c3514875862a0c4c212451d85f20bec390415589061b840aa84f70a391d2e28b87e90e4a1d2c394855d10bd054e49685fb1261043618a8485021a054c05c486f8d321292436c8f304022432435c2f5065d21a617a832c8b5316a434885ac8ef71c64390877b0fc6181c105486782e62dda432cb1515d5218e3668b6290c30bf455b485988aa2c1200ac8c90029212645e884890832334420483d911e20f241dc8a3107520d645588349043227c4104857916a26ea40ec8c5103920464498810901f23044074807912e201a3e3c89b0f8d10ae458842a87af010c1eb466b858219aa425c45516110ff622a83fc87f311341e783f8885722b42154013802610aa006c00d08550046008842a802b273400a484993820052420c9d1002920f646f8014907725d400a483593460052410c95b002920764e480149023240400a480f938a0052403c92100291f1e49f8014884b109400a43d787ae00521ecc3d900290f561ea801487b70f6c00a47298f8e1ca23cdc7c70f351e1e3e387868edb1f1c3b6473b8f8e1cea20cc811083101de4088076800f204400347f79022203a391c84b0e451fd642588488ac721a42b1447f90d211fa3c0c8690f011df6434877c8eaf21a43ab47db90d21f6a3b8c86f0ee11c76437871c8fab21bc420473f90de1cfa3a1c86d0e851e463ea87908f431f543d0477790d61dda0eec86b03b91d4643a87508e8f21d43a347bf90ea1efa057c81d015d1d3e42c874e812f216404b47eb90b2215a3f3c8591069179644085e4898f2204263468d90ca1a323bcc8670d191dde431868c8ea3218434645e5907617923a7c83d0bc9158e4108562898f201c263447f8fea11fa3a5c7f708fd10f63f5843c88331f9c20c41dd8ef207723a3c77703b902be3a880ae812f1d3c04b40778e9601da3a1c74300ed1c9e3a38076800f1c9c00347238e46001a394c729000d19ae2f3866b0c952dde2258b7695ff12dc5e34aeb95d62bfa33acc210ce92c2e01b8be28fc311443f04ac787b62b1a571caeb15c5291e2da8a468e6f00d439b44cd8d661332582c3d7161528763558a1c813f027c5824b5585fa2d5255fc05d157d092601c8248848b00e412242478072091a23fc3d108fd158e1e9856288cf112c23343e5879a0f92324c4510c91146e227851a87c70f341f1404d806a0132025c03500950fe601d83f888cb112c232410b806e042a084c037021131be3888be894f71ac453d4b0987ae2c2202fc03d00bd11de2298476823f00fc08f4121807e048208ec03f02390966020825884af010412b425b8082096a290c4570a41192e22c864a8c9b1164326452388ae148a1fec3d707f9193e22c864e831b115c0c64c6d8c7a31ae2ac859c98d32f9c3754c678d660fec2d24c658eb21d263a4807696cf001c5b38754983713bc60d4c6385f60be40ff87208f8b1c0c33182cb0e02198c0c082df074f1f141d3471d8e3a001a630c7bf10ea220a3e1c7d50f851ef644087bc98bf1a242bd4c5d8d120c7a42fc88110bd01be02c806e908b0a240f4471f829e001c38f87688fc3106432487e110de211262dc515095531660a780050509315e35b811b0675315600580fe95e32bc418e4c538dd6314652a832297b72f6c3754c4f822e12b23d4c7a9010a0c3401f8041066d1ea64c887a8989b01740a24c4b91a208044754c498402283a3bac0770e8621b43ba4c1b81aa306a623c1150a3e12b2259c23d0c7a1682256c4ad0d2612ca622c6c70dd5310e119832c98831acc1fd84b28f8b1f1403b474990961d2261fc2011295309e17a8b8880df11cc0374675984e19d21fac3d507e930f61fd84aa987701140a04c39863e30de3c78268891f1a1c247857c986b044425747098d8e1c2233ac6750cee111c2f3842a986707040e4850e9863132c26484aa8883110c220840a985f1a8425743ad81ce05121d5c3ad07560212616c3dd081530ae10381f9125930a617a80a2984f0f541eb840a984b1a8419e4c23822e050a610c45908a619d260fc67d092930763048603141d144e2b285a48a1f144c20e850e98371c2418e47a9914e0212384c7a90e121baa60cc101182f14542574c1585ee0c82609c8770dcd304636387048e3321b438c80068e7321a439c4487896212cc2438520981f290c3c44c0d863a302e5358494981317545684c0789d21baa3f4c7e908311e9e18e87a7025d301625b80cf17f5300e3608c018d7e2ffe2e9871697fb08042dc8270977b15642da8b7f177a15ea5fdc1390f4e0c725fcc2f506612fde34984a097eb140c2544af3867a0cec15e8af297e70c9c35084a48ddf1a1434486ef17e320a42bd4bef8bb201742084bed8c7228aa5f5c4e109292fa62e986c297cf1a0c24a4be585ea0c6a5f1c107020a28d25f0c20117bf0bd418f4bdd863e2bc634584948f1f2bc43c74bdb96ae12525ecc7150d7d2f5e3748a8f0cd128862e7858e85c70b8c51080769607069c29f4af58dce20a658188288ec72bd43b147658bf61ba23afc86b0ebd1cce39987648e8b1d1403b4bd58ab2166a5e9ca3106412f461c283ca979f1f343da8b88979b170c35d472f8e5e1e3a5e5c68f17931c3c35e4bc7834e0324271853f092a)) (q (ReplayFast.packedGroup 6 0xcb44b189c112d1322e49c8997133a0b3c0d986a907260f043e48a3d148629fc0e8899b0d5a170c4d1868516be1c0c28a89950c6e0fec644c5a5190f1a7425549a3865a0cbc4e08994914f251c5c5894c913707744a4894f03660b741e04893859e0eec1a487bf0f95223e1bb893512aa0b3c17e83870d7e0eec35687c912d228f45c441dd859e0eea00ec3291346007444d88a71126223c1c384c503b932161ce86a905fa2d545e3832c98ff0e1c17e81a517821f243e587cd0fa228f43fd875f103631d24e4c9c918fe23c41ba88d498ff31fc4cf8c8386ea2552640c0130022263263fcc7f11ee0dd44894811802600444084c7f870e0bf45e087c9147a2e245f189c5099931f61fd813902660114080841116260f7423c8496938b06941c38bc10f9a1d7c17e87c9147a2e243e8881b0f961fec3868c75096e27ec4e28a0698eb032409c8133008e012463a84e30a7e126c22583cd178e307c1964c75937e276c5e3895a9843040428a8b5297c72c2435f49c99326239448382fd070e2f043e48a3d171227225e3c23918411c7e17e86a90da62d841a4870504fe130c38f4b158ed2053a00ec9a3003a2f1c5f18c75162a254c4c38c7986d625c258acb15096e31e463d89b50e2a282a63dc70f0e1a26b263ccabd18ef2abc5014c75922e24741b5893297c7254449a836b12752f1e47888d506d6236a5cac27b14692c565bb8be3162a244c4e789eb136a032438a87131416285c27181a705a62e5463a85c30b9a2f1c50a4b9582721d84501872f0d5e0d143604b158e1e1c3438589a1134a23f44d989ad0192138c0d38b1518ea170c2e68b950bfe26ba58acb15135531d61ce86a9008a31d451e8c7116a931d63fc8815093614fc639c3dd08b61052638c049008e0bf451e87bd065a24fc610c23516152c561ce86a905fa2c5409c81010eb628f45c4832d137726ec4d84be3957a1afc36186ad0ba6173450a8a17178f28445dec63d148f17fc5234b9593660b4c4d889af03fa2ef21a2c5b104de08f41a24b779312267c1b5895496c71abc5014abd957a1afa58ac1350eb628f45aa4abd8d5e2af200ec9a3003a24dc4c3891911ae23e416781a507861f2c4128b15096e25f44bf86af0e1a273258ac2cf034a0f0c3e8881b0f9a1d7c3e588250ede03240998139008e0404450897312fa1abc4e6870d12fe138c29c81630a2a146405584af021612241ec875503a61c724e6c6bb175216c42e185d31302260c4c2892183fa2eca00ec01d124223d447d88cf11e6244c16782fd070e12dc1dd890912161f24357870d147a1aec5c489758b86243a490c4db122a246c4688933070e2f0425b87cf125224ac3f586af0e1a1aec5d485550b62174c496845b126217fc16b866889b7136c4a8893911a60bf41c38bc1096e1f244a38949147a1abc3868b890e8f1aec2e1894c89b70b3c26d88d905fa0e1c1dd87c9147a2e2447689c511cd136e16781a5096e0f0c3e6878d098a267c4ca89970d5e1c3435d8ba90b8626644cd81fd16fd131616781a507861f343c687c9147a0e1c43082fd098a133650189c51429131617e84b716aa2c24080812b068a1aec38689fb140e25d426643458b62170c2e6827103fa283200ec01d11ea23ec47982cf05fa0e1c1dd87c9147a2e2448489c5121d007626289151236248c44a891f11a224cc17e8387178203240d287c90f961f343e78a3d0f7a1dbc3fd88250ebe1fac09981391252041c35784db003a0d1439b827f047e248200ec063003600740b284e312561c3435d8ba90b622ec449644db85aa0184047816509c624ac38685550d762ea423785b1125a273449844c5898a234c47888d911ba223447082cf05fa0e1c1dd87c90f9e1f4451e87bd14fe1fac40d8b89127e23b44e88aeb11d223bc27181ad09ce14fc29c86a90da62d8428c85170e06118c2f18aa6898b03240d2827d12a224e417e838717821f243e68a3d0ebe2e2409c8133128e253458480450202170c5758b1307f62e2c34e848907b22b8c0ef82530b4a16342f3864a84fb0e4c0d280c9059e0f0c3e6875f02720124023803502661f2c3fd87c90f7a28f413e89cf13d6267c1a282fd0e8d09f606481a5059e0f0c3e6875f026604e40248047006a1f2c3fd879d0f9228f40ee827d05fe08d44ad427d931e262c08282cf01922c2c390871904721f5c4ad868b092a125c27684db07ca1f8c0fe827d0bee0a720eec1a501920b3c1e187cd0ebe04e4024804702661f4440d87cb0ff61f243de8a3d05fa218449f84c5046a07b413f832d0cf60772262cb09020e041426288df0e1a1aec2e189e3138e2c2a584c6ad0d5e27fa262c0c909c614fc24d844b079a2c2a1a2c10501920bf43948b0b04f60d141a384c50d061b5424a84ed0fd12c165ca81388e8f08d40f6827f065a19ec3a34aeb8d5a1c2c55bc5c10d752746356870d0aaa1aec54c845b0b62170447588ef139b17fc33449a3932625844fc89a312f527264fa89ef138b1aa45aa832d138304044ddc2331715268e4a28907124e23944d189bb06d626a24ddc2fd070e2f040d287c9148228f44fa89ef09122c4c0808b549347241c47282fd10ae0dac4d48387178206943e48a41147a27d44f786ad0ada170c1fd85ab12eb08cc4adc6a9065924fe17e823904f624861968679068d0626491891f1469) (ReplayFast.packedGroup 6 0x24fa302c605111d268e16989eb139e232c3db87b90f6a1fac5cf8885101a1c14381863d0c762c24447860508ba19a42d886c08cdb26d438a8a0b073a1aa43898a1705fa27ac4e788cb0cda24fe5c48b55065a280c4e08a148cdb0bf41ce86d3035612dc35487b9147a1ed45cf871f110a2034382851900ee1d243cc876b127d01ce00b80731312264c46c836f16ee24e417a80cf03f20c7c3d687ab173e1cc440d87eb13461c3c1b78939131e22944c883a507460dc447d89bb132e2eac4ce866d0dee1b6436d8c7508da155263ac00d190119b64ca86af0d7619b42aa4bab98ea17b42ff86f71756266263ac2d3132a1abc35d85550b62116c33449bb896e20340d384e30e9204cc29c81630ed6041428b815093470dbc49c81f905ea033c18f87a5147a2e244cd86a91345229e456831e869b01dc3a487990ed60a140a7834c911f145c28c8aa6901b01240d881388e3f138c0d381ab096e1aa43ad87f9102a31d427385390a7e1ed428b88850e0618ec28c8463154d0c6609c813300922c2a039c01700e61c7c1ce83188feb011c1364319863226ea168c2d100c20a7a18cc2fd0d521fd41b7894503f20c643d98b8916aa21a44f789c113e90c66511831906e2031c48347f58da61aa417e836f0f2e1e943d68a3d0f7a29fc5cf880110362e245aa88690e0a1c0c0808233111e229c354886904722d54083810505fa2e243698b6106920a0432487f5098620343b5851b18ea053a447c6d30d520bf41b787970f4a29fc382844f147a21a411a8b55020e04143818b830f561e7c39787ad103620045cf87bd035618ec1b88b610692130c447851b101620343b387930e92053c14282d1009201840fc82710ca60a7a447c6d30d521c1417e83490986113c5aa8107020a2e0c63a88f5029e223c3b580470e9206c46024c75896e14940d38c7498b300346454abd8022203a4ddc9a90d52033c17e8797116a1e940808a3d13562e244dd8868952711f424a471f873a1c7c55e4a3780260044006882093a3004c008800d10691c7e17e870f0e1626cc35486d30e3e1ed444287050e06145431b863d13562c244d883fb0b86322249fc6d30f661ed43df888506922d8438287030986178c62c471f97122d5419686d5935627044d841ab8d5208e4320832d033729cc381407391b60dac1ce88d506de234c17e88e501461eac3f587a50f7a28f4470888d11ba2e2449f88ed06e2233c06a80730356138c0cd41ab8f5a1cc43d287bd02c605940a3814b00c201943958a370fd209fc36a834680e70dbc46982fd01461e9451e87ab171223b43f58073033723a40cd8aeb11dd066e16989d080e71e9451e87bd06de234c49f88e1111a06ac0cd87490eb20bf43698b55069205240844017802e0bd403989f911e2267c067838714a61e945118a3d0f962e241dd83bd142a2c2416e81b3142e282c2e087110d7501ce17a80731326236438f89390f2e0b3c449ca230f962dca38fc2f506f21e5c47d8a23034a1f2c549407385ea0e1c039884d11261e5c45989b913a625140ee81f90f920c6451e87bd14fe031c065871e91270e1c3d28a23147a1f2c5c481dd0776253416e8aeb129d213646984c583ba09f63e58a23014501ce17a829104fa0de42628797120e031c18c81ff00e51e5e067831c898b0e1c3d28a23147a1f2c5c48bc10776243c16e8aeb12210d160a78797050909f61c382f511ca0de446780d5063a1e945118a3d0f962e241de83bb11da06b416e86ad11d223bc3868ab6802f005c4fc88f1133e25b41a28951109a244c262827c909b056442688f08e3f2d54082871e909b0e1c17e81dd0f9228f453f884d0d521b4c5aa88930e0a041408384c3029e146c3b68812909b0e1c0ee87c9147a1f343af87cb0ff629fc3de89f9036612dc17e8b89142a280c4f589cf119627e42e18c7d017e033438fc71f00e23212266c077109a19221a2c38705fa23c41b9891317821f2451e8b890999005e00b8379068931fe4fd89c99716281a4e2c5c30b4d226e22e8aa680e70e1c17e88b31372274c4838bc10d521b4c3e48a3d0f7a29fc5aa8c85065a2d84381810500e608d426dc5e3000f001c3cc8284868b272400b401d8d5e258a00bc01d068a005c1bb8954802f323400b83771269005e00b838703ba1f2453f87bd147a0bf40ac86a916aa2e0c1bb8105020e256438f4345868a23ec49c899311b2136c13e4345803a005c17e8387068a1c34385889b11a6239446e888d11c2233c47488ef03ba136c0d686a90da61f243e88893147a1ef440d814902960cb45b084e7046a0a04515489b8e1a226c47a894509b631fa44dc38705fa1c2c386889b0f9228f45c48a7f0f7a1aa45aa8b83065a040408281070466223c4e289ef171627d21a2c38705fa0d1446981dd0f9228f45c48c7191da1d1e3568bcc868b0e1c17e834511ea2f043e48a3d17122c243a34345870e07743e48a7f147a1aa43698b550e0611441c382fd03ba1f2451e8b8916121f343c682cf0d76170c1a289c718e1223e47f871e803b223c00e4c8d86ee2352645c01100261f1a447c88f02b2234c46c82cf05fa0e1c1dd87c90f9e28f453f87eb171223b44e888e90d521b4c5aa8705112605fc28b80ab15bf053c56f8108911f223c386870b19160bf41c38377113624d44b287c903661aa451e8a4116aa))) (q (q (ReplayFast.packedGroup 6 0x26bc47e82f704021e5c3d287ad0f56200440d872f145e1fac2a88aff135a2c9c2f686f70db21b6c59989d0964f16c42bd85590b8626c22a8ca7f04020bdc4d289a1115216c40678c3917fa011c02485c31362156411d82370af617b42fe85ef0dee1b1431e86a7192e199c380885f0742116c28a888f08fa154446f486786de19de658897088d7219c2358677164e0b3c2e9894e964f17345c3823114461f2c1dd838d164d19de0678677187e2c9e2e9899c8cef06941bc85d3122111ae2f98b2705860b3c235846d996224da235c46d195a26444ce86290dee19dc36c86db08d631d2656c0cf187f294c51187cb167b0e341de446d834a2cf437b83790db21b6c6528911120a19dc2368811801a2042593c5f3164d2e1e0fc8c3e967b0de43148910964f2cf46594867819e0b7465a85b10b9a2c9c0d981a5195a22944cc88fb04020de449c82310bfe1eac511872f0f3e28bc3f587cb053e2e1c33483bb0872219a65cc037006a04d2593cb27133232de1008b1c996b17cc6568cb392de32c635886ba995b0b7459ec0cf13992c9e5938a528be7033c387870d0e1617cc4ce89b3141218161c68a5303662b5c1de45f38e1e033c59e8c7b12e222a44d089a5131212dc36982f70be60b2c16f8b290b6217344d78201063e1e943d687ab14fe20045178bb107be170c4d885590c7a1a9c302411b823612c2655c559184318f43538caa8c0b15ec38085ef111d17ce38789ab05ee1ac43698c7b0e1e26944d088a9019e32b4610893b172230143d287ab009229fc3f5834d136216dc31e86a700e6198c380839f0be61812610cc7b096e1c3c06783790f2e23f43d684e3173e200440d81331936308429c4cad85ee1b4c63d870f063a1ac46568caf869a26c2656c7ab0fd61e9453f85b70c7a1a9c33385310e012cf638680cf05ba27344cb8b3d13292efe3e48a7f0e0d2cf625b81b3131e262c45282dd019e2cf42d885cd133208045df80470092170c4cd85590c7a1a9c6558c8b07821f243e58a7f144601cc342831e99571f6c28e83f9063e166c5d6c7e70f552cf606782dd036632ac25b8b3d133218b41bc8b1d078623ec0f587cb09c6164c3fd8bac995724e4651c1f916392cf625b81b3131e262c45282dd019e2efc0238049167a19fc34282f905f61474391875919160f043e487cd14fe1d7c3828bb50a32042a645c395072e1c9a59ec0cf05ba06cc25b8bbf008a08042dc831f18721eb43d58233173e200451787eb176a2ec408083dd171610544cd845b16792efe5df8bfc939b322c52940fd802e03f465189cd12a625ac3588b3698f315642da857a939b31e44268ab906ea0ddc49b88f9059e06941e187cb104a2734357897c994703f400b8ca318f32ae463c89529947213455c8ca2946f257c51b4ca983fa15ea653c5c313fd047e19c833d031e02c408f4ca5836606944854ca392a625f416e86af06ea0ddc49b88f9034a0f0c3e588251399327e4bc8013001a004441d4b9b8d5e2f3207ec017109a1c3c386870b01fa26744c289b3071a282425b81b312d60c14358834d15b2284c50785b506ea0ddc1de894f12221f3416781fd01921e341348233173503f600b884d01fa25bc64f89549943206c29c4c9f8e1e2624386899703660b74358893f133616dc56c89990ab20dd41e189390f9607f42ff88250af503f6387801701fa25c4560893f0e1e26c431e85b7193a26bc2ac837512760b4c0fe85ff0af62ba657486628237046c29084aa993b1ac456c485b9036216a64dc4b70192138c24a40fd8e1a213416e80fd0d5a1ac44c1897f036632661c689a39506325a07ec84d01fa268a64ac2bd04b132462b285bd0b1932262de86c081fb0b74386834d192a0c1456c86c1193207ac6488327036612dc1bb80bb19122e6c3e6875f176a040419d82bd04b2003c00580fc993316c41c68c95060a0b7438683bb0f921f3453f875f0f1a09a4119833d0202325c5038bb501920ddc4874c978da601ca64ac2dd18fa25a2649ca6f077532464b28a0503fa2e361ba894893470b74386895312fe06cc369838d07821f243e587cd14fe20943c68073130625f42e1870b07f6179c4c085b9134607f41ba89368c9716942d582bf0c95268e1348271046601142d584110aae0f742be45e787f615945c685a5057e192c12b85e703be1632426c8d911ae21344d14c8d85ba3232426c84d1571323e26984df0fd132365b58c8b94461f2c644c38d0775320631b866298fb1b4c1c68bab877629bc039484d85ee1c3c38588db11de1b4c1c682dd077621343e487cb14fe288c0398b6b11da07ac6258b1f8aca16f458f49a391ae23544d18ab896ef20944298a769347235c46c870f11b61b4c1c6870f0e16268c46d88ef05ba1ac431e85b700e6221c3f586630d82173447585ff13770dd446949a38d620d34476493f8d620d362e186c080e71a9c31e8702802f005c03989f911e2267c1a68c768e3f1abc59b466d86ce25421a6c9b50e2a1c4c5058a17069a2b041b4866d0192244a1a6c9eb139e232c38f87b3069a288c5c8471f873a1aa417e893e869b033c17e839d0da606ac25b86a90f661ee451e87b514461efc3fd8b9f0e3e221418f880d0e0a1c0c0f781ff0a32145c31d8319069a14ac549466d936a0bf41ce8713142e1b4c0d58715141612dc354866d1346) (ReplayFast.packedGroup 6 0x1c72682cd05068d348e1ce87029a43183c20c88428c8b19143814d1f918e272c5534d1d917626fc5534d1b85b606bc1e14d1992220dcc4a74d1792160dcc4a447e58c761c0a279c7e509e505de1b4836711e903ce0bb834881c3242c07080f31091345627586010dcd2e0e5c188a099d315746744d139972334c5534d119282226449e8aa69a1f0b5c48a44b58d6612d231cc6390b3507b60f6872103f7011c0fd41ed83da08d41344bc7865a2f1c1974d0d835e1c9a685c3f90b3d34262b485909a0f178c1424ccf999e169a1a0c34104dd0e6e1cd832e82db32ec0b685fd0ee1341618187209a0727b4009800d00222102680ca7f0a9e14543824cff83660ef267ec38d19f70b741dd4cf988b6153267bc6210ded33d636c86db13a12af667a8abc834701240d1813899eb188431589e9002600340088014957b283c4f086270026003455e4cd98c523362679c94f0c42252a678c101067533be16982dd127533b61d283a30e8933ae28e87e299d307c42bd4ce7809206bc09c4ccf846607ac13444f5835a0ef221acccf092a10d427a4ce584d2006c1374ce389a614e2670c037006a04da66fc44b08a2199a66ec42f085a126a66dc37506ee23d266cc62d141d335e1ec83db0d4515de16582b1056a09a42bb86629013112c227853c892f117426f8536886b125421a849689eb1c9440484f499ab333c28d4cd387a20f3424b45e78d6616fc2f34cd1833a0e2c1de438985920e241dd4ccf88f612f424a4ccd88f6134c28b84c696cf2d9c08543e58e861d143eb871d08fa125424b843507c9332e0b981750e093326228844f0e01331e1e883d310bd31ce369851918e53306369839f0f071904381416d997616041ef8770802f005c48d8927126605b448c87830f0d2f064928cc08f0f2abc494478391a2247c44a89230e1e1c34385891d125624c40d98cad122e1e0c36986a9036612dc1c382fd0192138c5e087c90f961f4451e87bd14fe1dbc40d832d16c21c14381816509ce14fc15985e30112223a3c1c37711e50a9636986a9070e0bf41de87c9147a1ef453f8b55065a2d841a48cab0e0a1c0c082810705660764261814f048e1e0c3b5416d8d6205b449881db8e162cda0b6c91b02da245c4938ab9060a1c3c48d86d3123a1ac4194891f12460d3456c892f125a16cc655863d0d4e15644418887104a1f9c2cd859d07f208cc3ee87db06720cf43c3818f07660a9412281db03aa1d442bd8cbb08f633162fe87e282db249c0b688d099870e343824cc1801a004c008880682db02bc48e86b102d932ae1c68c9682db033c0b686be8c0b1b4c42f416d8e1a181449540af8e1e2ae200bc017015e261c358816d142e0f162e986c082db261c4cf816d078a2ae242dc5cd142119b642d8666878b0f1416982dd12a20d9c4da43c58d620f144da8c7d19850f1666285b90cda1c5450586d30d6227ac4e788cb0d82170c50a863d0d4e15641e282330b3a20c452187e7104a21444438cbb0af6199c65587010bfa118c1cf888e878b1ac418283c5067119b60fe866c9957325c661416d930e05b455c4bcb85ee1e5a4e6cbcd142905b647889f912da033c4cf816d139a26d20b6c99f12da23c44fc89870d621c545e582cb05be330450584b705ee033c4f689eb139e232c10085b9063e1eb43d58b9f100228bc65a8bb11976280c1ef83e10fc61fa4655872b142a05b40cf83fb026604042434bcb930e267c4b688f113f22f2c662cc9d14212f2e38a8a0b096e261c17b80cf0d6227ac4e788cb040216e45e5831f0bfa17bc3d687ab10021cbc65a8bfd0fc6011c6558cc3869a2852660cad914212f2e1008bca997f1e041244cbd8c7a1a9c3804bcb8b720c7c3d687ab100228bc5d88cb5197615ec1ef87e90ab215743c38bca997717bc2ad857a996b11ec26984949967199c298870698eb18ec2f7866298e70e843824bcb863e1eac3f5866318722ece1598248939b0b744e64a898b6e18f45444b338af609a42ab82330b4d2c9e31e8c9715ff2a1c331410385ba31f2057c017015e040c4bd48678b8627d2426cad706351e7e1c681dc8be70e345e044bb98fa27d2235cb1f13e5040e4c988e515721ac4387870d0e1626a44f889f703660e3416e83c10f9229fc64b80fd869a27d2057c017109a03f42f9846b020612ec05746778afa20b441587af10020c7c3458ba48977174c236cab9130902be433846d03f208c43d287ad0f561ef4400879f145e12ec33b8cb112e622844bb896f130a26041b888f9164e2bfc2f682d1166615ec2c086810ab615741ef87e307c20bdc39080af02920d2a599c5b515d6260a593c47b19362b244bf44bb897632c44c2862115ff2f2c37b44bb9366188425d486790ce0dbc2a8c5d31365040e42680cf0be611ac2a88aff170e0c8c3d58a2f02062e1c2d885c3157224dc4c08bb313052bfe2f985510b9a040e23681f9020608c43d5872f145e1fac16981f9196226042dc85ff17fa19a42c0804518e50d0611981010681040e08184bb95fe1bda081c46d05a607e42f6862b0c3608c43d687ab0f3e0a7c14e8b2706e232c44b988a112ee23e464f82d100ca018c25d896f015f033c17b827f04f60a043f187e90e421cac23e8149020602ba593c9710d622ea257fc68f0d7927464d389d08aa317cc43385b10b9a0de41b789a71312)) (q (ReplayFast.packedGroup 6 0xb7423185311a4a1d32649c2dd1925374e31e85c31335360e2fe8aa6867f36846da89891b4e1c2c6c6899d132e1b0419f896f069a266c31e86a90b6217342ec89991236156416e823d1b06167429a8a4310a2199a6e7c56b0d45263607784a5005a050219fcda11b6a26246d3870b133a36343608995067e265c2e1898c9b9313ec251498d8b62266c31e86a71b9e263428a87070bb2222c443891b0fa61fac16e8dc89b9f266c2d883f71b9e17342ec88391332246c3e9855905ba0f0429a8db0867f170c4cd863d132e0e4c4b785c313361a9c1ca83970b6222944c5898f067e21446e983f71b9e17342ec88331332246c442855905ba36c463a852d1136375636887009ba71a9c2d888a51316263c4c685150b9a17644cc891b0ab20b743338c7508c6226c6e8c74d0da220cc4428700867f265c1c2839312de170c4cd86a7072a0e5c2d888a51316263c5218a7f1b9e263428a87010d9e1b4444d833f05ba36ba6e7c99b0b620fdc2cd85cd0ab226624c6c4ad17da045c4c984b711b10cfe3408679132e36c42ce83f704660ce419f86a106220c3c08b811b0956263446c84c9096e264c6e6c3ed0941372e1f68b6c9137118c44d4dc9878214d43334da79b1a369c59b899c94771ac451d4dc78d0e15fa63cc20118f137163568ab69b7b1ab42e286bc9b6336c43334da79b7a246c2ec8da69b8706b406a83c31b7f2b5c18e4dbd9b7e2ae44b78dc312aa0dd46de4dc39b6a262455c896f05ba224e4498a589b8317fc3314a5985ea29626dfc9990b9a369a6dec939177a1d1c4cd4dbb8ff612526dcc85d0fa60f0a6dbc1b3078136d66d589949b672d2c6d8c82f0b35320e2bd8ca90402320c49c4daf8bb2246a6d6c82710aa2d2a6d5c6af1b531c3c35f4da79b1a1af26d2cad70f2d22d606788b48cef033c33b4da390be1e926d0c70d1ad9367e16e8393179e2dca6cec3f3005e164a69dc5b7047a18f41988d3b0b39366e3868d589b33069c0994d97971228fc1e04d838b6e0b7431e8d829b2b29cc0394d938d62364637a86be9b130854114842697e70c9c5f9830b0612362251cca390785363e3608d8d8d5e26526c5c6a1094536261f983d48ddb1bb4547866487230e446c3c1a1077936160a18141037e03fa602c1b3180936063f587ce996f0dcc49d4bed8d5e29b2582c67d08fa167c38e87d907f10bbe0658b1d0786006c58242e985de0ba2537c711166d20de17a8393065d1d6e3ad8d808f6329bc655475b97da285c3d880c90b6231dc35c8715136a069416e85c30b9a2854508875b196e25b23adc1a505ba156431e8d83130e1a9c064875b1b0a04040978a75008a15643e487cb0f9e290c41287eb0b36199c1fb845b106e0f742064d838d4e08f41c98d829a4b34941e04d85860a29ec19e83850466360e1e0859d1a4b1f9c3e7475b8d4e18f416e875b0ebe28f452187cd03a216741e0898704660e141828338965f0c345974b2b83fe349233bc2010cee1a243438b2b063d32860b1816502f201ac39f8744975f08cc5d74c259572261a5f6c7b110571c4463b4677840219da3a6c59d0b3608ec3a647b19b0216c450587b1130e173450885d3142e170c50a81a7096e138c06486b11056326c3fe88190a72145440187330266040429f81390ffe28bc3fc8a43119a1a9c22d80450ab220dc1ee840d07ee0ff42cf84af0466309241bc5590afa15e413086550b3920ae2ac84b713d6273c46584790cfa11ec23e8a0310b620dc4158bed0afa15e410181f10bfa17bc5154bed8ab20f841ef8bed07f21f6438e81f102d92fb62cf859b046e2fb242dcb9f103604cc60c85388f63216c0648a0b034e138c25b85b113d6232c2ec89330ba6170c50b8a150ab21aac11e8d83193611e43458a030f621abc11e86ab0ab212c425783f70a2a167c65088369b0708f435587f91006290c3998a1d0b3e04cc0d181070e9b1d341fc4d818bb224ca6bfc5a11a771f9c3db40c5808e031409c45f78bee34ea6bec6b7022e2a52147c28f03d135ee187831107a935e617f83010e3935de1f5858f1aeb1a742524d73952e1bc26a6c6c70b6217342e18999133617ec2ac86e710e221dc43c8a43104e1fac6a6857a9ae32d946b7ca8f0cc5349e2fd820104621eac5118a270fd61f2c43b8d269adb2abc4ca4d6b9abe18246b4ca2f10f21ba26b3c6e9151e19826b2c5fb0402358e3748a55063535865e58a55161d357e3048ca89abb1ab42d585a51ab70afc12b4d598d5e1aea564c7111591355e1a480ab1aab0d1c1a485df029e1db43f44d538c060b4c5eb4bd997b2281a6a8cbd91291350625b84e11a821b9a6a7c305064d29d616e8a74832f051c0cb8162955319a4331846308ba2aa26a6c63d0d4e198c12f859c9a97170c4b44d49896e2faa526c4e11499351e17e839d171229cc64b4d45952e1baa6a1c14b1999350643b87fd093534764ed8d1c9a7f0fec4fd4d3d859e2dea693c2dd1a4e198a697cd1b1a5d34ee2ad8ca89a7305c40bf85389a6b0e2c69a83bc9a6f1b345334d3582de0d22699c2ad0fc10e6617e839887370bf4083839a8abb1f8c2ae87209a63224447f8aa68f071dc46768783154d34be6968aa7033a0e5c1de4d2d85920e541dd4d2b8fc61f6c1fc4d298f261d12693cd1b0dd21bc41e183bb0d921b2c275819d056a2a9a692c74503de) (q (ReplayFast.packedGroup 6 0x180c49b4e7b8dce39de3538e769cf31abc4d54e778c7a39d64388a431ce139ce4d5871314010cd617e839d066939c62ac85b30b39196e47389ef096e27ea1dbc5d900ba09da153c89b0cb617920ebc1b5076e0d1c0eb82a714692dbe17e8b8916de1baa737c8790fd621c453f85b30c7a2d2c29687009cdb0c3c12a833c8a87150c735c13f0052050a62fc82718be0c821fac02d07e939a618783d68a47148c2a64bc38012003c1174af781aa031c472490586222f0a408c9051021171e2e286c0866f2bdc19b45ad8d66171c1fd85ac9ccf1b743708d029ccb24dc0fc8918826b04d41984e6397ce1b9a2aec20105f602f418f44d789ae145c29c455b8ab61572730cbf11621397e3f18e2189ba3882700c32306360304068868505f22d4439086e909ba13c47004c5d8942128c1ee80bb18ba15f238cc7190fae0f8a0c1c14503060502591c4a3094202ec1ee8b229cbb0aac29f8539012a06043934e5b8f021c9a0a8c165097e054272cc2ad0552167272bc1f70412147438e8e5581820c72729c6890af939460fb87209c9f08042c04e4d811a023c3344e4b8f5e381a724c1d5063517e636485f90dd1391e0d983c29c8b13846224e438b662292720c5fb16c92c3627084b7181522f652487fb09c22c346a4426185c2180445e413584c204d208ec1910239383618e8e0d0dd538fe1ee84a09c7b1c545574e3b87ba01142084e398a06286a71bca3d14860cc42cf810107ee12c269dc6ab1a752df63578b7c8ce7121454f43ff87fe19ca71ac1b3096e138429c409b8e2211bc2058413005a017c04c809b1592154c2648674956b1c1455a85389c6712043578bed152a36340c884a309921482718c7111ab1363e07b8a9e95ff2bfc3814995910620942bc48fb89b22a9a452c0730c7a2bfa19fc8a512de0cfc4cf8995123623ec4c486c70726363c2d885d30b9a170c4ce899913360b74039863d0bf62bfa717ce1d10fa1baa6cfc23d07261aa436382f510d2367c70e87b310fa222c51186e90dd61c0c6088a59014610ec32184bd1a41387617a87d30f5e1eec70e83ba83371aa42d585a5046618dc0cd88689a9b29243c548fb932a246c452896f067e267c3548d8f0b62174c2e685c3133a26644cd85fb047a18f42ac8d4d0b3a20c4412857b040223ec4aa4995932a38b63578bb89c5729fc0394e29966201ca56ec5c515b9389e2e786c09c4b0704075813e9c471a4c2524e218d961baa70fc6eb0dd210ec26a87e29c3b0cb412f831a9c371aa436382f51c3a0cb412f831b0f4a289c53f88771c35387636387b30f6a29244428e1b8dd614ac6084e198bda324270bc6ad1911385616d81b50785384e38885c90d8538461c98d9f0c7a0b7455d4e0f872e381a706c0bb09a2128a705c32306363826065851c9c0f1d14393871d1c0b147405e831c96d317ec1008b689c071ac42e786bc9817033c605887d10ee1ebc3fe8af09817033c5a886eb0f2e1a0c6054e018bea1f8a6ffc4d11889349e2dc8d269bfb209c6fdc87716c92d76100858116ba35a26fcc5b9040209a26fbc2fb0e3937d605d83229be70e541cb8aa69be316dc31f86669bdb17c46f64def859a22f45538ded8d921ba26f5c6410c762a9a6f4c32318c60c72439c8730dd5379e53f8c109b5f1ebc18d48a5914a26744c7c6b1078924e62fa8b64914b26546d786b10d8216c419f899f0d8e26243588329114a263c56d8bb90b86266448d899b0bf6156431e86a71272208c4138a7f10aa1f126ddcdbb102d37962408a1a9b5f36bc5944de394922d926f0ca7d0b41377e257833d057a064c1d94ddd8b821b025eac5b30d4e18f45ea4c6d8b6631b26edc0f1044e2fca6d7c6b1067e267c1a685cd0bb2266c4cc891b0bf636ba6ecc5250e2d375e1e18669035e1192096c87110fa29fc3e987af1a3634b46ec81ff03de04b418e867f0a3a1c9c6458ccb077904b605e812d0e42375a6ecc3230636032c096851d1baf322c1de4dd38b862b726b6c8290de123ee268833f133e35b44cb84e109d226544c988fb090203dc2514d6d8e2a35b26e8c4e9188936e65b2839314a136d61ee85789b5f0b742d88da78c7a35c249cc33f133e357c2bd893904020d9c4aa4da18d5a1aea6c6c4b109560644058811c9b0736fc67f4cc58cb6226c3678702992712b425884870d42064c62b40698e861cf4034498b8d9e375a336c395059a0f0219fcda11b6a26246d3870b1b1a26744cb88a51316263c36085b1192617342e185d91332266c48d863d05ba0cfc28b866d036a118c6dc8666911317bc662466d85ba1a9c31e8559072a0e5c645874d0fb6290c1fc88511b6231d444d433f9b6a26246d3870b133a36846c686c10bb2246c16e85c313361a9c31e85cd133215646498395072e16c419f8997114a262c4c7866d1112360c44d86cf0bde2a226c1c6a71ba1320e1798338911336844cb8db51312369c385899d0cda0b741ca8397114a262c4c786671112214c38088250d9e1b446c18c828cdb118c0da82e10cda14f2444c889110e206c3f5853d076e199a649cd8d0d82324c6d74d2589021282649cd8d0d82324c2e68998992736d44c48da70e1626746d08d8d0d82324c6e98d249baf1b445534d25932e1c1c28c82dd0b6222944c785c313361a9c2ac8d250cce214442e8a430fa61d340da83c09a4b) (ReplayFast.packedGroup 6 0x2ba62ff8ee10b662ba2540c21115013d6e770882710aa16cc7acc5ff05ae29da7abc3bb14962c427aac5c318cd3d4e0be81329ea3259c4b485fb16ef2ddc7474f4f93e6033c4754f4d95ae28b2559cab316fd3d2e342832c9bfb37f463c4333941a08044b4432b866619fc1954f498fa636da5c0c7ab144e28bc43b8b809e8f170c20a4a858d8e2a1467d4f45819e138425b86e710fa21dc3d787fd17b93d0e43b8689104e15ea7a0c4d115e90ea635883a8938b1ab44e24c5b948629fc5ea8cbd07ee316a79fca3d14fe20dc79ecc190e092e3e3588b8e99671f3442a8cb3078132fe65f8c8a989318f4759466b926231244b545a78b861d1c33585a69e7708f473d4f3993ce25ac4e58a131e6f367c4c24f35882a10342e183fc9e6733ec3e48a7f0d8e01ca798c96b05ba245a797c92b05ba2822794c61d1e513cb6502892b12ca25fc78d89ac9e57280c50089fd1d4a27fa794c62f00253c9e4b5807312d13c96496893312623a944974f2392ce277c4e18981141a367c4d74f1f9e3e3c8450685b7141d3c862da85b914253c7e49689310b6624ba6fdc7fd1bf53c7606381a516393c6e1dd8f1995ae296278bc39d12b52d465118a4916a20c7278ac4fb0a12327a789c0d10a393c4606784949e1f02fc549465585be0b2c44745378da2145c38086550a6d35862708d609d2b289c74a4aed8c1207f45764f0d8362012409b4e638ff629247314f0b8ff62f72784c5cb0b193c1e28584fd193d3c1618a883a986b122461a4f038e923c063ac810a9db70e4c4c04de799fe379c3e44ed991d6277c4e188bf142224b409686ea9c130c3435b8481152a2fb408d803f031a1b8453884c906a2079c742499393ee3aac59b44278002011c065810b025d05e64dc89d3116608040bc84270f960e541cb8d1b0e4e1b8c43e86c98f5e382a0bcc2010366048c4dc89d311661a1436686c90d960c6c4c987ad144e1cc43e688771c8e346c16482cf128a05e4553860709ca1bc20bcc1791c120d844834e0989d22bdc0b146e38d8e24e45b286eb0c0e1354553442794462924191831b1c123b6a15dced9067207a415d83b2884b335c21384250dc53bfe38a8ab88eeb07fc0f787208c47188c30a8d02836f1dd40db4ee7842608944204e6f96be2e225d6c5b5175920de3548836975b1564355823d17c22eb42cf458b8d3a162a6bacd750b15334e5a783eb1ae91d2e663874a998b112c66247838d521e0a21accd308692c161e88b049cbb1a9c7374d2b879e34aa31ac84b14dd171e35a85c6851f15bc14745a988aa11642d446338c66107c31a474b889e1d2a3e2ccc90f8937be1708dee87cb334c1f2478399921e0a153c44b054d2aa666f8aa8886b113c21a4b058d0e2c126f5c8091cb915de2dc857695df11446f5489b8896226a50fc6ab143d2a263538a88911f113c447486595de2192695c44f1a553a1634e8ee696d316dc5b44719879a1c625eccb0917b1347e4f38d1e9a63240c6984df184ba005a08dc6b70235062644a818895e73a4c5794d43859637c204dc5d301351b5e36b8d42866b1aa419a4bbb8d6e2eea2ddc5650b750a3e189828e999b1b4466649058d6e2412679ce9f1d09336666c8cf29dfb1abc5d44c5992863162086c0df0219399e36f8e669097010c42543fd80860ff277dc1b50e4d18e623d847d0e5218e212cc1e304b118e63ee87e907f218e2453c5b705ba09a23a9c2f5019e229c198425b8162050a028c0510ea609dc15b825a9df32b8c10fc0ed043e0c9a77bc5d50d853bd60c181209de71a44778c5cd16012a8605d8aa096771a3c34a8b3a813f01740a28413013e05025b7c73510d10e1e366838716dd3bbe2ea87110d8536d66da84a080f301e402b812102853bb627b84ff0025197e1f584a4854f197c1534c0b89c2302a5aec5fb16b90ea61d4830d067134ae28b8d2a9dd717fc16386629dd30dbc4a24dad8bfe36b47704aa59d262a92126c30d049a0ebc19c4ee78942128c01880b107b53b9619c8ee38d4212aa770c2070bfe3a3a76fc04f04ed3b765988c968317062c1d94edb9272387a76cc33d031e0ce275dc35d1d753b5e1bc893a97a717fc1038bd31d1d3b56484836d128d3b4e2428ed10d420c9a768c20f043e0f6275dcebb0dd13b3e52484d10de135b625284a307ba13446b685789d2700fc020833c9ad317ec6b48e9297430c3c5d0482f905e198a766ce2d12c53b2e71689ee9d93180c5b24ec793e63b1656d89ee881f116c022840e9d872b6c4fd4ec18d4e18f42fd85b31c86198c1c288510672290c1198e709d7f17ec2708663151e1b9a75ec6a7072a191c3814dbb835a138c6dd4e438d8e17ec7214ebb8d9a0cfa75cce2d13553ade7168a029d6b38b44be4eb38bf635c2758c0c909de2f6a757ce2d14013ab6505870b14113aae4fc870b13ed3aa64d482d712893a9e4d882d712993a962fd8dfd1d253a8e4848adb12193a8675087130e1e285a750c9b30e1626d274fc7110e2a26ca74ec9af0e26283a74dca130e2626c274cc9a90e1e27e274bc6070fd13a5643b8b109d2717ec7474ced8d5233b43a28e918a321c12747c5590b6615ea746c6af11cd36ee6dd85389d172ab412d4e899c5a239a73dc5fb0d8e39ea743c6a718d93a164d6871314113a0e4d4871313ed3a060708d4e9cff26ac16b89469cfb))))) (q (q (q (ReplayFast.packedGroup 6 0x48c4a089790b76280459f89f692f327fc59f89f4928302ec7a78b3f13f916ee0fc81eb0b7617b43128b65128224f444c897910f927960d9867f17f52776217867f13ba099460249dd8cfe36947234819885e06cc33e84d113d227740678f1110061ff43e98733103204e429c826513c927a621781b30cfe031c4f449dd8366134454686a90d4e2772546c67910e61bac37e8a5093d32fec18e826513d110be0d9842f10992a2e4c3897b0a1a23e24eec9d513ba14344f6c90f127e23e24eec9dd13e927a63d68a2710361f3429c89e58dfa0f02426c67f109a0f0a4f0c6790cfe35924eec93f12f5275650a893f130d10be21789d493b3280c50a89f90a7b0fec5f6442f836619fc18d87ad144e206c3e68cff0dfa14e4217853c93ab0b6c16e82c9036619fc18d87ad144e2e7c40d87cd19c2202467f83970dfa1d0c29e87ed08cd26de3ab810a934f27e4489850b09fa340a4c8ca03167e27e2309c6130cc525e63d787d30cfe33fc18d8d1b1a5a0e5c0ff81ef1c0d0cf6186833c92bf15b434e83fb162629b408d803f09923a124a1c70d155d24967be83c091c71c3435f48b18f02322a457c1b510230b841e1454d8d5e389a041c9d91c5a020a289c5b31891020e041892489e30b5c7c2445983aa28d222bc60109e21bc222ac6030dd1114e11e8c6c88373c4c191427d8eea1474061831c810727a47c0845912be09f44bc808313da1c3c4d382dd1ef20e4c4f285131e362782041c27d04ba020c13e897908b2257c4f486c7083611266ca8c268837114c42889e908b2257c13e89790c7a1b1c11e86ab0b6e106c4ee82f5136e22bc1d183a508920cc469d87b50abe221465e851711362d2c33386010ca9112622a84570891114e13e8979047a1aac22c895f05ea115422b8a3d0662112608084ad13b1106e22c895f04fa25e417a8f8113d21c3438a89ed134e1b1c7bc8d651f0509f613e845912be3e044f489b7115e1154224845713b22fb420d89d511c6114c4ee870d0e2a27b44d382dd1a4e278428989e50b6e18f463e8d71067e180c1b0894288a711644af89d90836238c22a845717da27547c08453134e1c3c4f686c710223d14100854c90233e0422989a70e1e27b44ec89e90bf6153656d89e088a7276420d88e308aa115c5f689d50a4a3e0422c895f04fa27a432883b503661c5c656842386ca0cfa210cdf919d2092220dc45508ae313a13ec45912be09f44f68f8108a6269c20d84210846204438a89dd09d2311443e87af10e2290c36389e908aa115c45889e10a2627942db863d0d4e27645f689d501aa306c5168a530d1225e419f859d04660ea2229c453144e11644af899103fe27a445889e10a2627942db82dd08361084211881104fa27b44db88af0892367c31e86a718fa25e45428d71067e0c341c285f10c0215344718a75018e1f2c18e8a490a3a397a2a6c6b11eed114e4f482dd08361084211881104fa27b422984570a9926464f482dd08361084211881104fa27b42298457132215363e68877078606540d689dd1bfe15324c8c45912be09f44f689e91162278428989e50f1a289c4538be5063608cc4bc82f30cfe1ac419c863d070a2a12458c45912be106c2108423102209f44f689e9136e22bc22485b9040217ec5c08e011e860c6a13ec41b0842108c408845912be3e044f4870d0e1e27744d381ad05ba0f0c3e587cd14461e3413e89e50d5a144c4f085b9040229646fc8f7b063625e41198385190509f67c0870f134e106c2108423102227a416e8c7d067e09f41b1894284fb27a47c0870d13ba16dc38789a708b2257c0d682dd07861f3c3f5863d0cce118c457844903f209f458e8f1d1472322c0688739009511667c089e90842108c20d8459134e0b746e989e5116227b41bb870d06be20444ee8991035a3262458c9e91ba627942db8459134e0b747b088b10842108c20d8f8913c23e2c1ae835b1022250c3018a8d14ea238c2c389d509de1bc454588788b0f03c42c34a8d951a27a22c3c6c117e6161c10b822b090a0f627c5c99113d2374c4f284590206269a7c4c9e91ba627942db8459134e0b746244cb3910a32ca548c5fb1ed111661b38f8912f20c147c0870f13da1b1c38a89dd1ec227a422a84210846106c22c894305a6180c1b4881109d21bc443c87eb152227842dc8ec11ad627942ab85c30b492a464f4851316522a444f24f89865209740418f810e1e27b44f48f8706ce250a7c3c63d0b6e0b4c7c2c6031ae12d5e5ab86e69f07279428989e09f032abc4ec427d957609f41dd4f7f8d8e21444298a7f14921c0425e86ea9efb360433345138b7a144a7bdc9e905ba0eec3e787eb0f9a1e343e5882514461f2453f89b7115e11241008bfd18ea0c6c191868916be0be417d80190af6145c39485fd0fd1020e4f285c301053de670889e89eef0cec08b89d898c7318c1184f7583f20c8a5d3c6b7174d3dce02587390e4d3dc664385ae9e2f06d439545a9847a0caa12bc2fd1e2d020e22a808308b21ab42d285a90ada095a4f4c9e91ec20f127b7c20104d93db616a8aa68a27115422c86ad0a253dae3588e2692b70bd41c9895a833715940cd4f6996e63d9e5258b649ecb0c0408283309463080463c8a3116d52d6e1008b5b18f13d8e1b28eb69ec31abc4ec4a818ad22a027afc2f51b053d76770820716b5) (ReplayFast.packedGroup 6 0x1c5408b89d50d8210145734d7b8d4e28526b7c117165d2a5e08881408023004441e438f871e0b341dd49e9837e02121f6c1ad152e27a2176c3ed094901be17681bf00dd073e03d81ce9a63016469841d78342075a6a4c059010934c60df81449a5f35bc374484d909a10be2178d118d4e1aa44c14d038d5225c2657c6a912f9324e35488d6909b2cb44264c8382ba0d224f0ca49188924fe0d68c3e909b1a9442686be8b472e3c2d18bba909b213464187110d4e324c2178a15125e284c4f0893e9893045c6248ac2992730ac5008a031252385c4f089fc99131c446e24c83909a1a94471484d8d4a1afc352884d18b30f1438b49419586239a426c06b0d4a1c2c4a08dd3180e30ac08b86c113aa10140a181950d4e0c5c49789b114260ccc16e884c989312046be898d0b460c445c74c2b8d4e27fa603c6a711d930160618774979b13dc33a4baf961a2332188c3111cd10fc61f983f1085710ac008801307a92d5e0088013001a207257dc5690d452bce1f8862f0b252a965c0831a84ab0954552457b89c215ea19bc03f00820cda30fc61f17812b8616b8e46951b14244e84a8b8bbe3482535cc2b170e245224ec69d093a164208ec11d095528ce34e85ed0b19162e1f5858b143527a633c8c0693cb140c6f2408381063ca24eec0831dd927560418c9285d3020c174400d81060032008c0830021004e04180128757020c1d547a981061ea24bac08315e5121e0418486837b020c0de4085810602123f8ca33063519fe0678bb48b770d8c19f457b96ae3522035c6a7085e01ac2b5c92f0a0f38b44ff40b3813a028413a40af81660c4c41d406b928202bc035825d0d521a9c4ba85070fe216ec35486a50ad626143898ab68ad71a9c354856b062e2ae456187131d3a16c4335857b09a219fa2b5ce730ad627fa3f8c6a7136226ac4d985c1158519fe33f867b8e120c6a2bdc4810cf619fc59f84a101760f7457d450792ea250412e86a7062e19ec33c86511ba60ccc5068f1f0fe217ec2838f410af5269e1a689fe92eb1a9c035842f0e6226c21e3c3c70675250635386a519121cfe56d89fe8e6327fc6d58a14815f1aa435387310e7e10bc4ff898313ea02bc49fcadb141902be06787f1015e285240cc1eb1c311fc633d867f040216e42fd8a33063d1cfe03586a70d4a32ba398c06b0d521a9c21785bb9d3616ea325ca6b063d16ee55c89828ad725f450085c11961109e33d84268a7716e42bd44278bfe16e4654411b8902280207ec5c91c6101ae07e806b0d4e19fc352842f13c6271c46189ff140e046c4fa8797084e289c50987cd10ee1c446228ba909d6136450689391a5d046e352848114de284c4f0811b141a38e4487442f8d4a0d32213c0fd0cf219fc3cb8a270f9a21dc6228ded1a2a1364697412d87f6026a07ec06b0d4e19ec33f80fd025a282c5018a15084e285c16e842f0a0a0c7c3d5872f145e0fec70b85c3142216e45fe8e3b0af9141605d80cf132110be100842e825b03f403586a70d4a1414503870d025a2ea4506412d8d4e1414283806b140e27fc3868d590b6219ec33f86a504020c7c3d58a27145e1f342bd85ed0dee1b7419f8cfd0259141e05d80cf12f1141603586a50a0a27ec3868bcc8a0b01ac354893f128625fa214c70d173509965d78cfa81fb1a9c07e8265140628542138a1705ba046c48985030a0a13e44fc8d030ad610a4217ce17142110a6067867f0d4a08042dc8c390466170c57044278e222aba132c5070d4e1a9438686bb025a046c4ba412d8e1a1aec2e18a6f1425046e33f80c71b7e29d207ec06b0d5225fc353893f140d01ae35386a5085e12dc07e812d085e12dc29286a90d4e16ec268806b04ca046c2408a030a1a2422132c42909f6269a08dca8b0c961434501811b142901ae0d9867f018e360c37e806b063a0e540fc81ff0f5a289c5cf873110361f340b2853b0786346c219844b04ca328401b812e80d719fc0638d830dfa0e5c0d986a9063e21343d682cf05ba0b6c5cf87311036059429d843308ce1fc43f787570e7e109c035464b9516243c484811b87f6046a2ddc12d036616ec35286a70d5210bc25b812d036612044ff8a0315d6280416e884d0402192c4fe45bb8d4e286c25084a307ba0f9c05d8c3f067e399c6e983170cf619fc1998a15141a0c7c3d58a2f0afe15f42f68f210e161bda096c42f096e06cc29286a90d4e048c09685bb09a2139426a84e91032289c3e68877167a0f0c68d8d2d19fe0cfc1678385072e250449c8d1106c234c24a0c981141a27f44f983fb1c11206633f831b063a08044a045bb8dca097433c867f0dd63b6443e82011b5d04b621784b70d4e19e470b89e3138e230c4ff89f5025a120462284d1143510be0d986a7024619e433f842f03d6080440c89dd0b7627545bd83c30bda1f2c511831d01762504648897893ab277440c842f0d4e0c5c4ea833313fe37944fa49d593ba206421782010366149435486a702461a943258981142227f44f98941090230fc19f830d0dba257c351464b83f208040f5825d0b7a1594648858f088a279432889d50c5a186c4a28e6518b2192c1f986db14e2010c6bd49e599b225443128a168b77277440c842f03f208040f586a702460b7413289e5017625044bc85bb192233644c845bb885e080440c89dd05ba09944f280bb0d4e)) (q (ReplayFast.packedGroup 6 0xcbc119868516be1c0c28a86371ee1023e047853e8b4b0fec35985bf0aca179c2d286209dc71a547714fa787260d7c1ba89971292077451fca3f04ad3e961af833e9f470e4c4be4f1783423c5a528ca5118893dde01b8039065538be10b8f769ab70b3c7ab4b2b90fa1f4c0ee4755814624ea323c6c709c238ba2d2c5ab0b4a077c6ad4301948628f41c9823d171239bc2d48a1f05fe0c040bf864702121d543ac8b2b0e393e7e1f0857c9f33178c4474e6f947a29fc7374f958456085c4034f77845620ea768c393071a25ba595c74905b6339206cc2f905f603621c4c3891655073e59681ce98b30c1402e8c59041d368e0878d9392ea04fa107c0f102820c9c10f803f041e3b441ea84a4869f290c53f859d0d0232f20f4c24b174215a415d834f03d1316606e810f02812c662ea8b18867b017419bc3eb0ba2104203fc5d71eed010601f804100fa01fc19b833d0765305e7cf86be839f073c7cc4c0192162ffe2778efb10fa31123f8c2f71b45073e0e789ad12561ac437286bf0d823ab43f8837712160d7c4cb8bff1f2227ea5ffc38d0da60b742d888bb13b6281c31e8cab114a222c44387d30fce1fac1df86670352066421885cd08ca28143f68e7104761d0a3f8c1cf125626b437286b10d7e3ab416e86c112ca170c2e68a07140a18f40818ae9132e0d8c4a443b18d0a1a043f8429b981e16820e7c6b116521afc5ff829b06ee0d7c1d88c01135500ce1bb86b1060a3a4c59480f11b260d7c19384a9094600cc24283d903be0ce40e7840702890ec6358829b0d7e1c2c1bb8b2906be0cfc2e183b118032ca408b8f9514f62a0e20281cf02850ec6494838d13fe28044848cab05ba06b4541429b9f3230041d8829b13550ec635886c11802255c1d889890da60bdc2e186b10d7e1b9475086c1136217344d789ab0ab21ac408b8f9507ee2f5441888330ea2221423c8c1719790ec660086b10d82170c1d889aa98031ac455c8c0118b1377e50889df117e270c7c7890c9803300414d8ddf12513e8650082011919377e3588c010d820a6c2e18ddf12c53e5e1b189349bbf2ae43858ddf067e3e5c4ff4ddf8d621b042e68dde9ef70ef43e487cb14fe288c5af831a9bbf2ae438589ff13fa280416e863d15d23e6a14dc11709020a6c4c680df1ef6377a7cfcddd0e2d30063588c010d813dde239841298033ddc6004f9d85ba3b027ccc6b10d8230063588c0098ab003c62a4f778d621b047bb85c3125224bc35886bf0e1624c436083b11f2a0cfc1fb8cab0b9a221c7cc892c9eef1ac436085c31eed3e663f38bd49eef3ddc4ff86b10d7e1c2c7cc836512c624244f781ad01aa328c7cdc363128d3e6619f8f97820628027bbc6b10d7e1c2c360811707623ddc7ca833f01761014369838d0286065461f8f3115063c9a7cac6b1022e27527c9cdcf09462a3627d8a8c9f230c1435a81170132275473480dd01da0f5a13cc27903d13e3e6e88f8d90fa3bee3e987af1cd9007e0fc82cf1df606d43a28793003e21f45b285f91622180c6c3401f80061ebc3d0801f06453e2e1b0833e9f0b07e458d81dc9f0328547c08f8483af0e340eb4f8986b625427c1c9f91f063e1643e8dd09f071ebc3e989d3116626e47364f818f5e1f4c46189c713c639b674e8e559cda0bec72a4e9d9a5a3a141de8e9d0785377e35b811709022eec6ef833a9efb1e7c4a34f7b8dba0c3435b811709020cf47498cd703ca29e27bcc5590b6a357a2e5c3eb0b96102a6c2ca511ba10ec618686b7022e3a4c64a833d0676003c00582510762021401e835f1b093dde35b811713aa02640a080530621026635b8117028204fc04c8974952b294c4c4429b822e2a5200fc01f0535361e6c38d2d0d8e311437484e509aa348455381b51df5334e2e58cd2952b1adc54a8481080712bc25184a50992100c290818702793d8647a8f439ba225420ebc2f70fa61ebc3e181d707793d0629783bc99c7145c6714bbb8d420c445dd4f299cbe2cf20e7c185039e0eca4f4c71d0efe09120dcc1b913d1190e3818ebd0c86223a37cc6810df21672789c381021e32526d1cda316d538e65048f2f18f93256186833d192a0cea578ca230ff62bc215cc2cf1c71096615c82589e230eec1de82db036d3c2604581b69a931b4c17b8b3d071234d40db838d01220eea01ec03d1a9118863108f089df70b3c1e14eed87760ef416781ad11e9039e07388209db3029c06c4e9d85b6322a742c19903521c9a736c7750835361e1cb8d868837106c18d41d796d6294c1dd81ff03ad39a635a8e6c9ccf068429c4e5f95ae2daa71dc0db01ce210271cc3bb0f921f2c53f8a2316be028a70ccd6b0c121a245524ca3859e328a704c1f91c1102a636384e10dd621f43d7887114fe0c6c19180a905f2035c38e87210e8a322c28c8c1083af030c0eb4e0996d62b5c3cf47c18da60bdc1c683490f821ef43df8a270f92220c18d8d2d077a31cc3ba8efa9aaf1f2427a40f381e6355a439c1b30cf212dc2708a4d0dfa21ca6e7c6d91b9d380607b8b4084ab003c12a4dff8b821c2c6584dbf81ca03e466b401180d6258a006c00d002600425b6c3f316d936be5f886e89b2b08a42c841bb838a06ec042406b80d61a9435f4ae78d522612426c6a9130d01ae426806b0d4a374c6038c2b15ce34421e3c33b078e0eac02c814295cf) (ReplayFast.packedGroup 6 0x1f9c2e18adb1362114c4d742418f4a2f820ebc067039e075c4d4891d12e226ac3578241068a01ba120c6e513663a8457586bb136217247e289ae83af019c4d586e500ce1abc0eb820b93663a8459b41d780ce073c4b8891d1f6e01be6e989b080cf073c0378919124e0e4c03381ad1f3e245c0d0839303ae24c4105851512521abc360835f067e0bf436985c315b624bc4968c970ab2220c44387510fce11e45ea83f70955082e0eb89310726374c497863d0e0e222c3e984f480cf01bc03381a19f6224a2033c06f11e6073c03381a1125224644938123077e125c6e98931125e082c3da88850845082e295852f036a14641c98895124620dc4ad824304823c5c39387830fba1d5c3be87f91006290c3e987af1432082a24bc91912520efc6e98393092e222c3e983bc892f24c449784239956108a21ecaef13161c0a1dfc6af03b5019e03788f300ce06861bb891680cf01bc47981cf12320e4c4938895123e248c1df892f15d624c439a81a1036a125c49485330a6a1694492892d0f6628f43da88250f92221450c87070e0a1b4432086810bfa0f7c21e87430afe1cf40108066892f24c41c98895123e219c3dc87b51036221424b86d18e0e1c143688aee8e6b01bc1df892f039e24641c989290e6a249641b89c112b5219e497883712b604041198b8b12510efe03781cf12320e4c0eb89310c7a1c1c44587d3077d082e08483f90002030c5ea820b17bd1e0e44a89230e4e1d5c08485c181862a4a1dfc93114320de448a41d78e16174c35d86af125101be03781ad077e0e4c0eb85c11b0a27e22e0c1ad0726138c52884e79f62280a0ebc5c10a2a075c4f786af09ce1884360892510cd139e1c984f50f9228f441b8c27020231044fa41d78b8214541c981ad1f3e18844928b0903ae1b0427385c31425139e58486c109c6329c0d6839305ba0f043e8881b0f9e1fac3e48a7f147a2c2436085b10b86271c56d8a0d18ea139c29686690bfe0dd44a644e79eee146428b84e70a7e118c44d878304723d2a0ebc39312d2258c79881d7078124961c9823d068a25ac1af833f147e13d22e0c3930b8213d43e48e6f108f374c4fa45c18b82211c49289cd143f374c50949cd8b820e4c0d682dd07821f2451e8a7f16be1c14197832d0da60404119833f06be3eea492c393047a07443e08fa512d5211e1c9870b15d61afc3578d571cde27fa2e0c393035a0bd46e18f7b04be2dba1dfc06f039e25ec4be86af18061abc0d685c112a61afc385898505ba0d7c19f8ed1077e1f2453f8c971f69190e31e82dd0a320f0449287c908c611745218a7f0e9a1a04321477985ba18f45df83c08b8306b406a8c3f19460e6619f8363126d01be7d5806f0b8224243578c0312121abc1c986bf0e1624441cc83458ac60d143428b888c8f1c2c54e45c180de241c7d583930b823eb448945c18b822422310c70b17d1170635786bf0e1624440e883999ba6243a037c39900de3ec44f741d78c421f22037c3991f56075c0378fb11406258c270835d067e300c1c38b08868b18f42db80730ac629f450f406f8c8e280c1c982f5098a191c4a888cd0a32145c28a81cf0d5e1de450b8345142a17041fd806f188212ac08a869d010a357412985aa868b0e4c17a84c512a2309c3da888506c20cfc36983450e051de63288cb30e2e1de2323c3930c8d1de635789cc83af0e647d5839303ae211c5398fad142a1ab43bc4a73872608f43e0833f13270d744b148479f560e640eb83930d5e211c7d68778908f0e4c11e8e6f10e21f0419f835d1c8a25b23e0c6d304ae29cc382448b862a122a0ebc6f907260bd4262895113d6232c4e781d71f151de660b8a148df30e4c70e888b1821178650a8a0d0d8e35921cccfab07261b941cc8365067e1b4c2f0888b0e0627bc357837712c206ac4c945e185fa0e4c3e987bb171227d45758cfd13ed0e667d58fc307320d9419f85e105fa0e4c37c8b8906ee3f022f0c33f1a8e2c244d3833f0bc21be651e87c90f3e3efa2f0cd4716aa04041bb8515188225a22b1c7b5110a1edc3f3823d0b6e1be403943999f86146428b844f1f560e4c09182f506ca0cfc3698e1d11161c0c0d583451eee2d5412b8399171208d42b1877907a211f456f87c08ac717843248847109e158c78b82011e510d16369839305ea13143d98a3d14461efc3e48a5317ca0d241a38d2d018607bc2f1834483571b4c1c982f5098a33f464681ab0c761f240f781ff147a1ef46638f7716aa0d241a380ab000d3f1610082f5047a309c2da85590f661edc51188250fce2f8437c848f0ea132ce16e8393184e18f42db87b519653f0e7d5839306ca0cfc369870511161f4c3cf8e1d1f7d3f064b48aeb12d53efe1bb837912693eee7dd89629f7b03a409f4fbb971625a27dccdd312d107461c9863d0e0e222c44387bb0fce07427dbcc270c7a1ed444287069f57073c47c81cf12fa1abc7d58c0284fb1b1c27086eb10fa1f4c69687af0e4e09f40544fab86ee254c1b2833f1c123eaa7dacdd313053ece4be8fb18d5e300a7d7c89b0ccd10862dc85ff1dc21082606c47d18193eb62708c1113c327844414fab86f224da0ebc6d30e0a075c4454c6b847a31aa7d4c23d04ad3e7e06a8f4d9e9a0ef27b8c2031f3d188653f8a3d0c4133961378ce5009518861fd8c410bcf04042dfc6b30656))) (q (q (ReplayFast.packedGroup 6 0x345c277838706b6265a0f3ca0b072625240ee87c90f9628f45248257188a265c277835d121507464f88a0b0d8e26b4495897f072626fc4ed83171c3a367c17a887d1116281c2628b65188a1c0c2ed843b09b21f7c41f81d10c1e34cc78d41d1935a24ac32882dd0e2e2a64796413d803e04f44fd41878726061a0c6ce17140e08f47d3413d8d5e1b9400f89f1135a24ac0e7897f027a28140c689650d7e3ab45c68bbd1ba6281a0c6c92b12fe0e4c17a84c5129206345038aeb1e5e3c6a0c6c23d1f8a1f041b18996827b1abc00f89ad1256073c4bf8393027a385c5038187868a074209ec6e514123ab454e40678bf616e437388291c9d007e00f80670415043652a8a2c80cf007c4d58067003e24740e7897109021abc2998957027a0e141ce89890dba043405d80df01de20d418984ab092e15a40f389b1135e0d445d6818d07ee2fb2086c6af09022cfc27d850913a2061c6e58835021a148461a413d803e24740e780670a66255c357848112e204f405d80df01de20d412089890da606843d28a59064626bc0f581f90ad224ec31682428483120425584970ad226c44d7852b048104f600f891d039e019c29989570d5e12044b884a5027a262436981a10f4a29641f589ae848732442c689b10b92090c4d941a1947a29fc79e886a827b2cfc27d81cf0a66255c3578971027a1e9417a81a0830f15bc255413d890212940e78971147a14ac43589b102023e4c24b84af062a148441a8187005a04f20d0c3630ea902be35084851f2a0c9a00fc01f015e068206cc8710dd5007e05781cf003e036420183931f62280c19a89088807261c4a988f9035a13a419a8ed106b624dc16783c30f9629243788b110c0626044c285c9158625f206cc01f015e073c7d9839301b2100c3e48a3d12c60d7419f82fd171227fc5848c16880702bc00f81cf1f660e4c06c81dd13260cfc201837312c5100e1c9853d129a06ae3568c1681b302bc7d8401f815e073c00f81ab0726073c057801f03560bd4033848d024603643e487cb147a288c5248f77106e256c52c8235184e028c18d8ddf1ec20ffc0f584031f02324454c86250e2d036627a80d9122506ae450897312ee261c7c788f8803f073c00f8fa3003e019c0ac80af091a073c091897d05ea06ac3e487cb147a288c7bb883712b608d41ff840385ea0c6c51681ff1db10ffe4e786c7198d06ae50180d98776386c1de401f80ce03ac0ac80af091a073c0918b3f09a206ac1c9838d072e0e5476889870d8e1bac43e87d30f5e0d844bb8973114224dc73280a3003e036419141ab80ce03ac59f84fd09a2120425286af015e073c0d583ff06c20cfc369845f0f4a1f244388a5919fa2c3c5088a170c46334a1ffc2f507fe1f243e5845f14461b1c051895087ff07741dd83bd1c3625420d5c4d1130e3c1c3638c4510e221f453f87d318221c0c67d81dd0776145431b8985126e0b0c5f686190ba60ffa057c1cf015e24640338929168614cc4798403122d02be05781cf035614d419f8ed112fa158c2f3c37512c5158e29e834d93fe2c241a6453d85fa2e2451e87c91ef914d61af8962835702bc29a853d0ac60cfc36983931c3a222c4848703035a06ac5b78a01047a2bac4ff456385ea0e4c2628379128d14f61b182f5072613144a34535815e073c4be40af80ce02bc299c6af01e21afc37a8b3e815f019c5a186af0902073c0578953072614bc3e48a3d14fe14ac0eb89688a5f13d447b452b947a39bc60c85a888bf0e4c79f40af839e019c05782f507262d0c35784c508be100c487852b15d60cfc48886d31c3a06ac445870288070e4c3578481035a0ef43e487cb147a288c41b8a2d020202ec20184b08a572d0c256c36311e9125e2b684aa88bf0e4c6598c270f6628f451187c91dda117c38586bb06c6172419f84f510da2daa22fc911118e272c4f38e6c857317345a740af968623e40d6897712e6228435784811df620b415c8ed108be260410080af13062bac4c282dd07862c743e580bb14462cfc18d8f1505e6373a057c2010dba15642da857d16460f7478a84a501be03bc0578ab11075117e36e86af09022db422f8f15167e037c0578afb1075117e36e8567110212ac78242b9968623e40d6845f13060ae428a853c85730ae47bd893703d6080458f898088bf25cc5a188f911420ef43e58a231caa1e543e487bd12ee3bec445882d0d5e120422f8515186a372c41d81d3092e12ac19f86d305ee38241a387031d7a341a255c31314f1125e2b4856f13023c5410085b518b9117e15c8705126e1b4c2dd434f913619243f0884f08be1caa19ac1ad1b09075e58983fb0bcd019e03381d704173ec44d541d780ce26ac03389a903ae073c4b8839d13120d7c4ab82f5123a082c19a86fb1ba626c42db8adb135e08042298559107220c43f3868d0f5e20942478be084171abc372820a866b019c0eb81cf12e20e744c4891d07460e9403788a91342269411e863d0b6e0cd4428834f0cce0d8c677434f8c7a118c22e872713161f6c65e83f91bc10cd631e834e83af019c4d581d71f61090e1a28fb683af1b94033891d039e25c40eb89570846090c4d586af0d820d7c2d8898900de145411e863d0ac6325c19a888702021f9c25683f70b41108e75083bf9cf21afa121c1cf12e226ac35786c106be26243698705110e) (ReplayFast.packedGroup 6 0x100c483453d93e20e3447281b3167a1f2453f89ef195605641bc89451d521692235c36306ca11ac4a28ea9120e0e4c78e897b040e07e435889f31c4e249a235c907018e06cc27a87cb14460c8c321846b124e19c448384f50f96288c3e48a7f0b8e14f418e446b93a626e4459846b13ea18943bc4643920e13d43e58a23018e06cc4a28ea91946249c3218671945a25ea321c90709ea1f2c51185c7063a27d431e8aba88d707ac100846a8c4b16dc32145a58c4a25ec2d2825d054918964fa85c71c12249a2d2c97b05ea249c7c28d971e3627d42d28f4e8a7b1a1403989f4868b01c41a288e90c4a19c41b18379132e0e3429e4671819e252416b8671067e0d944858ca50a7a3c746518393040e24ac4bf8f6b140919c65e5838d144e1f3450c46258dca3ab45f48a088c471cac409851a8a7b242c6528f9f077a25fc3e487cb14fe288c3cb82310d0a07ac0398a070b8e24ac0fc820112922c7c502453590061ebc5ef434580e20d1406784b7036632b419f86dd0c460e4c1cb836306ca189433887cb0eba205c1e18535176a04e4404808d19161d5c29e891111f223d43858ca3147623ca338c4b7019e288c578823109a2138c48888f50e1633dc103890c8c4b0e5c1c98385036612dc06786250f961d7440b88af15c214d45da8809191623d4324c7570a79189625b80cf14462bc43cb84e305e623e447a8ae10f9a1d7c312453d89c614f2312c6b119e22ed2311c34500e20f460d984b7019e0ef46c187c90f961f34342868b05ea0be417d8a7f14461fec3af8705174a08c41e88535176a14640138b668c330f7c24d460f8a322bba1a2c071068a0e3419f836306ca234c4678af7035a328c2cc4345868a01c41bc8363119e2364201caf7127d0d1603888d30c1e233c1b288d91c12234444688dd11c20d14477870b1476100c46b434585ae286463e87c911da0d142e388d68c1f2bdc7c2859991ce38b4468459794463c2a2b1c01b019e080402481ef07c914f6085810985f6042221ac6830d9e10d21e8c3d1079a26e45d288dc8a6b00dc459867f11190f5e012886b014e0f5a264caf917c9116611e88a688872acc5c443d787760ef4434809105521162028c6091b71002e005805087230b0c1db427585ea0e4c51e8a7f10be16644ad4243872628f453f859712b501c6038801f041f38b44fd41998332087a0e8c6d3195631f444582e1059a1f4c3d787c3077a0c7469a81d083cf0b5c63e40518b9e01420e8c0d5036d02ce74a8a5c80e301c4059416b89063722038c071003e079c13a80f103a22b741fe83910d26027e2518b3900ba176404f816b028907460788481094a128c121844302d6144426481d1041e0c247718dcb07ad09d60f3801f0a6a258c038801f15ba079c29a83fd039e14f459c805d0bb202842098671076e09d40f5823317ca22b44ad453d803e073c0f3853512f9079e038801f039e079a24bc6d309ea1f244ff8e2b1401083e02e820e848703c462641e795ba30240f380a180ba17645f7841307ce028210fc7450e4e395c20d41bf840a07cc38e407180e206fc00f853513dd01c60df801f00e214d44d54071803e06fc59c805d0bb21c5c0388e2d12c62ee434a884b043e104c571866f04422c1a038c1bf039e048c24b853d12fa090c038453d837e125c50145358d5e0e4635f86c10baa1c5a0c1cd3103060212121c393003e090c270853484870e4c1c8891314062ce402e85d915b61c5c50882431632086c1068e3b152e2102121c9eb1196273c1c989510486081c51e8be512b6289c11987cd04ea0b0c1dd4391835a3e7a06bc8270ffa371c249407189c20e4c17a88b70212275c4de8c4510e221f443d8a3d14fe1f4c3d7881b106e256c03a8391145a035c0384535988a1316438887d14fe1f4c7a08c10895726a41b28379067e3aa463e41e78bb221620dfc1bf092e27ba0dfc1bf0167125c4d540a188ee01ec0508e8b016506fe00f81e7039e0e4c6048add037e06b47cf8ecd06be0dd419f8e2d140227fc73f89a2837f06fc21fce2d121106fe6048e2d07fa01742ec8bef082610fc0df8476892f38b400f440384860d1636982f5072628f43de8a7f106e0d2463987050156130c56f42438f4a1f2451683910186090a11fc4790d0606820dac5191ccd04260618c0c80e301c4084823f18c901d60da83c1012a14fa038c7290e461c743ac810900ea01c469c8ced0d9e323a189c451089e1c1a121c7a50f9228b45f283bb01ae07cc16a82c51469090631e8ae8837f06fc69880db00f104f6111813c83cf073c75a801e83a30374088805d028104f6108883a803f007c09e8fb113f5063616e8a90827b04f400f81d112ca03c44d6892b039e25fc1af899706ea252416782fd07260634502879f03fa1f243e68a3d0f1a2e245aa8a0702022bac0a08bb71411074609e848d003e26b449581cf12fe0e4c45d89bf13b6074450586c71b3e1be470e887d11162d9462287030bb610ec25e87e309e6395451387cd19f634b43f041d1827a007c4d6892b039e25fc0e88a0712fe24ac4d68aeb1e5e079c4a4839304823c6c50242418c5a16f42b28b4e83cf0bd41c984c483a30e4c45d89bf13b6309c3d98a3d14461f240ee894906f239b4485413d803e26b449581cf12fe27c409e81d112ca079c0d58a0683cf282c11e81e70522)) (q (ReplayFast.packedGroup 6 0x1a0c4d587050e06146410288fd06ca26241a48b61029e0abc3b38744840b1abc0d3885a815b1b4c04b89ab12e2310c056417982f206fe75c891c82f326b403888db019e08c43d687a514fe200403684e311fa137c25b8cb5173e22a44d0880d00ea1b4c1b28988815b1b4c64b8703136218dc2d6406d896e26ac357806c812f01cc2e389b080eb1c0c307870480db125423c868313561c140398515187a26c2003c071000e01d447289f113f206cc0df838507260e344bd833f0d6208144fb806d03d6025c49380ad128a081c71389f2815b1ac4186833b02022c640228361120e031c6e88763025d025e1c6833f1f0607e4056890680db23944f889f9037e0e4c4bd838d067e0c343588395072e274c4dc88b300da249c1268097144e1f3443b8e471ba2311448384e509aa02b42fc8f6c815b0d844a24097872625ec1c6838511ca274c4dc88b31c16322c04387a918ae27ba036c397072627e436381b313a626e44598f8302f201b43d287ad144e29fc5cf87cd10ee38545b28c451b0e322c26a85dd0bb61d5c3808527012e04cc08580ad05f6217a04bc0cb017a147423f885e80db1b1c0d98e0b06461d0464580cb1a360b6c02487c90f961f3c5bd8a7f1492311470f84e50bf2176c03687010a52025a102c075000e01c447289f113f206fc1c9897b071a0cfc18686b1070a1b1c4e989b91166194438b8205055a249c701833913e636f411985fb0d0227d2156c2dd03fe391c5bd87cb0be2288c5248e1f1c0a1dd2102c39312f60e541cb86c713a626e4459820505ba0b844938c8b1c06382c4f98a2710ee1b8a102ce4716f61f2c2f88a231492382c70f41bf8d8e274c4dc88b319fe379c3e487cb0a2e29fc5118a490e062d9462285db08761fa43f18e0b03d606fc15681f3040a0bbc39442ad855a1f8c69081f704121dec177c51d017a360a156c20103f234820dfc5ed0d8e01cc2fd89f5192227ca03ac00705de01d40df8a0b14120ab41c28393071a25fc19f86b107a207ac201892b087a0f944a4443d8d620c3419d8101019e2c64022836112163294277812f16a21d72201c8bb137e276c0fc894906c230021e8c39312fe0e3419f830d0d620e1406782310f5a2e7c1e881af163a0234678812e87a3289c43b8c4509b22d9421d87a514fe0e541cb86c71176276c3958d1d1026176c28d8700855b0d141e8892b055a2f2c19f840306c22522201c0cf055a28b44bf86b104620f961038e2714090ab636387a5144e29fc3e688770e060ef41dd8b65188a0ab40d7819d0876176c26c8d1c87a30d1445d89bf13b6033c7c2827d12922f2c7c5434592163294172c4ef14a109f636387a5144e29fc3e688770e060ef46968d1b16ca31140ce87450876176c26c8770837f001c177807500e22c340d98baf142e32b419f83d1070a0e4c4c386b1061a06fc49985d5049a2e8419d81010cfe1d743af8a230f9a280c11883c318ae04640f582c3010a3b7c42041bf872e0e4c58689eb119612dc06781bf1226138c57887cb0eba3a74324867e837f2c3406781b3194625446568f8a800b12dc00240a9808e04e2002c3e5000a042a03ac07111d223c447788e70d5e01d41c28393072e0e5446b81bf0baa0104054838d067d02a65d088e7111a2374470830d049a0cec62b8119010a0ba441e8087009e299405441bf89c2311443e87d3111a237447088d11c2a09f203ac4e1188a21ec40d88770ffa21f43e9887114fe1b1c44688dd11c230443818519068a097426283bb0b8201d415680a90e8a1d0c3d181bf05c90d162708c4510e229fc608851910f6206c43e87d3111a237447088d11a5a131403a827c85df001c03882ef067e1b4c1c68345195a2f2c1e881af033a1e9451389db137e22ec5058a7f10ee2c3c6608d1509b210f2177c00708060e141c98397072a0bbc23586510e2e282c4bf86b1061a19c47018dbd140a0ce450385fb04661a0631e8e7516c919c645d89bf13b619444958f2f0a7a07bc0ff864316ca21f43e987af1a36381a321c0cf0c0217c42f187cb1a36381c5538a2709b221dc62245e394462d4418e84d919d514f636380cf04622c7451381af10ee311468a8ded11f50bbe0038403070a0e4c1cb839508d6033c3288717161a12dc4e788cb13d6261c358830d05de24cc7018dbd14220cec19c853d14290bbe0d982dd1c8e2c7417787cb0f9a07bc511875f0b4b2034703453d820208cc31e867f1ce21f9c3b0446b8ca21c5c03888e111ba223447488f111ae13841868c4510fa1f4c23588d1115e09f613e80a888d71ac47018dbd11d60ce447682331cf509f60ff827c8807001c038834507a201c41a280cf0ca21c5c50586c7080624ac235897f145a1e945138a7f0f9a21dc38183bb0cae2d92235c6c71c0636f45028a070bf601cc5988b64880722ec4df89db19f6349c54287cb140a18f45118a49140e08c440c8b64868b238446e888d11d223c436384e1188a21c443e8a3d14fe1f4c3d7870500e633ec28c88ed11a2171c46b8a2d07ae2f92003c0710dca0d1447289f10366100c75589f708d60cfc369838d05ee2cf43e487cb0f7a29fc5118b610e060abc2f189ef1dfa26e445989f314a62dac0fb8209017a081c003446b93e206cc1b28907018e0d8c4a28ca3124e28ec4bd83931ebd100e1a289f100e22394235833f0a7a) (q (ReplayFast.packedGroup 6 0x6cc404839707261b1c13b86eb10fa21dc3e987330ffa391c6708f0f059e322c39c875702162ed409b80cd00990b26716894684ef0ed413b8fb1128d09de1c682b283cf1bac5258e4682570ed424680710256035e74480d6829b0b6c16483128153033405440d7800a025c027807111e2234427080d7071a0cfc622887d0fa60d7446781ad07860b3c1ad88d281af01c404b88f109c200140278335119e23c41b98c451656234a027c96d09c201c4233838507260e344a9833f0d620c3402780d71c060ce44b38233049e25a473d8a3b12d5035e4b688d5122e053420180d712c505364b6808789c21b1c04340d792d63cc40f38494809f119c1c6833f0726254c18686b1072a0e5c1c2896d09c21b1c03888d50e2e05342ea833b049a2e840278087902e2924375404f8ca206cc25b895d113a227c4b18c5702320ba40428821010e013c06b82770446259a0a6c651071a0cfc1c98953061a1ac41ca8397070a06cc25b895d12b222744b6891706760404201881f0e663c345da80c9029a259c56d89628807245c3288395072e25b427081b3096e257444e8963188a21f43e98e150805125677e896688cf25b43638071149a2352201c0d715b6259a159c35b067d053627086c7096e1d143b380d7102a205c3fd8a491e1e1b9c0a686070bea333455340d78e561fcc27086c70a7e119c30380d71825079e27086c70bf616e43738ebf10f61bfc40d8e3483471ad435b89fe82571b1c526409780e2025c0d181e7056605640e6817902562e340d283bd0f9229fc3de8a3d05fe25fc12e849514120d7c2014495978a11ae35789fa8807265c36982fd04ae0e6c5b08cab19820d24382827f0296091c28d87f70f090bfe35883750b8e2f144a48a0714120b5c63e8fa4825724ac0d282ff12fe0dd44a482cf0772069406487cd0ebe1f2c3fd87c914fe28f445d89bf13b604ac67380c5173211ac5e38107101633545af412b8256196a17fc0c9171a065e1af89970da6069449582cf07721f2c3b787c914fe22ec4df86e5002e1c0c26886f502c6065c0b28cb10296018403285d315de2822159c1e703460ddc485412b8f921f343c682b3020204ac1338233047a2722159ca7f147a16a45038d3f0b7d02fe06680bf024a0cbc195868505fe1c0c15988de83cf068c04b807106ee0d7c0e6833f011e062e27180c9071a100a047c377112223fc4818cdb06be0cfc1c686d3036612dc1de87c90fa228f43de8a7f103631cc484870319c6062c47c82fd16aa095c0828b6106920acc0ec8281029e1da43b5876d0e421d2464780cd011d062e357835f067e336c1bb818b178a171c48881e7121d062e357835f0dca364400b40b981720af40c5449389c60324201c1b3096e13d404781b58fa2206c0d984b7036a100a189c313178e11ac3428cec88ff06cc40682db172d023e3e687d10ebe206c0478138836b14640da8ab5102e1fec5f34403896e14fc67187c90f961f3453f87fb0ebe12dc670831309362f9c66e83cd080511ae6bc8bc682c70f0c56a8162880701d420140d7885a10c406b440388ce1fbc3f687710e861b3c32241a3800a068c1e8cecd122d068e04b800512ca06cc25b895d113a09742018f3107861f243e587cd0fa229fc3b7875f103610f41b288f70192138c0d18bb507a2058c0da8393191602ac4db443d92d60cfc4b186d3071a325c35787031e4e1c146a5863707f6319c28a8c86884703243ae875f0ede1fec3e6816509360f0c1de8d2d1a36008c21c82cf19410f4600283d112c9100e38583e58e3e258a1e8c96b04ba3cc40d984b712ba256444e8db70f921f2c3e88a7f0ff6206c671853f0a72116c22e84630c4a01d44b189691a961a0c1fd8c2d0925025e038809705df23bc385871f11cd08c61ba83bb059e234a0bcc38d1f4905b60c388ec812f01c42cc800500e223546e9835f11da040c19f40079ba623b2002c071000e236c4d689a9096e001460589b480db2a9c1d385351969011e158859c800b00140368071000e26b40238989073e0e840df898905ee26a446d84b7019e22a44d2809711fa2a540d38bfb0f5a20042b14047837e07e41b1893a800b001c0bc8007037e01c400388db135226b411887ab145e1eb44008b9f05de138c47e84d309a201b437284b7019e22a44d089a5101a0d944c48df105ee0e741cf83a1032a1d143938bfb02661d5c02380050b7205b2177c00700da26a40df807111b626b417782ad135d0bbe06784b70b2e1d74406888310a6205c3c588a9134226942dc867707c20f7c2bb82ef10061ffc3d78a2f063e32ec344851d0a7614dc3f142ef896e033c45489a1134a32d45ee84950f5a1eac23c89ab145e1abc0b6885b033e1d12156cadb135501b6003806d02f31b9421140ad8e761fca036c071000e26b40bc88db135201b427188fd012e2474156898905ee2f2c3d28a3d14fe02b2156c06d09c608161b288fc812f07e476b406d896e033c45489a1134a2bc43ae888300da200c3d78797145a1a1417c8b5f12e21c0c28c80970c8224740ff85a482f3001c03888db135a26a411887a50f5a1ef453f81791366081448e85d513561b947508d58840b2e7c25b80cf11522684406820509c6137c47e836513121b4c17b8b610e0a1c0c1578f98840b033c25b8b9f101a200465a88a9134a125478784790d16) (ReplayFast.packedGroup 6 0x1ef43e68d49067d09de35882dd18fa0cfc18682631d823ccc1c2833b022e27f208cc0530759037664e80dc81db1ac400a81191e25037606e8d4f03d63c940268f1f01ba0c141da86b10082098c0b1809900f6364c08782951e3e353c4ff86c704ee283c2ac8d6b129e0894109801481bb327418286b106520a1c4688895124624cc498892f125a03a407680dd0d8e3b04479880714ce0b8416684ef03a621c473d824514fe1e046458072850f3c7c18286b104c603a407680dd050e2e3c19c8385052a1b1c4ff8a01052f0b745d54287850e0a5650b8a1514220b740528c7d05662542143c2330d8e0a1c46189e31426283448782dd0bf63acc2778a6717ae35cc320887d01263a143c8873919c90a1e11986c704ee231c4f389cb141e244400a855914ce074c6b5887110fa21dc4a78a430fa6209c1ad8e9d1ee20cfc3908b050606217a13bc2dd0c7a144c0818d71067e180c135c35b1295098e47888ef11da3e74475423192621b1c301891506e60d6c479833f14ce0e3476e41e98bb22ee402e869510963be20f3ceef0442173c71383b7160e212c02e8abf056e104c150847105e1015e02b8144836b0b5c6e040e781b6039a0cbcc6f12d5062e18286b7022e0cec53182bd0d8200f4202851f189d058e0de813f028a044c01e414d8bfe2c9a09bc0ed01ba0f62099c5d7159d04ae48683731295046635886bf0e22070c0748fbd1a9e043c10b822b002904161e783d30b3503ce1b9894681c3199c28a84d119f102fe09e821d01b60e0a05cc6031b4d02a6709896a814b07f42ff8b76812f15642da8ca8810f07f42fb8ce904d60a7414380351a5101861af8f88809b01341da848d000a259405c8a0b06be265c369807111d20ddc652890b012e018449580a9014a25244df89db010e1f243e58a3d0f7a29fc3b78705017e0bfc4bf40bf81921b4c17e839b06922d840a5851b05020a5c405816509da1dc205cc04d017e02e44bf40bf809a0ed4246800512ca01c4474806101520d141ae899702b21b1c4df89db05fa02fc3e487cb147a1ef45248b5507360d2437586e9020a12fc2758d54817f01341da848d000a259403888e900c202a41a2835d132e0bf436380a5129222ec4ed83bb077a334416282d50e56204c07087b311062d5460880bf0252146c26084d917b5038636387bf14922d8414a86e881730134030892b076a1234002896500e223a4054834502b202944a483050d6202e43e58a491622281411081e91d0102e61da848d000a01344b2807111d2018449580a9014a25241dd82d71412175459440a9814a25244ed8385071a0e4c1ca8397132e25fc183835f06ba282c4858ca50d8e13bc06486eb10fa1f4c39987730786059416a806313f61adc19d81010e6e04ba052c35b01520e344cb4087994a0ef2030c04d076a01c4474848d000a259403080a912920b3c12e808714160d7c1bb833f1216073465280c907721f2451e819712fe2d5412b8861020208cc63f4087876a1234002804d12ca01c447480610152252416789bf13b61b94363834507763d5c0ac835d0f921f2c502833f147a1ef45248ebb188a17b4301860d09b228242e4808701c203cc1158849014a02e44bf82fd0736355205cc5ed010e03841da80b913f5042e0d7874481e7353c648897f1f52281a054c37506e60d14505408f8f9228f43de80f316a9021e10b8b4880eb174c20a4061876a01c402688e9091a00144b2838d132e0d7c1ad835d141625244858ca50d8e0b3c2778d44809b0ed4246800500c20f441da8071091a00140268061010e25b403a88d5011e23dc7df836503fa33fc4b387c914fe258c21e870b1df9023e25b81590192138c297847f036901d646a83d1071a25541cb8395072612dc0d9895d113a0d941b188f7126a03242718423059e058c40681330156013a030c08702320cfc03083b500e21664032818b091a023a032ceb71265018608c833f0216021c02683b500e2123403081b3096e062c0328cff0f9a1f443af881b19c202a46718075011f0ddc0e6808e80eb33fc3e48a7f18e61f343c687bd147a1b4c4e78913130e05341b982fd16aa095c4a88349020a098c0f68b1480cb12dc0858087009a07ac1da8071091a353c05d8cff08fe06d42688df102d20732030c119067e042c043804d076a01c424688f100c2235c17e837506ee234c46781cd059e07f40d68df11b2e23ac37a8a9911d901861da807111ba021c478888d02320cfc369810b009a07ac2468d4f0d620dd41bb82310176234c46781cd0f921f2c0fe81ad09c637c453f86d70ede23ac37a8165153a0184032807511dd04660858087076a01c41af88f106ba124c489410b876a01c4026808707260e341c2833f060e07ac19380bb06be0d6c1ae88f1130e2544652891314f6138c0808bb50eba1d7c3b787cd02ca0a641e14087810e0ed4246800512c61b947d840d7876a3ec2043c6c7009a07ac06b8a4d096e06cc27086c7071a0e4c1ca8397067e0c1c0438327101214fc05d88bd17b61f2c3ae847d1c8e2ed404a804e81af1b941da807101ad01361da848d012e013427340d79f62239a05cc6af060a3a4c193822b042e109408c8905091202e453d404f806e3c0a026c3b5091a01c406b83b5091a04ac27086c7000a025c02781b3096e021c29f804d012a079a026c4b709c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c345078a0d157238444c0442183f20b3c386842114262ae45bf898488430b3c0fc826900722dcc66f8d2d1d3a1e0421040ad929e040c4a64063867e1c341bb80630159108e4b58103084502b61ba894f0d7e040c356894c80c70cfc38680ad00c61d1c20b40ad941e1afc08186ad1419018e167838d0e1a14940fe806315721afc4c286ad05fa110c509406383fa0b3c1c685b90bfe07743e587cd0f9e1e743c687eb05a20a7c138866900c610cc02580ad08c910c6386835f06c6259c4b58f31126a16e405284239a9636844b440278d620c3401344179222040c4874415859e07f422182fd1f4905fe52c87a5147a256c11c83931e361c1438182db02fe13320b6c8ef02da235a201c1eb03f2296c4a843d78fa60d021e8c7111571022e04583cf98de01321d6c1a10f490986227826087372c2455b89fe868b18d404d4341877a0d040ca84f915910d0623785d30e220eec1de82c3032a19d456443018e220c02189c5ed16c905d60ba81b686031ac454e42ff833a3432123c5b90f9e1fac3e6878d0f96209416e81fd036a17fc31b8b3283b30d1c0ec824685070f341e9857884c31be44bb42318d8e21c443e8a7f0fa61c0c60883bb077a19040ba82e1036d07be35681ee83ff0b7436386ad07761f243e587cd14fe29243c6870316ca18dc2f685fb0ca623ac0f7c5bd0aca333c648412f879a270c2dc8b5c8117374c04540278c7a0b7401383bb15763692013c0cf0c7a16dc16e8385072a0e5c0978c8b03de1eac3f586630cce10c44c5802683df318c3cb412f835e346c02487cd0ebe1e341a0812e804f013429282dd0b6e18f40678395072e009c0f781ff040207e464587450faa1dd428e8e0708fa1e943d5885f0fd6157c30940278646288c118401b9a2a1364166819d004d00063638395072e00041708c8b0e56204c00d826116ca21c453f851b1979009e13082e10e8a1e4c16b8def0ee221c443e855f0bca1ebc14182f90f2d006e06784d9004e314a000c397072a033c31e86c70002105c275860116a21bb444184610c4632f2000c397072a14f406782ff035e0f0c3e587cd14920c4c5a8875f1bda000400d84d90e4a3c0409742ff872e0e5429e863d0d8e322c39587f3004e37cc2f88ded10f21fac2328664804f033c26c86eb10fa21dc3d787fd0f2e2d34013851c853b1b1c68a839316e60e3c1de86eb1bda0b840ce88fa853716dc16e88a704e208ec0c342318f16214c1388667030f012438d417199922a1c66f40dd807600d401c829b04dd022e06e808b1266285c50a8187130d022e06e86c70116246444a891f124624c4497839300e6222c44187d30f5e1eec5248ec914ce23cc049891717ca21ac1de8a2d01c305c41eb409386e62452045c0dd04623ce436382dd0116260c46189e3138e25a41c982f51c3a33ec5428f6910fa1f2c31d86010dd6288c26c8be5063a30143f1408b85ba061c2db863d114225dc4b98953150a35c41ca839705fe061c4bb88a112e62ffc47c863d0b6e0b74363804d11ae070c04587c90f961f3c53f8a490fd632f407086ea81170b746b886010be22ffc026852507860a74049808b0cce21744298f7f0f221f8c13881ff0eea030c18942318462279c4e58a13130a0e4c11e830105ca24441a2857106ba0cfc12b838705fa1ecc51e84eb09b21efc52487c903ba1b1c1a38a8b16c90d161c98a1306020b9436382e91a310c0611e839313ce231c363804d0a4a0c0419f87c104ae0e1c51e84ef05671f24159430186ba0d6c488894f1656299a159cd2d077a05d478842658f921f343c68300846308c44c182dd0d8e2dcc7b487cb0c0629244a68a6706e6243a118c1870b6e18f4278893702060aca06ec6b101ba0994499892f04622b6448b892f126218f449986c71246247c44a8f1f02a624b47928d7116ca08240fb82e1059a21c443e8a7f0f5e383c0394231926218f436386b1060a08c43748871148629fc0398385067208cc7388c9d1259099606e86b104ca230c4f189c7142a284c36382a104fa25a4693832995b22832189ca491bda178a13ec90f06ba0dcc19f894d071a07745258ec884cb03743588265142e0c4c56c896b019e1b1c4e589e7118e3c7c507866b0646289c5c0827d0f9a21dc2fa8607072a0e5c68d86eb09b2347a189c6c706520cfc1c682e512220dcc18942e5834a0b92194c35b0627253c64e82e99e3e283c2ac8d6a84cb037435882dd18fa0cfc174831312da033c56c82dd18fa0cfc18686b104ca2842189cb290eb60d7448943038b6e0292174c6b115b20ba217fc53d03fe07bc32142e98b6e18f427886c705420b741868ec1121a0d844a542b786b60d7447a42a194ea292c53341d185ee0e340e8429d85ba34b467d83c3072e06da13bc13f022e27fa06ecc9d01ba0ca413b8917112a248c4998931125e24b479286c702a6144c0fb8b6505c20b344388a4314fe31b403982999162091213bc0dd0d6209dc478896d142e28545088201191a0cfc186828701323caa14ace71181e37e2143c30d0176099610083230f4a289c52187cd04ca31b213bcf1f01ba09dc4b48a13141a0ccc5ae85e10bf61bbc5c08491064509de3638f1f01ba0134292827711de231c4f389cb12d6283c3358bff1c3224444a781c3050e04fc08b8f2a850f24444f388c701760c8c3d28a2706c2) (ReplayFast.packedGroup 6 0x40c286a700d63ee20c2cdd3030a00043538404830b374c07380010d4e19e46bd82a104f9039e000806b0d4e3ee4000842f0002076407386a7051d039e0ec80010d521a9c03586790d4a0ed40c2896d12a625a40088453022e0b7473480e70d422eec0d586bf0a8612ba073cba701320e1407388f7170a299a0c2c001085e0764000865103160612147c35f0d4a238c1da830506ee269c08b8ba716522a0c147445380d6061c48b440598560ece716892e830b0ed46e983050d4a30ac5d38117171e0af435f8b2907661c5c0c28c47080a050a09bc099026e168a0c5cdd30d4a0ed402083070ca230ac5d38117075e1afc38b81bd0316050a0ecc0011ba6301a0dbc2fd0da6076412b417586ca12b2048c3bb077a33ec17082cd1246225448d81b701221b4c17b870518c234d2048c3bd077602440ba429b88960a6a181c2d306050fd635486f884471aa41fa400b8446002a13ac6ab04e9095635a8254889f1adc6b744438cfa18e221ace471bad068603581a0886701ac22f434f88a20d3a15dc30f05750a56035829488630e3424b442180d61fc220dc06b1c390fd61ce87c087830f4c2ad43918d6a257a197c6ad0b4d0a762d98dac851f1adc4ea42758b6a31aa12ac30f04a909ce3538452848701ac3a9407f80b601fa11fc5cd0b15078e035886a81d301ac43440e781d2039a0e8c687093106a61af8f968187030c0b8c2fb063905863d7877308360c740b080210a3904962f6866282170ef41c7810b024a35e4197413d85f206a2094c1af05c20f02070c0730ab2265205fc87110fa29fc3e987030cb20eea025c2d7170a3b2201ac0351e11000e31e8eb305ba022a000c171009a31bc001804b0b9e0134566828f0006012c2e780bf019e03843578b290002285c4c286c704fe28b423c82750f49000602580030b9e013459486af051e033c292863d00020cac1c980cf009a149451688b50f4a1eb45138a7f047e09d440087cd0e0e0ef40d281290869038614e80bf8006012c2e78ac314020134001804b051e0c5c2ca85cf15860ff405f8525091a04f407088cb13d623c40e88b3900ba2fbc19f841307de15240a1814501623d8c07f40e18d8e038412187c910e20eec32e8b64827b0c5c2ca85cf15860ff405f8b2d11ae261c59c805d0d8e104c03985491116050c0a287d301620eec09e8390817f2cb42e78ac3076a0e141c98ed111ae2ce402e8bef15b22d6420983ef0d2a15240a18145016a02fc058835104e6078c41d432b87261b1c039887f14590a76500828f009a149414e4001930e25dc450897300010a7650188b713ae26f400040e18c7a1b1c039888b110e1f4c3d787bb0fce0ef45168be510d63ddc08289d701c10a3e0268c6f0006013414c80030096173c561804d0006012c596829d0b2a0ff459685cf076a0fd41c9842112da25ac46a86c716722b6402e8bef1e4e2d64349841307d20fbc44588830a8215142a487bb1492050c0a28ec9020202d4058893516aa0cac2678821043a0cfc119828f146d10862e783b50442079c47888ef0d8e2b640398b07110617b46f143f591ae079c4a9429d940622dc50089d7137a25f4363839300e6222c44187d314920a721e7c207128d04ce2ea870d02650eb63868c7080970eb4025413388de04cc537840b0d1e2c5c1fa43ad8006013414cc5d9159909fe1c983ad1459012e1e7804a84631c4451d401b8f5e0c8a000c01b0726000200dc6c7003601cc43f8bca81bb0664118404b8096037413f401b819e1b1c31e80731116220c3e98a4916a20eec00d83bc84ff000c138ce2d13f909266e98a148217067408541a98a3a381c17f881081bb03740d441998fa61ebc1dd83bd05c20b340cc41a99d6e000a06ec00301ba05c20c3cadd12d105c60018add0a0e000a06ec25d011716cc31e85fb0d8e2d9475285131ace21c417082cd0896290c53f8c6d0e0600e40ea83930531012e7578002804f0d941b188f3122a29ac16b8f1c8007000c026808b0e1a1e1a001c04d01161c34562804d0116000c09183450e1a1d1c3728f1f0096009c19f86d3071a0bdc5e580630f4a1eac10087bd198e28bc6468b61118e279c5098b5b0ab2177c3f88f710afa11ec23e83df0fd21064394884304fe1842013c04d0116012c00180cf0e1a1d1c09183451e3e0d940138911034a0d8c651894e804f0d9418b82dd004e0ccc78e890e804f0b741b286e50c7a384406e8171030e270c4ef80271301061e16e82011e3a12b20b8c2dd03f20c0c78e890c8097022c026870d0e8e000c09183451e3e10c419f804d0e1a1d1c211806300960dd405640a58d62238a031ca0d0206283a025c04d0e1a14940258a1300c60ddc20b4063834a2184236404b83fa0b3c1c686d3020617fc0ee817111862bfc3e487cb0f9a1f3c32087bd14fe1e74412878d0fd61c1414f8ca904e219a42198689030e05ec1a44003811601343868ac5009a31bc045804d0e1a1d1c001833f071a012c17b843d040232345b58a130f4a2ae451e8b891309012e19f870d00c6108a001cf1f06ca10c421e80a5095a000c1b1894e8007080406a8323144e1f343d587eb145e1cbc16e8bfd16e637e458e8cdf1a5a00d40d48e850e721e0402580031ee2156412440a5859e108448880a5121d10860fc80d506461eac513872f145e1fac3e68420887b)) (q (ReplayFast.packedGroup 6 0xc8c46788d31caa0b3c168829f1916057c1dc415d8bda08fa0a6c711153902be36385b91aca17ec3448bf116c900ce46a86e511c223741da80af11ae00cc6cf828e815f1b941da86b118061ac446a86c700d629bc47780af03fe0a5c47640af8d62235453788ef0d820e141c688d9061a0ce411980af0b9a23aa057c2dd0bf637e46a68b64813f2404514402d8b7207f42ff81dd149e1602009c63704662712003c00700260ed40a6815d005a027c0c28070813f03c40ec88cd12663b4c04f84a300ba02bc35f402d876a1b9401681ab00e100b61da8c6f005a24c404f8bb8815f151c0a2409f81e21a4c425809e805b03c4363802d1c2e085c110892f1c5202ba110ce2704422a8a057c0f1112e02bc6ed84a3122a1344115c6030de1085e7688393060e2d1c48c402d83ce00b410b80f115ba231476984a300ba05142a38b38842f00b46e9892e805b31bc07886c7002a01cc49688c111063b4c52484a3094a13443788c1d129608641938aa306120c2c35f802d101d079e1c98edb1232005456e898282bb001c0a68013076a09740ae81e7003e32bc299884c83cf03c463781d9130e285c708824883b3238c3498a9a82bb09740038013076a1b940ae801f035706ac688415d800e053407880130a4a31bc0ae81d91c2e260c4628a1307262fcc6ed82dd0456085c4a683bb103a180c3e58ecf14d1076663781d9143d00b62a3802c83b33ed40c68dd3141900b6016814482bb001c0a680f10026079c0ae81d9130a09944a788c91bb5099611e82cf04460eec4ce87c90f9a0c1c51e878d064e16a40f581011876099a0ecc6c71c220b742db88a3114a376c73e415d8b2a1b1c12e80131e3e0bbc4f389cb118e0ba44c282b304ca08f419f83bd04ae0e1c17e81d90f6605743df834885df384416e8e431301079e0788ed107260c1c4c2832705ba16dc31e835b0a2624dc4c086031c5e198c5348ecf10a5053618b8137000e004c1da897b07261aa403882ef124e3bbc0f38add13ee27cc4fa85b3002a27e41af8375067e2514754814c85df0ed44bd86a900e20e4c17789f911c61ab44fa8e1113ee384c4f9841506ea2512177c97b076a1aa403882ef13ea322470b89f7031a27ca177c97b076a1aa40388e11057727dc38881cf955e27ba003c0130b32001c0e788f111ae0e4c649859502da1c2c36185c911d610544dd41cf876a1b9401981cf051f06ac47641cf992616540b68e8d078900ce46b803311da322470b88ef031a23aa019cc930b2a05b47468a6e80270a3c0098317026e0ed415d81cf18b224cc0528032839f1ac449389f915ba238c4fa86a7039d0aee18286b11d260c5c09b828f00260aec360858718b224b44c78931002a170c49742bb876a249c56e89f50d4e01c47778f6b13ee00544f9428f8026166200ac6a70115004e00a8013062e04dc1da86b1051e0aec471803313ea3e444f742bb862e04dc0098015051e27e4150ca151892280a147c3050d623a4c1da86a700e20f4447189f9142e03c42c383271422058c03d8d93021e3b9c1818950802b0c5c09b801311ca23c4003801505dd09f655788e6802b029447482dd11ce380446781ad19320d7c46c4013802a068c4c786e5076a004c38b86be802709f400a8317026e004c1828e931c2e161c4fa401384fa005418b8137060a211c078809913fa374c18280f1064e07ac04c8b290b623a4c36386e514260b742fd81631d662f5c374807b0c6e116c43b8d93104e043c2c0853b07ba155c79a84a5095221bc029848309fe20740f08013042618cc2f5427d802a001a135c43b1aa9098e24088e6802b0ed4353826300e20f4400a40ed8b6a15642be88290dd50056358826b076a1a9c13180710b2a1b9412e8305062e04dc1478015064e085c113822b01da09f447a87c70ce62512135c6b102b2098c2ca86e504ba0c1418b8137076a3a4c1478015064e085c113822b070232540878cd707aa21bc42b4015862e04dc131828f060a3a4c1da86a700e21654372825d1e3e0a84135833f002a18f416e8eb31932252c0ca8d4f044a04fc109810f084900561828e93129e353c112821302c6005403d8da284d7165412e8f1f056618f416e8eb304d50ace1ad894e85431654363825d04fa0ba2147c30501e227dc16e8ec1165217344f94263862e04dc47286b104c6233c1b988d304fa0f14477427d8b6e09f2131c6b1078a1ac435385950d8e1b9418283b504c623bc2db863d05ba09f4469822706b6353c46c80f901ca0e3464b8c99107a222c44188870ad20aec3e18a490fce08cc2ce868919061baa13ec63d09e106de01d80390b3d04de00086a70d4a013409b896b1bba25a209bc0010d521a9c352804d076a06dc020898f060a23bc5008a13022e39a409b8b2884470bf45e7879e83b30bf411e8b89044628f415941b78d4a34446ee8984809b01340358000809b013400086a71f71039e00086a70d52254c2e38968809b039c026418b8f0206da026c04d000206163548eb51231039e02680010d4e039c6e983b281cf24a42e38c2a809b06140c581d9009a1aa44bf80e706ee23e2073c0e7096e19f416e80c9193636ec40186fd1e9107660c58185000234442148cae8317039c0c286b100021a9c1af833f071a374c33e82dd1856238c5038db70f962b6c3fd8825141a326c2138cda830b) (ReplayFast.packedGroup 6 0xd1c01a862914521a3c4714035984e1edc39787b3144608f417a89df12962e1c1678a4104f60c8c133816f02b600d204fc2f50a02028c5168cd90176027a048c6dd14520d8c30b8b87157a0c8c05d816a8083022c003800d01a2007403583b500e2010456e8299142a02444c3806b076a01c40b1848d01d6140c4c8416380d60ed40388eef142e18f41c988cb139e27ac48981991072222c5ea870707ee14545f68a02812301ac1da80710d6238b44718a028083001c00680d1003a022c03583b500e201040488163126602bc49741bd8a021c340b58b7912022c5c30f8a28832b1b4c1c9806b17ca3ca43d281951a0105b656b8be482c7058c03583b500e205b43888dc5142a06ae4a189fe82db285c0578a1282c70ed4035807102370b744498983130e02be3868746812301ac1da807115721c3415040418116001c00680d1003a01ac1da80710ab2010404880af126224cc48c87110236058c51486270c52185c5e0837b01d605aa0b1c7110d1e1afa08dc50106c61b745358a2917ca17b431386170f562f0451784831c7e15fa057c3b50ab201ac03882010b6a046c0b187110b6a08042ac8157130e02bc280833f16461b4c23c8420815f261c28086dd015d058e4c2815794b222b4613411b87263b444c289870dba1c4428080af94522c8c31386170906327a048c007076a0034068801d0116010403580710a4a3d6c0578923112a247c4998919122a0e4c1b1833f1956222c3e98199012102be7ad82011c2232341cc8986808301ac1da80710d622ae4020870d0e2224cc50b820105ba18f46468295133e08cc186828706720ebc0b1408b815e09c4003800d01a20074057808b021f2b7428340dd80662802045c06b076a01c4777825d01163aba057c007001a034400e806b076a01c405780dd141a043c089c981006627f2087cc4913f9037649688c10d8e0ed42ca8f230d622ae43888a0f1e3e018c31e8297067e13c41c2830d12962e9c19d83390226043c12c81571b96203c0f282510d4606f404286df0dc211c44ee8522815f001c00680d1003a01ac1da8071023602bc3888dc5157224bc4c188c313c605b2057c01d00d60ed40388525015e248c44a891f1262054c4978b6510fa06ac0f380dc8357312449440af803a08040578a1e8237001c00680d1003a01ac1da807102361c4455c81ab03bb246401989288357003403583b500e21c4455c8559040209842da81ab1b3e0f3426441ab84020034068806b076a01c43888ab9030e2c8c3498b36830f22844b9806b04c21b1c26885030dd63e3447c411b8ab2165400e86c700d60ed40388f1f0006279c4e588c7126219ac08d8b2302ff134428186eb1f1a24420abc69d0d320d840ab401d92ce0ed406c8071003a25b41da80d900e204de4a1896281b31a9c354801112d231244a9401d803a09747778187002a25aa00ec91701b2254c00e8969031a32244b5401d803a245c06c89531c2229bc4b540d987a23cc44b5851312d231244b140d1876a0034068806b00e2000406c897b026e05fc4fc870d153227d40d585cf159906ae4938e131c2227da0bfc39300d600041da80710d8e05fc4938eef15ba173c71389f713ea012c0398945110608740c2ca4906262c1a0bfc6c7072601ac00089b913a622cc2928d9f07ea106c4fa887d11161ab45b28c450e0605342ed843b097a27dc3f184f319f62b5c72a413780d600041da807113e604dc4fc870d039d04de035800101b225ec4e988b3026e27d40b68add124d05b6363839300d629640c6841b0f4a21f44458a3d127205fc0f1413780d600044dc89d3076a01c46cf8137124d036603580010d62036456c89f281b301ac00086b1076a01c447189f901b22b74644892713ee057e10080ae81b301ac00083b50d6201c447189f913ea036412e81379dde00544fb40d980d6000435883b500e2238c4fc8927040202bc1e889f681a3001c09b8960801b001c006859881830bd436387a510e22f947068b6503d628ca019c6af0d8e1204019843309a20362019c6c700d6120459f80bb04fd003646a806b006623c400680c11c2e05b42e48ad08183003446b839300d6000447288eb0182140428688e9119e3c6427a40c191d6003446b839302be23b457588ef05ba3c6a006c06b0002239406080d10a1213ec006861b0ace0ae2068c0c10d62191c477818511d2034470b88ec81a301ac00088e505ba16dc31e810311b2034442e87d3078606b40d540d182ba198a060c6b104ba01ac00088e51896030457588ef191a236418680d10a1213ec00682631b9d0346475825d1896030457588ef191a23642dc82dd030a23a4035800111ca238446e888d01a206ae1b288ce81a306b477d83c3163a20b43e580bb144612a418d83dd1ca50306475825d1896061447486b100d6000447288e111ba223447685590b6a057c28688cf1df620b441c8c790afa10dc06081db11dd03060d682dd1d0e2c7411b80c101a21c620afc8eb0b6a01ac00088e503561c2c0af41ab91d6097462588ef1eb63234469836311b10616358806b0002239438685010d7616c40c2814d0b7a23bc476810311b20c3436e86f70b0618ac30d8a7100190616035800111ca1c3428083ad02bf23ac12e8c4b11c22374446855916461a6437b85ed18f228c441688d90fa61ebc3d0836506c6))) (q (q (ReplayFast.packedGroup 6 0x2832045c2d707861f3c3f587cb149220947648a11126617fc2dc81fd02de19a40da8581008a116c31e83dd1e8e2852026c09b067e0134637808b014a0dd43868259128a1d1c4fb82d70975022e0268c6f030a03f44fc89f7193a25ec0458ecb124d03f604d833f071a001c63780fd030a27e448389f706e6012c4a2418598de099a07ec6d3071a03f42f989f913e627dc3e5812d94921d9207ec2e50309026e04d835f0676258204dc23101ce026c07e804d92c201340cb40fd993a0d6c07e894481cf0adc147409b800e048c096896101ce0134000896b0d4e00445a2809a825b08c4003806106b62514096839305c908c6118826107a2258402680fd060225aa1e8cc9d06ba03f448342618462001c0d28c9d01fa27e44bd8393077a1f2453f8c6f12f60e4c36389f704c201cc49383b995ba27d2118c007025a1aa400089f912c227cc1ae8051034a241a096c00702460ee41e883d512c2254c026800112d61a9c0088969046204b21eac3b906ba29bc133890687a3001c5dc8a6f04ce27e449389f301a227da1dcc6a50d6200044bd43af8da6051c28c8b5f06910eb616b8c9887370e341038e5f14310e664fd89ff0f6233fa0cec963042e24220caca010e1a275c4de88b713fa258c4ff82b3195631f40ca82a511160b84166820903ee0674725438793fa258c7cd82d512110cee026833b00010dee4fa89f71c2225ea19ec04d000224c435386a9125e37fc48c432b92c201ac195433b80d61a9c7e04339967a1f2c511831313f90cae0028960862708045b5430792d6282433581b31e5106f661f8f29017606f453542ef93fa3e844b142db818e328a16ac2d7040e3c72162c6a9072606cc36382f5077a05b46dc8de71b061f2410486070bea02f43a5408f85fa0e343638db9077a181c04741e79622081c7ab887d058a079c3e9819d07790b460d5817e851b081c020426b872a0e5c588820710fa079c3e987af0786382c17f42639446098a0b7c1fd02dd0616026816b9056285a0aac2b305ee01ac36387c9198e09aa0a6c1a502fe085c1de81eb130a1f2c0c2814c810b173c59483850726228c4c28711029a1a4434982d505a2140c0b58a9f09422a0459d8615051a0fc4327815508ea021216ac21d14b50b4618b83b507050ace0d280c7187d09ae17b838d00d61b1c3e487cb0f7a29fc5118a49069230445298b65161e05ec26180bd04d50a561c9829485430e4c363807311161f4c14acb73077a0b5c0d2828f926a0d8447b42878dbe1b8404884ff146d09fe035800484f721cc4bf40fd8002096407e8cae84cf013400086a7143d042e03586c700e60cac44580cb0fa61eec08542658fa61ebc68d8c8b04c7382c3ba80bd1bd1098612c897b13ee022e16e86a91c22022c4fa4259809a2b9c00041e392c20044000416d872605b467f41af835e09643d28a3d14fe078c6608b0a84b314145294251842e09261b08912842f06940638f4c83ff001c0ff833f071a1b4c5b587a514fe085c4c38a0309021abc0d042178d622b745378a1500e6285a0ffc1ff130e085c7b18912842f0e4c0bf41ff8d620c3456e8a6f142a285c7ad895106c2244c063817f06460e143d2833903df290c1198e8682bb057425141e796220b5443e86c90e4d07761ee8d24835707dc1048207034a031c1de87cb1446292418e8b651272388417d877a8333253c1b08910830f3c7477d82db10fa38846f9417f834a031c58d83bc82df0b3c51c416b8a062a7c0aec4a11b9a038c1ea40f3800e057407981b313f503ce4be890900a203ca0aec97d13f6056e1c9833481d3069447940d18bf63d9c53a40c18bf63da46dc82cd05fd027e3048d3c80831824730403587e603bc254401d871a3e2a009c395197d00363698420800f0034068801d000e173c42c833c800f007406883b5000e003401a806b00e2010464e809f123224bc1c98a990b7a159438689330d8e030451e8a7f01d2004c38140af8c6e271204fc3b5006a01ac038809f0e2203f41cd409f876a00d40358071013e1c3454c81aa813f0ed401a806b00e2027c50b898501520e4c20d887d02ba2d9204fc035013e385c50a409f80d6027c0198e171305027e16e89ff011625f2020c007001a034400e803500d60ed403880af0e1a140455c8943008224a42b8815b013d01063868040813f26141c98c270f66288c04f41638a021c345d486931435056e31e82dd1c2216dc081833f06c61b747328a290bda18ac30d8663193e21740b580d98f5e37d2057c007001a034400e803500d60ed403880af126632744c3839305ea309c70887b3142e288c0a6869108060c6a057c007001a034400e8035015e32740ee40af800e0034068801d006a327403583b500e202bc709806b04c2272c79b40af80d60ed4038863d05ba38442db8d71030e0572054c8c71396279c363817e81231a6436f86e107e2128201ac0351c2e25a2045c6c707262dcc3e487cd14fe1e3438186371ed217b432981ee808305343478cf6806b0ed406c8071122e02a47088c9d12a5007606883b5000e003400e806b00e2022c0208a11006a0a6449640358082001c00680d1003a01ac1da80710116284401a80af141900d6003800d01a20074020806b076a01c40458a110e1a2ae44c082f51db614942ca8e11184e10f43d98a230f7e024419f86d30692) (ReplayFast.packedGroup 6 0x2cb412e8007062e0ed4089808b05222c44103838310fa1f4c3d7834117ca261203bc051002a008459685d90026001c09183b507263b6c4c28977114225cc135846f0e2218d4030807f05d60d845e681ca80a31b1c00a8021165a0974003801300d60c5c1da809100a20cfc1be8ed105ee05546688291077604a416681130eca02944388799147a2e0c03b40a585ee1b1c03585fb0eca21c405f87bd14fe0294552405180d60244028804b011502463638cc913be04b4441408b80c20d84019821702fe26044b988a1035500ce47c80331211018649b8033128d01461c98edb12ee22844b9805104d623e41b0893680430054003801302460d140308021142e24c40548de51401008603085cd002a004c18b83b5004224cc0488503143608fc34e8b0101160a8c1be408b8a06286c34986a107d62fd405d88cd06c225447c283850115024616e83eb062e001c1da83831226021c53a8f1d142a1f3c0f5863d0b6e1fac092859281170fac2e6850317ea286c04880f502ce038c34e835119ae07845804021802a01841f585cd002601ac36380c510e221f453f8cc9011603641c68021067d0366363804b00e62454043892e80430d0c0098015000e01841f580c510fa01ac363887114fe3324045891f112a1dcc3d787d3072e0e54068891506c223cc0d280c707860c8c18e82e105f604f46458745004205843b3815081a3173418b83b505220b5c1c183c30a060bfc50d8e0b0d3a07ac580408b8fa6001c0458cfb19fa29d419f80d104ca22641b0889081a323fc1b0893c818b2d94060cc450bda134411f408b862e0ed41488ec903f20e0c43e80d917e901860038123068a004c18b808b142e272c46389e71262283c33586c700c20cfc1c682f702aa0c4c33d8d1b1a5a33443d28a270e561ef443b834916ca24e425f8e9680c3272c46389e700c205fc0f3819880c3272c46389e704ca09ac43e819916ca24e4030408b800e048c1a28013009a27ac4e788cb142224cc10085b905ba323478e833f12260d844a885ff0606046c50a86b10b86091c67d8d1b1a5a0e5c3a2872b0fe6022c416885d1c9e19a42168434811708043d787910aba0c6c0fd82f90e390136003806b062e0ed4363804d067e0df41c682f70522022c4918895125a054c0aa876519a20eec0948871017e0b343a287bd14fe2a943c980a596c21c0c0fb8d068117057c67e89df02a901360268923112a247c496805111e60d8448a826b00950146363876510fa1ebc3e981a505a20f0c336839705c2087a026c12f02be22fc4ef804d10fa2d947648601129601441b0890c802b004c035800113f2005415d40618c0e061a00ac6c7002601ac00089b913a622cc0038525002a27cc2e68061124e2cb44bd8393021627bc58489f507f6066a030c6c71372274c459806b000e013443e888b16ca3b246228ded0c022514028890709e60d8425e8cc3067d01466f68a751c421f2c13187e2802b1b1c03580011372274c459876510fa01344938015077101363e9826519f5004e0098137009a004c38687470a02058c0038299014a0ddc1af837518de0cfc7688051142624c44c28911129e06944304051803a2534506892f005a07744ff401d8206343c63e4013809a0144009801d12d611bc31a85ca803b0134028801312da001c1da801d165a254c56e896905420dfc4f28962803b013402880130b9a25b43638525076a245c0308503003a286c11f837d0d3a0a8c58040618ca23cc448b83eb12da1b1c44e8007076a23dc1c18a750f9229fc04389691e4e0e5c030408787d62dd41518b2080c31f3c3f587cd0f1a18f42db86630cce17b4300859303d60a6a00ec28707d617342818bf5143608fc07a816701c61a743508821160207840ef8351070a0cbc14b89688027065c4b689670d8e22744ae80070eca21c443e8a3d0f7a1f4c009825d165a00544a98393052a0e3c060818b067d004e36389670eca21dc413887d0f221e843e985fb0ca222744ae8007122e3cc453a85b9031a346c6968513077623dc674838d072e007400980871269014602883eb00c20c947118ad880c33bcc56c4051800e31bc246852500a20cfc36980610116285c4e589e71a32283c2f987cb149224e43748e210c0e1dc43f487df0fc620143cd87d71ba63abc49880070be61f343af87cb104a1f2453f87bd034a283c46389cb0da60e345098f1f1d7a156406884b9018903461f1857d03e20a14682408b80c2014419f86d3071a001c246808b12a20dcc48985f30f9229fc6558a150b862ca442687050a2a2762045c007011609745dc8dd30d26363c04985f3121a005448740938da61f243e58a7f149232ac3b28a0c81171b4c1c6808b01260b741dd87cb14921d940954093812623ca045c6d3000e17cc3e487cb147a29fc5248cab0eca28342e18b2913022d5412b810104662e2c4fe406180a20cfc1c68c6f076a0a441c080f71b1e2fd434983dd1772018450b8a0f1ab624c2030c2d707761f2c4128a491d92284449985ff0b7207f42c0405198de0d7402882b7121a244c488860905ae3da428989ec80a30d6c0038c6f034a0144030894b129e17ec0688db9122a2cb449b405198de022c50b8a0f0d8e01444c28b2d1ba624c41748a1281170b5c1e187c90f9629fc524808b165a38b46e98a0301371b1c5888edb00e6)) (q (ReplayFast.packedGroup 6 0x38cc1fd8d110e0a1c0c28a84af02022d544c1863d03b62612009c011076a0034003812300060ddc0e6835f00021b9400980170dea1c7c5cd825906f50046002800306be0cfc369838d076a0034003812306ee0734652837500021b945948ab90b9a174c2e186f5002e34941ee840117da145400880ad00c633fc01687c9142629fc35387048023245449883ad125d0016006800306be0cfc00086af0d82174c2e18e39140d0006001800d000e00040088021000a258c01389fb13fa25f41c9819d02da0de41e740278bb2009a010c00100060d7c1bb833f004210fc6048add0861004659680018006000400885cd004f1b0c00dc6f30dea08fa008c0030022006c4b1804b1252001c0d9802706720cfa025c00d125628144bf80150726055c3568a068037000c1af8375067e3b44494894712fa088c1a6401180061ac400880150036013435d870b1252001c025802783660d8c1b28026809b006c3588011002a000c2e985c31252001c0d9803300970bbc19f403386c60d945358033129e0b6c4884027928e0b6c484401b8022258a00ac0030dca0034003892b140a259410080150d761c2c7568f2f191a3c7419f836512150056006892b0402000c00385d30b8628247978a07191a3c741208175067d0046001800d000e0d7c5948179067e174c2e1839914010006001800d00260004002c3b5002200140f14001801a27ec00381230cb6000c37283b506be0ddc0bc81cd19fe37c43e589ef121213443fd80010192307a009c33d124d000e0018eb7000638b400185d900262ca4003800d002a03144fd887d03661f4c7d183bc802b000c2ec801316521234003800d002a258c4fd89fd116e0b144be401580061764594800d01e627f2009c0031c5a004a001c01500062b6c5014003802a2b6c00d80150b9a000c003812314022b1442c83eb0b961044239866f00be36746ba4021801a27ea00dc01515b6004a00ac003001a001c00a801b141628444998a17040205b44c789868037005400683b51f62006a00ecdd1018e314200dc92913f627f400381b30d8e027c1008f29067e275c4de88b7128e3e3c1b08908802b005463b80150006006c1f2896a80371d1c0068ab9003a344400d4015800e003400a83b50e2e174c0108a0b12662ca44268987072633fc3e48a3d14fe280c35784810a56075c50a4021801a0ed40108fb112c5008600683b50e2e174c594801d195e006a00ec00d01ad006e003892913f606cc4fe801b067e3b446f3833513ae26f44be8517011d006e1ae835b0d8e027c49b815b11e9005600683b504fe00340038015003a2ae43a38d11003600044fc401d800e003400a83b50e2e174c594801b13f22134000401b8d8e006c4f989f1124e25ec04f8393128a0cd41b9890680370004354827a802b25844b2896d10e60002009c00d000e27bc000887313f5000e00683b50ca21c5c56280030bb200341da86510e2e1b0a001c00d076a194438b80070e8e000c0268a111266285416e82010606040c78e895104920cfa001c00d076a194438b80070e8e000c19f801300362ae41b98015003a024c5038ea71c8d006e211891680270e341da86510e2e329455c83bd01260052001c6511e3e000c0ac835d01ce25b44b389171e6207f47a840038ca23c7c1da8717194a004c1ad8ab900060ef43e487cb14fe292400a809b1c82252a00ac933142a38444c340039a220e4c76d89870006260a009c6511e3e25944b689671e6225a447b83ed0005003600a870d158a008400a870d0e8e004c0358001001a17646cd86bb07fa1a4c00d85011536009c0b48ac91401009e0038123076a2804237807f0395006e38687470bb2366c1fe813313ed003601080150e1a1d1c009806b0002001c18b8123068a3c7c335893113ee283c50985010ab22c8c23c8699001a28a419f85ed06ca31e4488882d018e006a010c0150e1a2b1432880150e1a1d1c0038013062e0084280802704ba17644a18b2d0d761a4c34784a114520f742f6804b067e3b4436981951302260c2d980e080970c5c1b28386804f008400a870d0e8e001c0098027067e012c1bc805101d206f2028c65105ba018c1008f1d082d012e00e8a0d07362532013c36306ca009c535803385ba3c740ba890d1eb6243a010c0150e1a1d1c009806b0002001c1da89f513e612ac7ad8907128a0acc2dd401580260c5c1da80150042014401985d906fa0dfc10e850316021a7450d403380660ed4009831700422cb44c38393000e3d8c12883828067014400a8021165a17640038013018a21f43e9804b00c2053401989e506822802030c3931da2261464480848097004c363801500a203144388a7f10fa1ebc0108b2d0bb201dc025807300c208740438d77130602ec5164077802601ac363801500a203144388a7f199221f43d787d300422cb42ec800707260e54450897301a2018410e8af316021a742b38a1b09ee327a028c05102d601445088013002a00840ff820712a207dc1048b2d130e0e4c4e789eb04ba001c0358317076a094410b833f06fe0a9428181ae80a300540108b2d002601ac18b83b50d8e014403b833f06fe3b440458cc913ce0f5c445408b800e05541a080dd130901de02880130d8e0084596800700d601dc0458cc912ee279c44582170fa60d04481408b80ee014400980150042) (q (ReplayFast.packedGroup 6 0x209c3f586c10b6217343348663141a118c22e86410c76357c2138c73111e2a9c343813682833a6c09ecaaf13fd04de0a584c6826700044d841318b9a35da097c0831a1101464da807f0c061b1c374887d0f5e07e418d8be500a204b64b880af993a26ba045c07f0a4a01ac04540518bfe16e4035868905ea32a44b8882710ee0144292808b80e200ba028c08b157100be2ff85b905a6236c03588a9134201446548823105a209c53f87af0f2221542ae8b91002607ec017868505f20bd438e877f0bfe16e41818bb30f8900be2ff85b900a232a44168791002608cc0fc88db05a61ebc4138855025a0c7c05d802f019e26a41818663166a02bc4d840518bfe16e40fc868900a204b655289b480a315644d885570bfe16e416980510f561cbc3f58013046632044e240518d12236c0fc831f017600bc0678051135102f605e8170825701ac17b8604825313a4115410b8da60d245b0814702922e52081c1030226042a08dc713039d044e3898be8821727dc6e9893111920ed45098a01155e12043578adb1d42372c50786c70226261408d80f1167e042c26881259ef2182457a411b941e24c40ab896a8227045c5dd83c682170d9c4a74103876a040c7168e7281432b7459680a082072abc36185d51401029e0488025073a2d5412b8b610e06029c0ea84da81fb182c14f84390b0103de55283b10d1236ba079c63f04761682074c2df04dd039e2e680e70d3a159c5468a1a81cf0fac5a78b010c36006c54684a881c31b4c69140dd8c5e18744e840d983f209a206bc4ef0dce21ec0648801093501fe4d985d3135601fc6ac40d186360c8c17b80c7040a2622065cb71145902ae51380aa80eb01d447e40c581f20bb205fc4d100a102b64148f7880ff26cc3858e9f0415005605f801518de26ca00ac015015a26ba00ac07f136a1b1c00a89a901e222ac6ed82211c2e24ec48e89b10c060b4c2db863d1a5d02b603f89b5018a25c400a89a901e222ac72085fb10e202b452186c10b62374c4d8855904e635b4769891c818b00544d480f1060a02644d540bf802a26a407880be80ff00544d480f103b202fa00fc2df05962a9a00ac2ad091a26bc0f48dd3123a26c400a89b500fe1a9c00f407f9ba626c463789b30d4e3a94289863d1c82097c73a40159ba626c424681e9123a26bc31089b30d4e01c4471807f1062209400a8375127502fe03889ab1a060c1404c40ad8d5a26c4349869516ca21dc41380f1064e12940f583dd07d62b4c4d7407580ea1ff4055c8771ba101d606484b709de126c0d38be70dd621f43b98165004602ac40b853f10ee326c66e882707ba1a1c4d581a7096e205c52f851509de14fc22d875d1062032445489a5134202b40808131008a374c56d8e2d00ea26c478f89af123a26cc22185fb19d102b64d586af16a502ae3fd8a4918d102a60fc82f5047a30dc18d40a585fa1f0c3dd832d068e08cc13c409f87420d240bd870481370bdc52e408f835a0f0a042c6970d321b6467a8a8d0c56129c00d859080ef1c3413f402f819e031c4d4850d11f9006e04789af064a00bc03b801b01be03ac41a82150705006e00d808f135e3ae404940778036023c4d78eb90126006c04789af1d720c944ab806b003e02142c4858500ee1aea00dc0bb064a255c0f58323144e21dc04789af003603144da40938006212c5d4408f9d722474192895700d600bc05d81eb0ae208b41178bc30546027c0498071010a26d4052809b011e26ca052c5b50b7226c474f8746813f3ae4192802f0ae208bc11682a3178607ac4ab806b012601c42d8806b017602144da809b0aa10216292850118f6021437b409b8d8e17ec3b28b8118be21da049c957017603ec1918379144e26d404988771c8226ca049c9b503a60a4448e80bb115226944d0815901d60d8446d8989182a1e9451387bd14fe21dc04d8c451272218c21d809281370d144d6409380d61b1c17b809118e6135439284190fd21dac3cc82850e560d2c02481b1029e02ac3d34091873e0d1c1578702811f38c44d5408b98f639044da408784ea195c5bf40858d1e238c038407f8d5a1ac44d8827312e101de34985010941004e169801280c7290c53f8e8717aa01cc65e823307ee0e1428a8ee480c3290c51e863d0b6e08f4530405f85ea306a028cb3f13550136000870f1275012e77a81408067071c0dd8070805b17ec4f9402b961e2954529400d8c060b5c5708b7b0f961a143658a2314920c7406585f90dd21bc434284e50fc60c7405e800c80530824728402788b61982010c4df0c31005e17a82f712dd00562db8920802716e40fe8268802305cc7a9400d8e4214740f9831a800f0c145d340038b9a000a002cdcd09420f9c215400387d61044205809d00be00ac0148d76800300043578bb90002000c006800702460ed4002833b065600440098e33155e2b0c37a84011a49004e00180010d5e00141da800d06760cac0ed8013000e005419f838d0da60c1c67f87c90f9629fc5118cab1f7201ac382851514da0fec5068313125d0056240800703660d8c1b2830d14f20e4478f801500662454479892d05aa24c200ac967035225a44b58ae11b023d62009c0010006001419d86af001a00544f8801180363bf2002c0010d5e000c006800702460d7c19f838d0da600140088cff0f9228f453f80130902) (ReplayFast.packedGroup 6 0x2bfa0d6c001135a2df44fd41ab82aa3b0c5028001135a06ac0d6830306ce25220d6c63d033a17ec00089ad0d4e1b1c45d89db06a60d9c2898b651ad20cfc4a482d9058e21c40fa8a4314fe3a1c03980e1197a09140c08e5a835700046798196835319440d2c00119e5068e16980b8833b067400089ac833b282c387819683370fdc2cd419981de068c18786a281b30b4c06c419788d61afa0bec6af18b605520b1c3170ae219ac49889e7118e058c083893102c6156418b85710cd6279c463817d17be1e943d58a3d0e5e28bc7b8808c82fb24c452c87a5032e1eaa046c23d05ea01ac1988c2702fa2dfc7b782ab011a3dca0cbc931147a309c5218275056a08f417a806b066205f40b18559062e15c433589e7118e272c3978a2f16fe3dbc63c857d091e023421b898b10bd041e11e855905ea01ac067824317be2eb461c81070f4a1eac1fc8a430e5e1f7472c8f6f00921caa0cac6af1401040e08188ee806300c42c34033806200ca0aec03102b906360188dbe831700c42124187806236220c2c03119ad060e018887482ff00c41ed417b80622bf20bcc03107b105d601883aa82e700c456341719776045c735402d805a27da0b7c519199614e20b6c0c71b3105ae0638a2c823b0474258416986a60cfa005c5950015002612a800882cf3d540044165988200220b1c5951e4105862ca8f1e82b712d400441559ba600220a8ce170011053e6ae8008829b324400441479626002209ec253001104ce1fd800881df15b400440c3849e0022053c6b3001102862e280088123170c004408f8b5e002203ec5ab0011010e2ca864c807f16541fe403191721abc018807d008600fc24340319172000471e88aa801b1b3422a400982662f640a3808f0012260c0d1813d142a03bc1944009801a23b4292809112d201ac038800d11da02444b482f5006200242688a150e12023c0488969125e028c4a68355011e24bc00484d1012225a403589c71186266c17b813d142a2c3c366802b10e221f451e87bd14fe1ebc051831b014e023c048896913360bdc09e8a15001213440a38b0f10fa1ebc18d81eb005602ec0778a0d130604c400688ed012225a409e8a151336023c497800909a2051c5098b0f10fa00ac05d89e3138e230c4fa80c3136230cc13b408f8122028450a800d011e23b2050c14d012225a40a3800909a2053c4cd8b0f141a21f43d782f714ba25345b581eb005602ec372800d11da1494462805d076e02840a282e70372143a0a7c00d11da00242688147142602444b488c5029e253430186f110fa1ebc0a8805d029a283452e820705ea0c8c4c180bb034609340c141518012051c372800d11da149428780a18bb22164050414f801a23b4292809112d201ac1aa8070827b00344768091011f25a4018c06b0a4a00c2006c00909a2051c0488969027a00344fa813313fe1c3c50a808f188a02ec43e87af145a260c5968adb02a9023e0a384810cbe283471680ee801b023c09e4009801a0024476814f142a02440a8896882ab03bc5064151961a25e2077ca130bf603ba0a7c001009626c2018c03117c505362a689fe81870bdc3e987af19f6030c18d838b02a100260a38a130a4a02444b4806b00121cfc50685ff0bf6253450a836f00e10026004814c821b01ac565807080131494048896900d601c400681470a4a0024077873080971c3c5f140098bb201745968e2d028a0ff402581c500122192077c571012225a44978f1f066603da065c1c1189900a63938aa7005232ea006cbe3001a032c28389f5012225a403585250062285427080bb125e04344cd82f7161e21f44ff87af01dd0436497809112d201ac2928031142a27d427080bb028e284c0868361129a180c0fc8c510de104364fa8091121e3154048896900d614940188a1513fe2c240868983022e3252086c09112d203ee363805e81df02444b4832115b60cca065c00d13ea23b4047c00113621c3c50a89ff15b602444b486c7028e284c50685fb1e8a0ccc2b540318e1e01c2006c09112d200344cd82f7017600044d8831d0f5628bc4ff809112d20bdc36983b313fe34941ee8147142602444b4825d1bca0f9c5068f1f1aca393c50a85ed0e1e053c37b400d8196260c0d1809112d205544a680ef142a051c509808f11da278c4e388c3001a26c459780b106ae03ec018815a819702444b48155129a03bc50a81471426180c05d80ca81df0d64099408f82aa253405d8147142602444b480eb121e023c4c1810d01de2852086c10d025103be04889690a4a01ac1ac8070811f03bc06f881d01d6243c05d8525012225a40478161125d023e0488969028e284c16981f90646289c3e688770252285455c870f011e26c20b0c06b04960ea4038415b9a4a27fa0aac3550265051e0008147136102ae055831a82a72c2459b41519c2a0e22048c091026504de3698aaa812327fc1b3894d06d628540a38a1306a6266c366813713060bf41b4890f138e230c688839d17b204a443887bd14fe0ebc5b0809106921c0c140814b069e284c56d8e2d1e3e354c497414f8db61b645ab414d8e7e28320a3c7130e3e27fa0a0c4e3160504de09b8a071dfe04ca09bc13706d604ca09bc6b117722854497800113620d4c1b483671336243c4a684e90d9a1ac44f189c71186050416981290c0621c443b887914fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8da137cd95009909b627086e684d70d5402640698d8e21dc42a88850dce198438084d100d1025604a800112ad09162ff81f586c601320f6c82f04e90256089809483bb1f6c0f6408b8c7a16dc11e86ab0c060b4c09b866307460e94428885d147a1e447b2808a812b05540fa83b51582057404a895312d6258c7668adb122e05844b3823d0ab217ec1398e7b10621344270882512c207742bc41f5955e258a04ac96b1652352c2e6896715721ac46d4896d0b6205744b186c70ab217ec031882310e215e437383dd09a213846928960804b17ec36683b504ba15642d980250eca21c443c8a4314fe1fac31e86a70e0633040db83a103b501061b6804c804b16cc2ac85fb0d9a18f4146800d0082144c1268d67113a0ac41ce83a103ea0254012824484d318f40ed426786de0132132c55907be087a108c5171ba9011e15a8046814b1b4c05240fd842203f212cc085123909462948660818713a458140a7890206b409980c3014e30c459f40c3814e030a012c78103d9006600c802504d9076e33181db0cc1093e3b28c5b10e1030e24080c283e7198c33082ab03b7025410b41d5944a1f120d7c30f15f505de22b8e211caa37b40f940bd817a06bc17c8e4881fb15a407e40c38266051c0ea8a6c809b0134061824f04a2076c6ec817704ca030c1278259126e253c4388a43128e38b40aa8adb122a09cc4a5426583b601347a142638b6e12ca128c25105922452128c251126a096449b80c3049e253c026895112960554130c23d16d2291474341d58322075212cc0c3049e01340ed8dd90d62030c127894f009a254412c8369126a1b045dc85cd122a057c4a542598d6201344a881db11ea13a4061824f129e01344a886c1177205542d885cd122a18f44a58eb31d4a097c73d4237846e2c92074c23d01d10136372804d0185076e4a386af1aa2076a044c23d0bf616e436382731cf6290c41984d110a22214044425582aa094e363876510e229fc521863d0d4e15642898c7305be083a128c5cd04a10136026895084a32b0c4a34193822e35f435b8481131a12bc1888ba7171e00cc15e81930079093e38981da80473904438887d10ee1e84413802282d30e740b4424d9cee3902125c359067d003676e800c849300044d5424785ee2f4a101c15d0d7d07f602e814283a321dc7204179890a05e20e5c35f06d626220a5c17d10e103de30480f681a7034c1f081d11ee1052625b84e1019e3d14342864b17cd042e10187f481ef081c07b40e980d62fe2024c04901d103f62e88b008067308c08b803312e9022631e8cbd0cc201a628a845b0395008e53f87bd0d8e17fc0fe82d30b72354c6b58aed084e17dc67480fd0b0235c4344868701123304011809f15de01a4085814909ba1bfc26341498292052c11642438d6e018a11fc001135108ee3668a5682eb045c0e1814302e2016602c8175174d071e24181c7143508c65578a0081872abc4a3408b8116030a046c08b0119041e04581068053022c014422f8116222200fc08b003d042e045810a845b022c515406d811601b2027c08b009d088e04583c08443022c1d3421f8116110a10bc08b05c501a60458068841f022c3a6420b81162f1a102c08b1a2507fe045877083f7022c39541f381161f8a0f6c08b0e4d079e045831883c7022c64241e181162c2a03bc70f00ed077e1b981db800224ea045c9d703b61abc5dc892302aa2b6c4ef85b501160f144f341db8d4e0552045c1db13d61144226844b0115076e4eb80011b562692083c5b5020d003e048800e813f1b4c04f41af807227a209bc6a7035d03ce2db80f281c31aa4070407b8d5204da019c07b00650766292851083af149423b41cd8a4a07320eac5250a4102ce2a980b283a7153c05941cb8a9602ca0e4c5550165071e27b80b28387072405941bd8a8a02ca0ddc549016506e623880b2836b150405941a589fe02ca0d0c4690165067628180b2832f070c059415d8e2a02ca086c70d016500be5e486bd0e1a00ba045c5fb0ab236ca042c5d9159a0432038c78f01b100be000820b00fe01ac038827f01161b7419f815d010a26bc04d802f0f5624745178ee1021d021636d86d907e202120aec06b00e209fc04586dd067e3b5c0ce408b80fe01ac038827f01160cfc17b86d31cf2067428689ab09022d040ae80e7017626bc18e87a5032e316c0cc419d91fa236c06382f701ce26bc18e87a51356120473c86d300fe316c03741979cf21b4c4b8839d135612040d0408b86c624ec059827f01ce26bc04581be82e7004474840a5873a0292059c197016606920a9c3eb02e502ce0598152829f18dc3e240b3800226b40a7899706aa02ca0a7c19d0d9a083c49582f71aca3b0c502411d846e1f64685400f8d5e04cc0a7800f023906ce37781b2835b029c0998d8c835703c419340b38166054e0d58964818707b413780490e4d023e31b808e80af071402b40b382a625240d68a0912fe1ac40598ad9140902ce4bf8207033a180c07b85b90b6624ac0618001135a0ea405982f7132d06b64bf85d30ca206946584153929206d40d68a0505ea067452e87ab145e06e44958f790ca206940a941b98ca2069477b41b5833a25245048603036a24ac5b88c28836b25240da8207033a2824752810e836b28142a689fa83671cb419041af8d8e16dc30182d30c7a) (ReplayFast.packedGroup 6 0x22cc2dc825481831b940668dd90d8e037c0d580c10ae204dc06281550ab205a419f8125188a0024438887d012a19ac09587af182a03b423c8aa082d3033406281550b6a15641a98095051a09aa09bc0c1035e0552060c6e5019a376406f80c10d5e2b0c0d9809115b21a9c0c9892d117e270c4c081df012a00240b4813683bf08f431e86a7158616c424086af0d8e077c3808515095e2fb408083f71afe03a20efc88b11061eec0bb80e9025e040471241b3819a2b6c50740c18dca03346ec80df0181027604e81d6835713440d581b309d204ba0d9c0eb038205142518693080e1b02060c6c7000239cc49489fd02a206cc65e88831492030436381df0dcd06ce0a885b70c7a1a9c45b89bd0d8e06cc0ef86e710e221e452187eb01e619820efc3eb035506ce45b89bd0c0618042f886550362374476a41b18b6e18f4353887110f2290c3f580f30ccd037e716810f165a033401f80de835f18f435386c70bf615642d981af0af2208c4138a7f10ee215438082510dcd06be2d985590bf618f435386c707ba0f340d586e71cf621c443c887b1cba00e45218a7f0fd6206c0b7859b0e0201cc108866115520fe429887db1bd506ae26884e9095206a6075812e8083010409741998362393409c4195853604ba0c6c19d025d062e27780d5036505de5118176830b0c4c19f412f825e2abc484412f830a244c387812e830b3a8c0668911030a0254004843f11e60c0c0aa41858dca062c0c2890c83172b6c4844185887e23cc066891102be244a0abc15d17c504be00088fc823f0e740ab41138d5e27f2083c36b140503e6004809481cb2abc4be40cd8ca2044c10a40198b6a006201dc0cf175a00ec1008106818b3abc49840758ade0a242f54063832a02b2004c1f10002018c004827300ea26a2052c3e1019a2ec2049c5cd173901d613e828100ea26d2031c27d03e2018c10c820f0002002403f89b504b624743288dd913560c9403f8b3f157213444b88f3b17c5018e14781f1067e024c00080630d420c2c062883480c739e40318326812700040048309035607c44da8e7901262ee448e409380fe19446ec88a90126096c2dc825317c5024e03f865104ba3764049406381f203940c5400983e20024000806301132ae44b8406380120004031827d136a01fc59c8be301122472031c009001f2abc36185cd13f900261528001001e057410a810d002a26d40528971196e23f40048d3710e226ac0318adb04b5018e35886c700c601ba004c6b1060a1b1c0d4815d042a043411f825f01ca03e400481850d4606bc0cc81e504b6093c08f40a5821a05744da86c7001e0854354839d025e063411f80e501f20c9441a87650612096c2b480a51116325c0a8418d9a6e077c47e412f82ba0e7417e86a9042a21c451e8a7f16aa0cb464b86d4801f003c716812e801f0574000800f03d6083c0c6825a801f0574000821503de25c448e8d47002a0c9c34f86a1001e04ba0f7c15d1a9e07ac107825b000206360ae8215021a26d47528154825f057412440098d4200240978179044a0c9a097c6a104260c9a004c48109061a840ae818d093e084c097825b051e0cfc36685fb0d4209dc374811f10e207bc0044277995e084c0ae86cd0dd221f400086a10d3a02944b840838106163212fc15d000226a40aa815d00021a6413b891d04be17a415689d1038e18c2156c445088e128213bc0010d8a1a64713825b1c8221c462d89aa84bf000434d827704b6097c4b88d47054b0a3c19f425f9d823a9412f824c84ef1a5c15c4195832a36a410a404d84ee013206ec0dd00990a6614c804c8107020c0264187830e0132148c29119dd0a2e145804c85130a2402642a386f20132150c29105e10a7e316804c8437086c026420d841a0132109c21300990896112804c845308a402642198432013214dc36100990a061b9804c815b27dc50b8287042a0a0414d80ad03e10a6e5618a00815b283c36384e11d5e24c460e86e7015a0242143c28704290a662b78844852f3e2c026411182ba2ce206dc1c101b6044409f428f86b6013207dc28f130a08c407d8ea0851f0a3c14ac281141d0a3e4d98b2d12620a1c06a820115723a846e8887d0f5e305419f844f14010a1e500828582ba2aba140cadb140109fe304825780023a84118423380020d644d5415392e22cb448e40a38d9e1f92038c36f014601c402640b1828602c40a2408d8d3a372c0a94019847a09d410088390f5e1eec3c88be100320232097c12f0099028e1b780a3009905de5248176811f28f453f82570e0608cc047427d86ea0132113c10d04f9083e113804c81e716dc31e846308ba1464107855f111e34ac079427b8be2007c7d7427996121b0208dc11b13ed096e00089ae842b000403f41f186ce0132055c2f5015507b63018d6282ff120c50d410b842a0132077c0ef02fd01263578248802716e44de823d03da1e2441188510092004c085804d04b6280c13c81e103e211641b789aa84f326f40f687891046214412d8a03047a004c02682cb1bf2179a12dc23d0b72042c02485fb19d20784165863f0cc507b611e8a431d0d07163558e3680f316e40f640578bb22fbc02e83e90826075c0e2807904b6015a06fc5d917de01741f3841303ae071403c80df00ad087610e804c84ef120c06e849c84e7005446d42378ac2)) (q (ReplayFast.packedGroup 6 0x232c00680950246024431e80191849003e003800b001a0254000800f136a057400b8be31266232c091863d0032261c0ba8a02802f000400781111369003e00780070016003404a801702ba1b0c135833f00620094050403182ba09ac19f82f7001617ec51288710f7a01ac53f809f198221e43f586c3000e01042d885fb0002062c1008091112a09a200bc0070016003c00680950002390443b8827002e25c4596891d16d2055200bc00b1c8221f43d7800700020bd452c891d0bb2017400b81eb041a086c190817b01aa00c40584017876e0b0c289810e801f002c0078007001a02541038ea50002005c028810f123900c60cb812e802f081c7528156801f000400789b4801b00040918273002e070c10182851612280c31e815d0d8616c400483531d660cfc1618bd10019005e00485ff0ae2123406680170d8e09b4438887710f2290c53f88270fd607a40aa81610d4e156431e8e8f169632f403981b7020a011c1088663052614641534017891a00242b881e902aa0c0c499400b800e123400080cd002e096c2e68031158a376456c8adb02a22d6434986b1109600dc48e800b00ba104c0de81bb036a06e40fe80b1024202d441a8081099e2a0455682a101b900de000897100fe001c2468031136a1b1c00a895700a211241ce805f032a2622018c5cd002a255c03b86c2802f001c03a803102ba1b0c59c85b101221734496803714222ae44c0823d06d60d6404a801700e100de03a815d0d8602442e68b39125a16c401e8095006e26040ba89fc807b068c0044031800e01d40668031012a00240aa803d15b2173456d86b110962b2c02b8a03125226f445b8034807b05540048075091a07a445f89c3125a00d41b58a10806b0b4c363860304da06c45444031800e01d42468317006a01e46d48a1113fa00c409780d51ba221c443e8a7f0f5e023428a8c35007a014c07f8a2d13022eec04c403d825e36a450886c700d6001c01e8033022e30ba01ec05f130100c603a80351b52284427086c700d603340e0803d01760184438887d10ee21e45218a7f0f5e1ff43f5808d0062308c51689808063146428a89c3117e017409d892d010a14b40b2863d02c20844018406189c209b45878603052d00f606d81c10232203c6d48a11027e05140658101022e045401e892d130201f40308871188901f6048813301de04f403e408d8d8e32f40aa4085828604fc02e80bb17d611e43438147096218f40b0819a80f3001c03a8113006b033456c85cd15b60544358884b1596015c50186c712fa00d44944075819a0a5201bc6c7006b017c6a3812f06ae0cfa018c6611a86180413d4023819a2802007c15d18ed001e0008123001e008c01a8037012a09cc1b5800714222d8c0184007819a048c000827306d6285c00482d306a60cfc36985ff0b72055431e88a500f2280c1c28007130d00de01a8023001e033401b8075010a28441f58ad90b9a023415c869310961b0c156840b082202740ae4085819a1c3c5658ab917c616c42e68a0f1302099c11e80d90f16288c6144075800226d4073825a806f0554000800f0246008c01a803700d601d4059897080eb01ac01a800f00ea261c0c98a0280eb1c3c55c80e4806f156417a80750c7a34ec01b801880eb000406689b30206285c1ce824a806b003c016c0010059008e0078001004600b674c81ce8047003c0008023005a09644da402d801e008c016870f155e0214494402d801e24cc0078eb680470004091809504e603c41b5893300ba05141e48b38801f1b9400080cd001e008c01680151352255c054819d01d629a425184a915ca362c480869307ba037c12d803507e2389c0bc891d00a203740c3829900ea053415f804281bf000400a89570d8e17ec720887110ee21e45218a7f104e1fac06f85b91c9d02a6000801512ae1b1c05489af0bf63904438887710f2290c53f88270fd6057c06fc001002a255c03588a9123a043c31e85590b6632f40398ee1008e03060c081da81530004054891d0092389a059c193135502a6000801512ae04bc45489a10d8e05dc418888302a232f428a8001002a255c03580491356120453684af07ee045c1318970805b003c011815d0d8616c40e186c715721afc5578b090c7a00b420481c90166134428a89e1197900b60e180b1028604840c8818f03a602cc1e584d108b60b0c6228a8f0ccd008e00080cd024603144d98cf302062ae435f86c303860e144c28b090b620f2c1ce82c3067e09ac1a980a90129003e00080cd0246008c0168ab9001e03144d98103130a06ac1ce833f04d60d4c04a82f503f219ea007cbe3035e003a016c1cf00471b940668dd90182008c19f80e1026e000474180df165a25ec12e88b3019a1b1c4f9802d1c8221c443b8879148629fc41387eb021e18f42d98559197a3b8450e851903b5038637280cd1bb203040008e8300460cfc06f892702aa03847628e4113e5038643b882716d23b1a06fc3530129008e00080c11d0626e445986e5019a376436380df012a002430180e1124e0b4c01189f302a22a241b481b1025204ba070c009165a043c1b4897b0c7a04bc07084e9166208aa06fc00101823a0c37280cd1bb20c5c06f80ed004a27cc09bc54d13dd03b608780df8002030474186c7124e037c4f9815115b21ac44bd839d0891037e00080c11d06) (ReplayFast.packedGroup 6 0x1360178015135d0126005823f003600bc4d781a9016a034405988351a4a15a401f8a210005011e242818700990116208840b00b6075a01bc4791b6900be03f85b3003e255c00c89b5005e03dc596897104ba17ec2ac88a90d8e00dc021c63d10e221e45218a7f0fd6287465e80c100e500de00c8b65136900be03f8019136a17ec2d9801f12ae01ac454891d18f2208c4138a7f10ee215436382610c7a075200fc1bf00de01fc2db8009019a00dc00c80b91369006600f8957009200bc021800b047e039c00f8957135e00642ec891c80872c2400f8957012200ba01ac481035a2cfa00fc00b047e039c0aa89af00fe00240248bb90606247200cc2010ab201fc00f8019144620940c282450a75007e00f8c79105a1ebc06b80cb0136262200fc07f0bfe035a00cc07f0c7a214c3c58831040201ac2ac807f0b66166c1fb800711b600643338bfd08b6011420683dd013e15f200cc83104ea01fc00c85fd0bde220c122806b0ab226844548989030a0bdc3698c970f4a217c65e83a10982007a00cc00711b6031c03f88531106080403585b3115231e441687af16d60c7c34287c4802b002c11f80e707d6173400a801905722c0400d84a9094a132c22380da8033002c11f80e7002a03343488dd9175100562e6800b047e0fac0e38015081600fc6f28019034a006c4e885670b1d0056005823f038e17341f581a113a2159c580801b0952388c0de8ba880170054348800b15b226ba00ac07f01be247401a801500863e1c4da4043801626bc2e68088802b00544c4803501be247403f80431a8e25c2021c00b015d005600589af0b9a00d40668195002a0c540fa89b500be01f406e80830dbe0a2c35185eb016e0d441608042802b00544ab819501aa002c4d780770b9a011c41a86e10306042c2c7858d07ba17b414f89b509de017c35184791bf6126202fc01512ae1ac4363805f12e1020e06e8ba313a101de1148092808f03740418047106900d60058151135d002e01a80df123a00544ab820100fe16e44d088a9019e022c2fd85fd136a091404f898905ee0c7c3d28077001615647b88a430256023c058407781be247400a89570402033c045807f0bf626d4122898905ee0c7c3d68801013e16e44d088a9096e32d433b80a5045e15cc610848d002a255c03b8be2813f20b43d7809e811700544ab80df123a033c10089ab01160c7c3d58a2f18f20552045c0df123a00544ab820100fe16e403588a90d0a1a2417b82f50a76208c4138a7f10aa1f1431e817d0d3a053c0b34089802a255c024802e806b001c46d401580de26ac045807f0012005424689a111521abc5dc891d006a26d4061835f039603646f88d470dea0222045c08b037d037e0248bb8811709cc004807f134222a406f810d136a0c0c045812c81bf01fc004863d157225c452389af1cf22ea206dc15903b103660ac81cc81af0a8c09740d181ea04ba065c365025d030e1bb812e81770dc409740b581c604ba059c50b025d02c6343821e81531a9c079409f8002034204ec2f71eb902662ff827e811f1a9c11b40838216020a046ceaf02c5021625b814081033ba411f407d8dc2122a03cc11b047d01d606688c680e303344774063819a272a030c0c71ee901760d384b70192035c73183dd0eba205c09c840f0185016647585b911dd015e1b4812e80a713f409740518d261a74369808e808f0fbc137403d83f21b1c0f64037859e0a444d9403380d61aa44a94025838a1e22011c0cd0189003e00680cd018a0024007892706d60da41a98933025e0cfc3668929050a2b6c2408129029624b200cc4810cbd003e0078001123a0a14494400f801a033400c89330012031430184e10de221c41b48353025e0cfc366800f11a212dc758847912521abc56d815518b624b200cc36b001b000448e400b821a2f8a003c0cd0002001c005800d018a26cc00780950032285c363802319e613840128031824a0552012c001019a26cc07d804080472abc0068022803303343878230801f03340068007091a018a006c007091a0004006800f00ee1c3c00a8094801f2f8c006800102460064003800b001a003c012833f006204341338001077d00c60868001048e03540978aaf06e226aa012c00d001e0434018400f80160004003848d001a003c369833f004a025403b8031955e08ca012c12306b209ca007c0010246003c00cc09506d609ca007c001001e220c4128ee1091a01dc55782671355003e2468077001e2abc45b400f8c7a1a9c38187010422000400785ef0bfa09142ff833f073a330400c8201004a208c5218d2b17a9009628c863d0b661564353857d079a34ac00f889b1b6100661338152801f18f435387010a321c0c00c8c79001d00662d985590d4e208c4138a4310aa2f540238b4b07f2118c0ee400f8c7a16cc2ac8ee11d1e0a0c2bc820903ee003c42881f2802f0aac331400f8b6615643538a4317aa09941fc885f1bee1f62006c00b000e0004006809500d6003c00b86c70bf609b4438887710f2290c53f88270fd605542ac85b30c7a3b845b481b7197a01cc5a586630a32011c2318216802f3adc003800b002e2ca449988cb001a0254091898702aa18f400c4017800e002c00b86b9126600044da88cb001a02540358123012218f400c8987140600941e48170804b016401940179266))) (q (q (ReplayFast.packedGroup 6 0x2541008001001616e401284e301aa006c25b8677034e165c1e683e10f6620c43ae8817110620340b68cb9010a14e40808d3901522c24013833f00422cbc008402780d633040f18109009d0086000801f001a006c25b801300c216e40188009012a19dc1ef8025034e080427180d50b2e205c26b83cd0eba203465c816d1a722bbc042888310a601ac19f824500e6198c3d782cb198a2f84110401b8002002c01882670035005e00080170015004600f800d096e004c03085b90062002404a867707c20f7c1e680cf040201ac00088cb130e00ec17a802117c2280c16582df0021006e0098019800e23c2008c7a50f5a1eac0998a3d173e28bc00c820b19760044036401380020034018800b001202540098d610035004e00f80130062002404a8201019a003427086c7000e01c402c85fb00ce09b403b83dd10ee214c4138b690a7602442ab88e702ce04cc31b80270815004e246800f001b00c40068013005e02044fc402f80260034000800b005e0444493402f801a004c03c80310012014c04a4013800e004a012c0310002010400540138062000400580410002002c018826b003e0004005833f005e00942778029012a01ac06a803d030a08ec031807502ba1e943d687ab0bea181c5218801145e1b0c2d8809101a61564095847b08fa004a017c01f004a13bc014809501aa08ec2fd802280530004005803103e10096000800b005e01ec3ad8050802708b40ff811c801b00ac003800c800b05e4002400d809a0034018801302ba011c00b833f00fe021c5f14017806209aa009c03101f2007c006815f006203e401880cd0052013400b815d005e003400f820117c601bc07480250d5e004a014c267142d005e1338986801b005c00680070046007c00b803104ce24cc2fd86c711a201340f8815d012a2f8c48c803300fa156431e82f5002a01a40c68827006e1dda00bc1110055005600f801502d5003e00f800700c21b1c00b8023001e247c44a892711a217ec04a826d096e033c035887110fa21e40a48d410af629fc39987eb041207dc2ba83df08f611f40b98199045a062405182ab18e9005e01180310012001c03080951d9601ac00f85fb0d8e3a2413684b7019e21c443e887710f205246a0857b14fe1ccc41387eb0aea0f341ef847b08fa32e40b9819915de00a400b870280c30004005806100f63ada03fc1f1012901ee000800b0062099a030c9331b5624a2028c15d0d8500c6018807b02a900c6028815500c200c2028c001001600c400f815500a20444499800f06b2025404e833e80f71b1c018801f0eca21e43f58877104e21c453f8a430002002c2ff863d0ab216cc3538f791ad2144c65e81b71dc2359c0828eeb0af20b641498095085a1d3c007888f022101460aa80010016014404a800f1c5a041a028c6a7003e014401840618606007a029c15f003d014614e863d0ab216cc12080511dc1008625b867707c201ac17a8be118721e943d687ab047208d451e8b9f100228bc010819f03cd0146231845d10460b1c5218a7f17aa06dc082821107f21f643ee81ff03f61b3c28c8cbc806303340188286803329fc51e839d00f62d5402880188063007c06680c500a6018436384e900610186066825680a7014c000805700fd014e00f800100fe0254103805301060184584800700e2007410140618046007c7bc882d0f5e001c03080708107014c00f8095000203340118ea10132001c0414087823e007a041c07100c21eac517809717c5014e04a80230106007c30486e500a637f42d882788107000403f80bb00b501f600f85b317c501de5248825172500864068021196a08140f08135197501ce06484b70b72200c41680d31e1e0084111853a804b0bd42dc82010ab208f402f806f01d2049c0098f6f09020092037c5590f661edc412872f0fce021c29d405f847a156417a85b904022f8461c87a50f56290c51782750cae14ea024c9f7009225aa02dc0cd142d014e06680f7142d01260468984808f03344c2403d840216e42fd818a805f089c478402b8002002a00fc271007a011c508801f12ce00bc6e8887d0f5e096c49684e9000e23ac063806100560122017c02f04b501363588202809309ac4cc403d80922cb401e4049809224b40238a11019a283c7c38154807b26040248271003e259c17a8047142224b401e80cd141d0126020825a808f096c3878aaf13f9007e00f89af005e007c4d78057008e28440668a0f001209c449682d3183a04a443c87eb02aa16dc53b4047803e0dac4d7402f850a27f200fc3b504b5006e135833e80331454080815a8017002c0aa4015944e0742005c00b047e00bc4d780150036006434c865e80370054005823f003612a4252848313a20134059401b805e26bc00583eb047d006601789af001608fc00d83eb002a00bc4d78019136a002c11f807f09521294268822b008d006e01789af002a002c11f813110fa1ebc003801f12ae006c73c802f135e002c11f81eb06360bcc4408481007e000a00dc02f135e005400f8957001608fc2e78b2912e20bd400d887d0f5e0c6c0f58130803701fc005823f003226d401789af0ace173c00d8015017e1bc200dc5ed0c0608742c64015803600bc4d7800b047e0054029817e8037002c11f801b005e26bc02485671de10126005823f005e26bc4e883f10092) (ReplayFast.packedGroup 4 0x9c0068000801701ec015800702aa007c018800b03e202540008201001e007c0388ea50031003e005802b02aa000401881f1012a0034501800d00b6007c00b833f030a1b4c12187a4801b007c1008025003a0032000c031005607c404a806b00020094006801f00461ac40aa863d0b6601ec00786c709d23744289824d0bf621c443c887b00720aa472e8a7f0fd6206c0b781da801f2ee4499400b801600444bd800b004a00c40048095001a003c00f8201015600b2008c01f0052025400d80130022011c03d898702be007c012800d1ba2008400e4013803600a404a802b0062001c0098267004a003400f82010156016c47880c700bd004e015803104ce007c01185b3001a156400080250062005400c80130d8e37442fd8042802b008c012801500c9006e014809500560094006801f003600440178201003a012c4c3402f821e246200dc029012a00ac00d804b000e00340538a028037007c012800d1ba221f43d78a5902d6001c00d40278062002404a897305ea007c035800b13720f4c1e689cf07fe1b1c2fd882310e21b9c2bc84d10b6600d44de4021849a144c43e820905521ebc05e401b91a202844a04013800e2232008c00711ad002e009848d000200c400f80cd0012002c7508be315720122005c01f001a004c03080310012)) (q (ReplayFast.packedGroup 2 0x1145dc844117ed0006003800900a2015c0088155012a003401f8001000b239c58689ee80030024066800b0006003c022800100aa107420f80b3000900460068a02800303f4000400380060002007c3370001003656d800080170fac00040098b9a0006018802b04ce002c00388dd0062002404a8063139e) (q (ReplayFast.packedGroup 1 0x142000c00700220024066800109d2001404a80f9001a216400186c7015a180c4f7805d11cd0016005800d0009002e00488590007000c0058009019a) (ReplayFast.packedGroup 0 0x56002456580010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h94 h100 h108 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R Z4143 u43 43),Z879,Z879⟩,(R u100 Z1847 100),Z2767⟩,⟨⟨(R u71 Z330 71),Z3881,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u57 Z1251 57),Z2367,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4044,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1550 94),(R Z2567 u58 58),Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,Z905,(R u101 Z1895 101),Z2790⟩,⟨⟨(R u71 Z370 71),Z3905,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1117 94),(R (R Z2164 u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z545,Z3986,Z545,Z545⟩,(R (R Z1313 u30 30) u58 58),(R Z2432 u127 127),Z3322⟩,⟨⟨Z768,Z4065,Z768,Z768⟩,(R u63 Z1569 63),Z2619,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3811,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,(R u101 Z1933 101),(R u63 Z2815 63)⟩,⟨⟨Z446,Z3928,Z446,Z446⟩,(R u71 Z1175 71),(R u37 Z2287 37),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4006,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1393,Z2469,Z3375⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,(R (R Z1631 u28 28) u64 64),(R u124 Z2678 124),Z3593⟩⟩,⟨⟨⟨Z261,Z3835,Z261,Z261⟩,Z973,Z2027,(R Z2880 u64 64)⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,Z1202,Z2341,(R u121 Z3150 121)⟩,⟨⟨(R Z673 u30 30),Z4025,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u94 Z1534 94),(R u57 Z2503 57),Z3436⟩,⟨⟨(R u65 Z843 65),Z4121,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1732,(R u37 Z2712 37),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4149,Z884,Z884⟩,(R u100 Z1863 100),Z2771⟩,⟨⟨(R u7 Z338 7),Z3885,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1056,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R Z515 u43 43),(R Z3972 u43 43),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u121 Z1270 121),Z2372,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4050,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1555,Z2586,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,(R u101 Z1901 101),Z2794⟩,⟨⟨(R u1 Z395 1),Z3909,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1135 7),(R (R Z2169 u108 108) u122 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z553,(R Z3991 u43 43),Z553,Z553⟩,Z1341,Z2437,Z3327⟩,⟨⟨Z772,Z4070,Z772,Z772⟩,Z1580,Z2643,Z3566⟩⟩,⟨⟨⟨Z158,Z3822,Z158,Z158⟩,Z943,Z1958,Z2829⟩,⟨⟨Z453,Z3932,Z453,Z453⟩,Z1187,(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨Z605,Z4010,Z605,Z605⟩,(R Z1470 u30 30),Z2481,Z3386⟩,⟨⟨Z803,Z4094,Z803,Z803⟩,(R u94 Z1648 94),(R u124 Z2684 124),Z3614⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3854,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z992 u28 28),(R u100 Z2048 100),(R Z2885 u64 64)⟩,⟨⟨Z478,Z3953,Z478,Z478⟩,Z1215,Z2345,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u94 Z690 94),Z4029,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u94 Z1538 94),(R u121 Z2523 121),Z3445⟩,⟨⟨Z859,Z4125,Z859,Z859⟩,(R u100 Z1750 100),(R u101 Z2734 101),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4156,Z894,Z894⟩,(R (R u100 Z1868 100) u108 108),Z2777⟩,⟨⟨(R u7 Z342 7),Z3897,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,Z2135,(R u121 Z2936 121)⟩,⟨⟨Z523,Z3976,Z523,Z523⟩,(R u121 Z1277 121),Z2379,(R u124 Z3307 124)⟩,⟨⟨(R u71 Z749 71),Z4055,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1559,(R Z2592 u122 122),Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,Z916,(R u37 Z1908 37),Z2800⟩,⟨⟨(R u65 Z415 65),Z3920,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R Z2220 u108 108),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z568,Z3995,Z568,Z568⟩,(R Z1365 u28 28),Z2444,Z3337⟩,⟨⟨Z776,Z4074,Z776,Z776⟩,Z1591,Z2647,Z3572⟩⟩,⟨⟨⟨Z181,Z3826,Z181,Z181⟩,Z954,(R u37 (R u7 Z1974 7) 37),Z2859⟩,⟨⟨Z457,Z3940,Z457,Z457⟩,Z1194,Z2329,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z625 u5 5),Z4015,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1499,Z2485,Z3408⟩,⟨⟨Z810,Z4100,Z810,Z810⟩,(R u37 (R u1 Z1677 1) 37),(R u100 Z2689 100),Z3618⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3873,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z996 u28 28),(R u100 Z2055 100),Z2905⟩,⟨⟨Z482,Z3958,Z482,Z482⟩,Z1232,Z2349,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4035,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1542 94),Z2541,Z3456⟩,⟨⟨Z868,Z4133,Z868,Z868⟩,Z1755,Z2755,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,(R u37 (R Z1888 u5 5) 37),Z2783⟩,⟨⟨(R u71 Z365 71),Z3901,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1088,(R Z2142 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z535,Z3982,Z535,Z535⟩,(R (R Z1309 u28 28) u30 30),(R u63 Z2392 63),Z3317⟩,⟨⟨Z761,Z4059,Z761,Z761⟩,Z1564,Z2607,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,(R u37 Z1912 37),Z2807⟩,⟨⟨Z436,(R Z3924 u43 43),Z436,Z436⟩,(R u71 Z1167 71),(R (R (R Z2244 u36 36) u43 43) u60 60),(R u124 Z3083 124)⟩,⟨⟨(R Z572 u28 28),Z4001,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1389 u92 92),(R Z2458 u64 64),Z3353⟩,⟨⟨Z785,Z4085,Z785,Z785⟩,(R (R Z1627 u28 28) u30 30),Z2660,Z3578⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3830,(R u100 Z185 100),(R u100 Z185 100)⟩,Z966,(R u101 (R u71 Z2000 71) 101),Z2866⟩,⟨⟨Z462,Z3944,Z462,Z462⟩,Z1198,Z2335,(R u121 Z3136 121)⟩,⟨⟨Z652,Z4020,Z652,Z652⟩,(R u94 Z1530 94),(R u57 Z2490 57),Z3427⟩,⟨⟨(R u1 Z823 1),(R Z4117 u43 43),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1703 65) 101),(R u124 (R u100 Z2693 100) 124),Z3644⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,Z2064,(R u57 Z2919 57)⟩,⟨⟨Z486,Z3963,Z486,Z486⟩,(R u57 Z1244 57),Z2359,(R u63 Z3225 63)⟩,⟨⟨(R u7 Z719 7),Z4040,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 Z1546 94),(R Z2562 u58 58),Z3481⟩,⟨⟨Z875,Z4138,Z875,Z875⟩,(R (R Z1787 u36 36) u43 43),Z2762,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,(R Z4145 u43 43),Z880,Z880⟩,(R u100 Z1848 100),Z2768⟩,⟨⟨(R u71 Z332 71),Z3882,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1044 u5 5),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨Z494,Z3969,Z494,Z494⟩,(R u57 Z1254 57),Z2368,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4045,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1552 94),Z2568,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,Z906,(R u101 Z1896 101),Z2791⟩,⟨⟨Z386,Z3906,Z386,Z386⟩,(R u94 Z1120 94),(R (R Z2166 u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z546,Z3988,Z546,Z546⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2434 u127 127),Z3323⟩,⟨⟨Z769,Z4066,Z769,Z769⟩,(R u63 Z1571 63),Z2630,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3816,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,(R u101 Z1936 101),(R u63 Z2817 63)⟩,⟨⟨Z450,Z3929,Z450,Z450⟩,Z1182,(R u37 Z2291 37),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4007,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1447,Z2471,Z3382⟩,⟨⟨Z797,Z4091,Z797,Z797⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u124 (R u100 Z2681 100) 124),Z3596⟩⟩,⟨⟨⟨Z264,Z3837,Z264,Z264⟩,Z974,Z2031,(R Z2881 u64 64)⟩,⟨⟨Z473,Z3950,Z473,Z473⟩,Z1203,Z2342,(R Z3155 u127 127)⟩,⟨⟨(R Z675 u30 30),(R Z4026 u43 43),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1535 94),Z2511,Z3437⟩,⟨⟨(R u65 Z849 65),Z4122,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1734 u36 36),(R u37 Z2716 37),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z4151,Z887,Z887⟩,(R (R u100 Z1865 100) u108 108),Z2772⟩,⟨⟨(R u7 Z339 7),Z3886,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R Z519 u43 43),Z3973,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u121 Z1271 121),Z2373,(R u124 Z3301 124)⟩,⟨⟨(R u71 Z745 71),Z4051,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1556,(R Z2588 u122 122),Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨(R u1 Z398 1),Z3910,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),(R Z2217 u108 108),(R u57 Z3014 57)⟩,⟨⟨Z555,Z3992,Z555,Z555⟩,(R Z1362 u28 28),Z2439,Z3328⟩,⟨⟨Z773,(R Z4071 u43 43),Z773,Z773⟩,Z1584,Z2644,Z3568⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,Z945,(R u37 (R u7 Z1962 7) 37),(R Z2856 u127 127)⟩,⟨⟨Z454,Z3935,Z454,Z454⟩,Z1189,(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨⟨Z609,Z4011,Z609,Z609⟩,(R Z1472 u30 30),(R Z2482 u108 108),Z3388⟩,⟨⟨Z805,Z4095,Z805,Z805⟩,(R Z1657 u92 92),(R u100 Z2685 100),Z3615⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3861,(R Z270 u5 5),(R Z270 u5 5)⟩,Z993,(R u100 Z2049 100),Z2887⟩,⟨⟨Z479,Z3954,Z479,Z479⟩,Z1221,Z2346,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u94 Z694 94),Z4030,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 Z1539 94),(R u121 Z2525 121),Z3446⟩,⟨⟨Z864,Z4128,Z864,Z864⟩,(R u100 Z1752 100),Z2748,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z4158,Z895,Z895⟩,(R (R u100 Z1869 100) u108 108),Z2778⟩,⟨⟨(R u7 Z343 7),Z3898,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1077,(R Z2138 u58 58),(R u121 Z2937 121)⟩,⟨⟨Z525,Z3978,Z525,Z525⟩,(R u121 Z1279 121),Z2381,(R u124 Z3308 124)⟩,⟨⟨(R u71 Z751 71),Z4056,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u63 Z1560 63),(R Z2593 u122 122),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u37 Z1909 37),Z2801⟩,⟨⟨(R u65 Z421 65),Z3921,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1148 7),(R Z2221 u108 108),(R u121 Z3039 121)⟩,⟨⟨(R Z569 u28 28),Z3997,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1366 u28 28),Z2448,Z3339⟩,⟨⟨Z777,Z4075,Z777,Z777⟩,(R Z1603 u127 127),Z2648,Z3574⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3827,(R u100 Z182 100),(R u100 Z182 100)⟩,Z956,(R u101 (R u71 Z1988 71) 101),Z2860⟩,⟨⟨Z458,Z3941,Z458,Z458⟩,Z1195,Z2330,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z637,Z4017,Z637,Z637⟩,(R u94 Z1527 94),(R Z2486 u108 108),Z3412⟩,⟨⟨Z811,Z4114,Z811,Z811⟩,(R u37 (R u1 Z1678 1) 37),(R u124 (R u100 Z2690 100) 124),Z3619⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3874,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1020 u92 92),(R u100 Z2056 100),Z2908⟩,⟨⟨Z483,Z3960,Z483,Z483⟩,Z1235,Z2351,(R u94 Z3199 94)⟩,⟨⟨(R u7 Z713 7),Z4036,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1543 94),Z2547,Z3458⟩,⟨⟨Z869,Z4134,Z869,Z869⟩,Z1758,Z2757,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,(R u101 Z1889 101),Z2784⟩,⟨⟨(R u71 Z366 71),Z3902,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1097 u30 30),(R Z2143 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z538,Z3983,Z538,Z538⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2404 u43 43),Z3318⟩,⟨⟨Z762,Z4060,Z762,Z762⟩,Z1565,Z2615,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,(R u37 Z1913 37),(R u63 Z2808 63)⟩,⟨⟨Z440,Z3925,Z440,Z440⟩,(R u71 Z1169 71),Z2276,(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨Z574,Z4002,Z574,Z574⟩,(R Z1390 u92 92),(R Z2459 u64 64),Z3359⟩,⟨⟨Z790,Z4086,Z790,Z790⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2674,Z3579⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3831,(R u100 Z186 100),(R u100 Z186 100)⟩,Z969,Z2011,Z2869⟩,⟨⟨Z467,Z3945,Z467,Z467⟩,Z1199,Z2336,(R u121 Z3137 121)⟩,⟨⟨Z653,Z4021,Z653,Z653⟩,(R u94 Z1531 94),(R u57 Z2493 57),Z3432⟩,⟨⟨(R u1 Z825 1),Z4118,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),Z3645⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,(R u57 Z1245 57),Z2361,(R u63 Z3227 63)⟩,⟨⟨(R u7 Z720 7),Z4041,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1547 94),(R Z2563 u58 58),Z3488⟩,⟨⟨Z876,(R Z4140 u43 43),Z876,Z876⟩,(R u100 Z1799 100),Z2764,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,Z4147,Z881,Z881⟩,(R u100 Z1854 100),Z2769⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1046 u5 5),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨Z496,Z3970,Z496,Z496⟩,(R u121 Z1265 121),Z2370,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4046,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,Z2580,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,(R u101 Z1898 101),Z2792⟩,⟨⟨Z387,Z3907,Z387,Z387⟩,Z1129,(R (R Z2167 u108 108) u122 122),Z2999⟩,⟨⟨Z547,Z3989,Z547,Z547⟩,(R u94 Z1331 94),Z2435,Z3324⟩,⟨⟨Z770,Z4068,Z770,Z770⟩,(R u63 Z1572 63),Z2641,Z3563⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,Z938,(R u101 Z1937 101),(R u63 Z2821 63)⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,Z1184,(R u37 Z2296 37),Z3105⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4008,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R Z1468 u30 30),Z2475,Z3384⟩,⟨⟨Z801,Z4092,Z801,Z801⟩,(R u94 Z1636 94),(R u124 Z2682 124),Z3610⟩⟩,⟨⟨⟨Z267,Z3839,Z267,Z267⟩,Z982,(R Z2033 u36 36),(R Z2883 u64 64)⟩,⟨⟨Z476,Z3951,Z476,Z476⟩,Z1205,Z2343,Z3158⟩,⟨⟨(R Z678 u30 30),Z4027,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1536 94),(R u121 Z2516 121),Z3439⟩,⟨⟨(R u65 Z853 65),Z4123,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1735 u36 36),Z2722,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z891,Z4153,Z891,Z891⟩,(R (R u100 Z1866 100) u108 108),Z2773⟩,⟨⟨(R u7 Z340 7),Z3895,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,Z2117,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z520,Z3974,Z520,Z520⟩,(R u121 Z1274 121),Z2374,(R u124 Z3302 124)⟩,⟨⟨(R u71 Z746 71),Z4052,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u63 Z1557 63),(R Z2589 u122 122),Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,Z912,(R u37 Z1906 37),Z2797⟩,⟨⟨(R u1 Z402 1),Z3914,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1139 7),(R Z2218 u108 108),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z559,Z3993,Z559,Z559⟩,(R Z1363 u28 28),Z2440,Z3333⟩,⟨⟨Z774,Z4072,Z774,Z774⟩,Z1585,Z2645,Z3569⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3824,(R Z164 u36 36),(R Z164 u36 36)⟩,Z948,(R u37 (R u7 Z1971 7) 37),(R Z2857 u127 127)⟩,⟨⟨Z455,Z3936,Z455,Z455⟩,Z1191,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨(R Z620 u5 5),Z4012,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1473,(R Z2483 u108 108),Z3390⟩,⟨⟨Z807,Z4096,Z807,Z807⟩,(R u37 (R u1 Z1666 1) 37),(R u124 (R u100 Z2687 100) 124),Z3616⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z994 u28 28),Z2051,Z2897⟩,⟨⟨Z480,Z3955,Z480,Z480⟩,Z1224,Z2347,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z705,Z4032,Z705,Z705⟩,(R u94 Z1540 94),(R u121 Z2529 121),Z3449⟩,⟨⟨Z865,Z4129,Z865,Z865⟩,(R u100 Z1753 100),Z2753,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z4160,Z897,Z897⟩,(R (R u100 Z1870 100) u108 108),Z2780⟩,⟨⟨(R u7 Z344 7),Z3899,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1080,(R Z2140 u58 58),(R u121 Z2938 121)⟩,⟨⟨Z526,Z3980,Z526,Z526⟩,(R u121 Z1280 121),Z2382,(R u124 Z3309 124)⟩,⟨⟨Z758,(R Z4057 u43 43),Z758,Z758⟩,(R u63 Z1562 63),Z2594,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,(R u37 Z1910 37),Z2805⟩,⟨⟨(R u65 Z424 65),Z3922,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),Z2222,(R u121 Z3040 121)⟩,⟨⟨(R Z570 u28 28),Z3999,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1367,Z2453,Z3341⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,Z1606,Z2651,Z3575⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3828,(R u100 Z183 100),(R u100 Z183 100)⟩,Z958,(R u101 (R u71 Z1997 71) 101),Z2862⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,Z1196,Z2332,(R u57 Z3123 57)⟩,⟨⟨Z641,Z4018,Z641,Z641⟩,(R u94 Z1528 94),(R Z2487 u108 108),Z3424⟩,⟨⟨(R u1 Z814 1),Z4115,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1692 65) 101),(R u124 Z2691 124),Z3620⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1021 u92 92),Z2057,Z2910⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,(R u57 Z1239 57),Z2353,(R u94 Z3200 94)⟩,⟨⟨(R u7 Z714 7),Z4037,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1544 94),Z2557,Z3469⟩,⟨⟨Z871,Z4135,Z871,Z871⟩,Z1763,Z2758,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,(R u101 Z1891 101),Z2786⟩,⟨⟨(R u71 Z367 71),Z3903,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1098 u30 30),Z2148,(R u121 Z2942 121)⟩,⟨⟨Z540,Z3984,Z540,Z540⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2412,Z3319⟩,⟨⟨Z764,Z4061,Z764,Z764⟩,(R u63 Z1566 63),Z2616,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,Z1931,(R u63 Z2811 63)⟩,⟨⟨Z443,Z3926,Z443,Z443⟩,(R u71 Z1172 71),(R u37 Z2278 37),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨(R Z594 u108 108),Z4003,(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1391 u92 92),(R Z2460 u64 64),Z3372⟩,⟨⟨Z791,(R Z4087 u43 43),Z791,Z791⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u124 Z2675 124),Z3589⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3832,(R u100 Z187 100),(R u100 Z187 100)⟩,Z970,Z2025,Z2872⟩,⟨⟨Z469,Z3946,Z469,Z469⟩,Z1200,Z2339,(R u121 Z3138 121)⟩,⟨⟨Z656,Z4023,Z656,Z656⟩,(R u94 Z1532 94),(R u57 Z2497 57),Z3433⟩,⟨⟨Z833,Z4119,Z833,Z833⟩,Z1712,(R u37 Z2706 37),Z3651⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3879,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1027,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨Z488,Z3965,Z488,Z488⟩,(R u57 Z1248 57),Z2362,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z722 7),(R Z4042 u43 43),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1548 94),(R Z2565 u58 58),Z3491⟩,⟨⟨Z877,(R Z4141 u43 43),Z877,Z877⟩,Z1817,Z2765,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4148,Z882,Z882⟩,(R u100 Z1860 100),Z2770⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,(R Z1049 u5 5),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z499,Z3971,Z499,Z499⟩,(R u121 Z1268 121),Z2371,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4048,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1554,Z2583,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,(R u101 Z1899 101),Z2793⟩,⟨⟨(R u1 Z389 1),Z3908,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),(R Z2168 u122 122),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z548,Z3990,Z548,Z548⟩,(R (R Z1338 u92 92) u122 122),Z2436,Z3325⟩,⟨⟨Z771,Z4069,Z771,Z771⟩,Z1574,Z2642,Z3564⟩⟩,⟨⟨⟨Z155,Z3821,Z155,Z155⟩,Z940,(R u101 Z1939 101),(R u63 Z2824 63)⟩,⟨⟨Z452,Z3931,Z452,Z452⟩,Z1186,Z2299,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z602,(R Z4009 u43 43),Z602,Z602⟩,(R Z1469 u30 30),Z2477,Z3385⟩,⟨⟨Z802,Z4093,Z802,Z802⟩,Z1642,(R u100 Z2683 100),Z3613⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3841,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z991 u28 28),(R Z2034 u36 36),(R Z2884 u64 64)⟩,⟨⟨Z477,(R Z3952 u43 43),Z477,Z477⟩,Z1209,Z2344,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u94 Z684 94),Z4028,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u94 Z1537 94),(R u121 Z2519 121),Z3443⟩,⟨⟨(R u65 Z856 65),Z4124,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u100 Z1749 100),(R u101 Z2729 101),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z4154,Z892,Z892⟩,(R u100 Z1867 100),Z2776⟩,⟨⟨(R u7 Z341 7),Z3896,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,Z2126,(R u121 Z2935 121)⟩,⟨⟨Z522,Z3975,Z522,Z522⟩,(R u121 Z1276 121),Z2378,(R u124 Z3303 124)⟩,⟨⟨(R u71 Z748 71),Z4054,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1558,(R Z2591 u122 122),Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,Z914,(R u37 Z1907 37),Z2798⟩,⟨⟨Z410,Z3918,Z410,Z410⟩,(R u7 Z1145 7),(R Z2219 u108 108),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z567 u28 28),Z3994,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1364 u28 28),Z2442,Z3335⟩,⟨⟨Z775,Z4073,Z775,Z775⟩,Z1590,Z2646,Z3570⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,Z952,(R u37 (R u7 Z1973 7) 37),(R Z2858 u127 127)⟩,⟨⟨Z456,Z3939,Z456,Z456⟩,Z1193,Z2325,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z621 u5 5),Z4013,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1475 94),(R Z2484 u108 108),Z3395⟩,⟨⟨Z808,Z4099,Z808,Z808⟩,(R u37 (R u1 Z1672 1) 37),(R u124 Z2688 124),Z3617⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,(R Z995 u28 28),(R u100 Z2054 100),Z2899⟩,⟨⟨Z481,Z3956,Z481,Z481⟩,Z1227,Z2348,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z707 7),Z4034,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1541 94),(R u121 Z2532 121),Z3452⟩,⟨⟨Z866,(R Z4132 u43 43),Z866,Z866⟩,(R u100 Z1754 100),Z2754,Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z899,Z4163,Z899,Z899⟩,(R u37 Z1875 37),Z2781⟩,⟨⟨Z360,Z3900,Z360,Z360⟩,Z1082,(R Z2141 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z529,Z3981,Z529,Z529⟩,Z1288,(R u63 Z2385 63),(R Z3314 u127 127)⟩,⟨⟨Z759,Z4058,Z759,Z759⟩,(R u63 Z1563 63),Z2601,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z921,(R u37 Z1911 37),Z2806⟩,⟨⟨(R u65 Z431 65),(R Z3923 u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1161 71),Z2236,(R u121 Z3041 121)⟩,⟨⟨(R Z571 u28 28),Z4000,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1388 u92 92),(R Z2456 u64 64),Z3351⟩,⟨⟨Z780,Z4082,Z780,Z780⟩,Z1614,Z2654,Z3577⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,Z964,(R u101 (R u71 Z1999 71) 101),Z2863⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,Z1197,Z2333,(R u57 Z3124 57)⟩,⟨⟨(R Z647 u69 69),Z4019,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1529 94),Z2488,Z3425⟩,⟨⟨(R u1 Z817 1),(R Z4116 u43 43),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1698 65) 101),(R u100 Z2692 100),Z3632⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u92 92),Z2061,Z2911⟩,⟨⟨Z485,Z3962,Z485,Z485⟩,(R u57 Z1242 57),Z2356,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z716 7),Z4039,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 Z1545 94),Z2560,Z3479⟩,⟨⟨Z873,Z4136,Z873,Z873⟩,Z1765,Z2760,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,Z904,(R u101 Z1892 101),Z2788⟩,⟨⟨(R u71 Z369 71),Z3904,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1102 u30 30),Z2152,(R u121 Z2943 121)⟩,⟨⟨Z541,Z3985,Z541,Z541⟩,(R (R Z1312 u28 28) u58 58),Z2415,Z3321⟩,⟨⟨Z765,Z4063,Z765,Z765⟩,(R u63 Z1568 63),Z2618,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z928,(R u101 Z1932 101),Z2813⟩,⟨⟨Z444,Z3927,Z444,Z444⟩,(R u71 Z1174 71),(R u37 Z2285 37),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4004,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R Z1392 u92 92),(R Z2461 u64 64),Z3373⟩,⟨⟨Z795,Z4089,Z795,Z795⟩,(R (R Z1630 u30 30) u64 64),(R u100 Z2676 100),Z3591⟩⟩,⟨⟨⟨Z188,Z3833,Z188,Z188⟩,Z971,Z2026,Z2875⟩,⟨⟨Z470,Z3947,Z470,Z470⟩,Z1201,Z2340,(R u121 Z3149 121)⟩,⟨⟨Z663,Z4024,Z663,Z663⟩,(R u94 Z1533 94),(R u57 Z2499 57),Z3434⟩,⟨⟨(R u65 Z840 65),Z4120,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1729,(R u37 Z2710 37),Z3661⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3880,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1028,(R Z2086 u43 43),(R u57 Z2922 57)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,(R u57 Z1250 57),Z2366,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z723 7),Z4043,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1549 94),(R Z2566 u58 58),Z3500⟩,⟨⟨Z878,(R Z4142 u43 43),Z878,Z878⟩,(R u100 Z1845 100),Z2766,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
