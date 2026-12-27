import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 117111747289221) (lf 61029808136231)) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 97318390292621) (lf 15906611405) (lf 139104127590605)) (node (node (lf 30238650343447) (lf 14362402902) (lf 30238650343447) (lf 30238650343447)) (lf 303125) (lf 999917878962077846) (lf 2072825)) (node (node (lf 121506572181645) (lf 105565330604086) (lf 121506572181645) (lf 121506572181645)) (lf 69823216705583) (lf 53332690034719) (lf 141303956119745))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199971) (lf 16107823216) (lf 30239724199971) (lf 30239724199971)) (lf 1646665) (lf 62129454243913)) (node (node (lf 5436088337) (lf 3506539) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 62128917192777) (lf 69826438324271)) (node (node (lf 118209782210711) (lf 94568200896536) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 136904298930377) (lf 8389615723)) (node (node (lf 10805829787) (lf 12482895930) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 140202699579551) (lf 3449251))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 15637733541) (lf 125358687682646) (lf 15637733541) (lf 15637733541)) (lf 128107668971721) (lf 16175145161)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 8855446076609906966728) (lf 1974385)) (node (node (lf 119307817394313) (lf 139648178307096) (lf 119307817394313) (lf 119307817394313)) (lf 12752216234) (lf 14967070875) (lf 1720444884832075870)) (node (node (lf 18143888220177) (lf 116561118134336) (lf 18143888220177) (lf 18143888220177)) (lf 141300197744817) (lf 141302345474257) (lf 3211543))) (node (node (node (lf 10268844169) (lf 3408215) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 139653278580836) (lf 58827831877675) (lf 58827831877675)) (lf 1925315) (lf 68727060930661)) (node (node (lf 5704425477) (lf 3506559) (lf 5704425477) (lf 5704425477)) (lf 132504104607917) (lf 12544200348022960848916) (lf 132507192074417)) (node (node (lf 120407194837147) (lf 139648446742556) (lf 120407194837147) (lf 120407194837147)) (lf 1024065) (lf 123709890977949) (lf 141304359002337)) (node (node (lf 106113677893785) (lf 15302418532) (lf 106113677893785) (lf 106113677893785)) (lf 1630403) (lf 57731139264581) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 6778298403) (lf 138551887888456) (lf 6778298403) (lf 6778298403)) (lf 7822338331541218279556) (lf 13208364209916567142438)) (node (node (lf 1433745) (lf 3424613) (lf 1433745) (lf 1433745)) (lf 130304007577741) (lf 663631) (lf 9298240007368016167116)) (node (node (lf 84022336846697872777953286) (lf 15301927012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973036711974) (lf 119311441764505) (lf 2072789)) (node (node (lf 990879889489084556) (lf 116560447045686) (lf 990879889489084556) (lf 990879889489084556)) (lf 96111964126363120197550110) (lf 69825364451415) (lf 9482770504547611443392))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 16913129596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 57729796874249) (lf 132506789404873)) (node (node (lf 14026940557) (lf 3342703) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 101553310987325458780586000) (lf 132507192090855)) (node (node (lf 1253401) (lf 10201096216) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 9150593986187843240136) (lf 8523833403)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 53332690051153) (lf 3211529))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 138552827412566) (lf 12416491657) (lf 12416491657)) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 5839167571) (lf 62129856913457)) (node (node (lf 7969822190145161576596) (lf 105563585773596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466155389082) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 53328528744465) (lf 126456722931776) (lf 53328528744465) (lf 53328528744465)) (lf 141300197630113) (lf 9445746397716005191888) (lf 3375385))) (node (node (node (lf 7379382255801213173892) (lf 3539287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 139653412798566) (lf 129204361732267) (lf 129204361732267)) (lf 5436448837) (lf 68727060930605)) (node (node (lf 86321931657349) (lf 10470088732) (lf 86321931657349) (lf 86321931657349)) (lf 16174686353) (lf 1540282755446358086) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 109962706092076) (lf 120409073901723) (lf 120409073901723)) (lf 1024045) (lf 123709890928797) (lf 141304358969537)) (node (node (lf 123708011454621) (lf 16107724912) (lf 123708011454621) (lf 123708011454621)) (lf 55531042054213) (lf 59930430971973) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 14362001487) (lf 11611185315) (lf 11611185315)) (lf 56630687899719) (lf 130857454854310)) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (lf 1062946280693907596) (lf 1712335) (lf 1957999)) (node (node (lf 100615582834835) (lf 16107233392) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 136903762043081) (lf 17249018073)) (node (node (lf 4228128799) (lf 131953610063926) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3260743) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 123159530176596) (lf 12282355879) (lf 12282355879)) (lf 12101532530700077023240) (lf 15638257865)) (node (node (lf 11879587985) (lf 3457393) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 114912724066449) (lf 132507192058031)) (node (node (lf 1261021641035644936) (lf 13892780056) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953526425) (lf 9150593986187708924056) (lf 1711436586065690716)) (node (node (lf 14966579351) (lf 16644522042) (lf 14966579351) (lf 14966579351)) (lf 9371810785588483047582) (lf 1585320401457348688) (lf 3211535))) (node (node (node (lf 9739988966106397196292) (lf 3277139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 131956428636256) (lf 828759099600830600) (lf 828759099600830600)) (lf 12175328519692063703106) (lf 15906726059)) (node (node (lf 46731190509587) (lf 3473789) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 5839151123) (lf 13577312605488510992464)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (lf 8389140539) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 87046201075363972919820304) (lf 139650862661696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1153027620231053472) (lf 9445746397715736690848) (lf 3490073))) (node (node (node (lf 95118293082253) (lf 3211615) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 16913465468) (lf 102816082649251) (lf 102816082649251)) (lf 7315497029) (lf 139104396091627)) (node (node (lf 954848893111279762) (lf 12482723847) (lf 954848893111279762) (lf 954848893111279762)) (lf 483379) (lf 122610110881991) (lf 9445818463007429755056)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 121510330736797) (lf 141304224751857)) (node (node (lf 123708011454609) (lf 16913031292) (lf 123708011454609) (lf 123708011454609)) (lf 55531042021381) (lf 13134568226422340206660) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 15302516836) (lf 15369281669) (lf 15369281669)) (lf 127008023060679) (lf 130857387475110)) (node (node (lf 2214731785) (lf 3506535) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 1712209) (lf 62129856897071)) (node (node (lf 118209782161559) (lf 16912539772) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 123709622493337) (lf 16711884985)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 140200686117047) (lf 140202833862815) (lf 3293443))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 16644735060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912455614601) (lf 16712016101)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 132506252353737) (lf 8855513644349823500462)) (node (node (lf 119307280507029) (lf 126454038577176) (lf 119307280507029) (lf 119307280507029)) (lf 1116998273120780440) (lf 6376087579) (lf 140754468831452)) (node (node (lf 53328528793629) (lf 13087801408) (lf 53328528793629) (lf 53328528793629)) (lf 4362477601) (lf 1585320401323032608) (lf 3326223))) (node (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044936280432230536) (lf 126459138850916) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1925325) (lf 62129722712165)) (node (node (lf 1677893637) (lf 3383707) (lf 1677893637) (lf 1677893637)) (lf 12953460909) (lf 51132995510293) (lf 13577312604388730732592)) (node (node (lf 10404368998033204142098) (lf 126454307012636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959791645) (lf 68725718556749) (lf 1153061708313116862)) (node (node (lf 106113677910169) (lf 14362894422) (lf 106113677910169) (lf 106113677910169)) (lf 581699) (lf 6778806307) (lf 3522847))) (node (node (node (lf 918820095555379332) (lf 3375457) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064422562) (lf 15906513101) (lf 132507057823917)) (node (node (lf 1237015) (lf 13422878792) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 122060287959238) (lf 811091)) (node (node (lf 86322065875085) (lf 16644407340) (lf 86322065875085) (lf 86322065875085)) (lf 69823350956087) (lf 8265136760400524181660) (lf 141304224686273)) (node (node (lf 2617548835) (lf 13893173320) (lf 2617548835) (lf 2617548835)) (lf 112713432342661) (lf 13134568226422339960868) (lf 3375413))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 126457259802696) (lf 11476983971) (lf 11476983971)) (lf 125907840311429) (lf 13208364209916567371846)) (node (node (lf 9961593105864873607174) (lf 3539297) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577771) (lf 14832738445) (lf 139104127590573)) (node (node (lf 47832447000599) (lf 15033171975) (lf 47832447000599) (lf 47832447000599)) (lf 169328146415636) (lf 122060220711062) (lf 2040037)) (node (node (lf 720662262378037388) (lf 13087719478) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705567) (lf 69825498701911) (lf 141303419248833))) (node (node (node (lf 9463472261) (lf 3506497) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 2031695) (lf 56628540137507) (lf 56628540137507)) (lf 44535120453701) (lf 62129454227529)) (node (node (lf 5436219409) (lf 3211631) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 53331750363153) (lf 69826438291503)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 123709622395033) (lf 8389615707)) (node (node (lf 10805829783) (lf 13893058618) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3514795))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 126458199326806) (lf 12416589991) (lf 12416589991)) (lf 119311039013001) (lf 16712016073)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 8265082710607389065360) (lf 62129856946257)) (node (node (lf 119309428072601) (lf 94568469331996) (lf 119309428072601) (lf 119309428072601)) (lf 12752216218) (lf 122060556427418) (lf 1720444884832075838)) (node (node (lf 53328528777241) (lf 117660629778496) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744801) (lf 123709890896033) (lf 3227927))) (node (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994520702001000833058) (lf 131956831289446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1925339) (lf 62129722662989)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 1531274456545656852) (lf 132507057660081)) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (lf 4362444829) (lf 121510733455517) (lf 141304359002305)) (node (node (lf 123705863938201) (lf 15435874371) (lf 123705863938201) (lf 123705863938201)) (lf 1613893) (lf 59930162520133) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 6778363941) (lf 139651399532616) (lf 6778363941) (lf 6778363941)) (lf 8412670170696942895236) (lf 13208364209366475784230)) (node (node (lf 1695889) (lf 3457381) (lf 1695889) (lf 1695889)) (lf 792728653582860428) (lf 647239) (lf 8855504637150434525356)) (node (node (lf 84023517438318590189256710) (lf 15435874311) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973036711958) (lf 123709622509769) (lf 1876181)) (node (node (lf 990878240020267148) (lf 117659958689846) (lf 990878240020267148) (lf 990878240020267148)) (lf 96114251527134608856825886) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 17046683727) (lf 11745419427) (lf 11745419427)) (lf 12101532530700077023300) (lf 16175145191)) (node (node (lf 10805715081) (lf 3375473) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 101553901283135817486237712) (lf 140203907735787)) (node (node (lf 18143619768341) (lf 13087473688) (lf 18143619768341) (lf 18143619768341)) (lf 12416639129) (lf 8265118743802991411352) (lf 8255266875)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 53332690051105) (lf 3293449))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 139652339056726) (lf 15637880997) (lf 15637880997)) (lf 8560262138234951729288) (lf 7449960547)) (node (node (lf 1677893651) (lf 3391869) (lf 1677893651) (lf 1677893651)) (lf 11216124826914795126800) (lf 6107603027) (lf 62129856716849)) (node (node (lf 7969822186296669536392) (lf 13087506460) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 532539) (lf 53332555816989) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 131954281152576) (lf 53330676293657) (lf 53330676293657)) (lf 869299194036617376) (lf 8302034753247350751392) (lf 3408153))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 16644964464) (lf 102815948431523) (lf 102815948431523)) (lf 6241787981) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 11543085063) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 1540282755446358038) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 13892943916) (lf 120409073868947) (lf 120409073868947)) (lf 1024029) (lf 139103322218701) (lf 141304358904033)) (node (node (lf 106113677861009) (lf 2031683) (lf 106113677861009) (lf 106113677861009)) (lf 46734143692805) (lf 59930430971941) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 14362992726) (lf 15369281699) (lf 15369281699)) (lf 98530627489893313900199942) (lf 1071984270166769830)) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (lf 1062944631225090188) (lf 1695943) (lf 62129856929895)) (node (node (lf 118207768879251) (lf 2031623) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 119311441666201) (lf 17249018041)) (node (node (lf 6375612447) (lf 16644489270) (lf 6375612447) (lf 6375612447)) (lf 140200686117051) (lf 123710025195679) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 125358553464916) (lf 15503581351) (lf 15503581351)) (lf 12101532530700077006856) (lf 136905372803301)) (node (node (lf 14027071633) (lf 3482023) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 1261025489527685128) (lf 116558433779736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711688377) (lf 1794139) (lf 17249050861)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 9371806279240076607646) (lf 12986944728738600452128) (lf 3244303))) (node (node (node (lf 9740205138888510980100) (lf 3375445) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432230564) (lf 16644833376) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1695949) (lf 16040943787)) (node (node (lf 5704425491) (lf 3506557) (lf 5704425491) (lf 5704425491)) (lf 12953460911) (lf 102157552558725185994768402) (lf 13577312605488510992432)) (node (node (lf 32437539397651) (lf 117658213859356) (lf 32437539397651) (lf 32437539397651)) (lf 483373) (lf 68725987057749) (lf 140754603065566)) (node (node (lf 88521357631641) (lf 13423370312) (lf 88521357631641) (lf 88521357631641)) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 3522841))) (node (node (node (lf 112711552868493) (lf 3277151) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 17047683198) (lf 129205167055019) (lf 129205167055019)) (lf 7315628109) (lf 132507057873069)) (node (node (lf 954846693886673028) (lf 12483354682) (lf 954846693886673028) (lf 954846693886673028)) (lf 417827) (lf 122610110881943) (lf 1007715)) (node (node (lf 88521223397525) (lf 125355869110316) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956091) (lf 139103053717661) (lf 141304224751841)) (node (node (lf 8264866511433774596240) (lf 17046683715) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 97926090784102505085681668) (lf 13134568226422340206628) (lf 3244337)))) (node (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 15435874383) (lf 125905692565637) (lf 125905692565637)) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 3288473609) (lf 3539303) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 100615985488019) (lf 17046683655) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168998) (lf 136903762026697) (lf 141303956185305)) (node (node (lf 6375596055) (lf 12482797626) (lf 6375596055) (lf 6375596055)) (lf 140200686117039) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 138552693194836) (lf 11879637157) (lf 11879637157)) (lf 119310502125705) (lf 15638241481)) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 123709085524113) (lf 9372026984762365821102)) (node (node (lf 88520954929289) (lf 131951596797976) (lf 88520954929289) (lf 88520954929289)) (lf 1531963) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 35736342749209) (lf 109964048269376) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047604256) (lf 123710025212121) (lf 3358995))) (node (node (node (lf 10268778629) (lf 3490133) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432214152) (lf 131956697071716) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1794255) (lf 68727060930667)) (node (node (lf 46730922074117) (lf 3408255) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 1531274456545771588) (lf 132507192107241)) (node (node (lf 10404369013426501156891) (lf 131951865233436) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389091373) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 123705863954585) (lf 15033172035) (lf 123705863954585) (lf 123705863954585)) (lf 680003) (lf 7181492323) (lf 3178785))) (node (node (node (lf 918828891648401540) (lf 3408225) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 14832738501) (lf 139104396091597)) (node (node (lf 17044108140563) (lf 1105999) (lf 17044108140563) (lf 17044108140563)) (lf 3959840803) (lf 999917878962077846) (lf 811059)) (node (node (lf 121506572230805) (lf 138550008840236) (lf 121506572230805) (lf 121506572230805)) (lf 69823350956079) (lf 1826911) (lf 141304224555201)) (node (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (lf 125908377215173) (lf 1062977070777794724) (lf 3391797))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 93469629776035) (lf 131954818023496) (lf 93469629776035) (lf 93469629776035)) (lf 125908377182341) (lf 13208364209916567371814)) (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 15906480269) (lf 130307497500845)) (node (node (lf 47832446984211) (lf 15033491552) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 119311441764553) (lf 2040021)) (node (node (lf 8117288054694580748428) (lf 109963377180726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216672815) (lf 53332690001951) (lf 9482770506747171700960))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 2031823) (lf 56628540203047) (lf 56628540203047)) (lf 40136939708425) (lf 15638257893)) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 62127843385361) (lf 110620845065368920025317422)) (node (node (lf 7895918115861830975622) (lf 102264782405656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953526455) (lf 136904298930329) (lf 8523833451)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 9371954918371161129118) (lf 3547567))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 15637815463) (lf 131955757547606) (lf 15637815463) (lf 15637815463)) (lf 8560262142083443769540) (lf 9150666052579048063176)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 6789122479188201341064) (lf 100066027552796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466155389082) (lf 1810525) (lf 1720444884831944766)) (node (node (lf 53328528777233) (lf 123158187999296) (lf 53328528777233) (lf 53328528777233)) (lf 106115288670369) (lf 123709622460577) (lf 3277079))) (node (node (node (lf 13490069641) (lf 3473751) (lf 13490069641) (lf 13490069641)) (node (lf 10994736874783114616866) (lf 16644882534) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1053962173398220994) (lf 62129722662957)) (node (node (lf 117108257235091) (lf 10201653272) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 14564368533) (lf 141303419117745)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (lf 8389140525) (lf 139103053766813) (lf 141304358969585)) (node (node (lf 106113677893777) (lf 15436636262) (lf 106113677893777) (lf 106113677893777)) (lf 46734412161093) (lf 59930162520101) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 6778298373) (lf 14227767375) (lf 6778298373) (lf 6778298373)) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 1302663) (lf 3506533) (lf 1302663) (lf 1302663)) (lf 1062946280693907620) (lf 778319) (lf 9298240007368015970476)) (node (node (lf 84023517546408279781031942) (lf 15436144742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396146124410372118) (lf 136904298930391) (lf 138555109966036)) (node (node (lf 990879889489035404) (lf 123157516910646) (lf 990879889489035404) (lf 990879889489035404)) (lf 106115691405495) (lf 105785658223678075989245982) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 17047347326) (lf 12282290339) (lf 12282290339)) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 11879456905) (lf 3408241) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 101553901350691461298487312) (lf 132507192090799)) (node (node (lf 10330320810210796666888) (lf 109961363914776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711622839) (lf 9150593986187843240088) (lf 2072701)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 7084410014100092207262) (lf 53332689952801) (lf 3326217))) (node (node (node (lf 40133852209157) (lf 3342673) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589961) (lf 125359358771296) (lf 12416589961) (lf 12416589961)) (lf 8560262142083443769480) (lf 109412288176133265261609002)) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 5704933395) (lf 62129722499121)) (node (node (lf 7969822190145161576584) (lf 109961632350236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362559533) (lf 68725718605909) (lf 141304358887615)) (node (node (lf 53330676293649) (lf 16644571200) (lf 53330676293649) (lf 53330676293649)) (lf 1153027620231119024) (lf 9445746397716005191840) (lf 3424537))) (node (node (node (lf 86321394720901) (lf 3178845) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204227498147) (lf 138554572243056) (lf 129204227498147) (lf 129204227498147)) (lf 7315529805) (lf 68726792429613)) (node (node (lf 117108257235077) (lf 12214255623) (lf 117108257235077) (lf 117108257235077)) (lf 8855301943827497320592) (lf 1540278906820018198) (lf 9445818464107209818288)) (node (node (lf 981871590655615122) (lf 116559775957036) (lf 981871590655615122) (lf 981871590655615122)) (lf 8388976669) (lf 123709890863261) (lf 141304358904001)) (node (node (lf 123705863905425) (lf 2031811) (lf 123705863905425) (lf 123705863905425)) (lf 55530236715013) (lf 57731139018789) (lf 3522861)))) (node (node (node (node (lf 1597603) (lf 3326269) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 15034081376) (lf 11611185285) (lf 11611185285)) (lf 98531217785703672605851654) (lf 127558852591782)) (node (node (lf 927837191354318982) (lf 3424615) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062946280693858444) (lf 1827023) (lf 69826572574827)) (node (node (lf 100615985504407) (lf 2031751) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 136903762043033) (lf 16712016089)) (node (node (lf 2080595991) (lf 138550679928886) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 140202833862871) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 126458065109076) (lf 15503646887) (lf 15503646887)) (lf 119310502125765) (lf 16175145189)) (node (node (lf 14027202705) (lf 3539313) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 1261025489527668744) (lf 117657945423896) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136902151184537) (lf 6376104027) (lf 17249050845)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 1585320401457348640) (lf 3260687))) (node (node (node (lf 84122371432581) (lf 3391829) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881714614408) (lf 138553498501216) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1679555) (lf 130857723322538)) (node (node (lf 1946361877) (lf 3539325) (lf 1946361877) (lf 1946361877)) (lf 16174686383) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 50031738724379) (lf 123155772080156) (lf 50031738724379) (lf 50031738724379)) (lf 483357) (lf 53332555767837) (lf 140754603065534)) (node (node (lf 106113677910173) (lf 14227767363) (lf 106113677910173) (lf 106113677910173)) (lf 1153027619828400288) (lf 6913040483) (lf 3244315))) (node (node (node (lf 95118293049477) (lf 3318163) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 139654889193596) (lf 129205167022243) (lf 129205167022243)) (lf 14027432133) (lf 130307900350637)) (node (node (lf 954848892909928580) (lf 12885426183) (lf 954848892909928580) (lf 954848892909928580)) (lf 417811) (lf 119311441649815) (lf 1007699)) (node (node (lf 88521223397517) (lf 126455380754476) (lf 88521223397517) (lf 88521223397517)) (lf 35738356211759) (lf 139103053652125) (lf 141304224751809)) (node (node (lf 8265006124671624773776) (lf 17047249022) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 97926681079912863791333380) (lf 13134550210374361710628) (lf 3309873)))) (node (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 15436734566) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8486430125394151096454) (lf 62129454243941)) (node (node (lf 5435957257) (lf 3359083) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 62128917192781) (lf 69826438324327)) (node (node (lf 118208171532435) (lf 17046757502) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168982) (lf 119311307448473) (lf 1153058409375531192)) (node (node (lf 6375858207) (lf 13087752250) (lf 6375858207) (lf 6375858207)) (lf 140200686117023) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 139652204838996) (lf 12416508069) (lf 12416508069)) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 132505178546321) (lf 9372026984762097385646)) (node (node (lf 119307817394327) (lf 16644243480) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124557991190806554) (lf 14967087323) (lf 69827243663423)) (node (node (lf 53328528793625) (lf 12885549120) (lf 53328528793625) (lf 53328528793625)) (lf 106115691389089) (lf 141302345490641) (lf 3391763))) (node (node (node (lf 110511187370117) (lf 3539285) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 16644866148) (lf 1400875) (lf 1400875)) (lf 1925327) (lf 68726792478821)) (node (node (lf 5704458261) (lf 3441023) (lf 5704458261) (lf 5704458261)) (lf 16174686381) (lf 1531274456545771540) (lf 132507192107217)) (node (node (lf 87421711769747) (lf 16644276252) (lf 87421711769747) (lf 87421711769747)) (lf 532525) (lf 105181121531399715726917660) (lf 141304359002361)) (node (node (lf 123708011454623) (lf 15033983072) (lf 123708011454623) (lf 123708011454623)) (lf 811075) (lf 6913024035) (lf 3457315))) (node (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (lf 90673421184014633310388236) (lf 15906480325) (lf 139104396091565)) (node (node (lf 30238247673875) (lf 14227767303) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 122060287959190) (lf 679987)) (node (node (lf 121506572230797) (lf 139649520484396) (lf 121506572230797) (lf 121506572230797)) (lf 69823350956063) (lf 53332690034775) (lf 141303956250849)) (node (node (lf 87650737709102135901454371) (lf 117661166649416) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 117111478853765) (lf 1892455) (lf 3424565))))) (node (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 16644636744) (lf 1351717) (lf 1351717)) (lf 8412670172896167502018) (lf 13208337187768711561254)) (node (node (lf 1302673) (lf 3391845) (lf 1302673) (lf 1302673)) (lf 130303739125901) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 47832447049751) (lf 15301640199) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 136903762043093) (lf 2072805)) (node (node (lf 990879889489084564) (lf 13893025846) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823216672799) (lf 69825498701855) (lf 9482770506746634698944))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 16912449615) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535120437257) (lf 136905372803303)) (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 62128917192721) (lf 110621361578709332567638062)) (node (node (lf 7896026205551422750854) (lf 105563317338136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 136903761928345) (lf 8523833435)) (node (node (lf 14966595743) (lf 117660227125306) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 1843297) (lf 3178761))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 12416508041) (lf 16644751446) (lf 12416508041) (lf 12416508041)) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 84672462880915) (lf 3219847) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446929) (lf 8855446076609906966672) (lf 62129856913489)) (node (node (lf 7969714099905612644488) (lf 102265050841116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550750362) (lf 53332555817045) (lf 1720444884026638398)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (lf 141300197695649) (lf 141302345375905) (lf 3326231))) (node (node (node (lf 13490135177) (lf 3490135) (lf 13490135177) (lf 13490135177)) (node (lf 102816082665643) (lf 138553901154406) (lf 102816082665643) (lf 102816082665643)) (lf 1679437) (lf 68727060930637)) (node (node (lf 117108525670547) (lf 10469212167) (lf 117108525670547) (lf 117108525670547)) (lf 16174817457) (lf 1761367) (lf 9445818464107210014928)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (lf 368669) (lf 139103322218709) (lf 141304358969569)) (node (node (lf 123705863938193) (lf 16107044931) (lf 123705863938193) (lf 123705863938193)) (lf 55530505183301) (lf 55531981545509) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 14228774996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1630279) (lf 130857454854342)) (node (node (lf 1433735) (lf 3539301) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 87421443301523) (lf 16107044871) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 123709622509721) (lf 17249018089)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 117661971955796) (lf 15503515811) (lf 15503515811)) (lf 12101532526851584983048) (lf 16712016103)) (node (node (lf 14026940553) (lf 3441009) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 1261025489527685140) (lf 10201194520) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297241) (lf 9150562459341049888920) (lf 8389615725)) (node (node (lf 12819095703) (lf 131953878499386) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751483038) (lf 53332555735073) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880969) (lf 126458870415456) (lf 15637880969) (lf 15637880969)) (lf 8560262142083443753096) (lf 16040960235)) (node (node (lf 1946329107) (lf 3441021) (lf 1946329107) (lf 1946329107)) (lf 106114751783085) (lf 6107619411) (lf 62129454063665)) (node (node (lf 7969822190145161560200) (lf 13892812828) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362559517) (lf 51133398294557) (lf 141304358756543)) (node (node (lf 87045020344130017658339344) (lf 138551351017536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1153027620231119008) (lf 9445746397716005126304) (lf 3473689))) (node (node (node (lf 95117487743109) (lf 3277149) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167038635) (lf 139654083887216) (lf 129205167038635) (lf 129205167038635)) (lf 6241755205) (lf 59930162339885)) (node (node (lf 117108525670533) (lf 12214919222) (lf 117108525670533) (lf 117108525670533)) (lf 450611) (lf 1540282755446259734) (lf 9445818464106941382832)) (node (node (lf 981886983952621714) (lf 117659287601196) (lf 981886983952621714) (lf 981886983952621714)) (lf 11658900736126495326236) (lf 139103322218653) (lf 141304358772929)) (node (node (lf 123708011454617) (lf 16912449603) (lf 123708011454617) (lf 123708011454617)) (lf 55531042086981) (lf 59930162274341) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3277119) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369347237) (lf 15301640271) (lf 15369347237) (lf 15369347237)) (lf 98531217821735768159698950) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 1958095) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 136904298930389) (lf 16712016057)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 106115691372703) (lf 123710025162911) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 131955623329876) (lf 127005875364007) (lf 127005875364007)) (lf 119311039013063) (lf 136904835899593)) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 132505178579089) (lf 140203773452463)) (node (node (lf 84122774184073) (lf 125354526933016) (lf 84122774184073) (lf 84122774184073)) (lf 16711622809) (lf 6241869907) (lf 16980484317)) (node (node (lf 18144022470681) (lf 12885450816) (lf 18144022470681) (lf 18144022470681)) (lf 4362592289) (lf 1585320401457250336) (lf 3293455))) (node (node (node (lf 9731907717) (lf 3424597) (lf 9731907717) (lf 9731907717)) (node (lf 1044936279761125512) (lf 139653010145376) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1794253) (lf 1941613)) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 51132995625029) (lf 13577312605488242360368)) (node (node (lf 10404224882845128286226) (lf 125354795368476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1024059) (lf 68725987057741) (lf 140754602934462)) (node (node (lf 123705863954589) (lf 14228676692) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 7181475939) (lf 3277083))) (node (node (node (lf 112711552966797) (lf 3342687) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 14832771277) (lf 139104127639725)) (node (node (lf 954848893111279748) (lf 12886007872) (lf 954848893111279748) (lf 954848893111279748)) (lf 3959873587) (lf 122609976533143) (lf 1007667)) (node (node (lf 121506840682651) (lf 131952938975276) (lf 121506840682651) (lf 121506840682651)) (lf 35738356211743) (lf 9298167940976811344076) (lf 141304224686305)) (node (node (lf 1335331) (lf 13422420040) (lf 1335331) (lf 1335331)) (lf 125907840344261) (lf 13134568224772871192612) (lf 3326257)))) (node (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 16107044943) (lf 1368103) (lf 1368103)) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 3288604689) (lf 3441003) (lf 3288604689) (lf 3288604689)) (lf 4228243499) (lf 53331750395921) (lf 61030076833839)) (node (node (lf 118209782145171) (lf 85772107743256) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 136903762026649) (lf 8523849851)) (node (node (lf 86441664369572614550798358) (lf 109963645616186) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911309487) (lf 140202699612319) (lf 3416479))) (node (node (node (lf 319495) (lf 3539273) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 123159664394326) (lf 11208532105) (lf 11208532105)) (lf 128107668906181) (lf 16712081641)) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688749) (lf 132506252353681) (lf 9372022478413690945710)) (node (node (lf 119307280507017) (lf 138548666662936) (lf 119307280507017) (lf 119307280507017)) (lf 105015911211163) (lf 14832853147) (lf 69826438225983)) (node (node (lf 53330676293663) (lf 13893107776) (lf 53330676293663) (lf 53330676293663)) (lf 141300197744825) (lf 123709890961617) (lf 3522835))) (node (node (node (lf 13490004101) (lf 3359063) (lf 13490004101) (lf 13490004101)) (node (lf 58826892337187) (lf 138553766936676) (lf 58826892337187) (lf 58826892337187)) (lf 1794243) (lf 59930565189677)) (node (node (lf 5704491029) (lf 3473791) (lf 5704491029) (lf 5704491029)) (lf 106114751766673) (lf 1531270608053633044) (lf 141303419363561)) (node (node (lf 102815008792731) (lf 138548935098396) (lf 102815008792731) (lf 102815008792731)) (lf 532509) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 88521223381137) (lf 15301640259) (lf 88521223381137) (lf 88521223381137)) (lf 1614019) (lf 1876069) (lf 3178789))) (node (node (node (lf 385041) (lf 3490145) (lf 385041) (lf 385041)) (lf 97318390292645) (lf 13758931085) (lf 132507057627309)) (node (node (lf 47830433718291) (lf 14228185172) (lf 47830433718291) (lf 47830433718291)) (lf 417829) (lf 118761685827734) (lf 1666398938913718322)) (node (node (lf 121506840682637) (lf 102266795671606) (lf 121506840682637) (lf 121506840682637)) (lf 69823216705591) (lf 69825498701915) (lf 141303956250817)) (node (node (lf 11208532131) (lf 123158724870216) (lf 11208532131) (lf 11208532131)) (lf 125907571875973) (lf 61029808365639) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x962622c71f0e8931060388c4098872dfc5c68c4183be063261fc8c50f16000a61ec299061130ee14c86d298732d5c4934c37836a16e261ac06704b130ce07c84ec9863149c3218067089d30be357860e90c710ac274885f10691e863d08862962b0c9458a4c2d85b20f32615c50d09f930a63808a74984f1c0c5304c258e3a1c043c34c238c7e1dc438e4c2186c22742424c84908a12afe194831c8ff703742a98135157e1fea60fc70114e53076177830c9837128c2184c1989fa10ec2814c15982a08c418f4c1784620c6a60ac095034a0c72609c4c907d2137c58c85f09823149c3218c0f80ce112a606c5db0bba2a2a605c55309b9302631e85210e39301e20c860e980b1bd426e4c03820203f45494aa7843e0c7a42ac3e9154d1fee3fd885518030c0c37e84dc97ff15ec2814bfd82060c2a5fdc4110c0d2fe616f82cf01292a0e1648a830105222e44585f097db070c2dc4b2d8e62222e596888a8fa721f45f647cd91861f323d2c7a50fa51ec63d8808297ef10445fac5d50c052fce1b883d282df06b40b74bf18d0e2f225f7c23506351dce3b98a5697db12842dc4beb823e0c7a422c84508a12c065808bd697d32afc42a4aa78baa17c245bc5d50992137c553885311b222da5f3c11909fd2f962d5812e97c70fa431185f897c3072c0974bc7818a2f1a5efc0df17b12f763218a0a96072c0c2fa4bdb87d22c1a5ecc55517af0fa42714bd5840e0c0a5e9c0dd09bd2f4608c8bcf86560c725e6c2e70de12f2e09d8250908f08b418d479788a21e5c4234bc980ee0a525e3c1a902dd1f4644087d0978b09bc1494ab983b62ae25e1c119063d217e46c885e97830e341a14bad83d60b945d648178f6a229440b4bbf8c72086412b4bbd834e2eee05880949773045c27e4bb7822a02525dac2d501292ece1178614976319043784baf85d60b5c04a4bad86620f4a5d5c4bd0129210605882ad01291e363c6884108a12ea634b85830e8d2e9e463878e974b129c36c4ba3883e18c420d4ba18c9e1aec15c82b306812e7e04d809907752e760fc82269737192432585f0973306b42a085a4972f13242754b95885e02742154b938dfa137a5c8c5d50c092e3e37b8744971b01c45bf4b8b8d660b543774b89856e0ab412c4b87919e215e46188568b8f068c2e34b8585b22d9a5c1c37f06152e06166825096ff2dbc04a8b7d82be0e841a14b6f84ce2dba5bdc2d307962de615a825896ef1a5c3684b758832140a5b9c163018d2dc6421845096df0e7c1a0479f8f3e215426f4b6d92fe0d4c4b14b6b874a0e9c04a4b698b2a1d5a5b3c21104a12d96135834696c70ec41a14b6184e20d0258dc38f16352d7e2c1874496bb068459dc343068e069459d4b5b87460c725acc231073e0c625abc3370c862cf25aac35d069625925a9c39b073a02525a8c25903fe096a573c5530b7122465738890969f0e3418e4b498a3e2d225a6cabd09bd2d2e1b0893e969303ac0a54b4785aa09625a2c35d06c225ea5a1c2dd1683085c12d4b3f86e20d0a59ec5270e392cee15880949673084c12b4b3785ba096a59ac23504ad2cce3578754906322944184b31883213fa597ca990c0d171e2e381f4965b22cc4684b2b87aa06941e64b29845a0c7a593c701139d2c961778302964707bc292814c96430e643aa4b1f802e2c761ef83e108952c6e1c880949633222c4598858962b08c458a4b178556069404a4b15872a0c62589c23301292c461698094961f22b4443c8cd110d2c3612d825903fe0872585c44d089611d42064b098aaa2c023d0c7a110f92c1e26484de960b106430a4b038df2137a580c5b915bb2b7442a4aff95fe0b6416e89ca95ff259c173897695fb1474072814a8fcf231c3f349d793ae005a57dc4b908992be619b833113992bde47f8a0f012922264618888933b2674479801695eb271c0f78a4c95e71e8442b84e295e30b9c12c4aef946228f43b38a3895db149c2898a4695d71d04574c8d710f12b9e46c88aa95cb0dfc3a24ae3825e201640288d90f912b8604184510f62231c4214adf86360c7c0d7812490ff220443f48cb91962b76466887a95b72a7c4564ad991ae22aa44ac8c31129203e3d2880e91af236446b4ad7835203140914ad58d2e1b4a569c5830b692b462bd8740959f0cdc4964acd91ba20264618808959708d430a4ac989d62b1e46e8ac59186218a561c1ab0a852b060b1834690071e944014abf919a1f2a55ec7a310012aee103825a957307b404a4a8987322a2255bc8b70dfd2ad6264855b09b92ace04180530f5e23143d34ab182be0d0a557c07105291ee6419879d81061e743dc4aad80e202da555c20304712a26198839d05ce02540308a88951f2a3c26e4aa985d2018412c4aa789921bfa552c51513f9216e3fe88ce8f471e8c42d4aa38c7e1bc2550c2950522080413c4a9f919a232a54ec70513f52a6e25f85ce9533221454bc8d911212a5646c88049527000c041878f118e1ec23c9c0030f231e4c3c84a919166222a412c7a510492a3e40e8a8d919a2152545c00308a21e4446088449513096412d81ff04711ff63d087fc8f37000c3ce879a950f23343fd4a8581060b2c541c7af118a1fba540c33f052129fe0f381d7012929f6359875494f718ac11a825894f3267c4d589a507d2136a230c461002d29de11286990c09) (ReplayFast.packedGroup 6 0x4c4584ba387d6138a3dcc48b0f72105a5b8c0f919e52aae0d480c5024d2a26038828a93eb0b6c1668cc693e309ac108822d040927b61c689e985b2328a202c405006a1a2414a49e5995e004a4f0c0c306852776543880693b30cfc1e0829093af05ac2c7854293a70e8c1a449b980c612f405b498382ce2f024a5c2f305ea1e4a495c8c7068523fe1d1834091d3015c05b42cf859e0b7c58d809502be0d1246cc2ef061523361778308918f05ac22f48c5802622fa3efc02f00f1083e61f87930fbe2114335820e918726fc137800b137e09ac1378013114123061cd8a888127023404940179222005a45dc905117522e648c88b89167239445948b1922a22c2452c8ef1149228647b88a0917f23fc4eb489f9202227a44ec90d1139225e4748896910324244404875923a21d240cc8f9103122f62498ba287c301241f04465808e2aaa20fc493083d106e249841a883b124c20e44178916105a20ac48b0829104e2458412882f0f6420b441587b21052209c3d90825005600a84648017002c23240138026119200bc9e9002d22ee4ee8016917327c400b48b39256005a458c9ed002d22964c18016914326e400b489f93b2005a44ec9e5002d225e4a580169103278400b487593ea005a40cc9d3002d117e22f801687c30f8400b445588aa005a1efc3df002d205640c88148fef20643fb47e590321f923e3c8190f8d1eb640c87ac810721d4041400390ea000a3d5c8750f551e56452879489a7230426947c391821f0a417c8c1105d20ae4638b708f1f231c3c74827918e20aa409c8c710251ebe46287ae833f209c0cf40bf904e02fa3f6c8270fd91f7646187dc9073230c41c47d9919a1f623d9c8cd0f65219e4408866907b220441e41fd916607f2435c8b3116121464598896907722cc41d47bd91b21ef229dc8d90a751ede46c87b68dff22f437f484f917e1bfa3eec8bb0dfd1f6645c86fe8c9b227c32647bf914219323dec89d0c9914ee435853a89a7213c26947bb90a2134a0fec7dd03f9067e3ec819e817f1efc05f47b78f7602fa3d9c7bd017d020e3db80828f5f1ebc04147998f66020a001c79900051e563ca8002981b011463c4c0398ce31c25d0c03d18051146247845096bb0f746064b1d892e2e82049c09316b92c2e58e8b0a956700ec5594c9183a63242624c641189133ce2888b30973b00ec5ce4bc58cee2f125d1c3e11745171e05985c697070bdc5c14b438c6a2d0a591c3351645089e01f8226821300f40844229807e08a2269c3db09a51a9e24786a68957122425543f587ae0fd2352c48f0d491636246858c87e70f5c1f940538076014a028c03b00a1105e0208416882b010420a44138082104a254c489095112b624484ac821b00f4086410b807a042a625c62b189533c61d1875a98131df46044841892e21025dec495177910261ef840880d3010c03444c589221312261c4910985131e24884c6898312442604125808a0492093c045024d048e022812295570abc55546b9892e1ae211cc0470471169624a85a4880f0f7c203440b87be102a35dc4970d751af624b86bc8b4712542d1441f87c2107a20dc3e108351afe24b86be883b0f8420e4b99892a2e6256bc04515ad33be25d809499db0e643b683d299d71a5c5c84ce98992040c2754c0f8832303a5d3c7c50f6b1ed4041481780062e9c3e04389902e0e2215dc23305751e3e3c7800299cf015c1284ce584da0a32408c8d910212c5e0588b1699c7047c18e478b8006083c3c588c50fbd33860b18342956f236455b4cdf85c60b4404a4cdd84ce0d0266dc26b06812ab60318aac90870f8c26d47d584da08123c8c2db012905660ac80030f221f52228c4510d4a210c46388a299b3081c5924cd7867e0a2a66ac05b0299334e2bd84f899a3048418e4ccf8902120c1484ccd808a011c1914c5d86563172665c6b30dd9332610a8250998f0254662c045008e0c6262ac9a318a9330e3558754998311dc24086ec997f0c941e54cbd86ae266265dc6790bf532e60308144996f05b41a14cb599420a32659c35712fd162e16c83d48b13162c2c48ae08fb71f6c04144238b62108c27441cf8106073c3edc7af118a1f6a658c089010e0eca127c24f088d32be1378340995b08541454cab89321a4436b4ca9892a12442e84ca786d60d5c4a3450188321402652c0f90291328e19883ca87170e2c40bc81701051ed645287b49943195c3984c9f8b06311264ec53f0685326e4d489b50b06269a556c4bd15593216038818298e331c4642440d87be103264cc39307a1325e31486af0ddd325619883d49927106427c4c9181c6043c0a44c8f835e031a149c075042a0a4a646c11309f9322e26484dc9913125c2498616990f04640a44c858dde1bc4240864f08c9320e01880f4990306bc04a4c7f8a7a13e263ec47b08ee1112568c69115a131ee033814e98f30f3c1ea81af162131de074814e98eb0e5c1ca809498e7165427c4c7187be0f842224c6f85ca2c42636c3a907560252635c119029931a603080b698cf125c24886ee98cb103c631c4c909d93186231857698bf128436c4c5d863608c404a81150639316e11a832098b308d418f4c5781f213f262ac8f30129314e07c857b09f93146108826b0515313e108822f04d60812626c163030d312e11986b10c2131261748c4780ca)) (q (ReplayFast.packedGroup 6 0x21ea712c63905b2085c12d8da10bf600a40344ae78cc2128442a8ae710fe2232084c0bb0211388e43f842309b5232e39888cb0b611e863d084e897eb187434b8bf499d718746754bf78d2e2fda710c74f09f9387e33089aa9c3b1c0c4d54e1b9b9e13ba70cc70513492b8e57188d89c2f13fc27c81b10182048a70acd130de6180a709c6cb0fd61c943a14ded901a202443388dd1bd92b7656e85b495930c6c18f837101f22b243a34e11883e144420e4e0f829a053c06081269c1b12842db4e0b8776208436a4e0995ba136a6fec7251bf9381e34d87469c0b13242744e038856180c54b88349c030dec16083ba9abf19646af4dff8d2e344c3a387251a0137f63938ae087cf160c68087b907ce10aa6fdc0f909f537e615e82509bef1be43014df58e4e1d023f5c4a70fd537ce55d85f49be3040c6f7cbfd0dfa13aa6f6c4eb0dea2d7a6f5c40f09dd37a62bd87529bcf2a3426e48919122180a6f2c6031132225443388dd09d2369637a8dba81ef128406b80f696032af45eb40f78386155458040f181e2001c07b4b118666378c6d28c7503aa2c441e64de383ca378617283d4900b0c3440281309bbf15546eec4c909ba13a46edca8d10c137663d1880c9baf2c6426d4dd58992135453c4dd389d634ac0974dd1838604ba6e7c867113136fe6df87529b9b154c46788d310ae21fc60585b9019206d40a7482190d62082283c50709f12ed615a82b70ea90abe1578bb49b8b08341814db399c2336c45c4cef97fa36cc6744bb5840609da549c2e9176914de30d8919144e27bc48b80d719de18fc53686430c5e18e45048a67083a297c2ea83e91b8629242868dc518e629d46e4857b0b2e13fc6e6835f139e2a4c546888709be138c58185f10a6e0824106886c952703e40948a2713de245c44987cb11b6181410f8dcf132a048c53b8223017204bc0988099036e01345494dcf86360dc41c687490e5226ca6e6c3331b970d7c4e74dc98a1a13e26e3c2ef06f20c2a639c50d18e5371634b8c7314e9370e1f485d50822304c583885310b22a5c41d86030d8610aa6e0cd270be135663e8887f025e314c2da4cef81ae29540e185550c7e190c31c8a6d1412356452f4bb78972113a413c851101513462e685d30b3233ba11bc32718ea0c6c18e8237176d133e26784d115150fce1f988270f512b663a08ad90da136fe34886029b7b0b841e84dbb8b061d0269ec85f11ae13a469e87409b73138c6a683e515c136de26f8be997d204c26dac5f10df2136a6d9c86710192bae57585b09b6313242a98731119e215c6d7c0dd09b92bce2a98af30e6136b641d88589b57129c0e48ae69a4b106430786151a4a0adc23186ba8257154c2648583181613ac09585b49b530dfc17b8d21159a2ff26d3c55309421cc42198839119d36961948c75079d368e1b4896495e72bcc4674da185be2aba6cfc4cd09bd367635686ec831f063c0cd85b485fb0bf426687d89b37175c2f84d998df2181a6cbc6ab0ea5365610f831a9b2721142ec87929b230dfc3a14d8f8d2a1d0a6c6c5591b17199c398484b891212342d844a9909612a26c4c489091e1b426c3c03b1ad62b826c2c6930c05360e03b84869ac7353c6b18663105536061cc831c90db198c32c85ef10921e6c26680cd09bd1576436855c9aff28a400a800b002622e26bec57b0e89231650788c49af733f433d89ca9af303e45534d778cfa1a1c51080150016004c00b4d75843e18126b9c387070a1ec26b8c1c50b7121be6b484dd08de21ba235c5470b6911a6235846909c535be24e85510b6111be26e846f09bd21be3cb886f0ab935b62658ab69ad70f6c1eb84de9ad3132c29a84dc9acf160c086453b8996151c2bf853a8fb706440c9874483a31f6c0e84d65891e12343a043838e52161c1c143818e520e0434d87429ac7353c2fc83ef10551f763ee88dc9ac3195c6094d5f8cc621126aec3731a3d356e1b887429ab312845804d5786e20f2a6aac6970e81354e06180f29aa316dc36587469a9f19642eb85f29a9b132c2a384dc9a971b5c2d6874687070e0c3a24d4995b21b4a6a3c04b0269231600588c49a8b0ca46a1c3d5079e0e5c5fc4d4189ea0c7a67ec9bf19f934fe1f487a315222c0a63cc00b18f100ee01e803b0261349669284fe9a7b103c348860e9a7720bc4a584130606180c42887fe9a73161c0864d3786f60df43cc4d35910e20da699c72906e62d7a698c64f0d7134be18d831f035e03040924d2d930e00540058013114934ae42f87c89a53221c2f94d27961e1b4a692c1210b4a13e2691c0d70aaa1372690c72916bd347e3948d129a3b183c30a82b70d75346e3a08ac709d134661f485f49a2f151c2a888489a2b103c2154d138d2e1d0a688c799105e10525f2c10309921fe4400885f0fa21e8c5f24d0f8baa181a5f2cce917ca1372686c83911b9342e016818c9a1318b43084d078e0e2972682c1ab0366150a681c67d0e7131c60058c7093bb27741814d018afe161c57047b7899a03f43db4cff899a137267ec0150026002c4504cfb994604d267ccacd0e8533de01688b099eb19945f1428980e201dc26186ef05121b9a663c083114e1a92651c83b0f9d1fae24e8ae084cb000c3f58264888f10642234c79802a004c44b48c5802a231229ccbfd19d20dc42bd875682b314e40ac4c71802a) (ReplayFast.packedGroup 6 0x1c144d7899f15ce26922adc7011366268c47989b506c226641998769025a0f345a98de3194d008e38089b31c8e1c044d9802303770b646d1412d85ca0b4c199876916a60f3c5de8756804738642ad89a9066604b42c587011366268c47988f1133626842a981bb0ed21dfc4da89af0e3e008c1e581b501ba04d465387cb0f9a07540f28a9f10fa02543988d8d1bde36ac14b865b1a01008e643897f0ed226d4199858b0252268c47983710786326c36289a7196233e404a81b3035606bc6a4821f0046096c10382ef01ba277446640238b1604a438089b3183201a401280230306329a6a4c25904a6009c60c806899f31da44da83710d8a1c044d9871f0efe26bc15c82b50e0626ac3308611135a32d630e8cf88377156c4d48333025a162c643897f0e0226cc4d188f3079a0f541b881b5034a32d45a98de30156251c06b81350f921f2c54a8a8d110e302c37e8309043e096431c81ba996b0dc42c58129190e26d41d98c9b01120ad44d386c50e3a094c12c8511004e01a2362c70113661c7c30d863f1baa392c6a489ae8ab70ccc2c5870113661e0472883d5128e06d438289a501ae156c09a87cb151a221c64589a70a1a1c0c72a81bb837626aa096c7011366386415e836113320ccc6538e511352154c2c580dd196a1da43bf89b5135e1c7c096885310ba215c46b87a5119e04d439881b50d8a356a096c2bd0e0226cc1b089990666329c72889a91c3204b43818e1d135532d638089b31c320af41b089990666329c72889a90aa60da44b2858b01ba268c47983cd07aa378c0da81d516a604d43fd8095136a1f2c10382b10e3e2a7c65a4e518f0207a41ea4e1d8b1603741998701136623c44cd89a10aa638c46058d4d09c62f5c4d386f507de267c28886430e3a1da43bf89b5135e198439888c911a6235c43f8d591b5606d47198d5b9ab60f2a0ddc61b0c5e375432189ad10aa267a096c70313561c144d28c8712fe162c15e81bb135206f4080807d01021c044d988f1133603742a987fb025a0d841b4820d04121f2c1648a8d0fe613742668792837739444d3858b1c3a06d40dd89990666394a70ec50d190e25fc2c581011c3a396438287030e3a26944d5861b0c5e375432180dd135a267c096885515221f3a72cc7011366395e1998e469ca3321c4bf82ef1ca1394e3c083d49ca3321c4bf858b020239443e48e530266064c6778e189cab0ccc3c0871c9ca7321c4bf858b020206440994e51990e25fc2c58a9510be2ff40ce8ce91c31376608182ef1c6237641864e4f81f2393620784fe9c9306bc3ab4def8aa616d264dc70113661c7c39d8c8712fe162c08184e71352326c5af88e311c2203c4338dee9c8b1bf42764ae98e8a2ba42da4e3b820610446314d499a921d0a71ac8db110e17c26e0c6611b81387e09880cd01b61e3a67ccd130d2e3522492c6150c1e087c3488cf91199162e2c5899f124a2d5c38089b31c6a1cec492858b133e019c32183370a4e321c38089b306c20da4653899912ca07844f4814d16f606bc1d94e1d8e0226cc3c08e468b17162c4924a798be234d4215458b8e0226cc53c858b0ed2391a2c5c3370e02162c4d94dd58e0237544d94da78c7e1dfc38e4cc79556061a53cc337136a331c38089b30e3e38ec4cc8a7910ae233c6d387310b161e044d485531c31369e38089b31b4e1c746eac63f0c72387c4d74da78e0226cc3bf8e1d135d29e670c8337136a331c38089b30e3e0dac4a381e114f215142a989a90f02174c38e85cd0932186c31f86391c9615ec4d789ab0cc22b6253cc3370e0226cc53c89a90f02162a53cc701136626d438f836b128e078419b8cc714f213244d3870313560fa44d188f317ae03240a4814f022e044c025806100b602544ce82d30456375430d863f135e19846d34dd58e0226cc12982111b4529e626a84210e0629e2663c4211baa14544d3851f134a132438089b30a4a26a42a989b51c92321c4bf871f11e22684429885710be235c467887d172e13a462287410e6239140c78411070a1b0c32484a3198d392e317863f135a1a5c4d74e498a2a149464d4e4786c22662722c9a90e0226cc28a851f193626942a985b09bab1c0c38089b30a2a149428f89a7135237544d2458b86c20da4653899912ca07842c54e4386e206d41e54adb8e3e1cc456d8b768f431e842d84e4190a221626dfc57b1b7d37562a98dd49c7f068c18e4e3d8c5e2b2a71bc6f30e6137363ab84f30639321e71d8c869aeb18fc38e4d258d2235d2643c7011366266464389a311e62c446534c878e0226cc38287030e261c4438789a5135638ec4cc87690efe1e044d789a90cc2154c71b88c9119e234454b885710d6373464384c9134d321e4d789b5190e138c5eb83e3133e34944d68bf50c3a2ddc20784990889321e06480df01ba251c49281e1190d373638089b30e0a269471d89990f0226a42a9870313561dfc4d786611c6e233c42b87110e26136c6e68a789c771c041b089b29b9b0f8c46788570e0226cc2a984dd01ba24940338c310932373271cc2630f790df61bd837d15c138de38089b30e621c7c71ac361136a1da44cc4e338d361a545704e31899203746054e2f8c72085c1294e2d894218845bb4e2b842a01d414a828b0ca209e270ec6611c391d363a682b9075d36b66d684329c5320f42194e279bce))) (q (q (ReplayFast.packedGroup 6 0x340a638ca2518e138460248e108fbf11fc3ef48bd809222f220fc049083d1076024841c9e5306340c3807502c621d2787ca2d00163c3a6c2c4cb099a1e6c4198849082636124eec2ef01ba2774186484f97fa203c4274f27866a1c72792c2b107613c8e060814c9e431754264841107d2181c720ce4109bd3c7e20884c90baa187c1f485f5110a223442f883d0f4613b421784df01f2012c064814a9e3b33e40934f1b84de0d1a2e3c067029e11342e3814a9e33040c6e84f17894218842154f158c7e1df438e4f138c721c72788c08700c2049c0a643ed87da08342fa4f0f945a005400988748d9b28046f28a408d971b343654f0d88ea1312785c5d50c3e17ca74dc06f000e00d4013827f050a0d0c05b848702ee05b2495c58319dd05ae0b58011000e118c4958e9b068d37de42f8a971bee13b2784c2e51a391a0e34182949937037464d4f07871a0c6a782c70914e1339e10a8ce69e073b3c129821111612c1611a863116093c067788de318e90f9e31184a10e3e198439888cb119e23444698587107221ac43f86d10b721a5434d81c907cd3bfe44a88dd1a3d3bf63808a669caf082472b4efb8cca3bcc5878b7695bf3b4456f441b8092106a77ccc7519a2025277bc231073e0c6a77ac70114113bce10586651d112c463ba8b109de30f341e782d313413bbe33087309bcb188434b8de49ddb035c5ec4eeb845e1842687c61f1a1d098613087bc9dd3047c2814d198c3e175468c44a3894607342dc4ee782c6062a5fdc61f0baa2fea772c31f035e0c6a771c1b30a05350671e82350092350420d4ee1927e0d844934edf8e3e1d0261bc499186e0f5276ec6e90dde11e405984c29db71c045364ed987461d5237fc8670dfd3b5e1ea83cd073626826d6c3e9094236b45eb4ed590ce22326f4c6911bd13b4e06b8dc289e330bc357841b09e21d4a448c8910da13b460228047063d0bb61298e6905d93b3e129802704b13b3616d80571d97085412d4d999b3213b2764c70114a93b1e3808a3a9d8b2a345e94ec38e022652760c05f07fe112275fc35706a625ea75ec3e30932012c22445bd818a16f23a6c2350c220c6c18f81af0e993aee1c6831d063608c475282e5012a06a45e04cb58d2e198430e8cb50da60dc4455831b152e087c7384ad18832301c56884f886f70dec35187429d73017c10c825a9d6f103423e86f09c4f071c2aa8e26996b1c7c3308cb49d6b154c2c1871f119e21f446e87310b621b0c6dd4eb38c86148472a4eb186fe3482757cb0f0be53ab623e840c9d57270c161896e9b4b13242c18da50d2e087c5644ea98e06271a753c21f188d3a964d083ca9b4b1a5c7388da5112a03e446e831d06e22ea2751cea30efe1dd45364ea393961dc44e74ea19cfe27443b289ca9d3f1df43c089ca9d3b0dfc68f4e9b856209da74cc043008e096274bc85f172d3a561c683cc9d270e6418d83d304622682748c39b14f93a3e3308e889d1b35cc3d88e8b8b0e1d12744c5d50c3a17ca713ce270b693a1e5a882389d0b1c0449f4e8391921cc2739c6610e3e39ca740c705126539fe3b4877f14dd39f64e2877f14a139ee4e0877f146d39ce73987309cf3125c24a87529cef02545a983d3034e1d5a73ac64f0d7d39ce34b88c9152e39c26d2c5830d2e39c444c889510ce23746d284ea9ce3175430e86049cdf190c736c06704b539ae1ed83d709c13476032825a8d971fac36587bc8b7b06a4092404d81b2013409a40298052103202cc4191662301c27c86151a3a011424b82b70b2e16f422c8095089a111402c840c9cd3094c0568256990f18bc11a8acb0636184415c8c8900920c7c0d780950e0239a4643838d1cd60b6c627825304b2009c03283e1023e106a735cdcb12920d744a1443b80920c7c27a843b15be095c12c800700220b6c10e4e698e020d541ab895e9ccf037c06a89329b970dac6e54e65846a18bc3084c798432084c1f08614887710ec20d494f929e31e2731ce090b61398637a87409bcb10442c18de50de61be468d4bbb83422eea72fca250cf619c463846178c62106430b4d7d8dea35f42a1420585620ad41024e5d8186150a672c67319c9396e60287309cb3137c37c85f09caf17bc43684cb09bd394e10f82509c97044418f4e1d894216c26c9c5d71b25386619882e505a631d404a8321822a0c826eac1190a1213fa6d1c7630ead36362a287388a97152c2bf85b0966b0cac59a4d5b865604540a64d498d5e184267cc14f0346052a653c29d0532181264dc3e909bd32563158c2e968308243c94b13852a0a2c3398278934307944d049b185ba2f224d1c11b064126860ea80949337141427c4965992e162c5d548f38136027436c48f183c2325242dc399079e0f3471f88408d8b008c4d8458b8d5e1d4c0d987548ab7027404c85b68377019422440238e0226cc72b86c50e1e1b1438089b30ab61c7c011804b0b16321c4bf836113321e043bf89a9135e23c40dd820705de1c144d2855301ba1cc442d830283771c044d98361133206ec12d48f18e0226cc334866112ca26ac16c8b408d8b008c02587011366268c479836113321b144d6862f06d2329c4b28de305b20f5412c81d516251b1638089b306c22664011804b134623cc1b48ca712ca378c16c83cd07aa39440da81d51352025415a82591c5e186c31f86431356) (ReplayFast.packedGroup 6 0x3aac693cde512d11b3652c86cd14992b563328ad496c31c0c52f4ad59de6187469342ed842618e417642759bc62c6c778420394521e444bd827514ce003c3818a5f1de61754332861d110a222454b88d7115e0d744e78ebb0666265453b8b6104060e4c56a42038666003c778834106861c3c100820304e2057c734809496c328a43c8897b001e0af41628e5114aa3d545b08ea49eab27bc513891706e20e4c53a8b77093a37fa13ac70104e939e67728ef701293226290850d083509d63608275139e313c73c4275845e18bc3088c89001e002400883330e021c1413a839307222c6c1c78c6f03ca1aec7288b51175601840528f54855b2f8c3118889115e12843684275866608bc31786111912003c1a08ef1040209d43b482ad04a53d6e3168c069eb30664097492392463a227abca3301ba24da7aac0f303193d4e54688871cb13d4606e85530e622354467880310ae30027a7c3291e0d3d3654a80f91b8d2b5656a8a749e972a5c46b8bf51aaa103c6694c5398a61d12156c2ad0d75111e28884469e9330fc3d34d4b81ba24f240bc81f115e352c1dd4109902e0422254c78d09513d06177899296cb0d844c0479199b6003c7a082ab16ca06ac3c84f439e860eea7a3c9811e8b0bbc5fe4f4383962d2a7a0c26b001e08445448347040a06ac04a4e57938a272c4dd89d11bca2722659c5150a4e106a640c9d10ece2712630c37f06112eae22c8c6096db03746e28e57060503360668cfe8d871c9c2bf87410d8616c24c3c38f0689248e34b8d26878f261c49181e511de0f1c58d8f44878f0f1c5b68cb3078f248c1e381e511de261c59d47178dde11e437443c78e2e32044918f41078e1ce44ca81d511de261c4d08baf17563d0a7a0c92311de261c4d081d5175e2eac4b183cd0ef23d02640c92302ce23bc4c389a103aa2ebc5d58963190234b433d8f409b7b0ccc1e64bab84ce0d140b381751e8e0a42491cbab1e92248c6de4f499e8a2eac170871711de261c58d807103122a040b38f478cfe19cc6964f45975632ce38b8f2b19662652797c77f1e5d2eae5d589951e870da44b14f4186d2265279fc16703113cf62a984e29e7719c439c4f3980ea0a5279bc745054a1d02453c083114d1c5e491871713263cbe1998f308e2f1c5c491c77f13251c5e79a88ef130e26840bb81e50e2e32cc58d827306891c5e79a88ef130e26840ea8baf03d226340f0892302ee06d42a28f2f131203744c987170cae396c43d85b9093218fc37782b905660d146594e5b951a2a7c72d4717932607a44778987134207545d7817702fe079438b8f370dda1ba431e84c29e6f0ae41598291068a2db238bc8ef130e26840ea8baf132611dc37686f105721c5c1e64f3597562652799ca8d18013cc617383d49e5f15c42b18d2c9e5b092c3744f2586660f52749c267051535060b38342990319441a04bab8e02264a056c04307aa0f3c15580ad190110a65e484b71d350aa66a0871c850b0c9c18e41ad8c7e1c74196871d06660aa438e81ad139e2464514833715ae372c1a5835d12be1b144bd8343068e0b740d782b10de21bbc2148123012a0a1414386af0182060c23280ab04a90aa638e82a91d2625ea154c2dd0e3a06b448c8a291e4a13e45d58429035206bc19982a9139d2eae3ab8753035e1abc3598bab08393c960d68f250b363cb414484b70dd21aac6bf4f2583621c74214c33706660cb456b89cf06961b141a18f25068d06b60d6863d0e3a13f4199832d139e10a425c84bd1d2625ec16e8f2d17320d2c3628343068e06cc7924f2d923228a42d0859b012a0a2435986e89d270ccc1ae89ce885306b431e871d16620ccc4e784fd085239e61ae897a88530ccc4e782dd0de21bbc33982890a82166c35f82b905530d2c1a186c4835b13fc20e86270e3a13f40d685970b1e189c48c8a290666312c54989cf012a0d7425f897b0de20a2633f86731afd06b6504870314be189c38e87051476295473c895f123228a421480c901ba24fc19a832f139e0d2c1ae86c512f62d8c1548289035a19fc6bf853d0b3b059c0c542a98d5e1ac45cc859d068606cc2d241ad8c4e1844374828905522ef466f81ad030510a63828a3b1cf2257c2bd8627066e0ccc1968c4b127e273c4ca834b06ba0bbc362897b05ba10a41818207136216746bf8b6384de19cc35486548b3b059c2cd859d16c510a617781cb144e27bc3fc88010ffe2a543e887a310fe2a445f0804d026a012c0278429040e082412a8ba1043e0dd4184442987d22c0c21485b69cf30ccc6e54e778a4a0cdc78a43498ca20d22735c1670a8532e61988cb89c271224709486f9ad621ba202c3251d25100620084048f6f03343db416b801a05aa02cc50b00b11b2e24486ca9b7339ac6dc486f891a21ba719ce791ced38961998e2495cf18845734405805e10126d6c6231b5932a62478e328fd712243f54589891a1622268cca909a134062468d009da718747694ebb864a3aea780c3251e0138ae0048e2a899f0f6c2674dc38c42370a60aced1182931e63128c7897ef18745fb43ab875638fa4d8c67f13611ede17c87b699cf0b6c67348558c3e2152760c63b1d813ae631d8eb89d231db47484c87865a321a737c3371cdd30be3138c2e8a771c9c29d47b980821ee2049c087012539f674f8e7c9aef19dc6bb4f2b8ef2)) (q (ReplayFast.packedGroup 6 0x44c5b95007885e2e540284ffd9ffa1d5a802c0df1c4d210e2a28842a00712642154c5b8656316a800c2351c313ffe3848a389ffb168404a4ffb83d631d41424ff985d61bc27fbc2351c3209627fac05b029d3fce23d85769fe307ac0ec80949fdf12642194fed996638f27f5c119169d3fa64bc867f0ce631c27f3c59b0ea53f967c8895c9fc70fe46384fe18226052a7efc3e91cc53f761f48a788d0b086410988b08ceb1a1433a8c709fb70cdc28a871c9f6f19847db4fd98292053c08b806101293f5e7be871c9fab077c04a4fd38eca1d9c5284fd18016004c00a88809f9f32747354fcd83be3f2e0a28fc981d2038c4584fc7952629ea7e2c32b063d3f061958fc096cf339c16d8b6711613f0e34888bc955b0b8c0ef8aac9f833b446368c5c967308b459c4fbf843201b401b4fbd883a2f9a7ddc3710d2215ec3ac4fb980aa053a7dbc623111531661958c5899ab016c66a814b162e00c41284fb58c5e190c20e4fb3846a18bc1968e3d184a312c024841b1dca312404a4fb181c622827d7cce311613eb63b08752917b186445e86109f572e2c04a4fa98cee31c27d0c6871cd631c2723cfa106ae391a7d0cfa1139d12d625a8d7e9f2b3e547d3c35f0696251a7d2ca4906ae269a7d1ca3b134b0d5c4d24fa1869626ca7cfc00d000a003c48c836111413e764e08f9b86c228ea7ccc34b13393e5e4e0834b134934b62b285751a593e564cc835512913e4e657879116fe33841a182db1162059c10a8c710d0e2aba42dc76310b52ac655880949f2315942ba8c709f1f1a1c6384ebb864a3aec0238f069f1b012c2174f8b8e1229527c4c3a306453e1e3848a669f0b002c0098015113d3e0e009800b002a22ea7c0c4ab0b613dfe009801500162272373c6af0c521b9a6bdc9cb0ce235ea7adc7650e392e1e2a98b869e2b0cb478a474b808a012427f405988323d6c27c874b00b21e1a7bec4191662185427c81b10246091c0038b0a89a329fc2684f758f1e21c42c64e2590aa2c6464d485b90b62c82640cf75190132866508e249ef729843b38a4c9ef3195c5574f779b663b345bf4f758f021da452b47739eea1dcc53a4f758eba1d9c52a4275863a16f41a1408b811609d273cc08b1cf102b604580ac98df022c6374ed781163b5a3c8c08b0f213a960458ea49777022c5dd4e1981163862588c08b16213aee0458eba9df3022c77c4f0181163c02202c08b080904b6045812c92cb022c4b249a1811626826a2c08b1a8908de04582369527022c5494d438116350a005c08b0015004e045801293cb022c4f24bf981162fe24fac08b13e90b3e04582ce802b022c00a4c75811631d258bc08b162d31b60458c6c96d7022c5b54b5381162d4a606c08b181931760458c5c99bf022c66f4c1581163052621c08b18852ebe0458bae971b022c5c64ab981162ae259dc08b16752dfe0458b7e9637022c58d48c18116230204ac08b012929fe0458a7e9ee7299c1b089c896cb2d944ca4f7184ce0ec27b7c97d06d229d27b6c0770516333c018818c9ed72d144e7836912cd100e342821b080617ea7b4cdcb12be0d844a44c21984229d27b0c0dd17c137b654885f0970f2e1c6054d71815e02d412c4b0f8e062962516c5611cd5289631e871c943b2af41814a19836a04ba50ac3ff07bd284e5388a550a1a29220d6c77d0359283e0d68a6c93f31c04533897b14da297c3138cba937f1ce4380878892d728ec4af85710ac635fa498c70514750aa619682a890430d84782408b811628923efc5831bd91dc642a8b0f0da1141e41083ba892f221c77944958cc63402045c08b1ec1124e2538d708923132406f84dc88a707844f4412b864a0c6a045ca2506c226fc095808b142a1dc45098eb313f2125c22987050e06283c50c866117ee0fee54c885482570d8451689be8117114c24b849309221c7c34b808b142637946dd89f911b6190c443812b141e146c22283e307f6286433085d50c3a17c2095c71f08a6125c34b808b142636ec470887f10ce236c5468de513f2124426485530256136c49883e31861022e249849509f2124c24a8507141e1c7c24b8361137e114c04585150a2227e450e8a190c722b6c32b866912d6085c16c8e250bf61f7c14a4adb894218842a98ada943b198422d44978926125c7b38a1c945b28b424b84950ed21d4a7b3c62f0c1d01a603482509ecb10442744f638e061a227aac07503153ce619381e10795372637a8d549a6b0fa433084db170f2e1c398482190421b5a514c79b0cc62122510cd35085d1dc624984951b91114e5108a25092e12442298771137e1dfc31f86e68ee328942298a210922125c31f86eb0dce0b743b8896b06ca28a2721c32b108d378e4a587989aef07343ce4c67842a3ce2630c21500560a5217bc2f718c12cbe2c18b5f1c8616d2596c7cb110e215222ec5d508222cbc42a445b8aa62cb442a44539442116c2298d770512289416e863f1bc5114e510845308ba319c3998a2898cf26fc1b2896a88bb25ac3bc83691451114e510845d08a63d8c4df8c671eaa1a3a7b1c35d12d53d863808a289ebf0bbc1bc83089ebb1cec1d84f558e022892778c32d04a5319e31a82e718cd3aae17c80fd0619378e633877f06c226fa101c7010405349e34b8d2712e20b0e1618ad49a4f1a5c6f18ad51a4e25ba6f1c3b50586) (ReplayFast.packedGroup 6 0x18e431f8a6114de0fa478b49b986562ca448e8fcb1372016c80288748f3f01b453946d7827203a40718b2910e9126e1088251059a11ee16d809484e70454033832b1526096412d8317201a12f462e42718a26107408c832b06be2584828832b02322ca4774827280db0cac138806d1592293c4e2849b1652417c138806d1592293c4e2849b08f6413a2edc4c907d239045fb4589899218e48128a4d11260fa43cf449b8a2a28fc29389ff0822147c51889051206276c19580f90222045409f8c6310ca2b14428886b11ba409481b82bd1526294431086970c061b5c37985db094a126c1bd85891aa940de5a8825904b622ec10f821917f62932812c6390c7e29345fb8a5088f701b4482832b1f9611ec802c31f046240da23dc32b165201b445d805b137101b6138851f0a4e14541958ac900da04e4594847b1392270c4dd89c10b0640642088ddf129111ee28f851508f628d452184c90b0640144ac80e901c6227223dc51f0a4e11ec82490198b06032480c80e901c620642088ddd0e02154c80e447b8a2a406c824406d84e2147c293851506562b2423d80f9008a044408a813f00da27244e189bb1cae27042c184110c7e2a4c5cb8b5104b2096c43288a1043e08644288d0f138d01b60369048908718fc8338583099240948028de512b501b61388ac900da0d963808f7280db11ec09f81150222011407c82710a3e149c1958ac906ca160c03689fb1bca104451b84ef0c7e2a4c4328b5104b2096c42888bf043e08645fd8a3280db160c09f813d022a044402280f90a4e14541958b9710c2219442f8ac5151a214443c88dd1a661b1477b809520d2211c18d821f20d6210c77a84c91bca2fec836806d002d210e2c1904080db1b340368fbf10860632836ca9304b61c0445c821914bd41ae30d86390c7e1b342ea8da50c0e10445025069822a011419580f90b062e5c56288dd1a661b1477b8095027e0dc418b8ba90e2a096454982db06ba25da1b2c13f022a044402285270a2a0cac38a82ed108e227c1958c5d1d9a25bc1b290618e022922176c045062e09641558a93012a0b6c69382ed177e227a23dc2710a3e149c28a832b159211ec4e489c313762704208903310ca214418f821f1a1e3aa26efc0df1bbd11ee23d90612091419e4fd90659bca28da831c5550fa62f7a824d0491ed14186195831f046200347e59037812a3e660ae80c688f70cac1388b290a3e14547cc902100b611ea810c89f117e408444b447b865605147cc827116523b4418e8c15162e029c23d5023a04628ca23dd0370a3e149c830803704b618e431f840708f611f414a89bf1689418610a870116893e661958b2904e709cc7cc505d9a6610444708867206526e619589b89fab379400b46cd8d9a296a693ca411a4e29127ccc32b1f322d547c5c00500b60e7c166821513e308c4128427386563f2c5ac8bcf07423b4404a427184e2271456482730232044409e813f1f16413c4e28ee3138a2414195835d12e227c45bf807105b622ec05b84411d993e2e4e28f8b0a5109ce1398fd5069626a482e905fa09e415e0749056a0bb27c482dc35d12e13f56482832b1faa019c0a2834b13522d6482790119f9640427eac5291faa413a82cc78f0fc2089a7eac9051faa3b8e1a589a884e70cac2898b29083a3b8c827827320af038c45d4ee39dc6413e1af895484e309c44e6439f80b603a41cf501183a60252138c271104228e27eac32b01d63f2c5ac8bcf074202527e5c06103be0512138c2711a170d845384cf786e22f425ffc36114cd26e68088144873f05141bec1d31fa909ce0748ee284e313541958ac917fe019c7e580f9008a044408a8139027a29945768583202e2e5c4ae885f158a21e446e8d330d8a0df404a8231073e0d0413882a704e622c41288f911a150df62c1891313d6288c04b89b914d62ea46aa8d6f06f926e60338641152626e45a88cf704b5407e103825686fb1c94393837c9f972ffc03384d515da160c80b895d06560c7c80f822d1f952ffe564904f09aa14a408c841d06560c741b8895d17fe41562aa81c715d21bd4802505386be2562827c4d50a52046420e832b209e414607180e91da20c7418f822d08be3e6428183a10b49413e26a8529083a3b8e08c832b1da20c7418f901f056a05140308ee30129375e2ea83e91bae17d2820c5532081413633c8cdf0529412e4ae851f12a141261af870112b9411e523851f145d411679b85b50b621f6c821c0a1039d4106622903f876e16d281ec1d3030540ee2ba8f0ea0730d7c4a94c85801a058c6428094a06f0d7c44b50358b062922248c55509213e2e1b08f8aa067160c7024d1189163442818c687137d40be03a88bea05b03ac80c502b837e16d2814c5831a423fb65638b969f87160c69988e110ce2e5c51d836512d92b267f68fc31591409e11a862b0c293f0e41089cc8fa7215c3e94ac9865608d45e18fed1472294c7f68a47099229cc2c1832b046a3f0c564502593fa40844a650239482255c810c5832029388e26488db11c22a344338e22a03f04f4807501d81c603a445c4e9781f23a5a80dc0e301d2227a80cc0e301d222fa80bca39202b1324802405583be01540369013831a00dc2ba8406a023050c807c1df18293ba608f80c717323ba2806c027006a11225d6cbad1f81402e0258144a013)))) (q (q (q (ReplayFast.packedGroup 6 0x308e05c88b092ff1a5c56a48a580da2604477835f184625144b1834b12fe1e444ff88a5042a03a403a8bc51a5a063462081d3012a30c61668e9298470d744c048a98b063872352ca9511ae314c46c416d868205b41a3449f8fd61a9422888a9093e1e721ffc3ff0bf530564038c5711b12f9e3ef88d8973b081c7444b71995237f43a14b3796e2371a53ccd51077529460698cfe949b214c26d4a4395d216d437a8e0882db06ac0b64a3f8d0e121a4ffc0e302c633841a3826f04ce116c0c1818700ee1594009491d82c63c6c0094905881e37ea3fac0a30106384c3fa82ca908720941dd47e5961600d4225479f81d23d52372c09d0b711b5e07190088d9b2514825895f12a625341bc842e8b8f06fc6bb45898b6a410c2d8446b81d23ec222dc1a5076110be2c185531c46327a1b9c8590de637b204fc09f0dad0bb603a901284e701d40c68183006e14fc7f9410992e60fa44b440bb865604646ea879f165211aa036c109017601b2101c21510e902ee3848c2080db04240368a3d04060bb4534832f0e0629844f9891b060a09cc02580671416107405d8be7149509ce036810904060bb41978703123a09cc20f837314162f746088c25161605ec01a8e6e86e7042451e806d04060bb41398a4b0992295c534832f0e0629842ea8a2b13e6246c18280bb0c3e104478f83e9040e082c4be83df184a29bc52884a1106a20dc53c8e03152e2a3432c869917f6136c68b87e517390b560648ca48407042453941f583ea05320bdc32b15260ba408a8c151ab50426195806d060a05ec38182ed021227244db88f5138e1c144e082030096019c20e89bb17ce02ec4e1420385da0cac3818273083e0b541768273138627041958703138e272472b89bb1e3e081c10583df12cd0426036817b05da0cac38183050406276c4818a4d149e0dcc51f845b0096019c4ff80bb0e0a28c205dc4110c3e04a426483e91e3e10bc104820d106a20dc42f8a8d18c613a426f819b0176042222dc06d02f60bb4101870505da0dcc20f832b0e0628c422d82d513fd116e1768373147e0cac3818a4d149e3c7c103820b12e20f7c61285890192241406f895487bf18fc59b437397ce3354139806708390bb61958ed118b63eca16acb570c8630446128b0b089a00d43728e6e840705ec382806d02f60bb4033841d17ce018402d820306563b44381902306e603e40888115204202544238ef705aa0dc40118c2507be210c8148a3486e70184195831f063a08c404a83a11f290bb60bd870504060cac0bd806d0e0609cc20f82ed16ae190c60885c700662c2a176c32b02f601b4381820304e6408c1b98c2505da0f7e4a98a2f13fa29140e3906286e7308c7b442ed8b06210c51a901512b109ce195870302322f9c0a68fb5083a305427e8087016202cc2d2825b1862115c01a840c840705ec101804b00b60184033870500da405c195817b1da21c0c13980f90222045404a8ef700460dcc16a8c250d9a186c6938a43145e27f452283e909423574686843285ab3bdc01183730e5208c43818c230c7e0b5477882ed20523f0c10888be85db290c5208a2f13fa227c524821108b619b44b7427386562ca41398c15029109ce071901b20322272101c17b0e0a01b480b841f065605ec768870307be080c32182731849080e036817b06563b4480b83df022a03e48068703199202540ef814f01d20bb4699889d045a211c1b08cf7075e080c5314d3386564064116849b19ee0d7478b4cc984623bdc011837319ee3324693c5831a6640a44708a3510ce40f2664ca431a4e126c1668cc9113d33de31f904085db04541958a43203608b4423849b05da18fc69343df8656403420f814b165203a480d889d07be304480c4905920a0cac67c814f03be0d2c04a8ef7135131e663c8a5499ab0cac08c879f1652039407688ba98f30d844e24b358c36096a57ecdc909d505ee52989cd02f6342a235cafd01da0f820bdc9cd065601b467b8ed118b605ec384846a963b08d43128c79166905ee0368cf706563b4462d8235117a3b9418d82b9012a0ebc03081df1f8e053c58e86bb137e194c0bd834698b708d4195811917ce2fac62d8b2919aa0f8267bc06d0e1240144ae846b1472046427e8cf7204940163848a390e0e2974532832b1da2405c20f8a471b4a29ac80280670c82403c139c273161540161958a391b4a29ac7688a07200a3c7c77b901ea01f403c0a6501786561e7c071901685871a5c16150419526096259cc0430295285648a8a5d0c76112c59c8a14a07b2e5c277841113f539063208e40a06f03b445850258af6415280fc20704162df45498979012a19f4557446ba072160c2355017865604643cf8be7165203a41f0500d8222038c0a55005940e28e482e86c49f7f379440c4f17959225d272bc41d1cae2f9c4e14e1b97f6104470d4ee992b2256c6f2894c9c8312f42264bbf90ba2f7a564c96f12d237944bb4199833213aa4dcc15f20791e7e08c814b029202ac60a46d7814616da235d01712b909c62bf846a80db2b240368a5713a229a41388a4b0f3e0cac4e8835f12c21b5c2938a0b0822147c51e832b137203e409f8c6310c22194443883b10a229445df8a610baa187c1f48bfb0bea087c80f4bbf822a044448e832b167221d410c8bbf04b60c5c5498c5d14de3efc1f18f1694a3) (ReplayFast.packedGroup 6 0x235c3e8887f17c204d411085b90b6a03e404e857b16ea29941bd8ab28f131bd4392886e80fb01f41fa46d7803607e45d046cd884a2d7c3a1810d053a2e9a212c5510e4a37f468b829d0f8e359c3a343f58dfa0bcc17a8bd3003a1e3c61f87c110520fd421384250b6e40cc69c460199362f4c02985e70f522adc392882a80fb1bf417982f519362f4c1f8878f0f521f04029807d1ace156a05ec221109602f2149c67704de0a4a203c7270afe1d121edc3db07ae27545e9892880db1c9c2bf903f0e89015602a8c210e0201b2176c62f176501b602a89d100da0d7c4b089d106ba0d2c4be89b50f2227fc43a821500ea2f141768f0f0aea26c434387890e71015602a840718f1128e1b08a54880f1c2420344518d2e2a5c46b8e14885f08441178254880f01544e28ee300aa101c4e2904f00aa2714036905b00ce27fc3c890571176085403a8bc5006e0fe47c181670aca062a203c06d00aa27141af835d069625544b889a913fe1e4482b88bb00b608543838075006e101c23e8575136226fa02ac42f00aa1c144e6442f80aa1c14410805484e73ba44a9405580aa3e7402a84a308a201b44c0842f05de273c2a9871f11ee0cdc09482731ed2372c7b58e470f2218045ab80670c861e1c5a183df155a08543f28b1f083e324462580948c03270c264858311ea26f44dd841b1c4636ec82286910d9909ce02a8dcb08a20154251806d130210bc19b894904e626ec5ab80670c861e1c7b582dd07be2d4410a8601114109ce228894900aa128c0368981085e1c0c4e389cf1ed609cc65e86d70b131e444504273939e0cdc02d80e9042a09cc1ef81b5139610b457389c8885f0bbc4e785530e3e23d44de81290a2a149c65989c31376160c264842f1c463b7c79b8dcb070e1a442c486cd90f2217c55b90330bfe3d9c4e4445186be0d8402a84a300da11443668379066e257c3ca834b1492008c5f380f9168a24643c8901d0296052402d901111721e7e1338ac08f2b01544af8919094601b422883370f2a2d5c03386430f0e2d141ef8215042240747f08b1e8f2b0cdc381895f168a391c48c86d70f22407445c805b00ea08541398cf9006e077c04a8407059a11f45e446cd80da2d92300c0e31fc111461af85270a2a1b34228836106f2149c28a833712322924504834b17ce3dac01180f90f2240743ca8601028a0f7c8088a6d059a379412d862f1ee5180680e805b0c011e563c882150c032dcc45c44a380aa342c4e6449f86c222e2228c361132901563808054885b18bc61242ed82ce15943cf4055947201544e641cd82ce15942a14147992627220a1c1f90451027e2a380810b0e027a05ec3bb094616e202ac8a506f20154036835f12ba02f4523858309922f9c08380f906ba25e43838a5d0286214c43c82ed09ba136c2da80c907d206d45038067028d050e3838a5d0992160c48989eb144622941bc806d152a217c46b8f5f20661d143a38d210c021c9439382a30d8a127c0a181cd140e15147ef40bd914a0d7c4ae805500da0d744bc8707017a0bb62a28b35039b1c1c0a1879113fe22c402d821501d201d401b8407136240c2085c0e107e22d3462b40bd94ba25e4273835f12ba0bbc2e380bd103620d4429887914a208840858b810399042e1bc8dc702163d7a110c5872055073640488dd14ba25e41bc835f12ba244c4f58a23140e0fa45eb84db01921bd426587450e8615ec27e8113037e06d40e688b10f222cd20e6c05b042a0bb20dfc3bb0b720a743fa40bd85de29742e3897909ce0de41af895d152a235c6e38f5f017a220c43d887d104a2a3441c8a510216161c0df838314861b141f48143140d042e48989eb144604a408587c10f8a1f0c3c788310442088c3cc834b082e07345cf86c50776050c0518a0707d210b205eca951ebe371c46b82ef14ba171c09480bd08a1171e07083f118ae2af427140bd952a371c0c78f5f11ae25e41bc835f12ba244c4f58a230172034c05e8a510a7621741a588030d8a2c940a18791040e22c402d80e905da06d42dc884309470a643fa4451831e03e4273891313d6288c3ca84510446128c5328b31140d11463ca810b04422e9a04fc74718b6345c22887f70b8e1a5c1dd809f059511462a8874718b6345c22885c714f1327e0e683bb014616e262bc0e11b89015651c805513992fc60698d9e8f2b1e6c3ca878f0f8a042c040807d031e3a343928d1680ab315c03680550a520d7c4ae8b8182862cd61a586c48287019c3c889ff1162085403a8bc51f221e7c0b380e91fc600da02ac8a506f2315c036851317e20d7c4ae870702862e0402a8f5e82870de41af895d11b2015640488dd100e221c5468a5d041a082450383e9040e245448989eb14460d2c18086c51a9a2f5c26f879113fe15142a886f5099a22c43cf87430f26016c074805502be211417680951736050c1668b3497e3144c5038915114a315c177806d0e0e297464f80f917023d7c4038a87151a0c0c1a58bdf01921b144ae879113fe22c402d821500ea0bb45f88036970303e410f891506be0d2c4ae86c50f2227fc458805b042a03a45c04c9f922a0de4177835f11b225744038a8706060d2c06486c50f2227fc458805b042a01d41768037027a2fc60a19011080e0b345f84c5b891e12343a34b8185da050c5c0901098af25e4629c35d1399)) (q (ReplayFast.packedGroup 6 0xb74103810d15c603f4513891713de2e7c09a87c9152a0c240fc8b61041a1e3c3cd87e100fd043640d881f152a1f341848135043e027e025825481033da47b582dd01ba0cb45bf83bb16fa0f7c0388aaf1ee6012c032904d0cae04d45048b2d14bd01f61b08a6d0c7e072c1a580230f22289c48b89ef01ba0bcc4ca832d16fe3b3404b88b90172027c03e881b103a207c411885f150e2a340df87cd10fe0c0c2a8843680fb02041b089ef122e289c17980dd1e860a7403e83030ff2200446b87d10f4621fc3a18f61084a03ea03ec1cb01ba1bdc37e874311c6236c47087a5151a219c43f8f61026a11bc03e409f86c227bc48b8a2705e60374086858708ce3d0c16587f307ea0c0c40087d10f4621fc04f822087eb1bf45c783f51296236c1f88ec485e7037459287f911ae0bca086c361144e245c06e87990f5e1f0c3f782cb1e86207440f8467150e1f342c18b2506063d8417a810c892b040457144679036207446b8a87171e0c0a1fac1cb01ba1bdc5c78ae911c6236c47085510f4a2a34433887f07e910ee2668ab6885b0154770409b8f7e391c3df84a300da1efc04d837106f210ec360805506c23e7c4ca8703065a10b452f831d0636299c07c821f0d2e3d8473888510f9d10ee02a8b4a81371efc2518f6900aa01b43df8ee101ba0d840e589ef144e0d7421d8b6505de2b8c23388e3104a200c3d2880f01362c92233c36105de24ac52480dd03962b8c08080fd144e245c4f782f3164a1c0c52f8dc504121e3c3c9879b105a1f842338a67092a206c40e8a95151a0c2459b822914120dec68b8bd6892b1f840e58e0100fe1ec2233c61d1a26119c39287270826211468b8451093a21e42dc446789421a5c3108d130a0e1bd4392872705820b1c57085510fa611ba179c0dd03962b8c08082ef10021ff43d1887f103e353407d855105e510ee02a86c11dc23dac7cf836101ba1c0c1968a5f085a3dcc34b861d0baa119c47188df0f4a21445f08d790c0910b61968703046a18bc71e842d087639e2233c36114be289c48b89ef039603743608d130dea1a845bf82db092a081c5448aaf04de195c34484671bfe18045478e00892b344c37b861d0d2e0c0c3fe84950582205a3e0c62f0551125634b861d1a2637fc24e87250de61d1c24a8eaf0da11efe380806c8f2b21744018b248daf19dc137828c8853159479f43f597c20fd409a407f80fe072c5cf81350f921f34214887d1a2e327a366c3ef09c51a8604b8b7f065a3b4234ec551093a16e21ddc62f046a3bc204dce01077604d4184809b0dad180634b8dff0e8e0b042d48e0a886f2f8403e8134837f2a1c799406d80da342a07dc0dd1a9a072c6d782210dea06fa036c055127a28e452981cb00da1c1c52e85470aa2037448989eb14460d7407d837905de2b8c08080fd05e62c9462b82090f36000c3c98d170fc60dec3cc84290f92206c5cf813488531c9454a88d706121d0c34e822886f71c941bc86a10e86238c412880f187a0eea179c3790ff220043fe8a9511ae1f4440f8309026a0eec14c8b9f0f5e37f43f7874319520b2a07dc055127a28e452981cb06961b1403685450aaa25741ae89790e0e29742a38551122a244c4f58a2313262df45bf809706f60dc4179820705fe0b6c3ca8aaf0af62e642d2867d14d610dc07d885310ba215c46b8825085110de3e487cd11ae207c214c87d14f103ee10680dd039604d407d881b11ae35f430040fb8396037409a8be1041a08241dd8e010852238443f8e0d1566014c07d8f48885308346be8d510c0221e2179c055127a28e452981cb06961b1403685450aaa25741ae897913260dec1b8891516fe025c06e891313d6288c179885310ba235c41288030f4a0eec1818be105ea2e3c2c386cc86f724545bf8b7d0f2233846578343068222c40b3800b0d0e26fc66f842885e7294c51c806d0aaa257448a835d12f2015449e81cb06961b144c98b7f012e1c1c52e80dd122627ac51182f30f921f2c3e688d7150e207c18183bb0dee1bf45c7874317a6161c14e83f11bc50bce5298a3900da15544ae891506ba25e402a893d03960d2c362899316fe025c3838a5d01ba244c4f5813506f60c0c37e82f307e22f4a1bdca5300aa24f45f0855512ba24544bc899316fe025c3c881cb122627ac51187f90ffa235c40f83bb013e15ec2c387950d9a0854611409f83961ff440f83bb100221fc3fc88d70a8e15443a287470e4a0a7404f8d8685e71bf417982f5193602f63c787a900a501b602a893d1472294c0e5834b0d8a245448989eb06be0d744ae89790e0e29741bd8207086e214c42e8857152a235c412887d00da16d42bd879516fe264c1bc80bd1ebd1e5603882db178a2abc7c88fa0886f0834104820700aa24f452981cb06961b1406e891313d6288c6a680cd1b5e322c2718bd70f261e3c37a86f9148e0f8c1f785ef140e1ea442286471f221e544c9837915c62ba407c857b1cd6140c27e8c71086e01dc51f4795940e24545bf8b05012e0b6c532805315121a7409a825d0fa21efa1bdc35d0e0e297402a893d14a628e406e81cb122627ac511837b10a6217442b88d7104a200c3d2887d00da2c941818be1026a08842dc85b50dee0bd404e8583021a1f0c69b81bf837e1d0a1bdc0dd0396288c6d78c8b09c62f5c60086f5148e0fc450387f91002) (ReplayFast.packedGroup 6 0x119e1da8e4688a30cac6628c5c875f063403a88b086f31564335873080b31c0c380810b053e016473b85a706c224fc3ca84c901ba114453382a9132a0de417783af17fa33bc427835f100e175c2ae4451853e1e542648e77127e169c2ea8451132a0de417783af109d114673b893f01ba1e541968c0914120b0e2648bdb0586214a163c24d00be3ada161c41110be30cc23342a98c7e1df41968c090551016602c836114d9016602c810b86c2297a02cc29f0b4e1cec26a83b5095604a41618361122e27bc5138a670c5e0b1c4ca837909c21bcc37a87250e4e042c5048521075e292402c8fd6875f0bbc1bc878919dd0b1e3178919076a0cb4643823506363b9430882b9012a1aec1d7864f0ca62d145c682db05210b0e255829f0d2e0d8406e879f058626541bc82ef0f7e12a43a38cef11c6237c524880f10a223647278bf485870a7c25580dd0f3e0b0c4bd8919144e27bc2ea861d0d2e04a42d383b5065a3da47238b6f16fa2dfc53f82db096a0dc437e8d130e8e1bdc37a87250e4e15ec22887f910a6221445583031936081c7bc82c688a3187454b845119d6103c10f84f91a5e321456f46fd944e27bc48b861d11be1bf44288a0919d6190c75344b592322dfc16d8b6f14fe2e346d98caf1a8212d4474479f8b4e148450985db141112ae14f83b50f5a0d8448c893f14ce149419b8b451ed2391c62781e3203a053c02d88b90f3e12aa3d6c29f076a0d8449f834b0a4a0cdc161802312f61eb47b4410b85de03741f486231936042c429885d10b22a544018a9106160c0c2f880fd041228a2270c2ef0c5e0a7c2708a090f5e238c4078bfd166e29223d7c2ef01ba0a7c2d387430e8a1a4434a8c07149213245fe835f100e1576546886e89c30bbc06e8a2713de245c21083e90c461bf43a187450d2215ec27087af09f6201c60a8bfd149113ee5438a8d16d913863078c8908363d4c60a44a98e4e1c9437a82ef0baa187434b85fd01ba289c4f7829f0b4e15ec3c48a13149213ec21087c30ff2214c44288ab06060b1c1af86630bde1e342ae84e0858f17c436986d107de0b1c25447c3952a1144482830a89f7282420e8c9b09f63d34429478985de03745fe835f100e2a343c447bf85de187451389ef122e344c47188df0dfa203c4288a0906162ff45fa852101f2393452446fd87d2037447188db10062a344438c9b1cb21bf45b647af9912183a3d6c791203a078c0a7805b0d4222e23cac5a7142606b452446eb83ce2cea372ca7f03111a860b18601030d1a7e0388b3a8c0315842b6891c8ab715b40c6405d80ba31da299c11b1f31141e3208a931a3a0252269c8471f5d12ae55c814f0292018408780948947045c0a6446980c2053a233ca97154e343a21bc64115f510b61ec83dd0c0510962648f648813187c79043f58e0224f21ddc463196d0bfe2088c631b9e1822179c47d006d0a7e39d83b509aa01b2107c02f0811047e5638b8e8137333c2418cc105662a82040cc631a5604c2036c05500da249c4de89b711ea27144e080dd0136273c7b48f6b1c8e0da408f820705fe02041b8820f1396273438189c70412083457f89b1052e195c1468d4111850a5e2a9871f15e61cc472d85e707de232446787cb10f62adc42b814705e6132c26681c90f1e1e6c3d88849054a0a7c3de420f80da015449389c51382026c08f89cf0aa60bfc38f80dd11ea26dc4de86c1139a1c0c4e38209041a19846d88af30e62396c4e185e70bda0fbc1f488c9112626ec55b86430a22361461289c9065a3df2040c9cf05fe081c7b48e471ed61e441b480dd11ea26dc4de80811396273457f89b10e06271c104820d052e195c32e828d052a230c03a8533114202e410742978aa61c7c47a89b7137a36c457987311cb6270c2f383ef07d2232446787cb10f6236c4dd8ab710ae051c3a187450a22132c26681c9037a15ec27c879b0f1e106442487b10d3e2722040c0dd139a0eec2a9871f0e62396c467887b11b6215c040411f80aa271449389cf0aa63da47238f6b0f220da41ab871f01ba23dc47a89b7137a3d440df89cd100e21ec46d83f513962bfc31f842506e20bcc38189c70cba19ac2138389052e0e1415289811b760cb44e1831d19a2047c04a8ecd1141109e06e8553037e21ec0e486e50ff50e2657083890f2a3532212c63f0cae1c7c47a89b70e861d1434886490dd612642dc81c90e06271c3358d010d460a8c4e488cd1cca26021fac055124e27144e789cd0e3e3d441ddc6611d510dee3ce8d01109a3e02179c587032237ba165c667195108861508604828f138c2dc8135013a11a421384ab00a604363d6884c81f70cb44c0409b80da1c044e640819a9a23d44db89bd09ba1bd43a287430b0e1a6c34a80810fd626ec2dc81c91b71020626e8c8b0dea270c3a28d130a2215ec0a3406d8f7e01b47ce407f8ab604ca03ec94b09a62ada036c7bf094601b43df809b0696008c1b08a6d1f3e3da47b5807d06e20de44ca863f065a3dda03ec7bf1ed201b404d842d03960d2c0118f6b0f220d741b08a6d144e245c4f78f9f01ba015431f82dd00fa081c17f808116ca2b8c24a80fd021a3d0c03f8a85052e0dec14e8299119a201c4068809151a1f4443f88dd026a03ec3a1804b0036345c37a82550f362f4c11c820907c617f44fc407f81ba072c1b08a6d0c7e))) (q (q (ReplayFast.packedGroup 6 0x25c16d81ad14da188c1718a5503962b8c27d881d100e1f2c7a188cd009a0b0436581fb174113ee06e8a8d110e13ec72c42e38f2224643b38595145a23fc41c88b8835b1e4448c86c1035a18fc3b28a5505c6283c0e5871909e22b8c766841d01f2294445c481b86c2119c5a28a7106be257c0398f3501ba245c43b891913de289c0a88059025236cc1a088731a820d0c00c821504ba099c13781cb1afe057c4d88ae3012a29b408080fd012e1b2c40d8f429537019416d8a8904aa096c3f0846494fb14443b384bb0b2a29fc2e848239c4236ca039c91907462dfc5be8d41195e36cc1a180731afd206e40d881d10462a545438a8d10fe23345928d4d1c1a07e47ba46cb839603740a88ae301fa040417782c10d961e645928c5716812946281859b123923fe10a8075186229fc145829504de1a2423c856d11d2173c2cc80949073058c3008ce1123a0e9441c476b8b3613f202bc057042a00da254c9150ed6365c3a987570d6612a45b5487790ee220e3808d0690ef2d8453847f3812a2dac53e46cd89fa384428144b7865a1c72254c91514fe29443f98a9a888f035c55a43f9897a2ec21dbc20b17c50eb62a886cc86231d541888d0886ef06941d641fd87460c6a0a8c05906c2054460f8a7482a307f4380815086eb1d7c681433991fe3e241188b7d1a820dd4514875b0eaa1d842d141fd876e05441af835d069607f419c4375868209bc1a1815f09522d6c7c48ccd0d7208f412180950eaa1ccc557433986e224544c9895d12f23e4c36241fd82a2037451183b502520c1419c82ef06960d741af8371122a25744bc86c519c21e44458807503fa04bc3e487cb152a2a1c1868b25043e081c6738c31156107f61ae897906961b141af895d06e233843c888b10e0e297400c89eb122a0c1c177837506e22cfc1a0815f04ba099c04a8097174208242ec830303fa1ffa179c75f0eaa340c3558f9082a3342c1b0891906e20ed47b48e471ed635041a083431b6609bc133815f1afe02540a8807380e605cc179415186c224641da8f691c8e0dc41a1815f1ed60d041338095012e36cc6a0826f1afe0a240a883b71a16289c48b8059132a0dd41bb87b1088e265406e812f02060fe2223c019132a27bc48b80dd0f921f2c3db8a87088e1e3a1fcc0971b6600644ca89ef144e0374097813517420fe44418803088f111c59243f9809621cc5248a6d144e245c04b879d10ee36cc17784b707f2111c2c68303157a353225bc87314da289c04b8db3003209bc13386b90eb615ec7068ab2888f08245b043f98b6e383424c8a0907f2111a144c34302be0d0413380951a820a2466f84b715451b2e0e5880110fe1e8c3e887f901ba01643654aad8ca60acc35c49ff92be15b452a428f80de0a3a439ca4914aa27fc53841cd8b360732365c7b510e6353409a8d6b0b1a16dc7068ab3003a137c37a86f90d9501ce039832d13ea319c414c47911d10b8e25b82e310512a9e6e6871c85e701c402b832d13ea08541798bc895471f145574a43891a290a0c8c1911eb12a865ed8a8f9bb61092542cd41001529e65498aa28ceb19d44bc4a5194fe15b454d4a43891638145084a3f8d2233c2514c653055d27fe3b38b6893f3359438f8a26937f0f742fa494b85461d0a34fc18b0d3e061a494cee700ee2472107c47f041d13863c8889c875f24a41da83af12660d7c4a881e309c215bc1ae8f9712da1e44816818d0d4240ba495c00d000a22ca270c3b509c23e72494c73b076a015414f893292470c24185822504462e82482cc9d18e1047e081811e914b1e44362411f8b06047a437c9750f22247444e44ab8c3a12aa02cc86f00b20ebc7ff411f8fbe2ff408f8df090df1c0402c484d8ca20d1a421cad70a85016602c8d0a907301dc372482182062a5442f8820906303bc0c648298cfe1bc2412c0e701de22ea02cc70500b120867228bfc80b30ed402c8f9c903f12cc33f8d8281cb039481b481781da3ee2406c7011f39202629280548ff715c42b1891c8fef010401f86068feb18f47de47f38ac231c21d7c3af166912a611a8322875f0d7c27083af02521cec26a83b5053e01644ae87f30ade24543c884a90fee22c403a87f505b60b3404a8a7f02be06223fbc91502c633841a382b104de29fc1d881890d4206cc03b8e5d18e11fd648a821500ea1b5c145829504ce1a1c53f842918e112a62b7891516fe12a40f3807105b606240c687ef82c60cfc0798031151112a66a08ce1122a2dfc3c884a9195e0b6c4588f8f18c11f4e2aa87d28ab7338444e43af966a0d7c2ad84e100b20a7c39d83b5127a25740f1856f0fe627fc3c881979f920eba0cac8d7152a065c0ca8b8f0615156e59a87ef06be138402c829f12ba15bc2ad87f386ba25e23f7c05912791fae2648d848fc318c47be47c588ae1f123e7c61f1bad1e5631887948f9b11dc23c873886f7212c1bd47c798b62dc23e2c0871d351f0e30e89228f7f0c947fb47718c421dc21eec3dd1b251ebe7688e7888bb187c22e47ad8f223ca23cfc61d1df50e7e002839e8937003c24d47958a26303a3c4c0411a211bf60328e408baf0c9c7f541ad8a1a06b22aec1eb19710a2633e82888ab724543c88b7f1f923102270c0591a1512d616680948957344c2ea8e3489531e4448a8d4106823384133826f116229fc63880750ab5) (ReplayFast.packedGroup 6 0x1c744e582a90e0a01b41238d4885530194516871d065a26044e2804b124e272c47b87050e02270403689cf01ba0aa44e1858901f22b5c09887c9152a236459f8e468b131b3427f85a108723eaa25bc9cf01f61e941ab813113323da437280f916e61622154c0dd02062fa4718429790fa2b4a07dca2d055226ec61c84b713960aa44dd863d052e28b447b812901f61c0438280f301e203040618b310d9a391c372876119c20d1c0d9826719be025425e86ef0ea21afa07dc0fb103e04a425b82a913760a5c51689cb11ee12e4092870501e603c406186e50c021bac2e941258e02391a07dc9c302521c0407d8e47052e1c1407980f1024a23dc41c86e481f7272c15489bb145a1c144e0863d096e1c044e7871d138a1cbc718857b10a6217c67480fa896f0aa44dd82970a36149c29085111382249c4e180f300da0304397857b096e214c42f8ce913021c044e7835713321c645ad44b7938212dc4e2472f80da27044e2840b096f38c4593440b945a214c54a840b13320d5c593440b8eae0dc41d18f4685533aa4154840b0e0a1cbc25b8a2d139618fc3808a9b197a273a25bc421145a272c295863f096d1cbe382840b139628b43fa82a9052e03cc03680c1065a1c045ad8e468817260415489c508420a5c0648a2d139623dc31f840b139210744eb872f13863f6c38289c101e603c406080c30a0616842cd8a9305de1c044e7855317ae217442c880315220c0c42a8e470dca081c32b83471792230a397c61f0baa0bbc06487050e0227044e783e918261cbc45b44ef8206217c4108df71f7613ba4ebc2a9103d102e154840b103f1c14036440b939628b431f842111ee1abc205841b1fce207c2d08a930dd21c5c67e86730dc9207e4e586af145a1d4a205cc2f13950ec631f8055066e1c746598c2e8553272c73b8421052e1c0c382840b1382271c06489cb01e603c406187011c8e1b94300881f123a275c0928d411cd60d1c4e181b30af6099c55083b105522722372c7011ed50a5e4e58297138a1c04015803111ee3dac7238f6914a226c461886730016059c37242d18a420b42319cf1513950b4631e8bb6852f2c9c52a82970e5a3daa14bc4d50e5a00cc0158025006203244e5863314fa2a8c078863f0b4e135403689cb124e26044e3827b0aa600245168aff07be095410f82971bb22f5c4e189bb0a221f8411c8bb505a20952036c06d13a10a5e10f827b15fe2604177872d003200244e588f5137a26dc429885d152a200c466830306e2391c1048c671862195c11c829716662742551c0e91ed129f64e58031004a29f254dc32f00aa1c7409c8b5a8c6718cc65d4a7d865a0f7a3fac32f0a2a1c7431387f494ab1c144e04a5184f62bfc6334a2d93963a843b28e9f0e0a01b2445c88b0e6126fe390865d0e61261e1a08aad0ea923fe25e86ee914f160c277487384ae096416e821c90470e3c66e481d856a0efc128481b84de0b3c148480b9342099c4c3478b8eaa1d4c7f38371074615ec4e18df113011b962b086e48ee7035c78c476b80b228f402689408ec3030c78d468b88ae118c345468f88ae118c347474f96322f6a365c4eb09d2041c3c4469f8e821d1c14d8dfc893708b424d459d9e3a052a27dc045167113661d1838d14ea01644e744d183da3fc402a44b5891e229c35342e385c61c0424344b182461daa254c5630b39100603a8037080209bc145448785c61c140268f9a88f7198451944678d0e3ea2147c215051d0b8e1718d0a886b39a425a825287732abc3f943398c8625a2179c70512a10b8e0268ffe83f307e43c542938cda082c78541cd8e0a25b2026c04d00b2073453941fb841a2d020e6c04d00b20ed43808c20839708c41d48322835b09bc355865482a315442a384d9137d04962c88a2c80e7062c0538186809b0134380804d0e5a04a40d6835f06ba0d2c4ae89790d8a21dc0398a47024a13241a586c506be257406e804d02a20bbc7a281fb19de201c40581b503960ee42bd8a87151a21ac5298b2517a612a43b08fad0ade173c2f68cab14d501ce3c88915039a01cc2ba868700ee1ce41498b6b0e9e0b6c2588c671502121c160845501821a7a160c4fd086a140a149c79119c20d041a1845504ce057c23d8c6683f7040c57141ad809a1cb40a88129140e03741af835d069625744bc86c510ee06b45238bdb10a62a547a281259e6a0e8c5be8ce105e6049419c41ad809a1cb443b835f12ba0d2c362835d12f21e4450389eb14462454489815109aa04a40e680730aea1a1c1ba873914d61d845298531039612840d68f3507462dfc67082db18ce11520d6c62307d203741778ae309f603e441b8d1509fd01ce3c8891518e224741498460809b0d8406e835f12be21dc48c8a71168a119c0a8805900e63cd4177804d149213240818bfd19de2b8c403857b03962a3452a87731936322c3ab8a090a8a0e9429084d0809b0d842338b4514e20d7c4af80731e6a0bbc38180dd10ee24644f78a2702a21354094804d0c8614440d683a516d629f404b80651536295410382150fca072c592841915c61fe440087ff14ce03e454a87a31522208c4918a0f07e2187458141ad923236cc1a08343042a099c0af8a9b01290136273836108ce2d14538835f12be01cc79a82ef0e06037448b8877123227bc5138151025228241f4881b16d6)) (q (ReplayFast.packedGroup 6 0x144e654869f0da50a7e2898c6a81e33bf44d88a350eba24e402689c901e20a7c486835706d226b44ba8a7d076201c403a8b1b19c203ca53ec0f102e6030c0af817901e62fe40188cd707a105ce0b9880a85bf0f541e782df16351d765018efc853f169c14f875d14ce280e1ab836906d626b44ba895909c3038c07484e0853f26c451a81ad14c6286c4f1890b127203c402689c90eea1da45338a690e3e154c1b4897514fa280c14f83e7119e328452c429f9406032442b829f09c529f64d88a35127201344e4877514ce1da41ab89ad01e21c0c4e84a2d809a275e19989c893a30da44ba8a690e3e01344e481ad14c6243452c86611ea2081c19986431e1220c23aec7750eba01524d8c9b1135a0d5c7c349b1936225d4384836914cd26c64d8895906d63e1a4d8c0ef01ce138245bc791121a1fec2b88563113a3dfc03a881a90632c6c4118ab08d9b20840f289a116361b32410c3cf07aa0bac58d4311866a102a0d6c90d0b4e06b44e4882110620c445324443866211f2188c2e70c7e0ccc38e8f2f079a22dc0d28b531636025415a82b919ee1bbc2218310916f022404380ab1d0e33da41ccb531ff920c60d689c90efe2992410c1ad13920b9c486832510421de4533836b06d225644ba8357135a0e345b78ea4904306b44e4882112b206b44e4832505ce0d5474a89ac9043243478047f5897a022432086ef1cea0fe23f0c76d17591e2e1c68f388ab701c403a8b1b0ab51d864d0880b04ce05d4148474f866a147c38e41ad8b4e06b23a4c70114c90dd63b28b56853f0fa458741ad876a3dcc1af834b06ba25644d689750cfa1c2451a829f14d20dd42b28575035a3dfa397c7230a921cc2388c027016d1bf63948ae4836f04040db812e8dd71d3c67a46e585a60f32366c2d707991a861f38a028cdb15545f6463387aa0f3c1cb8c6e852f215c14b460b94d201644e44601869626b22c4c16710dd14e603a883088ff1da43ab43b190160622168ca9f110e1c44292870508fe27ec16886611c6e1422168c705146e0b441d8447f910e2a34317841b0c2a011c388852509b6138c37c84c901be27f44a9847f192a2914284c6610c4617c223fc33700aa022c235c3570d8910367238f6b0f2211ac3c8818d030e01d40b188a087ff019c3188256861b188c0b7c06d139902ee03385090175050e31d83fe810715040b7402f805e11fc206401b82060374177885310ba2a5442f88030f4a3d141868c63060604c409781910542006c04c8ab3010610443f18142896f0bc43948ab68963044c27f428587320444142447d87aa0f340f58b1a886f0cd4662877f0e3a2afc09e8115175e0f4a205c63d16790b463828335076a39ec51b8b5705ce18fc73b8e9905a10ee65fd8a991e150c4638b8edd0dde0f4c65884c285a30f341ea8ff105723b72127c24f08890b1e10f88cc858707fc45e424d8e0a29ca124c85f11ae2bf20d9c69101f71ca46c8406d945a01b44e58af90c7e1c6407d406d939623dc31f871d049206cc38285150a1a26ec38187011382249c4e289c7139e03741f4855300da2f5c2788859139220ec548861f0baa21542fa86570cda0b1c57f804b049909264e182d11376106c188892704921c143818e3d1382271c4e480dd05850c4616889bb139618fc38e851f0a4a0ec44e089c50e0227242648703139e10444e3855307d2187c26d87cf10b20b1c41d8f8c8493270c4c082d11376272c31f871d02521c144e0852b0b4e1c0438189c71b960922168c9cb0c7e1c746048b3d0a36249c4e089c500da1c044e78e3110a6102c42f857b06ae2e5c674899901f22d6c4c042c7840e082c57f825a8367272c31e851103650aa606d8ba2849b3fbc37841b3945a1c7419b80fb945a1c7449381b301f627144dd8a2d139623dc38287010e0627044e789c701ba154c0368bd710a6217442c832d152a217c4018a9113022c941778e471ed21b94103853905ba26c44e1824d1392107442a84f90cae16841dc424d8d5e2d8c3c58cfc81f706cc4dd80fb139623dc38287010e0627044e3824d083a312c7238f690dca29fc3c882dd16c61a844508c6700ea19fc0c6856119f9093631989810b4e249c7238dcb0dca09244e18c7309fe13e456b81b106863dc41a3424985de0fa406e88f5137a13245ed81031b6e214c42e804f152a1e947a2830d025e064415081d083671c14516871d065a272c0d98a2d0e3a26044e0892701ba12e447b87030552270c3f08249058e093454985971856068c2e8424d8dde1bc47568009006a095415b82388493272c516871d01ba1c0c4e389c90baa0aa44e18701139e12e447b82d1088a012c02f80650492093420784b70dde226c47186910c160c4407c83070d9a16242bd89d10e3e1d22188c0dd139604c43e48a9511b20dc47238f690dca0d046a089b111850aa625c810305520f8c16884450096103c04042a98992137c6db88530096217c632843683671c14516871d065a249c4e289c100da0c4451689cb0e060aa447b81b30d561acc3008a93012a12f437e83f9089e107c756847d000e12c40054601945a272c3008cfd095e113420f85a11c9213f2300ca2d0b3e1d5c1d38124836728b44e588f70eaa1d4c0d98a930dde12f43f98124862328b438089cf0e3a272c61786af1a921064188821f138637644c042a9945a) (q (ReplayFast.packedGroup 6 0x2cea1b9c0051635087600286be812b001404a41f586d629b20ddc00518dd030e1178612811f11ec51b408d800a11dc240807502be05dc5fc8f6d052a2a0413387c5012902164c08945078e2642024c5870fb616d2023c0d51ba1011638484e08087013445f8709093d00e632084bd0375003e359839b0eb100362a9862307d219841b986f50df2222a002c00d000a003c48a8039117613ec02380490c86206402188b305c6228402287011172030c3a5889e808b245438a80488087003c002800d007222ec27d89150092190c40c84a1008e18e444085d50c36023c04680850086145428f871b113e2bdc6f2841107d2132430088748087245419b800f000a00340248643103218e4440804709f600e445d808f011a02140218045029a06d4350870103ea22e45738af6809308742774047922a0124023862f0c290d962fe836485a317f43fa402785a2009a4e4c5fd15590b0e1618026930f17f44c343ff87fe009a4dcc5fd1a6126b67758026885f10bc01342ed85da009a139c5fd04e525d6813802692cb2c740134959a002009a49ccbef004d24ae7e380268dcf1b9c01347958f2a009a3dfc7bf004d249662c8026917b22f401345018a02009a48ccd09004d1f063e0802692232c14013490d96c6009a485cb75004d2426627802692032b44013474d8e9a009a30bc617004d13c6278802691f7321c01348f98bfa384247bc925004d23be4b2802691cb301c01348c19c7a009a2c5c58b004d22de6178026913b34f40134237846e009a439cc4b004d0aee15d802690df325c01348639596009a3a4ccf3004d1cd65988026846708cc013460d8c1a009a117c22f004d106620c80268d631ac401346b78d6e009a35ac6b5004d1aa63548026846b08d401346bf8bfa2302315c62b004d189631280268c5f18bc01346318c62009a316c62d004d18a6314802688cb17f423246b98bfa1ae211cc5fd0471186630c80268c27184c01346118c22009a30ac615004d183e30780268d5f1abc01346bd8bfa1af220fc5fd083d19462fe86be8c8b17f4322441d8bfa1072313ca7b004d156e31380268187156c4848623094224540078005001a3794208887506661da4061455b922a18e410e44fb8ca224421b9c3e90aa634d41b984da83eb245404680850086011428f8b4903e913be48a87011f3d08760238043122a0ccc12c82d904ae003c00287030439030e48a87031212198427d80270186011c02184ef110a22ac74782071bf21b6227dc9150092011c31786148073245401c850d0e9500e63288911122a24043828915018623ec01c800f000a003445f84fb0a42149447c892b01ba006c5ed855a89f7003c0068005117e2454021804509f623dc5918eb31caa24ac47c862f0c72009c48480dd1b8513ee007800d000a22fc48a8043008a01344728337029a13ec0f180f48d43245419a870500860014022800d029a13ec0f080f48ca324540238043001e0014006863f0ca2228417188e5066e1c0c4394651922a18fc023804306662bc2305c2d907a101fe0e4807e864703646e240c3818623bc1928ed0818723bc0238045063e003c002800d114223bc19188bf009a030a191c709064518064318de91c05156e381890886470c8c1ab8918864723bc047808d010a31542ad8919010a023c046800f001a0014022804706460e344508601125601343848af68c0301140238fc48ab701140238323071a1cb47cf44e1917e0a7e02683ae81870cac47240838186020a013c4e113920a7c0138a4f121a1d245338a0306d20dac1ab897512b226b42ad8a6513720cd45fc8e508b130cc423e83cf05ca2c6a270cbff0c020d748298975053e009c52781e30ade13840c6818700ee01d42c4436585721afa14fca6512721c04533829f05c62724199890d06d60d5c4e88958853f009c52787810ece182a0d6c06702323fec14f40f18732368a013c1ad127203c4486874914ce3dcc1b5835706d2280c4ac89ad12ea07843c8855b030626e429f816317f2227401384811efe09bc6564027921a2fe42ad80f10b4e22dc14882950aee099c0138477016e02520d6c36501e21cd40788a2d121a299c1b5835706d225644d689750ab61a8424081ad146a158c7bf886f0ca20b3c65641ad81e21a8424081ad0b4e13545d58f6314c91a860788a2d14ce0d5c4d6836912ea0dac4ac8365116e28d453287690e0629a40788545035a298c50d89e312161a821b2c36514c928b64e48a591ee5275e1c6834086cb0d9407889d712b228b42b983331ee528b61b28a2d1469275e1b2835f13ad2966026835f146a15cc4ac436586ca1d2453349d1811626b21b2c0f1121a1cb47b9836b06ae0da44ac89ad12ea0b7c0bb880a8437190c38e40f184361d245338a6501e224347b9836b06ae0da44ac89ad12ea156c1d8818d034207945fc8b1b1b79086e0d68a630e92299c5328a99127203c450d89e312160d943b48a6906d60d5c1b48959135a25d43828a350aa6156c10d86a194b22744350455b8f2224342ad421b8f222434773818d113a0f244d0821b1d252a665328efd01e20d945328335121a0dac1ab836912b226b44ba81e11882061c58d815f17f20f2a1b2c36514c929fe0308fc094fb0854618475d8f321d74570413d9fe204f458a40f181e229924d8c0670662096a3aec1fb1a9d) (ReplayFast.packedGroup 6 0x7740cd458f8b1e066a2b0c5610335157e2af819a83df07bc0cd450f8a1e066a285c50b0335148e291819a8b8317040cd45c38b86066a2dfc5bf033517162e2819a897f12fc0cd44bb8976066a25cc4b90335165e2cb819a8b3316640cd45938b26066a2c8c591033516562ca819a896712cc0cd456d8ada066a2b5c56b033515a62b4819a83c7078c0cd41e783ce066a2b7c56f033516ee2dd819a8eef1e0c0cd476f8efa066a28cc5190335159e2b3819a8a4b14940cd47678eee066a290c7810335145e3b7819a8a1b14340cd448f8a2e066a0f4c1e9033512363b3819a89171dec0cd424d8ebe1ddc12644898ef20b9c221448788321852013c0271445102e290819a80ab156c3b288b719661c72013ca270e5a009c19b8333125e121c4de4027881618bc013892f0e06285c02a871d0e0a283406e84890336148428689f71422290c6ed8bda891301344de80dd0e3a102c246848f0aa62bc44fb800d17ae287c42984f111ae3b7c5154055960a2b8c0cd872d009a154c4de884b0ed221e451588d713f1009e57b840b0e0a2834317805516ae1c747ed89f70a4a0fa4521819b10c2154c01340558e0a28343968ae30336154c2448a2b00aa1c7c4fc877f11b6287c54f8eee89131da41b089bc8817288c57b8ac1091e122c24485d50816287c330861d1121102e5118ae7066e2b0473b863f081609343d08f5a881718fc19b877f08161d3c4fb8ab914191e86246848b0912147c28a8525141a28440cd855309921e8257dc3350ed22cf2573c92f15ce0b8c4de4ae795ce24bc560819b14460ccc57e8afb13ee2c14578c48d091e122c244855301ba377450885110e3a1da45784afb94462bec582c70514192bf6247848b0912186c31f8639143e285c33085d511212bee5118ab915ef1c0c50b4af194561c7c5754ae7925e288c3828703141a285c02689bd1d662ae44fb4ae581161b12571ca230ece1e04515805913792b065118a278e02289a55cc48f091612242ea861f07d2380a544c1bb07a9207e1738824849b015440f8059049a1daa40fc81f139929f60c88e8a859f0b3c1454a5383aa222c3a58e9284ff09fc16749c58ed20e641e949a985b60b3404a497185b63f024aaca4f04622f2c58a46279572189a45dc4191c2d066e0cd895506d62b020cdc9711512271416c817115c626a445d8a5306660f540cd83ca917725c43c8888b1016058c0ba8a7d11752b8e1ab8ac080e701cc1e3818695a30cac0888b5a954719047364a8986c22b0218ac2dd042e2d0c31a831494af057c04a446983d611a223ec2e708f9231e24f88c6920318c4480497192e20da456043278c622a8a0d6c32703590c5618a8254946308d41928c4913b71afc49c498d8baa22da481ce91012920961988c348fdf1c74659861485971abc3aa419b92aa0dcc0f28391071e1e44038819b0306321419f88bb042a2a220cdc7ef0a8a25543c88ac10726295c1b98097071a26341b8872d104a28c45d58a5315a21dfc0cd8da109023d8a0cdc2ef01922b0438f89db1206081c18187f910021ff454a88d70f46233c1858c450e861cc40cd8d6905951fbe4aa837300e21e440f2818d0762415c41287ee95a70b3c3a5828102be0ec2568ce7d1fa6016452b49e38d5e1d4a282c5050e690a9e19282a68d5318ac3bc82e70ce21aa43744395866208b442389e3072a1afc5a88a4f014a02bc6344acb949e0532563c3850d3630ec46641c1826a04c40e08ba0817702ec20e8dd495833b245294abd824606bc0d183d094070dcc1a142a7871a0d045e080051d2a0a9c501426586620b9c13283cd072a293a55cc93900c21afa3f0c6bf07a50cf61cc87e085d70c9c6764265864e0f3c1ea82eb0d7d056617880e101be034c132815906792ad610f82471aae0c22190c33107820c840dd4ab1865624e21ffc32b046a0ffa1cfc39f155f045404a4aad896e22147794497892e224a551c23700c61efa54dc8d70a223d2c316890095330ccc19b89cb05c624ea549c41118c63b5442a49b9809e306a147c9c913720a3a540c85f152e3662534c35714d226ba53dc2df08fa07643a54a7985ca31a20b6c01104d61e440b64a6986d60da44ad879112ed299e0dd83ca9297293c634837313d118ce4a588cc81270dcc04a80930795001600286328b1300142c441ad800a06b209ec005027905ce002817285bf001416f4831800a20c2366c0050d9920860028820888700142214839800a20e23b0c0050ec10ec600283b089a30014268481b800a206a405c00510150df6002837c88fb001423e4289800a0a223f9c0050fe510d6002843494cb001453c4507800a141a0bdc00502f5298e0028cf690b7001442d4959800a256252cc0051885293e0028ff0946b00147ec492b800a24aa3dfc0050f7d022e002808a945b001476b4a1b800a3a92501c0051775278e0028e1893a3001458844f1800a13c24d0c0051df124560028e3291df00147804405800a1012096c0050259231e00288ee911700144d04841800a351211bc005046d1fd60028a928fb700146a14759800a231a3a5c00517f1117e002845e8e2b001458f4461800a1182167c005059d115600284548d7f001463a46a1800a2c5a300c00518d917f60028b6a89f700145a944ef800a337a270c0051081127e0028bae88f700145de43c7800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d944d7814c96cb0c841188a4f0656045418b8a66955f293c1958469155e0522190c32b064209444d7c06108a31afc2284959969e1b12193c32b064e1afc1c683c100c21b14128825b045a0c5c38d8fcd0f7f0d544ae4327827a0cac5e782c3822a299a11bc0e514710616195823512b2061411b8250830b061411bc061046d06163df862f124a081c11a832b1786061410882c30d220c9c38487bf0c5e0b3c474c6c50c4f0d5c538432792b20c9c3868b6514ba281c51c897916de199447882ad0915061611a832b17862ac41cc831f022208dc0f580890f7e18bc492820712b2189c167832716d600c4016821511d2053c5b686bb08b2118c2608bc70a3216fc0c289af16df281c52e8a47147225e44ae86eb81be1baa4d7c9af12ee0d644ad4b6d846a22f25b5c4610d7622f25b4c35713552d964ac862714d52d8e539895d140e1b1451c8a470e52160c2aa84a115d511c6238846d08552d860f681db01291806026864a86ef1d4c3ab86010bfa0ae41bb4b5d81c633842fe83a5074e077c6424501890e14045a6c21f01f2307258ec1a501292c462e785cd097214ba569c357127d1cf62918c7a8c971c241d745ff957236ea20ac8d70bfe10546dd882d0e4a20aa2ffc73d156e17fc3254a178f22285a325c64b082a20bc42246cb99d2154c49f42d385a6293a211c0a10992136c21186ca93f3061c0158188814302842da4613843e0c1c6f586128bff235c42f85830df213a437985ff1b75260e033851d029d028605085b08f5b365467547a7864a122c0028b1d03ba06ec1e64649864a0b9c3248777079919263bb8b1c82630dc41b98c450e860c2404b86490546340204cc12f013204c23c6c62d15f51d861e7839308d514f664085250e390ec63c687a6859f0c9411a8f06804b1cb41ab836b1ede26d4012896084ff14845714203864a0c720b9c37307a100963c8802508b2118c137891d10ea01d410a82ce804b09fc569820302e60094787816707620a0e0388a02804b1e4403b818902c6057c43a80311eda009414a826708f202dc04a420384fe1e443d6880b02ea058c1018a5284ff2d8c405827f09023c3c29e82831f9e27e40c1428384fe12047878983132e158432b8b6310162d8451e8b4d14ea15143c880c903022d044a082ef14e61d8472d8b53100e081c1678283066638bc31c8ab5956a096a3b0cf2f162109fe13f8da106e60b645ae427f96c6202c5b08a3d0a8a1e44103827f0ec20dc41b98391071a29cc038899703060324018887501c603044a08b250ff2200454a87a31e8a292c5b28f0f0ada11dc2d280b71832282c5eb821714c12d962a2853d09fa14445058bd7184d2d8e0b38b651e1d1d8613f876116c60f2a5b2c79102c6023443a4b63866629ca5b0c5710ac63c3a5aec791052a01d4670887496a7154c06e8f510dee287460247b1941a387c3d84b4d8aca40ea5a5c6bf182e26822e2c7770b892d1e1198b4696932a344438db48a6704440718fcb0a6602525a0c0e901c621d223ac44d08ea112a59dc5951673143427c484b8c7a212a4b2ced91a4a3d3a492c925022225922e4c57b0932172259bc19107152cd60f3809496670dcc1a049a3872e268a598c9e30b16168a462c55f0ad62312168c2e905a12cb635f83cc9647025c4914b1f8c86102c38e4b1d8d7e07c4002415582a605545454b1b873a06ea58cc2dd17612c5e14a828d014e2bde0d28af69623115c2318688961f106463f4b0583ba07c404a4ae78c821ba23f0c3330efe2b9c4a886cd0e023e8a2e2c4bf0b8a1f8257ec4bf0dd92bde158809495e31904425425580ca0952573c70106d628ea571c2df079a07c41b94ae18816143420d4a17a05a1e440c3818d02c640ba039c16700e50fce0de8a1684db029412841d187e6014a0e0c26d0cee0a3204cc09903a1009e01381c08ebb009c3ae401b804e006a560c0271abd1a7e013869e82a3009c0a84a8b804e2a2a491c02712450e2601383889573009c6fe43dd804e0f720e7c027039d1fae01387ea9567009c5b64a83804e2a0a54fc0271a2d0f9e01383e694f3009c7464a43804e37fa267c027099d0e2e013838a9457009c6dc486d804e21b20e8c02703a1289e0138d729447009c5704a1f804e358a50bc0271b0d1e36013878c8f2f009c3cb482b804e20aa424c02710911e76013879c8f6b009c3da47b1804e1ec2422c02710891e6601387989423009c5ae4a0d804e2e82497c027156521366a58a38890b12cc2e94179891624ba0b5c17900561214079816b109a004a4fcc07106e527de490804d12cd27160ee8094937b12fc27d499b8832266a4aac5cd01661722497c56b0e71212e25c86f0903f08bc24347a18a4607bc2e945139b12144a3c3c03f20b11e1619889548c4f0cc431343b78cca0eda3c1c641103d1e0619489c48efb069471f4469866211a23bdc1eb14f100161928004801f1db400743118efe0c42268c08909a109363bc824c8b4f169c3c345d18b4e1e12294c5a70a5114c62d385308a5b169c29641f38b4e07ca2bcc5a70af115de2d385768a57169c29544c38b4e130a263c5a7098d13062d384c08b4b169c2d245a38b4e168a0cdc5d10335172e2e5819a8b9f173c0cd45cd8b9a066a2e4c5c90335174e2e9819a83db07b40cd41f183e2066a0ebc1d70335076e0ed819a83bb) (ReplayFast.packedGroup 6 0x20d44298431191611bc028854f0761033e19581190222021c24d80890176139c06782351256339c5b5834b03fa2672067c32b02320444043849b019e22c4076c2db02a5033e05d84e7083e0cac08c811101f2053c043849b00b209cc06780ed1ef6298444087050e3a339c519861b043e0c5c3aa869105fd03b605d832b0232053c02c84e7083e09cc067841101920444043849b05b6175430f828f205a2dcc0768ecd19ce01bc5778a3d0c7e0c5c05b8701146e126451d8755011e1a44448428f9e3e10241038e5284e712ec321844c819f0444195808709360b6c0448819019e282c673863f091a0c5c147875482a73b3403780b70976054a109c039006a141a08cc06103da053205dc27301760464002832b042626645e88b5b1dee0e8404a806109a2053440489cc842702ec19581191652001419d83531f2a259c1098f8b114102ee1a5832b02322ca405d8b551f4e084c7c5899c81770d7c1b0832b02320c7c11a80bb17a20e8477b809500c22d6c26881450586257c4a8860112c10b0e19581191652084c074901d008a2d02139c00513860d74139832b000a270c1a589a716b604541618ad1113e3f041d1896f195e27d4037821520720a5480d8d4114b212047c242c384e600144e1832b045a07f416189a7069a25ba161c2730656392c53f8fc11dca339c24d889e8527106c431428586560e7a05aceb9016a3b02139c27312a6292c00289c302520ebc075835d06c20d2c4b78a49134e15cc52c4273800a0d7c4e1421386562f0c118853283ff0b344f841ad93921d6a067c25b16a2033a0c2c05b1d95054e25f8644827b0d544da40cf80622062002c005019e04f44d78a9d019e0cac0a981190a2a2c545654153819e04f400281530e0628020a9c0cf027a00144fe84c90642061419585d502a6084c40c81ff04222ca442383951e9e25a40d6839917ba267c5568a04842706142ea84c9019e04f4002832b02220a1458a8b4f0426282c527899f01c6053425b894d0a4a0996429849082a7033c19082150e02054a0d6c1150656298c31f8317086d054e067813d000a25a41b48a08827b0c840c28067035a190c38287030a4e107c3f240cf800a0cac503813d03c2033c0758982819f04f419080cf0d0a29740c285d5000a281c0d68a47147213240a98fc903fe08443c1897914d63bcc442826507320e3453984b70d89099609e8a3902a6390c7e44153827a07840c28321019e1a1452e8005140e06b452380670656084c39e811503763ce435f8399062e31245398da514d504f64ae813d027f0d54362413d819e00145038321065604f4458813f0062147477b8aae827f0c84067813d116208544bc838d12ba1a1452e8005140e06b45238067030a28e46418213027e054c2488a7310b20cf45488ef314d5084e1958b15149e05120a9c005140e06b45238a39099203e409f85830922376c275413f83de0b0a09ec38d064208041a040cf800a281c033832b02222c54527814501c625741aa8958800b0cac00281190bae2c541398b290d8a293c0a681450a2a3f243df400588420c84103818506560c1413280f9022204540dd8005027a04fc10989eb1226291c208868514ba175430f85db147214641ac88b103ee08445a889790c8a0bac5398583114e386c4308865110e20ec42885f305260fb423886030cbe29c435184cf0ef223bc244878720961b1417a80cf02a61eca1acc21304ca0444190868514ba291c08a81bb0842081c0c2832b042a25e41ac8a73067a29ac32286651d9e087c1dc435984260c8410a8979000a0614103826501f2291c088868514ba176c51c8519082237944538a6b10c2221c1498a710ef223bc244904b04330d64362421384ca001409f813d022a06ec08884210642061419585250f02139422882190426005c3c2889e88a30cac1328115000a04f409f84e5030a06ec3c085250a3e03e4190820708a209045b785db8822318c76a8d1889cb06ec3bf8a63062e0f4a228c00504ca04540dd85250642081c0c2904714820fa42ea861f0bea22343d18bdf12a61e2c4e88fa4848329846f28a5a800b26bc00281eb08a10016190832b029e00c41328115037604442108185000a176c12088b109ca2d42120c0050bb60c84195814f0062099408a81bb022206143c08b7104823d3c3628b7513a22d941088ebe96eb0c84018826502222dce38280f496e30cac5a8870516ca03d22edc32b029e099408a81bb05d6369c0c28321006203241328111148e22c453982110426160c4bc8a5d154228e4075836712b90016195814f04ca04540dd82c3062e09643248321006209940888421030a1394290800489cb22c4109864485870cac161426586562c545278273029a0c8458a8a4f0656099418c823b079509961328a4709ca146451c832b06422c545278273028a360453980c9030a0e34362864914d6176c52e821716db0d4c4bc44e584ca0cac58a8a4f04e6051421084e50a51099613982650a4909ce190832b047e018435f831884cb2c54527832b028a09cc3bf826484e72db41394b6fa0ca28f25b6c399157d09ce1958b4f0d8a2ca40c28421064200c45b2835504e52d965a0901b01c63f52139c27312c12a965768aa5140d0c9e033852302990c86190832700091e167df8874864f0b4c3c24321864e0c841188a4f0656)) (q (ReplayFast.packedGroup 6 0x12d2088c61f0baa0034330852518260c0478f40f18eca1dfc062c97d00b2259a02bc32516950046008805701e2044409080c5147208c4782832508d60e34095411b86ae0f2c1c686c4818b0314538811b018a29c4118832502570dac1e5888b12b90316062824d054e06b436240c5927a03741168231043e0c9453581390d8a0e341538a1b02561d8c1e5809313ae2574539877d014e1554062827702aa1ccc14a4155840e085c0df8a5d112633aa062c38d06860eec0628b4e82730c9409c83990ec630b45b6413985e229ac49e80dd045a08c4192891314e61a5c394813906e204ac0aa88b109a602e452384c91b76238c46d8803151a1f641818d4d08de2c1c010c0211421055619d835312f238ac3df41398e5a24f406e81cb10ed04ae2458139138a0f4a090c0f102220c940088057024228e4426812b0d7e24f40aa837107320e3436281c7039629745b6821704da1a0a0e5ca6b14e61ca4178891313d6175430e87a71a3e238c46d88df10062a3444387d910a2315c18183ad1566082442a87ea838f0e34362824d035b23bc3df4155871a23a20a1c58f0a8504860908f04827307c424583d282430444095811b871a11aa08ac6ef0de2193c1b240f1802224f407680f1140e0af402b801105ce0b6453589790236045410f8d0712fe3bcc53988850ec62a5c59086911ce1045608a81ba8237046c53981bb064a29c416c897905ce36041cb81b1035206b44e98154823706ec08d83970405046e53882e714d60b644bc81bb072e0c9415e811b024206a420f8139045a08ec4588cb514ba3b040a184790d1a0d240aac35b0d8904e6090811b15bd03c602b801102220c940dd839701e2268c18c812115bd03c617382d912f20b940dd821f047609145358621072e0c942108cd1148e104408c80f114e6379434b848b03ba182444988871de6297409c8f0d098a1a042fd413999a2291c09c831c82a7164c2e7413981f206c417f85cf0ace28e2078cd81036203c208cc36914e104561928ee482230044076893c80af004449e805701db0b8c4e640e5846a18c449c80ad864a0e5c35f81bb188d015e05a80ad00ae25e205fc8010ffe1e8c5488e58815b0c944ed86c1017e189416c8325046a0224673831f06360e640728beb11622d9c10887d50156029405786bb0c3213dc27a8295015a1ccc34485d10902172a072c2cf0d8a0c9411a831b0732022436080bf0c6222f434886bb0ca6193c31382d90e120a443d3807116c502fe16c8325046a3c0c12c8beb06361afc032841b0c2902d611a8011127a29ac31580b505ba0b8c4e6832514623c0c5f58292816b25e4008893d05c6273402bc2cf00a30d4c362403788c6168a008c01112f2001462940198066053a008c32b0022014405f88b100b608540ff801916c202d453580570a3a03941fe8cf9006e01bc04a40b585ba2a8a02bca39016a02ec00888b1042a00641ff80510656016c0ff837d12ba06d400289cd00b229cc7e0809716ce087c30e84c90baa0164539891313d6124406f805710a6389c3628a970af628fc73840b58176139c00888b1042a00641ff841f00b60cac52e8a150c7602d47608b430a46100c263401980a20cac02d821503fe0df44ae81b5000a273405d8a0701da29745a1801914d61c2c51c87d3092103b65038005139a0164539832b0176177c0768b5b03fa0e8c7e080f9043e08d47668e1b0c8a15ec3ab86df19e103b62ef8011000a273402c8a7312e20cac02d821503fe09440c282350c8a3f040378b12817f00144e6805914e62b44028811103960df44ae834f0d89015e26482f10922037c42988571c4e2a5c55b887d0b0a15f4302872b0d3a1a645114051802200144e6805914e60cac028811115a23f0436280611f9a0d3c4ae4011800a273402c8a73065629fc0084051865622c402d821503fe014405f895d1f9201d4142814f00ae10fc76640519162016c00289cd00b229cc1958fc116ce087c11a8a0701761044273832b000a273402c8a731f823b3430d805b0032014451c8529029a053c07c8fc9150209944ae4051817610441958ecd0c36016c40b80e5028a03e40288a81106902fe00289cd00b229cc7e080bb09ce08541ff841f0656016c00289cd05b601bc76680b518d203b424c843d038e015c11b8b0909210046008822d16ce3f02022c5910abe173a00cc32b0032078c0f681db012a126c0ff8215022a044444b80bf008a0dac45c4115812a2d647d340198656006402c8115029a14947e08a72822b0cac0888115012a126c0ff8215017f3f0443a4019817e0062067d02d12a102fe292832b017e08d47258b66817f14942918a070a3228e41958087093602ec05f80ed14ba22c40888e4b028a087c0648408817f148c2928a0700b229cc28c8a390656021c24d80bf01f22d6c7e687bf0d8902fe19582db042e094410f8b4314d6188405d84110992244c4f580870936318c17f8a8110d22194349883510a6214430386fb0bba01440a28b5b1f9a0324362895d09be322c23783eb0a9e28440aa80be80a30cac043849b05b6044409c88b100de015c05b83e320050066195808709360b6c04b80bb025204640a780f9022203240678315042e2494128825b043e186c31d863913d6039451c88b11f92281c53584c905fe0064037895d08221a4c05b8a810932) (ReplayFast.packedGroup 6 0x2a8450482d1163e1afc0e18437063910ee1cc8ced08fe36040da857b086f03e46e940ff8042257c002893f01aa23ec07f88770e0a175430e8a3b1b86282458f835509223694362885314ea2a5c4b240ff8a421da40e18a750b061c1451d8555014b2b742484021800a24fc1da89171d76008c05288ef025a14847518a750e52160c6aa88e311b62384382880310ce21fc51d8b971ade132407f8a8d05e203745e987d90606353401040a59d76008c27380a505b23afa18fc5d50fba3552052c8ef000a18bc11a831b1a5e096418f83c30d7e16f40528182886327bc48b8431082a2652218cda5059d105606e85830992047c0818ce905de006c5f283871ba62194562830309be11bc5598d4d039221ac46e85ed0a25102655a8252862b200c3d28b25062a04d210bc2170189100e3778717098635c404480af07ff2d4411c43fd86d6247c3818937025a250438f855306660ff449d8661001a1cc449688c911a6235c43f8369018a0b645978a9b12690ff6199877f0d9a0fae1ab80228777115422f857687730ee42b589fe877335fc2b7894e833316140cc43b18b06235c42f8dbb05a61d1c37b86f5082a13a21d7c5571b150e961b88b5e873f32ec062439786663c4a1cac7db01890df62a9873086b70fa438f86611a6a1cc437c8fb686b3104442f8a971b7e10921a7c62f0e3900de35c81b1006d0d363308c5e86931754264884e867b1d942ad8e910b16231c27842e185c20312101c7650d5e22dc101875286731c7c46788af11ba1cc436887410a8a172200cc44d1616112c059801886570e941a042ab85561d52190c78f144d0c5e3bf8a24862b012c55d42eb86620bac527839b0dc9076e29081da825b0ccc3b4812d14590bfe4ae835705f31c044af42f58baa0fa41f787ea85d70f3c58d83d4854f20bc560413d864a216c09e896113a2004209ec32510b604f4153877500210436256810d200d042641d885102110b3616685b885a715fc6fa42cd8a6a16da161c54709b50a4e26d84cd051f132c5454221854a0882084c109200e1eac3f142858baa1fdc68786030546340435384b51146160441540b5816a264a0ebc1d7166909ce1628ba484e30dc41c6811f132509b63808a38805700ac07942658022264a12bcd4d1515093622182d30b1109161198824832b06f41c38194833f1b0457f8ae6832b04040ca8587033d08ee2458738846f0dc4533422d809e2832113c84309f9080e2ca841a83ff1c84391884482631c7c0988ce081471b4c05186d083fb0be421d41db83d20f520e7c02f089d07363bb83cf079a077424f40ad846a18c405641cb8eee2bc20aac6d30da20a6c051c0a3150504863d68938801f1db40078b050b9d044610f8b910469042630186070546089a078c631103d02862bf872704e23cdc0508049039d03160888979039a0424090897b039603144b480f112ee00340aa40c5824225ec0e589790ed225f438f81fd12c603140788977021223ac0ed896d0aa606b44b7870312e6198454d8e8283fb04844bd80c50252076c4b689f706ae0dac3628ebb1285076e3828978839725e40628129039627dc199812112f60d5c1b586c50116250a0e5c1cd12f106b600d8e30831f155406b8dac821325e4084870112f504264bc81110a42063c0d6871d067204244bc818f022214840d6871d0c7225cc330862f1f6a0314382896d01ba389442a8dc30dea22144b78b3b1e9625f20d6c9790e0625e4286896f091e25b4264840b12d2042406288eb12e619840d68963038f006c64d41ad92f214344b7848f12da1324205896915c2031471288c0831f25e41998110821325e4088852112ee04244b7850d02570ccc6ba410992ee25e40888521018a23ac19982e70c7e1c7458f848f12d225b4264812b031e1f0438189630212006c5e9418f92f20444290871d091e25b4062841118c638ec07c8963157e17141cc8114825725e431f81110a420ccc38e848f12da03144308a8d088e250c0f48f2e822303141718966818b031449040f181e225e2062c979018a04ac4be870f022104ae0958979018a18e44b985d50c8618fc4bb8fb50c360cdc02c869712ce063c0f785210e0a25b4084870112f6198438f8dc109560af45f9418f92ee1a5c4b484a115921454380897b0cc21c7c6698ad8818b25e43808979066e0314095897b02aa2d144b381cd031e25f42ef83370aa606b44bb83110efe25a40848fdb12de13242c18a8f09b506b62a9871f001a198473989690e62087c03388cf04ae22245ce418f8ed204420aac15512f104ae4bc812b02ab1c0c4b9412b92f20cdc31780c50e0a25b4090897b025625a45ab815512fa2bec7b541558aa625e402c871f12ce1dfc4bb86610e62232454d896f027313242c1889c825725e4382896d066e18bc062812112f6154c006897700aa25f402c89670efe1c747ed8cb312de183c2c186911c463b7a062c9790a4a1c74246852101890486380897882230cdc5ab87050e0625a44b68973022218bc02a87010e3a25dc4bd800d0a49044638189730e0a25b45ab8969083a1c044bd811112de2cec7ed800d0c7e25da088c70112f61c0c4b98b5712d2187c2ea870512da042439d833711d61044264811112ee18fc38e85250aa6136c429885910ae217c54b883b152221f42768bfb0c062e540c782a31736))) (q (q (ReplayFast.packedGroup 6 0x2992341c7650e0a3a4409581290a562c1479741c78992071a340c511062d0cf63b2855b067a1c7226ec4dd0eca0ccc1e98e9110ee222c1b5895689bb0e4c362835710ed12363b28e91080b0cd424643ab87320ca4553421382de02143818025022b0ca4382812b05ce00141cc833d19da3a446e6840511f20eac0f9852b0073021c1fc803904263ab2042c36b0109005608a83d28027005400940d1899a034426e45f985b20f5214bc2971915176654d8a2e87ef26ec3ba8a0885eb01b43bf801685270fdc519415187e20bd206dcd4f0bf22c0c2fa866302a21764149404387e2036c58140138026002c021467f8dc21b6c1464043808622ca31cc4c90baa0fa41ac8a4c87ef0fdc4e3443d88160c5a039c0730c71031621e80c485070a0c06243c5878a03120c2c185018909ee13d868a8137026c062467d942e031233ccb5d018909fe13f80c48cef2b8c0624673963203120e0c1c1018918e649480c48c4b2c5c062462194f603120b6c16d0189182e4d480c48c13252c062416b84f605aa217c42f0189181e48480c48c0b20c40624603921a0312300c60b018914e629c80c485bf0b7c062408d811a03122ffc81b018917ee41180c48bbb09ec347445388a603122edc7d501890a2614480c48803100406245d798620312233c4670189172e3fd80c4886b10d406245c99e3603122e2c27b1451065e0cb80c48b7b1b5c06243df87be03122d1c91d0189162e13d8f6a8b131e44062458598c203122c0ccdb018915fe3e280c48afb339c062457399ca03122b3cecd0189153e61680c4855f09ec157453590820312299c8c30189148e4f280c48a3b27a406245138e96031227bcf2b018913d64ec80c489e3333c06244ef93da0312276cc51018913a627780c489cb32bc06244db98820312269cb850189126e13d8b0c80e301c4062406f80de0312134c26901890a1e14380c485030a04062426f84de0312236c677018901d603a80c484d709ac06242d985b2031203dc27b00f509de13d827685230a44062407780ee0312204c68701890a3614680c4852b0a5406243eb8ce603121bcc67f01890b7633e80c4842b085406242118422031216dc2db01890a1616e80c483eb0e4c4c341db86e22c8c1b9413185721ae200bca6b002e272c1b08eda82372294062408b882213242a983e90c3e136c429885910ae217c54b883b1522233c2128b95085621544df846d0509005e045801709a6256a045c1f51532256c08d852101161b141a983b515fe076a08dcedb08d604c406e83b51532243c045811b1d4639fc2a9871f1d7626440d68369093629140628aff09ca01d410a8a530811005e49d83b5002e3a8c1bc40178262046c49d83570d8a0da454c808b076a031457f879108a6005c1b980e9030a1c6c2344379876a23c457f83691db50526292819b0b9a11dc26241318e0a111a08dc11b15323b6c04583ea82370ed47518369023504b60f080e30a2a044c0a4411b876a2bfc062812d14de3a8c38f85210aa62a644f3890f06ae1b140b1880b0796046c1b98391071e264464282ef0192038c49d81ad148a102439886570e06368452d820706f206fc40388db0261102617783cb06e2232446a8a950d4a200c38d8303040e1022272c71f0e620da432b8a510189134e53581f58e0207d224bc49719d5134677f8cea899f0cc404881d91469099e13380c4814b15542c180a4896f094412980670c890a8e15182a511990a2e14580c4896b02ec4c044ad8e4a363a012c72d004a3082093caab024e021c501449b94d2005a060c14d0182053a246ca4f07a50a9e153841688ff1bfc27444798b1e1732238c4bb0a5d11be2ea885508bf0d6444244558ce21aac32a8d970eaa0ac42cc80950fea2bf2228c67901890a7636c829d0da1111e3f08a36887f298402c89c6887b078c723840d0f2215842b6891d114110ee19a87ee886f157c218c56b18e10a0e0f4856102ce0a0c0c443c5878a0a420ffc79303fd020608180dd01010fde026893685db144420c862d0e6a2d3430a42d194120b4453684a109ce106c1768583066600844ca84c90e06297c31183e91cc615142aa895f07ee2a345ed80c9086e07846638430886f037449f443183c23f2c0a2804b00b610cc45c883511ae3ac4362837319c10fde2aa895f10c220dc5cb86cb086603e40f0901d20150b4627383330efe0b9c09588730e0a14ac52783d4849313542c1824914120ccc010899509ce04a4674852b10ca0e5c095871d10a2297c5368bf70c5d09261998021132a190c5ab871d127e146c0818a3b0492160c5cb88690f4a203c3b98b8315ca257a124c3330c861c7428d8a3b16ae24fc0108995122e29d400d8491025a257a07fc4e7083e00844ca83b513de245c3bf85210ed23a8c53a8de5141203fc168893f1262047c1c283870206160c34b8ce904922b143e4887911ba35bc03f85fe85a3190c2938c1100ce0fdc22684c703d63c44791846881ff28243218a5f0e0a28ec07f852700ce00642268475098d03fe0108995127e10c46d48022804303fc002893f0042257c29b893081ff008447d895f000a24fc1da80d501fe3a8c76d871d05ce1c1443b8a3b0baa132421d8a7505a2160c20585c514121bc430f8d6085a3001449f802111f6257c06a83b501fe3a8c76d82e70e0a28ec264843b10ee) (ReplayFast.packedGroup 6 0x944a6870312ae00544ad800d05e5009638189570c860be402a88fb128a1c144a88553002a256c330808512c21c7c398802511910216473876915f61c7448f8511035a254a02ac01505f2190c381895b05fe251c4ab870512a2154c02a89610ed207d202ac3691ce60b642fd821f188e024a01cc01506d62572005c36906ae005449e86c503c2162401c8fc900aa22c403a818302ce023400583eb0bfd01560b185c9030601c403b8373120900e62c48fc9189a065a012ca9b0272254a011c5d30b9e163c297402186ce13da00fc41d10e50056010801500721b04199801f00d90086360810900da04ac360810900da015408a8021010a0094011810d0d820424036877f07d2154c38f80dd06d22f5c57982e110b2195c5488d19040e0f5431283cc822b008404280250046043438f86c1021201b43bf855b0e0a111c06e83690aa60fa45eb82e115e6215c32b887d186e1bc2042c0210d820424036877f0e060dac1ab808480470084360810900da1dfc1ab81cd00460dcc0f88820804b00e40128020821b0084360810900da1dfc00a8039021a0c5c34081150a36111c0a0891b1282292c0d6821282830084360810900da043418b851b088e04542a986810efe050406e835700460dac3668953052e06d441041418d820424036812b80421cb43bf801515a60dac01186cd123d043601086c1021201b43bf836b129a1b342354021821a045477a86c1021201b43bf812b10ee0434360810900da0054247850d088e00843808125927e245c52481c713290086086850d0d82042403687010042292208ac6c1021210f4036410d90ee1b04084806d00aa0454360810900da1dfc380863f021a092452480dd0d0228241738f2f079a06d40a081250f8221cc79a888b062a2efc4af414181ba223c44683150f463cd477688ef12bd049642a8d190cae081c1058624822b0054742410d807230a2084c039002a007e382876a802b1c0c31f8337003e0c1401c86c102120164036877f062204ac173874f088e14940868115080a005438082d10581005652782e707fe005403084c308b20d9438b41158efe04ac29282e7062218fc19b801f060a04541e98141168e2e2420141158efe04ac29282e7062218fc19b801f060a0ad415c8403087504361ab84430045042601c80bb8e02009453a408b900e0bda042c9570d9a008a00fc01f0ede1494095801f0ede00e4360806d00b2265c31f808a803f00e4360801f010a01b402c89970072156c045832f046a1d3455487ae81170cbc404871c810b0014042401f825200e4360808b0d8a02ec3bf8311066a00144cb898f130a1ca42ea861f0256147c28a844713160fa42648583082212342128aa108fe007c43282fb021102ee04586c50d820b2a045c0390d820434036843f00b227cc4cb832f0c7e02ec38088090e0a139c53a8a3d083e022c50580670fca05ec551410d8efe0cd423e40558e0a1f8201cc7010d8200e40368765024a01541b082c080ab0c4c0118293043a049408a810d0d8200e4036876509ce106c4c68055066e18fc1428a0907d2187c208848d06b2081c10588351f1a0f7a142c553050a187c31c428586be0da44a68285030a19e42c4881880ab049419b805486271b0401c82cb869601b2160ca490a2a283a149c6c1007201b41b08876843b1c1401c880c824b1b0401c806d0e020b8c7704115822a1c0410e411586ea045425784bd0d8200e40368765004617f4092421d86ea00e438286c100da0d44101412599861d543ab80130d66167c04a411586ea1b0401c806d0e0a1c041018369022a18f438286c1007201b43b2821d07d611441bc81250bfa1fcc16587570b3e1684009800b083e149c7568444824b00e4092421d8eca19ca08ac7010e0a045429380390d8201b41b08203927e013451d411580ca1d94086863d010e1c0c38081150d8200e4036844d083e0d8450741cf839e02da08ac6af11ca21bc3738b310bba13a2086c0390eca043431e840b09722e2c10181150b2a164410e85d305d2300a10ec0ab0162113420f886e822b1d9401c810d081612e431e8b8b0406021c08a871d0e061c144f1875703361a84055884b089a113c756841f0582001c1898122840702542cc8377033504563b28b57021b0454360803900da0b8c5678203022a1b0401c806d05c6043419b8e80821b0454360803900da0b8c20e810d066e2cec49a410d89aa0454360803900da1d9408683370e060a4a086c5d50c3e043422f8d18821b0b8c106861f07d21754208863906b211bc2398835172a043421541158eca35d4360803900da0b8c01c85250e023b8201cc2e71d2208743b2803906661c045048115160a1d8208ac21d00720ccc3b2870114123a4448a863f0e060cf4357811507fe02ac3b04039867a1abc74887650e0a0ccc3818681122a107c01c4085876a1b040428ec2867b1d943aa839d09f6127c19e84bf0c7e1bba19ec7650eaa13ec1ce849f07562c84199863f08060cf21d5c63d11fd087610e870305ce137210ec3ab0439123668c888d107a221442f83e908223c7c26484250a4a10ac2d487ce87571d9417383330c7e0cf4748883907560ffc0558f2e87ff0ffc12c421d88421d941738333025618fc19e8e91122a1c143f086830a560874246452b810e187c21087650a5624d425f846f0cae)) (q (ReplayFast.packedGroup 6 0x12cc24281d716c203b41fa41d78d660aac37641ab8276005463880130ece06aa0e0c0130ece005472f81ab8b22157c2e6895506ed004e36080130b2206ac16e835d1af506ae3b380130b761ce2009c13b0ece005400984b3097e16fc3ab87530d6602540d5854318e105262ea861f1fb9004e00980151399004e0a4876702760054009804d07ea07b42e780450861004e0a4813b0ece004c28c81ed118a173a009c13b0ece004c38488c50e71004e0a480890ece04ec33d82dd002601140eb83630049052609d8015086e1d9c1bb85ce82771d9c22a41378c16085414540ff842a175a057c059139901ce2e58072811f0dcc1a2405d8df2178426f4031802a005c380803080b70cd4310403585361b4a018c05d011e02ec02c80af00621c7c330837d1192233c4688a9711ae222443580350baa187434b8ef30fee35546898b770da6161c11084a7150500d605d808f00ba02bc018871f001a19841be88c900b6154c42f88d7119e215c469887f006a023c00a80bb066e18bc07f88090b4e1c7207fc62f066e001416c818501fe149c096c067104a10bc11981c10e2903fe4fe89850b063cdc211405b806a02ec057805d00621984047871f06fa232446b800d002a145419b862f0e3a169c13f83370c5e0b640c285151202114c096837110321d0c34889ac806b0da4018c0bb015e023c02e805b01fe082c33285df0c5e00c450484a107d2188c1db82ad111a1a4441e842b081e183a018c059139e00144ca83350a4e2d5c033803107820f240dd814d035203e408b834314921b142c18fed1d6100c603385270c5e126c7378007006200d43ca859c81ff082c3328059139e1a5c24b8ad5055a087c15e8a090c86209202dc0bb00b2273c19a89ef122e02bc047805d0292175430e8697026e03fc3218fb51412092425083e90ee212c432b86590cc604ec025805b086622e441a883703ee235c546888705a62fc40d9c3ed151504ee16c80050366085409d825083670b6400288b90422134c09dc465051904de2938515049103fe02c89cf066a0b640c28005132a1c7407f8a49026e09641ff821f0bf61b141bf84d0826f019c20e84ff096204ec09b8117117228d4108822b0869052602c89cf000a265416c83350c5e061410d8a0905a212841f48623149214540a4804b00c210cc41a883711ae2a345ef8025025a181445c86c5036626b20a4c2d9030a10bc0a4825884370cd416c862f030a149c0338825085e052611981c1117102be05d80590292273c05781e3866a14840f785f8829302bc19b81490a4218842354149817602bc19b852500b23da40f180c501d23fd2057c3690176149402c89cf066a148438e862f017601644e783350a4a14840f7805d011e082c7798885152e2fd420780af14123c7c08dc149149102be29280bb00b2273c19a852104350176047805d0a2a2024292852701761c0c5008a410b061c0452f871f0aa60a4c1b48e23074a147202ec285015e0cd402e8521163d017605d808f015e090419a87030e02297c14c8a4104fe090438183350e02297c38f84d5025a078402e88810236232446b8067029a045c15d82371a250aee31684191615046e1be83570cd2046a14cca5f017613242c18eb506d6215c562802518162e5c0f082d48373160c34b8491014a071442988570372235c43e8dbb175235bc1c28ab884830cd402c801514b618dc17a8b3c815f005400b8285015e090419a8521069d02be05d887704821c7c0478059083a1a5c38189c715ea0cd4290814900b2271c00a83350a42001457a8a01148213242088d1b0af602ba14bc06101823c420a4c4f90b2e2a22057c1490336021c0578e0e84830904142c703087d090604788770aa6005405d871f066a0a14381870f14b628042508241052e232c2bd8583148213f4646811703760da40c28881045e084421a42978e06005452d82930e1e0cd433482d9030a0d5c1b586c5004a1814303806101822202149c1e104fd0a161cb83350e3a023c43b8553002a02ec38f862f0483296c50084a10176107412086971482334c575424994123794524419d95560d1a047c08f024f1c04498408f8176005438f81270a4e147c28a8cb30a4a27ec51b90470942160c6f287031466023c3118ad90d2218bc3074127817601640938a54814706740514127824e0d5c362836900a9090e00a8016824f1c1409380bb08d601644e0833506d21882093c72d017600542d3870506ae1b1438180591cf600144c488fd066a005438f8a33011e090c46488cf11a22a5c46b888910d60924093862f13f6128431186d10d22183c30889ad083608cc5278a35205a09fe1b58024824f0cd40028067120228bc6dd8691123208cc52780c1024e0532124c6970c3a17546aa8ef314ee161c05142438e3e0dac3988369004a15140f0867c81d703ac012421d81de100205dc0bb14e501561998054804f06dc09c802711e624ba109c1c911e604d20fac55f08f107362c480248383293c060417b8ad200920a0c1e9004904e615186d305320a6c4664133958e2a0c36c412b8c8223fa08ac517193104360e082430bb50426497813281271ac413382ba804b00944ae408d856a08e2012c025066e0ccc48f82e3129102160fd8798804b00943808f68804b0bfc4a3802500aa1c041b4895e80ab0b6413f402585f2) (ReplayFast.packedGroup 6 0x36ac0aa81e711b203e43a441e781ba154c3308e5b10f636ac45687cb100e2d4c10482ef0b8e0d5c0c8838b05360a9409c82a10daa17b4755849d03fe2bca0aac61d0baa248c53b8b3681232c9c02f806d0e06271c00a89b711ea1cb42a986610e3e0cac3988b571192235446788d111a6249c46b880310ae21ac43f80dd180201246a68dab15e60eb42c585ed195205543a1405f8e02273c0488981065a0d5c1b589990b16017c1a18ef70742182c04a81e700ca12ec0bcc071016d018e2c5806281230c1438081790562024472342b18e02372a0bcc7010b15024602f8343068e0ac4048853300ee0d3406a818881230d2c2a181791eba024202fc15f02c6059c305816d1142017c03a80ff012a079c25d80b686c701dc14a4275924e01b447a84e7035a38c44c08857065a3ad41498274826302ec09882fa86bf06ac59c435d870a02621acc0e901c6228200cc067002a1c0c2938b570c8611d42268c810032131a1a8c15f06850aee315860e83e70aec17c40d583ce0f1a013c0d5004d05c60b881f2830705c42bc40f582e203d203cc17100f100960c1802483130624012418b831600920c3c1870049079e0f38024869f15bc012434d8ada00921a5c5610049074e0e9802483ab0754012407180e200920bfc17f004906060c0802480eb01d401240e981d20092077c0ef004907960f2802483bf077c01241e183c20092071c0e30049039e073802480ef01dc012433d8ae2009219bc5750049059e0b3802482ef05dc012417d82fa00920afc15f004905760ae802482eb05d4012416382c60092197c73b0ba10cae39d85a6862f1cec1d943158e761692189c73b0d790c4639d865085ff1cec35d40bb8ea602ea17dc75701750be63aa80ba85ef166405d42f58a2e02ea179c6b501750bae1d380ba85d30e7405d42e3873602ea16dc3a901750b5e2cd80ba85ab168405d42cb8d6e02ea161c39301750b061cc80ba85771acc05d42ab8d5602ea14fc6af01750a663a880ba85270e8c05d42898eda02ea142c75f01750a0e3b180ba84ff1da405d42718df21faa04cc03b0131098613880ae818b187c2464063818a3da200cc0630031026e22c809a84a30b64304410d84220432120c40d1ed105963958164843b188c1a641d189960b0a00ec01d03a1080e1e0881c82570ba409541ed8c562d1a0f4c2e907f1075e00a8fe880631e340184197802a397a059c29f03ad02c65038015140902ae4898015121d02462c880ba810f24f400a893a80e727ac00a89e6809b01cc043870903ae01341fa408780e60d7c012834b06ba024404380710d8a02ac137846d0c160a42055c073025207b41ae834b06be009403980910d8a077c0388429015615d43808c7081570d741a5835f004a01cc04886c50cf2077c2c48701032d02461a586c506be0094039812906ba02440af809503d207b2048c07302520d0c2fe81ec80e70d7c012836106ba0ed47238073012202ac53880310bfa07a452b83428157162480e807100c2136c0ef82db030602dc0b384771afd02461da8e4706be00941b0835d0b121164231826f0b92168c0af80b080e70d7c012835d076a391c2c48361040613541288073117201d4055896b04de02cc048808702be2df41a281830bfa116a059c35d076a391c1b0820309aa0d7c055896b04de00942c4825100e602c645c8075026d02ae1ae835f004a0ed4723858906c2080c1288073117201d429c818b0342098405580b3016204dc2c4825100e622e403a84a904de0cfc6bf82410afe0872130c5890406094403988b900ea062c29c81a101fe0252128c0ef01ce22e2120c28909ca2a1211bc7631d3a02ea0ecc4e70842019c5528af9136206ec0ec84a2807b00f401f8c1d11d908ae19f81368443021c305806f042a0a5210dc1e9017507de117861883db192c05d41e984ce0caa0ebc3b50397203451c408d84b60944046862e838311dc26041ab8b2a02ea0c6cd41004905ae0c6802482cb197c1304039897a3fe2005c129001600e20b0c5650049054e2b180248277099c582860082470b641e5407b86d629c2010c36b004a0a0c2354013817e20043ff87a3152201742fb400f8276004c2af800f0042009200fca2f02062622007c00f02a6004c3b3855f02761c2427b845703d21ce400f84b90b9e164c2a0849f00f6061c0c483d102d61924658401f8ece004c2af813b03d21ce40a9870909ee115c0078015004612fc371807b07a215040b3816102ca1afc58883b30246007c2814153827607bc198815282f3164c56141538276004c2af87670e720f5424f86e302a501ee0c489f900f504ee00780bb002a02ba08ac62b0de1004e00780bb002a004c057404596c2143c51a4013808a004a076c50f0b2e2ee2022c2e70ece19c439c80ed07aa0f440228025022a1bb4378865304960d9c33f4115897e0dcc09f40ed960a170c6ce40458ece15bc79d4013802a397c0bc8c70801f0054022800f0b22397a007c0ed00261d9c00789bd0ead03b602282dd0276157c39683670771011600980450ece0baa022c0130e121d9c0e080ed160a011400781ab0b32127c0e5404583821d9c00980ed160a011409d872d07720b9c1aa81150d89070600984bf09f61d9c3ab8599120506ae00a800f0ba6165429740ed85ae332a009c767002a004c0e081ab0ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x6241b9828706890a8620c86310c2a183c119864f05fd09ee0b3827b053f0794501427988f60f320b9c2c3031900ce2af82d90bf62c1430081731a0a052c25d8065006500260048279026d0a6e16182f8852702dc17d427b8bf6059c087823e84d30b842b9828d052a09a40bf818102fa01c403a809507a2323c2304277869e1ce213ac483052905860f0816b028a00940b08bc6848f0cf403b816a848b01d4440424182c6009211fca0302be0252114c39503aa07942898b2c8403079404a41ff83e237820f6c2e5016d079e555802483bf0b6c18d41d385d60d4203cc16702c63f44440826f00ea0a42016c291051a00b403c41cf87a606ec17b82fa83630b0417c41a983560bea0d2c01714ba188c503406f80de120423b87110529066e1228a4e83171c14538416994320f2a0aac07100ea0dcc2c088b902c6280a095c2f105de26cc1678994824311a426785fb01290456264801b1b5d02de17482e3012902d603080c080730b0417d4033850e02da003c779000e0a7c17c82e9093e0b8c04a81550176045416b841b057500a66a38448800f001c0cd805105b9001e0cd82dd005202d40038419022a1c240078015066214b417384630ef21c1c314803302d221cc04a84bd0256019409081cf077a0d02019c2e714060d1c0448121025500a605a81150c521de401480390e7214fc50182e70dd20f541e686b1034a1afc18b4029800e02d43bc82e707aa0f340d2862900661bbc21c81ed005100ce358860d18920252014c4bd0dc62cac04a4007800e0cc405a86290c1e1ac40038a4f0ef23cc2003c0b50c52183c35886150ef20b9c0038247047e2cac28340078e12005400780b50c521de4383811508ae183c0cd86dd005214b430a846305ba0abc39b897505ce1124756802f0066001c55e85030a820d1c09f818a833702d431481150ef200e40d887390a7e280c09f4029888a00a422640998a0a02644cd40b58e1204540d48457002a1de4383800f0d82297451c80b505ce072c0cd81b10986037c5ec83670152217414a880319b1072e173801514720fa43bc82dd06ce004c0d0884c80270b74105865700262c920d8c1610e7106a636080b083430cc40f083d4822b1aa408a419b8c562f3208ac01518e21de433d819b05c21f3408a419b8ef219ec1b383370e71055631488fe8007000c4e6414b868e15042e780a909da04dc3ac41498abe02bc39c827b027704ec1a041218b8a09dc1008254821f01c40c44105950e2a345c9830281db15ec07c890a81ab112c2228065098d00763308731075e1cbc1ab861d06d2175436884a70b5e03543e488851d1e17c4180801d0269035630e86d30baa2a5454b81391ce20b2411187f10fce38e441540a38d2e23244688a9711ae21ac53b8d550146344a05fc8d710be040c2c180bf09d61a4473040bf90be2a540818583023e184c60e409983620c52001c0030e0a072a036c69105f1018e0b185c88033059c0c3400380da26dc47a8703138e00644dd83e9061a043c0318af9124e03740e389c30e021c6438989cf0cc2391c0018f53100d000e08280dd07d2198405f8b2504120bbc62b836b001a071c18280031cb203b442e885910ae1e9441d842b172a126404c82a3067206ac27e819b15ae035204cca0d11b2064404c4003911a222441e87a3115e2fc43cd8003027220cc3f18229082e30745ca8a0c820b1984006841d10aa38941af88850dea3d2a076c40f10aa18bc20b882d0c2a1e3c10f8eaa818b199410580bf1649018e00c89bb0e06271c03681550e06271c00c89bb07d2031403180ed0a1a10742ea830d00da1c04387835f139e1a5c330850911120ce2076c50d0baa01b4380871d139e3204284871f1e962212031c0c5021e0bbc38189c7003226ec18683e900da26dc47a862f0e02273c00686610a1a1c746408063124e03741b4836b06ae02fc1ad8999164a315c2ac854d040e0824076860b02be165c1a181af09f903b612d82530096087c40280f901fa13fc545840f1442366a031c9cf001a03b42c580630c160612062c10f003226ec38189c700da26dc47a89c30836071c4938701139e003433080850c5e14f430a835b046615145b08240810b03142088a9308ba05240828107044a1294042410f803226ec38189c700da26040878927096a139c20d8b27065a19844608a931af21172087c703138e00644dd806d01ba043c4e1841b1b862302087c32d003226ec38189c700da043c09083710e020fa44e783690cc21c7c25582351c8e1ebc5f5860702950486087801913760cb438189c700da1c044e7866112720fec090410f803226ec38189c700da043c0aac00d164d052e2be88a0821f0cb4048c50d0356320438e8fb509f1017e18e84f305f5006626a864300be024438089cf021e260419680191c8e162c13a82931dee16044e18ce319a202542b388a080332604196864316ae12d400c84e7083e1d341498ab0821f1c042c581550a4e2be40338701021e182c0a581af0342391a0a5c60b029a372c0e9410f82aa024426a8af90032149c0338701139e190c5a8818504b22284060810f0296372c1ac410f821e044c20f823306d6077c04a41a18c160d0c0d481a102990556177806d0e06271c38089cf0cc2017c2a98091136e23d449380dd035a0d5c72d85c71386201c44987cb10f6) (ReplayFast.packedGroup 6 0x121c10f823313ba233407c837112160f4416a820082cb0f341ea81e5016d02162aa80d701a2095a03cc1df010a01e2055c2c305360bec1e783cd034e138203cc0ab023209fc1a986c500f2272414d40ab802a0462042c0190012077c04280ab0506082c09e8165011b1b0400a8709016202340e58101109a28e46c68b00815702ac0b2c0170e023bcc447880304161c24080c265109a2c92055c01504ca1c2417786c1010e02ac03980150506082c2ea884d14722c943fc880117ca2a543d18a47075a35340f9828501760bec3488371058602dc184830b0d8a025c112810102ca288a0f9c28305c607ca0f6c1df06ce0272042c1ed001200641448ef3111a1e8c042836d043228245388bdf126108660ef8283051202141268218810b00647798889115e07b40ef800903c20b2c0028331022e021413f8a0714e208741ab82bd0d8a0b0c1e5411784ca26144ca8705001a2622042c33103c23bcc44488af010a045c38289fb147608741ab82bd0d8a0b0c1e941179de622244578a0714e2068415e821c810b0cc40f0861d0baa3bcc4428a970fee223441e866506d2282453889ef09420fa404284331492012c28a814d022e06ec0d042cb813a077a144c1df002e0b9c144836703410aee14183ce85530a0c17281bb016e0aa20f6c1df06ce07b2158c29d079907b604e811904fe2d5a04ec1e106620a0c1e781ed0341014e3d4887100a6163404e85b285530b5417d429d96f20ffa14bc92f0f610a1614282d705aa065c0f4809483331bd40cc42458c62121a0ffc2d7121507c607480e3116107763dc882f15820a720d5c3ef169106a603a88b0824b081c1328e6f130901a614a828d00e201d42328068811b264c00a89908013077c00482f503fe02dc04640a985960be2048c15109c5023617a81dd05f100260ef808d00120d9c135408d83be00241618050801302340ef833105ea1c2404881ab03520b0c17480b705c60ef409287390b9e11b40548009027e04ee0878d5302d5049617a809103520b0c3628355069d024617a813b024a024209dc2f50e120cc41fa8325066602dc1de81f102760cc43848333064a0fd42a282319226291c4c98115147107c61b8870903a715ec523899314723d04677413b92aa11c42e74125827604fa048c2d9046102360ef824500320bd41da8a7104861c1419980ff147602445048a49024a023400287c11da624fa092c1f114e20ed41998091149203fc50487051476090c17a812503a629c419982f502820f3a092c0ff14120ccc16c83d303de04920f8ca71076a0ccc04880ff14121c1451d82c1016e07c4092428185b219da135c2f5046206ec17b8280810701c4087808302d507761e783cd03ba1382122c24503be09ac140c2f505f507c60f88525050104ee17a813a85030cc414b426b83be0bdc0dd82f5048a0dac118424583be0906161846a846305041e8422985e60be210dc4bb0f4107e6382893c83bf013400141d384161baa0e7c23103bd057e384818a82af0fd449f41379dea281a085c21b03a6025200cc88314be0dac00c40ff8a420ccc58f408d85ea05041608325039d00664418a5f06d2006203cc2c306810066085888314be2da40ab89c700320f0c1e481e503aa03fc04a401982ae04dc04682b11106057c197801901ce03bc0e68880803302344e3824700f2054c00c407985c23f4413783eb02da0a4403c8071011d055e4418a5f02ae2da20d6c3290451055e4e3815703ca075404a851306e603fe133834502c605d407f84ed1101055e4418a5f02ae2da20afc7050119055e1758a5c826f271c4418a5f026e07940ea809504362da209bc88314be2da404689c70586160415d89c7011a091c1618581048a054c09b40b983ca075410d8094811b220c52f82b105b628cc4e38a5d062a023449b83570d8a02e41e183c903ca075404a8267068a05d4145830d052102e605c8333024503ce20c8b0f18fa15da037c07102d600940b381630aee13c4037831a817302347ab8937002a296c51982b11106297c4ef890706e20efc1e08373071e0e34038898f035a29040af80b91402190c288806507fe22ea05cc55306ae1c7c05c869b0e86238c46d880f151a06fc46680cd055207e205cc5530e3e09ac04b824102ae18bc05c856701e509ae0de858715d1055e2a987b50fae055c135865b0cce28ac511853b10a509ae38f8553170e396c57984cb11b60f943e3424189421c7c2a986971a262b6c57588db0cb6161c5468a2a82bf05ac012853f067e13c42bb408d9106297c5b483350562220c04681e10796144c0af834504d60a04012818901d2038c1dd408d83c213bc19a83c106e601c42768061011a085444080e304810c6e13583ba862b220c52f8b691106297c1588a33138e016c49b82eb03ca07541b98513012a0f34133834502ea0f14145830d8cae081c5a942eb938e0ccc16f42db938e29744418a5f16d209fc1588a3305860a6c16d81d509c236f216dc27f00b624dc16182fb1106297c483853507a2263c28981ad05aa2902164c2d9197d091612282bb81ce03bc4404245830e05ac0b18244826f3f44291826f11020d1403a815f026d0ac615889ab11060d5c52f42b194ba0ac4085c88302150ac602a89c6855f0dc468f80ac854b193c472429f82ce0a7c14342a388120d8a143c167021e)) (q (ReplayFast.packedGroup 6 0x274035405d81ba00641058009002619941828b25018a1fe440087ff07ae2a5446b87d10f462a44435803d00b901b651c8129109a244c4f5801300120064105866504ca04043fc88010ffe2a5446b87d10f462a44435805d9a9a17cc1098139143e1bcc53c4029805e00a4763800900b200bc00c80130c3a00a4105800301ba0174035c06b0e0240d41998701025626545248303046a02b43fc8e97063101ae38089111329017601780dd0012016400c80130c3a00a430d8129041619941828b250ff220043ff8be5152a235c3e887a310fe21ac01e83ad07b6014419d806b0af64184288850080530064009861d0c360024094820b0842016433289eb122628e44268265020210543fc88010ffe1ff45238a9511ae1f443d1887f152221ac20c83ad00ba01e42fb83e307e201ac03680970daa12642d6802880d701ac04f86c7094e1d043a38725070a0e1c1c4409f9a9a1b542db869b0d2a07241f940978d221cfc163861680db161c15f82c50d92340414b8ab904be1932035c2c50d9e1b242db81bd0d3d00be0ab842100120164001801b00d602743188083000a00c40f08067122628e452384c90b0600bc04b8050805f00242c180190416004c33280c901a603840a280f915562e5c0c3886110be2b142a2888700da21e446e80a1005d027600c820b0012004c332879f0d2e1754744897f094e127444282bf10be2a5c46b8bf50fee10b41698a43010e104c2c18dbb03321a7a043c82d106620ac3ce87250b0e3552035c00900b2000c00d80130032186c30e808302ae0064009861d0c36002421080590006001401881e100ce28e41328a4705de160c043806a812f025c0a280f915562e5c0c388610a8a379a04bc00900b2000c0f08b7b01d202ac24d406b8416199418180510192051407c8aab033a2e5c0c3802504ba21a442f854500d61fb443c85b10d9e09f2043c58313d6016400181e10ff2200442f887f20662e5c6b7840f01f20ec40a28691018607c2041c41902ae139c004805900062bb40ec80670fc901e646b8a950dfa03b45c140738f2e2a2c3eb815b0f6d01b62a8866f0355004e1b3801280bf14842928f268027004c1b481ba8027090c13282ef001201640b7801705ce004400c820b00e61de400381a10e12021c0468a39109a04043fc8a9500a2017c1b981db03d20fc4009405f8ef20f441a1817702ce065c39c4039826a04bc027810301fa1ed43dd400980120dac01c405b82ea0d12029c0ef116100e603c81df001200e41ab86c5058602e4091403980f2077c004824100721b1405c8079039a077c16c83330686042c1a0816302ce01c413788b118e220a4110403986ae002201bc0710ef5006e19883331279005609780fd141a1e4c10984a7059a2b02004c15f00f2077c00d805300b628ec004807903be006449f8a710a6e00540f682d906661c7403682c1036200e449c81cf157e017c01b406d927e29c429b81bb0aaa037c48b899505de0454524851114122f7c0c7885d0096200c5ea825a80b707b4538805b027d014e04b807903be006c004801900da020c029826c81070a0c16080110a6a00e4054832904f1014e380899305b215547338283127a08c40298207010608a417d82d708ce31c413a873880a70bbc2aa85c7122604540e189eb164a06fc40087cb10f61e8c09a812f036e2f7c27183ad1a9a012c02980f9140e0f8c4158631083207fc32384490f9a31c2036c26d027a3cd42aa809d0d820b64733828300da081c04183d105f20bec4e481a70516029c0b84083858604fa036c61d05de17541418b250ff220043ff8a950f462a4401e8bdf0bea0f5c1f88701127a010c041806c813b0b641418243002e021c16e84f7046202740468531083a081c63f82950906060a04ec1f3050607a41428292812f01e40ef8331050617e42a781eb016d020e1b88b23016d020616c81a0805f0f742f9401b83be07b403c8009003208643608083013a00bc380891304ca004451c893d109a0b640b2801b140e14c40e38a470102151419b8fe51b5a1304114804b016e0ef40bc40818e72119c16b822680371c04008893d0c62006c17c80bb11ca0dc40e9401b8c620044426893d1472099448982f31fca1ce42048467012e291c296801b160e2f941f1810101aa081c207860d013e020204bc2d7108607fa041c1ed14e20b6410e402f83be01e410c809d0e0200443808a39001224f40ef807905b221344f586c103da006479a8f4101062724017841d140e14c46e18a4709f20b5c14c846707a21ce40bf82908107059417c829b01760dc405b83bd012e01c404185450e6e171c14a8923040e06fc403402f8842077c03c82d902ca213449e8a39122627ac360800900321a444e48043040e0a34151828b08da119c038802f0262131c16b841f0a5a093a021c61d0baa2c9440087ff17ca1e8c54883ad1a9a353c0218d3b108908761998164843307b41da8243002e2bfc0dd82dd02ca13dc7f2826905563cb20f6c27f050629c20ddca71002a29b2055c2e5047d01e60ef81bb00f209fc055805080f301e408c41bb80f2077c199811880f30d9c0ef828300f2059417281bb016e075415d407983be0ccc7ff81df066609940f6893d050601e40038019002e1994105800909aa037408087f90ffe2f9454a8a91148e2f8c1548a070c62) (ReplayFast.packedGroup 6 0x118c1598310800b1de427b82dd05b23f9408682690d5a194c10a80950522118408e815d0302031a000c00900021cb400980b300060cc416c800b048600143178185001a26941b581e10a3a0b643038373117e038c037400d80321984004871f0aa600341be88c911a6235c43f836b00260b643178185006200240f0851d165e0dc455289fd0e8a1d0c2bd869109f232344d683e0800b00040058243001202cc001801305b21cb4002836b03c23e8c28e837300e201bc27680ce800b006430e85d50cc2000c002801305b2002438f8553001a0df473988cf007e222405181251d1d002e00480010166000c009872d0012002c360832f06d60202005c0030016005a000c037005200240598003000a004c16c801b08420cc400c83e90002090c028862f09421c040c2811705a2292428a805f01be15545ef8dad10ae012c43e80410b7222e40da80c080bf145400982d90c5e06143808005001207841e5805f081e10ac41a88d700ce1b143038373016a22e2033c0fb0dfa1a442bd89ad191a22e2000c01900360fa40148421001202cc001833113d609945388007002e069425080010aaa2f7c42c8857107621ac43e842b092622a42a585b90b62105c0c981dc8003128400484210166000c00381a5002600641f482d903c20f2c1b8806d0d8a00043948a470a522d7c03388e1009638a2036c1e10c0e0dcc1c781f100e209440e0816a8003004c16c81e107960dc425080090842001c0d2891313d600641f486c500da012c2198835106e204446b8a8d110e0e0c37e8407095a0e045f880790002082406d407997e200243948013003205641d68b03041a2a2a036c1e1008207c40a28161022606a2033c1e1029e07c4020c22f09a500a601b801b0842107400c861f0baa00240598003000a0cc41f480290486128434b87711c06198c32c804107b21c0408b82490a2a12c4033855517be214c42b8a9710fa29dc2498d010b61019e0048697003212843b8865700260b640f083cb06e20184362837300e2088427688b880c300642ea83e90c3e002434b84a11c060f6402087710cb2198c39484d101f6088c46d8a8d110e0bf40e881b280bf145425880130012061445c8211039a081427f81af062d00a600c801b07d2187c2ea80090166000c00982d908420cc41328a710052005c32284a100be037c2aa8bdf1b5a21640258a911be5017e00282d903c202041e5829d009601842198373106a1b1446b82368053004c00480b300060b6400c81cb09ee1de4244809b0102153c2fc81eb15ee00b200dc137002600dc01480090166000c16c801b066204a40338631006206144128083085e066c132821f148e22c4177858307960dc402f80f9020e051407180a50922377c0e288530f12235c703405f8fbe0c3a01bcec7147100a609b80090166000c002801305b2006c198801900ce00a42938aed13d6244c13284c90b0606e4177831f03c21ca41e586c5053a0dcc22080368053019c00480b30006001400982d900360cc4014806d0e02190c737891713de26540c28b0b040e06e402f841e80db00240598003066200a42aa801301be0b6400d86c1003227ac48982650372291c02f8207041a082425b821f19d6224c44c8895151a21fc46e8c0501a2124c1908d1280bf019c00480b300060cc401480130036017c035865706aa1b14090862105b2161407a89e107860302035c0190baa002434b8e890f8622144448a9711ae22bc5fa842d0fee329c1698b770826127425380868053000c002801305b200240f080810a3a00a4033814f029a0a740d7864303e2084410181cd062d017e009801b0662006430d861d05b206140968051140d00a61fb8a0680370cc41218017037602c400882e10c821de400380670561004e1b4801b0e0a004c0048059000600a400d801900be01ac290806d147628244ca83b70f82221454b807880bf006400d802900120164001801300d63bd40368a3b076e0ccc4428a9700be18bc03cc36700f1017e48b852100be1c740ab81c7142501e600480590006050400d83330a4200640148013083a2fdc509811a80db1c0400d406b803601ac380801900260024250879f00b2000c014801b00a2082c33289ef14760b441f483b7055a2234444869b0d2a20f43d1887f115e10ac0e88273012d01ae0148ef50035014600c86231de9006e1b4815f06d229c400d800900b2000c2458a390052281c009801904160edc447880300a1006e51c8029140e004c250800900d600641f486c1034a27ac02c80030cca01b410583b7003624f4156888d11120d9c0f086910d361a5441e87a310fe22bc215843303a209cc207804b00f214a42738097882e1ee441685871ade20aa03cc14f03ee07c2035ca71002600640048a390cca00a4503885500b2000c44488af1c5a122c447880304160146080824d00a1017620c8079005f070c2aa80d70f92214c43c813509c63af4336402986ce0da40048059000600a4017870901fe29c2017c00900b2000c01480ff001201640018a710052122c13b834f0282004c360801904ca082c017893d109a04043fc88010ffe2a543e88a911de618c402e8a471e8a040c0c8835c80bb23941528487056e0bfa017c00315f2086c60683268053057c017802900da049c01780090052017406e842100da006410580590006))) (q (q (ReplayFast.packedGroup 6 0x235c40187a50e860c8c592812f026a0e14104822c8037128400c862305de1984004871f0026175434b8e2d01462b6445588b5115a1cc43978587152e2adc3d288870b5629dc74783010071005618280070486002400980010166000c002800b12660ccc16c871f13f6190c00a801b003e28bc013811f0b0602fc06c8371070e0e143e48879079601fc0da81088037144400d4027860a002400f8a2f023e02fc1b887c902d1006e1768acd120100564fd82430012004c4ea88fd0032198438f80b30baa187434b80a3003a22ac46b8dbb0bb1002e00c866100121c7c1fe837d01ba232446a88cf11a22d4c5798b8711ae1e94444886b0bda0f5c1f784cb099a00ec53e821319521d7401a8742800f0024002871f0002006451c82650aa6002c330837d1192234c46b887f009228e449e866106fa234c43f8dab0aa6233c42b80cd11a221ac44488c9152a244c4f5884d05de0eb46a6800702721d72005c001127a099451c891313d6001400c884d002a0fa40054015800a28e42a98019000224f413282ef0b8e002448989eb06ae1c7c1b5884d15e63cf432e866b10a621744018195020208242f28d6d00e5002e2a9801905de171c004871f001608242f785e706fa396c46488d5119e201c3e5887b11b607f40ca8857028e07ec3c781c90f32289c319400b8012154c38f801916a606fc32e85e3100e236c00583850c65002e2a9801905de171c004871f07de002c10485ef06fa232455b81fd051d002e2a9871f084e06fc3e5887b11b629f41bd4007800e2bcc79e85eb1439001e2f685e916a5001600080090166000c009801905b200141218333000e18bc380891713de28ec49f812b01ba002c504805105a20fa425080f7002a10cc215804b082e096c12c882d040e087c11a8813020a2654045836e802b037441f803f106d002e00282430012004c00080b300060ccc0038701127e28ec4f789170c5e006400a84150016292436284190a2203cc2fd82ed152a00bc11f815503ca159c09d401586661c04072899480170024394870113de245c3178019082a0dfc524841911ed001e00980050012090c059800306660b6400080190c3a1a5c380891713de28ec49f80dd000e070c2aa80a501ee14dc5248a09002a14444ca8d5900ae2264032811104b1001e009893f01ba00244f789170d2e006430e800306660b64003842107d212843b882490cc6196400589950036009c36284d91dee0b240f289a0804f002400c82f100820e0c1c080268037013c0e480468017128400c80090d2e1dc432b842101ba004c182802d006201a41038060800f004c1998007132a002c36284d9001b3bdc5a782c903460802005ca0901ba00244f789170d2e006430e85d50e520bc400588db11be01043ec885107de135c30e85c7037e0824138400b80121ca40098dbb055e292416481e500ad001e50486430026037400489ef122e1a5c19982d900320c141778043040e083410482531e12002c2328b330d89001600480b30006004c16c8001003227ac4898a3904ca29c449e8005000e005c00d83e90c4603dc06e82ef005215142a3855100820174362800d040e01841b7869500bd003615185bd0019018600c8013055a0dbc32c805f902a2a7a02ec4a1070603ec37e8ca90b56013c023c135194610ca020c0dd11c6236c01fc803151a221c5598e588053002400c841501ba128431183e900262f5c6d6885310ba216442b804f152a235c0ca883b10d621f4099842b0d860a9a00dca070c6200240598003000e005c51c8001127a099448989eb003203741778415148e106400d855500ba00bc2e38029041201041d6803f0d2a0212020c1c310ba215c3d2887d008e04d424980fd017900fe00488d705a6006410482ef0aaa171c06e80131a460eb40688c0510da1be404281fb0e861ef43f4838504c500a62aa81c301ba06fc3e5887b008e03b42da401b84ca000449e8a39001202cc0018007002e244c00c89eb082a291c0788631002600a4362801b007e0854458816300c6280c7f281e5021d00fe16c82a31e1216f46388373031900a61328001127a28e44898009003227ac20a8a4708321ca41bf88f68037004c16c8029047a0912002ca39000224f45388265122627ac00480b30026006400280170d2e006c25080f70ee2196406e802d153e20541b7803180120dfc030402d8032002434b84a10ee2196433183e90c3a17542718dad10a621740278a9711ae065453b802785a6288a00dc00914e2001400b8697002602cc0018001127a099451c891313d60b6400c801b002b155406b81c30c3a0bbc02185c70412005200dc0090d2e24f40098a7104ca244c4f5801901ba0bbc0218207041a0824151800b00361b1200ac555002a348c2718d4d10da054444d8a970f4a203c4558026802b18742ea885310ba216442b8a970f4a21ac43e8a770029002e0048697003218742ea872901f6002c46d88df0aa21f64428827080530a8c00dc5bd1fca003613d8c708017002434b80190c3a175439480fb11b6237c54687d910a20242002c013001202cc0018001127a004416c801905ba13dc3bc8d8d0462001420e8531011a31fc10382950906060c1348c70800b002405980030ef2004c27b82dd05b2067c0f48673095e002c7f280050d5a153c58e85f88017004c0048183005a) (ReplayFast.packedGroup 5 0xde005870508d6004c16c80070d8200241978607000a00dc0f2802c806f00940098007001200a41e8803704c2291a01bc913000e002400c854502a60f9c04c8a06805f07540f2851306e60254133805b0521009601a800b03f2002c38281e10026007c0038009005e020428e832f08d603ac38281e100520dcc0a9807103ae13d401240358e121cb400f8036806707540f2809506e6024a018c705132500be0c58a3a80470a54038802c803f1354005c001000f001c0058a39024e002c00380131472002405980030e5a01547d1400f83de147400881cd071e0dcc0f8804500e2079c2ae400b8012001c05980030026003c0f18013001e002400380b30006007c0f7833105be002c28e8a7106e60dac03881cd0ef607c42e08028803f1b14009800f0012001c059800303de0cc40058626801f002400380b30006004c00f81410046003a016c5fb047d003e007872d000e1c32014c16b030e01d40b1816702da22c2013c071021e08ac09d400f8026002400380b30006007c00782650a4206b479a400f8026002400380b30006007c0a0800f0047148416c8f24801f004c00480070166000c177830502ae007c0a0801914e2003c245834f04ee1804233840906e20a1c68286c5062e1ca404482b9056a008c0138a47069222f2013c50b03e9008e2628022803f0dac0ab813f01ae002400380b30006004c00f805504ca004c00480070166000c0ab8019122629c423382d9001e122c2af8149006619dc1de83730722281c0a581c7067e050c523401f8012001c059800300260154538800f0022004c00480070166000c0ab801914e20b64245823b050217ec2a28437046209bc2de8655040e08f412583130202121c40087ff140e069469f401580b2000a005c48b0bf1001e026815f0006004c1b5835702f605043628055039a00140c3816b02c606a2002c0e700a50006002872d000200240598003000e090c199800b002a262400f8027059e3e8a013c0190c461984004872d0d2e38b44558fa3152e0444783401f80160ccc4fd80e5001627ec00c86610666002438f872d0c3a1a5c00f8a2f1b76237c42881111e0e3e8a00fc0190c3a190c19984e700d6081c7848056802b001c1218009002600040598003000a002c49989d511fa0064330833305b21c7c00a86230942006c31783e70a92155c00f80d901960f740138695108a07ec2f98885017e01f2013c6610da222b41808d28803f23f400c800913aa0f9c2ab85490c46009c273801f0d361a54424882b105a105c0148a270f3a06f424a4029809e072467d89b8803f128400c862305de1984004871f15b21b442d588ab116a)) (q (ReplayFast.packedGroup 4 0x360068007002a0b6400085fb005a073411c8254800f00240088019000e01344e6400794e20dac00f8031000e11aa00fc019003e29c4057846b14e20dac1b480250045007e53880af00620464010401d803a007a01ac34b053d00c600c8a7100620d844e6403194e200c41b4836b06ae1b14019c02302e60092018ca7106d2264c538871f000a28e41b5855306ae1b140118657004a00743988167065e2324040893d04620a842988b3f0d49008e00082d90045007e00f820f0529006e00d8016804f059c0c44001842e0002012c6750001007e1cf8000803b1144000401b8c6a000200cc7070001005631d800080131c0c0004007858609aa002c70b0003001c000815f06d6002400a800513d6007c38289d4800b00d40028011000e1c14000401380e20a52006c325071a0032005c3730722009a002c00b02be002c0188013004a002c1da80330032090c00b846b039a001400d81d503ca00bc04a837303ae099c0b3834480370b84014803907d609bc148807102fa023a00cc0190baa187400d803d104e1fda00dc0090d2e006430e86610baa001c38f801f0026006c0518731003a22ac45a88ad152e235c3d2888719d6344c6aa8e8f060e16ac180812e8067004c00580370486005c23582e10c06181c0028033007300a4123815318e1) (q (ReplayFast.packedGroup 3 0x29c41b4801914e20cc4007846a80030044000801914e10006000801706d60d5c1b486c5002600d40124001802e00041b581408003001c00b800d06d600141ab86c506d20b640008015077e002c034834b0049005600b8015069a0d2c2728c70802b000416c81cd005200540128585052a22c403b8522802f0064538836b023223a40198019000e29c40068a07003a005c56d865706d21b04197836b06ae1b14009c02f0c020b64000801306e5005e5388369003a1354006801705ce006a00ec0051471006e000801700360072006c019001229c41b58009001900564f08014801b23a408c800c802b059c013802b030d) (ReplayFast.packedGroup 0 0x4d0006002400b8001000a006403d40058032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h59 h64 h84 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4108,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1756,Z2613⟩,⟨⟨(R u7 Z314 7),Z3763,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1105,(R u101 Z1939 101),Z2796⟩,⟨⟨Z499,Z3924,Z499,Z499⟩,(R u30 (R u26 Z1305 26) 30),(R Z2221 u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z696,Z4035,Z696,Z696⟩,Z1568,Z2386,Z3309⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,Z4125,Z928,Z928⟩,Z1818,Z2653⟩,⟨⟨(R u7 Z343 7),Z3808,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),Z2028,Z2821⟩,⟨⟨Z538,Z3941,Z538,Z538⟩,(R Z1392 u123 123),Z2266,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z733 71),Z4054,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1591,Z2427,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1000 84),Z4141,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1861,(R u84 Z2692 84)⟩,⟨⟨(R u65 Z415 65),Z3854,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1191,Z2058,Z2859⟩,⟨⟨Z590,Z3959,Z590,Z590⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u101 Z2317 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z769,Z4070,Z769,Z769⟩,Z1641,Z2475,Z3424⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3718,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,Z4157,Z1032,Z1032⟩,(R u101 Z1899 101),Z2764⟩,⟨⟨(R u26 Z460 26),Z3885,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1223,(R Z2142 u58 58),Z2892⟩,⟨⟨Z629,Z3979,Z629,Z629⟩,(R u30 (R u26 Z1513 26) 30),Z2359,Z3293⟩,⟨⟨Z796,Z4092,Z796,Z796⟩,(R u101 (R u65 Z1698 65) 101),Z2544,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z873 26),Z4112,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1760,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z321 71),Z3778,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1118,(R u37 (R u7 Z1962 7) 37),Z2800⟩,⟨⟨Z514,Z3928,Z514,Z514⟩,(R (R Z1363 u28 28) u59 59),Z2253,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z702 u94 94),Z4041,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1574,Z2394,Z3315⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4129,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1837,Z2679⟩,⟨⟨(R u71 Z364 71),Z3825,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),Z2033,Z2833⟩,⟨⟨Z546,Z3946,Z546,Z546⟩,Z1427,Z2270,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z742 71),Z4058,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,Z2437,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),Z4145,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1867,(R u37 Z2703 37)⟩,⟨⟨Z440,Z3873,Z440,Z440⟩,(R Z1203 u20 20),(R u57 Z2067 57),Z2866⟩,⟨⟨Z595,Z3965,Z595,Z595⟩,(R (R Z1499 u89 89) u125 125),Z2332,(R Z3237 u59 59)⟩,⟨⟨Z776,Z4074,Z776,Z776⟩,Z1652,Z2482,Z3432⟩⟩,⟨⟨⟨Z189,Z3724,Z189,Z189⟩,⟨Z1053,Z4161,Z1053,Z1053⟩,(R u37 Z1906 37),Z2768⟩,⟨⟨Z477,Z3898,Z477,Z477⟩,(R u84 Z1227 84),(R (R Z2191 u44 44) u59 59),Z2907⟩,⟨⟨Z641,Z4005,Z641,Z641⟩,(R u30 (R u26 Z1518 26) 30),Z2368,Z3297⟩,⟨⟨Z800,Z4096,Z800,Z800⟩,Z1726,Z2553,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z4116,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1773,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z330 71),Z3784,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1126 u94 94),(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z522,Z3932,Z522,Z522⟩,Z1372,Z2257,(R u122 Z3090 122)⟩,⟨⟨(R u7 Z713 7),Z4046,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,Z2411,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z4133,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1843 u44 44),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z368 71),Z3829,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),Z2050,Z2839⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3950,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u84 Z1437 84),Z2275,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z749 71),(R Z4062 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1604,(R (R Z2456 u44 44) u64 64),Z3384⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3703,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),Z4149,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101)⟩,⟨⟨Z447,Z3877,Z447,Z447⟩,Z1212,(R u57 Z2080 57),(R Z2880 u64 64)⟩,⟨⟨Z599,Z3971,Z599,Z599⟩,(R u30 Z1504 30),Z2340,Z3257⟩,⟨⟨Z782,Z4078,Z782,Z782⟩,(R Z1656 u94 94),Z2486,Z3437⟩⟩,⟨⟨⟨Z287,Z3752,Z287,Z287⟩,⟨Z1060,(R Z4165 u60 60),Z1060,Z1060⟩,(R u37 Z1911 37),Z2781⟩,⟨⟨(R Z489 u90 90),Z3907,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),Z2201,Z2911⟩,⟨⟨Z652,Z4010,Z652,Z652⟩,Z1553,Z2373,Z3301⟩,⟨⟨Z804,Z4100,Z804,Z804⟩,Z1732,(R Z2562 u58 58),Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u84 Z906 84),Z4121,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1799,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z339 7),Z3791,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2011,Z2813⟩,⟨⟨Z529,Z3936,Z529,Z529⟩,(R Z1388 u89 89),Z2262,(R u122 Z3094 122)⟩,⟨⟨(R u7 Z722 7),Z4050,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1586,Z2418,Z3325⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z969,(R Z4137 u60 60),Z969,Z969⟩,Z1851,(R u84 Z2688 84)⟩,⟨⟨Z387,Z3835,Z387,Z387⟩,(R u71 Z1175 71),Z2054,Z2855⟩,⟨⟨Z576,Z3955,Z576,Z576⟩,(R Z1443 u90 90),(R u37 Z2291 37),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z762,Z4066,Z762,Z762⟩,(R u30 Z1620 30),(R (R Z2461 u44 44) u64 64),Z3390⟩⟩,⟨⟨⟨Z180,Z3712,Z180,Z180⟩,⟨(R u84 Z1021 84),Z4153,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u101 Z1892 101),Z2754⟩,⟨⟨(R u26 Z454 26),Z3881,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u84 Z1219 84),Z2135,(R Z2885 u64 64)⟩,⟨⟨(R Z621 u5 5),Z3975,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1508 30),Z2346,(R Z3262 u123 123)⟩,⟨⟨Z790,Z4088,Z790,Z790⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3467⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3758,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1075 u69 69),(R u101 Z1934 101),Z2792⟩,⟨⟨Z493,Z3916,Z493,Z493⟩,(R u57 Z1251 57),(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z683,(R Z4014 u60 60),Z683,Z683⟩,Z1560,Z2377,Z3305⟩,⟨⟨(R u1 Z814 1),Z4104,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1751,(R Z2567 u58 58),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3570,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z849 65),Z4109,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1757,(R Z2615 u59 59)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3764,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1106,(R u101 Z1940 101),Z2797⟩,⟨⟨Z503,Z3925,Z503,Z503⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z699 u94 94),Z4037,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1569,Z2388,Z3310⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z4126 u60 60),Z932,Z932⟩,Z1819,Z2659⟩,⟨⟨(R u7 Z344 7),Z3820,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2029,Z2824⟩,⟨⟨Z540,Z3943,Z540,Z540⟩,(R (R Z1393 u89 89) u123 123),Z2267,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z736 71),Z4055,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1592,Z2430,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z4142,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1862,(R u84 Z2693 84)⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1197,Z2059,Z2862⟩,⟨⟨Z591,Z3961,Z591,Z591⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2325 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z771,Z4071,Z771,Z771⟩,Z1642,Z2476,Z3425⟩⟩,⟨⟨⟨Z185,Z3719,Z185,Z185⟩,⟨(R Z1044 u5 5),Z4158,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1901 101),Z2765⟩,⟨⟨Z467,Z3886,Z467,Z467⟩,Z1224,(R (R Z2143 u44 44) u58 58),Z2901⟩,⟨⟨Z631,Z4000,Z631,Z631⟩,(R u30 Z1514 30),Z2362,Z3294⟩,⟨⟨Z797,Z4093,Z797,Z797⟩,Z1712,Z2547,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z882 26),Z4113,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1762,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z322 71),Z3780,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1123 u94 94),(R u37 (R u7 Z1971 7) 37),Z2802⟩,⟨⟨Z515,Z3929,Z515,Z515⟩,(R (R Z1364 u28 28) u59 59),Z2254,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z703 u94 94),Z4042,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1577,Z2401,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),Z4130,(R u84 Z944 84),(R u84 Z944 84)⟩,(R Z1839 u44 44),(R u84 Z2680 84)⟩,⟨⟨(R u71 Z365 71),Z3826,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2034,Z2834⟩,⟨⟨Z547,Z3947,Z547,Z547⟩,(R u84 Z1428 84),Z2271,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z745 71),Z4059,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1598,Z2439,Z3357⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨(R u84 Z1011 84),Z4146,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z1868,(R u37 Z2712 37)⟩,⟨⟨(R u26 Z443 26),Z3874,(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1205 u20 20),(R u57 Z2070 57),Z2869⟩,⟨⟨Z596,Z3967,Z596,Z596⟩,(R u30 (R u26 Z1501 26) 30),Z2333,Z3245⟩,⟨⟨Z777,Z4075,Z777,Z777⟩,(R Z1653 u94 94),Z2483,Z3433⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z1054,(R Z4162 u60 60),Z1054,Z1054⟩,(R u37 Z1907 37),Z2770⟩,⟨⟨Z479,Z3901,Z479,Z479⟩,Z1228,(R (R Z2193 u44 44) u59 59),Z2908⟩,⟨⟨Z644,Z4007,Z644,Z644⟩,(R u30 (R u26 Z1519 26) 30),Z2369,Z3298⟩,⟨⟨Z801,(R Z4097 u60 60),Z801,Z801⟩,Z1727,Z2554,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z4117,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1787,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z331 71),Z3786,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1127 u94 94),(R u101 (R u71 Z1997 71) 101),Z2807⟩,⟨⟨Z523,(R Z3933 u60 60),Z523,Z523⟩,Z1373,Z2258,(R u122 Z3091 122)⟩,⟨⟨(R u7 Z714 7),(R Z4047 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1583,Z2412,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z4134,(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z1844 u44 44),Z2684⟩,⟨⟨(R u71 Z369 71),Z3830,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2051,Z2841⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3951,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u84 Z1438 84),Z2276,(R u122 Z3195 122)⟩,⟨⟨(R u71 Z751 71),Z4063,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1605,(R Z2457 u44 44),Z3385⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3707,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1018 84),(R Z4150 u60 60),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨(R u26 Z450 26),Z3878,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u84 Z1213 84),Z2086,(R Z2881 u64 64)⟩,⟨⟨Z605,Z3972,Z605,Z605⟩,(R u30 (R u26 Z1505 26) 30),Z2341,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z785,Z4080,Z785,Z785⟩,Z1657,Z2487,Z3439⟩⟩,⟨⟨⟨Z289,Z3754,Z289,Z289⟩,⟨Z1064,(R Z4166 u60 60),Z1064,Z1064⟩,(R u37 Z1913 37),Z2783⟩,⟨⟨(R Z490 u90 90),Z3908,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),Z2203,(R u57 Z2923 57)⟩,⟨⟨Z679,Z4011,Z679,Z679⟩,Z1557,Z2374,Z3302⟩,⟨⟨Z806,Z4101,Z806,Z806⟩,Z1734,(R Z2563 u58 58),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,Z4122,Z909,Z909⟩,Z1813,Z2647⟩,⟨⟨(R u7 Z340 7),Z3792,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2023,Z2815⟩,⟨⟨Z531,Z3937,Z531,Z531⟩,(R (R Z1389 u89 89) u123 123),Z2263,Z3095⟩,⟨⟨(R u7 Z723 7),Z4051,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1588,Z2420,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z4138,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1853,(R u84 Z2689 84)⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,Z2055,Z2856⟩,⟨⟨Z577,Z3956,Z577,Z577⟩,Z1447,Z2299,Z3211⟩,⟨⟨Z764,Z4067,Z764,Z764⟩,(R (R Z1631 u28 28) u64 64),Z2462,Z3401⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3713,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1022 84),Z4154,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u101 Z1895 101),Z2755⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,(R u84 Z1220 84),(R (R Z2138 u44 44) u58 58),Z2886⟩,⟨⟨(R Z623 u5 5),Z3976,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1509 30),Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z791,Z4089,Z791,Z791⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3469⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3759,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u101 Z1936 101),Z2793⟩,⟨⟨Z494,Z3919,Z494,Z494⟩,(R u57 Z1253 57),(R Z2218 u105 105),(R u57 Z2927 57)⟩,⟨⟨Z685,Z4015,Z685,Z685⟩,Z1562,Z2382,Z3306⟩,⟨⟨(R u1 Z823 1),Z4105,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1752,(R Z2590 u113 113),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4110,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1758,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z319 71),Z3775,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,(R u101 Z1941 101),Z2798⟩,⟨⟨Z509,Z3926,Z509,Z509⟩,Z1341,Z2251,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z700,Z4038,Z700,Z700⟩,Z1571,Z2389,Z3311⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z4127 u60 60),Z935,Z935⟩,Z1822,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),Z2030,Z2829⟩,⟨⟨Z541,Z3944,Z541,Z541⟩,(R u84 Z1425 84),Z2268,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z739 71),Z4056,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1594,Z2432,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1003 84),Z4143,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1865,Z2694⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1198,Z2060,Z2863⟩,⟨⟨Z593,Z3963,Z593,Z593⟩,(R (R Z1497 u94 94) u125 125),Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z773,Z4072,Z773,Z773⟩,Z1649,Z2479,Z3427⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3721,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1046 u5 5),(R Z4159 u60 60),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 (R Z1904 u69 69) 101),Z2766⟩,⟨⟨Z470,Z3896,Z470,Z470⟩,(R u84 Z1225 84),(R u122 Z2159 122),Z2905⟩,⟨⟨Z632,Z4001,Z632,Z632⟩,(R u30 Z1515 30),Z2365,Z3295⟩,⟨⟨Z798,Z4094,Z798,Z798⟩,Z1723,Z2548,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z884 26),Z4114,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1763,Z2639⟩,⟨⟨(R u71 Z327 71),Z3782,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1973 7) 37),Z2803⟩,⟨⟨Z519,Z3930,Z519,Z519⟩,(R (R Z1365 u28 28) u59 59),Z2255,(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨(R Z704 u94 94),Z4043,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1580,Z2408,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z4131,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1840 u44 44),Z2681⟩,⟨⟨(R u71 Z366 71),Z3827,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2035,Z2836⟩,⟨⟨(R Z567 u28 28),Z3948,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u84 Z1429 84),Z2272,Z3158⟩,⟨⟨(R u71 Z746 71),Z4060,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1600,Z2444,Z3359⟩⟩,⟨⟨⟨Z156,Z3696,Z156,Z156⟩,⟨(R u84 Z1013 84),Z4147,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1869,Z2722⟩,⟨⟨Z444,Z3875,Z444,Z444⟩,(R u84 Z1209 84),(R u57 Z2074 57),Z2875⟩,⟨⟨Z597,Z3968,Z597,Z597⟩,(R u30 Z1502 30),Z2335,Z3246⟩,⟨⟨Z778,(R Z4076 u60 60),Z778,Z778⟩,(R Z1654 u94 94),Z2484,Z3434⟩⟩,⟨⟨⟨Z284,Z3742,Z284,Z284⟩,⟨Z1056,Z4163,Z1056,Z1056⟩,(R u37 Z1908 37),Z2771⟩,⟨⟨Z481,Z3905,Z481,Z481⟩,Z1232,(R (R Z2194 u44 44) u59 59),Z2909⟩,⟨⟨(R Z647 u69 69),Z4008,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1520 30),Z2370,Z3299⟩,⟨⟨Z802,(R Z4098 u60 60),Z802,Z802⟩,Z1728,Z2557,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3604,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z4119,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1788,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3787,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1128 u94 94),(R u101 (R u71 Z1999 71) 101),Z2808⟩,⟨⟨Z525,(R Z3934 u60 60),Z525,Z525⟩,Z1375,Z2259,(R u122 Z3092 122)⟩,⟨⟨(R u7 Z716 7),Z4048,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1584,Z2414,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z4135,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1846,(R u84 Z2686 84)⟩,⟨⟨(R u71 Z370 71),Z3832,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),Z2052,Z2843⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3952,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1439,(R u37 Z2278 37),(R u122 Z3196 122)⟩,⟨⟨Z758,Z4064,Z758,Z758⟩,Z1606,(R (R Z2458 u44 44) u64 64),Z3386⟩⟩,⟨⟨⟨Z178,Z3708,Z178,Z178⟩,⟨(R u84 Z1019 84),Z4151,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u101 Z1890 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u26 Z452 26),Z3879,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u84 Z1215 84),Z2117,(R Z2883 u64 64)⟩,⟨⟨Z609,Z3973,Z609,Z609⟩,(R u30 (R u26 Z1506 26) 30),Z2342,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z787,Z4085,Z787,Z787⟩,(R Z1658 u94 94),(R u57 Z2490 57),Z3445⟩⟩,⟨⟨⟨Z290,Z3756,Z290,Z290⟩,⟨Z1067,Z4167,Z1067,Z1067⟩,(R u101 Z1932 101),Z2786⟩,⟨⟨(R Z491 u90 90),Z3909,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1245 26) 57),Z2205,(R u57 Z2924 57)⟩,⟨⟨Z680,Z4012,Z680,Z680⟩,Z1558,Z2375,Z3303⟩,⟨⟨Z808,Z4102,Z808,Z808⟩,Z1735,(R Z2565 u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z4123,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1814,Z2648⟩,⟨⟨(R u7 Z341 7),Z3801,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),Z2025,Z2817⟩,⟨⟨Z532,Z3938,Z532,Z532⟩,(R (R Z1390 u89 89) u123 123),Z2264,(R Z3103 u123 123)⟩,⟨⟨(R u7 Z725 7),Z4052,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1589,Z2421,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z4139,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1856,Z2690⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,Z2056,Z2857⟩,⟨⟨Z579,(R Z3957 u60 60),Z579,Z579⟩,Z1473,(R u101 Z2304 101),Z3226⟩,⟨⟨Z765,Z4068,Z765,Z765⟩,Z1638,Z2469,Z3403⟩⟩,⟨⟨⟨Z182,Z3715,Z182,Z182⟩,⟨Z1023,(R Z4155 u60 60),Z1023,Z1023⟩,(R u101 Z1896 101),Z2758⟩,⟨⟨(R u26 Z456 26),Z3883,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u84 Z1221 84),(R (R Z2140 u44 44) u58 58),Z2888⟩,⟨⟨Z626,(R Z3977 u60 60),Z626,Z626⟩,(R u30 (R u26 Z1511 26) 30),Z2353,Z3291⟩,⟨⟨Z794,Z4090,Z794,Z794⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3483⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3760,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1099,(R u101 Z1937 101),Z2794⟩,⟨⟨Z496,Z3921,Z496,Z496⟩,(R u57 Z1254 57),(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z687,Z4016,Z687,Z687⟩,Z1563,Z2383,Z3307⟩,⟨⟨Z833,Z4106,Z833,Z833⟩,Z1753,Z2594,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z4111 u60 60),Z864,Z864⟩,Z1759,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z320 71),Z3776,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1112,Z1957,Z2799⟩,⟨⟨Z512,Z3927,Z512,Z512⟩,Z1358,Z2252,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z701 u94 94),Z4040,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1572,Z2392,Z3314⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z4128,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1831,Z2678⟩,⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),Z2031,Z2830⟩,⟨⟨Z545,Z3945,Z545,Z545⟩,Z1426,Z2269,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z740 71),Z4057,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2435,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4144 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1866,Z2700⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3868,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1202,Z2061,Z2865⟩,⟨⟨Z594,Z3964,Z594,Z594⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2330,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z774,Z4073,Z774,Z774⟩,Z1651,Z2481,Z3430⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3722,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1051,Z4160,Z1051,Z1051⟩,Z1905,Z2767⟩,⟨⟨Z473,Z3897,Z473,Z473⟩,(R u84 Z1226 84),Z2170,Z2906⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,(R u30 (R u26 Z1517 26) 30),Z2367,Z3296⟩,⟨⟨Z799,Z4095,Z799,Z799⟩,Z1724,Z2551,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4115,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1765,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z328 71),Z3783,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨Z520,Z3931,Z520,Z520⟩,(R Z1367 u59 59),Z2256,(R u122 Z3089 122)⟩,⟨⟨(R u7 Z710 7),Z4044,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1581,Z2409,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z4132,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z1842 u44 44),(R u84 Z2682 84)⟩,⟨⟨(R u71 Z367 71),Z3828,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),Z2049,Z2837⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3949,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1430,Z2273,(R u30 Z3167 30)⟩,⟨⟨(R u71 Z748 71),Z4061,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1603,Z2450,Z3382⟩⟩,⟨⟨⟨Z159,Z3701,Z159,Z159⟩,⟨(R u84 Z1016 84),Z4148,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1870,(R u101 Z2729 101)⟩,⟨⟨(R u26 Z446 26),Z3876,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1210,(R u57 Z2076 57),Z2878⟩,⟨⟨Z598,Z3970,Z598,Z598⟩,(R u30 Z1503 30),Z2336,Z3247⟩,⟨⟨Z779,Z4077,Z779,Z779⟩,(R Z1655 u94 94),Z2485,Z3436⟩⟩,⟨⟨⟨Z285,Z3746,Z285,Z285⟩,⟨Z1058,Z4164,Z1058,Z1058⟩,(R u37 Z1910 37),Z2772⟩,⟨⟨Z484,Z3906,Z484,Z484⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2195 u44 44) u59 59),Z2910⟩,⟨⟨(R Z651 u69 69),Z4009,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1524 30),Z2371,Z3300⟩,⟨⟨Z803,Z4099,Z803,Z803⟩,Z1729,Z2560,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z903 84),Z4120,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1791,(R Z2645 u123 123)⟩,⟨⟨Z334,Z3789,Z334,Z334⟩,Z1129,(R u101 (R u71 Z2000 71) 101),Z2811⟩,⟨⟨Z526,Z3935,Z526,Z526⟩,Z1384,Z2261,(R u122 Z3093 122)⟩,⟨⟨(R u7 Z720 7),Z4049,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1585,Z2415,Z3324⟩⟩,⟨⟨⟨Z87,Z3653,Z87,Z87⟩,⟨Z961,Z4136,Z961,Z961⟩,Z1849,Z2687⟩,⟨⟨Z386,Z3833,Z386,Z386⟩,(R u71 Z1174 71),Z2053,Z2850⟩,⟨⟨Z574,Z3954,Z574,Z574⟩,(R u84 Z1440 84),(R u37 Z2281 37),(R u122 Z3201 122)⟩,⟨⟨Z759,Z4065,Z759,Z759⟩,(R u30 Z1609 30),(R (R Z2460 u44 44) u64 64),Z3388⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3710,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1020 84),Z4152,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u101 Z1891 101),Z2753⟩,⟨⟨Z453,Z3880,Z453,Z453⟩,Z1217,Z2122,(R Z2884 u64 64)⟩,⟨⟨(R Z620 u5 5),Z3974,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 (R u26 Z1507 26) 30),Z2343,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z788,Z4086,Z788,Z788⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3446⟩⟩,⟨⟨⟨Z293,Z3757,Z293,Z293⟩,(R Z1072 u69 69),(R u101 Z1933 101),Z2788⟩,⟨⟨(R Z492 u90 90),Z3910,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 Z1248 57),Z2214,(R u57 Z2925 57)⟩,⟨⟨Z682,Z4013,Z682,Z682⟩,Z1559,Z2376,Z3304⟩,⟨⟨Z811,Z4103,Z811,Z811⟩,Z1750,(R Z2566 u58 58),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z4124,Z917,Z917⟩,Z1817,Z2650⟩,⟨⟨(R u7 Z342 7),Z3805,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1143 7),Z2026,Z2819⟩,⟨⟨Z535,Z3939,Z535,Z535⟩,(R (R Z1391 u89 89) u123 123),Z2265,(R u57 Z3106 57)⟩,⟨⟨Z728,Z4053,Z728,Z728⟩,Z1590,Z2424,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3660,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z4140,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1858,(R u84 Z2691 84)⟩,⟨⟨Z410,Z3841,Z410,Z410⟩,Z1186,Z2057,Z2858⟩,⟨⟨Z581,Z3958,Z581,Z581⟩,Z1487,(R u101 Z2311 101),Z3231⟩,⟨⟨Z768,Z4069,Z768,Z768⟩,Z1639,Z2472,Z3410⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3716,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1030,Z4156,Z1030,Z1030⟩,(R u101 Z1898 101),Z2760⟩,⟨⟨(R u26 Z459 26),Z3884,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1222,(R (R Z2141 u44 44) u58 58),Z2890⟩,⟨⟨Z628,Z3978,Z628,Z628⟩,(R u30 (R u26 Z1512 26) 30),Z2358,Z3292⟩,⟨⟨Z795,Z4091,Z795,Z795⟩,(R u101 (R u65 Z1692 65) 101),Z2541,Z3488⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3762,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1103,(R u101 Z1938 101),Z2795⟩,⟨⟨Z497,Z3922,Z497,Z497⟩,(R u30 (R u26 Z1293 26) 30),(R (R Z2220 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z693,Z4034,Z693,Z693⟩,Z1566,Z2385,Z3308⟩,⟨⟨(R u65 Z840 65),Z4107,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1754,Z2606,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
