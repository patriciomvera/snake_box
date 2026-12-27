import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2381045 : Store4 := (node (node (node (node (node (lf 57349) (lf 105015642841239) (lf 16443547845) (lf 100066027552796)) (node (lf 7674638256168252833928) (lf 9371810785588751483038) (lf 1144045712696787118) (lf 12885450816)) (node (lf 12819095703) (lf 778319) (lf 16846250171) (lf 12819095703)) (node (lf 8560118009301034123400) (lf 68725987057693) (lf 3244363) (lf 8560118009301034123400))) (node (node (lf 188423) (lf 549473243359494186) (lf 7047274537) (lf 11274838056)) (node (lf 30238247673875) (lf 1859779) (lf 2007219) (lf 15301640259)) (node (lf 123705863954585) (lf 1728659) (lf 572022031244836926) (lf 123705863954585)) (node (lf 7449485359) (lf 139103053717709) (lf 3252619) (lf 7449485359))) (node (node (lf 11342651529) (lf 138551351525548) (lf 15906726059) (lf 11543371820)) (node (lf 17593863946248) (lf 1044953874094915720) (lf 1040503) (lf 917583)) (node (lf 1368227) (lf 1777753) (lf 3318163) (lf 1368227)) (node (lf 62126769446959) (lf 17114587355) (lf 1105999) (lf 62126769446959))) (node (node (lf 1433745) (lf 69823216705567) (lf 130307900350637) (lf 125356540198966)) (node (lf 981871590655615122) (lf 1925339) (lf 852056) (lf 139653010145376)) (node (lf 127004935774371) (lf 6241869851) (lf 3195163) (lf 127004935774371)) (node (lf 483379) (lf 1013431976446263456) (lf 100065759117336) (lf 483379)))) (node (node (node (lf 286739) (lf 9076653869361651925158) (lf 131407277777063) (lf 13892812828)) (node (lf 1269907) (lf 35738289045536) (lf 1007735) (lf 116561118134336)) (node (lf 35736342749213) (lf 1827023) (lf 8389607532) (lf 35736342749213)) (node (lf 10994736874783114616866) (lf 68725718491165) (lf 3277149) (lf 10994736874783114616866))) (node (node (lf 1368199) (lf 9224227823600260169882) (lf 7584161833) (lf 116559507521576)) (node (lf 100615582834835) (lf 11953868503918561476612) (lf 2023603) (lf 917571)) (node (lf 123705863938201) (lf 50583441154130) (lf 140203773386943) (lf 123705863938201)) (node (lf 7449468967) (lf 9298167940976811344028) (lf 10201653272) (lf 7449468967))) (node (node (lf 9887797121270329483268) (lf 1564735) (lf 1941613) (lf 125355869110316)) (node (lf 10805780631) (lf 745551) (lf 8523800631) (lf 17046683727)) (node (lf 15235080355) (lf 6510288921) (lf 3326221) (lf 15235080355)) (node (lf 62126769446957) (lf 53332555800609) (lf 15033171975) (lf 62126769446957))) (node (node (lf 1695903) (lf 106115691372719) (lf 130307497500845) (lf 139650191573046)) (node (lf 10805813403) (lf 7315497029) (lf 8389615707) (lf 139653278580836)) (node (lf 127005875298467) (lf 14967087323) (lf 3227943) (lf 127005875298467)) (node (lf 12282388643) (lf 15772459235) (lf 13087473688) (lf 12282388643)))) (node (node (node (lf 1335443) (lf 9076653868811560468630) (lf 8781695141208057757862) (lf 126454307012636)) (node (lf 12013756563) (lf 869299194036617376) (lf 1007715) (lf 12885819456)) (node (lf 35736342732817) (lf 15101206673) (lf 16980549853) (lf 35736342732817)) (node (lf 1417261) (lf 123709890977949) (lf 3293535) (lf 1417261))) (node (node (lf 22541129293829) (lf 12550774941) (lf 15638241449) (lf 11275206696)) (node (lf 12282175639) (lf 15369674949) (lf 1859795) (lf 14227767375)) (node (lf 106113677861009) (lf 9003002018649834406084) (lf 1148555359906676926) (lf 106113677861009)) (node (lf 12819226795) (lf 1826911) (lf 11543085063) (lf 12819226795))) (node (node (lf 253969) (lf 69823350956091) (lf 68727060930661) (lf 139649520484396)) (node (lf 7969822190145161576584) (lf 1695949) (lf 17114783927) (lf 126458065109076)) (node (lf 15369347235) (lf 1843417) (lf 3260687) (lf 15369347235)) (node (lf 97318524526761) (lf 436899747296051232) (lf 15436144742) (lf 97318524526761))) (node (node (lf 2214731785) (lf 140200686117023) (lf 1957999) (lf 13893058618)) (node (lf 2214846487) (lf 14832771277) (lf 8255135803) (lf 16912449648)) (node (lf 1384489) (lf 53332555817045) (lf 3178801) (lf 1384489)) (node (lf 837769598262853778) (lf 15772442787) (lf 123155503644696) (lf 837769598262853778)))) (node (node (node (lf 872488965) (lf 106115288604825) (lf 1908841) (lf 94569274638376)) (node (lf 14295474329) (lf 811075) (lf 2023669) (lf 1695939)) (node (lf 87046200935750735069642768) (lf 1745107) (lf 572024230805094494) (lf 87046200935750735069642768)) (node (lf 1941677) (lf 123709890928797) (lf 3309933) (lf 1941677))) (node (node (lf 9740061023700435124228) (lf 16980123821) (lf 7315742763) (lf 102266124582956)) (node (lf 1253401) (lf 14027382981) (lf 16980549861) (lf 15301640271)) (node (lf 7084274890716363292816) (lf 1108007568621060246) (lf 3219847) (lf 7084274890716363292816)) (node (lf 1450033) (lf 140202833862875) (lf 12483354682) (lf 1450033))) (node (node (lf 647215) (lf 69823350956079) (lf 68726792429613) (lf 12214460470)) (node (lf 50031738724379) (lf 1794255) (lf 7919698008) (lf 125359358771296)) (node (lf 1368103) (lf 123709622493337) (lf 3227927) (lf 1368103)) (node (lf 106114751766673) (lf 1013431976714764496) (lf 17046757502) (lf 106114751766673))) (node (node (lf 5436088337) (lf 140200551866527) (lf 140203773485287) (lf 126456320278586)) (node (lf 6375596059) (lf 15906611405) (lf 16980598971) (lf 6375596059)) (node (lf 57177356419080) (lf 68725718605853) (lf 3178821) (lf 57177356419080)) (node (lf 531458844581576726) (lf 59380608049250) (lf 138548666662936) (lf 531458844581576726))))) (node (node (node (node (lf 155653) (lf 100617327796375) (lf 9003074085041039229124) (lf 102265050841116)) (node (lf 1204243) (lf 1581121) (lf 62129856913457) (lf 13087801408)) (node (lf 14966579351) (lf 909391) (lf 16846119099) (lf 14966579351)) (node (lf 32438747504683) (lf 68725718556749) (lf 3260747) (lf 32438747504683))) (node (node (lf 319495) (lf 549473243359494170) (lf 7584161893) (lf 13087604776)) (node (lf 30238650343447) (lf 1613893) (lf 2056439) (lf 15302418532)) (node (lf 123708011454623) (lf 14698569875) (lf 4686022498755334094910) (lf 123708011454623)) (node (lf 3154468903) (lf 139103053717661) (lf 3187075) (lf 3154468903))) (node (node (lf 756688309946753158) (lf 138551351525532) (lf 16846282987) (lf 13892943916)) (node (lf 48380659310614) (lf 1044953874766020744) (lf 974951) (lf 1695856)) (node (lf 1466531) (lf 6510288981) (lf 3350935) (lf 1466531)) (node (lf 35737416605737) (lf 9371954918371161129118) (lf 1695879) (lf 35737416605737))) (node (node (lf 1302663) (lf 96114251522628260181950494) (lf 139104127639725) (lf 126456051843126)) (node (lf 1286173) (lf 1053962173398220994) (lf 2056315) (lf 126459138850916)) (node (lf 100617059377319) (lf 6376087579) (lf 3326235) (lf 100617059377319)) (node (lf 3959873587) (lf 1013430876934635680) (lf 102264782405656) (lf 3959873587)))) (node (node (node (lf 9518817198302440767492) (lf 9076653869361651925142) (lf 131407143297191) (lf 116558702215196)) (node (lf 1466515) (lf 4362469408) (lf 974947) (lf 123158187999296)) (node (lf 35736342749209) (lf 1958095) (lf 8389607516) (lf 35736342749209)) (node (lf 10994736881380318601250) (lf 105180088500219139439820828) (lf 3211615) (lf 10994736881380318601250))) (node (node (lf 1630343) (lf 12953542829) (lf 15638257893) (lf 123156577386536)) (node (lf 10268893331) (lf 11953940561512599404548) (lf 2056419) (lf 1597552)) (node (lf 106113677893777) (lf 48384216547396) (lf 1148555360443678942) (lf 106113677893777)) (node (lf 7449600047) (lf 9298167940976811278492) (lf 10470088732) (lf 7449600047))) (node (node (lf 95118293082253) (lf 35738356244535) (lf 68727060930667) (lf 126455380754476)) (node (lf 12416393367) (lf 876623) (lf 7986798647) (lf 17047347326)) (node (lf 12013887651) (lf 15101272277) (lf 3162383) (lf 12013887651)) (node (lf 62126769446953) (lf 436900847076180048) (lf 15033491552) (lf 62126769446953))) (node (node (lf 1695919) (lf 106115691372703) (lf 139104127393965) (lf 105565599039546)) (node (lf 1319069) (lf 7315628109) (lf 8389615675) (lf 15435956326)) (node (lf 127005875364007) (lf 16846151899) (lf 3309863) (lf 127005875364007)) (node (lf 12282388627) (lf 15369789603) (lf 10201194520) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 106115288719529) (lf 9076843046387410583718) (lf 10469900316)) (node (lf 10537345171) (lf 1597507) (lf 1007699) (lf 138551351017536)) (node (lf 53330676293661) (lf 1008921229322190992) (lf 16980484317) (lf 53330676293661)) (node (lf 26391299309580) (lf 139103053766869) (lf 3318163) (lf 26391299309580))) (node (node (lf 22541666164741) (lf 16980074669) (lf 7449976939) (lf 138549740404776)) (node (lf 12282159251) (lf 125908377247941) (lf 1859763) (lf 14228774996)) (node (lf 123705863905425) (lf 14967005383) (lf 1148553160883421374) (lf 123705863905425)) (node (lf 12819226791) (lf 69825498701855) (lf 11543830572) (lf 12819226791))) (node (node (lf 385041) (lf 35738356211759) (lf 62129722662957) (lf 102266795671606)) (node (lf 1269787) (lf 1679555) (lf 2023655) (lf 14227996756)) (node (lf 15369347241) (lf 15101272217) (lf 3293455) (lf 15369347241)) (node (lf 106114751783085) (lf 123710025212121) (lf 917511) (lf 106114751783085))) (node (node (lf 3288473609) (lf 105015911309487) (lf 69826572574823) (lf 116560715481146)) (node (lf 4228128799) (lf 15906513101) (lf 17114833147) (lf 17046683760)) (node (lf 57727649128487) (lf 68725987057755) (lf 3326257) (lf 57727649128487)) (node (lf 1499191) (lf 1876069) (lf 125354526933016) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 105565532897432) (lf 62129454243941) (lf 100066832859176)) (node (lf 10470228114) (lf 1614019) (lf 2056437) (lf 14227767363)) (node (lf 106113677910173) (lf 14698586323) (lf 572024230805094462) (lf 106113677910173)) (node (lf 3288719403) (lf 139103322218701) (lf 3211631) (lf 3288719403))) (node (node (lf 92919001391241) (lf 16980123805) (lf 7449960491) (lf 105564659515436)) (node (lf 18143619768329) (lf 1044953874766020804) (lf 16980549845) (lf 15302516836)) (node (lf 8265006124671624773776) (lf 1108004269683425430) (lf 3227907) (lf 8265006124671624773776)) (node (lf 35737416622125) (lf 17114603743) (lf 12886007872) (lf 35737416622125))) (node (node (lf 9961593105864873607174) (lf 69823350956063) (lf 68726792233005) (lf 13893025846)) (node (lf 10404368998033204142098) (lf 1925327) (lf 966760) (lf 126458870415456)) (node (lf 56628540153895) (lf 14564368537) (lf 3277079) (lf 56628540153895)) (node (lf 106114751733905) (lf 8302034753247350751392) (lf 85772107743256) (lf 106114751733905))) (node (node (lf 11879456905) (lf 140200551833775) (lf 131407411994799) (lf 12483166266)) (node (lf 4228112407) (lf 14832738445) (lf 17114816747) (lf 4228112407)) (node (lf 57177826205704) (lf 53332555767885) (lf 3342661) (lf 57177826205704)) (node (lf 531454995955236886) (lf 57181383442500) (lf 139648178307096) (lf 531454995955236886))))) (node (node (node (node (lf 286725) (lf 105015642742935) (lf 1892455) (lf 105563585773596)) (node (lf 1812127763) (lf 4362584112) (lf 62129722695729) (lf 12885549120)) (node (lf 14966841503) (lf 1712335) (lf 2072701) (lf 14966841503)) (node (lf 32438613270563) (lf 51132995575837) (lf 3293515) (lf 32438613270563))) (node (node (lf 1122439) (lf 549471593488007194) (lf 62129454227497) (lf 11274936360)) (node (lf 10256524826167014998022) (lf 46734412128261) (lf 2023651) (lf 15435874371)) (node (lf 88521223381137) (lf 1744981) (lf 140204578824415) (lf 88521223381137)) (node (lf 7449468971) (lf 9298167940976811344076) (lf 3219847) (lf 7449468971))) (node (node (lf 24740957921293) (lf 138550948757660) (lf 16040943787) (lf 116559775957036)) (node (lf 48380189523976) (lf 1044953874766004360) (lf 974903) (lf 16912449615)) (node (lf 1859747) (lf 53332287332377) (lf 3178761) (lf 1859747)) (node (lf 62125695672361) (lf 1843297) (lf 14227767303) (lf 62125695672361))) (node (node (lf 1433735) (lf 106115691405495) (lf 139104127590605) (lf 12214730806)) (node (lf 17594132414476) (lf 1679437) (lf 8523849851) (lf 15301738596)) (node (lf 127005338443943) (lf 6107586587) (lf 3178785) (lf 127005338443943)) (node (lf 3959840803) (lf 6913040483) (lf 105563317338136) (lf 3959840803)))) (node (node (node (lf 1204359) (lf 9076626847213796245654) (lf 9076870068535266394310) (lf 123155772080156)) (node (lf 1728659) (lf 12953575601) (lf 974931) (lf 125357211287616)) (node (lf 35736342732825) (lf 15101206733) (lf 8389492828) (lf 35736342732825)) (node (lf 837765199746654370) (lf 123709890978005) (lf 3244383) (lf 837765199746654370))) (node (node (lf 1122313) (lf 12953542813) (lf 128108608659625) (lf 125355600674856)) (node (lf 100615985504407) (lf 14295867589) (lf 2056403) (lf 16913031292)) (node (lf 123705863938193) (lf 50583239802948) (lf 1148555360443678910) (lf 123705863938193)) (node (lf 16040468655) (lf 9298154428528259072156) (lf 11274616839) (lf 16040468655))) (node (node (lf 94568470151309) (lf 35738356244527) (lf 68726792478821) (lf 11543642156)) (node (lf 10805780617) (lf 876635) (lf 17114783975) (lf 123159530176596)) (node (lf 11611218083) (lf 1777877) (lf 3211535) (lf 11611218083)) (node (lf 62126769446929) (lf 436900847076180000) (lf 15301640199) (lf 62126769446929))) (node (node (lf 927837191354318982) (lf 140200686117047) (lf 1067481769849749676) (lf 13087752250)) (node (lf 1810589) (lf 7315496973) (lf 8523833435) (lf 138553901154406)) (node (lf 6715398561535624495238) (lf 9224371956933029675162) (lf 3195179) (lf 6715398561535624495238)) (node (lf 12550824099) (lf 15772475619) (lf 13892780056) (lf 12550824099)))) (node (node (node (lf 1597603) (lf 106115288719513) (lf 9076870068535266164902) (lf 138548935098396)) (node (lf 14295441555) (lf 565315) (lf 1007667) (lf 139650862661696)) (node (lf 35736342700049) (lf 1728595) (lf 1139548161054703836) (lf 35736342700049)) (node (lf 59376849494028) (lf 123709890928845) (lf 3342687) (lf 59376849494028))) (node (node (lf 22541666230281) (lf 16980074653) (lf 7315742819) (lf 139649252048936)) (node (lf 12282224791) (lf 1026937276964839618) (lf 1728691) (lf 15033172047)) (node (lf 123708011454617) (lf 1108007568621060294) (lf 9408965512754617893054) (lf 123708011454617)) (node (lf 16040452263) (lf 12913153249393756454942) (lf 12214255623) (lf 16040452263))) (node (node (lf 647185) (lf 35738356211743) (lf 68727060930637) (lf 105565330604086)) (node (lf 32437673631771) (lf 1794253) (lf 16577781943) (lf 138552693194836)) (node (lf 11544101026) (lf 1777817) (lf 3326223) (lf 11544101026)) (node (lf 106114751783081) (lf 123710025212113) (lf 1106032) (lf 106114751783081))) (node (node (lf 5435957257) (lf 140200551866551) (lf 110620845065368920025317422) (lf 123157785346106)) (node (lf 6375612447) (lf 14832738501) (lf 16980599019) (lf 139654889193596)) (node (lf 57727649128457) (lf 68725718605909) (lf 3326271) (lf 57727649128457)) (node (lf 279253416822489110) (lf 59930430972003) (lf 126454038577176) (lf 279253416822489110)))) (node (node (node (lf 37384200716293) (lf 105565532782744) (lf 7047274597) (lf 102265856147496)) (node (lf 14228357266) (lf 1630403) (lf 2007267) (lf 14228676692)) (node (lf 123705863954589) (lf 14295916691) (lf 572024230804963390) (lf 123705863954589)) (node (lf 3288719399) (lf 123709890863261) (lf 3285391) (lf 3288719399))) (node (node (lf 10268844169) (lf 16979959965) (lf 16040960235) (lf 11543273516)) (node (lf 48930482233367) (lf 972891882010476680) (lf 16443547861) (lf 15435874383)) (node (lf 1335331) (lf 1108007568620961942) (lf 3252619) (lf 1335331)) (node (lf 35737416622121) (lf 15101321375) (lf 1105987) (lf 35737416622121))) (node (node (lf 1187975) (lf 69823216705591) (lf 110016382146554406048989228) (lf 116560447045686)) (node (lf 10404369013426501148690) (lf 1794243) (lf 966744) (lf 15033303136)) (node (lf 88859811084653856798556166) (lf 15101272217) (lf 3293463) (lf 88859811084653856798556166)) (node (lf 797232803100295312) (lf 1013431976714764448) (lf 92369177608216) (lf 797232803100295312))) (node (node (lf 14026940553) (lf 140200551833759) (lf 140203773452463) (lf 138550948364346)) (node (lf 10805829787) (lf 8707854109071898083468) (lf 17114816731) (lf 10805829787)) (node (lf 12416524455) (lf 68725987057749) (lf 3162443) (lf 12416524455)) (node (lf 531458844581478422) (lf 59380608049220) (lf 92369446043676) (lf 531458844581478422))))) (node (node (node (node (lf 548869) (lf 7010591510958326464662) (lf 61029942616103) (lf 13087506460)) (node (lf 1237139) (lf 4362584096) (lf 508967238280806448) (lf 13893107776)) (node (lf 1318945) (lf 1695943) (lf 68727664902236) (lf 1318945)) (node (lf 58827831877675) (lf 68725718556701) (lf 3342667) (lf 58827831877675))) (node (node (lf 1237127) (lf 12819325099) (lf 7047258153) (lf 13892911144)) (node (lf 10256632915856606773254) (lf 55531042021381) (lf 2023635) (lf 15436636262)) (node (lf 106113677893785) (lf 51133264076883) (lf 140204578693311) (lf 106113677893785)) (node (lf 4228243495) (lf 8265136760400524181660) (lf 10200743943) (lf 4228243495))) (node (node (lf 24740957888517) (lf 138551351410844) (lf 9224444023324234498218) (lf 123156845821996)) (node (lf 48380659310600) (lf 647245) (lf 8523800679) (lf 16913129596)) (node (lf 11476983971) (lf 5973385241) (lf 3227913) (lf 11476983971)) (node (lf 35737416605713) (lf 53332690051161) (lf 14228185172) (lf 35737416605713))) (node (node (lf 1433759) (lf 140200686117051) (lf 139104127590573) (lf 138550679928886)) (node (lf 50579682598924) (lf 6241755205) (lf 8389615723) (lf 138553766936676)) (node (lf 127005875314855) (lf 4501428942933745877018) (lf 3277089) (lf 127005875314855)) (node (lf 12550856883) (lf 15504023779) (lf 10201096216) (lf 12550856883)))) (node (node (node (lf 1335431) (lf 9076653869361651826838) (lf 9076870068535266394278) (lf 125354795368476)) (node (lf 12013723795) (lf 12953575585) (lf 974899) (lf 126456722931776)) (node (lf 53328528777241) (lf 123709085556881) (lf 16980599021) (lf 53328528777241)) (node (lf 1053937981860438178) (lf 139103322218715) (lf 3277151) (lf 1053937981860438178))) (node (node (lf 13745036271621) (lf 16980123835) (lf 15638257833) (lf 126455112319016)) (node (lf 10671562903) (lf 15369609413) (lf 2056371) (lf 17047249022)) (node (lf 123708011454621) (lf 50583441154116) (lf 1148555360443547838) (lf 123708011454621)) (node (lf 11745452199) (lf 9298167940976408625308) (lf 11275395112) (lf 11745452199))) (node (node (lf 112161730035853) (lf 35738356244511) (lf 68726792478765) (lf 138550008840236)) (node (lf 12416458905) (lf 12175328519692063703106) (lf 2089207) (lf 125358553464916)) (node (lf 15369314467) (lf 14564368537) (lf 3244303) (lf 15369314467)) (node (lf 91882494582086001678942224) (lf 436900846807679008) (lf 15301927012) (lf 91882494582086001678942224))) (node (node (lf 1187857) (lf 140200686117039) (lf 1135037413930401964) (lf 12482895930)) (node (lf 2214846491) (lf 14027432133) (lf 8523833403) (lf 139653412798566)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3326251) (lf 8486285992611741450374)) (node (lf 12550824083) (lf 15504007331) (lf 116558433779736) (lf 12550824083)))) (node (node (node (lf 106663500726406) (lf 101717107875993) (lf 9076870067985174806694) (lf 139648446742556)) (node (lf 14295474323) (lf 680003) (lf 549504032302579762) (lf 1597519)) (node (lf 53330676293657) (lf 6107603027) (lf 2089087) (lf 53330676293657)) (node (lf 1450157) (lf 139103322218709) (lf 3178861) (lf 1450157))) (node (node (lf 9739988966106397196292) (lf 12953428125) (lf 8255283307) (lf 100067101294636)) (node (lf 6715326495144419672198) (lf 1892551) (lf 9224480056518695862450) (lf 15034081376)) (node (lf 123708011454609) (lf 999917878626533526) (lf 3195139) (lf 123708011454609)) (node (lf 16040583343) (lf 15101321435) (lf 12214919222) (lf 16040583343))) (node (node (lf 647199) (lf 69823350956087) (lf 68727060930605) (lf 13087719478)) (node (lf 32437539397651) (lf 1925325) (lf 2023607) (lf 139652204838996)) (node (lf 15302230178) (lf 15101272277) (lf 3211543) (lf 15302230178)) (node (lf 106114751766697) (lf 123709890896033) (lf 16912539772) (lf 106114751766697))) (node (node (lf 3288604689) (lf 140200551866543) (lf 110621361574202983892762670) (lf 125356808634426)) (node (lf 2080595991) (lf 15906480325) (lf 16980599003) (lf 2080595991)) (node (lf 57177826205734) (lf 51133398294557) (lf 3350935) (lf 57177826205734)) (node (lf 531458844581576742) (lf 59930430971973) (lf 10201464856) (lf 531458844581576742)))) (node (node (node (lf 73735) (lf 1531963) (lf 7584161895) (lf 105564391079976)) (node (lf 1237015) (lf 1728707) (lf 2007251) (lf 15033983072)) (node (lf 106113677910169) (lf 1794259) (lf 572024230268092478) (lf 106113677910169)) (node (lf 4228259887) (lf 139103322218653) (lf 3309935) (lf 4228259887))) (node (node (lf 11342585993) (lf 105565599924380) (lf 15906726115) (lf 13087637548)) (node (lf 48930482233353) (lf 1044949476048404616) (lf 2023543) (lf 15436734566)) (node (lf 2886000675) (lf 1108007568218308758) (lf 3285391) (lf 2886000675)) (node (lf 62125695688745) (lf 140202833862815) (lf 1597575) (lf 62125695688745))) (node (node (lf 1302673) (lf 69823216705583) (lf 139104127639781) (lf 123157516910646)) (node (lf 837756402579759250) (lf 1925315) (lf 7919698008) (lf 138553498501216)) (node (lf 100616656707747) (lf 6376104027) (lf 3326231) (lf 100616656707747)) (node (lf 450611) (lf 1013431976714698912) (lf 94568200896536) (lf 450611))) (node (node (lf 14027071633) (lf 7084410014100092207262) (lf 1076488969238724782) (lf 139650460008506)) (node (lf 12819112095) (lf 663631) (lf 17114816699) (lf 12819112095)) (node (lf 11342766217) (lf 53332555767837) (lf 3195211) (lf 11342766217)) (node (lf 101717107859607) (lf 15369789637) (lf 94568469331996) (lf 101717107859607))))))
set_option maxRecDepth 524288 in
private def p2381045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc00080750e52124c04c821704321a2432a866b03be13ac11285090a1610e41c1837507c901d6071809f00de00b403a82170432195434584c509ba0d0c3b04075813e01d40398071005e01540288019005a001c001800101a2157c3be81270c7619ac345834307a2064c1bd8371030e0f961f280a48927037404f8073005e0154028801b003200b4003800300021ca404c821704321a2432a866b0d26077c05285570a7215fc2b6823d0c76064c0ca81870926088c124825d0d2a1d0e1dd84cf0a5d124e24984f1065a0bac167456d89c613cc111825d0d29157e049874c8a870d0c26e431586860df4197418b80e601c41458365062a180c2a185ff000b01cc017805300a2006400280030002062c3a1856c8a8708ac3024315805a027c30282190f1601cc017806f00aa014400d8019000e000c0008355062a17fc0c981870ec20d0c195832f014a0c5c1bd83e58abe0b3c2a18586862b181410c878b0ec20d0c19583150eb6054c1f247938c6e1e0431d478984ea082a1b2c0dd00e2006407240dd806200bc3c485dd01ba17f41b287928317064c0ca843903151e4e04c86288f230c341f1478f89ea13dc17147898f1200bc3b985e501ba176c0398019047617e43c6c2370bbe065422b85f68f131dcc3c4478b8c0a1cac306478981ba027c037802d06ca1d861aa876104321e1e30280990d111d863b0877d81a202643be47618c0e16ac30486050c160d6c3b0809501a2180400b811f02fa01b420c81d50f05158626284dc86cb037401780510036000c00080a50aae14e42b080db06ca0d8419643e58c220f94307478584de09c40364783828206023c0c26504151dfe0af820c8efb049c344477b82c601b23aac4510a191ca61ae812901a10b361dd833c82fb131426d40dd82fa00c4016801b013e00bc2ee87730c620b340be8031005a027c01785dd0ee6187c00c807101ba186431885af0c461dec31987550e52085404a861b002e131426d842302a218b23bdc17d00621dcc30f80dd047218623bcc3e708050b3630f80e30c520b34315872906ba085404e861b011a131426d841f0eb618ba3bbc4c3056e18ba17bc2f705ea14523bac4c3056e17d23b9c07300e20a2a3b8c4f30a291dbe37886f309e6119c25c851482fb01c40be807305151d9e26b83388eb70adc269833a8ea713943a5c4590a111cfe275850a87fb0cb4249850a83a3102c29a417d805e05f42f281d10036054c2f983fd0bed1cc626d855d884617da0e8c02f02fa03742ef417d805a006c037809f0aba1cfc0e8817d0aba1cfc00d802d00de027c0e882170caa13140c8874b0e6107460e8842f08621a3c1f2868c8ea3057c0f4820c83a316ec0e88689029a1dba0e8c5bb0d0e054c346875100da07443a981808ea30b343a8475382ca0f9434747518d160d743a8473f8aba027c038806f003600640168767083210bc21887530e7e173c3ad85d08ed309b4268852c8e7f10bc10c872b03221cfc3b4814d06b6025418980168ecf086439581d70302053401487530ede08e43b3476f86b602543b6c0170ed70a6c14e82c08ed31b441f2c3e5083a0fea3a9c2190e5608e43a947678d9a1d5436a47538ea6039c1c386de8ecb058c3afc75f04d21d8e254820e8d3303fc036431385360a74169869906260af23b0c09501a2005c08f815f03d201b43afc269040d1d7618283070585157604f806f003600b406e855d083210bc218864b0c921d6e1f283fa8abb18ec10c872b0c8e15741f982cd0e7d15762d986430c76086439586470aba0754036811f01a20d6c16686448eb3075403640dd80e601c401780510032000c00080e7032a064c175874301b915760c0814102ad15062a0855c8eaf0b0c16082ef05691d561c080e68ea70dfc073473587d61cd23a8c12101a11d3e267833887fb108c1fe8451047217e23a6c14d002d1d2e34887498846136a3a3c2b708251cc6016806f013e1cfc00d87308e8b155c2d285608e8714e42ab80a48e7f1cfc0a9814f0c8a1d0631f85b30e691cfe32485cf0d461b3c0a687348e631cc421881530c7616cc321821903020754036811f01a20d041ae832f06fe191a398c68d04321cc4166c37f06860cba06ec053000a15b416680dc8d3b1a7400b473d883e136a39dc5c70d6601b239cc41909b51cde1a084dc8e6b025400b47338cda16e400b472f84321caa394c62b0e521cba398c6d90e5a1cbe1ae80d08e5b1a3409a86d88e570d7409a80d08e53187c09a862a859b0b3406c818a81bb15fc2b0805500a2001c00180dd030e0b3a1f8c3f1096d1c9e12e851c8a9b016c167854d0b4a15fa392c25705091c8e18c833a8e430f9c216840e8e3f0434145471d8762146238dc14303d6005a38cc31906691c5e22485088e2b0e1c2854545826601b2265c1df099500e602d80390a96168c2a2455580b6150c2aa4713824604dc03644cb8996056c0fb453d864612da29bc34309bd002e005805b0a6e16942a6453b801614f429d471187260e84171470f871e0e6c171470d87ca0fe2385c00b059e14ec2d085808e130e5c28a4707883a136a382c4eb0a1115c602d81cf0a96168c2b8470389f613f41714701825a047403642df85be005a37fc663083e199237ec2b106611bee37d86e3083e1b9237dc423083a1baa37cc6610846199237bc1c90509) (ReplayFast.packedGroup 6 0x1c721ebc26b04d201b21d7c36f101101ee3f9836f075e0f5c03d8807101a203c4048630901f13143ff85f70d861aac2ea813506ba1c0e26783bb07c20bc41888703102120364048664901712b429542cd899e0b32403c07b07ae201630f8655098a0f4e3ff869080f70ebc402807b06de0f4c13a873f0cd50f4e1d783d309a20eec29743d386de138c285407b864a09b403d83d306160c2429843d383220dbc282880710121aaa03dc26d042a04d414884d10a5e14b41ea83d3035a203403d80d101da021c04e480589a20ebc3f981910a0a17a42f285ed04da0eec403852e8eb3076c3ac444389a214c4297830b095e110c104816708fd1ff613d827d00d91e2e18883e08e3702c40684533842e16ec34184c30e361a3a1ebc3af0fe60dbc299880f06de202c0c8850507ae1ff43c543d784320f5c182880503aa01043958027102702bc03648118f0a14ba299c7f306de14cc407c8090bed14ce1d7819106de202c09a82190a66076c0ea835d101b0f8418483bf00da009c01280d090171a44404c4570a1914ce2828135100914c629984a30a61201e27f8703073a0912402c21905221ff613387fc9007116422b86e49003059423e840e8fff10a426d43af8a0a0c9407683a9875e0b541d447fd81da09123fdc1670f2d1c6e05881670e351fe624683288fef139428547f58b7201b23f9c34706de01d603a83288fe313743f7c4890a151fb604f83b106711fae01f81808a3f126424e851e8fd3139428e47e782ce1f9602081808a8f16842a347e3899a0fbc25b476584261d923f0c33b067a0c7c1e147df89d61f761c0850a8b0f161c16747db868a031a0fdc1df03f51f6625383308faf0e4c1b64699841a082c0d986988fab092410847d3894608223e8c04105811f261be83288f4b0adc3be840d07da0b8a0ecc1590419074e0ec81d300d91e3e228850887a313cc38786d707a213cc3c786e10e1e0d5c36b478f89e61e3c37487a509e61f242fd87cf869213823c7c4f30f9217ec1a486cb0d5e1c3c36b878f0956126c23282b308061f3620c84e08f970d0427047c989e61c3c36b835b07a11f1e12482908f8712b424d87c28f8b026436b47c387c60bbc19847c182ce08223dfc4df0f7b122c1fd47bb816608323dcc4c50cd116062c082ce8f6f043414347b586fe0ca23d9c0b106751ec61a2811701851ebe058820a8f5b18d40a986508f57072c14547a98de61ba43d3c42309c11e8e26186ee8f4302c410b820a8f2308e4328470f89f213cc33f86af0d961e3c27a84af095a128c3d184dd06820d0c1a386e10bf61c3c3d0879109b61a5408382870492092c33480b104161d6c10b86ef084218d23d1c4f3095a1e8c24686af0d961e3c255849b09c2106419582a30f4e119420147a78dd21e9621186f28f470d041a3879f0bf51e8638781350f230d743c843d189e61abc365878f09ea12b424d83d08f3f130c26286ef0cd202c43ad458982be08222c1c5890a7f0b3c29f85828f3b0ab41a683308f370d0419845458242151238dc71b04191e66058820c8f2f0f9c26982b70856104a3cac4570e091e36010802303f512461fc84910a111e2e09881db04320a42249c3bd015e0ce218ac3150926184c20f82b70c21157e27983e708f2117c207852d088e05840b2826702a60632249c3150926157c3c683150926157c18a84190c26108c214860f0bfa0f9c3c5841302ce1584300478d8c22130c26e478b897e13723b0c4c109b9157e306855f0ec2184a3bec3b70ee70c7c19a476189a60adc1a084190c12181c2d584230852183c2fe83e7082605840b2874d0c160d1c2ed804105860c440368017077a0c8419a474d86321c6425e82b106620f5415d472f820e0a1a388c1df03f115b618d83308abf184420f86128aaf0dbc2854539880e146a290c3e90805124e30983150832108c214841f0c1e17f430883e70926137425f84c50c020adc28fc1670825124e20f861106820d0c1a4860b0bb60c6420c86070b560adc269875b0156005c1f7814108250f463888492862b0f4418a860c87a30f4426d4493855a0cc21e8c32d0c2e12fc26184c50c2218041dd84e106820f442ed80b107cb0adc19e43d186820d1c3058365856e1c62196c4c109b50c5618a84e10692176a18ac4db09c212fc26184c506820d0c30886010c160c640cac0b1056e0cea072c4e50a11037615b875b0962104a018c5210912147a017c4ef0441006624784950a39001e09381290d150016264825d03f1000600d800500620c54319801900e2037401785dd01ca17f4039828b0c3e0264314832d0002000c02880a50aae14e42bf8055000e065411b8618832b0654227845b059d0c56002803101ba01cc038801901ca17f411d828b0c3d00160178073000a00643b983150bf217941b2878d0bb50dc61588402865b0c5c1ba832c862b00bc002801900e21dcc2f280dd047603942ed4313856e0cfa13cc57f059d064e0f1824b0445062e268820a800b062c3b9809f005a00142dd8219024e0d540684005805a006c037809f0326001213bc27704f201b20c9c0e306821d841958075891a1372002c02d00de027c0c98313043201d410f8005046218ea189c02d00de027c0c9801b0e5203443be81270d1601d418a82350d25064e341872f062501d606e809f005e0154028802d000e)) (q (ReplayFast.packedGroup 6 0x20de2068413036a090a41ac2a307f520ce15b83e70f2e20c6206882f836a05b60a0816c905b06b41fa482b84a20a12409c1cb0509204626384730a35201e00a80130b65200604f80048faf0cdc19c802b063e0c8400a829e8fa3004c00a85848f87036c3a280a48f3f0adc206876b89620cd2399c1c305091bf600a80130b791abe00a80130e65168e00a80130b45171e00a85c68017060c005405f80be0772356c4c903ed1aae266847908191a9e36c84270c551a8e0e0844b0a9916562aa8594888f11e41f684468d3f1adc1a485ec8d3b17ec1a486e08d2f17041a485bc8d0712f432bc3e9096d18fe0f781ed05b9188e25e86fc8c0f13041ea81690b2517a60ef81f68823104425284148b8f004c2d5455f885a157a2e1c3550ed5005e2ea80168b83172c32b45bf8bae18fa2dec5a90bd116ee2db86228b6716ec30345ab8b8e1a722d2c5d10b49168e2d585a28b43173c2d045938bb2164a2c8c5af0b2116162d98584855713dc15542e38b860b8a2bbc5c10aed0a76015829c852716f414942e38b7e0b8a00ac01505c5004e00982e2802f1aac00b46578d3e005a31fc6ad002d17a62f480168c47195c00b46078d06005a2d2c6a7002d168e30380168b431a8c00b45938d5e005a2c8c623002d161631f80168aef1a5c00b42dd85ba005a14ec29d002d0a4e1498016853f0a7c00b42d385a6005a14dc29b002d0a8615080168aeb15dc2ba45738aee15ca2b7c5770add158e2bb85628a9315dc2a442cf8b260b3a02dc59300b515a62c985908ab316842b445538b42156213cc5a504f1152e2d1854a859f1614167405b8aa6016a2a5c54b00b5153e2a7805a8f2710ac403477b842e1dea2afc4cd0abd01ee181807a8ed713043cf474d86a21d3239ac2a10e691d5e3b587568073007c01c4729872a1f0a06ec4d301b91a06261873c8903130c383447f899a2002155c31b0fad057620e870c800b078c00240238046057214ac295055511de1818476876b0c041da42a9852a0aa201bc01f006d029e01080a6814b008405242f184ea0bc2021c025008502de01380b682df00a40b743f5861611fa0b6c02902d90f0e18483c284870c2c240400780960fd400382428b370c44036459784da0a42121c24306820d0c18a83870e7e19d42b2867f0afb139438a456587760f72121c2430629001e11580068aa3134c15b840c8a670adc3e844358aa2016a1fac237000d0bc626884ff0a69074621384290dc9001e00385e505e2074430243278166082a178c34704870e1c3f841d1800e17941a382310cd613ac27084dd091a1424195869107ee10a412140078aca19ac0e8857f000e0bc20e8c5650cd60744178c60503e70e1c39f41d18aca19ac2bf868b05e206440f981d10e7e13ac0f086850d020dd41c184dd064e125c26d8509086a0fd4167857d0b46165c22e87ff0a65074625f84c109861a5434780b106a60eec3a78337096a12b40e8821083e715fc34582f10b761a1c025869103e61ff434a84c107a614ce30f82170e5107ce0f984e109ba10a4299861e8aff0df4381456585e208c4302838710220c943f8834106861a2c05887f70d2a0eec19c8321013911d61a384dc85e319541788605070e131428683fd09b60fdc346869102a61ffc30f43af868e1582178c655046219ac34885610e7e19ac27581df098a0c9c24b84db0ffe14241fa82439026187a0f9c34106220f8a03dc2cf08ea15fc2d2859a809701ec02587f30bbe01ec178804b01da141412281e70c7608540f984d701621e4a025c2f101da012c121419789ae02d4105404b832e012a1d6c34700e9012e025836f04561cfc2b285e28753009c01485d909a20842025c505064a0ebc10a8291064a141440283ad0752012c1eb424386de1fdc34a80ed1056141419283a90e8613fc121481189a22042415c0ed0a0a090c178836f04ea2042414c0b1066d1fd633887f4904f10a41964533897e14ca394c04101621ca2407c42909c11fbe261841f09b11c0e1a187f08b3b054c3184565868e1fc217dc05b0a96168c2b242f180f60bc42ce82fb0e060dbc3f7470386de1cfc26e83470bc6142c40784e304ce1d0a17dc36f064a14141d782fb0c7e16cc321850b09ca1c0c328482188f214b2336c0af077a0cda2dcc309060a0f8217dc505064a0ebc1b78237075a08ac17d873f0b7219b4381433d8ffe186a19bc337094e0cf2402c00d01390bee1b7873f05f50f9626983e4875b0b4416c83ac80970d741d78311007a012c1b483e08b3b01ec4108505064a201417845518b3a1542412c53508fa01b23dcc4c10f71208e1a183470be1208631b8647103f13142a143a585f20e92407c7f1068e203a17dc50b09ca19fa025c08105f6012c1d642b585360ad240ec36f0fe1206e20c817c90330dbc3fb470386a21c0a402c23707510bc61788804902f0adc19a42f18caa0bc40be481581560ce2178c655098a137420c807b0c7616ec343868306860d1c34585e500820bc4347841d1027054c34648118fee1a523bdc20b041202b43bd480f8fee17ea1d7c127026a0ea203dc07b06de0ebc406c7f70de51e96238851a8f47059c23dc7970be50f5626087a285eb010406842f186ba134c15b877d05e20b0c3d282e307aa0c4423d881306790bc617a82f10575201e26982b707ce103419e871d88e2) (q (ReplayFast.packedGroup 6 0x22d246ac4310805234e1588521886214823edc42d0fb51d8e216876291a312cc46648cf8dda08ec30848cd87ae065c03648cb82d20a7a150c0870541232622883f8918f08ec3004581841e1602462c02700520832461c16304f608222c4c1e90b1123062228228917f07ac2d548b5916a08240c0803f07ad1c7615b85510e3a0cd245ec2350bb522ee1c3832891731a240e48644916f1a3c0e4864a916b009401481808837114420d48b386160c2429548b1877213f429748af83d205a410648ad89ca1f723ddc1eb0f751d8e1f3814f053a104a304c4b307de06fa2d1c6090b45081e3b18206882b134c21782b70829215e27e84cf10ad202e18383090616133c405833e89cf0b8c0098015053e0a741dd84cf067e0cd41a980b683e300540f84323864602241b6444d8026026a0f8c01305c607c40df420f89ce113428440ad8432076c0ea83d700da02b410748a38162135c1a78722911b0e041a487f0910f0d2426e467f86f22232166c2cd090219e2166c8a30ce6221c30e842709c20d041a183470cea178c15b817d09b6194c26080b1059a19fa443c8a30ce6221c2f1834709ba10bc25f84c509821fe4329867f06fe0adc0b3867508260d441dd876a910f10bc45684bf098a194c15b835502ce221c20948ad915a136a434c2b710d1228e45188ad884619ea455c10705150aa61fd83f905d20aa2451c4db0986228a41ac83506611c2625d870891530eec2678334914f109c26d48a3914619e2095c3e70972100a08dc12b02352166214885902ce187215fc17f057d216621188588237046c03648a5856e02c416648a389b6130433f84c50ca613841a084bf0632228c33a83bb102d228e1a083490bc621b615b886c86e312f41b848a18986108426d40bb81760a1a44fc45701c9113e273844f0a11227612b87e89137040c05b410187760cd419b84ad064202dc080852e91330c64440489784ae13242f448958992104c0ac85e88b03142c28482eb06e61602449c249050d22461b783288e1b0df43fb441b88361c32447c44901c92236274850a8897112c44646a383821a8c2a6888d89ce1422445c3190c4522263d5861c910f12c425287b2910b0df4286488383d213540b4821091030cec19a8103010e02da43fc33706761f8425a8105032d21f618c833090f7083443cc1eb03d20a7243bc099047d21d60db83f490e7022c25b487182260a2a3edc3e7082504960688125013906be08b87da831f06bc0c7401b818e006c19547ed89921fb20c7c147031d1fb60ef825703f11e060f38780879b030c3f683cc892712d425484928b370f741f183bf0b3521be1c683b907b921b626b80b10e4521ae0f481eb053521a61dd87188ac711641fc44398446021411082230872036c2b1858690cf115c284486181660c843ad47c983961c7a1a2c3450f9116662cc84290cf6166421480030da610a443085f690cb0d043b04863868220941ee4861884e10842148419068e13ac2b086e50dd61d8433283e70fe2137437984d506fa123436e832b0a120a8c1a882b70776112419a885f893e100a42ec37d0a1521663cb8676904b0ec43f445998b3220cc3e786cd09c2136c1a084c107ba0eec36b40ef849e0a1c07782228343068403d478d8f2e1baa3bac4d507de05a420745998bde17b42d484e109b60d0441184bf0982131426185fb0bc217d43ba83bb066a0f6c19b84ad062202d43fe88248b07097428d445d88ba0b3c2cc438b8b060e2a0c5c26d031503de07b82228a0f0e0c22a85068b6b1e342da48538d721a842e6854c8007000c31880030bba18a431988530832108c20f862d10b218ba42dc26d0e8521661f384b9068e137425f84c1098a1ddc387861b082614540b4819902a9215e18f84b690a7214c314431389a60c4a429c8330bb9000e001885308521bc242ac3bb07bd214e00185f910661b5205fc6c7002a004c2df4003800602fc41cc4290da502fe2f786d3065a0f4436b80bf0d1205f4270865d069209b43a186cc817f072c0bd828b017e13822e3c349101d156e35985c68007000c2bc832d0bf6156c37ec4e10af310a42fb455b8682159441140038006156c33d42e7884e1382001c3470ec2000a0ecc179013e07620dec465022b1b0c00a8013002d000e2ad8833084e000c25c86e48007109c1a384dd091a131419582e700061a4411d831510721bcc36e810b86a21592001c70f0a2a0ddc326857910a60a2c0858115037a1ccc37e800290670d1c27046fd84921ad43a186c88af3070c326455b868e203a2a5c5ed09ea13dc37e4497904613721e7c113050d0dde23386e4837f0a7c15084b6834f06fc0d3817686cf0bfc18083ce85cf0ca4173832a862f0c5c06c8377092e0d9a126c4970769007e269842b1065000e00f854b086a15e42ad8295000600cc05380c4837b06f4126828490a7045c3ed885182ea0a2a424c3470ec1125e18b835f06510a6607980f50a390a5e14b8299092d0ece27783b310912136313884c909f11c4207484d802a004c2c8484b847617f2424c2610a39211e157842b080521161a8833481a7034c1d8836c908709443db48078d0e201a420c4170d7d00861288286803f008400f80c487870f0c19d483f822e0a2a41ec117021a183241dc65b002a004c2dd43c3816a0f0c19a4839868a1ed20d9c1b302dd) (ReplayFast.packedGroup 6 0xf360f384b68387130c0e182ed8dda0aa618c881d0945070e1f9842b07ce0dc4101828b0396070c1854203891210ac1f3871706e1039e18c84b703d207ac2e040338d3e02e425f80330c56130c3bb83490c5e0c641a683350782223c024c62d09c2108c3184033898600cc34786db069200d417386e2806b045c1a68319097e128c1b783cc8067131434f834d063212ec19280b9091612fc15b875b0e32027c1e0888f03a2080c3e786d90bda0dbc1d1883d0c1a030401a80330552039c1fc857b05da152438f81c30091080e25d84f3097e1a3432a85ed0742201c23c83ed082e080c25b488f856e0c64251842b07420e8c355844c8d3f130431a889b09821a7c36b8347111d1a7e260848911661bd4379869f0f1e185c3a286e891670c641a884bb072e188c37484270bd9226e26080b90d3a223e27084290de521fe17386e89017009c015833a8ffb1e3c36946af8d5e13c20b7c1b502dd1fbe0138029040d1f86366839f0c1500e607d819f00711f7612487428faf08e431b47a18dbe08e432347858c2608f4326477b91360cd23aec01f0dd11a7e260869f0d291d6624487dc8e8b0e64252c319094501a603484a48e3b01a43ac471380d22342056c06901591136034844c89cf01a427341f180d207c2380c06911991b2e034887e823701a408d401380d2004a0e9c06903a51b1e03487d6802b01a400a43d780d20f5a361c0690ff909de03482768d7f01a43c246bb80d21dea34cc0690d311ade03487e08a8b01a42a246b380d21c4a036c06900d91abe03487008d3f1f2437944d98c361364332451f885e0adc28f46878476026a338c2350c01196e11a85fc8c4f0adc44045ed891620d226cc1d90cc1128e1a6862283b3122c21288c8818b12fc0ec80c4881b122c2064453820e030a206c453084a0fe206dc08501b61d140534377911e0dc2075c0eb013507fe3cb81ff07c90c2e1bb86f0861312243c742a989160aa2183c1e704190c161f784b1069a1d6c035c027054101a640580690d6601ac2a186b680d71b0c035841f08461afc25186ba80d701a4359806b0bda0afe1a384de80d701ac361835d0eba10c435d82d11202196a034c069060a1a7c15f4305860a1b0c18383090e3223ac26786bf11f61b2a182c341057f0afc26c406980d21b1c1828309072e0d5c1ec42f184960a1215fc6c3083e108c35f82bf0d750b6626b81e70f4101a616c82f10d9601a4343806b06120c2c25f88ed0986131435f865b11e222ca16cc2d905e21b2c36187ef09b21afc21184cd081a1aea16cc2f10d9601a43438307068223cc16c86af02011036035830706161032251c06b060e0c2c269840d87ce10b4206441b88460cb215fc06b085a1c74183830505620afa16dc485050901ae035862685a3108c0be40698d8601a433884eb05a21e3c35d42d185a21afc0358627060e0c2c21683e7081a133425142d188360b4403482da85a30b4435d441b88361b0a168c06b0c4e1b0c22b82d091f7107c196464388320cb2034c06909471b2c178c4e50d8601ac313850908a2115c35d82d182a6190a034c30b06120bc414180690d8612fc266873d0d7d089622a850c83130624112406b8d86128c03582d10d861e3c35d87ff060e0c2c25f84c30d7e0f9c215840c916709b429a438988aa0e2428644a391f6196a035c8fd0cb601ac34386c70d8610a411c8643038a05dc196815b09461b2c35f84cd116523f603586870d8610a419686af0d9501ae36388fd0cb601ac12488ff0d9613043ff86c292030c1c184882891ff0c2418584f309a214d2479c4cf11e523f636188fb885205f20b7c14102dd23e608987aa91ef0c7414f48f5820e000a035c8130d8501a6035806906120c2c29888b309fe09fa479c6b7060e0c241a083430e321aca3d7c4d70f5d151e12583ce806f00dc2a3854e90831dac20b44a3894612ac183830b02b2056c42048f1860e0c2c25584a3082d23ae183830909a60d3c38c480b860e0c2418584bf0982130c26286cb0d7e196c29888eb101612ac10284168203133c08046af86120c2c47845b9884e0cb216dc7050ce10b6609a85b885a30b6416d830905a20c2c27584e50d5e0bc436548f184da14c2476c4c3098a23b23aec0410eb923be0e3854c91db1afc0b3865a91d7134445944c7898e1c1a356c1e30d5923a6124828483fb074431841f583fa123c0fa48e789aa05a444180cb0411239631484270d9d06b60d6824291c7122428446ad84ba1ab2425c62b0c660dfc42541ab8a3a06ac28c481586422052470c3490ec1237e10a820a91bb0eec1a983dc85f70bec08c484f82b2213a220c501088208a242fc4b110bd065626b81948e3b0c1c18584108d470734351459b89a61c720d3c425034d13c62dc859a862f13c418b44a5842612921e1c4d707851a664628698832b0d540ca48d3897a234a461c4d111851ece26b87b2908f0f9c42346078c0e1ee23ddc4d70f75124e1a98492837b117c0de437786ee1932223c4fb088d1aae1f686aa8fa3190c3e846af8ce21aba46dc08701a101f6158804385760b0403e804291b307140bb48d788921432468c38d072a0052243c6cb002a004c2c9407980f201dc24348b582ce13543ed44b384ca079c10444a5885e13540b382b7094a104c0ed81d511a112960b3842f0e8e12cc2528167085e)))) (q (q (ReplayFast.packedGroup 6 0x9b4138826f0b6e20ec03686b3074a0c3c32e804b07bd0d1608d808f09fa13ec24d84af098a130c04880c500660a0c26080b9097e158c025857b0ab61b4432e83a9077614c423e86b30da60d1421487cb07c115ee1ca83990899158e01980c502360eec298808f09fa13ec27f849b095e13142618091098202e425f84090ac60d1c100872908fa1a7c1d4857a8e531844097810a8af710241dd853108fa15ea38bc013002d158e20483bb0a621b4432e855b08fa0ea41a286b307bd10261a582b310f9023e2628033018a046c0488283017212fc204804b011d10262628033018a046c05c8409064a158c136826704de1a7e2db857b8d6616622b1c0c50e86046a204c4c5017212fc047c74304da197418c808e816f1acc085408f86960eec3a7880b097a1d0c136827104ce09bc05b86b3011e15944378683072a07c208dc091018a00cc14184c108121b5c1a3804b0402185c09783510235102625f83d508560adc3a6411b89820f543dc85d907c60f741de811a8403123445d411b8f2e0c440b5806c8123031401984bf0122130c262811b0cce1bb413683bb0e8612b410043a586961ca208dc4c509e60eec3a1826d04e209bc2db86b300da0c441a883e0812300cc062809109821bd437486f3081a1e4207dc39709760c641a585ec812302e424684bf0986131407d811b068e0244257849b09e613ec27e86670dda175c05f826d077614c423e86b3068a224442a4345861e0bcc177806d0ef202d42048210812313141a284c5098612fc25c823b06f60eec3a1852b04da09c4133866307ce11e441d838f063e215c1b6809101bd0dee25c839b06f5046e08d849b095a13cc27d84fd0daa02fc159834b072a0cc208dc4c502360d1642d866682371314075874304da197207dc3d50f720d443cb88610c0d039e1cb8319069612dc435887c818b1234062834701ce03ec1a288bb0c1903ee07d81d11066031207dc0fb018a0d1c26284c3006612fc08d86db0cbe1b7c13684f309721da4297847907820a54232877106de1fe214ac013002a170208dc0e7018a0d1c24687b5062903ee07380c5068e130424686e10f6a185a073c0c5068e03ec062857f018a0d1c019823b0af5031626284c30066130405c80c501ce12bc24d84f309fe13ec27e82950d9a1b4432e86d50ab60d24446826d0c160ea427088e50f2e211c0b583a50236166214ac0c501ce13cc26185630a921e2438b8295062a223436e45498a921bb22b1c7bf0066122c38b869f0db21a9c2b182370c8d1c5e3df80c501ce13cc38b47bf89861e2436d834909c210a437547a1802a05523c4c0b90085039e07386cd0692203c36945c78f2e00a4190829e8a931b6c4468610852b12242e3878f0db1039e07382950912152434f80e7897a131426184bf01ce0a5426185c704061baa159c2b30eef0b8c009801505350a5614a87768e2f1b7c38b86e68eef00cc34f86d90dba10343d046af802600542d2469f83a21f3a14ac2950dbe0d242bdc80f0de10a5626284c3097e15ec1a482948af712f4073c6db0cbe0f9c0734555897a0e841bdc4650ee10d9623c8768852b130c40781018dd60f9c2158371037a031e18c83930945031626086d7098202e434e83d5008621fa019c48d0d3e00cc06283bb018e18a41a3810109c2106419588e305460fdc224862d10be05d625f87771089040606280c70c520d1c019869f098a186c30f80b90c6613cc3a1824904ea1fe4143836f11e9031e06280330d3e0eec1a584bf0eee1c62062c4c300661a7c25f80c506820d1c063868f10d21a22063c69f0066031406383470682131426184bf06f612fc18487c902021b440ba86e282030eec15b83e50e320cd4013865d0d9e12d424f84ad06421e5c0b481be818f0d1c1a084c3017212fc14a87c9018e040407586d0818f1b5443486ec818b00cc34f80c5018d09f60f38788818f031c344827d0d26012c1dd84c50caa130c34784bf056e0d4419a8337095a009c1ec852f06221b0a13ec3bb09861a3c25f84f30a5611e415b83510efa201c1cd8205861a0f62063c3bb09861a3c25f834b06c90316019869f018a1fc4270836f018e041c08540c790a2031a100c351102d031634f8033101e131426182050de200cc34f83bb097e13cc3a1852b036e00cc1a8869f077602e410e880f098a130c375866503a21b9415b83e504fa1efc0138201054601b40628311005a0af2102c6f106a20eec27987430dd619943c6820507c90dee369837b0dd50a5626184bf052a1b54376837b86ae21a214ac6d301d70eec18c834b072e1d3c1ee808701d5070e1a8839711150406279874306a20eec1e282b707ca1c64080802704f6182c3f086ae82eb1d1430840bb810e026a019c03301761b34315834701f7203c36e40bb8176187c1a4880f0d2102ee1a4803301f618a4024848d022e0d2400d85ad0c4a0fcc3fc81af06f60a2c03980ba81f700cc1a4880f0da6045c1a481af10a2138205dc7b106560a542bd80bb0516067c07d8554806700cc0ba86330c560d2402484c3040618ba0bac1c302ea1a34345871786920b9a0bac1c3006612240ba86df0a931b643c786dc82eb045c1a484e1018e05d441f41c3898600cc0e186df04061b6a0e1c4c30172070c021868e87f313fc1e64043856210ac1a682b70085070e1a481170385) (ReplayFast.packedGroup 6 0x1d7c087427b8f72130400485fb01f602c410a8035032e03442ec827a832f08541358493032d00d626080090bf61ee405884bf042a00d207dc4c101f61bca121c131114503ee26080090bf60d5415484c10d2a0cac26086e905ce108c00485fb0f7202c42ec84bf06121bd407d85c3056e21841f284b1020a090c3038416848706dc0368243007a0c4416b82b505790b9e26080090bf61ee405884bf0dc20c3c0e582ed05cd0cae1548249098200242fd87b9016212fc1958635068b085c0b3887b0fb50cae26088130d290c3e31a821702ce21ec36542a9898200242fd87b901620c1431a84290f960aa2182c21702ce081a176c4c1001217ec43883430f8a185a154c7b9098200242fd80b11106130400485fb098217643dc85c310c20a7a150c4fb104102b60b380ad030109ee1f3842b0f2e154401e81b500d904c604a829c823f04c408f806c84c702c43c04205802616f20edc25303820a120e7c013002a16820d3c4af095a082c293833882f704a424483110aae0f6a038c6c30a8a1e2a01bc425039605ec004828b102601c407981a7006d06be0b48412833f122442e4175918a1b0c35d413b80c204ea087c03d00d9042e00480390bf1039e00f86608187026430040c186320652024c47108161f5401840398be60c242fb4035856e1b2a019c1670069002625f80330012030426184c501ce00e433183bb04da084c2978589095e012406140e7818200cc26085d90f7201a41ea40c391861c0435981db0b2d0306004848d00720f54261868f01821b8c06186d1068e1fe41b7832b01ce1bb427083f711c5039e27987430216092439740c3807200241ea84c3017203ac37680c10dc60c2437540c18072130c01980c10dda238c0a9864b08ae1baa060c03909861314331800907aa0eec05c84bf09e603ac25c80b70e861b4413d83470ff20dbc1fa845f0a2900e60048033091a12fc01c87b90182131432e834706560a8c1a8842f056e1df435582bb061a20ea05bc4f30a5500e601c803302ce002425f8090807300e401981670982123437a80b70dae0d1c270832b11c60fdc3cb86e8816f13040198167001212fc1a585d9085e0adc05b80dc807300cc0b38009097e00e4048c3bb06a210bc15b876b082501ce23c83ed082d00e626083d1098200cc0b38009091a12fc01c84c10bb2002425f839709760d2c073887d07de218414d40398dae0d1c3fc836f06560a8c28f851506a210bc15b841505761df421e830d090d006e13a874280130024261801b00721b4436d83470ff20df41bf88ce809300342d240398036131402480330072197c0b3826d0426081c01380688073006c2628009069200e432e87f906fa0dfc4638666807312fc01981670092006c1368213041212bc1038027013e0d2429781030e3a114c148401b898a130c004803300361b6c32f86cd02ce0d1c36e84e108461e5c36c401b8986002401c86d100361a3a01cc039098a002432a801b0cb900e61a4803302ce024400d869109c2108c3cb868c803712341a4803302e2045c0d787b10516006c1b3828700e600e2048c03302ce0d2400484e10da6108c3cb86ce8013012424480090122130c36d810f0dc6030c3768549046e1d2c32540c3806613142618663042612fc13685890692030a087c09109861b6c1a48009098a198c02482ed0066084c25f826d0b12030e11d8611021e030c04f820b03d6169201ac051041100260248033097e130c26280090d1e05d432a4009806a130c04886db0692067c26186bd0d4a131415480090dc5067e26187a705521b8a048c0b9097e02440248033031312fc0bac16706320d3428f8861056e10bc20a880b066a104c2928608806b00d43488035097e00cc261868f098a195418c80490d2613cc25d811b0d1a1a2c1a487a682370f9c02884b6806b130c06086db069200d437d84e081b721e425b40c587420a52060c0b9097e02440198167063212fc1a682b7085e202c3ad80b788260fbc15040a784ea079c108405182ce21e43ed4009822e00cc0b884c10912123c41f82870a12142c3ac8581041e067c175845906e6154c2c3856f0ae615d40e7805100e6098c06080a701b600240c4409186320d343134049898217641ea87b9006601a426086e101721a7402487a8811f0c143a3404989820f5425f80330f72059c3ed8695022e21e402488930421012625f83d50f7200cc0b380b30ec500ce2608033011e18d4262861b04da01241dd8743095a05d2024c08f0c560d240488629016e0122048c08f0c5615fc04840b7811e130c3c4862e8123023c31583490c6202443d3862c8123023c01984c10c6a131430d84c30c5e18cc0ec84bf04da13cc29783c1109a18ac1a485550c52212c3fc408f80660a0c25f80c50122023c08d80b709861314025820504da198c32e83bb071a080610084fb08f214aa102c2830096122425f88b107761d0c27d82010ffa1b3a100c39506961c4c009829d0e3102de019811b011e024405b826d098a136205bc033018a024408d84c3040a02dc368834704021ca205bc0c50066046c048808f0e8612bc1dd8531098a130423e84d9075202da102c4bf116202e43a1834b09f61594097844d07760d2c10241d989f60d9208dc4c1011e1ba404881d90de5023e04880c500660a0c08d84c5011e13ec27e83450a4e)) (q (ReplayFast.packedGroup 6 0x8433a889305b103ee10b84d701621d44121408d811a012410b873709ae02c407d81970ea204c42a1810e8277059c26a8762811b1cdc024808d02ce135410b80b101f61eec0bd408d811a12e425d8149027506b6020819e811b135c046419f856210c4160408d8092085c058808d0ea2090c0a4c707033d023602481ad042e1cdc0588751011a090c09dc5430d9d023610b8041016203440d7813b011a02540a441af842e02c40bb820a811b10c410b8041016203440f384f90d3201fc162809d07fe023425b41ad80921cdc0cbc093042e02c407d817b8ea20a72092c0270052018c03287ef060e0a02082c2350c2103ee05886ca8093012409286db0e6e13542e58861056e065405886b7066e0414441829e80930124092817b0d1e1cdc43640498092049431781790c52026404a85fd0b22044c0f4889311cd01260928737032e05e426d841901f6026418a8177035a025426b80b10e460c6414e8339076201243ba41ad915a1bb207dc0fb0da1067e2a186d0832f049439b84d7016205ec04c80950e460c640bb829d032e067c0d5c3cf0629067e124825111ce19e20cbc18907de0fac45386e282f7049439b81790da2136c07dc0fb11c9049609288a10c5504960928196829313e425d81e709ae02c418c8307118a06fc0a48188824b04940bd817986861d82092c40502f2135c058812502820c1a0bcc179032f228430f41798a8605e40bdc8a10c3a18a40108099022617f20bcc1e70a86228431480cb013202542fe859109ae05e40bd418989f212ec25b417b828208420bcc113112505de25a88790f6505d604985a4827703fc09d828082df0a1c142807703760bea092c1e7060e06cc105410f8c1622b436a4025804a043a085c1090222153a07bc4d5115d02ce209841107da06b2048c1ab00f61462038c19102a900e626a816b04e6084201ac0f7087100b61f781ae801300b426180350db60f5425f80090bea0d4c262866301620eec19b802b00721bb419c83190da212b425a84890e2a18440bd86c30d7614d40b7821080730eec0588353067212b419b802b016e1d0c0db8070806b00b426184c50cc600242fa80b107aa12fc01a826d11be07ac0f485a4806b00b426180090bea0d5401684c3012212fc00485f5098a198c01a80390da20d0c1ea80b1042e123419484e106fe1064308809300821d5c092887902e9024601684c30dd6130c01680090bea0d54261802d001217d42628663006a02c410b868f00820344083828b02a622da01cc2170162228c04a88790efe169201ac4c3005a1a3c375802d098618bc00485f5039600e401a86d0807300b4261862f0852065a01ac09910e21842016c4c5016612fc01a8167007202440164035807200d401680090bba02c41dd835307c9036e0a785ba8073131401c80b3897e00b400485e1006a186c1aa82b7008210bc29986ab05860bbc41d83c10ee500e601c84bf016202cc10b816702160832059c039006a18ac3188035008618b42118197018218a201cc009006a17740b380390bde208c3cb85f30aba138201cc009005a00d40c485dc806b02cc06d8035005a00e414184c5001212fc2f0866707760d4c09a85650096197443782008167036c01a802d0072130400484bf04da22c4059821501621d0c1a981a681670764136828302e217e401b83bb0e8614c425784ff08fa0ea435983a50bde012c2cc403981b6131401c865f0cce067c32e8203056900e60bb80db001217e42bc80390012080c05940db806a131406d817702f21984332840d0fad05de0168035097e09b405888df021712d40ca40db806a002411c85f70bbe10a40e28177081a056423d4037802a081201ac03506aa00d41a080090df900d601b8035098a036c08582a90cce0ad633083090cc90aa6452802c854f02c41f2429589f613f400a40db806e00d401684c5097e13cc1dd852b08f211f406d80270162151446e838f073620ea06dc3bb066e00ac2a288dd07361b1a01bc035091200dc34580db0d26142c1be83810f0d036e08580370d1a109c34584c50caa00d401680db0d12065e1a184e081b713cc18c88a30976025414e88790fc500de06d810b02e2065c35386b50b921b643de82a7006e1b720cbc34303a2138206dc10b006a131406d81970cba197c333875904f7026418a4197856e228c36786d506121b4a06dc10b006a131406d865d0cbe026418a88710396199206dc02d09e605c424584bf0162065c35386d90d9a0c6445184bb067220d41e083a1052a0fb406d4197856e228c0cb887103961b4a0cbc6cf062a08f4322840d0da5042e085817982e2007a085c03501f7065443087970052232a021c1950f2e05a42e34035805a002401a804301f617bc075810a81f7002424580350be6109c1fd85e50b4e17ac15380370bed010e00480350be6109c02180b38bde208c2704043801217c401a85f700120c642f285f3084e072c08588710976176c1d185ec806b002426285e1006a02cc3cb81690b7900d6016803507760f9201ac009006a17bc41186fc806b05c4021402d89821ee400485fb0bb202c401680fb042a047c0b5875e805b130400485fb06aa1ee426080090bf603ec10a80b10bb203440168635060a00ec1eb402d898200242fd87b901f6085405880d1005a176401a819704f61ba4213817902b2) (q (ReplayFast.packedGroup 6 0x6ce0f184ef03661ab20e6c2a5065d05a60828285050e04240e081cd02d2032c1e28105057a0cb424180310a36125427683b50b6a165207ac2bd0c7216c407a41bb8dee08d41404189876211c40c440f581ea080a0b4c25b02d20414141828503720cb420c841f0512054c12c416982d2041414281cb0c3a13bc28d848309b503d6143828500ee03d206dc1bb01b502b626a80ac823712f408d430789aa0d12176c42f05d9098e26b8262815b084c056411b89aa046a182c1710b310c0e00484dc85df12f420441a789a2069a176c3550a6507ee00481fa82df04cc0b7405189520142131c21504c50ba626883f885cf07a447342db8012150a160c0090e210ad600485e8855300243ff42a186a619b2041c3c5010503161cb80c48073079c01c40a789a2029a13ec4d104f90a6626682a080e71334039402d89aa00b20e3c3f3061505a626d8105032e0a0c0e38169050a107c20c823304b10a2610b84190fce1bea12cc1b9042e1f9c45b41c78852071a0ffc4290bb904160cb825104ae07fc15a810504a20a22082c25903fe09240cb81e709b6107c45e8217021e041212cc2510512065c0ff84db0852196a0ffc25703fe178414c85b70196136c26e84190df21bfc1a082588533095c19e41ff84a207fc144c4db083e216433c41ff84b6092416c80e30492079c0cb84f90196145c26d84dd083210a420f8423068218bc26b862d0f5e06541f381ff056e21842a8831f077a20dc07088c084b71ffc2ee84db02d3107c2118168844b0444145419788ea024e0cb86f1012617e4065873d0dda089433383530bae136c16884190dce09660208797056e0b0c0b2866d0215089639e86ed09b6108c3fd86e6832f11d40cb87f706de139438a8613019617dc094822510c61372112c1970bee024c102c24904a2095c33d82d90cc9065e272822508ea095c12884e50126065c3298715113e0814300419784a2092407284510e7a065c2f186790cee085c019c4d50065065e124873d01ca11440cb422589b60b6c284419785b205a63d185f48127024c37887ff0c65024e23a81970d821aa431882a90cca15f430985f709b607f421086eb0f1a024c0b48016832f065c40985ad0c42189427287f70a0e0dd4142828705321a8a0cbc47504a21ffc30e8225039218642be8196844b1ffc2ee86250b5a096c12c80cb078a1cf431784db0832108c31683e706ba0a2c2be82fb00de0adc2a887970cda06d4014806c8403135c3cc41d983921c7a0e3c2330dee18620e2c4650fa103d607a82fa8367088409fc13f004506ae1c18224832f08c42fe418989a61e7a0bdc54501a105be1ae878a82af0444100414986a620a20a2c3750a1502260448228821f13543e0410b862201b2065c517064a0a0c06540ef8d5a213c28d40e78b2a0ed206dc44f11dd032e00c80cb0bde238436640cb8032125a041c349104617ba024c2e907f9006602480190cd21a54370808301b61b5c07387370c2e044c2ec831900820a2c0be81b9083202543b6878301961d6c3778481029e1ba2073c0190f8a036e00c810e8107006402486350cd222840be86ef084e1d7200cc0190092197c34580830dbe13741a084e504ae1fa41d881d90db602360be82570a72225a041c0490032197c345808301ce05f406d86d9083a0264306808d04ae172435a81710c8e225c1428287033a071c084854f02ae156409e802281b7053c0a4408380321a2c024865f0e6e095c041867509de206c0be87ed013e225c28d8159080e036a041c0190092020a06dc0dd0db5020e32f868b04ae172435a80b9046a18343f682870212225c142819d0216154c04e80830149030e0e4882a810b03bc0b74019810a030c0cb8085069e0c6402480c30caa039c04a85b309b6006412e866b0632053c0a2868d03121074144401980321a3c20e814f0d19030e04280490186021404c81ab010a039c0248319013218041e7817b09b602542dd80db0cc210741738662810b01240bc865d0d12021416086d4810b150c34481c5017206cc30582350ce613bc0ef82570fda088c1d9851d010a0d8c3e142bd86060c0401842a989ca095c44e87330a1603941af84db0ffe146c1c18433084e1172073c0e70092197c15480e7009218ac450801f0db50aa6353817c832f1a4c27280990c0a0e0415440e781ce0af40cb8605115a1a4a144c4d30d1d065e0cb83190092039c30f86550e6e0a2412e866b012a16cc450868f05cf134c17342898092195418c8711013e1d6c14442e787de06260f6818880331d6c15b80188583227426e83c70fed0af604c8196856b19c432940c38186095c1e7827a8187199c45680c281cf065c024809901ce186c0d985fc81cf065c024809901ce06ae12b81aa81cf228426d8663084e039a154c50b0d250a26265868e850308cc2ff420b83de14f2102c2310c6d080e277851c8403071c14441d9856e0f9400cc09f003106a60d481f6832f065c02484dd06862284368801f11ca136a00cc4d303ea07e40ac84950032146c1d884711081071602481790cb903161c980c48367095c1e741af9062104a0cbc1790c5105ee12b82510ca501260bd80fb02f61cdc43680490c6a012445086ee82f7012436b8049021f150c370408d829a0522024c08d0d16012439b810e829302542e0410f842e02c402080d1020e) (ReplayFast.packedGroup 6 0x1b6c37580c3016e07941bd83f883cb002414a40b785c202da061c6790386030c377417b82f61dc20e1c64b06ea0f0437541ad87820dd205ac40b0da202d40d686ec816b070c05a821b08161b442fa83ff0db6002426d86fb097a0ac43a2832f07660dbc20641c388161b441ff86db0dd6070c37683f503c902d605a862f05521baa05ac1c30dda1bac05a825f0dc502d605a81c3084a054c1ff86db0e8a091a0e1c425035b002426d81ad09b902d621283ff0db6002418184db016a198c0d686ed07aa0fd42ab84a4835b17d40e186fa816b109418c834107fe1b6c2e884d7086a19e405a871d035a1acc13482730b12169205ac4d707fe1b6c05a83bd05f506b61ff86db00121744148859707ae1bbc18884ef035910d62fa842507fe1b6c11683b30df51096368840b821617d2204c041016210543b2811e87ff1bac00483ff0ffe18ba1ffc6eb00120ffc20586ed081210941c983a10d5e104622f88d2881710241b786eb08161bac204836f02a61042204c409084b0b6c368441586aa1c6a208c7550dc5103639f86788817202432544098dd6002425283ff8e921b8a0bac14f02e90ff625e873511ae100a1fdc4ef0e4d0fe622f86ae87eb138c27283f50e861bba0f2c78f0a16079437143f789ee13d435743f589d6139433c82670ddd0f2601086d085f70d0419c40db898a02f626d84dd00ef092c0f184c503ee07e427585090a160bac1788287033a12140b98077017a03c41e4857105f619fc06d43d5898a0a521b2c4e3095a126c285836509b90f4e17c8402879f0c941e1c10b00410f06214862f02a61bea0e1c34903861b6a1d9c1e70172135c18c84a505020e541c6844c85ef002418f83350efa0f0400c42ab864202ac19d400b89de088c01780d501ae002a112c22f0ce5023e04785f4835b0f841d883bd0a3a1c743e34185889619fc1c4854d0d460892090c4990fb103ae0d6814f0539037e004873906e103261ab83d101be03241cb84bb0e12033c171845f0765033e1cb84bb06ae033a064c39709760d5c384818501d6026404a82ab047e032417180cf85ee21f2064c45f11ba048406781330192038413e83c304ee16dc2ea82d10b9d0f0e21e852d09521102155c357026a0e5c2b24185872e12ec0c2846305c5037e1cb83570636188c17082d507a21c242368233047a0ecc1dc886f05560c8c04d812101bd0ece37483a9869e1bca171c2e3002a004c14d829f06610e96277858286d3140425b42278022026a047c4c109b6089c04783a506820e5c1b48260874b17e42728557044e0cb4130834106d316a4187855d0be50c3e311814f11ed023e11382b7011e1d841a084d31131023e113830f085e059c047430f89aa0adc26082270a2e17743b083410e320c641e18369094a229c2f9408f89aa023a130c1ff0bed089e18785ee831313440c440f984c2088c07c851c816f02dc43a88b0836319fc142828702121a8a05bc3b9016d063611381b103190e0e30f800907a50dd600484da86cf0d2426f425f88a20d120d2c25f0442069428d436586de1e6a1a9c46908c2004a1a7c0090e910d162118490867b0b54170846c865f0d2c43e4329872e0cc2193c3ff096d0a9e099811f00310a5637d84da85130a1c05e82c084ff0d24181401b84fe042c36a86450012006c44386cc8037006c33984eb10ce1b4a13fc10b0daa197413f86cd0216191436987950ce61bdc27f87dc803713fc00d427f86921582044c1ef011109ce0f58326840b0be423741e586de12920dec5610cc9066e0de86e481ff03fc13f418984ea08220c2c39b08d61dc20bdc39f047d05a617b846502550516171801302d1049630a839d0dbd044608b836682170d1c18140e789f613f414a8716819711140c7408d8e86191a042c4e9028900e60f28185005d008606580b3061e00840cb80390cf613bc128835d09822284375842b0a36062428e4039832e032c059830f004213040b884db11421064375878d003e0adc014816b0542042c01c4021810a065c065808d0cf6065c36085d3078a13bc12884c103c200840888109044600bc28e828501b2066c073408d861e065c065863100820d7410281970d82174c042830f098202cc06583c50a2e0a0c26d81250cca1fb414380f10222225c1428159033a1e3421a808d080e163c27683b50061049610b82d90162135c092827302f508160cb8204810b024c0cb87850196065c0498289078a0c542e986c1046a19ec277808485130944153867a80730d7401c408d89820232042c1e1010902ce05986cf08361b4a059c1970dca16e40cb863101660c3c06584c70dd60d7421787ed013e225c0ac80dc81670ca418784c1032e145c26d84d7083207f437d828902ce0adc05942f5842e0bd2195c00d0b790ca60cb8664854f08d4309403980720a9a187c1970bed032e26085170506006406585ee80730d7405883bd056e00e401282c281271304049430b86620c261568776857b0c7400b42b383220a0c0718246837f12b427a84f7037d0a96175838a85031404341425b8a0612da077c4c901dd09661cc82038662025c14d41c181c6026a0dfc2b3066106ee0a68016832f130423a80f482d300540df41058012065a07ac009037605a406583c5020a065c18a86f7047a0a140e080f48377065c0828169037502962b585410149))))) (q (q (q (ReplayFast.packedGroup 6 0x27c002866e805b0d042f583470d6205240df83190e460c2c043802d0aed11f625684f509ee031223dc149037e00aa23cc4490e0911ce004873d0d8104461a4811088b30f0c3584453801211d4358440b91721b4a1fec3e901bd093e12786dc81df0974077424f87fa1b74127840a84fb02a413e445185121372127c153049d111e04984b280c711c4031433f81860cfa204c2b1094a0dbc1fa43458082053c04a833a849f0d1412786470dba115c154862b04be1b6412785f10012143423a84dd06de105c3664345849e191c36e845708120d1436c44098dba1a0415484090c5511161b7850c888308643f2407b801213943f4851b089e1fdc072835f05d601ea21cc3870a1910d60df82aa885f0d340e1442b88ca09ca20bc341061d033e22f80cf0791101618c830b837e052444040c58976031418543fd80120ff2195c09302ce046e08d831d0655002e01c800a870b0d6c07541e982ea024c0f484b6849f093c20b862a849f101436f842b00120e14067800f049e0dc21c2c6d900120e12216c35b061d093e26e838506821b6422f80c5061d04261278109050d10ae004873d0db9101620b862b00121b3408585f10dba0e1439e84dd080a1b621c2c7490db907361c281cc884b08640048249058207dc04f815904de0b7c08f803b01a206041a087cc882f0aa436e41418282081a209c2b910be0ce2207c4b908be1dc2006c2190019103623983a580120e92205c0090e921b62204c303080b0d040df8149040e0aac0b085c087ff085c08743fd8ffe18aa1fcc319029212da1fbc3a107260452006c00d08110fd600683fc854f0034153430f801a0c3a101c00d0405047e006811e815b00340564069801a01a21f7c00d0e390fb6006886a87af0034278434b801a18fa0e9c00d03a50a6e006829a85bb003416e433b801a1db214fc00d053d0ca600683d685df00343614277801a09da16fc00d0d7d0b4e0068544854b003439a406d801a01b2149c0090052136a05ac34d06690066006820f0b7a0a0c16982dd05be145c2608019016a12ec1a5420f841e0ca42df4259869a01f2107c259041e1fc212cc20f01720fb43fb8592841f003412c810b0b5602e416e82df06de0c0c34b82ef0b42083c149425989d2142c004810b0b5602e41b7830306821a5c12c85a109b60cec2138590852702e42bb829306920fb42c9809b01ca038c152433b801a002408585ab01720b4c16e82df09ba136c1a08697083a0b8c1e0833a87db003414f829d068222a434b434b878a0d6406282e2865302e4194830284b3003414f84bd04b10cee006829f053a0d2c19d849904b3096404d433b8ef60cea194c00d0b7a0a6c14f8341068e1a5c2d584bb065105a6202882c804305a401040ef81de0082087c10f00410f9e45a8020827704ec01041af835e0082060c0c1004103de07b80208087010c01043e58e420082028c051004100ce019802087ab171c0104299853200821e4c779004101ce03980208237046c010402d805a0082176c2ed004102b60568020860f0c1c01043c18a3e0082173c2e700410ece1f2802080d301a401043138626008219fc59b004106560ca8020865f1f6c010432b8ec6008217dc89500410ade2a88020825704ac010429590c20082139c847004109a62238020843b1aac010401f803e008210dc47f004108463c98020841b1f8c01040dd81ba0082103c797004107962af802083871d6c010416b82d600820b2c165004105860b08020837f0adc01041ad88fa00820bdc479004105d61f7802082cf059c010416f899a00820a4c4d30041033e2168020818710bc010409389aa0082032c42b0041018e20b802080bb103c010402b88260082014c4050df5009e1f68020801f0f9c010400d801e1584006400f801a131426d8419068200a401380dd0042107c2ea400d8b6e135c006802b004e05d4181400d801a030c049400d801e00342d980cf0b6e0194031805d0052009c0a4820d001205bc39d84dd0056009c0bac3410e4505be2db8009021616a426e834102ed0526007800d0b2616dc015816f0b9605d42d5810b029216a20bac16f0b960324049416f801e00340b782db0b5505be1e2800f001a16dc0b785af042e1a5c181416f82e208742db802b1145030e11d88048127030c2eb84eb0b6e00ac007800d02de16ac0ba85b3021616a4049859310ba172c0a4c3bb029105d600485b7005600a4013817b0b5208540ba417b801e00340b7810b0b5505d61068207096a0924136833f104a17620b7c5b70056003c013800d0e46228c1a5832b04fe1702061c5b700ca018c02e8029004e1fd40f380a70bb2030c1088265001e00342d980cf816a00ac01388650e45030e26b85b6816b0f0c2d540218dd6008434780b507fe1b6c00482a909b618bc37d82190082053c39580ab0b4902de1a0830280431bac0108375085218bc37d8175016900863758021050606b41234021804202dc27c80c30dde1bac20d86e307fe1b6c384845f072e02d41ac80cf0c460c6c35740218da202d405c80210dde030e05b83ff0db613e405a85d10e860eec0b78276816f0a0c05a80b90386064405b88770da2008426786ee816f02dc0f280b501720ffc36d84b901860f441fb83c907360d640df40c38386064414180b501720ffc36d817b0e120f2437740b787fe) (ReplayFast.packedGroup 6 0x37620c802903fa01dc06e81c3013e01ac23d815903f5037603b80428157106401481fd00ee06fc0a481c3066a040c035847b056e06d4036803f05860c4400b8349015617da03bc17502c211ea018c64d098a137426d80310a860d2436985f7009200a40fe8149077606ea024c15108a100c626284dd0682136c326804904ae1fb444b809f02b203740788031076201da078c159083211c42038149053501de22c859c8093131426e834109b6193437984cf06b203c403b80490edd01de20c8029037e1dac1f140498ba6131426e84db0d5201dc33d864d07e61294369808504620c5438a8387087210dc02483de87c70f8c23d4459884207443c683e3876605ce0ac8115813e07ea078c36f0de60d6426784c509ba136c32686a90ba6045437880770a1619ec271842d049209dc16082b5050a0a1c0378173033a03c41f141158de60f44169838f0a5604540bd88a10b3a00a206ec41900520d4406e4451812a005a223c419068a00a220ac09503750c1e09a82908603084c0b384468537003c02e4061882a02c4030869884a312ec0978514840f19cc00483630da6094436b82070ffe18a2103c16f040e17bc14d82490496197410b83ff0b1222fa14dc6d30012136c21183070d9d081e00482070cba092c22842078da6059c1a782070d9d0946369867306020944277845908ba197414d8473869e1b3a14dc0090f4a0a6a22ec00908a111660598251060f054c37b864482770c1c054813a876b064411f43638d021b4a096c12d00d906ce0f184ef0366088c2b583630ad20ed21fdc0d701b20fea229c359066910ee1a8839c886b13043f44123824604dc036408381060c0a144c257051110ce1168672885b133c1ac852e8537024c14d442b85d610cc1ef43378a2e100a012c35d0162081c0df833702d60092207c0b1042a04d40688177007a0ca43d7440386060b2e1a382cb05da1b5a165c2cb068202e40b888a107b20cb420c807d837e01f21edc31b071a188a1ecc2a90de50b2e00487ff0de606860e8832c828b13ec32b40b582920c6405a40bd80ce12e42aa812f081e0512033c0bd00ce143c25c84f509ee0f441398018817b019c05e84f509ee0f4400c850f095612e40d083cb0c3d06861e88421065902f603383d109ea13dc00c82e5059613e427183db017a05c418040bd89820f640f0825107861a6c31481530442088c28e851b050a0d8c21d88b9034100b601680bc801700b400540db805a036a03bc02d00ed06160168184836300b40d843fb805a1c2a1f1c02d0ae100d6016803487c300b42a643df805a11721c5c02d07150b3e01682ce87bb00b429f4279805a09e202dc02d00b50f6e1e884f509ee006428782cb095612e445083c3079618a21ecc3c30ce5019e27a84f700ce05c411c87a1114203aa033c50f07a212ac25c8067055e190c2014155826a0e7a008c01102a90f2e15788d48537059c1f240678a1e13dc27a84ab0972004c00a884d0536235202fc06700bd0c061e182ff8c520bb641386d28033201c009801500310b2e28784ab01bd0b2608585de805b11cc01642c7824601b2057c351008204d40688291015e0fba15dc311026e093a02cc351066900b6016847e80ab06fc1a882ba80870c8414f402d805a17ac02a8452805b00b42628042805b01940df8207001e0adc0da802d00b20092021c0430cb100961aa839700da009418882c2805b0d540df802d0d8a0154358830105fe0ecc057806d004a0b0c188837d06860f2a02cc0550a861ac202ac00908fe0ac42398065001e015426e83490bd611ec15b82ed008620ba02bc35707350156360802d0d8a0b2c16482c700b2015c02a80cf06ea10a4211862510a60c3c1b78153101219021ebc065001e0dc205ac1bf01690f161cf807f07390efe0e884da805b00b436043bd86ba04d41cd402d805a0aa431241b384ba06ca0d2c4ef034903e627780f8800f0a0c003434586b60d12062c0cf01890eee1aa8434877313241fd42a7819e11f2030c061054d0eae1e283aa874f0f141d3424f87c2093a1dbc3db049d0eb61ef824e873f0f74127439d87b2093a1cdc3e3049d04ce099824e826f04dc127411d823a093a091c123049d0e661db824e87230e44127438f871e093a1c6c38d049d04d609a824e86a30d44127435d86ba093a188c311049d0e5e1de824e872b0efc127437b8772093a1acc3bb049d0d5e1ca824e861b0e7412742d38736093a150c30d049d08761cc824e825304a4127412d825a093a10dc39f049d07961ac824e825f0e5c1274111825e093a067c357049d03260df821c815b117c1b8402d801211fc067802d0d621cdc187402d819211cc00480cf0186150c1278351060600b405681350aca1b22067c47308fe03ac064800906de033c358821b0912079436483ad0bd602b4088421b88e611fc06786b100120e3c088c543049d03ae25c842a819f12e415883a10726053c0678486819311fc25c847300121a14064824f022217ac10d85430d620d6c15880eb07420e4c067801284371a14064824f022217ac23f842d05b61ac2064c47f06a203243648459072e0c3a064c47f08e60d4400780c30a2e0dec10d80c90d62042c2f582d307ae0e3c0df8043054208742734489802a121e009857688ff1ae41a786c0815b11cc0618041015a086432c872b045e)) (q (ReplayFast.packedGroup 6 0x19340cb8651020e18e40288637098a0b4439e86490972003c039834b10ad011608b864d032e1944083863909f2014431b84c502520b4439e864909720112094c2db022f191402886370c9a04a4083863909f2045c128864d046a17fc08984bb0a2a0e4c1d087d111a61eac30c41178c9a014431b811700e604a61688648822f0b5417083930636128c236410780a218dc083864f0c7a16c406d410780a218dc12581070a8e17fc0948287022e052a094c0510c6e041c26285430c89041e09981070c9902ce08580b2820f041c328812900a218dc0be84830749041e0a2864505920d74028863704960a1c083815f86b20e7a0a2c1290c9a072c30c80510c6e05f42118649027b033c1874133843e0a0c10d823e82530144178863681eb200431c408987d607b425b405180a20c0a043c0870b090146028808906820d1c1a18132818310a430c40518c8a03d402880c10ca20224132863909de092405b88110c9902de0b380c3016d0146028864c8183186420188a10182177a028c0f50ca2002404484db104e1cf421186190126059c324821300a2082207ac08904da193407a813d095e04a209ec089001a177c1368303011b0d2404641298112084c340810e81eb19341548618819b0fbc06640dd87421452044c64d00121ffc04480a78c920d3c326408981ba0b2432285df0252079c044834106920c6426b813c81131d8406e82c90c8a12f42ef812903ce186432884d104ea13fc0a7820f063a0514044818f010e029a06ec1290c32085c06e815f02ea03d432841758c76186406e815f0e820f0c32240f584fa161206ec619042e0374324812903ce062432880b90c76053c326858501ea02543224157829e161206ec619042e04a40f3863b008212040b380c307fe03740c041298252191430c803b059104a609488770bbd052e04c85de8253090413f814b060612ec1a08319054e1204094414b848209fc09784a50c91051e0618076827b0f6c252828106ae1f42099c40f0bbd04a60f482950b0904261d1820281b3009c1b440d1801e06ba039c45f0389011628a8045071e0b4c3e84047872615b2022c51309ea05bc14c817b04d214ac0c6814b041a051c19980728017011c02281e30015033606682c70521033609b8290816f084c135832907de1faa055c38f075901fe06c80d507c100ee1aa821709ae02c43a8803b0f660aac14f403b842e05dc100816701f602dc26b80b10d3201fc066803b0ea20a7419084c301a201840d380ab00510346261853706c502de05882f48077135c058821706ba05dc01d869900b500ee01d813301a102ae21882c508020c9a02dc04106ba0342018c2cd0c0500b637386770c92200c38240238046199401686d300621bc403e812f09760c0c1a084a5054e0c6414981e9052a005a011c0ab0496008c22e85f6804702ac0f0804904961ccc31885d302fa00b4369800901321144309813d03ee04241428157033a016c2b58023029e00a2055c02d0da600c4378807d0cf613e405b80ab04a103760dc88e8815700c4378802d0da601f405586e507b6066a055c0ab00621bc427c8049032200b4369807d097600241f9848109b610640fe80dd0cca079c094846d05aa0a8415680c5058a0c74020809a8253009c1fc40dd87e6002406e84da815700c411a86f08093002426d80ab005a1b4c03e8009019e012426e40ab805a1b4c01886f100fa019c0e3825080fb01f401686d300621bc400484db09ba10641a485f7094a0fdc15280ac806300c403ec02d0da6002426d84dd0682012618c80aa806300c401686d3001209fc26d85f708321022018c049114201f401686d30062184c31884bd043a033c0a7812880fb0a4c024c07d009104a615e820280fb00b43698009025100c601686d3001201f431880310253136c26e8341063205240df80ab033e05fc197403180fa18c40718031005a1b4c00484810dca12f426e834107b60ac4252836f06ae143422684490a4101f64508171009304a4018802d0da6002426d84dd08320d0403e4031805a1b4c04c802d0da600240188665009206440ba8631025212f415884db1142106400783c90022112438280e50cf61bcc13a82e905ce0a7a0bac02d01f61b4a024c02d0da6193420a802d0da60124094c00903fa136a081c31d053d00c601882830a0a03fe0c88246805b002408585f701fe1bc408286f302ea136c26e8341099e0d6440a802d0c260e1c39f867b0376199422c80dd020618c2016c0ff020a1bcc0ba800909ba0d64267834109b6042c2fb802d0cf606ec332845901ba18c440a8103829e005a016c10b0bee05d409480ff020a1bcc37880090ba61aa408184dd06b2133c1a084db083200b439f87050cca0dbc2248803016220a420983b6837702c413a83b305b22284318417581fe15fc378410381fe041437980310cca134408585f70012150c1ae835901620ce425680ff0012150c08286f30062199408585f706060d040ba40ff81fe042c192870f00ce02ca07fc009079e150c379835902061bcc08585f70506133c1ae842d0a560f1407f839e82071bcc08585f705060dbc10d807506820d6421681750206199413b83b5006106de188806c836b14ac29780ff85de09dc0db80fe82eb0d6408182ef0859040e0998311049d037606e8355069a17dc078c10b0da5) (q (ReplayFast.packedGroup 6 0x133c1b384b700520fa41fb84a4814f028405185f7088e0dd2051c061014609fc2fb40a38142022e1ad8176802f050c045801680c302640308665001a01cc05181eb0135028e04c80610cca028405180a706ea03c40818174814f02640068073044d028e04c80610cca03d437980a106de04bc3fb86f080c319ec03981e30142026405185f7043204d403086f3014b06340024061814a109403040a5826a07940eb83ef048a0e54097839e8147028c37980b9014201cc18c8359017603b2051c67b01421ab4002809f019e0c640e18375080e0e92050c6d303160ebc369818b103e17dc05186f10cf6062c0f180730c26028404c8171014e1bcc277825d0d5a001408b8223034604fc06a80d70149029e279842d051a1092051c67b00e6184c0f986d28143062c369881f0da6029c379867b00e6184c0c5815f0bee0d1c2be86f104ba13bc26280990d52174c16088330146028411c8045056a045c18b8039080e061c291824d0b1a162c29d81cd04f1057e33d818b014e1bcc12e815f0131063e10c818e82bf086409a818e814f1b4c05383430ac2062a053c6d30a2e057c38780a70131057e04c815f0052039e1ac8351014e12ac24d80e707960a8417c839c82bf1bc404c86d3050620cc02585f7026a0d740af418b8da6199404c800d0257042c2fb40f5842609b446180f5088503c61098029025503b6067874e80e702640c580730bee09fc07886d301da1bcc10e80c70da61d4c25286e481e303b403985f710921bca076c0730bee03c40cd80730bee09fc10e80ec833701cc2fb800900461a44443811081db033c0af407380e6086404cc0230d2101ce04c86d305b6066c0118691001a199409380ed045a19ec02d835d013e0014379807303aa0c1a0cdc0230d22003433281270492063e160818d813e016a003c0070089062e11d86f0831310c41a24181837e06ba0bbc14902e70eec02080c3028e0cea0a6c14d008904e601d82630c39046e25286d481fb1b3c04c860e81df134401940638d5a146c0ac8062806717dc019800903fe136a019c0ef0bca00cc2f9800909b61074034403381de17942fb82130d0200ca077c037010600240748375011e17ec27985f7083e108c0b3811b0be503a613084da816f023c2f240378bee00dc25c80fc806702dc019403781d217dc01b851500ce05cc1e84037801217dc26d873d09ba108c1a085f308ca117c01b8399063e05240df833481d30b4c2a580e902ee17dc11785e30012029c2fd832d09de1cf420c81ff004e01a40a480ef0bc103a62fb85e5011e17ec1e880e9099e0d64295868102f503f61a785f281d3179404783d1001205dc28a873702ee179404783d10bf617dc074837b006e11ac17980450736072445540e98bca023c2fd839f073a0f141798037036a129c1b680fd01d204e2023c4bb008d05de1c782d3006d05d60678622811f1d8404785f682e7106c2f9408f91f6023a0adc25304aa06120abc27f0bf5025e04b85a080ef033c0e7830900ed055608586d4817f0e4405f4153869a1012096c15902b610a40964151847a01120a5c1510089051611880448267042c2f9412d8f1a0742015c173005504ae05b810e824b08e446c8044823b054c02240bf817e0b4c09240bf817e086c2d1406184320c1a01ec0b10932128410a88df0316018401e8328822f078c12e802e821312ec097887d054e0c6419a872311020e6405d83ed018a0fc40844105897604bc43e84cf06b21c6415c839c81eb0e5406640d384560112064c2330089031e11b8044818308e4022408d819e1c6202ac11d0259014627780ee808b014431b808d0c9e05f420c80450c76015432282db06060d1c2ef81350682012c1cd839f06220e5c326806d0852107c30c83ef02ca1102046c08d01821864413864c8183011431d80550c8a0c0c1a183470bbe04d404680510c6e086411780f500b5023632880550c8a0234327870f008a18ec02a864505b6029e1a88359085a0aec16f408d80aa1914022863b00960c0c16d8341068e0d640aa85de810f078c12e84ef0446034c1dc407786ae0cc2039c123073e0e6c1ca81b680ab015432880510c6e01dc32780a702fa193415884f3097610640608429025605bc007861900e6055c18d887280ef01dc324825f0c9901de18180550ca2014431b80450c761314158836509b61064252836f0e7e18e4133808d07ea177a02ac0550c9e0dd420c80c1018e1924213861906320d3403b80870385031e158812b018e01ca02ac0510c6e05f402a864908320254060c41f0c990256007837680ab13940288637098a0c641ba8419083a109c30c834d038601dc035833e808b014431b80450c920b443264045808a0b2432281450949011608b804500a218dc26280950c8a1934082865100aa03043e84055826619340288637098a0a84157873900a90306060873d01910306028881b0c6d01560288637098a1cf402a4095812a0dd41c280c10c99051615884bd0266045c0288637098a0d5c3e881450a4219343ff8618828b0dbc02288d70c9d04ce08b804505b6191425e83030692177c15884a5054a0dd404c841907a60eaa08bc1170c9904a606783da822f0b8416a804500a218dc14184c508de137426d873d0682106400783710c8a0b24082865102de06fc17b410784a606a2022c045022e) (ReplayFast.packedGroup 6 0x28c07180b90ec20a241a086610dca1a0414a809a8177006c18c81730d021b92051c34f0045012637284bb0dce223435085cd02b6198434080790782028419b862c802701f4009831b071a012404d83990645012605182028027012403e801300ee0c5408180a3827a0dd203bc8430836198433b831909ae079c47d80d900ed004e10e8357062a004c421841b014623ec01340a38cc219dc18c84d7079901f60948073094a0d5c1fe801280f3044c02440738146035c009403180e600c4030c30306820d24082403180920d3c050807311c20284018807300f20544030831b0ec20d0414480bb0cc20e643b3407984fe0942039c0310726002403980610e6217ca039c08f014212ec3b84031897600c4009807301b900c60648151062a01e4050808f108600c4086876080f3039c128807d04fe03bc2f0817d085203bc2f085dd02fa104421185f280d7038c035401f85b6006e141801b0d02026200dc6d3003e0c5400d811700f212e436a869b0b8a0aa431483c10cba036c083401f82be01e4004849f003e028426e834102e705bc0df845282bf0a0c04c811700f2002425c86d5003e02840b788f9111a18a42f784dd068205ca00dc11700f212e400f80a102de057c314801b0bde0eec0a385aa82bf0a0c154809880f3045c0af800f003e02840b782830da60aa431481470b560f5425b81ef00f103de07b85aa82bf007c05084ff022e019c36a84fb09fa156c339849b08f209ca08bc28308e60262083c1450ce501c60bb85ee803f01c400f81a90d9d007e00f83370046041c12b86810329041e0118071003e0cdc27284c11022045c26e401f811e0cb4038818b0a2e007c314869b07e601ec01d865c80f7139426082570a16057c27284c104ae146c0ef82b5020e101c03d418b8982136c03884e5098210a420f86290276197412b87250906146a08bc289032901c603886d5035619cc1418117019101c6141832d00e21b3c211809880e31b5419682ed0c5206ac339828300e2026420f87250cba04ec01b818b031901c636a81ab0ce608d4038828a83570a0c10f80788353097c01141a586b202820cac6290cba06fc1f3409789d2025c18a83790a15025e1ba84e9012e05e64018508812f02e40a1813d012d044e34081128283038c350844b021613ac13f850b0e0a0bac1c5411386b202d2080c8030012221436784db0052022a068c4af0fa5031e15486e4812b07441ba409183a205f203ac37f00e901c60898314803f108421481d1003e01c408086f080e31064050842103a2025400fc42901a21a4420c84210852074403880a102e21d8416585f7004a007a038c42103a205c404880c70daa03040a08070818f05e40504091814210a4272885d014222b418a80c7012210ca05fc0bf0629060e0f3825a81a3028421384210506060c068812d04ae06540598319085e027c0fa41958842003c0c18149083205c40c041838852109c37280a1084210640b88183063206fc0ca825883070f0c41c40d1884e108420c81710cc205240df80d080c7129c25884ef00c505ae10a80b101ee090a07cc25d0d5a03e40d283a50772101c0d9414d82d60172086c349021602e43398677025212941b7812f043a0d5c33e83150026043446b88d3111219ea09ec283013210a4211814d0c59046621484230c6604f437340f38e3e0c52059c68d01661b3a03fc2210446060c03f4085821618a203cc2070d11014e2fb85f90392179c142828b01e6115c19283c3089614340d5808508720f74167837d0ace167c08c805300f21a0423b40bf81c602fa0d3c57d0d25068e1c0827a8207040c101418583b60e240c282550361056e0ad87b682af031c18a40a1875202842fd810b0dd2055c1ec87ac82af1b5c37981570dea0aa422b86350012143426e836f082d055e36b81570de6002409784db09ba10a41a0830f0c69055e0ab80a181420f6431a40a18012028400b419d8012028626e8681014105de1aa81768337051418a4199845a0c520c8c34f0029063611a83148317076408e417584760c52088c1110629057e07284e50a3610d41af842a8123078400484eb052e142439f844f11420f6426e845b06e60f1c0484015802e18c2009c0150025057632e810b0bc1050e09986ce8027004c10785bc827f064419e402d832200b200dc1910035017e0c8805e822f064420540f583221e82008c191002103c60c88204808b0d4c02240cb8322032a076c1d30089013e0c8804e81cf118c02240d788c2011206ac1d7008901360c8804c814f06440ee40a388d20112039c46b008901ae0c8824480c3119c022402b8332011200bc01700c201cc2fb80230d220c04332802b075e1b4a015c01700c2008c34883010cca15840be8341083206fc0a381490632070c035802a80e701cc03080a1868205da039c0230d2200340de406180461a4403086f1045e005a030c0610bee01cc30980230d22028401484470da60e1c2bf80e71019028603085f700461a44006817d0cc9018600b80230d22018437880a10dca034c401815c8143008c34880610de201cc309888d002e028437984ff04ce10b2050c10b0da6130c26d80610de201cc309888d08320ac43fb80e506de112442f817480c3005c011822f0d21005e004801700c2028403986130146029c44688e10de21bcc25d84f30632)))) (q (q (ReplayFast.packedGroup 6 0x203ac0af028901be00084bd0636060a031c1890001017e08e800080b70fcc000405782720c042ee4005837e09741dc800500c60432013c0b5004e037402e403d813600ca01dc0d7024100e605a80ad01ba03ba018c311077900be1888056801704d410a80bd0522026c035805f012e079c3c0800b028a02a4070402d81da037c1cf4029821600d2000c001012a0642005c09b012e002c05c80cb0451007601b85f88017025c07f4001803a002c01480010dce00b444685f3020200ba00ec68d003a1b92017c0010dce00a401680d30fbe19da014c031007200bc1ba802900d100be01c8031005e1a34059801301f617ca01cc62d034200ba018c02f00ea00bc330803103be0024005817102fa03e406986768063000437380090d421a3426d805b0e4a1214072402f805a0004005803100721a34109802f024e03541f7806b01be025c08c402f817a084c091816301a200ba01cc06f0063002426d80290076198401c80310d1a002c000802d00d6032403e40398062002c1ba8303083200a41a08039007717cc085803d0d9d00e634680d504321cb4220804111b605842d0403180021b9c01686a10b9a0614372402d80021b9c01684e502f200c2016c02d001200e444385f2807303f416d802d805a002c03b868d007200ea03bc09b022202f4109829107de037c07980e7095e02b40b4810e8077002c016803b028501d600086e710060392016c0750be6004c01640758012028c26d862d005205da016c00100621a340cc802c80b701ec0be403180b6066c33b80310cc201be06380130be600ec316403180021b9c35080310dc9016e0ab868c80730c9400980fd0be5000637280010d1a007600985f3012a06743164001803a17cc13f8000803b002c00e80390d9d007616d8001801608bc33b8001003a17cc085830306ea1b3c1a08029063201a4185401d801a086409a80a50cc10006000850f01820074367813f0632028421e80c4803b016c2f980010a1e002c4198029003a19841098119028202f406f80d70199007602d85f3106600a420c8001018204fc00e81cf087e013202dc0010a2604d402d86cf03ca044a02dc00b026a08640ba832500a301041ae88db013901361a881a507c500f60df808c801702543164001801200041df862c8003002c00084f504a200f413f85f2807b002c01cc6e50d02022a005c00b0286021c09a8039045e003410c85110cee19841ae805b073e027c00281a48073050c00584a10c5a074437280910cc2085409281590401002e367800109ea0b8416b851502ea0424099813500ee1984048862d00fa09240c7400180021b3c25d803d039e0e8428a84ad0f39000601e81cf02ea000424e8499001600741a18074805f069408c401d85a60a840d2843a80170b6c372822f0cee002c330817d081a106402840018002198416d800b86060d1c03b85f2800300f40e7800107a2145416d82d280030304117867704ba13bc0ba81e105ca1a842e6881f05a60b040178223001600e40c383fb00fe01bc000804d003a0a8c15082fc807b00f427b81510a2a0e4c04341518976021e16d86ce807b13dc004838f04a21454367822f0932127c33b80870cc20c0c1a3803d0be5051600c8118810f021c00c80f3051e046c18883ac8197032c1044141817a026c077413d822a0dd2093c0bd0521045e31986e70862003c23d863302ce199c373811502ee17e408b834d075e1b5208bc1670cce05dc2fc81bf098a04f415f86d4822b107c2148633024e045c0ac816102ce199c1a88043022a070a09ec17f033d045e20f84230dce003c08b4127885218cc21186e7011e062416d86d4811f09fc2fc401b811e042c00d40a381221982050c1a501460282046c1a50146023207fc09b01fd048605a80ee8237036c06c806c8233026c05e80f2822f106423d4113834a0e7a086c3b1013e0c4a07fc0b901dd0206188808081c7038c07f410981c60e9a04ec0e30139013e071804e809b038c02640e181c60382083c30d062904161c883148207049c18a40a18a560282079c52f014103be29680a081cf14c405040df872a028206ec17b0141036e13880a081b309bc05040d7835a0282064c267014102f613680a0817714a405040b984ea028205ac16f014102be27e80a0815b13ec05040a3899e028204dc4d10141025e27f80a080fb0864057402580ca0092010c4b9004101e6281820a80ef0d74207406187d202b202ac149077501261e1801a806b006c344403183be002412584eb0e7e064c38281f906c2115401a402380aa0c52009c0090026137200cc37b0141004e009810b003602e414183410692008c03e80190062115c22284a50035006609482b1025e188c09084b1096a037c05e845f08ca006405040318692042c00d8013004602e403e81c9023608740794013814600c400983150216006c05c800906060d041a4821d0092028414484db0cc2135c3728029113e04640df810880930d241a0810b017500c600488870216006c03c80a30142238401886e700921b92018c10b003602e415380308093004c18a80970282051433b40138216006c05c80a300c2026c050876105120d041a480490dca23ec03b801306d602d204dc0a300c2042c00d809b0dce223403c409b8216006c05c84f300610186085801b0566026c03080a08137) (ReplayFast.packedGroup 5 0x1c00b8048808f00040224017800e00bc00b80010cba042c02340178186003c0264007800e005c01e8633104e1bc201ec00109ca1c540224017807a005c44f805e808f05dc2f0404181320aa402340078082001c017804980ca003c02382a9009a1992023c065001e013430d4043820a041c05f804b0ab501060038001008201241c14041801200bc0ab804101120d7444f84e5002a19940be812d03f6027c0484041800e010409582a90ec20d1c2ee40418332019400080470cb9001e0038177000200d402f810b00a61792011c0b5034a06fc0218058800f00bc003803b00460a0c01e8199002e055c020805b80960c0c1a08112808300043ca8672800f001c0bb8001006a02dc1d7815c800f0004017811100820664003815c80830444061821906ba010446d807f0675001e00b80c3008e05c402d84e510ce001a023c001001e19cc12e8149037e0bea017c2db000200bc022c62905521b4a017c0090a8600ba01ec17100b6005a01dc0b501ae00ea017c00104fe01c2015c0010105004e0a4802e800300f40158013000201ec1ad80650136018402380f4805f003c0328180802700bc009800101c609ea009c02f007a004c04c82a9014a022c05180450b21004e0178099002604f2017c02f02d6000201dc165012900be017803b00c5009e032802680770004035827a805f01dc03180ad007a00bc1c1809900e6000415486210b5a186c0c2827a805f00f40078001016a07940378097026a032401c80f30076037c07a802f00d901de00980738cce13140574063815a018a037c077063601e403982dc80c7017c05a8001001e01940d7808b026100f603180008027000403d806503460232000c153010e000401e801300de019c054838280df00040a980c100ce02a400886868003002405c800101d217e404381530152025c2fb87950bc5000605c85f902a6024c00780a50892000403787050bc502e60438153002600ac05c8693070602a404b80170f2a19aa05cc02b04fe054c034808700ea02f401c80a5019e004407a80f105e60704088839a810f054c05680930066238404340b3855217da043c12f00ee029405180cf0136021c17140af8de2045426d40ad8112039422480a481131bc408a832c80e7140c044402b8056029202dc05b022d0006039800081530cac000408981120002052c3d70001019e0338000814704a40004025804a0002050c13b000101860308000813703ac000409587ca0002048c2110001003e007800080430084000406580ca0002046c3f50001011602280008117052c000408788be000203fc14f000101f625c800080f70ac40004077897a)) (q (ReplayFast.packedGroup 4 0x5c005400f801a000402283870506012c10a8065001e047c381812706ba00b200bc57f0089001e00180050012001c009c13d0de1001e032800f017a040c10a800d05060004003812702ae00e405380430061001e2bf8006801302240018005004a000c2bf8005000f085400080b100aa03da001c001000e000c015809900120aa404285dc800f001c2fc800102a9003e049800f01ae0532003c005000e01a402383870fe21cfc1a385e30166015a003c0050006001c01582830222016a003c069008d000e000801b0006001c0d38034800f000c00380050026000436a88490039004e034803c800700040018035021602da001c0070222001403481990026000400b801d0fe6000a00bc01b00960c1408585dc8027000436a862910320c12003c001000e1c34047400784fe17ba002c02f000a001c0048040800f00bc0038005002e019404d822f0026046c06c8137062205b400980b500ce01f4007802700ba07c405d80aa802f05d40608067018600ec0108123045e004c06d811b07de013c01f8080802702d4033807d01e600e400c81f08013051c0114005800200bc0038005006a02640cb8383000200d4282810b02ee0072002c013005e001c0ba8005026a08640008050800b00bc0038037001211d400080090cba00141124007805e) (q (ReplayFast.packedGroup 2 0x2c05080010011000e002800b0006001c05080010182004404e400b80160014049800300660004014400b80060014034809b0182002c05e8039005601d407a400b800a000c0008093006601a408582fe800f05d4001c0050002000c00380a100130e0c00f8024800f000c00280070012004c0068001001e) (ReplayFast.packedGroup 0 0x622840004003802a1a04000c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2381045 : (runProg 6 (evenMask 217) (s2381045,get4 s2381045 0) p2381045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2381045 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1379,(R u82 Z2587 82),Z3963⟩,⟨Z386,Z1603,(R Z2856 u120 120),Z4065⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3149 121),(R u71 Z748 71)⟩,⟨Z1021,Z2345,Z3665,Z1021⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1469 u30 30) u157 157),(R u60 Z2656 60),Z3985⟩,⟨Z496,(R u101 (R u65 Z1704 65) 101),(R u121 Z2934 121),Z4091⟩,⟨Z791,(R u121 (R u107 Z2106 107) 121),(R (R Z3236 u64 64) u191 191),Z791⟩,⟨(R u7 Z1139 7),Z2372,Z3854,(R u7 Z1139 7)⟩⟩,⟨⟨(R u100 Z187 100),(R u94 (R Z1548 u90 90) 94),(R u101 Z2736 101),Z4006⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u100 Z1868 100),(R u60 (R u57 Z3000 57) 60),(R Z4124 u120 120)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2223,Z3326,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1191,(R u107 Z2420 107),Z3919,Z1191⟩⟩,⟨⟨(R u71 Z321 71),Z1569,Z2786,Z4044⟩,⟨(R Z647 u69 69),(R u101 Z1901 101),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z4152⟩,⟨Z947,(R u37 Z2285 37),Z3443,Z947⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2486 u128 128),Z3943,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1389,Z2627,Z3970⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2919 57),Z4070⟩,⟨Z761,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z761⟩,⟨(R Z1046 u5 5),Z2349,Z3746,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1499,(R u60 Z2665 60),Z3990⟩,⟨Z522,(R Z1734 u36 36),(R u121 Z2938 121),(R Z4095 u120 120)⟩,⟨Z797,(R (R (R Z2140 u10 10) u58 58) u170 170),Z3257,Z797⟩,⟨(R u7 Z1148 7),Z2378,Z3896,(R u7 Z1148 7)⟩⟩,⟨⟨(R Z270 u5 5),Z1553,Z2753,Z4011⟩,⟨(R u74 Z573 74),(R u37 Z1879 37),(R u57 Z3012 57),Z4130⟩,⟨(R u65 Z853 65),(R u60 Z2242 60),Z3380,(R u65 Z853 65)⟩,⟨Z1197,Z2448,Z3925,Z1197⟩⟩,⟨⟨(R u71 Z331 71),Z1584,Z2798,Z4049⟩,⟨(R u94 Z681 94),(R u37 Z1911 37),(R u57 Z3111 57),Z4157⟩,⟨Z958,(R u101 Z2304 101),Z3501,Z958⟩,⟨(R u121 Z1276 121),(R u121 Z2519 121),Z3947,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1393,Z2643,Z3975⟩,⟨(R u65 Z430 65),(R Z1657 u128 128),(R u57 Z2923 57),(R Z4075 u120 120)⟩,⟨Z772,(R u100 Z2055 100),(R u94 Z3203 94),Z772⟩,⟨Z1076,Z2359,Z3755,Z1076⟩⟩,⟨⟨Z153,(R u94 Z1534 94),(R u100 Z2689 100),(R Z3995 u120 120)⟩,⟨(R u107 Z529 107),(R u100 Z1752 100),(R u121 Z2942 121),Z4114⟩,⟨Z801,Z2164,(R Z3261 u128 128),Z801⟩,⟨(R u71 Z1169 71),Z2382,Z3901,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1557,Z2764,Z4016⟩,⟨Z597,(R u101 Z1889 101),(R u121 Z3038 121),Z4135⟩,⟨(R u82 Z897 82),(R u107 (R u100 Z2254 100) 107),Z3386,(R u82 Z897 82)⟩,⟨Z1209,(R (R Z2461 u64 64) u176 176),Z3930,Z1209⟩⟩,⟨⟨(R u7 Z339 7),Z1589,Z2806,Z4055⟩,⟨(R u7 Z710 7),(R u101 Z1933 101),(R u57 Z3124 57),(R Z4163 u120 120)⟩,⟨Z970,Z2330,Z3545,Z970⟩,⟨(R Z1282 u90 90),(R u121 Z2532 121),Z3953,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1437,Z2647,Z3980⟩,⟨(R u74 Z479 74),(R u37 (R u1 Z1678 1) 37),(R u121 Z2930 121),Z4084⟩,⟨Z780,(R u121 (R u107 Z2093 107) 121),(R (R Z3232 u64 64) u191 191),Z780⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2368,Z3816,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R Z164 u36 36),(R u94 Z1541 94),(R u37 Z2710 37),Z4001⟩,⟨Z546,(R u100 Z1845 100),(R u121 Z2977 121),Z4120⟩,⟨Z805,(R u107 Z2219 107),Z3320,Z805⟩,⟨Z1182,Z2411,Z3908,Z1182⟩⟩,⟨⟨(R u7 Z316 7),Z1562,Z2771,Z4039⟩,⟨Z609,(R u101 Z1895 101),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4147⟩,⟨Z917,Z2262,Z3425,Z917⟩,⟨Z1222,(R Z2482 u128 128),Z3938,Z1222⟩⟩,⟨⟨(R u7 Z343 7),Z1595,Z2843,Z4060⟩,⟨(R u7 Z720 7),(R u101 Z1939 101),(R u121 Z3138 121),(R u7 Z720 7)⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2339,Z3632,(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3958,(R (R Z1364 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1381,Z2588,Z3964⟩,⟨Z387,Z1606,Z2866,Z4066⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z3150 121),(R u71 Z749 71)⟩,⟨Z1025,Z2346,Z3666,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1470 u30 30) u157 157),(R u60 Z2658 60),Z3986⟩,⟨Z499,Z1712,(R u121 Z2935 121),Z4092⟩,⟨Z794,(R u121 Z2109 121),(R Z3237 u191 191),Z794⟩,⟨(R u7 Z1141 7),Z2374,Z3866,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z188 u66 66),(R u94 (R Z1549 u90 90) 94),(R u101 Z2740 101),Z4007⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u100 Z1869 100),(R u60 (R u57 Z3001 57) 60),(R Z4125 u120 120)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u60 Z2235 60),Z3328,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1193,Z2432,Z3920,Z1193⟩⟩,⟨⟨(R u71 Z327 71),Z1579,Z2788,Z4045⟩,⟨Z652,(R u101 (R Z1904 u69 69) 101),Z3105,Z4153⟩,⟨Z948,(R u37 Z2291 37),Z3449,Z948⟩,⟨(R u57 Z1248 57),(R Z2487 u128 128),Z3944,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1390,Z2639,Z3971⟩,⟨(R u74 (R u65 Z421 65) 74),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2920 57),Z4072⟩,⟨Z764,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z764⟩,⟨(R Z1049 u5 5),Z2351,Z3752,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1528 94),(R u100 Z2676 100),Z3992⟩,⟨(R u107 Z523 107),(R Z1735 u36 36),(R u121 Z2939 121),(R Z4096 u120 120)⟩,⟨Z798,(R (R (R Z2141 u10 10) u58 58) u170 170),(R Z3258 u128 128),Z798⟩,⟨(R u7 Z1149 7),Z2379,Z3898,(R u7 Z1149 7)⟩⟩,⟨⟨Z287,Z1554,Z2755,Z4012⟩,⟨(R u74 Z575 74),(R u37 Z1880 37),(R u57 Z3014 57),Z4131⟩,⟨(R u65 Z854 65),(R u107 Z2250 107),Z3382,(R u65 Z854 65)⟩,⟨Z1200,(R (R Z2456 u64 64) u176 176),Z3926,Z1200⟩⟩,⟨⟨(R u71 Z332 71),Z1585,Z2799,Z4050⟩,⟨(R u94 (R u74 Z690 74) 94),(R u37 Z1913 37),(R u57 Z3112 57),(R Z4158 u120 120)⟩,⟨Z961,(R u101 Z2316 101),Z3505,Z961⟩,⟨(R u121 Z1277 121),(R u121 Z2523 121),Z3949,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1425,Z2644,(R Z3976 u120 120)⟩,⟨(R u74 Z467 74),Z1659,(R u57 Z2924 57),Z4077⟩,⟨Z774,(R Z2061 u120 120),(R u94 Z3204 94),Z774⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2361,Z3756,(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩,⟨⟨Z155,(R u94 Z1535 94),(R u37 Z2703 37),Z3997⟩,⟨(R u107 Z535 107),Z1755,(R u121 Z2943 121),Z4115⟩,⟨Z802,(R u107 Z2207 107),(R Z3262 u128 128),Z802⟩,⟨(R u71 Z1172 71),Z2392,Z3902,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1558,Z2766,Z4034⟩,⟨Z599,(R u101 Z1890 101),(R u121 (R u107 Z3039 107) 121),(R Z4136 u120 120)⟩,⟨(R u82 Z903 82),(R u107 Z2256 107),Z3388,(R u82 Z903 82)⟩,⟨Z1210,Z2462,(R Z3931 u120 120),Z1210⟩⟩,⟨⟨(R u7 Z340 7),Z1590,Z2811,Z4056⟩,⟨(R u7 Z713 7),(R u101 Z1934 101),(R u121 Z3132 121),(R Z4164 u120 120)⟩,⟨Z977,Z2332,Z3551,Z977⟩,⟨Z1341,Z2541,Z3954,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1443 u90 90) u124 124),Z2648,Z3982⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u101 (R u65 Z1692 65) 101),(R u121 Z2931 121),Z4085⟩,⟨Z787,(R u121 Z2096 121),(R (R Z3233 u64 64) u191 191),Z787⟩,⟨(R u7 Z1132 7),Z2369,Z3820,(R u7 Z1132 7)⟩⟩,⟨⟨Z184,(R u94 Z1542 94),(R u37 Z2716 37),Z4002⟩,⟨Z551,(R u100 Z1865 100),(R u121 Z2978 121),Z4121⟩,⟨Z808,(R u107 Z2220 107),Z3321,Z808⟩,⟨Z1184,(R u107 Z2414 107),Z3910,Z1184⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1563,Z2773,Z4040⟩,⟨(R Z621 u5 5),(R u101 Z1896 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4148⟩,⟨Z926,(R u100 Z2264 100),Z3427,Z926⟩,⟨Z1225,Z2483,Z3939,Z1225⟩⟩,⟨⟨(R u71 Z366 71),Z1597,Z2845,(R Z4061 u120 120)⟩,⟨(R u7 Z722 7),(R u101 Z1940 101),(R u121 Z3142 121),(R u7 Z722 7)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2340,Z3641,(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3959,(R (R Z1365 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1384,Z2594,Z3965⟩,⟨(R u1 Z398 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2872,Z4068⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1988 71) 101),Z3158,(R u71 Z751 71)⟩,⟨Z1028,Z2347,Z3668,Z1028⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1472 u30 30) u157 157),Z2660,Z3988⟩,⟨(R Z515 u43 43),Z1730,(R u121 Z2936 121),Z4093⟩,⟨Z795,Z2117,Z3251,Z795⟩,⟨(R u7 Z1145 7),Z2376,Z3868,(R u7 Z1145 7)⟩⟩,⟨⟨Z261,(R u94 (R Z1551 u90 90) 94),(R u101 Z2742 101),Z4008⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u100 Z1870 100),(R u60 (R u57 Z3003 57) 60),Z4128⟩,⟨(R u82 (R u65 Z847 65) 82),Z2236,Z3351,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1195,Z2435,Z3921,Z1195⟩⟩,⟨⟨(R u71 Z328 71),Z1580,Z2796,(R Z4046 u120 120)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1905,(R u57 Z3106 57),(R Z4154 u120 120)⟩,⟨Z950,(R u37 Z2294 37),Z3469,Z950⟩,⟨(R u57 Z1253 57),(R u57 Z2490 57),Z3945,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1391,Z2641,Z3973⟩,⟨(R u74 (R u65 Z422 65) 74),(R u94 Z1634 94),(R u57 Z2921 57),Z4073⟩,⟨Z770,(R u100 Z2048 100),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z770⟩,⟨(R Z1070 u69 69),Z2356,Z3753,(R Z1070 u69 69)⟩⟩,⟨⟨Z141,(R u94 Z1529 94),Z2677,Z3993⟩,⟨Z525,(R u100 Z1749 100),(R u121 Z2940 121),Z4100⟩,⟨Z799,(R (R (R Z2142 u10 10) u58 58) u170 170),(R Z3259 u128 128),Z799⟩,⟨(R u71 Z1165 71),Z2380,Z3899,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1555,Z2758,(R Z4013 u120 120)⟩,⟨(R u74 Z583 74),(R u37 Z1885 37),(R u121 Z3036 121),Z4133⟩,⟨(R u82 Z891 82),(R u107 (R u100 Z2251 100) 107),Z3384,(R u82 Z891 82)⟩,⟨Z1202,(R (R Z2458 u64 64) u176 176),Z3927,Z1202⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1586,(R Z2802 u120 120),Z4052⟩,⟨(R u94 (R u74 Z697 74) 94),(R u37 Z1915 37),(R u57 Z3117 57),Z4160⟩,⟨Z964,Z2325,Z3519,Z964⟩,⟨(R u121 Z1279 121),(R u121 Z2525 121),Z3950,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1426,Z2645,Z3978⟩,⟨(R u74 Z470 74),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z4078⟩,⟨Z775,Z2064,(R Z3205 u128 128),Z775⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2366,Z3757,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨Z158,(R u94 Z1536 94),(R u37 Z2706 37),Z3998⟩,⟨(R u107 Z538 107),(R Z1763 u66 66),(R u121 Z2944 121),Z4118⟩,⟨Z803,(R u107 Z2217 107),Z3263,Z803⟩,⟨(R u71 Z1174 71),(R Z2404 u43 43),Z3905,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1559,Z2767,Z4035⟩,⟨Z602,(R u101 Z1891 101),(R u121 Z3040 121),Z4138⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u107 (R u100 Z2258 100) 107),Z3390,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1213,Z2463,(R Z3932 u120 120),Z1213⟩⟩,⟨⟨(R u7 Z341 7),Z1592,Z2829,Z4058⟩,⟨(R u7 Z714 7),(R u101 Z1936 101),(R u121 Z3136 121),Z4167⟩,⟨Z989,Z2335,Z3612,Z989⟩,⟨(R (R Z1362 u28 28) u155 155),Z2542,Z3955,(R (R Z1362 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R (R Z1446 u90 90) u124 124),(R u60 Z2649 60),Z3983⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u101 (R u65 Z1698 65) 101),(R u121 Z2932 121),Z4086⟩,⟨Z788,(R u121 Z2100 121),(R (R Z3234 u64 64) u191 191),Z788⟩,⟨(R u7 Z1135 7),Z2370,Z3823,(R u7 Z1135 7)⟩⟩,⟨⟨(R u100 Z185 100),(R u94 Z1546 94),(R u101 Z2729 101),Z4003⟩,⟨Z553,(R u100 Z1866 100),(R u121 Z2980 121),Z4122⟩,⟨Z811,(R u107 Z2221 107),Z3322,Z811⟩,⟨Z1187,(R u107 Z2415 107),Z3913,Z1187⟩⟩,⟨⟨(R u71 Z319 71),Z1566,Z2776,Z4041⟩,⟨(R Z625 u5 5),(R u101 Z1898 101),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),(R Z4149 u120 120)⟩,⟨Z940,(R u100 Z2267 100),Z3428,Z940⟩,⟨(R Z1231 u120 120),(R Z2484 u128 128),Z3940,(R Z1231 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z1598,Z2850,Z4063⟩,⟨(R u71 Z733 71),Z1957,(R u121 Z3143 121),(R u71 Z733 71)⟩,⟨(R u82 Z998 82),Z2341,Z3661,(R u82 Z998 82)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3960,(R (R Z1366 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1388,Z2601,Z3967⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2883 u64 64) u184 184),Z4069⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z758⟩,⟨Z1032,Z2348,Z3670,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1475 94),(R u60 Z2662 60),Z3989⟩,⟨(R Z519 u43 43),Z1732,(R u121 Z2937 121),Z4094⟩,⟨Z796,Z2118,Z3253,Z796⟩,⟨(R u7 Z1146 7),Z2377,Z3895,(R u7 Z1146 7)⟩⟩,⟨⟨Z264,(R u94 (R Z1552 u90 90) 94),Z2748,Z4010⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u37 Z1873 37),(R u57 Z3010 57),Z4129⟩,⟨(R u65 Z849 65),(R u60 Z2239 60),Z3353,(R u65 Z849 65)⟩,⟨Z1196,Z2436,Z3922,Z1196⟩⟩,⟨⟨(R u71 Z330 71),Z1583,Z2797,Z4048⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u37 Z1910 37),(R u57 Z3110 57),Z4156⟩,⟨Z952,(R Z2299 u173 173),Z3472,Z952⟩,⟨(R u121 Z1274 121),(R u121 Z2516 121),Z3946,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1392,Z2642,Z3974⟩,⟨(R u65 Z427 65),(R u94 Z1635 94),(R u57 Z2922 57),Z4074⟩,⟨Z771,Z2052,(R u94 Z3193 94),Z771⟩,⟨(R Z1072 u69 69),Z2358,Z3754,(R Z1072 u69 69)⟩⟩,⟨⟨Z152,(R u94 Z1530 94),(R u100 Z2683 100),Z3994⟩,⟨(R u107 Z526 107),(R u100 Z1750 100),(R u121 Z2941 121),Z4102⟩,⟨Z800,(R (R (R Z2143 u10 10) u58 58) u170 170),(R Z3260 u128 128),Z800⟩,⟨(R u71 Z1167 71),Z2381,Z3900,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1556,Z2762,Z4015⟩,⟨(R u74 Z584 74),(R u37 (R Z1888 u5 5) 37),(R u121 (R u107 Z3037 107) 121),Z4134⟩,⟨(R u82 Z894 82),(R u107 Z2253 107),Z3385,(R u82 Z894 82)⟩,⟨Z1205,(R (R Z2460 u64 64) u176 176),Z3928,Z1205⟩⟩,⟨⟨Z334,Z1588,(R Z2803 u120 120),Z4054⟩,⟨(R u7 Z707 7),(R u101 Z1932 101),(R u57 Z3118 57),Z4161⟩,⟨Z966,Z2329,Z3525,Z966⟩,⟨(R u121 Z1280 121),(R u121 Z2529 121),Z3951,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1428,Z2646,Z3979⟩,⟨(R u74 Z473 74),(R u37 (R u1 Z1677 1) 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4083⟩,⟨Z777,(R u57 Z2070 57),Z3211,Z777⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2367,Z3810,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R Z163 u36 36),(R u94 Z1540 94),(R u37 Z2708 37),Z4000⟩,⟨Z540,(R u107 (R u100 Z1799 100) 107),(R u121 Z2945 121),Z4119⟩,⟨Z804,(R u107 Z2218 107),Z3319,Z804⟩,⟨(R u71 Z1175 71),(R u107 Z2409 107),Z3906,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1560,Z2768,Z4037⟩,⟨Z605,(R u101 Z1892 101),(R u121 (R u107 Z3041 107) 121),Z4139⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u100 Z2260 100),Z3424,(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1219,Z2476,Z3936,Z1219⟩⟩,⟨⟨(R u7 Z342 7),Z1594,Z2832,Z4059⟩,⟨(R u7 Z716 7),(R u101 Z1937 101),(R u121 Z3137 121),(R u7 Z716 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2336,Z3613,(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2553,(R Z3956 u120 120),(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1447,(R u60 Z2652 60),Z3984⟩,⟨Z493,(R u101 (R u65 Z1703 65) 101),(R u121 Z2933 121),Z4090⟩,⟨Z790,(R u121 (R u107 Z2102 107) 121),(R (R Z3235 u64 64) u191 191),Z790⟩,⟨(R u7 Z1137 7),Z2371,Z3824,(R u7 Z1137 7)⟩⟩,⟨⟨(R u100 Z186 100),(R u94 (R Z1547 u90 90) 94),(R u101 Z2732 101),Z4004⟩,⟨Z564,(R u100 Z1867 100),Z2999,Z4123⟩,⟨(R u1 Z823 1),(R u107 Z2222 107),Z3324,(R u1 Z823 1)⟩,⟨Z1189,Z2418,Z3914,Z1189⟩⟩,⟨⟨(R u71 Z320 71),Z1568,Z2784,Z4043⟩,⟨(R Z646 u69 69),(R u101 Z1899 101),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4151⟩,⟨Z945,(R u37 Z2278 37),Z3430,Z945⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2485 u128 128),Z3941,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z369 71),Z1600,(R Z2855 u120 120),Z4064⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z3144 121),(R u71 Z739 71)⟩,⟨(R u82 Z999 82),Z2342,Z3663,(R u82 Z999 82)⟩,⟨Z1375,(R u82 Z2577 82),Z3961,Z1375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2381045 ok2381045)
