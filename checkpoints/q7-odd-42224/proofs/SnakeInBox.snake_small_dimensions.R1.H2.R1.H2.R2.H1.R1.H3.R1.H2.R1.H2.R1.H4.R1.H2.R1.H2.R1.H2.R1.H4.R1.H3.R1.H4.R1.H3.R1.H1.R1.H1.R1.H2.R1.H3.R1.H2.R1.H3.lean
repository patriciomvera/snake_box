import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (lf 286725) (lf 1053944579064422562) (lf 123710025195679) (lf 123155772080156)) (node (lf 14026940553) (lf 3959873587) (lf 7584161865) (lf 14026940553)) (node (lf 6241624093) (lf 17248559281) (lf 132507192107185) (lf 6241624093)) (node (lf 11476983971) (lf 132506252353741) (lf 3178765) (lf 11476983971))) (node (node (lf 882795696314450053) (lf 7449485359) (lf 123710025212121) (lf 139649520484396)) (node (lf 204805) (lf 106115288719513) (lf 7449960491) (lf 204805)) (node (lf 1319071) (lf 15436677319) (lf 549504032302579762) (lf 1319071)) (node (lf 95119098552483) (lf 122610110881991) (lf 3309867) (lf 95119098552483))) (node (node (lf 110512261243017) (lf 35737416605737) (lf 59380205125668) (lf 1638472)) (node (lf 118209782145171) (lf 4362575901) (lf 16175177901) (lf 118209782145171)) (node (lf 53330676293661) (lf 745549) (lf 17181802716) (lf 53330676293661)) (node (lf 100616656707747) (lf 8255152219) (lf 3244363) (lf 100616656707747))) (node (node (lf 11678236816) (lf 132503030849705) (lf 7584161895) (lf 11678236816)) (node (lf 972878685320454280) (lf 17114292399) (lf 132507192090799) (lf 972878685320454280)) (node (lf 106113677893777) (lf 15906513101) (lf 17248952513) (lf 106113677893777)) (node (lf 101716168335497) (lf 123709890863261) (lf 3211631) (lf 101716168335497)))) (node (node (node (lf 1335443) (lf 3984766962290204688396) (lf 122610245099679) (lf 1376296)) (node (lf 7674638256168252833928) (lf 499749) (lf 132506789404873) (lf 7674638256168252833928)) (node (lf 990879889489084556) (lf 4899512325) (lf 9445818464107209818288) (lf 990879889489084556)) (node (lf 2751766563) (lf 132505178546321) (lf 3260687) (lf 2751766563))) (node (node (lf 22541666230281) (lf 1450159) (lf 9445746397716005191840) (lf 105565599039546)) (node (lf 30238247673875) (lf 101717040758936) (lf 7584194667) (lf 30238247673875)) (node (lf 14966579355) (lf 40136939708425) (lf 974903) (lf 14966579355)) (node (lf 94569275629700) (lf 122060287959190) (lf 3277117) (lf 94569275629700))) (node (node (lf 86321394720901) (lf 62125695672337) (lf 4353927054535982596166) (lf 1884262)) (node (lf 1253401) (lf 12953542839) (lf 1957999) (lf 1253401)) (node (lf 53330676293649) (lf 1925325) (lf 69827176611950) (lf 53330676293649)) (node (lf 127005875314855) (lf 14967087323) (lf 3244369) (lf 127005875314855))) (node (node (lf 2214731785) (lf 132503030833321) (lf 7584161895) (lf 2214731785)) (node (lf 87421711769747) (lf 864793395251757214) (lf 140203773485287) (lf 87421711769747)) (node (lf 123705863905425) (lf 15906611405) (lf 3162371) (lf 123705863905425)) (node (lf 8560118005452542083208) (lf 1826911) (lf 3342703) (lf 8560118005452542083208)))) (node (node (node (lf 4630585349) (lf 130303739076749) (lf 1144036915530088606) (lf 100067101294636)) (node (lf 3422740499) (lf 64874877435942) (lf 131957033582792) (lf 3422740499)) (node (lf 2214846487) (lf 13691822212) (lf 974947) (lf 2214846487)) (node (lf 3020234789) (lf 1080987069898653840) (lf 3211543) (lf 3020234789))) (node (node (lf 9740205143287027277828) (lf 1433767) (lf 843875) (lf 123157785346106)) (node (lf 47832447049751) (lf 549471593488007194) (lf 7584194605) (lf 47832447049751)) (node (lf 1318945) (lf 468418346611146760) (lf 7986798679) (lf 1318945)) (node (lf 30239724216359) (lf 119311441666201) (lf 3195205) (lf 30239724216359))) (node (node (lf 112710479093893) (lf 62126769446929) (lf 131407143297191) (lf 126458199326806)) (node (lf 119307817394327) (lf 12953510063) (lf 69826572574767) (lf 119307817394327)) (node (lf 106113677910173) (lf 5436448837) (lf 17114718431) (lf 106113677910173)) (node (lf 1384489) (lf 1810525) (lf 3244381) (lf 1384489))) (node (node (lf 5436088337) (lf 106114751733905) (lf 7047274537) (lf 5436088337)) (node (lf 120407060603027) (lf 1581121) (lf 62129856716849) (lf 120407060603027)) (node (lf 1335331) (lf 53331750395921) (lf 3252619) (lf 1335331)) (node (lf 102816082665643) (lf 69825498701911) (lf 92369177608216) (lf 102816082665643)))) (node (node (node (lf 13221568645) (lf 1062944631225090188) (lf 53332622934048) (lf 117659287601196)) (node (lf 10335994003) (lf 12416639127) (lf 1925227) (lf 10335994003)) (node (lf 6375596055) (lf 179227241021511) (lf 1007667) (lf 6375596055)) (node (lf 2751766533) (lf 531476438915366982) (lf 3211559) (lf 2751766533))) (node (node (lf 110511187370117) (lf 35737416622125) (lf 7315431461) (lf 117660629778496)) (node (lf 118207768879251) (lf 4094124077) (lf 16175177963) (lf 118207768879251)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 8523833435) (lf 53330676293663)) (node (lf 56628540203047) (lf 119311374549144) (lf 3227975) (lf 56628540203047))) (node (node (lf 253969) (lf 97318524526761) (lf 127558852591782) (lf 131956428636256)) (node (lf 972865490711134344) (lf 17114341535) (lf 13503584177088541573166) (lf 972865490711134344)) (node (lf 123708011454623) (lf 7315497029) (lf 17249067201) (lf 123708011454623)) (node (lf 468400752277372936) (lf 15101305051) (lf 3277151) (lf 468400752277372936))) (node (node (lf 11879456909) (lf 450611) (lf 7584161833) (lf 11879456909)) (node (lf 981886983952621714) (lf 4362469408) (lf 508967238012370992) (lf 981886983952621714)) (node (lf 6644097059) (lf 62128917192721) (lf 3350935) (lf 6644097059)) (node (lf 129205167038635) (lf 12913153249393756520478) (lf 105563585773596) (lf 129205167038635))))) (node (node (node (node (lf 141839281831940) (lf 1417261) (lf 140202833862871) (lf 126454307012636)) (node (lf 11879587985) (lf 3691405347) (lf 7584161833) (lf 11879587985)) (node (lf 121506572230797) (lf 1153027619828400288) (lf 132507057660081) (lf 121506572230797)) (node (lf 93469629776035) (lf 132505178579089) (lf 3162383) (lf 93469629776035))) (node (node (lf 1122313) (lf 7449468971) (lf 123709890961617) (lf 102266795671606)) (node (lf 237573) (lf 101717107875993) (lf 16040943787) (lf 237573)) (node (lf 14966595743) (lf 15436792007) (lf 1040503) (lf 14966595743)) (node (lf 95119098552453) (lf 122609976533143) (lf 3178801) (lf 95119098552453))) (node (node (lf 756688309946753156) (lf 62125695672361) (lf 59380607778852) (lf 117661166649416)) (node (lf 819742003801809042) (lf 35738221912093) (lf 132507057627309) (lf 819742003801809042)) (node (lf 35736342700049) (lf 876635) (lf 2089087) (lf 35736342700049)) (node (lf 127004935774371) (lf 6376087635) (lf 3260747) (lf 127004935774371))) (node (node (lf 1187857) (lf 132504104607919) (lf 860263) (lf 1187857)) (node (lf 1269787) (lf 17114292383) (lf 140203907735783) (lf 1269787)) (node (lf 123705863938193) (lf 14832738501) (lf 17248821441) (lf 123705863938193)) (node (lf 128105521160357) (lf 15101304989) (lf 3244399) (lf 128105521160357)))) (node (node (node (lf 10872832132) (lf 95119232770189) (lf 1008928926708973726) (lf 117659019165736)) (node (lf 188435) (lf 4026941476) (lf 132506789404841) (lf 188435)) (node (lf 120956816408716) (lf 1459208065542299652) (lf 9445818464106941382832) (lf 120956816408716)) (node (lf 3020202019) (lf 132506252353681) (lf 3293455) (lf 3020202019))) (node (node (lf 40134926016521) (lf 11745452199) (lf 9445746397716005126304) (lf 109963645616186)) (node (lf 30238650343447) (lf 1531963) (lf 62129722712109) (lf 30238650343447)) (node (lf 1302679) (lf 44535120437257) (lf 8523800679) (lf 1302679)) (node (lf 1368103) (lf 118761685827734) (lf 3309885) (lf 1368103))) (node (node (lf 95117487743109) (lf 35737416572945) (lf 4353927054535982596134) (lf 1966192)) (node (lf 1677910025) (lf 12953542831) (lf 69826572574827) (lf 1677910025)) (node (lf 87045020344130017658339344) (lf 1925339) (lf 69827176611934) (lf 87045020344130017658339344)) (node (lf 127005875298467) (lf 14832853147) (lf 3277139) (lf 127005875298467))) (node (node (lf 3288473609) (lf 106114751766673) (lf 62129454243913) (lf 3288473609)) (node (lf 102815008792731) (lf 1144019870952046750) (lf 1080995317913796782) (lf 102815008792731)) (node (lf 123708011454617) (lf 14832738445) (lf 3187075) (lf 123708011454617)) (node (lf 8560118009301034123400) (lf 53332690034775) (lf 3252619) (lf 8560118009301034123400)))) (node (node (node (lf 303109) (lf 792728653582860428) (lf 1843297) (lf 102266124582956)) (node (lf 5570224147) (lf 64874877435926) (lf 131957033582760) (lf 5570224147)) (node (lf 6375612447) (lf 1630279) (lf 974899) (lf 6375612447)) (node (lf 3020234789) (lf 6107619411) (lf 3277079) (lf 3020234789))) (node (node (lf 84122371432581) (lf 1958063) (lf 876643) (lf 131953878499386)) (node (lf 10256632915856673923090) (lf 12550758555) (lf 62129722466349) (lf 10256632915856673923090)) (node (lf 35736342749213) (lf 128107132035269) (lf 7986798647) (lf 35736342749213)) (node (lf 56628003282983) (lf 123709622395033) (lf 3227973) (lf 56628003282983))) (node (node (lf 112711552966797) (lf 91880723694654925561987088) (lf 130857454854342) (lf 131955757547606)) (node (lf 119309428072601) (lf 12953510047) (lf 69826438324327) (lf 119309428072601)) (node (lf 123705863954589) (lf 6241787981) (lf 140754603065566) (lf 123705863954589)) (node (lf 26940786663461) (lf 53332555816989) (lf 3277149) (lf 26940786663461))) (node (node (lf 5436219409) (lf 132504104607913) (lf 57731273269289) (lf 5436219409)) (node (lf 120409073885339) (lf 4362567728) (lf 508967238281003088) (lf 120409073885339)) (node (lf 2617548835) (lf 62128917192777) (lf 3285391) (lf 2617548835)) (node (lf 129204361732267) (lf 53332690001951) (lf 1245208) (lf 129204361732267)))) (node (node (node (lf 11074117765) (lf 1062946280693858444) (lf 436900847076114464) (lf 123156845821996)) (node (lf 204819) (lf 12282290327) (lf 7449976939) (lf 204819)) (node (lf 423355959239458838) (lf 179227241136199) (lf 811091) (lf 423355959239458838)) (node (lf 3020201989) (lf 531476438915366934) (lf 3227943) (lf 3020201989))) (node (node (lf 92919001391241) (lf 62125695688749) (lf 59380608024644) (lf 123158187999296)) (node (lf 100615985504407) (lf 4094124061) (lf 132507057873069) (lf 100615985504407)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 8523833403) (lf 53328528777241)) (node (lf 10846928735012546469922) (lf 123159866572952) (lf 3342663) (lf 10846928735012546469922))) (node (node (lf 148437157003280) (lf 106114751783085) (lf 1071984270166769830) (lf 139653010145376)) (node (lf 972878685320454294) (lf 12550856879) (lf 13503584176538450182190) (lf 972878685320454294)) (node (lf 88521223381137) (lf 7315628109) (lf 141304358904033) (lf 88521223381137)) (node (lf 468400752277356552) (lf 123709890977949) (lf 3318163) (lf 468400752277356552))) (node (node (lf 14026940557) (lf 483379) (lf 860233) (lf 14026940557)) (node (lf 1286173) (lf 35738154827808) (lf 508966138500743216) (lf 1286173)) (node (lf 3615787041520735256611) (lf 12396644407632368042000) (lf 3178761) (lf 3615787041520735256611)) (node (lf 129205167022243) (lf 12913288357382577635358) (lf 109961632350236) (lf 129205167022243))))) (node (node (node (node (lf 1204357) (lf 33538393350181) (lf 140202833862815) (lf 100066832859176)) (node (lf 14027071633) (lf 3691405331) (lf 62129453998121) (lf 14027071633)) (node (lf 87971467575436) (lf 1613893) (lf 9445818464107210014928) (lf 87971467575436)) (node (lf 1351717) (lf 132506252353737) (lf 3211535) (lf 1351717))) (node (node (lf 22541666164741) (lf 7449468967) (lf 123709890896033) (lf 1490998)) (node (lf 1243008891927805956) (lf 106115288604825) (lf 130857723322538) (lf 1243008891927805956)) (node (lf 10671579287) (lf 1646665) (lf 974951) (lf 10671579287)) (node (lf 94569275629730) (lf 122060287959238) (lf 3309873) (lf 94569275629730))) (node (node (lf 1155085) (lf 35737416605713) (lf 1892455) (lf 1753174)) (node (lf 963857191877664914) (lf 4094009373) (lf 15906480301) (lf 963857191877664914)) (node (lf 53328528744465) (lf 181426532859980) (lf 69827243663455) (lf 53328528744465)) (node (lf 100617059377319) (lf 8255168603) (lf 3342667) (lf 100617059377319))) (node (node (lf 2214731789) (lf 106114751766697) (lf 7047274569) (lf 2214731789)) (node (lf 50031738707987) (lf 17114259631) (lf 132507192058031) (lf 50031738707987)) (node (lf 123708011454621) (lf 15906480325) (lf 141303419248833) (lf 123708011454621)) (node (lf 128105521160329) (lf 14832738461) (lf 3285391) (lf 128105521160329)))) (node (node (node (lf 1089541) (lf 130304007577765) (lf 1144037465621479582) (lf 123156577386536)) (node (lf 221203) (lf 1499191) (lf 128108608430249) (lf 221203)) (node (lf 120957017759884) (lf 112713432342661) (lf 9445818463007429755056) (lf 120957017759884)) (node (lf 3020202019) (lf 1008921229187940496) (lf 3326223) (lf 3020202019))) (node (node (lf 40134926082057) (lf 1433771) (lf 9445746397715736690848) (lf 1523770)) (node (lf 47832447000599) (lf 549472143847866410) (lf 7315742765) (lf 47832447000599)) (node (lf 14966579351) (lf 468418346611163204) (lf 8523800663) (lf 14966579351)) (node (lf 30239321546787) (lf 122060220711062) (lf 3350935) (lf 30239321546787))) (node (node (lf 95118293082253) (lf 62126769446953) (lf 4353900032388126785574) (lf 2080894)) (node (lf 18143619768329) (lf 12953542815) (lf 69826572574823) (lf 18143619768329)) (node (lf 87046200935750735069642768) (lf 15705260236) (lf 69827176546398) (lf 87046200935750735069642768)) (node (lf 819750800968704162) (lf 14967070875) (lf 3293523) (lf 819750800968704162))) (node (node (lf 5435957257) (lf 132504104607917) (lf 62129454243881) (lf 5435957257)) (node (lf 120407194837147) (lf 1144019870683611294) (lf 1974385) (lf 120407194837147)) (node (lf 123708011454609) (lf 1712209) (lf 3195139) (lf 123708011454609)) (node (lf 8560118009301034107016) (lf 69825498701915) (lf 3187075) (lf 8560118009301034107016)))) (node (node (node (lf 565253) (lf 1062946280693907620) (lf 53332689952801) (lf 105564659515436)) (node (lf 5570256915) (lf 64874877337622) (lf 128108541313192) (lf 5570256915)) (node (lf 2080595991) (lf 56630687899719) (lf 1007715) (lf 2080595991)) (node (lf 2751766533) (lf 5839151123) (lf 3244315) (lf 2751766533))) (node (node (lf 92918464454789) (lf 1450033) (lf 811043) (lf 139650460008506)) (node (lf 10256777031044749778962) (lf 12550750362) (lf 7315497005) (lf 10256777031044749778962)) (node (lf 35736342749209) (lf 128107668971721) (lf 7986667575) (lf 35736342749209)) (node (lf 56628540153895) (lf 123159866687688) (lf 3293509) (lf 56628540153895))) (node (node (lf 918820095555379332) (lf 91882494582086001678942224) (lf 130857454854310) (lf 139652339056726)) (node (lf 119309428007049) (lf 17114341559) (lf 69826438324271) (lf 119309428007049)) (node (lf 106113677910169) (lf 7315529805) (lf 17249067249) (lf 106113677910169)) (node (lf 468400752277372964) (lf 1567303803656044572) (lf 3342685) (lf 468400752277372964))) (node (node (lf 2951695242168969035784) (lf 132503030800529) (lf 925801) (lf 2951695242168969035784)) (node (lf 981871590655615122) (lf 4362567712) (lf 508967238281003056) (lf 981871590655615122)) (node (lf 2885984291) (lf 53331750363153) (lf 3293443) (lf 2885984291)) (node (lf 102815948431523) (lf 69825498701855) (lf 94568469331996) (lf 102815948431523)))) (node (node (node (lf 13221601413) (lf 3288719403) (lf 53332622835744) (lf 126455380754476)) (node (lf 237587) (lf 101167352037526) (lf 7449960547) (lf 237587)) (node (lf 10805829787) (lf 127008023060679) (lf 811059) (lf 10805829787)) (node (lf 368677) (lf 531472590289027094) (lf 3309863) (lf 368677))) (node (node (lf 110511187435657) (lf 35737416622121) (lf 59380608024612) (lf 131954281152576)) (node (lf 118209782161559) (lf 33539064438813) (lf 15906726061) (lf 118209782161559)) (node (lf 35736342732817) (lf 8560262138234951729288) (lf 8255266875) (lf 35736342732817)) (node (lf 10847144907794660253730) (lf 1794139) (lf 3162443) (lf 10847144907794660253730))) (node (node (lf 1302673) (lf 132503030849709) (lf 130857387475110) (lf 139653412798566)) (node (lf 972878684850667656) (lf 12550856863) (lf 132507192090855) (lf 972878684850667656)) (node (lf 106113677893785) (lf 14027432133) (lf 141304358904001) (lf 106113677893785)) (node (lf 92919941079177) (lf 14832853149) (lf 3342687) (lf 92919941079177))) (node (node (lf 10805715081) (lf 417827) (lf 860201) (lf 10805715081)) (node (lf 4093878299) (lf 12953526449) (lf 132507192107241) (lf 4093878299)) (node (lf 11208532131) (lf 12396716465226405969936) (lf 3211529) (lf 11208532131)) (node (lf 837765199746654370) (lf 123710025195735) (lf 1277980) (lf 837765199746654370))))) (node (node (node (node (lf 1335429) (lf 59927477755949) (lf 140202699612375) (lf 105564391079976)) (node (lf 14027202705) (lf 3959840787) (lf 7047028777) (lf 14027202705)) (node (lf 120957017759898) (lf 5167980613) (lf 9445818464107210014896) (lf 120957017759898)) (node (lf 2751766563) (lf 123709085524113) (lf 3244303) (lf 2751766563))) (node (node (lf 40134925950981) (lf 11879702695) (lf 9445746397716005191888) (lf 117659958689846)) (node (lf 1237015) (lf 105565532897432) (lf 1941613) (lf 1237015)) (node (lf 1302683) (lf 44535120453701) (lf 974935) (lf 1302683)) (node (lf 92370051022980) (lf 999917878962077846) (lf 3326257) (lf 92370051022980))) (node (node (lf 9887797112474236461060) (lf 62126769446957) (lf 61029808136231) (lf 1835104)) (node (lf 963870386419859607) (lf 11658630518499585654812) (lf 1080994218401956012) (lf 963870386419859607)) (node (lf 53330676293657) (lf 1794253) (lf 572024230805094494) (lf 53330676293657)) (node (lf 127005338443943) (lf 4501428942933745877018) (lf 3178833) (lf 127005338443943))) (node (node (lf 5435957261) (lf 97318390276241) (lf 7047274537) (lf 5435957261)) (node (lf 10404368998033204142098) (lf 17114259615) (lf 140203907735727) (lf 10404368998033204142098)) (node (lf 106113677861009) (lf 13758931085) (lf 1157564758318907584) (lf 106113677861009)) (node (lf 6789194545579406164104) (lf 1008927827197264028) (lf 3309935) (lf 6789194545579406164104)))) (node (node (node (lf 73733) (lf 130304007577741) (lf 1144037465621446814) (lf 139649252048936)) (node (lf 679955) (lf 30239925518358) (lf 132506789159081) (lf 679955)) (node (lf 2214846491) (lf 13691846853) (lf 1007735) (lf 2214846491)) (node (lf 303139) (lf 1080978823225868432) (lf 3178773) (lf 303139))) (node (node (lf 9740061028098951421956) (lf 16040452267) (lf 9445746396616225063072) (lf 117660227125306)) (node (lf 47832446984211) (lf 549472143847866394) (lf 7584194637) (lf 47832446984211)) (node (lf 1826975) (lf 468418346611163144) (lf 8523800631) (lf 1826975)) (node (lf 56627600613411) (lf 123709622509721) (lf 3178821) (lf 56627600613411))) (node (node (lf 95118293049477) (lf 62125695639569) (lf 4353927054535982366758) (lf 123159664394326)) (node (lf 2214797321) (lf 17114341563) (lf 62129856897071) (lf 2214797321)) (node (lf 88521357631641) (lf 1679437) (lf 69826908110942) (lf 88521357631641)) (node (lf 1035923583082487970) (lf 122060556427418) (lf 3195229) (lf 1035923583082487970))) (node (node (lf 3288604689) (lf 132503030833297) (lf 7047274569) (lf 3288604689)) (node (lf 102814874558611) (lf 1144016572148727966) (lf 62129856946257) (lf 102814874558611)) (node (lf 8265006124671624741008) (lf 62128917192781) (lf 3227907) (lf 8265006124671624741008)) (node (lf 10994736874783114616866) (lf 53332690034719) (lf 3219847) (lf 10994736874783114616866)))) (node (node (node (lf 11074084997) (lf 1062946280693907596) (lf 53332622934096) (lf 1409068)) (node (lf 10403111059) (lf 12416639143) (lf 131957033337000) (lf 10403111059)) (node (lf 6375596059) (lf 179226167279687) (lf 1007699) (lf 6375596059)) (node (lf 335909) (lf 1522266157846519826) (lf 3178785) (lf 335909))) (node (node (lf 92919001325701) (lf 26941189365801) (lf 7181492323) (lf 1572928)) (node (lf 100615582834835) (lf 4362575931) (lf 13429734148749316948012) (lf 100615582834835)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 8523833451) (lf 53328528793625)) (node (lf 56628540137507) (lf 123159866687640) (lf 3211591) (lf 56628540137507))) (node (node (lf 918828892453707908) (lf 91882494649641645491191824) (lf 1071984270166769830) (lf 126458870415456)) (node (lf 828750302635278472) (lf 17114341551) (lf 13503521126143666995246) (lf 828750302635278472)) (node (lf 123705863954585) (lf 6241755205) (lf 17249067233) (lf 123705863954585)) (node (lf 468396903785332744) (lf 1567305453124812828) (lf 3211615) (lf 468396903785332744))) (node (node (lf 10805715085) (lf 132504104607889) (lf 7584161865) (lf 10805715085)) (node (lf 981886983952629915) (lf 35738154827808) (lf 4169459615997977296944) (lf 981886983952629915)) (node (lf 3422871587) (lf 62127843385361) (lf 3326211) (lf 3422871587)) (node (lf 129204227498147) (lf 69825364451359) (lf 102265050841116) (lf 129204227498147)))) (node (node (node (lf 13221798021) (lf 3288719399) (lf 53332488618016) (lf 131952938975276)) (node (lf 237593) (lf 106115288719529) (lf 8255299691) (lf 237593)) (node (lf 10805829783) (lf 14362935495) (lf 679987) (lf 10805829783)) (node (lf 303109) (lf 531476438915268630) (lf 3195179) (lf 303109))) (node (node (lf 110512261177481) (lf 62126769446959) (lf 57181181870116) (lf 139650862661696)) (node (lf 100615985488019) (lf 4362575917) (lf 16175177933) (lf 100615985488019)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 1941725) (lf 53328528777233)) (node (lf 10847144912193109418018) (lf 6241869907) (lf 3195211) (lf 10847144912193109418018))) (node (node (lf 1433745) (lf 106114751783081) (lf 1908841) (lf 139654083887216)) (node (lf 7969822190145161576584) (lf 17114292407) (lf 140203907735787) (lf 7969822190145161576584)) (node (lf 123705863938201) (lf 14832771277) (lf 17248952545) (lf 123705863938201)) (node (lf 101716705222823) (lf 15101305037) (lf 3178861) (lf 101716705222823))) (node (node (lf 11879456905) (lf 417811) (lf 7047028777) (lf 11879456905)) (node (lf 4093911069) (lf 12953526433) (lf 132507192107217) (lf 4093911069)) (node (lf 11476967587) (lf 132505178579145) (lf 3227913) (lf 11476967587)) (node (lf 1053937981860438178) (lf 140202833862875) (lf 117658213859356) (lf 1053937981860438178))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11432586b30ac218dc15b8095828e0bd2022c64d0a461b5430b875d012a1dcc31b85630c8e1d8404d80a1013e03342fe810d020e0114027804d0ec615d42b88171034e002c07880e9069a096c03081f30429033604f86dd0bf9025632685230eba13b436a8617094e131425e834d032e02541de843d0c6e026c05084350ac615c432387610e8e093c2ba40958a461d7429d82f1049a1d242b382f90ece152c27d8753082604d42c185c7012a1cdc221835106f502562c485d90b0a167c2ba859b0b7214ec0cc81890e5e15c40df81ef050e0764158802d019a039404a8319073a0fe23bdc5590aae155431b86470c960adc3bd477f898a0d323bec2a9009a1c323bdc24d0ef3051c17d4777831210f23a3c4fb0e8e0de42c2477582820bd23b9c24d056e0bca3b8c02d03ad1dbe2ac85630cb516ae12682f88007000c2d5476d8ada16623b5c13505e91da611e82f28ecf092c0a182f88ec705143b147658226152a3b1c029049e0de403a47618a761d7e1fa854a8e8f13ec27a836f0e8d1d7629d84d10a911d6e26484548eb312bc2e0420f841e04323abc4cd0a56151a3aac4a9086610f220ac4f9082a15323a9c4cb095213d23a8c30305a6096a3a7c30506da0cea3a6c43108ce10f21bec37d0ad6171a3a5c53b0d411d2629d87448e0b090c25887048e8f132c2e546a18a5a1a823a2c52b099a15223a1c5750b720c623a0c533036a119c39fc43108991cf6093812f079d1cee26085408e730fb41fa86828e6f00b424281da804b00940eb473581c6041a399c05b0bce135a398c36f0d05168600185a103dd1cbe29782810d5e0a44396c1b1035a1bca123c24709f51cae0c981da8e5314bc14846a789d212922f7c03d071202222f6c27d04fe15c22f5c0350111176e135868c8b0f0fb41f885c50ae6161c2bb84350a41173e13c82928b9b07e41a645ad842e12ec1a645778b5a15da2d3c5ad0b4d0e5e2ed839680b7176c02d40038bb6000a2dac5db0b69166e2f5859a8b7317ac2dc45cb8bde1a9a2b6c5ef0ad916c62f785ce8b1717bc2d845838bda160a1cbc5cd072d161e2e5839680b7162c02d45838b06016a2bac58700b5000e2ba80028aef15dc00146658a6a1992339c4670ce5199e29986668daf12f436b46cd8aaa1b3235dc4630d751abe14086ae838f122c0e341ff845e07fa393c4cd0862112a37ac31d0de9164e2c985898b12016a2b6c56d00051a2e01a81e68cf707dc10a408381061a2a2dfc51d08790976137825d00c1165601e867a8adf07dc0c140e781ce000c2b78594868b0d1426b85bf0bde17821b4c36906d6085a392c3af07511c8e27385088e4302f41d3471f86be0da428445978b2e016a0a5c05b0296165e2c185ed0b2d1796264850683cb079419c45898bca162238ec2790da11c6e29385290c4d19ee1c4867a8e33013408247178912138c2854715854a0c0a389c27904011c4609580988e1f0f241d2470d85a60b44030467d84f219f212fc27104bd1c2e17282e700c11c2605e80de8e0f00ec044470586e613ea0ffc4a303fd1c0e0d081f50425070e0d081c30e0307d40c141c7838e139422a439387260fac1cc46fd809a1bf237fc6ad0d6a1bf60ad810c8ad317b42b480028b6717ac2d946fb843e13d237cc04103d515fe2f5857e8b8b17141a246f7832e11e40ed4689853a08c434446f580820cf2379c0ab015219ba378c37306611bbe056853505251bb618a844c84b709ac12d80608dd7094c2d1c5a300b516162c2805a8dd310c422446e784820bea372c37d00b6171c2f685828db3131436c46e386e6107a370c0c1053917062e083448dbf06ac0ea46dd80a6043236dc2730a19170e247850c8ae70d142b985c28db3014c10d46d585721b5236bc1f904311b5613d867c8da702f414e46d18a6606d414846cf88ce06d40ea4473857e0bca0d4c1b508e6075a0d2c1a5000e06a22c7c12301060182052c003014a15a42f6858e8d9b137c365c4b90a091b2626e84528d8f04c417a426184c20182362c31d08a51b0e27181c908a91b0613b826300c116f61c480608ad715ac2de83448d7f13341f8854c8d7b09ec15b828a8d7710c421e454f8646123418f412982520f34206454d8a9e143c2a646b98a760ab235bc5130a32152a35ac04d0d591ace32586b18abe191a357c52f05251ab616d82dd00c11aae26684f28d530c741d646a78b7e0d12308c62305721842352c2e105c60182351c1f505691a36165868c8d430fc42a5411d823a1a7e15a869782421a5a34ec25900c11a6e15f82b70c251a6616b82d900c11a5e11680608d0f09a434341e9839207a234ac12106051a4e0e0829c8d2310c4231843e8d1f09e4148468d859a0182345c2290d130484030425f84be01821aec33f067a0d74188468789821432342c31d08b118f6342826504d218f2342c61504e6187a2cfc5ef0b3d1a0e02d83450b0a17bc2df468187e2106233fc1b5089516362dd857980b615e42c6467d83220a2a33dc04d011119e60ce828a8403065c145417f8436085c0bf82008cef013410d46758bbe12da339c4310ce3064c21e466f8006016c2b685ef0b0915c6001856f8ae215ba336c003068a15bc2f585c08b47160c2f685a28cd70acc10b4669891607240f546678372133c225466581620fcc331c39b0a3e0a4a330c24705e5) (q (ReplayFast.packedGroup 6 0x153e22e854f08a90b9e41182e705be0b9441988370826143c28980610c5a027c41085fd055e058c39a45f98bf217de16082b70bed20de2948823105a191c41980950c6d20d62948624906714a4312882305be20c631b882f856e18b22fcc629057617e238dc5250a4e1942036c48b09c61c6c0e4855508ae1b44172831f04c201b2416c2d50c4920ae12682fa90531894413c2df0c59209625f837f0a09208e291864c9043191c1f185fc903f138c22a481d89321cc240dc5dd07f50ea6097812b07510f2e082810d079603e240cc081010e07aa40bc07d00850d4e20c83530839205615f86608aef026c050857690270c541cc466f82e619ba3d9c7b3037d20460c081cc901f08d4179477585821dd2406c5170a9515fe018857f0ae9202e1f6854a90130afc403c19d0f391ff6077829901311e0e0a485788e53068c3fe428185021ca2381c19303a9075e10f81d68d4709e4394463f8b9608e4303c2450b09130e0ce86ba882b0f741a642958f061a32147c7d305b6018210cc6cf0c49083614a8513051d060e23e860881cb105417c40838106130c325408381ca07d40c182e30e060b7c351877f0432085c0c2823501061824405834d0d4e1894367864881cb1a8c0fa8183100e039431f84830d4607d40c182350c0e0834326808305f2202c1a684a50992105432383e3021918fe30381a10c11181e35181f503061dfc10c40e590121a8c0fa818304060aac31f82b5024e1c0c303877f042e08d404184750a4603ec0cb875510160d3407284f50a9212bc28c8539051616a62b985a9058d202e1f2810c90131a8c0fa81830bb6201e3bf8216900b1f5c2b447038e061a76133869c8ddf085c10984a7030a10f2261c1f5056a049c0c186a304ba130a2d6c60d049a1962108c2790ddd060e0fa86a300a601341a6868d0d4a0ad409386ad05da060c11982110949130e10b84c30b5917b605185ec8d4703cc35144ef8a720fb42a384ef082d200e2cc81be900303cc08447ff897215023fec04f04351fee02d85e68ff30c0c13b86988fef078c28347f583e2084a3f9c4b906991fc616686c08e57173410b4597832a061c2b8414d8b2e0532380c1a10e0111fe23f872a8eb706ac3ad44bb83f212ec26e84a48fdf03cc1e747ed88ea13e23eac2a50076035a2c0c3f10b01047e245811e8a5b14b43ea46638a6a198a28fc5350a3d1f7e14f87de8b5f15542d7404583a20112345c2670d15047602e811c8f4712243d1477f897a1dfa3f5c5610e751fa6077800a8fcf06040e747e583f20ad2158c28b01460ac23f1c309033e10fa232c43108ca10f23f0c4bd0a811a2e0d1868a8f1f129c3c7468583921234342477b87e20fb43bd47df8f061c323eec3e50a811cfe232873e8fb703041d647d986ea052420f46ed88ca10c437647d7860e0c2433647d587e21a8428b83988fa704ac14e4461825e0eb2062c4b1033a118201ac267006a068c0f64097812e03123afc36506211c9e297875f0b0911862188461087914ae29587268fa301040f647cf807e07b2092c149055a05d410e866e818b049406247cd89ba117200cc01906211f2e15b82f48f93001400481a68f8f0d2c25182b5012e03d23e2c09f0be51f0e291854a88b7123418e845a830708b411881828f830644302467b897619ea3dfc2790cf30b1433c47bd83920a723ddc0b705390fe621983f88f7309c438647b781fe040420f43d387a60fb420b45af8da21b0416b806c8ad315a42d7830a8f6b12c430941e9854607a208fc2a3039207ac07080dd023e09823d9c59b0ae91ec6110821f08951ebe0e487ad85461b4a28ec51d04011a1e2af86868f57063c0cf809d0ad91ea6145851d087d1e9e0c785708f4b065c221415182c205423d1c4dd0d891c5e26e84548b7b0f743cf415182a20182036c7170da216f2035c06b00da13ea3d0c15d0e291e7e1f2834c8da3138c097855280d301b4034841c836b1b440da851d08951e7613c828a8f3706c40d6866e83a709e4179829103a60a2a3ccc13101ad0fae1f983eb0d051e5e053829c8f2b161404d856c8b7f16fc145479388f2065c0ea479189a2132c341446b86e611ac35540b3811602ca374c4610a561334374472788c21c9a3c7c30508751e361b9841c8f170d8c18844f189e21cc429b85488b030be42a686a10272052426884cb0a721a0c3a3873106b6105a023c5830b02011a3c4c5370f111d6625487588e8b13343a2854d0a6e1ce23c4c5390d051e1e29c85468e630de4398451f815a1bbc28f839a8e9b065c3a6448586e6121427c4785828e0be23c1c1610f0309c4181477d82720bd213ac52f0b9d098613a82608ef70c5c3bbc5b90b81163622584490366163418b47738a32152239bc4ad0e6d07ee0fd81828ecf064c12186ce85070a0c142856c8ec714b41f88546893b1274290475385021b4239bc4330ce11cbe27085088dbb044408c8418821f043c17a45d9844a08840ea410f821e0aba2e3c28101560a4a2cfc4df0aa50fe62e084350ae10ac60c3856c84af169412b414382860bea143c4cb0a91032e06581d6841f10d43bb41ef85221cb414941d9828615d20c4c1db02e607620b8c1bf03b1039626484a4808b18b42f980450a82033431b827b0daa185c0cb828b057617f4107810d0efa0c0a066c1970d79011623e862d0ef6) (ReplayFast.packedGroup 6 0x182e05e80dd01b601f43444483890618da2ffc3590ad1120e241819590620652241c4830c1117d6039841c89070a6430580490c1e0b6c02485ff07e2111416e84830d421afc296854d106e14dc29c85f502620362307c44505b60b741d58321106e0364098885505e9182e16e804903f6020c16d806102b60364301c5810066002a2fdc837109917c62b586748bdf0afc3734049809219322d6c1a10d3a079a2cbc65f018a18822bfc6c701ad151601b81e904b2068c249c1c503cd0126024864688c30bd4179806f04720532059c2e701650f2e2b6859903750bae40683988093012431b41e9806e0b9c06b80b3829e0182024c049014e02f432283f1101a0e6a024c04901660ec4322874b0c5a215c15182db05ba0b9c030412580260adc13d853b055e1f2c09282f28167215c0f48321009202cc1da42e7807620fa094c14f1081034628a85450895030629d854a816702f4151829d0c9e08c406b803b08c20182024c0490c6d021e0a78104809307a402480bd016e0344059865b0c1a15fc3068323019203ec0e786430c62186c3568083009a1bf4005810507ba0f941a683b5097a1b5c2ca866b0926021c17340b38c9a18241468049017a030406480b28183012405e81e90252183c321862105d6197435680c107690bae06686348253182402480bb017a07ec0f483b50bde0b6c1e582ea809307a4024860d025215fe3008471858202742cb8769105504a632d860d0cae11c406480fb039e18c416e81290646190c30d82db0d5a0ed441b85950cb216b4266849309f2065c3a78690825304a42bf861a839f14ec13d82b70f961da408786e4825317c41d882db0106073c14e87fd0252002a2bfc6430c19030619280c900c6165432f824d0b5604e40cb86f70f261a4400881b30afd0126326860900920304064860a89070fc4350852d0a9a14dc29c84830bea050430183150bf517fe3ba85fe8c170a34059c64507e217f4160877d016517d617c83530bea08f418a83448093030402485ef8c8a1d2c31640498092020c0fd86088093182416e80c1076a0c940f4804905b620dc2f7860b05d517be2f7860b87e21a8406b85370a7204c424185f585f20d4c20e824b06f917be3218618809307a406083b501a6012417583f10a9a13242f782b30d6a04122f7c2b501e61dfc252879f0dfd1606077871900c10f2e32480610d7e165432542eb8ca211c43288859049a1334072404981a607a416e80c1076a1ff416d804883f7190c30b40498c86186430e800b07e214b423886bf0a9a111c30f8061009217bc11a82f305120752060c0c1053a07a411887e707620c840fd846105d507ee1d8832103f50306060860882530c8416e82db00c201242c08104818307a41d88321018204a42fa83cb03ea07ee2c082b48253030406981e907620c840fd8701075a0fa409481070c1614fc0fb84a5099215320fdc32101060a5c1d681a5025207ec30540c18182215a2fac5fd028217e417a458182520eb21e5c5810c860b042fa40c183d20ec419080c101a60f2c16e83ad02521034392c3dd020d0f2e06983cb10a61c0634d88288b030bcc17a8241028217d2158c1c90d42145c3cb839a83d318dc2c081e905621c922c8c08b01490ac615181c90082123440781ea83d316043d782bf0546072441883b50c2e1c0414e8041091a02dc0f481a3001502ce2a5809d0a32145c158839b0b2202ca2c0c6370b02191a415c2f5103b04cc09e85748b2f165c2f646e585e601bc0a64581906a0ec4192858110aa19343be86090ed219142fe83f102820bec4158353083a092c3724581906a160432683b1064a11143be86450c1206541f8876905ba190c30b82db00c21bf4031859507a20f741f287430c96105c1a683931039160641a864d0c120afc15b83b10c5a191430b82dd05b601842ca864b09070934241858090b3194c2ca86ac8bdb17b41454835906a215e3ba85fc90ab0b042fe4195832a1822429c04f001520a63048195105120d63268609106a214641881958c5a09ec29d87cb0d7a0abc1798195024920d630488350c870afc32148358c120b6c16e84858c82018430b86fd07ba0f941a685cd097612f425284850c9520a631086d50c690f2e1e58127020901461f280510219208e09c84188f7b072424584588e4b0a8c0e486d30769193e06885128c8709041794639821a00841f2830e8c1716f408345f181a6144e0ad86888183030404c81290fb50b9e00b801f067501b629286490a52189403681c905ce1eb442942e78a4e1912036c06d1052208c29382e70be2182c05e87248a2303bc04c406d906a208c16a885300da02f43de88290c1101b642988291046149c288850f0a2618e4327860b00da194c16f862f056e11d442a88510c852156020848d03d2061435e485385ce17ca428c2af05e60bd414587e3024b02340924829904620a4294882c905318dc4148513040120a641182b70a5220a2427c033109b056c06c484b809a0f2a424c1670e19211e13b850c908b07243dc81ea9087059c0aa80609083056c03046a783f21a9a242c4c9090920fe0ad80d68b2b09bc0ad85948e4b100c392483d8a0a20ee0438506907300f441941258272049241bc03d00c120ce0ad80e0890b093424247bd85461ef239ac03701b90b9e1738529105a208a173c2e71069))) (q (ReplayFast.packedGroup 6 0x3a415f811e81d303442fe819507c6104c09e861701d2192c359873a81d304f430b85f301a217f40ca83e30826148c074862505e608fc089854b0a761bfc316413d81a206542098523051d047e30b883101060434153885281a317cc0ca84710582182429184610c2e02cc325811f01a203a4312411f88be11ec34383850c81034630482a30166192c29182f305ea04f409980e5043e08842a4854d0a760344316811f0c9111860ce82f305ea17b411c881c851f067423082f5051614643b241958a460652024c51d00920a2a144c291052606e40db86f283370fc428f41418a5e066a069c06d01a5009e0138140849712fc3f9411f8496072408f803b051d03ae0758108836304443b285190525045e26881b10a25045608b81150d6e0a4a089c2f505e601bc08940b5851202d2059c2c1016506d629981b488ef123423b436186be0d842a04467853e2112125c3b304950a66298829881a3143c06841b588ce06d223bc3b10de911062ae87f881bb00fc06e43e18a621bb21edc1670fa90e7e03685ce86e301b43474275845620420ecc03b03cd0626128813d05f50536141829281d309d417a80e90f3902ce17982f504a208fc05941138226053209ac13503b105c60c48170854f03bc08383db07c217d2074c111016902fe05f80e90131095624782610f9e0182125c3af063e1ef2070c03b01c108f625386ba83370a043ad8548832b150c17880d2805b00b424381da82f70da41b5871f045e05fa069c0d30c6d05be25e81f9042904761ee880081cb168c12a40d38c8e003406980950be5034e16085fd01ca0afc160800d01a60f442f986091062185c0a3808302f60a9c31286a304ea06ac05385110016013c345810d023a05ba0bdc3d105b60b740308063009a05ec1a78353032a0fa40c287ef0dae0d320bdc24702f506561ab835305da1a441f8847b0c921914342864082f70f542e985730a6e152c2a483f509aa1622069c0e5057e003412380d30d4605ec0a385f282f707ec2c940d3856e18b4312800d048e039415f82dd0be6182430b814705b6106403083e904ce01340ca87ef01a606143bf867681a7051c20f81fb03360be42a480d309e2146428a8537047e08742fd817b0142026c2208351100906561f283dd069a173425e821681cb003407286250d4609d42f987850496028439640e5847a07440ca8247001a065c23e82ed05820f5407285d307ea15cc29b854a85db0d5c1cf40e588fa065c072423d848e08f442842478a72202a11ec00d032e11f411e82ed08860d5412342ed86a2091e2f98147083d08f623e819703f60034072c2bf048e1ab403180e50a6e126c2a440e58ad61a0c2ef823d0bb2039425b424788fa065c221843d002a0fe404d85f2829f1df431f82f2816b004c2e7808b01690506015879a801b003432640b980820c3401040b585e60bd4347806f043e19ba059c13300f90036006864680fb16142ba87ab0bd900ce23b84b106e6091a006c00d090602cc31b80b507e200cc2e78371024a029c0588149028218b42fe86a30a5a1534223822500fa205430b82ed029d02d632280c9024a18b413a8775014e17f405c814f0c2e0afc04580b4829f020c00580370346013c42780d90262053c17c8061046a1fd22c9c2f901a6107a0fdc3f51045066e17c841f044213c2069c21f09e102d6179877d048a08e42c980b48167120c0068033033618dc092862d04ea1dd405385fd01060bb400580370346013c01086d701660ec4322830d06e20d3409882ea8167068c01b804f004207ec06980b3061e096436c419b8906032431b8617057e09d42f4879d0116062c0cd80a48c0309643fa45e982820b0c17a437187e21f0c28c85170a6e14e414886650732153420e8225088e0d1639884d7068a17a41b885788bf70d542f845918f221e242a44415835a1642176c0ef056a07e40f882ed020a041c02984148beb03bc3f2834c8b4b087c11085138ee60a42278c07300b613c42d2825486bb052412282f8803f0d7400f833c890b0614367400d8c6e003430441d382721e0a006c00d090621540e9448380661892006c647001a182205cc0b90a21003631b80fb006603243128643032a185c04185cf0d1e029c0d6808b014a0034288800a85db0484176439f86b6110a175c0f30e490ac603785f483f7013c31c407d8f86153429b873280931f8c13e827f014900ce32686470c6e01f4024803303f619141f8803305460ac20fdc1c9054602f437086930e6a002a03ec857006601241cf81fb07e20c8c151874b00fa010417580a701760e6c316851705b60184324875701ba192a175c51301bd01f63a583f10c920a8c14c82eb014e0c5431582dd00f907ee15181fb05b60b74030803b10650e7e151860a85330e7c18a864081bb123c06e41fb824a18ba0e7c515087903761c4833e80670374024803281bb18dc06e8608824b049435e40dd832a11c42fe81fb01ba192416e804904060b6c0e786ad090a0a6441c41cf85b6080c16e84850bf60182043c0eb010d03760248483006718ec30680c9006618c423881ce8067183423886010c86186c04180330d5a0b6c16e80dc80671ab416d82dd02b61604005803305322132241c637032a1dd402484830c1217f40fd82dd05b6020c03080dd82b6180c070407d81ba036c16d807d00c1) (q (ReplayFast.packedGroup 6 0x1af42878013031e185c0878111011a1932088c50f0c2e0adc0ca80951041043e06881110c9901be31682b705e60bd4037807d856e118c03e40e78c9618b43a4864d08d20adc35e8013033a065c0c786170c12043c03e80e710421df40888795047e1de2088c5fd0be60294088808b81160aba087c62d056e094417940e78c5a192c35e81970c12067430b818f08621d243268469056e004c03e85fd0fc2150425384c508760d341de80e70a7a043c04d808b0be60444157c39f0c49043e15b80a50cda1dac3ca8351047e13ea073c2b704f601b40878521011e039c157466f82c601822f3c48b0c9e183c1ff866f04c21a122ecc3d90b6b0f7c1a6435f88520d7c216430b8ece090c0c9847509620dec27d84f503b6176439b844306e60dbc00884db061616d42f3458b8486064c23a84b106f6045c27d81db0ce2110c1b9836f06f2004428a830b0b161c9a354c70d02da104a1bdc4750962064c12181db088613ec035801106560dea353c31f08a5097612e850882b305640b68060828703442a084c10496185c34f85fd028601dc31646a38bfa1a7e04f80d08d1f03cc07482bf0c2d03a641787e50b7a03a2343c4c903691a161c0838b00c20d3427084b90a0d19de1c5870c8ceb0ae43164535891e14d2337c4050aa20984285407781e601da335c3cd081919a60fb84bd042919761c0842e8cb70a2c32cc27b0c5918ae2b1862a8c8f0e2c34c442788520214213459f8806167a315c3df0a8114d61c2850c8a670ecc0b5842e851314cc144439b8a6a0e6a08bc52f022d0456297811485270a9414945318a62204a227c46d089d044e02e81128b47123c31540e1854a0382113c167044d030629780c088270a7c2d1400d80be0032069c56101a50ed620983b48777104c1dd43b788260eda1f3c41307cd159e2098566871b104c1c6439188260e42206c4130819102e209840a881f104c207442d885a191a215c42b0c8d10a62148646884f109c323442f885e191a0b4c1690c8d05b60b6864682a7054c323415782ae191a0acc1590c8d0ff61fe864687b30f64323416b82d6191a1d7c3af0c8d0ece1d98646884b109432344238846191a1c5c38b0c8d0e1e1c38646870b0e143234405880a191a200c4010c8d0ffe1ff86468807100c32343818702191a1efc3df0c8d156e2ad864682c7058c32343e387c6191a210c4210c8d15962b286468aaf155c323416582ca191a2b1c5630c8d157e26e86ca81a715542af80d28b67158413985b28caf0c7422c465183921b4a315c2730ca1183625e862a81a7034c32641a983520ca43a042938b26183203bc0770d3e041a05ac27900da1e7405a82928a27123c3e8437b86a20c2c289837a81c3059c0704651854a1be2327c4e30aa5192626e84a48c87122c2b0827309721374283463f89a218ee37d83708b930a0435781bd01521db2099c27b0b9101f6218806d026601f43d882f2826704cc17a42e989c6122c2a98507107a04bc35282290e160ba2095c12b01851476424851c8b2700ec386451d8542133e18182770e19118623080d685cb01b428e41e983d202ee05d80608223164c172870b0252017442540b5822202d20aac5cf0ad6055412d422784e21c1a0c5c2270399050e15c818b048a050a0c5c27b05720a2c0c5876b099e08e4179444587ea1d9420c403f891e0e2401f413d888a04f21b3c3670c9105f60be8648896f12dc3244639903e19220a0c1410c9118d636486488c63111438d462b8d4e192223bc4770c91119e23386488a9f153c32444bb89761922310c6a90c91070e0e1864888b7116c324461f8f9a192230ec6c50c91186e3d186488c331c5c324460f8da219222d7c5af0c91071e0e3864888a3114432441cb8396192218ec31d0c911396272864889d313a432444dd89ba19220e4c1c90c91122e2458648891b12343244495888a1252244c4890c91117622e864888af115c324445588aa192222cc4590c91114e229864889c7138c3244323888a0c8a248c44509210c8622283208c1b19a4324411182220bd2301c2a50ad609c4346408d8a7602322fdc379049e13ea0afc4b102bd17b602082a503d9177e0de83708bb70ec438445cf8bb60c0a2e4c2bb051513ae27587f10605170e16482a88b670a942b545ad88f616fa1edc29b07b5035619d80d5066d168e3dc83028b430a8c0e081d983b21c2a2c9c2a3016e0b9c3854145828a00a420f807303b50d9e24484dd0a0d007600e836706211626036827b0a7614822b5c30302ce1a32111c0f301d1023611180130d720abc2a484a102ea02342d041e583ca0cda28fc1ab06e105f60d2817d0a9d057e23a815e837f06fc18585b50b39133e0098794889f133c0d9844e8a3b14ec2a4422d845a1292289c5b30b9114461c4850a8a1f09ec0ce84f185720a2a275c2cb02a1088e15682230a910e6e1cd839901621d0a08fc243023d13560e085ac896f122c36144a382320e7a006c1691086003224dc527062a11bc22644838ff61362230c0a7073d0a9e0ce846482f3067c3d3410b82f205cc21e4077821601dc083428f86da13ca117c3890b85088613c827b0c45087e09082e8807f00fc19d41958aaa1cea0afc19d0b7d04f6251822f09d5047e23c87028227098401f808881d3042c083804d0d3d03460ca82f10be603442fe815f07c6) (ReplayFast.packedGroup 6 0x440df4073891a1564326856308ea12c40ce82330a1e10f4182862d086a0b243128015000218fc322861d0cae11dc26481ab0be613cc27a820d00e61bca052c4cd062e16e405286ab09ea01cc1b78744814b12ac259877b0f0e1702016c6170c6e038c0a18609090e00b42b085630e0a192a016c6090326121c36a862d0322192c016869103520b24312402d8c121b54316802d094e1f742a083dd069a0b2c26e86490d1a054413b8509056601ec082402d8c12064c2438233041e0c2404580c9005a026c0de82a9046e15b41468802811703ec2f980a50a3a022a0c8c193064a13b40e741438c2e038c31b860903220c9424381430c96073e24b8243096219cc0ea81ab08aa1bdc11984c9065613da0a1c1910ac213ac0a1862c81c718dc07186250fbe1584325815f057204de164862c81c7038c2ac85610ac61934325848106e601b40ce84b10eaa08cc0e7863f09f60c1c12487390a95038e1928251054a038c1f183bb047e038c1ee83e5069a0f8c12882a50be609e4192819d08f604dc21e8515047504de258864b0c860b3c09b83210c9a0e9400086448477067404d80a108f6096421a843f060e08ea12cc19d0136028423d849904b219b43eb84b50885096604d80a1068208ee24c806d059e1934092c5870a95038e12882a50be61504253819d0a1e11ec2d6862d014208cc232843d01360c1c28a851b086a10cc03b85710ada1f5c12585d10bc6192c0718373024a13ec124823b0e4e136a071c0fb02ca0f5c08681070d1a038c03d83c707d210aa128c295047f143c3164233833a110a0a0c53b0281087e1bb84fa826f0b34167840c815704dc055421d89da18f4247850683db156c2cf41e9893e1272055c0ab022a0fd408d41d98ac615020e2c16704ee02220bcc4f502f213ca0dec4870ee1066e41b85da8333159429a417d892e1a9a0bcc0730dd505a62ae82d702b210aa0adc449089a08940dd40e185161ea42df827d04fe00542ff40df8a72152a06dc401085502fe1348512817b0ffc1ec842a817718e42718489063e1172006c2a30c8a036c1d8800d06421942006c645001a0a8c37081c50175003632280bd05461a4c0058645017a0a8c01b8799017e003432240db81b6191409880bf001b003417a40db8c8a02f415180df008200ec36981c50392018409783210e4102fe02b863681770a8c30583af017a02fc04c87db024e0f3433582df01ed003606d80bd00ae0a8c03680bb0c520b7c16d82dd00c200ec00640bb81b60a8c05e869300ae0aac15c85f90176185206dc2a3017a1a4c06d869b0bee02ee05d85450015036e15180bd05ba0b6c030803b05be01b400640d7854607a205dc2a30da6071405f400d801a035a02cc2590925015e2c982a301c21b4c02b82d10175015e07082a300ae1eec0b4405790920384169825f01b6001c0d0815b0b460b541da86770aca1c3438380590f42015a0adc0db0342038415182d304be07ac0ad849107660b5416481790b2e1d2c35f863282d3212407082a305a6097c0f5815b01b6002c3868169066a0ed41c5849081c30a6c0704169803617aa070c2a305a2210c06b405986d6016206dc1691092104a05dc8430546038405d80da82f3194c32a87490c5d05a6180856102b605a4151870d007612440f641698602010415181e707b61c320adc2a303921ee40ad859303cd056e2c9846708be06140e482a30da60b540b481a102fa1324164815b00da19342a481cf0a761ed20b4c1c905461b4c16a829d016e1c340b3846708be1ee414982c90016006c0d185eb06da05a4264864b09e601b432684b10a9214ec30941698392153a0adc7b90526056c0e482c90c6605a416a865f0a761524264854e82d307243d6415b8546149429381c90da6194a0abc16902ae018209fc4270852154c38586a50466087a058c169070e10b2057c6a505c20b8c0ad858080e3029c1064067885610a41c283b880b30d1c1c0842b025e1042017c0710831009e1ea84188003066c1f885290cc61a842a686b7016202bc28b85390a6e1324148839903560894189844708ae0d1422f841700b2160c02d839b0f1215ec2ce83570662009c0178001037901661f885290d4214e42a685370cc602c435b8291044a145c1cc8447068a105c20e81ab09920c4c22b845f00b201a409f833106ae15cc2e983d480cb0194033841c80e301c420b405980b20fc4350854d02f2145c29c853707320d1418c84170b6e16e42e585e306b613ec26b417987e20ac20bac5630d5100960cc8024828709ec278413581a6159a092c4f9040e13ca05fc0b705ce02fc030410f894e192c326808d03a21894087862d10620aec15c82d70bfa185c0a884410d0e1a64154883d0b2a1252087c5410d4a043c1678636821f0afc16086170bfa09bc1f283dd009a1caa046c7130c4901be316806f021e02343268143024a17cc15b82f30d7a08d40c282af0c4a072415181d8824b043c32582b701361af417982f5047e05e409a4013856e09ec15682f305ea1af404d821d02ea04d40098570811b192c31682b704f601b4330808d0d79043e0878251024a1932128c2af04a21892157c2b70169094625b8143819a1822087c2b704f6043c326814302231a7c410410f8bce080430440e788de0c54224406f8c5a033403780e70c5a0adc13d806d0c12)))) (q (q (ReplayFast.packedGroup 6 0xc8c24a83390f16001c0c882df04061822129c6b10ffd094620284b9071608b403042498d6212fc1ef85090cba08a42c74245842e054408a420d82a207fa0d8c06d094606c43c6418783260c0a065c187035a032c1064241857e0902121c0830bf9090616280110bf900c62b68030843705942fe40e381c618b208cc1190c75081631f86eb09f5077e10d81df0409034e291875c8193034c0a980c8847f0a8442480688123118c29284cd0a5602440d987ed0d56093c2578744847710bc21583fd077108e6027818c846f0c840e3423384f21892117c7f10ad5080e087874c834b069425240df81be185a023c203008d00461018010805b080c016405980b2185a05fc0bf0c2d05ee0bd8616844b1dfc30b422384ba185a057c0af0c2d086e334861681d303a430b42198c1a185a0aac1550c2d085e34e86168387070c30b42158976185a109c5cf0c2d082e36c86168413088c30b420789aa185a102c56f0c2d07fe3008616832b065430b41fd8fca185a0fdc73b0c2d07e6394861682df05bc30b41f78bea185a041c0830c2d07d63f0861683e71bbc30b41f18d16185a0f4c67b0c2d00d601a861683c7173430b41db84b6185a0ebc7eb0c2d074e1b48616839f1b5c30b41bf84061842026c04d0c2d012e0258616837b07cc30b41bb8416185a0d4c1f90c2d06960fb8616834712f430b41a18406131a027c04f0c2d06660fa86168327099430b4191840607f20bfc17f0c2d063610b861680a7014c30b4177898a185a0b9c2030349056e10a861682af086c30b41538982185a0a8c1a30c2d053e0d08616829b099c30b414984d2185a0a1c26b0c2d01de1ee807682730ebc214413383c6115208dc1f10c2d04661128370822b084c30b41138a6e0a1a071c1970265016e02d8256814b10c4266852f0dd2199c0198317014a16ec2dc85a70eb213cc27a837904a5037e262856104da05ec3f540318afa00c42c281d70ded024e1c383b8804f118c013819d057e038203ac38500e90246266854d08da13341b9837906de0fc41fa858d086e1ce43bd844e811f0fd436e81150362046a03ac157085901a63a8861680cb09b430b404783fe07f4115845480570b5432640278bd2009c11c8472804f009c03a802b008e0be2015c07505f61df430340278a4a11ec089843100561124193844b004e0c24183806500d21674047852102ee09fc2b6408f8122023c1cb40698a4a11ec2188113060e009c0158449064e0194194809308960c2403485210122172c25682a680cb16c403285cb0a6e0f5420f84170272074c40d4093848211fa048c3c3077e105a034c177050606ea032c3c50782105a019c3ed0f0d00ae089830708f61494019806503261cdc12081d508fe111c015832b01c6107409c848301be1a0a032c0330a4a01941a1806902720524123848280d30be402382f480cb044c1838065008e01a42e5809080d3044c013852508f60c1c0328047061210c425686bb031a01a4048c2f900eb04e40a4858480d3134c2d8856d07aa1f6417c813903a601a2032c03302260c1c04884ad0066149423d843102260c1c04884d3004e0c2435d818d00ca16c41ea877d0fb215b4269857900d315d42ee859b07f6105c193815b0506053404981e880cb175c3be83fb0b0a0194122814906ea01a403a40918b9615cc0a185e10ba6091426c83d503f61a0a013c52508f60f842188315089208941c98113060e00cc08c87370a4a11ec019843102260c1c18a844907260f841128119095a1aec0c68309004e011c0a783f302a216c42b683d5072a1f640f4828501210546112858502920be20a7c531072a15b41e5866506ba161208cc5cb0bc214b426c4047840e081435d40278a4a11ec1f08431062a1124112839302260c241838047048a04640b986bb095a15cc2e283eb0ba6074c01341198a4a0c54224822507260244332814f0b0a15b4141839503d102462928315089208940ad83cb0b3a0e5402d839d0232204a023c52508f60f842188315089208941c9811306120c1c0a184ad09421aec104818d008e0f2c1ca81e901220e72023c66505f6052402341438b8a074c17b4113886211ec0ce843e81c710c439f8449044a1ce426c84830bc20fbc2e540c98c1e138c24582e904be141a039c1530cdd00fe41d838c802318dc01686170022192c01f864b0c8215840ce84c3094e01cc30487df04e608bc31282790d1a19d4145407388c6067428780e10c5a081c1648218807f19042b08617033a122401f84a70fba15041ee834d0c860d9c3048183046a1b7c30c403f8ac2185c0ce803f0c4a1f7c0c182c90c5a0ae42df403f8c8216bc326861700e6060c06480010c8a0c74287862d059a071c03081510712044c00e803e8193158413983e302ca0e140cc842b0496022e1e6810680e70a342b0819d0a1e110c21e862d002a10d4275808b0192026c15485690c86071c1a7834d02a20baa008c637005a185c039819d0962031400881d10fbe189423a80e30c7e143c221843d0c5a005421a8295054a17cc08fc09b0ada16642ef40e38c2e193428782cf0c59004630b860900221934185882c8023185c23c82430962162c1bd811f0dee083c3d284f5002213ea039c637018a1564326856308ea12c432080730c12090c0c9858b023e083c27a84fb03b6110c008c4d106de) (q (ReplayFast.packedGroup 6 0xd432580370bfa182412685f30026193401d80af0106002c03b804f05c204a4028834d05be08640e784850c4900ee30480cd0c5900de01a80b30c9500d601a85fd0eea004201ac0130c9a00d401b82150b7a065201bc0130c9a0bc405d4035801a182427680130c9a03343a6862d0aaa0b7c087400d80e617cc009864d012a118c218803b006a192c0a4800d0c4a0abc31680b50106002c01b8151009e07e43c78020801b052421882a3001a0164005803702a2079c05f81ab0936190201ac0730be6025401d80130c9a13b4043862500b200d42fe80130c9a0b040c4807d104d0166151814f038216843e98216806b0a8c005803702a2013c02c802101ae04a40a680350bd60ccc2484087807610c423182af016618b42fe8083001600dc0a8804f010e00843c780f0807702e4325803b019e189201dc2f10026193415182df016e1c2c01d88310afd02e6009864d05e202e431282df0177155405d40b980261934157862d015e02d62fe82c10169025603985f30026193406486250172033c04a40b98172025604a864a817301cc2f980130c9a032431280b9055e18b405981c30bfa002c027803702a2021c01080f106ca0c3a067c0130c9a0abc05980db0c59032615181c90e161eec02e803b03e2081c00540b980261934020848d0172189415181c90e1605340f540b9812a192c009864d055e02cc31685fd038602bc005804f02a2083404380b90252091408280f303c5025600980c90c9901ce009864d00e613b4008855502a6051c037806d0d4a150403183d108320fa42a9864f09920b7c231843108960be4312867f0372128c0724073802619343258073012a155c35280b30bfa20840b481f502c6013408e834c812b192c039814705ea02cc2d582f90bfa182411a8083012a002c0278151022a082c34781e2812b03bc07440738026193417880bb0aae051c41882f48027004c15f80950022057c32540138d46004c3168095019e18241f1811b01a2014c10581ff042e01cc07540d1802618b404a80110c9604440688083019e18240f1834d03460562068c0130c5a1a3c17940958d46004c31682f10a8604d4068816502d2020c0a380cf0c12025434782f9046a07dc1a6800b02a205ba0b4c1770fb9059615f80948223004c31680cf0c12044408d823502ca082c104834c823703440a781510016027c2fe80ef056a046c0dd8073021105960d181a902de053c0acc2b5024e02cc10b85fd03f21fa209cc1a9094904be1a883550885033e2a180d1002618b417884710bfa033c09a81470bde020c3c28235049a192c0fd815307ba0f940fb81e30472002a067c0110c96093437b80cf05f1004e068853b00250436201864c81e3085c0fc402d813e00b42fe403f807e141206ac4ff09fa0352076c79b03a9036e05785fc818704342fe40ad8ac2054c346808b8712211a03fc3dd0bf900f61fe8138802300442f9803d025d019e32280ad0c4900f601e86b107b205640b28067070a022c21540678d6200f41ec815902ca036c008807f04760e2c08383cd01e603b4078870d00ce0bbc06182a9046e0eb2008c03d07b205640eb82f1002205a42fe40db82b200f41ec86b10a820c0c360850301b505a6358803d07b205640eb82c5033a196c0ce82c50c06150425381830b7d0566358803d00fe193431b80d100de027c03b85fc825f027c2fe4097812e0f3a06ec18301cd00f603f864d007a1ac4097834d097e0372097c07f0c9a1ac425c80dd8c6e034404f808d9042150201ec03d01b901d611087c1051500f60b485fd0d6212e403f854103da080c04681cb02b2027c2f9851d044600f4177812f00ea0c7c11481b50c4908a625c864904ea187a0dac1b5092a1792111c42307661424286849509b9056604681ed02d217f43e284b90d6215040e5816900fe0562046c6b102d217f4101809f0be6147403282410119080e0f6860882b314741d7803d07520bba01ec1590d1a0b341c585090a1a13743e38495007a03620f6c6b102d217f413980bd817a1f120e5c4e1045905660ac84250e5d05a635883e30ffd037612586b103d902f60b5871480ff01fc05e84bf0446037209fc241100d039e0ce82410b7d037607380dd0c8e05a2073c53f017b04fc06e80e702d601fc35880bd0b6a1ac406e8169080a1b042a88508827f191c06e40e781ba191c09f80dd00fe1ac407381590bb205a42178403077104fe06e807f0d620e140738159017a18ac1a640e784c61c8a06ec6b1039608f412883df0702197409f82490452048c20184c909c6018419180e701ba18242a184ed01760b7c10140e78c8210c431880e70c8908a627382290a11094603f8251069904fe0e586b1027d09460e586b104a508f60a9819d047a0942129c3ff07b204fa128c4bf00fe1ac4327822387fe0d320e5c07f03960ffc11184bf0699088e35881cb084215020e5c07f0d62072c1c0838b0846154c2738061024e0f3c1a641cb8c6e01fc35881cb03db17642a041cb8396017c358807f097e054c1a680bd00e617f416180bb05be201c31241cb8d621a9405d407f8d62137c03f8552817701bc31b407f8972137c25284050d62137c25c82510a120984114822303da01fc05d827503960b7c0c8407f84a6108435884df0972094428484050452018403f82610d9a088c0f6854309da) (ReplayFast.packedGroup 6 0x114c05b80a700222084046842b06c20682045c0cf00761dbc00480af021a021c0458821012f18b415e809700e9022e008808b02fa034600880c50c95033e01d82ff001202bc04480a70c4902ee23a864a814f18b404bc60905761c4a01cc4750072192a047c2110c4900e622f84630071022e1c3853280430a840104089809a021641080c280731dbc01c408180fe0182029c17700a50186025805d81be1a3201ec3d902d600f202dc3cd014e002202cc0c300ab0134004404b81a2029c34640498ea601241d9842907d2030401b4049892e0c7c0a08453006e1324147842a808f01940f4815b02ae06f4067804d009e0184388800a8087169402d4039811e142c1c58008804301a406f870c803b05b43c0401b84e2002200cc18d02b6006c02a4017821a02e2004c0b501660182003c561000a023c05a86c101660184074802b015e02e400383c90162075c18f845308ba122c0d5800906e201d2004c371037d001e2b08005011e02d436080b300c2001c1a68011000a158404780b50172102c01586c10166018432184b9045214241d083a30102021418180d90551001e25f83830a1100160038009002e001418e8489002218940008038800f001c02e868c800f004400b8005063a02ec360800702a600842b0868d01d2132429f83cf01a219e428c80f88013001c0a984a700120a7c06e4007802e001418e80210ac200440798103000d002600b8005063a122400885610012022c34680190d82001c267868905361f4a00cc50706061394090870d0191002629f8017004212242b0800908aa006418180e9024208c4386868d0191006639e86c0801314fc00b8005063a0084008856109ca114428083031086048405d8097053a005c002831d0022001e32280010c4900160108347002e1584244845908a613242728049000a002415281cd000e0c4406a81088013005c2448453000a13242b0822f020d001602480170912114c2728459004215840048273000a07840ee869504a900160088017091200841a38453008613fc00c83b708b20124004827300da139426483bd064a13b419d875f003a001409583ad07d210240308063011204c42a3841d06a614dc1be4043802e122422c802108a601240048561002203cc2a0805907a20db4023841e801313941a38561091200440e682a90012001c188804b0116150402183c9067a0edc09586208097140427f8303102e0cea024c0170912114c272845900420d1c2b080110a3a17cc024854109fe00641db829b00960eb40918061013e037a025c297099d006619b8019067d01262b0851d00421f1403f4047827617ca010c017091215840828021000a011c31a834d06fe12fc412808b0a82016427283630676010c28e81cd08b1011e0828017091215840248451104a0d3425c804b01160d9c346804700c9012600b84890c320d342b0801706fe122425f85050a1a019404580fb0d1a012428c8678820b005c2b084890022043c18e81110c320d341bf84bf01f6143428280650992041433c851904f21d8c313411189120604228804b104a0d32087c0170912114c00b84890ac2132426e834d097e0426045868d020f03e429d862c81f301b42a440498992005c2448011063a041a010c0170912002c02480f90c3200841a64107820a1d8c3138039828218ba010c01706fe12242b084bf0a1a01942a0836b00b20c3407d81730f8a00e401041058ac2040e28e87c481f312242b080f907120dfc1a684dd0972012c34685070456064403240f9891200442b0855f069a12fc18680590a1a14140c584510a3a0edc19b4049802e1584244861b063a0d341bf84bf01f60c3419d80390f89005e3208017094e054c120819d0b59005e00b80490ac203cc081856100ca1f1430482a5038e210c18140498c82005c23e80110ac201240eb83d100fe02743e280a301c608fc346862506e2018c03e879a81e701fc2a0403f854a036c18140178c82158400b84b900220d2426e803f08be190c304804903ae04e403280f30a120e3403d808500ba03ae07581570f9203e2024c19705e2090401681030091016624586da802f15841a6824b01f6040c02c81d700ca074c1b0836b0a1a06640ab848b034e027c00b85f3038a1a32081c5610f7e027c312851d0be503ee06b854081d3122428840a7809a03a200ac3e9014e1882007c015001e01ba078c34b03fa049c07840bf875604b405f40f581ae03d207bc0cd03f9014e029815681eb01fc1a640f381f60f9a02ac0fb00a903c607d80f481df03ec07b40eb820a17f2074c1090bf9039608385fc809b01342fe404f809e17f206fc1610bf9036e0ae85fc80a7014c2fe40d787ca17f2068c0f30bf9033e08185fc819b03bc2fe40c98a860bba05fc543081902ee2a1840e8173154c32640b789d2193205ac2d90c9902ce16b864c8163101c32640af859e193204ac4df0c99023e271864c810f154432640838ab2193203ec52f011d01de1a4817a80e7053c0ef406f89021bc202cc34901bd01461d980b0809712e4324403b801a18da01bc3ff0c9900d6051809d0cd9009e02e8217009605440ab40138dc61902006c00d006a192c0138609002619342aa806f057e19f416f8624804f009c31288090019009e01a864b0026193425b800d004e00d4008864a806b2054006c073001a))) (q (q (ReplayFast.packedGroup 6 0x1ecc2ba8025013615c2001c013003211f400782f10005004e003864b0016006423e800f051a004c09b40198032002400582c90c5a148c00880d30ec2008c005801900120b243168523002211d40698761005e0bc400e86eb0e8e0d0400d4023895e006a009c4a9095e0024291801101a61d8429d80290b9613bc1df8012802b01ac00a401d80c61c3200dc0110012148c38682470061002e00780110012148c005847d0c4a065c06580390aee05142ea82ed048e0f52001c1970005002e007801100120bc400c84750c4a182405580a10016016c08c801b0502042c2e4401b80321894304801b0017003c0048523002209e405084af0952002c316853b01821abc0548586801700bc121800b003a03d2005c05d0015006e004800f0022006423a82f1005e000c0c280230156016c00d40238c0a064c01f86228037067c0c784750232047a001c02f0b7e10f405082c7013610d40014019800a004200bc74d0862026c008802f0012005c22285f109a6112c0d981af0aea02842b840178a32006c100401381360044004827b0b120284015400b805e090c005400f801e004c2f98009059200b432587490c59004e2f9800f08c60044004802f05e21894000871d0c12001429582a500321d2405281ab0c5a0c943468491009a2064113400f85e20044004800f000e17cc06d82a10592015c31686090c96060c03681970a761d843ae875505a21c34169874b0a96018c32287390296066c1768012801f001c05d80110012148c2f986250c96036c0008645001e18241528113048e0dc40d580470c8200540118460802b00441b9832f00de0c6c1838776801f18940088009000e192c00086450be60054320800f002d005606d802f002200241d8831d002a18b41218055001500fe029816f01020d32014c5990b0a00a41278170807b06b4008879b0ae21d642fd403180c61642010c04301d90046018802f002218b401d821b104207640bb81a300960d32008c045007e11f40e880310076086c01780110ac620840ec864b0042129c0bb81a30c4a0d3401e8048808b00fc0e88031007600bc022821b0ac6170c1094045807e00c4022803a807f1824018803b043600bc0288609007e17ca005c0c301ca013c066800a807f00c401d821b005e00240088563104205d40ec864b0c4a05dc0d1834d00c2023c39e862d0c8a03243a482e507fa017c01f838f0855011610d8821008900c60048523005e00ec03381d108fa065c00885630c96038c3e2809f014602740aa823f0c4a1c4c08b810101fa01a4221843d041e14542b88059025e0c1c01884fa80b3146c28a80090ad20fe402c83c707ee15d2034c02f094e07642ec80f10f920bf40b74067807600bc30481930ac602f2028c2a500a1009e0c9802680cb0024089866c80b700bc0048431099a199c0bc4031849e00c4251854a80b3093c10f40518ac6061a002c64b001200bc01d860903ae158400283d10032014419083bb00aa191400086810c4a04c414f806880ab1c3c05f83a480a300ec2b0802f02a60024006848f043a02b426481068033019415281530031006e01780090a6e14ec2d4401983ae15842d980770036061c0b386970031011e2468656807f132428f845a802b030400a86ae8073148c13c80a103dd00be0ce803b027e1894120828b05921962016c0db05421584267402b801210cc0924027891a17b200bc371082a0e7a004c0090f8a005a004c01700a200ec0138609054a020c0c381670011006e0c9803e802f009c01d801703a2006c01c8083005a050c004401b802e00ec06d81d10076009c02c853f00fe009c01d80af016a00240ed804d01d5005e01d80270036005c00380bb0c12001c3258083032600ac016806d0be61894017853f00fe035c1a680b700120dc402681ab0266055a017c08305e215042538177034604641a680af0c5a171c0bc84c901720bfc02d4017802e006c01d80270c12118c0158193008e13b42f9862504f2028402a83e900ce0f44017828880cf064c041805507d217cc016802b086215042538177034610ec1a6830500b602c406f8323076e019c322839103ca0a6202ac431010602e409e8009009a07ca023c1930106192c0a981d7016602bc023805502fd011e0c980470059006e01d801b0c11011e02380950fed00de01b8608804f009c01d80070c9609040af405181c602bc01d403980560aa2016c30301be0022013c03b004e118c178819d0be6090401680e0804f0314013803a806f015c31240278c96020c28e8233033a0904145401b8106006c01f401d803a03dc005401d809e05440e740178076005c013876f003a0022013c03b0ede02bc004816d002e0c0c03c8085005600ec04b8142802f00ec00b82fd0022192c258803901cd005e01d8017054a17cc3b78027021a002417f8037085601ec04f80c2806f0a942f9809f1041009e3b782a5053e02d400482ff018e022401b8051054a02bc00482ff01120a7c05a80c707b203bc2ec81a3004e0264039800a806f002405a80af0ede00dc04380ef00ea08942a040758a7e026401385d9034a002a028c427012610aa00bc017005600ea00bc2a900761dbc17f80cf0116014401e83af002e0d7c06880b706990146067803b015e01440df807480a300ec004876f0116014418f8011092e033c17f80af01a2) (ReplayFast.packedGroup 3 0x2ec00581970402028c04e80ff0202004c32083b1063a005420d836f06e206b41238064802b004400483e907da0fd41d3803d00e1002e008803b001e001c32580090002191430480150c820dcc05d800303620f4c00587590b720c6c19684390f6e1e7200ac03b005e0ec40208027063a123400f40138006040407f80090a46004423e802f0dc61edc03e83750041003e3e28002801700441b98009000200bc279820509960052001c03b001e0bc4008802f0012148c00c847d0006024432581d707a2065c3a681450d220d64123801680070024291800f0022006423e800b051a001c3258013041e17ec001876101a6)) (q (ReplayFast.packedGroup 1 0x38a000c0110012148c0018001000e118c38e80050a56133405281b7006611ac25484af0069001e00782790012004400086450076148c00180070c96) (ReplayFast.packedGroup 0 0x34001800f0076000431280370592)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u60 := (R (R (R Z4137 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1075 u69 69),Z2412,Z3973⟩,⟨(R u71 Z367 71),(R u57 Z1248 57),(R u60 Z2664 60),(R u71 Z367 71)⟩,⟨(R u10 Z671 10),(R u95 Z1641 95),Z2889,(R u10 Z671 10)⟩,⟨(R u65 Z849 65),Z2051,Z3372,(R u65 Z849 65)⟩⟩,⟨⟨(R Z87 u74 74),(R u7 Z1139 7),Z2462,Z4016⟩,⟨(R u26 (R u10 Z454 10) 26),Z1426,(R u37 Z2716 37),(R u26 (R u10 Z454 10) 26)⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u95 (R u71 Z739 71) 95)⟩,⟨Z891,Z2201,Z3524,Z891⟩⟩,⟨⟨Z187,Z1193,(R (R (R u50 Z2566 50) u58 58) u178 178),(R (R Z4105 u42 42) u106 106)⟩,⟨Z535,(R u26 Z1512 26),(R u126 Z2794 126),Z535⟩,⟨Z774,(R u37 Z1875 37),(R u126 (R (R Z3208 u94 94) u125 125) 126),Z774⟩,⟨Z945,(R u37 Z2284 37),Z3665,Z945⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1215,(R u50 Z2648 50),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z598 u74 74),(R u95 Z1594 95),Z2836,(R Z598 u74 74)⟩,⟨Z798,(R u101 Z1934 101),(R u126 Z3305 126),Z798⟩,⟨Z1004,Z2370,Z3820,Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1100 u150 150),Z2421,(R (R Z3990 u42 42) u106 106)⟩,⟨Z386,(R u26 (R u10 Z1305 10) 26),Z2679,Z386⟩,⟨(R Z702 u94 94),(R u50 Z1728 50),Z2909,(R Z702 u94 94)⟩,⟨(R u50 Z868 50),Z2056,Z3386,(R u50 Z868 50)⟩⟩,⟨⟨Z158,(R u95 (R u71 Z1163 71) 95),Z2484,Z4050⟩,⟨Z496,(R (R Z1444 u90 90) u124 124),(R u50 Z2754 50),Z496⟩,⟨(R u71 Z746 71),Z1822,(R u60 (R u57 Z3003 57) 60),(R u71 Z746 71)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z2219 u105 105) u123 123),Z3602,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z284,Z1198,(R Z2615 u179 179),(R (R Z4135 u42 42) u106 106)⟩,⟨Z546,(R u95 Z1580 95),Z2806,Z546⟩,⟨Z778,(R u101 Z1892 101),(R (R (R Z3233 u31 31) u64 64) u191 191),Z778⟩,⟨Z952,(R u101 Z2304 101),Z3691,Z952⟩⟩,⟨⟨(R u7 Z339 7),Z1221,(R u60 Z2652 60),(R u7 Z339 7)⟩,⟨Z626,(R u95 Z1600 95),Z2843,Z626⟩,⟨Z802,(R u101 Z1939 101),Z3317,Z802⟩,⟨Z1020,Z2382,Z3825,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1121,(R Z2434 u103 103),Z4000⟩,⟨(R u1 Z401 1),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z2694 u114 114) u124 124),(R u1 Z401 1)⟩,⟨(R u7 Z710 7),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z2920 57),(R u7 Z710 7)⟩,⟨(R u26 Z875 26),(R Z2061 u103 103),Z3424,(R u26 Z875 26)⟩⟩,⟨⟨(R Z163 u3 3),(R u95 (R u71 Z1172 71) 95),(R u57 (R u50 Z2490 50) 57),Z4058⟩,⟨Z512,(R (R Z1473 u31 31) u157 157),(R u50 Z2766 50),Z512⟩,⟨Z758,(R (R Z1844 u44 44) u164 164),(R u57 Z3013 57),Z758⟩,⟨Z922,Z2258,Z3633,Z922⟩⟩,⟨⟨Z291,Z1202,Z2639,Z4142⟩,⟨Z579,(R u95 Z1584 95),Z2815,Z579⟩,⟨Z787,(R u37 Z1906 37),(R u95 Z3257 95),Z787⟩,⟨Z970,Z2329,Z3745,Z970⟩⟩,⟨⟨(R u7 Z343 7),Z1225,(R u60 Z2656 60),(R u7 Z343 7)⟩,⟨Z632,Z1606,Z2869,Z632⟩,⟨Z811,Z2026,Z3322,Z811⟩,⟨Z1051,Z2388,Z3940,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1127 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4009⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u95 Z1373 95),Z2700,(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨(R u7 Z723 7),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2925 57),(R u7 Z723 7)⟩,⟨(R u50 Z880 50),(R (R Z2191 u44 44) u171 171),Z3500,(R u50 Z880 50)⟩⟩,⟨⟨Z182,Z1184,(R u50 Z2560 50),Z4071⟩,⟨Z523,(R u26 Z1505 26),(R u126 Z2781 126),Z523⟩,⟨Z768,Z1866,(R u57 Z3117 57),Z768⟩,⟨Z935,(R (R Z2273 u106 106) u124 124),Z3645,Z935⟩⟩,⟨⟨(R u7 Z304 7),Z1209,(R (R Z2644 u113 113) u123 123),Z4149⟩,⟨(R Z594 u74 74),(R u95 Z1589 95),(R Z2830 u39 39),(R Z594 u74 74)⟩,⟨Z794,(R u37 Z1911 37),(R u126 Z3294 126),Z794⟩,⟨(R (R Z995 u28 28) u148 148),(R u126 Z2358 126),Z3754,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z363 71),(R u57 (R u26 Z1239 26) 57),(R u50 Z2660 50),(R u71 Z363 71)⟩,⟨(R Z651 u69 69),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),(R Z651 u69 69)⟩,⟨(R u1 Z827 1),Z2031,Z3328,(R u1 Z827 1)⟩,⟨Z1058,(R Z2404 u39 39),Z3965,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1076,Z2414,Z3975⟩,⟨(R u71 Z368 71),(R u57 Z1250 57),(R u60 Z2665 60),(R u71 Z368 71)⟩,⟨Z687,(R Z1658 u94 94),Z2901,Z687⟩,⟨(R (R Z859 u89 89) u113 113),Z2053,Z3382,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z141,(R u7 Z1145 7),Z2472,Z4034⟩,⟨(R u26 (R u10 Z457 10) 26),Z1428,(R u101 Z2742 101),(R u26 (R u10 Z457 10) 26)⟩,⟨(R u71 Z740 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 (R u57 Z3000 57) 60),(R u71 Z740 71)⟩,⟨Z902,Z2214,Z3545,Z902⟩⟩,⟨⟨(R Z188 u67 67),Z1195,(R (R (R u50 Z2567 50) u58 58) u178 178),Z4106⟩,⟨(R Z540 u67 67),Z1514,Z2795,(R Z540 u67 67)⟩,⟨Z775,(R u37 Z1885 37),Z3211,Z775⟩,⟨Z947,(R u37 Z2287 37),Z3666,Z947⟩⟩,⟨⟨Z334,Z1217,(R u60 (R u50 Z2649 50) 60),Z334⟩,⟨Z599,(R u95 Z1595 95),Z2837,Z599⟩,⟨Z799,(R u101 Z1936 101),(R u126 Z3306 126),Z799⟩,⟨Z1011,(R u126 Z2371 126),Z3821,Z1011⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1108,(R Z2430 u103 103),Z3991⟩,⟨(R u10 (R u1 Z389 1) 10),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2680,(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z1734 u33 33) u42 42),Z2910,(R (R Z703 u74 74) u94 94)⟩,⟨(R u26 Z869 26),Z2057,Z3388,(R u26 Z869 26)⟩⟩,⟨⟨Z160,(R u71 Z1167 71),Z2485,Z4053⟩,⟨Z499,Z1447,Z2757,Z499⟩,⟨(R u95 (R u71 Z748 71) 95),Z1831,(R u57 Z3010 57),(R u95 (R u71 Z748 71) 95)⟩,⟨Z917,(R (R Z2220 u105 105) u123 123),Z3603,Z917⟩⟩,⟨⟨Z285,Z1199,(R Z2616 u179 179),(R (R Z4136 u42 42) u106 106)⟩,⟨(R u10 Z548 10),(R u95 Z1581 95),Z2808,(R u10 Z548 10)⟩,⟨Z779,(R u101 Z1901 101),(R (R (R Z3234 u31 31) u64 64) u191 191),Z779⟩,⟨Z958,(R u101 Z2311 101),Z3703,Z958⟩⟩,⟨⟨(R u7 Z340 7),Z1222,Z2653,(R u7 Z340 7)⟩,⟨Z628,(R u95 Z1603 95),(R Z2855 u103 103),Z628⟩,⟨Z803,(R u101 Z1940 101),Z3318,Z803⟩,⟨Z1021,Z2383,Z3854,Z1021⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z1123 u94 94),Z2435,Z4001⟩,⟨(R u1 Z402 1),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2695 u114 114) u124 124),(R u1 Z402 1)⟩,⟨(R u7 Z714 7),Z1765,(R u57 Z2922 57),(R u7 Z714 7)⟩,⟨(R u50 Z877 50),(R u57 Z2076 57),Z3427,(R u50 Z877 50)⟩⟩,⟨⟨Z178,(R u95 (R u71 Z1175 71) 95),(R u57 (R u50 Z2493 50) 57),Z4061⟩,⟨(R Z514 u3 3),(R u95 Z1487 95),Z2769,(R Z514 u3 3)⟩,⟨Z761,Z1856,(R u57 Z3014 57),Z761⟩,⟨Z924,Z2267,Z3635,Z924⟩⟩,⟨⟨Z293,Z1203,(R (R Z2641 u113 113) u123 123),Z4143⟩,⟨Z591,(R u95 Z1585 95),Z2817,Z591⟩,⟨Z788,(R u37 Z1907 37),(R (R Z3258 u123 123) u125 125),Z788⟩,⟨Z971,Z2333,Z3746,Z971⟩⟩,⟨⟨(R u7 Z344 7),Z1226,Z2657,(R u7 Z344 7)⟩,⟨Z635,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R Z2880 u64 64) u184 184),Z635⟩,⟨(R u1 Z814 1),Z2028,Z3324,(R u1 Z814 1)⟩,⟨Z1053,Z2389,(R (R Z3951 u42 42) u106 106),Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1128 u94 94),(R (R Z2459 u64 64) u176 176),Z4010⟩,⟨(R u26 (R u10 Z443 10) 26),(R u95 Z1384 95),(R u37 Z2703 37),(R u26 (R u10 Z443 10) 26)⟩,⟨(R (R Z728 u31 31) u143 143),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2926 57),(R (R Z728 u31 31) u143 143)⟩,⟨(R u26 Z881 26),(R (R Z2193 u44 44) u171 171),Z3501,(R u26 Z881 26)⟩⟩,⟨⟨Z184,Z1186,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4072⟩,⟨Z525,(R u26 Z1506 26),Z2783,Z525⟩,⟨Z771,Z1867,(R u57 Z3118 57),Z771⟩,⟨(R Z938 u3 3),(R (R Z2275 u106 106) u124 124),Z3651,(R Z938 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1210,(R Z2645 u123 123),Z4152⟩,⟨(R Z595 u74 74),(R u95 Z1590 95),(R Z2832 u39 39),(R Z595 u74 74)⟩,⟨Z795,(R u37 Z1913 37),Z3298,Z795⟩,⟨(R (R Z996 u28 28) u148 148),Z2359,Z3756,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z364 71),(R u57 (R u26 Z1242 26) 57),(R u60 (R u50 Z2661 50) 60),(R u71 Z364 71)⟩,⟨Z652,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),Z652⟩,⟨(R Z833 u145 145),(R Z2033 u39 39),Z3351,(R Z833 u145 145)⟩,⟨Z1067,(R Z2408 u39 39),Z3968,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1087,Z2418,Z3982⟩,⟨(R u71 Z369 71),(R u57 Z1251 57),Z2666,(R u71 Z369 71)⟩,⟨(R (R Z699 u74 74) u94 94),Z1712,Z2906,(R (R Z699 u74 74) u94 94)⟩,⟨Z864,Z2054,Z3384,Z864⟩⟩,⟨⟨Z155,(R u7 Z1148 7),Z2476,(R (R Z4041 u42 42) u106 106)⟩,⟨(R (R u10 Z462 10) u42 42),Z1437,(R (R Z2748 u113 113) u125 125),(R (R u10 Z462 10) u42 42)⟩,⟨(R u71 Z742 71),Z1818,(R u60 (R u57 Z3001 57) 60),(R u71 Z742 71)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z2217 u105 105) u123 123),Z3550,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z247,Z1196,Z2594,(R (R Z4132 u42 42) u106 106)⟩,⟨(R Z541 u67 67),(R u26 Z1517 26),(R u126 Z2799 126),(R Z541 u67 67)⟩,⟨Z776,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3225,Z776⟩,⟨Z948,(R u37 Z2290 37),Z3670,Z948⟩⟩,⟨⟨(R u7 Z336 7),Z1219,(R u50 Z2650 50),(R u7 Z336 7)⟩,⟨Z618,(R u95 Z1597 95),Z2839,Z618⟩,⟨Z800,(R u101 Z1937 101),Z3310,Z800⟩,⟨Z1016,(R u126 Z2375 126),Z3823,Z1016⟩⟩⟩,⟨⟨⟨Z35,Z1115,(R Z2432 u103 103),Z3992⟩,⟨(R u10 (R u1 Z392 1) 10),Z1341,Z2683,(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R Z704 u74 74) u94 94),Z1751,Z2911,(R (R Z704 u74 74) u94 94)⟩,⟨(R u50 Z871 50),(R Z2059 u103 103),Z3390,(R u50 Z871 50)⟩⟩,⟨⟨Z161,(R u95 (R u71 Z1169 71) 95),Z2486,(R (R Z4056 u42 42) u106 106)⟩,⟨Z503,(R (R Z1469 u31 31) u157 157),(R u50 Z2760 50),Z503⟩,⟨(R u71 Z749 71),(R (R Z1839 u44 44) u164 164),(R u57 Z3011 57),(R u71 Z749 71)⟩,⟨Z919,(R (R Z2222 u105 105) u123 123),Z3613,Z919⟩⟩,⟨⟨Z287,Z1200,(R Z2618 u179 179),(R (R Z4139 u42 42) u106 106)⟩,⟨Z551,(R u95 Z1582 95),Z2811,Z551⟩,⟨Z780,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3235 u31 31) u64 64) u191 191),Z780⟩,⟨(R Z964 u67 67),(R u101 Z2317 101),Z3704,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z341 7),Z1223,Z2654,(R u7 Z341 7)⟩,⟨Z629,(R u95 Z1604 95),Z2859,Z629⟩,⟨Z804,Z2011,Z3319,Z804⟩,⟨Z1022,Z2385,Z3866,Z1022⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z1124 u94 94),Z2444,Z4002⟩,⟨(R u1 Z405 1),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z2697 u114 114) u124 124),(R u1 Z405 1)⟩,⟨(R u7 Z716 7),Z1773,(R u57 Z2923 57),(R u7 Z716 7)⟩,⟨(R u26 Z878 26),(R u57 Z2080 57),Z3445,(R u26 Z878 26)⟩⟩,⟨⟨Z179,Z1182,(R u57 (R u50 Z2497 50) 57),Z4064⟩,⟨(R Z515 u3 3),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u50 Z2772 50),(R Z515 u3 3)⟩,⟨Z764,Z1861,(R u57 Z3015 57),Z764⟩,⟨Z926,(R (R Z2270 u106 106) u124 124),Z3639,Z926⟩⟩,⟨⟨(R Z295 u69 69),Z1205,(R (R Z2642 u113 113) u123 123),Z4146⟩,⟨Z592,(R u95 Z1586 95),Z2821,Z592⟩,⟨Z790,(R u37 Z1908 37),(R u126 Z3292 126),Z790⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2354 u42 42) u62 62),Z3749,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R Z360 u136 136),Z1227,(R u60 (R u50 Z2658 50) 60),(R Z360 u136 136)⟩,⟨(R Z647 u69 69),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),(R Z647 u69 69)⟩,⟨(R u1 Z817 1),Z2029,Z3325,(R u1 Z817 1)⟩,⟨Z1054,Z2392,Z3961,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u7 Z1132 7),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4012⟩,⟨(R u26 (R u10 Z446 10) 26),(R (R Z1391 u89 89) u123 123),(R u37 Z2712 37),(R u26 (R u10 Z446 10) 26)⟩,⟨(R u71 Z733 71),Z1799,(R u57 Z2927 57),(R u71 Z733 71)⟩,⟨(R u50 (R u26 Z882 26) 50),(R (R Z2194 u44 44) u171 171),Z3505,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨Z185,Z1187,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4075⟩,⟨Z529,Z1508,(R u126 Z2788 126),Z529⟩,⟨Z772,Z1868,(R u57 Z3123 57),Z772⟩,⟨(R Z940 u3 3),Z2276,Z3661,(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z320 71),Z1212,(R (R Z2646 u113 113) u123 123),Z4161⟩,⟨(R Z596 u74 74),(R u95 Z1591 95),Z2833,(R Z596 u74 74)⟩,⟨Z796,(R u101 Z1932 101),Z3299,Z796⟩,⟨Z999,(R u126 Z2365 126),Z3757,Z999⟩⟩,⟨⟨(R u71 Z365 71),(R u57 (R u26 Z1244 26) 57),(R u60 (R u50 Z2662 50) 60),(R u71 Z365 71)⟩,⟨(R u10 Z658 10),(R u95 Z1637 95),Z2886,(R u10 Z658 10)⟩,⟨(R u65 Z840 65),(R Z2034 u39 39),Z3352,(R u65 Z840 65)⟩,⟨(R Z1070 u69 69),Z2409,(R (R Z3971 u42 42) u106 106),(R Z1070 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1091,Z2420,Z3984⟩,⟨(R u71 Z370 71),(R u57 Z1254 57),(R u60 Z2667 60),(R u71 Z370 71)⟩,⟨(R (R Z701 u74 74) u94 94),(R u50 Z1724 50),Z2907,(R (R Z701 u74 74) u94 94)⟩,⟨(R u26 Z866 26),Z2055,Z3385,(R u26 Z866 26)⟩⟩,⟨⟨Z157,(R u71 Z1161 71),Z2482,Z4042⟩,⟨Z493,(R (R Z1443 u90 90) u124 124),Z2753,Z493⟩,⟨(R u95 (R u71 Z745 71) 95),Z1819,(R u60 (R u57 Z3002 57) 60),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z2218 u105 105),Z3551,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R Z269 u5 5),Z1197,Z2613,(R (R Z4133 u42 42) u106 106)⟩,⟨(R Z544 u67 67),(R Z1524 u62 62),(R Z2802 u114 114),(R Z544 u67 67)⟩,⟨Z777,(R u101 Z1891 101),(R (R Z3232 u64 64) u191 191),Z777⟩,⟨Z950,(R Z2299 u173 173),Z3689,Z950⟩⟩,⟨⟨(R u7 Z338 7),Z1220,(R u50 Z2651 50),(R u7 Z338 7)⟩,⟨(R Z621 u5 5),(R u95 Z1598 95),Z2841,(R Z621 u5 5)⟩,⟨Z801,(R u101 Z1938 101),(R Z3315 u124 124),Z801⟩,⟨Z1017,(R Z2377 u106 106),Z3824,Z1017⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1118,(R Z2433 u103 103),Z3998⟩,⟨(R u10 (R u1 Z396 1) 10),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2692,(R u10 (R u1 Z396 1) 10)⟩,⟨(R u7 Z707 7),(R (R (R Z1759 u97 97) u106 106) u114 114),(R u57 Z2919 57),(R u7 Z707 7)⟩,⟨(R u50 (R u26 Z873 26) 50),(R Z2060 u103 103),Z3412,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1171 71),Z2487,Z4057⟩,⟨Z509,(R (R Z1470 u31 31) u157 157),(R u50 Z2765 50),Z509⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z1843 u44 44) u164 164),(R u57 Z3012 57),(R u95 (R u71 Z751 71) 95)⟩,⟨Z921,Z2256,Z3632,Z921⟩⟩,⟨⟨Z290,Z1201,(R Z2619 u179 179),Z4140⟩,⟨(R u10 Z557 10),(R u95 Z1583 95),Z2813,(R u10 Z557 10)⟩,⟨Z785,Z1905,(R (R (R Z3236 u31 31) u64 64) u191 191),Z785⟩,⟨(R Z966 u67 67),(R (R Z2325 u105 105) u125 125),Z3743,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),Z1224,(R u60 Z2655 60),(R u7 Z342 7)⟩,⟨Z631,(R u95 Z1605 95),Z2862,Z631⟩,⟨Z809,Z2025,Z3321,Z809⟩,⟨(R Z1046 u5 5),Z2386,Z3868,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1126 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4008 u42 42) u106 106)⟩,⟨(R u65 Z424 65),(R u95 Z1372 95),(R (R Z2699 u114 114) u124 124),(R u65 Z424 65)⟩,⟨(R u7 Z720 7),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2924 57),(R u7 Z720 7)⟩,⟨(R u50 (R u26 Z879 26) 50),(R (R Z2086 u33 33) u42 42),Z3469,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨Z181,Z1183,(R u57 Z2499 57),(R (R Z4070 u42 42) u106 106)⟩,⟨Z522,(R u26 Z1501 26),(R Z2777 u62 62),Z522⟩,⟨Z765,Z1865,(R u57 Z3116 57),Z765⟩,⟨Z932,(R (R Z2272 u106 106) u124 124),Z3644,Z932⟩⟩,⟨⟨(R Z298 u69 69),Z1206,(R Z2643 u113 113),Z4148⟩,⟨(R Z593 u74 74),(R u95 Z1588 95),(R Z2829 u39 39),(R Z593 u74 74)⟩,⟨Z791,(R u37 Z1910 37),(R u126 Z3293 126),Z791⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2355 u42 42) u62 62),Z3752,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z362 71),Z1228,(R u50 Z2659 50),(R u71 Z362 71)⟩,⟨(R Z649 u69 69),(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z2882 u184 184),(R Z649 u69 69)⟩,⟨(R u1 Z825 1),Z2030,Z3327,(R u1 Z825 1)⟩,⟨Z1056,Z2398,Z3964,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u7 Z1135 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4013⟩,⟨(R u26 (R u10 Z452 10) 26),Z1425,(R u37 Z2714 37),(R u26 (R u10 Z452 10) 26)⟩,⟨(R u71 Z736 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2928 57),(R u71 Z736 71)⟩,⟨(R u50 (R u26 Z884 26) 50),(R (R Z2195 u44 44) u171 171),Z3519,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z186,Z1191,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4078⟩,⟨Z531,(R u26 Z1511 26),(R u126 Z2793 126),Z531⟩,⟨Z773,Z1869,(R u126 (R u122 Z3201 122) 126),Z773⟩,⟨(R Z943 u3 3),(R u37 Z2281 37),Z3663,(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z321 71),Z1213,Z2647,Z4164⟩,⟨Z597,(R u95 Z1592 95),Z2834,Z597⟩,⟨Z797,(R u101 Z1933 101),(R u126 Z3304 126),Z797⟩,⟨Z1001,(R u126 Z2369 126),Z3810,Z1001⟩⟩,⟨⟨(R u71 Z366 71),(R u57 (R u26 Z1245 26) 57),(R u50 Z2663 50),(R u71 Z366 71)⟩,⟨(R u10 Z664 10),(R u95 Z1638 95),Z2888,(R u10 Z664 10)⟩,⟨(R u65 Z843 65),Z2049,Z3353,(R u65 Z843 65)⟩,⟨(R Z1072 u69 69),Z2411,Z3972,(R Z1072 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
