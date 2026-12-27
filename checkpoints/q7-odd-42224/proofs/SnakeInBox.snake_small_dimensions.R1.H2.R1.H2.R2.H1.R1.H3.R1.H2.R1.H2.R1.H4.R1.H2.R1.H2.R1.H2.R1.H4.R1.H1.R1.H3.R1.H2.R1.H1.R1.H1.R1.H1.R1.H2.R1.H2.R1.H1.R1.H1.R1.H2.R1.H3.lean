import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2259824 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6107603027) (lf 3440993) (lf 9518817198302440767492)) (node (lf 1253401) (lf 8265145767599913156766) (lf 14227767303) (lf 1253401)) (node (lf 1053937981860438178) (lf 8523849851) (lf 12885450816) (lf 1053937981860438178)) (node (lf 106115691405487) (lf 3522845) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 1122313) (lf 1761493) (lf 3441003) (lf 1122313)) (node (lf 6375612447) (lf 195720318058532) (lf 10201096216) (lf 6375612447)) (node (lf 16040452267) (lf 16980476092) (lf 917571) (lf 16040452267)) (node (lf 106115489988768) (lf 3391803) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 3288604689) (lf 68725987057755) (lf 3449251) (lf 3288604689)) (node (lf 53328528744465) (lf 7315742765) (lf 10469629980) (lf 53328528744465)) (node (lf 417827) (lf 3326211) (lf 15033172047) (lf 417827)) (node (lf 1477220814650114056) (lf 3424585) (lf 1477220814650114056) (lf 1477220814650114056))) (node (node (lf 46731190509573) (lf 139103322218653) (lf 3539327) (lf 46731190509573)) (node (lf 1351717) (lf 69826572574823) (lf 11543560236) (lf 1351717)) (node (lf 104466222637210) (lf 3326223) (lf 14362132566) (lf 104466222637210)) (node (lf 778319) (lf 3490133) (lf 778319) (lf 778319)))) (node (node (node (lf 4630683653) (lf 1744981) (lf 3375461) (lf 4630683653)) (node (lf 1261021641035644936) (lf 1585320401457348688) (lf 15033491552) (lf 1261021641035644936)) (node (lf 24741897609229) (lf 8523833451) (lf 116561118134336) (lf 24741897609229)) (node (lf 140200686117023) (lf 3178789) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 24740957888517) (lf 1745049) (lf 3408241) (lf 24740957888517)) (node (lf 12819112095) (lf 196819494158374) (lf 116558433779736) (lf 12819112095)) (node (lf 62125695688749) (lf 210015244730478) (lf 1695816) (lf 62125695688749)) (node (lf 46734412161093) (lf 3408193) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 1543675923) (lf 68725987057749) (lf 3391869) (lf 1543675923)) (node (lf 106113677910173) (lf 7584194605) (lf 123155772080156) (lf 106113677910173)) (node (lf 1540260) (lf 3482023) (lf 1695856) (lf 1540260)) (node (lf 1794253) (lf 3195211) (lf 1794253) (lf 1794253))) (node (node (lf 14295441557) (lf 1826911) (lf 10470088732) (lf 14295441557)) (node (lf 1351843) (lf 69826438291503) (lf 105565599039546) (lf 1351843)) (node (lf 12685107373) (lf 3211543) (lf 15033221216) (lf 12685107373)) (node (lf 1958095) (lf 3424599) (lf 1958095) (lf 1958095)))) (node (node (node (lf 73735) (lf 1531274456545656852) (lf 3506533) (lf 73735)) (node (lf 32437539397651) (lf 15101321377) (lf 16912449543) (lf 32437539397651)) (node (lf 8707709976289488486564) (lf 8255135803) (lf 12885819456) (lf 8707709976289488486564)) (node (lf 21475369008) (lf 3522861) (lf 21475369008) (lf 21475369008))) (node (node (lf 1187975) (lf 6241869907) (lf 3506545) (lf 1187975)) (node (lf 35736342749209) (lf 16040960235) (lf 10201464856) (lf 35736342749209)) (node (lf 62125695672337) (lf 17114710206) (lf 835656) (lf 62125695672337)) (node (lf 5704884293) (lf 3522881) (lf 5704884293) (lf 5704884293))) (node (node (lf 82814444134824463330082835) (lf 68725987057693) (lf 3506557) (lf 82814444134824463330082835)) (node (lf 123708011454621) (lf 7315497005) (lf 139648446742556) (lf 123708011454621)) (node (lf 3422871575) (lf 3383707) (lf 17047347326) (lf 3422871575)) (node (lf 5436448837) (lf 3457357) (lf 5436448837) (lf 5436448837))) (node (node (lf 47830433718291) (lf 53332690001951) (lf 12885426183) (lf 47830433718291)) (node (lf 6912532515) (lf 1657386792662171728) (lf 13893058618) (lf 6912532515)) (node (lf 12953559213) (lf 3424537) (lf 917606) (lf 12953559213)) (node (lf 62128917192777) (lf 3211615) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1122439) (lf 1540282755446358038) (lf 3424615) (lf 1122439)) (node (lf 18143888187405) (lf 23891640356) (lf 85772107743256) (lf 18143888187405)) (node (lf 3154468903) (lf 208915598884956) (lf 1695811) (lf 3154468903)) (node (lf 175926222913568) (lf 3473719) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1695903) (lf 6107586587) (lf 3424627) (lf 1695903)) (node (lf 53328528777241) (lf 7584194667) (lf 102265050841116) (lf 53328528777241)) (node (lf 12953460909) (lf 3227907) (lf 14227767375) (lf 12953460909)) (node (lf 98530627489893313900199942) (lf 3227975) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 46731190509587) (lf 139103322218715) (lf 3408255) (lf 46731190509587)) (node (lf 2886000675) (lf 1957999) (lf 13892943916) (lf 2886000675)) (node (lf 20804059158) (lf 3162383) (lf 14227996756) (lf 20804059158)) (node (lf 15906611405) (lf 3375445) (lf 15906611405) (lf 15906611405))) (node (node (lf 5838659603) (lf 105785658223678075989245982) (lf 1105992) (lf 5838659603)) (node (lf 58827026571307) (lf 1007699) (lf 12483084346) (lf 58827026571307)) (node (lf 139101174472861) (lf 3244315) (lf 17046683760) (lf 139101174472861)) (node (lf 101553310987325458780586000) (lf 3318163) (lf 101553310987325458780586000) (lf 101553310987325458780586000))))) (node (node (node (node (lf 1335431) (lf 5704933395) (lf 3490145) (lf 1335431)) (node (lf 18143619768341) (lf 9371954918371161129118) (lf 14228185172) (lf 18143619768341)) (node (lf 1417261) (lf 8389615723) (lf 12885491776) (lf 1417261)) (node (lf 106115691405471) (lf 3440927) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 40133852209157) (lf 1843415) (lf 3457387) (lf 40133852209157)) (node (lf 6375596055) (lf 61029808136231) (lf 10201137176) (lf 6375596055)) (node (lf 16040583343) (lf 16980345020) (lf 16912449603) (lf 16040583343)) (node (lf 565315) (lf 3522875) (lf 565315) (lf 565315))) (node (node (lf 5436219409) (lf 53332555816989) (lf 3187075) (lf 5436219409)) (node (lf 53330676293657) (lf 68726792478765) (lf 13892812828) (lf 53330676293657)) (node (lf 417811) (lf 3350935) (lf 15034081376) (lf 417811)) (node (lf 1477224663142154248) (lf 3457353) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 10182728842672787832836) (lf 139103053717709) (lf 10200743943) (lf 10182728842672787832836)) (node (lf 3020202019) (lf 62129856897071) (lf 11543642156) (lf 3020202019)) (node (lf 103366643761306) (lf 3522835) (lf 14362214486) (lf 103366643761306)) (node (lf 909391) (lf 3539285) (lf 909391) (lf 909391)))) (node (node (node (lf 4630814725) (lf 1531274456545771588) (lf 3391845) (lf 4630814725)) (node (lf 1261025489527685128) (lf 1585320401457348640) (lf 1106022) (lf 1261025489527685128)) (node (lf 59926403915789) (lf 8523833435) (lf 117660629778496) (lf 59926403915789)) (node (lf 1144019321196232862) (lf 3309861) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 42334217805837) (lf 1843353) (lf 3441009) (lf 42334217805837)) (node (lf 14966595743) (lf 7315742763) (lf 117657945423896) (lf 14966595743)) (node (lf 62126769446959) (lf 210015244730462) (lf 14227767368) (lf 62126769446959)) (node (lf 5167980613) (lf 3440961) (lf 5167980613) (lf 5167980613))) (node (node (lf 1812127763) (lf 53332555767837) (lf 3416479) (lf 1812127763)) (node (lf 123708011454623) (lf 68727060930605) (lf 10469818396) (lf 123708011454623)) (node (lf 1540244) (lf 3514795) (lf 16912449615) (lf 1540244)) (node (lf 1925325) (lf 3244363) (lf 1925325) (lf 1925325))) (node (node (lf 14295474325) (lf 53332690034775) (lf 11543830572) (lf 14295474325)) (node (lf 11611185315) (lf 131407344681134) (lf 12482797626) (lf 11611185315)) (node (lf 12685107357) (lf 3277079) (lf 15033303136) (lf 12685107357)) (node (lf 53331750395977) (lf 3473751) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 188423) (lf 14832803989) (lf 3539301) (lf 188423)) (node (lf 50031738724379) (lf 1925283) (lf 16912539772) (lf 50031738724379)) (node (lf 8707709976289488437388) (lf 2072701) (lf 138551351017536) (lf 8707709976289488437388)) (node (lf 21475368992) (lf 3359031) (lf 21475368992) (lf 21475368992))) (node (node (lf 1302673) (lf 6241869851) (lf 3539313) (lf 1302673)) (node (lf 53328528793625) (lf 1941739) (lf 138548666662936) (lf 53328528793625)) (node (lf 62126769446929) (lf 17114579134) (lf 917576) (lf 62126769446929)) (node (lf 5704818693) (lf 3547567) (lf 5704818693) (lf 5704818693))) (node (node (lf 1220629) (lf 68725718556749) (lf 3539325) (lf 1220629)) (node (lf 106113677861009) (lf 68726792233005) (lf 102266124582956) (lf 106113677861009)) (node (lf 20804157478) (lf 3178761) (lf 117661971955796) (lf 20804157478)) (node (lf 6241787981) (lf 3178833) (lf 6241787981) (lf 6241787981))) (node (node (lf 2080579607) (lf 69825498701855) (lf 12886007872) (lf 2080579607)) (node (lf 6912598055) (lf 1657386792662171696) (lf 116560715481146) (lf 6912598055)) (node (lf 12953559197) (lf 3473689) (lf 16912449638) (lf 12953559197)) (node (lf 53331750363153) (lf 3244383) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 1237127) (lf 1540278906820018198) (lf 3457383) (lf 1237127)) (node (lf 10478164982626875818004) (lf 195720318058532) (lf 94568200896536) (lf 10478164982626875818004)) (node (lf 7449468967) (lf 1711436586065690716) (lf 14227767363) (lf 7449468967)) (node (lf 106115624304816) (lf 3506487) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 927837191354318982) (lf 14967087323) (lf 3506547) (lf 927837191354318982)) (node (lf 35736342732817) (lf 68727060930667) (lf 105563585773596) (lf 35736342732817)) (node (lf 106114751766673) (lf 3252619) (lf 14228774996) (lf 106114751766673)) (node (lf 44535120453701) (lf 3342663) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 15944596496389) (lf 139103053766869) (lf 3441023) (lf 15944596496389)) (node (lf 10699336765825203077155) (lf 62129856929895) (lf 116559775957036) (lf 10699336765825203077155)) (node (lf 1414197357163462698) (lf 3211535) (lf 138552693194836) (lf 1414197357163462698)) (node (lf 1695823) (lf 3391829) (lf 1695823) (lf 1695823))) (node (node (lf 5838725143) (lf 140202833862871) (lf 1695751) (lf 5838725143)) (node (lf 32438613270563) (lf 1007667) (lf 12483166266) (lf 32438613270563)) (node (lf 12684992669) (lf 3277083) (lf 139654889193596) (lf 12684992669)) (node (lf 101553901283135817486237712) (lf 3342687) (lf 101553901283135817486237712) (lf 101553901283135817486237712))))) (node (node (node (node (lf 1327238) (lf 6107619411) (lf 3514795) (lf 1327238)) (node (lf 13745439023113) (lf 1843297) (lf 14362402902) (lf 13745439023113)) (node (lf 26941055131685) (lf 8389615707) (lf 12885549120) (lf 26941055131685)) (node (lf 140200686117051) (lf 3178785) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 40133852274697) (lf 1761433) (lf 3285391) (lf 40133852274697)) (node (lf 10551960966121102983190) (lf 196819964190790) (lf 10201194520) (lf 10551960966121102983190)) (node (lf 1450033) (lf 2089087) (lf 17046683715) (lf 1450033)) (node (lf 581699) (lf 3350935) (lf 581699) (lf 581699))) (node (node (lf 10805715085) (lf 68725718605909) (lf 3219847) (lf 10805715085)) (node (lf 53330676293649) (lf 8389533805) (lf 116558702215196) (lf 53330676293649)) (node (lf 3959840787) (lf 3416479) (lf 1695846) (lf 3959840787)) (node (lf 1477224663142137864) (lf 3490121) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 10182981046450943836164) (lf 139103053717661) (lf 10201653272) (lf 10182981046450943836164)) (node (lf 3020201989) (lf 69826572574767) (lf 138550008840236) (lf 3020201989)) (node (lf 12953559227) (lf 3195157) (lf 138552827412566) (lf 12953559227)) (node (lf 1695943) (lf 3359063) (lf 1695943) (lf 1695943)))) (node (node (node (lf 78582687194285503361908741) (lf 1531274456545771540) (lf 3424613) (lf 78582687194285503361908741)) (node (lf 1261025489527668744) (lf 1585320401457250336) (lf 917511) (lf 1261025489527668744)) (node (lf 11068532859376786243596) (lf 8523833403) (lf 123158187999296) (lf 11068532859376786243596)) (node (lf 1581121) (lf 3227943) (lf 1581121) (lf 1581121))) (node (node (lf 9887797121270329483268) (lf 123159665344664) (lf 3457393) (lf 9887797121270329483268)) (node (lf 14966841503) (lf 7449960491) (lf 123155503644696) (lf 14966841503)) (node (lf 35737416605713) (lf 210015244632158) (lf 14362001480) (lf 35737416605713)) (node (lf 5704851525) (lf 3473729) (lf 5704851525) (lf 5704851525))) (node (node (lf 5570224147) (lf 68725987057741) (lf 3441021) (lf 5570224147)) (node (lf 106113677893785) (lf 8389501005) (lf 10469900316) (lf 106113677893785)) (node (lf 1343636) (lf 3522821) (lf 16913129596) (lf 1343636)) (node (lf 1925339) (lf 3260747) (lf 1925339) (lf 1925339))) (node (node (lf 116558702772373) (lf 69825498701915) (lf 12482723847) (lf 116558702772373)) (node (lf 1417381) (lf 62129856946257) (lf 12482838586) (lf 1417381)) (node (lf 16980091067) (lf 3375385) (lf 138553498501216) (lf 16980091067)) (node (lf 62127843418185) (lf 3490135) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 319495) (lf 1761367) (lf 3359079) (lf 319495)) (node (lf 10404368998033204142098) (lf 1917090) (lf 17046683655) (lf 10404368998033204142098)) (node (lf 3288719399) (lf 1711436586065690716) (lf 139650862661696) (lf 3288719399)) (node (lf 175926222913568) (lf 3408183) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1302663) (lf 6376087635) (lf 3359091) (lf 1302663)) (node (lf 53330676293663) (lf 16040943787) (lf 139648178307096) (lf 53330676293663)) (node (lf 106114751783085) (lf 3162371) (lf 16912449608) (lf 106114751783085)) (node (lf 97926090784102505085681668) (lf 3178821) (lf 97926090784102505085681668) (lf 97926090784102505085681668))) (node (node (lf 15944596496403) (lf 51132995575837) (lf 3359103) (lf 15944596496403)) (node (lf 123708011454609) (lf 139104127639725) (lf 105564659515436) (lf 123708011454609)) (node (lf 20804157462) (lf 3211529) (lf 123159530176596) (lf 20804157462)) (node (lf 7315497029) (lf 3211601) (lf 7315497029) (lf 7315497029))) (node (node (lf 47830836387863) (lf 105784551419033653416149022) (lf 1105987) (lf 47830836387863)) (node (lf 10847144907794593103878) (lf 1657386792661942320) (lf 117660227125306) (lf 10847144907794593103878)) (node (lf 16980123837) (lf 3490073) (lf 17046683750) (lf 16980123837)) (node (lf 62127843385361) (lf 3277151) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 1368199) (lf 1540282755446259734) (lf 3506535) (lf 1368199)) (node (lf 10478164982626875768844) (lf 23891312676) (lf 102264782405656) (lf 10478164982626875768844)) (node (lf 16040468655) (lf 208915598770268) (lf 14362001475) (lf 16040468655)) (node (lf 106115624304800) (lf 3522871) (lf 106115624304800) (lf 106115624304800))) (node (node (lf 3288473609) (lf 1810525) (lf 3539315) (lf 3288473609)) (node (lf 53330676293661) (lf 62129722712109) (lf 10469531676) (lf 53330676293661)) (node (lf 12953460881) (lf 3285391) (lf 14362001487) (lf 12953460881)) (node (lf 44535120437257) (lf 3375433) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 46731190542357) (lf 139103322218709) (lf 3473791) (lf 46731190542357)) (node (lf 11476967587) (lf 69826572574827) (lf 117659287601196) (lf 11476967587)) (node (lf 1414197357163462682) (lf 3244303) (lf 139652204838996) (lf 1414197357163462682)) (node (lf 663631) (lf 3424597) (lf 663631) (lf 663631))) (node (node (lf 84023517438318590189256710) (lf 140202833862815) (lf 1105999) (lf 84023517438318590189256710)) (node (lf 58827831877675) (lf 679987) (lf 138550948364346) (lf 58827831877675)) (node (lf 16980091053) (lf 3326235) (lf 16980091053) (lf 16980091053)) (node (lf 101553901350691461298487312) (lf 3375457) (lf 101553901350691461298487312) (lf 101553901350691461298487312))))) (node (node (node (node (lf 872488965) (lf 5839151123) (lf 3539297) (lf 872488965)) (node (lf 1261025489527685140) (lf 53332690051105) (lf 15033171975) (lf 1261025489527685140)) (node (lf 59926672416811) (lf 8389615675) (lf 13893107776) (lf 59926672416811)) (node (lf 140200686117039) (lf 3391779) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 9740205138888510980100) (lf 1843413) (lf 3375473) (lf 9740205138888510980100)) (node (lf 10805829787) (lf 196819964190758) (lf 13892780056) (lf 10805829787)) (node (lf 35737416622125) (lf 1720444884832075870) (lf 647240) (lf 35737416622125)) (node (lf 680003) (lf 3375425) (lf 680003) (lf 680003))) (node (node (lf 11879587985) (lf 53332555767885) (lf 3375485) (lf 11879587985)) (node (lf 87046200935750735069642768) (lf 7584194637) (lf 117658213859356) (lf 87046200935750735069642768)) (node (lf 12617810068) (lf 3449251) (lf 917583) (lf 12617810068)) (node (lf 12175328519692063703106) (lf 3539273) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 10537345173) (lf 8265136760400524181660) (lf 10469212167) (lf 10537345173)) (node (lf 1315075282931302404) (lf 69826438324271) (lf 139649520484396) (lf 1315075282931302404)) (node (lf 139101174472891) (lf 3227925) (lf 139652339056726) (lf 139101174472891)) (node (lf 1827023) (lf 3408215) (lf 1827023) (lf 1827023)))) (node (node (node (lf 1105927) (lf 1531270608053633044) (lf 3457381) (lf 1105927)) (node (lf 32437673631771) (lf 1585320401323032608) (lf 1106032) (lf 32437673631771)) (node (lf 97318390292645) (lf 8255266875) (lf 12885737536) (lf 97318390292645)) (node (lf 175926222913568) (lf 3309863) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 9961593105864873607174) (lf 6376104027) (lf 3482023) (lf 9961593105864873607174)) (node (lf 53328528793629) (lf 13355992209000642732074) (lf 10201382936) (lf 53328528793629)) (node (lf 62126769446957) (lf 17114710238) (lf 15033172040) (lf 62126769446957)) (node (lf 4899512325) (lf 3506497) (lf 4899512325) (lf 4899512325))) (node (node (lf 5570256915) (lf 53332555702301) (lf 3473789) (lf 5570256915)) (node (lf 106113677893777) (lf 8389500973) (lf 138548935098396) (lf 106113677893777)) (node (lf 12617810068) (lf 3547567) (lf 17046683727) (lf 12617810068)) (node (lf 128657491869900) (lf 3342667) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 1677910035) (lf 69825498701911) (lf 12483354682) (lf 1677910035)) (node (lf 1368103) (lf 62129722499121) (lf 12482895930) (lf 1368103)) (node (lf 139100906021021) (lf 3408153) (lf 139653010145376) (lf 139100906021021)) (node (lf 62128917192781) (lf 3539287) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 581639) (lf 1540282755446358086) (lf 3408231) (lf 581639)) (node (lf 1286173) (lf 23891640388) (lf 17046757502) (lf 1286173)) (node (lf 7449485359) (lf 208915598884972) (lf 589891) (lf 7449485359)) (node (lf 175926222913568) (lf 3424567) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1433735) (lf 6376087579) (lf 3391859) (lf 1433735)) (node (lf 35736342732825) (lf 1941613) (lf 94568469331996) (lf 35736342732825)) (node (lf 12953460911) (lf 3195139) (lf 17046683720) (lf 12953460911)) (node (lf 56630687899719) (lf 3227973) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 46730922074131) (lf 68725718556701) (lf 3383707) (lf 46730922074131)) (node (lf 2885984291) (lf 130307833036972) (lf 11543314476) (lf 2885984291)) (node (lf 170427658059798) (lf 3195149) (lf 14227914836) (lf 170427658059798)) (node (lf 100344827939109294114897932) (lf 3244369) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 5838675991) (lf 105785658228184424664121374) (lf 589831) (lf 5838675991)) (node (lf 96768164659336) (lf 1657386792527724592) (lf 123157785346106) (lf 96768164659336)) (node (lf 139101174472877) (lf 3522841) (lf 16912449648) (lf 139101174472877)) (node (lf 62128917192721) (lf 3293535) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1630343) (lf 122060220711062) (lf 3359083) (lf 1630343)) (node (lf 1302559) (lf 195720318058532) (lf 105563317338136) (lf 1302559)) (node (lf 12819226795) (lf 16980476124) (lf 15033172035) (lf 12819226795)) (node (lf 106115624206496) (lf 3359035) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 5435957257) (lf 53332555817045) (lf 3252619) (lf 5435957257)) (node (lf 35736342700049) (lf 8389501035) (lf 10469572636) (lf 35736342700049)) (node (lf 483379) (lf 3293443) (lf 14362992726) (lf 483379)) (node (lf 1477224663142154308) (lf 3408201) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 46730922074117) (lf 139103322218701) (lf 3506559) (lf 46730922074117)) (node (lf 1351843) (lf 62129856929839) (lf 123156845821996) (lf 1351843)) (node (lf 104466222637226) (lf 3260687) (lf 123159664394326) (lf 104466222637226)) (node (lf 647239) (lf 3473749) (lf 647239) (lf 647239))) (node (node (lf 86871620378758) (lf 140202699612375) (lf 1695879) (lf 86871620378758)) (node (lf 102815948431523) (lf 203417839091762) (lf 139650460008506) (lf 102815948431523)) (node (lf 16980091037) (lf 3391773) (lf 16980091037) (lf 16980091037)) (node (lf 5839167571) (lf 3408225) (lf 5839167571) (lf 5839167571))))))
set_option maxRecDepth 524288 in
private def p2259824 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1322341c40308611a0618681608cff0c3432a4661847e091c0e3463f8c7e065232ac2e1065110ae1e0842a8c7706b414e459382e6052a249c26d04e61742244c6190975120e164863a88ff10dc234c0eb02910dce1c1837288af1774216444b86e60e0c0e0444586e21982221c12f05ed1106186832a887f0a3c0f884b0887b147c2a084870b2510ee1a183fa87db0fb41fc8592814f00d405344398912001221bc493000910be2328004885b120c0024423890a0012210c4690009107e24b8004883711e4002440588fe073a1fcc47d00090fde007800487db11d400243a588fe001200bc1df034a005a1bec3a506f900061fc800087730fe41fb438d887e0e321b3c43f06cd0ece21f83b8830711140c14337888a0cda1b2c44506c90d5e2228356805f110c017405187660142006c3b300190e461d9839086bb11041ae43c188820f021acc44b06b1036e22580da8743112c1d043d1880a0fb21e2c40507890d36217834c83af10bc0eb43c3885e10b21c3c42f08350e0e21783c286a7115c1a942ff88760bfa1b1c43d05fd0d7621c82fe86b310dc17f42af88420aba1a9c41f055d0d3621182ae83af0f440eb40db870e036a052c383014901461b18050805f0d64017433f86ba00ba006c34d0019000619f800085d7004c32a40a78072029a13cc01106a503d600a80f483f707740fd427783c209e213ac1e104e906e60f08276836b068c0da40278022009a00bc017037107e60ee81f883fb07740fe407d802601f208ec1e90239011e0f3804680ff006c03f428383d20baa140c1e7050504860f3828082030484080467d8cae0c621afc35f005d0cde19b80008cf70e84225845887470ecc1d1439f88ae0e7a2d7c4570b5d19e611d83328c9b193418c441588ae1054152415f830a057a1c2c02f06b2110c1c2442586020c621afc42506bd19de0ff820c8ceb122c00245f9827a17e2339c3190ce30be4105466f83fe086a15ac1f105ed040615a81008cdb0c04195433588860cd400043b7887e0eda2f9c1bf042e0f941de44498be61122335c139033519a618383cf84a20c620e3c3cf038d199e323859b8b36064a332c1f30385198e32d861f06311986200828e8cbf0bec18d840f053119760ff81ad041e17ec14b465b8492083232cc13f031e166c323465785f2083232ac07300de164a329c1ad052d19460bd81488c9f0c6c326c61f0419192e16285788c930c5c2e182f68c8f01dc0aa4645836e0aa209ac13b026a00ea321c3170bfb0a5c207c5fd081d0dde162831686e311041b8434f869e0dda1adc35b005d19060db82a48b0b01ac0a5435186a201dc2c2463f8b960a3a31ec1f1051d0f2e1e581c68bd702dc0c943db8bd60f321b7c36f07b518ee0d682a08c73092c1e64637835a17c21e6c1ad04210cf60e3833d07990dd620283748b2f165c1b84635825e0b2c319c3070c630c5c317c5a303210f9622b83e4815705940a440478156011c01d462d8b32111a08ec047023a00ea315c15502a601e407980f10b2518a60fb82f68c4f0c0418b462583fe0862311c1c1007e06fa310c30d02b5187e22683dd88820f72308c2fb06310f2617082f083070f240e34181856e0c7a0b1c18103050586137832a814f029c0b081630152184230ec067029505be0b783228c37098430cc17f064516e623285b882f309940bc83228c2f16ec2234615830e062401d461384920a3a2e9c5d3082903fe07f81108c23047c01d460f82fa1836075814e8bbb03ac2ee437f88960dfa305c2b7047a0c7a304c0ed0bb9181e1808605859e0c5a2cfc59f0551180e12b8601860e0c622ffc2f90631177e07685de8bfb10bc2274183830600ea2fdc40f085e0f7a1c0c34f070117e609b803a8817112c20545f781d205221a2c40b068a10a417b45f5827e054a2f9c34507fe0a3a2f8c1ff041d17be0bb83208bdb123c002458388e6160a2f5c28f0b8b17141ed45e9827203b407b45e781da05322f2c4e30272144219dc33b08150d261a4840f0539178e23580048bc304e407b45df82e205222eec17d0291176e241853b007517662398004881b1104206446f88de00121a3c17506450a7e1a3840d053d175e2dd83fc8bab084c19145d388ae109a1c9c39308ae0db22e8c02f038e0d6c22283c88b9f168c0cc45cd8516172e1d78403880a100a2e4c28b0b8f11242e2c44b07fd170e2d084288b8316ec21345b3832e11562d984548833110420c45bf82ea052a1cec34f073916f612580bd051516ee22b84548b73160c0a445b78832110422d45b588b60e5e220839687d311041f445b388ae0e9a1b7c44b06dd10d617f8319086a115c22345b184ae0c622d7c43505fd16b609f815486a700bc013835908860d4a1b0c06b029d0d0e017834306c116ae029814a8b53089429643e18186064a1a5c34b07c1169e2d181928b4b030c0c983190b470ea42d0c44b0891167e204859d88ae10522cdc3a70b33115c1c9459788820eaa2cac09d013600a4048808f0b2700040178337088a0d6a19dc3450752063a19cc00106760ce22c8c42f081d0ec61a783b08b1f096c13181ce8b1b112c1ed458b8002071c19c843f0795162612e831e8b0f05d4190434180020d0c1a04585872605522c1c0e90009160627684f3035a082a2bfc077043515f607982e3054d090e121826b0515) (ReplayFast.packedGroup 6 0x4de27a8223026d01963758065011216040c084fd08da13bc0618143028213ec09784d301da194425c871b04a213b432f80230711050e2c080c30b36050c0c084fd0b02030c0c98647075213d42ff8596828716040a18088849b0c0c161831680cb02242c0818109fa1c5c1d383a90b32168421584f700ca13cc12485ff0c22050e042815480cb060427e842b09ee16040618717075e100c1d58371075216841d38599011213ac2778209044213d427680770046021c27d80c3057607c437f828f04d6094412683cb06ce191c0a180648e2f160435986eb885613da2cbc22109e50226044842b8e361baa044c08909ee04dc27a871b09f213ec27681b703e2070c21582f6826f13dc110859709e5011e09e81370c2a06740238332850f1c6c32984ec8113022427a8287044613dc2cbc18109fa165c276440f881e189a2ffc5a10b1a09242ff865a8b2f1c8427d4089850e04942c080770b2e13a42c980890b2607fc0c084fd0cee196c12b84f70972034438b45938b2616022cbc4fb0b0201dc09784d301da194425c80b70b2d0a1e2798287044e13da1e3c4470c4d0a1e110858109ea01dc0c084fd09da13ec38d84f903e206dc38483bd078e0efc1f2834f0b420874045828706391cce336845507c11c5e0b981a086a30d442c046d9873a191a2c9c05300ba164a0abc077036e1c5c10d82fd02ae1b6415447178e2e0faa398c2c5052d1cbe061824905151cb617e821a8897112c04545d78656175c145472b80ee06dc337433780ae017c19b4729858a194a393c2fb062d170632a82e10b811c9632a82e1058a17022c0c58109d90906120831c8e4716ec32a45818b021272344c2970d1206fa390c2c5035a0924383c5fd0639160627d82290e0e13cc2c0871f8bf6194a38ec0ed0ca11c6e0c084fd058a13ea2c0c18109fa0894115822909ea13dc2c084f28e3316341054717870e0aa238ac27104d61742389c38707bd1b3613486cc8be317ec2f8458184921602222c44501191c461c187088e1f0b2c18e45f1830213f42f8821109ea092411184f68b27164c25c42bb85760c0c18b42e585ca0b742e8466383fe092433145c98b920c622cbc1930b2e022a1e4c1f10791163e2c783fe8e1b103c329470b8602190a384c1b703851c1e0c082c509f9190617086408e0b169c31343898b9e0c74099812b08a6039c1d883890dc200ba381c06902991c0617085c28dcf1b9c10e46ff83e20a3237ec2e105491bee2e5828c8df31714105430b86120c2a37bc1ff042d1bd60df82a50b3a0ef2372c12b032d0c2e18585d08b13049407b42a182fa0c8210cc3e1074e0f942dd821905f205820c0c4fb054213a40c0812f0c12134a0c0c58909ee13b40f88181093a1bd437282b705ee10a4114840b0ca613ca37ac2f5084e167427c82250c8213d2372c4f90b120b6417084ff065e0cc418f80ad0476089409041818b1213dc27681f1054213a40618199075e100c147823d0302162427b82a109d213b40f880c305ee0a8437284e885e70b2417941d983b20c8a379c4290de3102c329458f8b1a0832150c4f90de213d40ba82a106420adc27d858909ee13b40f881b70de613fc191825b0b1e0ac4197833103120482379c2e10792174e2e982a488b708f41914327854a107420c83d108b6085c17c83268de30884150c4f309da1bc40ba8149068e038411e8321056e0a82378c1750b551bbe2c683e68dd7088c27a822709e61bac27c46ed8bf6082a2c4c4f90b12089c279822309ea0adc375c4ed036e07fc0d6865d052e102420883e5078a086c0e08085045612722c4c6eb0b1213ca375c22b093a0c7c276822309ea098425c805d09f20bb427d458183fe08242c04683849607c405e86828b1f13c42c746e98172021a373c3d108391a0e147868305ed1b9636e81988d9b1b3419746e387620f821aec35d08991b8605a81928dbf065417b86dd87860eb21e6c59902a50a860d683cd0bf60a821edc05d07b615dc29a857305da088c2b242ed835a06dc32e85f107b20f7c2ce8383054a0bb40df46db81da05a40a443b3802e0ecc1e543db8ada092c05c805d0aee0f6c29a46d9870e0e6236bc205040e162a36ac14102860cda2e7c5cf06391b4e0b984b88da31644227831c8b87189c2e182f28d9f0c6430f86768d9b0b6415246cb81d610b2364c591089e0c5a193c26f064d0dbe18b85c305e102261b780888557056c0ae82ab012a0df40e346c582e21b12309c3d10735180e2b482230ac1171e30185c703e202e430946c7827e1a042da86468c870b140d686428b4b09242d24605860e1812362c19d034204ec30a46c3827e0d62360c5a1060e0dda15fc2bf062d0b9e17383288d7f13340bd84e28d7b13240bd84de8d7705cc0b884b68d73069c0d1820a8d6f0b6c15246b587ca086a05fc0bf067d1ace06181988d6301cc2d646af8a76073a356c269065d1aae04b806c8d5302f40c946a787620642352c13f0b5d1a8e11f828a8d43004c008808a8d3f05d40bf84ba8d3b074c0e882108d3705f40bf84b686eb0dd41d781928d3307740f0828c8d2f02c40c946958162028c04340a181420caa349c30d04e60caa348c30d05ca0ca2347c35d08b50f6e0f883da8d1b0b8419345c18b820bca345c507039d1a2620583be86930d241ef468788260a72342c0c3016e)) (q (ReplayFast.packedGroup 6 0x114420180b5089a0f7435c8301088e16ec194832d08a60ec42cc85290322079c08b804906b60bf436a865b0012082a101c5f70845074e1018509050214e428d8481044a154c137817f02da05f4262806509b602f4186813f0d021124230845f025a049c1d184030c42057407e808f03a50a0603e820384060894249850a8407080c145828086cb0b242e0428b817a092c112833502fa09bc26e852d00c6158a140c203044a05fc0b684c70502117c1e8828a841b0b240f88442840717dc30e8421066a09bc11284228093054c0248154816b09cc05a41e7818a065c021828e80fb17dc2164063825e079a024c32d0092083417c820306520dac08d835e80930cb4024807d06d20dac1b2835f00c6046c004853a865b078c0f0832c868b0b24097834509050aee05e82ba866b092c05e85d705f20cd20e1c1ad038606fa185c2e506160ca2101c1ff040601f207fc06709a503ae07580fe84c700fc147425b84b6098a19ac30d066a0194029807e8a7f169c212453b8ce20ca2294c013002a056228cc13f061a0d62283c23d0c3113c60d684d689b3189410e81b70a55130e15c84e087db07c4295428b898a0fb414542b989ba135c15384e28487096c15c41d383a6090c2e842bb8b4e0aea25cc16d0291105613686a2818f0b8420a4041832606440208127018d03a6074842c894f06b4376829c87db132c0db84be857f02f415f4391860e16ba145c26f0ded0a0626386810971087e140821e816b02d4145420f84de07fc1df84cf0a6a02f412581ad0df20a2a0f2c30107d90436180825703c902661648483082610441d88391069606540868099041d11ee30384da88ab1aa422a8680874b09fc197434d869a137a1c5c1f10d110d3616a81ce84c7098c0e742c7825e1aca15cc2630d150a3606186fb0325002e00585f88287002c0a140478016011a11cc00b0d8904d60058134839f002c0e741e9801618520b1c00b02c500ee005803a83a70a2c0e9828c80731594110855a801707a42a1800b044e14ea005c545007207a42a1822b094e002c2a685490a52194430d84c283d3151401c81e90a920a9c29440398a7e089401c420183e2076e37982f0807300e429f40e7826604ac15c82c70401013616e834c80170e940058507015613c429481490016141c0b884d9027e0c1c2a482c508f6076c18b8593088e11340718599073e16bc206815502ba056c14b804d047203f41dd400b8e26152400584d901af04bc162863080171b6c2788307027e15241628317088e0e7c0ad815d089a1034081851908f60d4414b85af0016035c027800180020e2c0734315825e0c5210bc1b7042d10d60ff84348b870c1c1658316862b0b2c2e141e783e218fa0f2c1ad058a082c30f8314829f019c0a7407f82da052a01cc1e50072079c03f821e82cf059c190459f836e167c3294713860207a2373c183024e04b41ad46d7816e19621d2c0e907491b3e0b685f68bff06442d186268aa3030c382434583e20d120f4c1e903ce0cbc2a8416186020582249c50d0a22140c28a82a70a1d0a1e075828683b3076419043f7859e17fa1f6c251017a09bc2eb438584ae1b3a063c385018d0e4e1c98154834f022c1c981588183009406041a5834a069a1dfc24906020c6422385bb02c1086613782188777068c37342e583c60b921d9c1e10e290d061fb83ec8403078424941a783c20eca0c0c1a30301029e0d386d6806700cc05341c780ce10ba00bc20104060d041dd81c7002e1ada1b1c647073a0d8a1b9c23d041507ce0ff81b7035a0aa4389820e83871c641df40c183e603040e18373011507b60db840908220f9438d83c504360b6c0df81ed0dad1cde16a83208dd301dc374473581d6107a392c5f7083d1c6e0db8414876709bc13683b28cd705dc33542a785c20a9a38bc05d0c711bae0f980c5051d1b9e0d581af0b15193e0d6872b0d920a722ffc1ad0bfd105e0d682570bfd036e09f80f101f6038c15480db082d0bfe10d83d105fd0abe16d80fd055d050e0d0819b030e050a133c1ff04ae017432741cd86660cbc091828303960734158831f064205fc13346df85921ad2364c3d108211ad606181f10dbd1a3e2fb84368ce70a9410e865f85b21ab2328c05d05d9185e0db80770dce0a92308c1f10b6517fe2fe831a8ba7174c17845f186620cbc0568120826f094405e81368b9316342d086728b6702e412881368b3703840a6459785f2086a2c9c2c50d920d422c7c2cb0c4d0ba61748328866b02f412583348b070c0439245818b06052227dc5f7087113d634f832289df03a421144ed829213ae07485e289a705ac0a5446d81d2107a224c16d00ca16cc340442b861a1a0409f868e881f03a42f643cf81d210e21e5c50b025e13721dac509025e136a1c4c50f025e13821b3c2c5081e0d461628298866b163c145432782f6051a161c35f06f6174404a830f02b90afe12885c885770c041e742a7836e09bc193428782f60d82135c303057d060619a83b50369045608b8115054d050e06780c9007504de224831c8113185c194406580ca13a404484fb0e3613e4276813709e6164c14381ad0be104de2c0818109fa088411384f509ee01dc0db81f10c920bdc17c86b5084d022609b84f909da1c6c09280890042160403b8157036e03bc07b80e1053210241f2872d06a1) (q (ReplayFast.packedGroup 6 0x31c37a83a70812064417786528143158c10182e102fa14b404b84dc81130b8416283010112189a03cc16f020a15dc03c80a10d7e010a050c0a10a6504160b78105017604cc2b941a7827e07fc1b1413380ca0c3432185308177019418682e10cfe118422c845d076216841e185eb01060ddc27280bb099d041608285730db60c04162864309ae04bc2ff41058db60b84082814102d60c54099416f82de00220d1c22b0961065e11584ae820b041429a84d7025e160a082c105099e028425b410585c2025c2728301020905be11584b309461c2c25841598caa16dc320410984c205ba05fc13f06c502c605880be81eb1bc41d440d982b6036407a4079816e01e2014c5a30b61003601480e50046003434341078d4a111a082c2c5082d02d60bd814a8143181c167870c812f020c16486f2812b182426e4083825e0bca040c0ed00f501be0ff8216807f05ec303849a802b091418c401381da13aa004c009007e0c940c6806f0ada05b427b830d008212b40bf86850992005400984df0a3e150404a83a7075216641cf85bb06fe0cac02e830d027e1ac40ae86470c42024c13a80fd02120fc404e8255030501be0048325031a00fc02084ad010205ac27b80970602147c2a0813f01060e9c1d48599073e16842d686b102ba0c6418b806f0466094c155408380120c940c6803f008212b4040816b09ee04fc180801309be121c2a0819103261a5c093812d06860fec050839508b2191c336808304ea08d4122864c81430c041d085a10c42041c18b40958d0a064a01fc00909f5004e0be817b010215b2004c09501c20524004815900ca06341928041032e00fc05a830d0a46152c09f81050a6a0f8400983a7047e16641cf85bb0b5a18840ae832900de02820cbc4b301d6126435480bd04960ebc201843f09450566004809501c20634192804109720524259816b02b1002618085a500110256192818d002a025402084b30186152c291819700ca0c3405a84cf017613941f083a7075e16641cf85bb08061a4c20a8535002604fc2d6815b02ba01bc07e828080270c341f083a70b760ca406183af08061054349839f0b3202d42a5852309220a3c37581eb0026015c09f85f502360b0a0cbc325031a005404a8041096605040acc0b5099d05060b5868e817705ec23f4095864a063404a80ba82671b6c27641058d6216d434940bb802a010400484b2812b0c042d240158176005404a8105026604bc2b54133816e064c1d385bb073e16642b584fb02da13dc186813f0bea1ac431086d70cfe1a440ae832b01f6024c07a827507720e3a082c60909bd025600a84c902fe13ea041c05f00ae020c0aa815905f60504194811b0879005605d8015007f02d40bf8467097a130434d816d00ca0c340618193074e0ebc2cc839f0b76100c3498329082a04fc2d685f500de18840ae811b01b203f404a837906f60df419c835f0cc2017c01f40b58496017406186a9007e004a021c5f70bd9004e1d78403018602d400940158176116c00a403f87560ebc1b8840304c6023201ec13303ee18fa00ac0c3007e16ac05a8015008600f422240b584e602d42eb83ff0097163432b4015820a16ac06183e100270a3c20a83a707520eac2dd858d06e2012a008c013002200540d3403f8186065c1d383a907560ebc2dd858d06e2100c05a828f034600fc2d5808c83470a3c20a85ab00971a84196808d0422195c34e81a3037a012c0fd83d507a6060c017830905cd041637184068177010405d84b081ff05b42dc40eb82fe03ac0a540bb808212b405d824b0a0e126205dc041095a118c25084a50176014c0758499017a0cd41368273094618f41fe840707fe16ec1d8858d032e1b94108813303520c2a075c17f0bee071a05dc041095a052c0be849b068a128a050c095055a083a025c32900960caa040c4c90d0a01e612b853e80c3091c0f7828e809709cc1724041845201042b7851500f215ec2ae806108a2100c22684530762111c1cf85990a9e149424a808109ce012c27f80ff09a202f40cc812f0af1012e16786e104920c1c09f863302aa079c0ad815d024e0cfc07d810500960ce40d9829e8103020435484d081031cd403dc067064d01861248319060e13fc07f84d1017a092418c830709fe0be418e80610752163432d8053029605a416784e680c3092418c830709fe0c7415b83050a9e149424a807b0332139c092816900c101ee3708249063a093416986e7032101e602085150ade01e4114855c80f31c940bf817d0af21344273812f017a092c0ca83af080618f429b406181d6107a020c229008101261678704808301240e9856d0a1a08942af855509f60104030856880830c04243854101020e9c223819103261094313825709921af407f8041020e13dc050813f0cf61882030c52f036e07fc18084870a3e15042cc83e50b7619bc174807b00f20aec12b83850a7e018405d862b028210f215dc4870a82020426486bd01fe010427b86c30751074e11480490a1a08942af81d309ee13ec0be84df0aaa07fc2b5812f032214641d441d38d9e10e2024c229009214240e9855b044a154c0b084590b4201f40f284c502f611ea024c1d30092144c1df828b844a142a024c1d301020024112856503fe0124215806485030254107c37d0cc1012607f820e80130aec1df8249084a) (ReplayFast.packedGroup 6 0x18407385210a8e021c29940e7804e1332030c00100c1037e2aa82210abd022e22983b10d51021e1678251063a11342068453069e02dc2e78127025a0a640068137052e038c0de82eb011500f6198803d0665017e183859280730b1c36e820c804f0004013861904ca03fa013c05f0186000401c84e5004e064c03284e30d820ea201cc0010186021c0a080650aee04bc32c8038810f0004061819307521684013860500c9017e02f8065010e15b406f84de810f0004043822709b5026e3168376810f000404382270ab5021e000863500c1013e1678307027e05541ca83a1081616841ac815b02ba0a5c18d804f046203f407d83ba80c31564113856a80bf0004013403d84d20b6430b402d80ee165a013c16b02921614074400784760732000c0090002017c2b780c30af2064c1d485a1010e15ec00380e709a1001e0618193075e100c03083ab06e20ea42c6837f074e002400085250a9e0174125809b013a16f40468695007a18f432b8237000e009c13c835506ae060c01682c101f20b7c1a940e782fe1c92043c009000215bc124864b0639017e00080090446159c2bc805f0af6186c26885370ca215d202fc0010012088c2b385790002002408480eb09fe1b6c27340578ca614da025c5a3063900a61d383a90b3216840aa82fb06ed000600080b700ba012c02b80290412017c1258087017702dc2b283750dd1017e2af805f0ad9021e0e68269010d015e025800100ba02dc104802907b60734134827f00ae092c043c5cd0325015e297856b010e04bc02b408789be05f419081d90699015e16480f5031d012e02582230002015c02fc05f00e6019202bc00100ba02dc29e851d0ac614b42b081ad00e6019409f8087047a08441ec805707c5021e0c6831f06460adc0be829707960cea039c16d0d9e0414190405f827e01dc043404b8002017405b83db0053095c0c9802900960ea202bc599069e02d404640298052064a000c00100ae13243428073099a064c1d683af0786100c02f869b0163083425f405f89921a14191823d0c7a12fa02bc00100e605fc10484fb0bee07342f6841b04d202c2000c0730c36133423384bd0446132c26384bf036e193c0ab82ed00f203c402b805f081200041648652816b009401180b4812b083429a407380e6133c04a856d018600240a084fd0aee064c1d383ab075e16641b884030a6a18f411f86ff027e191c291854b092215cc358815304ee03c407983f1018e0cdc04640958282088c27e85650a6a02542b940738176133403980eb096e1b6c095407381761304263822300e6132205dc0bb01ce05ac095c06502130c1c0d340eb825e0b2c0c883a7075216642d087270c8d039e2fb81490cea106c070864e812b04fc04a40bb817605ac0bd8065060e1694073822309ba18d42b140e78d7a037e31a856a8177080c11184fb0186064c1d784030d3201ce00480c3049216940c982fb060a0e9c1d483af0b3202ec201815507ea1cbc0398276818f1bfc012843b04ed026e125809a818b18dc377806e802b005413585d104a60b3418e40bb8b4200542c68319063a172435c830303aa0cf200ac305002902d60a9815501e603c4175409781be19d203fc6e308a500fe09786d680130024110803e809305b42ea807e807f00fc0248009044e025c05a80c700c902d636785ec812f01240048227007e02d40328097017614b204bc227061a025c2ee842302b219d204bc30d012e0b2409783650d6a15a205ac2270d9e12e41e784ef018a106a058c1f10519002601f80b1016a03ac032830d0012120428d85550ab2030c073855681ff05fc03e40e783e20b8432a845f08ba100c1e186ff0792039c17a40eb831a1b6c00485550ab2136c1da86de8163012411180b50012154c2ab80d900ca0c340ac80b081b303a425c40c78ac61b1c2b540c583e209bc14640bb8d8e14ba05ac0090a5502c60048558812f130c26f402f805e0f4c0fe407980ee16641f280788093025c1108049012e00fc2b28077044e08642b6408987ca085a03cc72d0c8d012604b8221012e01e4113803f00920b142a8856880f302241138049807e02ec0248685018613ec2af816b0d7a01dc03280790c0d012605a80b100921af427d40b5898e012403580b509b902ee2b581e50ac502c61378732812f00fc00484810a72156c2ac8301058a025c26d86db00ca02ec1bb85ff0e0a111c09580b0807f00fc192818d0456010201fc0090952089c11084ad095600fc25980eb093203fc22a849c807f089c2568221095605840f2845909321684035803f029502fe1668296816302c42cc839f071a02fa043c393010d02fe09f830d01b217d202dc5f70841005e0ff8016801b016c006403d818a00f2050c2bd014100360d7800c81430c3c157409982ea17da043c0b700ba021a04bc12f0c5e163a04ac6470c261caa03cc62d0b59002603c80950a6200240cb8009044615c42b081ff012e019418680be812f088c2b081ff035a063408486db0972132c1c484e101c2026204ac0790142002411180950a5a14cc17080c705f60c34323806507321b6c04b410585660a52063c32908ba182404bc3c30106135a04ac09500ee1cac32783ef01c20e7425c85ad00c902562b182e1012e0252050c0090446002403c80a1018e08ac25140c7801206dc0d181ad05c2)))) (q (q (ReplayFast.packedGroup 6 0x57c0cd833101ba043c080404f809e1554000850d0a5e177c26f84fb009e1554000850d011205940b9806509920c1c075404f8412037c29780b509f614340b2817100ca137c04484870a8201dc02740b5801202fa044c0b50a1a00240448229095a02fe003856e811315ac05f84df059202d428680090ade15b42aa8001095a08942af81ff0a5e018c0e6865304d2022420440bf8c1215b205ac56d02ea13ea058c1b70cde1b243294047844208a4023856280f30094332404780ee12c201ec40f0155000e00180b08017000c005403b8006050a01bc003008d00d600182388063000c09a401f800607a200ec0030239006e00181628033000c01d400f858a1562002c0050007000c00f842f003a17640078439091e106c0f88063006e00d40188019064a0b8415384230442176c0ed82b7058a0b2421b85e302ce062c33540198006007c217801d0bb2003c21c841b091e07c4031841f00360884211807702ae06dc00c803d018203cc0788079086e06141b683bd02f201943848421004602e4374808f00aa0d0200dc003003e10bc00e85d9091e006c15b82c5059210dc2f785e28037000c20f801b001e00c401b80350bb610e420d8201091d006e001841b006200dc01a85db035a003c00f822d085e00742ec8439091e07c4031801b05b20e94069840500ca04fc05a86530d12102415183cc816b000c00f842f003a176424782c5059210dc05d85e2803f000c0078439091e106c0f88063006e00d401882250452108c2ed82a7036e06b40ff80bf083d00660f881b70031006e0e581c9006e000c007801b0bb2002420f801d01b2119200ec0030012001c20f401b88f2003c0e480350036048424280030872072c01b801f05060cba00cc2c5003a006403c8409084e0d44070858905ed007e2478497054e122a00dc47900360894232401b891e000c110842d035a007400c801b0ca60a7416480e10bc2178a00dc003003600dc0e5828301a611bc09f8063091e088421681ad001e10e40f8847508fa10242088599078a02d40e2401b801e072401a801f0036087a007c223091e12141138003085a08ac217800108e601dc23c801d003211d423e800f0bd2018c235864f035a0b2407280e303da194a06cc283044a17c2069c1850661031e0708148817f17cc32f86f4817705dc39b409784921802014c0bd0051018e0318229012e143c00480bb0ae9018e2ab8063018e025c2878001095e08ac2b4857301a614c406c81ff035a082c1ef83dd0b22100414d80e1017e132c05e863d0ae1034e11e824b0c32132a063c557012e143c00084af0456031c2b44063856e018c2b982c50ae1018e04b850f000212bc1158569063e0c8411e817d02fe14c427084cb017a018c2b8409781a608ac069809702ca13e40ba8573060e05c42708173099615a4128822901d214c207ac2570869034e257809702ea15cc0b284f9060e15c40b884e1059603d40b984cb01f2034c2b440f9812e05c427081750ae615c416581730996184429840f58ae2025c0ba857302e6132c0b284f90ac2180c06c8221095e155c2e3853081d7095c1fb40e987ee155a06cc2250ac1034e13382270aad025e04b8148818f09242988571011b06b4162808d063902fe2b9817f017e053c25740bf8ae605fc287800106c2155a05dc007095d013618680fd009902de128870e816306840cd80d302c5029e1038205014e0eec05f40a58002001c2ae82210acd026e1868328811f09c4047821d07d2029204ac513047a13d2025c3490c6d01060b584ba802b00541148508802b08ac281850d0082144c287828b049206b423885050a0207fc0db820b07b20f7c1ee83e50b3a0e0c226806f0c8a188c13880f30029010602085030a1a06b4112850b03fe0254105804b07b1025611e824b0911012e104804a811b0b142fe408b876e0f5a043c58d0b4219f203fc0bd0331012e1f285090a1e01bc13481cc804f00242ae80010969001e0088027000e03b40be85d5028d001e000817d03b20c8419182d50d5e096400340498e220faa008c0270022014c2f340118092009c008871d044e133c2b68221017500460248325004e012c0328221044e1c74008402984a218f2008c685060e00442b5855f032601dc0144011827e00440c983a707560ebc2cc839f06e2100c32386b102a605740ad808d0d32131c2b1852d0232024c0634061827e030c333404b8db6009a024c0270002156c00086db0ab201941838001027e01242a9809b0c8d012618382150002088c06f807f06ed00e60d78023089500b60458668804f00b40258027016e00e404382270092019409f80610cce1372030c001025e018429686df01bd021e01c80b7000206341da855301b2018201cc0010442136c000852b044600e42aa4027809600b40138001098a12dc043812f01860884263804900c31964032404b805a00042ac8571044201cc299856300ca01dc0db813f0c8e0e641cd838707a219ca016c02700c200b4058804b09ca0b1c1d683c30129012e128804b09ae039e162861080970b2c02582c6816312dc16383ad078602c2016c001010e00b42ad82270ad900b6000802d09b6089c26f402d81ce02dc0978199075216841d383e5044e14bc110856906ee157c0db802c81cf00042aa822301d6154a043c4c5044e1322030c57709c6) (q (ReplayFast.packedGroup 6 0xb5407d40ad81ee128c25880ad093e002425a82c901d212ac07a8062815b0d1c06f84a9094606b407484ab03fe12c411e820b015a1c7a07ac65300de102206bc5dd006d00a606b84b1020e00dc36d849d060e00a407a84a88053037c25186a90b9600a2083c12f059606441d485a1063a02dc12b80f781be12a206bc2fb027e019436d803701ae12c2077c2f7022e0bc2076c041029503762bc80090a21036601b84690835035601684b28187039c281404d802a127a016c0c3009a131c016856480df06dc1f2859d0d9a01ba069c40b0e5101e61838106804706dc1e2807902ae01dc07880f3004501d60db86b7022a0ecc03a40b5858a0ad2045c1ff035a022c105408d84a202f42e74025811a133c1628307004a03a403184bf098e037c262859f0ca607fc20480b102a216ba012c08d099e0c1c16284bd08ce02d402d86bb06ee111c226844f07ca16741e0840d078608a40318221097e12642c984c7052e07c40db80e501c606ac06e86b700f2009205ac4c50e4212fa056c2b705920c840bb8036815306dc0d680a900ad005e0d681b1002d01d60db8217043a081403a812a814f04c43144069888208bc034403b8026053201bc4e309ae029c26a80ad09ca034c05a82c50e42136c11080630572139c06a80370076184425b40d5816a034c05684e5014e135407386ba815b035405640a7814e02d2063c1750e2e0f7c2c880c70c75035604c85e281a7018c06984e5015a161c15b80df09b6135c07484dd016a01dc05840d381d2137406f84db09ae138c05a82c500ee02c403140ad816a029c26a4093815a024a05ac0b5093502fe05e863c816b018c26b822909b613c411284e309ba03e439081b703fe07c427281c30153182c34440a78012001c27340a383560b44344409f8622081417f409b8a6607cc2ac409384760352046c0990841010604681650081023636984e8810305b40ba84e880fb02640024069827e1ac4220809b0c8e09d416e812907e9015e0ff81b70385013609f86668043015c2ae8021096a149424a822100c614dc2b380df0af206dc03b804d0a2a055c06080f101e6008c1cd8431041a139c36d85ad09fd0136026857b068e084c23680d8809b0134268857901be14dc01080e70969015e02b81ad0a6d015e01084b50002145403e857b02ea01a41ef859106420adc02b407d80fa15e4390853680fb01f41f38021096a03a403185370e56159a034c021096a0004034851480fb008425a80010a2a1634034c06909a20174108823d04ae0d1c2bd4069804212d40008515009b05cc392402f8146046c01740218042157429b8725009a139c040817d09a215ec12b808d0af10136010855d0a6e06b411280630ace03e42bc81b705920e2a024c257059e034a010c46d0e05003e0498509001e156c0ba807c801f003c26d8559059200842ae8301009213cc2e18447089a113c2ce85bb081a018c17083670e021bf43468297009a0dbc0728131037607440d2806880931564010855d0126142405580e106cd00860498509004202d42794021801e136c0498509017e156416484810a3614ac01081f10b860dbc3248447089a045c092813107ca1034031835105b603940718297035600942a982250952039c26281730075009605383b3042d0086049850901d2154c07c84a9017e0c942ac800f09b6018c2c980e101ca038c29581b70902146c09f815700ee03cc07782ff040a081c19c83f30042009409381b903ea012426c4025827e1ac436c83970826028405340218042009407b8127013e002a049c0a9012612a2054c0a909e600242ae8559001e136c07c852b041a07c4219842908620ec42d084030b86156c07683230642076411e82d705120ac435640ed801e136c097807f026502a600784db0ab20b2403e816d02d6156c2628093095203e41f6813681270024003855c8067066c0ce8033001501ee005819e80630244049812c801f01ec15b82a1001e156a00fc0cb009e00c400f819a808b06840898111008a02a408f407b80f6115c2ad407b80f614240b8813480f7050409c84f3060e156418b845108060c4c00880ed095201ec29580f9005213120a0c0090ab904e60b481358d96052208fc11f003104ce0bf84c481b305d40a34023836e07c41e283d10e12086c10e8023040e09c419c8126814f0364053412d81b2162a017c0d9005d005e06c8016825703642e8412981b20cf2093c0d9067d048606c8594823b054415440ff80ce048407f811d0bb1048603380ff00ce0004217811d82f617da07fc49b0002135206ec2e302520bd206cc0d901ba152a07dc0ff01f5036606c850501320fe206cc0d90012153c00382250949036629e806301b210741e8811d0a7207840f185270452185c252411d83c2077c37b40fb823a073a057c0fb0645023e057808e81bb037403140d5850a0482027c0d5009d032e065804e823b096402741198522013a087c27d009d040613d804e81ff097c02740fd84c2013a07dc25d009d03e6115804e81d3088c02740df844e013a068c0d1009d03760f181df03ba151c16285d281b3077c0f182a4811717ec3984089827205c40cd406983a206d404581f880070594001404f8ad6013c25683cf029a01a42aa808900ce132412b855501120b1429780d38da2194a05fc30700ca02d60b28149030a) (ReplayFast.packedGroup 6 0x18bc01a401d801e008c008801500ce017402280650b360d1402f8534803701c401082250125005600a801b02ea005400d801d0032013c0d08043006e161a00ec01d00e1007e19081d90562014200dc015003e00f4074853501be156c01380f90035009e0138087033900f6074853501be156c03680f90016006c029401d833a066c065801c803f005400f807f00d2019418380e901be00f403580110092154c075852c80d701b40058052807b01a4032830700da002c06f8053001e004407c825707ee128a00fc01f002a01bc03d401f802a007c035803d009301a403280df0212003a01ec06f001600f406f8553009214b203dc11900f501ae00a806f0022002c07c80df0952128c024c04900a5005606f8023001e004407c800100ea0b3c258812f002a01ac3294075815a12ca003c00701120c8a035c6a708250176033814a80ab04f400c404d82ea02bc07c804c806f076401b402b83d600aa018c12d00620c440ae403f805e00fc02a4053804e021c0d0401980da01ac00c404d8d5616fa015c2d1049e00ac0d581d68047018c026800f01be088428585110a0606dc02985130452127c280847100ee055c01180c101e61074228843108221adc16280b50e6209040d58075076604ac1f280b307fa1bfa029c063009a003c06f8229093e088428585030a22140423880230736191c09f80810b010136287804d0a06004428882c9035a194c04284110a160d2c02980e9042218e4390809480a7013402e80530a2203a439085130d3e052a042c2c90ca610441e281ad036e0bb404d80850381026e16480b0800f03f400340918192001a047c0cf000d022e0668006811305fc003408782e6001a033c067000d0086197802080ff0ccc010407186620082037c10f004101b60c4802080d7061c0104069830a008202dc12f00fd011e03880468097092c025405580120292019c1650065012e02e80b9013901160b5800680830d7418b403d8202008201dc099083500e60358006806f0acc028403584920c72016c2e103b500a629a82a70ac9009e0688006804b0a6414b80e501c60602003c063004a12ec004802709a2001c1148498804f009425d8027001213440038499098a12fc26681f10e42133c11280a9098d009e01284bb0012134400380f9093100960c684cd004a010402d401b8966159402e863707b20f943958062802f08a40074015894600042954011817600440078017007603fc00a806c802f00bc008800f0036009c0488016804f006c008800f0002009c25980c501f607641918055039e08ec01a86788037007c008800f007603fc029824900020b14390831d089a0f742518249044a195c12480870cc60ffc29680bf098d005e01d806700a6007c267824b017a14d431e85c50c71004e0d980168023004c07d83230036004c0088243052600a400dc0130136096c1a380138026006a014c0110bb1006e0028011003e022400d85130a22013406184ba8037006c0a44011802200240104011802200a4062806f020900a600f8037007a08840228065045203540168499005212aa01bc011011e0012008c005052601ac114801f0156035c0228065006e09a401c830700220afc24c4039802212ca01bc333006b00e4197401f81be007c01b804d001e00d401e84bb00ba011403280fb0a260c1c07483850a1500de07c8035007a03ec00780010966126412b80e90956128c00780010966022c0174035803e037c055800f01f210bc00085d8803f00dc00d801f006900de06f8037003602ac0748069018e012c21140c7806e006c06c40698036052a01bc0c70a2a03dc28985030a22140402680df001e03a401b850b04ae094c02580d301da0e5422c80688097003c01080c703fe012c28880f701fe144c08684ba8097014c00d814901c2003c0d6804a818f037c07c8026806f1444074850b0116140a00fc01f006d031615080368177177c01b40ab88d200da04dc0bb006d02463048036811f183401b4089850e00da01ac035006d01be307803680ab0b5401b405182060b5a022c169006d010e09d8036807b05ec01b401b82e200da001c165000600cc09e801a8073048c141402f805e144406e8007096200e41148558807300e4017851101ba001c2588063044a14cc2b180f903fe06b4124820b00de0f6201cc02f0a22037400384b10aee08a403182250ab214cc2b181ff01ea06b415b806f063e0f641b9402f805e041c2bb402f807200bc02184cd04ae12c403182250a66158c0ff81b7035a129c10580e107b202ac1f2859d00ca086c08e8390805f00e402184cd00c60174104848d007a15dc12b804501d2158c29981ff0cee026c06281b7035a0f641ef865d07ca16741c182cd04360a94311802f037d011601e85770072010c266818d0a661c5c1ef85910c76194c07082b7059e00dc2f2808902e2011201ec0390086133402883d907ca00f401c806301d2158c395853280a300e402184cd00ba00f407485630c6e14ca01ec0c70a6500e601c803d00c9011e0a28050807315641108563008e1484246813f0086133406f822900c614cc25881b702ae02e406080f301e200e4047833900a3024402a820700a20fbc2bf408f811e049a083c0990bd9010e0b9804280ff10cc1d8807e814707ac05140fb82fa00da056c0ad01ef00dc150817d0646))) (q (ReplayFast.packedGroup 4 0x88400680b701ce0c1c2d98041089a11dc29681ef040e1034012400d827e124429a856500ee06dc06d8013008e0034051801c8027028420c86b6800b092c00283db08ee004a00cc2c90942118c25980b704a2113c22884a30786100c0f887210056029c17880ef0512003c16d83b3044212aa009c2c90b860c1c09f8707088e164c2d7859d01c6004a005c087003604f400580190122067200fc06500d200ca00dc087033606840478018802f01f40004003802a000400d802f0006007c0108721002d00860f88229044a003c2b2824b00ad007e0458087033a01540d040038a6a08a4001800f0b52019404b81ff00f1006e0008175068e005400f801a803b027c09640058e2e06b41f183df0702164431d82970216012a000c0230002004400a8005005e0b24097801d011a04bc25986df0a69007600b812f05921a0c0468534800b00040088015000a00bc0398065007e128c02d820c800b005c008802f025e0b24000801500c601cc032868308ee145c09780bd032a0eb41e183a908160dfc1d3859d073e04fc12582c9053215f414b80e301ca020c05381b105b6048402c80308003000404485f700090006017802300220054000801d007208840a5804500ca18d425980610ac9007611480018046004409782c9002a003c000801d0966) (q (ReplayFast.packedGroup 2 0x2e00080090046001429a8007809a001a002c001005e001400480230442018c00582a700520264211400580020024011800f000a002e01d8534800b00bc0f88063005e0b240168000800700bc00082c9078d00060088063002a00040018017005e007c0058019000a148c0738516800b04fc1648005001e) (ReplayFast.packedGroup 1 0x22000401780050602018c3918002800b001406f802f00020024011800500c603e403a80e9001e002c04280070ac9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2259824 : (runProg 5 (evenMask 217) (s2259824,get4 s2259824 0) p2259824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h84 h90 h113 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u124 (R u90 (R u84 Z1435 84) 90) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have good : Claims4 f s2259824 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2070 57),Z3760,(R (R u1 Z18 1) u5 5)⟩,⟨Z546,Z2430,Z3921,Z546⟩,⟨(R Z1072 u69 69),(R u57 Z3106 57),Z4065,(R Z1072 u69 69)⟩,⟨Z1581,Z3458,Z1581,Z1581⟩⟩,⟨⟨Z141,(R u124 (R u108 Z2252 108) 124),Z3805,Z141⟩,⟨(R u7 Z714 7),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3946,(R u7 Z714 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4095 u120 120),(R u71 Z1171 71)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3591,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z2332,Z3861,(R u7 Z342 7)⟩,⟨Z776,(R u50 Z2760 50),Z3969,Z776⟩,⟨(R u57 (R u27 Z1250 27) 57),Z3327,Z4118,(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R Z1842 u44 44) u52 52),Z3654,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨Z458,Z2371,Z3886,Z458⟩,⟨Z864,Z2811,(R Z4012 u115 115),Z864⟩,⟨(R (R Z1496 u89 89) u125 125),Z3390,(R Z4142 u115 115),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3713,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2117,Z3775,(R u1 Z44 1)⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z2456 u44 44) u64 64),Z3926,(R (R Z570 u28 28) u44 44)⟩,⟨Z1082,(R u57 Z3116 57),Z4070,Z1082⟩,⟨Z1589,Z3488,Z1589,Z1589⟩⟩,⟨⟨Z264,(R u124 (R u108 Z2265 108) 124),Z3827,Z264⟩,⟨(R u71 Z739 71),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3951,(R u71 Z739 71)⟩,⟨Z1186,(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z4104 u100 100),Z1186⟩,⟨Z1723,Z3615,Z1723,Z1723⟩⟩,⟨⟨(R u1 Z389 1),Z2341,Z3874,(R u1 Z389 1)⟩,⟨Z787,(R u50 Z2766 50),Z3973,Z787⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z3335,(R Z4125 u120 120),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨(R u101 Z1891 101),Z3663,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u90 Z482 90),Z2382,Z3898,(R u90 Z482 90)⟩,⟨(R u90 (R u84 Z892 84) 90),Z2824,Z4050,(R u90 (R u84 Z892 84) 90)⟩,⟨(R u90 Z1531 90),Z3424,(R Z4148 u115 115),(R u90 Z1531 90)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3719,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2143 u44 44) u58 58),Z3782,(R u7 (R u1 Z89 1) 7)⟩,⟨Z605,(R u108 Z2468 108),Z3935,Z605⟩,⟨Z1124,(R u57 Z3124 57),(R Z4075 u120 120),Z1124⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3534,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 Z2281 37),Z3831,(R u71 Z319 71)⟩,⟨Z764,(R u101 Z2729 101),(R Z3956 u120 120),Z764⟩,⟨Z1198,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4109 u100 100) u115 115),Z1198⟩,⟨(R u50 Z1729 50),Z3619,(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩,⟨⟨Z410,Z2345,Z3878,Z410⟩,⟨Z800,(R u50 Z2772 50),Z3979,Z800⟩,⟨(R u27 Z1355 27),Z3341,Z4131,(R u27 Z1355 27)⟩,⟨(R u37 Z1906 37),Z3675,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z497,Z2389,Z3909,Z497⟩,⟨(R u27 Z932 27),(R (R Z2880 u52 52) u64 64),Z4055,(R u27 Z932 27)⟩,⟨(R u90 Z1537 90),Z3434,(R (R Z4158 u115 115) u120 120),(R u90 Z1537 90)⟩,⟨Z2028,Z3752,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2193 u44 44) u59 59),Z3787,(R u71 (R u65 Z115 65) 71)⟩,⟨Z663,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3939,Z663⟩,⟨(R u7 Z1141 7),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4082,(R u7 Z1141 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3577,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R u37 Z2294 37),Z3837,(R u71 Z331 71)⟩,⟨Z771,(R u50 Z2754 50),Z3964,Z771⟩,⟨(R u84 Z1219 84),Z3321,Z4114,(R u84 Z1219 84)⟩,⟨Z1787,Z3645,Z1787,Z1787⟩⟩,⟨⟨Z447,Z2358,Z3882,Z447⟩,⟨(R u1 Z823 1),Z2806,Z4007,(R u1 Z823 1)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z3382,(R Z4136 u120 120),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R u101 Z1939 101),Z3707,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u27 Z509 27),Z2408,(R Z3916 u100 100),(R u27 Z509 27)⟩,⟨Z1027,(R u57 Z2924 57),(R Z4060 u115 115),Z1027⟩,⟨Z1542,Z3445,(R Z4164 u120 120),Z1542⟩,⟨Z2033,Z3756,Z2033,Z2033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2074 57),Z3762,(R u65 Z26 65)⟩,⟨Z547,Z2432,Z3922,Z547⟩,⟨Z1076,(R u57 Z3110 57),(R Z4067 u100 100),Z1076⟩,⟨Z1582,Z3463,Z1582,Z1582⟩⟩,⟨⟨Z156,(R u124 (R u108 Z2255 108) 124),Z3806,Z156⟩,⟨(R u7 Z723 7),Z2613,(R Z3948 u100 100),(R u7 Z723 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4099,(R u71 Z1175 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3596,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u7 Z344 7),Z2333,Z3866,(R u7 Z344 7)⟩,⟨Z777,Z2762,Z3970,Z777⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3328,Z4119,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z1843 u44 44) u52 52),Z3656,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨(R Z461 u26 26),Z2372,Z3895,(R Z461 u26 26)⟩,⟨(R u50 Z871 50),Z2813,(R Z4013 u120 120),(R u50 Z871 50)⟩,⟨(R (R Z1498 u89 89) u125 125),Z3410,(R Z4143 u120 120),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3715,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2138 u44 44) u58 58),Z3776,(R u1 Z45 1)⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z2458 u44 44) u64 64),(R Z3930 u115 115),(R (R Z571 u28 28) u44 44)⟩,⟨Z1095,(R u57 Z3117 57),Z4071,Z1095⟩,⟨(R Z1605 u91 91),Z3495,(R Z1605 u91 91),(R Z1605 u91 91)⟩⟩,⟨⟨Z267,(R u124 (R u108 Z2268 108) 124),Z3828,Z267⟩,⟨(R u71 Z740 71),(R u37 Z2710 37),Z3952,(R u71 Z740 71)⟩,⟨Z1191,(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z4105 u100 100),Z1191⟩,⟨(R u50 Z1724 50),Z3616,(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩,⟨⟨(R u1 Z398 1),Z2342,Z3875,(R u1 Z398 1)⟩,⟨Z794,Z2768,(R Z3975 u115 115),Z794⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z3337,Z4128,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨(R u101 Z1892 101),Z3665,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u90 Z485 90),Z2383,Z3902,(R u90 Z485 90)⟩,⟨(R u90 Z895 90),(R (R Z2855 u115 115) u120 120),Z4051,(R u90 Z895 90)⟩,⟨(R u90 Z1532 90),Z3427,(R Z4149 u120 120),(R u90 Z1532 90)⟩,⟨Z2022,Z3721,Z2022,Z2022⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u108 Z2156 108),Z3783,(R u7 (R u1 Z99 1) 7)⟩,⟨Z609,(R u121 (R u113 Z2532 113) 121),Z3936,Z609⟩,⟨Z1128,Z3158,Z4077,Z1128⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3572,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z2285 37),Z3832,(R u71 Z320 71)⟩,⟨Z765,(R u113 (R u101 Z2732 101) 113),Z3958,Z765⟩,⟨Z1202,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4110 u100 100) u120 120),Z1202⟩,⟨(R u50 Z1732 50),Z3620,(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩,⟨⟨Z440,Z2346,Z3879,Z440⟩,⟨Z801,Z2773,Z4001,Z801⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z3351,Z4132,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨(R u37 Z1907 37),Z3689,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u27 Z499 27),Z2392,Z3910,(R u27 Z499 27)⟩,⟨(R u27 Z935 27),(R (R Z2881 u52 52) u64 64),Z4056,(R u27 Z935 27)⟩,⟨(R u90 Z1538 90),Z3436,(R Z4160 u115 115),(R u90 Z1538 90)⟩,⟨Z2029,Z3753,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2194 u44 44) u59 59),Z3789,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z675 u30 30),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3941,(R Z675 u30 30)⟩,⟨(R u7 Z1148 7),(R (R Z3183 u30 30) u58 58),Z4085,(R u7 Z1148 7)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3578,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z2304 101),Z3840,(R u71 (R Z333 u69 69) 71)⟩,⟨Z772,Z2755,Z3965,Z772⟩,⟨Z1222,Z3322,Z4115,Z1222⟩,⟨Z1819,Z3651,Z1819,Z1819⟩⟩,⟨⟨Z451,Z2361,Z3883,Z451⟩,⟨(R Z833 u49 49),Z2807,Z4008,(R Z833 u49 49)⟩,⟨(R (R Z1469 u30 30) u31 31),Z3384,Z4138,(R (R Z1469 u30 30) u31 31)⟩,⟨Z1958,Z3708,Z1958,Z1958⟩⟩,⟨⟨(R u27 Z512 27),Z2414,Z3918,(R u27 Z512 27)⟩,⟨Z1028,(R u57 Z2925 57),(R Z4061 u120 120),Z1028⟩,⟨(R u90 Z1543 90),Z3446,Z4167,(R u90 Z1543 90)⟩,⟨Z2034,Z3757,Z2034,Z2034⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u57 Z2076 57),Z3763,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z548,Z2435,Z3924,Z548⟩,⟨Z1077,(R u57 Z3111 57),Z4068,Z1077⟩,⟨Z1583,Z3469,Z1583,Z1583⟩⟩,⟨⟨Z159,(R u124 (R u108 Z2259 108) 124),Z3823,Z159⟩,⟨(R Z728 u31 31),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3949,(R Z728 u31 31)⟩,⟨Z1182,Z3211,Z4101,Z1182⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3613,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z362 71),Z2335,Z3868,(R u71 Z362 71)⟩,⟨Z778,(R u50 Z2764 50),Z3971,Z778⟩,⟨(R u57 Z1254 57),Z3331,(R Z4123 u115 115),(R u57 Z1254 57)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3658,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨(R Z465 u26 26),Z2374,Z3896,(R Z465 u26 26)⟩,⟨(R u50 Z883 50),Z2815,Z4015,(R u50 Z883 50)⟩,⟨(R u90 Z1527 90),Z3413,Z4145,(R u90 Z1527 90)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3716,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z2140 u44 44) u58 58),Z3778,Z61⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z2460 u44 44) u64 64),(R Z3931 u120 120),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1102 u30 30),(R u57 Z3118 57),Z4072,(R Z1102 u30 30)⟩,⟨Z1606,Z3501,Z1606,Z1606⟩⟩,⟨⟨(R Z270 u5 5),(R u108 (R Z2271 u100 100) 108),Z3829,(R Z270 u5 5)⟩,⟨(R u71 Z751 71),(R u37 Z2716 37),Z3953,(R u71 Z751 71)⟩,⟨Z1196,(R (R (R Z3236 u31 31) u59 59) u64 64),(R Z4106 u100 100),Z1196⟩,⟨(R u50 Z1726 50),Z3617,(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩,⟨⟨(R u1 Z402 1),Z2343,Z3876,(R u1 Z402 1)⟩,⟨Z796,(R u50 Z2770 50),(R Z3976 u120 120),Z796⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z3338,Z4129,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R u101 Z1901 101),Z3666,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z2385,Z3907,(R (R Z488 u66 66) u73 73)⟩,⟨(R u90 (R u84 Z901 84) 90),Z2862,(R Z4053 u100 100),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u90 Z1533 90),Z3432,Z4151,(R u90 Z1533 90)⟩,⟨Z2023,Z3722,Z2023,Z2023⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2170,Z3784,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z621 u5 5),(R (R (R u113 (R Z2537 u97 97) 113) u114 114) u115 115),Z3937,(R Z621 u5 5)⟩,⟨(R u7 Z1135 7),(R (R Z3179 u58 58) u64 64),Z4078,(R u7 Z1135 7)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z3574,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 Z2287 37),Z3833,(R u71 Z327 71)⟩,⟨Z768,(R u101 Z2742 101),Z3959,Z768⟩,⟨Z1210,Z3317,(R Z4112 u100 100),Z1210⟩,⟨Z1734,Z3632,Z1734,Z1734⟩⟩,⟨⟨Z441,Z2347,Z3880,Z441⟩,⟨Z804,Z2788,Z4002,Z804⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z3352,Z4133,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R u37 Z1911 37),Z3690,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z500,Z2404,Z3913,Z500⟩,⟨(R Z940 u20 20),(R (R Z2884 u52 52) u64 64),Z4057,(R Z940 u20 20)⟩,⟨(R u90 Z1539 90),Z3437,(R Z4161 u115 115),(R u90 Z1539 90)⟩,⟨Z2030,Z3754,Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2195 u44 44) u59 59),Z3791,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z678 u30 30),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3944,(R Z678 u30 30)⟩,⟨(R u71 Z1165 71),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4087,(R u71 Z1165 71)⟩,⟨(R (R Z1655 u92 92) u128 128),Z3579,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z2329,Z3841,(R u7 Z340 7)⟩,⟨Z774,Z2757,Z3966,Z774⟩,⟨(R u84 Z1225 84),Z3324,Z4116,(R u84 Z1225 84)⟩,⟨Z1831,Z3652,Z1831,Z1831⟩⟩,⟨⟨Z453,Z2367,Z3884,Z453⟩,⟨(R u65 Z843 65),Z2808,Z4009,(R u65 Z843 65)⟩,⟨(R (R Z1470 u30 30) u31 31),Z3385,Z4139,(R (R Z1470 u30 30) u31 31)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3710,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨Z515,Z2418,Z3919,Z515⟩,⟨Z1032,(R u57 Z2928 57),Z4063,Z1032⟩,⟨(R u90 Z1544 90),Z3449,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2035,Z3758,Z2035,Z2035⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u57 Z2080 57),Z3764,(R u1 Z36 1)⟩,⟨(R (R Z569 u28 28) u44 44),Z2439,Z3925,(R (R Z569 u28 28) u44 44)⟩,⟨Z1080,(R u57 Z3112 57),Z4069,Z1080⟩,⟨Z1588,Z3479,Z1588,Z1588⟩⟩,⟨⟨(R Z164 u20 20),(R u124 (R u108 Z2261 108) 124),Z3826,(R Z164 u20 20)⟩,⟨(R u71 Z733 71),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3950,(R u71 Z733 71)⟩,⟨Z1184,(R (R Z3232 u59 59) u64 64),(R Z4103 u100 100),Z1184⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3614,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u71 Z368 71),Z2340,Z3873,(R u71 Z368 71)⟩,⟨Z780,(R u50 Z2765 50),Z3972,Z780⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z3333,(R Z4124 u120 120),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3660,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u90 Z478 90),Z2377,Z3897,(R u90 Z478 90)⟩,⟨(R (R Z885 u20 20) u26 26),Z2821,Z4016,(R (R Z885 u20 20) u26 26)⟩,⟨Z1530,Z3415,Z4146,Z1530⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3718,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z2141 u44 44) u58 58),Z3780,Z88⟩,⟨Z602,(R (R Z2461 u44 44) u64 64),(R Z3932 u120 120),Z602⟩,⟨Z1103,(R u57 Z3123 57),(R Z4074 u115 115),Z1103⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z3505,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z2278 37),Z3830,(R u7 (R Z317 u5 5) 7)⟩,⟨Z762,(R Z2722 u49 49),(R Z3955 u115 115),Z762⟩,⟨Z1197,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4107 u100 100),Z1197⟩,⟨(R u50 Z1728 50),Z3618,(R u50 Z1728 50),(R u50 Z1728 50)⟩⟩,⟨⟨(R u1 Z405 1),Z2344,Z3877,(R u1 Z405 1)⟩,⟨Z798,(R u50 Z2771 50),Z3978,Z798⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z3339,Z4130,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3670,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u27 Z496 27),Z2388,Z3908,(R u27 Z496 27)⟩,⟨Z917,Z2875,Z4054,Z917⟩,⟨Z1536,Z3433,Z4152,Z1536⟩,⟨Z2025,Z3724,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2191 u44 44) u59 59),Z3786,(R u7 (R u1 Z101 1) 7)⟩,⟨Z652,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3938,Z652⟩,⟨(R u7 Z1139 7),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4079 u100 100),(R u7 Z1139 7)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z3575,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z2291 37),Z3835,(R u71 Z328 71)⟩,⟨Z770,Z2753,Z3961,Z770⟩,⟨(R u84 Z1213 84),Z3319,(R Z4113 u100 100),(R u84 Z1213 84)⟩,⟨Z1773,Z3635,Z1773,Z1773⟩⟩,⟨⟨Z444,Z2348,Z3881,Z444⟩,⟨(R u1 Z817 1),(R (R Z2802 u114 114) u120 120),(R Z4005 u100 100),(R u1 Z817 1)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3373,(R Z4135 u115 115),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z1931,Z3691,Z1931,Z1931⟩⟩,⟨⟨(R u27 Z503 27),Z2406,(R Z3915 u100 100),(R u27 Z503 27)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2885 u52 52) u64 64),Z4058,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1541,Z3439,(R Z4163 u120 120),Z1541⟩,⟨Z2031,Z3755,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2222 u105 105) u123 123),Z3801,(R u71 (R u65 Z127 65) 71)⟩,⟨Z705,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3945,Z705⟩,⟨(R u71 Z1169 71),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4089,(R u71 Z1169 71)⟩,⟨(R (R Z1657 u92 92) u128 128),Z3589,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z2330,Z3854,(R u7 Z341 7)⟩,⟨Z775,(R u50 Z2758 50),(R Z3968 u100 100),Z775⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3325,Z4117,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3653,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨Z455,Z2369,Z3885,Z455⟩,⟨(R u113 (R u65 Z847 65) 113),Z2810,Z4010,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3386,Z4140,(R (R Z1495 u89 89) u125 125)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3712,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z2420,Z3920,(R (R Z540 u73 73) u91 91)⟩,⟨Z1054,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4064,Z1054⟩,⟨(R u90 Z1545 90),Z3452,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u57 Z2067 57),Z3759,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2259824 ok2259824)
