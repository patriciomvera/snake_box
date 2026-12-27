import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 286725) (lf 1433647) (lf 8634112179769926238370) (lf 16107233392)) (node (lf 2214731785) (lf 531458844581576742) (lf 68727060930661) (lf 139649520484396)) (node (lf 121506840682645) (lf 114912455614661) (lf 2023635) (lf 16912449615)) (node (lf 125905424130181) (lf 6241689621) (lf 3211529) (lf 125905424130181))) (node (node (lf 4630814725) (lf 62126769446959) (lf 4353900032388126785574) (lf 15436284006)) (node (lf 14161240211) (lf 101717040758936) (lf 132507057823917) (lf 13423345728)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 17114783927) (lf 131956697071716)) (node (lf 127005875298467) (lf 14698569883) (lf 3178789) (lf 127005875298467))) (node (node (lf 84122371432581) (lf 97318390276241) (lf 62129454243881) (lf 126454307012636)) (node (lf 118207768879251) (lf 1581121) (lf 110621361578709332567638062) (lf 1753283)) (node (lf 123708011454621) (lf 14832738501) (lf 16980549853) (lf 123708011454621)) (node (lf 6789194545579406164104) (lf 1135030266232520908) (lf 3244363) (lf 6789194545579406164104))) (node (node (lf 112711552966797) (lf 417811) (lf 1080992019110461640) (lf 131952670539816)) (node (lf 828750302635278484) (lf 1613893) (lf 16175177905) (lf 1835208)) (node (lf 3020202019) (lf 123709085556937) (lf 17114603713) (lf 3020202019)) (node (lf 216197523944275980) (lf 15101321437) (lf 3252619) (lf 216197523944275980)))) (node (node (node (lf 1204357) (lf 3154468903) (lf 468429893160960036) (lf 11275534376)) (node (lf 11879456909) (lf 101717107957927) (lf 68727060930605) (lf 13423263798)) (node (lf 990879889489084564) (lf 936859236700815496) (lf 1728691) (lf 1835222)) (node (lf 30239724216359) (lf 135804116066455) (lf 3244303) (lf 30239724216359))) (node (node (lf 11074117765) (lf 62126769446957) (lf 131407143297191) (lf 92369446043676)) (node (lf 172051) (lf 1458346) (lf 139104127590605) (lf 15033958464)) (node (lf 35736342732817) (lf 1925325) (lf 974953) (lf 138553901154406)) (node (lf 8486322024707295297670) (lf 6241869853) (lf 3227943) (lf 8486322024707295297670))) (node (node (lf 110511187370117) (lf 132503030833297) (lf 7047258153) (lf 94569274638376)) (node (lf 100615985488019) (lf 4362469408) (lf 140203773485231) (lf 15302418532)) (node (lf 1335331) (lf 14832738445) (lf 572024230805094494) (lf 1335331)) (node (lf 8560118009301034123400) (lf 1135030266232406172) (lf 3260753) (lf 8560118009301034123400))) (node (node (lf 647199) (lf 12282388643) (lf 7449976939) (lf 105564659515436)) (node (lf 87421711769747) (lf 112713432342661) (lf 974899) (lf 16913072252)) (node (lf 2751766533) (lf 123709085524113) (lf 16175079617) (lf 2751766533)) (node (lf 130304007577771) (lf 1013431976714698912) (lf 10470088732) (lf 130304007577771)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 9003074085041039229092) (lf 1245251)) (node (lf 7674638256168252833928) (lf 9076626847213796245654) (lf 110016382146554406048989228) (lf 15033876534)) (node (lf 2214846487) (lf 1044949476249731208) (lf 1040503) (lf 16913186940)) (node (lf 10847144907794660253730) (lf 1108003719927611542) (lf 3211543) (lf 10847144907794660253730))) (node (node (lf 13221798021) (lf 91882494582086001678942224) (lf 9076843046387410583718) (lf 10469531676)) (node (lf 86321931657363) (lf 11946770586) (lf 1957999) (lf 138551351017536)) (node (lf 123705863954589) (lf 1925315) (lf 8523833451) (lf 139654889193596)) (node (lf 468396903785332744) (lf 68725718491165) (lf 3178801) (lf 468396903785332744))) (node (node (lf 110512261177481) (lf 132504104607889) (lf 128108608659625) (lf 13087604776)) (node (lf 7896026205551422750854) (lf 565315) (lf 1974385) (lf 16107724912)) (node (lf 11208532131) (lf 647239) (lf 572022031244836926) (lf 11208532131)) (node (lf 11745468587) (lf 140202833862875) (lf 3318163) (lf 11745468587))) (node (node (lf 1433745) (lf 3355738132) (lf 16040943787) (lf 11543371820)) (node (lf 14698127515) (lf 1026930679425286276) (lf 811059) (lf 1835087)) (node (lf 6778363941) (lf 14430134419) (lf 3162371) (lf 6778363941)) (node (lf 130304007577765) (lf 7181492323) (lf 12886007872) (lf 130304007577765)))) (node (node (node (lf 873787397950718084) (lf 1071953480082866342) (lf 9003074085041038983332) (lf 1695896)) (node (lf 10403094675) (lf 106115288719513) (lf 139104127639781) (lf 138550679928886)) (node (lf 6375596055) (lf 876623) (lf 8523800631) (lf 16107962480)) (node (lf 127004935774371) (lf 14967087323) (lf 3211553) (lf 127004935774371))) (node (node (lf 1368199) (lf 106114751783081) (lf 62129454243941) (lf 13892812828)) (node (lf 1237015) (lf 69823350956079) (lf 62129856897071) (lf 647235)) (node (lf 106113677893785) (lf 7315628109) (lf 68727664902236) (lf 106113677893785)) (node (lf 92919941079177) (lf 139103322218701) (lf 3350935) (lf 92919941079177))) (node (node (lf 95117487743109) (lf 8855301943827497287824) (lf 132506789388489) (lf 14362673192)) (node (lf 101715094462601) (lf 1614019) (lf 508967238012370992) (lf 17047249022)) (node (lf 15235113123) (lf 1695943) (lf 17114833121) (lf 15235113123)) (node (lf 15772016811) (lf 140202699612375) (lf 3309933) (lf 15772016811))) (node (node (lf 1695919) (lf 3355738132) (lf 62129722712165) (lf 125355869110316)) (node (lf 88521223397517) (lf 127008023060679) (lf 2007267) (lf 15435874383)) (node (lf 125905424130211) (lf 5570600981) (lf 3260675) (lf 125905424130211)) (node (lf 1062946280693907620) (lf 15369789603) (lf 1753223) (lf 1062946280693907620))))) (node (node (node (node (lf 286739) (lf 3288719399) (lf 1876069) (lf 16912539772)) (node (lf 3288473609) (lf 531458844581576726) (lf 62129722662989) (lf 105565330604086)) (node (lf 121506572181645) (lf 128106595147973) (lf 2023603) (lf 16913129596)) (node (lf 125905692565637) (lf 50583038361620) (lf 3227913) (lf 125905692565637))) (node (node (lf 10000343173) (lf 35737416605737) (lf 4353927054535982366758) (lf 16107372656)) (node (lf 7748434236364146507923) (lf 105565532782744) (lf 139104396091597) (lf 12885549120)) (node (lf 999887088878043286) (lf 1695949) (lf 16577781975) (lf 138553766936676)) (node (lf 127005875364007) (lf 999920078253867162) (lf 3227941) (lf 127005875364007))) (node (node (lf 92918464454789) (lf 132503030833321) (lf 7047274537) (lf 131951865233436)) (node (lf 100615985504407) (lf 4362584112) (lf 132507192090855) (lf 1835075)) (node (lf 106113677861009) (lf 15906480325) (lf 16980484317) (lf 106113677861009)) (node (lf 8560118009301034123428) (lf 1008927827197264028) (lf 3293515) (lf 8560118009301034123428))) (node (node (lf 918828891648401540) (lf 3691405347) (lf 1080992019110461608) (lf 138549740404776)) (node (lf 828746454143238280) (lf 6778626117) (lf 8892402629997261095088) (lf 15302459492)) (node (lf 6778298403) (lf 114912724066449) (lf 16980517089) (lf 6778298403)) (node (lf 486415151055273996) (lf 15101321425) (lf 3187075) (lf 486415151055273996)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 486445941139210276) (lf 11543969836)) (node (lf 11879456905) (lf 828762948696850582) (lf 68726792429645) (lf 12214460470)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 1108019663920054450) (lf 15302574180)) (node (lf 56628540153895) (lf 1108007568553951430) (lf 3260687) (lf 56628540153895))) (node (node (lf 13221601413) (lf 35737416572945) (lf 9076870068535266394310) (lf 94568469331996)) (node (lf 1946329093) (lf 1458330) (lf 139104127590573) (lf 125357211287616)) (node (lf 1297054836638056464) (lf 1794255) (lf 8523849851) (lf 139653412798566)) (node (lf 1384489) (lf 68725718605853) (lf 3309863) (lf 1384489))) (node (node (lf 110512261111941) (lf 106114751733905) (lf 7584161833) (lf 100066832859176)) (node (lf 118209782145171) (lf 12953526449) (lf 140203773452463) (lf 15435874371)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 572024230805094462) (lf 2617548835)) (node (lf 8560118009301034107016) (lf 1826911) (lf 3211615) (lf 8560118009301034107016))) (node (node (lf 647215) (lf 12282388627) (lf 7315742763) (lf 11543273516)) (node (lf 10671595675) (lf 125907571875973) (lf 1007715) (lf 17047289982)) (node (lf 6778331173) (lf 132505178546321) (lf 139654890127584) (lf 6778331173)) (node (lf 95119232770189) (lf 1859683) (lf 11275395112) (lf 95119232770189)))) (node (node (node (lf 1335443) (lf 11745452199) (lf 8707908163813707907236) (lf 1597592)) (node (lf 1204243) (lf 1107986675685179542) (lf 110016824868412175078228012) (lf 125356540198966)) (node (lf 4228128799) (lf 647245) (lf 974951) (lf 17047404670)) (node (lf 10847144912193109418018) (lf 1108007568553853078) (lf 3227927) (lf 10847144912193109418018))) (node (node (lf 7231862348606289805445) (lf 97318524526761) (lf 9076870068535266164902) (lf 13087506460)) (node (lf 86321931657349) (lf 35738356211759) (lf 62129856929895) (lf 139650862661696)) (node (lf 106113677910169) (lf 1925339) (lf 8523833435) (lf 106113677910169)) (node (lf 468400752277372936) (lf 139103322218715) (lf 3260721) (lf 468400752277372936))) (node (node (lf 110512261243017) (lf 7084346957107568115856) (lf 132506789404873) (lf 13423149096)) (node (lf 101715094462613) (lf 581699) (lf 62129856946225) (lf 16912449603)) (node (lf 12013838499) (lf 778319) (lf 17114718431) (lf 12013838499)) (node (lf 11611234467) (lf 140202833862871) (lf 3342687) (lf 11611234467))) (node (node (lf 1695889) (lf 409636) (lf 15772442795) (lf 13892943916)) (node (lf 14698111123) (lf 1026932878448541828) (lf 679987) (lf 1835215)) (node (lf 6778298373) (lf 14698569875) (lf 3195139) (lf 6778298373)) (node (lf 130304007577741) (lf 6913024035) (lf 1597575) (lf 130304007577741)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 1892455) (lf 1753240)) (node (lf 12013707411) (lf 101717107875993) (lf 130307900350637) (lf 139650191573046)) (node (lf 10805829787) (lf 745539) (lf 7986798647) (lf 16913268860)) (node (lf 100617059377319) (lf 14832853203) (lf 3244321) (lf 100617059377319))) (node (node (lf 1630343) (lf 132503030849705) (lf 7047274597) (lf 14362574876)) (node (lf 152834129715218) (lf 69823350956063) (lf 69826572574767) (lf 1695811)) (node (lf 123705863938201) (lf 14027432133) (lf 8389607532) (lf 123705863938201)) (node (lf 97318121824393) (lf 123709890863261) (lf 3227975) (lf 97318121824393))) (node (node (lf 95118293082253) (lf 1466419) (lf 132506789388457) (lf 15033761832)) (node (lf 101715094446217) (lf 1630403) (lf 508966138500743216) (lf 1638479)) (node (lf 8338730055520019054755) (lf 1827023) (lf 17114833089) (lf 8338730055520019054755)) (node (lf 15771984035) (lf 140202699579551) (lf 3211631) (lf 15771984035))) (node (node (lf 927837191354318982) (lf 294932) (lf 68727060930667) (lf 126455380754476)) (node (lf 121506840682651) (lf 7896134315035445444742) (lf 2007251) (lf 15436734566)) (node (lf 125905692565667) (lf 761925) (lf 3293443) (lf 125905692565667)) (node (lf 1062946280693907596) (lf 15772475619) (lf 1835143) (lf 1062946280693907596))))) (node (node (node (node (lf 1161964990027153412) (lf 4228259887) (lf 486445941139456068) (lf 17046757502)) (node (lf 3288604689) (lf 531454995955236886) (lf 62129722662957) (lf 12214362166)) (node (lf 720662262378037388) (lf 110514274869385) (lf 1859795) (lf 17046683727)) (node (lf 1368103) (lf 135804653068487) (lf 3162383) (lf 1368103))) (node (node (lf 11074084997) (lf 62125695672361) (lf 4353927053985891008550) (lf 16912679036)) (node (lf 1220629) (lf 12013887643) (lf 139104396091565) (lf 13893107776)) (node (lf 1318945) (lf 1679555) (lf 16577781943) (lf 139653278580836)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3309861) (lf 6715398561535624495238))) (node (node (lf 110510650499205) (lf 106114751766673) (lf 7584161893) (lf 138548935098396)) (node (lf 118208171548823) (lf 4362584096) (lf 140203907735783) (lf 1835203)) (node (lf 123705863905425) (lf 13758931085) (lf 139104597410012) (lf 123705863905425)) (node (lf 8560081976655523119240) (lf 1135030266232520860) (lf 3342667) (lf 8560081976655523119240))) (node (node (lf 385041) (lf 3691405331) (lf 1080992019110232232) (lf 139649252048936)) (node (lf 828750302635278472) (lf 6778560517) (lf 1007735) (lf 15436677222)) (node (lf 3020234789) (lf 132506252353741) (lf 16980517057) (lf 3020234789)) (node (lf 97318390292645) (lf 15101321377) (lf 3219847) (lf 97318390292645)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 130307497435301) (lf 12215058486)) (node (lf 11879587985) (lf 1107986675685277862) (lf 68726792429613) (lf 13893025846)) (node (lf 990878240020267148) (lf 1044945627757707400) (lf 16980549861) (lf 15436791910)) (node (lf 56628540203047) (lf 999917328870719638) (lf 3293455) (lf 56628540203047))) (node (node (lf 11074183301) (lf 62126769446953) (lf 9076870068535266394278) (lf 100066027552796)) (node (lf 237589) (lf 1392794) (lf 130307497500845) (lf 126456722931776)) (node (lf 88521357631641) (lf 1925327) (lf 8389615723) (lf 138554572243056)) (node (lf 216195324652584968) (lf 8389369933) (lf 3195179) (lf 216195324652584968))) (node (node (lf 92919001391241) (lf 132504104607913) (lf 132506789404901) (lf 105564391079976)) (node (lf 118209782210711) (lf 12953460897) (lf 8855513644349823500462) (lf 15436636262)) (node (lf 6644080675) (lf 1695823) (lf 572024230804963390) (lf 6644080675)) (node (lf 1400875) (lf 1576312102422429726) (lf 3244383) (lf 1400875))) (node (node (lf 1216014783430770704) (lf 1466531) (lf 16040960235) (lf 13087637548)) (node (lf 10537361555) (lf 125907840311429) (lf 1007667) (lf 1753167)) (node (lf 55528088969221) (lf 1728595) (lf 139654890127552) (lf 55528088969221)) (node (lf 130303739125925) (lf 6913040483) (lf 11543830572) (lf 130303739125925)))) (node (node (node (lf 1597587) (lf 16040452267) (lf 9003056068993060733092) (lf 1638552)) (node (lf 1543675923) (lf 1107986125593821334) (lf 132507057873125) (lf 126456051843126)) (node (lf 6375612447) (lf 630851) (lf 974903) (lf 15302656100)) (node (lf 96218610196643) (lf 9076798001593970114710) (lf 3277079) (lf 96218610196643))) (node (node (lf 1122439) (lf 106114751783085) (lf 9076870067985174806694) (lf 13423050780)) (node (lf 83572884127876) (lf 35738356211743) (lf 69826572574827) (lf 1638467)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 2072701) (lf 123705863954585)) (node (lf 468400752277356552) (lf 123709890977949) (lf 3211583) (lf 468400752277356552))) (node (node (lf 7379454313395251101828) (lf 8855234388183685070992) (lf 132506789404841) (lf 11274936360)) (node (lf 88520954929289) (lf 680003) (lf 508967238281003088) (lf 16913031292)) (node (lf 11476983971) (lf 909391) (lf 140204243271902) (lf 11476983971)) (node (lf 15772000427) (lf 123710025162911) (lf 3195245) (lf 15772000427))) (node (node (lf 1302663) (lf 409620) (lf 1071986469458690218) (lf 14362705964)) (node (lf 981871590655615122) (lf 1630279) (lf 549504032302579762) (lf 15301640271)) (node (lf 88255274378863047984037892) (lf 981902380672499858) (lf 3227907) (lf 88255274378863047984037892)) (node (lf 130303739076749) (lf 15504023779) (lf 1638535) (lf 130303739076749)))) (node (node (node (lf 2483200005) (lf 35737416622125) (lf 4353927054535982596166) (lf 1835160)) (node (lf 10403111059) (lf 106115288604825) (lf 139104127639725) (lf 12885450816)) (node (lf 10805829783) (lf 876611) (lf 17114783975) (lf 17047486590)) (node (lf 127005338443943) (lf 14832853147) (lf 3277089) (lf 127005338443943))) (node (node (lf 1122313) (lf 132504104607919) (lf 57731273498665) (lf 15033663516)) (node (lf 87421443301523) (lf 69823216672799) (lf 69826438291503) (lf 1695939)) (node (lf 106113677893777) (lf 14832771277) (lf 8389607516) (lf 106113677893777)) (node (lf 101716168335497) (lf 139103322218653) (lf 3342663) (lf 101716168335497))) (node (node (lf 95118293049477) (lf 450611) (lf 128108474212521) (lf 125355600674856)) (node (lf 6789122479188201341064) (lf 1728707) (lf 16175177961) (lf 1695944)) (node (lf 1351717) (lf 1958095) (lf 17114734817) (lf 1351717)) (node (lf 1053937981860438178) (lf 8265145767599913156766) (lf 3285391) (lf 1053937981860438178))) (node (node (lf 1187857) (lf 1499191) (lf 68726792478821) (lf 131952938975276)) (node (lf 121506572230805) (lf 8486430125394151096454) (lf 2007219) (lf 16107044943)) (node (lf 95119098552453) (lf 761877) (lf 3326211) (lf 95119098552453)) (node (lf 1062944631225090188) (lf 15504007331) (lf 15301927012) (lf 1062944631225090188))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 486445941139456036) (lf 10470227996)) (node (lf 5436088337) (lf 531458844581478422) (lf 68727060930637) (lf 13087719478)) (node (lf 8117288054694580748428) (lf 1044949476249747652) (lf 1859763) (lf 17047347326)) (node (lf 30239321546787) (lf 122609976533143) (lf 3211535) (lf 30239321546787))) (node (node (lf 13221568645) (lf 35737416605713) (lf 128108608413863) (lf 17046896766)) (node (lf 1946329107) (lf 11946770586) (lf 132507057627309) (lf 14362869824)) (node (lf 35736342749213) (lf 1794253) (lf 16577650871) (lf 131956831289446)) (node (lf 8486285992611741450374) (lf 8389369947) (lf 3211559) (lf 8486285992611741450374))) (node (node (lf 92919001325701) (lf 132504104607917) (lf 62129454227497) (lf 139648446742556)) (node (lf 118209782161559) (lf 35738289045536) (lf 140203773485287) (lf 15301640259)) (node (lf 123708011454617) (lf 15906611405) (lf 2089087) (lf 123708011454617)) (node (lf 8560118005452542083208) (lf 1135028616763637916) (lf 3244369) (lf 8560118005452542083208))) (node (node (lf 647185) (lf 1499315) (lf 1925227) (lf 100067101294636)) (node (lf 828750302635262088) (lf 125907840344261) (lf 974947) (lf 16107765872)) (node (lf 55528357437477) (lf 132506252353737) (lf 16980385985) (lf 55528357437477)) (node (lf 97318390292621) (lf 15101305041) (lf 1245319) (lf 97318390292621)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 9003074085041039229124) (lf 12886147136)) (node (lf 14027202705) (lf 1107986675685277846) (lf 68726792233005) (lf 14362787894)) (node (lf 990879889489035404) (lf 1044949476249747592) (lf 2023543) (lf 16107880560)) (node (lf 10846928735012546469922) (lf 1108007568553951382) (lf 3326223) (lf 10846928735012546469922))) (node (node (lf 13221666949) (lf 62126769446929) (lf 8781695141208057757862) (lf 105563585773596)) (node (lf 172037) (lf 11946770586) (lf 139104127393965) (lf 131954281152576)) (node (lf 106113677910173) (lf 1794243) (lf 8389615707) (lf 139654083887216)) (node (lf 468400752277372964) (lf 8389369885) (lf 3326251) (lf 468400752277372964))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 128108608659657) (lf 11274838056)) (node (lf 7895918115861830975622) (lf 106115221553312) (lf 9372026984762365821102) (lf 16107044931)) (node (lf 2886000675) (lf 663631) (lf 572024230268092478) (lf 2886000675)) (node (lf 1342130966160039970) (lf 123710025195735) (lf 3277151) (lf 1342130966160039970))) (node (node (lf 1302673) (lf 1466515) (lf 15906726059) (lf 13423181868)) (node (lf 120407060603027) (lf 918844288368394372) (lf 811091) (lf 1753295)) (node (lf 3020201989) (lf 14698602707) (lf 139654084690112) (lf 3020201989)) (node (lf 130303739125901) (lf 7181475939) (lf 12214919222) (lf 130303739125901)))) (node (node (node (lf 1597603) (lf 16040452263) (lf 9003074083391570215076) (lf 1245263)) (node (lf 10134659219) (lf 106115288719529) (lf 132507057873069) (lf 131953610063926)) (node (lf 4228112407) (lf 745551) (lf 8523800679) (lf 15436873830)) (node (lf 100616656707747) (lf 6376104027) (lf 3178785) (lf 100616656707747))) (node (node (lf 1237127) (lf 132503030849709) (lf 1908841) (lf 10469629980)) (node (lf 85771907383428) (lf 69823350956087) (lf 69826572574823) (lf 1638595)) (node (lf 88521223381137) (lf 7315529805) (lf 68727732019293) (lf 88521223381137)) (node (lf 97318121824421) (lf 139103053766813) (lf 3277119) (lf 97318121824421))) (node (node (lf 1155085) (lf 8855301943827497320592) (lf 128108608430249) (lf 13892911144)) (node (lf 101715631349911) (lf 811075) (lf 508967238281003056) (lf 17046683715)) (node (lf 12013854883) (lf 1712335) (lf 17114833137) (lf 12013854883)) (node (lf 11745452195) (lf 140202833862815) (lf 3244397) (lf 11745452195))) (node (node (lf 1695903) (lf 3355738132) (lf 1941613) (lf 15033794604)) (node (lf 1286173) (lf 179225630400578) (lf 2023669) (lf 15302516836)) (node (lf 95119098552483) (lf 6241804309) (lf 3252619) (lf 95119098552483)) (node (lf 792728653582860428) (lf 15772459235) (lf 1695879) (lf 792728653582860428)))) (node (node (node (lf 4630683653) (lf 35737416622121) (lf 4353927054535982596134) (lf 15302066276)) (node (lf 14161207443) (lf 105565532897448) (lf 139104396091621) (lf 13087801408)) (node (lf 10671579287) (lf 876635) (lf 17114783959) (lf 126459138850916)) (node (lf 127005875314855) (lf 14967070875) (lf 3326241) (lf 127005875314855))) (node (node (lf 145136608681988) (lf 106114751766697) (lf 7584161895) (lf 125354795368476)) (node (lf 100615582834835) (lf 11732696719070564040734) (lf 110620845065368920025317422) (lf 1753155)) (node (lf 123705863938193) (lf 15906513101) (lf 8389492828) (lf 123705863938193)) (node (lf 128105521160329) (lf 139103053652125) (lf 3195211) (lf 128105521160329))) (node (node (lf 112710479093893) (lf 417827) (lf 132506789159081) (lf 126455112319016)) (node (lf 720660063086346376) (lf 1859779) (lf 132507057856721) (lf 1753288)) (node (lf 2751766563) (lf 1513254010252525584) (lf 17114734785) (lf 2751766563)) (node (lf 1417261) (lf 9371954918371161129118) (lf 3309935) (lf 1417261))) (node (node (lf 2214731789) (lf 279253416822489110) (lf 68726792478765) (lf 138550008840236)) (node (lf 121506572230797) (lf 8486466157489704943750) (lf 2023651) (lf 16107823216)) (node (lf 125905692598437) (lf 565269) (lf 3350935) (lf 125905692598437)) (node (lf 1062946280693858444) (lf 15772442787) (lf 15436144742) (lf 1062946280693858444))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae3b586ea8f530a3c14680c30f511dae1d287bd0a7a14fc295848d0c4e1c9422c875f0cca0a74029824d0ed521460cd828c909f04e40a383c4909b00b405b483790720e9441b88350e5d20de1d28836909710fc3724849833e1f9430f47ff8a221ffa3b9c52305f20fd4215839309621dca423c17102ca1972422c2d905b60c1a3c4c1651021092e12587889083031c072483990720e944228561108121162ae8838908701340484841906e1aba20cc41909f2104a41fc325065e0f0241ec19d099610b241dc7bd04e520e641c86a88793204434843c587920c9c1e248398abe20e2270c04b09c120e61d28719106f122429f48358a5614f2419c3f5103520c63de8274905f097429e882d86fa09d2415c1d303ed20a60e9815a904f05740bb817d0e9a006405280ed02112096295854c9047016c41147c389fa1ecc3e18823826e043a2b8c5e30ae20012410c2030501207e0cf881d80a607222c1c5e10b05206e28e84c508551e3e14b878e8b8b1714190481982d6111c0da481784ba0a1240ac0b301620062409c0530619204612e8272901f05ac3a6480d848a08d403d45878b0e01b2138c16b04e1202e1f6841c9013088c164477f82e21dfa403c19f0519201628a869a8b8317041904803818e0e42400c0c7051d1ffe289872a8ffb031c14d828e8ff7114420847f980c2043a3fbc7430c8d1fd610d82ce8fe7049416440d581aa07023f8c19705191fbe0c284208fdb01840ff47eb85d610523f4c1d503f91f9e0c081c7082210541a1802705dd1da609a87688fcb0fd429182f9089e10c23abc51b0ead1f8e20384eb0a751f8621e818b035d1f7613382aa8f9f0d1c23783348f330e7407a45b780da0afc2c585dd0b6d14a6240853a89c306040e34389830605ec00c40d78c7a10dc31c863301ae18ec17c85230712190c1b38307061e1034270833509860fec21544e185ce18fc224860700a618a2206c3cf07cb0dbc1c543898a460be421b86390c6617a4222844b0c7e18a41fa8431033206743038053061e0c341b482eb00f600641ea837107150e1e061807a84f30974141419584ba1d6a06bc6410c7618f421f864306ce10ec31f84430c5214a421b86390c6617a4303805306220b9c17580d709f614141b78371066a006424a81790821035e21b863d06ce014c18882eb05ce0c3c31986390bd209e40ca84f70a1a191406b83cb07a60e1c32383e50a5603942b4829b0c5e18b415b854c81af0d9c2f4838f018a035c1f487cf070b0e9429e40d780a6051406b879884f313fc1fc83f700320cd406083cf071d065621b863d06ce014c18882eb05ce0c3c31c86330bd209e40ca801901820e241c283e501be026c285423b847601ea1c4c36707d20e3c2ae8569024a149c323862f0c5a0adc162419582f2104424a8335079e0fa42708135028a06540e242798c7a0d9c029831105d60b9c18786330bd20e9413c8477093e103432283c707320e743ee80190fc20e24285815709c207123f0c38f0a3e191c3efc52b0a711f76060838f0a06149c051862d0fb702943a74279874a18f41b3805306220bac17386330bd210440ae8179003203043ed8645078e0e641ce8279071e029428180a28fb7158c31e47d9898a067c2164251870e0c2211ec251047a01ea3ebc0c705f20e423eac3ed080d1f4e17f845705f51f46155839f0aa91f3e2b1855d0c8a14ac32347cd8a5614ea3e5c46d099e085415447c985b20b7c20b47c78106020416343df82420e7c1ef455183d607440878137025a01ea2a7c55109ca153a3e2c4e909da15323e1c4fd0f83016c3d947bf827204ec354427984f21ef6276853c8f671ecc3ddc1d105511ee60e887b0847308e416747b78b7e0c823dac0eb024511ae3d2846b0f670aac3d8c0eb00f51ebe0e982ae8f5b04ec06f47ab84ce1d9a2bfc57f0b8911ae058801904da075e0eb82a883c707840f1846b039d1ea60cd807a8f4f04ec07247a584de09b400c47a382f2071a3d0c4ab08211e7e0cf81c68f330d9c187835900f608ec0e481cb042e1e623cec2f90a460e423cdc52b091a14ea3ccc36709c610341884429885215523cbc19704d20a423cac01905b20b6c18647938a2a1e4612e8280832b065403d478f83360a4e145850305251e360cb826905151e2e1ab8359061d1e2611c807a8f0f147c1c747858f0a08fc12186ae8f0b19a4126867c8f0705fc22e81c48b5b17942d6478186ce0c3a3bfc3ed087610223bec5590d511dee09080f48ef301b419085870bca16fa3bbc2b705851dd61fa845108591dce1e585488ee3062c20f476f87760ed419a476d875e14f23b5c27302ba072a3b4c14500f51d9e07582aa8ecb146c20f84f105091d8e02d81fe8b1f01b42bf858e8ec30574139475f82ca09ca3aec05b01211d6e0b882728eb305540d4475783160a0239ec51b0e791d560b582728ea7059c2034577800a01b42b985e50b0d15d600285770ae91d463a186348e9f097413a474d84ba09da3a5c171080d1d261718747800a0c842ba85e10b811d1605282748afb00142bf857c8e8702b413a45b180da08c42c285e30b611d0609f813100f51cfe22a819f03910cc619880188e7b062c20f84f105011cee0c684b9083d1ce634a843f0d2d1cde39b871f087e1c8239bc44508761c9a39ac693088a1a5a399c2290585) (ReplayFast.packedGroup 6 0x7dc07880ed08de02d419a8023067f0cfc04847a583f207fc0e9805d00321e94402c0ed05551546341869f0be215442ed87bf1009176e0f385da900b17c434f80750ebb1d740874237849208dc03d47f78172061414245518f7e15423aec0b1016600643d2837383a60aa207fc37301fe1d7402e81eb10a91d76436810a81ff016c41181fb016202cc07f455184ba17c4352869f00ea1d743dc815d0aa209da3aec5f10d3e01d43ae47b986e61dac3b7c05d03de21523b5c10b0f7207da3aec05b1046029405880b30e9a00640ae882a86e707fc02d83728aa3029408785510bb7017442a437383fe07e43f6805d03a2074c0ea87a500f6006419a80eb016202f41b980a28b7f013c3ae45b386d20fa21e2c321097e16fc2f285da87130d9c1f440db814a201206bc5b30bba167203ac76b01ae01d433480db071218aa06dc3a501b60f1416585350ede15ac290826710d20a3415483c10422055419481dc8edf17b433987ab04790f163058535109e022e14c82ce80eb01d41e2808a8ea3149c066828e86930d1c1a481fa878b214c29a83c5074a15842c2864688d700dc01c86050a420a521c4c0ad10c1022e03a83a50b0a18ba03ac0d701161dbc03a83a508d503f6063838c80eb01d42f9875080eb1fdc03a8299071101d60a087f7046a09141f0883700ea03f41c4483780f62056133803700720a2a07ec0c3024603f407047f782820b3c14c87cf8c32184c3a8476f81ae022c352869f0ea3167c3b745e380a6039a2cfc26709dd15fe13387b2820318240b5861e8117022c06b85fb0a6a099c4338101048a1eca1c2c16b0e41040629a8101059e0a6430e408b8a6a035c2f8808a81ff074c00c408b84ce219c41f82a905561ecc43481d30f9e03ec07e80ff01da0f0400c8341067a0e140f2808b00650e161c281fe878f128420c4385804a0f1a06bc76b01ae19a41c2857e86ff09743fb40d786fe035c30a437f81ae0dfc3444585815a20c21bfc5850afe035c12e8535109e1d4435b85f50dba0dfc11a824510290dfe36e86b70ede17d40ea88570b3e07dc23b84970936057437386e3088a1d341bf840a8b3f1dbc0ea885703f5161606b86a08aff035c3704501864215fc2cf4463853a0b3a080c13d020221ba0dfc1bf00d90e6628f8554837f16142f1859681af1dac41b839901ae182c0df860d04ba1d0c30341bf837e179c30c8389848a08d40a0807b01d60ab40ea81e70ede041400a800d016906fe2f3814110ea18640a082cf07ce0e2416c82db108a06fc18443898ede075415682a901fe1e940be81f681af035c1c240db81b614f21c2c38501b714ac2b0868081af035c2b0810281af0e241228463074a036c11f846b046a158443e825d10f21fdc3a180d70bd201ea06bc63b07aa18a406b863b018a14041c64463874a11ac23147af89621362235c5610725118e1c48235048a14d442783a508d61584231446b81ee17cc235446380f6118c3d7438987120e942b0887b10fb20d434d487b84ba214c3fb48798e86190a280c2f505f219040c584b708450e2607b83890be617dc235c85f0ede03f40ea82ac872720d438343898a6a213c1da83e710f20b3c14e83e10ac2036c1d2887d07120d6437f868d0cae1c1c377825d0a5614e424086f7071a0364069887a871b0e34280839287130e24059846a90fb0b6416e82db0d820c2406c838c90f71eb43c580b9089e0a140c586fa88c720d436c43898ede075415682a901fe03ac07687a503ee00941c480310f5a0c2418880d105f2118a43cc04f078d21de29182f907250e6630e876b073219da2c5c18503161f9433d43998a6a20dc427876b01b60e642c582350a6a219c41f83c50bf6205603d87af81d60ab40e981e7102a04122c5c5fb106e14d4427876b01b60e643d7439b8bba162a1ccc535078a213c122804f00b60244167833d0ad60f041cd839d0732041406987870e1121d615082ce81b715a406d861c90df0f14433886f01f604bc03d883b83a20ab2402c15d0e99040e288880481b714d42b48867107e0f14081803500921e9406d87670479075e0b5867881b714d41e28049107e00d43d2886907820d24027884f10ce0b3c06d810501d603b403d81d70031040e2b486770ad220ec29a884f078a091c43a80370bde17ac06f80a502061d340ae816b03fe12842fe48758a6a213c12383c50eba1ebe41f83c510de02c407e80b300321e943d7486f907e0f14435886f10e70d1c1e0487184ba1d5a437c867107e0f1443583c106920414436c7b903f521ae1ce8869020a01743d24869873a0aaa433c32306560f02432c5150d1d1d761b5875c90770e94126845f053a072c0ae883a90c7016c08243c781220d2402d83c685e70b641794861874a20c242fc037006a17a43d685e690bb02b43a7485b84ba1d523d8c2ad046a09143d8485982ba204241bc8370d060a7c3a7860f015a18bc052876b0cd21a9434f86a907760ed409d833501ce01242f8869f03aa21563d282a8906f1a0c41b876b0cd217c4352869f0d521d3c056862f07760ed419a885503aa1e9402e817d03f9215e02e80ff0f4a0aba42ac6a50d3e02b431783b5066a13be0ea82a886f313bc1bc8408907303041c7483788ee0e9429f441382fe0fd4209476b874a20e441b876b106a1aca3b5c3a5106a1daa429c3a51069)) (q (ReplayFast.packedGroup 6 0xae416148af80ba043a456c453115714941fe81a1085922a60af846e8bb3124419085d8829b053427a48a7875a121c29c48a587ea113c20846718ce219ac3bc48a38dea1b1c3bc48a180ba00ca44fc1b5029606ca44ec1930365226e030834a8907120c2c648998e06005c00680150bf9128e44b84a2906f12942578836912f127c25488378dfe005c00680150031128e39086f70946005c00688369107129444148958cfa127c33c4893844a08b4334483f82d620fa448c6c10b81223e11682c8911b08b4161401b835e006c0d9488b8ab6159c38e477d8efa1aca443c88711131cbc2b1871c910f15642ab8718910b0d3c1aa84d8910712ac39042df85ba0b7c28548818ace159438c43dd8a46113c1ee487f895621f6286854490f7172c1e64879822604542a642d586aa0d4c2a440ff85aa03fa43ac657001a005c00a85d490df12dc28b854888f312d423c84d690db0b9c227840e90d712642a2482f8d4a20ba3eac00d0fa9075e0b281d690cf059413d486185720aec2bd48578d1a005c00680150be50f7617c83f50fca10ac10b83dd034a11b40a8841090ab02bc3a345518a2e1542427c51b031610f41f68420907b19cc33e84a3102700344094837802a1782417c017002a00342f84553871a0e442a98505085520ae1c6838f00760dbc1b8801705b9209e1e582f50719204e00a80170ba11fa6282838a8fcf088c16147d5802e00542f247d3882a10441a182ee8f971474263842a8f931c54224865a8f83195432785768f6f047c04e80d08db3088423d87788dab061414280b901be06f407043978a56209416282c30a7a04541cb83cd010a163c2e946d1898e0fec23a46cd84ce074c0bb819702b613fc14646c98532118c1678235101a030c1454463847e118a145c26705160a3c29282a903a6069a277c26f09de0052128c25107d10cbe137826d065d1b1607887dc8d83097c130857481e703cc15546bd84ce0aa2021c04301211ade28182aa8d3f197424086608d0f14fc29d83ab076214b42e0466d8c5205ac31f465184de0aba217c42f09fe10ca079c0f3065d18ce0e881d30b7201ea300c5710aea16842e0848b02e9006630080188c2717ec35b45fd8c061a7a2fac5e70c2517ce2f786868be317c433645ed8bf219422f4c5ff0c6517962f485e48bc317f42f045dd8c0a17722eac5eb0ba917462f685d08b9317d42e444cf86b2133a19ac5f706690b6e01d82da880300e420042ff86b20bfa17dc35905f50bf61ac82fc8b7317dc2dc42f786a20b4c17b43358be60cd200bc017066900360068334802b005419a40198da2006235bc6c500311a7e36a80188c27184c00c46878d0e0062336c69f0031194636080188c671b3400c45e58c6600622f0c6c90031177636c80188bab194400c45d18cda00622e4c6b7003116e635e8018865f0cbc00c42db85b6006216ec2dd00310c96192801885b30b6400c42df85be00622d7c5b90b5d0c862e8832080db174403640058ba200122bcc5dd0af1170e2ee85c88b5317842d445a38bc2168a2c9c5e10b2516ee2f085ba8b1b17943db446f8bca11ba2c4c5e50ba90c862e1832080db1634036457b8b1201b2002c57b000915e62bc80048ee7113c3b947b9865e21aa3d4c29b0f511ece00687e6878b0d541e2476f86ba1f2a39dc51b0e751db628e883c88271144209476b893a1fa23acc43b0fa9133e16d87d2899b099c3dd44c186aa130225fc355097d0f361a983cc86bf0d3c1af42ef85b20bba02ac03500a9033e01b80ce81a300dc068440184261d620d3c039034d0f7e1ae84cc834b00e40d241a9807206a21bac2dd06e90bc616c82f087bb0d74267439b85be10021cac35b07b90bfe16d82fe85f70b6c17d42fd85b60bf205ac35b07bd02361ca86ee8117023405a808b0c3a181c2b083af106a189a06dc52305f210aa045c08d011602d406d852b07361db431645db85f2204a1cdc52b105d0dfe1cd806c81b7023405a80db0ac218f442e869081b70dfc34d40b581b6186405a42a78a4215520f5c26104be05a42ba40b583d6036c03a82a704ce005400680b50f82043a2b9c08709b107ae0f580db0c3108660ce821888df15cc00241eb81b6023403a82cf0542176c343846f106e05f40bb81eb003203b415645db80ea036c30985da8ebb010c0e045db904e11ba06dc07501b60d5c1ad83e90de5036e046808b01b5154625b854a81b7023403a82cf053a176c2b080da81ff0b5c27a40db8eba03fc343865101b6154440840db80b6208c06d81fe8ebb1d743b5868710551dae23b876b0f9a1b623b5c76f0f72036c087475d90460294415874f0d0d176e03a85db0d8a03fa2edc6c5105515460ae816b03f21b240e887c900f613f43b3408d8ed61ecc2ed808d0aa217c4352857e8bb71dac34f85510b3e1a9403a85f10f66176c08580f1066a03b408782670eba02d4017857f011e0d2c0f482a88ebb17c43d980750d3e176c3ae47b38f66183a3d2c4f1080d0a9e133859f08de20dc03081eb066a03c4153446f8f4a1dbc2374845875e20c241bc10f021600b407680b4885310a414a47b3906e15443b582670be21a9409b87b2906f1dac2f886a50d3e01d441b483f880e13c413b483781fe20ae3b7875c8ed718bc2c2c3af0b091546341855110ba18ba2a8c5510c1d11be3b5810f0216) (ReplayFast.packedGroup 6 0x104227fc17b09fd18ce1ad835d0aa9160e05f82908923149c400431f863e1c0c37985630dfd05ee0c1817b0b7110be0fc81ff00ba18ca1c9c03f0b0615ea18fc31f0ce61bfc47b86f708b21b7218fc42f0dfe0e4c3798931063e12442ebc0af04f512460b981690dee116c32b431f907a1c1c3e683390dfe077c35d895504ea09ec36085d712a60c7c248816b0eb1254e2e6852b0d760d344a94955874a0cac196835706b60c8c05686390c3204ec1f449538b8211a42a5854905760f321c9c6f3107a0e4a4a7c7e9086924c6288855d0e0d20f62ae86fe906f062c13f47598cae117c36e44dd82fa24c2217c6a5129e1bfa1f5c165035d077614c81678a4e031c46241578dfe13740ee816708ee0d641ae88370dee11243ac86fb02d6055c292842b07d6101a0abc42f035601e40d2815705511d6637b816b0eb21bda41bc4770dfe0cac4458952836305ac0d841dd8dfe07741958837107a125a49cc0950509077632b84770dfe254c37f81dd127219cc0b3847706560cb4251855712a92566029878a92ab1c1c288818512aa067c0b8895e92ab1c1c352868d056e0a0412d82a892a3089c3bc49398abe1c1c2b289390e05077633986ff03ba1c0c41ec47712a1077637f895b0df60cac19689590945059e37f832b065a255441b883d094607740b34753854e1a320b3c47712ba195c0b38753085e257a3a9c65708ee1d4a4afc7590df51d4e21b88ed0ea525764ac86fb12b71154217495988ee255e0b8875892ab11dc37f89538e0625463e687070aba1bca4a7c5690de5009e01386dc929b159c37949238316248a143c16b0e3d09fe14384e904fd252e27884e7050120a60cc8828870b0e14330494982f625140fe49478cb608b438c4945893612b400b4439887210f438f84410e4110f621e84470e4d10e632e86610872197a4a1c4e50a75250605586c0927f12ac2a2493d90d6151425488569277169c0c9493988ee1f3249bc0f1021524d62b48690926703ac084493180ba07fa497c54d041e1522496c1d103ed24ae07882aa90730dc441c49298e4a0adc349491982d2057c2ba428f85320a3a0dfc1bf025524563e28756905309b41fe81771051125e25384971131238e07883a2916f141445b47d7888a13623d9c29d009a0372177c24305dd0ffe29387d681e7003c079415b87fe056a217c35906ba10ba36cc22f0db1032600780c88aa714742a946cd85361b32270c4e10f651f5622887d49177113c471452f8a5e22ea3aec2410eb9009e013878a912f117448c489588ba24520adc26d02b521b61fa886c907b20dc41e40db88a6036a435c50d10d520de24e88369117126444b477d91161df2441c88311291f2e1fd87ca902719cc40944cf8076133a17fc03b05fd0bf601d82fc924f043c084805d01da177202cc707001a0162492c155034d248e220822d035d0abe0ea82ae869709d413980ab115101663838017002a1772004c059001200c401281e503da0aac048834b01f603d2079c26f0026002407944ff89fe13dc20848cb833e1494465492184ce0a323aec17d0eb90276293809c89c3117427048cb88a2232a17dc03b05f51d463a8807a923f099c428433386520cca484c48502e2242248ec03700720a4248dc1c3004a07223f8c2690fe1246602582eb0615033e24487cc813b027406749178a2e0ae425e854a922b012c1e1c18103950cce19983c292271a9c488c2290ce9243e35682290cf5243626182ce921700d401c81c892130fb421c8406819309ac064807a804f0c8c1ab8359004e0c1a064c0c9051d241e114860a823f014c0e540cf823e033a02ac05501c90bce070802301c9009e01382f2920b09a416d47d587ea06040bc82db086118e631c87d48867148c22b82f90865240e33381650c952406296847d0a7523fe24688db82e2111446d48fd8d8209ca47dc53109e923e625b841e91bb20c40b18173014e18021d5c3ab11b9236613d8273014e02ac276825f0f7a15d429d83ab0762236247bc171091a23d613984ed0a750e1e29283868f3f0a6c3cf48f38536030c072411d81ce047407148f1833e149414d828c91df0a44284878691db13c43aa48e582c605cc36088e491d7029c13a48e984e613c420448e782c615d2472c275014e11ba261c13d11c9036e26183fb01b52396097807a91c70fd43f288bd01b50bbe250817f082607fc015c02b068a0bba419c44d10652386296847f0a75154e17c855291bf0adc28c879091bb14bc29e48db8f4a09ca46cc47d0b81102e0b5840a91af22940ae827a91ab0ae415d877891a711ec46946d984421b643bc88d38a5a14ea0f5c27b03d609d2468c023005a071a405c4390a2e12dc40548038a0a13fc40148cf81720e32466c17b03060cc2465c3f5086115e614282810af2045c2ca80ba919313ec1c541dd84260772463c17304ed0dce1368372900b09bc402424f8a32231a0eec15503b908ee127823a918f097415b8282918b099c14748c382d61022460c36706210e1e14c828d051e068c1c3415b83b6056a45fc26904d60b6245ec217034922ee1d3853c9173122429d479d81960dc43ce48b789f6103a302c50f0a221ffc08186050e0e1bac38983f506ce1f9417c81a108560c3c20683070986009c16c82e7002922d61d788349167083410381ae9163091c045421f843e))) (q (q (ReplayFast.packedGroup 6 0x4ec287824b114a106427d82e705d61bfc1e883e9060210c40d083a301de17b2182c44f098e1f2c24d88ab08320bac18282db017e02c43d6434d8196156408140cb87b60d34022851509d2109c06381ab0a2213a413a82730ebe05ac056866d0cf2099c1b9846b100a032c2f044278eaa1a4a1edc6f7069b14543488709008a040c37080df818e0be41ff879d089e1f9443b87cb06de00e40d181a107b60b7403d834d0019033628a851309d208b4225888f04ea049405280df007a223440d889f0366082c49d40cb86b601060598041026e037a022c1ab008a0404379404583560a8c30e85150c1a186c2138615019a032c01b82f9089e1f9438181a303420c3c03d80450be9109e30d81030c3a0f4c1fa85150c1a143c3c3838d0a1213ec14884270ab218cc3124271853204cc0d1829282071444313810304e204ec32384e90e8509c6288871c8207144431387130206031c287827105322312346c26b0e8109c628887130c4e040c30282710cc91816063880084e31444138868d0e4916fe2df835a84e31444138872f089a181438e42718a22189c3898103018e200433285110d6608b445087250a22189c3898103018e09c405280df007a2062450c51109a213a42b682750ebe02b4340868710fd0f061a083c08267050c099807a8f4302cc45045538a1a05fc3d0431f88a20be402987e50aa60c340cc80c1063d20f629e83a71079250e00a85f49283038407380c5009a01ea498c2b304420b0a48ec13700f5246e0068015002e1782368c1d50da1243600285de920b19dc24e86fa8e7f08ec39f48f7833e0a6c413807b0a0e22a626587e8914f105c1818410908f13a402787450f5916fe12481370b7d20f627288d3114e1702280c501025520ae0d08430904f24741cc47a3832e1e8a40dc4e904ea09cc00e80a911512036027807a90030a6c0cf829289c3114427047fd90460d6a3f4c435099e10b23e1c45705f21fa421847b1876e0efc42b47a98172209a3c5c499082d1dde289870c8c67139427482730c6614ea383c507033e10c448d87068ea31d44373476981e21bea3a9c26705291d4622286e28e830dc4285470784d62412381c7e506d2068c03d46ff801a005400b85ec8df7005400680170c251bde27486a48de713a413946ef802a005c00685e88dbb0bec38688330e1d1b26229881a8d77099c28546b788961b9a352c7550e151a3627487548d0f1c741de86468c6705743194673898a10b20ebc84703ae192232bc26f0c2518ce23b8410849711dc4a14027804e092a30cc027128917de01389488b73009c48640c9804e03222bfc0270ea1130e01384c2870f009c1c3423b804e08ea006c02700190056013801489df009c2774577804e20322b5c027105514a601387b0802f009c00b442f804e1b221ccc0270f5108de013823686c7009c3e1423d804e08f21aec0270ed10d6e013857e80f7009c03d4359804e1d021a4c06103ee0d241abc02d021d0cb6256832c869b0114174836306210cb60c182ed08310cae0138869002a003419a82de84e313a41384323876a0dbc471431f85d60b62145c45306ce0c1a086c8830cfe1284396407389ca14a2013c6f3021a1a9403986ef004e0a2c38382b70d1a095430c428b86b60d741cc42558a4e099c3fe40278dde009c34686ff0c31009e013810d0d4a0b0c110822f102209543a741578272118a086c35702ae1c1c3198157021a1c1a0abc02702ae1a9429a84d10a8e15ac30c8147051506ee0dd82ce851714ac01381570d4a01cc2fb853b091219cc12cc23f011501ce039865682af055c1608535004e13442b64255803a1aec1a682c504f21e4404a811102f7052c2bb41578c66043628f86ee811b121c29f407980ba0432039c0790d1a097403c868d0a2a01cc0d5835906b60aac35b850902ae1bec0c5828501720232049c15f0e8d01e603987dc80ef121c1d8853e80e701cc03b832b01ea024c191832d0c72009c18f86bb069a0d6c1ae88d3075601e438382a70d1a097413989190d0e121c2e04079916a0c7a039c0790d1a009c0768619035605ec3528073053e08b416487070e9e049438180a501c105ee12a817b0ce5095618f802709121b720bdc0ed0c3205ec1b985b882f704e4160831f00ba02cc03a810e80f303b41ad835d054e1c1c12a8073863e009c0d584d10bee01e403b807304b21f3423b848109121bdc339817b085d095601386190356134403c807302720a6416782550516031c377470386b60d7415383990f6d1bce1ad835d0a2214543a987068dbb0c7c1ad835d02ca1f3438382a710221a3218fc31f0d4a0d5e4a68702813b0a3404e829286970a6409c82ce863f1c0c18f86dd0d1a0cb4195832306ae1c1c13382ab0de6009c116844b06b20d74164834b0252020404386390366136426d83bd030a12dc23b86fb0a8a149427c843486970cac15d82b90d760d3403b886106fe161c2ce812b01ee03d4049891906961d664a0827a8dff0d641ad80fc8dbb223401344ff815209d21abc35b06ba0a9a18fc7030de60c7c2ac8706863f009c116877684a70174059810e834b24642e0415786b201e41ae850704da069421a40278c320c7c379835d06ae055c37f856909c617dc1ac807900e60d6c01386dd0dde1e2c183804912b20e3406082d904a605ec1fc84ff1192) (ReplayFast.packedGroup 6 0x122c29c491d876a238a3e1c2c3058a08bc11087c2922b04540df489d913e2272483c109021e03b402e801892070b4416b840486b30ab40e8835902151b7607686dd021123f6495889891ef008436046dd876a0eec36e48ef822205ea475c21f058a045423548e5845a087c44682c9057606fa3abc6ed0d7e0c043ab863a919f0e0413d48c785fe1e0245ec0c501c922ae072819b06b9229e043812a81c30d7407080e7018600d23c0c45f0f011fbe17a87ee91430b4c16b841c900f1494403489186d201ea1a6c54705820d32432c0f110e9211e0c184e6877f0efc423486380c620aa42bc90705852156105841e908f12a42a2483d91c2254241bc8e1106d1d8e1ad82490ec520de4188275074e22422fdc3730bf61bec36e876b00ba0cc20fcc49d03aa07e2415c3b7126d206e1fb8410901b0efc3ffc4af0a8919461b98545095e127406680f1021601740f786510be916461b9887f0b220efc1db86dd0be91e46292819f0ee90d3605a861c84070d34087805d0be905ee00e8279012a05ea05ac0b50e3905ee16182c50f220214101817a8c330b2414786188feb0ebc31e47db86fa20d23eac879037d1e8615b825d0f411f0e09385868f631d0c31e40b5816a1a4412e86a9056e1bc43d0c2790f42237a3c5c3f70f151e8616182c504ea080c04281110f3f02b40df47878fb61a0a302c4510c091dde0ea81fa8b0f161c2bd88e5042d01e607883b700f11d6605788c68eaf0dcc077474b86aa0d4c2a7473d83021cf23a0c23312591cf60bc85f28e071b040b0827284c7110c13140ff8da614ac07f46ff902621ac33c46f785d61062352c4b70d491bce062838c8dbb09bc07682af0029164643f83b7077e01740c1876b0019127e2f782a9055607540e880eb0f62127a172c18b0886108c3b282f5119d05b60b682e484ff0be443b80b90a4609fc141818509da1f142a583cb0962253a03cc0b300f112f602486dc814702c4051442b845604a416340a384de028a1e0c0af123223f2051c0c101450cee078833a82a310c4215815111790e7604381be84c70adc0c58757122a20dc39e826304ca046425e80bb0b221654379846e85cb0b94204403380ba043c0828033073a0f02379c37f0456006a051c371014502d605a871c89ff098427f46dd85d6060c3d046a5883e13ac43740b5816a0954384466d833e149422887d50f3d18ce05885e089c31c7c22e830d0f460bac2f4440d87f6138205ac65b016a1c6c36186f1106a22d41d383ad0c7a092c33b837309d219b205ac6a50e2e1aa432d85250d861bc4180863d04ce02d4206867706e613a4319440d8c7a1aa432d86f107ca1f241fa850d081a201428583b706e902d605a86e087430e841ba40b5818e099c43b80b505551ade4768408884f03ac21341a7818e069a352c6a90d4a196c22186c30de20c0431e83e509d20dcc33b46a58cb6110c36186f1060218f41f286770cda18cc38d466d8bf620d41d287fc8c6717ec1ad8823076e0efc2cf86fa851f09c41474619845615ea0aac26702a9181628684148adf052c210450f83360702282c2c50586021410e81be89d302cc0588612825b04b448e44e7894208dc0ff44e584ce0aa41468213124913860ea8474893f208c03d446b85860b1411581be884f04b4082440d8a1a151424f856e860309c4147821f06010f9611187e702ca202410f82bb07b706d41ecc081037d069e133852702ab05540d343a3800e175201ac03510190d3600780ed10c601ea0aac29502aa0aa219dc3b70211069e14a82a90426069a182c29b033e149402984570f3e0574139825b05190c0617e82c9058a08ac43042fd824e04a42bd428f9232085a138c26111d5092e0b2875f11c209ec12f826110a9085e3ac827280bf0efc02f810e834324bc1e28548820702c405985fc81df02c405985ec80e70ff44154045808a144c38b87ff0a1e18843bb85150d2a031c1e9838d00760bf42ac855d0e4e1ca41c784fb0a12141427487430c82211c1cc8555052a085c03983df034e1c7c2368151114d011628a80ef0a1e040c432860d008a192c125868881df09c4081850f0342067c07783d3051e031c14d88ee851f143c0d0819f04e203bc08183d30f8618520d0c271008a040c287860903421962051c0ed014509c628a869104e203bc302861c84e3011432d40ef8c36011432c829b0206143c0778801102a1c3c06188f7009a1cfa125c2f900a6115c2ed87cb061e0cec42b83d907c903be0228659033e0a6c08184e70a1e200440a828d0fe202fc061850709fa17b447b84e10eba1c2c33a8445090a1d2a022c0450206158428a86910c3a0114081850f0532205438480c7051e0a4c1388509030a157c1ff86b709d209d405280dd007a1fd40d940cd801a005c4a140cb874a21fa022c1030a2a143c02280cb019a1a9c0d08682819b032c022851509d20d341258427020603bc0d580c70aba1bcc0b583850d8e0332125c50f0a2a040c022834d019603bc0d5824b0de6240c34482f911760c04206861886030f4c17c844f081a0e2c3e588b705ce215a125c50f020603bc0d0c3d3018e1e1c1c68509085103be27487110d4a139427487430c761afc37681030a261bcc0ae816502d2057c33a80ef0dba09d40548575107903be432830501de0ed41dd86fe81df2194182844f07ea)) (q (ReplayFast.packedGroup 6 0x1364258842d08ae185228dc4d1013a1cca280c203073a136a1dfc34d09a224bc04e80cb03f218b4306813b077a1ccc2498666873308b4268809d05850a8e402837310fe094c2f04203822221e4276828283f3134404e8733111a134404e874b015a032c268809d125e080c3a786670d0a192c34a87c301de1a4a08ac4b7128a1542077c451077d021e3a584b70aa2136426b88a10a9e14c42998337010e045428040cb89a224bc065809d0e660d3407781f904ce0a6c161822104060d8c1de87ab054613341cc8525033e24821ccc74b0bfe040403d87c50e8a208a151c2c305360b0433d8525033e0a4406389128407134404e874b0f3d07e606584d1125e0d3413382a303f1032e26880ca82030b141618085122903be268892f069a151c0658101087e11141cc80ee8203134449780cb013a080c0804327843a20f2004c32700110b9628d82e489a71484269451988ae176a24bc50d092d0026037800884ff146413f44298a4210a21cec34f0739145e28b86a48b130dcc49344e1800e211a269c29b104d12d62818706895f011440b44a587ea181224fc5210d75125e1db893e87cb050c3d94279808a09e21d4c50d0f150e8e29088c480e71494039410d8806043218ec4a5092d080e399831c83f3032c497809d069a1d2c16182c5045a08a411782210c9e18a432481bf077a21fc43c81150cba13b427585310a66153c27f82730eb2134c0b18575080a0b8c2e04101869a185c3038609077a08b4163812507ca182c26683730b22080c30f8101014a206413b87c709da152c43c84bb037d032e065809d125e0d3416083a307521ccc161843f053610dc10d890b093e1b34257887f095605fc1dc83b3083207e4006801505b112be14d84370e6e207c3a8449f84360a6c487881f0cdd0efe1fa8552875310dc21f84450c42187c1fa855310ad0e8e225843f088a197c32e86530a1a02b439986490956235a077c44b0c11032e497809d019603bc160874b05860b14114822f0442049c056827509da15442a584b109a60e8c056827504be13cc13d82c5024e0b0c110822f045206ac03685a5075205d41df802110910efe38f83050dc50ea648187c2874719ac4878587033e14943ba867881df24bc399874b05860b1411682210c9e192417e80ad0f8623bc13a865d09e62122065c0cb0c2e09f416182c5045e088409383a90af5032e30b861106010276497834d0a8e0adc15c82bb01960274306868b0c5a0ef409d880501de192c249866704520e8c16487350e7206fc344850d0e7a0efc1fa860500fa24f41758862892720141b982530be50e8e11482c9073a136c23b84850a8a143449440ef8c5a2014306813b077a1a2c22580ef04da17cc1f280b3115e199a077c62d100a1a2c30683e50cce0dcc24f80b30be5027604e80cb125e0d342a3826701de10fc22283990536095440382ff10961904029880509c10e6613386070f22187c1de876f10f90d8e12a863a863b099c303860b100a24ac1b9859f0bea0334003817d095e0e8c1ad40ef85760ae41a683630536095440a839904520c7431d89110d9a0d6c07788228733099c1b1829b100e205444282c9037e0e7403e84d909b60e6425b847709ee19041de854486c7099c303880512561d9c1b1860b099a0dcc2cf85f5019a001c0be84af00f60e8e12087ec86c7185c11482c9073a136426d84b1096e12143c8431d877a0ee41d9862b0b3e18e218ac6ff0cf2084e28683be813b0d3449780cb04ce0a8c15d82b9056e027427f82128547112c22286290cba0ef4155850d077e21ac432421384ce14d41098629077a0aac07680f1054608a432483730b3e175443a800701660d8c40642a38c52099c15580ed0caa0b240df839d00fa136c23b85450a1a1974242864906b60dcc1d14213845a221416483e5073a0f6426c84db113e20640d981b5096e12d40c981690b4e11bc2c483150925027613382c10c2e181c30482a30556205404e80eb0552084c03d807d11c9032e49780cb06ba02b413a84f3056e1a1434582bb0572151c430858711de085c49486c1070605bc1d2887f0ccd032e2e78267019609541ae85cf0536201c056827509da0b5412f81ab05720adc43085a9031e0c7421f870c863b02b413a84f111f21c32065c0ad125e09d427682d506ba032a18dc44b0365032e056827504c2097c279827b05760ae4430831b0c9e1f042c388ef02de19741c180cb0c910c6e056830102ca05ac168831506360c7433588a31093032c1c145cf86ba184430b83010c120aec15c82b710c20ea421f844510910ea630b837f0b9e16a43048611015a09d4477858709e6097c1c1818f075221241e686a48f33135c26c833706bd0d7611780f582520b22070c0530536099c26682ab06ba0384479809901ea01ec3cc839f0b6523be10b88f704e9093e12782c50e9e23bc408479f896e152c2a782c3058a13b408a822f04421e7c13a49458a9e14cc1e641cb8436057414d81ca92870adc12a8696872f14ac2a582c3040e0e5a49dc61111e21b2a3c8c6210f22187a499c5250519080e49982029093188430d88490c2924de38086d306021fe615b869904ce1914380862507ca04ec33f83730b3e040c3fc492f8a8e0b042b6490786e6241c05980b100311fe647e83bb0ff1241e1b98906924b23ac2a64539875a) (ReplayFast.packedGroup 6 0xc52002c0e10a22000c16384490e9601b4168827f000a152c27684eb0a6214cc140816d030e05ac407840901521d22002c511058e000c22480e100da0b4413f874b04c6001427684eb0a6214cc1408189078a0b8c461427f8ac61b3a002c51108921d2c16380e100da0b44131800304ba05ac46f880f0eb222cc0c380a906f2001427a85df07de12fa036c92f00da0c72131c26305a6213a0a7c74b0a22087c162820308d501b628888b50e961b4c34c82630e5210ac001821f058a049c374806d0bbe053c1e5854d0a9e14c425f414f84fe1c42070c60d0c2e14443d040db80060b1c06d80e101b60b1c2b1814e84f302b413d414f80ae0b1c00180db029e1d2c1458279058e000c321866105360a8c02987a705bf031c3874279800619843a580ad05860b14151827b04ea04a4093830502e213b413c872685171b3c18087e70c8619f409d83bd120d01ce1ff84fb00e5053e11580db80ae053c37a83150e4501ce29380db07fe1e7417c850906de0a2c03982df05d20032080c2070201053e0a78359125e015c163831d06be198c1b2c2550e210d7e28880030a561e6c118c54b05860b14103808510f2035e11880d702550c763f3835f0c06191433f813b06e6040c36e85fd00ba041408780f101d60eec18e82370eee22621afc44903ae20d20a7c359058e24bc13388b50dd21c043698301029e198a1acc0570c2e189418ac511072d056645a862480af056415b82c70006015c0e642d1800607362b1869680af0b1c0ac800300ae03862b1872080af0b1c0ac82d1062a03842b182670006190c36786fd02760ef41548359039a05c4139827b09fe097c05280af0aea043c4308057044e0782070c003015a158c07b86cf0dfa0c0413d866102e20a6c33e881501c10d66321867d0276241a18ac2c70ac60a8a168c15904570b1c00185630c4505661638159074a0adc11588350d3108ae1638159074a08ac41a8722845724bc16882c702b2099c18a814f10a608aa18ac2c702b20e9441a86e885a30b1c0ac82b70c3e1834312879b116a182c3e78606858f14441a64159856e0b1c0ac861f0d8e1bd43918693125e099c0a7865d060218fc09d82d10cf20dcc2cf892b123601840fc810f05d218ca168c65d0dea1b1c41a83a7075a092a0acc2c7062a0adc0ac86990f360b420acc92f06b20564133814f0457198c224893682b3099c0a788b502b211242f586490b7e18a20acc8b504ce053c29585110a76122c23e82d5106a0e9c0ac859f03ae17ac314813b06e624ac43a806103f2043c17480b10649075e0b588cf06bd056633582b9057619c432481d7045605621acc92f0f361c04369817104ce053c33182230892056219bc267029d0c564978625056e18343cd860b116a181c077837300c207e417485f5001e0bc60768358858f1b8c15b8315058e183434c82d18cce22d4316813b09250b1e17886e900060aec2958901106a14e41d385110a56099c163833703420b5c49d864f05a2230a0d0c2d50b1a21ec0d0435f82d61ada19bc41b0dbe149c12a80c702a90bc649783150c22185c312860b0a5622d429d852f0c0e122c23e80ef11aa07e403e82f1000e0d6a163c267058d0c563cd86e8858f10ec22486e511e2194a151c0030dcd09e62a889170b610886247847f0b8908261f8841c83f30d94253889a839f04d44794191845603d2018c03105b1056615c82bb06020f6c164414f8536014c12a8807118d046622c804905d6230208ac0450412053c0c985a70b5a11bc0e7826111f503ce1dd800c81df099c2cf892b0199032e23981590735028605083a0813b003400b82de811320142f440038a22000a043c0350611000e08a834d09a224bc04e839901de04ec1de8003086e10fc222873301960a8c33d86790cde0c541098053067620ac07980b30ba205e40cc806301120712001c4d1125e03bc1a683bd022a04ec1df809d07321d2c3998087045e088413c88df017206140658191100a0dcc21680030232153c2f684b1096e17a421985c88323061413c81910232153c33a84b1096e0dfc33d419184f21d2c00140cb8c9220141b982530ba9021e268809d03f20efc0778733058e080c0438065097604ac26b84d90b3a0cdc2e1835e810f134404e834d03f224bc0658399010e0efc10183bd022a04ec1608501073a11dc26c8545096213e427b827911be02e40c28191081a20141b9842d05b610d42f4442d808e02cc3d6440d8cf61fa41bfc4330cdd0646324829f100a0dcc17985d481df1344497809d03f20e6431487330c56064421f84450c8203bc31f4191877e134404e81f90732237c13c8191045e08840c286290c6e000c08c854f0c7612c425b8641086618d20c8c3bf069a1344497809d03f20e64314873311be061431586310c6e0b1c10180870c8203bc31f84790906021c32082030a020e7423b84d9096206442a283b90766103431c419189f213dc21a87e905f218d208ac3990c120efc268809d04f2237c0c2842d045e088408a81190a9e186c25884b70c4210cc30a41158c2e000e036858f06fe16ac2e98595022a064400180ba885b0efc1a684d1125e02740fc83990c0e146c30585910c3e182446f8185088a0ef43088617058e11e40928203010e194431084f909ee10b4241c065097604ac2a584d70b3214cc241442d873a)))) (q (q (q (ReplayFast.packedGroup 6 0xb2415a81be815708ac39487170c420aec09d85ff034e0dcc36e85e900ba043c21383b507760004006872b03aa0f8415485030aaa11b426481fb03fa01ec12088cd050d029e48083ab0e9e204405580a7043a058c1d8874680ef0eac46980768577190411585850e5108ae38b80010ab21caa03bc07704550ae621784cd02650a8e3ad8171090a1e92143c2870e3d02261b98088850f1c9c24084030cbe10e414387e2852b04e4146c29d0bc50a2e0be87408503040c2e041a7816202cc0d3427f808e0f0a086c1970219022602e808884c7130c0e681d101f207ea129c0531179093e3a78694847707340854231858606bc0da811304160f62115c28f0b81089e0b28226811b13fc0464227891223d2110c05308ae071a10fc3f50ff5087629f848d0a7a14b41d588dc842f13fc05780d781ae01b6470806d0a5e17020f0c45d0ded03061b880c107210156179805481770a141408117017503d6498807701ea0ad40f040f591a60eac03b87790db203d210ac4f104e908261b6839081330264155420784ce24ca101c92b09dd07e626b84db09720e720f1c4b3041107861d582c3058a049c36c41cf83aa14a40fd41cd9076130a0e5c5210519068624081a0838711540d6c51d0ce5068622287e2830f12dc0c58441030e145c3d48422830f12dc220818b0ec9059e29084550fb1054624687e2829f067445441218a3a0542014c02d0052041208cc2b3043a0b0a08ac49b103504360bc81c2820705cc47340f387a22472028c051061500564068014813b11c410a83de802b0cd400a809c81df19141dd871a81c304841cf8394811b14bc3a340738dda01ca042c39f0ef501fe29082a70fa21dea039c6bf0ef101b61d6848f0a7d015e1d6808c80770b5429587008003000c01d800100da1b3c37e83008003000403682a28003018400182c7000a00042b1866100a61174286840300e6015c441867d0aa605fc2a283e707f20fdc20c83b907660c3c00a82eb05b5015e001803b00c21bf43678511049e015c34b81cb058501ce00189430e1d00ee01d8005000214340018403058e01b432183bd00e6220c2a240738446190c1de850d05860adc0e682670a8a24ac445406d81c2000201dc03b0002000c00282c70ac6190c33e83bd10fd00ee000806100060014163803b030e038433086970536059c387403b856e073428684030ac6190c1de826710d624ac2518544800300ec00087010da6198c180800100da19fc0018005021a180c01d86630e0224bc3228073029e23ac34c87c50ec21d8a039c2c700c2191409d8603000a0adc34c859f06e6099c3fc88fd020610dc19686dd064901b601d80010cc61b4c38083010076000433182230da61c0416382c9043e0b0c15b82bb07b206fc03f81650ebe1fe40d681e104f613c42798443015e0452000c8b500da03bc000807300c20b1c15b866f0c6a1b7c344859f06e6028c133808510d203cc2e440858cde18d436f83730276028c12985c880db000401d892f00c2001416385eb0c52192409d883500da0e9415b864b06e6099c2cf892b10ea07e41a282ed05b202c40874001916a080c01d80730002059415c82bb044614ac2888003106a0b241d383ad05aa23841ec81b508861ad40d040018caa193c0e782bb05720002039c2c7125e01cc04240ef8a56078c2958511124902162888835074a209416283cb024a0e22039c8b5056e021403082c7000a24bc01d8073023211643e68835074e0eb407741a786e617a2077c2b70a56000c07781a70cce18b41b980a30be5069e28882d50806099c06385270ee60a540c281a70bb20b4c16b86cb088610820d3c47708ce11a42a483cb071e15ac17388b681df19d431d875702760dcc36e85ec80e701cc3254085840614ac0f182b701de1a1404240ef925e001401d8061058e01cc0b287db04f501ce22c85eb0cb201cc0d3403b925e018400282c7040e03bc33f86e90486014c01d87830d32061446f40ef840e03bc0d5806d8a56000c45a806c840f081c10b86990a22081c369870101de093a10bc207125e018400282c700761ba2103c0ef040714ac28882d5039f14ac28888b505860b14113821d0fa900ee14d845b0232014c3c081cf0f4600ec11d8795039202fc45541e38a220b52077c061056e03bc1b2869881df24bc45a82b700c2144400282c701de0d8c31640ef81de1a240c4c2550dbd03be09d852b08b60d9c08c805311821e04173803b066e1a3c05185f302b203bc1f4415984da0ed400b810183b60aa2077c45b07960f3c1ea8549002e08ec258849509c50186115806081c3158c16340618c2e1894030831481b7035c057816f04f5018616380030c46184430b862505760ae400281590c0e0adc30680610c16000641a83a7075a0c9c27f87cd11c20b2411087790b8216bc03f80d7000205bc0f140d78e0615d2030c5e706e603bc1dd81f900c20bb41788324810b1f3441a848f06fa09ec0b7883680db1444118405785860b1410b821d05f9001602b82c700060014390810101c2158c3914005820201b402b80db000a062428880030e960b0c162808501ae080c2768821037d0626080806d00ae061e3a58511058a080c282410190ba01b206bc0850a9621e410380d681c314ac288874b104a152c08082c280db015c06d8003058e1a5c2b186990d16) (ReplayFast.packedGroup 6 0xcaa065c25b0f6201140ef834d0e3a1874406811680ff0104070871b008a0d34443871d0c3a111406582a30c7a19dc406807f022f19dc1b9826f0c2601e40068905065101fe38d8045069a221c22282a30cee032c31e80e10e3a08ac30e807f0a860edc00ac3290029038638d8045069a221c30e84fd0a1a150438a8445019618f4151807f0ced032e30e827910ba05740b586910dc2196c14d819f0441010638d8045069a1c742ab88870c3a010427e84f70a1a150438a89090cee01fc31e827910ba05ac348865b099a0a6c2cf82ab09220564070855480ff0dcc2748823055603ac15481d100f5010638d8045069a221c38e855700821c5448486770e3601141a6871d022e1a4429082670d7a0aac2cf809d01961f442aa850b002a03841b8807e822f1c6c30e885d0c7a20341b9811702f72014309411780ba01e4006876b02ba05f4491865a808301141a688870e3a155c08b85030a421a4442e863d008224ac10982a90cee075437d4117822e19dc020c229008a0b243998113087e1bc41a6817b03f211dc31e871d0c3a20142a28213076e1bec1fb80410d221e24408865b02ba104422e86e080831eac35e849f03b607641ba82dd00f6031c020417b808a08a41648733022610fc056885d025209d42db84f10972215208bc045069a1c7430e81170cb605fc0bd829b040a18f4056827504b621fc48f83a305560ccc0ac80bf00fd08160bf830082f71a4442e8384801f003c0bd41178d861bc4102869110e2248c15a82b302ba045c1c2c63d0603203424b85fa840b06ac30e8205018e0552102c045069a1c7426682670b3e05640d8c2ab01c20a9a08bc619051e0bf2041c403070a1d3405786610602100c1c286fd03160974022828510e2045c3f081b1040a020c1c94007800e22c215cc0070571098e00382628477001c11d41cf800e073a0e6c007039904b6003812c8063001c0184259800e09621cac00709cd0c7e003831e8723001c3fe4133800e04ca1c7c00712810c960038324804f001c0134389800e16e21c3c0070afd0dfe00384c286f3001c45f436d800e2332176c00705d90cbe003832e86cf001c2bb42d9800e0b621b2c0070f290cc6003833085bb001c16e4363800e14a21adc007085d022e003808a8693001c3dc4237800e08da11ec00704790d1e003835a80f7001c03d42a5875e14fa07dc85d0c850026003833d068e017407580fb0aee0d240ff81d1054a002403d42078d0624d434b405188be0dac02840cb8836032a04ec41b0139018e103806282430484031414f829e018a10fc21f00c50886110806282cf059c03141c38386018a0d6c1ad00c50d7e403806286b3232c0314345894a018a19bc41b09c90cd6336806282ab106c0aa431f863e018a06fc0df00c50cb63ba806286531b440314327896a018a192c73f00c50c8e2148062863b1b2403143158a32018a185c80100c50c1643b80628603106c21e42ff9052018a17cc3ff00c50bbe177806285e722ec03142f19066018a176c38700c50ba6436806285cf229403142e3915a018a16bc7cb00c50b4e1ee80628433086403142d18eda018a162c41300c50b0e3b9806285771f9403141a38346018a0cec19d00c506660cc806285630be403142878996018a128c4c700c5093e1fe8062833f067c031422b8a3a018a10ec52300c5085e22880628403115c03141d78a4a018a0d4c44f00c5069e229806282b3106c1ef4119883606a2088c43100c5041e262806282030fec03140f387ea018a044c41b05fd00e620d8460806f1134031401188361192003c03704ba001c13a80a5015a217a007c1110589001e008800f000e184a01bc5ef011200dc01c8752811317bc29385f880c71c5c03186ad0ace1ca438b862100c61ab40a385ff00ea03cc39381010cf610bc044869510ba1902080c4890e2e018c35687cd0ac21caa079c0630e2e15a435640d789fe035a044c7170c42018c3568147034e022408740d3842e09d2031c06300021caa05ec449015709cc27681d70a79018e031855d0e2d027e11882c880c7000439587270c4208ac39482c1057603dc055867b121e0804225865f1096014c38b8737086e04ec05e8063014a027c072829b049d027e31080b1016617a40bc826d00a6034c07981c70f461edc20082b080c71884029871702761eb4073829b013e03cc17f87b701a20c3c186806f07ce0d8403140f38e2e188409d83d306461bbc1dd836105ce094204fc7170c42028c04f82ff01e60c3c1b086ee817b1c9c310822b0e520b0415d80f7015619ec48782010896197c42580530e2e10dc2ff8101016203b4051826f0f5a0bfc15880bd061e0764448410186521c9c310822b0e520b0415d80f7015619ec48782010896197c42580530e2e1cdc21b813b02021eb408c806f01d6031417f830f061a0f9c031c2eb00c6041a080c621016617a4136810082330ca4393862104561ca416082bb01ee02ac33d890f0402112c32f884b00a61c5c09d85ff0f5a039c14d869501a2046428f83d30bd215540ac84c90b6601ea100c4890e660b2426b84db0226083c1ce411984561ca439380f70c421c5c2ff87890cbe0464023807b0402132410e84370e6e212c0c083f705d6105418884f707c6155210ec4890e660b240fdc4db056a0e7208cc72701ee1be403e87330232)) (q (ReplayFast.packedGroup 6 0xdcc402861300ba002401681d103aa00a401980150a6a07a41c4802310e61b141a484e9054100b61b181f6805304bc1bf83671259002601b8373100a184c160800901b21efc30e4009806e00b407c805d04c6043c014800901c503e60f28362804700dc02e810f0476008c07580f100f60cfc37d40d9806e0dcc00a853503da07d415680ed01e2184c4398356808300dc0ff87ed00ba010407c40ab81c218f430e80d9020a1aa4163871d002a00cc32d814302361c540b580aa823700dc1b984e905e2046c17d80a30c26017421384e0823700dc1b9811a828700dc1b980330f921b8408dc4bd02f50416022855f02090366019865b0c3a038431e803701b21a4412e885b04ea204438a80a502ba0dcc402861300ba109c1ca40d98a260362082c61d01c218f401b80150e3a02d41638139000d036601b80d9016a04e41ad40d9806e0dcc2748267006614841c8834702aa167c19b892b026e092402d80d90df60cf404840f9806e0dcc02e82030c25038e01b8105039e1da2070c0ad108a005206ac241046601ea021c133033603543c74033806e010c070803301c6133403d40e382361f72019c0330d52050c30e40e18d2203840ac4043802a00cc02140e180661aa4070803706e60dfc0e680ed01f20a2c30940e1802a010e01b82590d5100ce30e801500861c640d580370de21b0c27f88d30a5e015c2e085a3014e1c540bf803301c20ebc071863c81c31b0c00a80430e3213fc37888d30a5e015c2e08593008a187441887bd015e09cc3a3814b0e1202ec07040e3806e0dcc2748045002a077c1d2853707221a4412e874f102202bc1bb814d02e900ce01b80150a6a0a9431e837309d22014309804700ba00cc3a0812c814f120422281030fc5010e01b804302fe116c1e3861d04861b84175811f05361a4442e863d06e605ea04ac29b02a1010e30e817705361a4442c8042801f0974022881104ea003c14140438c3a1c540bb829b0d22097400a8037048606ac37886c3012a09d405280a70c7a0dcc4028613008e017426e81c5084e1d0426f807b025a010a04ac61d0e2a05dc14d8691002a011416080b50a8e13440d586c3030a06f404a80e3033a061a0c8c81102c60074480853f075a02320c3c25d002a14d430e80370de21b0c13a80a5014e18f409688050066184a04ac25d008a10ec1f6881104ea00740b18793050a107c48082b3012a243426041778c3a00dc1218177023e1b820bbc0450582187405a803702ba05dc0be86130792054605f83a2823f117c08f410d84d6160a083c1d5093607f2071c24f0332070a06ec45d0fd5035e0a182ec806f19dc00a80370e3a035c3cd871481af035c348861d006e1c7402280b5021a0a6416080150a561b84071865b0f1a014c06e819081c7187406b8691008a00dc05a82990cee1c7408680e30526061403780150de21b0c0b28151043606bc069844304b60bb2071c67701ae187401b86e1020e1a4438e8045016a0a6400a818701c6196c1138719047a05460a888b5002903763df84e901b9061e06b861d006e1a4438e8045016a043400a852b0026061c32d878f00f60f9427481918fea14f20c3c677006e005438e852b0de21b0c29d848f106a0e9c1254151869618f2086c0c70e11041e00a845908ba0812071c027021a225430940378c3a035c348867701c606443708015017e030c0c3865b02ca054405f80150186061c32d82270e32041c17186130092069c01b82eb034601ec1b58310830f061c0d8871506b2084c19a41b1802a12340b881b10fc5084e02982fa83630a6c22287190dc2014c192419181ae1a4430e8677032206c414d83a283631f24109419181c6005433b80d70d221874185865b044e1c6401b8187020e0e8c14481b0830f061c38a80df0dc1061e37080c70a42005415882f91006142418e8719044e111432d8191033e0a42071c61d01ae1a4433b86e10e12031c29082130886196c14d8053030e1e5c07184e90f61084e0c883a2840b196c113871883231bc4361829905361aa432d822302ca032c3f3828f101206440d7820b024e15ea0b7c2670395054638a87c902a1035e33b80150de21b0c408816f01ad06b614e881c806f00dc07981ac83b70d8c1b381e701d608ea060c2b10181076609980e4837f121446d418784ba038612a8690802b1c6c00a877d01c21aa444085650ab618740c3870903ba0f220c3c61d035601140b581650e2a19dc28682b90d221c24370818705a5058611283ea81c3196c30e80150d520a74070869102c20b34013870904a61b820b0c6a9053a0b3c09c815990ba18f2070c0150d520774384407f853a009c03ec0c3052501061368656802b011438d834d0c3a1c7444380410456038403f871501e6005433b807d0896196c370831f02b2028628580a10555056612d827302ba0d1410f834305d6126419786fa80fb08a43618733059213fc089807d04b61d7c13a82730cb602bc056815d02c2087c2b884770b2e229c26d407d808a0d3438e861d00fa18f4056885d10ce1a4408b865a80fb1ccc11482c9022603cc30e86f101ee032c32d821705a2045c3488931055606fc075807d00f5045e14d835e81970b240b28230802b01141a6871d045612ac06581170c7a125c00a4117808a12ac079834d0e3a08ac13c815d082e21fc19483730682) (ReplayFast.packedGroup 6 0x6c023c67d007f000404986808037011c33488930896006c0da8169111a06cc105889f04fa223444781130cd6000427f846f0b6a0afa00dc669000619a40238893089622344478081022609f4035820b035e057c00d866b007e160427f846e80a31074210820d031d011e023860a809b06042e84047804e1922021c201008100c630581dd0ce900be0808474804f0954023829b00fe011c14d816f004e067c01782e1011e1dfc385402f808e0a6c0a88675004e011c14d804300620b6401781c100fa0352017c675008e010c013802f053601e4028804d0c75014633a804700a2067c07b826705520aac042807280a30a6c121811f0311009e02880270e1e117c36f4027811e1c2c0138675090a255c01cc29b00c5009e0238521053600e40cf810d004e141c134814f0bda1d7403d80c30615009e01380468073023c01286a709a2014401c8053099e011c14d83090362134c12d827504e602940ae811d010501460c4804700a6014404484d304d609a42f6809509a6141c012829b033e0b44110832702fa095a044c0510e1e014c047870b053602240cf81c9048206fc33a408980a60252028c0470536027426981cb00a202240cf409d80a6011c2838167012b0224186408f808e148414d8267012a134c08b87f1011217b40c48895011e225a026c12d01cd011e01286a700021c4a021c047009a010c2f64083804a0a6c0738125028a0b2403d8079122501fe1348197039501e6119850e80e70274153404384d2134a013c29b039500960138043004a054c03940258086009c03c80c7017e00942f640278536020c03e80270086051c073807f017e0d2c42640838536010c0cd8133036e0b3a03fc29b0f1e076203cc043053606e4149405f80a60392021c0430336017c021819b02660a6c0dd80e480e70a6c029804d01b61b7a02fc1330536030c01382ce80870a6c03f8043059d00ce0a2813500f5006636780330e5a01b400c8033125e1cbc0bd870e8033017c00c869705be188a02fc0190d2e00cc497872f0c461c3c1d1829b04ce148407e8155064500ce0008886803321743218623006619f41b98805003212f437340338d9e1c84019872d04ba09cc0b9816310b61d3c480852f09fe01ca019c7210cfa217432183730c4600143978805003202cc03c805d00660034406805f09fa1eec096403380661dac0be80828083093c0cc8040830b01041828185040702e425741c58daa071204dc64303b619f204cc09b013103760c080dc83fb03cc2084191856e003a090c29700c7067c0314119865e0aaa00bc2a502321b5c240847d0916005c36b8120802f0eac1388016823305c413c407380e6064206dc52710a20e1a010c2110231007e010801f04f501b603684ff01b507d605185dc83db162434041a3816602c42ee40e1827e01ea01bc33908d20382016c0c705760ac41c681a3006d005e00b802c8053005c0144077802e01da011c0170045003e00b800e8323005c0c840d3802e034a065c017019503d600b80f4813f005c04f408d802e0232036c01700d907ae00b874683d3005c3e141e5802e161a0f1c01705f9048600b88d881c3005c2ec40df802e0c8206cc0170b8102ae00b857a80e7005c300406b802e16da034c001105d019e00b85cd0b9616ec2c682f703c500ee1588306806f06b403d803503620c3a00bc319062e0c4c035806900ce01cc30b86db007605ec28f80ab114600dc15880df002d02ae01d809301561bf201dc03b01b21a8a01dc6db03ca0384088803a802f232428f82b1063e06a407982d7071604841798411082a0dbc1a1801683cb144c18c806700d601a4189831700e60ac428a868b03ca03f430b40ab81c21c041aa834f090202aa0f2c319062e0c4c035806900ce14440f28704807700ec38241e582f601ca0efc4810549001e1608006839f0b0412c4043853a010a004c3e9001105160a28008826304c40044135826a00220e6c3b50011070e1d98008828f051c00441bd87ce00220d8c369001106b61ea8008834f0f8c00441a587ae00220c3c3d1001105ee1e9800882ef0eec0044175877200220acc361001104ee09d8008827f04fc004414d877a00220a1c569001105062b180088237156400441118ac20022082c1410011038607080f98ace0022071c50d09520ba2070c6a30012156406cc0010e0902ae22284d4808308741588110806f002401b80e10df900de01b83ed07e613c41aa834f087e02ac351804109b208a435c827304ea00740ba85a1015215c205ac74f04e600740ba40ab8156158438240ab808a00dc27582d4806f011405586f5087600da055c04501561bf421f80368157036432a845b06aa0d440228425030a1b6c05585470c2e038405a824d035903862ae8705000215a435140d9808a110c01b40418886011401b80410dfa01141aa84eb06a61524055c70501271574004404188860d541a7822d09b100de1a88355083900ce24e8328805b0a042ec402982d62362011c4ff102214bc02b88d3034900561e081ea80130024354861d006602ac4a38015006e008c1d283af0c7a0dcc27488050c2601743f9810e8047002435480e10066196c05587190896251c00a86f10d8620c427f805711a614bc04f80af0125002600a80090b0a18f2004c037058200540048023008201d40ed4023806e))) (q (q (ReplayFast.packedGroup 6 0x7c3988017007e13440d0856d02e2038207ac2eb0629016600f873100121b5c09d8147007e03d4359401f80b206ac00f405980b21c9400486d70efa04040338195007e1a1c09d81a303d904060048195032101660d58141006a040408f849909520164004825d0efa08a413a82c9014a02b4092833b007d0406080887c80e7087403941018012217434340a790ba00fa00fc14100690026313869b0012009c33240098c4e029c09981010e4a00fc00f86d70012005439841018266029c080801f02d6111c04fc22d013d007e36b872f02821cc40a4872502d623b422488e9120209cc203801f04be122c0464149807e1bac0cb819103ea1c4a099c6d7026601b4398413382821cbc22580a70202032e11180ca82031a6c359862703ba1c4a053c5850e62222434d80a70e4a03060b58278814f112c36b828f01821acc446888f014e078c105816102f9029e2c287310a1a112c36b828f111a223c0f1820b02c2099c03e8869014e016206fc20f0f3103062c280f90e6102ee082803e814f05d40dc40738402014c02180c106c900fe06f8645007e134431880730c8e24bc317810101be191401f8631002a18a202ac2cb00a901ce30380a70c5e02ec31480250c5a097406f864500e618c406180d3026604d414381488177037c322803f0c62005627f852f00ae234c00a80d8814f037c322803f0c6213fc297805711a60364053844b0381029e06f8645007e18c427f852f11a6015c06c80a70b46164c036804500e618a401c862d04ba204405a80b9829602ea01fc643017200fc31480df0c8a18c4080c607028e04020a4c0a3043100fe321814902ca181c32180b901be1914160803f028e022a0a4c2730c0e097431680df0c8a18c403681af017318bc00080b881bf037c000811b0c8d037e07c862e80e701cc31780010c8e037c08d864481bf037c29f853b09da20b206fc0730c5e181c31d80010c8e147c0bd88390c6a11dc318818b0c7e024c321843f0912121c23d84ff0a5e037c06c85a5038218a4026802703c218b42f2825d029202d20e0c22d1232027a0c5c4030902001432180b98126191a039c0f90c8a18c4036807301f2191405c81470c0d01ce03981af0c0d01ce31485130c5a062c318807281af060413380d6837b0b0412e82068377009c347403581b61982004c035001106e63ff8008820f041c00441b783b6002206ac0d5001106d6162800883670bfc00441af85720022003c0070011067e177800883371d040044115822a00220ccc2af0011065e25e800883230dcc004418f8bee00220c6c36d001106262778008830f118c004418386ce00220c0c35b0011022e045800882ff08dc004417d8b3e00220b7c4cd0011059e3c1800880b7016c004415b83de00220acc1f30011055e0f3800882ab08d4004415383aa00220a8c1f10011053e24d800880bb0174004414583a6002209ac23f001104c62568008825b07fc004411f8956002208ec17d0011045e0c18008821b090c00440fb848a002206dc62300321abc012869701f6036c3114101839e01b400440fd80321aba06dc0190d5e036c077c0f90e5903860ab800881b7006435780250d2e097409c86cf0187034c05cc1cf0011028e0e88008813b07dc00440978d06009c3264095896e018a039c25d00e6057c13940638316110c28a88a100c5023e072809701cd018e03183f300e70974139874f02d201ca044c4770956022426b407380e615e2044c2250011021608d80f90c4e01fe030860e80fb21fc004407989420022023c1cd008d01360bf8008808f011c0ba80ee808f22640a686388083122426b403f848e002201ec20f10a900d60a6887e803704c407040098036199c3a7801b0cce2174315860b0cde002433480a5007a00d4324403d801219a405280ad0c560a5430540098036199c335800903221a02004c0090cf201fc33f80930cfa00ee24084450a7613ac29f837b08090026305804700fe19fc00d86670cd619bc33a803b007e19f44978681007a204c03e851f02f604ec00481b10aaa132403d80c50f6900f603f867f0cea00fc497868102f619f401d866f0036199c3358159001204ec03e403b807e01fc33f8675010a028c337867d008e05dc40981bd074a00f401d82eb0ba2006c333851500f21924029804d008214f4187815b087e13ac3f7407980fe01e433f403d80fe19fc337801b0cce19ac22e80230c9100ee00d8667062200ec01e80530c9208b40c5831a810b01fc33f801b0cce19ac31580010d02024c07a867c808f011c03f867f0036199c33580f5032218ac34081cd030e238c1b7867480ff01fc001811b0d01020e39d818d0566252a03fc1410cf9019e0f4835d12620ad40f2404d82f2013201ac01b0cce145401a814301f2044433e867f0d02112c29587df090219d433c858b095e02e403f82c2806b020c33c801b0cce050c07c81110cfa19fc34083ad074e14ac1be80350cea0af42c5820300cd020e00d885b0ccd00d600d86670cea19bc14a8649006a19e42c5879280ff12dc28b83cb05c901f607a862a80f319ac00d80230ccd01ce132893880cf19d4039801b0cce1454335866f058621bc03383cc80e7006c3338515087e111433782c30cf1017e22e805300be1fdc0e340638a2a110c3b840358036203c3334031806a210200dc0310cd2) (ReplayFast.packedGroup 6 0x5e400240ed88b20012073c2eb000902ce0988004813712a40024093881e0012043c419000901ee1fb800480f301e4002403b8a1a0012014c45d0009003e2018004800f056c097807a800b003c0148093000e03bc014800f0a56024c0038539000a00ec34e847d02d6175c3aa825f011900a60148087002e00ec00780050d62053405980ec810f039c01dc0290176003c00280b3010e14d401d80198286006404d403b8076021a077c7df0892102c1c0883e810f00a405d8007016605f40c08163010d001e00780ef000a001c3268029016603dc3c2808b002e01fa07bc0ef007700ec04940ef816600a4003800f000a1ac40a6817d002e03b60c8809981ee028a003c0ed005202ec0598099000e00d204cc00f01da00a405d80b3000a024c24087df074a0262076c0ed001e03e40c94029805222d40074029805205f2060c0f90dd100a62c28093018200a40a380b3015a203c0c08086818303bc01480c10207050c01a40ef805203bc42e808681df0094076c0f90cc5021e07c86988053039c01480ad0e9e003c00280968053039c00780050d3a024c0598449015a00a40b5811f0d421d34341816f04ee13c412f826102da10242be82e10b7a1a9c17b80c710160c1415881a7035a021a073c07f001d039608480d101da01742fa40a381a2042402e810a80f704f403d80a30559033613485d48167024c0df8093001e1e6c0078005016502f60b286628167047c0a180ee81570aac15480f102a60332033c26f01cd00be0cb802e809702cc09b809c801f044408d80bd001e007c06d400f801e024c01d817c801f024c05e804b01ca029c09d8027021a1b4c34c801f01b6019c34c86d309fe2044007893102060ad4055822f00120b24258839d0fad043600f803b01b5039600f80db00761c4204ec1c701ca01ea02dc017038e039406a807b00b606c4421404b817a012c049811b003e1ac447f80da80970434025809d0183077c049404b817a1a8429a80e10322012c307801701ee042205ec0c1017a05ca0b1c85b012503060b180c1012505f6042862482c702f40b181738236198a0b1c093017a0434224816b013e055e0b380fc821b046c35840bd812602f400f80fd0d3e193c0d0816302e614fc29d83ad0a5a023205ec09302d602f2059c1c701ca0714068409d803e1aba049c1cd0e4616140e68723021a024a03ac0750133022c0ab81828127187c00b81cd0e46064404c8189034a05dc04e891b0cba05f404986928133026405985e08313042406880ed039102760d28177123606240a985e1055a0174075809c839b03e435580050235072e00782c9056607ea0adc0f1007e056c1564185814e06120e4c05d0bc1010621f84b70081071e07582aa838b016c03d419b83361bca0e1c26705d9070602e80b301a1008642e86988017002c468802104fd06e633186e90e221c8c039862481eb03d431241b789f60dc406e82dc81eb1ba422287230896198c21f871100e703d40394193800a1ac40c9825d0d32009431241938d621ba40c98274833301740c885fd04de03b41554193814a02b431281390519048612e81210d3105963c48698815302a432640638cc6018c34c416186f20bb208fc6af02821ac2054c60f0152047c35886af003e22d400b869d01c201b4045817f02af03ac01f81570559047e0a086ae81531a7408f80a5015a02bc0548017002a1ac40a6816508961a74139825f04ba11bc2d3810901a2058407686ab037e064402e85f082c314342a2807d01120584459819282cb05ac0b2807d0d55047e13d869d023e04fe00a86b0823f05ac355816502ba143408f82e70d41042e07685f081cf03b40cc40c381e20422048c27b04e602bc12f81ea8093012405980e6809703ac07680d5032217c4025805d018601ec09f81b1012103de05980b10be102de07b80b6807f042c01f4109821200fa09fc13f007d05360a6803e82ef05dc01f41a5839a00fa097c12f007d016e02d803e80bb017401f40b3816600fa09ec13d007d04de09b803e827304e401f40b1816200fa075c0eb007d03a6074803e81db03b401f41a38a8e15b2004c5550011066e0d2800882230444004419784a200220bdc287001105d611580088277147c00440b584ba02d2016c1a900590416139853f02ba041200dc01b007d046e08d8008821f050407e410588ee07f2072c0a3055100be0a9802e814f05ec004409381261e2405381050275024e36381750012008c049872081a3043c01f404f80de06c4027830f01ca023c15880d08137022c2c2809a808f011c01f41958d6a01b2078c0f1007d062e1f9856e806700cc1c74175800a1aaa0b8c1c302ea20ba0b3c001003d052e31281498c2201b2080c69d00d9006600c810082770b0403a81b7011504ce14e8238808f03dc02340ff81fe01b2092c64f01a5047634e806d0d610436363806c820301d439640e180ea1ac204ec0d5023a0272061c11d0335016634180030d2d007e0498008802f04ec01f40098c4e005c332800910b61c943c4885d0291005e00b84d1003e15b402c87310012097436b80c2802f00240538009003e1cc43a780a504ba06ac01a80170e4a011436b813b00da1bac08686d500a6059a00bc6eb0012007c3988017007e04ec0d5805301c200d422f825d008a09cc3a7875b02ba029408681c481c3)) (q (ReplayFast.packedGroup 6 0x46c002803b0e9e15140528046803f1d3c04b4013800a1a74358806d000a00043588013000e001400c81ab0d3a10fc289858511a6015c00b802301160bd406a819b0d4d004e002800109a2068a000c005021e00140ab800500021ac40098021000a006405f80fd003e001c00280190d3a03f4289852b0f9a20d42c2852f002e00dc045854902fe0f2c0744013800a1ac401080010026009400287868003001407e8141000a03f40b38005023a0002010c0050201000601080010051008600280fd004206442f84021800a00843504029800a007c07e402180f203b4010402580320014070868310ba005c0514019810a052c00c80070a2618440be843f002a234c02b80230a5e03642dd82f68047001c29780d90b52168c27f80910316023405a80af00450066002801901f9008e10a80508033012c00f40058222006400280c08033001c0128023003200b40038019096e110c28988a100ee051c01740198032050c02d40198a6a051c1608018804b05f401186110086033c03b803e8047040c268804f028e008c32c81bb030e05b407c87108047008c067814701f2198c012829d0d321d3c09980a50065008e07c81470046061c3314023828e00141608187011603ec0158182801f0164331400581f20012005c52700761a32002c111000e002c011800f015a050c39684b7000a198c0318867035d001601280048017008c3124005800e051c0078029053a014c2f180050015008e2c2800f8222001c011800f006a198c0a1872d012a1a640ee8710806b001c0078513004602ec0128029053a014c34c8049011e09741b280ef00bd003e01f800f02860182016c2250081008e3128149007d003e01f81110a56050c45c8034800f00b400380230072003c05480318002046a016c0070046003c01d81d701e6099c0ee80a080470214007c00704fa008c0188039001e00b4054801f01fa1614369866301ea08b41648129024e2234147806b0b8e037a016c00f000e008c01c803104fa007c07e80a9005a03d43698663045a027c164816902be223427f8113123211bc2cd85a702560194040889c805b00e4016805480b3193c03640558ca61ad400a402d807200b432c86bf0029003e00380230072003c018c1110062008c0038025116a198c056886701ad00c608880310046001c37480d7028601840678034806304440118139000e0a6402a81c300e201bc018871080ab04dc0118139000e0a64024814300aa0164030c22700b71b3c0364059858203cc04580fb05da058427e809302a203da02ac035019e0a6401282c103ae022c0aa80fb05da032406640238c2a013c312804b003e03f401186090c220052011c0230c35013e088804b809622d40be404b80fe05f405d806100ea033c021c1430c4500860738117010d001e00380210235008e02181228043001c0a0802101fa000c01180a8808f030c04d4023828203f400186a10282016412e8743007603cc06e80e3029a043403480f10231008607c80068017023c05b4007800e16140104007800e011c005829f0046007c07e80bd044e012a011c04f0dd2007c07e865300ce1ad4011404f826e007c07e80550da61a6435886250cc603d41168811002e013c0e5815d08ee027427e813c80ab007c07e805500b6019e342801480b704dc07981850d7e008a02ac01f01fa011432780730c95012e327805b0c95011e003800f0017001c00580bd02d609743af8124801700fc05d81990c4a002c023810700ce059201fc0bb005f0b0403a402b818a015200dc37103220b72007c0010151002e0cc81c10016034405885fd028a056a003c00f000e00ac01f801b032a1ba200dc10b0036054c02680990d32097413a80a50096069402380b3005d02660228131013203f2025c0f30382012c27e812e81331a2435a807384ba204427f801d8e9e015c29788d3003a03640468593017100fe003814b0c1a1894085801b02a606cc12e8275014a03941d28177015613f4082402b8222001e0078007007e005c01580010d061a74358805b84ba034a015c131125e1ac4070802a807f001c03f402b81160354075803f005605640b140078176003c003805b053a050c06d80cf024204cc3a280330e21016e0078007008a05f406781bd01fd001e05d82c1026a0424003808b0165003e04c8153035603cc096807300b6053c007416b8d0a01b20a7c6bf00d9016e029819100b613f413780dd06c904b60a581910c36048e0ba80f3014e0ac40b5838a8133048c00086b101c201fc00b810103660262091c1230356050c06d80cf001d048e05d82c1035604d4045800e800f069400340e981d2048a085c17502f6042a084c04d026a04240b1400781e2001a084c02b0259026e04d810900d1042e0ce814e816702cc085889882db1f3424487890069002e078803e800b002c002416b836e0012039c0730009003e00781b8820b04140024117822e0012026c04d000905960c68004811302240024163836a00120adc18f000901f603e800480bf017c002402d805a001201bc00f006d041e083800481bb037400240b5801e02d2071c0e30009054e10b8004829f0cb400240f381e6001209ec2e7000904de0d480048263067c0024115822a0012097c7d30009047e1d48004821b21ac002410b829e0012084c499000903de20a800481df) (q (ReplayFast.packedGroup 4 0x3c00280010026002c39982290592044c11480030046007c24487110d32029c09d800700120e743d7400b800a0004009804500160034056858504f209d4369866302d213c4360888d111e00840f1400d800200140098045001613fc001801102ee0694006822d111a027c4478113002a1b4c3888919014e04ec2cd8009025612c42b9400d89fe198c327865910ea015c29788d3014e04ec048801b02ba064400683308023001400b8001002601140018019002a00443884015802a007435f84b1014e04ec0044019800a005c000800b00061964008c0a70021002e005858510ba008c34c4017802e0062011c0270031001e0418006804300f4003401f83f2001a00ec8a1000d006e41c8018802710fc003400b800e0064000851309fe002c0dd87110d7e097400e8810801700640028017009a000400180a7027620e40c8801102ee0694005800d80ba041c0064011803204ec41c81910382002e00d82db0715001600286a7000a007c009864d0002008405688670236006400280070c9a0084056803b09a2025434180c70a4e01f41d2817100f6002c0b2811f022a0b84008830304120e0a010c14d0236001c01d843f096e02242a2401f800a004c326869d027e0002009c0130042001400c80ad0356007a010c1ab000a006400b814d012e) (ReplayFast.packedGroup 1 0x40188004800300140008013008a000c00582290e660b240898007015a21741ae827500d613c401040078016001400080130196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h44 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1129,Z2537,Z3932⟩,⟨(R u7 Z339 7),(R (R Z1363 u28 28) u155 155),Z2764,Z4016⟩,⟨Z691,Z1845,(R u121 Z2937 121),Z4128⟩,⟨Z906,(R u42 Z2135 42),Z3352,Z906⟩⟩,⟨⟨(R u1 Z45 1),Z1191,(R Z2618 u179 179),(R Z3955 u12 12)⟩,⟨(R u65 Z431 65),(R (R Z1444 u90 90) u124 124),Z2792,(R Z4067 u36 36)⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),(R u121 Z3038 121),Z4154⟩,⟨Z958,(R u101 Z2320 101),Z3488,Z958⟩⟩,⟨⟨Z178,Z1220,Z2654,Z3975⟩,⟨Z523,Z1606,Z2830,(R Z4088 u43 43)⟩,⟨Z800,(R u101 Z1936 101),(R u128 Z3196 128),Z800⟩,⟨Z1017,(R Z2376 u106 106),Z3665,Z1017⟩⟩,⟨⟨Z293,(R u57 (R u26 Z1245 26) 57),(R Z2694 u124 124),Z3995⟩,⟨(R Z595 u108 108),Z1712,(R u128 Z2900 128),(R (R Z4107 u36 36) u48 48)⟩,⟨(R u26 Z869 26),Z2048,(R u128 Z3300 128),(R u26 Z869 26)⟩,⟨(R (R Z1097 u30 30) u150 150),(R u128 Z2464 128),Z3854,(R (R Z1097 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1141 7),(R (R Z2565 u58 58) u178 178),(R Z3940 u12 12)⟩,⟨(R u71 Z363 71),Z1369,Z2768,(R Z4038 u36 36)⟩,⟨(R Z701 u94 94),(R Z1866 u108 108),(R u121 Z2944 121),(R (R Z4140 u43 43) u48 48)⟩,⟨Z922,Z2216,Z3385,Z922⟩⟩,⟨⟨(R u65 Z67 65),Z1197,Z2639,Z3960⟩,⟨(R u42 (R u26 Z450 26) 42),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2796,(R Z4072 u48 48)⟩,⟨Z772,(R u101 Z1892 101),(R u60 (R u44 Z3060 44) 60),Z4160⟩,⟨Z969,(R u42 Z2336 42),Z3501,Z969⟩⟩,⟨⟨Z182,Z1224,(R u60 Z2662 60),Z3980⟩,⟨Z531,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2847,Z4092⟩,⟨Z811,(R u101 Z1940 101),(R (R Z3232 u64 64) u191 191),Z811⟩,⟨Z1021,(R Z2381 u106 106),Z3692,Z1021⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1276 121),(R u37 Z2703 37),Z4002⟩,⟨Z626,Z1751,(R u57 Z2922 57),(R Z4112 u36 36)⟩,⟨(R u26 Z878 26),Z2055,(R u128 Z3310 128),(R u26 Z878 26)⟩,⟨Z1106,(R Z2483 u108 108),Z3898,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1161 71),Z2589,(R Z3946 u12 12)⟩,⟨Z386,Z1391,Z2776,(R Z4043 u48 48)⟩,⟨(R u7 Z710 7),(R Z1870 u108 108),(R u60 (R u57 Z3000 57) 60),(R Z4145 u43 43)⟩,⟨(R Z940 u3 3),(R Z2220 u108 108),Z3424,(R Z940 u3 3)⟩⟩,⟨⟨(R u65 Z71 65),Z1205,Z2644,Z3966⟩,⟨Z467,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2806,Z4077⟩,⟨Z788,(R u101 Z1899 101),(R u57 Z3116 57),Z4167⟩,⟨(R (R Z994 u28 28) u148 148),Z2349,Z3545,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z186,Z1228,Z2677,Z3986⟩,⟨Z545,(R u37 (R u1 Z1666 1) 37),Z2859,Z4096⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1971 7) 37),(R (R Z3236 u64 64) u191 191),(R u65 Z840 65)⟩,⟨(R u93 Z1051 93),Z2411,Z3756,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R u101 Z2742 101),Z4006⟩,⟨(R u93 Z635 93),(R Z1762 u106 106),(R u57 Z2927 57),(R Z4118 u48 48)⟩,⟨(R u26 Z882 26),(R u121 Z2106 121),Z3317,(R u26 Z882 26)⟩,⟨Z1115,(R u57 Z2499 57),Z3910,Z1115⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1177 u95 95),Z2593,(R Z3950 u12 12)⟩,⟨(R u65 Z418 65),Z1426,Z2784,Z4048⟩,⟨(R u7 Z723 7),(R u37 Z1880 37),(R u57 Z3012 57),(R Z4149 u48 48)⟩,⟨Z947,(R u101 Z2304 101),Z3470,Z947⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1213,Z2648,Z3970⟩,⟨Z493,Z1562,Z2813,Z4081⟩,⟨Z796,(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z796⟩,⟨Z999,Z2369,Z3613,Z999⟩⟩,⟨⟨Z285,Z1233,Z2685,(R Z3991 u43 43)⟩,⟨Z580,(R u101 (R u65 Z1692 65) 101),(R (R Z2884 u64 64) u184 184),Z4102⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1997 71) 101),(R u128 Z3293 128),(R u65 Z856 65)⟩,⟨(R u93 Z1064 93),Z2420,Z3816,(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2754,Z4011⟩,⟨Z680,Z1799,(R u121 Z2932 121),Z4122⟩,⟨Z894,(R u42 Z2126 42),Z3323,Z894⟩,⟨(R Z1124 u94 94),(R u121 Z2523 121),(R Z3924 u43 43),(R Z1124 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1135 7),Z2541,Z3936⟩,⟨(R u7 Z340 7),(R (R Z1364 u28 28) u155 155),Z2765,Z4035⟩,⟨Z696,Z1847,(R u121 Z2938 121),Z4129⟩,⟨Z909,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3353,Z909⟩⟩,⟨⟨(R u65 Z63 65),Z1193,(R Z2619 u179 179),(R Z3956 u12 12)⟩,⟨Z436,(R (R Z1446 u90 90) u124 124),Z2793,Z4068⟩,⟨(R Z754 u95 95),(R u101 Z1889 101),(R u121 Z3039 121),Z4156⟩,⟨Z961,(R Z2325 u125 125),Z3491,Z961⟩⟩,⟨⟨Z179,Z1221,(R u60 Z2656 60),Z3976⟩,⟨Z525,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2833,(R Z4089 u48 48)⟩,⟨Z801,(R u101 Z1937 101),(R u128 Z3198 128),Z801⟩,⟨Z1018,(R Z2377 u106 106),Z3668,Z1018⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1250 57),(R Z2695 u124 124),Z3997⟩,⟨(R Z596 u108 108),(R u42 Z1729 42),Z2908,(R Z4108 u36 36)⟩,⟨(R u26 Z873 26),Z2050,(R u128 Z3304 128),(R u26 Z873 26)⟩,⟨(R (R Z1102 u30 30) u150 150),(R u128 Z2469 128),Z3866,(R (R Z1102 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1146 7),(R (R Z2567 u58 58) u178 178),(R Z3941 u12 12)⟩,⟨(R u71 Z366 71),(R Z1388 u95 95),Z2770,Z4039⟩,⟨(R Z702 u94 94),Z1867,(R (R u121 Z2945 121) u125 125),(R Z4141 u43 43)⟩,⟨Z926,(R Z2217 u108 108),Z3386,Z926⟩⟩,⟨⟨(R u65 Z68 65),Z1199,Z2641,Z3961⟩,⟨(R u26 Z457 26),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2797,Z4073⟩,⟨(R (R Z780 u12 12) u48 48),(R u101 Z1895 101),(R u57 Z3106 57),Z4161⟩,⟨Z970,Z2339,Z3505,Z970⟩⟩,⟨⟨Z183,Z1225,(R u60 Z2665 60),Z3982⟩,⟨Z535,(R u128 Z1650 128),Z2850,Z4093⟩,⟨(R u1 Z814 1),Z1957,(R (R Z3233 u64 64) u191 191),(R u1 Z814 1)⟩,⟨Z1022,Z2382,Z3752,Z1022⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1277 121),(R u37 Z2710 37),Z4003⟩,⟨(R u93 Z628 93),Z1754,(R u57 Z2923 57),(R Z4113 u36 36)⟩,⟨(R u26 Z879 26),Z2056,(R u128 (R Z3311 u124 124) 128),(R u26 Z879 26)⟩,⟨Z1108,Z2488,Z3900,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),Z2590,(R Z3947 u12 12)⟩,⟨Z387,(R Z1392 u95 95),Z2778,Z4044⟩,⟨(R u7 Z713 7),(R u37 Z1873 37),(R u60 (R u57 Z3001 57) 60),(R Z4146 u43 43)⟩,⟨(R Z943 u3 3),(R Z2221 u108 108),Z3425,(R Z943 u3 3)⟩⟩,⟨⟨Z87,Z1209,Z2645,Z3967⟩,⟨Z477,Z1558,Z2807,Z4078⟩,⟨Z790,(R u101 Z1901 101),(R u57 Z3117 57),Z790⟩,⟨(R (R Z995 u28 28) u148 148),Z2358,Z3548,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z187,Z1229,Z2679,(R Z3987 u36 36)⟩,⟨Z575,(R u37 (R u1 Z1672 1) 37),Z2863,Z4099⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1973 7) 37),(R u128 Z3245 128),(R u65 Z845 65)⟩,⟨(R u93 Z1054 93),Z2414,Z3757,(R u93 Z1054 93)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2745 101),Z4007⟩,⟨(R u93 Z644 93),(R Z1763 u106 106),(R u57 Z2928 57),(R Z4119 u48 48)⟩,⟨(R u26 Z884 26),(R u121 Z2109 121),Z3319,(R u26 Z884 26)⟩,⟨Z1118,(R u57 Z2503 57),Z3914,Z1118⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,Z2594,(R (R Z3952 u12 12) u43 43)⟩,⟨(R u65 Z421 65),Z1428,Z2786,Z4049⟩,⟨(R u71 Z733 71),(R u37 Z1882 37),(R u57 Z3014 57),(R Z4151 u48 48)⟩,⟨Z948,(R u101 Z2307 101),Z3471,Z948⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1215,(R u60 Z2649 60),(R Z3972 u43 43)⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z1563,Z2815,Z4082⟩,⟨Z797,(R u101 Z1932 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z797⟩,⟨Z1002,Z2370,Z3645,Z1002⟩⟩,⟨⟨Z287,Z1235,Z2686,(R Z3992 u48 48)⟩,⟨Z586,(R u101 (R u65 Z1698 65) 101),(R (R Z2885 u64 64) u184 184),(R Z4103 u36 36)⟩,⟨Z859,(R u101 (R u71 Z1999 71) 101),(R u128 Z3294 128),Z859⟩,⟨(R u93 Z1067 93),Z2427,Z3820,(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2755,Z4012⟩,⟨Z682,Z1813,(R u121 Z2933 121),Z4123⟩,⟨Z897,(R u44 (R u42 Z2128 42) 44),Z3325,Z897⟩,⟨(R Z1126 u94 94),(R u121 Z2525 121),(R Z3926 u48 48),(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u7 Z1137 7),(R (R Z2562 u58 58) u178 178),Z3938⟩,⟨(R u7 Z342 7),(R (R Z1365 u28 28) u155 155),Z2766,Z4036⟩,⟨(R Z699 u94 94),Z1848,(R u121 Z2942 121),Z4130⟩,⟨Z917,Z2213,Z3382,Z917⟩⟩,⟨⟨(R u65 Z64 65),Z1195,(R Z2620 u179 179),(R Z3958 u12 12)⟩,⟨Z440,(R u93 Z1490 93),Z2794,Z4069⟩,⟨Z758,(R u101 Z1890 101),(R u121 Z3040 121),Z4157⟩,⟨Z964,Z2329,Z3495,Z964⟩⟩,⟨⟨Z180,Z1222,(R u60 Z2658 60),Z3978⟩,⟨Z526,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2837,(R Z4090 u48 48)⟩,⟨Z802,(R u101 Z1938 101),(R (R Z3209 u94 94) u125 125),Z802⟩,⟨Z1019,(R Z2378 u106 106),Z3670,Z1019⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1251 57),(R Z2698 u124 124),Z3998⟩,⟨(R Z597 u108 108),(R u42 Z1732 42),(R u57 Z2919 57),(R Z4109 u36 36)⟩,⟨(R u26 Z875 26),Z2051,(R u128 Z3305 128),(R u26 Z875 26)⟩,⟨Z1103,(R u128 Z2471 128),Z3868,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1148 7),Z2586,(R Z3943 u12 12)⟩,⟨(R u71 Z368 71),(R Z1389 u95 95),Z2771,Z4040⟩,⟨(R Z703 u94 94),(R Z1868 u108 108),(R u121 Z2977 121),(R Z4142 u43 43)⟩,⟨Z935,(R Z2218 u108 108),Z3388,Z935⟩⟩,⟨⟨(R u65 Z69 65),Z1200,Z2642,Z3963⟩,⟨(R u42 (R u26 Z459 26) 42),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2798,Z4074⟩,⟨Z785,(R u101 Z1896 101),(R u57 Z3110 57),Z4163⟩,⟨(R (R Z991 u28 28) u148 148),(R u42 Z2346 42),Z3519,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z184,Z1226,Z2674,Z3984⟩,⟨Z538,(R u128 Z1652 128),Z2855,Z4094⟩,⟨(R u1 Z821 1),Z1958,(R (R Z3234 u64 64) u191 191),(R u1 Z821 1)⟩,⟨Z1023,(R (R Z2404 u43 43) u48 48),Z3753,Z1023⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 (R u93 Z1279 93) 121),(R u101 Z2729 101),Z4004⟩,⟨(R u93 Z631 93),Z1757,(R u57 Z2925 57),(R Z4116 u43 43)⟩,⟨Z880,Z2064,(R u128 (R Z3312 u124 124) 128),Z880⟩,⟨Z1109,(R u57 Z2490 57),Z3902,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1171 71),Z2591,(R (R Z3948 u12 12) u36 36)⟩,⟨(R u1 Z389 1),(R Z1393 u95 95),Z2780,Z4045⟩,⟨(R u7 Z714 7),(R u37 Z1874 37),(R u60 (R u57 Z3003 57) 60),(R Z4147 u48 48)⟩,⟨Z944,Z2222,Z3427,Z944⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1210,Z2646,(R Z3968 u36 36)⟩,⟨(R (R Z490 u90 90) u106 106),Z1559,Z2808,(R Z4079 u36 36)⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),Z3158,Z791⟩,⟨(R (R Z996 u28 28) u148 148),Z2359,Z3608,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z190,Z1231,Z2680,Z3988⟩,⟨Z577,(R u37 (R u1 Z1677 1) 37),(R (R Z2880 u64 64) u184 184),Z4100⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),(R (R Z3263 u95 95) u125 125),(R u65 Z849 65)⟩,⟨(R u93 Z1058 93),Z2415,Z3811,(R u93 Z1058 93)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2748 u125 125),(R Z4009 u43 43)⟩,⟨(R Z647 u69 69),Z1765,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4120⟩,⟨Z887,(R Z2112 u106 106),Z3321,Z887⟩,⟨Z1121,(R u121 Z2516 121),(R Z3916 u36 36),Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1184,(R Z2615 u179 179),(R (R Z3953 u12 12) u48 48)⟩,⟨(R u65 Z424 65),Z1437,Z2788,Z4065⟩,⟨(R u71 Z736 71),(R u37 Z1883 37),(R u121 Z3036 121),(R Z4152 u48 48)⟩,⟨Z950,(R u101 Z2311 101),Z3472,Z950⟩⟩,⟨⟨Z141,Z1217,Z2651,(R Z3973 u48 48)⟩,⟨Z520,Z1572,Z2824,Z4084⟩,⟨Z798,(R u101 Z1933 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z798⟩,⟨Z1004,Z2371,Z3651,Z1004⟩⟩,⟨⟨Z290,(R u57 (R u26 Z1239 26) 57),Z2689,Z3993⟩,⟨Z593,(R u101 (R u65 Z1703 65) 101),(R u128 Z2896 128),(R Z4104 u36 36)⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),(R u128 Z3298 128),Z864⟩,⟨(R Z1072 u69 69),Z2430,Z3823,(R Z1072 u69 69)⟩⟩,⟨⟨Z334,Z1341,Z2758,Z4013⟩,⟨Z685,Z1814,(R u121 Z2934 121),Z4124⟩,⟨Z902,(R u44 (R u42 Z2130 42) 44),Z3327,Z902⟩,⟨(R Z1127 u94 94),(R u121 Z2529 121),Z3928,(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1139 7),(R (R Z2563 u58 58) u178 178),(R Z3939 u12 12)⟩,⟨(R u7 Z343 7),(R (R Z1366 u28 28) u155 155),Z2767,Z4037⟩,⟨Z700,(R Z1865 u108 108),(R u121 Z2943 121),Z4131⟩,⟨Z919,Z2214,Z3384,Z919⟩⟩,⟨⟨(R u65 Z65 65),Z1196,Z2630,(R Z3959 u12 12)⟩,⟨(R u26 Z446 26),(R (R (R u93 Z1494 93) u94 94) u95 95),Z2795,(R Z4071 u43 43)⟩,⟨Z761,(R u101 Z1891 101),(R u121 Z3041 121),Z4158⟩,⟨Z966,(R u42 Z2335 42),Z3500,Z966⟩⟩,⟨⟨Z181,Z1223,Z2660,Z3979⟩,⟨Z529,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2843,Z4091⟩,⟨Z803,(R u101 Z1939 101),Z3211,Z803⟩,⟨Z1020,(R Z2380 u106 106),Z3691,Z1020⟩⟩,⟨⟨(R u7 Z306 7),(R u121 (R u93 Z1274 93) 121),Z2700,Z4000⟩,⟨(R Z598 u108 108),Z1750,(R u57 Z2920 57),(R Z4110 u36 36)⟩,⟨Z877,Z2054,(R u128 Z3306 128),Z877⟩,⟨Z1105,(R u128 Z2475 128),(R Z3896 u12 12),Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1149 7),Z2588,(R Z3945 u12 12)⟩,⟨(R u71 Z370 71),(R Z1390 u95 95),Z2773,(R Z4042 u43 43)⟩,⟨(R Z704 u94 94),(R Z1869 u108 108),Z2999,(R Z4143 u43 43)⟩,⟨(R Z938 u3 3),(R Z2219 u108 108),Z3390,(R Z938 u3 3)⟩⟩,⟨⟨(R u65 Z70 65),Z1202,Z2643,Z3965⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2799,Z4075⟩,⟨Z787,(R u101 Z1898 101),(R u57 Z3111 57),Z4164⟩,⟨(R (R Z992 u28 28) u148 148),(R u42 Z2348 42),Z3525,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z185,Z1227,Z2676,Z3985⟩,⟨Z541,(R (R Z1653 u94 94) u95 95),Z2856,Z4095⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),(R (R Z3235 u64 64) u191 191),(R u1 Z823 1)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2409,Z3754,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u93 Z1280 93) 121),(R u101 Z2736 101),(R Z4005 u36 36)⟩,⟨Z632,(R Z1760 u106 106),(R u57 Z2926 57),(R Z4117 u43 43)⟩,⟨(R u26 Z881 26),(R u121 Z2102 121),(R u128 (R Z3315 u124 124) 128),(R u26 Z881 26)⟩,⟨Z1112,(R u57 Z2493 57),Z3906,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1174 71),Z2592,(R Z3949 u12 12)⟩,⟨(R u65 Z415 65),Z1425,Z2783,Z4046⟩,⟨(R u7 Z722 7),(R u37 Z1879 37),(R u57 Z3010 57),(R Z4148 u48 48)⟩,⟨Z945,(R u37 Z2278 37),Z3469,Z945⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1212,Z2647,Z3969⟩,⟨(R (R Z491 u90 90) u106 106),Z1560,Z2811,(R Z4080 u36 36)⟩,⟨Z795,(R u37 Z1908 37),Z3166,Z795⟩,⟨Z997,Z2365,Z3610,Z997⟩⟩,⟨⟨Z247,Z1232,Z2683,Z3989⟩,⟨Z578,(R u37 (R u1 Z1678 1) 37),(R (R Z2881 u64 64) u184 184),Z4101⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z1988 71) 101),(R u128 Z3292 128),(R u65 Z851 65)⟩,⟨(R u93 Z1060 93),Z2418,Z3813,(R u93 Z1060 93)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2753,(R Z4010 u48 48)⟩,⟨Z652,(R (R (R Z1787 u3 3) u36 36) u43 43),(R u121 Z2930 121),Z4121⟩,⟨Z891,(R u42 Z2124 42),Z3322,Z891⟩,⟨(R Z1123 u94 94),(R u121 Z2519 121),Z3920,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1187,(R Z2616 u179 179),(R Z3954 u12 12)⟩,⟨(R u65 Z428 65),(R (R Z1442 u90 90) u124 124),Z2790,Z4066⟩,⟨(R u71 Z742 71),(R u37 Z1885 37),(R u121 Z3037 121),Z4153⟩,⟨Z952,(R u101 Z2317 101),Z3475,Z952⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z1219,(R u60 Z2652 60),Z3974⟩,⟨Z522,(R Z1579 u29 29),Z2829,(R Z4087 u43 43)⟩,⟨Z799,(R u101 Z1934 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z799⟩,⟨Z1016,Z2375,Z3663,Z1016⟩⟩,⟨⟨Z291,(R u57 (R u26 Z1244 26) 57),Z2692,Z3994⟩,⟨(R Z594 u108 108),(R u101 (R u65 Z1704 65) 101),Z2897,(R (R Z4106 u36 36) u43 43)⟩,⟨(R u26 Z866 26),(R (R Z2033 u36 36) u48 48),(R u128 Z3299 128),(R u26 Z866 26)⟩,⟨Z1076,Z2432,Z3824,Z1076⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1362 u28 28) u155 155),Z2762,Z4015⟩,⟨Z687,Z1817,(R u121 Z2936 121),Z4125⟩,⟨Z903,(R u44 (R u42 Z2132 42) 44),Z3328,Z903⟩,⟨(R Z1128 u94 94),(R u121 Z2532 121),Z3930,(R Z1128 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
