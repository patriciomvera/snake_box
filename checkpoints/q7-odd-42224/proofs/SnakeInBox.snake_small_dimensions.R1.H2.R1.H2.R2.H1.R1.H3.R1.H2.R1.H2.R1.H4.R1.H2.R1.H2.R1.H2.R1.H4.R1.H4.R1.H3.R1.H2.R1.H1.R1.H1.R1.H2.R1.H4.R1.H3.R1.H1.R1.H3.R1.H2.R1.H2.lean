import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2425602 : Store4 := (node (node (node (node (node (lf 286725) (lf 16040452263) (lf 59380406698052) (lf 116558702215196)) (node (lf 1695903) (lf 680003) (lf 139104127590573) (lf 139651399532616)) (node (lf 101715094446217) (lf 663631) (lf 68727664902236) (lf 101715094446217)) (node (lf 125905424130181) (lf 6510256201) (lf 3342661) (lf 125905424130181))) (node (node (lf 2483200005) (lf 11879686289) (lf 56631426072614) (lf 123156577386536)) (node (lf 1543675923) (lf 125908377215173) (lf 140203907735783) (lf 117661971955796)) (node (lf 14698111123) (lf 132506252353741) (lf 1153061708313116862) (lf 14698111123)) (node (lf 1035923583015338118) (lf 122060489244826) (lf 3342687) (lf 1035923583015338118))) (node (node (lf 22541129293829) (lf 12819194011) (lf 132506789388457) (lf 16107536496)) (node (lf 1946329093) (lf 1646665) (lf 8892402629997261095088) (lf 138553498501216)) (node (lf 6375858207) (lf 14698602707) (lf 3285391) (lf 6375858207)) (node (lf 8560118009301034107016) (lf 140202833862875) (lf 1695879) (lf 8560118009301034107016))) (node (node (lf 7379454313395251101828) (lf 17114325151) (lf 62129722662989) (lf 15436636262)) (node (lf 2080579607) (lf 1794255) (lf 1728691) (lf 2080579607)) (node (lf 12013854883) (lf 52232641470487) (lf 3277079) (lf 12013854883)) (node (lf 8707655931444491223180) (lf 140752589668560) (lf 13892780056) (lf 8707655931444491223180)))) (node (node (node (lf 1204357) (lf 62125695688745) (lf 130307766132933) (lf 126454307012636)) (node (lf 3288473609) (lf 1728707) (lf 9298240007368016167084) (lf 14362992726)) (node (lf 828746454143238280) (lf 1712335) (lf 17181941996) (lf 828746454143238280)) (node (lf 2751782947) (lf 696345) (lf 3195211) (lf 2751782947))) (node (node (lf 13221568645) (lf 16174686377) (lf 9076870068535266394278) (lf 138549740404776)) (node (lf 12013707411) (lf 117111747289221) (lf 9372026984762365821102) (lf 131955623329876)) (node (lf 2214830101) (lf 132506252353681) (lf 17249067249) (lf 2214830101)) (node (lf 22542538801160) (lf 68725987057741) (lf 3211631) (lf 22542538801160))) (node (node (lf 40134926082057) (lf 12752076954) (lf 1080992019110232232) (lf 647235)) (node (lf 86321931657363) (lf 1044949476249747652) (lf 1007715) (lf 138553766936676)) (node (lf 14966579355) (lf 46734814781461) (lf 3211529) (lf 14966579355)) (node (lf 11611234467) (lf 140202699612375) (lf 15301927012) (lf 11611234467))) (node (node (lf 95118293082253) (lf 17248542905) (lf 139104396091627) (lf 16913031292)) (node (lf 10256777031044749778962) (lf 1925339) (lf 16443547861) (lf 10256777031044749778962)) (node (lf 1351717) (lf 1108007568553951430) (lf 3195179) (lf 1351717)) (node (lf 1433647) (lf 7181475939) (lf 125354526933016) (lf 1433647)))) (node (node (node (lf 1335431) (lf 11879702701) (lf 9003074085041039229092) (lf 11544100904)) (node (lf 2951695242168969035784) (lf 55531042054213) (lf 62129856929895) (lf 15302516836)) (node (lf 87421711769747) (lf 1712209) (lf 69827176546398) (lf 87421711769747)) (node (lf 3154436131) (lf 598041) (lf 3342673) (lf 3154436131))) (node (node (lf 13221666949) (lf 1466515) (lf 9076870067985174806694) (lf 13423181896)) (node (lf 7748434236364146507923) (lf 8412670172895966150788) (lf 62129856716849) (lf 125358687682646)) (node (lf 10537353364) (lf 1728595) (lf 17249050849) (lf 10537353364)) (node (lf 128105521160359) (lf 1826911) (lf 3219847) (lf 128105521160359))) (node (node (lf 92919001325701) (lf 1564735) (lf 15906726059) (lf 14227767363)) (node (lf 117108525703317) (lf 745551) (lf 2007267) (lf 139653412798566)) (node (lf 18143888220177) (lf 134154714497220) (lf 3162383) (lf 18143888220177)) (node (lf 15771984035) (lf 9371954918370892693662) (lf 17046757502) (lf 15771984035))) (node (node (lf 918820095555379332) (lf 140750240546992) (lf 139104127639725) (lf 13893173320)) (node (lf 711652314142883974) (lf 6241755205) (lf 8523849851) (lf 711652314142883974)) (node (lf 2751766533) (lf 1108007568553853078) (lf 3195197) (lf 2751766533)) (node (lf 4228243495) (lf 106993846205060452603936802) (lf 139648178307096) (lf 4228243495)))) (node (node (node (lf 873787397950718084) (lf 16174686383) (lf 9003074085041038983332) (lf 11274936360)) (node (lf 14026940553) (lf 97926681079912863791333380) (lf 69826572574767) (lf 16912449615)) (node (lf 120407060603027) (lf 62127843385361) (lf 141304358887647) (lf 120407060603027)) (node (lf 127004935774371) (lf 4501428942933745877018) (lf 3277149) (lf 127004935774371))) (node (node (lf 1237127) (lf 507926) (lf 132506789404873) (lf 14362706006)) (node (lf 5704425491) (lf 12027736550504854511682) (lf 62129655382064) (lf 139652339056726)) (node (lf 1302559) (lf 102157552558725185994768402) (lf 3195139) (lf 1302559)) (node (lf 8560118009301034123428) (lf 69825364451415) (lf 1409159) (lf 8560118009301034123428))) (node (node (lf 110511187435657) (lf 1564847) (lf 62129722712165) (lf 15033172035)) (node (lf 954846693886673028) (lf 1695949) (lf 2023635) (lf 954846693886673028)) (node (lf 11208532131) (lf 1098995421161226388) (lf 3326223) (lf 11208532131)) (node (lf 95119232770189) (lf 140752589668560) (lf 10201096216) (lf 95119232770189))) (node (node (lf 647215) (lf 17181376688) (lf 139104396091597) (lf 125357748158536)) (node (lf 1677910037) (lf 15906480325) (lf 8523833435) (lf 1677910037)) (node (lf 125905424130211) (lf 794711) (lf 3277119) (lf 125905424130211)) (node (lf 12819243183) (lf 15772475619) (lf 13087506460) (lf 12819243183))))) (node (node (node (node (lf 286739) (lf 16040583343) (lf 59380406698020) (lf 117658213859356)) (node (lf 1695919) (lf 811075) (lf 130307497500845) (lf 14227767375)) (node (lf 828746454143238280) (lf 647239) (lf 140754468897004) (lf 828746454143238280)) (node (lf 125905692565637) (lf 794709) (lf 3211591) (lf 125905692565637))) (node (node (lf 4630683653) (lf 16174686381) (lf 60480052314150) (lf 125355600674856)) (node (lf 5570224147) (lf 117111478853765) (lf 140203773485287) (lf 123159530176596)) (node (lf 981871590655615122) (lf 132506252353737) (lf 1148553160883421374) (lf 981871590655615122)) (node (lf 1384489) (lf 68725987057755) (lf 3195235) (lf 1384489))) (node (node (lf 40134925950981) (lf 12013887643) (lf 128108474212521) (lf 16912842876)) (node (lf 5704491029) (lf 40136939708425) (lf 9445818464107209818288) (lf 139653010145376)) (node (lf 3468267126628559306774) (lf 14430134419) (lf 3326211) (lf 3468267126628559306774)) (node (lf 163834346455083) (lf 140202833862871) (lf 14228185172) (lf 163834346455083))) (node (node (lf 1207006483456303108) (lf 17114325167) (lf 68727060930637) (lf 16107044931)) (node (lf 5838675991) (lf 1925327) (lf 1108019663920054450) (lf 5838675991)) (node (lf 15235080355) (lf 47834326425623) (lf 3326231) (lf 15235080355)) (node (lf 1062946280693907596) (lf 17181712592) (lf 116558433779736) (lf 1062946280693907596)))) (node (node (node (lf 1335429) (lf 62125695639569) (lf 128108474179749) (lf 131951865233436)) (node (lf 5435957257) (lf 1859779) (lf 9298240007368015970476) (lf 15033172047)) (node (lf 101165338640520) (lf 1695943) (lf 16980541676) (lf 101165338640520)) (node (lf 3154452519) (lf 794697) (lf 3244363) (lf 3154452519))) (node (node (lf 10000375941) (lf 132503030800529) (lf 8781695141208057757862) (lf 139649252048936)) (node (lf 10403111059) (lf 125908377182341) (lf 9372022478413690945710) (lf 138552693194836)) (node (lf 6241361941) (lf 8855446076609906966728) (lf 17249067233) (lf 6241361941)) (node (lf 26391030841352) (lf 68725987057693) (lf 3285391) (lf 26391030841352))) (node (node (lf 9740205143287027277828) (lf 11946770586) (lf 7449960547) (lf 1695811)) (node (lf 117108257235091) (lf 1044945627757707400) (lf 811091) (lf 139653278580836)) (node (lf 12819095703) (lf 6241820693) (lf 3227913) (lf 12819095703)) (node (lf 129204227498147) (lf 122610245099679) (lf 15436144742) (lf 129204227498147))) (node (node (lf 112711552868493) (lf 17248542897) (lf 132507057873069) (lf 17046683715)) (node (lf 87421443301523) (lf 1053962173398220994) (lf 17114783975) (lf 87421443301523)) (node (lf 2751766563) (lf 999917328870719638) (lf 3260715) (lf 2751766563)) (node (lf 3288719403) (lf 6778806307) (lf 126454038577176) (lf 3288719403)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 8707908163813707907236) (lf 11274838056)) (node (lf 9731940489) (lf 55530236715013) (lf 69826572574827) (lf 15436734566)) (node (lf 10671595675) (lf 62128917192781) (lf 69827176546366) (lf 10671595675)) (node (lf 6912532515) (lf 1794139) (lf 3227987) (lf 6912532515))) (node (node (lf 13221798021) (lf 303125) (lf 132506789404901) (lf 1409103)) (node (lf 1220629) (lf 1630279) (lf 62129789829200) (lf 126458199326806)) (node (lf 10537353356) (lf 5839167571) (lf 17248952545) (lf 10537353356)) (node (lf 97318121808009) (lf 69825498701915) (lf 10201653272) (lf 97318121808009))) (node (node (lf 110511187370117) (lf 8523341871) (lf 16040943787) (lf 14228676692)) (node (lf 117108257235077) (lf 876623) (lf 2007251) (lf 138554572243056)) (node (lf 10625756950164884652056) (lf 117112082825364) (lf 3211535) (lf 10625756950164884652056)) (node (lf 1053937981860438178) (lf 1843297) (lf 85772107743256) (lf 1053937981860438178))) (node (node (lf 918828891648401540) (lf 17181425848) (lf 139104396091621) (lf 116561655005256)) (node (lf 963857191810515078) (lf 7315628109) (lf 8389615723) (lf 963857191810515078)) (node (lf 6778331173) (lf 9076798001593970114710) (lf 3244349) (lf 6778331173)) (node (lf 7449468967) (lf 15504023779) (lf 92369446043676) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 11879686313) (lf 1892455) (lf 13892911144)) (node (lf 14027202705) (lf 117111747322053) (lf 110620845065368920025317422) (lf 16913129596)) (node (lf 14698127515) (lf 62128917192721) (lf 1153061708850118878) (lf 14698127515)) (node (lf 127005338443943) (lf 14967070931) (lf 3211615) (lf 127005338443943))) (node (node (lf 1368199) (lf 311318) (lf 132506789404841) (lf 15033794656)) (node (lf 1946361877) (lf 127008023060679) (lf 141303419347177) (lf 125359358771296)) (node (lf 2080595991) (lf 14430150867) (lf 3219847) (lf 2080595991)) (node (lf 8560081976655523119240) (lf 69825364451359) (lf 1597575) (lf 8560081976655523119240))) (node (node (lf 110512261177481) (lf 1564831) (lf 68727060930667) (lf 15033983072)) (node (lf 954848892909928580) (lf 1679555) (lf 2023603) (lf 954848892909928580)) (node (lf 11476967587) (lf 134154714382484) (lf 3178773) (lf 11476967587)) (node (lf 130303739125901) (lf 15101313232) (lf 13087473688) (lf 130303739125901))) (node (node (lf 1216014783430770704) (lf 1597507) (lf 139104396091565) (lf 126457259802696)) (node (lf 144128933447761928) (lf 13758931085) (lf 2072701) (lf 144128933447761928)) (node (lf 125905692565667) (lf 6510272537) (lf 3350935) (lf 125905692565667)) (node (lf 11745452199) (lf 15504007331) (lf 109961632350236) (lf 11745452199))))) (node (node (node (node (lf 1161964990027153412) (lf 8781505959783715651750) (lf 55531914428452) (lf 123155772080156)) (node (lf 927837191354318982) (lf 1614019) (lf 139104127393965) (lf 14228774996)) (node (lf 84122707067016) (lf 778319) (lf 140754468897004) (lf 84122707067016)) (node (lf 1026913085091496068) (lf 6510256153) (lf 3227975) (lf 1026913085091496068))) (node (node (lf 10000343173) (lf 132503030833297) (lf 135805726957799) (lf 126455112319016)) (node (lf 10134659219) (lf 125907571875973) (lf 9372026984762366017742) (lf 125358553464916)) (node (lf 1286173) (lf 123709085524113) (lf 17249067261) (lf 1286173)) (node (lf 26940786647049) (lf 68725718605909) (lf 3228003) (lf 26940786647049))) (node (node (lf 22541666230281) (lf 12752142506) (lf 132506789159081) (lf 17047060606)) (node (lf 5704425477) (lf 44535120453641) (lf 9445818464106941382832) (lf 126459138850916)) (node (lf 10671579287) (lf 14698569875) (lf 3350935) (lf 10671579287)) (node (lf 11745468587) (lf 123710025162911) (lf 14362402902) (lf 11745468587))) (node (node (lf 86321394720901) (lf 17114325151) (lf 68726792429645) (lf 16107724912)) (node (lf 5838659603) (lf 1794243) (lf 16980549861) (lf 5838659603)) (node (lf 15235113123) (lf 52232641372183) (lf 3244321) (lf 15235113123)) (node (lf 1062944631225090188) (lf 1859683) (lf 117657945423896) (lf 1062944631225090188)))) (node (node (node (lf 1597573) (lf 1369121227842846736) (lf 130307497435301) (lf 138548935098396)) (node (lf 3288604689) (lf 1613893) (lf 9298240007367613317292) (lf 15034081376)) (node (lf 101165338624136) (lf 1827023) (lf 2089087) (lf 101165338624136)) (node (lf 56628003282983) (lf 6510157849) (lf 3260747) (lf 56628003282983))) (node (node (lf 13221601413) (lf 16174686353) (lf 9076843046387410583718) (lf 1409091)) (node (lf 12013723795) (lf 7822338331541218279556) (lf 1974385) (lf 139652204838996)) (node (lf 86322065875085) (lf 8855378520966094717072) (lf 141304224686305) (lf 86322065875085)) (node (lf 26391030824968) (lf 68725718556749) (lf 3252619) (lf 26391030824968))) (node (node (lf 84122371432581) (lf 1024029) (lf 16040960235) (lf 1597519)) (node (lf 117108525670547) (lf 1044949476249747592) (lf 8188084306) (lf 131956831289446)) (node (lf 14966579351) (lf 414377900465750036) (lf 3326217) (lf 14966579351)) (node (lf 15772000427) (lf 8265145767599913156766) (lf 16107233392) (lf 15772000427))) (node (node (lf 95118293049477) (lf 17248493745) (lf 139104127639781) (lf 17047249022)) (node (lf 118207768879251) (lf 5436448837) (lf 17114783959) (lf 118207768879251)) (node (lf 55528088969251) (lf 1108007568553951382) (lf 3178801) (lf 55528088969251)) (node (lf 3288719399) (lf 7181492323) (lf 131951596797976) (lf 3288719399)))) (node (node (node (lf 1597587) (lf 11879702697) (lf 9003056068993060733092) (lf 13087604776)) (node (lf 14026940557) (lf 55531042086981) (lf 69826572574823) (lf 16107044943)) (node (lf 120407194837147) (lf 62127843418129) (lf 69827176415294) (lf 120407194837147)) (node (lf 6912598055) (lf 6376104027) (lf 3277139) (lf 6912598055))) (node (node (lf 7231862348606289805445) (lf 294932) (lf 128108608659657) (lf 1695916)) (node (lf 1677893651) (lf 56630687899719) (lf 62129789829168) (lf 131955757547606)) (node (lf 86321998758028) (lf 6107603027) (lf 1157564759124345056) (lf 86321998758028)) (node (lf 128104984289417) (lf 69825498701911) (lf 10470088732) (lf 128104984289417))) (node (node (lf 110512261111941) (lf 8523341855) (lf 1071986469458690218) (lf 14362001475)) (node (lf 117108525670533) (lf 876635) (lf 2007219) (lf 139654083887216)) (node (lf 2617548835) (lf 134154714497172) (lf 3244303) (lf 2617548835)) (node (lf 97318390292621) (lf 436900847076114464) (lf 92369177608216) (lf 97318390292621))) (node (node (lf 647185) (lf 17181425840) (lf 132507057823949) (lf 117661166649416)) (node (lf 1253401) (lf 14027432133) (lf 8389615707) (lf 1253401)) (node (lf 6778298373) (lf 712789) (lf 3277117) (lf 6778298373)) (node (lf 7449600047) (lf 15772459235) (lf 11544002588) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 97318390276241) (lf 60480052543558) (lf 116559507521576)) (node (lf 936845489248239752) (lf 125907840344261) (lf 110621361574202983892762670) (lf 17046683727)) (node (lf 10671579283) (lf 101553310987325458780586000) (lf 1153061708850118846) (lf 10671579283)) (node (lf 783718705347707014) (lf 14967070875) (lf 3244383) (lf 783718705347707014))) (node (node (lf 1630343) (lf 12416524441) (lf 128108608430249) (lf 15302230116)) (node (lf 1677893637) (lf 8486430125394151096454) (lf 132507057856689) (lf 126458870415456)) (node (lf 4228112407) (lf 14698586323) (lf 3227907) (lf 4228112407)) (node (lf 8560118005452542083208) (lf 105784551419033653416149022) (lf 13422878792) (lf 8560118005452542083208))) (node (node (lf 110512261243017) (lf 2089151) (lf 68726792478821) (lf 15301640259)) (node (lf 1237015) (lf 1794253) (lf 1859795) (lf 1237015)) (node (lf 15235063971) (lf 1761367) (lf 3195157) (lf 15235063971)) (node (lf 792728653582860428) (lf 17181712606) (lf 109961363914776) (lf 792728653582860428))) (node (node (lf 1433745) (lf 565315) (lf 132507057627309) (lf 131954818023496)) (node (lf 101715094462613) (lf 15906480269) (lf 8389615725) (lf 101715094462613)) (node (lf 95119098552453) (lf 712777) (lf 3178821) (lf 95119098552453)) (node (lf 12819226795) (lf 8634112179769926238370) (lf 10469629980) (lf 12819226795))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 59380406452260) (lf 125354795368476)) (node (lf 1187857) (lf 1630403) (lf 9298240007368016167116) (lf 14362001487)) (node (lf 101165338640532) (lf 909391) (lf 17181942004) (lf 101165338640532)) (node (lf 1368103) (lf 696393) (lf 3342663) (lf 1368103))) (node (node (lf 11074084997) (lf 11879653521) (lf 9076870068535266394310) (lf 131952670539816)) (node (lf 10403094675) (lf 125908377247941) (lf 8855513644349823500462) (lf 126458065109076)) (node (lf 1946378261) (lf 132505178546321) (lf 141304358904033) (lf 1946378261)) (node (lf 26391030841380) (lf 68725987057749) (lf 3342691) (lf 26391030841380))) (node (node (lf 40134926016521) (lf 12752142490) (lf 1080992019110461640) (lf 13423370312)) (node (lf 83418980732527781374738436) (lf 360328107062231048) (lf 9445818463007429755056) (lf 131956697071716)) (node (lf 12819095707) (lf 1744981) (lf 3178761) (lf 12819095707)) (node (lf 129204361732267) (lf 140202833862815) (lf 15033491552) (lf 129204361732267))) (node (node (lf 95117487743109) (lf 12819308721) (lf 132507057873125) (lf 16912449603)) (node (lf 5838725143) (lf 1925315) (lf 16980549845) (lf 5838725143)) (node (lf 8338730055520019054755) (lf 135804116066455) (lf 3227943) (lf 8338730055520019054755)) (node (lf 1062946280693858444) (lf 6913040483) (lf 123155503644696) (lf 1062946280693858444)))) (node (node (node (lf 1204359) (lf 97318524526761) (lf 9003074085041039229124) (lf 139648446742556)) (node (lf 5436219409) (lf 55530505183301) (lf 1957999) (lf 15301640271)) (node (lf 1269787) (lf 1958095) (lf 69826438225983) (lf 1269787)) (node (lf 6912548903) (lf 794649) (lf 3342667) (lf 6912548903))) (node (node (lf 11074183301) (lf 1466531) (lf 9076870068535266164902) (lf 1597612)) (node (lf 14161240211) (lf 8412634141899923931268) (lf 62129856946225) (lf 123159664394326)) (node (lf 86321998758028) (lf 8855446076609906966672) (lf 17249050865) (lf 86321998758028)) (node (lf 101716705222823) (lf 105180088500219139439820828) (lf 3187075) (lf 101716705222823))) (node (node (lf 92918464454789) (lf 21207416860) (lf 15906726115) (lf 1695939)) (node (lf 86321931657349) (lf 647245) (lf 2023669) (lf 138553901154406)) (node (lf 53328528793625) (lf 117112149942421) (lf 3244301) (lf 53328528793625)) (node (lf 15772016811) (lf 9371954918371161129118) (lf 16912539772) (lf 15772016811))) (node (node (lf 112711552966797) (lf 12752191664) (lf 130307900350637) (lf 13422420040)) (node (lf 118208171548823) (lf 7315529805) (lf 16577781975) (lf 118208171548823)) (node (lf 6778298403) (lf 1108003719927611542) (lf 3326257) (lf 6778298403)) (node (lf 4228259887) (lf 6913024035) (lf 138548666662936) (lf 4228259887)))) (node (node (node (lf 1597603) (lf 132503030849705) (lf 9003074083391570215076) (lf 109962437656616)) (node (lf 11879456905) (lf 97926090784102505085681668) (lf 62129856897071) (lf 16107823216)) (node (lf 10537361555) (lf 62128917192777) (lf 69826371108926) (lf 10537361555)) (node (lf 10847144907794660253730) (lf 6376087635) (lf 3342675) (lf 10847144907794660253730))) (node (node (lf 1122439) (lf 507942) (lf 128108608659625) (lf 14228488276)) (node (lf 1946329107) (lf 12027664488512367419458) (lf 62129789599792) (lf 138552827412566)) (node (lf 10537304204) (lf 5704933395) (lf 3162371) (lf 10537304204)) (node (lf 6789194545579406164104) (lf 69825498701855) (lf 11275395112) (lf 6789194545579406164104))) (node (node (lf 92919001391241) (lf 1432213954964602910) (lf 1941613) (lf 14362894422)) (node (lf 702645114753925252) (lf 12175328519692063703106) (lf 2023651) (lf 139654889193596)) (node (lf 441375855776923683) (lf 1098995421161226388) (lf 3260687) (lf 441375855776923683)) (node (lf 130304007577771) (lf 141302345490641) (lf 11543969816) (lf 130304007577771))) (node (node (lf 647199) (lf 140750240546992) (lf 132507057823917) (lf 123158724870216)) (node (lf 13745439023113) (lf 15906513101) (lf 8523833451) (lf 13745439023113)) (node (lf 95119098552483) (lf 5839167513) (lf 3244351) (lf 95119098552483)) (node (lf 11879702695) (lf 15369789603) (lf 10469531676) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 132503030833321) (lf 60480052543526) (lf 117659019165736)) (node (lf 1204243) (lf 112713432342661) (lf 132507192090855) (lf 17047347326)) (node (lf 14698143899) (lf 123709085556937) (lf 1153061708849987774) (lf 14698143899)) (node (lf 1035920284480454790) (lf 14698569883) (lf 3277151) (lf 1035920284480454790))) (node (node (lf 1122313) (lf 12416516248) (lf 132506789388489) (lf 15436447846)) (node (lf 5704458261) (lf 8486466157489704943750) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 6375596055) (lf 14295916691) (lf 3252619) (lf 6375596055)) (node (lf 8560118009301034123400) (lf 123710025195735) (lf 1105999) (lf 8560118009301034123400))) (node (node (lf 6198790635083801870468) (lf 17114325167) (lf 68727060930661) (lf 15302418532)) (node (lf 1677910035) (lf 1925325) (lf 1859763) (lf 1677910035)) (node (lf 11476983971) (lf 6376054807) (lf 3227927) (lf 11476983971)) (node (lf 1062946280693907620) (lf 140752589668560) (lf 10201194520) (lf 1062946280693907620))) (node (node (lf 1695889) (lf 581699) (lf 139104127590605) (lf 138551887888456)) (node (lf 101715094462601) (lf 1695823) (lf 8389501021) (lf 101715094462601)) (node (lf 125905692598437) (lf 712729) (lf 3227973) (lf 125905692598437)) (node (lf 16040452267) (lf 1876069) (lf 13892812828) (lf 16040452267))))))
set_option maxRecDepth 524288 in
private def p2425602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d4137823d104a14ac29980fe833f0a0c266410184aa08e409f87ae81ff04040ec828905ce003400b861510421d5411a80b30262044c04281c503be06141c383750c8e195c0cf872d086a03fc393419f833e1294102427b83862012080c38702020e1c22b84fb0ef20b6c173827b0c9a199433686150c8e121c2788763074a0eb41a5823502d21d2c0ed8249022602140f4882304aa206c18883db0f8a0ec421a8511092a1982080c101064a191c379481b896612e4249820b0e191de63bc881b10531e1409b47ad816608d20e5c1cb03bd040603487ad02020272412c819105220940ec4829904a1bca413c3a70a0120961c1865a904708dc2898187091e08123aac16902e6077c32f81c50eaa021426a86f6904301a43d6878503cd206640c8724903f0fdc0b347378e6e1de440f481780d2205c09b8133005e045c06c46f38ef21bca40fc74b026e04cc0ee811b022e114406c82eb004a0bdc04e473783be079c0e4806d00321cdc40ec117048d1bce37981368427089410980848fc703743e8c18704751bce06480cf00321cdc2c7c1c904890766379858f0fc601b40ec87d08fc71f8c099458f80d21eb40f180c9019e163a40dc6f30e961de603681db0fa11d2e099874b03b91bce0f3806903ce077c3bc806d038a07240e68737010a00641758113019203ac1a280b08b130164379449b85ae126c2c485b10b51206603487ad0f0a205e099824103b920561ba83890bc9204e02e810c90230734122480f82e61b1a406c0cf00a2040a2c7c1c90031150e23b8418866b00142a1857b0b1e169c16b83f1066a1332404c44d08a2202428e421984321f62405c16302c2138a404c4db0489201e12e85208a7714ec03d421984ba0864294875b0226092412384db045e1ee428e48058312055a401c47702fe1062400c389049a174a3ffc4eb094614723fec52b0fb11fd630183c50be6180c07787f506d50f86186830907c11fee01c803702151fe6126860e8fef093430547f585660aec3048371831e1254211436b86d613641b847f383ce11440ee47f189de0aec1b847ef81ba00fc08247ed830e063c3b9863e8b570824105857984ae15e403d45578b56155a3f5c2230de51fa61c183890bcd1f9e0b9863c8fcb0ed43d747e38e96078a379c3270de51f86034812e8fbf09443d785d10e491f7612882748fb709342fa47d984ba09d23ebc439094213123eac1730eb11f4e11e82788fa31cdc122434989960d2420247cf81da0db2209c17f07e6104a3e6c251091e144a3e5c14b01091f2627782bb07e6109c1b88705891e1c123e3c2510dbd1f1614282870591085611382148f87015c04e47c1861e0c2426244198832134420947bf862e12e23dec0dd07620db23ddc3f307ea12aa3dcc45303a51ede0bb81c903b91ed60e481668f6705a40bb817d046a006405987b1822e04c23d7c4f10a291eb603481368a6f16bc29b80048aff16b42bf47ab83da12d23d4c05d037d152e2d6854a8f4f134c28347a5843609c23d1c58f05ad1e860b981ac8f3f115c285479d89b20d421adc4dd08610d4e1a984d306b51e6e02e82ca8dd3038406f86e88f3305cc11a478985221e223cbc0e304711e5615a84208f27088410880848adb08342b6807a8aa7154c03d479187ce10723c7c0ed01611e3624287788f1710cc208458b8b160b5a3c4c3e708011e1e14884068f0b02cc3c1c16904691e0621b84108eff02fc11a477d8a121dee17e81368b331114263458d8b32150616b85410b191de603781e68eef0a9420a4775839a07923b9c3f309de0aec21a842c8ee3063c0d3476f831e06a22bcc5570b5615e22adc005018e14dc2d7855a8edb0a9c1a8476b867a0d623b4c3f3054210d420a476789d2060415584148ecb097428e4217842e02123b1c4f10a011d8619d86d989d21b623afc0d306ad1d7602982a305951d6e116821901091d661f384028eaf091c1ce85228eab0a1414584168e93086c3a4474b838a1d2a3a9c2a1081d1d4624a84b28e9f1494282474d8b120b5a3a5c11301091d260bb81b68e8f03443a2c4e70e870cec1aa472584b21c923a0c3830d551cfe1da85148e7b13741aa473b86460f8a132c25f04c91ce60df815903811cde118822f00311cd619d84ed06dd1cce12686288e630fcc207472f848e1354283472d857613bc1b7472b89d20a8420a472980321c9e142828705951c9612d8084842b0854042472384ba091a390c25d0a3d1c7e19e835485630b3416582f505611c7627385068e2713a426e83f70e260d5a38dc21b0452190238cc4e5090214122b4c5b10ad1194e32980188e2f0c8c166471587ce1012389c0cb003115ae2d5856a8e2308a425f470f8292048a386c07b05ae154c2d885888e170a341ab470986760dba383c145015603c2382c3b10a211c0e22b85048e03063c20f46ff88ee08940f38095098d1bf61bf86748df70cec1b446f981960cfc1aa46f78226091a37ac06903cd15662c3854580f615142ac46f380d20272378c15f03411bbe11182748ddb115c28446eb868a138a374c00500f614e42d885528a7f001429f853c8dcf11cc28146e5800a0b5c29e86e38b5a162a370c0050a8a150a132c265010915b62a885af0ad914ee2a9853b0a72062400246df831e08da36ec195092e107a36dc379071e179236cc2a106a1) (ReplayFast.packedGroup 6 0x112e22584cc910301cc09b46f584421bd243fc58b07d614fa43ec5f70e1921ee111800490f30e44339458d8926144a1d7c58d075d21de231850081ef03dc0d4487586020c1c259416d87d605b2439c3f3086a1042438c68f0cba1c32416c237105a08e2437c3f7082d21b634d8017001a005430a46578d0a195a373c4e50dcd20de239883690d711ec242886888e711cc23f88698d2e005c0068015003120de363869108f2005c006883690bb11ec42e48678c8211cc31e4865840e09d2431c25504a6154a0b6c16d0805007e0d3801f0355218629285310d85217e1808307096d217624086c690b70a2414584e290b3149434e48578a6214bc35f48558c8a1b2c429c48109ca142a140c307060a14420cfc281033d213e30d884e90a311842c5484f801a005c00a85ae909b0ec4425c4950a21036605380d8909311641f48402908f124c22c84b4908b11b42854657801a195a417c00d105d210e22684a69083109c216820109510a461488404907f063c1f38420907b11ec284483b87660edc3864049809206b21adc35b06e520e631a864108f220c60068830808b011410581ac906f00542dc48358aae0db2419c3b105660daa418c015002e16b2417c017002a16d232bc0170cad20b60c581890dd120ae1818559057120960a280ab01e51cf6268873c9047086c11e826e90430aac019848703cd20761188811002920663468817871e1782402c23110391eee3dd868c900319c41c5868c8ff308c41a987f5814e091a3e4c5db06fe17e23e2c62f071e176a357c6db0d5e0dfc2f347bb86f21a223dcc24104d6078a37ec7b90dfa17723dcc37d0722179233bc7b30bce0e4433b47b3871e1e6e1c585dc8f1f0dac1b684ef05791de6118822f05c91dd602c832701391dae065878e8e9b0be41ac46f18cb6091a334c04f0139084610882210cd1154626d82468a830ecc1da87a30a82154437083eb099919b6274841681d708c419f80eb023a02c2334c725010a044c1244665845e092a330c4d509c20d6232fc5f302e6181a215c42b09ae10ba32dc12105c9195e00a85c28ca7094412e87e50d3d193e26a84e1045e193614283588c8f07140e485a3010901c60168070843314a410c40198b9a0062317c5c70c9d18562e7864c8bb716cc2ed45c38b86194a2fcc5c50c8d16fe2e5862e8b6b16d42fc45b98b9218522d8c5d10b6116be2db85ae8b5b16e42d645a78b7a169a175c5c105d515ee2df857a850f00f414345bb80761bc215fc30b057d0af618582bc8b4717042d142b986060ae215bc303056d0ae613f82b8856f09fc15b42eb8b760baa00bc01705d5003600682ea802b005417540198cca0062327c65b0031193633480188bb7176c00c46478cae0062317c661003117e62fc80188c2b197c00c45b18cda00622d7c615003116b631780188b4f191c00c45a38c9e00622bdc64d00310b961728018850f0a1c00c42898512006216dc2db00310a16142801885170a2c00c456f8af615ba2b1c57b0ac515362bd854c867316b419c45678b5a159a2afc5ad0abd16162d685848b2716c42c945978b621d320f4c5b103d115c62d885708abb16c42ae407b8b5e01ea1f8c5a707e1164e2d183f08673164c19c45958b2e0ce22a8c595067101ee2a8807a8aab155403d4727886a1f2210cc76b0431126e183849a8e270a2c38942b18e4e0ac20ecc23d03b11dae11182d6882710dc2094769867a0e823a5c4710ee90ce6140833887e30a0c1f8429984fa0a6224ec30709390ef618283bc852f09f414b431d86020c7239dc30f0f751c1e27487688de7139c3b542ad850a0ab2030c03700c1017e01b805e865b0c24196432f86120cba195c309065503ce01c80f281e300e407846f183f61bc2253c30f094d067601d819c834300ec0d043cf861a0f3a157c285055d12a618784a887fb0a2c1fe43cd861a0f321e8c30d07a10afe14382be89570c3c25542bd850e0af2371c1ff0f71155e01c87068a73125419ac3e7083d03fe1b98688800b03fc002824d0bfd001600280ff1001066e27782bb084d001607f80050a71040615d879a800b0dd41c1838709e203d412685f70bfa17ec3028603094a182c08086f30be61fd400280c501720d2c280846308b6117c11983350c0e094c2ab8187031e1dcc304400589e2093408085f9046a05a4002850108ae079c0ef81c5039a0214192806b07b60efc17540058bfa17dc27883a5075a13fc0cd825310360c443718493092a0012371c51107620f6a0cdc4f10a261b7c2498005800a1b8c0cd46f3847a09bc12887250b4b08dc11c8057030e03740db87850205155e11d81a7035203a404485610a7b155c03d453b831614ea29cc0ff07061fe43ec852b049a181219ac2370dbe062419a44a58a661cea16bc5290fb1066e1d282d6800b169429e823502e205ac0b9800507e20cdc26640ff81fe066c1c485e0840b038c11d41e98a7200120cdc74b01fe0d1c252827504de14ac299823f03460d1c07f84a50de60054006864d0bb619b433280d9017e040409b8131046a01a40898169010a07a40e281df08ae1de42478495040a066c3304779896a12cc3aac08f0ad91d2e07f87e88e6f013c0db46f38f661cda252c8170e4903fe07f8309061a0f6c25242d7875a0b5a252c3830d190b9e24a851283b3015c3a440ff9032)) (q (ReplayFast.packedGroup 6 0x18d2063c4f105fe1e640d8824d0476010c02380a111ba157406344bb8d2e0f4c0c78693087220021d5c30b061a13bc37d435b86160c3418786df046e08e4349818701ba0d6a149c1ed035105862978160843f14cc0b0c595098504b634b821f05c20b8c41c869708ae04b40b084bb0d221a6c1d58293100e1a7a149c1610d2e115c25d84f10a020f8434683a302c21a5c21c867108ae04b40b684bd0976192c17f81730806101c1f48293051e1b9411a80a10a831f7411c43ab8d221f54349433180da035409b4161825a0eac22b869706621994299852f0d1a1a6c2a086930856068c1858083061e06740b18161084e13bc12286530d11150634881730a811996184830f098a165611186348a831d6434843318d2e087e23b8634836305cc0d441af8a52201a096c6970756186c31a82e110d624140d784770d2224a434983e7043e115c171830905b20c3c3ac816903ba100414681b1098a111433887890d0a09342ff880700da1a7c09684f1099a0cc42a0412d819a04b433285a28a830d6433084d102ce092c08b85a28363186c0b486970c6a087c0d784bb037214cc11e8818835f1a5c31a861b0362087c0d7849b830e08dc12882708363061c22b869705c218d4435890508ee1a44294869f09e21404299868d074e0e8c30d823704760944129849b07d2133405184030f82165407181b089370b6417082e30d2e18d4435890508ee1a4422b824d0bfe0eac124811709e214041d483a70746186c32582ff0f461f043ac82350d26126c05087b50a22168c00d85408f83192c0b781750dc2037c0d8c8230bc106be0d881af0f810eae17082e310720eaa496c36b0d1124a621d842a875718d434b869b08ae0b8417182d90392075c0ed83ab0f8214a4299869f0d1a13c44138685049a24a21d5c69b0d2e115c0eb84bb03b6201c1d5869e900f0c3418788069257037c11d49298bfe04cc09b811701aa168a1d5c4f1075614021adc4ef06b50eae17082e306120c3416c827507be09043468133075617fa493c7550d25249612e85250a411d563aa8691124713942858921890218d23aac63507ce0bfc11781c902ee163c10d890f04a2077c34f8457092a08e436e8517096a12cc09f8754914322843928272923f05cc36247bd8f7a145248ec1031237037411c47b583321ed2414c58f1236072448e882903b9247600881c90421203e407862683cb05ec0f2891788de245a48dc01100d21c9248cc48508e2005a48bc483002d245622f840692270a6c1a84911854603541ab490f84ba0912486c06d03cd073e12c81cf0489119e2338410921707140ee47cb8236091a0fcc451048901960328136812f00dc13c827303f2025c3e547cf86861f3a484c17102d614fa3dac22f07f605dc3da4907831e08ea482c47d08d621b2481c11b026923b60e6846b093e1152473c11b0741221e2748887081d225e11e8057020515060cf854090430aa4410487d84fe225a246c4d110f90026007800888570c2c187842a8913122416f848c8a830c142a0481b90ea206a410c02d1041232e13e88e690770c1441d4897860a225a43ec4dd11d914de13e85368bfb17f443e48b7841222da39bc4351195193e118864e839711bc0e5421d843a1cda3c5c3f30f151dae1a1876a907321ac41c484589ca2112435c47110d511ce236847290cf217443349018a5e20f2418c635106103ae06580ea80e30bec03842bf807a0afa15ec03d0579072e0bd81ca91ff04dc098806d022e16c2449c69f001a224a47ec1c504890a461f382908e1702cc38548fb839a092a47cc2a106ad23de238850491271a7c00b80150b611bc626c84cf1125056e12c824b02b6074a004c1210462004c00482e90de207f412548f589ae133c20848f3844e2362478c20709711cde0be8736912f0ed41d9889691df110c20748ed86a20d5401880a5051523ae2708368809f089c02781c091d3045c09a479587ce1e52473c28f05261b92472c17d0381221624a888491c706040e048e189e20b9a46fc2bb059507f60fe81d291bb218c2a983b70a29236e22684aa91b3016c0e048d781a20d4a030c061021523560838025021520be0dc8097037917fe2ff882e885f13bc21e82bb085d234e240874e868b0d1405383a091a3005400680d683d708d412780b9018a15cc2ba853f0ad621240c483eb02ae069c0f581c2919f061c0db487f87d221fa2bec7ad06a914de29b857d052d140e273850285730b1c1be82b8919b05bc29f48cb87e61dcc441819a919300b427482fb0559231e044808b09711d4e2748752918b053407848c384761084460c0dd05660dba45fc45f0fa922f60b98406917705cc0d348b9804a00bc0de4751862e1d4245bc497096d1e4624a8790916b132428048b3851a1002458c36f06d2053405280f0915f0b9c264841c915b0ad4211485188b22142455c33b06a122a606e836a8213034c1ab80290211229e27c8510914b0a8c3af48a3862e12da450c22704f1227e0c78204913b13841aa489983f6226244dc1750469163e117858e9133057c0e942178456085a44bc2b70b0a162a44ac1730809156620f841d031a156415b489381a20d52448c351111f0d5401882ae911b02b4079488b89b6137c2138431087a05840ce488989d20a8420a888789a213741ab4885876a1442441c2010339) (ReplayFast.packedGroup 6 0x23ae23881cd03bd239e1fa841085e713e41d9851485e30bc417948df871e1fa42f148dd81a61c4a468c0470a7522be24a88ae918b139c38f488f911e22aa454c0c511350c1618383050a2d22860bf88f4841f083c48547bd8f7a08e2441c30909c20cf419f8289048a04b40e6800c90f3199c0cfc4f1033d20ce12288330495211641888450c791e261fd822f0f11210648d872c8f830a9420c4337892a1f02199c333066e03a2419c14702451bae11886ea8ab706242ad48298462045c47d8014903b063c211823b056622a219ac18f06690ac61588033059520660d5801f0095205e26d88ea81630324058480d805a0aba058c23101da02c2403c2310161200623d850a85e70bcc20347e1823604c23efc42d084e05660ac888281630d0c05847c1883e132442547bb80ba0a8422182ca8f270a8421f82c88f13139c271475f89d223e2326c2890c991a3601b868c8eb7003c08b87e101091d56242850a8ab702842ad473f8c0e1c9642985f48de3034406480cf0b851a7e19e88e68163045c0584693801a005c349469b89d20aac3af46978556060c3364693802a176a2c4c00d002a005c2dc4225844a1622348c05902191a3602c80848d130e2443c468581ba20ca338c33b1225199606a80648ca7003400a80170bf1192e00a800d002e18ba323c11305c2001231ac24d0c110a9e15582a705d6005400b82848c371bbc31f45e1802a005c00685be8b83139c29285068b470a9c24184188a831394283448d90a618ea215c8530c7d108630a83f185460d4a1f0c0170b4d0f7e05980fe87570fcc0bf841486c31f9c308435b855616d218ac2310c5d0c3e462836880ff01fc450409780fe025a10ac07f04290c3603f8918861701fc48b41e580fe0792184c07f10510bfe03f88d0842f01fc10b400d80fe003200ac07f00290b8e03f881c85c301fc3c9421180fe084200bc07f002d099603f8264843301fc10c42a980fe1f7a109c07f04250a7e03f875a84e301fc392408580fe02120e9c3f308ee1d4a0dac055053e237a0afc06f03ba00bc09b412d81aa0aa41a940ff851a0d4a018c35100620d52079c3f3108a210204dc099013606fa078c79f0801039e0ff84a8818f0fe4476408b8d62120431c408380721232040c08b096d01fe03f80810d120944185830d115208e2040c27106ba1eea03fc0ff0d3603c403f80810a622062040c4cf01fe141c34d407f81e2039c11e84db01fe1a6c03f80c7010602041718245061e22640e98013124e09bc21584ef036a03cc08540f181060b8c07882ff025a091c124822f061e074a096c0e7047a0b84040812d048a08bc1188123101a168a096c0e701060b8c184815f02590c2607f869b01ce01fc063808305c60c22187c82301cd0c26349875502590bfe07380ff0d3601fc063808305c60bfc4128823061209140e9815f124d0c26185830d11d50bfe073808305c6091c124822f025b208c0e940f1810204b42ab80f1015a091a16cc5310a0d04b62f083ab06160c341b540ff81fe1a7c096852b07c103fe06384ad0a1a13ec07f853504e30c2418683da83d703343d840ff81fe039c2e08635033b086c00240ff81ce1a1407f8689033a08f419d830b061a0dac1b480dd0aae08e41288550833b03fc34484f1018e039c0f584ef0d260b9c128819d04e107ae185830d0df5067610d863481ff039c31a821b0fa61784071854081cf186c03fc1eb018e0b641ef85c10616020403f830f0c6a03fc128825d0dbe08dc1ad82390d3e1a4c34480e709e2145428980e507720d8424984cd07ca06740c384310036136c210419d831207ac063864b05fe14fc370853b0b16082c1f88465062a12e207fc1eb018e0f7c0d1830b061a091c2a884e1033a191c349869f031e1254278823b0a22108c06e836501fd0b6632982e305c20b640f5824d0bfe0f7c098465383d60b8c17082d9049a17fc06480cd0bc20e24342454b851a101a1efc3df0a95191e186830f04ba148a2a5c2e105b20b8c2ff824d03d50f7e32381eb0b820c2c184830d061e18d42a582510dbe08dc11c835b0d26061c344825d0ca61a7c34684f10a2a0d8426683e508621bc4342800504d60f7a2a5c635022e191c2a5858f0b45191e2f0830b061a0dfc2ab892c87570dfc344415b82b6091a0f5c69b12461a44063869b061e0c34492869f075607ac34943ab831e14e20f5c69b0d2207ac34286470a620eac3dd41eb818e1e640b9864b018607aa323c69b0cca1a6c323871d0d0a0494063864b0d2205cc0f5466589ca248428246478d360b8c17082d90bfe141c34d84e509ce1a44342859581861e622aec573049d057e185830f02ca057c218412d8f7613b4096454b80da12f6067813682af0fac0ab419d8616020c18784df045e067421844bb82be0672063c0c70c6904b6346830b061a12ea063c697018e04b4184830f0446130225dc7bb07061bec34244218c8e092a1b1c4e70a15087e025854b0aa9031e096869706120c3c063861b088a08a42618533100106be0be890c82c305f401581e6818f04b434b8309061e031c10f868c818f04b434b8309061e031c0b0869a818f12ec40b8697018e1a24185830d115208ea063c595035e1a7c278873f04a608ec063869306fa19c421f869107ce13341b18420818f03d42e0843308721a4433880c7000a))) (q (q (ReplayFast.packedGroup 6 0x3c2e1837507060e1c1c485c50b8e16f42d9836b078617443fd823d020a16dc05980db0f3212942e485ad0b9a1dcc49d80b081e300dc00880070072003c07885c307060e242e385b3021608f408285b701661e6416c84e50b9103c627382d909ce00440038039001e18bc1bc838b0b8a16f419d872d004e22ac3b0828d0b920f9c07845cb8a5e141a04cc5ed0c4e227c35a4027804e02643674027804e1af42e585310bd618941f183dd0a0e142418883b109ce139422b861b0d4e1b14304867b094a0c94366840309721324103827504a2099428a86d08c13026436785070a12139422b861b0f0e1b1204cc24d0c7e026430445eb8bd608f431a407f847a01fa112c51d0a3e08943718245049208c43874225802608bc3878246813317ac1128137026201bc03680988d6708a413a45eb8bd61acc35345eb871217aa37ac11302651ace4a886cf09ce009c16c86bc8c6b09e410d863e8c37247c240863e8857149412e88090a4a09743a784d5099e25220f5c183082d04be18d820b0971009e0f580270d9a04bc362842b0c120e3c1bc838b070617ac359867b0d4e1d1446b86cf051a117c45e85990c49178623883628b7f115c1b14599847a204a215c5bf03d6093436784e70e860de4359412f88561b3c31a85990d4e07ac097863e8b33166430485e108561b3a2f0c1eb0b9618fc32381308b3318fc12685988383017411e81c083d707ac2dfc3830d4d166642986ce8abb23342ae44c584a2208a1c0c27904e6088413842258192033c49941eb8c7e0e0411285bf039207ac30480b30b96093436784e710a6141c2c7825104d209ac138823502d2247c11b81dd0c4a061c0498748870307ac304802f0056093436784e706c61d2c24285e1064f0cf4018422581960e3c2f541eb81aa03344994027844a14bc367824d0c7e182418480270cf60e040f586a6825f0c2409883311209009e09783270c4a05cc112852f0d9e0934304863f046a02cc013846b08fa1f842f04027825e0c9c112852f0d9e0934304863f0612088c1ff85cb004e09c42cc826f098a08fa013c6f5030a009c3f5459989aa09c447e86f6898b089429786cf0c7e088c2e5824d0c12001435385290da2131435987e504a2163c4028883114a16fa262c24d0c1218fc19d88a50161089630d85cb098a086436882250cf609441c086a70e3a1b3c11c87e50f5e037435983b1122508b6139859904f108962e58327044a08b4138823f04e508b6116823f04f1089626285cb044a18fa2ccc22d04e1089611282710ddd1316304812f064e18940b9824d0d9e08d406184c4864f0c9c304824d0d9e240431f43278b960c9c114838b0cf609d410c807d04e1131638e86a6864f14a4368852f0d9e13c4256824d0c1218fc18483270b7e06bc22b882706621a9a193c63f049a18242e5880504b2096c0ce875b019a1a9a03ec32700fa111426288db0b3104be09786c4916b0144471412f825e249c367412f8b960934304863f061204bc034806d04e220142df412f8b9611dc111830903ce060c2df8117025e033400286a689eb10fc3a943a389ea0e8c280418b84a6062a131c3cd04c51e4e1918792869f0cf41a788b48a97115c2a540b1816224ca04cc11b01312546126863f0c120c240f5c33103d616fa437c2a111ad0c2e185886e916b13a426e833f116a0a224a7c05d087a06f23c0c3f30f01235607e836e8f83110c3e0453d8412082c29e40ed868603b41b7406191aa0182074c23b046e04f4074479d899e1e724a6c187046d252e430871c85d70bac00b800d002a0a141448350831b125c0c6842289e7011c10581aa835f1c6c0d7445d89e611742804949848a129c28e4947864e13124a2c3090bad23f626a825911f9249e29786e689231244493494384e207e24a0c33d0db124fe241846f002924f625787709277125449cc18f1083241c19b8685084504fe09f82388fe70cec420447588ea131a01ac06d006a1fcc41048e788de239a49bc45f0d4923360ba88cc916b0c2c20b46f78dee0212131c263048a07fc291483990d620e42348640906f22d42014599864e1662239c473106e11a436344a788a607fc253485b85d6005442d48998d0e2262387c39d0e1d226632a870c8387114c44c41578386055a49ac28109e21a62474c8e900de20a2156c2fb055924ce18485be92631bb43c3492f801e001c2ed4195846e08e40ca81930dd1026631f8309105216fa02fc2a105960b2404c805f004e0094444492d88a2092a494c5570741249e1f6841c924b033406a862e924712ec1a9492186aa0d4401880cd0509119e1fa846691bb0a84221872b11ba22221f8c0d307e1246615580d306a5245e019828492270cec3c748d180862342486c0cd01aa176a186c30d0a15197613e8283080a1972482c1170b7d216e006801710b5062e0c58236827704ec11c4101887a0402469c4e511a521fe141887e91ff0c2447f41b5887a06d2476c1730ee10eae21b83aa83a710cc0e948df87a6237a406c47b120912ee17d880c83f707ec25d4845908a18f427288ec921712d425b82ef063923e618488f888ff11fc41843e1802a00341f048f9826204dc08b806d0031236613e82830801085e222821711b2021238bc4450e2d107e13f828308390ab601682ac83e307c420f48ed88fe142a2c8c54d0b21) (ReplayFast.packedGroup 6 0x106c30d403b80761a8a056c6c110c202b435181b3007708d406180b9018a1964345824f0ae615c429f8189046e00ec43141b382e6123435d40ad8c4202b43f486a28207065412a856c815b06cc131863b015a01441178314815b086c11e81b70e9205a40be82350c5e02cc0568102836706cc131c187046e0944411863a83671a8c0d9863b043608f40db8057007106ce11e8169046a02cc061860504c603740818897036600e2131c23904a209bc123821f822608520fec251129905961848019019a23e2044c3ff101e1dfc1ff880f046a0ffc4078291018a189c1ff880f0d2a00d60c7823b0dbe04f43b881b103de022410f4033844e1f0a013c02700661b4c193804d006a13a4244848705ba0bf40b1801904c60dda0b1c01303920c2441940358da600cc01a815d8032055612684d90c1500d6026832700260cfc0b186d3067e00d43a680cd0fed00d6369848b0c8e092a013c03500660c9c36a866508e60ffc26e83e509ce141c032804d08ae057400c83fd013e058c125824704a20de435a876b0bda009c11b867d080207f434a886b03b60e4c3b481330762182c05d8515046a055427b88ca82c7006432d80a70d8905761ff815d02c605941fd82450eb209c41358269101e06e40db805b088d11ce363885d08e60fdc00480188ccb00cc43384e700ca013422b866506f21ad2332c33b09c613bc3ce83e711650c9e1748839064d114619d84ef09c50c9e369804d125a11441748263003213644194263822e1fda026c22f04620062019c327009a0ba441c803280cb139c42b850680671b4c03282ab006600b424481dd04221fda032c6d304c61b3c33080650e59098e06a87f6809b0c9c026866504c60354367426384c61984122466584e21b34332860a809b139c28386bd04a209a4138826b0e961d3c2f6804d02191d3e043801b0d2a198c11b882d0c82061c10e86268e9700ac01781dd0c811af6273824509c200c2193c3270d791cde04e8084864f0c9c16e8838864f1144273832710d11cc63e1827110451af636780d508a2098c032866104e21f2c3bd886884c70aac17c8486807309c4137403584ba00e435e85250a561b4c01a8263048e1354270822f046200643fb845101aa1d34434848b03b6240a003c00710f501fe003807e8703001c1c0422d800e08b21a7c007069d1cb600389428e53001c48b419d800e0672393c00712411c8600388dc842f001c10b4717800e220a326c0070c99085600382148cb7001c32d4713800e1de2170c00705c1193e003864e850b001c142428b800e0a2a172c00705c91c1e00387288513001c1444211800e084216dc00705b51bde003878e800b001c0024265800e099210cc0070431084e0038212853f001c14f4271800e09c2368c0070e250216003808484c7114412e82430d9e20143e5811310d20be4131801909b30c243204263800e09743e580d500ca02140e2848909d20d6426c833b04c51b3e30586cd849a1b4a01ac5250da60974487824909aa136c270822f0462006401a8523089a1fdc08d86cc806b243c118822f0032097412481490e1e0354330800701aa0aac019802909120b8401a46bd8072097440486bd121e092426a84db09c208bc118851f00321c3c1ce86cd81aa1b163a688688d7b097435e85210a3e129c27546bd800e097401c86c510120e740a4886905f21fe41a9870f01a209cc35e82748d8b09742a882470a3a135411785070dc61b4c323c1db06ef04cc3fb4039800e1aa412e80390c1620141bb86d30c82163c00c806d0c8e04ca1bbc25d100a0ddc32046bd842a08fa1bbc58f044b21ac00c811b00da04ca01cc25d024a030c12686d30c82219c29280390d6a1e6431383770f4900e6292825d09da00e411283c910d50dde11e83770bd910ae49b86a8861f0c3c1b7441b883610aa03ec41b00f9129e20d84a6804f1fcc01346a78f02009a33dc94f004d18fe20d88428c6b1e2401346258fbe009a30dc7ff004d1826398802687570eac01341018202009a0dac1b5004d17ae3f8802681e703cc01341d383a6009a063c0c7004d17463da8026885f10bc013419b8336009a2e7c737004d17363c580268b93222c01345c790e6009a209c413004d17163eb80268b7b1c9c01345bb8e0e009a2dbc773004d16ce39680268333066401342bb8576009a251c4a3004d127e24f802687f70fec01344eb89d6009a277c4ef004d10ee21d8026886f10dc013443d887a009a21ac435004d10e621c80268957106c2dd41a188360682218c431004d10a62148026885b10b40134427884e009a250c4a1004d1096212802687fb106c1fe43f987f2009a1f9c3f3004d0afe20d82be894b106c25544478836111a15ec41b057910ce21980268893106c22440f984ea09cc10d823e81e3135444e40b1831203a201ec269048900ee0d38089035100e627685250e4100de05e889a8023117c259400f851a0abc200843d07ce009a003c03d0022001c01c800f01e2173c01d8347006e18bc3e283790b8a1c2426780b10e8500de01d80f10b9e00f401b8011000e00e400784a5125e1f241c8833b0e120dac2de872d09da0ec401385d109e2212c2e687170f2616dc2e4818f0f3203e411d44a580760d1c07885cf006e00440038039001e0414058c6f1049a16d201dc03d007600dc00880070072)) (q (ReplayFast.packedGroup 6 0x57e08d813300d201b438980ac804b0c240378133022e044c2d8802f02be00940f381c505ee1cda0d8c1b10fde08ea30dc52f107a191230cc1f703410bd610a8227022602b2165c2cd05ea0b2a302c1870851010610580410359179e1d8831107b108ae138824480fb08ac03e45e184a2065604381948987063c3ca421384a2096c13885130652123c10984c28bbf117c41b453186520f6210cc6ab049a08643004445888a14c22e2c4ed0786147a2d5c05b0375166e1bf86a08b2f0e741e7453389de0cec2994035852e15fc1824011802200d229ec0110a79162e00888508af300443724195802206522b8c01111a115b6008887e8ab300442b6453b802214ea2aac0110af1154e00885588a8b004441645358022218a295c0110e190ebe00883ae8a4f00442cb449180221e8a1cdc0110a890c1e008855280f7004403d43058022162a181c0110aa90c0600885aa85a7004437442d186420f8a167c48b0a110b2622b875085030e6c2714079873e138a03bc0110b3a166c2c28597056e1242008c281002101d619283d880230c1434c80770d1e004403c80750d060e0c1c3866f02b30c8c1f1408385760b2203bc52b00ee177c03a83890d0501de03b868700ea0dd43414077886a0aec2db83f3033608040418077078a021434683250599020e15d80750d0617ac07780850d1a0b341c1832480f30c1403b84990bc101de03a83830d0501d6295830100ea0de4343407580ea137414083fb010616ca03ac1590d1e0c1434c80750023004434a407585a601d403c8077059e0b44180837911320e2c33782810872066c30284a10d390566181866f05420a042dd843507e60c0416982d1059e01e403b807506f20e3c44c85df08d2066c0808158860314d4302869d0a4e15c2008c3070602004229ac5e70a6a1a54181866f06460a04302869d078e0a7c2e24605860a24d22f3c5710a560c8c1ec45e1926a1a722bdc33b111d15c634a853590ea0c0c3378281060a1a6416982d1059e01e403b807508ae117c438843507e61d4a299c2bb06d114c619184c68a570c0c3374305860a14ac296c383091514ae2958695120218ca295c30706021bb425942a984ca0aa2243c445090d0f6e220880287a70f4c29a432f87a60cba195c3d306550f3e1e983ce879b0f4c1e643d187a60f4201dc3db00750f761ee803a87b30f6401d43e387c600ea1dfc3bf00750ca6194803a864b0c9401d4323864600ea1e2c3c500750f5e1eb803a878f0f1c01d43c1878200ea1e1c3c300750c86190803a863f0c7c01d45278a4e00ea27ac53300751366296803a893314ac01d448b8a6200ea182c68309ce141c18286190c920b44167807900ee0c0429788590d2a1e7c40d42d985b200ea182c3050bbe122c1c7803a860b123434a885f040e1f4c3198859098a0c12246c52f04521f4a245c281060619bc245853100fd122e2ef838906fe1a0c343833b05221d12234c4ef057610b21bbc1a504690c0e1c885df05820a041c5837d070e00ec343868309de0cec181869d126a139c37c80310c6a15ea181c2810d0e0cec27783c30dee037411c825106061a5442f82070a5609d2181c3c30a4e0dda140c28100760c0c1c5866e86070c0c3418281070600ea181c46907ce1a3c1f2830706060c0427482a109161a5421184b308ae23bc0c78618891713d423b86328913219425b428186060c1c21182810d3a063c319861904361ff2140c46909920a02243c22905f911e621f82c30ea511a618183070839106e18487170e4d035e06b871485870a8436840d78ede0b0c41f40138026002c06b403b88d218ec01d824d0c0a0c2420d4211842207720ebc1d7042111a6351803b0c7611a4302847385ba0012234c24d0075106e49287b1066218ba1fec17f08ee11040ef81ff097d0fa621f872a86ef0da429082bd09410c9e2218776857f0a84274805d0e421eec0bc8181057e1c1c19d80cb06ad087e137821f02610c561fb828a85fb08f43d442dd84220b840ea86f4855f1b8c21841b3857603b201dc03b0c75040e02b810a80771b0401d810305fa18842f084e70a16121432581b302fa05dc37c862e83670cf418a88530d76139c285848508ae0bf4310821b03660abc452802d06561cc2157c00f03820aba0d9c33d09ce0d42081c03b0d82178417e84e70bce141c43081b30c0a179c05d83150d7e139c32c868b05ba125411a88530a161aec22b817504c612d4259808f02050b76273850b090a192c16e867684c7094c24c87ab046d06ce360803b064e178417e862104361e34325885306c61aec22b81b308020a3413186f283671b0401d82fd0c42214c35d83e703650c9e01d86c105fa1884273816902fe05f40bb86bb0c5e0cfc1938605124a0d64146871503650c9e05d8234862b139c40042fd86c6115c2408471090a1aec3258173117a0a343d686f285bb0cf435788c5052313bc15d88b083671b041b184e70ba21d5423889250365098e184892483671f8432540ad84e2091a01dc03b07121a8a01dc0ad0bce00ec03f8620807702b4360803b0d7e1b9c35d86a303661964345850908ae11a423c816d080e100c11a864b00460a541f480b907261b920d9c173124e1aea01dc0ad0d8200ec0b986bb0e3218ea01dc0ad0d8200ec36186a3095a097411a80b3018618143be87e10c96) (ReplayFast.packedGroup 6 0x17aa073c6110a1a01dc25682510106039c1238501029e0dac1598370829f037448340e789b6138448388c106e1020e03b84ef0576020c26f84e1045e205c2d9850101ba08ec1248187055d020e12282470a020c7c22980e680ef0d74245849909ea190c322864109e201dc04184ef057610f421a86110c7a117c3b1814f091e06f43d78251069610c41f2836108050d2e0c381fb048a13841a4c6650b650c7e2778369102e137421882fd83f609120dec35d09e2117c3b1814f0762143c48d85ea829f144428984b502820e5429e859f0d99020e24a8939092a1844221863d08be238412a8253011d01de27a864109321914041849500ee0c7c0de82b307ca107203bc0830916190c27a86410932191403b814f06d6037448380dd09b6184447082510476091c0c381450aae085417e407789b61254159836706e21844470825104aa094c0478791048e115c31e88f500ee029c40387da837b020c245864309ea190424c8645063e0acc1b88611092a13c4470825504a6023c3c8851108ae18f41d887530c6e0e242eb87cf069201dc0de4349847a0dc4308431f8106053c1b486fb06d6205c1a086370712175c077803b039f0c7c1928831039e02120a7c4f50c821264322848b0c8613c442640838916126427a82bb09de191432184f10c82053c1f284dd07e60da431e83d708be22cc041414f83361c14337407380e6184203ac3c300ea171209dc14f04aa04ea188c33b05222314151414982920f32154c2a1086a1822151c4ef0b450a560f486ce82af0cec27787bc80eb01d41324143847608dc09e8307060615a40f488cd02ad04ee070813b076e050a087c28d0cc101de0bc86b280930ffc0d18361046a02cc024863100ee01cc2eb40778c620ffc0d18361046a02cc07a877f0c6e0dfc31c833b06a60a3438a81310aae16ca024c1a306c218b41c386370042175c11f80bd0092081c137825104e2021c2a24073804218dc03b82a300e613d424584990c82190c32284f10ec60dd422f86390c7a1fb411d80dd0b2e16f2039c2a300ee068c010863707c605641ee8311063e0c9432083b1021e190c154837504ea18e410383c3026e12e425b864500e6117c24a800b0b9e18f2087c0210c6e150428481310c7a1f9c22b810f0f3222a41a488bd080602e414a84c9073215b2151c021070618da03bc0210c6e0a8c03b83a70c861f844224077804218dc151863d05821bd427a848b093219043218645075a0e94278834b06ea166431c82550fda199403b46f5804218dc151863d07c615040ac83dd06220c94321864107620aa413a84ff11e10a8e0b9834b04690a6e22b82ce8043034437a823d0c220a6c01083530c620a34150863d0fce101c22b84ff06c6190a14dc6f5047a1844068802106a61cf4318828d05360a84151863d0fce1c54390810500b22202390c0dd0c6208ec203818708ae04c41b188250c8611a42ef84390c811bd6068802106a618c4151829b0d2222022ccc375070e18e431885990c221e6437a863c8e2306dc386c05704e11c1e30880b301a21e6431e863706ea0e1c31c86310deb1fb411b4597892a2102280c1490b2d124611e869c88cb0e1c010863688bb1174280846509210fde1fb822f09c51b0e1df89290ded140e00485ac86731c4c271402185820df41c586390d86008432184e711560ce42bd82f90a110ce628183390dd30efc1ee46c387160084245864280430df431c833b0722175c160802106aa0d4c27484bb049a1b0a010c0d10fb5007600e80210351023e25a808f096501de31c862d0c6216f44258077077906f6221805d0d3a1f8c0de46e789ea08a413a864b84a21ebc1d8864b07b10a7e14f87dc8dcb13d411f822c8dc70ec401d46cf8a6a1512366c5110a2609541de46c5853e09d2361c1370be90dbe1b78341079d01f603e8640888b13d422245a38676168a360c4f502b11afe25a84b303de023e04785588d7b093432146bb86ea18e2359c1810b591a0e34183528d5f10f433b45a3857616cc37d847f829a0f3a236c4f111090b6e06680d505b50ce6236847e8147028c071833885ff13a422185a311ce250417f888887430fe422a407980f20e82351c6f10c01014602888e48bf3032c06985f88d3b0174085469980ae233a34ac6b50d7214e4358468f8cfa19e429c86808d1b1aac06986148d170cfc1444687864a0f8a341c33f05460a2233bc3fb033211a2337c4690fc617aa332c0dd0475196606980530209192e19482708c8f09c419483e28427084c1bf85d285bf13d43594213842617cc2fa821b1046094416f82708c770df42fd421386f218ec1098646889713dc22542138c0e1e6405981a30cbe192430685f501fe13c445e891508ae182c27a82130ddd192627382d88c7718ec323c3750c0118ee31d81690bea13a448c86f90b6a08bc0e4858f03fa207a31dc5f509d208d405989190df21c7c32781630c990b7630582dd0c8118ce2e98945121901362738632805709bc10a82f502260134098802b026502a605487f4864f060419346358d5218ce013850a8c5f08f4114826e8c4313d438845a5849a009632280250c1d02f60b880bd04690bde11880ad023a021216fc23d0b49019e110806703cd08461388274804b0c2401282df05d220a42d881cd00da084401788fe804b0b7447f80251126)))) (q (q (q (ReplayFast.packedGroup 6 0xf6404a84a70c7e078a03dc10b014a0432032c27904e60884132401d8432007419a8065031e01ec0d580e5009501ee032821903ae03d40c7807b0846020425b82c510321644485407b8432007419a80650096081c36f8251031e09d424584990dae0dc44838365066d012e35b86b1011613942458504803b019410c81d701ea063c36f8423047604f40ac82590a7a158400e82b501d202840d4401d8dbe063c11d813d0102108c0eb80f504320964104807b0a8e0694025801d0469096604084b5096e118c162831d0b222062040c20b010106a61628377096d05660c786df04a20cd40d58207001205643588005049a1a8430184e9083505660c780650356039610486df047604f410583030352107c072890880cb01940ac80090d6a086436f825104b105660ac82b705871aa4126800905ba001215bc1d7031e22b419a86c70cfa21bc3fb41d389d2137445282c2839f11bc241886882b3022410c84f48113002436f82510ddd019610c818f00ca1adc36984f5115a056433f4065839e08640d1848b00ca1aa404485410d8d073e0e7821903a500460b9801d002108661c1818f0e020cd4211823b09920acc06e82cd103a0ec428882190d4a1cd436542198e021324166881d076214440c7823b06f2075c07a838b08460adc2c3856301d2028436f813d01ba0acc1f2838306161ab411a81690012234c10c82c90d510c2e38484ed0ec21a0217ac30b00110b360c7823b06f21c040eb80f50716108c15b85870ac603a405086df027a0f9419a83830d621a8433a823502d20fa400482c90d690b2e35286b10d921d1c30342c983460b2410381ef04160e6c2c382b705820c5c22484b308ae079c20888c908310b2645184b7056e0c6c2c3854d1031075e0eb889f03ae063c495841f0e02108c1f78391056e160c05e81e8855f0944151c00904b313d437741d783ae0cd42f441d784b217bc0d1823f0dbe094438083e50546178c004824d0ba6201418485db04de075c34b42a38bde09342e9829388e6002212cc335020217a20a4c247048a129c3ab81490a45088e15d84ef129a10b2106c3e7092a1e4436e8049056e161c2c2856f0b1612cc25a831b0419085e2a4804b060e0a4c3d041f989ce0b2428541f78916141c27385e3102a0024284848508e21ba434941f1920200220f5c1cf03a7136428441d1890200220e7c47b0011070e23b8008837b1bfc00441b5815e029c1ac418d888222820bfc44302fe07020bdc495062e0c6c18983b5076e154c1f6883b10fa06320adc24d0c0e00240af815b08e61a920adc309066216e406688e8829f074c004410190a6002207ec17b001103ce1fd828a812f05fc00440838e72068203ec3a910ed01de19d85b30522155c078824680eb150c004407383d6002202cc2230011014e27884b30bce1442027c38b0ce901261d988a6807b07d40f8403986f21a82010c3190971002600484650c61002601e86370072190c004863906fe175c01087da807300e431b803d80121aea01cc0090c720de43244009801200e431b80490c860e242eb804f00b2191402984ef057616cc077824d0bea00f411e88d500e5016601c86370706002403a405389e20e0c1ee81590762212c320404f807218dc1c1800909c20d041ee83e3078a073a024c0390c6e01241c485d68093002403f8049007200242a086110bea18f42ca863680930024024850709aa013c12887ca809f246c02480090a8200e427d863d009e175c1a084910b661b7c308404f824a013c31b40498092175c01c83890c6d013e31680bf047208d406f855c80930024024804f09221c1c3be810500b2014c440404f809200242a0863d04a209cc13a823d040e184447687a70b65012600485410c7a0374077803d047a03f4308877d106208e412882750a12081c128844f089a23b427782bb086207dc2e481f8807b09e404b8273042a043412887068073002438e80390042002419d803d009209cc11f82f504e90126321825104ba09c432284f10012055c36f88e100fa184201cc5f50072139c35e40398bea002412685070c85002600486450a4a190c3ed8077070618dc010838f0bad002603b850d001219042978643070618dc19d824d0bea008401e803904d2012426782470a0220d2024c33b007a1f2c48886711062201412281d10b5900f626a822f046224442d6403980121904297864300ee0e0c31b803d049a17d401c82e90d3e046c3e583cb02b6096410b403980ee0024320852f0c860e0c31b803d049a17d401085d70ec218f401b871b0a1a18b4151826f0bc200e201ec3830c6e184401e87610c7900f6321824d009217d2004c083037a143403b84ad07a6053c27782bb0cee0abc00480f30079002615d84ef068600242d9847f06d100f603b804f0cee0aec27785ad061e06d402a84dd09c20b34158846903360cbc0e1803d11e5013e33b82bb09de04040d9805d047a16b439482cb059a013c19742af85760a8c188875d0a05053e07384950a1a01dc25683d303460d74160862d04aa094c0a7863d09ca1e7c047414f892a053c3c841bd80ee0d74160862d0106068c221843d0c7a12541f386dd01ce1e4412a814f856e023c2c2845908c2162c43e84f91095039e24a88af04721a1428b4083895a184407386df0a1a0aec27780770106096c11c80dd06de) (ReplayFast.packedGroup 6 0x180a038c2330026007a032c1f3035e0c242208071037a104404a852906ed00be0e4822f045600ac0ee401380260e2c2fd4013800e180427482a102420ccc03283590166004c3c180070c020a8427483590552106421f8443005e17cc2da87c701510196003860105420ccc09084e906b2004c003860109d20a8419983590ec2079c10c85ff0386048401785b50cb61c4c05483450e46096c1e8402f800e18043b0860309d20a841ac860b005e16ec236860f04ba019426b84df02910196003860109d20c9c03285f28667001c30084e909ba0cf419f82f50b6a0d940f382190bfd019603289068243001c30082a106a6034e003860101a6032c2da80fd066904761cd85a080d708c41228247038a048408e808504ce085403581ae85f7040430642998a16152c1ac4257838617320d5c33b0b6505fe0f9817e803f097424c851f04ae1f62003c01f073e06ac30683830532183c0038005042609640158603078a03bc1ee85eb00c309b4030401f8356007a14cc00709d606ac306825d07061264002851f04af0f1c12c41ab800e06ac119c4eb09de183c109860283570bec29681ab0e7e1e6405f85d302e6001c11989310bf508ce3d382bb036616cc1b480dd0e1e08e4128872e835717cc0d5839f04ca17ca0d5c25104e208dc11c8227030e03740d5823502d208cc11e839e8467001c41781b7087a015c2fd83910ba506ae05980bf112e174a0c1c1f10c19001e0038183003f067430640078306183400f85f3014a001c305401f8be6060c306801d031e241c36f81a5027a155412b85770afe157c1cf80f500ce0ccc3058301117e13cc0d581a7003e231c11984ff08c60a641a641838e4a14b40c185f300fe0e7e1c485d286ab095404742fb86ea180a0dac01d127a1d620c1c6070dda1f520a2c23507be22f208fc24d0c1602be033838f0ba5019e033824d04a2097411b82390b4a061c06e84f104261ebc00386030762180419d814480cf019c126805904ea092429481c9000e169430082130c060cec05580af0b6a08c43b540af81a60d52055c4d5048d019e12680590156047c090818304ea0ad405785290b6a001c2d286010426034c301874306220d4c042872900cd060e055839f073a0934128825d046e08e42d2818701ba13c410980070c0618040a2c1570dee063c24385f2815f09340e1860708ae18bc2f98799000e22f405980ff0c0102ae12680af015606540c185fe815f093402c870f0246096c0a282750a52001c2d286010426180c19d86f70cb20ad42da40ab849a016405580af023a06d40f181c50482021413a877509ea14a428085a504261bdc30141b58156029c12681b504a209c444b806b0be617fc36f80c6836b0474126826700d60bec00380850c020c440da42f581fa0bd21d6c49f0c410eae2d286d6874b169430d86d686430c8423a438189ea1ba21bbc73b098106fe0e18075081e221c01786d08107020c0df437182d206ba1b7c0190c4d0d9e2208466866b0cd436c41098d060d52004c1090011073e0e78008831b0634004417f82fe00220afc15f00110146028800885ff0bfc00443658d2e0022033c0670011058e0b1800886c30ff4004434f875600221a5c41300110cde4088008866b0d3c00443318ba20022197c8f70011031e0638008800f001c00440f981f2002218fc33100110c761c08008862323f4004430f927e0022186c30d0011083e10780088617239c004430987b60022171c8fb00110b863aa8008859b23ac00442c98e2e0022162c82900110afe184800882c3058400442b7901a00220e5c1cb00110ad62c78008843b087400441e583ca002214fc6ef0011099e171800884cb208c004425985c20022112c821001108863dc8008800b0014004421f8f6e00220ecc1d9001101a60348008838f071c00441db83b600220eac1d5001107360e68008843711c4004421988de0022036c06d001107260e4800883e7086c00441e183c200220f1c1e3001101be037800880d701ac00441e7890600220efc485001107760ef8008835f079c004419588d600220c1c47d001105f60be8008809b060c004402b8442002200cc0190da6013435480190da600ac2f6852d00fd00ae01586d3003300643fb402b8056139c1c486a882cb09440ca827080570e2431a401982ca1b4c01585ed009a1aa405f82350012059436981250cc6214c12786c70ae6233404f801882cb067435480090662059200cc309044a0c240d78018805708f40ee80b3046a05a40158251046e061c388825b0429077610f81d784a21c3448e419d833a00220e2c1c5001105de19d88ab0df200c41424109898a08da007c4e7047a0ffc004848d021206a4007849a821305a40be8177046a1c54345870a801f1494273823d07fe06a40c384ab04761a5434781df01ba0cec0e08457090a04240078350835306dc0dc805d088d06960f981f5046d05660a0813e8023063c008879881d3110c15f40e583ba0022046c31b096e02341ea40a5892a0072050c4f70b19022e27a83b1078a0a7c28a40818c1a0e8c1d485fc80cb174c0718602803b019410c801d0dbe0944380881d09920ec41e183c50a221b5427a86c480cb086400e8009066a24ec40e83c30b4a019424586d680cb019436b83c307b9019625687190d96171427680650786099412f82670a36)) (q (ReplayFast.packedGroup 6 0xcfe25d813685df0074314408384060bbc0418057066f098412f8084866b097416e4133835604cc29943338872251a0f6c1ed07b90c7e034800685ff01a409b41d5800e075412442fd80a61d0a17cc0d50d15092e0e481630236092a171c30d0d15053619d81ab0a660a440a688c505f104ce0a682f8824b045c171409d823604c202dc05b064a01a404e40db824a036a091c1250245001e0998006826b04d400341318262001a034c069000d01b60368006819f033c00340d581aa001a064c0c9000d0336066800680df01bc003411b8236001a08ac115000d044e08980068223044400341198232001a08bc117000d0bee28683d285f314341e742ef8a1a1292170c50d0951003e291800e85bf147c00742dd8a3a003a16dc521001d0b661e3800e85af126400742cd8946003a130c261001d097e12f800e85930f24007425d84ba003a162c4a1001d0afe28c800e856714a400742998a4a003a149c4eb001d0a36276800e828b05cc0a241bf89d206fa017c0fd005d00d613e803484c7016416e409980320262069c4e901a5058e1178162846708a4222419187ea06420c6c1c30319073e0e181ce836713bc0d9418183021f020afc39102bd08b61e0800e844b139c1704223800e18cc3f04217818202dc2bc41e189560782109c1cd074107be17682ef080d07b61e1800e83af08a427a87d28013002411a413b8276003a004c16900ba08f40f98009036d022e194808b07b104de09b8006832308641b2418383f611520abc24d0d5504b61bc86b6823f1344111846904a20bf2068c15f0bba034430b823d049a001c13282bf0526094413886f1010103460af85dd09e205d433980d104a21b7c11c87af02ae0d7c33a40d181a208d4059824d000e0afc08f87b10b4e0cdc3e5812d07c103460b98679049a001c06882bf05921ec434d85a682eb09340b5c293000d057e0ba867f02d61a24126800702be0afc18f82c50b4d05d634480f50dfa05ac27381010af505ae344816b0cfe0934003806f057e0b6c09b416b8d120e3c324414b89d21db2039c2a500e505261c4859a823f08c4117811f09aa05240a584e10e4e0a4c2e1414b85b218520a4c383045e047c11884d50b861bc4326413b84ba099208fc06d0979040e10a817d01c903de19d875e81a70a844a082f4817f209412582490296223201ec03d0282023a033c35300a703440034025800e1a2c393400f8cd6003c2f883a5004a019c1d580d3017e1dfc430879902d205d431581f307221a0402984d1099e0c4416684a901f209440b28237087a1812029c3ab004a014a069c3ab004a252c356405390c2141a012c00f071e17c2009c16b031208d407b823a801f169436b885500261ab4007862b0f32030c0124013801e18ac02986cb0b4a1b5c273850710c205cc00983790d71003e1d5800f10c201fa057c2bf000d028e0eb826e8103015c48e40678d96014e2d281010dad003e2d286d710aa003c1c186ac801f003c1c58680801f169436b81f30582014c1bc800e8013061c004405380ba07cc11e843d0662014403d85b0803f07a410b4013867615f2003c0070c02004c30380530c16007c2f9865f00ce183c109860301021e64059833b0c1a139c14c409584da0b32040c45f0289019e03380070b821802033c01f0be6004c30387990166014c305865f000e180430680ff1229007e00f85d300cb0994128827104720374032401f8026181c01b80070c0217dc00f825104ba019c307821302ca180c119833b0f7a13c4051401f8102007a033c0530c16004c0d18607000e18042fb825104ba09c43078087042604ec05082f302ca08dc11c860301ba037c19d85b30bf60c5c03384610a5606442bc401f80a6001c30081f30492154405581cd0392091c11885b5071e192400f82250c1e084c04a40a783e609ba040c08104660e3c029860b002607cc30383e70dba068c00386010c921834069845f0c1e238424a8354810303d42ab838f0101028e324860c8103014c30580130c0e001c30081f3003e183c109860306760db4384839d0e1e0acc13380a70f2219242d983530c1a0a3425d82f906e22452038c1a5096a07b40f7823680cf098c2ac84b880a7014c0c184ad023d014e03885f305be060c13881490762014c27a853080a709c404380530c1e060c0a4815909e2094428981a506060e6c11c84fb0026181c00385f705e6117403384ff0ba60204051844a80e301c40c180af024101c60c18067034608fa032c23d0205014e02c82d680270bec003860109d2004c029860b09ea01640e18071012e0d84032407180e2014c30580130be6022627a808881a712643ec405380e2014c27e822d01a607cc3e987d901f2183c154c25111c1034e22b84ad000e180427485f3031e0074052848f095e183c3b281a704ba135c0b480d308921042116c0710026126430788e1109609441d880070c02029410985f30c06025c19d826505fe0af437b86fb0aae1542029c0710026014c24c860f09e2238424a884b096a05040f780a5011d014e0388013045a183c24a8052845b004c12e85c50c0618ec069c0070c0213a4150833306ae034c07c414984a209743d7860e824313d41164071800e180403884e1067a0cfc199816306b501c6038860f07e608cc003860109d20fdc27182310b6a084c15580959156) (ReplayFast.packedGroup 6 0x19240f981dd039202a4035842081530584054861481c71e5c07386b6807f0044004813b0c92199c0f9843d01c60cc411c825504a600fc0da81c4807f08ec0c38037017608d40b4816f0376048c01f815101f504ee032813b02be07da0e2c24b026d06d606680d50c2904ee033824d007a0cc409d8197826e04c40368069022e044c19f864c827709340af8632807b0024008845f09e20f9c24a88e1007a212a033c36f0d82019c0cb86e506dd019e09d824d00cd065e09d819706dd06ce17f8270832f1b9c008413b86de07ac31481d703d617bc09d81970d6e0abc3cb4197887606cc1c08197056e0eb20d9c4f505a1065e0f5838110d904ee0f585ef0cce002401b8165054504d61b7813b0c3a04e411e8059049a04d41bb413b82ea04e61b7838303e21aaa09ac27100d20bfc10f86a282470c1c18181e90ace065c495410f887a11a421783f904060b8206bc5350f5d029e0cd836908d208041704081802602f414a4027826614cc1ce8130802300441c782d880230044013824d04ba0dda013c081034608fc008824d0012004404082d902e6009c1c1845f122a177c45f88490cba0e8c1d48527060a08d42d4857f00460a5c3df8317041212742594027801200440408173046a02cc04680a7056609b400286a90692009c1e0800c814f09741318274811b05cc06b40818022093400882d90012020404683910566043c05385d4821f0dbc22f836f0246043c12e83ab04de185c10387be824704ec30e410f84ca014c1e3833706920cac0348032811b00440408009011a178c2ea81f30c66097405783cb06de117c1a481230462043c2ed816900da04d412180e48247091c122811b039a1a4a046c23d0c3a014c0e2813700da193a040c38305b1004616c8009040a08740408227002202ec3cc40118bde004415986d304ba0ad40b981b5071619fc096833b035606cc29980ef0c2a0b24452812301550046008838b052605cc333867f02720234369401187ce063c00884c307921ada113c2d9071e081410e82270bdd070621e81c0844f081410e82268103081410e82d90102056a08ac0b50a6d0206102821d0012045416c808102f10afe14983f9059a10a212fc2370ab608e2040c053010218a40b982b30da606d41a481b1030e04b4149853305760afc164843107f221b208ac009040a087402980810c52097c12e805306920b6c13a886d022a096212fc17301ea035e06b8010810308f40408264843b0a6438e42058012087410286ab04be17bc1c282d884bf1654113c13b0c510816102829904bd081610e8009044e0a6416c8173076a1944102829303e21aa4046c23504ba030405b812b011908160048173053200741e68204844f089c16c83830c39087616c83610e81076611e826504a20cdc11b8057030e24740ec821d0689056e1c785ee82730b1402c815a811b0b7416f8275091e0ec41038259011a22ec09c853a86c30b641c182990a0e14240ef821b06c2195a1e7c05907950816247820481c7037407181ab0d6d0cd614982b3058a0cd21e6c759099e1c0a1e5c2b304ba09d21e4c28d0676230a1e3c0531025089e11e829904e6089c3e9412584620492006c053078e0714006864e86e70a4c1a082c905760dca08ac11502610f1e08d81c5026a01b438943c389ce05da193c1df064d0f061668212876b030c11a43ab815e014c1d584d509c208c445285ae87571a44086410f821e101a06cc31f01b204da1d2c1f304e90e86343815e85b70a4c16682dc85b30b5c12e827504b20b641ee42cb85ae0074247825d04ea0b2c16d426185ae0a4c12e82750742096207cc23f01f2098413c433385ae097e12e80f8821b097c0868084864f086c42741f783ee17ba0e2c25f021a0c9c09b415b85660ccc0e240098012056c36443a185b20b7a1cfc2d707230974139408184a2020419b437784de0d7e1af825884c3098412c436d816604c2135c00504b209ac1afc11303a9019e029806685970b6412c400986be122c1c7835f0532122c2f4836d0c460de435882cb0a5e1b1c00486a509ce0dc40bbc33102ed0dc6073825104c900262f480c30716002433c436d86be14bc363829909160de405286b107061a942738225067603cc4484369889e11340cd40a3847a04c4089821501450b2e1af848b071e0d7c24584fb06f217a41c182ca849301b409b41db82360c7c003827103b609221b0c25d023602aa1afc35f0a12086c0ef85890e3a1a941c186e886bf1c7435283750d610d6e26a831102360c7c0564205840a1b7a1a4c06f026d02b605681130109089e113833684bf09841a4410d84be04321a4c113048d0c9e0348084840b094416e41c585260cdc16282b305b9066603680cf026d05e61c5867e821b071412240a784ba029a005c00b1172186445a410b8c5219fc3648443021604341f986290cfe110c23486b706fe17ba085c6290cfe061c0bc86b70332061c02e823b01ba08f40854199840a17ba0bcc6c907e606640bc8187069105e62698343064e0a22086c05d047a043434e807b01ba1f4433d88b902f218521a6c3750d550d160648614867f0c44042424b80d201b413882b50c2a08c408b80ac81e304dc09880f1049601b408b8614861b248c09b4067867e019a140c4e700a6231418640f3867622940998533036613bc38980f30501))) (q (q (ReplayFast.packedGroup 6 0x176444a8613002e21e43c8848d0cc5005e01e80350bb202e4328801f06f2195400b824d0786199a01ec0b9009e00f407a801f0022002400b837900de00fc04681390c3a14e42568495041a07cc11e8187032601243a881a908b211840b48217046900fe05c804f00de1aac008801f06f21a84004801703e21aa403e817303161e6442480c1016e04a4095807f0ce60aec04d83d506260c6c0a181890a7600fc12a82f28137007c00883b107660edc1b580c50cc901f602780b9003e0de4350803d0c3a01f404ac38b0ce501f602e80e7057610f4158406f849a005a027c01700fa007c0048173049a068c01e80f506f2023411a80b300fe01bc27388c5044a058c3a2804f0ca60cbc0e680bf0cb2041c0c2809480df007c1bc86b70cfe007c00881ab026614cc03780dd073a08e412880aa80fb00f403e84e7003e004400483790136172c1b781f90419026e00f8379007a01f4273809b044a187c037857a813700f4273801f02ee08f41bc83310bf2204c027407d802e0194399406f803e03cc008403d803e237c00f8011001200f401a871d06f214bc2f285ed071617740a6808d041900f600b8035049a17ba00bc0b9002e1944141827d001200f42df8400807b005c3338017033e004200bc017006b0e3c00f403384e2096c0514017817200d400b85e309ce037a00bc017001200d400f8011017203641bc808d0c3a04d429c823d091a09941068187058209c42238069013600ca01ac017006a03842f7807d0baa00f42f6863300de07cc1748195039a058c0ee81e302fa01a42ed82310455038600b8067006901f600b808d001100d605c80090bc6023401a4017802e01f427380d901bf0894285821b04461a4a06cc4e700a604dc0cc80d909761bcc171835881b3014c2738281021101f600b81f1003e004405c85e306f21a8403e861d04ca094411b8187021e19cc03fc38b003d01f60048799016602e4013c0af0225005e05c80170bc618cc00f83790bca02e42f180270f3501be1a4806f0261009e00f80270021005e00b8067006b02e400f80110c3a04d403f84ad05f5005e00b85ef0172178c0d180e10c6608fc2f68059006901be08d8692806b06cc137401781b2007c00880b9002e1aac35b8053004e0c3200bc0670012007c00884f1017205cc11a80b3002e1aa4215807d07460e2c01a40178172031c09b8131022601bc08d801681b30de400f40b18abe02c429f40c58312007c004853b0a7e162c09740b98706007a056c263000902a626a83110159028e034831f01b20904081403784a209c43d783250dc5007e00480a3003e00dc05486510022031435580b90d5210ac3b18173046a212417880b3075e044c1c98162814700dc054861d003e037c051878501e1037e05480370c3a178c07d86ab003e03fc354803d01be0cc4247811302be052421e829109ba066a089c137026201b408b85c281ff07cc27a80d5065201a433480d881f7007c01b80a9018b122c167850703be086c1ad8656815303ec05440b9802213d4325829e815302e405480d70da502a605c801f0152002424582cf10720f743cc839d06d902e600f8009015205cc32e8849001205cc0088799031602e4062824f0ae615d429f856b07d609ea054c0a901f7007c0b540bb80560964089827103a902a600f80a90c520b3c0ed832681530194061401f8022002401b80a90ca203ec12681730d5607ac35480ff0176030405b818b0256049c14d8407080605b4264853f03d204540f7828f003e12e208ac4cb0992004400485370ada00841cc83bb060503fe004879901f702a401b8157006e02a430e81f309161f4c2f183a1042102a612680a901870e240fb40a98012165412680c3046a0dd40b480f10152187a078c23d03e6099412882710d3208da054c62909161ba405440e783e6070201fc011001215e40f480a1108e082c29a4037806e019c01f40d584e20a7a01bc24d006e035406bc4f50c8e0a7a01bc24d006d00d60048011031624544248527006a01041838535027e035a01bc0e70c920b040088037001200fc07a83470cce05cc05282350166030405b8127025606c40c486e10a7e07a42c080f1052e118417684030972132400fc20b003e14d40ac851481e3002400881730cce22f4202858b0992132c1cc83b1077214cc35b40e7807e00dc0048173049a1924333867f046a02cc06080b7024e04ac0d881890dc214fc2c380ff002202940048173117a10142c584c909960e641dd853b0ae20c6415c40e3826e04c40348113047e09c412c826e81ab192436940218416008201fc03f01c6093407386c102aa065c06a80cd02b9039e0048037007e09343cc80b30619038e01b80e18012117c0a2403f801200dc0fb86490f3202cc05d80f0806f00dc01f86490c5201de126806780a602bc0cb403f806e175403386490c5200f40708347007e094403b837f0c3d038601b815f0ba902a61938508806f0194033803702760d1c126803d087a0cc40cb86330152123c06fc0090022117c0388355007d02a606680d505160a14143879d084d00fe004845f00222364126876304721ebc050879701be03841ca83bd075e167446682f0806f07dc0338009002204ec16083470c92199c01b803f07ce125429c86dd02ca064c0718255011e115c23080a902d21c5408a82348153) (ReplayFast.packedGroup 6 0x13c40058651028a1a84277809d0002006c12a80210046000c05840238016194429f809f012500862a785650606054c023831904160084048846300c5006e07a825f0f7a08e411a84d3014203740b480cf020a00a404d400189de062c00d8001008605c40d682350082008c05087bd04aa14d4415839b01fe0b1c2d084cd096214441cb83bc81430d0c0578288813b13c416a845b0926028401086cd04aa0472049c0af0332170a009c61d0ca208fc2f180bd0026024c1bb4037825613d402c807d04ea1f3425f401f801e007c01b8007849606640038137019218540e48160806f05ac00580b5006e0d7c055809c816b031407880b383b6195a055c16901fa08d40598112813b02d40a1403989ea0c8c02c807d098d007e0078015001608fc00f80c30d55007e005831d007209ac2f186a10f2e09441bb4015803e0052049c25104e208e42898087034a0b4a00ac00b03e6024c06280f103b60054022405b85ae07cc1d2805b066d007e16081a30016007c0f980c501e200440ed8015800a195a007c015006a003c005874080f3013c046400f802a003c126825d06be0012007c00b001e0252013c0af004e03242e1400f801e002c12683790d4200e60578138801f005401c800e80df04f42aa4039834600e4126838b002100e60ce81d902b5003e005801500720cd400c8293001601bc22b80c501e2195c16480790ce60c5c259848f04ba003a03cc1350fc60dca037c097001605cc04986af01b2170c12e806a802b040400a402d827e04e403c822f023d0056016800b015601bc016800b002a02743a040ab88ae031407880450ec60e9c32b40938016025c0f9809302e500560b18139012e07cc0b9812703ba013c14281cd002900b6016800b0e8209340ed402d801600b4037c03902ea04b2016c34109de02ac174800b028a00b403780b7049a1aac05cc3870cfd02de1ad81990671007e04b81f3003e02d60d780690151029e0a2813f014d02ae00588de80eb01d4049c2ad035d01be0a2813f033604d41008145027e066c15d813505c218940fd805903b900b6174800b028a053404b81f302e606bc0ee82ad005a066c35781ff05ca0b8404b806b05ee01bc13488f280f313bc0a2813f057618940a1401f812e0522005c1010016007c1304045818a03c4436401f803e002c1498079008a05e2042c03d067a1bac0ab810f05c9007e005801e80f300f40a2814d01e6025c0ac8331010a1bac142401f803e09340298349001a03c41e040458526007c0a2813f0276011431280fd009a0cf4143805f81960572005c8790015007e00f805f00f2199a01ac299020d007e049803505ae007c04b80f8803f0b5c00f80f88127002c03cc17706c501de03c8018803f0a4c0a2814d01e60214389801e808b013407e80970526051401e8625050e048c0558109059a060c15f40358db61ecc19d829101ed002e0228077028a00f4005816901fa013411a86150d1602cc11880eb02960d5c38f845104b200540608267039a09c405f81e301260412005c145068e002c065868d039208bc15a81fd02cd002e0a2803d0e3e00d44368109001500d60a280850322058c30a80f1046200d203bc077008902761c580d0810b00f4073811702110206029809c800f046c0034045818e017c36985ef010a05a404b82350c5202d40228080810b17bc09d815e80bf093404280fd009a1a2c0b4803d00be02dc05c87ad06b1017e02f80c1032d02de042809701fa051401e80ab0e5203340714085849a02bc099819f016e038414280cd026204dc08c811100d2042412c8085038e07720cfc05f032f00f445586fc832b00f4124864c83270bec18e4133828a00f408b80e7021202dc1428119019a04c202fc03d009204ec09f815901fa0134099805e83130bec13c41338d16012401e8287049a03341ac40c78266031c07dc15f0bdd031e01e818901fa04ac0a2807d01561ca412680cd0e3e031c084400b818a03ea004c00b0011042e18a800880230044085414b829600220c8c191001101ce0398008805f00bc004418d86ce00220c4c257001106160df800883030c8400440f781ee0022069c0d3001101360268008812f025c004417f82fe0022025c011009505f60e9800882ef07440044173869600220b7c18d001105b61b2800882cb073c004416183ca002207ec0fd00110406080800882bb1d7c0044159869e00220abc3f7001105564a0800882a31b6400440e981d200220a7c4790011053621b800882931a9c004414587e600220a1c5c7001104fe21a8008827716ec00441398b9e002209ac5b7001104ce0a78008825710cc004412985ea0022093c1810011048e1878008822f0c2c00441158612002202fc05f0011043e34d800882130a9c00441078a820022081c1cb001103fe008859280eb01d400440fb8cda0022079c767001103c610c800881cf105400440e18812002206fc43f001103661528008818b079c00440c1881a002205cc40b001102de15580088157103c00440a38822002204dc4170011023620c800880ff0fd4004407d8386002203cc441001101be0de8008809f0a7400440498542002201fc443001100f62748008806b00241f9836509d200bc109868b084a138a00fc00909d208b419e8078802f1d84004401187fe002601e828304fa09fc0088009006a)) (q (ReplayFast.packedGroup 5 0x42009c03d004900460808013002200540038095007a006c000800710f213c400f84ad092a238442582fb04a21224000831702f6185a00fc053010205940008349005e005c36f825104ce065200bc84f032204942d74011802a0044003824d0cfe0e342f74011847e004402c81928023062403e8010802b005c00086ab000e13c40f98015095a0b9c17d87dc802b025c00c80770029005e0098009002e12b417d8053047a1f4c1398215028e04c200bc0170011006e17e812c802f00641148077047a18bc1288237030e025c0dc4013800e003e126817880131ecc003c101000e002400980170d56003c1ba86b6802f05f40aa80d3008a05b4345805f0c29001e00080090026005c00f86d3092a001c1774017804e002600b8333002617bc004801a805301c4047401f802e1b02004c0010026005c02481550d821b4c24a82ef007e011404b808c800f0004003803f047a0022007c01705ae07b2004c05d1026002400740178026007c35b834d002e009e024803d02a20fc40aa81290d15007e00b80130e820d1c01e804902fa03dc065868d003e0a340428128803f000407486290092029436980df0309005e00b80130bde0dec35b4017802617bc00b801b87121aaa009c24d000f004c003801a8027004c00d801f0002019c36082cb0043000405280ad0d51007e0bf80670045006e00d80130d821b4c00f8001004e18a200fc24b0041006e009801b02d61b0400f86a90002068c013c23f014a0e7a00dc0130035008e0b5861c803705ac00f801b0c39007e01e804901a60d4c17c83508037000400f836f00b613c424a88e10a22050400d84570d7d006e04b803f011a012400d401f8dca01f41194013803e0e0c000817f00ce187400986a90dbe241c00e80a503ea04f40578555010e04bc054810d08ae137c11880730b85004e03e80df0026053c0134021800200fc0f98097043e083c0d081bb0b56015417b8614803f007c46f401b8052008426884d709be008c00d4029812e00fc06280788047046c01982468043000401f81f3012e008418880a9015e06842d54021812e00fc08b80e70146013c059401f809200f445586da8037137c03f885a80270364026808c80230c7405d826f04e201a4110831e80030404000400f80f6036a005c48b020d000600782610002002c0078011049a1aac00980b8802b01f403a4013827e093400586ab007200540538012802b00b4009c37500950046009800b0d5602e40d182c10021004e12680018002003c1304001803e00040b580b880070f14077806107b90006007801f002a002c355861d0ce613c401b86a9016a004c1be80f50316) (q (ReplayFast.packedGroup 4 0x23842888141049a000402588e104a2187c24a802908ae007a008c0110012002c003824d01f5004600080090016003424a84ad002218a427885110762008c003833b001e052c01d802b06590046005800703e6003c07d800103e613c400282e704a202d400f400f807a0cec0a580310026040c36182ea801b0004004836f09ea07ac03e8059001e004435b861f000a01dc04b823d0d4212fc006827680230dbc27a81eb002218a4278808b01a900460008059000e0af403b811502de025c11e805101da00540dc8285007a0cec405400f80020dbc02c800909ea001c15e815f0dfa17742ea838700ee05bc04b85e3030200f437d818d077e1a4a006c083007a0632004c011006a000400c84ad0022001c004800f0892006c00b824d0019005e00082ef0c52125c00b400d801a000418b8026802f0094000400d84ba0ad40b5861d00a60d2400b82e90019006e00080070cfe185c126801d031e241c36f8497027a15541808087025e069c08680a908ae05a426f80a2801f001c007801a804f22dc012c18f120e1b7c279806e803f0ad40f98097035e01ac034806d02160a14054809a803700040f98097047a099419b805700d206dc25580e48033004400383cf071619f200ac001000e08f400c80770452025c08a807d03720ab40f040118706) (ReplayFast.packedGroup 3 0x482d90012000c0028001001a002c00386d2800b0014001800900020294126800700ce0b0a003c089000100160018009000a001c000800d892a068c00582ee800f002400586d303461b92002c00100060294002835d0006068c00480010dca0262002c0010006029400181a30012001c11f81210d6a09340108263001d000e0048003001a002c0088005000e004c1be86168023035c1b7400d800e000c1ae86fc8007002400680110006019430f40038016000c002c0650c51000e12680010016000c1b886288007019c00380130c3a0014015800304b1004e00082a904c9004600680090022000424a804b09e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425602 : (runProg 6 (evenMask 217) (s2425602,get4 s2425602 0) p2425602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h30 h44 h52 h58 h60 h64 h80 h90 h93 h96 h110 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425602 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1174 71),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3971⟩,⟨(R u71 Z331 71),(R u37 (R u1 Z1677 1) 37),Z2797,Z4113⟩,⟨Z586,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z586⟩,⟨Z906,(R u44 Z2234 44),Z3641,Z906⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1222 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3992⟩,⟨(R u1 Z389 1),Z1752,Z2837,Z4132⟩,⟨(R u93 Z644 93),Z2051,(R Z3261 u125 125),(R u93 Z644 93)⟩,⟨(R Z969 u91 91),(R (R Z2325 u110 110) u125 125),Z3757,(R Z969 u91 91)⟩⟩,⟨⟨Z153,(R u93 Z1487 93),Z2686,(R Z4013 u22 22)⟩,⟨(R u26 Z457 26),Z1818,Z2908,Z4151⟩,⟨(R u7 Z725 7),(R u121 Z2102 121),Z3324,(R u7 Z725 7)⟩,⟨Z1022,Z2411,Z3920,Z1022⟩⟩,⟨⟨Z190,(R u96 Z1589 96),Z2765,Z4094⟩,⟨(R u27 Z499 27),(R u101 Z1895 101),(R u121 Z2944 121),(R u27 Z499 27)⟩,⟨(R u65 Z851 65),Z2183,Z3427,(R u65 Z851 65)⟩,⟨Z1125,(R (R Z2486 u80 80) u108 108),Z3950,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1189,Z2579,Z3975⟩,⟨(R u7 Z340 7),(R u101 (R u65 Z1703 65) 101),Z2801,Z4117⟩,⟨(R Z596 u108 108),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3208 u94 94) u110 110) u125 125),(R Z596 u108 108)⟩,⟨(R u27 Z919 27),(R u60 (R u44 Z2239 44) 60),Z3663,(R u27 Z919 27)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1226 96),Z2642,Z3997⟩,⟨(R u65 Z421 65),Z1756,Z2856,Z4136⟩,⟨(R u30 Z664 30),Z2057,(R u96 Z3299 96),(R u30 Z664 30)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2343,Z3820,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z161,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2698 u124 124),Z4081⟩,⟨Z467,(R Z1865 u108 108),(R u57 Z2923 57),Z4156⟩,⟨(R u71 Z746 71),Z2126,Z3352,(R u71 Z746 71)⟩,⟨(R u93 Z1054 93),Z2420,Z3928,(R u93 Z1054 93)⟩⟩,⟨⟨Z287,(R u96 Z1639 96),Z2781,Z4100⟩,⟨(R Z515 u3 3),(R u101 Z1901 101),(R u121 Z2980 121),(R Z515 u3 3)⟩,⟨Z864,(R Z2217 u108 108),Z3519,Z864⟩,⟨Z1129,(R u57 Z2493 57),Z3954,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1210 96),Z2589,(R Z3980 u22 22)⟩,⟨(R Z360 u136 136),Z1726,Z2807,Z4121⟩,⟨Z626,Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),Z626⟩,⟨(R u27 Z928 27),(R u60 (R u44 Z2243 44) 60),Z3696,(R u27 Z928 27)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 (R u93 Z1280 93) 121),Z2646,(R Z4005 u22 22)⟩,⟨Z436,Z1763,Z2869,Z4141⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z2064,(R u96 Z3306 96),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1005,Z2382,Z3868,Z1005⟩⟩,⟨⟨Z181,Z1553,(R u101 Z2736 101),Z4085⟩,⟨Z479,(R u37 Z1879 37),(R u121 Z2932 121),Z4161⟩,⟨Z769,(R (R Z2164 u108 108) u110 110),Z3382,Z769⟩,⟨(R u93 Z1067 93),Z2433,Z3938,(R u93 Z1067 93)⟩⟩,⟨⟨(R Z295 u69 69),(R u96 (R Z1654 u94 94) 96),Z2788,Z4104⟩,⟨(R Z540 u91 91),(R u37 Z1910 37),(R u57 Z3106 57),(R Z540 u91 91)⟩,⟨(R u26 Z878 26),(R Z2221 u108 108),Z3599,(R u26 Z878 26)⟩,⟨(R u7 Z1146 7),Z2511,Z3959,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1217 96),Z2593,Z3988⟩,⟨(R u71 Z367 71),Z1735,Z2815,Z4128⟩,⟨Z632,Z2030,Z3245,Z632⟩,⟨Z947,(R Z2299 u173 173),Z3746,Z947⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2679,(R Z4009 u22 22)⟩,⟨(R u26 Z450 26),(R Z1791 u3 3),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4146⟩,⟨Z705,Z2086,Z3319,Z705⟩,⟨Z1018,Z2394,(R Z3902 u22 22),Z1018⟩⟩,⟨⟨Z185,(R u96 (R u93 Z1581 93) 96),Z2754,Z4089⟩,⟨(R Z490 u90 90),(R u101 Z1889 101),(R u121 Z2937 121),(R Z490 u90 90)⟩,⟨(R u65 Z840 65),(R Z2168 u110 110),Z3390,(R u65 Z840 65)⟩,⟨Z1108,(R (R Z2482 u108 108) u110 110),Z3946,Z1108⟩⟩,⟨⟨(R u7 Z316 7),(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2793,Z4108⟩,⟨(R u44 Z550 44),(R u101 Z1937 101),(R u57 Z3117 57),(R u44 Z550 44)⟩,⟨Z894,(R u60 (R u44 Z2229 44) 60),Z3610,Z894⟩,⟨(R u71 Z1163 71),(R u121 Z2525 121),Z3967,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1175 71),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3972⟩,⟨(R u71 Z332 71),(R u37 (R u1 Z1678 1) 37),Z2798,Z4114⟩,⟨(R Z593 u80 80),(R u37 (R u7 Z1971 7) 37),(R (R Z3205 u110 110) u125 125),(R Z593 u80 80)⟩,⟨Z909,(R u60 (R u44 Z2235 44) 60),Z3644,Z909⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1223 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3993⟩,⟨(R u1 Z402 1),Z1753,Z2843,Z4133⟩,⟨(R Z647 u69 69),Z2054,(R Z3263 u125 125),(R Z647 u69 69)⟩,⟨Z970,Z2332,Z3767,Z970⟩⟩,⟨⟨Z157,(R u93 Z1490 93),Z2689,(R Z4015 u22 22)⟩,⟨(R u26 Z459 26),Z1822,Z2909,Z4152⟩,⟨(R Z728 u143 143),(R u121 Z2106 121),Z3327,(R Z728 u143 143)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2414,Z3922,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R u93 Z1594 93),Z2767,Z4095⟩,⟨(R u27 Z503 27),(R u101 Z1896 101),(R (R u121 Z2945 121) u125 125),(R u27 Z503 27)⟩,⟨(R u65 Z853 65),Z2185,Z3430,(R u65 Z853 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z2487 u80 80) u108 108) u110 110),Z3951,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1201,Z2583,Z3976⟩,⟨(R u7 Z341 7),(R u101 (R u65 Z1704 65) 101),Z2803,Z4118⟩,⟨(R (R Z597 u80 80) u108 108),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R Z597 u80 80) u108 108)⟩,⟨(R u27 Z922 27),(R u60 (R u44 Z2240 44) 60),Z3665,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z66 65),Z1227,Z2643,Z3998⟩,⟨(R u65 Z424 65),Z1758,Z2858,Z4138⟩,⟨(R u30 Z671 30),Z2058,(R u96 Z3300 96),(R u30 Z671 30)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2345,Z3823,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z163 u3 3),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u37 Z2712 37),Z4082⟩,⟨Z470,(R Z1868 u108 108),(R u57 Z2926 57),Z4157⟩,⟨(R u71 Z748 71),(R u44 Z2130 44),Z3353,(R u71 Z748 71)⟩,⟨Z1056,Z2421,Z3930,Z1056⟩⟩,⟨⟨Z289,(R u96 Z1641 96),Z2783,Z4101⟩,⟨Z520,(R u101 (R Z1904 u69 69) 101),(R u121 Z3036 121),Z520⟩,⟨(R u26 Z866 26),(R Z2218 u108 108),Z3522,(R u26 Z866 26)⟩,⟨(R u7 Z1132 7),(R u57 Z2497 57),Z3955,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1212,Z2590,Z3985⟩,⟨(R u71 Z361 71),Z1728,Z2808,Z4123⟩,⟨(R u93 Z628 93),Z2025,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u93 Z628 93)⟩,⟨(R u27 Z932 27),Z2276,Z3701,(R u27 Z932 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u30 (R u26 Z1305 26) 30),Z2674,(R Z4006 u22 22)⟩,⟨Z440,Z1765,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4142⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R u57 Z2067 57),(R u96 Z3310 96),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1008,Z2385,Z3896,Z1008⟩⟩,⟨⟨Z182,(R u27 Z1571 27),(R u101 Z2742 101),Z4086⟩,⟨Z481,(R u37 Z1880 37),(R u121 Z2933 121),Z4163⟩,⟨(R Z781 u32 32),(R (R Z2165 u108 108) u110 110),Z3384,(R Z781 u32 32)⟩,⟨(R Z1072 u69 69),Z2435,Z3939,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2790,Z4105⟩,⟨(R Z545 u91 91),(R u37 Z1913 37),(R u57 Z3110 57),(R Z545 u91 91)⟩,⟨(R u26 Z879 26),Z2222,Z3601,(R u26 Z879 26)⟩,⟨(R u7 Z1148 7),(R u121 Z2516 121),Z3960,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1219 96),Z2594,Z3989⟩,⟨(R u71 Z370 71),Z1749,Z2829,Z4129⟩,⟨(R u93 Z635 93),Z2031,(R Z3258 u125 125),(R u93 Z635 93)⟩,⟨Z950,(R u101 Z2313 101),Z3752,Z950⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2680,(R Z4010 u22 22)⟩,⟨(R u26 Z452 26),Z1799,Z2896,Z4147⟩,⟨(R u7 Z716 7),(R u121 Z2093 121),Z3320,(R u7 Z716 7)⟩,⟨Z1019,Z2398,Z3914,Z1019⟩⟩,⟨⟨Z186,(R u96 (R u93 Z1582 93) 96),Z2755,Z4090⟩,⟨(R Z491 u90 90),(R u101 Z1890 101),(R u121 Z2938 121),(R Z491 u90 90)⟩,⟨(R u65 Z843 65),(R (R Z2169 u108 108) u110 110),Z3412,(R u65 Z843 65)⟩,⟨Z1112,(R (R (R Z2483 u80 80) u108 108) u110 110),Z3947,Z1112⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1659,Z2794,Z4109⟩,⟨(R (R Z567 u28 28) u140 140),(R u101 Z1938 101),Z3158,(R (R Z567 u28 28) u140 140)⟩,⟨Z897,(R u44 Z2230 44),Z3613,Z897⟩,⟨(R u71 Z1167 71),(R u121 Z2529 121),Z3968,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1177,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3973⟩,⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1692 65) 101),Z2799,Z4115⟩,⟨(R (R Z594 u80 80) u108 108),(R u37 (R u7 Z1973 7) 37),(R (R Z3206 u94 94) u125 125),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z914 u90 90),(R u44 Z2236 44),Z3645,(R Z914 u90 90)⟩⟩,⟨⟨(R u65 Z63 65),Z1224,Z2625,Z3994⟩,⟨(R u65 Z415 65),Z1754,Z2853,Z4134⟩,⟨Z652,Z2055,(R u96 Z3294 96),Z652⟩,⟨Z982,Z2335,Z3769,Z982⟩⟩,⟨⟨Z158,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2692,(R Z4016 u22 22)⟩,⟨(R u26 Z460 26),Z1825,Z2910,Z4153⟩,⟨(R u71 Z742 71),(R u121 Z2109 121),Z3328,(R u71 Z742 71)⟩,⟨(R u93 Z1051 93),Z2415,Z3924,(R u93 Z1051 93)⟩⟩,⟨⟨Z284,(R u93 Z1595 93),Z2770,Z4096⟩,⟨(R u27 Z509 27),(R u101 Z1898 101),(R u121 Z2977 121),(R u27 Z509 27)⟩,⟨(R u65 Z856 65),Z2188,Z3471,(R u65 Z856 65)⟩,⟨(R Z1127 u94 94),Z2488,Z3952,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1203 u22 22) u32 32),Z2586,Z3978⟩,⟨(R u7 Z342 7),Z1712,Z2805,Z4119⟩,⟨(R (R Z598 u80 80) u108 108),(R u101 (R u71 Z1999 71) 101),Z3211,(R (R Z598 u80 80) u108 108)⟩,⟨Z924,(R u44 Z2241 44),Z3666,Z924⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1228 96),Z2644,(R Z4003 u22 22)⟩,⟨(R u65 Z427 65),Z1760,Z2859,Z4139⟩,⟨Z683,Z2060,Z3304,Z683⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2346,Z3854,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z178,(R u30 (R u26 Z1519 26) 30),(R u101 Z2729 101),Z4083⟩,⟨Z473,(R Z1869 u108 108),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4158⟩,⟨(R u71 Z749 71),(R (R Z2142 u58 58) u170 170),Z3359,(R u71 Z749 71)⟩,⟨(R u93 Z1058 93),Z2430,Z3932,(R u93 Z1058 93)⟩⟩,⟨⟨Z290,(R u96 Z1650 96),Z2784,Z4102⟩,⟨Z523,(R u37 Z1906 37),(R u121 Z3037 121),Z523⟩,⟨Z868,(R Z2219 u108 108),Z3545,Z868⟩,⟨(R u7 Z1135 7),(R u57 Z2499 57),Z3956,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1213 96),Z2591,Z3986⟩,⟨(R u71 Z364 71),Z1729,Z2811,Z4124⟩,⟨Z629,Z2027,(R (R (R Z3234 u59 59) u64 64) u191 191),Z629⟩,⟨(R u27 Z935 27),(R u37 Z2278 37),Z3703,(R u27 Z935 27)⟩⟩,⟨⟨Z87,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2676,(R Z4007 u22 22)⟩,⟨(R u26 Z443 26),Z1773,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4143⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2070 57),(R Z3311 u124 124),(R (R Z703 u94 94) u110 110)⟩,⟨Z1015,Z2388,Z3898,Z1015⟩⟩,⟨⟨Z183,(R u27 Z1572 27),(R Z2748 u125 125),Z4087⟩,⟨Z484,(R u37 Z1885 37),(R u121 Z2934 121),Z4164⟩,⟨(R u1 Z814 1),(R (R Z2166 u108 108) u110 110),Z3385,(R u1 Z814 1)⟩,⟨Z1105,(R (R Z2459 u64 64) u176 176),Z3940,Z1105⟩⟩,⟨⟨(R u7 Z306 7),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2791,Z4106⟩,⟨Z546,(R u101 Z1932 101),(R u57 Z3111 57),Z546⟩,⟨(R u26 Z884 26),(R u60 (R u44 Z2226 44) 60),Z3602,(R u26 Z884 26)⟩,⟨(R u7 Z1149 7),(R u121 Z2519 121),(R Z3961 u22 22),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1220,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3990⟩,⟨(R Z386 u80 80),Z1750,Z2832,Z4130⟩,⟨(R u93 Z637 93),Z2033,(R Z3259 u125 125),(R u93 Z637 93)⟩,⟨(R Z964 u91 91),(R u101 Z2317 101),Z3753,(R Z964 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1437 96),Z2683,(R Z4011 u22 22)⟩,⟨(R u26 Z454 26),Z1814,Z2898,Z4148⟩,⟨(R u7 Z722 7),(R u121 Z2096 121),Z3321,(R u7 Z722 7)⟩,⟨Z1020,Z2404,Z3916,Z1020⟩⟩,⟨⟨Z187,(R u96 (R u93 Z1583 93) 96),Z2758,Z4091⟩,⟨Z493,(R u101 Z1891 101),(R u121 Z2942 121),Z493⟩,⟨(R u65 Z847 65),Z2170,Z3413,(R u65 Z847 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z2484 u80 80) u108 108) u110 110),Z3948,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1666 1) 37),Z2795,Z4110⟩,⟨Z575,(R u101 Z1941 101),(R u30 Z3167 30),Z575⟩,⟨Z902,(R u60 (R u44 Z2231 44) 60),Z3632,Z902⟩,⟨(R u71 Z1169 71),Z2537,Z3969,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3974⟩,⟨Z334,(R u101 (R u65 Z1698 65) 101),Z2800,Z4116⟩,⟨(R (R Z595 u80 80) u108 108),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3207 u94 94) u110 110) u125 125),(R (R Z595 u80 80) u108 108)⟩,⟨Z917,(R u60 (R u44 Z2237 44) 60),Z3651,Z917⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1225 96),Z2641,Z3995⟩,⟨(R u65 Z418 65),Z1755,Z2855,Z4135⟩,⟨(R u30 Z658 30),Z2056,Z3298,(R u30 Z658 30)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2341,Z3774,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z160,(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2694 u124 124),Z4080⟩,⟨Z462,(R (R Z1841 u52 52) u164 164),Z2911,Z4154⟩,⟨(R u71 Z745 71),Z2117,Z3351,(R u71 Z745 71)⟩,⟨Z1053,Z2418,Z3926,Z1053⟩⟩,⟨⟨Z285,(R u96 Z1637 96),Z2780,Z4099⟩,⟨(R u27 Z512 27),(R u101 Z1899 101),(R u121 Z2978 121),(R u27 Z512 27)⟩,⟨Z859,Z2216,Z3501,Z859⟩,⟨(R Z1128 u94 94),(R u57 Z2490 57),Z3953,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1209,Z2588,Z3979⟩,⟨(R u7 Z344 7),Z1724,Z2806,Z4120⟩,⟨Z599,(R u101 (R u71 Z2000 71) 101),Z3231,Z599⟩,⟨(R u27 Z926 27),(R u60 (R u44 Z2242 44) 60),Z3670,(R u27 Z926 27)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u93 Z1279 93) 121),Z2645,(R Z4004 u22 22)⟩,⟨(R u65 Z431 65),Z1761,Z2863,Z4140⟩,⟨(R (R Z699 u80 80) u94 94),Z2061,(R u96 Z3305 96),(R (R Z699 u80 80) u94 94)⟩,⟨Z1001,Z2351,Z3866,Z1001⟩⟩,⟨⟨Z179,(R (R u30 (R (R Z1524 u22 22) u29 29) 30) u32 32),(R u101 Z2732 101),Z4084⟩,⟨Z477,(R u37 Z1873 37),(R u121 Z2930 121),Z4160⟩,⟨Z765,Z2152,Z3375,Z765⟩,⟨(R u93 Z1064 93),Z2432,Z3936,(R u93 Z1064 93)⟩⟩,⟨⟨Z293,(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2786,Z4103⟩,⟨Z526,(R u37 Z1908 37),(R u121 Z3039 121),Z526⟩,⟨(R u26 Z873 26),(R Z2220 u108 108),Z3551,(R u26 Z873 26)⟩,⟨(R u7 Z1137 7),(R u57 Z2503 57),Z3958,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1215,Z2592,Z3987⟩,⟨(R u71 Z366 71),Z1734,Z2813,Z4125⟩,⟨(R u93 Z631 93),Z2028,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u93 Z631 93)⟩,⟨(R Z940 u3 3),(R u37 Z2287 37),Z3706,(R Z940 u3 3)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2677,(R Z4008 u22 22)⟩,⟨(R u26 Z446 26),(R Z1787 u3 3),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4145⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u57 Z2074 57),Z3317,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1017,Z2392,Z3900,Z1017⟩⟩,⟨⟨Z184,(R (R Z1577 u29 29) u32 32),Z2753,Z4088⟩,⟨(R Z487 u90 90),(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z4167⟩,⟨(R (R Z833 u25 25) u145 145),(R Z2167 u108 108),Z3386,(R (R Z833 u25 25) u145 145)⟩,⟨Z1106,Z2469,(R Z3941 u22 22),Z1106⟩⟩,⟨⟨(R u7 Z315 7),(R u96 (R Z1657 u80 80) 96),Z2792,Z4107⟩,⟨Z548,(R u101 Z1934 101),(R u57 Z3116 57),Z548⟩,⟨Z891,(R u44 Z2227 44),Z3609,Z891⟩,⟨(R u71 Z1161 71),(R u121 Z2523 121),Z3966,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1221,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3991⟩,⟨Z387,Z1751,Z2833,Z4131⟩,⟨(R u93 Z641 93),Z2048,(R Z3260 u125 125),(R u93 Z641 93)⟩,⟨(R Z967 u91 91),(R u101 Z2320 101),Z3754,(R Z967 u91 91)⟩⟩,⟨⟨Z141,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2685,(R Z4012 u22 22)⟩,⟨(R u26 Z456 26),Z1817,Z2907,Z4149⟩,⟨(R u7 Z723 7),(R u121 Z2100 121),Z3322,(R u7 Z723 7)⟩,⟨Z1021,Z2409,Z3919,Z1021⟩⟩,⟨⟨Z188,(R u96 Z1588 96),Z2764,Z4092⟩,⟨(R u27 Z496 27),(R u101 Z1892 101),(R u121 Z2943 121),(R u27 Z496 27)⟩,⟨(R u65 Z849 65),(R u44 Z2177 44),Z3425,(R u65 Z849 65)⟩,⟨(R Z1124 u94 94),(R (R Z2485 u80 80) u110 110),Z3949,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u1 Z1672 1) 37),Z2796,Z4112⟩,⟨Z580,Z1958,(R u30 Z3178 30),Z580⟩,⟨Z903,(R u60 (R u44 Z2233 44) 60),Z3635,Z903⟩,⟨(R u71 Z1171 71),Z2541,Z3970,(R u71 Z1171 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425602 ok2425602)
