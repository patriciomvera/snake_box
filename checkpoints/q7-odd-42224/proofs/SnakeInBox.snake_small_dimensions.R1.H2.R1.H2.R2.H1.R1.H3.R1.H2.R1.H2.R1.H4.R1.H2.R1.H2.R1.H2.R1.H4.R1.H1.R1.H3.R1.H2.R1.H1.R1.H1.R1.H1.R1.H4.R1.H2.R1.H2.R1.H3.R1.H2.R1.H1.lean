import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2294906 : Store4 := (node (node (node (node (node (lf 155653) (lf 7315234859) (lf 15101305045) (lf 126454038577176)) (node (lf 1812127763) (lf 106115288604825) (lf 16040943787) (lf 13893058618)) (node (lf 1286173) (lf 44535120437257) (lf 3252619) (lf 139654620758136)) (node (lf 1368227) (lf 51132995624981) (lf 3195229) (lf 1368227))) (node (node (lf 581639) (lf 12819226795) (lf 105784551419033653416149022) (lf 16107405340)) (node (lf 46731190509573) (lf 4362510365) (lf 69826438291503) (lf 16107700288)) (node (lf 6375596059) (lf 876611) (lf 3195157) (lf 6375596059)) (node (lf 3557072901) (lf 47834259308566) (lf 3342703) (lf 3557072901))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 8302034753247350751392) (lf 136350717116456)) (node (lf 5838659603) (lf 4362469408) (lf 136904768684216) (lf 139651399532616)) (node (lf 53330676293663) (lf 5167947789) (lf 3309863) (lf 53330676293663)) (node (lf 6912598055) (lf 123709622493337) (lf 12483354682) (lf 6912598055))) (node (node (lf 1433735) (lf 29140413874196) (lf 1071984270166769830) (lf 102266661453876)) (node (lf 119309428007061) (lf 5704818693) (lf 2089209) (lf 16107864148)) (node (lf 88521223381137) (lf 1695943) (lf 3227973) (lf 88521223381137)) (node (lf 1400875) (lf 14832853147) (lf 1966215) (lf 1400875)))) (node (node (node (lf 1335431) (lf 3984712917445207425036) (lf 14832803997) (lf 92369446043676)) (node (lf 1220629) (lf 1531963) (lf 7315497005) (lf 126456320278586)) (node (lf 86322065875085) (lf 43985364615176) (lf 3326211) (lf 86322065875085)) (node (lf 29139809902627) (lf 50583239802900) (lf 3162463) (lf 29139809902627))) (node (node (lf 1630343) (lf 26941189365801) (lf 122610245099679) (lf 98967321215016)) (node (lf 99516339658901) (lf 1423172670513840156) (lf 9372026984762365821102) (lf 14227767363)) (node (lf 12819112095) (lf 1794253) (lf 3277079) (lf 12819112095)) (node (lf 99517413499043) (lf 122060287959190) (lf 3277179) (lf 99517413499043))) (node (node (lf 112711552966797) (lf 434227) (lf 15705358498) (lf 105564659515436)) (node (lf 117658348609670) (lf 869299194036617376) (lf 8255266875) (lf 14362992726)) (node (lf 35736342732817) (lf 14027432077) (lf 3178801) (lf 35736342732817)) (node (lf 26940786663461) (lf 136903761928345) (lf 13422362631) (lf 26940786663461))) (node (node (lf 927837191354318982) (lf 12349513876) (lf 128108608430249) (lf 12080242740)) (node (lf 7969822190145161576596) (lf 1630279) (lf 2040049) (lf 126458199326806)) (node (lf 106113677861009) (lf 53331750395977) (lf 3342663) (lf 106113677861009)) (node (lf 58827831861283) (lf 53332555817045) (lf 85772107743256) (lf 58827831861283)))) (node (node (node (lf 4630585349) (lf 1062944631225090188) (lf 53332690034775) (lf 105563585773596)) (node (lf 46731190509587) (lf 12550750362) (lf 16175177933) (lf 12885450816)) (node (lf 720662262378037388) (lf 128107132035209) (lf 3227913) (lf 720662262378037388)) (node (lf 29140078370853) (lf 990910679573102740) (lf 3318163) (lf 29140078370853))) (node (node (lf 40134925950981) (lf 26941055115281) (lf 53332690051153) (lf 109962437656616)) (node (lf 116558702772373) (lf 106115691405471) (lf 16175177905) (lf 1966147)) (node (lf 14966579351) (lf 1925339) (lf 3244315) (lf 14966579351)) (node (lf 1368103) (lf 123709622509781) (lf 10470088732) (lf 1368103))) (node (node (lf 385041) (lf 483379) (lf 557092) (lf 13892943916)) (node (lf 18143619768329) (lf 1613893) (lf 69827243663455) (lf 1966159)) (node (lf 53328528744465) (lf 15906611405) (lf 3195197) (lf 53328528744465)) (node (lf 22542538801160) (lf 1794139) (lf 14227767303) (lf 22542538801160))) (node (node (lf 5435957257) (lf 409622) (lf 1925227) (lf 123157382692916)) (node (lf 10404368998033204142098) (lf 98531217821735768159698950) (lf 1974465) (lf 126458870415456)) (node (lf 1335331) (lf 8265082710607389065360) (lf 3260747) (lf 1335331)) (node (lf 129204227498147) (lf 53332555702301) (lf 102264782405656) (lf 129204227498147)))) (node (node (node (lf 1105927) (lf 7449485359) (lf 69825498701855) (lf 116558702215196)) (node (lf 46731190542357) (lf 3959857197) (lf 1957999) (lf 116561118134336)) (node (lf 990879889489035404) (lf 8560262142083443769480) (lf 3244303) (lf 990879889489035404)) (node (lf 3557105701) (lf 1761367) (lf 3211631) (lf 3557105701))) (node (node (lf 40134926082057) (lf 11215908654132681342992) (lf 53332622934048) (lf 117659019165736)) (node (lf 47830433718291) (lf 1144019871287689374) (lf 679987) (lf 123158724870216)) (node (lf 35736342749213) (lf 6241787981) (lf 3227941) (lf 35736342749213)) (node (lf 56628003282983) (lf 136903762043081) (lf 11543830572) (lf 56628003282983))) (node (node (lf 1187975) (lf 3959840787) (lf 61029808136231) (lf 126455380754476)) (node (lf 17593863946248) (lf 46734143692805) (lf 8523726942) (lf 17047347326)) (node (lf 87046200935750735069642768) (lf 647239) (lf 3326269) (lf 87046200935750735069642768)) (node (lf 6789194545579406164104) (lf 6376087635) (lf 15033171975) (lf 6789194545579406164104))) (node (node (lf 10805715085) (lf 106115288703129) (lf 549499634927362090) (lf 139650057355316)) (node (lf 120409073885339) (lf 1035945575865442438) (lf 3187075) (lf 16108011622)) (node (lf 225203073663139875) (lf 5704933395) (lf 3211601) (lf 225203073663139875)) (node (lf 1053944579064422562) (lf 14832853205) (lf 10201194520) (lf 1053944579064422562))))) (node (node (node (node (lf 286725) (lf 3288703013) (lf 15101304989) (lf 16107372568)) (node (lf 3422740499) (lf 136901614182553) (lf 1925291) (lf 116560715481146)) (node (lf 2214830101) (lf 43985364631620) (lf 3260675) (lf 2214830101)) (node (lf 1400995) (lf 46734814781461) (lf 3244381) (lf 1400995))) (node (node (lf 1122439) (lf 16040452267) (lf 105785658223678075989245982) (lf 136349911810076)) (node (lf 46732801187861) (lf 4362444829) (lf 13503516619794991923246) (lf 136352327729216)) (node (lf 6375596055) (lf 876635) (lf 3277077) (lf 6375596055)) (node (lf 88253503491431971867082756) (lf 122610110881991) (lf 3252619) (lf 88253503491431971867082756))) (node (node (lf 110512261177481) (lf 132503030833321) (lf 1925351) (lf 139649252048936)) (node (lf 5838725143) (lf 12953575609) (lf 8523833451) (lf 14227767375)) (node (lf 18143888220177) (lf 7315628109) (lf 3326247) (lf 18143888220177)) (node (lf 88859811084653856798556166) (lf 119311307448473) (lf 12885426183) (lf 88859811084653856798556166))) (node (node (lf 1433759) (lf 101716973625493) (lf 132506789404873) (lf 105565196386356)) (node (lf 119309428072601) (lf 97926090784102505085681668) (lf 2089201) (lf 136353669906516)) (node (lf 106113677893785) (lf 1827023) (lf 3211591) (lf 106113677893785)) (node (lf 58827026571307) (lf 14967070875) (lf 16644104312) (lf 58827026571307)))) (node (node (node (lf 1327238) (lf 792728653582860428) (lf 14832738461) (lf 94568469331996)) (node (lf 15944596496403) (lf 549471593488007194) (lf 1639370194860736556) (lf 16107651130)) (node (lf 121506572230805) (lf 114912455614601) (lf 3350935) (lf 121506572230805)) (node (lf 2751766563) (lf 46734747664404) (lf 3211615) (lf 2751766563))) (node (node (lf 1122313) (lf 35737416622125) (lf 9371954918371161129118) (lf 102265856147496)) (node (lf 117108525703317) (lf 1423169371576303644) (lf 16175194349) (lf 14362001475)) (node (lf 10671579287) (lf 1925325) (lf 3326231) (lf 10671579287)) (node (lf 99517413531813) (lf 118761685827734) (lf 10200743943) (lf 99517413531813))) (node (node (lf 112160656195725) (lf 3959857203) (lf 884804) (lf 11543273516)) (node (lf 1253401) (lf 565315) (lf 13946306040904549089338) (lf 15033172047)) (node (lf 53328528777233) (lf 14832738501) (lf 3244337) (lf 53328528777233)) (node (lf 22542605918217) (lf 9150593986187843240136) (lf 13422878792) (lf 22542605918217))) (node (node (lf 1187857) (lf 101167217803412) (lf 132506789159081) (lf 13893009460)) (node (lf 7969822186296669536392) (lf 56630687899719) (lf 2040033) (lf 16107880534)) (node (lf 123705863905425) (lf 53331750395921) (lf 3162443) (lf 123705863905425)) (node (lf 10994736874783114616866) (lf 53332555816989) (lf 92369177608216) (lf 10994736874783114616866)))) (node (node (node (lf 2483200005) (lf 1062946280693858444) (lf 69825498701915) (lf 10469531676)) (node (lf 46732801122323) (lf 4362559541) (lf 16175177901) (lf 109964048269376)) (node (lf 990879889489084564) (lf 8560262142083443769540) (lf 3326217) (lf 990879889489084564)) (node (lf 24741763391493) (lf 120960776315028) (lf 3342687) (lf 24741763391493))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 53332690051105) (lf 11274936360)) (node (lf 1237015) (lf 140200551866543) (lf 8892402629997261095088) (lf 17046683715)) (node (lf 14966841503) (lf 128657491869900) (lf 3277083) (lf 14966841503)) (node (lf 2751782947) (lf 119311441764553) (lf 11274616839) (lf 2751782947))) (node (node (lf 385055) (lf 417827) (lf 7248314404) (lf 116559775957036)) (node (lf 18143619751945) (lf 46734412161093) (lf 69827176546398) (lf 1966287)) (node (lf 53330676293657) (lf 14832738445) (lf 3244349) (lf 53330676293657)) (node (lf 26391030841352) (lf 6376104027) (lf 14228185172) (lf 26391030841352))) (node (node (lf 3288604689) (lf 3355754518) (lf 7449976939) (lf 126455917625396)) (node (lf 10404369013426501156891) (lf 127008023060679) (lf 1843393) (lf 16107962464)) (node (lf 2617548835) (lf 8855446076609906966672) (lf 3293515) (lf 2617548835)) (node (lf 129205167038635) (lf 12839366271999406604316) (lf 105563317338136) (lf 129205167038635)))) (node (node (node (lf 73735) (lf 7449468971) (lf 69825364451415) (lf 117658213859356)) (node (lf 29138736029701) (lf 3959857181) (lf 69826438324327) (lf 117660629778496)) (node (lf 2214846487) (lf 8560262142083443753096) (lf 3260687) (lf 2214846487)) (node (lf 2751766533) (lf 52232641372183) (lf 3244399) (lf 2751766533))) (node (node (lf 79790579942186610048679940) (lf 97318524526761) (lf 53332622835744) (lf 123156577386536)) (node (lf 2080579607) (lf 1144019871287591070) (lf 8187953202) (lf 126457259802696)) (node (lf 53328528793629) (lf 7315529805) (lf 3309861) (lf 53328528793629)) (node (lf 6912548903) (lf 119311441666201) (lf 12080021511) (lf 6912548903))) (node (node (lf 1302673) (lf 1482805) (lf 7382818886) (lf 16107536428)) (node (lf 17593863929864) (lf 4899512325) (lf 17114718399) (lf 117661971955796)) (node (lf 88521357631641) (lf 778319) (lf 3350935) (lf 88521357631641)) (node (lf 8560118009301034123428) (lf 8255168603) (lf 15033491552) (lf 8560118009301034123428))) (node (node (lf 11879456909) (lf 101716973658265) (lf 16040960235) (lf 105565599039546)) (node (lf 120409073901723) (lf 1646665) (lf 3195139) (lf 139653412798566)) (node (lf 11476967587) (lf 6107619411) (lf 3244369) (lf 11476967587)) (node (lf 1417261) (lf 121510733455517) (lf 116558433779736) (lf 1417261))))) (node (node (node (node (lf 286739) (lf 7315267629) (lf 14832804045) (lf 136349643374616)) (node (lf 5570224147) (lf 1116998273120764072) (lf 1941613) (lf 117660227125306)) (node (lf 6241394717) (lf 40136872591368) (lf 3285391) (lf 6241394717)) (node (lf 1351717) (lf 51132995510293) (lf 3277149) (lf 1351717))) (node (node (lf 1237127) (lf 16040583343) (lf 123710025195679) (lf 139648446742556)) (node (lf 46732801122309) (lf 3557138461) (lf 13503584176538449985582) (lf 139650862661696)) (node (lf 423355959239458838) (lf 12175328519692063703106) (lf 3211543) (lf 423355959239458838)) (node (lf 95119098552483) (lf 122060287959238) (lf 3187075) (lf 95119098552483))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 1892515) (lf 98967589650476)) (node (lf 84023517438318590189256710) (lf 12953575601) (lf 8523833435) (lf 14228774996)) (node (lf 35736342732825) (lf 14027432133) (lf 3195179) (lf 35736342732825)) (node (lf 1035923583015338118) (lf 136903762026649) (lf 12886007872) (lf 1035923583015338118))) (node (node (lf 1695903) (lf 101167217803412) (lf 132506789404841) (lf 12080144436)) (node (lf 6789122479188201341064) (lf 117111747322053) (lf 2089185) (lf 139652204838996)) (node (lf 123705863938201) (lf 1958095) (lf 3227975) (lf 123705863938201)) (node (lf 32438613270563) (lf 122060556427418) (lf 17046683655) (lf 32438613270563)))) (node (node (node (lf 1409359877) (lf 1062946280693907620) (lf 8265136760400524181660) (lf 98966515908636)) (node (lf 29138736029715) (lf 12752216234) (lf 16175177963) (lf 136351925076026)) (node (lf 88521223348365) (lf 119310502125705) (lf 3178761) (lf 88521223348365)) (node (lf 3020202019) (lf 50583239688212) (lf 3244383) (lf 3020202019))) (node (node (lf 22541666164741) (lf 35737416622121) (lf 9371954918370892693662) (lf 105564391079976)) (node (lf 117110136316053) (lf 1423172670111186972) (lf 16175177961) (lf 15033172035)) (node (lf 12819095707) (lf 1794255) (lf 3162395) (lf 12819095707)) (node (lf 94569275629730) (lf 999917878962077846) (lf 10201653272) (lf 94569275629730))) (node (node (lf 112161729937549) (lf 3557187619) (lf 884772) (lf 109962706092076)) (node (lf 18143619768341) (lf 581699) (lf 1933532) (lf 15034081376)) (node (lf 53330676293661) (lf 15906480325) (lf 3326257) (lf 53330676293661)) (node (lf 26940786647049) (lf 9150593986187843141784) (lf 1105999) (lf 26940786647049))) (node (node (lf 2214731785) (lf 12148048020) (lf 136904835670185) (lf 116560312827956)) (node (lf 7969822190145161576584) (lf 98530627489893313900199942) (lf 2040001) (lf 136353804124246)) (node (lf 8265006124671624773776) (lf 53331750363153) (lf 3195211) (lf 8265006124671624773776)) (node (lf 96218878664867) (lf 53332555767885) (lf 94568200896536) (lf 96218878664867)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 69825498701911) (lf 109961632350236)) (node (lf 15944596496389) (lf 4362559533) (lf 15906480301) (lf 12885549120)) (node (lf 990879889489084556) (lf 7969930299079227113608) (lf 3162383) (lf 990879889489084556)) (node (lf 3020234789) (lf 118761551593620) (lf 3178861) (lf 3020234789))) (node (node (lf 40133852274697) (lf 35737416572945) (lf 53332689952801) (lf 13892911144)) (node (lf 17044108140563) (lf 140200551866527) (lf 1007699) (lf 13422420040)) (node (lf 8191210140627843104918) (lf 1679437) (lf 3178785) (lf 8191210140627843104918)) (node (lf 56627600613411) (lf 136903762043093) (lf 11275395112) (lf 56627600613411))) (node (node (lf 647199) (lf 417811) (lf 7248314404) (lf 117659287601196)) (node (lf 17593863946260) (lf 5167980613) (lf 8523825262) (lf 16644694136)) (node (lf 53330676293649) (lf 15906480269) (lf 3277117) (lf 53330676293649)) (node (lf 26391030824968) (lf 6241869907) (lf 14362001415) (lf 26391030824968))) (node (node (lf 5436088337) (lf 311318) (lf 8255299691) (lf 16107601972)) (node (lf 102815008792731) (lf 963883583378350214) (lf 1144050660901912768) (lf 136354475212896)) (node (lf 3422855203) (lf 5839167571) (lf 3342667) (lf 3422855203)) (node (lf 129205167022243) (lf 12839352759550854397980) (lf 10201096216) (lf 129205167022243)))) (node (node (node (lf 188423) (lf 7449468967) (lf 69825364451359) (lf 123155772080156)) (node (lf 46730922074117) (lf 3959791645) (lf 61030076833839) (lf 123158187999296)) (node (lf 6375612447) (lf 630851) (lf 3293455) (lf 6375612447)) (node (lf 3557138469) (lf 51682885648454) (lf 3285391) (lf 3557138469))) (node (node (lf 79791760533807327459983364) (lf 106114751783081) (lf 53332488618016) (lf 126455112319016)) (node (lf 5838675991) (lf 1581121) (lf 2039929) (lf 16107765832)) (node (lf 35736342749209) (lf 6241755205) (lf 3326245) (lf 35736342749209)) (node (lf 3154436131) (lf 136903762043033) (lf 12080701492) (lf 3154436131))) (node (node (lf 1433745) (lf 3557187621) (lf 7382818854) (lf 136350985551916)) (node (lf 119309428007063) (lf 5704884293) (lf 17114587327) (lf 123159530176596)) (node (lf 123705863954589) (lf 909391) (lf 3178821) (lf 123705863954589)) (node (lf 8560081976655523119240) (lf 6376087579) (lf 15436144742) (lf 8560081976655523119240))) (node (node (lf 14026940557) (lf 136901614280873) (lf 1941739) (lf 12482797626)) (node (lf 119857371906203) (lf 44535120453701) (lf 3219847) (lf 16644964472)) (node (lf 1351843) (lf 5839151123) (lf 3342673) (lf 1351843)) (node (lf 3288703019) (lf 14832853149) (lf 117657945423896) (lf 3288703019))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 121510330736797) (lf 139648178307096)) (node (lf 3025491222364862709779) (lf 1116998273120665752) (lf 7315742765) (lf 123157785346106)) (node (lf 6241361941) (lf 43985364631560) (lf 3293443) (lf 6241361941)) (node (lf 24741763391523) (lf 50583239802948) (lf 3342685) (lf 24741763391523))) (node (node (lf 1368199) (lf 1450033) (lf 140202699612375) (lf 94569274638376)) (node (lf 83417800140907063963435012) (lf 1423172670513905692) (lf 140203907735783) (lf 13422362691)) (node (lf 10805829783) (lf 1695949) (lf 3227927) (lf 10805829783)) (node (lf 99517145063587) (lf 999917878962077846) (lf 3219847) (lf 99517145063587))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 1925283) (lf 102266124582956)) (node (lf 86871620378758) (lf 12953526433) (lf 8523833403) (lf 14362001487)) (node (lf 53328528777241) (lf 14832771277) (lf 3309867) (lf 53328528777241)) (node (lf 1384489) (lf 123709622395033) (lf 1105987) (lf 1384489))) (node (node (lf 1695919) (lf 12349513892) (lf 136904835915945) (lf 109963242962996)) (node (lf 7969714099905612644488) (lf 13691846853) (lf 2089153) (lf 123159664394326)) (node (lf 123705863938193) (lf 1712209) (lf 3260743) (lf 123705863938193)) (node (lf 58827831877675) (lf 1810525) (lf 17046757502) (lf 58827831877675)))) (node (node (node (lf 2483101701) (lf 1062946280693907596) (lf 1826911) (lf 102265050841116)) (node (lf 46730922074131) (lf 12752216218) (lf 15906726061) (lf 139650460008506)) (node (lf 121506572181645) (lf 128107668906181) (lf 3211529) (lf 121506572181645)) (node (lf 3557072931) (lf 120960776315076) (lf 3277151) (lf 3557072931))) (node (node (lf 40133852209157) (lf 35737416605737) (lf 1843297) (lf 11274838056)) (node (lf 117110136348821) (lf 106115691405487) (lf 16175177937) (lf 15435874371)) (node (lf 14966579355) (lf 1925327) (lf 3195163) (lf 14966579355)) (node (lf 98967322140834) (lf 122060220711062) (lf 10469212167) (lf 98967322140834))) (node (node (lf 253969) (lf 3557187603) (lf 7248314404) (lf 11543371820)) (node (lf 13745439023113) (lf 680003) (lf 2089087) (lf 15435874383)) (node (lf 35736342700049) (lf 13758931085) (lf 3178813) (lf 35736342700049)) (node (lf 26391030841380) (lf 9150593986187708924056) (lf 1695879) (lf 26391030841380))) (node (node (lf 3288473609) (lf 409638) (lf 1117024664621465800) (lf 117659824472116)) (node (lf 7969822190145161560200) (lf 98531217785703672605851654) (lf 1974497) (lf 139652339056726)) (node (lf 8265006124671624741008) (lf 12396576851988690042896) (lf 3244363) (lf 8265006124671624741008)) (node (lf 102815948431523) (lf 53332555767837) (lf 98966247473176) (lf 102815948431523)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 53332690001951) (lf 13892812828)) (node (lf 29139004497941) (lf 4362559517) (lf 1080994218401956012) (lf 13893107776)) (node (lf 990878240020267148) (lf 8560262138234951729288) (lf 3211535) (lf 990878240020267148)) (node (lf 29139809902597) (lf 120960574849172) (lf 3309933) (lf 29139809902597))) (node (node (lf 40134926016521) (lf 11215841098488869093392) (lf 53332622934096) (lf 116559507521576)) (node (lf 1677910035) (lf 1144019871287689390) (lf 1007667) (lf 116561655005256)) (node (lf 1318945) (lf 5436448837) (lf 3277089) (lf 1318945)) (node (lf 3154452519) (lf 119311441764505) (lf 11543085063) (lf 3154452519))) (node (node (lf 9961593105864873607174) (lf 3959840803) (lf 1892455) (lf 123156845821996)) (node (lf 13745371906056) (lf 5704851525) (lf 8523825246) (lf 17046683727)) (node (lf 87045020344130017658339344) (lf 663631) (lf 3309885) (lf 87045020344130017658339344)) (node (lf 128105521160357) (lf 8255152219) (lf 14362402902) (lf 128105521160357))) (node (node (lf 5436219409) (lf 106115288703145) (lf 7449960491) (lf 136351522422836)) (node (lf 120407194837147) (lf 1035941177416278150) (lf 3162371) (lf 139653010145376)) (node (lf 2886000675) (lf 6107603027) (lf 3178833) (lf 2886000675)) (node (lf 1053937981860438178) (lf 123709890978005) (lf 109961363914776) (lf 1053937981860438178)))) (node (node (node (lf 319495) (lf 11745452199) (lf 69825364418591) (lf 126454307012636)) (node (lf 46732801155093) (lf 4362510381) (lf 69826438324271) (lf 126456722931776)) (node (lf 2080595991) (lf 876621) (lf 3326223) (lf 2080595991)) (node (lf 3020201989) (lf 51682885648406) (lf 3309935) (lf 3020201989))) (node (node (lf 79791760605864921497911300) (lf 106114751766697) (lf 15101272225) (lf 16107503656)) (node (lf 2080563219) (lf 4362477601) (lf 16711884985) (lf 136352864600136)) (node (lf 53328528793625) (lf 7315497029) (lf 3211559) (lf 53328528793625)) (node (lf 6912532515) (lf 123709622493385) (lf 12482723847) (lf 6912532515))) (node (node (lf 1302663) (lf 3557072917) (lf 6912786470) (lf 139649520484396)) (node (lf 119307280490633) (lf 46734412128261) (lf 140203706269886) (lf 126458065109076)) (node (lf 106113677910169) (lf 1712335) (lf 3195205) (lf 106113677910169)) (node (lf 8560118009301034123400) (lf 14967087323) (lf 1966087) (lf 8560118009301034123400))) (node (node (lf 1543675923) (lf 136901614280857) (lf 15906726059) (lf 109963645616186)) (node (lf 119859250970779) (lf 40136939708425) (lf 3227907) (lf 17047617662)) (node (lf 11476983971) (lf 1744981) (lf 3178845) (lf 11476983971)) (node (lf 3020251173) (lf 123709890928845) (lf 123155503644696) (lf 3020251173))))))
set_option maxRecDepth 524288 in
private def p2294906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6540ea412b8256032238ec6ad0d96176438e459d838a164a127c5810b3a1c7211fc23f05020b22126c24d049e1402212c34f072d0d461a8834d072d03ee07d83f7084920c61f082908fc3092413847ab83de1cfa2edc5db00151e262d6800a8ba7174c00545cf8bae002a2d8c5b1001516a62f3800a8b4f16d400545a58b96002a2d1c5cf066516762e6800a8b23006400545898052002a2c0c5c7001505fe013817e85f30d8417c42f586c20bd217bc36105ed156e2e7800a85e30d6417842ef86b20bba176c35905d90bc616682f085df0b3417742ed859a0bb22acc55b0ab115362ad854c8a87156c2a1453d8ab614f2295c55b0a55144e2ad8512864b164419240578b22015a003c591000d140e2ce85028a73168c29c45278b46149a2b2c5a30ac915ce2d3878889f7169c27d455f8b4e16022a8c5a70abd14b62d385508a43169c29045158b4a145228ec5a50a5914662d28588899716a426543258ae60c9202bc51d00ad145628a80568a0f146402b40078a0e001a281c503000d15b600e87e086cb0d742b6422386ca088a390c01b0e41129624787aa8947094413841c3803e070a211c35d09490dbe1ab836e88430d74251437386b6108a1b8c35b08410b8e16582e2807f006c01f403d803600f201dc01b00750bc601082f085df008417742ed80420bb2062c01d01890d7e1af8370843f0d7c1b940c9804a0322063c025018d05fe10f817e88570d8c215442d86c610b2085c10b0f3d1e661b187988e53009439447f786ea1fda18bc2f3062d20be294851b8a36015a387c1b70e1d20b61bc84ba89f713ec003482b81660eaa414c0890ec513fe0d882b9849209ba15bc0f1000e13fc29840638572018c15b456d864a128c2b685a70b31209e20783a48b831a042e0474b8e960832412c1850419208e04f87da904303f4147481f890a0614226481d883e106c39a470f8e1e015a40dc383070d14d629a8056903310dc17e839c902f175c20783a682af015c0ab85358a2a169429a43ad85e60eb228dc59d0a3520561cd845e9027027c3ef4811893211821a9c11106a60132407c0890fbd203612487a8901700ac18c4809833209821c1c38308a1201e2ee800a86970f7c1d2434786960d1c189480581461f3211ec245047904d60598134900706742264801896a0e1a3ffc0b3075117062e080688ffb02cc3fdc40f07511fe616b845086f70dec208839c89ef169427b80068ac3168c2b045118b4614423fbc0bd073d15d62ba83248feb092413947f387661dca3f8c3b307251fbe1fc83e4860f0db418347ed890212ca186c3a9061a0eba3f5c08901b51fa604f80da8fcf0b5c1c547e5879211b418bc045062d1f8e25a83888fc302ec05b871c8fbf06643b147dd85ae112a3edc26109720e223ecc40f075d1f5e0da845e8fab02f413847d385d6117a28bc51700ad1f4605782688f9f0e5c16883048f6312543d847cd86ea0e223e5c0990f6d1f2627586f68adf15bc19247c786ea0e1a3e2c2d708a91f0e0d881ce8f83054c06a47bf81461ef61f787b88f770b5c3ac47b985ae0e323dbc1470f6b00e406d4571813e0e2a282c3250a0a15c23d9c0b30ecd1ec602482128f5f06dc13747ad8376117a3d5c1f304211ea60dd826e8f4f007400f82728f4b06ec0e747a3837607423d0c3f9072d1e7e1f080fc8ad716c427cc445001512a6248833288f713e42b58324844b09c413780c1038206fc38e422388f612a4112822305191e76037806d05811e6e239844a8f3304bc1f1842a8f2f0dd41cf4795860a01c41814793896e135a3c8c6e109de1b723bec3c70ef91e3e0f7828c8f1b1214266478b85e60eba3c4c56d06491e1e05787728e8b17143a2478588d21a7a3c1c27b04d10ace15982b500d11e060f782908eff02ac3b9477d82ca039a3afc2bb051d0abe157875e8edf105426b4129851e0a44094876e8ef709ec3bcc0a904d11dde2e987448e2311b4388477583de08323b9c40907251dc622383328edf0884034476d835209b23b5c1a904cd159e2ce85668ed3003c00884508ecf0bcc1d547658b8a1d2a3b1c24904c11d86105820d06aa012a3afc2b100d108f611e80688ebb069c13347458e261d123adc46d09811d661ba838a8eaf1494297c5a70a5d1d562f0800a8ea7171438945e38bc6002a3a8c751047e090c35047518c92091c32d474f8b7a002a3a6c5b900151d2e0d2800a8e930fbc1c645458b4e1512212c42507c91d1e140823f03b11d1613d82668e8709ec14086628e83174c36280688e7f1714005473d8b82002a39dc4e50d391ce61a582e68e6f002c0be82668e6b015c19285170b4e15b2399c2d107291cc620083928e5f02b4134472d87820e4a395c3ef029a10e2394c12b018d1c9e07c83e48e4b105421c472388121332390c057007e14542d2850c8a3f02bc136450b8ad2071602b850b0a3d05fe0bf81c4841f084c107817b03f11c7e0ca844c8e3b001c02b84fb0b4e145a280c00709ff140427f471b875e02cc1384719811209b238bc2dd0e2b001c19284ff0b4615ba284c0070a1614222a4c057046e14542d2854882cf06ac133415d82ce05740344713834e002a388c27d09811c3e28b84fd89fa13ec0d980068e1b06ec22e470b87fa102c19947098186105c383c39f097209c2382c3f108791c0e1f584110871) (ReplayFast.packedGroup 6 0x254e05987e0905720ac3f040c78756031c1d24951892a13324a7c1b104dd031e09880c6929b09243ea4945898625124a5c375073925263c9826e928f0f9c3c64945898a1cd24a1c5170a5a0aaa4a0c7ff04e124fe1fc8392927b02f43ea84b9073d24ee25c88f49273155c15447a5845e1e9249bc48f066511f623e8496926b054c3da4933828e0352498c2eb0f591ce639c8392925f0ed41d2492d84fa059a495c37506f2117c494c4fb0ac60bb2493c1a104c1249617689238aca15ba490c19908a1247e0558392923b0b9c1c74095805a025406d491b896e135248cc4870e3d245e129825509f524560d485d2922702640a287b4922306a439f490f86f20e2a486c11b024610e22a2c5450b321082485c2630425242610e8219039d241e10c83648f5f09443d749058e761142481c2e103361142480c2510f5123fe192859691fb127c26a48fb8eda174a47cc35706b610da067c0cf03a123de16782cb070d223644388090e69015602a862b0c7e13c43168295111a189a44dc79d113523d6137883904e123ce0a7850691e31594477c2ed08bd06e60dc845c91cf02ec251405580aa239a476c40f09ad239e34184cd11ce194c14a88eb8d3223a627886e091cf124c37046c58d8a0cca472c4e30dc1238e11881d491c3222424886a0828700cc0a180da91bf124c24a88d98da60cca02ac05511b1237626684850332113246dc14501a9236634584cd090a124c38f864691ab00cc44d405580aa23542f988d789e2180a46ac603052a22342f648d387a60e2429fc7590a7d234630384e30c05233e23b820984a20a2a06bc1cf001e074a02ac0d704120152466c76d0ea9232e0ea80d3058123260b8873e918f094425d48c18432135245ac03903a122ce1f48438913b007400d80d8907f197c40fc76d0b511cee0c2826c84130224266881f04d9015606b820900aa00cc436883f0e76226e0a780da80ab01542bd483f89ce13cc37b473b8e761a922bdc2570dfe13bc37b425789ca07a627186f281730ce419b838c816b054c10d4055911e202444380b900aa04fc3da80d501b6048c05a811f005a10ec21c83ed06de15ec2bc85010ae6095c26481e90515155e0038556817322f40a980b90aff08b416040b982a6086c06d802d0f6a1f0444380b884370d5c1ad843a8173054c44788090a2a145c28d85070aee163c10d8759017213242b9421b897220fa05cc88f10121d641b7843b06e612ec05c82570a01082626384d3110e22cc404820909ae1354455829707a6086c1a084a1093e15fc1b8858b0a5e15cc3ac84b906f222d23acc389067a0e2a2bfc80906ea1d641c4833d0a7f14142c283f286830f4c28a851b0afe163c1b883750eb20e2419e83f2843722ac40484c709a6054c10d4209841200cc06d807310da22cc44381d504a20d0228ec4fb0a7d0d0640484c71136162c460420984120b7e156869d09de1a82156c4f309e21bca104c809098e134c104821b81b600b44214209911e20244598887098e134c12d8147113a135c26a84330942086c24f8219071a0e2425c837910ba03c429885330a3a14142a782df06820cfc1568501030e082244ec8091166221c26384d30a2e227445984c709a6221c28b852f028e223c25d837901e2131c26988c58f522172461c1050711230626387d509ae0f4c1b84809859e0b2c1c540d781ae202404f88c09013202414988c18cf2138c33a48bf8d9613bc36848099012229245ec8b111771a9427186a09163139c457c4f10dfd229633c84e70cc5035e26384d301ae027c04e8665108622ac45740d7898e221c45988b1006621b406b80db029e02dc26b83d3114a198c2798670914b092c13088a50312065c3ea88b989f622de2c58370916322cc44384c709a622c414b84d704a2128c3d4826f07a602dc0db85170a5e22d6078885c9167131c08e88a701a922c640488af8cc622b62788674915708d40a782c0915304f409180d487a70ddc1e9838884b30964416408187ba0202453c4c70246135a08ec11d09ad020604082b689a70d741ad84d2914b0b3c25d48a3898e228620c84d6913f0e0c25d489d8972095c12c838b05c213ea44dc18b033620b427d48998c6a0cca44bc4e90c7d22563b685a691270724228489186de10ea447c37707d20e22446c4930999222e01580da91131a5c1994887803a006c06b483d907a035223dc36f08f615da442c6451107121438f48818cd60cca43fc153028a187243ec09907de0e2243dc4c70edd21e63c6844c90ef0fa41f6857490eb0db41b4886e90e7141c2b282ee90e306643fc480984a22022099c12d02660f92437c41308321cd2436c03302a2036a435c03903a921a606d80d5006615b2433c02d03a1021e1bc80b7010d12a632884a90cb521961bc838890c713b4430c4e90d41213e016884e90bf0a4c42c485d898e1354145821b08ee216e02b859f08410b4e169830890b313a434548578c0211143c448558ed61d52429c76b0bb521463b585d2909f027406d484d800e151c0f5484b830a099a3abc08101e21d5c0624849845e211e0a982c0908b0bdc22285888e33061438c484384a220fc25148418ed6178a41fc83904dd20f63fe8438907306dc41c483b89da13ac34e4839836615b23d2c1950f4920de0d9818703a1142e1ac850b05e120d6242844c9067)) (q (ReplayFast.packedGroup 6 0xa8430e829f142e195a520c43906720fa42b9494b882a252a439c35910e528fe5198652947b0b344d186aa924710543b789a30f8e10dc26184c505de0cdc4914a3b942a28ba51cc667029a19e433486650b760fbc4d48439083215fc1f787bd103602440508a37831614022bfc57f0a0d28561fc8a14946b0f9c5174a338092174a216c637076e102421684cd09ea1234248889901f21fba518c409145f1334516c49309e92826504874e90370b5c40d87b894570b641c34a29828210e2397c72f0dc521464288652944f0a843124a2585421862511c2a1053e182a510c4e90ce9287e14f8626943b1b6432a4a1b834e178a257c4af099928661498684942f01242ed4a15880a110c19946d98092173a0b4c65d0db2188a0afc16902be01a2509c3b70efd2586204896088cf119c23682f6902306c4174881094231a7c222873e941f01243c44a05892a102c266460f940a0a84149860e941b12540fb4a0b8092201a504c2930e79281e34c82930d05281633d829b0c21280e150829f0526188c32e86d90d192806202833293ff1c9c46f49fd85ca0cca4fdc3fd0999273e1d989ce93f310141fc89b291c31a8424688e093ef102443c49f58dba100c30c49f3811203524f4c9e90d191f2627087c893e30ff419949ef880a22224f6c19d0332189a2c9c59306e527ae02485a68e1701242d4406580ca1c2a11ec0650479012603280488667019419942b380ca0aca094c06502510abe03282ae80d30194034415d80ca05724dcc0650092002a1f0c4431371044603280490e7d03fe088811907c203fa4f4c0650c4a01242d449e7881214ec0f9860a8f83027c3e049e587f2101436a49e3888a174a4f0c2930d19277e149862a936f0a8430448c3869a133236cc0650092178a369c4450ea91b3617483048d9311142ed46818542186a335c2a10c3d18d627486208c2f1b8c2048622867310e419c843a8ab711cc226453b88120fe42028616874b119c23284f486c70ef41d2423f82c608fa046c08d01361422197c0070a76068a196c2eb07390c9e168845483f309e43974107820e040c21c417b8206230a085c4150e55019e054826c80cb019427786d280cb1b4c1b1817b064e19ac19782bd00ce019426782bb03f21b342668065065a0a3c0858634865b1a04128887b06590d860d5820c865f138c36c432d86c21b22193c327065a0cbc1b186d302f60af4033806509c60aec14989b70f1e156a328c38508a105ee1b186d3057a07e4196806700ca0cbc1938651053e19ac14a89b7099a138c15d806700ca0cbc146828f03ee042c0bd826c8c6b18d4136471b82aa0712187c39707260c3c1734697837609d21b1c69709e21b4a1b0c36106c61c6a31ac1a90ab507e60fc832d11be121438f865083f307e419688de83f318d432886d303f2277c34089e1052a1a5a4f0c681053219ac4eb855a93bf13c4146806700ca138c15d49dd899e0aea0fcc067065e07e44edc18303ed07e64ed81f884e7095405b827293b707bc2ad41f980ce0cbc0c181f893b3094413749d784ee1d724eac3fd0e4d274e13e875c92a712dc13747fd8aa60aaa3c0c7fd09ad1dc64a980e4809305f43c081ef00921dc410849d180fe1c3a4a6c63f033219d249bc94d0ce901263c080488ee3125449b404980921dc24e7c2e5080e0e3a4e6c3bd07920bd208bc113022e01e4026478181f21e024e5c09f0711249604788649217249422d41098212242a4e4c0f90229271e13c8268938b015c2cf49c381f20a3a4e0c47f051926fe05783968a6b14d40ac49a58f261ea23afc71908a110a607c842708521d7a4b6c03312d9234e40488d292570b3c4954925859a2492043c08f010d0d061ad834091a70d6c4694969803625a249dc2cb134921d61ad88748e1f007c387481d859e24ea2c8c35b1039093e2c8824e90df0d6c437492586b6249227bc2cb09ed021e12a80868a17008428544a991be12a24dec0af0ba526ee054878891bf123c46f49b98ca20cca4dbc68106651b5636a833285f300a417c42f780520bda346c8590d1925a6019802d12d126d60f98290926702f449940c980b6010406480ec93671b6419949b18eba16a2492c415082624924d7c02500520eaa4d6c3e709990bd601482f493570b9c1cb49a986da055421e49a786da10ea4d2c2d505b61c524d1c4150ede12d41ce47398e720e524d0c4a109a9267e0d38788933b1d4c133499b8eba176a4ccc1a70b9d265e1338995834e1d324c9c1a70b5126460d38754931f13a4379498d834e176a4c5c4e10dfd26262748754930f13a4370498589c2197a450c8a10a2d260e05583c30721185e30b833293030ec4200891c92ff11a4179846091db12d447683e492fb002c2e78589004a0eba1f5c3eb082610e24bdc2d112f31334242844a92af255c1c747338206041c21e455d8e66114227bc4f70aba0b8a093c0ef024e03aa22ec219042e11724bbc19908a925d62058491099925ce1d983a486a70d4c089497180e201b421d496f896e1f524b6c15101b125ae1d481bb016609d24b4c9170a2d0e8625c83a092cf0ed40634965811e027427d408b811614024b1c3370e692586055839092bf119c26042ff83761e8c17f845e92bb093425d495b85a20e5a4acc46708c11d6e1dc875a88eb11d425d495785a2112a4aac4ad0999) (ReplayFast.packedGroup 6 0x224070876b0f7a174a52dca5b1109297e00e801f04e9296e0a682c1045a08d410d826d145e06141f3843d0872296c47b86a894b710641b48875128a156c26a4a51829a086c32985b70c961cac20c89150a162ab2522c3bb0c2a22140658a450c16185430c86130b5e096c5524a4595721862442c88507320f2c17d8ac514bd221634083bb02b619b451c860c82b70a8452840dd82b61a7406e83c5081217243e88671053e28bc32b442d836e216c0aa8a5c82b7037405583b7078a0dfc20485c90fa2221452d842d02b603d4089488581ba0f142048a45145e22142664a45945e13344f688348b93102405583c301c6133408c8355135503762e480dd0ef219c44efc69d05260a7c52245c98b92225c2e480dd07921de44c38a2110e213a435e45c981ba1de42e4862d0c522b3c4ef4ad18c6e0bec1dd86391546248a567c6290c5a27ae4f58a1e9597066432887de80eb10e403a84368b9303743bc85c8957f02cc38345c98b92198c34c880d13f60bec1dd8abf0d3527ee34c88710d2517264fd84570b920bec1dd8acb0cda1aa436186db082a135c26184c505721c2452c81b7159b055442d4acb87761aae17d84570196248c33786c70baa1aac15fc2b9036e06cc15f45c98b9219b414f8a3f140d0afe0cc87df1566024c0528235057e13ec38788b3114210642618a588b93032c56586670b921a9c35a829f0fc20ae432681990fbe28bc5598093014a0f9c11a890d0e1d2b2e4fd810113e3032c4f885bb0cca2ae43228aa5946a1ee616b881b0f720e1c0c5819b06f2148e2818523014d27c614f8aa509ea25d4221849313e21332552c9ed154927ee4fd82fb07762a8456287990dbd2b260aa81c5128a21dc21b8ac7866e0e1a562c79912452a8655086e893f7032c1e5839913f62a4654c86de93f70f2c1cc80cb0d772a6433988710d750a164d4890d0a2e141c55585270002031206ec4bf01c2037414289fb15212b0e1368185157527ee1dd89fb0dcd2b0616e87c708ab0d0c22a4abb84de2aec3c949fb8c76205437889fb09e9293607c8a4c957709bc0e784b7089a114411a822d09aa11cc16e859093f709b44ba818508861134199848513f520560dd89a5102a1a5a548c6b9153a1b7248ac1bb0f52269434b870d04a6095409184a1018a14942948a9109f5037625f828501ba115c48a862d0d322aec1e5869b05f62afe4a582ef0aca166c55f4a8380e62a0a55fc4150ede1e4c26c84c304de06dc2104abb81c20eec349869915721924488826c953f0654228491581ba115c48a8637153e0e6449182fb07952a7e48a8639077618c414280e1153d245648a839907962aec06e4abd84de09c4060870e8d9f1b3c1c44abb88ae0bec491841509ae12dc25a826f073a136437081b105d21264231846092470e6451e894b0ede0d6417784c3098a248c2b183ed0ae52ae60ca87f8922b037448a8284956f1db42e74ab5922e09ba42dc4d70f26136426187a706ba216a48ac0e1019624541e586db05f609b42ea86c7030a2acc11786550352173a559c2c1039e07540a08155036e141c28889030079245607083bb12292ac602485a4955f0b5c1818305086a10c416081cd10352ab632689d1154a0c0c1828435039a0b0248ac26d155e24545564aaf84da2ab40d485a5030a1fe2556c44503592aae47b84fb122e0de4138807f07112a9622889d185ae1932367c8f90f2610e41378271028205544e840dd81ba0e6420a83cb05f62a9435786cf0c7a1b7c26b8923155312dc26184c507da13641378aa7836e0d92552c0dd0f322a8e20a86371537135c25b826f1296299e22c84d88f3310544d240dd81ba038c0708a9b0dd21b7c1dd82f70d760b5c533838707ce1e640894a9b95362a8434983bb0d352a860658aa107762a6431c4aa1953218c254dc28501c22a6c54e869895372a6c54fc637153b0b5c4824a9b81962a660dd87a90d2e1c3422f82550f2600741ae84a1059a106406285250a52245c548c51b046a035a389c29f05421894135c65f05261c2c34740eb81d6011454840eb815a03ac13580250e2526660548998952f119c2604a95804603aa549c8530cad2a460568738951f0fe4202844311012a361508620951728cc51249ef87f227ba543ca870ce520661ba88190f8d2a260808a52950f0a4c3444a0b8ce60a7c505865895030dfc2218a8107251c0e19c87030e6929961188a648f3f1e7c1c94a85854628b62668a2d0c892a0e03b843a950314ec30c4a7f887601dc16048b3882622ca53ec2e108a129ee20a872b0c4129e633a829f0cb526664cc826a94ef1b6c395861a94cf12d453349a189aa268424d886e8cd719ac3394a75898e135a539c2970d1929c63bc861c94df176c3b58a6d8546195a535c269015a174c30c876b0546194a534c61b0b9e0a8c3b5865494cf1f6426b407580ea055a532c97103a914d64a284ba80db01b429a4a63881626ca530c9b70c51297e512866c8d031a043374a5d86b20b0419c8a59045a0bac1b24a5b8c5621ec31c4a5985820ce421d823508f5295e14f865494ab0a7c3294a53852e183c33047998f320eba528c60d0c3221c430a4a239446293e32282a30c1929361fe811294970a5c39e480587de20124d3c14b134d29262048113099a03e44704a479476195a522c657142e1a1a521c2930d0e))) (q (q (ReplayFast.packedGroup 6 0x56c1318049131119ae15c894b10221362131c29f09d2196a0e5c0a90e31056e06e815b0c5a098c34c81010b861a4434a866b081e105434d896b0d3e0eb40e5466b87de135c3c98439086e12d426184c504de052c09d8387036e258a131c15b0c5a0374131463d8492066444f87de84c71a64065863d081e105434d896b0d3e0eb4349887104c518f634c85c30d221a5426b8793098609bc1388903036e06cc31e80c10186142443b80748c7b1a643c982710166269434f869b0ece27ec34982638cc62ae416b84350c91056e0ad814d04c618cc2d9863707de0b04395843d054618c620c842d0bab085c10c891b04dd10b603b8548857f06a43ba4263885a03740ad814d0202032c15f85d507322a4415182970582194c34182270dc21abc535849304c61dd42e945d58d861aa42e8814d0db6105452d85d4857f056c0a680cb07de297c0a482c10e56086c21e822d083210540e28a990afa142c55782be885b03740ad80cb085a0a84336442d82020a84395840f082a1a0454c866b075a28e215fc36f05ba0cec225415b857e1864304815b0c361054216415b81ba0afc304815b0c32032c1cc8a990c3e18c420783ad0c2a0b5c55c84350c1518c630f861309ae1e4c25a8271120602cc367876707ce18545178ab90c15056e30c860d101a1f8430f80b302b60bec3b38ac50c350afe31882bf0c6e18e420a8aa309ae18f449184b705f6206426c826f05ea0f9c24c81b1099a118425684f4857f18c415f80a90d561aa436d84150ede136426184c504da1e640c2844d08a2242419f83648d5718c415f80a9019610b4136841506b6297c0c287f9156608bc55b8654885b28f426b89a50f26136425a84c3098a09bc0db8903085a1b3a318c2bf0d5618dc2d9862f0c6602a406e871b081e09b40c288ff0c7a0eb431848ff8826114416b82dd09a213544d0849b11fe242e0aa878184660b02268c4c309a2242a38dc5b30c5e18cc26b879309b2130c262826f043a09b40c286ba8c631fe431846bb889a23fc2428489099a15d41f386c708711aae15f86ab01960e6454880a901ba1aba35bc4c70f02128a357c6c30ba209b40c286af081e0eb435b8413081e250435ac4b704a6095422684d508a211cc49d46af8d521e4c13880b3089a1d9c24286b7099a0f9c38d46ab857e037435786aa875b0bcc35d83ac8d5f0bec52f80cb07322a64054826d0d5e0d6c3d986b48d7702cc35d46b5830a2acc11786590eda201a357c2fb07322a643c984d904de09c41ae81b701661d9c35785d502822b32355ca5f0d561ad405480cb04da0614559822f0c9a1db42d246ab81522a72353ca5f13520a1428b8271122e12e451542bf8d4e0afc31786370c7218a420a8aa31246135c26184c50572206426c821d085b0fb41b242bf8d4e0afc51e86db0cda105438489a30ede1e6415c84d90986131421642bf8d4e297c51e80cb0d560afc438866f0f7210543b7879915511aae06582fb0d562b1454c86e88d4f1a9c314829313d618aa413c52501891a9e1cc80dd01962a643538a010f670bcc3d986bb84e2209c3c946a78d4e032c1cc8a9913c61b7a353c0cb07321aec4f882bf94be1a9c35a82bf0ccd28065058a8691ff113422882dd07e323fc24540e189ae136425a84c3098a128452c81411591037606e80e1078a0edc1f8863b0c3a1b9c40a869d0546195c51d86f08ebf0fe450043f181c20edc1e180dd0ebe1a5434885c30c5a184434d8693082a269c383876f0f26136438d80c304de08741f889448ebf03841e183b701ba1d7c52886330c5e16cc31c863114b710540a684d7096e09bc38482c1134e0ce410b894494a303841e283b7078603743af80cb029a296c20a84d7096a130c2628a3d14a1296e54c86e9054628ec32a4a51873a297426c475f8c12184c30d8615082a24c438489a30ede1e4c26c84c3098a10b413740e181ba038434e861d0ebe0a84338827f14dd29163b5800a8ebf038434e863b01ba187436e85d90546195c3af82fb07761b9c488c911083e1a7415186570d961ab42ec82a10ce2291451a87cc948b052404480a101221c3c5614149846a05241604911902a0dd43c9839d04de0bbc51781b30ac60f9c55580a10f991d7e34e86dd0d720a8c32b82a10ce20b5c21aca2f07ce1d7c1c640e181ba038421a862c910b099c48886488e3309fc13444358d3218441f786910d2a072c1dd869b082a0dd43e384390f260e2400a814b02762af20e5c6990c220fbc34886930e321c6c21a82d710360e1c18484b9039609ba38dc4d7134a1e4c26c8437098613141378369154d1c6634c86930e360fbc3488695087210f420c836d05ae1ef41c380910e311c6e05082d90e911c6625c870f04dd038606e80e10c1218dc1f782a115a218a431887bd0e32206a070c0dd01c20ef431a89870542288413f810b14d11b1e0a0871a81c303740708399082a0f2c17d8ac50d521b0c30c814d0bab135c26184c514b1038606e80e107961b1c2ea86db0c360bec1f7814d15421bac1608a77087a118c1138235045a08bc20c83670caa0714249857d09660dbc24c83371003200426a40e1877629140a6821b058208d41168a5f01c21a9c35b83ef0e5610f420c81c50a2e15f41b780b9014202443878ab481c3297c0658885077629140a682c1046a08b41178a5114b6) (ReplayFast.packedGroup 6 0x7ec33486650b76071c35a8535096e095426a8523029a10b229ac5210d6a09bc053814d0a4f0b042a6843c862f1054293894882c3191448586690cca16ec06e80cb02c21b3c1f6874304de09c43c2807f06f202fc1c582d10a6a19cc23483168a6b070429a478581660e6432286690cca16ec3b38673037e013c170819f08a11d0e33285bb096e1e4c4d0840f0e330eb433946cf8732191448582a30cca16ec06586b5014e095429140a784de029c13845238972094c1c4838705c2148a35ac419145110b6160843d043210b22a6c217085906f602780c5037a20ba183c2b9060e28f414f85271432195436c86808a4f159c52f84150ffe149c384894b09b205541758529843a216a11bc56710ee153436382c1150608da183c39901960c1c2688a350ace0ae43f08a5f11ee1dd448680c5009e14a40de851b0a43055416080770879134605281a10ec50c1e1cc87e10166159c15c8a5f0492044406e81c701960c1c17d829f0c961d9c32c81bf086a013c0498379017e1d6436784bb02aa134453f4435814a249a183c56705721f8414f89d10c96193421a87f903420c1a088c0dd022214843bb866c8d4f1d742e945218222037429086318e86267433145218a42044406e863107960bec293815b0cdd18c629080dd02b6159c52f852103f6044406e81c70d4e18340a683ef0e560b04318843c8d4f0eec08886670cca0e6429080cb0ff21a9c357c6af0cc11a9e16b856714be131c4ec88a309ae13540b9821d0f361a9c43a887706121e740e245218222037429083cb05f6149c3378655113e19ae13d89988a4f105454d89228a4304441dd81608a070a8c311416181ba0584527827b0eba0f862d882a30e99089613d84b90eba09a4044838907de16c20b0c399019605843bd856714be1994322866705ae1fe40c6819f009e0de403f838a82c31dec13887930826159c52f86450cce058416b8207840e112a0b0c6b50ccd029e2b380a7071212d43cc84d50a52087428d40a78ace01fc06285250a52148428d80a7043a0054400411182c2044434c829315161a0a088c16101ba08941f085c30d221a54065839907761a4c3fc82d70f7e063c0d08611086a013c25181110cf510d6049890e809f142428184fb0a520314029804f121a22842618876844b10d41e582fb04921e9c0b08a3d0ace149c3b181a10449149e2b38a3d05f609243d380a5044b149c3ff89230e120554112452784b61a0436c8a18886b0eec1cc816101ba0a8421a81a10cd60a4c293466b85721f840fd81c701961c64335809306f21f9a38cc25f101119ae2b38306886b159c15c87e105420eec1cc8249052609840528093086a149a2b3c35d06b61362293c615156219fa21ac1fb038e032c18383a385961142183ca5f060e014c02784190282243426b82c1098608dc2a68876860f031429285290a4e13ec2b381bd037e0bc4283879d060d05860b08a550d31058606e8161053e0e8c1f0c3cb0d36252c1d2c415057213641d284590f090e9620a82b909b219ac22c869e87470eec3498285833a1fe20b0c0dd01960ae41f083bb0c9a192415c83e1073206c4150860b0c9e16dc14986470fc21fe40c78161050a1964194833107fa1c9c26683a3092e0e94255846087c30f2c32a82fb082a252c5338922850b0e6432785b70c92058432c84f512ea0f820b0c1c10fba251c14240c982c203220adc27b02cd037621a815b0f6619c438c843502b61eec3788a4702b61a7421a80dd0efe2196151861c902b123419947bb82b61a7431d85d90d5a1b2c06583948f67056c2c8ca430d3910d621a815b0d3a290c338827f152609fc1518a708ad7285c30e443582b6032c36586ad0bb218ec34e86dd072a1bc406e856b0ce210d437385910cae1ecc04480a90f76244430e47b382b6037431d869d0dce16440ad86570d731db42ed45918bb21ab4117819512320a8c1608abb1582075430e8137036e00ac3ce80a901ce164455f44358f661ae416b8435153e195a2b5c15b0c761b740cc87630146277c30e4395902a24520adc15b10ca15ac1ca87190cc50e562b5862d101e15ac31680dd02b60e54168892090cb056c2b580dd11c2219433148e182b623842b589058e7e1844152860f0c9228bc0f783f901f923860ad80dd0efd18a620488e1099915ae2b5815b0c5203743bf871914c1227e151861a81fb0a3407e82908ad718a40ad856b0e3302b438c456b8c52288406e815b101a0a843bf856b0c3d1ffe20a84d7096e12d426184c504de1c241ce84d90876087422c836b88420d942d0836b03891aae0e486b48c53056c3ff80dd0d56219431446ab82b61ffc06e80cb0d56227c4328673151e2a1244fc77f0c1a187c0568a8090cb02b442ac39510330b44482481186760fc23ffc15b0ffe287c51889b68fff056c14f80cb0d561ffc150860b0c3e28bc221853a8fff03740ad896114620b444f684508d57205454c415b8d56218c0ad47378b8a1cda3ccc37506f203123bac09310c91b3e12484bb057207044a246ab82b61aac15084e90cea0a8c13f812d90aa196a07ec12d01f91aae355863502b51b0e14f8a3e8d571aac361815a8d571aac0ad86cf10bd1c6e32d86db80921d52367c29f082a287406e840f0ffe1f82355c15b0d5629d442c46ab82b61aac361c1cb14411abe024874e8d57)) (q (ReplayFast.packedGroup 6 0x17cc144818f0342067415485530a0202dc3f04363800217cc34e809f0d4206142e1869107120e34492825d096a005c26b8419033218b401f81470c220eac33d82990c921d44249820d03c2063c14585010a620d8a01fc38d087a036c03880b906020dbc01f85130af90eae14480170b861a44080818f033a24e21d2c55305510c1e00e80010be60c1c34c434587da0d121b6c49f0add00b601680da803b0074512801d140e0db400e8a3286db007452a436386ee0de407841bd891e07cc106401d803a06f414f865705420a4c2b5885886330ff44e4426387de18d20dec01d054218d400e81bd04c6027c0a9879d01b5098e149885904c613a436886b10bbe027c18c888f031e06843f080b70ada140428482f90ade21dc1a2c2dd07190c663ed826107ce1e4c266840f13fd06f600e80010526216415085e9053e06f2183c09f0ec50be626188fc850b10b426a401d803a1b7414f8657146a0a12167c4b50986234a142c0010bfe027c2ec86ad124a208c4e587cd071a12d41bb801705721f8405d84d702e622e20deca0f0bd9007614f8001050600741f381bd145e194a0dec29f05721f842b381bd02a61fa404f82c10f3a1d8c10b800f02e615b20dec00107ce01fe51785ec803b01fc14f80010506007435a82b90fc2148414281530bf61dd418b81bc850b1ad447c8526837b092447c8435037901fe000807f05721f842b38283159617ec42387df046a026c41c407f8d6a23e414182b90fc214843ef807f0e1e026c05285fa85070b3c16586a90ae217d20e5c33d08a905861f388dc803b00742e887c10b550446262841309ad000600086a5022219e40b0827f039618942d4876b04d70a8c32f41618002044433c8161046f09ec4d841618002044433c864302c202b435282370c4a0a8c41f4237815a10243e884f50b9224fc2668975043f12344d9416180021a9437b86e5022219e437f81610c4a0534151865f09260b0435286250546197c14b868f044e0afc2d4416180021a9437b81110cf2032c08080a902c2207c36b85e50cbe08bc0ca8ab282c3000408886b30bca032c3dc83e7145e133432f8485032a1f1201bc0370e1d044600086a505421894352829f04d5032624888148003000406e80c901d719c413d899a81931644000c0dd01921d14064866301922184064800101ba087c088893f01d618a40b0421f81562412088c11100020f0c06486930d3610542e186910d2a087c09b833908760db420a82b90fc21dbc26c80c3044b08744a2421f8192044434d8001082a170c348869505721f8443d876f09b2030c33d84b50986131410e8a49073a184417589a70e060dac082843681d7133431484f5092203aa088c00101ba0edc10f82830221087e0648001076e1dfc4824161880a03aa098c48f03e612941068241009503ae4448611054a183c32487ab091e13d412187650419032600080dd019204c41e2828309d203ac33a413181ba00040648131044a16f43bf860d14a60a8c3228a8507f21014440848f03e613d4121874a8263058408080dd00020dfc06483b70262087c0a685bb0cca19a43ff416181ba000406481610c1a0896056878282c30374000816101561e0a0b0c001015603741bf80c9076e04c427a840902c1087e13d8a6a82c316ec33286690ffe21ec09b8661099a25d42468a4d110104c6337827b0cd629aa064c001019213a41e282a10efe1882088ca970eb624bc1d5813108560ca41fc891c8193032400080dd05420a7c3bf860b0c1e28bc4f3853b091e13d4121820d034a16c2064c001076e096c14f80c9082a09243d38a3d0572159c3ff8709134613640aa84590a5103263408a310ca9000606489870001032606488610001032600080dd0192274c2c4877b0b621cac207841506c6173a064c00101920a8451040c981ba000408884e90cea0004274823702c2032442f416194f6186a064c0dd00020a0c274895f05f20584022846d0fca0c641a280c9043d058614f82f5057206c414281610092169420a894b09b20bac24c8224850b13a4375423781ba000414184c108ce20aa088ca2110be044414f823709d229ea11bc9cd079205840248415139a0ae44a584d90362126422c822592b2201a0b0c64d09fe10544a584d905d612644ac865882230ef430d86d914ad000606e80010d321ddc027c66d05261a0c15086c30c31000606e80010c620004088804e80eb1e34229404f8b861a4434a80dd038e032c15c87e1009e1054402894b0ede030c26c83a508b2130c10e869300ea21dc2a187f902e6070a027c7e101660ae42e186910d2a032c34d8161044a08dc1f780a30eea1d8c3a48017009d08de12485c30d221a5421a804f06f21dd425d84c709860aa42ac8876844b05cc0df87f90d3e1d9c34941618d361f8405982b90492170c348869501960a14349819d086a1d8c049804f037e1d9c34f40018002037412d81c70196058400283ef014f09ec3ae877b0b6100162b38a5f000a1ad429080a7054614d20b0c77b0449001618b82cb0f8d000608880dd038e032c1838665062e19bc0b081fb0a460fbc306800104a21aba000c66f0cd219942dd826f04e202cc2a688770a5614f436780c50f320014000807f03460e2c16b8667046e103c47f8718846f136410e82368d9f014c20c82368a9b130c3fd84d68a47) (ReplayFast.packedGroup 6 0x180a1f2c1950bd90f260a9818504da022406d81cd108d0ef6425838b899e0af41bf802c86b706a42d3432182ce265a17cc71b0c410b3e11a8285845a01520b0c4d706b61ad4142402d805a263c03a40e1836e25a203ac02d01c201d4536810b828a026406a80db0bb21b2c51783e707121f8c3e684b906ee02ec26b826f0f3a13541b8821d0b3901d601680e10002176435686cb0216058403a8233029e04f417c8225844a135426b8341043a127c13784b911a5089625b84b5059e09bc3ac822509b10be604e808f019a09c413a84b704a6135410e871c8467176435686cb058208ac11982f90112176c06d80d502e202ec2b683410022135c25a838a85f3263413640758bb21ab4365863b050e08bc160814f027a09a40698089059e01d426a40d389ae12d426184c503aa034c131c53f0fc5058601680e10002176408586570ad61a1c26388e70946276426a84d7043a214c14381ab0172053c066834081731764136808901b61e741a0407583aa24240698340805b01d4070810b005a0584424889680ab159c47a82f9096e2282016c07501c2042c0078001005a0f9c13180b900aa0224436889702c3274c4c440558512058402a4263801e03840858075005a0fb41f783e70172098c0e389d30b02128c05d8153113a0c04160431f842e1522180c5670a25098e144800100a9086e26683e511bd02e642c84e90e36098a016c52102a6227405c885902a60b0426384d708320d6c01681c709fd00b60a980b90602216416084c709ae10641ad84ff098e135c0a9802d04350c060448161013a216426384d70437225c1808153058210641ad822d0436145a180c4e90d61086e1ad83008173054c423831f0d6a086c05c806f01b5086e27485de8173211c18f82890172274c496874c8173054c10d843d112e08b428d8555055602e40e2857d0f960dba18fc153011209a413e86b5113a0c7c11a8896863f0224134827d0512054c10d831f112a189a18fc099045a250a180c89705f3245c47a407581c2054c160807504bb0814226407581c2054c44e8075001e09741f383ef145e182a12ec1531166159c47b825d0d6a10f429080990e9202e406d830105f101d603a84f484bb054c21c8415087a1ad447b852111660b042b3830709aa10b410c857f0aca0c7c01c825c863f159c28b88f705f20c7c19b836b05da0c82183c8f7096a2b1c20941fd8112222c0ee4075860e07f41f680e102a6071c080800f0ace0b041e480751216081411583bd0832114c1c282e10e42036a1dec431077901d60a982c10ace0f9c1f6889d038e115426b84d5083208642a4879d00ea036a233c5530a02094c25d43c981c2054c160830703fa071c080800f079208143ee44318596114a1e4c1530582159c1f683e7113a115426b84d5083210c410c85490f3a0f2406d4455882628bc32541fd81c20c1c40d8153113a071c2908153058210f435a88b30ace249447b82f9063e0cdc05c8387013a12e425a84d5043210b4283836b03fa14040bcc1bf02f10c1e0708153001e0c1c16088b308aa13041f383ed08da103c20c846712161292233c62f0b6618cc08084670a27104c27fc8c10a911306459862f0b6618cc35a843d0a420d8c17c445581c2054c18388b3058218bc2d98633001e11541f383ed08da103c20c84a51216119e14a822b0c56119c39a44a5945e189a236c62f0b6618cc26c84d70432130c35d4455858218bc2d98633020210e421e840f06d2115414a822b0c5621d4233c9d508e225d444c44558d6a10b426a8413898e130c26282ab0ab215d203ac38500e90f1614a868c877b086c21d84d706de130c520857885f30dbc2bc85770ae60be428a43ab845e20ca183c0e102a6086c44e8101001e0b04117822d046a0eac1f683c50826106428d81c50aaa0ef41558153113a054c10d84190a2a165418381530436106428d85331166268412c80f104a22172209c21b08760dbc2bc85770a5a145445182aa878b003c07083ab02a60b04117821b02020f142188039126a0f261c28308878b0f1426b84c705550f162ac84d7077b0f9c2618a2f0c9621da1d5c153058208d4116821b113a1ad421e85150aee206c1b78363866e0cec2274321871a1f5c4b243078642122c226425d81b603640e8809d1071042e0078675001e19c4070810b02a60974306809907de1d2406d8011007d0976007867101c2042c0a9825c856f12343f6425d856e19c433486650b761ad421c840f11fe19cc221825d0cc2131c14a828484bb27544ba88808217003c51080e1001e19c412e81530cd216ec04c83ef1226050c085872b01aa1ad4333857f0cde103c05985650f160bb43d6867284bb003c33880e102a609741f382c1045e28b212ec92502a61ad445986690b76211c290822f045a146c299855501e20aac12888c483431d744dd40e18002003c2ff80e1034217ac12e82b787ce21e212ec0890b5617d42fc8389097212d41ba84d709aa17f440d88ff093217dc300894f12fd068600085eb0bde267c00e40e1800217fc2d585f50bf21fe442b88ff01c1058613e8268803b09b42f7400f803a1a7434c8001060e0d8c1f785f3013e223c35081850b861a4412e81610c5a068433d84c70532228c26b86490ea210cc249820d01b60784007818f04b20adc14541a18d3a0fbc2e186910002)))) (q (q (q (ReplayFast.packedGroup 6 0x4e405f82c1000e07241d1410394be040c26b840f09de1ac40bd83618df21af437583c7075905ee26b8a5f0292159c1ba841f02f60b04116851712060db2028c2d709aa1e6c26b856714be0b3402887c70686112a028c5670836107c282890706ca14dc02882c0859b0e5416687ac8207052416b8103045a0d8425b889304dd0d862b384d509ae1e6c21085a1038a048c20e82710d5609d2082c60309de06fa081c2c1020604141c642f985260a8414f82f90d1506fe26782bd000200142fd40fb89a615cc45b84d6806f0eac1e2837f006e032c26782bd01f627942008617037e197424784f5054219dc14b868d108207cc143824306c106fe1e283ab01f60dfc1518616826309bc13881c1037e15b207dc3ab099e0af407d8a2f0cba114c1d58131078a00dc07d86f508261bb41d982bd099e28bc32e87870a0503ee1d580fb140619da07dc3c502620eac26683bf006e032c26782bd0f0e188c15182970cba1a34247849510821b542f1828701f606a40f7878f0576017411d8760837b06140de43c587560f2437143b983560a1a1d5c131078a0eac1dc84e9135e1c4433a8293053e1a3454689b90cb50f1627484eb006e11b44c743ab89d218fc01b845502620eac27480cb12ce0bcc17487ad0df10ef60be8806875700dc274846d006e13ac1de86c907550ef6233863a875713a401b86eb0df2057605e8696826312fc1bf815d026219dc1f284cf057a120c1d5865d08fe28ba1d5c15d08a604c60ae83ab097e04c434683bd0cba06ac14b8448877b0f14098c4bf07560ef40ae84cf057a0f8408082a30cba06ac517813113c90f861f08622875712fc1bf815d0d7e00dc3208039077a133c15e83ab0cba13fc30b8a2e89ff0af4267803702ba0ef425f86410d7e00e41d5865d14e628bc1fc89e508120c0225fc15d077a00143714483876210041c788c3130111fe150861688a70a7c33b43e582ba1bb41de86f5082a24f401b43bd82ba0ef21f0ca1b0a3d0ed61cb835105cd057601b80cb02ba0ed41f0803709d2120a1f0c3e502ba09f449689d30fa20f820aec15d057a133c229415d87ca09f449689d304d2057432989bd05461862216c47f05210f96274803707ca032c25f83b5876a26bc21643e587ca00da260c2510fa912fe0ae86e087cb13a41f244a5951a19d21f2c3e5090724dc37543e589d21af422a84eb08da18ec3738039017a036409b887f081202bc3e88119097e0f92236c4130dd5119e209863888a70574229445582ba261a229c66d09d6003a224c51f0c450c9e1cb8185064d10c61838396874302f41d0442d908a259a209c96f0edd0f96183839087430e843ea416985b60c1206ec049137900de20980dd0cee278420980dd0cee0a7c1508168806300c401b427f8da61be206ec3c907ca09fc302827b0dc60af406e84cf057a0004056873084ff09fc216442991be13321f2c41307ca0f24397441387ca133c15e84eb00010f96216860481bb133c1e080dc803f008400f845e8793057400283bd89de1bf21c5c483030611221c0c1ab04d90dae48d87d4823b046c08e84b704e1056e14b82a306d617c4315815b0c8d0486090811f0f2609c21b6c91709750c8613d832086d70af4544435b86ba0daa1abc357102104c61958130869f0084439431781521d3a183c34f05cd06860d08268860307cc07e42cf88061332131c91704e108ce0a2809901a9089645483d3111901b626184c5096a098a00dc01b00d908663f5826c84231b6c345415d89d600120acc13d11e50456165844a8217057408a40b98072074a047c0cb01610146028815880eb0cc4410401d803a00b60d58994803b0d6c3134005800a0af426780010bfe00741bf800f0ce200b40c2808f0c76219408086ad0bb21b2c1368089046604f40a78224803b0014047863b099e0af41bf800f0ce200042ff86ad0bb2195c0d5801d00ea042c2b58687098e128c4ec88e709aa135c05b8173043a0cbc05c8013029e0d020b0c2190a91023e15e84cf06fe0074047819500e9023e15e84cf0002001400e81c706fe003c338865700ff0a1c429401d931e001626782bd06fe003c000838b000a17bc2dd86650cd200740a9808e803b0af4267800106fe003c00285ef02a619942dd884f059e0b02002c0050e760e2a002c4cf057a0dfc007838b000a00740a9889d0112159c0b0880900fd05860a982030581023e160820300fe0264047809d02c20fb41c0841308ce231c155416182c20c1c21e407f82a60b0406d879d00fe0fbc1f6841309ae1064180407f8fc6058200ec38b079200161c58185099e0af41bf800f0002007415e84cf000208441b683bd0bd217d41bf800f01120c5c2fe800507ce0f942f8829500fd0f9626684f50922123419989d501f210a41478221052100161c484b900090ef615e84cf000216ac1c5818506fe003c0a683ef0546058400e80890fc50db615e84cf00020e2c0c2826d077a17a44dd836d07ca17c21b6c2bd099e00041c58185042209b41de85e91376022426388a3052a13542f68a3502e2223c2fc85f50b5614841c68389002e0de427d85010a2e0b741b643e580920f921dec0890bf217d42d58749029a0fbc0a480170d6a0e242bf8379146d08461de827d112e10c41e4838a80cb043c1fe806511be07c41084431857a133c000842d89d2) (ReplayFast.packedGroup 6 0xa8c180865880cf01b430f8321077a019a08bc0f9022d01b618584cd06720cd437883210d3e0cbc0a682a30cb228bc24a848f06660d0404480ad0c02201c06a89330f1e02cc37484dd00da04aa1a0c0fb07261e841e182e686730c8434f83350dbe001437d84e30df10cd627786f8865f0c8434f84bd006e138437d430b86421a7c344829706421a7c344861f00ce0c2c14a8658864313c437c431f884a06da18ec2170a150c4627186fa827704ec21c4007805e001a033c31100ce1802188c69f005e147c36f430b8352201a178c1b30a8a07aa167c2fb13550b3605581188507069c28f414f889a112c00b814f026107560a88033087a01dc0ea425d8376142a119c40705ca260a112c8630d45085604487df0b4d083e26384d4825f04bc14741c9801e1a920e2c71f0c5906de057811882f70ca4198849682d70e7c1ce80c3069d057e32984090202054c327864b0526191c266813d07a21c9c207843906720fd42c285050986135a09cc3c30725044e0128a9481a7065431640b182d6057c000409d86ba2714211406d875e0ecc17b402f813a01b401787130cf100be06984bd00da0274017868f057a06dc14a865f145e0f9c37b81530dae179412888e704de0b0429082170a92213c089402f813a01b40178625016201b404e86f7028a0fbc04c86b30dae036c3a4887d002212e40bd40b1813a01b401786250546197c275837f057a032c058402f80da0274385809d00da197c0db86f702a6242c160822f0456190c09c86b30dae179404485a901aa036c4478171017a02ec2b6851b0a2a0044017858f0aee0e341b983ed112106de036842f0af504e64c9826c81a701b404e870109d201b437f809d81a6027427180b58d160a5c3104047841e011c034409d836e139408080d304ae227405a82c109c61a2c358829504a2239c3ea827104de02dc10b809d0a92213c41c40d381a604e4272887e8273034c09c84e3094905ee0bd803e827313940698139097a0af406581c901f6138c04486210da21bcc1f781c483930724102c1610581072632b860b0c9e0fbc04c81c581b621f41c685210022207401f40b1816203ea069c0d3036f054c12b40d381a607140fd889d0582139427180b50cea1ac43f087e9057206dc05d879d063d071606984e314f1034e06984e30db5034e09c84bd057a032c0e2828704d2022406982c0838b0b04069808904da138c4c840d380da139406980b501b603543ce80bb017a138c32d86f3040a08ac447851b0a2a163c2bb837308760ce43ee836e813b054c160806d0a421e7454183ed07d2036c1b9809d0b1a162c280852f0ae605dc07884c9051506de124809f02f6065c3b1417b915623d20b0c20304b9053e12a832e827b237c254848d0cb504e627084e30df904ae21383a8822b09b40c2881a82271acc36b8842821700244be4105806a00bc09841038eba1d5207dc26d077209a205ac0b50d95034e2ec8153113901b6002806d028a0a8c04c823301a6071c06d889d09de1b4405d82c10f3a152407d821712a5034e00284ef0da218fc069806c81f7135408284d681a70264404814501b60a8c16081cd045a114416e80d3098613141f8844c81a7114416e88d509aa135c2ad822480db01b4081800509de1a2c14a865b01a6022446640d3800a01b4277868b098e135c26a85df085e22a44ec821d022501b6002806d09de1882036c103000a10bc15e8403099a13bc45f86b10bbe1b6c32d80d30c7e042c07a899104da02243aa806d0012135c454811507a6177c35884cf057601a44e0806b092e0d0419a80fa821713bc20184cd051e0a442168221092e07dc1aa80090215045610a8341029e1e02069c005085e08bc0ca81d50066232c160806d027a034c26a89090681044e44d834081f7135410e849f04ea02f407d410591520582081c005020a0a840814105800a0414002842f06fe032c08a809f053e0a0c44384ef0da2188432d806d080604ac46f80f9022504ae1678620822b040c002411387a2032c1bf8283013e23b42b889cb0eb20b841f9895d0b050416081829309de1a2a081c4ef0ce901460038051037d02fe19b844a80a313bc3704007837e0414003805109de02fc08186210cb61dec33a82930421040e277863e817f0a7c27786210c7e1dec33a4051800e04140df82a1054613bc31f83210ce9006e16e84890895001e0df842f0ace001c52f801b017e014426a84d9096e130c26284c704e209bc48181b302060aac0cc87df08a2024c38b41038246154c2a785010a3203041b84051837e001c217801b017e159c52f82cd00a212dc26184c5098e09bc0db836508420b742cc84510a5a066415540bf89de1ac2028c63d09ae103c24c81bf085e001c082856714be0b3402884ef0df21af433a83610c420f1c054839902ca100c2208ac3022606c4095877d06160c4423040518036040c2b38a5f059a0b5c028879b017d040e52f81b70f5e08b4484826f01ae0aac0c582550aad02fe210859b0b3216842b2852d05e20aac3ca84a3114e071200dc567032a08bc0e782c103aa06dc08e801a800f06fc0828567085e0a8c0a48a5f059a001c26a84d9096e130c262827104de240c09181b70a36015c2c7859706e22af418e848b0229001e0818a5f0292159c25b84c304e209bc48181b7036610842d0859f038a)) (q (ReplayFast.packedGroup 6 0x1184002402588860012011c45708dd006622b82f68013002400c804d0e7e00dc066401980320094013802309ca0af4030805f0bce0aec180830a8047009c01185bd00120412012c02700122824011c01900c2017c02c8023001200940148741004e01c42d683c1015a039c0b285b114960164030805f00521d0400c80710b5a0f040568023004a039c0b280750012009c2d882a30e9a26d405283f707fe168a052c05900c2017c014874100e216b4056872d003101d602f879e80e312f400c805900c2017c0148741004e01c42eb80bd0982170406582bd00c2017c00484e505760c0403a828d0b6207dc0a289f301f501c602c806100be00a43a08019076226ba013c0270b8900a61bf8009004e1cfc1858009003213942d4402789e6006600480e10ba6176c00c802900e2009c2de88050bae0eec3df85ca804f00242ed80e10ba600641f7802900e2009c04487cd0bae0eec3de85ca804f042c4e380288033042c00485b101c2174c0148071014a00642eb83bb0b96009c14088710b69009e01480a502c6009c011802501ca02243b18185020e0d040ec410780520854052c1630046002401285bd062e09e40724019805200242d881630046009412d8019030a1d8c04480e5050206ba00cc0a503f609240708071097a0e641e582fb00120af42e980290196176c21a81070b6a1f7c0cc80930032154c154887b064101be0e7806f03a100662e380190a2214040d981cf03a201bc01e4107804e008c3a340a58b720294036c08900d902962dc80e1001216c40148163057a174c06585db0046171c2e68019004a039414085b5053206443b180a5012624645608651020e1e5c21c8a650186055c3878229039d041e2e385cd082a104428284cb0c79038608582bd01c216f40388029076e175c00485db026e16c41978107082a22f209bc06100be0164055816309ce102416685e710f617043918a4d0629042e19c8028820b0a842d840e18052017c02c8023004a02b4070810504f603943bc816c820b00a40568071076e175c1e185cb0b6a24c42ee826d030a11441688a15072d03860fc8029801200a4066c3350b5100a601484b709ae0384207810a805300243c480290ba600bc2e2804d89e21782014c04d0b7a03842eb80710766033401485e10926123424885b90b460b9c0ce88290f4100a607085d70012176c0148025020a1332026c04d01c2175c02f8029004a0ebc19a842a820b0f9c3ec843881a300e43d1404d81c2175c0148025009a0f7c1d7404d81c2175c03883b30b96033400487890bb6017c02c85c70b9a034439f816f04de09c41608217016e02ec082804d126a00e4455870f04ba0054182404d8652018402f8059001216d400e81ab05460a5402685b106321702082c0090e7e1e2406682c1044e03842eb80710766172c09b80270046171c2e68105007217742da831103b904de00482190f1104c605789aa822700e443587a3063a0742068c0090f120ca407085d700e20ecc2e580cd004e008c2e385cd135602243da80db0b6a09dc2f0824703be11940828004819b00243c480710bb612f409b81470b6209c406880cd0b7a04c41e780af02260fec21881b6822712f409b80090f12176c0a985c5028e16c403883cf02a2044c2da85a30a3e06143d184430bb905460578407063d04c606685bd00121e242ed81530b8a054407085d700e2171c2e683b30ba604c42da890311e904c6013802304ee0d040ec81df08d62642066c0090f1209c40668763030a176c0a985c502a2009c01182b9049e16d409881dd0683091c2f041318b8e173449381310bba0c4623285e0849f171c2e681971071044e004837f137a09dc13440e18012176c3c484130b5202f4070811301b1038600485db0f1202f425e807107320f341a0839f082e104c2d487d504ea094c12a80e10b6a0d843b4824f0f3a0c421b0c029004e07042ee846906c21182070c5c70b9a03821b0c4a70bc10d0625c87d48227054c18840ed889a005c225407180e226bc2eb40718226002407687890bb6171c2e68019017a0d040a9870901aa036421e800d00e209d413182c1042e145a1a7c09b124d0d062e2800901da1e242ed84e70826179a089c0090bb603b43c489af0bae044c04483e70726174c01787f70b8a1054190c4e70b510c561aa85a3091e0132089c0bd01aa10cc38340ed8046009408985bd062a039c076821505020ce210ac00904290c5600483210ba6176c0148023004a04dc1a08439087a103c1b383a70bae1f1c168831505ae172a1a0c0090642174c2ed83ef0b62058c19c411380120c842e985db0046009419c827901da044c09b8163011216c41f78029004a1f3440b84388673000419ac4e30bc10c8602f80590046009419080ad0226039c13c877302d90c860048023004a16f41908001066a16c4055816301cd0cd60118025065e022408982c701cd0cbe013802300121d8c15281850e9a1f7c3a385b4864316f4004877f0b620a84188c4e70b89080e101844c8617002400385d2860301840048723051a270c4e08a0d0b45001600283350de104ee0b18281008a0eec077412b87de04ea036c19d0ec5001637c800509e21a7a033c3b70725001621780670ce60a8414f861f0cb2124c39186df000a0c42033c30b06421a7c19c806707f2101420483330c3e) (ReplayFast.packedGroup 6 0xbb40d4856281d7196c075837f005e0144271865e81d7194c32d815109c6000432f86450006195407580ad02cb0edc42a40eb8ca6196c0a880010c8a138c32f80eb0c16053432585b70bda0b042ea81b90386059412b41c3829a0b043ce80770e66036a0dcc0bb02421064092416583720a1200ac2e3002a004406d4057815a09ec02b4079843a1e6c43a8309060600d422c850a8027276410e84a3016e09441a788e70fbe1d8c0b9807909360592006c00d002607420dfc255105906e60a2809481d703ac28f41af87f20e3a0b6c03d0a1e14340f481db08e606e2004c00902d906860ac84cc804f0ca405e83a106d609d438382e90362116420780270e4e0c3c0d0808911b50686001816b82a218820a5c003055903be0008620818715940e440c180461332053c0a7034217a202bc045078603ba01dc283001500c63ae800a8007104c20a839914be28f4383876f09b21e4c06180c1096a1314261826f073a087422c835b086e052c0ed805702d6093c2868541067a0c24018803b0006070a0a5c4150ede131452f8399147a1364261870701861e4c137821d096a0e7422c835b086e10ec060887b035e25c40a5815506120cf40ef81f7039215642c283f5070a0b6428081730ec60a9a0d7c4150ede136425a84c3073a0bbc2b2859b0841065e1f389a902b1026e0cb809b0ec506b605e80bb11e206fa0d4c91704c609bc05b84fc8337066c43340e1800219e4070864303521b9420481ad0d820a343038a130dde0bd449884cd000219e40708643117a124c25684ab0cbe009c11781950f8506b60008679015e0a34303823307861c8c49f821e8353000433c88bd005e181c054873b106a22f400084cd035200bc33c80e10c8606b43d28024835b19e430380a9107d06a61fe8a6281e300040be40e18af6038435282370c0e26c413e815302fa0b0407884850926080c32f40f181e21b9407086a5099a1c8c0d48625070209aa0d4c0f10dca02bc312800b052e1a3c4fc83f902af07d407e40f981ce091407a815681e308dc303802f0d4a038613b89b080f71224243807a81430e1c1c6837706f202841c1807b831a097203cc4c704a22134280828b0a620f7414d80f080cb09c421e405b81f2270c032805b01c20c6202dc05b00ba0af447282ba80cb019432982950d0601ec03c80e080f7019432982950d060a7c3368291035207d42168481137a09a41368353035a01ec03e81d709661b820d4c0650ca60a5434182910442276a032ca33057a281c33688fb137a06a403282bd00c6137410d412f837600e406880b9106e064c1148231035d01a603482b5025e137a147c33b09150a361478679051a1b9437f80af117a25d43918493091a197c4d9807f052a1a3a147c0010dfd0a3601788bc83e30b8c2b081c880e707c4247820c801f003c039414f801e053a138c00f08f5097600787148063003c0184257801e1522127c00f1289091e00786c68483003c49d423d801e228211dc00f0e1d08e600788f4842b003c19241f7801e14120f4c00f0ae5077e007857483bb003c28b4057801e015a0edc00f0a29073e00788388393003c2b741bf801e141a0dbc00f10d106be007856c8357027c13041a780c225ca007c00f0009064605681590725060e0b182cc80130174004418182b227d2000c4f1000105b6217816c82ff10bc206417d885e13d20b7c42f06bd00661d8801882bf10fc00c4159880200620a8c4ef003104de1df80188003138c2778000801f0d641ae845a8003000400780370e020a7c14982a113d22612007c225000300040e4800f08120fe4308860f054a19243d580fc801f000425e8a2f099a045c32440018002289c00084bd04b6003c511829f0542183c51783f913ce03f2000c001005e12f409b86e508120a7c517865e826f003c20484bd053e28bc00c8001005e057a000c001097a181c0df82a10bd2102451784cd0bda045e242880282171db4005407380e6152c0ac8238814b0edc39c4069848208ec034407f86520fec08b40198032042c37a4019826e054433880a50cae0af400c84bd00fe0544338816f014a195c05686b882df1b7401781bf03d21bda075c17d0015029643281510ce20af425e8019014a095c00040a5857a17fc143802f0fa21b7200cc01902a203aa02fc0a5051900662ff80190dce1bcc2bd80bd07420dac13a82e9093206c422c8059004d00662ed816f0d3a17fc01786dd02a219c40d3851f02a219c4379816f0d3a17fc01786dd02fe1a1c0d3844700be02940c0875f099a0a4407e895509621ca41f181dd075e0c3400c417f8c3a05bc14b869c82df054433889d70bb5031e03080c682cb276425181c3016e14720abc0cd051d05465218137855a1a72094c1b304dd042e3e480371075019e0568066820f040c33a404383de012407e40238d161a8408384ed090a1d540be81810306017c146844d019a0b14161894d03b607640218022820f1214226818504ce0b0c13b81070e3e18fa083c65b020b1e3c00540b1880a0fe446c4009801202c2023c009008d03ee0048a44800b002400240e7801208f2072c009056503860048128819b00241574069801201a2005c0090015029622b838a800b13e400240758f160012038c76700090186179800480bf1114002405988ca0012026c463000900a622b817e804f))) (q (q (ReplayFast.packedGroup 6 0x9fc009863f005e1ac42ef89030032005c0c2818b117a004c31f81bb04e6177c35885010f5a1c34250826d011205740db800f0295005e009863f120600bc35086b1089a12142668017055a0f9c25c81d50471005e01786a1002618fc35884e7099a1bfc15683e7027e24941c481d50476033c00b40238066238a00cc1bb0e1a0064011806f121206b434b4023837609cc0c9818709f6158c13a845f017a0bb200cc12f0d2d005e4b68082802709fc00c8603002600ec33a40138026188417c80230dc20a9400b402380f20a2401181570999005e17c86a1055a004c31080a307de1d8c3a48389002e009c3df86bc804f061417c87510032180c35082810bbe0bec02281d90362063c4954019803201e401382f90cea004c31086ff00be1d540b880e500d6136c0e386b10bbe0a8c075814f00d2121415f405f80be01e2013c0cd0dfd00662678079002618840c680b1057a00bc370817d02b2068411182a301d604f401386eb00320492058c0b500f20a2400986210d4209dc33a8249012e0ab40dc86e1054a008c0758751099a09840de80b0816b041c05a86e103fe1a84009862103720ab2066c4e70d4102d603c81ff0d420a2400986210046060c26686750162092404b82a501d61d4413081f3104901e603c868b019a19d413b80b4819b004c310829b0d1502d60098621053a0a6c07581670ce901e635080130169010614b868a807709ec08140138076033415680410c060af4009824902be1b8404f82610026084406f40138082180c07486ff0d62177c451820f14ea01e414c825f002501e600186eb13b21ac42ef87630112027c37084090fe60e5c03c86bc819b19d408180e70d1600ec13b86750082180c06686e1013e1ac42ef829901d21bfc107801314e903a6273803a81cf00ec13b86750082180c06686e1013e092413086db01bf067407540cd819a00ec15e828902bd03361bf803b04ee19d415e80410c061ac42ef868b00da22f426380c7058e1bac26b820f0e46103c0fd840911be004c3f780f7011203fc3f8843080771a8417c86750082180c017803b0dc10106020827b050207d2020c0e9015219d417c86a1049203d404484e70dfe000c3758261030a03e415c81b101ce076402080df019a1adc34540e785f21a840738751056205da07cc0e9015219d417c86a102c608fc16480eb053203e434540f581d202a433a82f9055a1a82074c1df0d420ab40ef86a10382058c07481fb02760b24073824506a603d40bbc2990d1504ee3b882990082033434540e983be1a8407481c109ce1bfc00186eb02761af41db86e10492058c06581010d62177c075823f0ee21f8415c811100560104066868b098e083c4518a75043a1d5c145817708ee21d40f5854705a608520fac6a103c70be433a40e983c603a405981f483ff0be408341f58fc2041a0f1c1630d42077e17c81c18cea2644132418d89da1a8425e80371315060e4eb875482af10241fc84050016055c1994155841603aa085c0ad0215052e05c80d71251034616b80d10895050603f85f2820b0414075407f8282014401b84bd099e0af40a581fb053e0a5415185ef0be217a4057807f0e4603240be414b828200dc25e8051099e0af407581550be20a5c2f48409029505560758141006e12f402884cf057a1e2402183f902971334249817c8283054430141318ed603aa092c15903422544242848f0666112c16881ae824312740f18478823b10644868121023a0492063c14b116102761d980c6810b1bfc01b8862810708ec13a40538546045c098808504560b040a9805305b60b2c00f81c104ea09bc0418917104d021600f808503060812042c01f022e0b2c16b82d50262021422d82fd013a0b6c48b84bb02aa07a4243847903fe113204ec55f013a07a426183f5087a10dc0a082470b2505561ec83d5086d02761ed83d7086d021600f8085064608140a0815502220272042c11705960b5400f8161010a07a40ef4085822e058416d801f090e11340c6808503bf0b040c1c14102aa0772042c2cb003e13ec48b8263010a11d2098c01f022e0b2c16a82eb08b60dec3e9821d0262121c226818d05b605840c1841703be13ec1be825508e9077e10e81dd02aa0b020c1c32d06fa13ec384890b03b904c60f485991346108a08bc20708a10346244848705ae23dc050406d80da034434984f10d79034647580eb01a20ab409b87230f0e045c33140d18262077c331800111d603440c141df81a223ac278818388fa1c8a0afc0230e4504c64758409015e1fc409884f1117a000c375413191d6102405787f10d36000c45e40d191d603ac17280d103ea10244df40d181d60ab417289cf08120e5c05781df0cde000c452406d91d6057c03682fb01561024218818280db057c036813101d613c445e86750076102433a86030c7e02bc01c8195000604fc43580d1116a085c118850b0f9d01b6036872306a21024167406d80da03aa0afc0eb02be07d633181df833a27da0afc409015e0e5c17d8723069a0b9a098c40905f603ac156872302be0cac08b81310cc5057e391848501d6057c401866282bf05443918409015e125c1a683550722057c08c41cf84da03640c281cf116906e60a383ef013e09243ef834f007d04fe09f81b880f30b4403c40eb81d61924278865a83af051c04a81a98f5a) (ReplayFast.packedGroup 6 0xfe403b843d06660fac2388357089603b419b800e806303941d9838f05a2045a00ec019000619ba00ac00b002a001c01b82bd097a0f0c00e82a3014e07d200ec077015602fc00e84cc802b002c003803107860a5c00a40318032198200ac07701ad002e00a800b0061007606480628017005400382bd0016010c0a4801d00ae010414b867d0096050400180a50d09012e0a680950072073a020c1510081010e15180fd02a2053414b82c10b7e056c0e1813f0baa095a00ec2970cfd002e0038037097a0af402182a3009e0414062806302b20684075806b00fe002c00e8333028a01a409982c1044e0554025805d13b9031600382a3014f00cc26683f901f1010e1518015000e002c03c804307f2133401986bd00af02b4053807e8063001c0578077076a133200ac015000a015c0038037097a0af400f803104f601fc0a982c1018a117406e80f180ee039a06ec03104f601fc0e3813f01b903a603b80af0fe103760a982c10546070c12b4015802a015e00381a1090a056402b4015806e037403f8007097a0af40a980150e4a0f9c2668063090a00cc15180af064e09b200ac037000e12f415e8015052e01dc14a80e6802b037417d800701d201fc0a9837f0c721a1437580f104da06142268451090a0cfc00a84cd0aa20f9c2bc843d03aa0dba078c00b015e0a8c021803307f21332074c3b310aa022405782a300fe054c01b84bd057a20f41f380e7899a00cc03140dd81ce037400383c3015a24fc01b84bd057a0a8c03b8391099a27f4246806281cf001c1e1819081cb0a8c03b40df80ee133206ec0eb000d03461cb83070231023e1a58347011d01f603e816e819b0fbc06840c582a60812029c0c5019a199c0298004819b0314001866f07f20ecc4bd81ae818b054407481a08103131c145808109ad02a621c80d500eb103c059807480df133408d806f015102fe0848392816b02bc13440b180ee1e32054c0251111023e080817e809704040254009821e0022041c163001101de204800880e702a4004406f88160022031c4cf02f9016e04280cc801f0b2c0f84007800e003a02ac00f0d31014600b8674809f10140724045808a138c085400f857a042c007803d89c60112013c11f0ead003e15e8063006e12f426782bd001e03c4336400f801e013c31b85d10eee01fc0a9813f058201dc2ea816104ad003e007868300a2009c370815102a610f421d83e7081e133406489d50079009e028800f0d06009c336804f0c6e039c06e808e804f015401b84bd099e0af407880c5001e1a0c027863700de009c11380b501be016c362406f8542060202ac055057a018e0a8810a809f1e440278055908e0142027c04f00a21aa42e882bd045e08b411a810b0f2200cc0a984cd07ce1ad421e81db0aee011c1b1836f08a20b6c02a4047830a073410c401980020be2007c051052a0a5c00482bd0512281c33680b10c6e1a9c00784cf05120af4031802d098e0064019805f0076135c005840f00f201cc03784a30106043409a804681630af4341829700120a542e8810b0f2200cc0a988a3022222ac423822d03b607742ca89ad087a0af408580330d52133405883fd066611c40f4828f017d01c61d9804d034e0184038840f016610ec06c83671015046608c8008823b09e4098411b87fa0022085c01703e904261fd800881ef07940f3825c80f7170c34884510896067c03d40ef890e1132063c4f1018e1baa057c0af0011038604480a90f7a0022013c0270015035e48f8008815702ac00440cf831206cc3b180cf0fe901b614f806c80930124004406d854a01b400440c585420022053c089015e1ed40a28008808b011445786a480af04dc4ab4045808a1bfc0708033099a002414b868f001603dc0348830808b1bfc070803d8546002631084f102d6029c0b086110012211c2f44009800a1844053803d00a6185414f860d0c32031400487a50c11002605683c304f6015c0228127001103162718620814f00f430c800b088e14ec26680330c4100f6002803d0212184401785e9014e03bc306403d8212184430486130b5e240440687a9096e00f4117822d046a188427182ab0c4a14b411e8150807b06ec06b81d30f52245c292850f04aa1a5c01782c10f3a046c01e89310189029e13d80a6821313c43104107891608542cb402180421eb2081c1a90376066a07fc3b30ab9033614380cc81fb004c31f409186f202441c440fb80f2271c39f40b5866202d2042c4e1097a13a404240f98086002a07bc06901f903d61bf801681d7042c07540e983f605ea036c1fb00d9039e1c080ea81bb037407540e592a203aa039c07301d5010e02180ea81bf1ec407540cd81f603aa05ac42901d5011e02380ea816328140754049809203aa041c10901d501e63b680ea80df07b4075406b891e03aa034c1ef01d5017e10680ea8077084c0754033892603aa013c1a501d5006612180ea802f09fc009863f001e180c37086b10bbe005c48180190d4222f413c81bb04ce1de4134812d030a1884044871f153e0bfc0e8806f07de223c1a2811d02d9006600b80130c7e1b84481800f04b61ac42ef87ad12021e9400c87a90d2e094c12a839b0a021cac3fe401984b6004c31f86b10bbe1ea434b825304aa245c28085250aa6031415581230255005e37082ad0af6001c350400f8dc2)) (q (ReplayFast.packedGroup 6 0xc0e382871109000e009801502820034331862d005a006c331800d0c5a00b4009800f00061a6c3508751002e00cc22680ed0896017c0f08029003a1a4c16a801f0986019200fc00f0022051c00983eb001a072429c81a302ea05cc137401d801a00b40078011028e11ac0fe802a8037004c00780030d360274007800d0d421d4401980590076017c00d834900f9006e006800f002612f415b801a802f004c00784bd001a005c238801b93de039a00bc00f0022051c00983eb001a041c1ab83430879005646b800f008600440a3889d115a00140dd80150172011c45a4015801e004c00181028023004c0088015097a001c0088055001e003407880128023001c00886a9059601dc4bc40118022001c00780130086005c2e8801f03321f7c0678063011a07542c381cb02220fd200bc04300ee02c400b880f12b625da00bc01700ee13c400980110086031c33a8a75094603a40578397081e02cc35e82d1075e00e43664017857a01dc27880c08023235c002800f000e005c008866d00132034004401780ee020c0558119086202ac03b81388023001c006806700f2174a003c00f00220fbc009837f000e005c2e186910012000c34d801b0f96051c04c869303ae02a200dc01306fe001c00b800f00061a6c004801107de240c048800d021600cc2e186910282232428484cd0ad2007434982ed0f5a006a00ec01306fe001c00b800f00120044018866307de038408a401b80c201341dd808e80230034009837f000e005c008800f0012071c02281410036198c03980fa8037004c1bf8007002e003c001869b0012170c34888710fbe2034349806b0039005e00b801989e21ac200bc00f06fe002400b803106fe007a00bc00f06fe002400b80210009005e007837f0012004c0038019002e007a00cc023001e0dfc00480130006006426387af041e128c4808111004e233c00d402389e203d200cc00f06fe002400680230fbe00642f7402386fe007400fc4f100a10076009800f06fe0024003800d1206024c15485530082140200cc0190e7a04743304019809200643a74011803a004c1bf8010803b0dfc00980070095006e006801313b2083c1788208802f06640068903013e06ac443803c802b00dc112400981fa00242788054801303f4009800700ba005407e801709e200343a880fd0026198c0a08033005a00ec00d826d0012133200bc4f10c610056278862c8023001c2768224801b0034007c01300160b7a006c05b001a005c1bf80fd032a004c0088603004600740a3800f002603f430186b100060054375809d0d79007607e8017015e01dc001813f0dd603a402b86bc80230034009800b0d4200bc02d400d89e20032007c195028e004c00f83eb012a1144165800e801b004400e803f0026002c006805501a618b40118024801f246438f84510912072400788b50f6e06d404540258026170c34881470006005434d81d700e21a4a008c4f10026002c006801d007e016c0028011004900ae39d80fe8023004c0a383eb00061a6c2e1869100aa022406a80db0e7e02dc015817100f6004427d804f0d26090401a84870986048411e404f85a20bec23583b3063613dc1b38704807f13c402d800d0026002c02a8141015a004c00181650d350036278801306fe001c348801d001a00fc027862c807f007400681c7003702643a482e1007d003602d801306fe001c00e86910b86033434983ef02821d14069862d0036246405082d10006003434d804d00c20eec04784af0625019e03980af0bf5015e01c81130f9d0076278805700ce004c005805b019612f400e806900aa02bc03b8819072d01a60348a1080d729d403a84a280d30094009801b027e170c34880890e7e223c0b88069033e01ac03684c309361352036c1f704ba14cc079808680d7131c1288259094603dc0404069802603bc53e81f704ba14cc04381bf098e03ca033c4f10026002c02d86910282170c3a2862d01a6000c34d80ef00ce015400d8069090a01bc006c7f90f5a0034176888f018501a63a281c480cf01dc033403f828e0fbc04c803e80cb126c23c405b80b619d4009800b09e2198a02dc0130016016c16f40638492026c11c405b800a016c036405d800203f202dc19d0026114416584d1003e1134243848904921d8c0498201022205e412e4057802600dc4318053802600dc025c22509e21bf2021c4f101f900f6125824d074900be0fc8016802722c4017803d002500be017803d01f900be021804b117a00bc151805500ee220c266404f832a026422882dd07de1f2c0a38143111e03bc032404b8086032c45d805b0095011625e80cb050e204c4428662808722f402182a3009e010c0ca804500ee02bc46884cd090a02d422782d107220f0c07180d08087010c02a804f01d6016a027c8bd009700f40f1404386fe0112020c2530251005601c801501b100c605187de804b1d4c136401d850e1cda00cc27900e609a2006c1bb001a23bc55a8562802b00e405b80bb017a074408981690475002e0058007002a00640f1801d0066014c064401d8cce037c0a885bb0cca0534151803702a212f415e80e7009e0f9c1fc8197087210f4199836908e20094437845d058100560058015057a05440fa4015800e002c00a807f006e0064332815305f60dfc25e82bd003a00c402780e707ce) (ReplayFast.packedGroup 2 0x8500a6000c00080190d21000e00580128003000c000800f000e00240024007800e0154006866d04f22142001c00300222034002401180ba000e00080030cc602b400680fa800700040fc88ac8003000c00880010c0500460018011012e1f7c02e4003800e000c4748054800712f400680150cc6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294906 : (runProg 6 (evenMask 217) (s2294906,get4 s2294906 0) p2294906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h50 h52 h56 h58 h59 h62 h64 h66 h73 h113 h126 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2294906 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u30 Z1085 30),(R u126 Z2367 126),Z3955⟩,⟨(R u1 Z398 1),Z1437,(R u101 Z2742 101),Z4055⟩,⟨Z652,Z1831,Z3322,Z4166⟩,⟨(R u113 (R u65 Z853 65) 113),Z2124,Z3743,(R u113 (R u65 Z853 65) 113)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1169 71),Z2404,(R Z3976 u56 56)⟩,⟨Z458,(R u30 Z1512 30),Z2824,(R Z4075 u56 56)⟩,⟨(R u7 Z720 7),(R u37 Z1883 37),Z3413,(R u7 Z720 7)⟩,⟨(R u50 Z884 50),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3825,(R u50 Z884 50)⟩⟩,⟨⟨Z184,Z1220,Z2483,Z3996⟩,⟨(R u27 Z509 27),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z3102 u122 122) u123 123),Z4113⟩,⟨Z768,(R u37 Z1912 37),Z3505,Z768⟩,⟨(R u27 Z935 27),Z2262,Z3908,(R u27 Z935 27)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2645 u123 123),Z4018⟩,⟨Z588,(R u50 Z1732 50),(R u128 (R u126 Z3291 126) 128),(R Z4136 u56 56)⟩,⟨Z795,(R u101 (R u71 Z1997 71) 101),Z3635,Z795⟩,⟨Z1023,(R u101 Z2311 101),(R Z3932 u56 56),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1099 u150 150),(R u126 Z2374 126),Z3960⟩,⟨Z440,Z1447,(R u50 Z2772 50),Z4060⟩,⟨Z683,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3327,Z683⟩,⟨Z866,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3750,Z866⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1183,Z2421,Z3981⟩,⟨Z478,(R (R u30 Z1524 30) u62 62),Z2856,Z4085⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),Z3427,(R u71 Z739 71)⟩,⟨Z895,(R (R Z2219 u105 105) u123 123),Z3870,Z895⟩⟩,⟨⟨Z293,(R u57 (R u27 Z1239 27) 57),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z4002⟩,⟨(R (R Z545 u73 73) u91 91),(R Z1653 u94 94),(R u57 Z3123 57),Z4117⟩,⟨Z772,(R u101 Z1935 101),Z3545,Z772⟩,⟨Z971,Z2269,Z3915,Z971⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2683,Z4023⟩,⟨Z595,Z1765,(R u128 (R u126 Z3301 126) 128),Z4142⟩,⟨Z801,Z2022,Z3651,Z801⟩,⟨Z1041,Z2330,Z3939,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1127 u94 94),Z2383,Z3965⟩,⟨Z447,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u126 Z2793 126),Z4065⟩,⟨(R Z699 u94 94),Z1863,Z3353,(R Z699 u94 94)⟩,⟨Z875,(R Z2165 u105 105),Z3756,Z875⟩⟩,⟨⟨Z157,Z1194,Z2437,Z3987⟩,⟨(R (R Z488 u66 66) u73 73),Z1582,(R u128 Z2900 128),(R Z4095 u56 56)⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z3445,(R u71 Z749 71)⟩,⟨Z917,Z2250,Z3898,Z917⟩⟩,⟨⟨(R u7 Z305 7),(R u57 (R u27 Z1248 27) 57),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4007⟩,⟨Z551,Z1712,Z3225,(R Z4124 u56 56)⟩,⟨Z776,(R u101 Z1939 101),Z3599,Z776⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2276,Z3921,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2700,Z4027⟩,⟨(R Z621 u5 5),Z1791,(R u128 (R u126 Z3305 126) 128),Z4148⟩,⟨Z811,Z2059,Z3666,Z811⟩,⟨Z1056,Z2344,Z3944,Z1056⟩⟩⟩,⟨⟨⟨Z88,(R u7 Z1139 7),Z2392,Z3971⟩,⟨Z453,(R u30 Z1505 30),Z2806,Z4070⟩,⟨(R Z704 u94 94),Z1869,Z3385,(R Z704 u94 94)⟩,⟨(R u50 Z879 50),Z2170,Z3820,(R u50 Z879 50)⟩⟩,⟨⟨Z161,(R Z1206 u56 56),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3991⟩,⟨Z497,(R Z1602 u91 91),(R u57 Z2928 57),Z4107⟩,⟨Z761,(R u37 Z1907 37),Z3491,Z761⟩,⟨Z924,Z2257,Z3902,Z924⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1254 57),Z2613,Z4012⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1727,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z4131⟩,⟨Z780,(R u37 (R u7 Z1971 7) 37),Z3604,Z780⟩,⟨Z1017,(R u37 Z2287 37),Z3925,Z1017⟩⟩,⟨⟨(R u71 Z362 71),Z1432,(R (R Z2722 u49 49) u181 181),Z4033⟩,⟨Z635,(R Z1817 u97 97),Z3318,(R Z4158 u56 56)⟩,⟨(R (R Z833 u49 49) u145 145),(R u57 Z2074 57),Z3690,(R (R Z833 u49 49) u145 145)⟩,⟨(R Z1075 u69 69),(R u126 Z2361 126),Z3949,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u30 Z1087 30),(R u126 Z2371 126),(R Z3956 u56 56)⟩,⟨(R u1 Z401 1),Z1440,(R u113 (R u101 Z2745 101) 113),Z4056⟩,⟨(R u30 Z664 30),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3323,(R u30 Z664 30)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2126,Z3745,(R u113 (R u65 Z856 65) 113)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1171 71),Z2408,Z3977⟩,⟨Z459,(R u30 Z1514 30),(R Z2829 u56 56),Z4076⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),Z3417,(R u7 Z723 7)⟩,⟨Z885,Z2201,Z3854,Z885⟩⟩,⟨⟨Z186,Z1221,(R u121 (R u113 Z2525 113) 121),Z3998⟩,⟨(R u27 Z512 27),(R u128 Z1639 128),(R u57 Z3116 57),Z4114⟩,⟨Z769,(R u37 Z1913 37),Z3506,Z769⟩,⟨Z940,Z2264,Z3909,Z940⟩⟩,⟨⟨(R u71 Z330 71),Z1328,Z2679,Z4019⟩,⟨Z591,Z1734,(R u128 (R u126 Z3292 126) 128),Z4137⟩,⟨Z796,(R u101 (R u71 Z1999 71) 101),Z3644,Z796⟩,⟨Z1027,(R u101 Z2317 101),Z3934,Z1027⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z1123 u94 94),(R u126 Z2375 126),Z3961⟩,⟨Z441,(R (R Z1473 u31 31) u157 157),(R (R Z2777 u56 56) u62 62),(R Z4061 u56 56)⟩,⟨Z685,Z1851,Z3328,Z685⟩,⟨(R u50 Z868 50),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3752,(R u50 Z868 50)⟩⟩,⟨⟨Z141,Z1184,Z2432,Z3983⟩,⟨Z479,(R (R u30 Z1525 30) u62 62),(R u128 Z2887 128),Z4087⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),Z3430,(R u71 Z742 71)⟩,⟨Z901,(R (R Z2220 u105 105) u123 123),Z3895,Z901⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u57 Z1242 57),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4003⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),(R Z3129 u62 62),Z4118⟩,⟨Z773,(R u101 Z1936 101),Z3547,Z773⟩,⟨Z973,Z2270,Z3916,Z973⟩⟩,⟨⟨Z334,(R (R Z1338 u89 89) u122 122),Z2692,Z4024⟩,⟨Z596,Z1773,(R u128 (R u126 Z3302 126) 128),(R Z4143 u56 56)⟩,⟨Z802,Z2026,Z3661,Z802⟩,⟨(R Z1046 u5 5),Z2333,Z3940,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1128 u94 94),Z2385,Z3966⟩,⟨Z450,(R u30 Z1501 30),(R u126 Z2794 126),Z4067⟩,⟨(R Z701 u94 94),Z1865,Z3359,(R Z701 u94 94)⟩,⟨Z876,(R (R Z2166 u105 105) u122 122),Z3757,Z876⟩⟩,⟨⟨Z158,Z1196,Z2439,Z3988⟩,⟨Z493,Z1594,Z2908,Z4101⟩,⟨(R u71 Z751 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3446,(R u71 Z751 71)⟩,⟨(R u27 Z919 27),Z2251,Z3899,(R u27 Z919 27)⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u27 Z1250 27) 57),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z4008⟩,⟨Z557,Z1723,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4125 u56 56)⟩,⟨Z777,(R u101 Z1940 101),Z3601,Z777⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z2278 37),Z3922,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2703 37),Z4029⟩,⟨(R Z623 u5 5),Z1799,(R u128 (R u126 Z3306 126) 128),(R Z4149 u56 56)⟩,⟨(R u1 Z814 1),Z2061,Z3668,(R u1 Z814 1)⟩,⟨Z1058,(R Z2353 u62 62),Z3945,Z1058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1145 7),Z2394,Z3972⟩,⟨Z454,(R u30 Z1506 30),Z2817,Z4071⟩,⟨(R u7 Z710 7),Z1870,Z3386,(R u7 Z710 7)⟩,⟨(R u50 Z880 50),Z2188,Z3821,(R u50 Z880 50)⟩⟩,⟨⟨Z162,Z1209,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3992⟩,⟨(R u27 Z499 27),(R Z1604 u91 91),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4109⟩,⟨Z762,(R u37 Z1908 37),Z3495,Z762⟩,⟨(R u27 Z926 27),Z2258,Z3903,(R u27 Z926 27)⟩⟩,⟨⟨(R u71 Z320 71),Z1288,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R Z4013 u56 56)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u50 Z1728 50),(R u128 Z3246 128),Z4132⟩,⟨Z785,(R u37 (R u7 Z1973 7) 37),Z3613,Z785⟩,⟨Z1018,(R u37 Z2290 37),Z3926,Z1018⟩⟩,⟨⟨(R u71 Z363 71),Z1434,(R u101 Z2729 101),Z4050⟩,⟨Z641,Z1818,Z3319,Z4161⟩,⟨(R u65 Z843 65),(R u57 Z2076 57),Z3691,(R u65 Z843 65)⟩,⟨Z1076,Z2362,Z3951,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u30 Z1091 30),(R u126 Z2372 126),Z3957⟩,⟨(R u1 Z402 1),(R Z1442 u91 91),Z2753,Z4057⟩,⟨(R u30 Z668 30),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3324,(R u30 Z668 30)⟩,⟨Z864,Z2135,Z3746,Z864⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),Z2412,Z3979⟩,⟨Z460,(R u30 Z1517 30),(R Z2830 u56 56),Z4078⟩,⟨(R (R Z728 u31 31) u143 143),(R u37 (R Z1888 u5 5) 37),Z3424,(R (R Z728 u31 31) u143 143)⟩,⟨Z891,(R (R Z2217 u105 105) u123 123),Z3866,Z891⟩⟩,⟨⟨Z187,Z1225,(R u121 (R u113 Z2529 113) 121),Z3999⟩,⟨Z515,(R u128 Z1641 128),(R u57 Z3117 57),Z4115⟩,⟨Z770,(R u101 Z1932 101),Z3519,Z770⟩,⟨(R Z969 u91 91),Z2265,Z3910,(R Z969 u91 91)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1335 u89 89) u94 94),Z2680,Z4020⟩,⟨Z593,Z1749,(R u128 (R u126 Z3293 126) 128),Z4139⟩,⟨Z797,(R u101 (R u71 Z2000 71) 101),Z3645,Z797⟩,⟨Z1028,(R (R Z2325 u105 105) u125 125),Z3937,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1124 u94 94),Z2377,Z3962⟩,⟨Z443,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u126 Z2781 126),Z4062⟩,⟨Z689,Z1853,Z3351,Z689⟩,⟨(R u50 Z871 50),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3753,(R u50 Z871 50)⟩⟩,⟨⟨Z155,Z1187,Z2433,Z3984⟩,⟨Z482,(R (R u30 Z1526 30) u62 62),(R u128 Z2896 128),Z4089⟩,⟨(R u71 Z745 71),(R u101 Z1895 101),Z3441,(R u71 Z745 71)⟩,⟨(R (R Z913 u66 66) u114 114),(R Z2221 u123 123),Z3896,(R (R Z913 u66 66) u114 114)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u57 Z1244 57),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4005⟩,⟨Z547,(R u37 (R u1 Z1672 1) 37),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z4119⟩,⟨Z774,(R u101 Z1937 101),Z3551,Z774⟩,⟨Z982,Z2274,Z3919,Z982⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2693,Z4025⟩,⟨Z597,Z1787,(R u128 (R u126 Z3303 126) 128),Z4144⟩,⟨Z808,Z2029,Z3663,Z808⟩,⟨Z1050,Z2340,Z3941,Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,Z2388,Z3968⟩,⟨Z451,(R u30 Z1502 30),(R u126 Z2799 126),Z4068⟩,⟨(R Z702 u94 94),Z1866,Z3382,(R Z702 u94 94)⟩,⟨(R u50 Z877 50),(R (R Z2167 u105 105) u122 122),Z3810,(R u50 Z877 50)⟩⟩,⟨⟨Z159,Z1199,Z2444,Z3989⟩,⟨Z494,Z1595,(R u57 Z2924 57),Z4103⟩,⟨Z754,Z1905,Z3469,Z754⟩,⟨Z921,Z2252,Z3900,Z921⟩⟩,⟨⟨(R u7 Z315 7),(R u57 (R u27 Z1251 27) 57),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4009⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u50 Z1724 50),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z4127⟩,⟨Z778,(R u101 Z1941 101),Z3602,Z778⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z2281 37),Z3923,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u37 Z2714 37),(R Z4030 u56 56)⟩,⟨Z628,(R Z1813 u97 97),(R u128 Z3315 128),Z4150⟩,⟨(R u1 Z819 1),(R u57 Z2067 57),Z3670,(R u1 Z819 1)⟩,⟨Z1067,(R Z2354 u62 62),Z3946,Z1067⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1148 7),Z2398,Z3973⟩,⟨Z455,(R u30 Z1508 30),Z2819,Z4072⟩,⟨(R u7 Z714 7),(R u37 Z1874 37),Z3388,(R u7 Z714 7)⟩,⟨(R u50 Z882 50),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3823,(R u50 Z882 50)⟩⟩,⟨⟨Z163,Z1213,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3994⟩,⟨(R u27 Z503 27),Z1606,Z3052,(R Z4110 u56 56)⟩,⟨Z764,(R u37 Z1910 37),Z3496,Z764⟩,⟨(R u27 Z928 27),Z2259,Z3904,(R u27 Z928 27)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1293 30),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4014⟩,⟨Z582,(R u50 Z1729 50),(R u128 Z3247 128),Z4133⟩,⟨Z788,(R u37 (R u7 Z1974 7) 37),Z3632,Z788⟩,⟨Z1019,(R u37 Z2291 37),Z3930,Z1019⟩⟩,⟨⟨(R u71 Z364 71),Z1435,(R u113 (R u101 Z2732 101) 113),Z4051⟩,⟨(R (R Z647 u69 69) u73 73),Z1819,Z3320,(R Z4162 u56 56)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u57 Z2080 57),Z3696,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u30 Z1078 30),(R u126 Z2365 126),Z3952,(R u30 Z1078 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u30 Z1094 30),Z2373,Z3959⟩,⟨(R Z410 u137 137),(R Z1445 u91 91),(R u50 Z2760 50),Z4058⟩,⟨(R u30 Z671 30),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3325,(R u30 Z671 30)⟩,⟨Z865,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3749,Z865⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1182,Z2420,Z3980⟩,⟨Z461,(R (R u30 Z1523 30) u62 62),Z2837,Z4079⟩,⟨(R u71 Z736 71),(R u101 Z1889 101),Z3425,(R u71 Z736 71)⟩,⟨Z892,(R Z2218 u105 105),Z3868,Z892⟩⟩,⟨⟨Z287,Z1226,(R u121 (R u113 Z2532 113) 121),Z4001⟩,⟨(R (R Z540 u73 73) u91 91),(R u128 Z1651 128),(R u57 Z3118 57),Z4116⟩,⟨Z771,(R u101 Z1933 101),Z3524,Z771⟩,⟨Z970,Z2267,Z3913,Z970⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2682,Z4022⟩,⟨Z594,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u128 (R u126 Z3294 126) 128),Z4140⟩,⟨Z799,Z2011,Z3647,Z799⟩,⟨Z1032,Z2329,Z3938,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1126 u94 94),Z2382,Z3964⟩,⟨Z444,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u126 Z2788 126),Z4064⟩,⟨Z696,Z1858,Z3352,Z696⟩,⟨(R u50 Z873 50),(R (R Z2164 u105 105) u122 122),Z3754,(R u50 Z873 50)⟩⟩,⟨⟨Z156,Z1193,Z2435,Z3985⟩,⟨Z485,Z1581,(R u128 Z2899 128),Z4093⟩,⟨(R u71 Z746 71),(R u101 Z1896 101),Z3443,(R u71 Z746 71)⟩,⟨(R (R Z914 u66 66) u114 114),(R (R Z2222 u105 105) u123 123),Z3897,(R (R Z914 u66 66) u114 114)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1245 57),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z4006⟩,⟨Z548,(R u37 (R u1 Z1677 1) 37),Z3211,Z4122⟩,⟨Z775,(R u101 Z1938 101),Z3598,Z775⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2275,Z3920,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2694 u114 114),Z4026⟩,⟨Z598,Z1788,(R u128 (R u126 Z3304 126) 128),Z4146⟩,⟨Z809,(R Z2034 u56 56),Z3665,Z809⟩,⟨Z1054,Z2342,Z3942,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1135 7),Z2389,Z3970⟩,⟨Z452,(R u30 Z1503 30),(R Z2802 u114 114),Z4069⟩,⟨(R Z703 u94 94),Z1868,Z3384,(R Z703 u94 94)⟩,⟨Z878,(R (R Z2168 u105 105) u122 122),Z3816,Z878⟩⟩,⟨⟨Z160,(R Z1205 u56 56),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3990⟩,⟨(R u27 Z496 27),(R Z1601 u91 91),(R u57 Z2925 57),Z4105⟩,⟨Z758,(R u37 Z1906 37),Z3472,Z758⟩,⟨(R u27 Z922 27),Z2253,Z3901,(R u27 Z922 27)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1253 57),Z2594,Z4010⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u50 Z1726 50),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z4130⟩,⟨Z779,(R u37 (R u7 Z1962 7) 37),Z3603,Z779⟩,⟨Z1011,(R u37 Z2284 37),Z3924,Z1011⟩⟩,⟨⟨(R u7 Z344 7),Z1431,(R u37 Z2716 37),Z4031⟩,⟨Z629,(R Z1814 u97 97),Z3317,Z4152⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),Z3689,(R u1 Z823 1)⟩,⟨(R Z1072 u69 69),Z2356,Z3948,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),Z2401,Z3975⟩,⟨Z456,(R u30 Z1511 30),Z2821,Z4074⟩,⟨(R u7 Z716 7),(R u37 Z1876 37),Z3390,(R u7 Z716 7)⟩,⟨(R u50 Z883 50),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3824,(R u50 Z883 50)⟩⟩,⟨⟨Z164,Z1219,(R u128 Z2480 128),(R Z3995 u56 56)⟩,⟨(R u27 Z505 27),(R u30 Z1620 30),(R u128 Z3097 128),Z4111⟩,⟨Z765,(R u37 Z1911 37),Z3500,Z765⟩,⟨(R u27 Z932 27),Z2260,Z3907,(R u27 Z932 27)⟩⟩,⟨⟨(R u71 Z327 71),(R u30 Z1305 30),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4016⟩,⟨Z587,Z1730,(R (R Z3263 u123 123) u125 125),Z4135⟩,⟨Z790,(R u101 (R u71 Z1988 71) 101),Z3633,Z790⟩,⟨Z1021,(R u101 Z2304 101),(R Z3931 u56 56),Z1021⟩⟩,⟨⟨(R u1 Z389 1),Z1436,(R u101 Z2736 101),Z4053⟩,⟨(R (R Z651 u69 69) u73 73),Z1822,Z3321,(R Z4164 u56 56)⟩,⟨(R u65 Z849 65),Z2117,Z3742,(R u65 Z849 65)⟩,⟨(R u30 Z1081 30),Z2366,Z3953,(R u30 Z1081 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294906 ok2294906)
