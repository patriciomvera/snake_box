import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2479660 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13892911144) (lf 286725) (lf 286725)) (lf 56627600613411) (lf 15906611405) (lf 62129856929895)) (node (node (lf 647215) (lf 647235) (lf 647215) (lf 647215)) (lf 12819226791) (lf 123709622509769) (lf 1859763)) (node (lf 47830433718291) (lf 1107989974220062870) (lf 1859683) (lf 141304358904033)) (node (lf 35736342749209) (lf 55530236715013) (lf 62129454227497) (lf 3195211))) (node (node (node (lf 4630585349) (lf 14362706006) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 3288604689) (lf 17046683715) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 14967070875) (lf 2056315)) (node (lf 17593863946248) (lf 1432179870104141854) (lf 486445941139456068) (lf 3252619)) (node (lf 106113677861009) (lf 12027736550504854511682) (lf 128108474212521) (lf 3285391))) (node (node (node (lf 1237127) (lf 125356405981236) (lf 1237127) (lf 1237127)) (lf 1044931881915957384) (lf 8265082710607389065360) (lf 141303419363565)) (node (node (lf 5570224147) (lf 15302516836) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 69825364418591) (lf 8389607532)) (node (lf 1270064574955216914) (lf 140200551833775) (lf 4353927054535982596166) (lf 3260687)) (node (lf 15235063971) (lf 128107668906183) (lf 16846250155) (lf 14362402902))) (node (node (node (lf 110512261111941) (lf 16912924796) (lf 110512261111941) (lf 110512261111941)) (lf 1062946280693858444) (lf 557076) (lf 974899)) (node (node (lf 3556974613) (lf 126458870415456) (lf 3556974613) (lf 3556974613)) (lf 32988906012692) (lf 6510329936) (lf 572024230805094462)) (node (lf 6375596055) (lf 140750441922720) (lf 9076843046387410583718) (lf 3178801)) (node (lf 99517413499043) (lf 1794243) (lf 139104127639781) (lf 13892780056)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 96218610196643) (lf 663631) (lf 62129856897071)) (node (node (lf 1695889) (lf 14362001475) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 123159866687688) (lf 1040503)) (node (lf 118207768879251) (lf 137451705614506) (lf 7181492323) (lf 141304224686273)) (node (lf 4362346521) (lf 125907840344261) (lf 7584161865) (lf 3342667))) (node (node (node (lf 4630814725) (lf 16107536496) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 62128917192721) (lf 9372026984762365821102)) (node (node (lf 10805715085) (lf 117661166649416) (lf 10805715085) (lf 10805715085)) (lf 132504104607919) (lf 139103322218701) (lf 8523833451)) (node (lf 119307280507029) (lf 12953575583) (lf 130307766132963) (lf 3350935)) (node (lf 1008894837821472912) (lf 8486466157489704943750) (lf 1080992019110232232) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 139650057355316) (lf 22541666164741) (lf 22541666164741)) (lf 11745468587) (lf 712787) (lf 141303419347153)) (node (node (lf 12013707411) (lf 16107823216) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 140202833862875) (lf 141304224768221)) (node (lf 119857371898002) (lf 35738356260913) (lf 4353927053985891008550) (lf 3211543)) (node (lf 1351717) (lf 8560262138234951729288) (lf 68727060930667) (lf 16107233392))) (node (node (node (lf 110512261243017) (lf 109964048269376) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 531476438915366934) (lf 811091)) (node (node (lf 3556941829) (lf 126459138850916) (lf 3556941829) (lf 3556941829)) (lf 12148162708) (lf 123710025212113) (lf 140204578824415)) (node (lf 12819112095) (lf 565315) (lf 62129454243941) (lf 3277107)) (node (lf 95119098552453) (lf 1679437) (lf 132507057823949) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 12081004596) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 1712335) (lf 69826438291503)) (node (node (lf 1695919) (lf 15301640259) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 6107586587) (lf 8523800663)) (node (lf 118209782145171) (lf 1126004372394033306) (lf 15369789603) (lf 1157564759124345024)) (node (lf 6510092321) (lf 1026932878649893058) (lf 132506789404901) (lf 3211615))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 114912724066449) (lf 62129856946257)) (node (node (lf 11879587985) (lf 131954818023496) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 138553499295948) (lf 16980599003)) (node (lf 119307817394325) (lf 140200686117047) (lf 1062977070778040516) (lf 3326217)) (node (lf 1335331) (lf 44535120453641) (lf 7315742819) (lf 1409159))) (node (node (node (lf 40134926082057) (lf 13423263816) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 7748434236364146507923) (lf 17047347326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499315) (lf 140202699612375) (lf 140754468946140)) (node (lf 32987496529940) (lf 35738289143840) (lf 131407277777063) (lf 3244315)) (node (lf 29139809902597) (lf 745551) (lf 68727060930637) (lf 11543969816))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 122610110881943) (lf 2056439)) (node (node (lf 99516071190675) (lf 131956831289446) (lf 99516071190675) (lf 99516071190675)) (lf 105015642841255) (lf 123710025113761) (lf 9445881521099734106302)) (node (lf 14966579355) (lf 1614019) (lf 7584161895) (lf 3178821)) (node (lf 125905424130181) (lf 5167947789) (lf 132507057627309) (lf 11544100904)))) (node (node (node (node (lf 873787397950718084) (lf 1597612) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1712209) (lf 140203907735787)) (node (node (lf 5435957261) (lf 16107044931) (lf 5435957261) (lf 5435957261)) (lf 11215908654132681310224) (lf 16846135515) (lf 17114783927)) (node (lf 1253401) (lf 8389107765) (lf 1876069) (lf 3162371)) (node (lf 53330676293649) (lf 1630279) (lf 132506789404841) (lf 3342687))) (node (node (node (lf 13221666949) (lf 12080242740) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 123709085524113) (lf 508967238281003088)) (node (node (lf 1204243) (lf 14362992726) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 69825498701911) (lf 2089211)) (node (lf 972861642219094152) (lf 12819292319) (lf 1062975421309026468) (lf 3326221)) (node (lf 3615787041520735256611) (lf 468418346611163144) (lf 15906726059) (lf 1597575))) (node (node (node (lf 92918464454789) (lf 15033876576) (lf 92918464454789) (lf 92918464454789)) (lf 792728653582860428) (lf 671812) (lf 9445818463007429755056)) (node (node (lf 3556941843) (lf 131955757547606) (lf 3556941843) (lf 3556941843)) (lf 1466515) (lf 9371954918371161129118) (lf 69827243663455)) (node (lf 4228128799) (lf 141300197744801) (lf 131407143297191) (lf 3211559)) (node (lf 10773348921001831055364) (lf 1794253) (lf 13429788191944845590604) (lf 10201096216))) (node (node (node (lf 385041) (lf 138551351017536) (lf 385041) (lf 385041)) (lf 16040468655) (lf 9076798002144061571222) (lf 2056419)) (node (node (lf 98966046916740) (lf 139654083887216) (lf 98966046916740) (lf 98966046916740)) (lf 855784546461073558) (lf 8302034753247350751392) (lf 9408965512754617893054)) (node (lf 1318945) (lf 1613893) (lf 7047274537) (lf 3227975)) (node (lf 125906229436549) (lf 15906513101) (lf 139104127393965) (lf 11274838056))))) (node (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 14832738445) (lf 69826572574827)) (node (node (lf 1216014783430770704) (lf 1695811) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040452263) (lf 123709622509721) (lf 1728691)) (node (lf 1252017190694215698) (lf 9076653868811560468630) (lf 6913040483) (lf 141304358904001)) (node (lf 53328528793625) (lf 6778626117) (lf 7047258185) (lf 3244363))) (node (node (node (lf 4630618117) (lf 15033794656) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 5436088337) (lf 17047249022) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 14698569883) (lf 8523849851)) (node (lf 17593863929864) (lf 1432213954964602910) (lf 486445941139456036) (lf 3260675)) (node (lf 123705863905425) (lf 127008023060679) (lf 132506789159081) (lf 3309935))) (node (node (node (lf 1368199) (lf 126455917625396) (lf 1368199) (lf 1368199)) (lf 1044931881915941000) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 3025491222364862709779) (lf 15435874383) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187619) (lf 105784551419033653416149022) (lf 68727664902204)) (node (lf 10671579283) (lf 140200551833759) (lf 4353927054535982596134) (lf 3293455)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 9224444023324234498218) (lf 15033491552))) (node (node (node (lf 92919001391241) (lf 17047142526) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 1761367) (lf 1007715)) (node (node (lf 204821) (lf 131956428636256) (lf 204821) (lf 204821)) (lf 29140413874196) (lf 6510329888) (lf 572024230804963390)) (node (lf 6375858207) (lf 1153027620231053472) (lf 9076870068535266164902) (lf 3211569)) (node (lf 125905692565667) (lf 1925315) (lf 130307900350637) (lf 117657945423896)))) (node (node (node (node (lf 1335429) (lf 131952670539816) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 647239) (lf 69826572574767)) (node (node (lf 1302663) (lf 14362894422) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 123159866572952) (lf 974951)) (node (lf 100615985504407) (lf 137451705614490) (lf 6913024035) (lf 141304224555201)) (node (lf 6509830169) (lf 112713432342661) (lf 7584161833) (lf 3178833))) (node (node (node (lf 10000343173) (lf 16912842876) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 101553310987325458780586000) (lf 9372026984762097385646)) (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 106114751766697) (lf 123160135155916) (lf 8523833435)) (node (lf 88520954929289) (lf 17114341567) (lf 128108474425541) (lf 3178761)) (node (lf 1008911880453079192) (lf 1646665) (lf 1080992018976014504) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 12886392896) (lf 22541666230281) (lf 22541666230281)) (lf 11611234467) (lf 745555) (lf 132507057660081)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 1482931) (lf 140202833862871) (lf 141304224653533)) (node (lf 2214813717) (lf 35738356260897) (lf 131407277777123) (lf 3227927)) (node (lf 29139809902627) (lf 8560262142083443769480) (lf 68726792478821) (lf 16912539772))) (node (node (node (lf 7379382255801213173892) (lf 12885549120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243499) (lf 531472590289027094) (lf 811059)) (node (node (lf 172037) (lf 131956697071716) (lf 172037) (lf 172037)) (lf 99517749035156) (lf 141302345490653) (lf 140204578693311)) (node (lf 14966595743) (lf 581699) (lf 7047274597) (lf 3211583)) (node (lf 125905692598437) (lf 5436448837) (lf 132507057823917) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 1491116) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 927837191354318982) (lf 15302418532) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 549490837693284378) (lf 7986798679)) (node (lf 118209782210711) (lf 4362575925) (lf 15772475619) (lf 1157564759124213952)) (node (lf 35736342700049) (lf 918844288368394372) (lf 128108608659657) (lf 3244383))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 1826911) (lf 2072827)) (node (lf 720660063086346376) (lf 140200686117039) (lf 1062977070778040484) (lf 3178765)) (node (lf 2617548835) (lf 44535120437257) (lf 7449960547) (lf 12080701492))) (node (node (node (lf 9740061028098951421956) (lf 1491023) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 97318390292645) (lf 14698569875) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 122610245099679) (lf 139105000063196)) (node (lf 32987496529932) (lf 35738289045536) (lf 128108608413863) (lf 3277083)) (node (lf 55528894308389) (lf 876623) (lf 68726792429645) (lf 98966247473176))) (node (node (node (lf 112711552868493) (lf 125357211287616) (lf 112711552868493) (lf 112711552868493)) (lf 11879702699) (lf 122609976533143) (lf 2023651)) (node (node (lf 99516071190661) (lf 138553901154406) (lf 99516071190661) (lf 99516071190661)) (lf 100617327796375) (lf 141302345474265) (lf 9445881521099733975230)) (node (lf 12819095703) (lf 1630403) (lf 62129454243913) (lf 3227973)) (node (lf 99517413499013) (lf 7315496973) (lf 139104127590605) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 13423181896) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 2214731785) (lf 16107724912) (lf 2214731785) (lf 2214731785)) (lf 11216124826914795094032) (lf 14832853147) (lf 16577781975)) (node (lf 18143619768341) (lf 1564735) (lf 59930162520133) (lf 3187075)) (node (lf 106113677910169) (lf 56630687899719) (lf 128108608430249) (lf 3178861))) (node (node (node (lf 13221798021) (lf 13893009460) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 132505178546321) (lf 508967238281003056)) (node (node (lf 1543675923) (lf 15033172047) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 53332690001951) (lf 2056427)) (node (lf 972865490711134344) (lf 17114325175) (lf 1062977070777794724) (lf 3162383)) (node (lf 11208532131) (lf 468418346611146760) (lf 16846282987) (lf 13422878792))) (node (node (node (lf 110510650499205) (lf 15302312036) (lf 110510650499205) (lf 110510650499205)) (lf 1062946280693907620) (lf 671764) (lf 1007735)) (node (node (lf 172051) (lf 138552827412566) (lf 172051) (lf 172051)) (lf 1482805) (lf 9371950412022486253726) (lf 69827243663423)) (node (lf 6375612447) (lf 141300197630113) (lf 9076870068535266394310) (lf 3227943)) (node (lf 95119098552483) (lf 1925325) (lf 132507057873125) (lf 13087473688))) (node (node (node (lf 647185) (lf 139650862661696) (lf 647185) (lf 647185)) (lf 11745452199) (lf 9076770979996205891734) (lf 2056403)) (node (node (lf 98966248267908) (lf 139654889193596) (lf 98966248267908) (lf 98966248267908)) (lf 1107989974220161190) (lf 9445746397716005191840) (lf 141304359002353)) (node (lf 2214846489) (lf 5167980613) (lf 57731273269289) (lf 3260743)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 9298240007368016167116) (lf 13087604776))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123156577386536) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1324083581899038754) (lf 8707854109071898083468) (lf 62129856929839)) (node (node (lf 1302673) (lf 1597519) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 119311441666201) (lf 1126035161941164210)) (node (lf 1252047977422446610) (lf 16845725851) (lf 7181475939) (lf 141304358772929)) (node (lf 53330676293663) (lf 6778560517) (lf 7047258153) (lf 3260747))) (node (node (node (lf 2483200005) (lf 15302230116) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 53331750363153) (lf 9372026984762366017742)) (node (node (lf 5436219409) (lf 13422420040) (lf 5436219409) (lf 5436219409)) (lf 106114751783081) (lf 16846119067) (lf 8389615723)) (node (lf 88520954929301) (lf 12953575607) (lf 468429893160960036) (lf 3285391)) (node (lf 123708011454617) (lf 7896134315035445444742) (lf 1080992019110461640) (lf 3342703))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 105785658223678075989245982) (lf 8389607484)) (node (lf 14698143899) (lf 9371810785588483047582) (lf 4353900032388126785574) (lf 3326223)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 1941613) (lf 15301927012))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 52232641372183) (lf 1007699)) (node (node (lf 1677893637) (lf 138553498501216) (lf 1677893637) (lf 1677893637)) (lf 32988905898004) (lf 53332622835744) (lf 572024230268092478)) (node (lf 10805829787) (lf 1153027620231053472) (lf 9076870067985174806694) (lf 3244337)) (node (lf 125906229436579) (lf 1925339) (lf 139104127639725) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 778319) (lf 69826438324327)) (node (node (lf 1433759) (lf 15033172035) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 1794139) (lf 974935)) (node (lf 118208171548823) (lf 137451705548954) (lf 15504023779) (lf 141303419248833)) (node (lf 4362346513) (lf 125907571875973) (lf 62129453998121) (lf 3211601))) (node (node (node (lf 11074084997) (lf 17047060606) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 138553499295962) (lf 17114833147)) (node (lf 119307817394327) (lf 106115691372719) (lf 125909316706469) (lf 3211529)) (node (lf 1008911880453079184) (lf 44535120453701) (lf 1925227) (lf 10201653272))) (node (node (node (lf 40133852274697) (lf 1491011) (lf 40133852274697) (lf 40133852274697)) (lf 15772000427) (lf 679955) (lf 141303419314353)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 123710025162911) (lf 1153060609606910172)) (node (lf 4093911061) (lf 35738356162593) (lf 128108608643239) (lf 3277079)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 68727060930661) (lf 17046757502))) (node (node (node (lf 1155085) (lf 13893107776) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 531476438915268630) (lf 679987)) (node (node (lf 434197) (lf 138553766936676) (lf 434197) (lf 434197)) (lf 99517749035156) (lf 123710025212065) (lf 140203773386943)) (node (lf 10671579287) (lf 680003) (lf 57731273498697) (lf 3277119)) (node (lf 99517145063557) (lf 7315529805) (lf 139104396091597) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 12886310976) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 1827023) (lf 110621361578709332567638062)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 14967087323) (lf 17114783975)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 15504007331) (lf 1157564758318907584)) (node (lf 53328528744465) (lf 1026930679425286276) (lf 128108608659625) (lf 3277151))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 132505178579089) (lf 62129856716849)) (node (node (lf 14027202705) (lf 139651399532616) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 53332690034775) (lf 17114816747)) (node (lf 7969714099905612644488) (lf 140200686117023) (lf 8707908163813707907236) (lf 3195149)) (node (lf 3422855203) (lf 468418346611163204) (lf 4501501009324950700074) (lf 1491079))) (node (node (node (lf 9740205143287027277828) (lf 1695926) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 130303739125925) (lf 981902380672499858) (lf 9445818464107209818288)) (node (node (lf 29138736029715) (lf 125358687682646) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 140202699579551) (lf 140754468831452)) (node (lf 32987093827596) (lf 35738154827808) (lf 131407143526599) (lf 3178789)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 13429734148749317144652) (lf 12215058456))) (node (node (node (lf 112711552835717) (lf 126456722931776) (lf 112711552835717) (lf 112711552835717)) (lf 11879702695) (lf 9076798002144061571270) (lf 2023635)) (node (node (lf 83572884127876) (lf 139653412798566) (lf 83572884127876) (lf 83572884127876)) (lf 105015642742935) (lf 123709890961569) (lf 9445881521099197104318)) (node (lf 14966579351) (lf 1728707) (lf 62129454243881) (lf 3342661)) (node (lf 125906229502117) (lf 14027432133) (lf 139104127590573) (lf 12215189544)))) (node (node (node (node (lf 1409359877) (lf 1409103) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (lf 11216124835161333678096) (lf 14967070931) (lf 16577781943)) (node (lf 17593863946260) (lf 69823350956079) (lf 59930162520101) (lf 3195139)) (node (lf 123705863954585) (lf 12027664488512367419458) (lf 132506789388489) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 117659824472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 132506252353681) (lf 508967238012370992)) (node (node (lf 3422724115) (lf 15034081376) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 69825498701855) (lf 2056411)) (node (lf 972865490711117960) (lf 17114325167) (lf 1892455) (lf 3211535)) (node (lf 11476967587) (lf 114912455614661) (lf 16040943787) (lf 1105999))) (node (node (node (lf 92919001325701) (lf 15436529766) (lf 92919001325701) (lf 92919001325701)) (lf 1062946280693907596) (lf 5503483924) (lf 974947)) (node (node (lf 3556941843) (lf 139652339056726) (lf 3556941843) (lf 3556941843)) (lf 33538661720085) (lf 1843297) (lf 69826438225983)) (node (lf 4228112411) (lf 106115624206496) (lf 9076870068535266394278) (lf 3260711)) (node (lf 99517145063587) (lf 1794255) (lf 139104396091627) (lf 109961363914776))) (node (node (node (lf 385055) (lf 13422362691) (lf 385055) (lf 385055)) (lf 12819226795) (lf 9076798002144061472918) (lf 2056371)) (node (lf 1237015) (lf 1107989974220161174) (lf 9445746397715736690848) (lf 141304359002337)) (node (lf 4362346527) (lf 6778593349) (lf 7584161893) (lf 3342663)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 8855504637150434525356) (lf 109962437656616))))) (node (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 1324114368627269666) (lf 1695823) (lf 69826572574823)) (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 123709622395033) (lf 2023543)) (node (lf 100615582834835) (lf 104465551409306) (lf 6778806307) (lf 141304224686305)) (node (lf 2214797329) (lf 97926681079912863791333380) (lf 57731139051561) (lf 3293515))) (node (node (node (lf 4630683653) (lf 15436447846) (lf 4630683653) (lf 4630683653)) (lf 468400752277372964) (lf 62127843385361) (lf 8855513644349823500462)) (node (node (lf 9731940489) (lf 13893173320) (lf 9731940489) (lf 9731940489)) (lf 132503030849705) (lf 139103322218715) (lf 8389615707)) (node (lf 84122774184073) (lf 12953575599) (lf 486445941139210276) (lf 3326211)) (node (lf 123708011454609) (lf 8486430125394151096454) (lf 1080992019110461608) (lf 3252619))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 163830319898658) (lf 1728595) (lf 141303419363561)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 1378130076700524562) (lf 123710025195735) (lf 8389492796)) (node (lf 14698111123) (lf 1581121) (lf 4353927054535982366758) (lf 3162391)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 62129722712165) (lf 15436144742))) (node (node (node (lf 110512261177481) (lf 13087801408) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 531476438915366982) (lf 1007667)) (node (node (lf 3556974613) (lf 139653010145376) (lf 3556974613) (lf 3556974613)) (lf 12148162724) (lf 6510215200) (lf 572022031244836926)) (node (lf 10805829783) (lf 140750441808032) (lf 1908841) (lf 3309873)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 139104396091621) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 909391) (lf 69826438324271)) (node (node (lf 1695903) (lf 15033983072) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 6376087635) (lf 8523800679)) (node (lf 118209782161559) (lf 137450900242586) (lf 15772459235) (lf 1157564759124345056)) (node (lf 6509830161) (lf 125907840311429) (lf 7047028777) (lf 3342673))) (node (node (node (lf 13221568645) (lf 12215287860) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 132505178579145) (lf 1974385)) (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 132503030833321) (lf 138553297944780) (lf 16980599019)) (node (lf 119307280507017) (lf 106115691372703) (lf 130307497435301) (lf 3227913)) (node (lf 1008911880453030032) (lf 40136939708425) (lf 7449976939) (lf 11275395112))) (node (node (node (lf 40134926016521) (lf 1597622) (lf 40134926016521) (lf 40134926016521)) (lf 11745452195) (lf 14698602707) (lf 9445818464107210014928)) (node (node (lf 14161240211) (lf 17046683727) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 140202833862815) (lf 140754468946156)) (node (lf 17593931038732) (lf 35738289143856) (lf 131407277777095) (lf 3326231)) (node (lf 55528894275619) (lf 647245) (lf 62129722662989) (lf 92369177608216))) (node (node (node (lf 1207006482650996740) (lf 117660629778496) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7449468967) (lf 122610110882003) (lf 549504032302579762)) (node (node (lf 3556941829) (lf 139653278580836) (lf 3556941829) (lf 3556941829)) (lf 12148048020) (lf 141302345490641) (lf 9445881521099734106334)) (node (lf 12819095707) (lf 811075) (lf 57731273498665) (lf 3350935)) (node (lf 125906229469349) (lf 7315497029) (lf 139104396091565) (lf 139648178307096)))) (node (node (node (node (lf 1597603) (lf 1409091) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 1958095) (lf 132507192090855)) (node (node (lf 1140957193) (lf 15436636262) (lf 1140957193) (lf 1140957193)) (lf 62126769446929) (lf 14832853203) (lf 17114783959)) (node (lf 7895918115861830975622) (lf 8389140541) (lf 8634112179769926238370) (lf 1157563658807279808)) (node (lf 53330676293657) (lf 1026932878448541828) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 132506252353737) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 14362001487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 69825498701915) (lf 17114816731)) (node (lf 972865490711134356) (lf 12819292335) (lf 1044961022799544484) (lf 3244301)) (node (lf 3422871587) (lf 468414498119122952) (lf 16040960235) (lf 12886007872))) (node (node (node (lf 9740205152083120300036) (lf 14362787926) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 130303739125901) (lf 5570600981) (lf 9445818464106941382832)) (node (node (lf 1677893651) (lf 126458199326806) (lf 1677893651) (lf 1677893651)) (lf 1466531) (lf 8265145767599913156766) (lf 2089087)) (node (lf 2214846487) (lf 141300197744817) (lf 131407143526567) (lf 3309861)) (node (lf 55528894275589) (lf 1695949) (lf 13429788193594314408012) (lf 105563317338136))) (node (node (node (lf 112159850864772) (lf 131954281152576) (lf 112159850864772) (lf 112159850864772)) (lf 12819243183) (lf 8191327264458147414166) (lf 2023603)) (node (node (lf 98966248267922) (lf 138554572243056) (lf 98966248267922) (lf 98966248267922)) (lf 135802505322663) (lf 9445746397716005191888) (lf 9445881518900173848766)) (node (lf 14966841503) (lf 1859779) (lf 7047274569) (lf 3211591)) (node (lf 125905692565637) (lf 14832771277) (lf 130307497500845) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 1695916) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (lf 97318524526761) (lf 16846151899) (lf 16577650871)) (node (lf 13745371906056) (lf 69823350956063) (lf 59930162274341) (lf 3227907)) (node (lf 123708011454623) (lf 12027736546106405347394) (lf 132506789388457) (lf 3211631))) (node (node (node (lf 1122439) (lf 123157382692916) (lf 1122439) (lf 1122439)) (lf 1044928033423917192) (lf 8855446076609906966728) (lf 508966138500743216)) (node (node (lf 3422740499) (lf 15301640271) (lf 3422740499) (lf 3422740499)) (lf 8855301943827497287824) (lf 69825364451415) (lf 2072701)) (node (lf 1269787) (lf 17114325151) (lf 61029808365639) (lf 3244303)) (node (lf 12013838499) (lf 128106595147973) (lf 15772442795) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 16107618416) (lf 110511187370117) (lf 110511187370117)) (lf 1062944631225090188) (lf 5503483924) (lf 974931)) (node (node (lf 1677893637) (lf 125359358771296) (lf 1677893637) (lf 1677893637)) (lf 32988906012708) (lf 53332689952801) (lf 572024230805094494)) (node (lf 4228112407) (lf 140750441922736) (lf 8781695141208057757862) (lf 3309867)) (node (lf 125905424130211) (lf 1925327) (lf 132507057873069) (lf 10201194520))) (node (node (node (lf 647199) (lf 13423370312) (lf 647199) (lf 647199)) (lf 16040452267) (lf 9076798001593970114710) (lf 1859795)) (node (lf 17044108140563) (lf 1107986125593821334) (lf 9445746396616225063072) (lf 141304359002305)) (node (lf 6509830175) (lf 4899512325) (lf 62129454227529) (lf 3162443)) (node (lf 1368103) (lf 13758931085) (lf 1957999) (lf 11274936360))))))
set_option maxRecDepth 524288 in
private def p2479660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ee34c86f50de6105c33e85bb05f6084c3134ae786820d0c0494ae5887213f237bc10f02751bd637b86710de92b663f48ad90fb92b8e3628ae18cca116256fc44908d52b7610886230ab92b6e4ff82de8963011c11444ad89620f642564a3380c228ca56cc21314892b5e35186c495ab143455d4ad38496071a568c2bb159f019c1204acd85ea0902565c9ff05c12b2635186e2958f1ea438c80048ee71e9c3b94ac586321b1a561c213158301a41204abf884618f255ec37908b11cbe3d3872e949b1b1c36082dd14992aee34a861b0ab52ae634a85150d092ade23d847d089e136255ac2ab06bd2ace0768a9b95360b823c4c78907a91dae07082e08647001438e87ab0ed60c8a558c1d30b0208b24c1c2ff05fa0a044c14aaf85960bb2556c0d302452aae07381229553072411c4aa786fa1172552c06907912a8e332845a94eb0df453a4aa188460eea54fc3790b8a14e254ec2e3153719b422d4a998402151254bc39b0a891d8615882a101250a6614c876101052a560c584e68e7b1cf40414a9387362a462818540951f043c09c4a8d81061e2c3d4873a951706441aa4a8983c220b2543c44908b52a160f782e6950707d41764a818b2214ca53fc0e314c929f621184e694f7079c4164a7982220bfa3c1c78307a91dfe0c483508baf0f542eb877e94ef112422c4a758a061482539c10f08f529c6023822c94df03b45344a6d8a4a19a422e4a6b86fa25ca534c37d08c1299e18d82fa94cb062c5304a6386f21182530c0510245297e34588f494bb043c17e4a5b81ce117252cc28906b9295e095823894ab168c32c478584160bea392c3d50e4a1e12529c051023d245e33c850f122e1b32528c38d0a6d293e07e811c949b198c2914a4b83e208fc299853707fa00bc1c94931833a24c2524c58d08460ee2523c10f05fd2916286869b0746164c2b04a438d221a8c4ef49d986120c1c35e816d029106be0d786cf07f62762520c0e705c928fe1688325061528f60638a3b8936052251cc1a1056e0d9251bc08306461db63a087a10ed928d62e686c2946707c411f4a3182d628be0588092945b043423c4a2b8bba193a514c4c7144f113c23a4a258216024a153c2a70125288e2ed850f0a61288633c86f0943f0de44b949a78d5a269a154c2bd0552024a50ec0b104f2024a38dc71b0efe0f5250dc10f074611ea50cc60709721b9250bc5030a4528563d5871c94270ea42cd83a494230c2c25086f893af1a8c36141af8daa1b442ee85ed13ad06ae0d58085035d283e2d785b30a4128360b884a109b1282e224846894130edc04f83b4940f0b84373c66d08b91b96373865b0dc9281630f82a70cad26760d2899c94071c1c4bb4a01888e11e24ffc6670d8927be12489ee93fb181c31c49fb8cf21b4a4fcc69f05f927de37f894893eb0e8c23f49f38f020f524f8c1e70fa127be19b830893db07bc17549eb8d320bf24f4c1e71269243e19e890e93cf21cc2f3887693cb1bf44f1c4cb0d2e1bca4f0c6b30d7223ea4c6c3271319277e25c86e2938b0594185830f02d227124eec33b05f9276e107833705f1276635789d78d620f9a4eac333066a024a4e9c2410376090a4e8c32505f9273e1078092939b0c543f649cb8496096a4e4c3151055271e15781eb0485271613e80929387077c11f49c18a1a14c24dfc31305c926f60f082ec937707d44dcc5f50a6526de0f082e6936b179c29949b3855e17bc32c49b183ce0abc12149af8d320d0c17e49ad87fa0fec36649ab842608fa4d4c6ad0d99269e30d86f08ef71e843bd49a587461a6c23d45598ab21be24d1c2fd134319c4185499f83ce0b9a4cec70b06cd266e15581e70485266610582d305fd265e19886990de12656281856b0a49264e00c899186e20dcc1e4498f85920b9a4c6c3290125262e107898193020cb44c4c6770601261e10582d305f1261613b898382d2024a4c0c32d05f125fe152809292fb0774173497b86560c2a4bcc2cd05cd25de2f786ce92eb0f2c1e483f5072d25ce224845c92e310dc386865892df0c5c363496d8d2e11e24b5c3a30ac125a6167896781e20ba24b2c96505560abc43b4965902a0ae44144963888e11724b0c5f50d9d257e0f585a1047925760f3882492b710dc1e5490990fe1eec48449598dfa21c24abc7fd115a167c45849558b4207bc11f49538d2e1bba4a8c2b90cad1d763d0875c8e8f1ea43a3494f82e205224a6c08307aa1cf44a5c7ab0f01252635686ce928f064427149458d661a124a1c50d0b2a15724a0c6070c7524fe25c84e2927b06241aa493b8592084c17d85610ac6144c142862892731714367493783de24d616582e69267171436349318346024a497c1a106cd24b604180570e761ea4395492b862e1b123a2c77d0e53020c394874492530c64486492785660d8a492c2af1035248e0cf81a7012524861bc845c923f17ac0fa8532923b0aec03182408baf1c6c3cd85d6923706441a847218012004c0fe471f800a1c8438f4919889e11fa48bc4a709520f9a48ac0d305d9244e00283d50e3e1e9c3c14911887a0aec32b490f867e024a486c0ed05c1242e041829b0ec31cec3d48760921307740f68018920f16641098240920b0df422c4903837a09441f1c3e30031240620f84e691ff21742b8885e91fb23f4474857111d523f62be856b11e1) (ReplayFast.packedGroup 6 0x2ede226845a976b20ec36a86d10bba17b43588bb3802e005400687ae9757005c00a800d0f611f6e36886b10daa17e42f2886d1756005c3ed4bb1859a1efa5d7c41f12992eb623b8479008a113c228801706e92eae36886d50d5e1ac42fc800c9753005400b8786974f19fc23a4ba585260d4a5d1c017002a1eb2524c05114912e8625984e2973f0dfc2304b9d88161d141d04b9b8a6e14cc1fe8392968f1a54310855a96230a3c2e4894c94271ca43cc49f38c42144c2e149a185a2092c0ed820b038e19cc17f82fb02160cdc0498063055a08e24c8c32512f60d741508761021624ea4bdc2ab06b924ee16882f905fa19c434e830904960872451c2d9168e005244fc47708f21a6c1d3489b85b20b5c1f0489780ca10ec05b489385860b1438f488f8d7a051451f488b85a20cec443c6b90611221602c80b690ff1ae44bd48678cee2682427c49b0d7a213c16b830e909f1af41f0883505b20c3a2afc55f0ce6158a41ac14707c1206601a80768ff72b1c38f87550f06174c0ec47db802a1ec23e2c69d1275022e045899080331f2400c47c18f86219a3dfc7cb109d1eb63d687da8f771ed441a47b18f6e20623d7c7b30ff51eae3e087aa8f531f1c3d447a78f8a1e9a3d0c7cd0f411e5e3d787968f0f1ec43c347798f761de23dec03907251ee62098a1287cf1efc1f347698f7a1da21b9c04506e50ea620983a8874b104c1d243a788260e9a3b7c7bf0edd0e8620583a0873f102c1cf439d88160e721d0c36b07410e7e1b5839e873b0dac1ce43e78f720f9a00bc01707cd003600683e6802b00541f3401991360062433c88f0031213e44f80188fb71f6c00c4835909e006240cc86700311fee41a80188f57222c00c47a9912e00623d3c89300311e8645180188f2f1fec00c4787903200623bcc87f00311dbe44380188ed3221400c43e187c200621b9c37300310dd61ba801886e30dc400c437786ee0062393c76f0e4d1d3e3b7874e8e731dbc39c47318ede1cc21eac79707a9020e3cb8082800b1e84002475b8f4e1d6a3a5c7a70e951d0e3d387788e7f1eac4f9471d8f561c7239ac7ab0e691cee3d4873a87ab1e1c1ea42c78ed20b1a041c74301051cee39d80828e471cfc04140058e460012393c7270009292e0068a4a94231c345884781881e1e020d7c371035d271635e8a109323023c4e24975932225d24d7c343135d245e1bb891693470b444d14ad18b462b4256ec69515b914d62ca8534942f15ac50b4a1386e6284a4f7c2d113dd276e16889da937b0b344de49c78b3e271a4aac06912a918562078614885b1024216438786d20e1a309c40f0c25131620684c489871034261442b881210aa5c4c33b1711287620b8a1c9463105451849b7859a26da1c9c371072501ae01f806a88871044221444188221102222c411088910fe208843e822f010408b41158082045210ec0430439189e20b86268437010c10d421f8086087a26cc41509b111561ba845487230dc41c8439586e20e52312c4170c4918a620b86288c57105c315451786ee145a26dc41509b5135e20a84d687530dcc1d443a586e60e92316c4170c590e9e1b983a6941b10545064b9986621c0c1b24b978c0e2e56281854297272a8c3624b9186621c141b24b8f8e0a132c27d4b8d86322b5a5c5c69b0746156a552c3a315491d063a08082942b001450a874897131a6435c86f88edb1b8431d828d0dbe18ec0b1829506431db41904b8788fe2e16339853892970f544a587908e3b1c740024b8380b208e25c0c37d076d2dfe30386e096fb16142c588ea96f7027c1164b7989661be25bbc37d07692616058898496eb14440e34b738cf215725b8c66b0a452dbe08882fc96db039c565c31915951c6600281d90e321ea43aa45598ab20c0a5b5c5230cd60b8a5b4c4cb086e120427b4b67856a0a8c0494b6584960c225b1c6bb06112d8625986e28f3f10e427c478187aa184c3c087ab0f3d2d7e259847496bb1a7c08982fc935f1a6426789af16b719f43794a9b81ce2a6a5acc499092a1bca5abc401080609725aac04100861f3434c830296a719f417d4b51864a0d725a7c01b0e3d2d36087847694e329c409e4b4b85a2010402182f896930b445a3c6bb168b09341844b438d461b025a0c7cf03a61f9a59fc0e702392cf60738a9c9677074c4754b398cf214e259bc5eb0a752cd635d85b70b721bc433b8308966705241854b1f963e08b2598c4c1097e2532597c45708b12cb61cc8a48965714342c8853096531be42ff8638964f17ac0f5853a964b19844944675882a104427e447d86f229da23bc4770cea11f2591c66908b52c8634d83a308f92c7e02381349443164c298476d8eda020a3a0c7a10e810c3630d8a2115750c1e186867d060d2c7634488629637074c4124b198932126c1854b178d1a215a58ac5f10ca90e5e1b8839696270c645594b1189da069c49189d50c3e1bd2587c0e708b52c360738a869617074c1714b0986321b12583c31905c12c1622d851f1607199436044578cd2115c2924b01821211e257fc0ed08b514d60f5850d0a692bf6087847895f7034c09b49cf85fa0bec08589ce95f3041c0994af7841e0bea57ac03701f12bce18d85ff0dc12bc624b849508e9297e3448a5e95df03f42344aed87f60fdc1e14aeb865e0cb40494ae981da2a1a4bfc2b712fd)) (q (ReplayFast.packedGroup 6 0x2dc639e87230e3a224c06a82e096b72dc416f416b82ce05ac5ad4d4983fe15226a3c2930b02074c1134d45992607241724d43897e1a4430386de9a5f15d46974d3f8b9234fa6a0c28f1622253469fc6a50d8534f63058603129934ee0158037047d27f6211857313f934e60c584e29a6f07fc2a34d35888e116a027c04f084e34b2699c31d16fd34c62b98d2f8c1218f205dc0bb020534b62b9839b077134ae2b4868f0c0e2a425cbc569172d2a4e3488607152534a633186c09a4f19fc3398a7296b72d6c17e4d2588461392691c31306a134865bf86630a81347e31a8baf0d521b8268ec3530dca277c0c2860b0c061aac5d784e0956f11dc23d8ab70d0605dc5ae4d1b85f60c6c3724d0f9a1e14c268ac6a91a29346622484669a2f0c741478352980f171c6034d158d562532689c6690a81344635586de975f10a45d74a6581c22992687c03b072534361cd85408b1b108c2c6863c9a1712e42704d09832e0d4a07dc67b0d9d03de07b800901f5341e15b83669a0b179c36781af0cf214c2681c3fb0a7534060f683e299ff078c0fb83e299fb14342b04cfb83de0bba4dac59f136933e60c2835099ef03e409c4cf58cbe112422685450e3a33ce3bb839c99df09ec6774cf183ae0b8a5b2c2d716c933be0e18250854f0aec1534ced82e604521d8c3b10c7933ae01b80f493a30b444e8473580de1cd439e4ce9873a339e3a187828e8b150c2a082030e8a0e7206fc4370799012602480df0245289657582fb05fa08645124ce585920bfa671c2d305aa0dc258ac2b5086a2c52670c6c10d4a1a9c3c44cdf8cf611d266ec69109721b7a5f3c69108ce2f9c36f4cdb88c22fec1bd894c99b30acc1b34cd78506086a66ac1f5166d334e1be858719a314843348458999f0ba417782cf059a07d4666c1f90f0d332e0888451134924f6149893c999310a4663c19509cd046e22486910972116c234811b09c53316286891e82af055c0b084e299871d3c3cc4cc184de09a41134cbf83ea14e265eca5302ae298265dc6690a8932e611381ff05f531de207840b0a02143463b88c2996f0ed44524cb58f06141c38f4cb387de0f52658c28b063a0d3a3cec38503aa29b22eac1cb0e390f562ea83d50f3932be22584588c1f183c3704cad91322532655c19306a90ede02883b69953180c3704ca786ba2d743b049eb866227aa652c0510771328e2e886c09943102464fc40d09c1327616787ba99370db41b4845899332984091846100920e1a64bc409081e18e262fc50718bd32562e28a630a71324e28685930a653246616894c991f034c4904c8d917e22444a64c8b86360d42644c6b30da127d634d89f4990f18042a04c0386ce300c1b04c8583261c8a641cbef024132061ce854498ff144429c41b3845a06cc1154c7d85ce07d44154c7b8316047263cc20704552fbe5f7822a98ef1a2c2a04c0f97fa303c2e7873e81ff035c07f811c98eb0b2419882fa98e7173c2e3851f0f121c9c22680d708b931c6546842a98df233400b800d002a1efa5d1c6b10d5e1f840068ba28d9b179c3664c6d8d5e1ac45d54bb998d62ee20c3c04b030e048a5ddcbbb18cb17bc2fc8c6498d7179c2f98c659192005c006801500312ee647588c10bda005c0068bb89887310c6324c69908a179c4204c438bde310a633c68d1415319641485e7104916ae2d5855a8fb71f6c40a4c63832e0d52630c2931029317e0e685228307060c62ec15f0239313e0258c4e97471f8435786b11745316e0c784e6979b18fc5e684290e793166113801f0455315e38e871f0e7a18143c14c5584d21b82629c0510451314616482e8989f064c0914c4d8dfe1c2c473495992b221ea625cc4911f21c1c4734c498dfa1bec4714c478812103c31e4c4587d61182621c5f511d531063b98386987f0dd41bb8684987b0a341368271044e147c31d4c3b881210342724c3987de118261bc41f09c130d6014871d0eb130ce385870911c530c65fd84c2985f237c0fa8822985b0db4615c36908b92f4634d859317a130a645d8707118d309e612887b0df621da612c6ff0e1223e2611c8490dfe20c2610c5f50da5307e3c884c2983b060460dc1610239306622584b70925305e224844d142b28540824c158e7a2edc38e4c1382b2056c3714c11881e103436f4bcd8c7e18ec20f8bcc981f2ff429383830e7d27ee4fd8538980b20046024c0d8d5e1b4a605c1f305dd302606982e8980f173c3c14c05801a005c00a879698070cbc1544c018c0e1a3c36f4bff89ca18d43724bfd8b8e14142914bfb8896116a5fcc63d09be1b925fbc6030b8e18ea510c38914410afe0468085057d2fd635785e10da52fce1b38361065e1d825f8cbeb10412fbe0ff8bed81fa0c0a5d5c86d17552fae2248bda97d310cc32c4be7873217fc2ad4be5863a0c7c3914be3885a1c6c3c54bb390762eca5f0c5b70c4d2f7e42a8017001a00543dd4bdd850206ec10e4bdb81c6116a5ecc28104392f5e0fc8a5097ab07d41734bd38ab61584141862897a30e8c2868a450ab60a0c314821b0b6e06ec2994bcf86fa14925e6c6030e7d277e34889de979706442734b7f8d1e2dfa5e4c7230e860e7a5e3c5030a892f161be8a6c978717bc36a4bc1896e12f44a64bbf809606540914bbd80a216341164bbb903e20a42f68ba9801a2ea25dcc0150f4d) (ReplayFast.packedGroup 6 0x10043684e6985960ba26cdc31306aa0d4417282df05222f94074c0e9112533c60738cf11b360b8a5a2c2cb1689399e072879c9ccb18c430584e709c206545e04e638d5612dc36f863109c104062f28812818704040614e618e3a1d663ac82069a5334a46d185231cbf034c72ec1c905dd221e19588869cb733a42a04dc78cfa371a5bdc0a516f5396632b83f90ca1395e2c18e5586fa3672729c2cd1939394637182710dbd1e8e04187a29c9f1abc5ef4b638b722d8a726c5dd17bd392e2ee86ce960311445804e498e821d340824e4783a2072c38f421b8d2a157c2ad86790a2a265c6c6821a9c8b1cc43be4e438996120c27d4e4183c207cc3df4ad385ae14540ed8ad29c7f187c3284e3d8be2177c6374e3b82ee136271cc24d0bbe185c2e14e378cfe14c271ac57d0c79347e2048d1e99eb0db467a4ce986d633a260bc36d182d268600889a094371a7c50d4d1d897234723b6cc110ed9350614b8d40982b30b460a41af881206ba66dcc2d19b533d63348cf498af103c62b4d85987636126fcc313151530f62c08c3c9bef1a446fb4d3d881e34f25d7c409175d12d620684b4966310345984d438d221b7a5e0c40d178111ae349846a99d310346744cad8d56350a525c8c71959260e6f78982946728cc5254a1b890a286a6d7c5951b5d34be1468d2e952715a4549430d8d2a0c325c1c2ad17050bce33b82f294eb15b453a4de78b42379a6efc5a11bbd371e3818dc69bdb1a646f64d618d2e3582539c69f14e52a062868a8098331aac60c4a218a1a2882045c085011529e634f8a789acf1a7c6fc4c6b8b2e359a595c5e7165531962f28c64989b17846354959989a25624f9c6b513e538ce3848bc2968f144c5a34ba9903e2ea26d4c6bb1b5120661ff88188f7301143dc43a9808a0ea21d3c045074d38c63398035006614e270bc8d1001a385a643c44b089a1c9c6434e2f83860872643c77d0f120e746434e2d8aea0a4c11344db892a136a5e7c5030ada2f3a715c0d3027138a63398b9a9c4f03cc712c1ed05d5388e126830e9c4317943674e1f884615cc1da4e1d873622d270dc3f302a5386617082df01d217521c0c38103ae149270bc8d1002e00543d04e15915a36ac46a41af8c6e06ba238c47308e20f12709c177093a1362193c327061e06f41284d138ae60e6c235cd1308d53846109869d19f9383e15b86349c1b17d41304e0b864a381e16882fa970707a45c14de38d3e045a4b5c59b0d3a084c1d1896b0ac20adc1528e06878311fc1e0847892d7084c2cd8de312d533a625c84b719d128ce2d08a329bc71a0433982130b36378a67ec59519f938261bc83b49243140433489210a6d366e0e78d9a85e71a0c179847e9c0f1a047024e01864a1acc70043a5808a0e92702caeb16ba024a035cdb300d608fa701c2d1041e0cdc17d4e0185a228fc08b82fc9bff0bec34184749b5715cc3038daa9bfb002c0158d3b0072090c29b82750a1a087a6fdc0e314d12f1e2b68bc69bf31144088847e884b10940cc84e6952f15b42818a969bef12e44ef866508cd37d617f817305f537ce35186de9bab0f6c6ea4df183ba07b41ba4def8082010c17f4ded841e0d0417d4deb847600b41204059855a01646f4c1e904851e161698784997732ec2354de780c20e341e34de584260bfa08bc0cd022d378e6e582fb0482019c5754de18d1e0c7430886e09bbf01846eec1f10485376e3518b7e9bb307740f687a09baf1eac4bec2cd12f937561f284aa9ba717344eb4dd18d6636b26e7c4b91b9e181c0ff8d1a9b9f181c3488dbe9b9b0e8c1e44dcb807e010c1204dc9864a0d7a6e3c3330c3e1bc26e2c4bd0dc5370e3478b969b8317343604dbf8a0615a42a14b3980d2090a31ac067048506be5d786350b6905b62f381af16721b3a08bc16d022d36f626486b70de536ee169821705fd36e609b802b027536de01783969b6b0b4c1b94db3847602b411f4db186320c4c43c4a7985aa29e26d7c50d03e2077c1b985609b5b0b2c185498985260d3a17cc98905f136ae1cd86910972150433186de945f059451745638d36166c1d18562992b32546d14da98d661af46374da784fa0a040e34da58bea27da4bcc1e512f1368e55186c09b431c0c198835e9b3f1a942e586c29b3b117433485209b37147c639844b08b9366625b84e29b2f108c2704cb58a0a32d26cac6070a850c0615b82a515d6024c08583009b2717343634d8d8d2a36324cec2ab133936460a684e6944b1a745124d8f86322b6a6c6c62306661bc26c5c3131565362604e8a369b0f042c09d4d8584ce139c27180a502c61c8a6c1c75b0e4536060768d7f86fa281a6bec8931ae135ee13482650a8535e61098d778d3a0bea6bac2ff0d0625b24d3c6fb0d2a269a6b9c313121926ce38389b29adb073c0eb88931ad935c606c82e09adf073c38f4d6d85c2036438e4d6b8d5a1bec3684d6981da29aa662c5911989359e30b85131715359615c823a9ac7038c5db416b86621a641b0835f02d6287256ac59115a9358626587010ddd357e30d86950dde05dc37849af821626ba6aec39b08cd356e157865096230a5c2e88b109ab305d408a4d57899611d423b867b08a204540b986f29aab125426c4d538b9607344894d5187362b7a6a7c6a70d89353618d817906b9352e148819906a912d625d84b51299))) (q (q (ReplayFast.packedGroup 6 0x33ec4be82cf1d5e1dba670c69b0a1a16542ad4b8791822324584c5cd168520661658bd48b570c5c2d5480193d2207a12fc25f100116ae7588eb684bf097c42a446588ca151a12fc5ab1d26097c584883a84bf097c40f8ea9131d097e2d5825f063216ac4648413082a20ec40c80d3018a032c74785c50b9a2a1c460881f08c222e40fa8379170d206641d80b9103233844604819859e2062670c8c90b56162c44184070b9a317c73e86c10e4e198c67083830a413a3e0788e8f0fc1097e2d5825f1d4a21b416c887f1d6d3a962d588c905260d3c18d825f05b20c2c35086c497a71744363425f97a620ec04783dd029225a412f4e91882a105c35c832b0df12f4e2d58415082e0c647488ad70b55275e20a84170d123a4240cca83103d097e2d58ed91076097c75889d684bf3b6441d85ab0fc2206412f8eb490330724182c3191481097e2d586a30dae232440f8ed904be0c14462881916fe0c6c5b24819844220ec2d588c917a6024410e86a3118a2dfc40c831b05822cfc42a4bd381ce1f8240ccb070b550c163f083050d3a2152182c5ab11921734460850d0a7a17242e8858b11a21a8c344862f1106104c1ef84170aca2f4c0ff8593114e01441158295051a18cc31b86e10dbe0ee40b18b311739097e40f85ab0fc20c143508ed91076097c144825b0b8a3a9a12fc5ab11921ae4182867901123a9412f8edb0b9a20644604edb8b561a84753c3190d853a962d588c90b16234433886790d7e18bc20983df07ae17142fd863b0c0e23147538bd303fe164c752822a9db30f740478149018e314442a4e8f9d1e16aa76bc18906a53b5619288549d9f0bb475dc0d308b516ae2d58854864f0b2c1ee808f07be25a449a81491d520c9c1854de3829a138a6c1c18f09c916ae2d5881e967f0bec6f182f88b5716ac43688cd064a1acc168830b07ba023c59f81489a3b12e45054b3f8b5621b446682d1064a1acc1858221012234722d5c8cd10aa2cfc2d54d1d819a24ea59fc31b0d660b44184830b07be0f7418d82210122023c0a48013019a24ec12840e981d20b922d5c8cd10aa23242d587e1127306245d242079b06081a2d5c5ab11920a4c5d2834f1272120c59f4bcd829a116a49cc939167f3b3c45c4939882610545a645ab91920a4c2c58939167e22f41a382210c5e220c2098407082a105c3598b89103e234438a8bf91a3a181c45c88c5021e1a7c23b847f0d9e121433f85f50b5524e618d8d0911a20b44359830b027e0c7c18e8347119218bc38a858b117a0a4c4418407183224e45e64d09882a105c75d4b3f919222f41498415082e1f84684831b167e3aee35686990df12cfe4648293117a1f840cb8d0906360d1c110862f01221c5435982d106160c2475d883b103e24ec07e8b3e9d771acc04786d10d9e3aec51e8255155d3b4e0c88ba49da30d4c1a78ecf829a2a1a40cc8190a713b363328c009d7b111c2344e958972251a745c0f305dd06e628381b89b4303f423648c99d7a23346d08e95082e104474588c90c9e1c3443687011d562342765c2c905d53a564648da11d16104420b86530c9e3af474a88549d93041c17f4e95882a105c5c48e950e253af66d08e8b1192104420b864f0e0e3af2763c6630a853afe34f8a5c9b4336844668ebf1d162324762c7071d871acc3674ebf9b423afc4664ec18df61b3a75fce8b1d7b1acc36983dd07ae12aa75dc2cb0122023c1ef83090616094451e81bd05d93ae60fa8aae9d6f2b5c4684e73851239ca6d0c415082e3684748ce9111a13ad64688eb19d622152759c37d15c53ac620a8417171136866d08eab8d4624aa6d0ce8b1192104420b886d1b4220042cf85990b460ae446088c5114e1954381870911a223343518eaa9d5f07a401882609d5b079c1774eab8d8a0df4534899501a60b740e482ef10753a9e20984170cf219c42b24da19b422152752c051114d3a8605284e69d37074c6c74da190da3a843f08e9b117a3a9445c881f11920acc6d0811b11a13a962b3886d1d421f8474588c90826104420a841708c6359c752883b0592207c1598bd50caa3684460870911a2399c46686891d261b042e985cb1d4e034c1778ea983c207cc3b74ea79192358c2b38883080e2fec534845b12261cfc45386690eee165c1ce8a9911893a9640f886d1d1623242088417056619543848b1311993a8e13282289d3723242088e8b082e3a6a675c98f19d63142750ce8b1192104420b8ea11d371c3474d4ea19d16232420884171d3622f432687030e1223444668e9f11721a8c6a64e9f8d3e3a7608789d09a9b12e44ef8d4d09c53a6e74a86549aaf1a5c6ab4e998b8a2d0a74bc1c9131d3a56159881e8ceb069433a4e93882a105c3518b8911a1275e468831913ad35962cf81ef1ac93a2e1ee83df17763a2a748cb8910a93a3e3608e8d8cca2f6a745c8cd0b8a105420b885517122d0c4684e8986563a1e37f86f49c2b23a470a88de9d0b37d470180929d072df44054e81908216143f94a4b8c1a292a73fc8e903a6210a73ec58103aa0e142934e7b89960e9273ccac70e552fe65fc83529cef0c544254e75841a2b4a739c31b069d2cee4058b3b108939c642282930fe539be2fc85e5002d39b64228b7f108515be736856f11d215d4475456f8ade16044784e6d900e202c2b488088a4f17342934e6b8d9e) (ReplayFast.packedGroup 6 0x27724c0cf09043226026fcc2931bf13c4616a8ea8963b3c443448d470fde1a3446e8b1d1e2f043c34389d09e2b03b420b4d3b842634ec67e8db505fd3c4e10982f887732e741dc4f118d1221ec787c6611ae53c3626a80929e1707dc29c4f098342066c0494f0783a63b82782c85b1e07229c4284d5b8b32356a780c6b709a21bba220c50d0b222cac5c5864f0ca226b405a8440937307ac4dc4eff802a1eb277ec137027a0434031809285bb197c32e845d05ba149277dc00d002a005c3d349f3849a27ca77cc8230bca3a3a375c67d0cf60bf437584789def0a9c4834ef584263bac04986810c461592779c8c515c93bc632780b50ca10ef656a85e716560e941de8d589ddf198416f4eed842e1582775cdef1306245a4e1c20b1385175633082e105be009406e85d49dd301940494ee78526163269dc05d04260be417f8deb1a7626140994ee58b2a28ca771c05d1b7204e44c2803704713b8632e837d0b0e14924e6c9cd0fad01ae1098a7912d601aa6abc4811aad2d4e109833116a61bca76fc6ad0dfa1bba5b9c61b0b322dca2b2c5650f7215726b0c5990c36157a5b9cb731ac13b7610985950a1a14dc0f88daf1d623aa25d3c4810b360e8c5d3856082d71bfc356816a9db70c4c43a4ed984c624b276ac5e10a712d9e345868d11ad1b0e32d866105be2d9c3614deb8d02084c2b08deb1b6911ce2398b889d6b3ad4475858311613ade19d82d106053ad62c4857d11593ac61098db519f93abe10780929d5311443424db585aa36d2752c7051d493a9e1d083b49d4b1ae44f14b0781c22c1a749c48109f9355e1d18d56935312a44d44e91801a005400b87aa9d1f005400680170f813a2e53f88b29d0f163c2c288ac9d0b10b42704e778e06186c4cb4e6f802a005c00687a8935317cc4d4421b8e060e8c30d8597043538e630d8d609c0b1ab437e8e0493bb0b444ee4e058676278a6e6c047078936a637e870111ed081e115826d040d356630d85970c9d351e32f8b0e9a1307fc6a34d058b2e2aea670c6b919c133ee00b877899c30b443424cab8b1e162c4584ca78b2228920b5c16b132d2d9e0e48b6698b707fc601c31b05f12fce32d8a348e8f01bc08287470e652c6e58d87f0975b0b643e04b879ab211d25b3c5c50a652c2e149835495d7196c362408981123a124b5c08912d525fe044897e95cf02247374a2f811228ba180c089060105b6044816c956f02247024a5d81122ada512c0891a0928460448a24854f022415349d78112329a4eac0891805273e0448bf2801b0224006401581120052451c08911451d860448760934302244d0499d81122eb200bc089002d26460448990931b02245754985811226124c1c08915cd243e044890e926302244ea49238112284248bc089139d23460448b66919b02244c142a981120aa2464c089122d231604489309183022449148bd811226323e2c0890f89024e0448092917323cc18a8874914f197c482488380c20e2c6e6486d9cee218242aca0d08f10e3e2fb838e9077016c1c5843107990e3e0fb838f0a75207e0448b19002a00341f38c3e80d716540354801811225fc1ab811305f11dbe2e3894c80d714346d78a3300d502be05780b50481127e24f86848ed7144c35d8e38882f1984585441581fa2742209c5810a450f76621882b0bd623da1ebc8d50bea2082193c0fd04bf0b4417f408993ae0222047c2c915090226044883b1002097a044c32708260f74047841507ae36a457488b901120c6c42a8d6705a22cca0dac76b148219b40da845d00522dc414b8caa880f1a7c1688a5c81132ba445c8415082e1dbc42a8b89103e230407688c90afa105c20a885517122344044886d069e0b8420386670cd61b843198520903f23444648b87118a2dfc3f0c66712191dbe044831310d917f614b8352880f022443688c91106101c20a841705c20b941a7835110aa199c0da82c500520a5c1478b890e3e1c8c60988d08b6b180c2da441183320f7e14b8354812310a462d40899daa0c9c46684110122022438583df117221543b788d10d3a207c46244f581a62a1a1efc4110d3e2152044c7e111921dbc46886710cee0c9c46686cf0da217141ef883b19c21a6c46285710c0e18ec1448363011e02240d481790fc2104c20a84f501da293c23b43df919218bc12f83df07ae2a144cf85fc81231dbc04888d0903f23243038571117a12e466e86630cca150c23481ff01fa0be23b7c327119a105420b8e8681231044338867707ba024404783df06120c2c3b7825f064e23341ee808f12f626740bc88bd0292033440f893f1171207e4648413082a11dc2428a7d114d104620888548edf094400981488ceb03340a445ab83da3a2a208c8c9064e233468488d104be16ac46286070ae21e142098411082a382c0ff8dbf0a86151c46086630cd2300433a87e1103e359c179876f150a0bf46f3883b01fa229c0738a5b075e047a40fc3271c02233233ac5ab118a0c9c4668d0911a2207c45c84b9073622f4453870b090e19d240fc413082a043c17982fc8b57097c209841704260bec3408564864f207c46885ab10da3a4440f88d10b5621b433886971172112422d8cfb0fc203b4193883a99f7207c468869719c32fac45c4b8784be104c20b8ce0903f2e1c35185ab10da097c36085c5103e0aac589883b150a)) (q (ReplayFast.packedGroup 6 0x1ae0358b670d1621746a387e9021e297c34389dc80d7351c3438b1d040e01ac16e8b170faa1fd43da84cb0906289c22083a10e0a06945c784fd07ee341c22144418906132c30d85990e0238e45b989110dea19ec1408a2d01250e8616e8f0f10950b760358b1d0d0e0b7410983a10996110408784831ae911063438b1d00d60b741d084cb0baa084c5b98d4708821faa2eac70516a511066a384410fce17543f689cd17e5175603583a11c0a2c72220cd470d0e0b7403583a1163a196c78c85d5042614342658ba70d5a1bf476e89a91dca0e4a16ec06b040e2c743468d470d0e1f3c401810f0996120c4b6406b80d61a1c58e8b171a8e1f5410387f5144e3c1458e806b1a8e1f5410387f505ba1ed42ca850d15ba3c24195897b10250b76035844105ba216a220c06b0d0e2c7458b8d470faa081c3fa8a271e050b7603582dd10da081c3fa88610a1a1654361406b87420b7458e8d470cb61a1c22082130cc20cc417c8b4b05f6043c035867d0fda1f9c73b8319146a1faa330c4410742198408789a71e25198616e8d47139a0b746a38aeb0fd911061d082dd040e351c34387cf101a110474e87f687432c7419d8d470d1a26743f142dd8cc21a1c58e8b171a8e1f5410387f50f6a1ab416e884b0dfe36347848381066a25fc1b3438194723c3437942dd8cc21a1c58e8b17040e1fd41c0885f1a8e1f54513885110b20b7452c885a87031ed4356861b0b321bec6af82a71cb23c04726865085bb160c32e83811a8e1a34345842306fa0b7420883a0944f12141d180690b362a945a383cb07ea2f7c2688a2694b314342ca89b91025198658e816b0cc1269e19d8b1c93031a041098ee51d61198658e833b130229640878207163a1a343458d470cba3c4c4d387f71016201433088070afa2c7c3fe842307020c4c208837d07412c7e087848516422af625989468cc3081c58e89a7021e3c4c40586ad0d1a1a2c6a386610d0e1434189883b0ffa162421182e101de104416f83a103920de429c84e10b8a12cc594483b890a20ea52cc981163a0cec4cec68d040e200c1098b1d0d0e3c4c5a58785020e042c3d58ef5170620824c0cb1d040e351c3e789810fae1bfc1988ab50fa1260658e833b1a8e081c3e787e50d1a1f8c3ec8b1d0d12198434389a70fd60c4c4c087e70afa0b8407780dd08220b7c0e481cf0fa22b1c3958053133a1f741be8aa0933b084c1d185630b36188c2b086810a2a2d54181811102261eb40498061055a08f24c0c50d0b2a18864dc87d087430ed41dd83a11c8a014a103c621040e2c944304207933a081c58e868706622d2c55e8b1f021e0bf417c89810cfa1a0c0ff8e77143632ac33082e101a604cc0238a5904552c7e346862111b62bac55ec99d0d1a081c3108f170632236a4cecd470c422c943f64759807214da310cb1d040e1bfc356816b0c423c5442d462192c2204a0b5c331169605aa239ce6b077b003400b8efe840f2c746a3865b040e0ef423984830faa38144e685d58d8a1fb2239c6611e1e11cc494887888e73c3c1de82071a8e1f5c242886908e63c1c43944739e1e0ef41038d470fae1214434858f10e22194346868b0d121984286847305be17543ac81c9102a1ddc21185f50742382429c44738d12197c3ac845b029a29f21dec68d0cc235cc4374207963a1a343438473040e0ef44378abd1095105e2658edf0c42105a1dec473077a081c330899d125221824cec687163a267455ec4cb021e25b64b684770d0619ec19d8558933b1a3446d84418cb60c5436243bd840e11cc58e86870d5a1bf41de84cb0dde188431184170082043c4628e43094e12a45ef441789961bf44b68477089e01144628e43095200344ce43bd840e0c4c3468417077a235220bcb1d0dfa1ab434689611041081e1038f0f10e6074c20b8ee110d1105e7878871040e21cc0e9858508e61a34437884b021e2c7432e83a31642349c2598d0510ee105c069852309c613840bc8637163d0ef60e98eee840f196c1de820710e22af422086c510f111061de820710e22c74239884b107611044344abd963a11cc425883b10d236c4220c84b021e1a24220875990ee309c65344418cbe108c22d8a7d09c2034c0bc84b3026a11dc0238b2c840f081c189844115d62182220c50d0cbe198416f81c9102617d455e4207877a1434239810f06261104103888d11ca1d6447185910d85081e220810f0d16198410385190cc20b7c57581c907ba2a0447b483b821e0e8c50d8ccb0b2629145908b47089e010c10c821709aa0dd4049883b001911060878b1d0d5a3424446875911c6312430d84408eb31a2c33082930b162c2c170817901a604d402389890baa06cc115826d0eb1342635f810f0a1a1464345865f0cc2081c16f81c907ba2af655e8538840f0a4c2c58b0b05c205e40c2819901a604d40238989188e06cc103490d82f229f21dec68d10de234c48683bd15d6236a1decb1d0d1a342446c86fb0779342634688b70a321a243308b0b030a06644c482df146e07241eb827119263b9c454490d862621ba220c5e7088111ce1108d4708e61f9c5a08d470faa1f5c58e86610d0e0b7c4e6833b05a2269c17d8d090fd511ce6a387d7163a11cc78c866112193c6635c89cd0fa237e637e896088e7351c3ea868d0fc62c7434387e51bf21fac30d8ad508e6) (ReplayFast.packedGroup 6 0x12f420d847f088e11641bc83ad06fa00f42a2854703e214243088c8c88db2f742368ef51e0b237422482c91812116a5eecbdd10e211b478288790d463bd4362886f09721124783cbcd09c53c16432886b02323c1443784b90892319c27184e108b611640ab80bb031e052c1f587490e9a306439f87410d523942782c69f1ddd2f665ec8ce497bb2f742368f0398a23bfe07880f30f8226dc4114ef588da04bc34f82c9021e339417e8281043a06ec1734bdd88da04bc74a8bdc9ddf0b2417482e702523bba5eec2c905d20b9c07880f302523bcc34f8ce517ba0bf2779c7ab136e2082777cce5037621b2717c2d104be2f6417e4b7385a20c2417d827b84f638ba236c46d16e620c443d8ee9971a21e25b9c46d1b162dca71dc34b09c536ee1b5836d111212e42334ce7884a138c27086e30dca061420d86111a2911b6236883119ce33f6574886e82071d340814ce7825e1a7c0878485074e21a40768a6f08c2116c54e887305a21acc40a8379088e07246108c7f08fe125471d832692331b4c36885e70e2911b67748ee51232043c42a8919021e03f47778919021e33f4085804101fa046435989ef0126025476e84b908da0dac205831319ce36ea777ce4310793bb6721882092332464774c83f11ce35c645d888d100a32c61898d071a1232c46b8491992323b966c588488387070c1934919923204bc08c8ee49a8f20f445b888903220c4c6838a8b06a234246a34ee59dba329c7588ee19b16210a758c4b918ce3934205844909721b943088eb109c53b766c5883c9d6306140cc874108b61d3405d4e9d866e0be413d83089cef00fc7744e4d99420c7c25c8a8718ce138c05d81991c8b1d2c5f24e198bce1674299491985a204bc24283a70d3e0bfc17e8281043a1acc00989189c0b362c3f94cfd9b16204248cc69f03860c6c19c8cfd049624641874c7f8bea31fa0e1c30303860c2248cca0d12320522680cd8b0f5d33f648d896d86262042193c303061209ec10e412f8d3a0c9c1648def12da084c67282fb1bea043c0838129025e3bdc67e8565050a18a470281dd1a01381634e821319ca04a47654cfd8a2a38941bb496d92da21c443d87f710d60c9c70288790d4633f443784b91486138c728817f031e0c8267ec69d059237bc087848505fa2b7443483390b1e33f41778ccf039227344394e059c0a0c9a6fbc0f101e61ec24b6cdf7064e25b46284e0983e61f026fbc3271bee382268ecd1d062e3862721c4b918cd386656b8d1d9a3a236a704c3271c0a0c9c164869d05fa0c6c56e8c511c0f03c407987bf062e246a702cd751bef04a46284d758d3a2b744364cfd81e203cc1b983e106ea2c72436c2c91bde1acc628874f81e203cc61f43278e9e0c9c418887b10e221b4569c86f0972084c34e8aee90db084c34e810f090a0bfc4348981077303b45348872864f1d3c109869d064e20fc45d888d0f860c4c5338d75074a21b447182d104be0bec097831b06a20d3c144828f0472349c0e480e8864f1d3c1dc884904261a7412f810f064e20f2554c2130d3a204456982d104be37bc0448107096b2e0c3d743b984261a7418983b914ce0e9467e8df711421f3446e88b511de21b40c8858311f20d541a889011a4a10441478289063612d47898bfd025e2aa2645c19106a20c6c7034aef93be1994577825e864f12e41938c668773043c1dc8f13030a322a6fbca6719ce0ee424449df8972084c34e89df0dbe0c6c2ff82fb0d021592533c2130d3a01a42cd89ab0482072414482df069e0b0453343b984261a7429e8463021e121453c8f1305fe2b7418d82c1069e0d44170828902f206640698deb02661664023805d00320ee43bc4d75821e097a3a7c74f106235d45594dbb9a0e34246dd8e510e4536ee68386670cca0b8470c84690e9202ea6bac74f0fee20c46d889a98d6620540768461153a0de40e989a910e51d3e3a78b289ae3349c1aa83511a8f0a445f24d2782fa06343914d099c8e03a2683c2c51ae12ca641f8b2915652d56610882296530c4c41f474f8a7a046459483ab090a362c424883d0972329c633839f0efa1d3c5aa84e299f314142d7852299cf0c7c67c4ca7897234625e4c40b17912fce1b58df711112e9e25c89df1bee29dc27086a90d560e7c1f58ce6971f0b140814b558892061405d845a96532ca45aa8b7390922d9e755884696ab36c45aa88cf101e22d40c884e315160d440b18425051628da5aacb5515ae20325aacb8d032222744658b0b1b3623dc0e481d311da0f7454040e981d20b7a594c6b31b161fcc40888370b1e06444248839106610942718a7d097a21145968b5310822ca46104b5394d2273406d80eb039a1c7a596c72317ca0a2c1a94b2993522c961fd899c963f1b4436985ef0e292c7626c847e95bb1a746dd4a598d3a0b4412f86b31bde085c61f49c993922042516c7f3062a2032513c1d3139b0df45978a6893532cac38a8960934f0614271499d9656179c1c9803b15010ee62c48423051e0ee24b6c69d01e203cc09487c1042e3392436c2130d3a16642b0868105fe37d40978ef690ab3a5440146c39ca21e0436f46618d3a086419b83028bab114408880d1141a359a1d0c2d508a2044442a80d085bb14547764207805a00ec1e340458996043c24184790cf611dc02286fd1dbe278c1428ef31305)))) (q (q (q (ReplayFast.packedGroup 6 0x168c715897503da090a684c3a907563af445b888911ae2354281856b1be2034c079819112ea1eac23085a30362116c27383eb070a321c46c4a8b821e351c4d489991a11274e09482150f863af416489d31e1e1a7c5458e059d2a22a446c8b2988462f2a545ce9515152b260f7859f05d603cc5cd4a8b8d3e3af41648ce715160bac46a80f30b3e38a24e9c3a7025208543e18ebd1352274c47088ab11a60e6c56f80fd0272266456449d3825208541d389a91b421f0c16489d3011e2ca454584b91c0a22bc6cb88f09c0b38146e788b09517235c2b585031c5d274e75e82c9151638ac12189d303da07bc67387a90f4e38143bc4ebd81e2041c09c4e2b854e0aec08588cd1b0d2a2e2cf8a8b11d2235c45784b906fa319c4b980fd1c552a2e2cf85671516140c74a8e2f859222a41be8525039235c648a8a68951735c446a47c395161f0a5a7cecd08d12a2e5458b4f1b3721e46cd8830969f2a2c577cd8b16cd2a2e10a812915161edc5778e2f15a52bbe418821519fa21d4094869f1a8e26a41d3869f021e04a412f81ff13520e645a7846d88da21ca545caef1515277e25c84690cca277a645c2130d3a16546d789aa95df04a410a869d1b4238bc57782130d3a38546454aef897204a410a869d1b4238bc1098aee9c5f084c34e810f135229e478989991dc60dca709c5c51d852a2e545869f1e192a2e786810f0252097c0ff8a8b13520e642368ee09c0b15ac1cd84b914b92a2e10a8da102522a2c70283a91c0e3a5446a4e0780d216844e183cb07920e344c98ce3020e04ec05988cc9c0b04a46a38b4f1b1621025a7cda10b4201a4087813b05a21acc20388cd130a02cc6ef8243079a03e429680cb0d092a2e10a8da102520e9c4d48e951c2a20f445488d7116e15dc54581911a0e0a241a8894705a20c6c36e891705fa02540318107169e2f926d0c0410086097a6bac8d511d235c64568c5b89722bfe2bb839b14b9170e28785c294bb368462d49a9821e297210ac2151e06085441f8d7110e1085657f8129042a21d44d48d7d10de12e42248d7510f23c1c56b4d75889212e423480fd1ae935f6164869d021e3c5c52e8add1a3b03c4684c0f306e529660af8468935308544188ee9042a20c43fb8aff135221d242ac4a308a9085657f81291afa08544048d0901e203cc52c88549a13381410acd7d15fe04a468482c901e203cc10a8e130d3a296468e80fd05fa2b7418d8e069c273aac4794a598d3a043c52e8add06e5085635982c9042a1a7452c886d01fa043c28a8ef30d0a12e475e4215842a251c25c88d69afb31447028c511a132bfc0c881291afa24fc6844d7d96ce0c4c6be4d099b16210c41e869d021e06444a384b308f22c84223883708b229f41bc837d108a2cac4204cf79c260c2a57fcaff10e234244028cf71dfe20fa684c80505a233dc174883e99ef223445d8cb09647341c6844aff95fe33dc59184f510dd2c8e67b8aff02521a7c0878a5d0732043c34f80d30fee15e412f81ff164615126dac1d307a9351e34f810f14ba3c5c09c8db5074d33de57f812905a23c5c43784b905a23c5c4378c6701fa3bd409b4aff825214f410a8f1915fe03c40798e951de52bfe094853d042a215408c8aff1a8d0856168869f021e2974717825f05fa0e9c009800b042a06ec19c8e7705ce33da78cc1291b160b4417482d11e2e3a5441e4db580be36d278bc69f021e02ae09c8137015623326cdcdb115ad35f60c8835106aa0a4456b88cb113a366c5f281d11afa342278aca0108b53ac635981c385a2070a57fceb1194d29ee3418db514e511b6281812f8ad61512094c129025e11b443d8aff11ba112475d846d02523c5442482c914f60baa78ac1291dcb362c43d4dd983b608e414f82ad01252bfe473869f021e12144cc83a71dca0b244a384b31ace1e846ec8afe9c2b0c4c41e4b299c2a23aa4c3c20f047104a64c382c9025211b459480f11e1f3bbc1734b29825211b44c38b291d953bbe0ee81ed0f812ca60f38822959303cc3e0498782521f0e59488708837276c3e1805d00c61f040498339130d04a6236841b05922b24777810702520bac0ee81ed0f613bbe564841b08da3bbc437848908923aec03484b91dea04ca777c12f059211b434f848505fa0e9c434831b16c2116c22c80d306fa27b44394ac9883611b456480fd021e041c0948e431be30bbc673c1dd03da1eaa564c41b08da2b244a384b918a225f407880f30f552b26164846d025e1a7c24289991bde0bf41d38ac9096611fc6b38df106ea2bfe07982ea95930c6c56486e30d463bbc4794ac99dde1b942078ac9113a339c459441b825e106c4188f0f096612e4437869f021e12141d3847f088e2bfa787c41b1e1e03f40878c6710dd3c3e20d88311e1e33f262dc4670cca19a43718c5b0a893c3e787812f090a0e9c34f8b6115fd2d3e44480e9039208e40ff820b0a861eac2858b4e8ecf1d9c14d4f0f8636101a2eac2d50ba9106e787841a9d5f2d2c75782f89e1f1214786ce951db93bd60bc84e288370b44097841b01a61224087869f05fa0c6c1d3845b16c3111c3328b6108fd106e168841a9a031b846f0860d17812f7633186d90a85106e2368489021e1a7c17f820b03fe04bc1d385d51a0201740998179119a02540548ee10836362c41b441b8aee138c27384b3096e) (ReplayFast.packedGroup 6 0x21ac36086e117f611842d7851f19651e3e3948bc10f1e3a1252dc4bd02b2138a4f3cd8b007e35c478387d713ce21c4073846100523c3a4f3c03f1b161f5c43880e71ae221dc78381c914b6219443581d3177e21cc4f38a8110ea15e422d84611ac6060c33483791c8e336c3918f1984da150a6b8cd8b0c5e3c1c52d87151e3235c278dc5f9175535c63fb803f0fae21c407381c910d6116c2308a87088e00a4437818b023a048c2738a7d09c6205407e815f085221a425986dd1ae227d4496887310ea09b46df4f1983a621cc4ba881494b7362c7838a5b007e1f5c43880e710ee116c2308d630cca0de401486e10dc612f466d8f0f83163c3623084e70246027c62283b3085a015c398878e99b7219443581d3177e391c43987231656184443a4a5b9b1621c401f87d71e0e10860738bfb10ca21ac22d8a87088e199443786e30dc22dfc25984bd0c16180c43a842109ce065466d8a5b10d2047c07e89f49e0f362c782c03f167a1f5a77ac6e11dea1b8a592c28f17f11b363668b2516553c0e2f2824d04b5296e00f80e708b61184332844b0dc2182c69e8a5b06f624b277fc38308c12ffe68b835319ee12f45ff4ef5897a34f2777cbfb12253ba628785329dab17e43694a5b803e039c02581cb18291d9e3b386e086db0db41b48a5b0fb138ee35584b71c761b8a766c31b069232e2094c1cb182d00fe094803f10c53a8607880f30f4135b60be8d6c9a43181c6904e5b859e03c41754e2f92d21f026d3c50f1da935b639e87231ada03a21a2cb65061e369c0b783449c57034c1774e09888e11d2548c56b1521381e2c189cc934f12f44d3476786a6139c13487669c0b066475083529be320c46e7c97d0b5725a42d587b09ae317d4076846106f23b0c6b8853a9afb103c20686e49ae3167c38a4129807e04a46b88d759a8e20ba6b8c03f1b16212a6a3c2cb12fa0ba471380f10f752b2670482ee825304a45644d1f86fa29da68dc4b91b2d1e961848bbb061d184e18b835088432ebc30987810f4a10843944d09871a14ea3a7c6071c5507060e080130e9d33de69e8d150dc12ede37286e30d5634f206ec0dd176d316e4db8c5b05cd302e07880f30031070635982cb0e9e0b9c0e081bd0d0a0c24187844f177705bc0a44ba7837a1eea5a9c0f31815272e2ee8bba825300fc094884a8ea303b43e1845b0ea21c8c226818f0282139c04c814e825300fc09487f48ecf02940418d1f0ecd24660f089ca825304a401f8d8b105e3aac4308947096612e442b8b5306361b7435982cb10262d9448c885b0b0a2e9c673c2ed01e203cc3dd4ba7839207cc4e687bb10a2042423b8ba707322a4442e491985961acc48c8b19095617cc1fd8e6b0e2a339c3268cd496a7251c25e819109ce3aac4308853109a26ec5d2835310262cb442f8289051617bc394878f19ce216c2c28b53085a0e0c1f68cd099cf0b2c54181f501e203cc12d824b0f752b4e281856b096e26541be838319ce1b845bf860d15a5339e35486d91cb5335e1cc85448f8b07543e24ccd98b20152653c1e51999316e0f987a897e707cc3d34bd183ca07e43d44ba796422694506868319ed2e061d1869b0b2614345e889ab1c312b4e50b89950706175a4efc6e30dca199430884e3030a277a3a7c2cb0d661d3c174412982522b2601f885893770a440c6835292f3164c28689ba825304a401f884a8f8703b454e845b089a391a094c03f02521fd2212c861062e1f0a094c03f109a214c0c88d8b105e251c25e84b910ae1214428858f084a2cb45a9885b025203c407989790f7504a601f812895171a8c6518d3c93bf066468a84e107d611624d5c5610ab606ec66b4945859625124d4c5e5002a00343bc49758bea3b0a4b3c46317e6329c2058ba68f8b0e1429247c395ae21823dbc1f903ca1e5a094ceb91025049e5e788ee807f00fc43d8129024e212416488e7128e12cc782869f021e3c5c23c821581a634d2093cee5007f00fc43882150f8604a40938d7d15a5049e01f8871042a04a443a812700d221a41d38c5b10de1a7c4d44127807e1f0c164821502523af4093869f1c4e21bc3d881dd083713d41754127825208543e18ebd007e21d443882c90f6e2a2c1d4886f09722bfc4348d471c0e346c6e78876807f1f0c16482150f8a00fc03181270d3a084c0444127842a1f143e182c912ea259c34f8069008e049c4d58d7505923a544548ce71ae1049e34f867300d20b240f78ac905d6049c702841a92eb08543e280630f860b24094897501e2041c466813692eb04a410a87c500d20e9c4d480470f86023c4ba89ab91c222ac46988df0ad60e6c5c049759d2a01743d58999024e37c23e2c7c3059208540948ebd12ea1a741098da11bea3bdc4ef859b0f8a26ac0ee81ed06e5277e164869d04260bec75e8c8b1afa277c45588d31dde237c11c8985027a034c53549df85921a741098d7d19ca03f417d8ebd1916277c4548ce711aa08e44c2813d13a7034c5344975825208543e18ebd0592274c717869f1c4e25d44be87c092eb0ea41648e2712ea168468449759d7a0f244ba895513860e3402183709c5f274c09482150f863af41648da115160ea47038d471a12237c47188e11dde181c6df81ff0472022415688229a133a546844d1b859223ac47e86071a3607fc715c5430cc630026a3ce070592)) (q (ReplayFast.packedGroup 6 0x1a8c3038dd312820d2437049418b9a25022d3c53d0ade169c00e8eab101a23b447b87ed108e0a4c30382c9172e18f40ff84191526236c523c69f148d2a4e695839908922a4c459848707860de44ca8e5f08b932162f78ec2830317143274099830202621efc89316e232141ef4d6d869e0d4414b828f1ad9398e3598ec31c8a17943688e4d894e301267dc015001a33ea573c6b30596280c36886cf1cd6129c2ee8015001a005c0fe80f505d926a640d8ae71351391625485f90da938ee2fc8bde82031acc36886cf1cd6129c0808bde9c5b0c6c35982cb1ba20c2436886cf1cd6126c2dc8bde9c0f1acc36786d11cd617746b8c4a70779350e2538bb29a6722dc207840d1a8532160c08c8498f306cc63c4d1d86d20dbc2904d018052224a638c575052638b41168203178f012c0288c70935b26b41cb4b8f8b460a9c31a820f047518d62d182a70c6a024a598c9690241256e1d4895a883b10745984a5d80c604f23aec503073611243378b8f178e3784161874d0eba081236cc6630db229725c7c44914ba19bc56f84c1171d336e35186e095cb121c5724cc9890e231409b813d021639da659c6790a2a389c61f45af926a25a42d74ad3859222cc24380691d7a2b4c71382eb03ba1efa656c2c909061a7c0878f17195a266468e4cad8592120c34f810f1e2e29cc6d0899901e603c41ba46d98db215024adc5a312b531562418b4c97ff0a4c4a284c11a66109a5fcc1e503f200625e5c36b06de15024a2c4491ab915ce4a289351cd2032c01b8374884f0e6c3038573195a18f431d854107da109c284894c88d72bfc2bb839b0dba11aa599ccef0f6f0f9435d8b328bab1fb473486b31ba200dc18480c7037a1eb22d7c1ef0f6d1246248844d0281048609081e703ba07b43c341218fe207cc0f087968133064c39e401d803a208c1a386d7007e0074210883f0b5e1f9200ec6d7068e108401f80990fa6175409080990dae0d1c21085d5007e1f4c41c8eab108e0c6c41786b305a20c2c09f819701c6053c2308023003917561a386d7007e108404c85d50fa50486071819715460482569c0d31545296e4f487d08133296c04c401d832e00747864abf806a0e4a52dc1c91269284e715846081331b5c1a3809892cf17ac32c442d88a2044423c41218dc612dc2068c9b0241026601f8099085a259c3b349f18b961b024f3c5d30d811e36181869d0d3e235a216c03f013210b43b3ceab0fd904864d3876681331e3404c8121104616be07188bb1ac6116c5518a87089616bc4f488048b5f062408e818713ce0c7c2d78be493cf0d4c371828b183a284c26149df9bea0a9c11c49cd8d3e0c0a05fc0bf0cdd1e3604c878d12cf0c7c0cb8d631876138c27384b901c604740918105013e39123c6c099085b065c6cc8d7d1936139c216841f13bd10b60cb8d991afa326c4d384e71c0a038c2308c4502460ecc216464998aa242a307c587139910b6216878d0f161cfc39d86a90c1d0486210883f0132065c6cc8649107220cc4b388451202277c00ec31f032e345c27184e71ac629f425c842917ca1d2c0828121023a007449649df86a60a5c5ff4967884220fc04c8649032e18bc39ac0e308c2048c0108f0c8c930264210883f0bab065c41c80e3030e3a5408e8d63134e2cb42d7c74b02090e862f686d4813300fc4f387eb08421f4c3f280990f9e0e842ea831b0faa0b246e882e7018e16ba2eac7cf01a61f643ef86bf1c0a116c2ea866508921f9c37186e10fc6381c56985ff0fba1fa42b182130fa90e8601f83a08b5f07740f687ac87431f3c3e989f114b5026601f87e508421f4c1d085af06360c7c18e87d505921acc1848dd1027e031c06987df08c2116c22384490fc61a7c4a281c50f5a006c0c8814f09ce0fc404c87348b5f0e8401f87e513ce034c5fd87eb0fb21f7c35f8e0508c2116c33286690dc217543f3858513be0e0c2918cc10b5e1e022eac0d308b61994371846106f21f6459587e91a0231145e543a1807e279c3f584210fa6259c3f2831b0d661f5416482ed061206f459283a11c9a1f8c34f8abf0b2e0e8c63585d5040e10bc324881f0da52afe34f86b305920c240de8221064e04445fc87ac87431f543f2848b0fba381c3f38e4d03f21f8c3d6869f0741259e01f8abf0fce161411087e505de1f643ef86bf139a1f744ef87e912ce165c3f1869b07462fe42ea89ab0d020ba22eac69b05ba17543d64bf983e61f424efcad313bd2afe01f8abe93cf1084317803f0fca1f4c38a8b2513cd2d7e5d185f90fa12c9618d87d505a21acc6e886cf0da239ac24d8b630779279e3ec8e05164a2fec22d84610cca11243708b7f1dea1f8c2ff87e907060fbc1bd87e713ce1f7428687cf0b362e2a592ce05134e1f640698b5f0fce15f422b8bfd08b20e0c5db84b7178234f45924b5f8fa62afe17781f50fa1296e17787d293cf269c2c58293044e2fe41a7863f04de180c71d8bae884300fc6c589e710f23c14210887703921f5c35180e710ca21ac36085c5161a2fec22d846110de111c1bc851f07de21cc1ea853b170a16bc2c8859d1be6122c1d38b5e8843362c01f87d710e2279c782842110f2039c0e486a310ca21ac36085c50b9217442e68e6510e6398c2308cc914b61e0c1bc8029129a1dcc29d8267070e159c55f442190f2039c21086a310ca) (ReplayFast.packedGroup 6 0x106426384f88eb731444b489b701a603cc436869f150e3bca0e0c3130fe22044149835318a225a40a680f3150e1e1c41080110d3e07021d7cd7d069e0d44149828f0ff2349c23583af1ce111ae5988934884f11ac3e7842706261b9e52d87d2884f1f3c3ef834f06a20a5c147817d0fa21c8c21389e90fa511ae16886b3003a0a4c4dd834f06a61f440a6817d150e1f8c34f846b094e1e2c2f2824d1d861e9427984eb085911ae3ef87d90da617142fc85e50c7618fc1de860b091a311467b4205858a0b8205dc00301761f541028d47105e0c4c63e831301da0b84336884d10a61b9c5f24205909a214c3ea831b003a1fd4658882f10261acc16583091ba22d94673824d0d661ed40f982550f7620d436984a9002902ee05d846b06260c6c1688c2b080e31f418d8d79062603b4170866718220b0c110831d17ca1d6c1028c790ae22f2446b80e912e531e607682e10cd631e407489731b2a235a63cc36b0a8a2f22615c0ed06260b843338c1118fa124a592c58b0455124e18980ed05c219b45f284930ff21b9e074845e892703b46158cb088d70c4c63e87df06262f94213c7d9075f03b417080e90dcd02ee00183af063e0c7418d801d05a2124c2038b4b1af230544198839107a210c05d8297084e20dc24383f1102102ee18f883917ca1d2c18d8b4b0d66007440889ef150e034c05d8cc908d620da2eac02300dd124e16885d50fa50ebe18d8003003a1acc16884930f6e1ecc73883af012a20445a489ef16ca0c2c0498143028a1ebc00684a91da90ebe18d84930f6e1fcc2c587b3107220cc359831f063a00745f2872f0e961d6c592834b102227bc46283af05a20c2c09f87f30b1620e441984dd107a120c087869f038614f463c8047026a034c1f94b258eb61d2c39787b70fe6162c41986b3003a0d540bc8b25075f0ebc5434b2585a20c2c09f87f30b1620e441984dd107a120c087869f038614f463c8047026a034c0aa43af81d6036c05d871f14ee2b7c0d983af00a91ede16886b31ba231441848969169624d407981bd07c20524046810b1276240a249c2d10d660c6c00e87cf0fa6374418487b706961f445a489ef092602543c586d30bf209541de82ef028e051407a800701251e2e2548d7082270104089809289270c6c2c58dd1027e2c9414987df05a20c7c18e801d09ba2f943c5875b18f2162c3ef87d90926324654383f289271cbc06980eb05da3ae402a81c90fce115c48243f38e821e545518c310dbe124c69e8c45029e0fcc31f47b78f9e162c18d86b305a20c246e88b2505260c7c18e801d09ba0d540c6878b0fd21a743e7858b027e1edc2318117060607fc11381c917ff13d417747b78b161f7c3ec87e302aa034c17681c9037a089c0ff87d10f1a07cc08887ac82ab1d043ca8aa318621b7c2498d3d02aa1182249c44b0925175635f85d512691e2e3ef831f063a1cec3c582930fb20b44359831b003a137429e86070c7618f42e283ed0da6345421584a9094e13cc27583ab17fe0ef41d387e31ace11dc08987b698fb0a5c3cfc18d06a90fc603482d10d6627bc18588c51992361c0638149012628ec250879e81d303a468082e082ab0fc40aa40039d5623dc2b2800318fa320e0c48d2298fb232c44e831d063e0f7a0dac0e703690f7e073818906262aac1708a41003e0f7a001ceab0006211a639c7410f2a30c4569caa30dc5000e0018eab15a530d65f588da978f0624071811c95a727a441545659d5623dc00183470aca211c6d8886111962f1c3f088f30fda227400e821306a2299c0bc8ad3074a38446b688ec95a7120c0878a7915ba36e43df47e18c0e1f8437045659d5621840018eab11ee1fb45e3801d186a32b42b286e111b615c436c839b15a530d6479882b03ce39d417780f301e21efa2b2c2c90f9617fc30388f304261a746728565020e32ca5e3c7ed113a08841a3831b10c20b4420388db1af223cc60a88471b6215c4303831d01da2f1a60ac22112812f266bc889487bf0b0c1ef4bc788920b84172866b05860b142a18205186a11722fecc1d17f632420c9c1930bf92ab607e8ade952727a46bc882692832cc44c7400380063aac1d8c80d0133232c44e8cb080070264755880d11ee0a4c1d88ed70b160a4c42388f31196227418d831d063e2184165869d127a0d2c0248c8300960144459894111da14342c988ed1196038c60a811d1056000c0fa8e49143f287c29b49418526162c18d834b1906012c024879b97ca0c6c071811d01fa0c0c0ff8227039a358c38f43b19d56203447b8293108e026436b83470e221fb41d8834f06a61e6c3328bcc8f370a4c1a9834f0fda007437086e31826182c2598179119613740a689bb150e1ca446d87990906130c27d84fd091a0fdc25743b18b160a4c479831b063a0c7c43082cb0d3a1e6c17e82fb06aa03f408781ff11b608ac6338adf01361b741d88bc88f370b2434e898f03923b322ecc79b0bb1169e3038575052618ec31e83ed16fe378418f8bc718e2072449e834b155a0bba04cc0991d56211c2b7c861059231f204cc5a71d5614f42b7801d09ba203444e88cb11da23dc14986071cce2e5c5fb863d0c76080c10083ed12821aac3c1873f18e61c7c04c80ff18e125061f68b7f063e31c428f8caf18e50c9e1648327022e36b22d3c5a710c214f42b7885b10be))) (q (q (ReplayFast.packedGroup 6 0x20bc168815506920c2418585af10220924126824b027e0ebc04a804d012620dc0a181450f5e2ecc0f4838b00ea00f21d7c8390d1230b46484155813e20bc16888390636014c0c480e3057e1acc1aa830b027e2a1c0aa436f80a6062404f836f19062e943f9436f80a6027c0718189057e1acc18d831f063a047461680fd06de1fcc3ff83de86df2c2c189882f10222a5c49d40c186d20dbc448857d0a49027e04f82bf05961a24029801d0182038c5e380fd17d60ebc2df89e9102516fe34e8de4875f1acc3fa87f10d3a398c40183af0da617942df460b89022c822dfc6d3184217142fc8807180a15f46ce837d098e113c4fa87fc8a2f27e434f82e705d225f45a58111006e30fa0e2c5bf038a145a1f9c6b305960c246e8872905ce0ba44be8b4b006e031c1f1409f80a6038c3cc809f13d21e34413409f8c16118c0298689178e03f40718c2d0312048c68b82cb003a137415f862f06360c7c6e8813f13f2214c47f885d0c0e055431e809f07e5055618f868900a6038c61681891a2e007426e8297069205523ccc60b00a62f1c07e80e3057e1acc06087f510121a7c0e1831b0f1b2a8c5bf460b80a6038c30589e90f172a1c410472993d233bc17c460b80a6038c0608a8710050ebe27584f31e29030615f80530526030476b831b1ba20b2c35989351cd20c2401b80c7174d030634480c11272014a060c3af08c6162c1498053188e0c7418f80e3178e061c22d80c11c910ebe18d82bf1ba21acc1d7869d0592014c1498119022e0c0c0ff85a70d0a14342c5822703920bb41158c59188e034c0258c2d150e23540c4879a8b4f033c42a44c3801a005c61f43af857e1acc110831b075e1a7c0e180fd178e014a1d7c22106360afc16486b3061209ec6e880530232045c1d7858b0526014c623831d063e007426e82c90c0e2f2c31d863d0b4e0fb46388d150392245462743af97d61e321a2c75917350afe31780038d12000a029c68900a5053673b83c48177098415f8a3c80a718bc05d814d0626262431780bb1afa0c4c029862f0176000c3f08813109a1fd442e8cb50a0e216a0a6c0530c5e02ec63c878b06a6063463c83af00a6007426e862f0176000c36b834706a605340be894b068a2a1c394860b09850d162b8857d068a16bc3f947298dae2a1c26186070e520d143f988111086141c42043458d661e5c3f88809100e07d41a24729950e35f455787990f2e20cc3944799955e35f43fc87298e522edc3cc8c30929705f431780bb1afa007426e858b150e130c3058c72898735f437286e10c7618f433286a90d560fb422f84c306d2252a63cc0530fa92abe1c185cf1b390ebe029862f01760d3c1a88289052e0a3c149817d0f160eba2d7c5af10211e2e6ba878a8f2f0b2c71389e912d225f43c3478b85261fd21a2c2cb155e03c40798797049614541a243af8c5e000c35980bb003a1f643e987cf0fa20b2c0f382ed1e06034c3c58c210da61f9c2e285f90afa0ef424683af18f1141e2ca85068b5f159c2b8857d0b5d1f8631780bb0fc1014e3178052990f11246434cb5862635b2638c40918e1105e34d841696631a74598408985a20222659c6991dd527762cd89dc995b1c245124c7f83c631fa3c7cca10f1d321e32f8c8698f335f467b47c399361f0a513c587144d03a61b480e887031a5c1c049df9bde277a5b0c65f16c1105e24184168ab31a642ac49d79696275a615c7071c0d1d3e347874e97cb1a3c6904bdd86de32d25e4c0071dc5110634b84409663165469d40899bde0222572c6931a252b0e0f88dfc9553196c5ee4aa58022376254bc2d11d39011634c804494b719dc6f546eb8d321baa4eec4851549220e2cd88829343068c57249458d2625124c0c693152d21b633b89808eb71a64670442d8d3e10b2330c2d10cc11d5e34b8f008c6f1a6475b46338d32277216ec69d05b90f7628c83dc8c4317bc71e430f8592394a029c053061e0c4c31082210dce11ac2b88aa9108518860e0858b084f11ac3f9430f80a602ec001801d061e109c1a785890ae2159c35982891b9618844d08633184217d40f584a9094e14ec781800d002a0dc2319c56711fa2b0c75a46218512209c561881a8b5f210442185078a1a26e2213c5670ae215f43f487e70a1a1882187c1c10b1615c42be85891012201c3fe85af0fe603b43f885f51a8907062c587ce80a7000c35980bb003a109c0e08221061e0c4c23587b31552204442189ef0c0e348446286e10dca0e6433284b318aa20f42608bcd06a6345c14b8052861f000c05d8427038200746be834f06a20a5c147817902fa014c07682e10cce1b84319830e89f3018c11c430f81da0b84161866d05ca0d440be834f051e0a5c11080830eae0c3c0ec802908bd0c3e68e8d6c80a70a246be82210d6611ac41987b310221cec39e89ef0e560c3c06980eb01b6332438e8053106e13e44208c2103d612a42538f03176513e6283837d0a4218dc1dd430f8d6627bc3d982d109f212a42538a87176620f412684831dfa0c3c06387a489f31acc61088410da620cc6be85c50bf217945d9848d19ee0ebe1c18d9c83830b4400186b3003a0ebc18981c113de1d6c73887b306a623140a68a87107a120c08784f90952129c5d985e5049a2d241878339147a024c09a80ad014e097227cc6d30b8a17e42f2863f1766) (ReplayFast.packedGroup 6 0x13442554a078d2e239437d89cb8de61bc473584d10c323a3a4e2c6b91b52278c46d88d91cd61b3c6b585dd129f129c74844d782e2128426b490b881a1d92444c15918b9089645b82248ecb102c2fecd19116d175e3468d188adf12844a74493949e18ca248c5ff17110c7e2ab875a85371a645c489c5129d0896444894c84133a3449541c79a9e367c4a6838315c503a660886a3119502fe3518c10817702ec0c480e306a20c7c05f8eab11960c741aa8123013a1d043a9845b0922054205fc0bf038e088405d804d0312038c1a8835502460c7c18e809d0536242c3b280e91071071e0e380bf01760624071835106aa048c04e82090fe61ffc249420981c6062409180bb06aa08945208810838f02fc35980bb0d1200740c480e306a20d54091809d140601344638493108902fe05d818901c60d4418d8dd1027e054205dc689003a013450382090d6602ec4f488290e0e1b4436784a7139502ee50382090ade1a2400e804d02320b2c35980bf11d6231c414880b1d06071c18d80bb1ba20c245b281f304aa006436981470952228a0e3c0e3185a06240918317038d02ee08c8209140e0b2c176804d0d1200742b780bf10521acc18d831f0176374205fc70715cd02ee08c80c701ea00c400d813f04121a240718189178e15bc00e84dd009a0d1c50188eb118e202c7418c4f165a2a8c05f80bb0da502fe61685c5017e3192104c209062e20ac4f48a0684130c5c46580e3178e20346278209063e0c746b18a871c9102fe6ce8c5f091a0e0c38f8c17017d08262b7831711da161446580e3185a062409181c7809a0d4c112828b14da0e0c0e386630d521aac2eb8522838f1a242c28a6d0706313c37086e319f217f2061c209038d02fe06180be8a0b32bc5ee85251aa6148206bc6bb1c45030e608866b0cd214142818bdd147a035c0614a078d120074026831307e2211440886b3140515be503856f07e30c5c1f8456f940e0c5c2b74a078d120074026894b06262114344801d1296013440c8828939328b44e4859f0bd607ac1578261166e26ce1ff8abe8f6f0afc02680990a3215945038221136622644638cb1108a1edc1a78289188620a475c891918152a5e5f48a679a1e14ca3dbc31b0f6e217a503c2bf009a26cc4058ab30f6526fe2f38ec2936702642b283b11297179c76245658aca3aac465889d101a252c65888468acb1a242b280991d5620ac4d98819108d26ce2cf81eb166e0de44d8c0ed140d03a607680e9140d224618b87ec90ab168c4d847b38f2e21123b3c843074620f2324c0f31cd10fc61898846813302641d88425009a217c40987071c8a2f0c2538e4f14050afe02687eb076230ac3b340998d120fc415f804d01321ecc45f8855108203b418982e1069e0d44333818d02fa192242ac3f1057e11ac3d9c8bf112232c44208825059226dc173896917e50afe15f83b110aa1eca49dc0ed137d21563838c890d6612a425386cf140617745d447b3813201341f88d7d10aa211449d804d101621146be80ed06260d3c1a88ad305c206340be8a670cce1ecc478493b913232c242ac04d05921ca641482e70b5f07cc4b4885487e30afc1d8804d12750afe3b383b1152e1a242b282d1057e03b41898d7f1d5622cc3e588cb113a121c658880d0b5e168c39442bf857e2d9a1efc00f000e1eb204cc099076201341ef885b10be1c1c716882f009a217c07683131afe214421b884d10a632c43fa85a31366204a1efc3b10636026454c8acd009a0b441f88891117e23ac42083df115a16bc658880687bf1a2445f889105a20c6c076831319620b84403866b080e35e446a83df11d10fc61d8831b01322a645668bb505a2013418d8ba701da0c4c1f885af05ca1c1c0e98b1b0bde2d247228e4d0da90fc62438899118e32c4405882916960fc25d3c31b159a01344228707174d2ed616886b3009a0c6c1d88bb706260c244228811049a1c1c7228d4317692ede35983b115a62edc0768d7f1406206a5dbc70706362e9e4088bb51c8a2d246a14ad3809a1f846c08844959b2d2c7348dd10f6e25a44be80f3106a0fcc08581489533013404c83b1127730ac3f5409981320ec6344801c813324ec04c8767084a1a242b2831b1d56211c16885af076126c603489b08133026454bceab11d9026649d809912b720bc1d7cb8d10c1026649d87670636256c1688eab1166211c04c880d080e35e446d83af11e528f6608873f183e1b0a4adc2d10ad616142c188af1af21ff24a5c2bf10c124ee15f842492730b2475f4915873a2a6247fc60d0dc1215600c81e110511f8602688b08f672dfc6f0890a8f3f2fbc08f479b8a121502210c06b08411e66720882a8f1b1acc369475d8d663082148c2910f3d1ca619c8337054e23140498063159a04ea36ec50d0b222a0429882dd0db300ec1b845af890e01a42038d7912b50f7e18d839b15be251407e86dd1a920be2081c00502050ebe1cd806b0db21d72175c0f303f20baa15fc2bf0ecd0dbe2bb856b11590afe15f86a303690afe49581b59056263c4b48e4082ab174c290404d80a6062407186891a2e0474026819302aa3074569415597d635f46b18e48809b014c0718689185a062468b831f009a0c4c0da82e10cce3042026c31f0636014c0c480e30d12048c0238d17003a13741b7809f023203dc15f86b30f66)) (q (ReplayFast.packedGroup 6 0x18f23cdc6010f35272e6a7834f06a205f46a049c5859227b24ddcdc31a562dfc60081ff07320c6c2598dfe9353082c55249678b3e259a05ec0bd0cdd258e0f287868f4707e40f283748c2b0b24712452d8a5a1a12305c1bb037e0bea2b7c1a31e1200fa28bc2c905f5124e20787a30c290a3e2f18ee8832f0b545b7418983d6369a080c2131ac102ee0ef823a812f0dac1b4887d1c3e2252010cd4f0f05000605d8001012e008418988488107075c6b740218002008405d818901c620b404188e706a627a440789bb05162a1c05d8001119e358c4b18bc6810702ec0008097062e23ec41689e10312008450188f9174a27a440740018312020c24986b302020b4404b833b06161a644b681970c160a3c1898021174a02ec41c883f01c60002147c6fd1c8a36f437988a30add065e168833b06161a6437d86f30ade064e06682fc8107062408c849301761acc080833b07e60b4434c81970dfa00840418ba501c620143ff8001950e04741a9819302ae0a3c00043f385a20c2c28b811707e5020e24986b302020b4419d8699032e1bec5f5808311b104060c4809702020c4c417460b86262112080c02106a6182c73480d3051e0a5c0808853023a2a1c6b189628203040442c460b89261acc409894f10bd040624986fd0201124e0c480e30926182a4b1c1571c910a9e15382af001e001c0088786929f1bec4bb493d81ce33c46ce492d93d220b23dcc81b0bf226a23cfc3cd0f720f123afc9630d091d1e53a88b2878311fc1e083a6812f062404b45b9989a2ee42ee88ea8b4f019c1e345598e022da2248c701086e132c749442b8cc61b121a5c4910a850d260e6871c863f0cec17d4209822218da0c1c12105cd054635c86f2812f0d44010c0e3150e008405d809710920c4c54d409782a20d2c1a480bb0412008447d8183012e1b2c2e286b30f9a233c18d834701c620b46e882cb06122d8c6108b1f0bde17e412488ef09ba23e470b857d028a0474049815f012a367472a863f0c760e0c21582711519025e01080bb012e212418980210176025c54d8848812f02ec18d8021041223ec3598151063e13741a588dd012e1a7c1648517101e038c6e88a0d14fe22d408e80fd0386116c22389f4863f1b4c47384a70952385c5a2882c82a3008405d820911f60c6c6e8813f031205420c1c0210176237404b869f041223ec359831b0da239ac367882d16ca1794168881e812f008405d8862804306240108313012e00840c18247881610342eb4097848e0d2c04b424780420b6c1238e15048e22dc18f424780420c4c12380211876060a123c02106260c6c12386b313ca22ec18fc0210307039c05d8182848f00841a38db1012d060e1aa8267111236245554097953600865f581830042008e168882e8043060c18d82470d6620f44f2883f0d2e00841a580e3061604fc18f8845178e2224091814f08c2358c4808023012e1d1a1f3c63d09ca0c9e2ff8b78863f1bec520418385960c6c104824707ce1acc08c81830d3215644698947104212cc6e889e916ca1be408b85a7064e0c7c181455983060c6c01082470d66145c34c834b010615640718947023a12cc07e86f90606070c2ab85b90d09156634c80bb063608241f386b306960d2445d880501c6162c411811d111201246278a6101fa28dc45581c304da25e411388df039a30f460b845c81071acc34c81970df6020c0718947105212cc5a489ef0df2047431380fd0ab211fc2dcc44717b5060e18d8247017608241f3885901c62f1c4a3818317f6358c0828cc30989104621484e687cf1acc4f285b8848f2fac35c80210412236c123882b0636211c165830904920934071869706960d241a3860b0a2e2034208871707ce1be430d8a4f0385104642382cb11b61a5c4e284cb0b16047407e84110f3d182e10488608823236c34b86f90bfe211c16589c50e02189c30588b30b1218f41d9845d088e1a142aa847e87cf12cc265894711c9091e34b82090636278c3798abd11c9065e37886d116b239ac36785b7032d06be2de827f0c4d065e1f3819680432fac0104197802a130a041c9e50d2e31244e588e28043281c10486b9063602ec0cb8847107220f44f2883f0822318c1338a3702be2f1a000c0830ebe1d043ca87230e5e048c5fd8021098a091c692800100ad065e503892d127a062435c81af04120c6c472819705960c2434c862f068e1c5c58586f1101a16f413f8d790c4d24b642b8189140e253c0d7c31b1ba204fc0a840218e821e545fd8123185a13142728d25125a008422e86650cd206ba4a7c93d0d720824472819705960c6c184862f11ca1f2c34b83470e2e2c2c37986f106aa203425984d109aa16f413f828918de024c313882b00e6079c69284e504c222cc20c83fd0b36019c1d183c6927b082435c831b0b721a5c4f184cb145a1bf437c82cb0c5e0c242de827f0c4e35e449e880c8b730b2c46d86fd1cd61b3c36883090b72253a516c31b04121ae44f186fd10c1281e18d8209138a28b450388f7108a374409f88e3032e05460718150940f082418d8a9901c6082435c831b140e065c18d82d1149e27e2516c85f063608245168a98957f1e641774a998d72236c41e86fb059635ac73586cf163217747484a2d863608244e286b904120c6c34b88610df61bcc6b58e6b145929065d086f2945b) (q (ReplayFast.packedGroup 6 0x153c00f46958d2a007a34dc69b003d16662cc801e8b2b165400f459b8b36007a316c69d003d164e2c9801e8b2f165c00f421d8a7a0872313c53d0c4d087e29e821e8abf157c00f455d8aba007a2b0c561003d156e2ad801e8c4b14f4312462b8a7a23f230dc61b003d16a629e862a8a97152c00f45578aae007a2a6c54d003d144e289801e8a1b143400f43a98a7a0ea22d2c53d0c59164629e85a4874f14f41d345658b22007a1efc53d0b510276113809d0451063e2598d38808719c43848976808319f4368401189963152003c7b5000e3682007c0010f6d001e3da8041008618dc3e68011000e003c0c7831b064a1ec43e387cb062e0f7c08c856487bf00443bf83de8f8f1f34008800f000e1ec434387c70f9a00440078007003a1ec23e3c001009a02644a587c8831f2d2c3da401f96de21d400f818e8e6f29041b082b711791b2e1518e3e803f209c00f88e08d93179c4648971152d180e034810f0dee262c78444ad8d321ab419886ff0de501be359899113de3c2200fc01f16f1011626e84ac803f007c3f48045108601bc57488d71d3e2172139c4dd1ba901be0228edb108501b63538782803f180c00f8895031e01144218b3d11d2118401481c90d961f1c478818b152a2404413842904e604fc0a7806d00de098439b82ab0f862022139c01f0c0622540c786c9147e21720c7c045031e210a00fc0451086007c0c78603112a01144218b3d03922e7c201882704c225d41558bb8803f22540228843003e063e58988f2803f180c20082731cde125424c804510861f1c47888c311d2062c54a8b3d1556209c53e811d0852007c4b0818f02ae39fc76c4273915e22e41398b68917301144218acd117123d619282d10611104e5ee841291d301140738842915f011454d8842912b000443a418f8f8e25d447e88e90d661b3c5f08e89031e23d23d4c4b908d2290c07e831b05f91dbe2e68a4d16cd180e3e38bf311fa23a40228843183a23cc6c58875031e23d437f87a889bf1c8c5f7894c831f011442180ed00d61f1c478845b088e29bc4578a8711ae2abc5fd8aa31186225430187e9090a24f40bf818f17d234f426f863d0dc218e4133876e927b138c259885d0d3e2bf2301c0ed00d6116c3368aa301ba062c59e893d01062fdc3018d850dc130763e388f1008a210c5fec5cd158904b6784812d13152fce413804510862acc18c875d11e52fbe0418bfc97d334f455186de97b3020c3c14bd184e218f237bc4850ded248e1b38361056222f23d4c6d10daa248c3d44bc7851a16325dcce7f10112ed637f89968bb70b5c19285db147d1ce61b0873906cd1f1e0228843176a1f1c4048ba783a62e660768a9c8f8f2dbc43a804510861f1c15c8b9914821fa45b688f3190a209a5cccb6f10ea1c2438188f311ea2b5c5b788750e122e9c4794a3985721c0c5cc869914723c246e38cb2976b23a45da8b78976f01746ee40bb841602ea5dacb6f10ea2e9c4798ba98bce1c247614ba7808a0c644214b9f8f521b3a5bcc0451566210a5b7c0451dc12da656688f296cf17346d14b598d4e1b0259ac2cb110d09ce2e286c1168609cc59a88f4959b179441349238bf2209a481c32b1d491e063c086e08ab312444918558868b0bbc173868106892386470870b1c8a1ea436886cf094e179473747a98d621abc73742738d4609ca39cc329055109ce19588f4808b011442e425182fe138a0f6c25304e60942022c2c9008a0c940f68671126a314417e860b006e03143d441ed808a0c9416487c7147e0c2439c8acd041e24d462889e903da031c4814acd8e72011451f832505920be459f810716b2263a39cc2c9008a0c94184827b05f224d462880c5037a00dc3d443f385922b343598dd106120fcc13d8b3e82a70d9c1b0832f12fd011643a80010fd22d9c39c88e102a601145b449ad81e626b41e24045821e120c2658477008a0e9a5b4c87500021fa45b3873911c20b243e38b691bda32cc462806316de2be60788af896df21d400087e905922da446b8b5908352da643a82c900021fa45b48b6682a723cc43a80010fd20b244b482e716b22f440a9880896cf21d40008b6712d21fa25b3c8f510ea0b24000809917a20b9a39cc87509ba0ec443a88f50e722d9c1648b698d322d8c62d882696cf27a44134b638592004c0838bd905f92d6671381dd0f5113e6169820b09f232ca39cc0010fd1176e1058b3e838f176c2f4800c82a723a40a9818d02fa0c5c6a78d9f0b0a230c44a81c70d8e0a2c2e98783069e2c8c136884310ba3a5c1134153862e23a46a78d9f0b0a230c44a892b0d8e198c2e987890e720a441aa83510f8a099c037894d02ba054a2bfc7090d9d06562e6857f0a41012e0ca804b09ce029411642058b6219ba06ac0d504092d3e034859b047d24f62be80e7167a075c0e7893d070603747774b4580d6113c23a8a2909a200fa596c5a11a110ffe01a83ff072d296e2cc8a5b1af12c7e14682950e812c6e228810908f52b9e198893895a70cc408382fc94830d9c1af81a1117916be41485af05dd1a4652088148c131a445a745478c12080c2a34a9986fa21a2546c44708f529062f28f1a945b0e646e640ad815a0f1a072c0e5173d1086210887a941b031c1854a0785923c5a4f8c6a513e1280e1688d7693db2cfc433431f8d320c7a4f1c3c70832) (ReplayFast.packedGroup 6 0x7441f8bb910e2072461780e3150e29b4469837d08a222ac42c816b02221a7c0cb8a79065a0cbc10e8d5511e12d565aa8822937b03d44de4b55803a20fc4db87c103e624d2564c01d107e25a441189b71591104e5f288e50826237c5fa8e8f0d622d52209cbe511ca2fa435886d30b8a007441f882317ca2fa424689b7082625a4564cb9f1591104e5f38b8f100a162c00e883f11761f947338859131e33ac0e480b908252fa64728e8f1df230325f3cb8f100a162c1c18cd097cb23945f285f910452f963c688e497c30e8c58d4bb9904600043f28859003a20fc62889b7173d179e2f3887485d70b241754bad8c361bba5cfc01d107e03cc7174b8f803a20fc4f48822945f1acc6e48325147e0d841528a2e9717263448b4b87969604ea445cabb106a0c2a13dc88b038a1d6a00ec27b01da2a1c469806b10e2007447380010fca2164490c33b080d11962cb829b8c361bc4778890e84f70a6c0738a9d08ca201413d892111c9119613d84650572372442c4b81917a0c2a232c85911c60a6c08c834704f611941988b8106bd119623288e696f327541af832d169528e61988a389243074c46f897510450a6e3f2892111c909ee472829b10e209ec3f28921904601bc42c427b81ce0a6c43888e51242216435988f505a228fc192811904422cfc13d862d1c020bf407e811d02f2275c411492191ca0a6c4388c3312b220145bc885908cb21c43f2806b01ce2394232811d02f21acc1928a3f05a20d7459f8aab045e08d40ff85711241119603580fd064a0b444e882f915561a7c0ff85710c0e1d3c23288d29243181c6e185431242237a5bccb7910b12e06155882296f30a6c43888e500de208a5b9c35712fe2dbe08582f896d3181c2b8839b1a6e2b3255dc2d7175927ce3168e0a853701ac472801d18960a6c55d88df10462da40358507100a17d4286801d11ce1a543598313127626240e4831b0a721d744f98b6507f6207a5b4c2c11ae52aee14d80010fca03b4189893b1afe07240e98859115620141098aba85372394035801d11ce1bec5b4829a89af042c049429b91ca01ac00e86b311ce216434c82d10676222c18581af038a1be434284d708a20a6a5b4c06b003a239c37d8b690d3221625b4c82300d6007435988e700021f945b4880510b203b418982e105821d74701833b0c660c2c6ea8627020e0a6a5b4c859044201ac00e88e700021f945b4810f06762a5a5b4c06b003a1acc473833b13de0b445a486270616135c5c44b6386c209d40b380b10125093e4918a4103361d82061c2d7049e030a3d2c01304961e920a9c8bd0126022c1ae4007800e054a39bc0070e6d180e003860280df001c037412d800e04b2491c00712451ce600387389473001c51c4559800e15622b7c0070add1e8e00387a28db3001c36c4a41800e2902261c00709852d3e0038b8e8c6b001c31a46dd800e1b722b9c0070ae52d2e0038f089437001c50d4381800e0e02220c007088124f6003893c9003001c40048f3800e23ca4bfc00712fd28be0038a2e8603001c1804ab7800e2ada5a3c00719c52cc60038cfe8fd3001c3f44b2b800e30fa4eac00713a9273e00389ce906b001c41a489b800e226a3b0c0070ec10dc6003837086ef001c1bb43e1800e0f824c9c00713250f8e00383e286eb001c1ba484f800e213a44fc007113d26460038990931b001c4c64985800e26124c1c0071305243e003890e9263001c4984917800e245a468c00711a128760038a1c8553001c1544a31800e28c2462c0071189230600388c0917b001c45e4093800e024a590ca7b021e36e258ec007099627944d089309607399c5fd8d6312252bf625e8c1309c52b960708c7a92970d1c00087ad0d121b5c01f8099009a252c00c4add80021eb256ac69f14e6043c2418b1c8b4f168c21d85a6959b0e6c2bb860715ca03f46018be488f72e1c23d49058b9a2c0c482453d835e0c221f9c53d07e5280e29e8b62838b14f40e241af8a7a06ba00fca03003d2aee5a7801e94b7296c00f4ab98a7a2f821e0c53d0781025e29e80968203040400f4907920e007a36ec6dd003d16fe2df801e955735e400f4a9b9c22007a283c507003d1b36366801e952f14f47584a818a7a2dca52fcc8b003d070e29e81c2935726ac00f497992f2007a526cb81003d26764ce801e8cc3198400f4a4595ba007a41dc83b003d250e4a1801e90db21b400f4a439aae007a4f9c9f3003d105e20b801e9443356c00f4a1b9dee007a508c53d14bd27d6789801e93bb356400f49c19a0a007a220c441003d086e10d801e934b38e400f42dd85ba007a4b5c9dd003d24f6598801e9107220c00f427b8a7a09ea47ecb21003d23ce4b5801e8ed71dac00f48f193ea007a474c53d1cd9238650d801e8ac7158c00f48d79b5e007a464cd8d003d230e662801e91732e2c00f430d861a007a457c9c1003d2256635801e90eb2a0400f485d9656007a421cd5f003d209e56a801e90132f9c00f47e99422007a3e6cccb003d1f2e510801e8f93324c00f47c7968e007a29ac535003d1ede55c801e8f6b2aec00f477f948a007a34ec9a5003d086610c801e8423084400f45538aa6007a106c20d003d085e10b801e87470e8c00f461d8c3a007a2a8c551003d188e311801e8c2f185c00f45558aaa007a28ac515003d084e109801e8a9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9665086c88abf1f94463855f1c662072402c0930552187432b455f8b2e32842548437094e157c10847e5807e1ffc035840f0812162c2a4863d051220744b088bf03a6328459e87df034a0d9a3e0c31713951ed63478afe8eab1a3c5b447178d2635722a3c5750a8d12462d184908e2b05a45f24713890a2f822b7c0870add1c3e2cf8b2684a71c2412944dd89ba1c3a386c4dd0e25122626e84888917137424541a989ba06a20d6c4dd035912ae26e84aa8e17137438a44fd89ba1c5a222c4dd088910fe26e843e835713740d544d989ba136200ec4fd003913ee27d801c89ef13dc00e44ff89fe00720d1c1a30039069e0d3801c833b067400e419f833e0072263c4c70039129e253801c834b069400e448389060072240c4810039121e243801c887b10f400e44f189e2007221cc439003910de21b801c89db13b400e44e989d20072266c4cd003913be277801c899f133c00e44c989920072265c4cb003913ae275801c886710cc00e44a989520072380c70100391c1e386801c89e713cc00e47058e0e007237ec6fd00391b2e382801c8d931c2c00e456d8802340a2afc6171455094e37d870704a515661498e348a93103420786a10d5a1b7c46745358be61f2a108c017002a00343b4403f842200fa261c70905722902108c01103b222942cd840d081601ac1088c1110a61a84332862d0426119c45b82d10746120420b87cd14520b7428987691106130a297c57d0c7111063168852882f1a6c1d18560842310342058211082e10862eb88b6882f0764452886b00021f7c46786fd0d5a132c4f289a1121d08460ec88a5119e1bf43568011081a01ac46482110eca23cc52142119182233c37e86ad090e01a458e813d09ea22da0ecc2110b1207643ff8011192e171440e840b08120ed41bc837d0a6a22fa108cca1003a07643ff83ab0022231c2cc8417119e186c38089110a5e24c44358421074a1ed42af86790422210c049442188821082297c7010c360c3473d86f4882f231c650840d081601ac0748c29082e21ac4298c111afa199418d8467116e101c210441780d600440ec87ff1942007407485990816102420b82b90d9113961bc840b08120ed220bc8bf0827160c5bb43b1881213820ecc58f00d6102420580df0fbe0ed41bc890b06fa22fc0ec8c9f00390766008840f0812076442e88c70762013443586390e16384a1d8c0110d36233c35984cb13ca3b7c1428417021e214a0ecc01100d603a446789030d7221ac4d28413118d037e2c78ca481b3102c204856d16ed0046008803f99420072012c52f0fbd004606f88cf007e140c45f850b0cd60ec44358011103a009418a88cb0d7237e2012c88105be0b8401281d90eaa036456343b181be233c01f8503117e19ac1d887df103a369458388ca8763214c0d280df119e1c145c889af0ec2207206fc03f0cc61034207806b0dbd00fe035803f117e15ac1d8403f80d600fc4638571076100fe36587ff0b3e103c205806b076215242bb81ff114a139436b80e90ab2037c248803e8ab31f7c656852f800221aa272c06b119e139406f87df0002242c2ac886a89cb14bc3ef801d081a10240c584e48a5f14bc157881c8a5f01a44af881c89230ae456040df8b3e121c034843701be0f2c1d48491119e1c7c43582b912e214bc59c471f8626003a248c4370e02281446284908d9701ac2bc83b0802315e403583b10022108600087de80231084463881d00d6103c4298663081a1b7c46786691942007436583a7114a357400888b68d971c042f58437090e167432c86cb11a2231426784fc884315e4209c40f08120a4c31e43b18816103c2a0430591123712129c06b007e108412983b10fdd094e000842080fb2f641ea406d83a60c1200ec07d11c601b4438801d104625bc2e688df1772206441f406d8fca239c35c807d11c62f9c4028823003a22ec446832b16ca094c55d87c1111621fc05c88a3018e0fa45dc883f1d72237c2c585cd18be39f44f886c10e3e01b2129c7e511ce00741298887166a0b04494883e84a70074411807d11c6094c42c81f31c56368c2e285cd04c2237c0188eb884a7208c129841310b32ee441f47e5803a01f4471882316262d0c41f85cd1032237a03ec01d1046216418b8871056601f4473832b0e060d7a03ec823003a216418b887105662ee441f86a30d1201f436085c512322d4c00e8be7100a15e445d888d0fca038c5f5846107de2c0c61784129607116c3348bfb08c227c41be8b030e7e1e061008777190101f600e8bb9107e1a24351862f1046223446188df13ce27c45f987e501c62fac5fd86c3147a058c03e878097e7208c00e8859062e21c41598bb9107e1a8c36085c512322d4e5a98e2e90b32ee441f801d1726034c628885897df0ab414f809294af2d2c1078a5713152fa67158b92832b0df422f866903292f9e4118bb913d220fa5f2c16702ca268a5dccb1300392e7e157823a971f041c3194b798b462ce25aac2d51d912cce34a821718e92b462d08a5094bb068452e4ac9966623d23f4c1a10fd1286e0808a1b00d20e9252dc21305722b444c68a5a91cb0fec1fb83cc8a2314441bb48d38a1a1a1200ecbb910e2239400e8c3311c6321441148ab96f204460cd82a8803b007441f81110827263c42c411196aa004c5c7880515921f94209858b11ca) (ReplayFast.packedGroup 6 0x1b2436a42118ce219f45c541d99756005400b800d1295060645589d481bf10e41e240d98c8a076205fc49d093d027e25184a50d0902063e88001102901fe0698c5080f707bc4ae403f898a009600887930f221d0c39f839d0f35004665080250d16103420585fd004a1a2c01f80bf004a027c45283a7042221ac00887ff01be0602008c3d300f602041e783d100fe009434580d9191a15dc0088839081e102c0f7855f118e34dc6b24211804a027c1d3800103031f7c2418b4d10a5027e04f8852815b10e40d3801c813f12042168025002220e44c78025002220e440e81e103e61da2012c09f117e1edc04f88bf081610240128413114900961128211004a02b410d88a4815b027c23288be804b091c108809f117e009432e8689015a233c452861b0b060df40c08520848f027c45f840b0812159c2cb8b7711490846205840906f2328410885670b2e32da108c09f004a091c1c88db7061a084432b83a1090e1f7c000886b056620721d0c40d08160f2c1d18420842300fc465861b0b6e0842186c025007e232c32789dd0c2e084646782110d4634cc263844f0d360e8c2408474848f027c45f8025007e232c1fd83fd0c9e196430d861d119e1a8c6998465114a120427f8a3109ed08966508436815b165c01283d307a20f3c040807f00f61a2434688cf044a214c30d83a3112a1d5c1868211130610bc0568e588437328421b8597081a03a43b241d9899e1bd2074c3a309020f0a04fc50d013e22940ec883901d21ffc429862d0592091c46385650a5e086c2728a230a6217a410884530d0a1adc1d044e5813e229407487ff0b1e1392297c8a503b220e429b8b9b00723b2a123c58f03b220e42058409076a325c1bc881d0b8a32fa10dc1f90a5d03a604f88a503b220e4286859503de2e6c29b8039138a214a04fc09f0ffe03a43ef800110d60f4c1e883cf010201fc03d8247044a23cc429409f807e027c1e9807b010201fc1e783d101d21f7c123822507461a6c110800110d6164c207840904361f1c463858b194218e424084cb0b8a11d471b844f07120842074c40d081603a4210444183de396a074c59307461dfc28688b9050603a465083b1890a13340498e7708720f2a074c4850746103420488fd021a024c73b83cb09c210e2012c03f004a32841d886cb01d10ec6012886b007e17744528ca10fca231c388885300021f7c20687650d320f4c03d8081079e0f4403f8441191a103c205810f107600442b888391a6e3392012c5dd114a328434583d300f6020403f83cf07a21a3411283a310a61a24467848107621b2c5a680248bbb0f4c1e883cf010201fc03d81d9107232842ee86870d121a2c34683b1119e089442986cb059221ac00087df0906043c5808f17148a03cc3b445dd9942076441c83d307a20f3c040807f00f6119464687e5118e17742af47e5807e1c04074455f8b12157a3dbc8c7088300fc465840f0812110205fc8cb099602fc46745dd83ea20722afc40f0816102463b83b5153e18e206fc40b0812037a1d8c3d307a20f3c040807f00f61a2434683b1119d027e04f88ce8a5f07943b443a18742233a220c5cd0a5d03a607488ce874300fc04fc8cb081a103c35183c8807f328401f88c718520e8404f86af1c950e86650803f1852231c5e1881c813f328425485dc807f00fc650855f0c5e027c46786ad0d2e1bf426586f30dde0a1455c86ce813f00fc1d0886b0022027c41c43a1994200fc00888390d921edc1d08441118d0e8665086c90fca1abc1d0482389521b523f2cca10d92392c41f47b799421b242af88cf0d6627dc265883f0b6e254a2afc8b7007e1a4c206840b1a31152621b86588763132c112403f876200fc45284658b06102c2048b7688831a2441185c50a921b3a1d8c3d300f602041e783d100fe0ec464643c98d121b7a1d8c03f114a076441c8819103900fe1e983d1079e020403f807b076221ac1e48839007e000412387df044a1a6c1d184850e262d1422086d70132013428c8a4d118e16e436e4441879220e41d8886b00021f7c1e9807b010201fc1e783d1048e0894242869b07462d144678441191a164c29a87c7042111061d8886b079220e401f87ff00021f7c1e9807b010201fc1e783d1048e089446786b3090a1a6c1d18b45081e102440e855918ca231c129846487930ec4435840f081211041e485970b36164c2af88c687930f241d8886b07a60f441e7808100fe01ec04f80010132231c12387df0a1a386442e822503ca1c4c36c43c9876221ac00087df0f6e0f2424288428f6f0ec443580010fbe233c35680f101e61da416687b70fca210e12388b68fcb14541d8886b081e10241d1844f082e1f1c4e08211041a231c29a855f8ffe0a4c71a88be87930ec443580010fbe233c1e983d1079e020403f807b0abe0ba416782cd0ed2017c1238225074611d43e383c909a20e2c108455f876221ac1e983d1079e020403f807b0cfe1a0c12382250746113c3e389c10422231c29a88bf081e10242ac87ff133e20721d0c6b1042212a41d043b1881a0ec43f2855f0d6620fe3688e6b0bbb129c108455f8fca1abc36785c50bba231c64b855f10720f4c1e883cf010201fc03d858b0afa1ffc6468a8503de25f428682cf15a21da2411c3d307a20f3c040807f00f6325c2c5857d0ffe24dc646455f8abe)) (q (ReplayFast.packedGroup 6 0x6fc0ef83590b4607741808a5d065a37b4143862507b60e5c22283c483bb001c0ee812d0a56041c57a4359800e077c0de8381025a14ac07e88c5118225fc1208567114a1a2c0e48591147222143238359027a034c4658adf1c863872465c8d5178a22a21accb4b06b20a1a442c8c5118225fc120800703be22940c08590824f221435d8126910b390c45a4381825a0e0400381a5027a14ac08381dd15e90e06003812d034a04f401b852b020e22941d488c5118225fc0e486d9110a1e9c5e78779078a10e41c04885800e00dc0838884825b04b446288c112fe2d42464c43d0b21231e0f48810918b0c9446243578d160d5a462c007041e2d2c117835c91830cbc5b7488583d61e1a3dac6bb10411dbe0ed881a8eb307a440d452b93162e1a294c98b169604ca118c0070462018c4c682f886af15c41ab44d7908a167c42043578c0e3b1c5bf40f980d2121c09d400781f20d5c003443f89721d3a1abc8c114ad0bde1cd85770d1632ea119c063070103e607c82f7041e2d2c1ab813b00c608cc1c0c98d06b90d5e17b820f1696042c17a897f06b90c065a58a5d09ae04da17bcb73118e08e215bc4b31acd03e60968b5105ee121c38386cb090604b407c897f056e2dcc1ab810b122e07fc11a8233026619cc06983010eb238a2180c8a5150e0e0217bc0f906020bdc15b863109110bde3b788a506020e9c09680f906ba2634197833100c6137411c824304160bd417b859102661acc1fb8b2b01961a14294852b13f612243da8ad487ef00e40188885087e0fe41fb89fa8edf04b419288c486030c0415c8b788603229430183a900d204b407c88c9051225fc15b8b7306ae042c659891703fe08d4099867301a60c0446c88dd0ae2181c53189e28603263c06988a5068e0c0450f862a86031374180876e919304b45a8476f95d2308a1c0c8d9070223722b4c30111b20e066e188d4860312e43a78ae910890a963d587790d761e8207cc8c901f208e452b82f106b903e646482d5059219f433b8681114a25fc180819b065e042c11a8d870266232c152853701f10a9601c8b4681f30aac07c803910220a944bf82ab05120d1c4b288250ad21dbc1c086f30de20ea426785ff13c612223b7c6ff0ede20aa465c97f0336232408581330cee0c0411a82ab0d02229446580390a6e20b43478677060207fc155834712ca20945cb88a491970aac16982d50f0d232633b88c704660c02463c063131a295c1ae48818346067404947378e6e363a3a1c1a30872007239bc88115891b6e28a820d082d193e21b84fe8b671b2439b453f886e193a1cfc53f073e33743bb86a9084114fe36d866f0a7e16cc1cf874308110eb61d684e0918b0ae41ae48c1854a2d2a45fcc891d862c642dc457f908a31a42bf40c981922832051c0a309c522ee2868532916f12e433484670a7f198c29f8cdc8147028c27048ab8e0e06941b2483f84a632123cac6c9000e20fc0cf897f06bd10b621687948e5710bc39548a5842627ca451c433072522361678ea8911703ac3ce486793e2317c36086630a421f141c1865c83270c940c9869f10ce23740638c5115d221220c9c32505b2064c42482fd018a31420c9c32505b2222c4f08193147d222e19282d905fa2db408387ee85630ac40388260910f263c431447b8d060b3c23d488384a61c2a03ecac5063222842e685cb0ba601f46c748818ba6172c2e6831900fb353c683807c90ff09cc36946318d3e263457b8ab689271c1c66c43b58736140c1be894515be26042a08a7514120ed40b0826f141e18c424948718dee043c2b788cc90d7160c1be8cd085cb00a401382e490b3341c6a786c515c61b1c4ff86a507de01f416f485384a626fa298c93d020e297a1fac53107ea193a421c9d51b921c54154473f89921cfa3dac69f094e12542278af108fe043c24546bb89721ed20f6c2cb06be0d844bf808b02ca1aec183893512fa07b241fc98d034e001a41dc1f50f9120e60f382130b322e7a13ec2af14a902a6130825b015205a413e48238d3e26ea2fdc3d907ca17ea40ec48109ed201646886548fff067c0d380928ff714340f7859512aa28cc5cd43cb886e0f2a3f2c43d003909f613e80928a93168c2a447df8d2e132c37947c7854e195a3e0c92306be069c45e43918c5a0e423dbc4a7095207621d8c487021e1dfc1d1847704320ec23c8c10f034a04ec590878980ca263475f41e583ca0dca3c1c4a109b11da621b859709020e8c3b280e909fe0f2c5768db68ecb1c1c0d3819f10091d4647d874591f200043598c2712ee20b23a0c2c90c5a1a1239fc69517591cf63b984088043179471d40118022008203ec01100f91cee0088b0289bf004426f472580222c7a391c011180d1c6e0088be28e2300443e045058022141232ec011122519160088cb48c3b00446da4617802234522fec011196117760088bdc86430044190455f80221d42297c0111a4d13960088c86894b0044678429980220a62251c01116e1127e0088744893b00444a643d580220f52232c011181d10be008871a885b0044392442180221cfa209c0110f11103e0088740881b004439e440b80221cea204c0110f050ff6008872287a700443fd43d180222c421e7c011146d0e860dd821c83f7002400981fa8723084c4a1430d931a0bf2123c6c9104508960d3898c8437) (ReplayFast.packedGroup 6 0x84c11c412b80c60de41be8837090e10e43cf40d98872232205dc12b006205b402e80b1017611240ce8ebb026502ee05d803102da01740588449009a212422d80d30266068c4c18eae817705b40f8805d00121464058884509ae271c05d8169021606744b681330072023c29d8701068603620b6c51902de041c085816d108a135c0b4416d82da0464029416f82da0464029816d0062118c49e83a90a3202c4110884509ae076c007816f1391076e0348487079505be3828a2482db21240b6820b171e1eba0b6c8490d322d540f787ae81772edc05d87ae82d30a9c0938bb70f5d04de085810700c62e0c4d487ae816302c4083813702d20bd4408816d096905a609b8087023202c4018812b01322124420868d01fa05a408380070f0a1ebc0b78845141612cc2dd84fd0d5a1be42ff8811170607fc6df821282df04dc0438119016200c4095809910922104346810b08c6286c1d4856b076a20dc2d3803b0c6905b609b80630162042c4d48810826f046405880310256026442480fd02d2042c08380931306083c3c281370f5d04ae085810701fa00c4231816d00d2168429889c307521ebc0f881dd025608fa0b6c68d08c60e9441b8d51153505a634c8e43109104de018868d00ba02c407e81190132212434c8ded0cfa282c25986f9016709e44638238816302c40698a87006102c605880b30062118c09b40b3806227d4349863303b502c60b480b1041e02ca09bc137026601a424441698c66023a058c169016205bc3d7816d16a905be4cc816d8d32023a0b4c3370167046431982308163017405880b312da07a411981be81672e0c4b640b1811e260c5c18810811f003c4244031811e02cc058831b006208dc48d40b38162023c34f810f090602cc53d8a47041e084c09888cd012603e40bb83a7169904c6031812f834604ea059c08f090602c434f810f1b722f240d182f1119902c6203808e8063023c11b869f021e2664003823b106205bc069816d0f6200dc01c80b110d202cc2418131025e0e9c0188b931d7e0be443c868105e629bc4398da70a6e26d429c823507ee17cc75784d3175504be003825e80630c6c003808f02de1a7c087899902da1ec40598483026202c4434823b106200c402e80d300d60e9c097847f09662a8c37184e110f61064211898310ee0aec05b412f842a05ba059c007011e1a7c087899902da1ec4058816f01a602cc5e48213074e34d453940b3821e3afc4fa8683074e29ca058c16f007200dc02e810f000e1bdc24280b310e6377c2d08b2d130a02c41e68eaf0c960fe4222819c8167017437b816f007225ac2428007047620c401b806b021e140c0598ebf05f21a0c0ff8a73073204ba059c05d179226140b481ff041e090c04985670166335c1e2416d811e001c11d883100d61a7c08782d514f211440cb81ff042605b403486f7090a21c4466898516361bac059839908da1684121852d079905b6003808f047620c40b78a79042607fc34f845105aa034c0358237021e21a41d38a7308fe120c259816d172621e435986850a0215141d6846082df1a7c0878999000e09643d882d514f2065c78b8213090a0e9c0b7425f927a0ee212cc2d1000e043c02e823b106204cc035869f119a18cc2b7423b8d3e043c4cc8007059216fc4fc8df71e2e12141d3816f1c4e1ec20b7cf170906043c22880d11ace05bc3198782846f1a7c0878999000e08dc2d582370d3e043c003883100d60b4420386331c06097c19c831b10f6084c04980630ade21c409983a701a62d8422d4237821e046411b82c9150a0264319892c846f1a7c0878119080e18cc70182318672024c031831312da212404c804d138e2112047c08f0d32001c437833b171e1e143d582371db907766ef80b51bcd023e003886f11ba04640ee883d011e02620eec00710de1c7c46e41db8ade1c5475741bf8672024a096c1bf1036001c434811904422e3c45a8099009a14644588957025a271a0dfc1dd116a076c0df877905a613e465982ad103506fe40d81db03ba22d41188233037d08de079861484670a7c4c341bf837e076c0ee88b50c66248407e810b1152319c0498bef096601c412c81af171108c602e80630ef20b4c659421185a232ca0f7c2d3063d077600388690fc206fe0ee88370c5e08840df895710fa07bc39b88b283df20fc40d41db8ede076a0eec909037e167c0ee82c9000e21a408c82ef01e602643bc892d04161a644ef41dd8592001c434811900c632cc04c88b483b71d643bc41bf924a206c0de87790416076c11d41bd80ba37a20b6c5670ae215dc2b588b1115a04b44e3881a825b04b40f5881a825b018c02e81270ef20b5465988b5088220dc00388690442003c4e4825302d904ae1078092824f082c05d82a702160ce417c4007800e049c11b8231025608ca093c007114a231446081270c06043c34f8a4714f20e9c294852b05f22664341847f006e120c19883e109b1049e003812d0a56041c0de812701a600dc54387aa824f06f4096852b020e001c09381ef03e21ebc57487aa824f04b40de83810a56041c07e88c5114a001c0e481bf092228e415281e9024e20820dfc12d14ba0844003852b020e06f436c8381114a0ea446288c112fe09042c883c5088a0f640a482d1170106f61c0812d114a0ea446288c112fe0904003800b037a))) (q (q (ReplayFast.packedGroup 6 0x25942d18650814b029438d419d844e05540e4872d05da10840698bfa832b025414b81990852243c1f3416d833210420aacccd164904f6000809881ab1cf41c340bb8d4a1a9c20440b58cd2113403dc1550a09014e21b8487003900b64098053064a01ec3e880b512722084016819d103502d6016881b00a601ec3e880070fe2163c05a81a5047607240fd81df06ba19f43388289197101ee08c80b5005a206c11d81c900a608dc41480bb0d9220ac03d835d05122ef43f8822f100204f203dc02d103608ec0e4817901c6298459e819500f502ee11b882906c20d7c0cf828912fe2ef43f840b58476014c05a882d06621a6430580bb10220b240b689ea817702ec3e8823b03922cf205dc0b5105a014c06a802d103602ec41480b5105a08ec0e48905104a06fc6c78810837f1a6402982c915a6329a05dc0b5105a014c3818180816b02ec05a82310fa101ee408807b0fe102d602980b51c1607fc11d81bf0c1602ec07e802d103607247218821032e1e1c11f87f1042607c45e78824847f163c62940bb816a274402940b5805a206c316869f0f6900b611d8053016a06fc016882104ea1f4400380bb03f608fc41684b918ce077c07e867d0ce20bf211fc1bf04ea1f4411d8053000e02ec0fd86b903bd02ee02981bf04760b2405d882d0d3208fc4f540bb8592014c13a87d1000e1fc40168821037e02d41d5823b102e08c425c800708921a3417c82fd017607fc31682630af222dc21f854308b2138405182510c1a0fac3c74275805a2fc211fc60b02db314401b80c50f0d00b60df823b0d3e065c3058787006e00b411f87d118a205b2121c6b311a508fe2428a8e82db072459e8810816b014c192824309021a7c02980b5105a1b2c26587df0dea02b433e86eb02da044a05ac24300a602d4364882b047e2e34408423f84761a7c0cb860b0f0e00dc62840b5816a1f4411f805284bf1acc36486d084b3031406383251345090e05a813c846f1c1c1b0823706bd08fe1b0835f02f21ffc13a82f901c6293a09ec82117d61f4205ac23b0392014c40b8007090e1e440d287f110421a3405a86c90e0e1b2c4158829105a162c11f835d051213d453840df8892121c043806501be323c09e423f8d460c6c4c686e30dc2025425f84c1151502d60d284870f220d841b38331065e263405a874309b613fa11dc053064a08ec4c7881101da2b2c415823f0d3e2ba4410423f80a605ac41682d5032e0bec17e882101fa08e472186c88477263c0ef867d0ce20bec17e89d90b8233ba11ccb6306bd077e0ef8810846f067c15441df80a62ba4410869f05a2077a118c0fd021e3bb20efc2fb16ba2b220eec70713a906fe1928052826f084c2cd813682b31c1c2a4412f87de0fb41dd40d582d620aa058c31901132f4c18c8d4f164634fc204405380a602244128815025e205c05880c3862a2162058c82910560f74359809b84a61b3a029c12f046e04bc029881518c2162c04d822d03a22624115826d036626245858159102e003c6838322813720540978053102e17f40978053102a318440b808913622c2c04d898902b2162c1e782e504da09c4113863b0c7a072c1f783b3070e1dc43ba8ac70e62035402a4089825e014c40a808183a624ea031c1ff172a084a029c08105a21fc4118882500c6082c0448053016220b45c78cb30f0e0aec5db40b1902a1c7c09740538232205441480b100a620b2058c7f100c6082c0ff803108c608c4412823507520b445c78cb30c661e1c07e81dd0161022603181ff0fe208c44128235006216842cf881b016220a407e86330eaa20b2031c7f10462209411a803105a20c7c41680630b42167c40d8acd1051018e11888250fe2018c3398a33011206fc085810701261e1c0ef80c2837f276c0df82f881131fc4168831f105a046440a891d00a620a2031cb550112018c6d989c303e21e1a11ac62d0b2a084c5aa808911ae36ca118c7f105a2205411a881b00d208e411882130b362aac73982408463146408c881504621fc401885030ad60b44097806b063e18cc0ff80fd18ce12cc1a54239825e08de16d896d102908d628c87f1006204641688815046e26040ff8234846f04641688213046b0c7c118c0991059085610b85150b2e105a108c61104060c746f08aa90dc907be2cd86da825f04bc40841db890e04aa097c081131e076c11081ef025e0b2462880d301e607f40dd8a470f1507be0788ccf0e41076e4a08080833b0b24173896918a204bc0698a6b1049060e4b4818282df108c2c6832709c105b614182fa82d3112425c880882770b444f68e0a826f0cbc4c6897f159d02fe1648741017e11bc22a412f85d607d44b140d981b2263a06fc0931cee068c06f813b07322ab2095c2f50502024c73b812e81b331445448ea081570b2405540bb85f20bf41d0862c8167042c04682c906720be417e862d07420b9a058c03105ee04b202ec0b10176017440880d9016604c206cc05d102202c40d18063017600c42248841090e20dc059813301a62a9a059c063010a26a45f781a3020e04dc3d7821300b201c406c80b680bb04ac05d81190132212434c80b11966260c33e82d505a61bc437987af099e0174049820f016504ae05d81190132212442080b10e021bf442288470afa204410885cd0062118c03182ad0256149c29081c90a06) (ReplayFast.packedGroup 6 0x1f5c3598a3f00f21fbc37f8997095a1104250847280f300b43f381950fae0ef43f581c10f9e03243e9807901de1e7203cc01303821f3c3ec8a270fae1acc51f813f18321194128837700f2157a1bbc72d00aa10347518ab084a312f412840c9864a1acc5b2898f18a20fcc2b981f301920dda1dec1950fae1c2442142f183922d041784391956a00b20cac195033b362c3e941958026064426087cf07221fac14981c105920afc3f786ad0fb20cec0168b4913de24040ca83e708461f744a384b3171217fc313863b12f21f9c2e38ba502c606741cfc26d079d0e4615f87ef0df600b42f78948833f00b44e7819f034e1d844c6835e8027004c37e86c90fde0c7615f87d685eb319c0318bec826f04dc1cf401380261b540098b5f0da1004e25480131746082214dc5e5005908e621b85970ec90826710802c8027129c00941518736119a089c5f1005904062f483f4802712a41de400b8d121a2c34687ef0fc6002c3f580130fda044c08087dc8227186c37d87570d5a165c44a829b0bda0ef2080c6890fde1bec34583ab063a229c3f340138d121fbc00587eb00d61f4c164868700261f5c19885170e0602fe11c82fc815f2c5401640138d7e2244575400b8d1a1f8c34487ef00161f7400984b31b2e132a009c6890fde0cec0094039933e00b2009c6890fde2e2403587d305921a2c54987cf00161f742ff80131dce1f5c016868d0fc61a1c03587d3032e1a2c34487ef16661eb40f9898e80271a243f7865b0d0e054437e86cb0fda24ac3eb400b8d1a1f8c34487ef0d161a1c1d180130016082410c80390cf219fc28985570a9a02bc26a84d10126003402d838b072102be47882f50df100e6345868d0fc600e434386890fde004c005820903fe01ac3e980af0f9e0b24080865f0cb607e43f38dc10fda12b43eb8293044e0724767403982261a2c009800b04120864004868700d61f4c34487ef0d1a1f8c25984cb09aa024c05f803883f307e42c98a50807301ac3e980130016002421880390db20bba218c01300b61a2c34687e307460f1420c84e082271a2c009800b04121a243f7868d0fc61ab43f681131172164c3f3865b1b81044e35a86b7001a0e2c33d82190746154437488f10226016c1c8c431078d004e345868d0fc60e8c34487ef00d61f4c34380130fce1dfc2868593042e22e43d68d670dd22232009c68d0fc61364240868b0d121fbc1d1865b002619e428a83770412359c2ab84b31b821fb45da89470fad004e34687e30d0e01ac3e986890fde196c00987ad072237043f643918d5a2232009c06b0fa6004c1c844d98d1601ac3e9868d0fc61f341c8c02d137a1eb2104c20900d61f4c3d682070721082634487ef0d1a08243f1439180d60bc64c787d2840f07cc01640af87460b2410981ef0b360bc40578a791b66081c3d641018d1a1f8c34581010fd615f40e0858915b21f9a080c68d0fc61a243f7868b0c3604041d187dd0b06163c3f383910f9d040634487ef0d16209c08087e70b0a1f3a269c38315c2279a260c9e9005912d62fc802c892320fc0164489936e00b223ecc21005911be283802c84d318fc134863888db17ac01640d59a9e1b143638ae317261a941f7802701a9119e3458a90871f10dc1c7444b8bde00b2214c8050059107e02e882e872f15d430384230852107c15384450e9e1b9436f82030cc6199435486170a8210841cb8cf2888b15d430384230852107c25c84bd093e14245e08ce90a8d110635785b70d9d10fe1598658885b129c77d41f583ea00b220bc9790059104e0008878882311f442e41e58a1a1a6c3bf856111661acc2f3885d00760c741298837111a0792203c50d07750fe62c28e87074623521fbc83b0059078e0f1802c87bb005c006801506e50f6e00087e6879720dc1ddc91f00590dde28a8376877300043f141eb83d600b21d6c3fb11ca153c1e243a18d163b1a1cfc86d15550e5e25d8a58871f220400e43818972337415386e50cce19941cf846686b32fec2168c3086972d240164339820a28543a6850b04021dec64043278a1608046ca432383920c7e59b802c863b1acc36643019e1600b217cc9cf00590bde2c3837d1cce02d422c42f380021f4a159c2b300590bc64c182fa85db028c728878e85d71a0c33d844f08a20c245b28b2b049a0e3c00642e58d821a9c43342ab91b229f445441c5952a038c5fd816580961c6a074c4370b2e03a20a9c41303621c9a09dc50306fa0e0c272409f86ce0166155802c80af1acc02b81650059015e0168a2f0e12001c19282d10d6628fc59f81ff02d6229431583f30f2a23d40e28059041e176c155835d02a605e438a856900ad016619282d10d6628fc34f8b5d032e027c0a4405793d2088404a8007064a04ec0ff88a514221c2442487ef184a2284477819301c21e840a4801b00b212342c88dbf024624041d586010e56015a0b2cc21055607ac706840305a20c9451f8f0316320d740b2801502910aee00783b4855b01743e942a7896e34420ccc18503321032152c459089a112c32e429f84e23c6214dc69505350a5e21b88a2850f2cc401642838bea00b2140c4a504c509d65fd865c84c7039c72b423b84420bbc17482cf024108c635886d0845f12cc60040ad8902132c3ef80ad126107ee5978a6c83e3062c53e41df833e28741af41bf8c5e)) (q (ReplayFast.packedGroup 6 0x3842c588a103a60b8c33588930a461c8c0aec0ed17f5022606c8ab3109101f606c884911420c64044807d10f623e40b287ef01b2212418c86c50d42180405c407d91f20364424831900fa23bc035815d05160d3c6c786c50392198c1508579053d057606c884906320a444508b230d8e353c29783fd06a2057470d82e887d70fac3f741fb9c26334a05ac1fb08b2075405a40d981b221ec49a8489040e1e840c988628c17170417245ab895216aa06cc0010fde03644314603862e01fa300c2b5169510d62e68d2885cb173417243819a7a0e021cac7070ffe10c20d3c707034e08da150c46d10e907be2cd806903de1c4c4c9407382260a8421a80730ca610140f9859700760e522fec433085101fe2c2800100fd114622888d28bf312d412340cb81961e8a2fbc6f90de62ae4313887f0df917d60b585488be7072c16182de8be3361c06fc0df01250326164803101910cb617c8b4b065a09841af448f850a22021f6c0b905a21fa2174c6c513fe1b1c352861d05bd07762448df705d105960ee818b02c907760b2800110f605e40ee886287d7000443d41658c5e1d4424781650be2139c1f683eb0bdb2b84360448f8c5e17b4424874511f627c447781f5110d059631785ed109217c4496880f1142123c20487730e8a012447d84e71ac619740b280e3193105962c282f7039a0592262c1610989123e2f884e3091e2f6a2f8c5ed109224b4407862f0e8a23ec45080e3150e2984091845b08c2237445a80470cbe0de4240843701d20f342bc859d11de0e0c39d45ef80ae218a2f6c62f01ce1d1456588fa834f22f40d38738857b044452082bd117917ae0898c0482230d840888a408bd300043f6457b8af634322f2c0010fb9005e283880a801b005c00645e38ad615f42c880188a27161428945df8d16176e6b18a8714fe062c08e80490bb3055c19c45c1889a036c22d437386e61de22dfc1f5050614e21b9c37318a21eea1b9c37306ea13d43d5848514e61eea2ddc84b07b700043ea413b870a04ea006c015001a2b72105c3db10e508263578208805b082c016406780ce00b20dec1bd00590bae175802c846708cc01645af9c1a00b2010c021005916ae76a802c8b4f1f04016427d84fa00b2158c2b10059164641c802c815302a4016424f849e00b22c6c7a50059161e5f7802c80df01bc01645778ed600b2021c043005915d6461802c8ae72884016456f92ce00b20c4c189005915a64a7802c851f0a3c01645618e1e00b206bc0d70059157e42a802c8aa31d74016454f9e0600b22a6cc7f005914c64dc802c8a5b1884016452b96ca00b2294ccd50059149e5ea802c8a4325ec01645158ec200b2182cb5700590ad64f7802c855f266c01642a392be00b2038c0710059095e12b802c85430ad4016429d854600b2130c2a1005909762f1802c84ab0954016424b849600b212dc25d005901d603a802c80e701cc01641fd8bee00b20fbc25b005907ce130802c83c3177c01641db83c200b20e2c1f7005905ae157802c819324e452380b303b5031e0d280b9932200b2056c1fb1cbe118203fc9f109a63acc3638ae31a96353c008871b0a3e0e14210872f09ce066402a828b0459006600c804b8fd6012c1668c0b0b5d012e39487ea8033000443b807f11ee0064056804b11d6217c4c78c5117f2031c51f404b90be140c283880b0d1615e40008877131e31440b581c901a623e42918525179e17141f786cf0d92012c5fd8a8715460c1424f8cc1149502b603f86b311ed006603f88f70032217a04ec6b30611006600088770592263c628862d013a00640dd89f2803300dc283801903fa032c121409d800221dc31680c880ff141c405800110ee217c164807f005a2f545be88eb1132399c0718beb0a2a0bdc46c88b1013a27ac05680fd18f502761c18beb11b2000443b85071016226447c8b4313e2147c19289f3038a275c10c87fe80ff141c405857910be0b240008899005a2f5447585031cce148450b85cb0ba6149c0f081f3003202e404e807f17f502763458579084219743b182010a86027414e4527931e217a14ec22719820a72290c507101615e442f82c917aa23ac7338899039238ac5828515816a1172289c37d0a0902b63658695099612041d18cdf01590f4e1e98ac48a0f141c3f587b30a0e1fac6c58877000e217a283c4c10a0e23dc5b688448a171714284c9190059141e000887700ae217a280c48309f513e6142862689c31b2420641e783ce00b226cc8451b1621da26acd8b10890926124802c841703c475641e983d200b2033c69f05a61e141058631065e019c55244d18d3e002a256c0311d3e200a249c84b00621fda0a5c4b718322fec0a584e2885f10bc2ec44738d5232a2220c9690f7d10c6493802c881b25d401643d791b621bc1eb86b30d921b3a014c02912e50fd6468802c87e710dc2ce865887cf06941dec49300590dde382819485e31acc2dc86d284a32064016424d950600b20e0c709032b3214016415b849a00b209fc00b0fa901e6316800b832a1f5c02b8013077a1fac0ca87d700161f643e781c100f20724178898f0fa607440e5802d0bea36943f780dd1c8e1c743bb813f0a1a1f2429c87dd06f2346c2118ea6827f181c1cb8d2f0c7a1384273829502b60ff203cc079005a04fc5cc87d2827f0b245ea4079832a) (q (ReplayFast.packedGroup 6 0x11f4206808700660a7413c82770e161be433b809c8067096c18281f7006601da001c00f108e251c25981910d660d1c141847d081a000c0e2808f0956126c24b803503e60a241a9831b06161a041808533106e193459481e4806b0714259803500e238c429c853b01261a04286830b0636243c0b9891b00fa0f0425c8e14800714644a384b30322003c42386b300021f4c141847d081a000c04784ab11362c64427831b04960d4c3d7828900fe07cc02e846f00ee087c05382a3047a20dc59484d6811f1acc23e828303220d1c1fd84030ada14e45c281f30a1a0a2432683530e160c6c2fb4003801e211c359847d04e6103428c894703220d1c0e481e303d61ebc3f982d900fe2ecc1f483fb00061b5c0ba81e51ce205b45d2858b044e09b40b183ce80071fcc4a38191001e211c00087d310660d1c03e808f0e16000c3448d990972217470a821d0422042406a831b139a20ba06ac9a71c0a127430b88fe80ff0b643f9819109ce251c2e080010fa6123458c849b08a60c6c702835306a20a2c73886fb00fa269c25c840f081638543a987330212050406880d308c2053c62285d4801f0c5c64d86c51a9e1b1c57189ff0d4a0fbc0c28421001e0b7c28f80d5193621642c48a7d08460d345e88198801f20bc00087d3001e01f40c2831b0d8a1a943508b930d8e353c64d869900ba1fcc10a807f0b9a05bc008407f9936353c36286a50d8e2b8c1f7807e842b2b8c1f78c9b052601fe03f83d4830b1b146a786c715c61a941b483ef06a20d3c2108185000206641e8828b10b21fcc0f7c2ad105d076635c807c83771c0403e4181899601f2008cae31a7e2f4c0088027188105d631785b91d81032e383876881571204263801c80771c1c4ea8225046d000e01d807d0b1615e40018567015621dc065883102ea2e3443c8883144905d643b83770bdd032e2038876815700ec2c5858f0156032c0ba8837108a1c1c23682b307e505d62c5803b019605d458984e111ed05d62b3858f0076032c1bb8175162622ca0bac707086e11b421f40cb815600ec2c580cb02ea211c5d4884482eb032c01d858b0af2163c2b381750ace03b42308a9d06f20c8a0bac8b111ee088414188af11760de40e48a7708b22cf446c84470fd6238452640cb815600ec2bc858f00fa159c06588370d461434417862d02ea05a43b341758c5a143434482dd0ab617fc0c0883d02ea37cc2598d67038a1eba0c0c6a302d105d6316850d0ab617fc16e86a30d121b042e2853b1be60e3415b837081972e3403e40ab8af2032c01dc58b0b0a15e42c78003115a23ac439803b0e0e1da446a88ad047202ac5f587e68157235421b8707090e00740c08a8702ea2bea01dc585007602ac42d82211d02162c2c288eb0b1e22b42bc8beb11aa0fe410a8c51131e00dc69c82b70f4d02ae001858510e6162c47587e7015623b438482bc815701f4001858510e6088401d8e810fce163c45686890af202ac46a81ef10b502ae344885b0c5a0b2422487a8807701f42c2803b171a23b201dc58510b6162c2c288eb000621cc38482d1064a22fa001c07d068e1614323803b000601f40dd858b0b0a15e42c783470ace07942bb80ab05e222ca055c00f068e07942ba862d05a202ac350834707e211f429a88d3092e0762055c001057e003c286862d0d120d1c0b480ab03cb006426c40ab890e0ddc21b81e509ea02aa0f2c0fd020e2b7c1cc83c305ba0e341b840ab8c5a02ac1f841bb80fa1afc0dd8aee8077000c03e803b03ca06ec0078315105d07962c5885f0af2104443040cb8b16032a0e3c377116506ee2c58579019715d400c403b827a01f2001c3d900fa000c01d8eab11b500ee2bc858500062354286858b11b2163c454862d068e159c1bb885d1c321acc512838d11062d1c41e88d301963142001c5790c5a16142c783470ace000c35f83750d66071c65581e510ba179c0dd803b0db22d1c22841c78af218b42c580010016071c00c84d486eb191c03e400380fa16141a3864700fa15e4286858f0ace003c00080031122071c45983150795071e31683a3042a1c4c4708375089e071c36e43d980fa16142bc858f0442214442b885b149a1092178c85d133a0f641fd82f08d0f08642ae4301871a0c0233ec5e910f119c642b866797d61f52280c4c70a011996263881c84c7191c09e883104c621a232dcbeb0025192e07184608c8f04f443944b183fe12c231fc82f0c672ba442b462b894e18545748bb28c4b129c2548baa8c431794434461d877221ba30ac4a709523a42300c8bd086117c6384885e8bdf20c42efcb1310f113fe5a1887889b7212c026885e885b00043fb41ef85922b9c34f81ee87d71cfc03e42e992d6215a150c7db0952129c63686910d9d07be3c48870832708242d5842d0da1060627f84db003905961c6896a81b3121434d81ee80fb03644248ee502ca23ec03e8863101e001c3f780d916da21220b2c16507d60364424807d101e218c0038ee482cb01f42f7880e8113121c03485f080fb218c06c884900fa23ec04488f902ca094c3f7819311de074c0c0893b10f5064e431807d11f6022447c80d910a62122044c86300fa23ec06c88491142162c044831310f601bc192819313c20b443f7852b0f42038400d82a111de103423e86c9163212ac53285df0a6a22d2150c0d91092) (ReplayFast.packedGroup 6 0x1a045eb8415859e2ec21e3c18106a10e961ce846685af0b6416b87ae83df01440f743118ab60d4c1d2403384ee0c8c01942bf8c0a2f1a111c8b304462ca443c4223916607c43f68223116509fe1248308844718bc02c824f072e0c9c486835c82cb001c3f6841515c903660b280d882472ba442340ab85a2083c4f68e0280a7121c2408c350fd9005600a81150b8a0ddc26380530e0e13fa029c1150b8a2d0c0558115098e12541bb88790246069402941779d320452091c1150b8a2d0c2e28377024502ae08a85c506ee02ac5a1812388da132a055c1150b8a0ddc23d80ab16861fb2055c437022a17140718177069e13245a18377101a10dc1d585670b2e16744768425142e02ac73381cd02f2048c22d822319e905de08a85c51686038c21b84970936126424a837702ee0a1413f8c35090202ac0bc811d01fa0c4433b847882ef04542e28b4306ee038c21b87ff0156107a0b9c001057d04561bb81bb02ee05cc18a83c7092a067408a847d0bd104560dd8173062a05dc1e38495033a0ddc22c84370bde0454055844511b6211c58687ec888b2c4c200c83d17d61f4a1e3c17308b216dc200837718de2c4c5d94173837610040b9833386a619ec145827b001905ce0b98333150e0dbe0698e68866705cc19985c506ee17bc1f88ae90d8e211a199c015037612541a68115066a0aa41b341738b8a05cc0d3886e82e70ddc4b788da822b1ffc1998450802b0ddc20084ae801b00541ee818104f211d423f8483069a05cc0068323022905de23685c506ee132c0bb836f08b22c4c420436f880205dc22788ad03760d4c46a836f128a12cc222885a86df06ec20083eb03c23bea0bbc1bb08020f1c2b3836f0b063a1c178841b02ee1ff21e3c1e1099e06ec20084d5078e0d4c4548a8701a6171467d83eb15d2285c72e8836878f133c43e83770b8a132c20085b708b20bc467d8837142e12340eb83c689ab0a2c13d8cfa899f0df42e28cd0899722cc43588ec86a7060413c8352880709dc20144518e0e13b422887fe89930acc32b44c788da04f223ec5c512dd11ee18e800109fd116622c803b08fa11b422c847b06ee19042e2813d062a0bc44b788ed0a5a12540ce874688fb11b42e2837710f221cc5a182f10ad634a223dc3770b6e190420085c5001a125424c847b10f22d0c13b82bb06a111ee4b785e888b311642e2847b08aa16ea23dc37708f511662e2837708b211ee18a8b4310c1116644083e708da190c2db86410802171422c801d092a2f7a22cc377090e1164178885114ea216a22cc13d09fd11563ff83bc88a70cd41998092869f168c21b870712a105de2cc82a306a60d3c27481770f8d11160dd844488a30c541a6400d801a2eaa227c28b04f63bea222c27706a504c60988eae887f09dc1918350879b10dc2cb83cc884b2d0c20fca8711b5106e1518679051609ec1ee855a88230c9c1a7440f90ee0ddc43c440b920a21ca203c87912b20a82202c11909e613ac32d80e310de116c34d83a31c110f962cb853e81af056c1f280d717760c22201c2bb069d0fe615d853d03b20aec03e43d98bfe0d321e9c19704790f460ec835087970d4c27c8350878f0c646cf8d8f1d36341c0e783d28787078421443b5862a0d3a0a8c5ff02a20bc21d8c11317550eb636b870a872f1b5c26e438f8dae1c321c5c6d70b510dd636b85a486b31b5c314407d8df201f21a9c6ef00f90d46379807c869f1bc403e434d8dea01f21a1c4cf00f90d06365807c867b0cf403e433f867e01f219ac33500f90cce199807c86770d0403e4331868601f2195c62300f90c9e195807c86470cc403e43158c3e01f2182c61900f90bc630d807c85bf1bb403e42bb867601f215bc70300f90ab637d807c854b1bfc03e42a38d2a01f2145c6b700f909ee35a807c84f31a5c03e42778d3201f2139c6ad00f9037e44080de84b730b41ac423d8cd213920aac58b02a908c664d82a4844b1a3c1cb421f8d1e111210ac6930575084634983b483f31a4c2bd41ef8b122a82064c46301910676243838e832f1a3c19341858b260ec20bac67708f505be189898882b30b5c2c6414f86ee00620a2c50d03f1049e2cf812682870ae40ac4141890e1d0a054c985015104260b5856e814f1abc0534023894e008a06ac69b0e25033e34f8196819b141c74140bf8a0e2cea053c5e10b8502761bb809980322112047c6d10d9e39ac14d862a810f2ecc20d8614810b132403e407f8002067203bc6fd00f900ce16480bf0a2d008e36482308007362c0008003013201f442089470322170400788470d6620cc1a38033012a15a40f2857d1202008c2e284b505362ecc24680750fe639c45d2888b18be18ec0b18c5680eb00040f7402380021f4c019800f108e1acc001809900fa15a43c68023083e39c2011c191128e12cc1a9831b0a56008c3d782d906160334067882f17121d6c31b827b0aad008e04280091476008c1854035810a161c03881e903e500ce00788470002000c04c807d0d6615a400788470d660004001809900fa243c2958033012606442738419128e12cc3e9834703ca2ca441b8023013a0c2c0ad8143028a1ebc5d9805f00ea12d41c58405006a1a6441740358df217dc1d6848508aa1a142aa854b078d00ce00788470d660ad44174003928e12cc00788470d660d1c00182490506))))) (q (q (q (ReplayFast.packedGroup 6 0x100c1a885ff09660bd2059c1db006202cc09680f90a0e03c40a840f98f2e03e2044c881011200c207cc031113a1a34224827700ba35a432288b3063603e41e8412d982a0fc2059c3171d66364c28389330bea04b405941db83b62182078c16b090e10dc078854882a322cc2c18151042a15cc1f5852c83b70c5c0ed81e717d1076e18b8eb31b26141c0ed856b075220dc57488a883b7364c283816b1d66076c36388370b8a15220edc50706261b1c2e285f50166215c1088850833b17342be8d1d0626341c5ad8a3517a6020c05d413186622d72095c277025503e6018848709660d0c23480fd01f204c419d888082ef060413c81d906a6131c1a84135889201a424384b31a3211a41cc80fd01f204e427889ac81b7036c203412b841e0ab2090c37d142504562fd81f681bf15f421a40db801a00f406f81bb0a0e036c0068b131be1037e5898831001a00f406f887701d621a421b85f50abe05dc0f081130fae2eac0718085150e13dc240886e81d708841be80eb0c961f5a075c37d14ee124a06fcb131062003401e8dcf01b71f5c064c0e316cd02ce1788572801b003426a800d0192203413980770d9e16ac05986d0819300343fb803d019206ec13d801681930c5c01e87f504f6005c06d87f304ee3acc3fe83a90192280c401812117fd036e5748eb310061ff40c083048167129c02ac29b18090036095803d0002003426780870fd606ec02a812b0002003401e80870fd6133c18b8eb30bca10dc0dd82790302120400e81790c260c6c1a886a11255015618b85851d6600043ec83b9150e29dc36286c701b603ac1c1851f0d4e1a9405d865d0e5e0a4402a86710452100c10082f0810f0004040c27b099d0036040812b001a01dc0dd803d010e006413d80b301922182059c03d04f622cc43585cf0b8e0df430781d5039a08c2043c01904f6236c3468d1f1166082c43080b301bd0036040812b0666021c0a781e5022a00342418181062a0bc44308b4d033a0e9a006c2170906060413c83530cf60a2c23c852d001a04342fe4115807a236c68f88b3090e10dc0ed811501e210a208ac68d062a037a078c1150a5a021427b4087807a021c24181d904160ec2043c1fb05260b6c07882730b561b3c368829b094e185476882cb0636021c12a830881e3121c31788db1da20b2c0ec820b063606bc4408dad09660d0c0428c67029239dc07e80f1026907ee01e81fb11660ed613986cf0da2129c3dc41fb9a3e07ec46d4333807a04ac18b858504f607941998487086e076c1d4868b0a061b1c2e283f5085217fc18a88810a8239dc0498399078a0ffc44b43a985e224cc1f24333862e3acc36286a110a209dc15d840315020bc213dc3171b25020601e812b010201dc1d4807707e206ec6c981e4810300f4095833304f20604241827b0102211c139809d06a60d4414283b19102132213dc181007a0c5c2268eb3106e1b1c6c985c504f60792199c12b007a0ccc0408847011f09cc04743a98102211a199c333062e121c2268eb3106d0cce18b844d1d6620f453b86c7106e364c1bc85c503ca09ec21b81db096610a42eb831507320532182c19d05cb0c54265427b886e076c0ce8315085104ae0958406842f09ec1828352825700f409587d701c62d9c43b81bb150e21bc0c0827910ca0bdc434848116ce21dc543886f10ca0bdc4348437003a05e408e845b01fa2802095c03d09b2219410b81bb10ee102c0958585150e036c172412b90d2121c437884b0592291c49c83310255085e01e8865042e0ccc4378a8701b629dc1be886909ba121c43b843709ae076c27b83b111010cce0c0848309ee13ec44083b508660c541994217807a219410b886f150e036c53b837906fa21a424384dd10ee005421b81db08520c5417883a90299076e04681da89bb16141724217807a13640c0848310960b245238f1712722d346fb8331042e04ac1d343b5807a136443b840b10d20504165820b076a06ba26ccba71061123e03b827303020d4c27d848f06a1135e243864e89ab10b43e744cf80261fb2226c1d30899132e19d834c8763021418a83c3076210a2264c181003a0d4c20c85ff0ab111361898ada8807076420143eb85160faa03dc669089a1f1403d44c7850a0ed619f8092867b076419e83b4895f0adc12740ab800e0c9429080ab0ffd12662e28142803f0aec00f4495868201642d3429d853a0fd40edc343033900f60ed8841007a2c4c476444f83022d3212bc36706c20cd428a419386c6051e1a18514807b00f443981db000600f4439813d04e601dc0c9403d828e00f436482570316076c42082a5100e04a6024806b95ca03840358bdb153a2a8c57e812884af1f9c037885a807b00f40a3c05710b500f64038ec3053612d477d86b1092a216c22781db1082039c08c8a3f11ea0ad4447814704aa095c125809301ee29fc23087a7115a0de402d803c892b1f9c196885a88fb129c0d2850088b3055c60b4451864e0d42227c023041217e477d4339867223c2154c2a9125d096635184b705d906be0ec834d06120d440d782a284170b2c13f41db83b6263c42d41db889e00dc42d820b10e6076c12c87a6889f314442d42fb86be0d8413087fe855b0cec17d420b868e191c10581d910b60aec324852b12d21e9a13fc1d9067a09fa0cac2ad03290bb657e82ec884b) (ReplayFast.packedGroup 6 0x302408e40c3808601cc059c7ed014b19242448440813f0c9c0f64073803e003415282730da239ac039818b0956038c5f5848d1a72047426281610f261d2c6b1810480e70654040801f001a00f415282730da21b3c73585c50956123466885c1070a0e0c05981c9014a0b9c33b813e808700f40218847174e003400f880d10c209dc0b24043813e003400f8273054a01cc01e8043174e20ba021c00d003e09cc152804300e7022c0c7843e8087003400f8273054a00f402182a3064e0d841a881791741010e417856b0b82326c13982a501da2ba454e8a6f00e6118422d81cf0e3a04ec3bb8017073a010c23385ff0821027e00f82a5065a20bc01e8ba7003e027c152832d0fe9027e152809f0722068422940b38bba148a04ac0950f9d02be07185c104e9025604a8110814b25a417782e701e60b341f04095866a0aa4229401f812a007c00684c10005025601e800d003e025405284c11061029643280e715d22b942308b3d1ac6055c1c281cf1429025600f82210fae373c047c83115d2124a039c38503ae2652031c1570976282a02ac18b0e69007e00f842d003e1fdc039800c807f12d402a401f80c6007c01f8001032a21da01fc06300022194031800d007a16140c5890101c629fc5f58bdb17f60474434886f1a72111c32f80fd02ae12cc01f88f0811709dc005406380c6007c006803d032a16140f282930322251c2e08b29174a05b44458c9b02c60e7c1138155039a39e2031c0630fae212c043c2c903b9018e26c803c803f007c21680630826007a031c01f000200f400f800d10ca01160c584e713e2038c53f80c909a62fec0c3871a806b219439b8830803f007c3fb87cf08d62034007800c803f021c022801f001a00f401a8063036a19f2031c003001900d60078035035605e42738c9b09a60b2413b8063119a0494628408790c2212c00f803d001a000c01a817909ce326c269806303b20b2c04581ac80c727c404a83171a9e3acc38d401f803e0114006806300e71f3c235800280c7007c022800d007a000c031867d0b0a09dc4c781c90f322be42588b5480c700d403140458fee00f42c2800d10f2011413b85ef015a134c694838506fa17044f885cd10d200640ec82bb15020bc4039401f803e212c01e800d09fa18bc04387f9101a134c4f88191062e139c6a783551d660292043c03d001a2184317884d0c0501ce10581d9054601cc19f807d02e236b2039c03d07ea024c21d80730b0a21942bb85971756194c24685c518be1972042c0030bdd007e01e800d1096007c3fa886100c7134c64d89f103220c5c2738eb31a9e352c38d401f801a007c3fa884b0c5e3b4c18d82cb157a06ba01ac2930b0224142e684d3193627c43608b5902da18ec05d84210e5e0554137849d0332138c0b18ba4803f003400f80031061007e00680030bbd003600f800d00c609cc1a08361006a0d3427686d0810300f42be80cc80db09e41e3401f803e1254006403583be0d8200fc00d0682007c040800d0682007c19183430a2a023a00fc861001a0d040368035002e0acc0428063069a0c5400f4085801a00d400b82b30682021c1b1808506860d043ff84f1062a10a41e185ea810f02141a1834108a60b7c21e80af0786301201ac00d007a018c2e6857d006a02ca036c00d0682021c061806d0103076421f406d801a0d0404380c3006609dc06d87ff00da0cf4422406d807a01b404040db86820c8c0c940c3801a0d0403180c3069a036c3ff83630566217a06dc31510bd030e1a08343010a14541b187ff09e2217c18a84290786044c5ef40b38682169a047c1d9056a007a01ac3410069021e01e80c9010300341a08081099e21840d2827706460d9428a826107da042c460821d05a60bf2040c00d068200f404387d5064600cc3e98bfd010200f4006834100661f4c1918bfd08621faa043c087001902260cf882e810f0d040d2825681030d040d287ff0fa61fac18a8ae9069a06043f14063864e003202ec32706c614541a183d0806b0a2428a863b06860f6200fc7ff06c500761a083270596082c3ff839506c6051c0d7401383b21142006c00d003e036c0008013003a00c4231822108d6021a00ec00d003e0ddc28380db007a0004009807704e6017413c818106a20c6c040807709060604139835304f20d441428881003a10642ff83770a0e15f431c85c500c601dc241818104e60d4c13c8351050a220400e848f0952129c580837708861e5c0ac80350f5d0206426864480bb00f400680db003e000400983770c66017458b807704e6088468f8081090e01a4044864912d225f40c1813513260f8c33b83cb0b35022600f808780ee023a040c0770769017641e864912d2375a00fc0db0002003401e801f00ba133c1ed80810a0e030c0f382c9026204ac31a81210bc9020602e80db010e00f202ec03d001a036c00f8463006201744304063828205da02ec01f00ba06ec13d850680bb120c0c0827b0a0e05dc0d187e4803f000403181bb0a0e0204059879700621a3406f805d003e22cc034808912760724119401f862615f410a8213003d037e06f819d00b902ce13d886080c7000405984cf07720f6c13b868d01e2141c0b580c303ce0b242f18591042217945a785a3086e37d432b85ff00c5030e00087d901861f4a078c68d04ee15f40ec82bb05a2)) (q (ReplayFast.packedGroup 6 0x22cc3fe86c900461ee40414041802e08dc22a8285069d00fe36480230436010401c803e8107079c02c81ed01520d9a00ac03d0112161400a800d015a00143448047010603a45a183ab0b96174c589888b10661f4c42285c101c608e428180da811300140568015008e005c0068083171a2d0c24c87f28107003401e8b8d0fa637ec41b4015807a02b42678015000a032442386c90111005605684cf01c600140798083002e0ddc3838437101a09f400a852d0cca107a041c005015a133c071803d001a15f407d8d6308b630b45518bfb155e19a407c87950fe62cf43598083019a23d404a840881f3001407c882f0fea129c2548b3d00b22f7c0e4854e81f7001440680ab8156218207cc25f000903ce05684cf01c600f40798a69013d03ce05684cf01c6001401e80f308c20df441b87fd11662a7402c84a709520724055854f17bd03ce05684cf01c6001401e8c2d01e6395c553866d0502171410d884681e70014075c25f116502b600280ad07ce00640238005015a0294364824e815b00140d280ad01d300340028689008e2d0c2e28b13108a1c1c218860106360ca421e8cdb01bf17fc21440d7813a211a056c005015a211c364832d105d02b601e80ad0b0a00344458005034a03b40e98ae9178a0b8c05c863f058219ac16182c510c2213442885230e4e0ddc36486b30b8a1df442f847d048e0e745ef8d2b01aa035a056c0ad000a011c1f38016815b001405680dd834a001c40686c905f102b60d287f50b662182002c0ad001a04f4002808f1b9e1fda002c0ad001a04f4432803d0b0a001441880ed1d36074c5e2840f10f221a424386b310960ad4171866b05860b143e285230a4a1c9c2e283790efa2ba4437839d021e34ac34e88fd074603ec27784cd02990016056800d027a0014317808709b5011e0068b090079001616d800d027a00642078b43001a1a8c01e813d0d12161444585d30b9602b443285c10a26141443483790a36147c2438437000a03a41e6886f008e112411682290cde09940db8e60800b00f42c2888b0b8214141bc8513001a1a8c34480db08ae19bc00281b7045228b42a24005800a0b1a06dca8717f619742108780815b003409e8865007a0c7407180ad10622e3420788790c5e15f435980c90fee03341318b6b1b3a075c0e7838310960ad406d821310ca03745438bfb0cba21bc2d683590ac5036e01e800d027a219418e80ad10622e34207857d019a038c5b581cf1b3a04ec58740cd894a19b458740c983a62cf2056c00d027a02b426087f6815b003418e803d027a02b42078879054215f40718e670192116c2308aaf153221941d583d308090326006831d007a04f4056840f01c6061c2be8e6710f22194344878d0b8a1a4462f8d9d091a0e0c06480e30d1205ec44480ff08e61972064c8651a7a1db431d828d0c2d02b6006813d063a02b43fb81e70d7e00f423d85c50b9a005c4b280eb03e607dc5f5886907fe09240ad886f086e168c07483750ca502b600680e3027a2194344803d0b0a03245438b43003221bc2e585d31cce0bdc6b18bfb08c221a42ee84210cba0de43bb891501d1027e0e388b0812b09142da408d8492198419b8117060d02062ff83a480c3018404080550f9d02060308427011a01a2030c069007a0254046806114d2034c11d8dfb0fa501860348081012a023400b8061106e027c42840618566168c37380ad14b620bc0f382af00c20c3c17340ad801a1a8c344803d0d8217142e585d319360bb467484670bfe18443298bc10832331a04fc1e7131d02560408069002e00f4003808d012a027c2c1837d015a20ba04fc08d0566003435188370c9200b43bc850b0d810256003855f105d02365c6800c810301a40068017007a04f43fb8b13106203ac0f3800d027a259435f838f007a21a442585910bc62d3c694808d0b8a06fc0fb85bd06e901a600b800d027a01a40408017007a027c0668095038237ec3f640cd807a37c4261884713a608ea04fc017013e02540e088b3108e168c11d81e7055e00ac20a82e6813f37c426188b30abe211a034c017001a04f40348081901a07043fb4069807a29bc006813d12ca005c0348055010102560068055063901a6034800703822182034c00d007a21e4434884b0926112c12980690b4612e40df8907048217fc2b581ff07420f22040c4910fd901ce70786308097212c503886e808704fc34f87d480670ba43fa401f90ca034c6fb8bfb02a5003601e800d003e010c039804b0102032400c82b70066213402240818096007c021803d0102032400b4081856e0acc061404b803e01cc01e80430102012c3ec8095019a1faa04ac2b700661f52025c585095e10d40254081808601cc01e801f012a020421a8016812b0adc04f8094816b0df405a4073807a010c006807301b620cc022804301b601cc01e87f301be032442240f1864609dc02c81d913a20b444528a3f06ba059c1fc84a10ce9037e00f82b700b2030a06dc07316da010a039c043003e00f40398e9b0fa612bc4228833019b161430540738086007c01e80730fa61f3c18c80591b26005c15b80c3864e0d7a039c0430d7e007c01e80730fe6016425783270a422d2c0cd827f04920b5c16c830703d204540a440738632364c25780168087007c006804300e6030c430827706460b2417e80fd0316) (ReplayFast.packedGroup 6 0x36601780a38006212a017c18f005e018e0a381490d661b4c07d815907f61ef4734402f831e051c344818f038203cc426882f10be052c0178857097230dc68d806301460e02017c0d9005e07245cc402f8d661b3c36980fb00a626cc1fd83930f7a0494017835b021a1452079c18f0286070435f87d5105e217c073814b01e62a1c42b40f38fea039c5df858b109a118c0798851084629240f78cbd173a0dec13482bf027d0436086813283130624430418f831e218206cc0d901e5063e4ad818981f605141b780b2808b036c022418586f2012a044c089136607ca0c1c17b171a1fb4745880c82f71f4c41b8a7f0fe503ce34d80fb01d60e8c4d580f282ef0eb4089408380c2020c637405d868201720b3c36906d6059c43e41759b622aca0b8c2a5022505b619382fa82cf163c1db40418082141a09ac2c902690016288800482bb109400240d981b20012053c3010009008e05380048023008c00841598b7e00120abc1c5000905560c4800482a707ac0024137826e00120a8c02307ad053e1268004829b0a1c0024149882e00120a3c283000905160fa8004828711bc002414187e6001209fc023085d04f60f180048277154400241358a4e0012098c1450009049e0938004825b08d4002412b85d60012092c5af00090486121800482030404002411b830a001208bc0230afd0456011871882271034002411187ee0012085c7fb0009042629a800481ff165400240fb8a1a001207cc8af000903d61a2800481e71f2400240eb8b260012074c77f0009036e2b2800481ab2dd400240cf8f960012066c1090009032e14780048193158400240c194ce001205fcda7000902f62a68004816b14c400240b3992a0012057cddf000902b65618004815314a4002409580460f52044c31f0009021e5c280048107097400240818a6e001203dc59d000901e61c6800480d3008c1c3406183fa001202bc5330009014e29c8004809714ec00240478a1e0012022c3bb0009010e23680048083167c002403d8712001201dc5a1000900ce2ba80048057094400240238a32001200ac0570ff9003602b8802800b0014006803d027a0054344802300d2161401988650b82222c01588310082021c18e8a7f0316038c5ed811b10d2138c08e8447007621ba020c00d027a212c019cc9b000a00540118069005602640e0803d001a1a240028015004601a42c2888b0b8200cc53f818b01c62f6c08d88b309c6047422388db007712cc25e80fd067100ce0028015004601a401580b3108d008e0118119006600ec3fc836d098220ca01dc023001a1a2401e80050afa04f40a5818b01c62f6c230809115462404336838515fa34f4370832104da099c1358bf70c7602bc28f81b8806700ec019802b10663a5c0604033806600ec0608e5f185900ee006803d000a15f40118e67029617040c580e317d634e4020811d097a1d240824033805620ba011c0330076008c37387ce807700ec00680051936005401187ed00f2010c01ac2251a161f8a011c03b0066003409e8023007601bc01a40418692119201dc7d5007600fe324848912d21eea01dc033105d00d600680050c5e0e5c1274033801a1a2401e80050afa024464d85c1027a05740768ae91dfe116c551866915fa00ac0198d3d09be1b8414f803509260c7201ac4ad114a1f3a019c03d0afa00ac002800d0d1203b45518afd08c20de422d86691dfe2ba4537815d0122326c2e08d3d09be1b8414f87d500662142015cba70079008e0438830803f0c9454b40158046003409e8005007a005400f8865008a0c7200fc0150046001401e8c9b008a001400686a30d12008c01e85850d8a0c6400f82b319362d0c2e985cb0b8a37043e980b50596142417684b90fc61f54192835d16ba033c0d487ad040e0ac200fc00d0d4600f46e08099003202fc59e87ea802b008c002800d0d4604f401e801510ca00d43448dc10b0a2d0c2e585d3111602d417685c110d212e400f886f090a012a011c00d0d46001401e8dc100c1005600686a3007a370400a8b8d057a026200ac00d000a1a8c3628b430b8a1afc1cb82b3063200546a680230c923a7c28489690f55008e74f883c802b00140068689007a1a8c2c286c50632170444582b319362d0c2e985cb0b8a370441786490a1202d400a82590bba1eec6a688510046036c06a8856804700140068de31b2212dc5bd871a802b16140ea851d0a3e01ec28280bd08b9001600280ad002a00ac00c803b0faa008c01e803f0b0a0034015888b1686174c2e586a30d12038c5f58d6319362fec53485dd01b628f4361817b183500ae0238023802a00140118019029e00ec4304023808202b426780e3000a00545518a8708c2116c1bc8447005600863648023033e0824010824717bd00ae006803d00a6236c430869f1046067c3e6869d07462afc07a8475005613bc2384041815a133c071803d000a29a445980eb0d92008c254820919f500fe041803f000a02b404087cf008e0102040c083075600fc0068005007a038c5a185c50b9a172c2e9801719362fac5fd82b30e0e10dc0a188030842195406587770101020e056803f002a0014006803d168617142e680170e0e020c3e78dfb0ff900fe05684cf01c6001400a803d14d2022407d86c9004600fc10484a9150e185460283dd090200e43ca81748113))) (q (q (ReplayFast.packedGroup 6 0x5e08980170e121faa006c7e3002e00d4006400b8cce00b2002c463005a004434f800b00ba03dc007857101c6062c08e80fd0d1e181c5e5869f002200cc01f8005003d00fe01f87f280cb1a7c3598f1080bb118c01680110d3e002c00bc18b0d66044c38481170252005a016c05b001e181c34783ab0ae220bc076802d1546116c0488afd0cd2127c3fa402d81da004401d8461028e054c0c240058076004457280fd028e02d409d802d00f219fc34080050956126c068405b90be07040084035801e1a3c6dd80350067003c00ec18b1a72087c273401180660074008803d818e2182019c033003a04d44304033803a004401981d910c209dc15a805c8067003c00e87ed108e0384345889d00220eac1a3803311ee181c2b8803d101a21840c383250696016c63783e900ce2dfc600876d00ca222425f813f064216c414f406781c22a8a032c00f0ae21a2c5bf8c0111122fec0128c3080b70b44192888f0d7a1454295830b056a20d43ff80930872016c03880b6807b007400880aa803b00ac00e8011034a02e4022401d807a0194008801c80cb00f4008803300ca0062030c00f0d462dfc6008b4302c617242e8806080cb003c3518ddb1802058c0a2898f19462d0c2e487d500c3038c5f5825a807b004401e834116261f4c5f5832700d900f63518061007a0044231800f0d46376c5a185c90ba2300456b816306321f4c071825a80c31b1418c8400807b004401e8049971a0262019c03d0023012400880a5002200cc0324037801e0c8c13b81d91501004602483ab006e00cc02483ab00c2004418c883d05a202e40bc8b4b09c612e413f4011956620cc5c986c50d8e2b8c00886a50d4e0fbc04a40618c7e00ce02480331d3e2182019c0490066017e1d5803792d2122432483728067121402280330d3e043c0d088cd0d0229ec02f813901a600dc059404980c2012409a867080c3012403080658246236a031c00f04ee07640e14061888a012600783ab08c6018444e87ed0d16062c0328063101a15e4071804880c7018c4304065801e1fb442388610d3e0194035832303b2070c07e8ae480cb1a7c0b24063859200ec0f3807280c300ac23183ab00c22c4c00788330fa61fcc34580e3031615e4024c049023a358c2ec4061808a2c4c01fc03b00b2054c03380af1c1e1ebc16a8630807b01ec05140338d3e043c37b848500ca2c84186402d82a600ec030803c801f003c031802d001e051c01980ed01f600fc5cc40339062000c04e802f809a01da016c02d07da003c016862d00fe002c017883105a204842238b0e805f00b4316800f0016038c019800f005a0704316800b028e05c4010802f0316122c08e80fd09c624fc25982ab113e11dc341855305fd00ce007802d021203ac31680fb028e008409d80f9014e00cc5a38120804f0de405f400f805a04d40168083011a03040ba812d108e20c43f9800f07e202040f28e710b16009c41b835513122b8c0c6817d079e09c4136863d07662c92013c8330756046c41e86c714ee2a1c2e886c5004e01a43b980ba818302340ba88471d5620c2046c08307da00b2041c0830cfa2c4c02b4083810600b4316808d108e1fb406088a51166203453f834108060cac02e40c18c5a03ac09b80c1101a01740c58b9915ca2f6c02481cb08b1030631680fb06561a1a046c083162600b419187d301c602341a08a8700db20f40ec806c811b00b404688a502f502363e9818b01c62a1c69c811d107a12cc07e8d3511e1020e0b98d9b010600b4316808d114a030444e8847099e22cc40680ed0b1e01441688325030e298465e811f01fa1984181839503fe23dc11f822b03a2072c1468c17179a128a060c8a50d461a245c688330fa620dc3f980e301ca163c0288a5314c232f45f585c102f2285408280c103661d343928844811b020c01680cf108e0c9407680eb01f6028c1a5808d04320d6445c841e811b03ac31680fb01d215740468358819f2e3435186890fa62d0c2e28beb01e9020e0168085010622940c14083805a03cc042832501fe020c1a580cf18dd03fe07586890c5a03ec35186c102d217145c680f581d603ec41e876711720b742ff86df0966359c3d7807980f2055c02540f3805a021409b80f300d7211c3f6880d167a074403540f38d461af419286c10a56171415a8a3f111e20d40498157056100b601680f301ea01de03b811281eb00b407983770042136a079c18901b1036e09f86a90409022602180888103036c079808080bb1ffc02e40f385e206ec02183e481df0dfc07789728183036c38382b300860d8c579865081471c1c21b82b300861962040c08101f60bc40dd81010835020615180fb05e206ec188405785e620c2019c497095500be35986d301f603e41fd80c0805b00b403180a2805b00b4051802f10c2212c3fa831703222c2c0198018805b028c01780ff03ce015c07f80fb03ce0204085802d041a0dc409880f480af03ec02b867c814700bc051403f88c207241bc8052805f00bc0b880f3005e04343fa811110a229fc01f87d480af020402b83790b8a17b2088c0eb054603ec0a28111010217141bc85ed02ba020c0a7828b01a61d7a086c0f301fe03ec0f38081007208ec24482cf015a0dc2079c02f02e2036201ec03d009503664308045962620ba017c02f031e036407d804502ed) (ReplayFast.packedGroup 6 0x32c1bc83df077e2a3422f4009801e001400587f71062219400385710c5e003435980ed1732118422d81c9039607440a3800906f2021c36980bd017e014c025868107be0eac11e884b07d20aec40f400b800a0004110808e801300140bb4007800a001c359800b03c9001e06c80130006001c57780050002079400481bb002a041c15d8062802b032414b80cc802700142f7400b86ee112c00a4007800a07940218017000a003c00381e500320074345800d0016004c0d88aef00360c4c00f83a700422c4c44e809f11b611241cd871715be341c0778026803f00040dd8043053a050200dc005001e00340f28aef03761a2c06b87f30af2003c169813d0496100c06a83f10bfe07fc21585428027001400780070016079400c801d001a1a2c00f801b00260e9c577802100460c4c0128b13113a027c46d8449073617cc38b8adf1a0e009e0b08102804b003c1d3802115d2200a011c005001e0e9c010827703ca06ec3458837107a25141cd8adf096603f4172821d05a20aec18140218002120c227401f8f7e2c4c3d7400b800a002a00ec001008205ac0648127037a0dc200cc00503ca010c06c80178d660ddc00ac003013620c2009c04300f601e2006c0050109002e432883110f236c442c400782320006002800b00020034003867d011616ea006c00b00021afc448800d06de2e4a008c00f0cc60a7c1e7400d800a002c000800300ae2c4c267400b800a00340038407000a003c00587d701c600440a2800d0c5e001c5f580b308c2368c30e86730cf219fc340804706f21714734820b03020fe40258627078201f40628cec80230014418800d000e2c4c203400d800a003c00585710d161f5c43280070316038c5f5890114fa2fec08e8025098a34e2005c0050fae219400587f7001a103c5b6802b10610036007868b01c615e42ed400b800a21dc00687d6800f001418e8001000a002c18e886510ee00443fb8007028a038c009867d0d66051c3698113075a118401387b68027003c00e8060800f001400788771096219441880b1000e1acc089813b075a0ad43db838b02b6008a008c153002200144c7884a80230014005831d106203845898007022604ec1d687b708c20de40aa400b800a003c18e868f0c5e05cc432800b081e1a8c00884d50af2038c0c38bfb1686116c61c80950cd218341e4854319b6058c10183208023001418e800d81c6298c064400b800a003426a831d0016051417780d308c20de4054807b14fe1882006c005063a18bc11080548017001418e8057171a1244003c413000b00ac0038005068205b2002c007000a002c010803c801700140058007001e003430385790d1600445e580b08023031c417400d971a003c351868b108a0acc417801311550016007800b0442001c002800d002218bc1ef800f000a133c2bc82210d160e9c1a38021108e22cc430801502a21a7c0708a5301fa0c9409581c308fe1a841174015801e01443038bcb073634b401a804f0f36151c20e4011800e001404f802111ee008442384cf01c229840bc83bc801b0014005800d002a02c40088015800e069c024401380861c1c18d832f131a1b8421e80de801b059c3ec400b800e002c006802116260374430400d8016001c010800d000e00840058b8d0155002e0078007001618bc3f98021108e1a8c00881a511d20c6c2904011800e008442380610fa5002e00c87f2800f004400580370022001c317800b01e100460058171000e002c002882f0022004c430800f012e02c43fa4013800a004c007868b012e108c2b8822306322f4c69f8d4f0d8a0244273866302fe12746bd8d3080270014459815300b20c6436383270b8a00542904011905e001c008801f0faa29940064011800a088c5b687d4800f001c0058170800f002c0088013000e00da009c85f00160adc159800b01850046002800b002e09dc00c8011001a2c4c0098a650fd9005e00280451166211c3f68a7f00320032009c8b316da1f72008c8450fa60adc69c84b3002500364068b6d0f9d002e008800b002e00341a3802d00de007a016c00f0ae2181c2118d970c7a139c25e80a1005a0a643e183fc805b003c132826706ad00560fb8249169500360078011001600b400a8dab08462a54268800c802b003c34786070ae22f2c00287dd00660052016c00b003e29f40c587d4803f00144284017802e1f4c037882e802f00140f888368017004400b806f001500460078011003e00140168b8d11661aec74f88da805b0ebc00fc005105e3a7c0164011801e00ec34786070ae22f2c00f82a7002200e421189fd171a18f43f6880d052a0a34073805103de065c65e8a5307fa04bc1bf8c171126036a008c005002100ee00281830033001400c4039800a2e344594035801e1c5c33481f8805b003c41b86bb1079006628382b90031007e002883703e21f4a00cc1530a0e01040444011971a088a002c0110042001402f8005003201bc0084019802205c4007805b0ae21a2c1a3882f01da0244551845b16fe2bf4334829f0641002e2f88112800b0044010801102e2001409a87d50022070400c800b007625f401c823b015a3272005c00f0d16181c2b88bcb00661fd2002c01102e2003c002868f00220d1c005800d0972007c2b88c010cc61aa435586091b7628640af829f06422ebc6c1401f8022)) (q (ReplayFast.packedGroup 2 0x227443082c3000200a408a400180620002007c29f001d0036345800e801715c40074009801e00243f988471066001400385710d1601341f8892b17a61c4463e8b0b02fa0042004c075000b00144188cfd000a004c004800b1062001c0008005001e03b4241862f1096043c34f813b0c4a011c032814d017e) (q (ReplayFast.packedGroup 1 0x1a000c00500120c4c003800b001a00040768b1312760b8444e880d03a219ac449816f1616003c2974001800a00241898d07044203b4589893b05c2) (ReplayFast.packedGroup 0 0x5600040028003005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479660 : (runProg 6 (evenMask 217) (s2479660,get4 s2479660 0) p2479660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h42 h44 h46 h58 h60 h64 h92 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479660 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,(R u101 Z1939 101),Z2807⟩,⟨⟨(R u7 Z316 7),Z4081,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1172 71),Z2254,(R u121 Z2943 121)⟩,⟨Z497,(R Z1392 u92 92),Z2488,Z3298⟩,⟨Z764,Z1728,Z2660,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4009 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,Z2026,Z2843⟩,⟨⟨(R u7 Z342 7),Z4101,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R u101 Z2317 101),Z3105⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1574 u27 27) u29 29),(R (R Z2562 u58 58) u178 178),Z3322⟩,⟨Z801,(R Z1791 u3 3),Z2689,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4028,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1021 u92 92),Z2059,Z2887⟩,⟨⟨(R u1 Z402 1),Z4121,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1235,Z2401,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R Z625 u5 5) u29 29),Z1597,(R Z2615 u179 179),Z3386⟩,⟨(R u65 Z847 65),Z1852,(R u101 Z2746 101),Z3924⟩⟩,⟨⟨⟨Z183,(R Z4048 u27 27),Z183,Z183⟩,(R Z1128 u94 94),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z2922 57)⟩,⟨⟨(R u14 Z452 14),Z4148,(R u14 Z452 14),(R u14 Z452 14)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z723 7),(R (R Z1655 u92 92) u94 94),Z2644,Z3545⟩,⟨Z895,(R u101 Z1898 101),Z2784,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,Z944,(R u37 (R u7 Z1962 7) 37),Z2813⟩,⟨⟨(R u71 Z322 71),Z4087,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R (R Z2270 u106 106) u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z523,(R (R u93 Z1495 93) u94 94),(R u57 Z2499 57),Z3305⟩,⟨(R u14 Z770 14),Z1750,(R u60 Z2664 60),Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4013 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z994 u28 28) u148 148),Z2031,Z2856⟩,⟨⟨(R u71 Z362 71),Z4106,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1217,Z2369,(R u57 Z3116 57)⟩,⟨Z576,(R u93 Z1582 93),Z2568,Z3328⟩,⟨(R Z806 u78 78),Z1817,(R Z2698 u124 124),Z3866⟩⟩,⟨⟨⟨Z155,Z4033,Z155,Z155⟩,(R u93 Z1051 93),(R u57 (R u42 Z2067 42) 57),Z2899⟩,⟨⟨(R u65 Z421 65),Z4125,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1265 121),Z2411,Z3187⟩,⟨(R (R Z647 u69 69) u78 78),Z1608,(R Z2620 u179 179),Z3424⟩,⟨Z864,Z1868,Z2755,Z3932⟩⟩,⟨⟨⟨Z187,Z4067,Z187,Z187⟩,(R u7 Z1139 7),(R (R Z2193 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨⟨(R u14 Z457 14),Z4153,(R u14 Z457 14),(R u14 Z457 14)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2463,Z3251⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),Z2648,Z3559⟩,⟨Z902,Z1905,Z2791,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3999 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨(R u71 Z332 71),Z4091,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,(R u37 Z2294 37),(R u57 Z3011 57)⟩,⟨Z535,(R u93 Z1499 93),(R u121 Z2523 121),(R Z3312 u124 124)⟩,⟨(R u14 Z774 14),(R Z1759 u106 106),Z2674,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,(R u65 Z66 65),(R u65 Z66 65)⟩,Z999,Z2050,Z2862⟩,⟨⟨(R u71 Z368 71),Z4110,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,(R (R Z2381 u78 78) u106 106),(R u121 Z3137 121)⟩,⟨Z585,Z1586,(R Z2588 u122 122),Z3359⟩,⟨Z811,Z1825,(R u37 Z2706 37),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z161,(R Z4038 u27 27),Z161,Z161⟩,(R Z1072 u69 69),(R u121 Z2106 121),Z2907⟩,⟨⟨Z436,Z4131,Z436,Z436⟩,(R u121 (R u93 Z1274 93) 121),Z2420,(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2627,Z3445⟩,⟨Z878,(R u37 Z1879 37),Z2767,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,(R u7 Z1149 7),Z2203,(R u121 Z2935 121)⟩,⟨⟨Z469,Z4158,Z469,Z469⟩,Z1378,Z2470,Z3259⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),(R u60 Z2652 60),Z3632⟩,⟨Z906,(R u37 Z1912 37),Z2795,(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4004 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,Z2011,Z2834⟩,⟨⟨(R u7 Z338 7),Z4095,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1203 u22 22),(R u101 Z2310 101),(R u121 Z3038 121)⟩,⟨Z546,(R u14 Z1519 14),Z2541,Z3317⟩,⟨Z778,Z1765,Z2680,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1017 u92 92),Z2055,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z387,Z4117,Z387,Z387⟩,Z1226,Z2388,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z596 u92 92),(R u93 Z1591 93),(R Z2592 u122 122),Z3380⟩,⟨(R Z833 u145 145),(R (R Z1843 u44 44) u164 164),(R u101 Z2736 101),Z3914⟩⟩,⟨⟨⟨Z179,(R Z4043 u27 27),Z179,Z179⟩,(R Z1123 u94 94),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z2911⟩,⟨⟨(R u14 Z446 14),Z4143,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u121 (R u93 Z1280 93) 121),Z2432,Z3225⟩,⟨(R u7 Z713 7),Z1642,Z2639,Z3500⟩,⟨(R Z887 u22 22),(R u101 Z1891 101),(R Z2778 u22 22),Z3946⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4077,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),Z2219,(R u121 Z2939 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4164,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R Z1388 u92 92),Z2483,Z3263⟩,⟨Z758,Z1712,(R u60 Z2656 60),Z3645⟩,⟨Z910,(R u101 Z1934 101),Z2799,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,(R u101 Z1940 101),Z2808⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4082,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1174 71),Z2256,(R u121 Z2944 121)⟩,⟨(R (R Z514 u3 3) u27 27),Z1393,(R u57 Z2490 57),Z3299⟩,⟨Z765,(R u42 Z1729 42),(R u60 Z2661 60),Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4010 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,Z973,Z2028,Z2850⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,(R u101 Z2320 101),(R u57 Z3106 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1579 u27 27) u29 29),(R (R Z2563 u58 58) u178 178),Z3323⟩,⟨Z802,Z1799,Z2692,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4029,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1022 u92 92),Z2060,Z2888⟩,⟨⟨(R Z410 u137 137),Z4122,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1244 57),Z2404,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u93 Z637 93),Z1598,(R Z2616 u179 179),Z3388⟩,⟨(R u65 Z849 65),Z1865,Z2748,Z3926⟩⟩,⟨⟨⟨Z184,(R Z4049 u27 27),Z184,Z184⟩,Z1129,Z2170,(R u57 Z2923 57)⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z4149,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z725 7),(R Z1656 u94 94),Z2645,Z3546⟩,⟨Z897,(R u101 Z1899 101),Z2786,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,(R u37 (R u7 Z1971 7) 37),Z2815⟩,⟨⟨(R u71 Z327 71),Z4088,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1187,(R (R Z2275 u106 106) u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z525,(R (R u93 Z1496 93) u94 94),(R u57 Z2503 57),Z3306⟩,⟨(R u14 Z771 14),Z1751,(R u60 Z2665 60),Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4015 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z995 u28 28) u148 148),Z2033,Z2857⟩,⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1219,(R (R Z2377 u78 78) u106 106),(R u57 Z3117 57)⟩,⟨Z577,(R u93 Z1583 93),Z2570,Z3351⟩,⟨(R Z807 u78 78),Z1818,(R Z2699 u124 124),Z3868⟩⟩,⟨⟨⟨Z158,(R Z4035 u27 27),Z158,Z158⟩,(R u93 Z1054 93),(R u57 (R u42 Z2070 42) 57),Z2901⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 (R u93 Z1268 93) 121),Z2414,Z3198⟩,⟨(R u14 Z653 14),Z1609,Z2621,Z3425⟩,⟨Z866,Z1869,Z2758,Z3936⟩⟩,⟨⟨⟨Z189,Z4068,Z189,Z189⟩,(R u7 Z1143 7),(R (R Z2194 u44 44) u171 171),(R u57 Z2927 57)⟩,⟨⟨(R u42 (R u14 Z458 14) 42),Z4154,(R u42 (R u14 Z458 14) 42),(R u42 (R u14 Z458 14) 42)⟩,(R (R Z1338 u92 92) u122 122),Z2464,Z3253⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1672 1) 37),(R u60 Z2649 60),Z3608⟩,⟨Z903,(R u37 Z1906 37),Z2792,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4000 u22 22) u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4092,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1200,(R (R Z2299 u46 46) u173 173),(R u57 Z3013 57)⟩,⟨Z538,(R u14 Z1512 14),(R u121 Z2525 121),(R Z3313 u124 124)⟩,⟨Z775,(R Z1760 u106 106),Z2676,Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1002,Z2051,Z2863⟩,⟨⟨(R u71 Z369 71),Z4112,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,Z2382,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R Z593 u92 92),Z1588,(R Z2589 u122 122),Z3372⟩,⟨(R u1 Z814 1),Z1831,(R u37 Z2712 37),Z3904⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4039 u27 27),(R Z162 u3 3),(R Z162 u3 3)⟩,Z1103,(R u121 Z2109 121),Z2908⟩,⟨⟨Z440,Z4140,Z440,Z440⟩,(R u121 Z1276 121),Z2421,(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2630,Z3446⟩,⟨Z879,(R u37 Z1880 37),Z2770,Z3942⟩⟩,⟨⟨⟨Z289,Z4073,Z289,Z289⟩,(R u71 Z1158 71),Z2214,(R u121 Z2936 121)⟩,⟨⟨Z480,Z4160,Z480,Z480⟩,Z1381,Z2473,Z3260⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1698 65) 101),Z2653,Z3635⟩,⟨Z907,(R u37 Z1915 37),Z2796,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4005 u22 22),Z35,Z35⟩,Z964,Z2022,Z2837⟩,⟨⟨(R u7 Z339 7),Z4096,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1205 u22 22),(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨Z547,Z1553,Z2547,Z3318⟩,⟨Z790,Z1773,Z2683,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1018 u92 92),Z2056,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1227,Z2389,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z597 u92 92),(R u93 Z1592 93),(R Z2593 u122 122),Z3382⟩,⟨(R u65 Z840 65),(R (R Z1844 u44 44) u164 164),(R u101 Z2740 101),Z3916⟩⟩,⟨⟨⟨Z180,(R Z4044 u27 27),Z180,Z180⟩,(R Z1124 u94 94),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z2919 57)⟩,⟨⟨(R u42 (R u14 Z447 14) 42),Z4145,(R u42 (R u14 Z447 14) 42),(R u42 (R u14 Z447 14) 42)⟩,Z1288,Z2434,Z3226⟩,⟨(R u7 Z714 7),Z1652,Z2641,Z3501⟩,⟨Z891,(R u101 Z1892 101),Z2780,Z3947⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4078,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),Z2220,(R u121 Z2940 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4167,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R Z1389 u92 92),Z2484,Z3292⟩,⟨(R u14 Z759 14),(R u42 Z1723 42),Z2657,Z3647⟩,⟨Z911,(R u101 Z1936 101),Z2800,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3992,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z938 u3 3) u27 27),Z1957,Z2810⟩,⟨⟨(R u71 Z320 71),Z4083,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2258,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z519 u3 3) u27 27),(R u93 Z1493 93),(R u57 Z2493 57),Z3300⟩,⟨Z768,(R u42 Z1732 42),(R u60 Z2662 60),Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4011 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z2029,Z2853⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1213,(R u101 Z2322 101),(R u57 Z3110 57)⟩,⟨Z573,(R u93 Z1580 93),(R (R Z2565 u58 58) u178 178),Z3324⟩,⟨Z803,Z1813,(R Z2694 u124 124),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4030,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,Z2061,Z2889⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1245 57),Z2408,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z641 93),Z1604,(R Z2618 u179 179),Z3390⟩,⟨(R u65 Z856 65),Z1866,Z2753,Z3928⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,(R u7 Z1135 7),Z2188,(R u57 Z2924 57)⟩,⟨⟨(R u42 Z455 42),Z4151,(R u42 Z455 42),(R u42 Z455 42)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z733 71),(R Z1657 u92 92),Z2646,Z3547⟩,⟨Z899,(R u101 Z1901 101),Z2788,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,(R u37 (R u7 Z1973 7) 37),Z2817⟩,⟨⟨(R u71 Z330 71),Z4089,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1189,Z2276,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z526,(R (R u93 Z1497 93) u94 94),(R u121 Z2516 121),Z3310⟩,⟨(R u14 Z772 14),Z1754,Z2666,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z996 u28 28) u148 148),Z2034,Z2858⟩,⟨⟨(R u71 Z366 71),Z4108,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,(R (R Z2378 u78 78) u106 106),(R u121 Z3132 121)⟩,⟨Z579,Z1584,Z2577,Z3352⟩,⟨(R Z808 u78 78),Z1819,Z2700,Z3896⟩⟩,⟨⟨⟨Z159,(R Z4036 u27 27),Z159,Z159⟩,(R u93 Z1058 93),(R u57 (R u42 Z2074 42) 57),Z2903⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1270 121),Z2415,(R Z3205 u122 122)⟩,⟨(R u14 Z664 14),Z1614,Z2624,Z3427⟩,⟨Z868,Z1870,Z2764,Z3938⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,(R u7 Z1146 7),(R (R Z2195 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z4156,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,(R (R Z1339 u94 94) u122 122),Z2465,Z3257⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),Z2650,Z3610⟩,⟨Z904,(R u37 Z1908 37),Z2793,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4002 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R u101 (R u71 Z1999 71) 101),Z2830⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,Z1201,(R u101 Z2304 101),(R u121 Z3036 121)⟩,⟨Z540,Z1513,(R u121 Z2529 121),(R Z3315 u124 124)⟩,⟨Z776,(R Z1762 u106 106),Z2677,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1003,Z2053,Z2869⟩,⟨⟨(R u71 Z370 71),Z4113,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,Z2383,(R u121 Z3142 121)⟩,⟨Z594,Z1589,Z2590,Z3373⟩,⟨(R u1 Z819 1),(R (R Z1839 u44 44) u164 164),(R Z2722 u181 181),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4040 u27 27),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1109,(R Z2112 u106 106),Z2909⟩,⟨⟨Z443,Z4141,Z443,Z443⟩,(R u121 Z1277 121),Z2427,(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R u14 Z677 14) u46 46) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2632,Z3488⟩,⟨Z880,(R u37 (R Z1888 u5 5) 37),(R Z2776 u22 22),(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z292,Z4074,Z292,Z292⟩,(R u71 Z1161 71),Z2217,(R u121 Z2937 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4161,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1384,Z2474,Z3261⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1703 65) 101),Z2654,Z3641⟩,⟨Z908,(R u101 Z1932 101),Z2797,(R Z3982 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4006 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,Z966,Z2023,Z2839⟩,⟨⟨(R u7 Z340 7),Z4099,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1206 u22 22),(R u101 Z2313 101),(R u121 Z3040 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1562,Z2548,Z3319⟩,⟨Z791,(R Z1787 u3 3),Z2685,Z3816⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,Z1019,Z2057,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z395 1),Z4119,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1228,Z2392,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z598 u92 92),(R u93 Z1594 93),Z2594,Z3384⟩,⟨(R u65 Z843 65),Z1845,(R u101 Z2742 101),Z3919⟩⟩,⟨⟨⟨Z181,(R Z4045 u27 27),Z181,Z181⟩,(R Z1126 u94 94),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2920 57)⟩,⟨⟨(R u42 Z450 42),Z4146,(R u42 Z450 42),(R u42 Z450 42)⟩,Z1305,Z2435,Z3231⟩,⟨(R u7 Z719 7),(R (R Z1653 u92 92) u94 94),Z2642,Z3503⟩,⟨Z892,(R u101 Z1895 101),Z2781,Z3948⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4079,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1169 71),Z2221,(R u121 Z2941 121)⟩,⟨Z493,(R Z1390 u92 92),Z2486,Z3293⟩,⟨(R u14 Z761 14),(R u42 Z1726 42),(R u60 Z2658 60),Z3651⟩,⟨Z913,(R u101 Z1937 101),Z2802,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3993,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z943 u3 3) u27 27),Z1958,Z2811⟩,⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,Z2267,Z2999⟩,⟨Z522,(R (R u93 Z1494 93) u94 94),(R u57 Z2497 57),Z3304⟩,⟨(R u14 Z769 14),Z1735,Z2663,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z992 u28 28) u148 148),Z2030,Z2855⟩,⟨⟨(R u71 Z361 71),Z4104,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1215,Z2358,(R u57 Z3111 57)⟩,⟨Z574,(R u93 Z1581 93),(R (R Z2567 u58 58) u178 178),Z3327⟩,⟨Z804,Z1814,(R Z2695 u124 124),Z3854⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2064,Z2890⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1256 u27 27) u29 29),Z2409,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z644 93),Z1606,(R Z2619 u179 179),Z3422⟩,⟨Z859,Z1867,Z2754,Z3930⟩⟩,⟨⟨⟨Z186,Z4066,Z186,Z186⟩,(R u7 Z1137 7),(R (R Z2191 u44 44) u171 171),(R u57 Z2925 57)⟩,⟨⟨(R u42 Z456 42),Z4152,(R u42 Z456 42),(R u42 Z456 42)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z736 71),(R (R Z1658 u92 92) u94 94),Z2647,Z3550⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),Z2790,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u37 (R u7 Z1974 7) 37),Z2821⟩,⟨⟨(R u71 Z331 71),Z4090,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1191,(R u37 Z2287 37),(R u57 Z3010 57)⟩,⟨Z529,(R (R u93 Z1498 93) u94 94),(R u121 Z2519 121),(R Z3311 u124 124)⟩,⟨(R u14 Z773 14),Z1757,(R u60 Z2667 60),Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4017 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,Z997,Z2049,Z2859⟩,⟨⟨(R u71 Z367 71),Z4109,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1221,(R (R Z2380 u78 78) u106 106),(R u121 Z3136 121)⟩,⟨Z581,Z1585,Z2586,Z3353⟩,⟨(R Z810 u78 78),Z1822,(R u37 Z2703 37),Z3900⟩⟩,⟨⟨⟨Z160,(R Z4037 u27 27),Z160,Z160⟩,(R u93 Z1060 93),(R u121 Z2102 121),Z2906⟩,⟨⟨(R u65 Z431 65),Z4130,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1271 121),Z2418,(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2626,Z3430⟩,⟨Z873,(R u37 Z1873 37),Z2765,Z3940⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4071,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1148 7),Z2197,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u42 Z460 42),Z4157,(R u42 Z460 42),(R u42 Z460 42)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2469,Z3258⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),Z2651,Z3613⟩,⟨Z905,(R u37 Z1911 37),Z2794,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4003 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u101 (R u71 Z2000 71) 101),Z2833⟩,⟨⟨(R u7 Z335 7),Z4094,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1202,(R u101 Z2307 101),(R u121 Z3037 121)⟩,⟨Z541,(R u14 Z1516 14),Z2537,(R Z3316 u124 124)⟩,⟨Z777,(R Z1763 u106 106),Z2679,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1008,Z2054,Z2875⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,Z1225,Z2385,(R u121 Z3143 121)⟩,⟨(R Z595 u92 92),(R u93 Z1590 93),(R Z2591 u122 122),Z3375⟩,⟨(R u1 Z825 1),(R (R Z1842 u44 44) u164 164),(R u101 Z2729 101),Z3910⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4042 u27 27),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1112,(R u42 Z2126 42),Z2910⟩,⟨⟨(R u42 Z444 42),Z4142,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u121 (R u93 Z1279 93) 121),Z2430,Z3211⟩,⟨(R u7 Z710 7),Z1641,Z2633,Z3495⟩,⟨Z884,(R u101 Z1889 101),(R Z2777 u22 22),Z3945⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4075,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u71 Z1163 71),Z2218,(R u121 Z2938 121)⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4163,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,Z1385,Z2482,Z3262⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1704 65) 101),(R u60 Z2655 60),Z3644⟩,⟨Z909,(R u101 Z1933 101),Z2798,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4007 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,Z2025,Z2841⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1209,(R u101 Z2316 101),(R u121 Z3041 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1563,Z2560,Z3321⟩,⟨Z794,(R Z1788 u3 3),Z2686,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4027,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1020 u92 92),Z2058,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z401 1),Z4120,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1233,Z2394,Z3158⟩,⟨Z599,(R u93 Z1595 93),Z2606,Z3385⟩,⟨(R u65 Z845 65),Z1847,(R u101 Z2745 101),Z3920⟩⟩,⟨⟨⟨Z182,(R Z4046 u27 27),Z182,Z182⟩,(R Z1127 u94 94),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),(R u57 Z2921 57)⟩,⟨⟨(R u14 Z451 14),Z4147,(R u14 Z451 14),(R u14 Z451 14)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2444,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z722 7),(R (R Z1654 u92 92) u94 94),Z2643,Z3524⟩,⟨Z894,(R u101 Z1896 101),Z2783,Z3949⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4080,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1171 71),Z2222,(R u121 Z2942 121)⟩,⟨Z494,(R Z1391 u92 92),Z2487,Z3294⟩,⟨(R u14 Z762 14),(R u42 Z1727 42),Z2659,Z3661⟩,⟨Z917,(R u101 Z1938 101),Z2806,Z3988⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479660 ok2479660)
