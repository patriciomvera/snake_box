import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2488054 : Store4 := (node (node (node (node (node (lf 286739) (lf 565315) (lf 16040960235) (lf 3252619)) (node (lf 86321931657349) (lf 6510223437) (lf 111225344864161882050265136) (lf 131951596797976)) (node (lf 6509830175) (lf 68725718605909) (lf 1153061708313116862) (lf 14362894422)) (node (lf 8707655931444491223180) (lf 141302345474209) (lf 3408193) (lf 138554572243056))) (node (node (lf 73735) (lf 954875284410613892) (lf 68726792429645) (lf 3359103)) (node (lf 1253401) (lf 1744981) (lf 9445818464107209818288) (lf 136349911810076)) (node (lf 1351717) (lf 139103053766813) (lf 3195139) (lf 14228774996)) (node (lf 16040583343) (lf 13134568224772871192612) (lf 3490125) (lf 16040583343))) (node (node (lf 24740957888517) (lf 876635) (lf 139104127393965) (lf 1597575)) (node (lf 32437539397651) (lf 1540278906820018198) (lf 8389615723) (lf 139649520484396)) (node (lf 10846928735012479320070) (lf 53332690034719) (lf 3244303) (lf 17047347326)) (node (lf 3691307031) (lf 130857454854310) (lf 3375457) (lf 3691307031))) (node (node (lf 5435957257) (lf 7315628109) (lf 140203907735787) (lf 16912539772)) (node (lf 2214846491) (lf 136904298930389) (lf 141304224522429) (lf 1597498)) (node (lf 11678351531) (lf 1843297) (lf 3211559) (lf 125359358771296)) (node (lf 4228341815) (lf 136904835916005) (lf 3506535) (lf 4228341815)))) (node (node (node (lf 13020217476) (lf 1614019) (lf 62129722712165) (lf 3449251)) (node (lf 117108257235077) (lf 6510223377) (lf 132507192107241) (lf 94568469331996)) (node (lf 6509830173) (lf 53332555767837) (lf 141304359002337) (lf 15302418532)) (node (lf 7449468971) (lf 9445746397715736690848) (lf 3547567) (lf 139654889193596))) (node (node (lf 1122439) (lf 963883583311200390) (lf 139104396091627) (lf 3473791)) (node (lf 1677893641) (lf 1531270608053633044) (lf 1007699) (lf 11543199788)) (node (lf 1417381) (lf 139103322218701) (lf 3285391) (lf 15034081376)) (node (lf 3288702993) (lf 129757943210180) (lf 3424597) (lf 3288702993))) (node (node (lf 647215) (lf 1794253) (lf 1957999) (lf 14362001415)) (node (lf 1286173) (lf 119311441649815) (lf 8523833435) (lf 647222)) (node (lf 11879637129) (lf 69825364451415) (lf 3490065) (lf 126458065109076)) (node (lf 8120623129) (lf 1908841) (lf 3514795) (lf 8120623129))) (node (node (lf 10805715085) (lf 15906480325) (lf 140203773485231) (lf 94568200896536)) (node (lf 6375596059) (lf 1117015867454570708) (lf 140754468700348) (lf 14362001466)) (node (lf 24741897609229) (lf 1585320401457348640) (lf 3326251) (lf 138553498501216)) (node (lf 8523341871) (lf 16712016103) (lf 3375473) (lf 8523341871)))) (node (node (node (lf 4630683653) (lf 6778626117) (lf 59930565189677) (lf 3219847)) (node (lf 14295408773) (lf 132506252353741) (lf 132507192074449) (lf 13087506460)) (node (lf 88521357631641) (lf 68725718556749) (lf 141304224751857) (lf 16107724912)) (node (lf 11879702695) (lf 6778806307) (lf 3408201) (lf 11879702695))) (node (node (lf 1122313) (lf 7047094341) (lf 139104396091621) (lf 10201653272)) (node (lf 720660063086346376) (lf 121510599237781) (lf 25233924200) (lf 116559775957036)) (node (lf 1876133) (lf 139103053717661) (lf 3416479) (lf 15436734566)) (node (lf 16174686383) (lf 1062977070777794724) (lf 3408215) (lf 16174686383))) (node (node (lf 1433745) (lf 1794243) (lf 69826572574823) (lf 15301640199)) (node (lf 10477894764999764770828) (lf 999917878962077846) (lf 2072701) (lf 15033172022)) (node (lf 127554490237064) (lf 140202833862871) (lf 3227927) (lf 139652204838996)) (node (lf 1414197357364863002) (lf 66528037642343) (lf 3424613) (lf 1414197357364863002))) (node (node (lf 1812127763) (lf 647239) (lf 9372022478413690945710) (lf 13087473688)) (node (lf 12819112095) (lf 6376087579) (lf 69826438225983) (lf 16107044922)) (node (lf 59926672416781) (lf 123710025212121) (lf 3424567) (lf 136354743648356)) (node (lf 69823216705567) (lf 16712081641) (lf 3482023) (lf 69823216705567)))) (node (node (node (lf 11074183301) (lf 55531042086981) (lf 62129722662957) (lf 3441021)) (node (lf 84023517438318590189256710) (lf 6107603027) (lf 141303419347121) (lf 123155772080156)) (node (lf 123705863905425) (lf 123709890978005) (lf 1157564759124410608) (lf 16913031292)) (node (lf 12819226795) (lf 59930162274341) (lf 3195211) (lf 12819226795))) (node (node (lf 10268844169) (lf 1477237857751433224) (lf 139104396091565) (lf 442375)) (node (lf 972865490711117960) (lf 120960574849172) (lf 17181909208) (lf 126455380754476)) (node (lf 15369281669) (lf 9298154428528259072156) (lf 3293449) (lf 16644694136)) (node (lf 1080961229026328720) (lf 13208337187768711561254) (lf 3359067) (lf 1080961229026328720))) (node (node (lf 1695903) (lf 1679437) (lf 69826438291503) (lf 16107044871)) (node (lf 121508719763613) (lf 119311441764505) (lf 1711436586065690716) (lf 16643981366)) (node (lf 32438747504683) (lf 140202699579551) (lf 3326235) (lf 131955757547606)) (node (lf 16980091037) (lf 7584161893) (lf 3359079) (lf 16980091037))) (node (node (lf 46731190542357) (lf 1695943) (lf 62129856913457) (lf 117657945423896)) (node (lf 14966579351) (lf 1810525) (lf 1720444884026638398) (lf 1695939)) (node (lf 11068532859376786292748) (lf 123709890961617) (lf 3391803) (lf 136354877866086)) (node (lf 516145) (lf 7449960547) (lf 3391859) (lf 516145))))) (node (node (node (node (lf 9518817198302440767492) (lf 581699) (lf 16040943787) (lf 3375481)) (node (lf 10537345173) (lf 7583965261) (lf 13577312605488510795824) (lf 136349643374616)) (node (lf 53328528777241) (lf 51133398294557) (lf 140203706269886) (lf 15033172035)) (node (lf 3288719403) (lf 9445746397716005191888) (lf 3473729) (lf 139654083887216))) (node (node (lf 188423) (lf 1026932878448541828) (lf 68726792429613) (lf 3383707)) (node (lf 13745439023113) (lf 46734814781461) (lf 9445818464106941382832) (lf 138548935098396)) (node (lf 55528357404707) (lf 123709890928845) (lf 3227907) (lf 14362001487)) (node (lf 1450033) (lf 13134568226422339960868) (lf 3342673) (lf 1450033))) (node (node (lf 95118293049477) (lf 12175328519692063703106) (lf 8855504637150434525356) (lf 1695879)) (node (lf 50031738724379) (lf 1540282755446259734) (lf 8389615707) (lf 475190)) (node (lf 10847144907794593103878) (lf 69825498701911) (lf 3260687) (lf 117661971955796)) (node (lf 1396149973036613654) (lf 127558852591782) (lf 3408225) (lf 1396149973036613654))) (node (node (lf 5436088337) (lf 100344827939109294114897932) (lf 140203907735783) (lf 17046683655)) (node (lf 4228128799) (lf 123709622493337) (lf 139104127525053) (lf 647226)) (node (lf 128654538801323) (lf 53332555735073) (lf 3227943) (lf 126458870415456)) (node (lf 4228341791) (lf 15638257893) (lf 3211631) (lf 4228341791)))) (node (node (node (lf 1089541) (lf 1630403) (lf 68727060930667) (lf 3506553)) (node (lf 14295441557) (lf 7583965201) (lf 141303419363565) (lf 10469425180)) (node (lf 6509830169) (lf 68725987057741) (lf 141304358969585) (lf 15435874371)) (node (lf 4228243495) (lf 9445746396616225063072) (lf 3227973) (lf 4228243495))) (node (node (lf 1237127) (lf 1035941177349128326) (lf 132507057873069) (lf 3506559)) (node (lf 2214797321) (lf 12544200348022960848916) (lf 811091) (lf 11543273516)) (node (lf 11611185285) (lf 139103322218653) (lf 3293443) (lf 15301640271)) (node (lf 7583703085) (lf 129757943210148) (lf 3473749) (lf 7583703085))) (node (node (lf 9961593105864873607174) (lf 1925325) (lf 62129856929895) (lf 14362402902)) (node (lf 18143888236565) (lf 122060287959238) (lf 8523833403) (lf 1695798)) (node (lf 11879620745) (lf 69825364418591) (lf 3227925) (lf 131955623329876)) (node (lf 991257) (lf 62129454243941) (lf 3539297) (lf 991257))) (node (node (lf 11879587985) (lf 13758931085) (lf 140203773452463) (lf 10200989720)) (node (lf 6375596055) (lf 6376104027) (lf 139104060407996) (lf 15033172026)) (node (lf 59926403964965) (lf 12986944728738600452128) (lf 3522861) (lf 139653010145376)) (node (lf 8523341855) (lf 136905372803301) (lf 3408241) (lf 8523341855)))) (node (node (node (lf 4630814725) (lf 6778691653) (lf 68726792478765) (lf 3375485)) (node (lf 1237015) (lf 1008921229322190992) (lf 132507192074417) (lf 13892812828)) (node (lf 123705863954585) (lf 51132995575837) (lf 141304224751841) (lf 16643981379)) (node (lf 12819243183) (lf 7181492323) (lf 3424585) (lf 12819243183))) (node (node (lf 9739988966106397196292) (lf 1477237857751449668) (lf 132507057823949) (lf 10470088732)) (node (lf 972865490711134356) (lf 120960776315076) (lf 141303956185305) (lf 117659287601196)) (node (lf 15369281669) (lf 139103053652125) (lf 3449251) (lf 16107044943)) (node (lf 11879686289) (lf 1892455) (lf 3424599) (lf 11879686289))) (node (node (lf 1302663) (lf 1925315) (lf 62129856897071) (lf 15301927012)) (node (lf 10478164982626875818004) (lf 122060220711062) (lf 1711436586065690716) (lf 15301640246)) (node (lf 127555161342088) (lf 123710025162911) (lf 3195163) (lf 123159664394326)) (node (lf 11585104751532957843482) (lf 7584161895) (lf 3457381) (lf 11585104751532957843482))) (node (node (lf 1220629) (lf 778319) (lf 1974385) (lf 10201194520)) (node (lf 14966595743) (lf 104576584825608357357961242) (lf 1720444884832075870) (lf 16643981370)) (node (lf 59926403915789) (lf 123710025212113) (lf 3506487) (lf 138553766936676)) (node (lf 69823216672815) (lf 1925227) (lf 3506545) (lf 69823216672815)))) (node (node (node (lf 13221666949) (lf 97926681115943859833552900) (lf 68727060930637) (lf 3473789)) (node (lf 118208171548823) (lf 5704933395) (lf 132507057660081) (lf 125354795368476)) (node (lf 1008894837821505680) (lf 139103322218715) (lf 1157564759124410592) (lf 17046683715)) (node (lf 16040452267) (lf 13134568226422340206660) (lf 3244363) (lf 16040452267))) (node (node (lf 684626317392527492) (lf 647245) (lf 132507057627309) (lf 1105974)) (node (lf 1269787) (lf 1761367) (lf 16712007896) (lf 131952938975276)) (node (lf 1368103) (lf 1826911) (lf 3326217) (lf 16912449615)) (node (lf 1548453) (lf 13208364209916567142438) (lf 3277149) (lf 1548453))) (node (node (lf 1695919) (lf 5436448837) (lf 110620845065368920025317422) (lf 16107233392)) (node (lf 121508719730829) (lf 136904298930391) (lf 1711436586065690716) (lf 16912449590)) (node (lf 32438613270563) (lf 8265145767599913156766) (lf 3522845) (lf 136353804124246)) (node (lf 139100905906333) (lf 8121032805) (lf 3408231) (lf 139100905906333))) (node (node (lf 46731190509573) (lf 1827023) (lf 62129856716849) (lf 123155503644696)) (node (lf 14966841503) (lf 53332555817045) (lf 140754603065566) (lf 14227767363)) (node (lf 11068532859376786243596) (lf 141302345474265) (lf 3522875) (lf 138553901154406)) (node (lf 516129) (lf 8255299691) (lf 3424627) (lf 516129))))) (node (node (node (node (lf 1106053) (lf 680003) (lf 130857723322538) (lf 3408249)) (node (lf 117108525703317) (lf 62128917192781) (lf 13577312605488242360368) (lf 138548666662936)) (node (lf 2214830097) (lf 53332555767885) (lf 141304359002361) (lf 15033983072)) (node (lf 7449485359) (lf 9445746397716005191840) (lf 3506497) (lf 138555109113976))) (node (node (lf 319495) (lf 6912925767) (lf 59930162339885) (lf 3408255)) (node (lf 1677910037) (lf 1531274456545771588) (lf 9445818463007429755056) (lf 139648446742556)) (node (lf 55528357404677) (lf 139103322218709) (lf 3252619) (lf 14362992726)) (node (lf 3288719405) (lf 130307766132933) (lf 3375445) (lf 3288719405))) (node (node (lf 647185) (lf 1695949) (lf 9298240007368015970476) (lf 14227767303)) (node (lf 50031738707987) (lf 122610110881991) (lf 8389615675) (lf 548918)) (node (lf 15503581351) (lf 53332690001951) (lf 3293455) (lf 123159530176596)) (node (lf 450585) (lf 1071984270166769830) (lf 3440993) (lf 450585))) (node (node (lf 5436219409) (lf 15906513101) (lf 140203907735727) (lf 17046757502)) (node (lf 6375612447) (lf 136903762026649) (lf 140754468831452) (lf 1695802)) (node (lf 1417261) (lf 1585320401457348688) (lf 3309863) (lf 131956428636256)) (node (lf 8523341883) (lf 136905372803303) (lf 3285391) (lf 8523341883)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 62129722712109) (lf 3539321)) (node (lf 10537312389) (lf 62128917192721) (lf 132507192107217) (lf 10469457948)) (node (lf 6509830161) (lf 53332555702301) (lf 141304358969569) (lf 15436636262)) (node (lf 7449468967) (lf 6913040483) (lf 3342663) (lf 7449468967))) (node (node (lf 1368199) (lf 5436399685) (lf 139104127639781) (lf 3539327)) (node (lf 88520954929289) (lf 1531274456545656852) (lf 203417839222866) (lf 13087637548)) (node (lf 15369347237) (lf 139103053717709) (lf 3326211) (lf 15302516836)) (node (lf 7583703057) (lf 127558718357668) (lf 3490133) (lf 7583703057))) (node (node (lf 1187975) (lf 1794255) (lf 69826572574827) (lf 15033171975)) (node (lf 51129237069845) (lf 122060287959190) (lf 8255266875) (lf 14227767350)) (node (lf 96768164659336) (lf 105785658223678075989245982) (lf 3277077) (lf 136353669906516)) (node (lf 1414164371814563866) (lf 66527500755045) (lf 3375461) (lf 1414164371814563866))) (node (node (lf 1812111379) (lf 15906611405) (lf 8855513644349823500462) (lf 10201022488)) (node (lf 6375858207) (lf 6241869907) (lf 2089087) (lf 15301640250)) (node (lf 26941055082509) (lf 1585320401457250336) (lf 3309873) (lf 126459138850916)) (node (lf 69823216705591) (lf 16175145189) (lf 3441009) (lf 69823216705591)))) (node (node (node (lf 13221568645) (lf 5704818693) (lf 68727060930661) (lf 3391869)) (node (lf 47832446984211) (lf 1080978823360118928) (lf 141303419347177) (lf 116558702215196)) (node (lf 88521223381137) (lf 68725718556701) (lf 141304224686305) (lf 16644595832)) (node (lf 16040468655) (lf 6913024035) (lf 3457353) (lf 16040468655))) (node (node (lf 9731907717) (lf 1477237857080344584) (lf 132507057823917) (lf 11543085063)) (node (lf 972861642219094152) (lf 120960776315028) (lf 140754200363224) (lf 123156845821996)) (node (lf 11611185285) (lf 8265136760400524181660) (lf 3514795) (lf 16107823216)) (node (lf 16174686381) (lf 13208364209916567371846) (lf 3473751) (lf 16174686381))) (node (node (lf 1433735) (lf 1925339) (lf 69826572574767) (lf 15435874311)) (node (lf 10478164982626875817996) (lf 123709622509781) (lf 208915598884972) (lf 15435874358)) (node (lf 127555161325704) (lf 140202833862815) (lf 3244315) (lf 125358687682646)) (node (lf 12684992669) (lf 8121032807) (lf 3506533) (lf 12684992669))) (node (node (lf 46730922074131) (lf 909391) (lf 62129856946257) (lf 13892780056)) (node (lf 10671579287) (lf 14967087323) (lf 1720444884832075838) (lf 16912449594)) (node (lf 11068262641749675245580) (lf 123710025212065) (lf 3522871) (lf 139653278580836)) (node (lf 69823216672799) (lf 7449976939) (lf 3539313) (lf 69823216672799)))) (node (node (node (lf 13221798021) (lf 125907840311429) (lf 68727060930605) (lf 3506557)) (node (lf 86871620378758) (lf 6107619411) (lf 9445818464107210014928) (lf 126454307012636)) (node (lf 2885984291) (lf 139103053766869) (lf 1157564759124345056) (lf 17047249022)) (node (lf 12819226791) (lf 13134568226422340206628) (lf 3260747) (lf 12819226791))) (node (node (lf 1155085) (lf 745551) (lf 139104127590605) (lf 475143)) (node (lf 17044376608787) (lf 1540282755446358086) (lf 140754200363224) (lf 136350985551916)) (node (lf 56628540137507) (lf 53332690034775) (lf 3162383) (lf 16913129596)) (node (lf 1548437) (lf 128108608413863) (lf 3318163) (lf 1548437))) (node (node (lf 927837191354318982) (lf 6241787981) (lf 110621361578709332567638062) (lf 16643981319)) (node (lf 6936696433977169445004) (lf 123709622509721) (lf 208915598770268) (lf 17046683702)) (node (lf 58827831877675) (lf 9371954918371161129118) (lf 3178785) (lf 138552827412566)) (node (lf 138551150084252) (lf 8121098345) (lf 3424615) (lf 138551150084252))) (node (node (lf 10182728842672787832836) (lf 1958095) (lf 13577312605488510992464) (lf 125354526933016)) (node (lf 1318945) (lf 68725987057755) (lf 140754603065534) (lf 14228676692)) (node (lf 130304812916909) (lf 123709890961569) (lf 3350935) (lf 139653412798566)) (node (lf 401441) (lf 7449960491) (lf 3473779) (lf 401441))))) (node (node (node (node (lf 1597573) (lf 811075) (lf 1941613) (lf 3424633)) (node (lf 10268876933) (lf 7584096337) (lf 13577312604388730732592) (lf 139648178307096)) (node (lf 53328528777233) (lf 68725987057749) (lf 141304359002353) (lf 15301640259)) (node (lf 3154468903) (lf 9445746397716005126304) (lf 3522881) (lf 139654620758136))) (node (node (lf 581639) (lf 98531217821735768159698950) (lf 132507057873125) (lf 3441023)) (node (lf 2214797333) (lf 1531274456545771540) (lf 1007715) (lf 11543167020)) (node (lf 1315075282931302404) (lf 123709890928797) (lf 3260675) (lf 15033172047)) (node (lf 7583703087) (lf 130307766132901) (lf 3391829) (lf 7583703087))) (node (node (lf 647199) (lf 1679555) (lf 9298226494919463764140) (lf 14228185172)) (node (lf 10404368998033204142098) (lf 122610110881943) (lf 8523833451) (lf 1597494)) (node (lf 126455515504774) (lf 69825498701855) (lf 3326223) (lf 125358553464916)) (node (lf 991287) (lf 130857387475110) (lf 3490145) (lf 991287))) (node (node (lf 82209907429036952849055752) (lf 14832738501) (lf 140203773485287) (lf 85772107743256)) (node (lf 2080595991) (lf 136904298930329) (lf 140754468831420) (lf 14227767354)) (node (lf 26941055131685) (lf 12986944728738600452128) (lf 3326247) (lf 136354475212896)) (node (lf 8523341879) (lf 16175145191) (lf 3309935) (lf 8523341879)))) (node (node (node (lf 2483200005) (lf 5704884293) (lf 68726792478821) (lf 3187075)) (node (lf 14295474325) (lf 101553901350691461298487312) (lf 132507192107185) (lf 10469531676)) (node (lf 87046200935750735069642768) (lf 68725987057693) (lf 141304358904033) (lf 16107044931)) (node (lf 7449600047) (lf 7181475939) (lf 3375433) (lf 7449600047))) (node (node (lf 1630343) (lf 4765294601) (lf 139104127639725) (lf 10200743943)) (node (lf 119307280490633) (lf 121510599237829) (lf 2039929) (lf 11543371820)) (node (lf 1351813) (lf 121510330736797) (lf 3350935) (lf 15435874383)) (node (lf 11216124826914795126800) (lf 129757741613220) (lf 3359063) (lf 11216124826914795126800))) (node (node (lf 1302673) (lf 1925327) (lf 62129856929839) (lf 15033491552)) (node (lf 51129505521685) (lf 118761685827734) (lf 8255135803) (lf 14362001462)) (node (lf 127555161342116) (lf 140202833862875) (lf 3211543) (lf 138552693194836)) (node (lf 1414197357364863018) (lf 7047274597) (lf 3391845) (lf 1414197357364863018))) (node (node (lf 5570207763) (lf 663631) (lf 9372026984762365821102) (lf 10201096216)) (node (lf 10805829783) (lf 8255152219) (lf 69827243663423) (lf 15435874362)) (node (lf 59926672416805) (lf 1585320401323032608) (lf 3408183) (lf 131956697071716)) (node (lf 69823216705583) (lf 16712016101) (lf 3457393) (lf 69823216705583)))) (node (node (node (lf 13221601413) (lf 6778560517) (lf 62129722662989) (lf 3416479)) (node (lf 47832447049751) (lf 5839167571) (lf 132507057856689) (lf 117658213859356)) (node (lf 123705863938201) (lf 105181121517887267174711324) (lf 141303956250849) (lf 16912449603)) (node (lf 11745452199) (lf 1876069) (lf 3490121) (lf 11745452199))) (node (node (lf 10268778629) (lf 1477237857751449608) (lf 139104396091597) (lf 11543830572)) (node (lf 972865490711134344) (lf 118761551593620) (lf 17181909224) (lf 125355869110316)) (node (lf 15369347237) (lf 9298167940976811278492) (lf 3547567) (lf 16643981391)) (node (lf 16174686353) (lf 13208364209916567371814) (lf 3490135) (lf 16174686353))) (node (node (lf 1433759) (lf 1053962173398220994) (lf 69826438324327) (lf 15436144742)) (node (lf 10478164982626875768844) (lf 136903762043093) (lf 208915598884956) (lf 16107044918)) (node (lf 1400875) (lf 140202699612375) (lf 3277083) (lf 126458199326806)) (node (lf 16980091053) (lf 66528037642341) (lf 3539301) (lf 16980091053))) (node (node (lf 46731190509587) (lf 1712335) (lf 62129856946225) (lf 116558433779736)) (node (lf 12819095703) (lf 122060556427418) (lf 1720444884831944766) (lf 17046683706)) (node (lf 11068532859376786292772) (lf 123710025179345) (lf 3359035) (lf 131956831289446)) (node (lf 12819218590) (lf 7315742763) (lf 3359091) (lf 12819218590)))) (node (node (node (lf 7231862348606289805445) (lf 125908377182341) (lf 62129722466349) (lf 3539325)) (node (lf 117658348609670) (lf 5839151123) (lf 9445818464107210014896) (lf 131951865233436)) (node (lf 2886000675) (lf 121510733455517) (lf 1157564758855909600) (lf 14227767375)) (node (lf 16040452263) (lf 13134550210374361710628) (lf 3342667) (lf 16040452263))) (node (node (lf 24740957921293) (lf 876623) (lf 139104127590573) (lf 1105978)) (node (lf 32437673631771) (lf 1540282755446358038) (lf 8523849851) (lf 138550008840236)) (node (lf 56628540203047) (lf 69825498701915) (lf 3211535) (lf 17046683727)) (node (lf 12617810068) (lf 130857454854342) (lf 3342687) (lf 12617810068))) (node (node (lf 1187857) (lf 7315529805) (lf 132507192090855) (lf 16644104312)) (node (lf 8117288054694580748428) (lf 136903762043033) (lf 141304224653501) (lf 548922)) (node (lf 10994736874783114616866) (lf 9371950412022486253726) (lf 3309861) (lf 139652339056726)) (node (lf 1564735) (lf 132506789404901) (lf 3457383) (lf 1564735))) (node (node (lf 10182981044251920580612) (lf 1712209) (lf 13577312605488510992432) (lf 126454038577176)) (node (lf 2214846493) (lf 53332555816989) (lf 140754602934462) (lf 14362001475)) (node (lf 130304812884109) (lf 123709890896033) (lf 3375425) (lf 136355548954736)) (node (lf 175926021586976) (lf 7181459499) (lf 3506547) (lf 175926021586976))))))
set_option maxRecDepth 524288 in
private def p2488054 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa29cc5bd0a71149e2f285268ac718042b145518c0215422a5c6010a951626308882e8a431844290456b8b1215aa2a2c6090a89164e30485928a83185c2a045798c2e15e2131c5c904c5019e2e480668b6f17242db45978b92165a2dcc5f10bdd16862f885de8b2b17c42ca42f38c460bca256c5fd095915262ff84ac8a8b17ec25645418bf212b2179c5b905e5098e2d0826280cf1524033404b8a8a012a295c5410095000e29580028a4f149c001445d800e214a121c27504850e561038394879b0f3441c4141804a05020a1c02502850d3613a845c843709cc1a640338402086a010c0210065089e0138226851f09bc147409980460262303c27b108d08861048220807700a401d429384ee0a4a04fc02b013d0276015809c828f065c0a3446d84fa11b2238c02d028d0d7613d835c84470824111446f84fa11ba1afc27b06bd0d6e13d835a8453082c114422b84fa11c20cdc20b0455058e0cd81628bef221c26b45778aee12c22a1c543009516661f183ac8a431484001457b806a05322bbc4510c0e1efc27a45698b1215ea2adc6230aed1556035855a8a5f169c25845238c4617da22dc0c70006148c2aa42438486116c2cc86110bc5057e0af82430a5e15a2462c33b0595230e17a84fe91830f7429848bf8a62134a307c3dd09610d2e1a583490fa514f629e804a8abb0d9411682bc8a7b14f4307855c917b04b41d845438bca150a45dc343114122e637586f706861ba245bc12b02a90ce60648338916b12fc26b48b38952134a151c4ab05460e7a14ac277052922c613e8277094522be1e884b08b4f181c30286090c2e18642d388ad89ae12a415248ab852e0b02454c423083a1dba453c0150299185626e85318a621852452c287090d100e0a2846b0781058e2018162867b04cc1d5429d853a0cf415e48a38c32134a450c4bf09ed162e300858a913f0f5c258489d8c0e18242f6489b88c60efa44cc3d3044a1fc611982bd0b5e163a2d9c7f10b65225e14387f38fe6185244ac88d0d0d224e069861291230fc425d47e787e21f9a447c30f09ad167e2cf8242911b071436e45ad8b5a2222445c29704260aa43ff839a872b0e4c1ca879691130c1c153488789520a9a442c1310759218e109886291070a5c15385ad8b5a172430e84d691030b6c25c487f89aa21f63e3848690f70fbc1d64879844a0ee2400c39b0ba720042e94877882a135243ac2e1097114fe29f804a90e70894438c38d076921be0e386dc90db161c0ff486b87be0eaa434c5110f3d219e289876a90cb0a1c1b7459b8b36090a3f6c7ed10b1218e1c6839a90c3084c1ec83a290bf0b7c25d485d84261fba42dc30910b3084c156485785be12e242ac2970ebd167617384b88a53090c294859c90a72114099815107560eb4134801504411ebe08987ae904713140f6882309a9214625f8343060e213e27b882109ad213618e82b8909711441a18485057a17a42d7c6230b5d1e4e1eb841509621e4c26a484987de04cc0a8484781e601ac02e48458266087c1d6484386a6210604d82cc907f117c1df47b38f6615da41ec1b100b9109e21383a8907711441a184f890730e341ce4837897e13521fac3f507f20e6a15fc297057d018611a8061046520d626581ce906713140f084d70b0207fa418c6190b5318242d4482f8b32090a416c1e103a120ae28284e89053071c3454827810a0cc415a452f8a5e167a412c34309ed19c631886710011208e27b88218f86184a3eac30706dd17663ea85d8903f0b9404280b4903b10fc1d5481b838e19aa40cc4310755205e20382f909c920560948813836a0552299c5330c0e12c2408c26904ce13923f2c2e70fc9203e25f842309a91e8e3d183b8901b071c368480b862a202626284d6900f0c241b748058f460e7a401c511096d20062f8861a8fff174c2f885aa8ffb0e7c2e7c5cf0a6314c430284b08ff71f241b3455b832603c402e45378a6e156a3fcc5eb0fef185c2e747f58b9e14c42f584868fe714c42e1836e8fe314cc2e247ef852e0aa22a9c6110aa51fb61b787c98f92169a3f5c30905591fa609486b68fcf144425e46fd8dfa00223f2c51309791f8e323872100b9174630485d08dc31b8431f80088fc314cc2d482ac8fbf1d143a8850d0e99188631081fe8fbb0fbc25b47db89e61f663e185c08faf0b5c25c47d58c4617a23e9c04b048614fc3088598896b0fac25a47d1866213a23e7c3e1096d171e2e485c68f9b0b9425d47cb86d218543e4c6170b851f1e3d385ea8f6b1f0c2f446218f6a18822eec6090bb915d629b85748f8b0c2408483688f87188c31047c18bba1efe30486268f7b182430347bb87c60f023dcc33109d515c631386090ae11ede31386090b651ed6311857e8f67188c30947b1862a135a3d7c11900b917de2fb84ac8b1b16342a3c04b0a5e151a3d6c30f06d11eae21a87a9826e0eaa29ac5350b5916062c087a78c2e18523d2c2e509711e8e2e680d38c461762020c0d701a6010406080bf0f43000c02585210c2214fa3cfc3f1096d149600185238a4a148a3cec5f10ba5161e29b85868f37185c2d34799809e01440fb47978006090c29186010b3514b6001852f0a591e5626284d48f27185430b86048f231bb437382130549094e1298008827f04fc22983b68f1f0bfc19e83688f1b18ec3c5c1c70cbd) (ReplayFast.packedGroup 6 0x13e422886ef0892251c4a6c2df129719b44a4c1c50d85251e31f8229077d251605186eb02021be428286f7068e1444378890b850e0db2182c1e908aa069c48584f8850b0c1410782850f931f241524943852e0af249cc233076a163e069858e91ab04b4388428d851a04340d688d506d924ae09080310346053241dc6f708a21bac37488b91076089431586290b6e168415e890f89560ed2475c089056e005405a4647851a191a115c4ab07410656252849d032a08aa44cc01d04411be637c879f0de11be605186eb050e250425b84b90dde0f241f786ed0df219b43d282df0dce1ba41098225052e08cc44c8591121e250a37cc4b707de1bb437c81ab0d52028c375812903ae23ac495868d12721b9a4a1c94108e6028c375833b0686251a37cc9410dde0f4c05186eb050e11cc25b83ef0dda250c336810b128a12142f585f30fee171c1b6836f06760be44a384ed11721f5c37386f910c61a3420381d909cd251e37b84fb09fe1394330c4010cc1251605186eb128619b408589410dde0a1c22484510dee13ec27e833b03be0db4436c86d0b95250e4a086ef096e0fbc376838d09720f4c05186eb050e1e9416f86e70dd2084c1128297127e1fc4224833b09f622e24a0c3e9096d24fe2ec8484927b0cec27d493b883211fa2ecc5d90769243e17c879b0f2117761da85e10bba16dc31382bd0952243a49cc2870fdb01e408183090fd924de28984b88147144c05184b68cc3068423640a3926e101c28983c911021ba449d86e71272198437683e90dde0e3414b80a304260be43ffc39b0ffe0a9249cc939126e138c49d86e70a26220437483c9080e028c1f786ec8147089414b838d0426222c1cd85cd0baa16bc2cb82c1057a08cc11a833b04fe028c1c182e70cd924ee2898874926f144c49b88750dcd24de498893686bf03cc1af49379266144c25c82e70cda24dc272493987d21bba49bc51311021ba41e486ed06561a3403c83e90dde246c1f886f0926b0a5c15087909267144c25b49318a261f72497c2250dd11c66184828702121c62495c4e709d210bc372831d1255198627484e70636198238cc36f0e32121a496c5050971244e48984fa8cc31b94216843d0cc11f1e3e382b692570cb4330492987da20623e3c21f0411136626c87c70905249e36184c50db524962a28618924716e42c14581835610740ff858109a9248616b82ca923f06740cf84fc907b143444041b7836e20f248ec22506860ed41b685c70bc1246e109838d044a222c3f785a50b56034c2ca83b508ea08ca38ec71d0735246619d83888f6b0acc15a801b044513ce27987b508f9245e41b89158f8e11fa489c449076924463ce861b09a9243e1a184f2854f0ab4153820f0fa50fde1cd84ab054901c60e88071039e07441fb80c70ab2167a486c2990602240426b490b8f6a12123edc7db06c917be34e808d0bdd2426345808d0bf11f8618387e109a5241e2ca85aa87f30fe42914905860e0a1c26982390b261862481c5a90ba20e8c1cd8121095606fc03982a881cb030c07247e18fc21862480c6190b520a9247fc185048523f61c7839a91f7166c1c8852491bf16240f988df0fa523ae47581be91f307b427a45538aa6031a47bc69f03aa1aea47ac69903aa1ad2073c0e703a123ce137827306c91c1e10282010549194639587070ca21f4a478c73d000e17f2477c33b09ed232e39088ca91db10c427241f58872110439a8007001107ce0fa81f30a7d23ae04686e091d30234338444f8a42149429f844f0b35239e17d836891cb0d041b448e38a12141c3b242f383ae07643444285850a0c141b240e585320bec19f82f281c7038c07284f691c309d413984f291a3132c1a388d083df132c0f788df88aa13d246ec5450c4d236e09a81be91b3079438648d788a21c1237cc10306120a1c37c48d58e321212469c409071e0e72153c29905f60a9a468c1f109ed233e228870d119b1ed423f48cb800e1802464c1d909d1231e22483be90a705743e948478fee164241cc4cb03ca2092417c6cb000e17e23dfc7f707391c763fc847e8df31be424247198b8e17ca38ac4cb10491c461f083aa8e1b132c3634709904a1b3a237c3bf0786067c237470589e61edc15e470185f60c142cf46fd85120a0432746f98be6171c1b746c788a213d2356c5930bd91a461c683b88cc3001c3704653800e17ea327c33f068e1f4a2b8c57109e9192e20c88608c8f0a143e946438a220f9425b46418f8613d22c6c1df067613fa113c2710b1a089a31bc1ab090d18ce1f08623875a0eac134822080cf00fc14480668c2f119c1df40f581ea027a308c1a708161f4a304c0b901620b6404f40098cb600222ffc64f0bfd17f633085fc8bf7197c2fd45f98c7617e2300c6470df917c632585f08bdf195c2f745e58c6617922efc6530bbd172633285c88b7b18dc2de42578c86095a105c02f0415051e0168146845309e4114419b84f2066a2bec6430af9089e1388203044d095e3208256800f001c12b40098e2200222ffc705001117f638c80088bf71c5400445f98d8e00222f8c701001117be38680088bcb1a4400445df8e1200222e4c71d001116f635680088afb1be4004425184a20022105c20b0011091e12380088413082400445678afa159a2acc57d0ab114ee2be853a809716f402540038b7a)) (q (ReplayFast.packedGroup 6 0x7142ab86d10da61b54143841507b21fd429f4991838a1b6a4c7c1ab083a21fa4c6c50b1317071436b495192a2218a4c4c4070755261e20a89110a7d00d60d98035116d26160f2810b03fd116620e883683d307a422c84f4930704cc0aa4981826225fc1d6801b0ce125fe0df812f0ce125f626b897b898a028a4bcc12f0b9125de046896c92eb11242414973837205524b8c0a310720794310496f8d1607642fc890912db04bc0df48dd8996237441c4819826220624b5c2f90612232434549698ed214443b241fb83f61f2a4b3c7810a0a1e0a497c92f0c49259635f85050d81258e0d586b092b706ac35c49598c4a1e9c269495584120aca2abc1c50aad254e28284b692a30c1c242453f882a25420f9c1f30a7e0d1c27b4951871a0f2c1ce494d83aa06fa49ac30f02061f2a497c7a7101d245e0f681c291f70e341e583b68aaf1a9c0d586d68a87081410082aa899b150c2ab87d3018e13340e848d786861d6a466c3bd0335190625f8451106e245c30981f90c8122e60178228911f12fc447434b897e10541ec858f089a115426a891d0c260a0c14587c3069613da2eec2250686177425384ab0e0922ce39c842d087a194a439c739086e10a4329484b855212ac1cd483d871e23ea077c0b901de02d23f9c3e711350f7e1ef87aa8fb70ccc21b84ea8f9f117c1e0471d92a21352374c7a70f3622cc15240a38d86071405146e18fe61372356c2d709751aa616b82b48827130420984d48c232504236441b835a106c308463d89ee1f641b445b185ae02722c7c8cd09e9132620a871c87e70c043e942bb890e1ab411c42158d8e114446640a38cda028c37a82150dd60b9c25d83c907d20fc426486ef0de20aec374883d0dee12fc42584d5122e184c0fc87c30d8d0aee10a86eb05ce12ec1f786ed07e21bc41f486ef0792028c37a859d10e61bda10ac0a30dea085437783e907e61ba415d87cf072a0b943ed86e70a160c1c14b86f102621aa41d684dd041a240215dc2bb09750fce10a86ef07d2217a10ac3f307de217c1f982150dce0ec617284c6842b1ba411283f307de1b0c1b080a30dea18f43718307052e24bc37883d3117216c445581c1042a135c25383b9096e163c1d845b18b6216d43cd87a70b2a1b8245cc6e90dee22e425f88d6925f0fbc1b089588f23142c25b43f38d86028c37a86ed079e0fcc42f86e9044a1f343738307126a254c2d281c10c7f16bc45543f3879e0e3436183f109921bc4143863f0dd20894423820d04260fcc373463f85be0a1c05186f5079e18fc1d9819b0f221b9c490895b0676137443e861d0b8e07f41b548478736211c119429d89860a744aa84d68f230f6420a8213060e1e44400c4dd095620023d4c50b0f3d1676286859c8d53101c20e84150d521ea437644c981461bd41f883ef09921bc23edc0a30dea0b7c17382e50fb5212e1f483f10dde114437846e1876212e43ee894c8763028c37a850d0a161bac37882870762137418386e705ca1b821d8c0a30dea101c20a86ed02620fbc42583b10e2212ec10686ef05be24bc119494d81461bd416f82e705ca1ba4375894d0dcd2586185841b09b9098626b84d504c20bf42cd495f8bb625763cd82a48fb71f6c373495b860e1b8437342bb8dda0aec05186f505ce0b9437586e7052e1e4437883e512b312dc05186f50a161f6a1cac3e10975085614b82250c2618642d780d30b520b0414e83b9054a025410a820f07290eee22883ba92af03e404f49558f4e16c22d9c5b306c9254e1cb838d126a0ee42d085aa92270cec4894951894e0e6a4a6c307126921f643e84dc9293107426e479184260f6420a839705420c1c3c885ab0b521e7430c839b094e134a0f5c1e903d61f4a4a3c20d0571102e20584c109a9251622a844d0fa516b614b83070b591f2e3e584d6920f005400e8150920b241c11c47e1882a084c1ec87e101522412425c0a30dea1074354840707a6212a48ec41507b221fa46ac20f0465224e20a828710c61f542e385d49043208441b43bb8d8e1f041dd4873882a13e4449883690e30b9c4a7484b91aa1bba41dc3d3044a08da3edc6e9052e1bac18386f7117212fc26b86130c3218742d785a90df3171c2ae82a48b6716cc15e46e185f20c3c15a80850d19174e1e5845110e113e622888728993105437644c787de12ea242c5d309b911ee1f583ac87e7071433682e5060b022c15b428d860e137204ec2cf059603e404e428588f6191c26384f481471be428286f70a221bc405186eb0c7e0a1437783050792066c143828d0d8607140f3866d07de1bb41f986a90252075c0df80870dc10fce22881ab083212142f485eb0f861fdc27c88630676248437343058df2141414286ef0a221bc405184bb060a1b0a146c83b03f60a32182c3d30dee07140f3866d05be20ea146c3d30dd60a1c37b84510dd220ec112891d03f212ac4254285928a1be428286f70a221bc405186eb0c7a1b7c3718287129e12cc4a689470dda0f644a4866d05be0b9437488b90dce0a5c1828285077e11bc22483f3051a1f4c26482fb0fb5251e37c84b30a0a14441df846f0802251c1d4821f0dc1253631f894d0451251e125842d11331c4444c83a8928b1be428286f70a221bc405186eb03d60d1c4a285c10f8613e422886ef128e253e1f484ba928f12cc37b834703d6) (ReplayFast.packedGroup 6 0x17c4c8851312560a1c03c87ed0faa1ab404880ab037e075c2ab87fe80f307144b7405f911a262c268805f0a3901d6482891b033600c44c583d90152223426581c511b2189431586290f4e171c2d0887709f21b6c055851312de24ac2d88103050e201c3ea405f897e071436286390d920f6420a88370c82186436a85a90ba20fa425d82e10faa2184109884b001e243447e839b07e601d41c883110f2d00c605483f10f3e144428b8031111a264449588510faa017c03c835a80bf0fc4098823900be0fc423d83ab0866088203cc307097e135c30e85c711e618642d487070c3e161c309855b0426216448680a700f201d43e5836f104a0d1c1408289099a25dc38844cd904a075405181c503ca261431c86a7034a1332428c4bf0d5a02ac1a18935104a023c43c81bf03aa028c388884510a20d6a43cc12f0e2121460e28839125e1a9a412c1c50d151c460e285f88d230f3c34842d391de0b4a2a7c289021a0dba12cc28906d900ee1e7838d10f100c605486870f3e144434284bf0a2e19ec33786310c5e0fc4239866b03ce00c433f84bb007619f412c867710a2084c183890d09ae22b430986190ade170c312855b0b52174445084f5054a0ab41a3844909560a6c039897f0e2219a421183a102460494290854f0782028c04c813b122d1c4633781d50146199c41a810907fa06241b782810485096625f82d70cf2209431287a7101e135c334830f0cce0754047897e80770fc425d81310e2212642458433075a05541df801504520b5c110403181521a1c33581e70f3e144434284bf0a2e19ec31883f10766066c018867d026208e401d85b10cf2209431287a7131220da01dc66b03ce12fc33b830709ae184c3e188a109ea07a419f834708ae00ea11cc15509320eaa01dc13107e200ec02fc015075900ee337862f0ce600ec02f87d304b2088423d40318c620ecc0cd80a90d0e19ac0f3879f0a221a1425f85170cf619bc317867307e20f3c4b986790b6219dc1098951060e1084211840f115a19a42c88625102a22840f480310c9e0a2411c4973871a0f3c0f38343104a089431586290b6e1684161896b83820ee249fc211042e1e5a48dc63b038a18c2484c675038a1b2a3ffc10b12e102962ed85e10f3616dc3f780a5115518fe00d8220858b084c11283cf071a211a11bc21307e502a611b80a90f52262a054c237058a1f741ad80a9058a12e425b83c9046e18fc16d82d70fc310543ea892b060e1f8410984a709521ffa31fc0a9058a12e431f82e109a22504239823713262424495463f846e0b144a084b7079202a420a80ab0faa18fc482c1c50da918fe431891b044a1734052863e8ff70b0430bc5b70a9102a616287dd015208dc1adc1c50da502a616282370cc2250405480ab096e0f2425c84730fba071436a896f071a089420186cd05c224ac14387fb089213f427d80fb06b6092412a831d0c2e13a23fdc4730bb224fc203855706cf075c27340ab838a1b3a054c4b9096e0f2423982db05ae1ba419d87d5125602a40e2896a81530a1c1b380a901561fec42c4367850e084c4828239014e164c2e2836692570714368490584260a1c48288588fab071436646e989fe13ec0d0846d0496095420084e509ce076419a4661932208da26dc5b70ba9102e224893c880701e448d43f389b618642d485d107ed08de16289410cfe12e43cf8681096e0f243ee867d046e1a1420184e909ce101c1f9867b06e213fc33084fa87e70e341b082870816218c33b87d7063a19e411285d908920fca201c67d0d02100c374841903ae19a2374c6810cf60a1c33e838d096e0f2420588630cee1f5c33c82250bb2112427e84fb01f60d6c1248255063a185e27281d7088517662ec847c88170a1c2ea85d10b8e17b4243847d03fa112449e890a880712e425b83c905c2220433b8679080607643334403844a0a5c109838d0cde18bc33981d70cd2106443188470b9a1754141828b0b5e034c29a88ab057a0ed415280eb0896114c18187d287e713f427d80fb06b508de162879f0d021f7433e8415128219fc25c84b707920fcc33d828712a219dc3eb8679044a25ec20a838d0c26186430d80d30b2617442dc83b9046e14fc243813b12550fce20a838d0cde18bc33982e1110219dc33c821310c60a5c11285cd0baa174442385af01a614d430c828305160b0415e83b5054a102c075845307e50b16282850b0a1a1ba431886850d0219ec14387d50cfa04c41f78981098e25f433381d5014613144c783d30cfe1c441d6840304d2111430b846704a608a41628503002a1e644b9497d850e0c3c084836f0b861e9c4be498f8d0a263c33447d5850e0f6420a87d50cee1b84333808f12fe075433480a30356131448e46e1861e042437047d5850e1f52456c79b0f4e22b23eac30710fa13740fe861d0b8e1f524bdc97b09a9265620a898d871a0adc15a820d05f212141cd47bf856e0ad413382228dd31ba41f483ef0a1a142c282898b1322264c0e286d112121b4a374c50d0a1614144c689910f7e071436882870216242436983ad075617e4106821f080e1b3418387d50dd2170a484c415050e07144ca868b132e24240df4997838a0754493855712391efe0908131025207142ab86d10da60a1c20a83d9090e24742f584a70f7d2656081830f0dc1264e09481310242))) (q (q (ReplayFast.packedGroup 6 0x1f2031c063021d093e2d584a7049d050e2b18142934f084c35b49a583ce079436149a38f7e007415b447d88a20a1c20c847c930b046c05b481387e2204a4b9c695130a25ca0fac1f50f1e1f4a473c33f11cd14c629884d69343178c1a64805824204c43b0838d079e084c402803a933f0fbc1f8876109861d92256c765071a130c2d084ac933b01640aa499b825e17fa290c5210ac205024ccc12f0c01265e01b8081132d14ce1ea8532932f02c4484c11112110b4e25482d283d313d40f48457099d264e35082e50d29263e3ad82e50e85262e27584e90862147a4c2c2250d39260630184b084b3041c12c497d81fe041429549738686250a011c023004e22ac324468d8d2e20e4346495f8eba20e437a495d8c061f0c41c47b782020da238ac0870bf514f625f853c857f0d0c38a87b7057d1be614b86250c561e6c2db86f880f30f8403c4951826a1722073c12f0bf501c60738070928b12ec25c83e50a3908d611a8061004124fe0038670926b09943294933806e1efa48dc0370171245615b80150f7d243e1f387788b231644119481d825a2072059c0b30172026c01c805c9213045402e49058a1614343b248f9800e177a390c6b5085e1c821cac287108d029605288df072923c648a84d491630f8c22e486789761f961f4819a8f5f0be418782b5010a1a8239ec8b9078d1cc621683ae8e5b0cb4390472987ba0f6c3b74725800e17c2390c0070bfd1b9628388ec8d2700ac01782ce8ceb1d8442887628ba713a42178321119515562aa88670f111556282850d0ed110ae3a885050e9d100e06187d284fb0abc1d441b78b7e086a02cc059036d001e02c800684f701642aa427980b21eba02ec05900b909de159801b0569097618e832d0ca5093e3ce839a83eb0da412e836c824f1de41f8877680b307d437288b100b21cf413b827b024e1ca4289824f0e420b84215424f80b21cf409387290a2625043988725024e1ca4127805912661cf2127c24f0cea016439e851303ea0fbc39684030d260cac464424f80b21cf428988f103ea09dc13d82e70fca25041c183ef0e620be419282250e5a1c842e98213052e257a093c27904fa093c09347f987d21f32127c725049e23c2392c27904f61c94484873985be0b2a23ec8510ff211f2372c7390dc9236626586030f8623e239cc9050e7223c430187c303ea09e413e88d9024d23c602c88f10e792436106846f844a11ba479c12f093922c630787388e8314c440546cb8f4e22d22bec2d911e5157e16f84c6849f029c0fa41278e62016e1f483be8007000c2af812680b31b2c02c872d121a0fbc127845d0af9016637284c500b2016c0fb86cb03ea1344239827b04fa105426a86130f86071c39c85030e82236439883e9128212ec28e82e7121114ce29986268f4301b43d0485f844a0af2418c41d09a91886310870c8e6b022c17287c6893b021c0df424d84261054152883109a507d648d873507e2246c39a827d04ee07d424e85110e7a142c3a085170e5200c425d82e504991e8e0988928886b0b64165442b864a0e0a126c2df0e4215743924245871a08943d1885083eb101c39a824d048a07d421581b5086a1ce41f888b10a161d0441b86130f8606d41f888b10a161d0428b87290dca20e4392885f006110d639a8245086a1cb412681f50856243c497c60512570f6c258490f8f4e101c3ca86e491e7022c3e342459236091439a83f1049f093c02d8470849f09e413e83be848b1cd41278245121e111c098824f048a111c1f688f31237241439c490f8e6a1b2c434890d838e1ce2482c1c70d9523ce3cf8499029d1fd61ec82870fe923c613e827b0e82141427d48ef85b622e2384c7090da123ae20a83a291bf0b7c45c48cd8a0a22fe273826d09d122663c387670a1e1dfa449c21f057109962518265093d220e18388be9103084c42548798a62203a2f3c04b0bcd21d609785f8846f108c11b453d861e04241a1863c88770c54441410f8a7a043a215c43b085623c21adc2e706b50a1613782848abb0c1c25f84d70c2616bc14b83430c3216a4152861d0b8e15722a1c8e111bd0a9e2a182a6889f09d4227486387a6224a430c201127d1bf613986fc8c9f0f3c4a8464784ea251227cc26f0c8d133e139864e88070f2c2014067820e019a261c3cb09f106ce261890c81cb133c07240ab836602aa23dc48f08f521461e78862844f009c113484385ba210a424c08311d107d621781f48ca71ce43294825805a23320cdc02f03351bce05186f2900f1d0400385c88fff0be415247ed875a0eac13482210fc300dc42487d582aa064423845dd92ba16422d8c03711d615ee077809e8aaf042443244cd861e1372237c28707a608ca1adc3f10a2e12f202fc0a100bd08e64bb85c884530e341e7839c82570f4c11285af01a6243c16040ab825615ea052c3e3078501e61df846f0496100444c405f806202a4446898b00be250448283d30fba0d6c052892b050e029c05587d70faa1f843f68079132102961e98881015613e411280a510ea1f52052c2130149029e1e984510bb9017e48d803101521c44097805f06b60fbc05382390a3a0eb422e84bb002a087416d81550452064423883bf075611ee0be8401088908e626f833c814f0fbc09781bf00eb006c1d6405f8e2204bc018898b01522234051807507d2) (ReplayFast.packedGroup 6 0x71c39b87130cba209c3ad86a107ea1bcc1a1810903ae132c41c86bd0c5a18ac2c385690b8e07fc41a81d1035206940fa40ad8116209c15b82b5063a06bc07982cb059a1a4c10480ad025e15cc0a6819b077a0552079c0f306b906be04580b9005200dc10440e581ca022c15a832d05f20adc36184cb12de042406489a50c7618f419d88750afa088c01b85731049061604a82a105b203940f38185068606bc08481c70e6e1c4c32e83f503ae1af437984cb107218f4316862b061a0bfc2c385690b8e07fc0e8883504b2069405f8852835f025416c80e5054206bc0e38992835f025419880850f9207643e881bf0a3e04bc15c87db044506160e3898e81cb1b64367834312de1b0c08488390c56189c29985c70f7a1b5448586d7013224ac369409987ce206204bc86712420b3c26380f906ba092418e87b4812b025436681e701321d3c0e3874d0c421d0c45d86250f4e0b4c29e869503aa1ac4407874707de04c43ee851d0756188c24c803702a902561ef80e5013218dc0f38621012a12fc183855d116a192439181fb0c26186430e833f068e156c3e185a90b8e153c04b84bf060e22d430987c309ea18742e3861f0b0e0d1c19f855d0e461bfc32480c9021207fc1b78185035e031e0b281dc812f079c27a80a3106a07440c483fd03e5025631b86210eba0a5c1a1873b0e2e079c051895f09960afc46e862d0df2025404b856906120bec41a81d107fe031c2ac87008c6f1b6c2ae86cf0c430b7c25c84bb07e214721efc0e50132146c1ef4573817203bc035811a87bf154c18388b50c3a171c2a886190b521c1c25f86130f86238430f85870ae6154c2ae83df0d9d17760e386ce8ae7079c45084f5067e15cc0b285dd021207fc1b781c7030a19740d745dd838e07543504573860e22d430987c3097e079c27a8449114218642d487070c3a171c30f85870ae604240e381ff06de197435e81a300ca06ac13f82810efe07a448784a28ae70c1c45a86130f86079c450833f0c3a171c2a884bf11c218642d4855b038e197435e854f0de620d40e8815902ba07ca1efc553060e22d430c87bd0c761b6425883c907b60f741ea86d30dae1b5409883df0c4600dc22e8155028a077402c809b132d154e3c2847d838e1b6a153c22b0c3108c647984bb07e20022072c09908fa15cc04c80e50bba08c20f9c2a703e601b42a942318462079c23e8307116a184c3e188a1067623cc10582ca846308c436d83070c420cec0fd462190ce0b2a115c5d10b5208ac15245dd85be11f42b9c55d11e617c223ec8f30bf908c636d855d0d9d039604c80e508fa0c2436d86d90212223c30c861d0b521ef42e384b106de0f6c11886d30fd604c403981be81cb039423ec1c707e9039636d86d90d1612fc04181bf025204c435386d308460f6c441409981ca11f40f380990ae617743f3874b129e1d240ec81d70d2a028c4b181090c4117760f3871f0df6191416f8743068607640eb869501461ac408484cb107225c4316862b035206942b485c7106a07440fac15d017e07d22b9c2d308fb15cc07281e7013211f408486370fce253c34685dd03ae0d0c05186b30eb21d5c0d586208d1b079c0cd88c50bb9190e0d58419042918de0f3810906120b7c2ee81d706861acc43688690eb111f604c85730c6e1f9c4a784bb098e0f240ec869f0d3a1a6c23e82f28c6f0b7c46f81d905e61a5c346862b0c5216dc2dc89730a4e190c34d869f0b0b0f6420c82870c6d15ce07281e7013223cc10585730bca177419d83430e7217c22b9c08312ee06fc0908129026221a42de85df0c96002204cc099095203922a8c3470f6d15261b78185035d12a60e3874c85a718044cc849c8133026416981d707e90b4e0e380e4813303940f3878d038e1af422686a102120c2437984cb0132235c31e409987ea1bcc265844d0d420c24084865d0e26079c050886d0efe1e8c3b8821309520d1c0dd88d105a604ec2b98917013207fc2bf85850ab61bf204cc65d0e6e068c0d481a502aa14ac1f385510ef202641c682a50a6a15222b9c56f0ae615e437ec5c7106a0dbc0ac815d0df90b4e0a68151034601641f381ff01361de40cd857f071a1f0c169852291a300dc2fd43f58e2a0fd2436c1ab0feb21b4432444d83b2020c1fac0e7037d039636683f512de028c4d287f50fce1b5c07281ab11a90396184810903fe15fc3e180e511a211323fac2df0bba0d0c367464b883206ac3fa864a89d7110427543f587ea1b32412c03702aa053441282ca87eb0fd446ac6a70252075c24e85f887eb1b64362863912de042418489a50d86132c31e88d50da60f6c10984b10c061834302860b0f86161c3fb85c709ea07fc1fa836f034a1bf246ac96f021204c446d81ff0b0a171c43288d491b704c40d588d592521b5a3e4c1d90662262a2a1c4cb03ce0a1c43285c10b9617142ad87c30b0e164c41a86c709ea07bc0ff83fd035a150c11388d48bbb0c2408489a90c7913e61ec82130bba08ca04cc29705360262254c63d06d212a43e4444d89961b1431c81ff0afe16143e185c709ea07bc22684f906dd213e04388da8adb144425a42d181360b42142c429119507ee25f81fb097e213a0d7c06500960a142b681ae9357132c379472d863a1cb2066c0cd054926a626580a28a9b005c11145278c8601e203ec5270a9a)) (q (ReplayFast.packedGroup 6 0x6ac4ad833f83aa0cca09ec07d05ce131c1ad813d0dae01f41ad82e7067e24dc3c0433f8ede0a5c25f81c2867b12fc19f4231833601f417384af126e12ec118877b024e12fc19e849c846301f417384c7126e0d6c09e82310f021dbc25f813f11ee1ec419ec6130f86057e46284f6827f203c21186190ba2214209ec9a908a201f417384bb0792131c49b86c70c5a189431486270ad21fdc2d085b905f60cfc3b9873b0db60e3419e885111f604fc2048417027a1bd42a288350532057a19fc6c70c4a1e9c16187b108b20cfa125c35b05ce1d5c49b84c704950eee4d2807d0cd619fc0e38683077600c43408937098e1a14161867c877700c434083d305b619e411283bb099619b21ddc6c7077618ac0e085b711550cf60d5893a84971d743aa82c30eb106563bc83c9079e0f4c3b8877f0a2a10c4252833d0442092c1488194894b0fb421883a8893b12fc3d884590d3a1ae4198826085530b9c26340cf8bae17542c3853503fe0aa406782a488f301cc041843b0d39108618a89010f61104e1098415122223aa10cc31304320a921dec10507790f7e20c88ce877b06a40ff42c387960b0a19fc69b0d6e0c36094826085f7080c10383b4859b0a5c42f42c3882a190215fc3d10aed07ee09785e480fb01f427680110cf60bec276807d0022042e02f867a80fb01f4166807d0215061e3ec890a80fb017c05184cb03f601f427680110c5e1a14337818700e6212401886670d02042418488650c7a0c342e085cb06860cfc3e185870cd613d40ff84790a8507ee276801103ca252a0f4c68503961e1203ec07d059a01f4085c4ed082501f602f8307097e042c27680110c5e19bc33988b50c2618742ad87c30b8e153c0fd85510146079427a807d001e20d40e88189023a1e8203ec307116a184c3e184bf03ca13d419f861d0b8e153c30c85a90ab60ab4107883500fa07a40c483fd0485042e27682bf021600440fec9910d09042e276810b057e004425f83070586135c30e85c700621a0428e8865050e1f740fe891d0cf90b0e276805f0215096e25f84a3094a1124203895909e9042e15f80110216079c161866a8217146c1ef84130216072c39b87130cba1e1425f83070c7a160445a83470efe184c30f861d0f86161c2e384f503fe0dbc22481a3034a06a413f825b077a128a1efc4130216072c39b87130cba1e1425f83070c7a0cfc1a383de882700441ffc81b0d050f7e45a86130c3e18743e185870b8e13d42a481fe877b0fb43b8425b860e12fc473836f04b61f4c20782a784260a9c269425b8842096c45142fb83961d9a15fc2bf00be0bea1aec08d00110cce0df8331825e04a42de430d868e154431e85c30f36221a17dc2bf059b0714161c1cb0db1096e12d825f04550afe008867b057e1a0c0c3807300620964340866702120c2443285c30f360ab442d820d0cfa04c443d4187830e19ec018825912fe1a0433381d702120c244368668857f004440d425983b221244bf418783ce19aa0c1c18b076d05c629d85a280fb13d403e84f6815b00c434040ab82e2034203ec3470c8d01964a7867e806b0ccc2754011806a02b40c38787015600d40c38787015a1e243a8876b060e1b7412c86130c3218742ad85a90b8e016c310875f052e2224152801100ca1b040ee871b0cc6028406486f703c213140e781d102b601b403e40658e7e1c6c33182bf0d4a1bdc08487ad0f1e0784262836f10660d140e7854504b601940c183ff0fa50afe4a882618106253212cc30709ae07d626286f6835f03bc02c4187806a21ba056c0350dba1dac33280ad030e1d44172808b0f4a1cd40d781f389c20ad20d7c08b134606fa0c3c05b10d207640eb87830d4a1b0437b81ab02120c240f087f4815b00d404dc6dd00e3071c3c3405b92f212742e4403580e202b402d8035101a1d9c172818680b701c40568769097e1b440f38745038e1d9c31087530136184c3e1805b128a1d8c36388910ec9016e36881e7097e1d1404d86130f8613d422488df035e016c3b1409b830a22d441b8315080e23d420e880f0eca1d841f8809a835f08941d98745052e1b442d780d31156267c0e081c3100a1fb43b040ad80e202b40d7876705ca025c0c341af80e220320c3c08b0b6217fa056c0710da2079c0c380ad0fce219c3b2894f0ec60f4c0c281af0dd6075c3b084cb0c861ad20c3c0710da202b416f88df0ea61bac0c281d70d6a06bc3b08745052e132c0c384d103ce070c3b1894112d206ac1ec8419118e163a0e1c225079e0e342a087fb0bb625aa0d7c1310a4e050c2ff418787d20fc42568762830b23cc2ff414387de1f82056c071012b1b440e3876680e30254056803500e202ae0c287a480e302ac03881af03ce071c3ad88bb0f5e1b2c3124071854206bc25f81e7038e1cdc389898f07ea0d0c29e88bb03f61a8431686250c560c2c17e81d50aea15a43d385b70de61af441b8071082620d40e182c304c2061c08f8225028506be0e3878481571b6c36c84bf134a1c2431286270f4e1ef441b84b1080e0f241ed86d3013704c41d5403581160b6415b82b5035e099c0f980d9066e0bd416582cd03ba082c04d811b033602ac1de803483e70adc0df812f0d2608220c2c51d01e70fc43e640ad812a02b4072c2e501161e9426382b5134613840df40ad812a061407281e7015a) (ReplayFast.packedGroup 6 0xad417c84bf0ee224cc05c84d701fa09e41c0837f0c26187c3e1858709ea07fc22481a300f21dfc12d84a107920f9c0938407131901e625f82c30b021de435e8145025201e204bc065012e13b400882e50116131c3d282b512660e0405c4097819e019427686cd03ce004417382d306b60aa44a7874b0e8e1d241e582c30e9e075c37986b112c60f7a032c0cf09da19dc341866b03ce061c4a7867f00ca1a143f386810cda132c09e867b012e09aa09ec51312621f5c33e813d0cf1019603281878cd6079c17082d70cf619e41a1829d0d0a096433381090cda20e40c380ac853b0b8433d82d70cf222ec29e86250cce1e9c047897f03aa19a4407867d07de211433840658976131c1f8867d0d020b0c0324283812219c2135c0a70cf1009e0138025077101d603a862284970e6c2e8861910ed091618481090fe9090e1fa868284630f8c40e41438266050a113c2fd0539018e1378062812f0b5c04b4207840e20f210ac3cf048907be0028996806b076c01a41c3864a1cb20d7c26b0a9906261f183aa820b041435c413f8d3e23dc1ae8332827b1b1c3e084c2826f1c8c14b827104ea09cc38241058d3a04dc0ea80ff8bde06fa071c1c50db1033e02781c503961b6402f804e819b0f64209407d882a084c26a86190b521744425407991a20532027c07d134a03fc03c813f0f1a01f415080e3038e03341fa813107c60eac3118087006e22c40aa814502fa09e405c80b105ba027c45c804f077e123c0dc40cd81c6071c03e80cd02be041407383e70f1a033c2fd8843006e2672067c3f50f1a22e40de85fb019e0f0a082c07d019a057c07181c70f1a0b7445c80e707ce1bcc26588d102aa054402c813b02261c540588093077e245c2248570819b038c0e381050aa60fd437984cb03ae1af422686a10ee21974389807d07b206ac20c858f0892033409e817783fe03f40b5c3f5037a234405c413d8996163c2bf85830ab61f0c2dc81d109ee121c06180e905160a0c32340cf806e051413c80b8819b0f6410984cb038e0fd43c682dd117208c414b80cf11a206f41e3813b028a09e40588093122e15bc2bc879b0199041607181c70ee21e341d9807d042604140af83e7027a1a8408b808302ee05ac05981450362039c0a7416b81c6071c3b88213020a057c09e86a1076608c414b80e702d505de25f81c70ee21c4c03e82dd04620a5c0b5812102521af440784230c26187c30c81b30f8615ac2e8822b09ea0e84188838f048623fc0c4817682d712fc3b8871304c21af440781b30de6184c30c855b0f8616a4291883509ea0a941c781890622090a09ec3e7097e038c0e3878d00fa092c07387150bf600dc0d78154820b12fc26881c70ee21cdc32e871300fa13b423984150a3204f422a816b020a070c350811704c21af40d586f3123a208c13f891883870f6420a82130f620c5430c84130b5217441cd84ab07220aac03d8077000614944be8580820b12fc0b5821305ba092c11881050d4105ae1ec81210825041639b865d0e26098435e81ab0695038e3c6807d0542038c0af83e7020a04c404c886b0c4610cc0438037037e055423d8059077e210c45c41058da6038c0af83e70db21b1436486390f1a01f41ed82130962180c302855b0f861e6c3fb87a7020a154c28a896f0d86132c27a84f7019a112419d8215080e127c118805905ba2102082c4bf101e05aa071c6d90d8a1b2431c83b300fa0f7425886030c0a156c3e187a70386154c4b786c3099613dc19d80e30da604c41f18599075609a4216882f0636074405d82f681c70f7425886030f86132c27b84f503de182c2cb86050fee1e6c30685870ab6084c10a80cd08ee11d40ff823301c6041411340cd8736212c25580cd03a108563cd82970fde08541a482a500f601dc189883c838712fc22c816b8f621a9c186868a827f01f44d280ff10e201e209ec4bf104213d203cc4ed054218bc33786730cd6071c341803107d2250434084bb0a2623bc16d868500f219e425f867d0696084c20a83d903560afc41b86690cce18640ea890281ff26941dd813d01fe1b540e3877881ff03fc09f815f026224a42a983ed02d6071c0e1416b897e05aa0e1c1310bf60eb401b81958faa241a0b5c6d907aa12c430287a7131213520afc77f038e1b5a09fc07d09da0a840cd813f0aa60cf40e38771032a0fd44d581d70de61af41de81c30462057c109838d0c5a18942b487f7106a21440b5839e877b0b7411881c3852e070a19ec07d0db21b4c1ea84b1071a1b0c301860509961f0c27b833b042a08c416e82ca842b0a5c2a0413f80fa12fc10a81c70ee2084c09f86bd0252098435087b10c261f0c27b833b04960afc1658230857f0a5c210424b85ba108414b8230842b12fc36c86d307aa12c409f86050d4e1e9c09482610f621a2a07fc45107a6085409882bf0aa6092c0e387130cba1cdc22683f50de61a840eb84cb0e1a1af431686290356161c2b485b908fe07fc1de883503a2103420f80ff02b2100a15fc3d3097e1904363841d0c4a189c3d387bd0f6212c435082610d7908561e9833d0aa6092c0e3877107ea075c35e81ab083226ac10a424b8db21b0c26582be846317743ad413d8776269403e835b05ce08c412584c7027a1ddc3b68409126e1dea204c2130e161cbc32a8297097e108423c869d0696)))) (q (q (q (ReplayFast.packedGroup 6 0x157c0a183ef006e21ec45c818907be0efa03ec10b0bfe028c03e827b0d32079c26288770c321744309855b082a002c268864d0e06077415f81650826073c060846d0a7e0474001427b83ce131443b86130ab610543268727019223d415f82590b02104c0e780e102b2043a03ec3d903ce1054085867b0bfe028c262800b0c9a1c0c172874504260fcc1808315062223d40d582bf04b20334478807d0b02104c09180e100da113a12bc2570f3e1d9212bc4af120a01943b5410b8142042a0f3c1e7101a1d9c03285550fb9079e40687670ed221a4406876700ca15543b580ff0ec21d9412b86b5083220343b380650aaa1dac3b4874500be19ec42b8753052e117c23384790676079c2e64257901a1d9c03285550ed21dac0b281d7105623342738721063a0b6a129c43309f509462288404832711cc471843307ce13f427d849f01f6064c0fb409d85ae11b4263809c820b01943c1409d8336248416b82cf01f20cec25787d700ca1e0c4b38905013a022c37881051266131417c860901fa1f2a126c08b0209091e11288ab09b62142035c06b009900160028908812f001404b4187800a061a059c005016501660028058841300143e341c3800a08220a9c00504a1033e002825280bb00141234055800a09ea029c0050c0d0136002805c805f0f841d6402d86921d2a008c0050e2219c42768011048e094412980cf06c20b8c0e1825680530c1c1ec8213082a20041264005800a00a4015c05f0ce100a6002841f0bfe105c3c6802d050e0ecc1f785df071a0f2402a8053009a00a416f82e5096617c43f180a7044a084c14b840b0b9100a63c68005005a0fbc2ef83b3082e107c2ff805500a60134014802b016e03f401785c9125a054c2fe88630fc500be00283b3082e107c2ff802f0056029c16785f0805b106c01643b388361e341f4802c817f1fcc05f4189831202fa0cac3b303290b0e16180be85630ac405f44a5907e02fa118c231017d12762cc80be8133026405f41438766050a23fc7bb017d11e61d98674814b029405f44758e7a02fa238c7f9017d11b64a780be88d718cc05f446787661ba2231c7cf017d117e4a080be828b051405f445988d602fa22ac467017d114622f80be87c30f8405f43e787ce02fa1f1c3e3017d0fa61f480be828f0ecc0a3444d876611b221fc3b308e10f161e280be87830f0405f43bf877e02fa219c463017d066e1d9819a87cb0f9405f44178836196a126c213060e0934127c24f0549054e20b865f00a60134014802b05ca207c4c2402d80aa0134016802902a6054409481b8883f001420b865f00ca017c2e4859d0c61106e20b841b00ca199220dc4170f52197a20bc63b095e1e2a205c7f1081624e2067c0cf0c01103e2628830874f0c1c404436b861e18521a5c109069509e61ed8878824f00dc4c1410585b20ad205fc6570dde11343bc80650efa02fc082877b098a09e4045859d05ca1f343d287630e6a142c3b6877710ee18742e387e5081224cc16582b5050e02e419d82f901fa0daa082c0bf089a01943be841f0ef103fe3d280a8817f1134032877d0ef21b5437781e10e92017c33f859d0ec602fc082877b12a6049c207876d07d60e9c21f877701fe256c122869c881f1de4032877d00be19fc2ce87630ef614142078433052e254c1e48213054a16ac2d4879d0b8a0e8c09080ff0d3a042420b440f85f20c24464869c820b1d24226877900ca1df402f867f0b3a1d8c207844d0ef2017c33f83ef02621fb205fc44d0ef201943be805f0cfe16743b186d50dde0784397870b0caa101c093877b098a0c1c26b86130ab607442288777083a10543b681050212030c05f841b106511463bc80650f521df2093c44d0ef201943be805f0cfe16743b186d50dde0784282895309ca139c17c81d703b21ae434e810910da049a226c1c70da9112e28384e48867215c3ab407580ea06fa218c091037d1086211871c84f3017c33f41f183e209e220fc3a10151103e3b683070f521ddc10983d9082a13741f98619094e1744207441790ca049a07fc0c90ef6076407f441383a21ecc26a440f882a0f641cd440d861e252209cc21f02720eba12bc257000e255213ec3eb04fa12d2204c2e50116100e15b87bf002a02d21efc21d08f605521e3c8ad0b210f0e260840f09a50ef63cd87a70bed0a9e21182a684b7112c12d43bb87de22f21d5c06511290e86172892c87270c3c298438f85ca1efa1aec1b1123e05320cac015032902d62bd80b486b709d42f3834c83b7080c10282c0827b141409481d7125a04f40df403583b600d42e984e686970c3c432409d85ae1ab43f2809c867f059419f4349882a1d1a13ec43104fa1b921a1c28707a6121a11cc1d904710cf620a83d91116129c03e42f7823a073a16dc2f512821ba2169c0f103ed0b0e1f28790853b0a7444642bf8dd6078436842b187ca226a155c0a10151017e0e581c500be1b6214ec1cb00c9013e027829c8553075c169429d80ca0a2e0e386cc84f3132c135c0bf03a104f615884e880cb04f4071806484b70e4c1da4259835a0a2c48e41e78b5e217a0c3c27712a904f602f8064812f0074104407985ce0042032c0cf09da019404b874d0116004417180790f0a0c9415a407980ca033c04b874d09da1b6400882e303ce022c32f87c709da0044171808b0cbe) (ReplayFast.packedGroup 6 0xa6e3cd87f7054a0ab414c829b00f60a8c022c123008904a63cd87f707ed042e1cd807b00ee081a050c0710ea2026c3ba805b02520284360830d03ae1a943c4831502161e0c40980370b91042e01484150215028604d877500e21d4410980a110ae12e43cf845f0ebe0b9c3c183cb071a089420c839482170b9c085412982521b04090807101361d443ba80a109721e7c173864b0f0501c603881bb00b50d2613e89a080e31b741a487cd00e10d2636e805b01360d243c481d70d82071c3c380a10f490d2637b809b0eea13141a4847107ce1e1c3c987828693026c3ba808b0dee131426883c90b9200dc02d838d03360d2410683b3078a1e1c3d283f106c10f161c984b10d4a18140ea87f70d82108c1cd43b385c60ad420180b906ea0b2a1a4c08b0dee13142e482b9056e007c17282e301b61e1c1c986a4855304c401b812702a206c421f409b813612bc3c38079098d0a1617384c683e70c94272419180b21282016c28b005901ae1f18131075a005400d812703e602e4077819100d500b63a687dd005909661a78252805b1b3401684a884730ca4272410f824a085c1cf402d805a12bc12c402d85161d340328751078a1d1c14586e70e9a01943a8874b005a1ac425c82e70b0a0a1c2fa85eb0be6161c3d385c7081e1d3c087882b09ce22fc17c844306ca100449e410f805a1ac43a881ab021e07b608481ff0b1a242a081c585124607fa01ac8b9077d00b636684a9095e096401a840706ce1d3c3ee802c806b0a2c01a83670e9e01943a8874d0f5202a43a5830d06921a5414386e0806b0a143a78239050a1d3c1548677088210bc46581d709d20c6c21c80350d2a040c3a681d709d20be43a586e70d9a07b4155875083db07b443285c10f861c3422f42a985521d3a11cc6cd055208e2142c6cd09521f74142422b84560192142c6e7098a0a143a584d50c3a171c30c87bd0e8e0ecc02f81290cee09841a4834b0d290f961a483c5855619da1d9c89f0e950a1636681c70e9a09663d480650ea108e60e486768457072c02741f5886e0a120f9c13107c6117431141dd80b2128a087c1d90d2903ce18d832904ad02863ba80a101e61bda050c77501420d8408786a5078a1d4404b808b05ca07ca050c7750f0605941f9855501421d4404b808b05ce077419382b48143028409081f50199043e11c836081e7106c28887890846131426a8619021e03cc3a8410f8846084c0508307024208aa050c3c50d4a1bdc0418213014206fc0ec86dd03c21e2421184c5060225ec30986190ab616a42e881cf10a20564087841b07ca0c1c1d9410f8f12198c3c183610b020964070810e878b0f143c181ab07b2106438c855505ce0c5408543c58426106c28883090f12108c26e864f0c320f942d483b389760a9416f88548713162c138438386460c64417434980ca1d343ef82e709710116022879683d701140f54207808a081a087c045021d0b86022886085b7011438042cf808a1f4a15fc0450a5109f6022858884eb01142cf4273808a151a025c045009509c6022859a84df01142954041808a010212bc007002108fe1f687aa847b020c02f88e884770d44024413782621fa2024c2dd0595011602480450e7609f4022873b00be0d2433940a785c212e204cc4a302920f12023c29106460e0a022c389008a1cdc032873f0a0a0aac42b8672808b1c8c0228099026e08fc395838d057e17842db823b0e3e034c2f4823d0e66011c39b80a70e7e04f42c286ae847f08fc02383ef0e6d08fe023873712a60b6a11ec0470e6e0fc402388030e6d08ee1398271128504de11d871f0792011c39b89530e7e1b8c26581368477011411d83d30e6508ee022823b079e1caa11dc0470e6e1444032825681330e2439b83f309720b9c1d94047808a1c8c1ea898104e616bc06982cf10bd0116022873f008e01261c48736808f141422f4045808a019413a86c90dc623644954045847e08f411d8049008e0114328813101320624399840700ca09cc13a826f07ba13cc26586e28713071c3644301898a104a012c0250a4109f618083e884af095c288827c86c30d8428e42e986c20ba208dc36102350cde1b08336866b0d8419a429386c20a4a03ec38900f90e1e1c3807c870b0e1403e4383870601f21c5c38b00f9046608c807c8227044c03e431b863601f21c0c38100f90c6618c807c86fb0df403e42d585aa01f216ec2dd00f90dde1bb807c86ff0dfc03e437986f201f21bac37500f90dce1b9807c86a70d4c03e435586aa01f21a7c34f00f90d461a8807c85230a4403e4323864601f2194c32900f9107e287807c864f0c9c03e4117822e01f2195c32b00f90dc61b8807c86f70dec03e441b8a2e01f2171c2e300f90c96192807c85cf0b9c03e44178a2a01f2205c50900f90b86170807c87e7144c03e43eb8a1a01f21efc5970c1612c21d9c05f0ce50d2625d827304e209bc17282df05ce1c7c391807d060e0a5c2d9430184ea09c413783c907e20fbc399872b082a0e342ec42db80ca1cfa167c4ab057f09c413a83b4855f258c3a542578ada23b41f5832d063a0abc2138806812b1314460883080fb01f404a41e7831e0d320c2c8df077d042e0f3846c80fb042c33d807d0309025e04582e5037e025c15b41e7890a214203ec257021619ec4cd85ff03ce134403e876104f7)) (q (ReplayFast.packedGroup 6 0x2f6047833e815712bc342866700ca1314084868709ae142c44b868081430f74307889d1149026e224806680ff08942d780d312260b32037c27f070d019e1f083be809703d406e404583860eb201fc16302c2065c1e0403b844a0f2c1c682130766026a019c1fb08621792013c201071200ca012c38d07b6009c2e78024804f0e341ed87fd044a0e341ed81230076009c2da8595038e072c06b403b844a00041c683db0bb6178406987f70b2e180c1cd823300c222bc21281cb051e05c411a4027844a0f6c01383df00c1009e01d83db071a048c0e38225076a063401381ad0306159410281db01d6012a012c3db021d00061ed830d0962180c302860b01a61fdc2e38045040208440b78109007e06940d481c7000200940338241036e08b416a4067871a0f6c013826f0ac609cc2df82cf08220f34091814100760edc22b821a804b0e341ed84b10c06034c013826f0ac60844100860b0b8e18143fb836906da0bfc11682cf035a104409183cc800305bc08483db0962182c2e3800105fe2392000c3db096218340b7806f0396071c01f81a50212011410b82110426080430585c70c0a1fdc29b860301a6156c1c68025076a0edc116836d01d2000420883cd02ce0734361400184fa09c42b0854b02820004091807f01560f32012c3db096205bc037803f034a042402282110402182c2e386030ab60c34012822d06da0d1c0748349038e0fec1fe81d30d85009618683db096218140228201042200fc0d2860d02de071c08482170fee14dc30180d30ab61a440508411079a048c03380bd0049028613e85e3069a07c4361406f83f200fa033c12302da050401280d10ac201bc113827c807f05bc08483db096218342c38045071a180c06980270c16171c18681ff014200fc348803b076e08b4117820306da019c07684f1031d00fe1ed838d0962180c069816f021218342c381ff0142071c02282110402009c30585c70ad6047c1cc81230282158c2b3817304de00fc03381e502f208bc13a83fd076905ce0f186c2823f0f6c1c684b10c06034c0b781090c1a161c0ff80a1038e01141088201004e182c2e386050fee15ac18683cd082205cc13e85610bc6062c08f8175007e0b3c0f580ed03ce0db411683b482df05bc1ed84b10c0a1e9c2118795038e1b0a0dbc1b706dd080e1ed84b10c16171c0f28241071a180c069802705120d6c27884ef04060da2144c3db0962182c2e38603071a0d041b482ef04070bb429141e58a9e0a240dbc2eb06d9063e13981b6830708941da818d004e06b40128565053e012c16080eb81d6217a022c38d07b612c430287f70736108c022810902df071c06ac96f0db502860c78182808b0e341ed84b10c0a1fdc1cd80d5084a1044211839f02de048c30180d3004e182c2e3860d0b0e0c340ff81c70db607942b085e312de01141848173057e16ec0c583b703ce07ac27882890141062e0c5814083cb0f6c25886050fee0e341cd8423038e1b6c06a8425082209f44b7817385fe011206bc1ad046a14e42b240d58846101c1ed84b10c16165c30287f70c1a161c186838d040608043878717073e08cc0b780d505f20d8c22581ff001e079436f40d587b612c430284230e2e101c3cd80450e0e1a3c37d81d90f7101161ed84b10c16171c2a78411071a180c06980270c0a1fdc30685370b0e0c34084836f06d20114101820105f61a441cf818d02de07fc07684f106b501162128411071a0f6c01382d5045a0e7c092817301aa035c178806d00890b561c680270d220ed40c684cf069a0d6c2f1834104f90a6614c830305490b0e16a82b4844f0fec1fc41a7834e071c3534137826e0622107c3e7094506b61da83b9031a05020d3c3950cd21af416181a707920fc41f786bb0d6e019436083c507d625942598287082a00a435881ad0052265435841ad810a1b8434441a78d7a0fcc35f81a70d7a103c03286c1078a142c3e686bb00521ac20d3c6b70d7e0b0c35e855f0d66103c35586350f9a12ec3588307052e089403c8791044e1aec14383d30b660d141e3820d041e069c20383a8834f137443e8613035a034c0d3825b059d0b0e35e83f705861adc23883e9026e01d413d846a85871af423886b107d2103c1fb86bf00521aec16182f2881f1af417384bd07d60bca1fbc6bd07d20fce4a982f2878b1e943ee86b10d6e0f141f482c312a612f435d86bf00520b9a1e2c7dd0d6e0f3c1c687a50d62269c3d4885709721aec35982e70052089414b82870d7e13e41d9c817108d0e5635e806505561b02179c0650d81007600e88a682670bcc351407b843e04cc00f40418a4a01ec020431792020e9a125c3cb071a1054262824a86270b9c1f584b8861b22bc44e8584855b00dc45b41198232044c02642a389f613fc0d082d285370a541c341078352069413740a186ca0db4083831681370a5c11284f880ef213c2e4407187b614c202dc42309b9003e0078894808b10942088044801f02843c380710ea2026c3ba871b0cc6084c1ed82a30c0a1e6c3fb82ad0f12016c0eb81d90d821a94007840708321094208878305360be4184841709c9003e1ed8213073622041d188fd09560e440078077054a14b4181831304e90ab630287a70fee02843c380710ea2026c3ba83db0426169c18a86a5061a108436042a381421e1c04d892b0ee9) (ReplayFast.packedGroup 6 0x15c1ae819d08ca2264281811b02a502fe04582e3041102461908032809f0c7c01940478ee20b143ad4025808e009414e4047882e024418d88ed004a043c02782e3025a011a027c025009d024620b8025001e024412b843701e61392048c025001e105c21481f3045501fe08c82dd0165009605f80250652112a012c0bf089602fc0c9818f02da009420b80bf05f2024446583510e4a00c432983d500fe1e8c47c4025834e0be420b8253031e00c40b68653017e024446580070416070c0c3802509f60b2c2328179023201f41ea807f09220ea447c41a7817e112a0b6c0bf0636112a05fc16d004a105c01880bf10e505b621b8025031e105c0e3882f017f0d3c18d82a3070900960c784170062069c1a8834f06e223b40e9843702da001c392818704160b8c0fa8025017d074e0d383710895069e20b81a706f213ec246844a804b194c01288f8834f063c01881a706360ca40e6c653038e20ba0d3c417034d07063b881b9838e1b4a0d3c2a3070d064612381c10429063e20b8461031e13ea012c2130049063e2148461089610a420b835506e606420bcc31b06521c920b2c313034d054e05c80b1058e255a027c04f001d023e04780328277003c2fa85f30b0e171c0f6411784b2003a075c307054d02ae08b8032815300c40044085810a00ca051c3270065024620581f280f3022c04887110505019e043891a806700cc41486a08077068408c403380ce1a6c018869f095e019435282ab0cce01e401983e908e2254c34a80290d4500ce25780650d4a0aac333803b074201cc06380328077019c34d8079095e019435282ab0cce1a54018869f050e00a4351850510ae00ec34b4079895e019435282ab0626199a033c4af00ca1a941f782ab0cce254c018869f050a157c45c86a3050e1f3434a830700e606ac20e84dd10fa186c1e985b912ea019a023c2b304ee088c1248291008e0d7c1c5403180621ea41f88079097501de2fc80870cd501ce03980a902c901ce257806501d608f403980ab010e17f408f807701d6021c05181cd023e23344158153066902ae0398473095e02a402f83ab0d0a06e408f88cd105605e449f82f5118613ec0d0861080e712bc075823d0276028c054802d039a03ac03984af10ae05bc055413d80be19aa055c307077a16b42e185570d2d02a625786f3034e02a405180ab0c0203ac04181a70a0a142c00480ab039a17f418383a70c3a171c2ab85e4815703ac04380aa81d712bc19880eb027702a41d540eb82760ccc075813c82cb1e7c004413d895e019409e80090f52003a09ec4af0de604fc08f81cd027a1a6c3b983090212225c405413d823e028c07fc3ef01fd04ee07584af00ca028c01687510e8e141405e82ab07de0ccc33b80ff84f6188a075c4af00ca028c0e680ff005a1d44285842b0012063c075869481ff0ccc08f80ff095e01940e6800f0f520024099c0290db503fe02f84af039a069c199813f023e1bcc07f868503c204cc184810906621ea4004824507b221940d185fd0b82170c0b2803701a61fdc1f4814d071a214409d8477076d03fe0d381cd0f5200a400440a3895e019400781d30056028c08f8505037220ac466831d02f2001a051c0ff03a600ac09a8091027a073405182b5057212cc0ca4187800e00aa09ec13d09a207340c380a30f4a02aa0c3c1d5027a07340c382d705ca22e4158802b01220ae410f82ab0cfa03ac34041d580be0754045828283ab017c15a82e5031e199a09ec1d3027a19820e9c1cd0116025c3d282e5023e028c15a407f852e0e34109807e839b069c1f584b905ce02ae02f80aa834f12bc032800e82cb0ab40d3403f82ca00fa0dcc367034d01de03b81a6836f213c0d341b5847e069a0d6c165055d065e1dd81a6831f0cfc0d3413d827a069a0c6c231034d062e13081a682c705940b14183902a069a0c0c165088905fe0bf81a682fb05f40d34179885e069a0bac165088d010e02181a682e705940dc416182ca05820b8c181034d05b621c81a6826b04d40d3415f836a069a09fc1d5034d04161ed82130a5d03d614a807c813b11ec01a406183421132004c15f095e0414155868100121d2c04e87cd07de1022004c4af020a0aac34080f509a20a840b683eb00c20fa423682df0eb20a5c09f8131001209ec03a413f81ea1dbc10984af060e0c5c3794061895e04140b683eb05561a0407a83070336018416f855f0ede084c32788ad1152170c09f88c50f890186257810502da0fac3ac829701ea0c1c38780610ede0fbc0b882a5041a22120b8c0f502da12bc08283eb060e16a430c84d702df13143794061844a0a5c1838213079e0a942d285ab0b5216bc06985950f3a18641668061046621441e1825f05a905b607a84af020a0aac340845f10ae1f7425b84b90eb21dbc1e482e7052e084c1c6830700ff0a9403f85a481eb12bc08282ab0d0201943c08967096e0e8422f88570fba0f243a587590ede0a5c07a8213071a101c03f84e50b4a1ffa0a0c1c3056d04b604582c28247185c15e411f83ae069a087c0ab07fd03d61c6885100fe1732076c81b00c903ae14384150dc103a617a807c81bb0c6c194865281af001c10540a38146069a068c05f0cf902f609681a6815712bc03280a90d0d028e05182f9055602f405582e5076211c4182819b04ce102419b83571241))) (q (q (ReplayFast.packedGroup 6 0x6cc18886f3098a078418080cd002601b40928206820b041403340bf833602fa082c05f021e0014001847d02360c5408240af827e02ba01cc04d007206f405840f5832611d40ce81f680770094016800b05ba00ec03e819706520684169879901e903e61f38135077d0066171808b12660ad405a80b90032002c03f838103a503a60c3889880330c8c00c408d852e108c109824f046d00ee016800b00fa0e1401d81968057023401540d782ca1e1401681d101a306dc27440cf8c0a1fdc3d384208187055c08c406781a21b4c06b81b90ee200c43b781ab00ce059406180e5000a09140f086f281870424018876f0ee60c3c44b840c80cf035c37686d303c2177c02f867d018604bc0df81b70ee61314067800503721dc40188165015222a418381ab050e160443e84d901fa0f241e98449030a019a067c0c300be19f42ef86d301b20b9406740d9825e06fc03380d90569035e03981c0819f071c3b840c38106034205fc2dd03160b42057c083037d028e09a81a2813305840b18199032501e6394800907b21dc201fc1350325004604c822b00ca00440db811f038e01e417c8325065a0c740848257134a1b4c43680010dae0f9c01f407980ca08ac0e580ed0116093415a82e300ca071c36186cf0da62574495401180f225b4008409988fa0192040c05f01d901f600581a280330c64171808b000e050200bc26d004a00c400b848909161004247848d0226053c0aa819f003202dc061811900fa020c05780e9067101f600b8489091e009413684010226053c0cf8031091612340408175016e046400c80c308fa101c17c81bf027e0ce417a807d03aa04d41ea8614810305540188099019e0eb400a86228033005c244848f004a09b42008113029e067c032843f0269005e040801901ae005a04cc0bf024e188a00cc26d010200c400c80d7031e0bd40e64019813200941368081022603e400c80a302be125c02c849b02ea03ec065807d05c6188a051c02504da020407c840705f2045c1e483ed02ea028c00141178032009413680810226053c0ce843e822704c40ba8330813303e4040826d004a0dd404c83ed02ea000c061822b034503e601880b6819f0c641c18653039224fa051c61508f9022604589148103033c051849504aa006413680250062066c05b8037011203e41b882e305ba075419c818f010202c407b809e81f3019c05b4089816e00dc1ba80ab06fa0ce404484350169028e12a826d004a00c405b803701460df41bc837106f60b8c0ea84a3031e0ce402c808101ee02c205bc05f07fd026608980988147019c089838101330dfc0ee401987ce028c04c8499002e0dec1c080188133028c1f381170132126c1bf83790033017c07680cf006e02e400c815481330f9c25181b100b2017c076811903aa01f407c8353016e22e404c41d580be03b4171822a822f0f9c0d1819306e603ec0ee40a387ce09b405180d780ca08ac061c1c70705028e00b811701ae0efa01fc03f01850216171808501460ad2030c05700c1074e0bc81a280c3068c03081968237020c09f8332819304dc25040c78192031a06fc0c9023500ce06f8032827f04fc01941d1865600ca088c1110065036e06d803281b303640194081810200ca046c08d0065045608a8032836f07640194083810600ca0d6c32f0065069e2768360801f140c00741a389f6003a0cbc4ff001d064e27e800e831f1404007418b86aa003a0c3c3eb001d05fe22a800e82f311a4007416f86ae003a0b6c359001d055e22c800e82771194007413788c2003a09ac433001d04b6283800e823b141400740ff835604ea04cc3e7013103ce184855681970fb415440c38852094205ec03110e5000e0398002815b10b420240a583c609aa04dc65d0062196202bc34f001d012e056868280871c4c018870e805b102c0074005800a0a2c3a64005895e08ac061805700621d2c115800f005a0aac05e83ef0cee1f742af842b0e86026c01980050286188a002c7dd0a0a157c05e80a508d6051407f8081008607bc002804a81370a1c05e86e10696101c2e28189032e164c4864057845600b402b842b0fb9015e018874b083a06b4115800f005a0aac33b84c711be0a1c02b85eb090e120c1e9809a80af12bc018874b083a1e9c3ca86f2805b08ac007874700ae0a2c3a680310e9606b4016842b07d60a1c0b7891c81870f940074057851601cc3a64017883e003a009c92509a9002e1a8800e80071b6432e871300ae1dfc07987850016030c09f80330de607840018771002604743a6880b00ae03cc3c280c30de61b6426281e10c26156c0e7815703a218742e3813f0066002c3bf83310e2619740018771002604743a6831500ca003c2fd8195002e066c1d2855702e208ec0d1875b1066032c21d411d843e17ea009c0130e26197402b877f01e61e1400580c3027e00cc37986d903c2000c3b883310bf60ebc01b817f003d004e0de80c28007131420a824b130e21dc18080130c2603042ad82f7000503ce08f80c3836e17ea005c3310e2a1b640c581bf006617ec37981e1098a002c02b877f0cba1c4c079841510ee0f6418086130c32030c060855b0ba2073c0968391023a0e72096c3d900060e8c46982e081e71dc41f1813702fa049a02bc065001e1c5423985fb026a062c0af8037029a05541f3843f00a2) (ReplayFast.packedGroup 6 0x32c000406d836a0002034c1270001019e1f1800080bb11fc000405b8312000202cc075000101561d8800080a71274000402f805e0002028c1390001013e0a18000809b188c00040478e620002022c8b30001010e3d1800080831f74000403f885a000201dc3ad000100e610e8000806b10f4000402b87da0002010c3ef0001007e0988000802f00041f1884502620112008c397000300040328001003e005c008830f00ce12fc038401f8002017c076801f0235005e000822b002e019c0108001097e1e4c032401780560b8c00f800902be022c198830501120ad40d78183029a005c0b8814707cd00ae05480b6803f008400f800104f2019a010c0110001007e0328000803b05bc0cb401381321012000c07d0026019c00e80350012004c00e806700fa000400f842308f9007e033801300fa008400e800108fa0f6c1b54001825a000401d401d804201f40098067003a007c20c802b03fa027c266402b805606ac20c8038803f02a405b80a90f0a1b6404d8043003e00ae00280c70051007e21184cd0c3e14dc309855b061e042437984c5106607840e7882d014a06940d4815b01820104083401d804201f40098067003a007c015811d01fe161201cc3d90e3100ae0718682803f02a4071804a803b008403e80130212019c00e81ab003e001407286d90de60784081401f80fa00740d5806708320084009801f023a117c1e58718803f11cc03c8718803b00240548039003e0014045801d036200ac468819700a6054a015c02b0011007e004803901521c5401f85fb0326065c01b813b02a6014c150801307ea00ec0108047009e0ba40c98197027604dc0b782c7009a194c0588069102206ec00f805c809f02e406f805101ce10fc0a6404781de0ba40b68196807f02a4004803f0057016407b803d0292052c015403f91a200f40fb819d01ce053201ec0f701e202c200ec08b0026002401c80a9007600f421b80bd109a088c0978195003a122421f819d032500f6272803d04ba1e6409b8192807b1394196825d0526032201dc3e7026a00fc0d1879901f601640898265052500ae01c80a9001217ec01b81510162053402a8493032500860158021038e25ba015c02100fa004c01d803d00be06dc015897e807b06dc0338083005206fc04a8004804301f40338021095e00f40f48047011e011c1ed892f0fee1e9c02d842105f2251a023c047000900f601e847d004100f6033801300fa00840278009008e001401e8001117203e2027c013004201f40338035883200ce0d580a08043008405480b700ce004c03e802101521e14036807d01521b6403380130086026c37981e1098a108c3ca86130ab6073c30c85d1001200cc0b3822907ce04d401a803d81060b6406c87be80671b6437981e1098a108c3ca86130ab6073c0ad815d02b218642e8861f0ad6161c18080bb0c3a020c0ff80fd021a04041378033024a05a429280c5059e0c2c140821104c500ce114817b07ce00f401981ad009e194c25284631172051416c80b280db02a4021809b0f0a1b6400286f3060e016c309855b098a07840e7815b08460c0430c85a90426216407581b300da04940b3845b020220ca010c07d0026019c01086f3014607f2010c0210db2004c033809702660012010c07d00ce004c01086f30146071434240a38832028a010c02100fa019c20c80130de6025c3c280a38f2a027e30d85b90b09025e04782e501b20e3a014c09707e90086002807d00261bcc0f0805f00ce06ac20c864b024a00a438b83d90426161414382bb0bea17ac2c387f7025207fc47e82db021a14ec01040958242192a03ec0a300f9024646a813c810f0454088804c80fb01f40e5807301c501f6043847d00f9021e009806700fa0f6c03e81c710360cc40578085924e0e4a01dc1b7007203442738091017a002201cc11d025a1dfa011c0950d8500660e5810e8027008c0e580130cd6071c01140138032004a011c0130072008c0e2810e8047004c011832505c6022c1268402807300e436c40238046004c05b8039830e029a011c01302ca000c1fa80c70109004e02f8013021e00ec00980250012019c01c83d70156106400284d1038e1b3c44f86030c0a16bc011809f01a900e6009805f021e00ec01c406f810e02d201cc013000a017c08781650db2009400480ab0eb6090c26880d70cba06ac0338419005a01e40c8809f0bd600e40d1844902ae05fc240811901ba01ba01cc18b0072030c07a409f84260a5c3cd87f710ba0a6410c810a8073062c07a8157013e00e2055c0130147017c08788d5038e023602f807d8006043a009c05f021e04140028013011a11f2009c005020a004c0b280670f0a002c051800901d201f40cb813b026a02fc0fb40a38016084c211816503560f6405580cd014502ae0ef81ab05ba02ac18a89490c3e161c0bb40ab85ba02ac0b540a391e2129c2644013802611f4009808d80ce011e1ed8213019e12c2009c01302ca1e12009c0670026002405480e9008e0c543ad808d023e22e41e483cf0316015c09a84a500b224d2023c75b052e019c21180ab02d6045c08f82f9070e09fc02380a2823f02341e780a2822f0cec0c5837700b21bcc2628113071a08940914113826a083a009c1650eb6004c36c40cd8892003a009c29702ca19742398067084601e4109808d067a)) (q (ReplayFast.packedGroup 5 0xd2003c0070013007c010800f0021001e00280010de600540d58027036e1e1420e80410c36006c2dc88a4800b0234000c1c7007e00340118043001200640168059038e007400285f90132005c0178007000211240bc84b1009200e430186cf0052024c0194023801a071c26880d500860024307860b0b8e00ea006c01508fa00140e38022800b071c04881c700da002400e8331009a11f400286c28017002c0064003800618fa026c0af001900f601e800c809701bc00640058e820012024c07f001901061d38004807f017c03b403b81e6001201cc119001900de02f8062806b0914002400f801e013c00640338256003a018c453001d00be01b800c8057000c110402981620032012c19b001d00761e8800e80370f4c0074019800608aa002c00500070034045801b00be0034012800301160064121801d0bf5009600680030116071c00f81bf0bf2007602884e300f5000e00c80030aa5006602a800c8007134400c800d0006022c01480c70bf600dc03d80db00e900660078019002a0f4426881c70109006600a8019083a00ca00cc11b00190056007800d001201c400f802b0023070c01d400d81020064006805f0d06061c020400d802200340fe40118032017c008400d801e007400c800d00be012c0d58005083a0a3430d85b90685003602f8015001a1a1200ac01900231a0c0408014801b003c00c805f00961a0c1e98287003a06ac150841d114a1b842f485eb0bda023c06987a70b26258426e82f905fa1aa433c8225107611bc12d800d0021007600c808c80370b8c03c4017801e0954030400b80160122007c01b095e003c0328015823a0102007c01b095e003c22f8065030d003e00d807307d200c400b800f08be069c25d88df003e016c1df802f009a05fc01c8180801f006c0188017001201cc1f484af00ca00140fe81ab060e107414384dd0c3618742dc85c709060d9400f805d08920cec017804d002a003c0aa879902e5006e00e801b004a007c02d8053006a00fc03e802d00ba070c003831b00ae065c3cc82d30535016601a8238803701f400e801700ce007c02d805d007609a405b81c3003601a402c807f0139009e02f8242803b020c05b807d002e009c0338043003e016c02e8053006a00fc0e1800700d601a402c82e902e6137c3cc801c810701f402e80b700ce007c01d805b002e070c035803700d20ba40418059018e05f2041c03b04d2020c04381bf016211ec16483be80bb055c02e407d802e08aa02dc01f00b501760a2805c805700ac0044001815a000203dc893000101e61048000804f063400040118022009a03ac07b000101ae035800080e3) (q (ReplayFast.packedGroup 2 0x640058027001a031c0168059003e139406e8047000600ac017804b00260dc40cb8179007a07da005c00700320094005400d80120004002800d000e00540d586d9004e06dc379878503c2131400d841d0b0223c4180887f0062038401b400d8012000432e40078012000400280150356001c36c86f303c2) (ReplayFast.packedGroup 1 0x2800900020064003800d002a11cc01380c7005a000c00b8044800700240008005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488054 : (runProg 6 (evenMask 217) (s2488054,get4 s2488054 0) p2488054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h30 h32 h36 h44 h58 h59 h64 h84 h89 h90 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s2488054 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3854⟩,⟨Z477,(R u36 Z2022 36),Z2882,Z3956⟩,⟨(R u32 Z768 32),Z2335,(R Z3262 u123 123),Z4088⟩,⟨Z1125,Z2477,Z3615,Z4163⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1760 u100 100),Z2770,Z3880⟩,⟨Z546,Z2117,Z2909,Z3977⟩,⟨Z864,Z2365,Z3319,Z4115⟩,⟨(R u71 Z1175 71),(R Z2566 u58 58),Z3677,(R u71 Z1175 71)⟩⟩,⟨⟨Z264,(R u37 Z1885 37),Z2799,Z3914⟩,⟨Z605,(R (R Z2194 u44 44) u59 59),(R u57 Z3110 57),Z4016⟩,⟨(R Z938 u20 20),Z2386,Z3385,Z4131⟩,⟨(R u28 Z1349 28),(R (R Z2642 u113 113) u123 123),Z3758,(R u28 Z1349 28)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1913 37),Z2834,Z3936⟩,⟨(R u7 Z707 7),Z2261,Z3200,(R Z4052 u93 93)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z2435,Z3500,Z4147⟩,⟨(R u32 Z1554 32),Z2675,Z3791,(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u101 (R u65 Z1692 65) 101),Z2754,Z3861⟩,⟨Z481,(R u36 Z2029 36),Z2886,Z3961⟩,⟨(R u32 Z774 32),Z2342,Z3293,Z4092⟩,⟨(R u7 Z1145 7),Z2486,Z3620,Z4167⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1813 u100 100),Z2781,Z3884⟩,⟨(R u28 Z560 28),(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57),(R Z4001 u93 93)⟩,⟨(R u90 (R u84 Z901 84) 90),Z2369,Z3324,Z4119⟩,⟨(R u32 Z1196 32),(R (R Z2588 u113 113) u122 122),Z3710,(R u32 Z1196 32)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1891 101),Z2806,Z3923⟩,⟨Z652,Z2205,(R u57 Z3117 57),(R Z4039 u91 91)⟩,⟨(R u84 Z1002 84),Z2394,Z3397,Z4135⟩,⟨(R u28 Z1404 28),Z2647,Z3763,(R u28 Z1404 28)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1937 101),Z2847,Z3941⟩,⟨(R u7 Z720 7),(R Z2270 u100 100),(R (R Z3207 u122 122) u125 125),(R Z4057 u93 93)⟩,⟨Z1082,(R (R Z2458 u44 44) u64 64),Z3525,Z4151⟩,⟨(R u32 Z1562 32),(R u84 Z2682 84),Z3826,(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u36 Z1724 36),Z2760,Z3868⟩,⟨(R u90 Z486 90),Z2051,Z2891,Z3967⟩,⟨Z785,Z2346,Z3301,Z4096⟩,⟨(R u71 Z1161 71),(R u57 Z2497 57),Z3653,(R u71 Z1161 71)⟩⟩,⟨⟨Z141,(R u36 Z1830 36),Z2790,Z3896⟩,⟨(R Z593 u92 92),Z2156,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4008⟩,⟨(R u90 (R u84 Z905 84) 90),Z2374,Z3331,Z4123⟩,⟨(R u84 Z1215 84),(R Z2593 u122 122),Z3718,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1898 101),Z2811,Z3927⟩,⟨(R Z673 u30 30),(R Z2221 u123 123),Z3158,(R Z4043 u91 91)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2414,Z3425,Z4139⟩,⟨(R (R Z1470 u25 25) u30 30),Z2652,Z3778,(R (R Z1470 u25 25) u30 30)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u7 Z1971 7) 37),Z2858,Z3947⟩,⟨(R u71 Z739 71),(R u37 Z2291 37),Z3231,(R Z4061 u93 93)⟩,⟨Z1092,Z2462,Z3575,Z4155⟩,⟨Z1569,(R u84 Z2691 84),Z3830,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1729,Z2766,Z3876⟩,⟨Z515,(R u57 Z2070 57),Z2900,Z3973⟩,⟨Z802,Z2356,(R Z3312 u96 96),Z4100⟩,⟨(R u71 Z1169 71),Z2560,Z3663,(R u71 Z1169 71)⟩⟩,⟨⟨(R u84 Z184 84),(R (R u36 Z1844 36) u44 44),Z2794,(R Z3905 u91 91)⟩,⟨(R Z598 u92 92),(R (R Z2168 u105 105) u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4012⟩,⟨(R u90 Z910 90),Z2380,Z3357,Z4127⟩,⟨(R Z1232 u96 96),(R Z2618 u59 59),Z3733,(R Z1232 u96 96)⟩⟩,⟨⟨(R u71 Z331 71),Z1905,Z2824,Z3931⟩,⟨Z694,Z2253,(R (R Z3182 u30 30) u64 64),(R Z4047 u91 91)⟩,⟨Z1025,Z2427,Z3449,Z4143⟩,⟨(R u90 Z1545 90),(R u36 Z2659 36),Z3784,(R u90 Z1545 90)⟩⟩,⟨⟨Z453,(R u101 (R u71 Z1997 71) 101),Z2866,Z3952⟩,⟨(R u71 Z749 71),Z2329,(R (R Z3236 u59 59) u64 64),Z4084⟩,⟨(R Z1100 u30 30),Z2472,Z3591,Z4159⟩,⟨(R u32 (R u28 Z1611 28) 32),(R u37 Z2712 37),Z3835,(R u32 (R u28 Z1611 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3858⟩,⟨(R u90 Z478 90),(R u36 Z2023 36),(R Z2883 u64 64),Z3957⟩,⟨Z771,Z2336,(R (R Z3263 u123 123) u125 125),Z4089⟩,⟨(R u7 Z1132 7),Z2482,Z3617,Z4164⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1761 u100 100),Z2771,Z3881⟩,⟨Z548,Z2126,Z2910,Z3978⟩,⟨Z871,Z2366,Z3321,Z4116⟩,⟨Z1182,(R Z2567 u58 58),Z3696,Z1182⟩⟩,⟨⟨Z290,(R u37 (R Z1888 u5 5) 37),Z2802,Z3920⟩,⟨Z609,(R (R Z2195 u44 44) u59 59),(R u57 Z3111 57),(R (R Z4034 u91 91) u93 93)⟩,⟨(R Z940 u20 20),Z2388,Z3386,Z4132⟩,⟨(R (R Z1367 u25 25) u59 59),(R (R Z2644 u113 113) u123 123),Z3759,(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z343 7),Z1931,Z2837,Z3937⟩,⟨(R u7 Z713 7),Z2262,Z3204,(R Z4054 u93 93)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2450,Z3501,Z4148⟩,⟨(R u32 Z1556 32),(R u84 Z2677 84),Z3820,(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1698 65) 101),Z2755,Z3863⟩,⟨(R u90 Z482 90),(R u36 Z2030 36),Z2887,(R Z3963 u91 91)⟩,⟨(R u32 Z777 32),Z2343,Z3295,Z4093⟩,⟨(R u7 Z1146 7),Z2487,Z3635,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1814 u100 100),Z2783,Z3885⟩,⟨(R u28 Z563 28),(R Z2142 u58 58),(R u57 Z2926 57),Z4003⟩,⟨(R u84 Z902 84),Z2371,Z3325,Z4120⟩,⟨(R u32 Z1197 32),(R (R Z2589 u113 113) u122 122),Z3712,(R u32 Z1197 32)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1892 101),Z2807,Z3924⟩,⟨Z653,(R (R Z2217 u105 105) u123 123),(R u57 Z3118 57),(R Z4040 u91 91)⟩,⟨(R u84 Z1008 84),Z2401,Z3415,Z4136⟩,⟨(R u32 (R u28 Z1413 28) 32),Z2648,Z3764,(R u32 (R u28 Z1413 28) 32)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1938 101),Z2850,(R Z3943 u91 91)⟩,⟨(R u7 Z723 7),(R u37 Z2278 37),(R (R Z3209 u122 122) u125 125),(R Z4058 u93 93)⟩,⟨Z1083,(R Z2459 u64 64),Z3534,Z4152⟩,⟨(R u32 Z1563 32),Z2684,Z3827,(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1726 36),Z2762,Z3873⟩,⟨Z493,(R Z2059 u100 100),Z2892,Z3970⟩,⟨Z791,Z2347,Z3302,Z4097⟩,⟨(R u71 Z1163 71),(R u57 Z2499 57),Z3654,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z162 u20 20),(R (R u36 Z1839 36) u44 44),Z2791,Z3898⟩,⟨(R Z595 u92 92),(R (R Z2164 u105 105) u122 122),Z3095,Z4009⟩,⟨(R u84 Z906 84),Z2375,Z3333,Z4124⟩,⟨(R u84 Z1220 84),Z2594,Z3719,(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1899 101),Z2813,Z3928⟩,⟨(R Z675 u30 30),(R (R Z2222 u105 105) u123 123),(R (R Z3179 u58 58) u64 64),(R Z4044 u91 91)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2415,Z3443,Z4140⟩,⟨(R Z1471 u30 30),(R u36 Z2653 36),Z3780,(R Z1471 u30 30)⟩⟩,⟨⟨Z440,(R u37 (R u7 Z1973 7) 37),Z2859,Z3949⟩,⟨(R u71 Z740 71),Z2299,(R (R Z3232 u59 59) u64 64),(R Z4062 u93 93)⟩,⟨Z1095,Z2463,Z3578,Z4156⟩,⟨Z1571,Z2700,Z3831,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1737,Z2767,Z3877⟩,⟨Z526,(R u57 Z2074 57),Z2901,Z3974⟩,⟨(R Z808 u96 96),Z2358,(R Z3313 u96 96),Z4101⟩,⟨(R u71 Z1171 71),(R Z2562 u58 58),Z3665,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z189 u100 100),(R u37 Z1873 37),Z2795,(R Z3906 u91 91)⟩,⟨Z599,Z2170,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4013⟩,⟨Z917,Z2382,Z3359,Z4128⟩,⟨(R u90 (R u89 Z1319 89) 90),(R Z2619 u59 59),Z3746,(R u90 (R u89 Z1319 89) 90)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z1906 37),Z2829,Z3932⟩,⟨Z698,Z2255,(R (R Z3183 u30 30) u58 58),(R Z4048 u91 91)⟩,⟨Z1028,Z2430,Z3458,Z4144⟩,⟨Z1546,(R u36 Z2661 36),Z3786,Z1546⟩⟩,⟨⟨Z458,(R u101 (R u71 Z1999 71) 101),Z2869,Z3953⟩,⟨(R u71 Z751 71),Z2330,(R (R Z3258 u123 123) u125 125),Z4085⟩,⟨(R Z1102 u30 30),Z2473,Z3596,Z4160⟩,⟨(R u32 (R u28 Z1612 28) 32),(R u37 Z2714 37),Z3837,(R u32 (R u28 Z1612 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1677 1) 37),(R (R Z2748 u113 113) u125 125),Z3859⟩,⟨Z479,Z2025,(R Z2884 u64 64),Z3958⟩,⟨(R u32 Z772 32),Z2340,Z3291,Z4090⟩,⟨(R u7 Z1139 7),Z2484,Z3618,Z4165⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u36 Z1773 36),Z2772,Z3882⟩,⟨(R u28 Z549 28),(R (R Z2138 u44 44) u58 58),Z2911,Z3979⟩,⟨Z883,Z2367,Z3322,Z4117⟩,⟨(R u32 Z1184 32),Z2579,Z3707,(R u32 Z1184 32)⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1889 101),Z2803,Z3921⟩,⟨Z618,Z2201,(R u57 Z3112 57),(R Z4036 u91 91)⟩,⟨(R u84 Z950 84),Z2389,Z3388,Z4133⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z2645 u123 123),Z3760,(R u32 (R u28 Z1400 28) 32)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1934 101),Z2841,Z3938⟩,⟨(R u7 Z714 7),Z2265,(R (R Z3205 u122 122) u125 125),(R Z4055 u93 93)⟩,⟨Z1076,(R (R Z2456 u44 44) u64 64),Z3505,Z4149⟩,⟨(R u32 Z1557 32),Z2678,Z3823,(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1712,Z2757,Z3864⟩,⟨(R u90 Z483 90),Z2031,Z2888,(R Z3964 u93 93)⟩,⟨(R u32 Z778 32),Z2344,Z3296,Z4094⟩,⟨(R u7 Z1148 7),(R u57 Z2490 57),Z3651,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u36 Z1819 36),Z2784,Z3886⟩,⟨Z577,(R (R Z2143 u44 44) u58 58),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z4004⟩,⟨(R u84 Z903 84),Z2372,Z3327,Z4121⟩,⟨(R u32 Z1202 32),(R (R Z2591 u113 113) u122 122),Z3713,(R u32 Z1202 32)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1895 101),Z2808,Z3925⟩,⟨Z659,(R (R Z2219 u105 105) u123 123),(R u57 Z3123 57),(R Z4041 u91 91)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2408,Z3417,Z4137⟩,⟨(R (R Z1468 u25 25) u30 30),Z2649,Z3775,(R (R Z1468 u25 25) u30 30)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1939 101),Z2855,(R Z3944 u93 93)⟩,⟨(R u7 Z725 7),(R u37 Z2281 37),Z3211,(R Z4059 u93 93)⟩,⟨Z1088,(R (R Z2460 u44 44) u64 64),Z3550,Z4153⟩,⟨Z1566,(R u84 Z2686 84),Z3828,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1727 36),Z2764,Z3874⟩,⟨Z509,(R Z2060 u100 100),Z2896,Z3971⟩,⟨Z795,Z2348,Z3304,Z4098⟩,⟨(R u71 Z1165 71),(R u57 Z2503 57),Z3656,(R u71 Z1165 71)⟩⟩,⟨⟨(R u84 Z179 84),(R (R u36 Z1842 36) u44 44),Z2792,Z3901⟩,⟨(R Z596 u92 92),(R (R Z2166 u105 105) u122 122),(R (R Z3099 u122 122) u123 123),Z4010⟩,⟨(R u90 Z907 90),Z2377,Z3337,Z4125⟩,⟨(R u84 Z1221 84),(R Z2615 u59 59),Z3721,(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1901 101),Z2815,Z3929⟩,⟨(R Z676 u30 30),Z2250,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4045 u91 91)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2418,Z3445,Z4141⟩,⟨(R u90 Z1543 90),(R u36 Z2655 36),Z3782,(R u90 Z1543 90)⟩⟩,⟨⟨Z444,(R u37 (R u7 Z1974 7) 37),Z2862,Z3950⟩,⟨(R u71 Z742 71),(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64),(R Z4063 u93 93)⟩,⟨(R Z1097 u30 30),Z2465,Z3579,Z4157⟩,⟨Z1572,(R u37 Z2703 37),Z3832,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1757,Z2768,Z3878⟩,⟨(R (R Z540 u73 73) u91 91),(R u57 Z2076 57),Z2906,Z3975⟩,⟨(R u1 Z817 1),Z2361,(R Z3314 u96 96),Z4102⟩,⟨(R u71 Z1172 71),(R Z2563 u58 58),Z3666,(R u71 Z1172 71)⟩⟩,⟨⟨Z247,(R u37 Z1879 37),Z2796,(R Z3907 u93 93)⟩,⟨Z600,(R (R Z2191 u44 44) u59 59),(R (R Z3104 u92 92) u122 122),Z4014⟩,⟨Z932,Z2383,Z3382,Z4129⟩,⟨(R u90 (R u89 Z1320 89) 90),Z2630,Z3756,(R u90 (R u89 Z1320 89) 90)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1907 37),Z2830,Z3933⟩,⟨Z699,Z2256,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4049 u91 91)⟩,⟨Z1032,Z2432,Z3469,Z4145⟩,⟨(R (R Z1550 u93 93) u96 96),(R u36 Z2664 36),Z3787,(R (R Z1550 u93 93) u96 96)⟩⟩,⟨⟨(R Z461 u26 26),(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64),Z3954⟩,⟨Z758,Z2332,(R (R Z3259 u123 123) u125 125),Z4086⟩,⟨Z1117,Z2474,Z3613,Z4161⟩,⟨(R u32 (R u28 Z1623 28) 32),(R u37 Z2716 37),Z3839,(R u32 (R u28 Z1623 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1678 1) 37),Z2753,Z3860⟩,⟨(R u90 Z480 90),(R u36 Z2028 36),(R Z2885 u64 64),Z3959⟩,⟨Z773,Z2341,Z3292,Z4091⟩,⟨(R u7 Z1141 7),Z2485,Z3619,Z4166⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1791,Z2780,Z3883⟩,⟨(R u28 Z558 28),(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57),(R Z4000 u91 91)⟩,⟨(R (R Z885 u20 20) u26 26),Z2368,Z3323,Z4118⟩,⟨(R u32 Z1191 32),Z2580,Z3708,(R u32 Z1191 32)⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1890 101),Z2804,Z3922⟩,⟨(R Z621 u5 5),Z2203,(R u57 Z3116 57),(R Z4037 u91 91)⟩,⟨(R (R Z969 u81 81) u91 91),Z2392,Z3390,Z4134⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z2646 u113 113) u123 123),Z3762,(R u32 (R u28 Z1401 28) 32)⟩⟩,⟨⟨Z360,(R u101 Z1936 101),Z2843,Z3939⟩,⟨(R u7 Z716 7),Z2268,(R (R Z3206 u122 122) u125 125),(R Z4056 u93 93)⟩,⟨Z1077,(R Z2457 u44 44),Z3506,Z4150⟩,⟨(R u32 Z1560 32),(R u84 Z2680 84),Z3824,(R u32 Z1560 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u36 Z1723 36),Z2758,Z3866⟩,⟨(R u90 Z485 90),Z2035,Z2889,Z3966⟩,⟨Z780,Z2345,Z3298,Z4095⟩,⟨(R u7 Z1149 7),(R u57 Z2493 57),Z3652,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u36 Z1822 36),Z2788,Z3895⟩,⟨Z587,Z2154,Z3052,Z4006⟩,⟨(R u90 (R u84 Z904 84) 90),Z2373,Z3328,Z4122⟩,⟨(R Z1205 u20 20),(R (R Z2592 u113 113) u122 122),Z3716,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1896 101),Z2810,Z3926⟩,⟨Z665,(R (R Z2220 u105 105) u123 123),(R u57 Z3124 57),(R Z4042 u91 91)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2411,Z3424,Z4138⟩,⟨(R (R Z1469 u25 25) u30 30),(R u36 Z2650 36),Z3776,(R (R Z1469 u25 25) u30 30)⟩⟩,⟨⟨(R u1 Z396 1),(R u37 (R u7 Z1962 7) 37),Z2856,Z3946⟩,⟨(R u71 Z736 71),(R u37 Z2284 37),Z3226,(R Z4060 u93 93)⟩,⟨Z1089,(R (R Z2461 u44 44) u64 64),Z3574,Z4154⟩,⟨Z1568,(R u84 Z2688 84),Z3829,Z1568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u36 Z1728 36),Z2765,Z3875⟩,⟨Z512,(R u57 Z2067 57),Z2898,Z3972⟩,⟨Z797,Z2354,Z3307,Z4099⟩,⟨(R u71 Z1167 71),Z2541,Z3658,(R u71 Z1167 71)⟩⟩,⟨⟨(R u84 Z181 84),(R (R u36 Z1843 36) u44 44),Z2793,Z3902⟩,⟨(R Z597 u92 92),(R (R Z2167 u105 105) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4011⟩,⟨(R u90 Z908 90),Z2379,Z3339,Z4126⟩,⟨(R u84 Z1227 84),(R Z2616 u59 59),Z3722,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R Z1904 u69 69) 101),Z2817,Z3930⟩,⟨(R Z678 u30 30),Z2252,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4046 u91 91)⟩,⟨Z1023,Z2420,Z3446,Z4142⟩,⟨(R u90 Z1544 90),Z2658,Z3783,(R u90 Z1544 90)⟩⟩,⟨⟨Z447,(R u101 (R u71 Z1988 71) 101),Z2863,Z3951⟩,⟨(R u71 Z748 71),(R (R Z2325 u105 105) u125 125),(R (R Z3234 u59 59) u64 64),(R Z4064 u93 93)⟩,⟨(R Z1098 u30 30),Z2466,Z3589,Z4158⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R u37 Z2710 37),Z3833,(R (R (R Z1600 u91 91) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨Z87,Z1758,Z2769,Z3879⟩,⟨(R (R Z545 u73 73) u91 91),(R u57 Z2080 57),Z2907,Z3976⟩,⟨(R u1 Z823 1),Z2362,(R Z3315 u96 96),Z4114⟩,⟨(R u71 Z1174 71),(R Z2565 u58 58),Z3670,(R u71 Z1174 71)⟩⟩,⟨⟨Z261,(R u37 Z1880 37),Z2797,(R Z3908 u93 93)⟩,⟨Z602,(R (R Z2193 u44 44) u59 59),(R u57 Z3106 57),Z4015⟩,⟨Z935,Z2385,Z3384,Z4130⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R Z2641 u113 113) u123 123),Z3757,(R (R (R u90 Z1340 90) u92 92) u122 122)⟩⟩,⟨⟨Z334,(R u37 Z1908 37),Z2833,Z3934⟩,⟨Z700,Z2259,Z3199,(R Z4051 u93 93)⟩,⟨(R Z1046 u5 5),Z2434,Z3495,Z4146⟩,⟨Z1553,Z2674,Z3789,Z1553⟩⟩,⟨⟨(R Z464 u26 26),Z2011,(R Z2881 u64 64),Z3955⟩,⟨(R u32 Z761 32),Z2333,(R (R Z3260 u123 123) u125 125),Z4087⟩,⟨Z1122,Z2476,Z3614,Z4162⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u37 Z2719 37),Z3840,(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488054 ok2488054)
