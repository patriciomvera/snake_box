import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2401419 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116558702215196) (lf 286739) (lf 286739)) (lf 8781505959783715651750) (lf 16711950553) (lf 17181909208)) (node (node (lf 29139004465157) (lf 139650460008506) (lf 29139004465157) (lf 29139004465157)) (lf 105015911276699) (lf 140202699612375) (lf 17249050849)) (node (node (lf 10805829787) (lf 131956831289446) (lf 10805829787) (lf 10805829787)) (lf 12027664488512300269574) (lf 61029942616135) (lf 3211591)) (node (lf 125906229436549) (lf 14027432081) (lf 9298240007368015970476) (lf 3424627))) (node (node (node (lf 882795696851353733) (lf 117659287601196) (lf 882795696851353733) (lf 882795696851353733)) (lf 16174686353) (lf 53332555817045) (lf 16980599003)) (node (node (lf 47832447049751) (lf 16644595832) (lf 47832447049751) (lf 47832447049751)) (lf 12819325111) (lf 1585320401457250336) (lf 3449251)) (node (lf 10805829789) (lf 876623) (lf 66528037642341) (lf 3391829)) (node (lf 11812520100) (lf 981902380739748034) (lf 140203907735727) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 837769598330101922) (lf 139103053766869) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 16643981391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17248542881) (lf 6913040483) (lf 3178785)) (node (lf 11208532131) (lf 6241755205) (lf 15772442795) (lf 3408225)) (node (lf 1053944579064422562) (lf 990910679573217476) (lf 13577312605488510992464) (lf 12214255623))) (node (node (node (lf 927837191354318982) (lf 131953610063926) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 9298154428528259072156) (lf 1153061709118554302)) (node (node (lf 121506572181645) (lf 126458199326806) (lf 121506572181645) (lf 121506572181645)) (lf 1613893) (lf 55531981545509) (lf 3473717)) (node (lf 10773348923200854310916) (lf 647239) (lf 139104127639781) (lf 3359083)) (node (lf 1433647) (lf 999917328870719638) (lf 1007715) (lf 15435874311)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 1369121227842879504) (lf 1794139) (lf 17181909208)) (node (node (lf 12147990677) (lf 14228676692) (lf 12147990677) (lf 12147990677)) (lf 1126004372998078618) (lf 8265145767599913156766) (lf 17248952545)) (node (node (lf 10671579287) (lf 136355548954736) (lf 10671579287) (lf 10671579287)) (lf 14027382981) (lf 13208364209916567371814) (lf 3162443)) (node (lf 56628540203047) (lf 16174948497) (lf 62129856929895) (lf 3408249))) (node (node (node (lf 581639) (lf 136350985551916) (lf 581639) (lf 581639)) (lf 3959857203) (lf 53332555767885) (lf 17114816699)) (node (node (lf 963870386419851398) (lf 14227767375) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819292335) (lf 123709890961617) (lf 3383707)) (node (lf 10805813393) (lf 1794253) (lf 7315742819) (lf 3539285)) (node (lf 1441956) (lf 1531274456545771588) (lf 9372026984762366017742) (lf 3383707))) (node (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 3557072917) (lf 139103322218709) (lf 139105000063196)) (node (node (lf 120409073885339) (lf 17046683727) (lf 120409073885339) (lf 120409073885339)) (lf 17181425824) (lf 6913024035) (lf 3309861)) (node (lf 12013854883) (lf 100344827939109294114897932) (lf 59930565189677) (lf 3309923)) (node (lf 11068532859376786292748) (lf 990910679573102740) (lf 13577312604388730732592) (lf 1597447))) (node (node (node (lf 5436219409) (lf 12482797626) (lf 5436219409) (lf 5436219409)) (lf 105015642742935) (lf 69825498701915) (lf 141304359002361)) (node (node (lf 990879889489084556) (lf 139652339056726) (lf 990879889489084556) (lf 990879889489084556)) (lf 11953868503918561476612) (lf 13134550210374361710628) (lf 3522871)) (node (lf 99517413499043) (lf 1695943) (lf 132507057823949) (lf 3211631)) (node (lf 4228243495) (lf 14564384981) (lf 811059) (lf 16643981319)))) (node (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 16174686383) (lf 14832853203) (lf 8389615675)) (node (node (lf 14295670933) (lf 15033983072) (lf 14295670933) (lf 14295670933)) (lf 1564735) (lf 53332690051153) (lf 3195139)) (node (node (lf 14966579351) (lf 139654620758136) (lf 14966579351) (lf 14966579351)) (lf 118761216065732) (lf 130857387704518) (lf 3293515)) (node (lf 15503515811) (lf 5839167571) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 1155085) (lf 102266661453876) (lf 1155085) (lf 1155085)) (lf 3691405331) (lf 68725987057693) (lf 2072701)) (node (node (lf 14496743572) (lf 15033172047) (lf 14496743572) (lf 14496743572)) (lf 17114325151) (lf 141302345474209) (lf 3244303)) (node (lf 1319057) (lf 1794243) (lf 7181459499) (lf 3490135)) (node (lf 58827831877675) (lf 1531274456545656852) (lf 1974385) (lf 3506559))) (node (node (node (lf 9961593105864873607174) (lf 13087719478) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 99517749035156) (lf 139103322218653) (lf 69826438225983)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 565315) (lf 15369789603) (lf 3375405)) (node (lf 1351717) (lf 14027432077) (lf 68727060930605) (lf 3457381)) (node (lf 130304007577771) (lf 1540278906820018198) (lf 141303419347121) (lf 1105999))) (node (node (node (lf 14027071633) (lf 116560715481146) (lf 14027071633) (lf 14027071633)) (lf 104465886920854) (lf 69825498701855) (lf 17249067257)) (node (node (lf 2214846487) (lf 136354475212896) (lf 2214846487) (lf 2214846487)) (lf 15369674949) (lf 129757741859012) (lf 3440955)) (node (lf 11611185285) (lf 62128917192781) (lf 132507057627309) (lf 3342703)) (node (lf 12819243183) (lf 1777879) (lf 2056403) (lf 17046757502)))) (node (node (node (node (lf 13221601413) (lf 13087637548) (lf 13221601413) (lf 13221601413)) (lf 11879686289) (lf 14967070875) (lf 8255266875)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 69823216705583) (lf 1585320401457348688) (lf 3293443)) (node (lf 53328528793629) (lf 14497218756) (lf 1071983720075411622) (lf 3211601)) (node (lf 127005875298467) (lf 102157552558725185994768402) (lf 132507192090855) (lf 3375485))) (node (node (node (lf 95117487743109) (lf 13893009460) (lf 95117487743109) (lf 95117487743109)) (lf 12148170915) (lf 68725718491165) (lf 1711436586065690716)) (node (node (lf 32437673631771) (lf 15435874383) (lf 32437673631771) (lf 32437673631771)) (lf 140200551833775) (lf 9445746397716005126304) (lf 3195163)) (node (lf 1335331) (lf 1679437) (lf 16846266603) (lf 3277151)) (node (lf 102815948431523) (lf 121510330785941) (lf 62129856716849) (lf 11543085063))) (node (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (lf 4228309043) (lf 9298167940976811344076) (lf 1720444884026638398)) (node (node (lf 10478164980977407000588) (lf 138552693194836) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1614019) (lf 8634112179769926238370) (lf 3326257)) (node (lf 29140078338053) (lf 15906611405) (lf 110016382146554406048989228) (lf 3424615)) (node (lf 1062946280693907620) (lf 999917878962176198) (lf 1085498367919390896) (lf 15033171975))) (node (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 11585104751532957909034) (lf 123710025195679) (lf 141304224751841)) (node (node (lf 6375596059) (lf 131956697071716) (lf 6375596059) (lf 6375596059)) (lf 117111747289221) (lf 129757741613220) (lf 3178821)) (node (lf 15369281669) (lf 12396644407632502292496) (lf 139104127393965) (lf 3457393)) (node (lf 16040452267) (lf 15101272277) (lf 1728691) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 1843417) (lf 2097401)) (node (node (lf 46732801187861) (lf 1695811) (lf 46732801187861) (lf 46732801187861)) (lf 105015911211163) (lf 122610245099679) (lf 141303956250849)) (node (node (lf 10805829783) (lf 136354877866086) (lf 10805829783) (lf 10805829783)) (lf 12027736546106338197510) (lf 61029808365639) (lf 3227975)) (node (lf 8412526040113556504708) (lf 132506252353741) (lf 9298226494919463764140) (lf 3506547))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (lf 16174686353) (lf 68725987057755) (lf 16980598971)) (node (node (lf 12282224791) (lf 16912449603) (lf 12282224791) (lf 12282224791)) (lf 12819325103) (lf 1585320401323032608) (lf 3482023)) (node (lf 1319071) (lf 12175328519692063703106) (lf 1621361843598311524) (lf 3424597)) (node (lf 11812520100) (lf 1744981) (lf 140203773485287) (lf 3506557))) (node (node (node (lf 918820095555379332) (lf 126455917625396) (lf 918820095555379332) (lf 918820095555379332)) (lf 1482805) (lf 121510733455517) (lf 1153060609606910172)) (node (node (lf 10404369013426501148690) (lf 16644694136) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 17248428193) (lf 7181475939) (lf 3211553)) (node (lf 11476967587) (lf 7315497029) (lf 1941613) (lf 3440993)) (node (lf 1417261) (lf 990910679573217428) (lf 13577312605488510992432) (lf 12214919222))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 11437260579116744491030) (lf 9298167940976408625308) (lf 1153061709118423230)) (node (node (lf 720662262378037388) (lf 131955757547606) (lf 720662262378037388) (lf 720662262378037388)) (lf 55531042086981) (lf 57731139018789) (lf 3506485)) (node (lf 11611185315) (lf 778319) (lf 130307900350637) (lf 3441003)) (node (lf 3288719403) (lf 123709622509781) (lf 1007699) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 11879702701) (lf 6376087579) (lf 2056315)) (node (node (lf 14295474325) (lf 14362001475) (lf 14295474325) (lf 14295474325)) (lf 1126004372998013082) (lf 9371954918371161129118) (lf 9482770506747171700960)) (node (node (lf 12819095707) (lf 138554572243056) (lf 12819095707) (lf 12819095707)) (lf 14564253893) (lf 13208337187768711561254) (lf 3195211)) (node (lf 10847144907794593103878) (lf 132506252353681) (lf 69826572574827) (lf 3424633))) (node (node (node (lf 1237127) (lf 138550008840236) (lf 1237127) (lf 1237127)) (lf 3557187619) (lf 68725987057749) (lf 16846250171)) (node (node (lf 14563860629) (lf 14228774996) (lf 14563860629) (lf 14563860629)) (lf 12819292319) (lf 141302345474265) (lf 3178765)) (node (lf 1319069) (lf 1925325) (lf 7315742763) (lf 3359063)) (node (lf 1400875) (lf 1531274456545771540) (lf 8855513644349823500462) (lf 3408255))) (node (node (node (lf 647185) (lf 139650057355316) (lf 647185) (lf 647185)) (lf 1387137825643986964) (lf 123709890928797) (lf 140754468831452)) (node (node (lf 120409073901723) (lf 17047347326) (lf 120409073901723) (lf 120409073901723)) (lf 140750240481440) (lf 106993846205060452603936802) (lf 3309863)) (node (lf 15235080355) (lf 14027432133) (lf 68727060930661) (lf 3375461)) (node (lf 11068532857727317475340) (lf 1761367) (lf 141303419363565) (lf 1105987))) (node (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (lf 104465887019174) (lf 53332690034719) (lf 141304359002353)) (node (node (lf 990878240020267148) (lf 125359358771296) (lf 990878240020267148) (lf 990878240020267148)) (lf 11953940561512599404548) (lf 13134568224772871192612) (lf 3178809)) (node (lf 125905692565667) (lf 1827023) (lf 132507057823917) (lf 3260783)) (node (lf 7449600047) (lf 15101272279) (lf 679987) (lf 16644104312)))) (node (node (node (node (lf 4630814725) (lf 98967589650476) (lf 4630814725) (lf 4630814725)) (lf 1450157) (lf 16846135515) (lf 8523833451)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 34638576148527) (lf 53332690051105) (lf 3227907)) (node (node (lf 14966841503) (lf 139654889193596) (lf 14966841503) (lf 14966841503)) (lf 13960265924) (lf 130857387704486) (lf 3342667)) (node (lf 12282355879) (lf 6107603027) (lf 69826438324327) (lf 3539321))) (node (node (node (lf 24740957888517) (lf 12080144436) (lf 24740957888517) (lf 24740957888517)) (lf 3959840803) (lf 68725718556749) (lf 1711436586065690716)) (node (node (lf 14496825494) (lf 15034081376) (lf 14496825494) (lf 14496825494)) (lf 105015911309487) (lf 9445746397716005191888) (lf 3260687)) (node (lf 15100813457) (lf 1925315) (lf 109412288176133265261609002) (lf 3539287)) (node (lf 10994736874783114616866) (lf 121510599237843) (lf 62129856946281) (lf 3539327))) (node (node (node (lf 1187975) (lf 12214460470) (lf 1187975) (lf 1187975)) (lf 99517749035156) (lf 139103053717709) (lf 1720444884832075870)) (node (node (lf 18143888236565) (lf 126458065109076) (lf 18143888236565) (lf 18143888236565)) (lf 581699) (lf 15772475619) (lf 3391789)) (node (lf 29140078338083) (lf 14832738501) (lf 62129722466349) (lf 3539301)) (node (lf 130303739125925) (lf 1540282755446259734) (lf 132507057660081) (lf 1695879))) (node (node (node (lf 936845490254913676) (lf 117660227125306) (lf 936845490254913676) (lf 936845490254913676)) (lf 8120623157) (lf 105784551419033653416149022) (lf 141304358904033)) (node (node (lf 4228128799) (lf 138553498501216) (lf 4228128799) (lf 4228128799)) (lf 14295801989) (lf 129757741858980) (lf 3522875)) (node (lf 15369347237) (lf 53331750395921) (lf 139104127590605) (lf 3375473)) (node (lf 16040468655) (lf 16711885015) (lf 2056371) (lf 98966515908636)))) (node (node (node (node (lf 11074183301) (lf 11543371820) (lf 11074183301) (lf 11074183301)) (lf 16174686381) (lf 14698569883) (lf 8255135803)) (node (node (lf 954862087519248516) (lf 16107044931) (lf 954862087519248516) (lf 954862087519248516)) (lf 69823216705567) (lf 12986944728738600452128) (lf 3326211)) (node (lf 53328528777233) (lf 647245) (lf 62129454243941) (lf 3244369)) (node (lf 8486322024707295297670) (lf 14430150867) (lf 140203907735787) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 123709890978005) (lf 208915598770268)) (node (node (lf 32437539397651) (lf 15436734566) (lf 32437539397651) (lf 32437539397651)) (lf 140200551833759) (lf 9445746397715736690848) (lf 3244315)) (node (lf 2885984291) (lf 5436448837) (lf 15906726059) (lf 3318163)) (node (lf 129205167038635) (lf 121510599237829) (lf 62129722695761) (lf 11543830572))) (node (node (node (lf 1433735) (lf 123157516910646) (lf 1433735) (lf 1433735)) (lf 3691405335) (lf 8265136760400524181660) (lf 141304358985919)) (node (node (lf 10478164982626875768844) (lf 139652204838996) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1630403) (lf 1876069) (lf 3375413)) (node (lf 55528894341157) (lf 14832738445) (lf 132507057873125) (lf 3457383)) (node (lf 1062946280693907596) (lf 999917878962176150) (lf 9445818464107209818288) (lf 15033491552))) (node (node (node (lf 29139004465171) (lf 131953878499386) (lf 29139004465171) (lf 29139004465171)) (lf 11585104751532957909018) (lf 140202833862871) (lf 17249050873)) (node (node (lf 4228112407) (lf 136354743648356) (lf 4228112407) (lf 4228112407)) (lf 125908377182341) (lf 1892455) (lf 3195205)) (node (lf 99517413499013) (lf 12396716465226540220432) (lf 9298240007368016167116) (lf 3482023)) (node (lf 12819226791) (lf 16711885013) (lf 137454121795762) (lf 13087506460))))) (node (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 62125695688749) (lf 16711950553) (lf 17181909208)) (node (node (lf 46732801122309) (lf 1597519) (lf 46732801122309) (lf 46732801122309)) (lf 855786745484361882) (lf 140202699612319) (lf 17249018097)) (node (node (lf 12819112095) (lf 138553901154406) (lf 12819112095) (lf 12819112095)) (lf 15503909063) (lf 56631493189671) (lf 3293511)) (node (lf 1368103) (lf 16175079633) (lf 9298240007367613317292) (lf 3252619))) (node (node (node (lf 188423) (lf 126455380754476) (lf 188423) (lf 188423)) (lf 1466419) (lf 53332555816989) (lf 17114816747)) (node (node (lf 14429708439) (lf 16913031292) (lf 14429708439) (lf 14429708439)) (lf 12819325087) (lf 123710025212121) (lf 3514795)) (node (lf 15100813471) (lf 1695949) (lf 1925227) (lf 3473749)) (node (lf 1360036) (lf 46734814781461) (lf 140203773485231) (lf 3539325))) (node (node (node (lf 918828891648401540) (lf 131953475846196) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187605) (lf 139103053766813) (lf 140754468946156)) (node (node (lf 102815008792731) (lf 16912449615) (lf 102815008792731) (lf 102815008792731)) (lf 12752126112) (lf 6778806307) (lf 3522851)) (node (lf 12013838499) (lf 5167947789) (lf 62129722712165) (lf 3490145)) (node (lf 26941055131685) (lf 972894631594852500) (lf 13577312605488510795824) (lf 12482723847))) (node (node (node (lf 3288604689) (lf 138550679928886) (lf 3288604689) (lf 3288604689)) (lf 105015642841255) (lf 1826911) (lf 1153061708313116862)) (node (node (lf 8117288054694580748428) (lf 136353804124246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 46734412128261) (lf 13134568226422340206660) (lf 3522869)) (node (lf 12148056227) (lf 909391) (lf 139104127639725) (lf 3457387)) (node (lf 4228259887) (lf 14564384981) (lf 1007667) (lf 16107044871)))) (node (node (node (node (lf 1597603) (lf 136349911810076) (lf 1597603) (lf 1597603)) (lf 1450159) (lf 104576584825608357357961242) (lf 8523849851)) (node (node (lf 12147925125) (lf 14362894422) (lf 12147925125) (lf 12147925125)) (lf 1126002723126591642) (lf 9371950412022486253726) (lf 3162371)) (node (node (lf 14966579355) (lf 139654083887216) (lf 14966579355) (lf 14966579355)) (lf 14564335815) (lf 13208364209366475784230) (lf 3244363)) (node (lf 11745419427) (lf 8855446076609906966672) (lf 69826572574823) (lf 3449251))) (node (node (node (lf 1368199) (lf 139649520484396) (lf 1368199) (lf 1368199)) (lf 3557187603) (lf 53332555767837) (lf 16846119099)) (node (node (lf 14563942551) (lf 14362001487) (lf 14563942551) (lf 14563942551)) (lf 17114325175) (lf 141302345474257) (lf 3162383)) (node (lf 10805813393) (lf 1794255) (lf 7449960547) (lf 3408215)) (node (lf 32438747504683) (lf 1531270608053633044) (lf 9372026984762365821102) (lf 3441023))) (node (node (node (lf 647199) (lf 102266795671606) (lf 647199) (lf 647199)) (lf 12148162724) (lf 139103322218701) (lf 2089087)) (node (node (lf 119857371906203) (lf 117661971955796) (lf 119857371906203) (lf 119857371906203)) (lf 17181311136) (lf 15504023779) (lf 3195179)) (node (lf 15235113123) (lf 14832771277) (lf 62129722662989) (lf 3391845)) (node (lf 11068532859376786243596) (lf 1540282755446358086) (lf 132507192107185) (lf 1597575))) (node (node (node (lf 14026940557) (lf 12482895930) (lf 14026940557) (lf 14026940557)) (lf 104465887019158) (lf 69825498701911) (lf 17249067261)) (node (node (lf 990879889489035404) (lf 126458870415456) (lf 990879889489035404) (lf 990879889489035404)) (lf 14295867589) (lf 13134568226422339960868) (lf 3359035)) (node (lf 125906229436579) (lf 1958095) (lf 139104396091597) (lf 3285391)) (node (lf 11879702699) (lf 15101272279) (lf 1666398938913718322) (lf 16912449543)))) (node (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (lf 11879686289) (lf 14832853147) (lf 8523833435)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 34638576148511) (lf 53332689952801) (lf 3252619)) (node (lf 8191210140627843104918) (lf 14497136836) (lf 127008761233574) (lf 3490125)) (node (lf 15503581351) (lf 5704933395) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 9887797112474236461060) (lf 13087703092) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12282405043) (lf 51132995575837) (lf 208915598884972)) (node (node (lf 14496825492) (lf 15301640271) (lf 14496825492) (lf 14496825492)) (lf 140200551866551) (lf 8302034753247350751392) (lf 3293455)) (node (lf 1843361) (lf 1925339) (lf 16040960235) (lf 3359067)) (node (lf 102816082665643) (lf 119311307530437) (lf 62129856946257) (lf 10469212167))) (node (node (node (lf 1302673) (lf 13893025846) (lf 1302673) (lf 1302673)) (lf 12148048020) (lf 139103053717661) (lf 1720444884832075838)) (node (node (lf 18143888187405) (lf 131955623329876) (lf 18143888187405) (lf 18143888187405)) (lf 680003) (lf 15504007331) (lf 3522861)) (node (lf 55528357404707) (lf 15906480325) (lf 68726792429613) (lf 3359079)) (node (lf 130303739125901) (lf 122610110881943) (lf 1153054011731837136) (lf 14228185172))) (node (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 20938407988) (lf 123710025195735) (lf 17249067249)) (node (node (lf 6375612447) (lf 139653010145376) (lf 6375612447) (lf 6375612447)) (lf 15369543813) (lf 125909249589412) (lf 3350935)) (node (lf 12148056197) (lf 62127843418129) (lf 139104127590573) (lf 3408241)) (node (lf 11745452199) (lf 15101272277) (lf 1859795) (lf 100066027552796)))) (node (node (node (node (lf 13221666949) (lf 13892943916) (lf 13221666949) (lf 13221666949)) (lf 1450129) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (lf 69823216672815) (lf 1585320401457348640) (lf 3350935)) (node (lf 1297054836638056464) (lf 745549) (lf 66527500755045) (lf 3277139)) (node (lf 11879637157) (lf 14698586323) (lf 140203907735783) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (lf 12282388643) (lf 139103322218715) (lf 141304224768237)) (node (node (lf 50031738724379) (lf 16107044943) (lf 50031738724379) (lf 50031738724379)) (lf 9371806279240076607646) (lf 9445746396616225063072) (lf 3326235)) (node (lf 6644080675) (lf 6241787981) (lf 16846282987) (lf 3342687)) (node (lf 102816082649251) (lf 121510599237781) (lf 62129722499121) (lf 12080021511))) (node (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 4228309031) (lf 9298167940976811344028) (lf 141304358887615)) (node (node (lf 121506572230805) (lf 123159664394326) (lf 121506572230805) (lf 121506572230805)) (lf 1728707) (lf 57731139264581) (lf 3391797)) (node (lf 55528357404677) (lf 15906480269) (lf 139104396091627) (lf 3506535)) (node (lf 1062944631225090188) (lf 972895731106496662) (lf 1153054011731607728) (lf 15301640199))) (node (node (node (lf 46731190509587) (lf 136351925076026) (lf 46731190509587) (lf 46731190509587)) (lf 11585104751532957843482) (lf 123710025162911) (lf 141304224686305)) (node (node (lf 6375596055) (lf 138553766936676) (lf 6375596055) (lf 6375596055)) (lf 8412670172895966150788) (lf 61029942616163) (lf 3227973)) (node (lf 125906229502117) (lf 15101206733) (lf 9298240007368016167084) (lf 3359091)) (node (lf 16040452263) (lf 1777877) (lf 2039929) (lf 10469629980))))) (node (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 62125695672337) (lf 2040025) (lf 2040024)) (node (node (lf 10537312389) (lf 1695939) (lf 10537312389) (lf 10537312389)) (lf 1126004372998078634) (lf 140202699579551) (lf 17249018081)) (node (node (lf 14966595743) (lf 139653412798566) (lf 14966595743) (lf 14966595743)) (lf 8486466157489704943750) (lf 13208364209916567371846) (lf 3342663)) (node (lf 56628540137507) (lf 15101206673) (lf 1957999) (lf 3375481))) (node (node (node (lf 319495) (lf 131952938975276) (lf 319495) (lf 319495)) (lf 3691421747) (lf 68725718605909) (lf 17114816731)) (node (node (lf 14429905047) (lf 17047249022) (lf 14429905047) (lf 14429905047)) (lf 17114325179) (lf 123710025212113) (lf 3547567)) (node (lf 15100813471) (lf 1679555) (lf 7449976939) (lf 3490133)) (node (lf 1441958) (lf 51132995510293) (lf 140203773452463) (lf 3359103))) (node (node (node (lf 918828892453707908) (lf 136351522422836) (lf 918828892453707908) (lf 918828892453707908)) (lf 29140480991253) (lf 123709890928845) (lf 140754468946140)) (node (node (lf 120407194837147) (lf 16913129596) (lf 120407194837147) (lf 120407194837147)) (lf 17181425840) (lf 7181492323) (lf 3178789)) (node (lf 11476983971) (lf 7315628109) (lf 62129722712109) (lf 3514795)) (node (lf 11068532859376786292772) (lf 990909030104334484) (lf 13577312605488242360368) (lf 12483354682))) (node (node (node (lf 5436088337) (lf 139650191573046) (lf 5436088337) (lf 5436088337)) (lf 105015642841239) (lf 53332690034775) (lf 1148555359906676926)) (node (node (lf 990879889489084564) (lf 138552827412566) (lf 990879889489084564) (lf 990879889489084564)) (lf 55531042021381) (lf 13134568226422340206628) (lf 3359031)) (node (lf 15369281699) (lf 1712335) (lf 139104396091621) (lf 3309933)) (node (lf 7449468971) (lf 136903762043093) (lf 811091) (lf 16107233392)))) (node (node (node (node (lf 106663500628100) (lf 138548935098396) (lf 106663500628100) (lf 106663500628100)) (lf 16174686383) (lf 14967087323) (lf 8389615707)) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (lf 9224227823600260169882) (lf 1843297) (lf 3187075)) (node (node (lf 12819095703) (lf 138555109113976) (lf 12819095703) (lf 12819095703)) (lf 118761216065732) (lf 131407143297191) (lf 3260747)) (node (lf 12282290339) (lf 1728595) (lf 62129856897071) (lf 3473785))) (node (node (node (lf 1630343) (lf 100067638165556) (lf 1630343) (lf 1630343)) (lf 3959873587) (lf 53332555702301) (lf 9372081034554964132026)) (node (node (lf 10738647188) (lf 14362992726) (lf 10738647188) (lf 10738647188)) (lf 17114325167) (lf 123709890896033) (lf 3211535)) (node (lf 15100813469) (lf 1925327) (lf 7449960491) (lf 3424599)) (node (lf 32438613270563) (lf 12544200348022960848916) (lf 9372022478413690945710) (lf 3473791))) (node (node (node (lf 647215) (lf 12214362166) (lf 647215) (lf 647215)) (lf 12148162708) (lf 123709890863261) (lf 69827243663423)) (node (node (lf 119859250970779) (lf 123159530176596) (lf 119859250970779) (lf 119859250970779)) (lf 1597507) (lf 15772459235) (lf 3309867)) (node (lf 8338730055520019054755) (lf 15906513101) (lf 62129722662957) (lf 3424613)) (node (lf 97318390292645) (lf 1540282755446358038) (lf 141303419347153) (lf 1695751))) (node (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 100617260679318) (lf 53332690001951) (lf 141304358969585)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (lf 15369609413) (lf 130307497435301) (lf 3391803)) (node (lf 12148121765) (lf 1712209) (lf 139104396091565) (lf 3309935)) (node (lf 11879702695) (lf 16711885015) (lf 2056419) (lf 16912539772)))) (node (node (node (node (lf 11074117765) (lf 102266124582956) (lf 11074117765) (lf 11074117765)) (lf 16174686381) (lf 14967070931) (lf 8523833403)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 69823216705591) (lf 53332555735073) (lf 3285391)) (node (lf 1318945) (lf 14497218758) (lf 130857387475110) (lf 3178833)) (node (lf 15503646887) (lf 6107619411) (lf 110620845065368920025317422) (lf 3219847))) (node (node (node (lf 86321394720901) (lf 12080242740) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 68725718556701) (lf 208915598884956)) (node (node (lf 1269787) (lf 15302516836) (lf 1269787) (lf 1269787)) (lf 140200551866543) (lf 9445746397716005191840) (lf 3326223)) (node (lf 15100813457) (lf 1053962173398220994) (lf 15906726115) (lf 3211615)) (node (lf 129204361732267) (lf 121510330785989) (lf 62129856913489) (lf 10470088732))) (node (node (node (lf 1433745) (lf 116560447045686) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 139103053652125) (lf 1720444884831944766)) (node (node (lf 10478164982626875818004) (lf 136353669906516) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 811075) (lf 15772442787) (lf 3178801)) (node (lf 55528894275619) (lf 13758931085) (lf 59930162339885) (lf 3408231)) (node (lf 792728653582860428) (lf 122609976533143) (lf 1153054011731837104) (lf 14362402902))) (node (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 140202833862875) (lf 17249067233)) (node (node (lf 2080595991) (lf 126459138850916) (lf 2080595991) (lf 2080595991)) (lf 125908377247941) (lf 1062975421309026468) (lf 3547567)) (node (lf 15369412773) (lf 62128917192721) (lf 130307497500845) (lf 3441009)) (node (lf 12819226795) (lf 136904298930389) (lf 1859763) (lf 102265050841116)))) (node (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (lf 1974449) (lf 1810525) (lf 16980599019)) (node (node (lf 47832446984211) (lf 16643981379) (lf 47832446984211) (lf 47832446984211)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3416479)) (node (lf 1297089471455674384) (lf 745551) (lf 66528037642343) (lf 3375445)) (node (lf 11812520100) (lf 14698602707) (lf 132507192058031) (lf 3441021))) (node (node (node (lf 95118293049477) (lf 123157382692916) (lf 95118293049477) (lf 95118293049477)) (lf 12550824099) (lf 123709890977949) (lf 141304224768221)) (node (node (lf 10404224882845128286226) (lf 16107823216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 17248542897) (lf 1859683) (lf 3522845)) (node (lf 87650737709102135901454371) (lf 7315529805) (lf 16040943787) (lf 3375457)) (node (lf 1053937981860438178) (lf 121510330671253) (lf 62129454063665) (lf 12080701492))) (node (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 4228309015) (lf 9298167940976811278492) (lf 1153061709118554334)) (node (node (lf 121506840682645) (lf 125358687682646) (lf 121506840682645) (lf 121506840682645)) (lf 1859779) (lf 57731139264549) (lf 3424565)) (node (lf 55528894275589) (lf 663631) (lf 132507057873069) (lf 3178857)) (node (lf 1062946280693858444) (lf 999917878962077846) (lf 1153054011597390000) (lf 15301927012))) (node (node (node (lf 46732801122323) (lf 138550948364346) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124557991190806554) (lf 140202833862815) (lf 17249050865)) (node (node (lf 6375858207) (lf 139653278580836) (lf 6375858207) (lf 6375858207)) (lf 1630279) (lf 57731273482311) (lf 3162439)) (node (lf 125905692565637) (lf 16174948557) (lf 8855504637150434525356) (lf 3391859)) (node (lf 16040583343) (lf 16711885013) (lf 25233924200) (lf 13892812828))))))
set_option maxRecDepth 524288 in
private def p2401419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8e30e8623110208a41c88ae30bfd2bae2f78ae989ee2b9e0b38ae582f2003a571c2e10c1617bc3c387890d521a7c3be86dd0bda092c0a884e109ee23fa49ec61d114e232c52e861f0be224f226fc6230c3a220411488a71196297430585ef0e3e1c8439386a90d3e1a943be87890dc617b42ff824b09be054447f857309e51c3e0c7826a8d2f0c8c34b870e95c301040ef41c183ea051c0e04adf8212033a56ec2f509e92b6e2668ab693a713344e94a598c220a5c52c86348e9b1d343cd8ad989ce178431a4ad7850e0a1431681090199296e52d864506a62972355c6850c0500d61b88377064600d438487950d552b0e2208ac295ab1ea43954ad384760a841444ad1826208741654acf8a42152c566c5ff126a18d2565c17903492b260838ac780de0182562c17f02d6003a561c39d078d2b062668a1a957f05e417d84f4957b11d41cf83d8957705e427a4ab98d1204d425e496f92de1bb255bc16709e5156e2ad8ab5899e13c2559c08f07892ac61798314927b24f45584a338c3a28ca558c2ed07812abe111821100c12ab61c4806095570e2c25d4aa980de07cc030468f8d1e1c241914aa78b1a11b432c4aa58982139a551c3770b912a863068634953f08a412589530c692a763c6879e94b7192c323855d0ada296a54dc391079d2a662608508952f185c13c4a958bca195a549c79f15231e343914a71842629c2540c1b515012a3e10682c5151b07ec0d34a8b85e213c2544c58d0b812a1e2f78648933719b44cd4a8589a213ca541c70b06452a06159828694ff19a43234a7d936e1f6a53dc235049d29e6114824a94ef09cc42c4a758c4618a43454a73847a003a538c163033d29be35486ed04f529b60dc828c94d711541cd83c2940b0a8c5024a6988da195a533c10114930a2414681051491082e105806094cb0ad41364a6388da1aa43d3865694c3089c1254a5f8802181a52ec61f14b7188419b4a598cae295e4c5879894ab0abc158806094a704ac05949a3834e05040d4475593461d52528c2a104d9293e0c7826e949b064c030420f841e069a525c4070c1125b64b6824a949307dc0304a4782ce0692522c4cd09e1290e2ba84f2948305a41264a3f899a13d251ec5f10c9128ee0b78217035128e62e386a18eee1a843c585fe946f0d541a98642946b065c0d24a338b3a1982518c61d0c8528be4e18315062e0bbc1c64a2d846a09ba147c629051d28ae18283dc945318342aa8634944f10dc512c6110c6d288e2f18636943328641a54a218ef61e8250fc21302de06a250ec2cd020a0b1a50dc2f109e9286618b831505da0e3250bc4c10a3a13a2351c6a30ea1285615686609427003c508c2d905b60c52507c27310ad2836139885a94170b3416282ad0d1528260eb81d906ba010a503c7270bfe1a943c84a05854a0182501c193055209c2500c92d001d27fe3a387a293fb130427489fb8e9a27e634f87890bfd07c60f889f7820a01824fac18f047a09ba4f9c20d13e3064c0d346a384961a8c37049c386ce0da418b46bf880e270a353c6a70d7d27be499874c93db083403049eb8eea27a63ce874c93cf06a40d38141030527960b2824c93c708e4126434b862e0c541a582fc93c31a843a149df89a2003a4eec3910759276e2b5821b070a1a242ef49d9880e181a4ebc305062d275621b863893a70c1428a49d18f2e1ae24e7c5e7075926564ca8720939b084c10f88269397084c0b7819e939310b41d849c792761e224e2c23704992226444800e938719ec30449c1880e0ff446b49bf8bea0f024dec7d5115601823a7c78d0e9d21ae43587c7001d26ee04889b982ee09524dbc403136b04d405949b3843e069a4d8c40707e223924d7c177034926b610f85dc9357194c4d4c98b0e7d269e08680cc934b0f9c30249a38f521dca4d0c58f0b12267e02883230d5e1e5c385445f866a117a4cec4550c8d266e30e86448e8b1d1c3a2499987fe181a4cbc79b132b1e743a0499387360f724c8c94d0ee9263e4c587728eb31e343ac498d85f60f1a374c6a70dd1262e3d487a6925724ac12649898f1a1eb24c3c78d0f1526162668512930714244a28786930311b4354872b079d25fe0a2800e92fb1154324497b879e25e63d689778f1a1cba4bac6a70dc925ce1cd83d892e317b431b877d12df1ea43cc496d92a21b8a4b5c151035125a63be85ec92cf048c0304965872210dc1d54963843e048c1654961812e094a35bc09104a91a76028869d0d6d257e091813100c12576218849c92b7051c0cd4959824e04dc0304957843e06824aac2e10759254e36f879e92a31a94393494f83be076c0a181c0929b1e743cd494b87fe18124a4c17704a1251e1c584b8928b1ea43aa46e78f521b9a4a1c0db01ae00cc05d80b91283000c02886910f2e1aba34ac0030d271a54349493f8ef61d4249ec44108a60cda49dc79d0e4124e600183230d261e1438646df8d421b7a34dc0030d3a1a6a49bc6110c6924d63cd89338f3a1e22498c7890f3a1b7236bc6ad0f2a1b5a497c28303b524b611e826c925705940ba800e9253065c0d34927828606fc492c333001d248e2228457066d06260c4858f0a1124861b8842f0945247e21284670939247642f851f10c1246e476851f11dd246617883c0922f245c47b851f11f1245e290851d1201245642e852110c1) (q (ReplayFast.packedGroup 6 0x18c4227845d168a2cec29e88e9072217fc1d583a9165a09cc03c808504920b8448d891d068a219a48ec60d08da194c2db8498868b0b440688197034e080c0e68345164a11b446587f111fe04ac4f9821d159602bc087806092371f6c47584cd15d123a620f86310746113c0f9845d0a7a2d1448d88e9115e1f5c53b860d0256065c4f98acf034e069446f821d02f225fc5a18061021e09ba48dc3f1060a12bc22c8411081e0f6229ec53d0256154431d879b0f3a1e242ff82730a3e2474470863f814e18fa29ec5510c761e7c3c687230f361e743c487990f521cac1c885ff0756246c28f8079120e04ac23680af013a0f3a227c41f0aa218ec3cf878d0e460e8c09a84030a7a113c1c883ab00f202d2227c41f0aa218ec09a84031386275c3d286f70dca090c05a80b3089e026c00e8319095a0e1c55ec2c9059a043c4f6444f880604d405a8079111a113c21f80dd010e0cdc007827310b2063c58b887314f205440d2453d8806270c491853c93af00ac4db4923936e029c13988508a7b107c2a8863b0f361e743ba87990f521e9c0f98273136e029c09a84030aa2219c306853d0caa248c2e185c5123a0dbc4eb453d8b0e163442f8305157a12be1a9831489530aac1548060894b0b6416d830e83e707cc25486770949129e10e89ec894b04d41568ad10596087c10684af094e12945ac44af8cca198c1b685f30a7a09ac0cb85aa85770ae415d8060895307cc33b81f316aa12a42578b5f16ae2d8c02a8b2896c70d9c52a82c896bf12bc5af8b61843a0b325afc4af06ce0b3410689b7005602940304b5583e604d45aa821d041a100c5ac4b5d95aa1e1a5adc2730f852d6625d836b08fe01845abc02b01652d5609a82cc969f09cc42a41f383e618c41d18b4f0cea2d4e10f82cc96a30db41b385dc969f04ac22e49f9854e0b2a48ac51f0bfd07ce31883a303862cec5a2841f13f2054448a8b4f055a13e4170835308b20cd41968627081e199c0f985510c761e7c3c6872304920ec20f9c7e7159616ac0f981fd03412d3e48a815109f20b84139824910c20ec45a0c55113ff1c9c4ff863a95cf18dc2f183a8922b05445a0863b167a2b9c139891495cf28d448b49f9883e2b9c4fc82ad168218ec3cc879b0f521e7439587890bfe245c5a585210fbe22dc0cb827113e6069c0518b4d843a01825a5c19704d609c42fb809d014e145447182ff16930e441e84b418aaa154447c49f984e6218448a885d0aa21d364fc874c95cf107c139863107462d145a487c310c2154431d879b0f3a1e245a584cd15ce2d025a5c91d0bfd2d2631883a308ba04ac0e18b3b168a0ab45a18b410bee1344136802b001e2d1e17a84f8968718c41d18b4508ba2d0c136826b005605045724b45864e0cc422c4b43968600ac0bc8a72968709c40168a73010e02ba5a0c6310746070c59d84f2967f18ec59ec9f90f352cee1ac8581066a1162231c4cd0a211176231832908b92b2e0cb826b159629ca59cc7c700c12a7654e8636966f14fc0df4b3582c606e40eb47198442069a384c6fb0df21e5c3ca87190e120dec191806708461272599c39708ce0f32598c60d0cad04a601d812901d92cbe3ca868d00051bf63c286fc965b14842ff4b2b822e128a594c0a901652c9e3c5878d0eed2c9654d8499093a03c41bb82eb0d87047437d87970d8527862ce85108e5f27843974b2384260b1a590c9450f312c7e1ad8042963b184458dc4310c6d1c4e38983228cf308dc12946018cf2180258cc5430c9129ae1f28a6a93ef09bc13681fb13ed2c065808b08962f18ac5694b1584a217e41e24b138a9618ea588c12b016a2c3e4d18087001d2c363a884e69617131c2648938961310ac1d54abd860a2af428884d3066d2c1e2f183aa960b0e44581c3ab16031c9c3a387a30c6d2bfe31c8a9307550fbe1f78606944326442e4420b8432082a36bc2090dae01423a8ca210ea12bf62a5863495f71abc0284af9843e24a257bc4c10a0d2bd6048824e927b187401e88db07fa24f2579c097049d2bc62b984de95c315e4570492b832e09aa01ec03d0be6187445387f112552bae2ff89ef15492b7e0bb824c8e1b1c341914a5d8be609324e7c391075100f630e803d0d7e24421eec0a707b91b4e4e784e88937119424d469f87e6181201ec61d109600f434f88e88d5317bc27946a5814e09b234fc61d11961fc42f9827310ce029c501826d05560184098863f87e202ca26fc2ef09e100f630e83910d4a00f4408808309be1a041d5842d11e900f6352863f0c46187445388cb14ba1fc431085f30d3e09cc4338087001e063c135826f0256043c1548adf00c200f4074469f8d4a18fc31e86230c3a220445388cb14ba19fc11487f1114e182c486812b01da039c0188357008202dc575882d11fe056c290854f0bfe1e1c3c486a90d3e1bb4369827b039a248e148820305891a9630e88a71196297430f86a500f2020c40889230256192c1ae80ec8d4b18743118881114e232c52e82290d4a15b42b98579121a23fc416852115df056c571c24b0dbb27e436e46a58c3a229c4658a5d15c623fc3528521121a0dfc576c21f0bbd2b8e30e88a707221fc457582e109be0eb2352c61d0c462204114827310ce0e443058ae3075a1c7c39386a90d4a1df437185ed049613040a8815b120e20b40cb8213033d) (ReplayFast.packedGroup 6 0xb2a366c0cf04e60b1415082a70fea219c21b80830d8f183431b82458f4a1e7c37b878d0dca1c8c12286b392d6092a348c3050a21173e182831488171acc02843458cea27e20f8c6290ccd04ee21386cc82531a4400140cf8386000413982c50522033c1b583670f9e220c42a8345027622cc070c4030969033e16282cd0c6203840f884a905520aac01d812901d2021c0678329066a0cc44a7800f0d8e00ec15685ce83e318c407082c5052209cc0e187c1109e213409d885b10a2100c588413b8c2208a42158a250f321e6c3d2879f0f521e7437b878d0dda1e24372872304f609e405b813b00f2039a070c2c504e60a845028851007604a420580e1010e07c2366c43306451b1e344857b158a075c0a38a708d7716343c589890ca9173e2fe86310d16173c03946b98b0e1422357c6f70de50cce3d486ec83e301cc59a8173059a173c1a7800f066615ea037c06f03e11a4e3cd893312291a362f484e68a5f029c057413b885629e458483b10bfe04ec1ca84e30026000c0b0868d0f2a1b1a255c7a912d111760dc8286881700ec09481db010e2c3a161c62b050d0a2e00186930d750a0e19185970e161e5c3b441f393161e1a070c0e90506075a000c3a30c6207cc14580e10f762074000845d05861cac20584ab09630874106806108c3028c059440b83e60a2c07082c308161182256c78b0c1a2a72205c81d0f76087425442c3800218c41d1845d103a1eec16184ad096212ac20584a90589102e03980b506b6005402342c3874618c439582cc800314bc35782c3083e0344000881d0f76206410e820d0816018404380a314011abe20f80d100020e8c31889da8a5f107c068800108c30e8c318872b0591102e10e820d00c2028c0574001903a1eec40d87b905220ab415084a9105a205c031860d045228943cc87a90dda1e9c54b827b0caa2cc429781e701f2102c02886af0f2e1ae436680c1000206ca070c28b01c2084c2304b5b8be6198a209c413081e198a393c35906b6076a230c63107461cac1628243074618c43958b5908c21c9c2544b598056001404d80ae8e4f18c41d1845d04861c9a5abc68905992c960b8819e81c30a2c592821301c10f7e05383de967321bc59c40e1825e0b14097841f05220b3425684ab068a08a43088a250f321ea4376827b04f202dc0d58b5701c202d25abc61101c6076c0eb80790a86054454f4345854221bc3e3834509512d5659e8632964b084c1458b25005a069a592c6310746276c31883a316aa2c942fe82ad055212a4096803b059a1a2c039834d0b9e116419a894e96ab0a844ed45db869a0d642ed4b0f8372003a108c62b0a6a19820a5c21113f105260a581490bf52ba60668288926b24d431c42118c520a9c1088675155e03141428289047e2cdc33046c18d82014208ec051023a1b0635687950d810a2e0f9828b15d218c41d184030e56090c13989d710a2084c05a8b0f1652026a587c213161d2d361b5836709752d1649a863688c30c9419684608e4f100c395838700e600ec01c809b01690a2e0f98ae9042607cc393863107460a2c4edc72b05891ace3b686b28517084c1458b5b0c620e8c3958b250bfa295434582cc851718c41d1845d0e562d140298219007601cc1a68459082a2c3c0714285851617cc142472787461c9c4ed4b4b88da2cc25a1c2e106de0bfc1894b3b882610541444b25864a0cb422c4a5390ea2204236887293b718c45a2821f034e06a44d1802d15d205c4007472793b62ba2252c4a50e4d276e344821b14a6276c5928b2982e206a2592c3850bbe0d641d18b2507d60bf4594831285fb0b6417e4b298bba0b6c01783070a1e069a592c4a505fa0c62574c27310292b962ce85dc959703442304a5384362d42526c60d0c6d26de2f383a509d1113e3c5878d0f3e18ea1a2c03b00e507ce0f9844f068926061708079075d25fe05383da92470e441d542458bd609141d5491d86da0da428b48e984da09ac0518a4c889f113c20f878b0f1a1e7c31b863b0c1a155445387f111fe087c4d188e892370a4416348e995ca06a2393c5dd0bbe0d6429a8336889f0e8c22785ff04e618c4395872708ba2d1410f81a7134606a40168b1107e2216449488e10a3a2b9446f472788061a241c284bb06d6103c10f82cb0bba177c08983590a6a12344918336889f113c2ff47098c1a11b432984990a5a0cec38482ea889f0e44139863107461cac20f844f136e02bc22e807901ba0eac39387470f4618dc512860b0c1a220456988668e5704ac09a845c889f107c1d186310486087c22781a908ba100c05a853d8036026a227c02b013a0e44139821f134606a4227892910a2219c588860d080618dc42d89810f31113e04e83910a7a183431b87990f521cac54d844f07a114f601588a7120e1474007817911fd113e1c8860d08da18dc3cc879f0f521e343be8723075601e412280b50bda100c27f88ec868b07cc20f83a30c620d14486860d0c6e1e643cd879f0f521e743c6872b0efa1e24391844f120217fc29e88e307220eac03c8245010617b440584ff02560f4404e80ae8a7b09cc43083f10a7a029c529845c8a7b09cc43080a7136d113e3f388bf04e621840cb8b4b05520aac5a681a6868b107c2a8863b0f3e1e3439187a50dee1b543cd879d0f121d043cc87a90f4e1cac0f981c30746))) (q (ReplayFast.packedGroup 6 0x21142b3884096230a7c14e8afa961f046c25148898b9222241bb8afa96172a1c117884e9593108424e4ac58cda1a0447a4abd86be0d942e3478d85ba0b7c2fd468f8e261a3c34d86f904661e341754ab18cda2322554c371085212621a0c3ab06820eb2552c6810cfe23ba54fc2d505a20eb254ec5750c9110361c9842108d2103207ac6ad15f61be4094839507560eb41a082ea81e703cc07a865695330d941b18652950f0b5416b84aa9507162c32949db8c2e11c44ed48898b92170c1b888889503185c14c85910ca929ce50084ed05c61bfa533ca8709ed296e0bd8254948315343864a2f85562aba50cc291058928462c686529403151426184e693f30e4c21083aa93bf162c2a285c293b70a6c32b49899186192c323855d0ada18843ea4979931e170a4b4c61f0ac219224adc37b0d1e1c5a4a0c5730ac220d641c8834926714d42d448a790aa0034004876a914b27ac2e148a18c2e29a244ec18115b9226630b8886912b144428a81fd0a51224632989790799223621084290e2522262c586fe910f163432a48858d321c0c18147db80121f6a20ec10b02261072401c56f0c951f5600487d48ff7230c40187fa910711a4238899e90a30e541d54835801a00243b4481981261db2367c86f0d9d1fe611c87788d9f200c3fc41b386e2267a001c0030d9e06ca401c6470c96187c310857900111fee323864b0c3e18842bc87d48ff3191c325861f0c4215e43edc00d10d51f56006876c8f9f06b44a045a38b4614423e6c10901511f262f883c2842b08ec0b1818f04de09ac05182b300c208540cf47bb85421ee610982c48f6f0bec00f857b03bd1ed60dc82c300191ea626785fa851f08ec15a828e8f4f08fc198422d845608b434a479d8f361c9c0ed8357078d1e6e1ac8355078d1e5e11d82b50f2b18a41434697898612aa1ccc46908da1c4c34b83990d361e3626284aa8f17281403080c505091e1611f828c8f0702d405783e901511e062fc83c68e4328bc390414b8cea052a3bfc611153d017e02c805e801f1f9c007477b8fb61dea3bcc7ef0ef11db63f5876c8ed71f0c3b547698f7e1da23bec7d511111d963eb87648ec71f8c3b147618f6e1d823adc7df0eb51d263f887488e8f1eec3a343378fa60cda39ac7d10e691bd601186f485b700bc16d42cf8f960b3a32ec1ff0cb916ae01685aa860f0da4183473b8fa61cea181c36106050c061b0830086070b4c181430185a60c0219bc7cd066d003600683368013002419b400f913a003a3bdc891001d1de6452800e8edb2284007476b90a2003a3b4c835001d1d96446800e8ec7226400747618ff6003a3adc895001d1d26453800e8e8f2064007473b910e003a39ac885001d1bd63e4800e86630cc400742db85b6003a167c2cf001d0b7616e800e864f0c9c00742d985b2003a16fc2df001d1b6637a86d88d7b1bd435e43238e760c8a028c73b00a1000e39d80028e0b1cec38247318eda1daa381c7850e051bfe3cb8a8282531e5c09446fb8f2e1bea356c7950d591bde3ca86fe827f1bdc09f46d58dee1b52388c78d0e211b163ce86c48ddf1e7437743498e8e0d22391c7470e611ac63bd86b08e3b1dec3bc47158ef61d6a35ac7a90d6910363d4840c8bdb1e0c2f647118f0217b2362c77f0bd914ce3b185328d6b1d8429946b18eca14ca265c7490995103639a840c87331c741cc43498e2a0d22191c711064504fe362813e80a31ad402846ad8d5a014234cc6b100a1000e34c80028cbb197429a85cb0a511c865088a18868b00ac55e414b868a052a252cb51094900d61af803485070d94141470b85b2296a02fc05f14cd1c2616f89de869728441a5434584360d12372c3fd15611b3628e8aa48d9308ec540418b804e062a1ccc2d50731132e16b84ca86f70d7c1bd42eb85a20baa2cbc3650b2d11ce1b1847285d30b44174430380520c0a180c02906010de61af837883e30ad40f846c786da2aa22d7c36b159116b611c8a40871b0d9c1c640a9805602a22d5c1f512b516a61b685aa833700b40cd448b86d6122a1d0c2dd074114be1b685a88a530db42d644d985be1362246c36b091912261b58488860f0b6c183443386da16ba09dc1f9166d033e06786cd0275109e1568675059509162c68a98827704ec21b8083084e10cc15682cb0cea0912219c6c70865091629485ff048a21ec29081a902e621da294c78b0f121e343ce879f0e42138e583863688670914440442784e62134122c245144904ee13987f70fea08a4308813b144a1e643cd879f0f521e743c6877d0f4e1d043c48723084e20442ff843300f20214271880b159e1b240b9880689c71ff43fc85b116ae201427183910bda0ea426e870889c714bc4014433944a1e6c3ce87890bfe1e7c3c687230f4a1bdc3728a790762054427182e10d92201c27c856b1015109e3fd82ad059619d440589151012065c0cf826b02e229ca09dc61104521ff43fc87b5038610ac2138433100a1bcc4088b5710162b3c40381730e16200c1c886c90f0e1ea43be85ed0276021403f8b0b0a5104ee3c986f70dca1844114813b14f11b2648a8529901205860cb81a082770e443c3878b0f121ea43c6879d0efa1e7c39085ed1542058429486c902761cec388470b87da029c0594161872227742f68013027a058235dc6bb0bfd1bce15686ed8cee) (q (ReplayFast.packedGroup 6 0x25443cf84e2947b08f416d49e38aa21dfa4cdc60d1635264e266817902ce0b6c28a4967846e0a22439cbd5093121a646185610ae61f523e2c101158d1bce311862d16c912c63138b6e884b05b44f14241801a002419b82410f190eb6583863282c30eb406cc5e709c9030e556887f0de621d4061842d10e2107c4ec887d04e6213425885ff0f0e1e4c3c48945131625d44f4842501b2092c11285e50bd2139c274854305c21f1440b81610c9221e42f88197078e0f04055826e8f8b0b842a18aad10fe153c43d867f0c8617c4367c3fd07810586367899b0c9219fc44085f110f616341e08b9107d221ca06ccaad10fe05440ad881704261b3c336867f110221ec0b080d910f110963798875085a21c42178425083e2ab443f89d910fa1f14434886d00f201ec040824912ce21ec33f89930ecf130c3b344b193b221f428e84b110f1264e2ff878913d2139c274854305c2190c2f883c692cf276443e87c510d221b429085ff0f1227a4500870d0d2a131427384e90a860b8451e83c692bf087410684a900c21f1e05182708963065c43787c707fa27cc0d3821d12ce12c2145c0a707d2264a06cc4c10b1a14240c2819e8187276443e8273109a030c28e852110f22be443d40c393b221f4139884d10de1f1c06180a71406257c31f40c393b221f437988750bfe1e1c56a898b0f2625d435387910e8a030c556887f01b2045c24e846514a619b430e866281b3276443e8273109a17fc3c38ad513161e4c4ba86a70f121e443a280c313d221bc3e380d9058a087c109820d10f6205c030854f02b6028c27385e9015e01e412540d993b221f42ff878715aa262c3c989750d4e1e443a280c3043a0b12061c6f310ea276443e8273109a21bc3e387c510d20a4425482ad043a04c4440863f10e6294c534849d152a12642f1861502320dbc1e78073013a00c40578079049603640ab815f00ee0a2c0614aad8de621d42188aad17c2087c5864be18de621d4556843117c22c3643d854b0c761e7c4c38b0c97c3276443e86f310ea2ab421885ff0f121e444a687450c6e182c30688810cea09cc4268427055a045c331846512b92c364ec85ff10f92ab64ec887d0a3a148443c887b043e276443e892904e62132379c9d910fa09cc4268135155a21fc20184b10de6147449488788de704d420184b10de5251e5868a288de71bcc440860d13b221f443787c7159e17fc43d87870f121a244c5894d05962f844a34aad93b221f4139884d01a2090c2018681026a21bc3e384b1059612a405a80b304d2067c00d809b08920e1c25e44b190de1f1c2584a338c3a30045198aaf055e2ab2597cb2f0df20ba2081c0b5020602c2604c1570d2930160968c04980f16642698690980b04840304aad95ca30045564c0382560b325adc2ad05920b1c5ad86c69803167432f81130cc12ffe2a58aa08ea31d445504a23929a24ec2158a2316112ff65d4825490d708e443549a98cae26a424e497992f219525f8c7ab13d21392307c60f16662fc431b4bfb899a13440cd4bf992760ea25fbc291022e0b125fac67112952fce08880a897e32534396472f8e5e12625f7c46f08ce267a5adc103020e2d6a510ca210c752fb62a8863a97d716442c5899e96030e442158b0097d3006c0d24be7803e06925f2c94d0c752f8e0bb84f296432c8455049978c66265c24c472f8e5e0f3257bc51b0b1a2bda122c51b04892f8620f8636962b024458a4bdf86222f7617084e497b710ac31d4b5b96b609b25ecc6a90c912f5e1a982fc932b265424e497b84d609bc148809d12f61962516c19714592f564ca83a8979f184c5e74bd38b221962520c391079915162a28a4097a3163444386590c26220a5e7c615133d2f362f385069797134c2fd4bc9811e02c25e3c44107852f1630a865297870bcc55941b386ee06ca5e0c5e709d52efe17f83d28d731ae43304bbd8c4211043234bbb8d9e205a5dcc7550a0d2e1e2f18b9093db2edc5c384a9024227b41634bb7825a2d825dac61f0c892ece2168bb187220eac1e68baf92761cb25d6c39b0bf51c2e2b386450e162eae2f784f0975305d40b2886a9747094458a823917452e9e2668514974b0ff41e24ba385f60b625d0c84d0c2221925cfc391072a142c09487010601051e0fa814688bb08fc22e4147828e06fa528c23b14a12e7618087030e192e6e2a28938973317dc2884b97847a0b625cac2f109ea17d41e2498f8ca6263c2e04991954226442e14b93927e1e8431a4b9188da194a5c7c635132217025c6c21b05991af627285e7075114ae13d807704f209ec29580c10d7a1c4a4d5c9ab09312e2e3fa80930ed526862e485c306ee0dc44d04b898ce2180a5c3c4a905912e1605e840c97071e7c54883a897030c1446e40fd872a0eb2078c0f101fa1272398c4730b2e1cc439c4b7f846613143624b7d82fa13da5bdc36506c212fc266850711711d9e38684c50d29156614b865486471564191876696f3162c32a40f781ee09ea5bbc35f06c612625bac2d505a20ea25b9c35f06ca17025b8c4cd09e51f7645a88930fba267a5b7c39f0bf52db62c48506928f0a44254865708ca251a517c2cd145e0b225b5c4d109ed2da601f802094e72804539854d0dfd2d9e156826c96cb231c00680090ef12d8e17084f696bf15bc2bc8b57917e0034004800e966f) (ReplayFast.packedGroup 6 0x243a4f7c9ef0d992866311899c8f2b24345a5890a8ac7158c3ca492f801600ec50247958aee003206ec3c101ba0f12378c2f3012a0f12334c6690c3a1bbe32283590c8d15c611b824e88bf0cac22f455f8882114c453434f8aea18843244347819218b43d38a6c86470a9c3ca422385460a120f0c58d114905a62f98c0c81bf04ac06f414b8bba0d3c2eb40df8446086c162814b0446086c06f87c310aa281401d80e9125e03242b8855f114d052e06f8a1901ce02dc11180ed00762134401886502d220bc1148ba10436070c2d887c310aa214c4278bb5059a0b1443386890d0a0a44085885b10c609ec03086f106661bbc0f089870f321eac31a814b0caa0d1c211852706460a0c537c51d0bfd286606f8223100621940b4882f04361f0c166868510c6033c640416982d202dc111821b143229ba0b4c22301be03a40738015190e05a41264a6f81be088c4018865174221343e18855176a2e34433868910b6322403c809710ae10ac5268b030f3217ac5374c8981da00fc64442239916037c6478c790446323264bc42b16a9323e6458223191d325602280c701d131b62158c6c992703240744c8b9916087c6474c9184523112647c087191b268c3b54c8b81be03b40738c8d06ba0d4464587c310aa2abc03082c503fe1762646c0df01da011464688550f86018455780df01da005c16281fb033d323606f80e71917042c63fc21f058930a62ae864a976b19d46258c7f02422aba06fcbb5105e037c068825502ea30a2644c24f190f08e43b54c858cae07ac3294c8382ea1daa63fc2cd0592088c52a414b8f8621545128a4d029621325dac12b16a62ed434288630002215c33a88670c1a1a2442d812b01be107c31b87991316087c162829114d221641f480b4976b2ed443240df98fe20bc5da886501be1a1443180011903022c42b40df81be2d4a63fc0d1012630a63b58239185131b62aa815b18f91e1631587848297052c4334bb58cfe111422b8c6d176a229a636c35918d931f63088a7912a618e20b4c1690ed531ee31680c905110b0e29d82c298f304b401b80ec98db11142ae88a6973f15743224b05886e2c12317c78d124a0cc43174b658ae2157c5b24399950e0e623dbc2d5173d0be617c87b6965f0b4c5974215801608525f7c6290c4a189c3ed45858856183431b879913162e4456a839108da0f343cf8a9107521e8c3a28a6903d62a6c07d8365004a127424c80670d321c0c181833b0d5a1c5c2c6837a8afb15f4195858487330d8c1cc468f85a21a3a07aca9f01e916e61af85b893432af44d04b9f8bce2e7a3dbc0190f6d2fae1b28bea83670d7c0d94b9d86c62fba441c36311051c864e18720970b05e46364b2f86c62e72519c2d1165d19ae3358a328f6b08fc3da49f7987e27da30dc61b1709303633a8c0c881b18542064b6d899a137a2b4c56909bd017e02a805e96371a1c58d4b5f8aca2d7a401c67f1005168e26985a28fb721bc3ed47d591861f52379c62b0de521ae11b886a860f00bc183487d93b221f2389c393072a1a6c383871306022db263bc61b095531d6046817504a12f265e48c73820602a2638c055015202ca2dec391086e2bfa2dcc5bd0b710f5e1eb83d5062131be151828d028606fa635c16718d531b617a8c23187213e2635c1790ed931a6150823b04d52e7623684691739319e305864898cb0bc455a4c63930e2452630c61f0ac2191262fc7590f5a22624aac4bf0bce255427a49eb8a9e316c4f58a88856708ec0c982b304d5317622b864a98b7056c2a78be098b30b1c164820d1809315e0038be9003a06a427a81ef099a066a62aca571131314e26a81910a2531460c28aac989f09bc087826a989b183432945338b1206c42994c4b859a0b1c1578c0498630cac61846a38a9e056c3518be0989300ac0168270988f18e43cf8a910e9e1af2622c15b04952ee65dc85c0988731042fc8250988305940ba82dc95cf24ec4a68ae6987f00ac016826e8573064c15c826a9727152c5c98c0a8e1f08f438747558eaa170a61ec6bf11e5308e17a83129837306c5814b17843a06a2328c23b054209b41358193031e308c109821d00c21e2c0848b17037d127e328849e95770bd455d4c3b82f206a261cc34f071930de21582490c762a4c5844c3582ca05d43a44c2f8b1a146c61749e584722792619c297114130c619a845a985f152c4c84c2d8b0e17124b3c62312cd2e2e61482390ed62e2c615c17504a930a6126824f02ca2e2a613c16502ea003a563c35505f925ee56387aa8ebb0e44236875d0b1a06144bd4c2592a21e7c1d647518a961d446054c23980a0b12610c3ef11c1307e2f2824a8ebb163435a875d0eb202743d6826d05222a9a60ec6850cf6242a60dc5eb09c6092a60cc7ab129a18ca4d4c41f1351305e14b8898982b0b641e04c1385420b1a608c53b037d303e0b281750ef1303615785a10cc1302e2a58be0874b18cc3cf874f09d60e944b84be18982146c2734bd5883e045c24e4b6f88da2b544c58a9b04be29a2590c6710d0a243258dc68511dd2c3649d892295f30db41b5865e886714d42194ac7929a28a23aec46d0b1a1ad43ae87590e461eb45c383ce955b08bc14b8262952b163459086b58982146c28445b9836616e435a4a5381160ff41e44199847a0664137468d8d1a092a271c6e30dbe)))) (q (q (ReplayFast.packedGroup 6 0x2e9e0cb8270970704c4091806096d3029c52844818c4e120432f4a6f94de2032521c08716d1274e0b98a4288c70fc418289d3062a06442314b5f801200343ad4b5b810e1db25a7c7ff12512c9661f82bb1071291e0c78a46806f05e401b80208df30c0c37b86f8961f065c138892917d201bc0574acd970629322b5c66d0c3a15aa557c66d0c8d29be22284570fa91946328802d18d129562668abf14aa17ea532c45313ed29560cb8a3d174d29260c98060945f189c17b84f4940b0024006876493ef0024006877a93db00343b142f785f60bdc4e1c3371323003416c495f801a00243b149598cda2672474c6470dde11043ea48cb84762992463c59d0ba9230e17983c8917708f43b645a18b4201822b5cb5b1429144e2ce8512868f0e6c2b540e181c20d1a0eec0e103b9129e07084a68ac703842b148b781c2312a3e2c0e10f8922ce070895e84830384120465181c21942455c0e113d9220e0708c048cd70384335470b81c21c2a437c0e1145d0026070800884170384105421581c208523c5c0e10f150036070800c89530384254406f81c201ba15dc0e1057521560708a54868b03841a2483981c223a240ec0e113ed1ffe0708aae8fb703844ac47d381c2292239dc0e11409018607080608227044c08783da8d63264c0d04601878200741e145d98882114c3ea456b87ca2462231c2f505b10cf624e833d0941101611d826e81c315ac070840508c5160e11a8ade880b101c4e143df93d2316a070c0e113b2230a1b6c4050c010c962c586b084fb185c13d40e181c209f446582ad06490dae1bb8b0e84fb15ac07082910f0e262c13e8855054221bc44c8c0d11750da61c8808307550d9e34d8706865b04ac3dc40e181c20c9642a827d84e620e44f2873b03e305d45a840e18ad603844638883119607c445d858d0e1e1e1c4a2827d030a1ad445b836906ce308c39d427d83e222ec387878913d20da41b3826b046a1cec41c827d184622da13ec56b18b620741098b2483e30da41b6819704d617dc28c40e18b060c943c4894d0f0e0ccc19688ab0ad6176446180e10c2218dc5678635011604ac20f88b70a86154440e821302e61ee40ec80e7052206ac05b827c81c30c9407088cb0bb2230c1b5836d10de07c442a8bb5065a1f4c45543258f1225341ef88b301c2232c3ff8b1d06491f4e04b8a6e8ba3184456745838ad61764231c8c3122a17fc45d8521193222da1efc32d11560384465867707f2160a196c0e111960c941ef879f130e15ac2ec88c3065a0384465856b0bb2230c19283df0f3e261c64c8b2d116d0f7e3088a270ffe18dc07088cb06ce0dac20f842b116619dc62c40e18ad6176446186310b620d9c1b5864d07be1a2c09a846310722644455800101c1118e3ed856b0b621764326863107be1a2c3e9817708c622ac1fc85d088c7118c3ed49918fb626441b48367191d12b625685fe932315ac2d885d90c9a18c41ef83f50d1522be10980ce8fb7264445b43df8bb2230c2b587db07be20e423188b7115e22cc201858288c717644618177138a21bc45f87ff144e1e7c4c385ff0bb2118c46148af8c1a12e62a58521192d0f7e3ed83df115e176446180010972161445944b986ce0dac09a84b887bf1764461827310aa0fc41ef47db91561f6c4578991116e2d7c41c85d911862d3c3ed88af07362b325afc7d302ee0fa42e849918ad6176446188a58c1a2b3a3edc5d9118618342b587db1176326456788b68fb715ac2ec88c3122a15ac2c6860d06ce0dac3c38789131625345c888b307ea2d7c25945d98bb22e2446545d9914a22cc34385d888c715ac1b4836d0a3e118a197c58d13210cb648a88ba864b0cbc19683250fb60dac1b68bef054e199a637c5510c692fde6378288959b0da41b58acc976f04ac1624ba188da2a6a1efc36906d60f7a441c36b06da187433342e585ca220a5b2c5e314212d7e20f8a4c96a3023412a4b4d87522a4c31948bf811209522ecc4050b0515ae1b683670ad622fc10f85d895f306fc1434acd814e0f82537c25513ca05d439d468388da29a45fb849c8cdf022453d4583826a2d322b5c8bf065a160c5af8b65042e15ac4618b510d0619bc45988cb114b2e842c288a48ad722fc2c1832d16be2d94537856a923b0e3c1e3456b8ad622dc2a18acd123a22ec10b81a102a21b343a7879f176d2b3648e88bb0a3a2b32537c8bf0b06085c1b3836d14de1772566cacd0c16183457c88ca94df22fc2c18a6f147620e2537c8bf0b0615ac45b8c8b04e621540cb8a6f1175322e3c4894d117e160c1968b5f16ca150c5dbc675176d160e45f8583191517460488ba28b070cbc192867f0ba2160a64dc1770351118e23188ba8ba317441b48367062613bc0d44c8b991622fa64cc36906da118a647c2f1061d2bae28e8aea991b27ec2734c8b843e2d4262cc12f097130360cb891c976f2a844654bb584e620e255bc4d1156d2e861f788ae914b266445547b588a2191a3c2c54f18b6146c4524347976e281462c41e183c22f820eec347001606e43da8785166a01bc0b18ba103ba0314606478583721ed45da8284868f002c003834703721ed40068bb50f09322637086df127e1e7c56c4c818f561952606c35901d124be1f887cc8f6b002c0038347008224bc3da4bb5818a2e86005820b166929b647d89090a96) (q (ReplayFast.packedGroup 6 0x2d2c3d5894d13351aae4cc86ab11a903ae06480eb0de600fc3d34a7f8c3a29fa4c8c2f305da26425b2cb9515922afc0b382da96372b544c58b648ab3185c2ac471b9636161459046fd8dfa1c6a689c629050e07e43304c898712177248cc4cd1582246455f816705b90a6e23683d281f30a6c13d80f90cad28e6189836f147116262c48d1285331cec16141e7853209e40f38654983f152c5c98c89183d34ae19483350afd34a631186469a4f18ac08541e18a9e07821b3c39115360f3404f836698e70f3c1e680a111090796329865903ca2f3a611c18f19692f962aa8ad8979731cc0584b5f805602c21fcc51d0eb50cde1fc8337001200345af85ef05b614844f08c228fb732dc30885ff102e21dc3c4855517c90fe63128bca857702441fc80b48573087c21381370fb60aec2f982b8968b2d1448a40db8062036a0d0c167034123a65cf88e89a3b0d642c04a2f8bde28ba221c44316ad30260af8c08874f10a421083a71a392dfe5bf82ea804305c40104d2585ce24e2516ca2d11d9348e1c485de945b28b441f45a185c20c4a15dc2bb0b41337e2148cde9033089c114884c856b27dc2ae88ee84d70ad4135478d9032203229fccdd066d07e629f81f90b510cde19b878c81af10b406b428f851e043420c84888ce70d8c3394c238c4a189c0048c23001d19ce1b08a411159168633986630cc211fc2d049a78832269a690c53f028d347e54c860d118934763b384e8846708cc0d78a969943051c135414f831a053a379c0eb01ce010401d86f2950b27945428cbf01122ff2542c7f719ce2712495c92b122d1a9611a86a493872a146508b470ed9180630083c105da270a68dc8251a3307743b14bf18a362fc268bc61f14c9258611b89609a2b02643b6494782b6251a689c4c70a0d30563008c1499b3026400749478aaa251a5caca1b19b22e52688c6230c91343e3ff89a2824b049423048c3811e230a686c01f05b1331e4c58c849127023c0074541811e02d226cc08d03020942014c029004e142a16bc2d105ae224c29084e8829b15040a684d89033279440c8cc68f1b0024006878c9a07340c40b4b8b971620ba685c08d10d50366171854d01b1328e65188129907320c4174d099992211a681c87d0a3e148443c89d310ed328e28f85211a051c4e1c88712979308d45e445938c26164a299c5470a65256633f870a82d705ac651460f8c3a2562141c3650505108e211860e83c3146c0f0476785ae1d9a587c005161d14ce30c853298af05e462b49eb8a3627aa441c005110532d60058cb48b9f0fc42e74885805222125e1c3fd17850d3e222834e9a0f04c40574c9981123262532c44914c9321e11a8c869a0b24a448b4d039082210c4e9c4cd13a534064a0864899ff02343bc4bf1910e13045f84cfd915a0e441b0836506c6224267dc2d105ae139267cc7ff03510ebe0c781a081b303641d74cf7814a02ca67ac6170d7533ce0bb89c4886b10d417183a899e317fc47d4cef82da060400742d385a60b5c28346bb8a3e1aea676c1f515ad33ae0a38ae9866a18ac5744ce98aa20cba673c1750ec1338e1268bc182de05940ba8746950b05b4542494f901e024c3bc4727978218ca0e3c1ab038d176e393835b0bb607e44a7445788ae338a672c9e504aa05d40b787469777191c3118bba83d307a42844ce38ae61922670c39509552a562a58185152906ee2b281bb03b1324e2228c9299bf0b8c1d84cdd88ae15e432442f78be218b431582f6986b279461a8b510e91336e046874899b3023c3844bc9812208e45e4877a99af058c0c881a2978f0e745e34cd5981e0952669c44112813346058809d15592f065e0879e83f707ec143476b83e21daa5e0c74f15222f041d44ccf93ca07c43bc4ccd82ee0d2a665c203033d32a64f2877d19522d42664c9e51916331e2958254998b10b43b040fd80fe03f2661c36506c619623c2c58d0f090dce0bc8372998305c40b1876a990708dc4f28c750ed51dc60b28c8286e7059c3b5410b850e042c14642838366165c141877106e61a7265cc58d1971214603f88508217042c0664a5b811a296a65fc0890ae132f61a5801f062932860b681810ed929962208a6485ef0bdc1e3436786ce0c0a521c0c9194128f60328a3c82ff0bd40bf8a4299770244058825118ea00ac0b28c4105b20f1265cc945131614242f08a1096cb2d941e74ca7811e0b6a51acca70bfd264e0cb899314692b2617883148837023c3b640fb81f60f3a1d0c41b074128f603484a08fa711a456443dd8bf228f41ee46f38de61f4a65bcb3d0c6d32d60b1820b033d2ece0418bb280ef01dc49c4cb384a232c60b281750ef532be043877a995b18dc655c51d167932a60b281750ef9329e3a28790990302341284883810e220c0574a4998922924138488b830205b43bd4593898e164c3628c8085ab0b4c16a888b08da0f32652c02500520f4a651c57516d5328622280e686d310b41b44c9f8f0e17fa64ec9871659326604387688d971c143654c8f88da2902442c361110931660458c58991702343b64c59810e1df2295c16502ea1db207bc0f70a55312e04c878c949f029c1f4828b0162023c51e8a4f0ec52fbe5688bef0cc515ae1568c490ad5308e312862700192ace17d8ab2981b0e245724c05832e22ca5f7c48700c12ed60cb88b3034d) (ReplayFast.packedGroup 6 0x1e3c38e894d0f0e262c02488b9112e1f8419288091412021c43c87631502289409c811d120a01940b588890b8e23dc29383431a490c9610a88d313b2240c03c85ff0f1224ec0ac849307622c1c08b828313f21e3c38e87871316012408d81c30d0a240445c88970fc21ee414886550b222fac36b834311110566141821511a6276448180790d0a24042ff8789127627e43c7871d0f221d143c3898b009222e444b87e11552056408b832507b6046c40443db941221e430b865705221ee2192cbeb0ca6079458384970b8d0566342890113b2240c10a88d30bfe1e443a28aa9050601e43c4893b13f21e3c38e8787131622e444b87e1093a12842158377120a05645f5854318ce194a141c21511a6276448185ff0f221d143c3898b0092276c238887901ea282440440f5885a27b2024c21511a627644818685120201e424788b9112e209419282830bfe1e1c3c4879115aa262c49d874513f203d443c8a7515ce24143368907163201242388aa907b61bfc3098a8287b72bc442187010606323c54940498fc2225c45c8af110861a1448085ff0f1224ec4fc878f0e3a1e443a28787131601240ac846d15250566554815880930124503415997d607942e1415384e6217a07ac21511a627644818af100f2210c3428901050617fc3c4893b0f1e1c743c989750f0e262c19288251172225c3f0822915de092c1ed815102a60564482866d120e2a044ed84db13f203d410388890a862f62141c325042a234c4ec89030d0a240457880791086225c3f187e1122e2ba443c822907b609cc482885f0cda00dc48389f31012185c5c1842d0c7e23841c8892308da1c7c548898b0c3612ac3a18a8113b60a0a574c9d912061a1448b821511a60c944128079091e29d4573890512d22bc4421827310be08ec150852f13e62be2573c68512022bc45738842864b209410a88d313b2240c342890100f22bc4421832510f234a44828ae78856154431d82730f3e217c5488b6912462382549c8e1149309cc5b4885e864b085446989d912061a1403c8aef064a0f6c4828c390c8d281e103888885072e44296828309310f6e578884304e6217c3f1842b0c222c0458188e1071e0fc405387370166280c2d783da864b27644818af1108601e43428901042a234c139885f1172225c3f08339140e241421585510efe0544192861116022c0c48388e1071e0ab41f880a707b62c5c2438a48864b10ac5268a930649281e34289d912062ba45738a0695df2bc4421822911ee245c577432593f2185c21585510efe2934581885102a605643d085e7064a24e2574c9d912062bc442180790d0a08a410a88d315ce17fc3c98975049605440ad88f70ae6317432188090bde2d8c4e44ae7922e15cc1778bab0c85086616682c904321cea55bcb6911c128260438d18842b085439ec999120508565788843042a21e411486850fc6023c3b1827310be063c39e816708711cf6578884300f2240447b8b2d0f2625d4125815b14e2209213bc6230cf6191a10ac08f0ec6022c10a807904ee217c297c18f18d109de3b18af110861f8c12b822704e6240c5fa8277047e2094578884310121a1448087e30a5e129c10e8123059219ec48289890f4a25d4622824b11ee05442688ab709ea0a641aa85808a5f08fc1628b83024606340de8ae90a5e080213bc3ff05461cec5c183ef18e1085657888430e7a20240478763037209dc4828ae712060ffc10a885f044e2fd41098163166a241c504806b133629c43dc80b30f320614148809d0dce098a573caf1108609cc69d4277838609dc57888430c462eec22e867b120609cc150885e8e7b025468c46858d0a1cf430189028e7b1cf442f8a5995e234e2342caf110861cf442f868504e6240a219c38900ae17742198d228e7b087c24787e30e7a296414882ad09520aa44838b830e3209a405982cd07e219fc6964a598fc6087c4f9842797060b120b4c21f0cea109c5688b8302d22c921a7c291055229a447080a713ea0d3a39ec21f13e6268c0d3873d04d20d3a39ec21f176d1ce61508bb68e6f0684398cc3b0ec506860c781a088e70e6c1f483c288730ff45ca440b95ce1d021bac23706450d2603c896480670a5c2a88611045e2a8452c82f50f321e943d180b9017602f4199898b0daa11cc54b823303ce1cdc39c873d03621a6c37f840b006610e410383750692004c0e640f98c220ccc4c58a9701f2079c13d8b310caa06c405e87309873188430f895e970b18443068879054e241a578c9e503e21d8a55ac175013209524f6c1190939073e0e781ed037d25be16682c90556129a441c0791a0d115e4fa8762869f220c3b142f584f625bc31a417f8ce2198a01bc5b1091e00dc17a817f0bde1884578895e82ff05fc3f1812b08ae257c222876302ce268c58b8c95094d0bd63f18561099e2ad427981671a1900de17a808702f200dc5a38c39170a0c641f88306839300c40e4417f869e33740bf89ec9a77085442f4cc792d20bec561800896d718345268cc70f31158e2b18b6a9a7309cc42142eb80220baa653c3e9014e0a2c4fa8ca701610c9630b81b1064934de00c835705f934d61148617095526262188bec91d32624474861f0bb134ce16682c702621cea3e7c61704f62a5c05c80bb0f9d34c609882cc9a5f25ec5a54d2d91c223b448288090de7))) (q (ReplayFast.packedGroup 6 0x217a092c1ab11a61cf40928901006e23b4344813304fa2ae41c5821f08ad04ce01b88ed0356234c21d812512022bc4421827d02a600dc47681350d12087c16587e305720aac52784a9091a04ca092c1ab11a624145788843024a0d3c139885f039201e4047876302b2063c5788843054221e4538819f104a05444f141598356234c0478158839300dc476813504fa02d2092c03711da09f452c812510bd06ae482803711da04d457888430506240c1ed8879089e24040d588250f76054a0d5c03711da04d413e8af110860004249834f092e241c02a805d04061f8c2a88aa10f4a1e7c36a8a91092a2024062878b01d206ac0e444978cee11fc25b4493806e23b409a8af110861f8c06788250aa2124c3cf8a91092a202439c8152892b2bc4421808304e6259455b885e892700dc47681350c6a2a845c286ed120d113e1ed887915e2210c481800104fa00dc47681350fc62ae4344838b0e76087c16543db95e2210c481800104fa00dc47683db089e2ae4344838b08af00dc476813515e2210c3f182cb0952054a227caf11086054c01b88ed026a2bc442187e3019e2094480861118de1e7c4c385ff0e6e34121edc90315e2210c13e803711da1f8c253812502a50d3e3f184a6850700dc52f88ec84fb00dc20188ec84db34cc164821d0e75091e31486610cc6091c09d89a70509091e11f89a7051104ce0998aaa807f18446374037807e2bc4421803710be09cc48184071496266433d867111a624143958907016a183403c8b01184100de01f8af1108627644818037120a00044698a4f060e08543428901007e107c47b822b8a9605ae2278b2c806f00dc2b58906806f276448187e301fa23841838685120200fc20f88970fc211b40b5809d006e234c22a845308820854404895f11ee149459687870f222b544c58745079e126424e85e3072e046464281b2806f1a144808af110862a6c3968ad512761e1c1b485ff101200dc48b416b8fc6276448180fd11c211b43428901007e107c5288a0310f22e0c30b80af016601e41de88d312461c7c548893b13161d0c3c48653093216dc2ff40fd814e18fc5018b8281d7188c3dd86c9170503665c187ba80cb0a8411d8286809310ac512403f807e2764481403f87b620243428065122e23dc578884300921f8c2ff87870f12262c4f4803f11a6036407e890501d609cc124885f09da139c095860f05c217844838781069e05ac13640eb81fa241401f80eb11a503f606c8af110861a144808065122e17fc3c4894d13d223dc2a5824915b1036657888430d0a019448b85ff0f1225344f483db101223dc2fe848f01b218c4139885f025603f4412815b17c903f61098a0a81b300fc46983db1012241406c860f120d036601f88d315e2210c3428065122e17fc3c489e90f0e262c56a83db101223dc02480eb01b20b845618781078e0e3c2f8839b11c211b41e7809d01fa2094577887904e6294442f40fd8a7e15944be40eb87b62024024854312fa17c461c82ed078d0366578884309da13940ad85e1104a29ac4708a6905220cb201fc6851202019448b85ff0f1227a449d88f7007e03ac21480d881d72bc4421806511ee1a1448b83db10122404248890508ae00fc115815702be17fc3c4893b13f227a445c88970fc203ac0b080fd173503ae1ed8809120a2bc4421815100ca23dc0ad882504262b843c380490fc6138413e856512be03ac43c8d350722091c470427d87b620245708c390c91091e09583f1016908ae34289010bfe1e2449d89f913d21e1c56a88b9112e29cc38083030506323c470403f95e2210c342890100ca23dc48b8491120a0f6c40484570bfe1e244f4893b0f0e0ccc02488b9112e1f8403f80850256039c07680b7081a00fc50089b7074e0ea417189390ece08ac27384ab0a86319a01fc0b711ee2bc4421815b048e209401f832d1a360a4413e8878892317fc3c4894d08562c4a22bc03d120d0f6e3428065122e2bc4421804907b6234c21680830bfe1e2449d8923075623841c78685122e2bc442185ff0f221d141f8845707e2045c05a43438d320d0c4cf4457893a1194139897f10bd0f6e1fe868500ca245c2ff878913d2012447b83db120a0f243e48bc705c22bc44218b1909da056c41286490aca15e44af43db8d0a24042a5832588622cfa056cb83015a280a10ac3fd159105ae07382c50212129a0acc70f0ec50196578884300921f8c139885f13e6291c5c180af0146129c39840498d0a2764481804900ca245c0b9821303510196032890715e2210c10a89d91206234c2ff8789129a24ec0ac880906d223840b58a4910f105ae5788843163a24142b5815282b30194483821513b2240c46985ff0f1224ec03c815911c20e445848905007b00f4557415993b20c944814065842a234c4ec89030bfe1e443a2815908da2384032816b094610b4404832595e2210c139885f014e021c22b428395e2210c139885f025618fa0b5c21515e2210c02489d912061a1448088d30bfe0a0c0b5890502b211b447080790f1224ec4fc89e90f0e262c45c88970fc20ddc24883b110a20b841928879150206cc34c834311ee15d40b98a6686873024500432595e22924421416b91a601e4511878880cb085446989d912062bc44218685120217fc3c4893b00f2056424983b105c2214424a828313f2) (q (ReplayFast.packedGroup 6 0xd74076c12b01d9074629d81d304760a8421381d083a70bec1aa857a83a30a8411d890b0a86023c1e483ff121a2424550879f130e17fc49583c70bea2afa010c90b0a76001c43081d300420bec0e88d1d0b0206fc194805d03ee033404782f70f020a220e8c2fb121a183429d854303a215dc5ab839d15421e643d1898b0e8a023c1e383c5083e10ec1f388ef0d06238a010c53b0afa07440ea82f9011e00820e9c007121209cc422823719b2094c67781d30af9036606c887a800b00144b7426d800a09b207ec00501f903ae00280ea815b00140564219800a08620b4c00502d110e60028438806f001401b4299800a0a62390c00513211c260028d0c8ddb00145b246cb800a34ca364c005115d1b1e0028b948d6300146874691800a33e2342c005182919ae0028c42892f001424b4463800a118a334c00517051236002848c8cbb00145f743e1800a0f82317c0051895038600280e08c370014317460f800a1f122f5c0051165173e0028c408b5f00144554307800a0c1a2d5c005172d16a60028ba28b4f001443745a3800a1e9a105c00504150b6600282d885bf001416f4331800a0cc22cfc00514251676002892485bb001416e4327800a0c9a067c005019d12a600284a880df00140374599800a2152289c0051071129e00286c6890b00143ff4413800a16ba1bac0050e750c8e002870880c300140304247800a249a108c79b16ae15ec59d898c82ff09cc422413b800a129a06cc2a70c52193406c8909164219841088375090a0d540bf83230a2616642be813b0286134a0bfc005054e0364484864d164218a4330817f047e104c123813b050a043445b86c70591104e0028629054e05fc2ce8285021a104a2cec2a70b3307441634485800a0a9c10883750c5205fc2c08b57090a104e10582c686eb29fc334841316ad0366153862901b2211411b82c306ea2abc213c35916762d5a1bac375046e0a9c2cc81d1036a0014213459995be15f206cc2a701b209cc43041f584e6242206cc005047609ac1618797028e07d406c4113800a17e416682c90226129a2bac19100b1037e3fa80df10c115ae23880f3093914fe1f283d88a330e241894517827a014a28ac437010613ec12586e30dbe309227dc5e50bd62bfa219c4fb0865053627d814c83f313ec0fc4037923200da19bc337006d144e27d8d128a23144c01b450f89f624ca270cc53006d13564e9803689a728fc01b44cd99ae00da251c993006d06660cc8036892f301401b446388c600da24ac985006d124e6068036891b2d3c01b4465974e00da22bc8c7006d113e52a8036880b173c01b43ed961e00da1f0cbb5006d0f76358803687b71a4401b43bd912a00da1b6ca45006d0d3e60380368683300401b43078cd600da182cb99006d0b065c08036857b2db401b42bb96e200da15cc5a3006d0a2e57280368507278401b427d95b600da137cac1006d07265158036832b065401b41ab8a1e00da0c8c191006d066e1828036832f167c01b418b8b4e00da0acc599006d054e26a8036827b065c01b412589f616aa03bc4fb0b51016e27d819a80b3145c01b40538a2a00da01ec511006d00be27d8916805b167401b402b89a600da011c4cd006d004e27d8306801724a401b4005800a275c009800b0fd6014c01784070e41004e01689b28017004c092805300b6016400589bd004604d415d400b8046002c3eb802b07da26d2005c2430016001403b8789127600f40ac876080ef01dc2ff403d804604d401580af00f20e44009825700b601641d58965083e1fbc01e86810c9a34a415e82c8804700bc005800500561dec01181530efa062c216813d05c201dc2ff87890f2224ec3a283f10fae248c03c80af022e128c1b78312827b002c00281530efa1dec0c5842d002609cc3df80770bfe1e2449d89e913920ea403c85e704aa26e40a8813c80ef004c13987bf005a069c0d2821f02ee01da0c5c00500161d84009827302b304ac005802b193202ba0a9c3fd004504f627487de807b002c002803d0e9104ce18186cb0315008e0098125000a008c017802d199a0692011c0230026049613987be80ef1f7c29087e6804702445af40138f86002c00280130e920ab46244013824a185c0a987c30026008c3f5802d005609bc13885f70be601dc33f82c10fce0a44017802d005602bc05983bd0c921aec32e85190fc501de015802d04e209bc2f9802f05161f5c03b80af01660ef432340778522002c0028117026a1dec323846d1351008e0a980130cf6252a009c7c3005600b4099812504e209bc2f981530522002c002877d0f7e008c3b08b590136020c09a801316bd008e015812b015e02cc03c80130d021ed2009c61704521f2c3e88023001600143bd83f10fae0e442368a690f661eac3d889750d5e24ec362872304962a5c13d89f913ba0d0409e8a9b002614c403b41538fde054c3e1802d005609c414882ad0fe21f5c0158159015e29f400580050b0a1bcc62c876082b3002c002813502561dec379876082a71fbc005800502a61df409287c3005e00b4015826f04e217e41ee8291055a0f841f687f108ca1dec5988a570091054e3e1802f051504ce3e18005190e30fa092c7c300b60164029802d0056101459c4037824a04cc481803706da23b2099c03711da0494340813515e2210c3f1827312de) (ReplayFast.packedGroup 6 0x289c3cc87a513161a9c32a8595128603cc360811e8587042441f800b046a2d9c47a866f100a183435288dd056a09c603c809105f1077647581dd04e20ad650182998cd202ba138c109107e2764478851d0016208c2aa8089012220144678437167d077651681099046002c0ee885b13b223c408488f5056a09c44758a29051e1e94232897514a212a443a8d0700f23242138c82303ba216c4ec88f1021223d415a800b0c1a0a6409182ab04e204f449680fd00260b0c05788dd042a201403c82f9960a233a14cc1dd0532216a161c12b195e02ba15ac00b01460f8414788eb053304ec0d08c3b0ef50a3e28e84c1128d04264ec88f103ba216c084828f01460a6425188ea8533002c24688ef027a31a42e88874851f04240ee885b055a1192084c1dd10b603f40ee885b13b223c4005882302120ad43cf828f0aa20a62147c1dd10b60ab40058635126e182c43a8a150cc608ec1358d21051d0ad6631829982d223ba084c00b0cea23bc2a8851f167a0ab4387800b0c7624dc43a823b119609ac3288109100a1dec21b88cf07fa1502140c353069a0c62100c6c702ce05e42cf41dd84e6276447841d3804614420e4c2390ef502b61408123090902ae11a84d880730f940e4400b801620fc4f28039001620fc046877a8073002c41f8cb104a9002e4798c3d11e2074c01c882301561884220839d04e6216c14c88eb02b6002c290854f0d9e0b844fd84ec8017208c0ad84410c421f6444788b111de2a9410f81690c8626740ee820111ea150c402887500161b343a58753066625d4125807901022f1c05682cb052212a403183b28017087c0054299889e329c00982148403188c60982a115a60b24106860e836f299430040ab807223cc0e98c3d01561c8405582e1104623c430f820100560ee4477827310b6125c09e8c6910ea08a414c88eb1a0a056c2a784ed0ea625d41258079056a06dc384819e856b0ed41ae4299827a0f72100c0ab104623c4100829910b5080617082b5077e0eec10083c90c3e0b0c1db83bb099e2acc2d585fa85870b84475815b13f9080629a853b0c820014081866902760aa40c98200856b187c19582b505f2150c2b082c311d50be628f85ff0f1227a462d83ae815723c405582f8879314741d7cc6511d502ae05583af14190ee633f821f0aba05642eb43af87fa0eba1d9c2330f9d0ebe1d78a65078a023c3bd84d7036d0ebe1d983b906bb0bec05a43578952144a17dc5f90cd204c4154851285f323c4139885b07fa230c108877a856b2a9415a864285ef0ff43764211831e17ac4d140ab8be2187c53289f707820f1c055808f064e27d4506403991e6074c61e803914ca08442f8862113ee15e4367821306ae077c0b18708842300e453286490af227dc108817102c61dea108c8f1141a19242a18a9d0426084447788f105ee2b0c04783af0ef50bde47582e1037a0b0e29084c113f613920dbc23d0bf500e62b2861f12fa192410988f104e6216c0db87b909520aac611827703be00e43bd427782e21dea0dbc2130cd204c40db81d903b605c458f42118cfe15bc4018d170c8900de1fe803683db0dd414441dd844a08a443a862305420a1c5698005182607b430741d38422233c61e88f111e609dc47781d30276083414c885b0b5e125c15580a304e20b0c47a81dd12290b0e30e8a1500ee143c6188a30853309cc47841d391e22834365887511e209dc477829905960a4415688f519ea074a14cc9f10cd109de13b827310b60a64568896313e6018214cc21f095210cc00542818b4e0b1c154866884ef28340b4c2ad02d1084661e88f1141a30f447888f3158a2a940e98915119e07740d382bf0f8e04ea0eecc3d11e21e1c4c589450b1a147c0c28193048a142433488eb0bc2221c14881d500f2020c0578805014604ec5db41d58bd21e2449d879312ea092c0a8895483a723c413983e110b506f609e81a482ff0f7c3ab417b832a01820a7c09108e504260958ced0cd103b610c86cb0246082a075c08d001d037611f81bd029d036610e80728033036400c887a812b06e40ee810a8033006404a83a301d90256010809510c209cc57a8844812b14bc0074021847e003a00cc0eb0a72008400c828d046e2114032817e8033008407583350032037404a80cd0202349c04782810f021904164409588aa02540ea40dd803214e40328861003e007406e8a1912c219ec0fa884481bb0cd40668101021202ba00cc0dd05f6007c00c857d0426075a06ec5430a720194430890b02f62114047890d0c1a074c0ea841f089623bc3198799131608442fc80dd07f607d2108c90b0a6e14e4161829116962eb447141d58f0231e414c41d3866a349c2fc8781078a117c1fb81f481d7008407581d5011e0a140e982110bf21e043cd841516ad084614385f1042107560bd8845054205fa0bdc007046e33641298cef02f615f20bfc861074609cc076c6ab121103ae31181d104ee24240328861011e15c40bf40218a7600840e880ed04760a840ea808f198e03ac2bf41d58a7615e465040ed8a76074413b8909000e21840ea832906ba15e40df805d03ee03b4066896702fd03b604a80ec83ab14ec0e88b57073a218413b8909011e0f1c00f867902fd0746229844116ad008629d81d1004207541ac844283ab025429d81d318f21e041ba8c7b16ae))))) (q (q (q (ReplayFast.packedGroup 6 0x14844a588c087c70f8c28f847d918210f61db860887c70ba441b830d82ee09ba174c321063e0c6c027804d009609dc0e988c107c60ba429087dd004609bc55f81670e690ba61b2835f061a0ba21f1c1d305822314190831f0636013c026804b0a86152c3ee8023151509c645e843d08fa20dc1f1839b06420c7c18d804f009a012c4b98477033609c43ee834705e20fdc21d83c506ba02642678735047205b43d4853909ed09c616088c506ca0d841af827088fb0e6c0e9847b833614fa23bc51f033510f64d288c085830b040e9883713ca07c439a43f593322302100c36306c208021bcc3850bbd0c1e09a8b5285f3256401189b913ca160c62b859d0779014e0a9819100a50b0616086bf11810b06190831f0636013c026804b058211ec18388bd12b21f72160c2c105f20de4323836306be107c51a8498860f0d8c17c835f05820de4323841f09321cfc4c58521117a0c1c10f88c9058e0a44661437986c60d941af860b0c3e188449e835d057a0de44d588b50f5a107c4c3864b0bfe15b429088bc85f30b040db88a905f210f43058621127a33f41ae819b07d60df41fa864b06aa0c3a21ec6470dde10f41ae42f98582187c32285430aba22f423d82f8836f06dc1ee8646858319fc45e847b061220dc1da85ff0f2211dc3a282c088f70c2441b8321063e0c6c027804d009614843ee817713ca008c23ccadd0e6911de558867f117a1e1c23b898b0a860de4324447786420c7c18d804f009a012c1b183650f0e1e3c4c5871d0ca62dcc30b852110da33cc3ee447580c212140cb85dc88cb100c09a844288bf146c4fd42f58c220bd20f3c61703cd036609880d8836f0ebc0db405780ae19a222dc3fd11851166247868a88ab123c22d4451891e11621c6c48f0719113e247848a889b123c244400b8976002a225c4b50015112625b800a888f12cc0054443897a002a09bc1370015049e093800a888311d4005443f887e002a21ec43d001510ee21d800a826b04d400543e387c6002a1f5c3eb0015100e201800a87170e2c0054387870e002a1c2c385001510ce23e800a884f11fc005440188f2002a1ffc47700150fee23d800a87070e0c00543f7888e002a1fac44d00150df61be800a87cf114400543df8d12002a1eec44900150f2633e800a87771a1c00543b98cee002a1dbc3f7001504be097800a876b1a0400543af87ea002a1bcc36306ca182c30e865311910af62b982bc86bb00340048734815719fc055430d964e17020dbc5f10c3e18840db40538336014a184c2771182074c13983e110a50be63508b7285d309dc2ff88c0858710ac5bb42c1883e2dda15dc40100150ae61b1836506be18344c741d383a6230413bc3ef115a09dc35f88c484ef0d8c1b2836114be2e2400588c9189a1ec43918999191e22a2138c54b09822ee2100cad5128a0f342f381c883bb0ff410041d383a623240ee84c1116a12fc1398853055a1c3c55d873484d70d8c1b085ff16ba0f320e9c1dd098222d42f08a990f5a261c139885303a6245445e41dd86c60d940ee88b50a3a07243ac87ad04e222f41398853043e05a44648d1f0ca619fc365826a83bb077445e82718a3e07244a28787122909ae30b886c83bb09cc42981d3843e068461d873483930d841b28506835f0c3418483c4833319a40c9819e8017002c10981a9134609da0b5c1fd00b5053e31385fa827f087c64d41098982155430884370212311c57f863909f61d5c17387a50f6e06bc0aa813e8213253449d8437075903ce0b2819112ad019619d82e90dfa0de2019c5e11919002e0058109107e2764478882300ca02240488805119e10dc01980f311de047e2a886930c7500ce084883f00ca02343bd811f11d600cc0a788ef0322074a0a7c109107e0194046877b023e23ac268888b001602444678089100a10dc0e480790066208c2a8863b0f3e2a444b288dd058212c415d82b9001a0d5427a41398322069208fc00b021220fc0328089100a024446789d911e2208c2aa843701e605ac47740f3821220fc032808d0ef6087c4d140659046002c07988eb0aaa0192079c109107e05dc12885f715ba0722032c0f30212019441f40f393b223c401980f3167903e609880b481e7147429088ef0cea087c0d38493032a16644b180608157087c3654065801618d4308857110e900ce084883f006603cc40240338066042441f88f500ca02441fe8bc9049d019646e800b13b223c430688cf086e0e4465b8b03159a01e4170824f0bee08944b88cb109ba13d447540338016042441f88f50c1a019442d83cb015618dc3cc811f006631d41f8819b027232ec1a540339046002c084883f1162223c3ec8225046e21d414b803301f1047e0058109107e276447888f50c1a208c05586370f3e1d3c1e5806510b622c444787d9027223ac2aa86cd02a2047a09cc8230016042441f806510b623d4458888f0fb205dc08fc9c5035221d410f803311dd02ae005841f086e053c4674065821220fc11a800b0156028c08f81390c161844306887511ea0a841358ceb00c904e6084883f046a32cc005811f100a02ac05388dd021209c441f411f821220fc079ccb1117d02ae084883f046a2d9c47a81dd0cde02ac40282c305220a84254887500c60ad40058109107e183441188b1111e1f6403c80910ef6233c09c8199086e) (q (ReplayFast.packedGroup 6 0x187c41a85ef128205b20a2c6210c3e17bc0a2800d00120b6427b863d02b205f613988a682b30564098800482db0bbc27b41598be60d5a0a2c5730d51044e507883a815b02b42d34099843e0b1a04bc94d009f10ac5f6404d88561f6a025c35f06c6012c026804f06360c7c19082c1118a025c4548277118205140e98837013210ac0e484990a3a1d043ee893b129a05dc0fc82e109ea13e42fb854304a201e41d6409986c20d8c13b88c1028a025c4548113115a290456a87870132245410041138582044c21983fb1192347c3d78715028a074c41b83210096013c18d831f009a09dc46081810fba04ec61d817d15bd044e1f5814503a620dc13b88c10132025c45482c1118a0c8418f831b009e0134025814f02b216641ba88c910da347c3d587af129a1c5451381810ffa1f74097811315bd056604c83eb026a02cc16580a50275053e1c381370015051613b88c1028a22d40a781590132025c45482c1118a0d8c1b2837f070a0b0c39f8ad5131619cc626834f076e23220acc09711520b04462815902da253410b88c90c1a347c67e87b1035e1d14161421781320b04462828b08ae12142a183410c1618d20acc2e102b207e616088c5012e22a4215840b0585056604c81f902b226b404b88a9058223140168535042d056604c809711520b0446285d508ae056410bc8c906ba183467e8441073e066c1f583d883f3026404b88a9058223141a983550baa177c01681971192183467e83eb0886104c22341c984ee230416088c5012e22a451a82c2835f066c1f5830e82db025c45482c1118a1cb43a086730586066c1f58385061d05160b683e1028a214a0b6c3e110a609dc4608273135e20da0a2c02304ee2304139883702ee064423c409984ee230416088c5012e22a4190831f0636013c026804b01320f7c45e81f90fba0ee4464860d1a3e33f43d689870bfe245423b8023077a0f6c184853517c620da04cc2c104ee230404b88a9118a0b0c39f898b1a3e23243a1898715aa19cc190831f0636013c026804b0cea22f40fc891508c61f7204bc3f5012e051445a816d05e602644a28181035d026610b88370132025c2fb836306be1cfc0e48498842f05b4179809703a606be0a9873482db025c2fa816d106e074c0a98bc30e6905b604b85f70bea17bc0a288b504e214740a9862f1749025e0a288b5012e053e0fc88bc812f025c1848836812f05b40a288b50582231404c836306ca025c28e82ed05e605f40d781c916ee1cfc4c58c4d1192053c19b41c981320b04462843105d106be179839d05ba1c840ac84e0812f05b40a288b50582231404c836306ca0d7c2ff87870f2225144c587450302313424c88c9083e10c401682830ffa0f6c1858097115a0f0c1c7826a82db06bc0b688bc835f05140fc88b482db05b41fe81c91192051445a809916ee1cfc4a2818105060c2441b8319012219ac0d741f98a421a840fc41c9858223141b18365189a1ec43a2809902da2dda0c0c51d039105b604c82c102da23120a2c2f10582231404c814502db107c2188a530ff905160b68837028a0bc40e9802309e2150c16088c501320d8c1b0835f16ee265c39f860b0bc62b545d68216828b074c13781450e6a074c0bc826e82db0bc413882b9119205b42fb817d030213d20b6c16d030210e2174caf30ff90ae604c82c1118a0d8c1b2836106be18344d5841f08620d1c3fe88ad012e2474448416d82da147c45e855b02ee286c51784d10c5e09420b6c26f02da1cd2138c2c1118a02641b1836106be17fc3c3879115aa1d1424c841f08621ff404b83c7071e0e6c10bc3cd115905f611c873481330b044628321063e0c6c027804d00960d8c1b2835f01320ee41ef88c9117a183468f82e902fa263c3d788370a8615442a58715103609c43ee417d813205f4190831f0636013c026804b0a421f741748837013205f428f830c83f30b04462836506be152c29085c082fb0eec460409988fa07e404c88b5058223140be83e30a3a22f41c282b902b217742428217084e206c464897b1a3d0ae61c283af03f20c64390840f082e1004358868482fb05f4100c3071179072626081c882fb0b044628099116a0d941af854b0d42170204cc1f9087622f417483e3106e0ebc178830d07060ae44568201103605f42d4856301321cd2100c2c1118a0d941af85510402170215cc3af05e20e0c1748837058223141cd834707f60f141fb88c901320d7415c8735099e150c0b684f6887707e41d782f10ab60e0c1ae83f7137e15a21c1c40f082e0f020fcc47f03f20ebc1c1838505e2111c2ad843b06b911fe1d7847f0c0a230223fc2c108fe22d428e84c103921d643d68d1f119207e41d78383070a111c005843b06ba166c332806f0bb911fe16088c503f20ebc1c18385088e002c20f843b06ba12940ac806f0baa19942a188c90c1a306468f43b7805a12041ae438387060fdc22341f9875e0b0446288bd076e0f8c174883703f2232468f82b90f5e150c2a88715103609c65bd82f116f907e645e83b705d220dc18688bd04e20edc45683e305d220dc0fc820184021dca0fcc8bd058223141b2835f0b822af42a185510406206c0be81d903be07e43328599026e01b400543b7916a11fc1db88c088ff0b0446288bd0a960f8c1b2835f0b8232743bb43b7876e181a1f1c3e3116a) (ReplayFast.packedGroup 6 0x2aa415c85ed172214b413882ea82df2104011883b0786334c545405988da2b544c58a9b079e0f4c0fd85e305fe2e442c3805902de0bdc29080a082df188c11b89c5050e05bc0b281750b3a051a085c261083e042c129852106ee128408b8a85106221043f982c50c46008c55d8d010b460d8a085c261083e0344216811b03f61284311837705ee08dc4b38d11138a05bc0b281750662042a129c253150a0bda130c3b70939096e236878715aa32941e582d50f221d144c5888518e62ccc5c382158b162fac0d9833d093210bc08e414d93162b5423685e704b60f3204fc3cb00ce0a5c1488215013e1e1c2ff82730a3a053204fc09f00ce11b456a825f153505360a6887b12b221da0a6c2f7046e2b7c0a6425b8bc2140c5c8425390f61fdc10f867f18050856033846d122a147c3c382151635027e139809e842b098465c409f80ce0a5c1e5829108da027c26d851d0bfe1e1c0fd8215029a0bda10ac945048a098458d414d8c4608dc4b38287029a17ec1d080910b9e094a0fdc83110e2030604883da813f027c4188871137621da04fc3cb0026028411b8623138a15c44f281770c5e2342033c0670796027c009827303f6183430b80c10bfe1e1c4c583e304fe2122060c51d0142147c28e80c1005e23f4055887683f7019c1e5809f002609cc53487ad130e17fc28e83f5014103060bb8215061606a2050c83b042a2102033c27300ce0304424860d16de028464f40c180ce027c3268257018217fc3c3898b16de30cc5a58aa70f2a182c43f821f136608dc4d1805b024a07ea060c067018202861c8809f08da29a43d587b10e462a6c647825b09fe1b12033c27f0722027c23683cb01421c7c39f87870bfe245428e82f90f561ec439182d51536323c12d84ff0b261b1430b8615150a10b41d48499093a019c16e42f9872211b46198a690cb22a1430a86130b2a140421680f517621cbc1d4849d00f2019c19d89b90fb9028613f8391013e11b41e58ad513162dbc16a8ca51536323c619865901422a142ca8501085a17fc3c4879112761d141d48499093a019c19d82b884ff027c139827f0f0e262c6198aa710620bde055884484ff095c2ff89150a3a211459b816b843e26cc33f85d7134605aa04fc273013e0bdc17c8849106611b413f86170c2a184c41880ab108a0bf456a898b1536323c32c809d05fe0c0c2c380590e0206540e9866908522aa4057874100f22c3217ec273013e0bdc17c884904fe185c41880ab108a184c30a860b106611b412b873f0f0e2aa42ff8b2d03a6328c420870103860af41818a4112ee1eb432c85b70932128420f842d022e34043f98a431926315c64c8045043a268a13fc273013e0bdc17c884910660e44236864d14d22dbc3d587b10e3e1cfc3c387230bfe2a6c647809d04b60bfc18186c50e0209fc20f8421085210b40e987f30a4a130c0958841151e02bc0a283bd0a5215d464c42f9872211b43068b3108562dbc3d8871f0e7e1c8c1d484991686323a13fc3910df20baa04fc2f7074611b41e5864d013e2b544c58b6f05aa323c61986590c2a184c06082ff0606161c17c8701150a074c2168339060a093c126807902ea248c17e831315220dbc18640c18c1a185c1ec409f8e3e0bdc1c8809f0c2e2a1421683ab00f20f6a04fc2f70f0e17fc39f871f072211b41e58a690f661eac3d886af0e460b5454d8c8f0142027c12d83030d8a1c0437d89d105d61084214842d03a60304298827f15090bae1d583a90932137419d82ea85ef09cc12b83f510760f2c1fe8bcb011e1da40c8815314e206944d982f7102605444228841165a153c29087870066298a1fbc3fd01690fd64f28ca9012219ac12a870917490f8e61983db012232a21edc57117f90f6660789c510fd0f0e420803710750ef62b38648876f019c24c43b388da28f21d6c3b506510d0610f8341074f0f7c163434187be0d021cec079188904f609e8c6880db01b4189438384e630d4425432986820ca21b2c1ef00b50d8e09d821d018a07b21b0c3df17190d7e1b785b517bd0d76216863a86af0e1418c40578c7e029c02b881c86ab054412a420f832a083a1a9c93b13d21af20d0c27310ce30ec0d08748868f0d1c1ab434f810e1d221a3c23d0e910b7619d82dc8687049c219800a839f087c252410188920d34005405f846e0b1c164813b00be04043158285138a27940e74341895204dc0024337817602f41604329858e0b24093813a8643077c0ec806b03ef04140fb431f86520cd42bd431b824e04dc030430f83e6194a186c74309310c2e10f88d486130e1418b41f783ee0182183c3df026e049c23a42f38e0a1dba085c0cd0216017460842f1873611ea177c4731795012e02583b285db012c1a142e9809615120f2c04b03c90b76025895a8587012c1d342c1809624e215cc04b179d0a2e0258766823b012c08e428380961c4a13bc04b0dad09c6025888c84df012c5e840f7809603da135c04b111109460258b10842f012c4cf420180961a3a0fcc04b14e5074e02586fe8393012c34e41af80962bea028c04b00a1060602586ac82db012c386415980961a620a2c16d02b20514310861f0bde003438484f082db05642f784de82b30514310815902ee25020acc1450c4218f4301886902b209cc1b94145828a188435f88690d51051652e81450c42))) (q (ReplayFast.packedGroup 6 0x11b41b48bb30e3e1ca449d898b12ea1e2412585ff0bca14045c841718c1a306a053c21104761df44f98143009a0f840bc801f00360ad405180a700c2004c28c817084b70aac3e3423b87c2329c00989f30cd20ff437284610b3e04ec4d141d1828601340a8884502d221ea0bac93114f105c60098175003e006c0b8823b07fa116c0e880f906220d341c6423b91aa234441d881f044b117c62d41d1826a0ebc05a41698dba29e20a1c9d9028604ac0b4808b07ed05a60a1804d0a56211c63588fb07c2130407e88e511ae0e440b48b5b0282058c4d988291212316c3a581d1055a0a844888d3510f907460a188d702d21c3c5ad4169828604ac1f0804d18d623ec07e88e5056a0284051813b176e12a4156826704d21c64488875d1211050e026852b108e31ac47d83e1098203f44728151101a050c43e816911ae14f41c88083056a29e436d86e31a6a25444888369055a08920b4c04d0a56211c1148c6b11f60f841d1816900f204240a08163136620a4351890882d30ff41fb81d101f20bec1548bc304b5050e02681430eda05a400d83fd056607420b4c04d02861db40b888290542203463588fb0a56211c07e88e507c2235c29e82b5044a08ec1b489110e4a05a449f8c5b121108ee07e88e511ae0e44026852b108e0274112846d06d22ebc1e74225826a100c112414384760a84026814315ae24b212dc8bb0a25089602680b50036028c09d815107c208941d383b507720eec484890f12221db43a8816711f5096628f82538b1a1aec2ff85e1130507ce20180b2833317fc0f988a0809b01340cc8004829b147c2ff87870f1224ec1298cdb069e236c0a6884a84a711b465c419980a20662112c2cb08c204ea10ac2690589074633480b482ff0f7c484404d809a06a410e82bf0a2505361b488108217103c226404d809a067c0cc82650589042620d88d6809b08f411d82350be608942fb83e1027617ac09182ab01460614057810b1712042427a804c821300742d5404d80f2084c10f814d009a023c44981090ed1053603c80871932003c084c7470d461d6a026c079041a084c10f820301360074026884510621ef4420881310761fcc423851b02fe04243368848809b0834109821f040601343f2887b139a235440588f91212056c260802f0496042436d890b128a19b435c404d829a234447d851f02fe0ee4336804d11f905fe28f817e829b1a8c28d881f105205340bfc65d0cc2004c2c38a38829b0ee433684911055042e09d8123014602bc03c84610426087c11a82250bee0f84085808f010e007427a814d121a212c47f86a31059053611a85eb030a084c10f820307c2053442288411026163428d82450a9e1d520a6c5eb030a084c10f823b044a0f840a6887b139a235447c861702b6130412586db09560e4407e88e2829b08ec1f0858d029a21dc46888070c2e05fc3c487ab03a20fcc15d8b9111bd074647d851f19e105fe49d80fd08060da446f414d87c2163411d82250d6a13043ab89e918b6205c40f86170d8a0e4407e8820821717ac0c2821d0426087c11e82350bee0f842d58769001e1d1c1a384f50b1a1d6c0bf86b481c310dc40540c184e61fcc4f2876119ce2d42050c4030169027e09a809107ed019e065828480b3098408e849c806f262c01b830317221c0430981d2806f193c255814d013d00861398015802a019c14f8297052211b432685fd00b200841c8825904be2a6c3968ad50e7e1e1c2ff80371276183421586c504c2127436182ea806f21fc01b880e804301640108067052e02843fb8801046e2bd2050ccbf10e22bcc1fe85f90de221aa04fc52d0606017e381816c80b3008400a8067052e0a44236864d0bfa097c02c842d1536161456a887f0e7e017c24e8459022e31fa02cc06704be096400a829d053e0a5c02c80c111b10166236860d0862016439f87410e862b544c5894d130e0f4c62686330bfe149c2d9850106060bcc2cb40598862183423682610932016456a898b150e32941e783d3189a06041cb88850e2e0854280837b0bfe0cfc49a40598f32293201bc12b006d008600a88490c1a019c148846d0b0a20ec0108841159e211410f82c5022e04ac33487f3041e257428e8a3480a30834334403781c20b1410f84588043136c00a88490c1a019c23683a30042008c01b8a8b083e150c319825f0f32028456a8bbe80430f2c00980a0802b019c1488297013e01642ff87910e8a1e1c56a810b13160a7414f801504a500661398830802b11b465286230156005413080510ede008446a80190c92074429285971722178c639402184c20e4463940158156188c20f8015101610b446a80190c91005609582c502760d8c062802101ce0054074410b80b217fc3c7871d0f221d1404f8067053a0a7c14b829108da096c1d9826106ee107c25085c90236150c68885430fee0cb440b854f10ee0514324405980b205440338297021605be12a8d0b0499016604f8067052e0a44236827304be0164368871f0e7e042c1fa839102de094c3118237138a15c4143814300f2006c0448cc51245094e43d81fb8cfe02620b7ca85085a127424c83ab0b7e16ec03c80d5039a15c4681410b88da019c1488297013e09cc12f80590e7e042c38f8259053a0a7c41987bd10620bdc12881c90a421bec442829b12ee1c8c3d6816f0722) (q (ReplayFast.packedGroup 6 0x9e413d81ad00950efe09a83c916a505f63ea817d10690ef64ec8846876f08341624235816a02bc1ea8bf280af08d402b43af80f20224491842d01810ad654885a107510ab60ad800504961b8c4a88ae30a3a0ebc1db82ad070a073e15a81ce876f0da44e482e104e60ece2028858875f100c1f8836914ed0e862aa815b0a290e5e0028864838b071423885b8857311b42c6836902ae046c38f8a910232262c3a18b91154e2aa414e82b887271afc46c416984260b3207fc0ff02d1022e04580c087070e0c4ec891087070e0c1c9439587e20d821c9c00510cd0dee28d8c1e86cf020c4fc412f825e03021b1c3fd162900e61cd8038829b084c0a6436180a6167a1a7c08d016906760ce82c0868f186434b433f87be0ab2060c9d9101a0014060433d800a216202ac283034d013602a8d230a32013456342c3800a1f0212fc3bf003a2f5a03ec39500fa0eaa0f5c2e704bd05ce50084ed0da613a42a682c3098a07aa0a6c17302990cee594814c8387070c695402b838600aa19cc5db02990c86190814c81db03b40a6433794b6053204ac09502990cb6266814c843308640a6431d94760532187c4d502990c36660814c837706ec0a6430b996a0532184c45d02990c1e0e18bf6860b2c8c0a641478386051a17ec7b90299082e105814c85f7200c0a642f98ff6053217bc79d02990bce59a814c85d729c40a642e9943e0532172c9cb02990b7e0e189e6807700ec0a640478386011a152c1c30afd06e60dc814c8427084c0a64045838601120dfc1c3037d091e0e1824683b7076c0a640418082053214dc5790299060e0e1818283b307640a641df83be0532133c56f0299058e0b1814c83eb18345aa40eb83ea03ac422407783fe01da129c6c9029907d6002886113b207d2075c9e501d6309c12a41d79212094c14d82670f3e2a440eb429b94962422133cc1d13362c82129c0fd1211075e12981d71215094e48484370106094c34f892311c5094e38d83ef11c5075e35f8908836b317c122415f836a05320abc42d08da0a6a028c0510d95000e0ab815f0005034e0eb814c817f066c02986e50b3d01d61c984690c2a0c7415285ff0b221e1c3c487911316103449d87450ad6099c4fc825304c212740ac86fb13a2004406980750d2a2dfc05f42dd8c262de2104c13506c20532034c4c10b1a1e1c3c7894513161c7457b818904b20c0403487070e061b6417485c10b860ddc10442d5847617fa15fc36f18590aee2d6814c854b0c3c2ff417382e606a2150c39105422a6a033c2a500cd0ad61c28403060e0ab4207800a85670a5c69742ad870a1192155c61f173d0aa643983a90b6e0dc401b871e85432fe4396429f801a002416d415382a60b7a14dc99506d10a0e4d1805a84ff15442e14271898e14ca136ccab145103ee23780fa806f11b44c58ad51722096432c85e50bc600dc1e64269845e0a5c54b4267990a09840d7421b885618ca053c21b029901c618b834b062a01c4053426584060dbc51042518252094212fc4c105c60a0a05ec2970179030606087f484b7320c426425988d22f12129c421075107ae1d4839507260b020f4c1eb03d1093630b827b04660cda032c20700c908ee3c9878912ea27a43464231840e2a8a108c521042101a62c683010e0e1c0c1188a890b8601a41b881c9053e09ba118c5470aa62cbc5e2816c842f23340108856802b20bc00a883c842b050c431421182b613b20cec46706cd00ae2f7802b0c8a1bbc2bf405180a209b20c9c195034d05360028815029a064c5e08255049a02340ce41b7876a06da093c127094e0b1a086c419021a11320e8cb9d18e506862c482c0833b08e43a341698b8605a42e0419384e6204a0bac23119c105c60a2864682d301a413b411d88d218543e98c8504c215ac08e414d93b220a207ec2bb07761822070c9e50a56345412a40cf86320f9400940bd98aa00fa05cc369010625b2053c01d0169018e2018308809b146400f8690809702f405c8216809327244e38914800b001412d802f8276069a002c04d0326067433482150009003e48a854f13dd00160c98669031e06140a180a7009a0f8415a8079003608ec14884a9055a0014007802f069e1c2416d859d06620c9c12c851916ad00be254806305420ab4148804d033a06140a1815107c200bc0b98049019e19fc02583b4819f0f840a18185052201340ce82ad054200bc024825902a2033c485860d02e21aec07040cf809a067414882ad054200bc02481510682033c2158170819f013412181930cd206740c7814307c2203c07e821080930ab40d08142805f090c0c98669009a06740c78185028605441f08183019e05a433f817507c2050c33f802f04a60742007c26505420ab4148804d0036063c0c2814307c205340248c3507f2186c129867f001d012615082ad0522050c1f0884b1062210430b851d0d7617fc4228789068219fc4a68049109105360c782a1055a0a440c28143009a0f840bb884b1062185c35d88450682053407e883c82d323f443f851d02d105d6486888102ea2452025c04b04b221ea025c2290c2e092c35d86db0dc61f9444d880b104e0ccc4c5895100962a5c0f38657139206c4172423b809a064c334819d0589053642583a30b0a0534424867f108908460a8867f0422068448986c903050846216817111ce) (ReplayFast.packedGroup 6 0x682160c417127a191432389e506b207c42ce82a4844b00e4093838b01d60bbc112851b03c60b0419288488583001401c8127071603ac1778225105e146c2a781e30982105c49e805106fa08bc160883b07fa10940a88439002624543c4878f13d21c7427282e106220dbc2e08587088e065c2204447800a04c46384439927a0e6c5e183ff033e05243b443ff927a105c10e813b032e0ffa212c039071603ac00782ee8583089441987bd0a36153c260842d122a2bac3c38789130e05540ae894512760d4c13881eb00fa0b8c63b82c085df00e41c580eb024e10fc6848005087e218c0f1815b18b6089c3a9874f12ea1e7c125898900f2020c48788d71382105c49e83f701f20bbc33481970bb210e4220438b800a087c217837b847a0b1a0f1c0050256078c075854f03b60dec045838b084a097a1c5c22510920e2c41d437b83b6001409581e301d610fc4878d090a9e056c62d874f06f61e7c03c8bdb07ee235a21fc4131495076e09584170592076c22e41e3843e10bc11e82ca839701e421683c109ce072c48f828a8397045c08d80d5015e07340e5809d03c6113a192c555064910ce00283b2884b054457543ff8866110a18cc31908b60c4a11eca8d00a9063e0c7823d189e1ac207dc5e301f50f960c2826287af2f0435b43d3810e1db21e7c92114650f06078846f15350e9e1718352871710ac11541c38dde19140e186468713062c22043878c8a1bbc29a82a486c30d8401c42418dde09021bec0c31061049e1dc838706fa10ec09382c8870f109c09d83b9058e0df60cb83b9026d082e1dc813504150d7e1c38464829f109c22b400b87aa04bc1dc83eb029e002c224819706fa10fc221835f0fa90dfe4ec890e86cb02a40f943618a4203aa045c08b07ed0d5e097808901410d0621b814b8a962cfa033c42f1912052c0334105820a0cfa0f7c21f077207ba178c12f07720a6e15382c884170b3416482b10415025611f809483bf0a6c0ef42b7854e1102157c19708850aae5e182de80730f4c1e78038853f121469841ab843e06aa143c51f0b1a2454593827e83db07b4062806083df00b42ee814b0716019a09bc13716c1076e10e81968387070c06841d98f9a0302021c339056e07ba00bc1db03b2005c0214283826a0f7c0054067805a065c03381fa832717dc44e87f8831b239c09a840303e602745a480d985fe0c52023c3eb026a07cc02980a5032604ec0cf818d00c20e1c06c80471a6e0d6c1eb844a84bf022412a420f8be6191a0ffc23f0ed107ee016842f088107be0af8286837f001c5f483651875064e0028c9b135e07bc212805a82a7064c334406382a617342e58341074e07fc4d9828300c506ae09782cc832f0ac4157806082a70e141ef89ac820b100c050825f06ad02b643282731091019e2f7840d06be0a7c01e404d801219fc49e802d08820ac424282af1912018201cc3611081003619a805d037e019a004c0090c4219fc322800d0cfe087c16682c7020a01342ee820f007101360cb81ab0e32018201cc3890ba62874030400d936619fc01c870b032a00340268060801b087c33f81fb020a0b32004c0090cfe0aac0a9800c801319fc05682ab0012054e1bf856d15d902b64ec859d02a60b6c3b68327072a117c1df4039877e19fc1ff8bbd0782114c1f286450aba00e45028021015a157a01cc039088e0bc21f2c67f0782114c5de83ff077e187c004800d07ca157c01080bf0ec90f9633f80ac87832ef41df83ff1852192c32387210ada17bc2f883c1053e0f9422fca050042145c453445d82560b3222dc3f10025116601d80e88373022c23940ff8b1a1e643d0894513161c740c48a1101fe221a04ac1b9012a032414644478222111a22bc5870875115604380b483bf01040ef444f872222141e84077888a01dc22140e381123392068c0d108a9026e068809a808f0344023404381a2010a066c0d10199030607180c081d303a406040e581ca0302073c0e701810f9e1f380c0887f10fc06041218242030201dc03b0181021e04380c08127024c060412d825a0302095c12b0181022604480c08083010406040c981920302063c0c70181031606280c0889b193422c44478c9a113a1c1c6670705111632f83828887198c1c144418cc20e0a21dc6650705109e213838287730ee41c144398b4a0e0a15bc2b707050ac61588382855f0abc1c14433890e0e0a0c5c18b07050a9e1538382805b00b41c1442f8cea0e0a20cc65b0705105e3368382882719c41c1440d8c4e0e0a1afc62507050ce63148382844316dc1af404d84420132001c15b00050cae19583388423153c108440b828a34020bdcbc102f5025611f80948803008c44e43218806053a037c06f06410ffe4ec88e887f705e45a343cd93b20f321fcc3ff07050fd63368c1707050fce1e589b103520fbe09d812319ed0f8e4ec88d687b3044405943d587f60e0a1e9c9d911f502fe1fe80be879f07c44f2875a84f7087c1ef827a80eb108403a436184e6001442e417b8426034a038c8e500a6066c64589b1080a040c038836102f62f9a1e6c2bb191633921e4c22f0e21033e06783128787239c010886485cb111406041c185ca084c0e080d2855b020c1564063870a018c2ee81ab034d0c6e18d83eb016909ee09a82cc84030b8c173820084f3130c2a484e68097)))) (q (q (ReplayFast.packedGroup 6 0xdbc286849f04c503362aa808313aa254c62240b793b20dfc05b88d71212087c02682ab07360b7c00986e4816f0dfc4ec803912120efc1de806b0106056c10a822714c202e436d88e50dce087c33f800f00a226c44d983f310fa0b7c0c2801b19a101ae035807381d601c61ef81aa80d70ef4035837f001e276410a82270072056c51487a5025625d4622838900f2003c30680390aaa10ac1d28585098226c4081406b81d6010e10f867f08b900ae15d877c801f01c409380430862003c01583cd007201ac11580ea80d710bc0354043801e038c015402d811e1da2015c071001e049c01c802b0862010c109822b01d610bc016861106fa0a9c163402d886232b4016404380560ef405b80d70b6201c4318800f042601cc43e8339054e03b418482fd0826042409886690246235c021815f0bf20a1417b80cd063e005a039c00f024e01c401c822900e6104c46b82130862152c31d879f0e9e1e943538121022e054c0028213181605440cf812501a6092406d412184260fdc20d8163035101ce5258071001e049c21880390a9618ec3d187450f3e1d3c3cc89450dce085446b814911ae084c4e08073022e04c4334819702a613046058151033e06140fe850b0a1210ec17f8221093501ce10983f7024201ca0a4c00f042600e428d81a901aa04860b1841a81af026407540b7810601c409384310c62003c090887d054e03b4209842f14da0bf431d81170cd21e940af86a7050a02dc06b412180e200e4007809901d6152c041877f01270544049407385960a440cf81a1016500ae038800f007201cc090802b085e03ac2e8812b021621c415382fc824300ac209810d91ae042e095808a80e700e4038800f024e10ac039810b005610bc0a580ea8217003c01c851d005a0d82039c3a3001e01c43188127077a00ac209842f14da084c09582fd05220a9c0cb841910fa00ec03983810216050c40c80b705e9042e01d812b08b2030422883d308220524175406f866e0aec3bc406b9782084c18282cd054e065c037806b02f614ec0e0410799ca0aec4a74071801e0ba40384093842606a2038c07102520dfa03bc40f00ed01c60078067882e05a41828131032d00b601680a700cd012e109845c80670a2c273402b8426041a007c071001e00cc01c804b0056049c1b180eb06c2024c59e89888123024406a88cd07e2040e08180b48123024404683951199024e0498ca9012203561fb8669041a054a049c54f085a17fc3c387930f121e4456a86d5127627a41a9874500fa0b8417382e3080a239c1d789230fda0d540e54071807200cc090842f01d6153c025836104be05443a6803304be00ac607404b801e00cc015809301d603540388413009501c6019800f0056024c07580d50c06012e10a890f0096235c048838a8097049c4c4879f15220014019800f0746012c43e807106720a9c11b828907960e443e6810d16120e0c03c818b0531012e09389890f461d143cf8a910f322b54199822f0c2210c401c87e9113e00cc00783a300e20e441b58435068e0744149804a81ab00cc09084131991024e01989d9043e14ac0d4402b8066003c0938417127a1914323804d06b200ac1c382a508821114158810b0126070c5d68239156a1672019c127038e00cc0ce88490072035404c83610649067606a8033038e003c0938039009a0d842ff87870f261e243c886d50e8a105c028837d000a20bc02688450a9e067441d83fd044906764f4893b15aa08bc41987bd085a01f41a982e105ce0b8c202883d0722248c1a381cb02aa067206ac1c70066076c42480390aaa0d8c4228361025600142ff87890f1e253438e803f10620ce415383b7058a080c10e85c303da161c0ff8383010e08d204cc42f013100ce06a803902b6071c007831106c203ac2a78033159e04a600280ac81ab076c0e3800f009a0d8401c815b024e03ac2a782730bfe0b0c3c987890f221e3c11d86d513d21d1438e8083010201ec16b821109ce08c42628129079e046406a81af040a07320fdc00510ad071e1de82c1038e10fc01c815b001e049c4878215044e0adc46b842310fa0ce415381fb01d626243d2897507b2092a211c8d7086215540ad8c7d07b301e41c5c9c107ee040e081813b02a5071e21f82c1077a04ac0e383898116235a0e3c12b121e00e42aa815b024e10ac1c4887d054e0b1431d820302761e9406286d5038e0a121c4c90f024e10ac10a8227007215543f4889f02b6003c3088c6d0c7201e403f80850f321e7c54883a50bce130c26283a90d3602d4100870713620c0c2114363801e0c46016821f00cd0b0620b82c100a221f2160c1db077a08a400786bf056e0b0446b42ef811e1e0a160c9c104490ade01c815b001e049c1d1829f8172078e47289b103c5089649e8417017e111c0cb8389088619a41ec806083c7066c096ccbd07e50486083821d0276065c09082c8820f0b1c166812d032d024e4f2809318561672049c0930b3903d619c82a7056e110c16482c7020e129a04cc09905620a7c0cb400f80721304093800503c60e2c075854f0a360bbc11282c101ea003c0a88915064a1e2446c89e917ba0d8a0d0c09d07c903d628d854f098210b448a8aeb064a1e1c3c4879102aa05743f688a310ca2b544a2893b06a61d140c4807d05c60dac0948701035e03d41e0846b0602) (q (ReplayFast.packedGroup 6 0x1d941ca806902a202340b74033811e0174019883b036e2122019c08f1092017401983ad105d00ce047884900ba0ed4419801b001e00a42d88361080604d402880b31062027414b8033003a20f41c885ff01221e1a047c05d0072006c01485b106c2153c0ad8135014201e416a405d80ba023c002882e811f006c01485b106c200e42a7808f03f6056c57585ff01aa01e411d408f8072006c2d8802906c2056c2a7800f0bfe1e244f4821105c233ec3c38ad515d60b0c03a81f90e020c0c6478432811b003c00d858d005216c41b080390a9e185c14b81b512f2061466540698036003c01485b106c200e42a781e117c20814103874b0e9e25144c58777048a2a2412e837104dd017600780290042006c2d883610072153c2ff878913d233ec02e87bd00cb20f4034801d880a0fc41ca801d02050176139802993b200a2019c0390036003c14b81b5004e0232014c029074600cc02e808f001e183400d803915fa1e7c3a7854f0b1a130428d8b93185e2e3c272815d00c9017610a80290066003c306801b00722bf43f4889f00ba023e0708033042a00a41d1800f0c1a006c01c8afd0f4a25d41de8227073a0e2a014c0290066235c007860d00721fa444f8215011e02c41de80b7017f04d4201834f0eda14ac09c40b7801e183400d803915fa1e644c584c1172630bc443817502aa057410382508163089c066408f842a235c019800f0c1a006c01c8afd0fd2227c2c2805d03c500ce01980e10066243c0db889f0fd208541de80b1001e089c01c815b0746050c1fe80bf0716239403c808f0836092c16f81910db604ec10681a51316048c1238c33016621f43e6810f050902c6007801b007227ac3c28c5b06ee0dc4102874b128a262c122825d04dd00ce664803281231b9c1998ad5155a09a411983d1035a04ca046c0390036146c260822f001e185c2a78899036a2fc43d587af030e1b1438a81ea810314ac4e2403391ae08544878029001e00e41de815b044e020c12586db0dce00cc1da813500a202840f9887d013602746288be88067006c01c83bd00520854113815b11ae020c12586e1127e316c14f4029806603f43c6800f006604bc00d80290c1a00e457e87a512ea0ef410a8227073a0282019c9d9021600ca02ec00f0f421c743cf874f0f32262c4a2801b0c1a00e42a7858d0982146c6058a110312170c2e08259038900a601480fd121e00a4021c3b507ce04bc1af8031868a07ca014c10b005200cc4f286bf006100ce3c680288063253c66a4029877a003c0188029008600e40ad801b000a276409587e911ae0854472822700ba092c007846d0072056c00d854f00f201fc04280af013a1f3454d80e70e5a2b544bb841f13d202c439f87ad023a00ca014c039077a056c007801b0a9e27ac2c684c117c21e141bb83710e96081456a894513162bdc01482d304b209bc040830108da2e4407d81e481031c0438381d30392184c2388a108063006c01c851b008600e400d851b077a056c007854f000a276409588d7042a2394113846d00ba092c03c80af013a1f3454d80e701821ccc56a841f00621b5439f84990b7e073202ec46d113e04ac36d86e315aa1d146478a9b15520bfc04e8037015e161c2ba83d28087066c1e589b10259006e075827b01d6017400d80430102033c007899b0f461d143cc898b0862183412180b70122008423682c304ea2dac130856b03021baa040c03900ba010c067800f04da1614216801b001e183401c855501e6023412a81510e4e0b8407981f10101023604683950ec9033e02e801b001e087c00281f100f6219401088e707e2028e4d1859e8087006c05180430112003c01c8c2b04aa0594654866b0ae229ec5d487710e120cc4193859d05660f141f48a04816f00e4136800e8147003c02e803900861554306842b0036325c28e821b0f32262c044825502a21c9c17087a30e8a087c3418c2b01e6020620287648087006c021808919a901764ec8cc90037006c00fc27b01d5006e02e801b108a020401c800f14521e7c3a78555001e00e4002821f105e06a416f802102a2007c41e86cd0809020600d8845109201ee10f800500d7013433f837a80370174007806b007201ec14780eb04e60e8400d81fa80f701ac02e80eb04e6003c03d8009072d01ee002803902b6003c05185ff0f1227a450b82d105c22bac2ab84c104f21e443a2879312ea1e1c1998273058602b433f80ab043e0df440c861714f234d41568079010201ec1c781fb049a0e6414883c717aa0b2a051c273001e00e428e80090146219200dc3fd043e040c16f801b035101ae02e806b108a02dc067800f00721554550879f130e17fc01c851d08060e141ef81cf067d033e02e806b016e00e42aa8845001e183410f8005105e008441e80cf192e07d441d841f0371033e01c851d072a06a400f8404816f01ac4228043109102c62148557074d022e04581fa80d701ac02e40a3837a063c0c1848d01460fb2035c00504e6037a02ec9d900ba0ef403580b7042a089c484827b001e00e430680cd11ae266c3d28975188a01e406a405d80d602dc10a8143121209ec01c84c1077a003c3068227019a235c10f855502b6266c21887990f4a1e7c3d186e7128a25d43a78745138226cc02a8c4509d60b7c0c2805d00f20b8437282ef0162033c17f8117013a) (ReplayFast.packedGroup 6 0xe0df800281e72fec00140ed827e000a071c323000503860c9800281bf33cc00140db9292000a06bc9bb00050356187800281a7100400140cf82e2000a066cc6b0005030e64d80028177318400140b7828a000a05acabb000502ce61d80028163075400140ab857a000a053c4950005008e0118002813f0db4001409584fa000a049c4d3000502461fd8002811f270c001408d8816000a043c37300050216434800280ff315c001407d9372000a039c969000501be4a0800280130024265406b95be000a034c9af000501962b08002809713d4001404182ce000a01dc179000500e62778002805b13c4001402b89e6000a013c0090a4500962688002803f159c001401b82ee000a00bc1dd0005003e0a680028013136c001c9d90006006c109833b13461db2001c009000607ec00182730012006c41d83370055000e00280b7001e000c00d83d7105e0084109883d07362f0c035400980060e8c00b8009000a00ec007801f007214842ff87870dce006c0168025004e0b0c3de8aad008100b6007801f0072000c29085ff0f221d14016842d06d61e2449d8b750f1e1c743c3898b003601d40258a8113b609dc0d789df04d615340e9404b803600ec00f8039000614842ff8789127600b42168b7504b60194020c33710d6338a01dc00f003e00e400185210bfe1e443a2802d085a0dac3c4893b16ea01f44f48787131625141b3808319be0eac58385e70ad600ec12b82c317d60bb432a8a8103d204f4061403b803e00e4290802d0006003c2ff8787131610b43c887450f1224ec0418b070ad60ec417083ab0bce337c1b4836706d62dd403e89e9128a01045f582ed0caa07a414e83b2805b0014007801f00762e2c01c85210bfe1e1c01686171616006c07187bd00c900b601d801b00961ef400d803b0096007c01c85210bfe2e2c3c4893b005a2a7c032c00f003e000c01080390a4201942ff404b866e0224435824e808f007441e402d807600b403c801b07b620c4109833b0c4602543b480890ae100ee00d8093001e007c01c80030a4217fc3c380410076185c585804700361e244f4893b131609cc36982e102560bf4148889903320eca023c003003e00e4290800f00ea185c2ff878913d224ec3c3807f010a092450089b7040205ca01dc01f0082006c016803b008e0544025884d042606ec0ef88a705ca032409582fd08b20dd2025c273003d011e01c8003003e14842ff8789127627e466f8a9f13d21e4c4ba8a010da605b4173822d0495010613982c2807704ac00f8079003609cc17e884d06ea00ec07c8d07125e0302016c5b1003e17f400780030036113402540298c8e0b94120401f80060e8c0234017801e18341d180030072011c25c80168007000c016802907c5000e4ec8029003604d400180ab121d000e014801b079a0ef43f4889f042a0104041806910fa007c0078297044e00e42a58bff05ea1e643d28333131625d413481e705ba000a034c02900360f341de80410106003c1098215044e183409a80390432017457e87a512ea1aca020c0290036003c318813500960bf413d805d052229b4020887d126e1e644c58899080601a2020c13505fa084c0a1804105460dd41e9831b007607646834029805a00a4037801b01c60242014c07300de04bc00d802905fa084c13d8253108a0284046808710621da41ba803b05e50236148801b03e6028408780870ed2023c185407380de04bc00d80b1005301bc039800f00520232047c00f007206140da8190811b006c037808f07ce0232047c06f0036041a037c06f005a023c048c83b04e607ea047c02d00de32a2046c3b5012101be046801b041203ac1b080390682006c03781350155023604f80b5011a023c00780390a9607d2046c08d06c1027e00d8437016501761dd817e800729e405d8002805b023c4ec801b001e00e409a80a1005a029c02e841a805b04d4050809f0036003c01c80b5019a00b402ec05d152a0baa066c005016f006c1098273061a06a2053c0a7121d02d600d80b3826a02c609480ab876a05a2053c3b5087a0f7417c4091841e338a020c09505e618b431580410fa900a63068028811f03ac046c1350209005e004804701d6005c00d80a7063a0cec035c9a30ed1005e00d80a70856003c01c8253095a14740a940098012006c4e680eb002e0c74424401784ce005a004c06b00362734075801b001e0014432867f001208f4182406b84e6011e4ec804711ae023400d82130c62003c03585b1067611341ca804b12361bcc472408d842a1fa403580390982003c306801b0a96146c07f821a80d7006c10980eb136606a40a0833b0ed901a609580b507a601760c882ea802f0bec33f80ab0656012c1828169026207dc00b404780360174023821313b20cec196876c80bb0e4c46b4047801e001400d8213008e0f341de805d080e26c444f87e9042a0ae4095823d0589017600d821306760d2c4d182da808f03ac1bf8143014e01aa019c203050d00a65678038803700cc014803900362294007403380ba00cc0348047013e2362023c06900ba00cc00d80290b620d8401c83a30a9e04d41ab8403069e028403c8cff181e011c2ff87870f122b5449d89e902c20b840c6406980ba00c61da8137026a00c202ec05d00662794002876a80bb00cc0078029004227940f882cf0dea))) (q (q (ReplayFast.packedGroup 6 0x4d40018000803b002c1dc8135080600041ea84490202007456540198012002c484805d004e006400940038142000c04d40118022004c07580278016100c000833f070a12bc141840f15950046005840301d60e141ef80108037002410a80df017a21f200cc38507d600461a18063090a0de2005c9d90012002c00880d711b2243c000801b01da038464080e301d6036c025807905c20122008c00b0252243a005c0050016000400888e50032035c46b83910862020443e861101ae235c00d80690186023c106854301e601d45a64019877a085400b800f044e235c05c836902a22a440d4879f043e2624075400b800210c400580ed0032003a005c005002e00042188011001e009c417885910ae020c580800b09c61794075824b043e25aa013c001001e10c4008802704e60052008c011121e00a4094401180520044000801711ae0ef4041800f07e608540a8822704961b7c3cf899b131202640eb402987e20fbc0614011800210c40078011004f026400cc00b01d50046004843107e218345a280eb043e02cc051400b823e0022000c9d900220d5c008812f0002243c00c800b07720ca41b282b1059100660078009025e08540a1803b04f607cc1e589090f9a0d9406680bd021e069443e8125050900060948011000a002403880eb001e154428f8403025e009400c8b8b0002021c0d4820302760cbc21383b908910066004800f00e203ac28f8403025e00641dc82f104e61154418803f0b3e1e8402089a30e3a2c5c101813b032e053c13f40198012003c03880eb017a0064004800f00e203ac097802d00660152008c089004e243c1de800f02860024095810d10c600a4484803d113e1fa45478055040604ec077804310fa0114004804f0f3e18441c883c909922c04548842b139e00443d0871d0aa2214401a85c304621a542c78158808b23944d88cf6806b0024308804f0f421c743cf8a910f4a1b543cc8ad50aa210ac1c889cf16020f2461b8011098e13fc27e81cd166600d42e240438012015409d82b1018a0a140668125034900f62c2803b91ca00de06683f28053087c06681a8804f0014013800f015a0014004842b0052047c0754029843e06a44d180b30ed209cc04340278256009412b808a804b005c08940238036011403585f700950036006804100760cc2006c00901920cd4011800d0276068c02d81470445008e064862d066a009406e823f03da08740cf8147051900264ec800880430084067400987c2002200ec3b9081a0fe419082ae8013008c00e8009017d008e00481350046009a00ec05f0012007402181350047005c01180b50136028200ec05f007a00dc01480ad002e002413981ef10ae003c0758083086e2fb43cf8a9112ca007442c403d815a183401b8029002e002401e80eb04e6003c00e840310ae154442c85bd00f2040a01ec00904f500de01e88490052005c41d8437001207bc075800f168200da01ec0291092005c41d8437001229343cf8a91006f04d400b883b01420d24023402d85460eda014c009004f04bc20184550b3e010409c400980be0022010c0bb14dd00260048029004d002602f80370042218c1de8227002e235c016887d00ca185c14b839118661ecc3d587b10d5e1b1439182690466323c0d883030e0a0022016c03700420ef4013804d1212218c00b88d7007a2394236802d02ae0da45d9811902361c7c442898b053a2f4a016c051007a239401180b50156005c46b812b151e014c20f8641012a00b41e982e1015e0274150405380e61f5403080cd162d00f601180b500a61db201bc0d5004f005c01088d7121e01b401b8311121219a4007804f0aa21e643cf87a115aa2a4438e801711ae10ac011801d11ca0e444e78b0905c201e4057809d16920bfc181803d06261bdc2c3836f0ebe009c2e0406d804201b203ac2e1009501b6487801711ae1614032c01d11c9008602f8020808b01f44f2807f05b1008601080450053019420b80b7017603d40144065806e19a400b8023016a0074032809b015d019620b80b701520ac40888442808b005c010804510ae2194417801d10b20e4401b866904a60004215831101d6013c2a887990f3e30dc56a8a910a2a273c49182e100f202bc04e87cd1692039417f806d06260d441c64045803a008413980ad013203ac01b8669001e154441e8017107610ac01180650e5a1d043ba83c1008a0d741b5879f1522273c49182e100f202bc04e8b4905fe221401e8313040a0afa022c023006e005c41d80650e5a02d404c80eb0cd2003c2a8883d085627fc4e7892305c201e4057809d0f9a2d2407380c105fe0d6c036804480cb02640758097001d00de0c580a68043017c065804d002e008442b87c1109e20bc00e8859015600dc075809f012601940be403781d617fc03a80370f0d027e01180b50156213c00b885701aa013420480370e3e0da409582e5151e01840438b16806f11b41c880eb15aa323c5d082ff006e027455484290e821d0c49d82b51246220c1c6409388da0e4405b8649013e107c17082a880430084139804680bf279403e801b00fe0b640494037806e0c0c2c5805e80c3011403080c701d1032e065802300d2006c0c8804b01a60b62044c08900f9032e00b801d002a085c1e1858514ed0296316839f083a048c052848301960452053c195014d) (ReplayFast.packedGroup 4 0x21344ba893b14f20da40a8885907fe06a2008c0090002002c20b80510006076c28f85b100ce02dc41d882f106210b448a87870f221e3c4c386e70e8a1c7413880150022190c00980d1146e0d3418c4015845e03bc14a80f107ca00ba009c009066a01da008c0090f7a20cc2a1806f081226841018205047a06cc59582ca80170024005800f0006163428f8025122a1e1c3c4878f128a262c49d871d002209cc1b48083067a272405883f105c2036428340118012163428f8001016e005441783f10ab220c40288011050219040688091066a10540ff80e3060e00aa008c009000202dc046864916320294544813b06de06a401c8318801700240958001001e000c2c6851f016e2a3c02a8203004a24543c387890f1e25144c5893b0e3a0b4c12c85c30b8e150c2a3855306de19240e98319083e1c0417089cf07520c045e6400381d60024000801f02d5000600580fd0002333c00140018012002c00081350006035c008820b07720a6c00e8ca9002610dc01380eb0aa2006443e88e50c220e4431c879f1522100c050898106290066004800b0416035c00e8013004e03ac2a88001195210dc20180090a3e030c13283168023000c06b8011079a006c00c40118012004428f80090186003c1018ce88023002406b80108007005c00280090016)) (q (ReplayFast.packedGroup 3 0x1d92001c0050012002c1de800d0006005c46b85b10002105c431822703b6003c47280b902a206a458b81a5027608340cb805b01e6048c003802b0136143c11a843a801f00240008417016e0ffc0d3823d00aa07f4220400d8012003c00583bd00061634431801711ae089c44f87e9000200dc472846d07220ae4010812b151e0154101813b01de003443e83f50c2e0a5c3d987ab0f621ebc44886c50dd21abc3a2871d09fe141455682691552170c0d680f708420162006c009000204ac5478055043a02dc00681ed010a08fc048876c8017001400b80090002002c00181db082e014400880250106245413987930f12) (ReplayFast.packedGroup 1 0x276400080310012000400180d700f633240f880eb1952279448a87891276008c53d8057075e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401419 : (runProg 6 (evenMask 217) (s2401419,get4 s2401419 0) p2401419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h28 h30 h44 h58 h59 h64 h73 h76 h84 h92 h94 h96 h100 h116 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401419 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3971,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1177,(R u100 Z2266 100),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z457,Z4064,Z457,Z457⟩,Z1485,Z2420,(R u96 Z3306 96)⟩,⟨⟨(R u71 Z733 71),Z4158,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1787 u36 36),Z2600,Z3644⟩,⟨Z910,(R u100 Z2050 100),Z2803,Z3837⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4009,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u84 Z1227 84),Z2330,(R u121 Z3137 121)⟩,⟨⟨Z512,Z4098,Z512,Z512⟩,(R u96 Z1580 96),(R (R Z2460 u44 44) u64 64),Z3333⟩,⟨(R u96 Z787 96),(R u37 Z1880 37),Z2658,Z3708⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z2112 u73 73),Z2841,Z3877⟩⟩,⟨⟨⟨Z293,Z4028,Z293,Z293⟩,(R Z1282 u73 73),Z2361,Z3198⟩,⟨⟨(R Z621 u5 5),Z4126,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 Z1642 96),(R u57 Z2490 57),Z3469⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u101 Z2745 101),Z3759⟩,⟨(R Z1075 u69 69),(R Z2164 u122 122),(R Z2880 u64 64),Z3905⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4046,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1358,Z2380,(R Z3259 u123 123)⟩,⟨⟨Z696,Z4142,Z696,Z696⟩,Z1712,Z2551,Z3568⟩,⟨(R Z887 u20 20),(R u37 (R u7 Z1971 7) 37),Z2784,Z3801⟩,⟨Z1129,(R Z2222 u123 123),(R u57 Z2923 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1203 u20 20) u32 32),Z2276,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R u76 Z478 76),Z4086,(R u76 Z478 76),(R u76 Z478 76)⟩,(R Z1496 u94 94),Z2430,(R u96 Z3310 96)⟩,⟨⟨(R u71 Z742 71),Z4162,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1845 100),(R Z2616 u59 59),Z3661⟩,⟨Z935,(R u100 Z2056 100),Z2807,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1242 57),Z2340,(R u121 Z3144 121)⟩,⟨⟨(R Z545 u73 73),Z4114,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u96 Z1584 96),Z2472,Z3341⟩,⟨(R u76 Z795 76),(R u101 Z1891 101),(R u37 Z2706 37),Z3715⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R Z2138 u44 44) u58 58),Z2853,Z3881⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4032,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u28 Z1302 28),Z2367,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z635,Z4130,Z635,Z635⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u57 Z2503 57),Z3495⟩,⟨(R u65 Z851 65),Z1931,Z2760,Z3773⟩,⟨(R Z1100 u30 30),(R Z2169 u122 122),(R Z2885 u64 64),Z3912⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4051,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1384,Z2385,Z3291⟩,⟨⟨(R Z702 u94 94),Z4146,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1734 u36 36),(R Z2565 u58 58),Z3579⟩,⟨Z895,(R u101 (R u71 Z1997 71) 101),Z2791,Z3820⟩,⟨(R u7 Z1146 7),(R u76 Z2253 76),(R u57 Z2927 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1217 96),(R u101 Z2307 101),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z482 76),Z4090,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1553,Z2437,Z3319⟩,⟨⟨(R u71 Z749 71),Z4166,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 (R Z1866 u68 68) 100),(R (R Z2641 u116 116) u123 123),Z3668⟩,⟨(R u84 Z947 84),(R u57 Z2067 57),Z2815,Z3863⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,(R u57 Z1251 57),Z2345,Z3158⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z4118,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,(R u96 Z1589 96),Z2477,Z3385⟩,⟨(R u96 (R u76 Z801 76) 96),(R u101 Z1898 101),(R u37 Z2719 37),Z3722⟩,⟨Z1032,(R (R Z2143 u44 44) u58 58),Z2859,Z3885⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4037,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1338 u92 92) u122 122),Z2371,Z3231⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3527⟩,⟨Z864,(R u101 Z1935 101),Z2768,Z3780⟩,⟨Z1106,(R (R Z2194 u44 44) u59 59),Z2900,Z3919⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1392 u92 92) u123 123),Z2392,(R u96 Z3297 96)⟩,⟨⟨(R u7 Z710 7),Z4150,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1752 100),(R (R Z2588 u116 116) u122 122),Z3593⟩,⟨(R u84 Z902 84),Z2025,Z2795,Z3825⟩,⟨(R u71 Z1163 71),(R u100 (R u76 Z2258 76) 100),(R u121 Z2940 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1222 96),(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,Z1568,(R (R Z2456 u44 44) u64 64),Z3325⟩,⟨Z762,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R Z2646 u123 123),Z3690⟩,⟨Z958,Z2086,Z2833,Z3873⟩⟩,⟨⟨⟨Z285,Z4024,Z285,Z285⟩,(R u121 Z1270 121),Z2349,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z602,Z4122,Z602,Z602⟩,Z1597,Z2485,Z3443⟩,⟨Z811,Z1905,(R u101 Z2734 101),Z3754⟩,⟨Z1054,Z2150,Z2869,Z3901⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4042,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u28 Z1342 28),Z2376,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z677 u30 30),Z4138,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u101 (R u65 Z1692 65) 101),Z2537,Z3551⟩,⟨Z881,(R u101 Z1939 101),Z2776,Z3787⟩,⟨(R Z1124 u94 94),(R Z2217 u123 123),(R Z2908 u116 116),Z3925⟩⟩,⟨⟨⟨Z440,Z4060,Z440,Z440⟩,(R Z1469 u30 30),Z2412,Z3302⟩,⟨⟨(R u7 Z720 7),Z4154,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1756,(R (R Z2593 u116 116) u122 122),Z3632⟩,⟨(R u84 Z906 84),(R Z2033 u36 36),Z2799,Z3829⟩,⟨(R u71 Z1171 71),(R u76 Z2262 76),(R u121 Z2944 121),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3972,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R u100 (R u76 Z2267 76) 100),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1487,Z2421,Z3307⟩,⟨⟨(R u71 Z736 71),Z4159,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1788 u36 36),Z2606,Z3645⟩,⟨Z915,Z2051,Z2804,Z3840⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,(R u96 Z1228 96),Z2332,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z525 76),Z4099,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u96 Z1581 96),(R (R Z2461 u44 44) u64 64),Z3335⟩,⟨(R u96 (R u76 Z790 76) 96),(R u37 (R Z1888 u5 5) 37),(R (R Z2671 u20 20) u36 36),Z3710⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z2117,Z2843,Z3878⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4029,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1288,Z2362,(R Z3205 u122 122)⟩,⟨⟨(R Z625 u5 5),Z4127,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1652 96),(R u57 Z2493 57),Z3470⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),Z2753,Z3760⟩,⟨Z1076,(R Z2166 u122 122),(R Z2881 u64 64),Z3906⟩⟩,⟨⟨⟨Z334,Z4047,Z334,Z334⟩,(R Z1367 u59 59),Z2381,(R Z3260 u123 123)⟩,⟨⟨(R Z699 u94 94),Z4143,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1729,Z2557,Z3569⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1973 7) 37),Z2786,Z3805⟩,⟨(R u7 Z1132 7),Z2250,(R u57 Z2924 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1209 84),(R u37 Z2291 37),Z3105⟩,⟨⟨(R u76 Z479 76),Z4087,(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1497 u94 94),Z2432,Z3311⟩,⟨⟨(R u71 Z745 71),Z4163,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1846 100),(R Z2618 u59 59),Z3663⟩,⟨(R Z940 u20 20),Z2057,Z2808,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1244 57),Z2341,(R u121 Z3149 121)⟩,⟨⟨(R u76 Z576 76),Z4115,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u96 Z1585 96),Z2473,Z3372⟩,⟨(R u96 (R u76 Z796 76) 96),(R u101 Z1892 101),(R u37 Z2710 37),Z3716⟩,⟨Z1023,(R (R Z2140 u44 44) u58 58),Z2855,Z3882⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4033,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1313 u30 30) u58 58),Z2368,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z641,Z4131,Z641,Z641⟩,(R u96 (R Z1657 u92 92) 96),Z2511,Z3505⟩,⟨(R u65 Z853 65),(R u101 Z1932 101),Z2764,Z3775⟩,⟨(R Z1101 u30 30),Z2170,Z2887,Z3913⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4052,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1389 u92 92) u123 123),Z2386,Z3292⟩,⟨⟨(R Z703 u94 94),Z4147,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1735 u36 36),(R Z2566 u58 58),Z3581⟩,⟨Z897,(R u101 (R u71 Z1999 71) 101),Z2792,Z3822⟩,⟨(R u7 Z1149 7),(R u100 Z2254 100),(R u57 Z2928 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 (R u84 Z1219 84) 96),(R u101 Z2310 101),(R u57 Z3116 57)⟩,⟨⟨Z483,Z4091,Z483,Z483⟩,Z1564,Z2439,Z3321⟩,⟨⟨(R u71 Z751 71),Z4167,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R Z2642 u116 116) u123 123),Z3670⟩,⟨(R u84 Z948 84),(R u57 Z2070 57),Z2817,Z3864⟩⟩,⟨⟨⟨Z264,Z4020,Z264,Z264⟩,(R u57 Z1253 57),Z2346,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z4119,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,Z1590,Z2482,Z3386⟩,⟨(R u76 Z802 76),(R u101 Z1899 101),Z2722,Z3724⟩,⟨(R Z1046 u5 5),Z2144,Z2860,Z3886⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4039,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1339 u94 94) u122 122),Z2372,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z653,Z4135,Z653,Z653⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3528⟩,⟨Z869,(R u101 Z1936 101),Z2769,Z3783⟩,⟨Z1109,(R (R Z2195 u44 44) u59 59),Z2901,Z3920⟩⟩,⟨⟨⟨(R Z386 u68 68),Z4057,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u28 Z1398 28),Z2404,Z3298⟩,⟨⟨(R u7 Z713 7),Z4151,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1753 100),(R (R Z2589 u116 116) u122 122),Z3596⟩,⟨(R u84 Z903 84),Z2026,Z2796,Z3826⟩,⟨(R u71 Z1165 71),(R u76 Z2259 76),(R u121 Z2941 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1223 96),(R u101 Z2320 101),(R u57 Z3124 57)⟩,⟨⟨(R Z491 u73 73),Z4095,(R Z491 u73 73),(R Z491 u73 73)⟩,Z1569,(R Z2457 u44 44),Z3327⟩,⟨Z773,(R u37 Z1873 37),Z2648,Z3691⟩,⟨Z969,(R u121 Z2093 121),Z2834,Z3874⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,(R u121 Z1274 121),Z2356,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4123,Z605,Z605⟩,Z1598,Z2486,Z3445⟩,⟨(R u1 Z817 1),(R u37 Z1906 37),(R u101 Z2736 101),Z3756⟩,⟨Z1058,Z2154,Z2871,Z3902⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4043,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u28 Z1344 28),Z2377,Z3241⟩,⟨⟨(R Z678 u30 30),Z4139,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3563⟩,⟨Z882,(R u101 Z1940 101),Z2780,Z3789⟩,⟨(R Z1126 u94 94),(R Z2219 u123 123),Z2909,Z3926⟩⟩,⟨⟨⟨Z446,Z4061,Z446,Z446⟩,(R Z1470 u30 30),Z2414,(R u96 Z3303 96)⟩,⟨⟨(R u7 Z722 7),Z4155,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1758,Z2594,Z3633⟩,⟨Z907,(R Z2034 u36 36),Z2800,Z3830⟩,⟨(R u71 Z1172 71),(R u100 Z2263 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3973,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1186,(R u76 Z2268 76),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,(R Z1494 u94 94),Z2424,(R u96 Z3308 96)⟩,⟨⟨(R u71 Z739 71),Z4160,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1799 100),Z2610,Z3649⟩,⟨Z917,(R u100 Z2054 100),Z2805,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1235,Z2333,(R u121 Z3142 121)⟩,⟨⟨(R u76 Z526 76),Z4100,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u96 Z1582 96),Z2462,Z3337⟩,⟨(R u76 Z791 76),(R u101 Z1889 101),Z2700,Z3712⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z2126,Z2847,Z3879⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4030,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 Z1291 28),Z2365,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u57 Z2497 57),Z3486⟩,⟨(R u65 Z845 65),(R u37 Z1912 37),Z2754,Z3762⟩,⟨Z1077,(R Z2167 u122 122),(R Z2883 u64 64),Z3907⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4048,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1378,Z2382,(R Z3262 u123 123)⟩,⟨⟨Z700,Z4144,Z700,Z700⟩,Z1730,(R Z2562 u58 58),Z3570⟩,⟨(R u84 Z892 84),(R u37 (R u7 Z1974 7) 37),Z2788,Z3806⟩,⟨(R u7 Z1137 7),(R u100 Z2251 100),(R u57 Z2925 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3977,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 (R u84 Z1213 84) 96),Z2299,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z480 76),Z4088,(R u76 Z480 76),(R u76 Z480 76)⟩,(R Z1498 u94 94),Z2434,Z3317⟩,⟨⟨(R u71 Z746 71),Z4164,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1849 100),(R Z2620 u59 59),Z3665⟩,⟨(R u84 Z944 84),Z2061,Z2811,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1245 57),Z2342,(R u121 Z3150 121)⟩,⟨⟨(R u76 Z579 76),Z4116,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u96 Z1586 96),Z2475,Z3382⟩,⟨(R u96 Z798 96),(R u101 Z1895 101),(R u37 Z2712 37),Z3718⟩,⟨Z1025,(R (R Z2141 u44 44) u58 58),Z2856,Z3883⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4034,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2369,Z3211⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4132,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u121 Z2516 121),Z3519⟩,⟨(R u65 Z856 65),(R u101 Z1933 101),Z2765,Z3776⟩,⟨(R Z1102 u30 30),(R (R Z2191 u44 44) u59 59),Z2889,Z3914⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4054,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1390 u92 92) u123 123),Z2388,(R u96 Z3294 96)⟩,⟨⟨(R Z704 u94 94),Z4148,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u100 Z1749 100),(R Z2567 u58 58),Z3589⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),Z2793,Z3823⟩,⟨(R u71 Z1158 71),(R u76 Z2256 76),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1220 84),(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,Z1565,Z2444,Z3322⟩,⟨Z754,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R Z2644 u116 116) u123 123),Z3677⟩,⟨(R u84 Z950 84),(R u57 Z2074 57),Z2824,Z3866⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4021,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1265 121),Z2347,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z4120,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,Z1592,Z2483,Z3388⟩,⟨(R u96 (R u76 Z803 76) 96),(R u101 Z1901 101),(R u101 Z2729 101),Z3733⟩,⟨Z1051,Z2145,Z2862,Z3897⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4040,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2374,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z663,Z4136,Z663,Z663⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3534⟩,⟨Z871,(R u101 Z1937 101),Z2771,Z3784⟩,⟨Z1112,Z2203,(R Z2906 u116 116),Z3922⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4058,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z2409,(R u96 Z3299 96)⟩,⟨⟨(R u7 Z714 7),Z4152,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1754 100),(R (R Z2591 u116 116) u122 122),Z3613⟩,⟨(R u84 Z904 84),Z2027,Z2797,Z3827⟩,⟨(R u71 Z1167 71),(R u100 Z2260 100),(R u121 Z2942 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4007,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 (R u84 Z1225 84) 96),Z2325,(R u121 Z3132 121)⟩,⟨⟨Z493,Z4096,Z493,Z493⟩,Z1571,(R (R Z2458 u44 44) u64 64),Z3328⟩,⟨(R (R Z779 u12 12) u32 32),(R u37 Z1875 37),Z2649,Z3703⟩,⟨(R u84 Z997 84),(R u121 Z2096 121),Z2837,Z3875⟩⟩,⟨⟨⟨Z288,Z4026,Z288,Z288⟩,(R u121 Z1276 121),Z2358,Z3186⟩,⟨⟨Z609,Z4124,Z609,Z609⟩,Z1605,Z2487,Z3449⟩,⟨(R u1 Z821 1),(R u37 Z1907 37),(R u101 Z2740 101),Z3757⟩,⟨Z1060,Z2156,Z2875,Z3903⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1346 28),Z2378,Z3246⟩,⟨⟨Z685,Z4140,Z685,Z685⟩,(R u101 (R u65 Z1703 65) 101),Z2544,Z3564⟩,⟨Z883,(R u101 Z1941 101),Z2781,Z3791⟩,⟨(R Z1127 u94 94),(R Z2220 u123 123),(R Z2910 u116 116),Z3927⟩⟩,⟨⟨⟨Z447,Z4062,Z447,Z447⟩,(R Z1471 u30 30),Z2415,Z3304⟩,⟨⟨(R u7 Z723 7),Z4156,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1763,Z2595,Z3635⟩,⟨Z908,(R u100 Z2048 100),Z2801,Z3833⟩,⟨(R u71 Z1174 71),(R u100 (R u76 Z2264 76) 100),Z3052,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1198,(R u100 (R u76 Z2269 76) 100),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u76 Z477 76),Z4084,(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1495 u94 94),Z2427,(R u96 Z3309 96)⟩,⟨⟨(R u71 Z740 71),Z4161,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1817,(R Z2615 u59 59),Z3651⟩,⟨Z932,(R u100 Z2055 100),Z2806,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4013,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1239 57),Z2335,(R u121 Z3143 121)⟩,⟨⟨(R u76 Z529 76),Z4102,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u96 Z1583 96),Z2463,Z3339⟩,⟨(R u96 Z794 96),(R u101 Z1890 101),(R u37 Z2703 37),Z3713⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z2135,Z2850,Z3880⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4031,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1296,Z2366,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z629,Z4129,Z629,Z629⟩,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u57 Z2499 57),Z3488⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z2757,Z3763⟩,⟨(R Z1098 u30 30),(R Z2168 u122 122),(R Z2884 u64 64),Z3908⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4049,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1379,Z2383,(R Z3263 u123 123)⟩,⟨⟨(R Z701 u94 94),Z4145,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1732,(R Z2563 u58 58),Z3572⟩,⟨(R u84 Z894 84),(R u101 (R u71 Z1988 71) 101),Z2790,Z3816⟩,⟨(R u7 Z1145 7),Z2252,(R u57 Z2926 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z3978,(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,(R u84 Z1215 84),(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z481 76),Z4089,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1499,Z2435,Z3318⟩,⟨⟨(R u71 Z748 71),Z4165,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R u100 Z1865 100) u116 116),Z2639,Z3666⟩,⟨(R u84 Z945 84),Z2064,Z2813,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4017,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1248 57),Z2344,Z3155⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4117,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R u96 Z1588 96),Z2476,Z3384⟩,⟨(R u96 Z800 96),(R u101 Z1896 101),(R u37 Z2716 37),Z3719⟩,⟨Z1028,(R Z2142 u58 58),Z2858,Z3884⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4036,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2370,Z3226⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4133,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1659,(R u121 Z2519 121),Z3524⟩,⟨Z859,(R u101 Z1934 101),Z2766,Z3778⟩,⟨Z1103,(R (R Z2193 u44 44) u59 59),Z2899,Z3918⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1391 u92 92) u123 123),Z2389,Z3295⟩,⟨⟨Z705,Z4149,Z705,Z705⟩,(R u100 Z1750 100),Z2586,Z3591⟩,⟨(R u84 Z901 84),Z2011,Z2794,Z3824⟩,⟨(R u71 Z1161 71),(R u100 Z2257 100),(R u121 Z2939 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1221 84),(R u101 Z2313 101),(R u57 Z3118 57)⟩,⟨⟨Z485,Z4093,Z485,Z485⟩,Z1566,Z2450,Z3324⟩,⟨Z758,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R Z2645 u116 116) u123 123),Z3689⟩,⟨(R u84 Z952 84),(R u57 Z2076 57),Z2829,Z3868⟩⟩,⟨⟨⟨Z284,Z4023,Z284,Z284⟩,(R u121 Z1268 121),Z2348,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,Z1594,Z2484,Z3390⟩,⟨(R u96 Z804 96),(R u101 (R Z1904 u69 69) 101),(R u101 Z2732 101),Z3752⟩,⟨Z1053,Z2148,Z2865,Z3898⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4041,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1341,Z2375,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z675 u30 30),Z4137,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3545⟩,⟨Z873,(R u101 Z1938 101),Z2772,Z3786⟩,⟨(R Z1123 u94 94),Z2214,(R Z2907 u116 116),Z3924⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4059,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,Z2411,(R u96 Z3300 96)⟩,⟨⟨(R u7 Z716 7),Z4153,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1755,(R Z2592 u122 122),Z3620⟩,⟨(R u84 Z905 84),Z2031,Z2798,Z3828⟩,⟨(R u71 Z1169 71),Z2261,(R u121 Z2943 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 (R u84 Z1226 84) 96),Z2329,(R u121 Z3136 121)⟩,⟨⟨Z509,Z4097,Z509,Z509⟩,Z1572,(R Z2459 u64 64),Z3331⟩,⟨(R (R Z783 u12 12) u32 32),(R u37 Z1879 37),Z2652,Z3707⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u121 Z2102 121),Z2839,Z3876⟩⟩,⟨⟨⟨Z290,Z4027,Z290,Z290⟩,(R u121 Z1279 121),Z2359,Z3187⟩,⟨⟨(R Z620 u5 5),Z4125,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 Z1641 96),Z2488,Z3458⟩,⟨Z833,(R u37 Z1908 37),(R u101 Z2742 101),Z3758⟩,⟨(R Z1072 u69 69),Z2161,Z2878,Z3904⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4045,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1347 28),Z2379,(R Z3258 u123 123)⟩,⟨⟨Z691,Z4141,Z691,Z691⟩,(R u101 (R u65 Z1704 65) 101),Z2545,Z3566⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),Z2783,Z3793⟩,⟨(R Z1128 u94 94),(R Z2221 u123 123),(R Z2911 u116 116),Z3928⟩⟩,⟨⟨⟨Z450,Z4063,Z450,Z450⟩,Z1473,Z2418,(R u96 Z3305 96)⟩,⟨⟨(R u7 Z725 7),Z4157,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1765,Z2597,Z3642⟩,⟨Z909,(R u100 Z2049 100),Z2802,Z3835⟩,⟨(R u71 Z1175 71),(R u76 Z2265 76),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401419 ok2401419)
