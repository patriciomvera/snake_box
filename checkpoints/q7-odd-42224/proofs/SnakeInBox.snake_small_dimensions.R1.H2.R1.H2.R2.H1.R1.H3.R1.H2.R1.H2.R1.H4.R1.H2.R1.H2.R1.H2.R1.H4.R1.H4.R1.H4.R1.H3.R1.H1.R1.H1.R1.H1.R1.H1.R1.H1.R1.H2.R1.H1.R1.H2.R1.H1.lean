import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2448948 : Store4 := (node (node (node (node (node (lf 286725) (lf 105015642742935) (lf 2023651) (lf 286725)) (node (lf 30238247673875) (lf 14362935495) (lf 3326223) (lf 30238247673875)) (node (lf 1008894837821472912) (lf 14832853203) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103915460010125) (lf 9076870068535266394310) (lf 103915460010125) (lf 103915460010125))) (node (node (lf 13221798021) (lf 138551351550124) (lf 2056315) (lf 13221798021)) (node (lf 1253401) (lf 1925325) (lf 3244399) (lf 1253401)) (node (lf 29140078338053) (lf 69825364451415) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226795) (lf 1908965) (lf 12819226795) (lf 12819226795))) (node (node (lf 148437157003280) (lf 140200686117039) (lf 8389492828) (lf 148437157003280)) (node (lf 6241394709) (lf 15101206733) (lf 125356405981236) (lf 6241394709)) (node (lf 8412526040113556504708) (lf 53332622934048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953460909) (lf 15906676909) (lf 12953460909) (lf 12953460909))) (node (node (lf 14027202705) (lf 106115624304816) (lf 1148555360443678942) (lf 14027202705)) (node (lf 4362346527) (lf 9076798002144061571270) (lf 1884262) (lf 4362346527)) (node (lf 15637733513) (lf 15369789603) (lf 15637733513) (lf 15637733513)) (node (lf 12282388643) (lf 1144045712696983726) (lf 12282388643) (lf 12282388643)))) (node (node (node (lf 1335443) (lf 1107989974220161174) (lf 2056403) (lf 1335443)) (node (lf 47832447049751) (lf 468418346611163144) (lf 3326247) (lf 47832447049751)) (node (lf 3615787041520735256611) (lf 68725987057755) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 8707709976289488486540) (lf 9076870068535266164902) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 1188989885118226436) (lf 4362592303) (lf 1024123) (lf 1188989885118226436)) (node (lf 88520954929289) (lf 7315628109) (lf 3187075) (lf 88520954929289)) (node (lf 10773348923200854310916) (lf 12913288357382577635358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040583343) (lf 16040960235) (lf 16040583343) (lf 16040583343))) (node (node (lf 11678236816) (lf 864796144030826654) (lf 139105000063164) (lf 11678236816)) (node (lf 6375612447) (lf 14027399313) (lf 1490998) (lf 6375612447)) (node (lf 1324087980348203042) (lf 123710025113761) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1450129) (lf 139104127393965) (lf 1450129) (lf 1450129))) (node (node (lf 10134659219) (lf 106115489988768) (lf 1148553160883421374) (lf 10134659219)) (node (lf 6510092321) (lf 9076798002144061472918) (lf 138553766936676) (lf 6510092321)) (node (lf 127555161342116) (lf 486445941139456036) (lf 127555161342116) (lf 127555161342116)) (node (lf 3557179412) (lf 130857723298000) (lf 3557179412) (lf 3557179412)))) (node (node (node (lf 2508919334607006007301) (lf 67074370453546) (lf 1728691) (lf 2508919334607006007301)) (node (lf 100615985504407) (lf 114912455614601) (lf 3195211) (lf 100615985504407)) (node (lf 15235063971) (lf 8389369933) (lf 15235063971) (lf 15235063971)) (node (lf 4228259887) (lf 7047274569) (lf 4228259887) (lf 4228259887))) (node (node (lf 10268844169) (lf 69823350956079) (lf 17114833147) (lf 10268844169)) (node (lf 972865490711134356) (lf 14832738501) (lf 109961363914776) (lf 972865490711134356)) (node (lf 125906229436579) (lf 140202833862815) (lf 125906229436579) (lf 125906229436579)) (node (lf 1369121227842879504) (lf 68726792429645) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 5435957257) (lf 35738356162593) (lf 69826438225983) (lf 5435957257)) (node (lf 12819112095) (lf 5839151123) (lf 138551351017536) (lf 12819112095)) (node (lf 12282355879) (lf 1013431976714764448) (lf 12282355879) (lf 12282355879)) (node (lf 434227) (lf 1648386740300103726) (lf 434227) (lf 434227))) (node (node (lf 29138736029715) (lf 112713432342661) (lf 3252619) (lf 29138736029715)) (node (lf 53330676293649) (lf 119311441666201) (lf 53330676293649) (lf 53330676293649)) (node (lf 3020251171) (lf 1044961022799544484) (lf 3020251171) (lf 3020251171)) (node (lf 103366241173652) (lf 129757943038128) (lf 103366241173652) (lf 103366241173652)))) (node (node (node (lf 10000375941) (lf 139101174472885) (lf 17114783927) (lf 10000375941)) (node (lf 118209782210711) (lf 8560262142083443769480) (lf 3211615) (lf 118209782210711)) (node (lf 8338730055520019054755) (lf 138553297944780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 15638257865) (lf 11879702695) (lf 11879702695))) (node (node (lf 3020005381) (lf 8523341855) (lf 17114816731) (lf 3020005381)) (node (lf 221203) (lf 15906480269) (lf 1409068) (lf 221203)) (node (lf 12148056197) (lf 1144037465621479582) (lf 12148056197) (lf 12148056197)) (node (lf 1450159) (lf 16980484331) (lf 1450159) (lf 1450159))) (node (node (lf 10805715081) (lf 35738289045536) (lf 69826371108926) (lf 10805715081)) (node (lf 12819095703) (lf 51682885648454) (lf 139651399532616) (lf 12819095703)) (node (lf 1035927981531652258) (lf 6913040483) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 417827) (lf 17114718439) (lf 417827) (lf 417827))) (node (node (lf 3556941829) (lf 1630279) (lf 3162383) (lf 3556941829)) (node (lf 106113677861009) (lf 119311374549144) (lf 106113677861009) (lf 106113677861009)) (node (lf 26941055131685) (lf 495453140528414790) (lf 26941055131685) (lf 26941055131685)) (node (lf 34088551858214) (lf 811059) (lf 34088551858214) (lf 34088551858214))))) (node (node (node (node (lf 141839281831940) (lf 135802505322663) (lf 2023635) (lf 141839281831940)) (node (lf 30238650343447) (lf 15436677319) (lf 3178789) (lf 30238650343447)) (node (lf 2617548835) (lf 16846135515) (lf 2617548835) (lf 2617548835)) (node (lf 6936768500368374268044) (lf 9076870068535266394278) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 1122313) (lf 138551150149804) (lf 8523849851) (lf 1122313)) (node (lf 17593863946260) (lf 15705260236) (lf 3309935) (lf 17593863946260)) (node (lf 55528894341157) (lf 52232909938719) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040452267) (lf 15638241481) (lf 16040452267) (lf 16040452267))) (node (node (lf 1302673) (lf 140200686117023) (lf 139105067180221) (lf 1302673)) (node (lf 2214846491) (lf 14027432081) (lf 138550545711156) (lf 2214846491)) (node (lf 1368103) (lf 53332622835744) (lf 1368103) (lf 1368103)) (node (lf 11879686289) (lf 16980484301) (lf 11879686289) (lf 11879686289))) (node (node (lf 7674638256168252833928) (lf 106115624304800) (lf 1148555360443678910) (lf 7674638256168252833928)) (node (lf 35736342749209) (lf 8191327264458147414166) (lf 2064508) (lf 35736342749209)) (node (lf 11879620745) (lf 15772475619) (lf 11879620745) (lf 11879620745)) (node (lf 12282388627) (lf 16040960209) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 10872832132) (lf 1107986125593821334) (lf 2056371) (lf 10872832132)) (node (lf 87421443301523) (lf 468418346611146760) (lf 3178801) (lf 87421443301523)) (node (lf 11208532131) (lf 8389369947) (lf 11208532131) (lf 11208532131)) (node (lf 8707709976289488437388) (lf 1908841) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 9731907717) (lf 4362592287) (lf 8523833451) (lf 9731907717)) (node (lf 88520954912905) (lf 14027432133) (lf 3219847) (lf 88520954912905)) (node (lf 11611185315) (lf 140202833862875) (lf 11611185315) (lf 11611185315)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033))) (node (node (lf 1187857) (lf 1144019871287591070) (lf 139104999932092) (lf 1187857)) (node (lf 6375596059) (lf 15101206673) (lf 138550679928886) (lf 6375596059)) (node (lf 1324114368627269666) (lf 123709890961617) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12953460881) (lf 1957999) (lf 12953460881) (lf 12953460881))) (node (node (lf 14161191059) (lf 1613893) (lf 3162371) (lf 14161191059)) (node (lf 35736342700049) (lf 9076798001593970114710) (lf 139653278580836) (lf 35736342700049)) (node (lf 127554490237064) (lf 468429893160960036) (lf 127554490237064) (lf 127554490237064)) (node (lf 29140413874196) (lf 130857723297968) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 10000343173) (lf 67074370453530) (lf 1126035161941164210) (lf 10000343173)) (node (lf 118209782161559) (lf 8560262142083443769540) (lf 3244363) (lf 118209782161559)) (node (lf 11476983971) (lf 139103322218715) (lf 11476983971) (lf 11476983971)) (node (lf 7449485359) (lf 7047258185) (lf 7449485359) (lf 7449485359))) (node (node (lf 13490069641) (lf 4228309039) (lf 16980599019) (lf 13490069641)) (node (lf 972861642219094152) (lf 15906480325) (lf 1245208) (lf 972861642219094152)) (node (lf 12148121765) (lf 140202699612375) (lf 12148121765) (lf 12148121765)) (node (lf 106114751783085) (lf 68726792429613) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 3288604689) (lf 35738289045536) (lf 69827176546398) (lf 3288604689)) (node (lf 14966595743) (lf 14698602707) (lf 1638472) (lf 14966595743)) (node (lf 15503581351) (lf 1013431976714698912) (lf 15503581351) (lf 15503581351)) (node (lf 3557187619) (lf 16040943847) (lf 3557187619) (lf 3557187619))) (node (node (lf 3556941843) (lf 125907571875973) (lf 3285391) (lf 3556941843)) (node (lf 106113677910169) (lf 123709622395033) (lf 106113677910169) (lf 106113677910169)) (node (lf 7181017131) (lf 1062977070777794724) (lf 7181017131) (lf 7181017131)) (node (lf 99517749035156) (lf 1007699) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 11074117765) (lf 139101174472877) (lf 16577781975) (lf 11074117765)) (node (lf 819742003801809042) (lf 8560262142083443753096) (lf 3277151) (lf 819742003801809042)) (node (lf 1351717) (lf 1826911) (lf 1351717) (lf 1351717)) (node (lf 12819243183) (lf 1908967) (lf 12819243183) (lf 12819243183))) (node (node (lf 112711552868493) (lf 106115691372719) (lf 2072701) (lf 112711552868493)) (node (lf 745499) (lf 1712209) (lf 100067638165556) (lf 745499)) (node (lf 15369412773) (lf 1144036915530088606) (lf 15369412773) (lf 15369412773)) (node (lf 12953460909) (lf 15906726061) (lf 12953460909) (lf 12953460909))) (node (node (lf 11879456905) (lf 4362469408) (lf 140204578824383) (lf 11879456905)) (node (lf 14966579351) (lf 51682885648406) (lf 1753174) (lf 14966579351)) (node (lf 11208532105) (lf 6913024035) (lf 11208532105) (lf 11208532105)) (node (lf 12282405043) (lf 16040911023) (lf 12282405043) (lf 12282405043))) (node (node (lf 99516071190675) (lf 56630687899719) (lf 3211535) (lf 99516071190675)) (node (lf 123705863905425) (lf 123159866572952) (lf 123705863905425) (lf 123705863905425)) (node (lf 59926672416811) (lf 495453140528414758) (lf 59926672416811) (lf 59926672416811)) (node (lf 34088551858198) (lf 679987) (lf 34088551858198) (lf 34088551858198))))) (node (node (node (node (lf 1204357) (lf 855784546461073558) (lf 2023603) (lf 1204357)) (node (lf 47832447000599) (lf 15436792007) (lf 3227943) (lf 47832447000599)) (node (lf 2885984291) (lf 9224371956933029675162) (lf 2885984291) (lf 2885984291)) (node (lf 8707709976289488486564) (lf 8781695141208057757862) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 40133852209157) (lf 1564735) (lf 8389615723) (lf 40133852209157)) (node (lf 17593863946248) (lf 1679437) (lf 3342703) (lf 17593863946248)) (node (lf 55528357404677) (lf 69825364418591) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819226791) (lf 1908937) (lf 12819226791) (lf 12819226791))) (node (node (lf 1433745) (lf 140200551833775) (lf 139104127525053) (lf 1433745)) (node (lf 2214846487) (lf 15101206729) (lf 105565330604086) (lf 2214846487)) (node (lf 56628540137507) (lf 53332488618016) (lf 56628540137507) (lf 56628540137507)) (node (lf 12953460881) (lf 16980484269) (lf 12953460881) (lf 12953460881))) (node (node (lf 1543675923) (lf 869299194305052832) (lf 1148555360443547838) (lf 1543675923)) (node (lf 4362346521) (lf 9076798002144061571222) (lf 2080894) (lf 4362346521)) (node (lf 15637815461) (lf 15504007331) (lf 15637815461) (lf 15637815461)) (node (lf 1482805) (lf 16040960177) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 1107989974220062870) (lf 1859795) (lf 1409359877)) (node (lf 100615582834835) (lf 114912455614661) (lf 3350935) (lf 100615582834835)) (node (lf 11476967587) (lf 68725987057741) (lf 11476967587) (lf 11476967587)) (node (lf 3288719403) (lf 7047274597) (lf 3288719403) (lf 3288719403))) (node (node (lf 10268778629) (lf 8523358271) (lf 8523833435) (lf 10268778629)) (node (lf 119307817394325) (lf 14832771277) (lf 98966247473176) (lf 119307817394325)) (node (lf 12148056227) (lf 140202833862871) (lf 12148056227) (lf 12148056227)) (node (lf 35737416622125) (lf 68726792478821) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 2214731785) (lf 1144019320927797406) (lf 139104060407996) (lf 2214731785)) (node (lf 6375858207) (lf 1008921229187940496) (lf 1572928) (lf 6375858207)) (node (lf 12282290339) (lf 123709622460577) (lf 12282290339) (lf 12282290339)) (node (lf 1466419) (lf 69826438291503) (lf 1466419) (lf 1466419))) (node (node (lf 10403111059) (lf 55530236715013) (lf 3195139) (lf 10403111059)) (node (lf 53328528744465) (lf 123709622509769) (lf 53328528744465) (lf 53328528744465)) (node (lf 127555161342088) (lf 1062977070778040516) (lf 127555161342088) (lf 127555161342088)) (node (lf 3557064724) (lf 130857723101360) (lf 3557064724) (lf 3557064724)))) (node (node (node (lf 11074084997) (lf 67073565081626) (lf 17114783975) (lf 11074084997)) (node (lf 118208171532435) (lf 8560226109437932765320) (lf 3260747) (lf 118208171532435)) (node (lf 12013854883) (lf 139103322218701) (lf 12013854883) (lf 12013854883)) (node (lf 7449468967) (lf 15638257893) (lf 7449468967) (lf 7449468967))) (node (node (lf 13490135177) (lf 4228309023) (lf 16980599003) (lf 13490135177)) (node (lf 972865490711134344) (lf 15906611405) (lf 138548666662936) (lf 972865490711134344)) (node (lf 11611185285) (lf 122610245099679) (lf 11611185285) (lf 11611185285)) (node (lf 11879702701) (lf 68726792233005) (lf 11879702701) (lf 11879702701))) (node (node (lf 5436219409) (lf 4362584112) (lf 69827176546366) (lf 5436219409)) (node (lf 10671579287) (lf 14430134419) (lf 117661166649416) (lf 10671579287)) (node (lf 15503646887) (lf 1013431976446263456) (lf 15503646887) (lf 15503646887)) (node (lf 3557187603) (lf 17114718443) (lf 3557187603) (lf 3557187603))) (node (node (lf 1677893637) (lf 112163609419908) (lf 3350935) (lf 1677893637)) (node (lf 123705863954585) (lf 123159866687688) (lf 123705863954585) (lf 123705863954585)) (node (lf 128654538793122) (lf 1892455) (lf 128654538793122) (lf 128654538793122)) (node (lf 103366241058964) (lf 1007667) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 11074183301) (lf 139100905971885) (lf 16577781943) (lf 11074183301)) (node (lf 963857191877664914) (lf 181426532859980) (lf 3318163) (lf 963857191877664914)) (node (lf 29140078338083) (lf 69825498701911) (lf 29140078338083) (lf 29140078338083)) (node (lf 16040468655) (lf 15638257865) (lf 16040468655) (lf 16040468655))) (node (node (lf 112159850864772) (lf 106115691372703) (lf 8389607532) (lf 112159850864772)) (node (lf 10604470418) (lf 53331750395921) (lf 109963242962996) (lf 10604470418)) (node (lf 15369281669) (lf 1843297) (lf 15369281669) (lf 15369281669)) (node (lf 1450157) (lf 16980484325) (lf 1450157) (lf 1450157))) (node (node (lf 14026940553) (lf 106115691421873) (lf 140204310388927) (lf 14026940553)) (node (lf 14966841503) (lf 47834259308566) (lf 1835104) (lf 14966841503)) (node (lf 15637733541) (lf 15504023779) (lf 15637733541) (lf 15637733541)) (node (lf 12148170915) (lf 17114718383) (lf 12148170915) (lf 12148170915))) (node (node (lf 99516071190661) (lf 179227241021511) (lf 3244303) (lf 99516071190661)) (node (lf 123708011454617) (lf 6376104027) (lf 123708011454617) (lf 123708011454617)) (node (lf 59926403964965) (lf 468430992672604198) (lf 59926403964965) (lf 59926403964965)) (node (lf 34088551759894) (lf 67076786634802) (lf 34088551759894) (lf 34088551759894))))) (node (node (node (node (lf 1335429) (lf 1107989974220161190) (lf 2056419) (lf 1335429)) (node (lf 47832446984211) (lf 1646665) (lf 3309863) (lf 47832446984211)) (node (lf 2886000675) (lf 1810525) (lf 2886000675) (lf 2886000675)) (node (lf 8707655931444491223180) (lf 9076843046387410583718) (lf 8707655931444491223180) (lf 8707655931444491223180))) (node (node (lf 1188963496839159812) (lf 4362592311) (lf 8389615707) (lf 1188963496839159812)) (node (lf 88520954929301) (lf 6241755205) (lf 3252619) (lf 88520954929301)) (node (lf 55528894275589) (lf 12913153249393756520478) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040452263) (lf 7449960491) (lf 16040452263) (lf 16040452263))) (node (node (lf 1433759) (lf 140200551833759) (lf 139105000063196) (lf 1433759)) (node (lf 4228128799) (lf 123709085524113) (lf 109963377180726) (lf 4228128799)) (node (lf 56628540203047) (lf 123710025212113) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581233) (lf 15906480301) (lf 1581233) (lf 1581233))) (node (node (lf 1812111379) (lf 106115624206496) (lf 1148555359906676926) (lf 1812111379)) (node (lf 4362346513) (lf 9076770979996205891734) (lf 138552827412566) (lf 4362346513)) (node (lf 96768164659336) (lf 1053968771944571042) (lf 96768164659336) (lf 96768164659336)) (node (lf 3557179428) (lf 15906513073) (lf 3557179428) (lf 3557179428)))) (node (node (node (lf 2483200005) (lf 34088216248346) (lf 1859763) (lf 2483200005)) (node (lf 118207768879251) (lf 119310502125765) (lf 3227975) (lf 118207768879251)) (node (lf 12013838499) (lf 8389402717) (lf 12013838499) (lf 12013838499)) (node (lf 3288719399) (lf 57731273498697) (lf 3288719399) (lf 3288719399))) (node (node (lf 13490004101) (lf 69823350956087) (lf 1040507) (lf 13490004101)) (node (lf 720660063086346376) (lf 15906513101) (lf 100065759117336) (lf 720660063086346376)) (node (lf 15369281699) (lf 123710025162911) (lf 15369281699) (lf 15369281699)) (node (lf 35737416605713) (lf 68726792478765) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 3288473609) (lf 1581121) (lf 2089087) (lf 3288473609)) (node (lf 10805829783) (lf 1728595) (lf 117660629778496) (lf 10805829783)) (node (lf 15503515811) (lf 1013431976714764496) (lf 15503515811) (lf 15503515811)) (node (lf 3691421747) (lf 1648378493627318318) (lf 3691421747) (lf 3691421747))) (node (node (lf 1220629) (lf 125907840344261) (lf 3227907) (lf 1220629)) (node (lf 53330676293657) (lf 123709622509721) (lf 53330676293657) (lf 53330676293657)) (node (lf 127555161325704) (lf 1062977070778040484) (lf 127555161325704) (lf 127555161325704)) (node (lf 103366241173668) (lf 130857454665904) (lf 103366241173668) (lf 103366241173668)))) (node (node (node (lf 13221568645) (lf 106115557138605) (lf 17114783959) (lf 13221568645)) (node (lf 118209782145171) (lf 8560262138234951729288) (lf 3342667) (lf 118209782145171)) (node (lf 15235080355) (lf 123160135155916) (lf 15235080355) (lf 15235080355)) (node (lf 7449600047) (lf 15638257893) (lf 7449600047) (lf 7449600047))) (node (node (lf 900803498022609028) (lf 8523341879) (lf 17114816747) (lf 900803498022609028)) (node (lf 972865490711117960) (lf 14832738445) (lf 105564659515436) (lf 972865490711117960)) (node (lf 15369347237) (lf 140202699579551) (lf 15369347237) (lf 15369347237)) (node (lf 12953460911) (lf 15906726117) (lf 12953460911) (lf 12953460911))) (node (node (lf 10805715085) (lf 4362584096) (lf 69827176415294) (lf 10805715085)) (node (lf 12819095707) (lf 1761367) (lf 138551887888456) (lf 12819095707)) (node (lf 127005875364007) (lf 1013430876934635680) (lf 127005875364007) (lf 127005875364007)) (node (lf 450611) (lf 16040943791) (lf 450611) (lf 450611))) (node (node (lf 3556974613) (lf 125358017388676) (lf 3178761) (lf 3556974613)) (node (lf 123708011454623) (lf 123159866687640) (lf 123708011454623) (lf 123708011454623)) (node (lf 1417261) (lf 61029808136231) (lf 1417261) (lf 1417261)) (node (lf 1499191) (lf 811091) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13221666949) (lf 105565801316524) (lf 16577650871) (lf 13221666949)) (node (lf 963870386419851410) (lf 1794253) (lf 3211631) (lf 963870386419851410)) (node (lf 55528894275619) (lf 69825498701855) (lf 55528894275619) (lf 55528894275619)) (node (lf 11745452199) (lf 15638241481) (lf 11745452199) (lf 11745452199))) (node (node (lf 112161729912964) (lf 140200686117047) (lf 8389607516) (lf 112161729912964)) (node (lf 2214813717) (lf 14027432137) (lf 1474612) (lf 2214813717)) (node (lf 125906229436549) (lf 53332622934096) (lf 125906229436549) (lf 125906229436549)) (node (lf 106114751766673) (lf 15906676941) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 14027071633) (lf 106115691421857) (lf 140203773386943) (lf 14027071633)) (node (lf 1318945) (lf 51682885550102) (lf 1867876) (lf 1318945)) (node (lf 11879637129) (lf 15772459235) (lf 11879637129) (lf 11879637129)) (node (lf 12148170899) (lf 140203773452463) (lf 12148170899) (lf 12148170899))) (node (node (lf 1237015) (lf 127008023060679) (lf 3293455) (lf 1237015)) (node (lf 123708011454609) (lf 14967087323) (lf 123708011454609) (lf 123708011454609)) (node (lf 59926672416805) (lf 131407143297191) (lf 59926672416805) (lf 59926672416805)) (node (lf 105015642841255) (lf 2056439) (lf 105015642841255) (lf 105015642841255))))))
set_option maxRecDepth 524288 in
private def p2448948 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9042314613812202d2308c48508f9183e0aa841d040d183601a816e8a9710542a5460b823e049c235800300e607a210fc44b088e0f1410f4183872a15520bac18b03060eec0ba457f8bbe01442bf4381872a0e02028c3d9082a118406e8462809b014402683428c1300cc14a43af884a0ebc21e460781de096a184c309061a11fa302c3fb05b9180e1ae836102b1180618485ff884e10fa2f4c43f087a0aa4184849280e311ec23e800308d601c40f444918922079a069c0cf01a617a22fec3ad092517ee00b802102d517e609d836e8bd317a410445f7885610b428e428980460a222fac3f706f117ce04285a907f60b6a0cec3f107d206741f045f184f60de2204c409089117be0e282688acb0ef42248565080e0db22f6c2b106e50e1e1ae83868bc30e842a94585839216122c3c0cf01350a6e162829a85a30fd422a4157840e08240ab858685870b7416f82d108de0b0a191c1e103c6002a161c493064611f20e1c1c305861782146c1c1042e09a211ac28d07d1030e11582570186084a041c1d7010608d22e4c3d5086e11822b8c23708a915ae11f856a88270b4c209456d883615c2253c269094e098a11ac23503f512ae18d845689530ef4223431f87860a8a071c14306f50326071822b04ad031e06380c908ad08e6217831f04710e0e1e583828367086c0d944a7847a14d211cc23908ad09be13785c8893b08b42ce41b384d2098c11e81b2893711f4247827c86b7086c1e2844c821305c41ad8108864f126c193448386e20dbc159827488d7074c0ea846e82c305841034401839e07ea1c4c1cf03f10e161c28401071104a6235846f0906124c1d88128891b007c13a4489891a1222020c49d008112162538484891f129c247447f895615b2001c4ab000511e62548478808311fc020447988f2010223ec47d008116fe1d285be8afb0e342be455987421562236c23f04cd000e236800289230fe41b441b5838606d4024429d853a0f3c24884ab093d17ae20f8099041117a6205846486070c0c17f84648bcf0ad415b81888bcb024c1714117855a0ad41f64115822e045420945e3806202ba201c3a107e10ba61e0813706e50b8e171840305d117861e383ec826b04d40b745df87320f641f740638066018a2eec01706e1176e1048207012215722ecc151040d175e1f783f1056a0ea415145d586020bfc17045d385620ab414945d1847a08ec02445cf848a091c02444698062018a233c46907fe119a2e6c3a10b970edc1af836e8b930e7c1b6458d805e16322e3c423087d0e061ae83808b8b071c13345c386ba0d7c1f045c1827a0dba2dfc1c90b7b00cc0b645bb8846115a235c4a908d6000a2dcc03502d90e0620a83d9070116de1ff83c3088d16d60dd82608157016400980ab006d16ce21485b1861e10fa24bc497053914ee0eb82270b5106961058209034a14ea2d7c20502b607ca2d6c1db03e513ae1d084ea8b570ffc10340818106020423845a9810a07ea0dfc27b06f906ce0df81b30091169e21884e488f711ec02045a586b20de22d1c0770a1916860a181f881d303a412d459f872a0dba249c4930539167607282568b37048c2804599812e082a2cbc0df04b512560e383f088e702a40b3419f853a11cc24a4113833e044c0ba459584e60dc22c8c13d0b21164e0ed820a8b2305ac1b783710566005c13a45678126082a2b2c56508920ac42b3458f81f20714133458d827a05aa2c5c3d50b130ee41f44587812201222c2c1b90091160e1ec81550705152e218854a8b030e941f84535839614d22bfc2c9009115f61ac8368810f07ec0fc8087028e051423840d7884610f205ec0d701791596226844b07720f0c2b2457b885e08422bcc3f508ad15de1ee81b907dd15d60d3819d02d915ce1fa843e8ae309fc175456f86c20dba2b6c491053907c60ed81f08ad7106410441eb83a207aa2b4c31d08ad159e2198565886a0a8a2b1c2c505e60d5a2b0c241048601222afc16d021605ba2aec1510091156e0dc816c8ab306f409b816e8aaf04bc0b5455586ba0db22a9c3bd06dd154609981bd02dd153e20c82470411153615982b1088d152e1ec84628a9310c4223454780f607ca129c22704a5151621183b30879150e13480d104c115060a681e1041514fe0ed81ee8a73054429c823b0a7b1014106453b81a2012229cc23b040914de0db815102d914d60db80488a6705bc0b6810b028114c609681ee8a5f07740f7452d878a1122295c299052e0aac13b4529882e0b92293c1df00f607c225bc1bd038e12da292c2c50531148e09d81f48a43071c1f5451f838e0fba28ec041053a11ec2558490868303a41a0451b86ba0e5c1c1406d81aa01b404d4519863a0d0228bc0e504b500a6020802908f212a423b4481860e110223ac04108ea120228ac12303cd144e0de81688a23050c287c1c702d114360e881e8821b062c0c4810d02e9142e07782568a1304ec0f94507844e140a282c37b06d2050c08d81688a0703a412b436782760e840e4816f00ba0fc2088c11106cd11c6001804108da12ac23d446f800611c4237450183a2079a27fc1cf03cd13f60e781e889f7000c14e846f094e124a27cc219089113de1f584f5875613ce214843c891706f41f541b1808206c423c84a9091513c60968139001513be1cd815502d913b616d83fb03f5) (ReplayFast.packedGroup 6 0x3627181ed0052003426e40298972142c3038191035e10a40648308801b138c127809701ca12e426d83af0832076c12d81af035a095c11282090c1e081c03f84e10286028c052800d0852032421e8029076a05fc13d81090585025e0ed832d0442025c27881ee812f076c04b81170c5a164c08341ed8992089c2ce41d9886212a20bcc529051e0baa0b8c2d306660b920a4c3d90736161423883ee827f0b242c0412980fe0b3c175404f874a162a014c04f0051018e2c2806282330ec422040c183b205c42bd40b3877a1122058c46b08dd01d6259822d074e01d412a825701ce03840d88193085e115203ac4df00ea12fc091825504ae07b40d6832280eb137c06080b1099201d422b84d280eb075c21780750af609540bc817b06d102c6217844f049e07dc0ed80b10272136c08c84e1050a02cc269813f034a08c412c84850649030626f84e30a56052425f825703a6171c0608128829312e414d83cd099202c40a4429b874a0a6a0a4c423087a171c1d583b1075a0c2c24b848908aa0f2c26d84d30916138409fc231027e06fc0ec81488a57138c252c54509bd115e1d282c504aa095c0d580df0ac60c4c2eb43cd84aa095c07380e10a5606c21d3c44f049e115a14dc0350aa105162a284e2810307e40fd8147028a020214bc31d0be501b6175806d0609075604282968253047c093812303d2035c2fe857303aa04a214bc6050b5104fe10881bf04620f3203ec07d027e07ca059c0b305e60e9414d829680eb075c2c8857b08aa06541d38075079e12242524593883a188a168c2d10b51041e176828280eb075c21781070b21004603a8010852f00d414b417d885205f22b7c4190c8100461368010866f106419b4567883a19220abc41d02ad155e218844a8aa703e42f14117883e045a2a6c4170c89151e01881668a8307540f445258132012223ec41f0acd0c96192847c820f084401cc107029500962a68276802300e40928025002100ce1d2858500660122059c2f3006a14940598093050906660cc85fa86cb0eac2be425981ce0962058c1db05de107c04980b10a820d92292c3a50a49100622885f48537004c00f829a870716441c18454826304c42b741a387820fc208bc2d5012e0b92086c5e7056e045c0d1810c856318ac2c28166830713f4264410389520ac40c14065801e1004032825504ae0e24029818f020514c60ef85468a4f0e6c293449188f611f430581ec87270e4c248452786ba154a23ac38d0b4907d62988527001613c40fa446b88d604740f342bd879e0a7425282bd08e909ce13983728a57063c0c982d103f109660d78258882310142084309875e10fc184847a823310740aa8593011a046400542978b820a5c295855704e6002a2e0c07b011a02ca1b6c5c104ea0db22b8c2df04f6134a1fbc31d034b0e4413d863d07ed02c620f8093016602c402c81a488af139426e863b09990fde16c83f307ee115c2b8837c8abb15741024631859e0fcc318464f8b32138a326c1af04b50d9603d807d00150c8e07080e708f907b60f681e685630ac40c183bd04ea00842cf411982aa076c1b2812d02310a5600a80210529091e2078155048e0c8a2efc2c90bbd192e048854e8c930554106464781f203cc024448b8736122a322c43906661182321c58509dd01861f4806107d517ae02485cf0bd519062e785da8aaf05342ab4397844a0f2c18d846682af173c0ab4247872e091a312c1550c4a0c8a31fc3d907320fa2319c3b9063d0cde2e7846508c60cdc1ee80488ae3050c112820486530d1417e8328825f0e5c1ae812f048e18ca238c05d00c205b2157c42f0ae1040e081847083db0abc0f641f580fa07d231ec07f05bd08e609d85e081e3074411c85010a1a08b42178213001e095412b806701e118ee11685028c73089c12a450f874204ec287459183ae164231bc449056a112a2c8c23703f10abe03c846a84a3102c128421587de0abc1f5417d83a208540f3817d0879128e02084a284970ee422441198c56081c08c81a1049516361df83b705450e0e0a1838281a7106406942478b1a1642069c24701a504260ec8108805f0e8c0174245883209122cfc35d0b3d09be1df826e8a7b107c29e462d883e18b20c1c3bd030506660b7819902b104e603e813903e50e3e112850a86d30d641c783688beb17d416e438782aa10741c3458d874616321c3c397070d06de29b8151036e18dc00a81688c6f011401b85368c6b17442f580488c67016c01b816a8823104417045b5843616d2015c1c5005605ba318c4ab05d518be21184548c5b0b5404b82ea837f0e3c1ac81be8c57082c06c82068c530eac1f54627861e1102122c151048a081a312c169002a05b2017c02f04e60a52311c15504150f360838148846308c41e684548c4304f40b7461f8756035a298c1dd0a61154e09d85528c3b0a5430dc2b304ed186615d833e84a309041ee8462820b0ea41f04033806605ba078c0f104a20844082818d08e1185e00b827680b705a402d816a8c2b01dc2594599884616c229ec1e30b3104be09e812f0015081629e8204882710e420b84128bff08fc13045fd884a0eb421e44918246124228ac1cf0a2908360e281b70ba20124048820c87bf10541ef4573861617fa0e9c1ed03ce01cc03c83f503a615cc237843d06160c442fe43df87be)) (q (ReplayFast.packedGroup 6 0x34c0b085b30589058606983fd0756038e0de858081a7015c0ed83fd0756134c1c880d3026606f40c880e307e20fb426f849d0b3a0f2c1ac84e5044a0dec20c816102860ac2069c429087e0c1c2d980570596076c0dd80a1093a16742728225083209142f5820900920be406980db06a106ee259829b03b60b04165856f09ca01d4174807d04e9038e1c881bd096606441f684df00ea0f2c1ac84e50ade00c4071816680af132402b8217020d015e2648057020f041c26640578376070409983fd0756015c14643fd8a5e13cc271418b86ba0ff202bc18b030a015c0d0c0d10341158e2b784b28a5f0874297844d889211342198435054606f4086452f89e60f142714175837a04cc10b84a7037614bc2e8823b02e915560558268836b06d41f6445781ee03fc024438f8872099422b838f0655154e27184a90aa3127403a44a985a212a2270c449089618dc1dc84e083eb138c10c81f48a9715842a284e48a7f138c1d284f68a570e941f543d785820b2c02482a307ae0ee41f5452985960d52059c21905a202ca293c26704c2149c10c84e28a4f16cc07e434d85960d3406444a18b920a8a244c3c707760a8a083c1d7044e18e412b8053020d06860d08048851309ec0df81430512059a200c3a50911030e20c80c302de00b4018800b0b9e078c2ed43cf8662117c2c283ee83630e5420040c782ee08b4063419389420f3a063c42304aa095c0298193018e06c228dc313062a0a8a081c2d10205138618982a288e703fc07b847284cb0e6c13242d185a21384277c13b097d1386168811b0a010e1e1c381550a7a0a02200c1550801137607f85d086c3086429f42d1880e178202dc2d1094d00ae09d8561048208fc015805b02b20d8424142c7858e03fc1aa40a7814e07ca251c33108cd126e09d8530892f04ec2e5448b862a1132244c2c507e111ce0248535074e0fba1ffc2f301fa0d5a0a4c0430291018e0218062867b0e941ff409781f2025a174c3a105d10bd619e82f485f70cf417d42f7867a0bda080c33d02010c5e19e8316859b0cf41664339867a0ce21aac35509b90d4e1a984dc86a30d4426e434f869e13721abc35709b903ee07d84dc81ff03fc26e40f581ea137207bc0f709b90c4e18984dc81fb03f426e42ef85de1372176c2ed09b90bce17984dc86970d2c26e434d869a1372165c2cb09b90d261a484dc858f0b1c26e42c5858a13721a3c34709b90cbe19784dc86630cc426e432b86561372196c32d09b90b0616084dc862b0c5426e42b5856a17b2209c39d0b110ffe0e385b8870708dc1c143df857e0f7a088c11108250c2e323815108e614e2128c25106150d9609f836507fd05d602b8174837706ec10b826080cb073c27f81e900ca07ea242c1a702b1061e1d2860c8227044c0c341dd844a1672096c1dd025a07ca237c3a30b2909660eb825887a714d41e943d183b614e42a986470ba216bc057428f82aa071c2df85d1051d065e0cb83d088d70d84005445787360d7423142d188ae03ce079853480fb076c03e426586ba11820fec085045e075416881fd04f20f2c0a18377072e0d8a11cc361047108ae1ae824c817b02f4232419b872e071c1dc839d07d5038611580e104ad033e1ae839700c3118c23083eb00c203740cd85cf0491026e04d80d9019e099222bc4a704c208ec3234251851e00c42e840c98ba2099a062c23f04a1028e048820480cb03140324097838a11a2038c0a303a2079c08e81e9019201c41148096883b0e94164860888370864134437587ba090423342cf86ea0b3a082c37502090b0e16184e0851f0a3c270417f82fe13820bdc37502f505260a484e087070e0c2704387870e1382081c10309c1105629384e08807159c270415782ae1382200c51b09c1091e12384e087ff177c27043fd891613821f0c64309c10f7e31f84e0825f04bc27043db8ada13821ecc3df09c106761ba819c87a715fc27043cd8aaa13821d8c59f09c10eb62a584e080a301442704381870213820a9c15309c10dfe1bf84e0829f053c270427f84fe13821d3c3db09c10e761e984e082ab0554270439b882a13821ccc41b09c10e5e1cd84e0872b10742704385873213820acc37502b10d8e1c284e086bb0f64270411186ea0442192c36309c10c8e1ae84e0850b0dd4142430d86ea0f82141c37505050c2e27784e086130e5427042e5838e100a062c0c504ad0b6e117850a85ab0ffc29642cf83520f82082c2c9008a0e941f78105027d09460e3846d0832163c32382510add092e016862083c310cc125418f811a01ec01a814d8a72191c05740c383c205342a3856e807310a411381d70c72095c0fc82110186063c0298611007108861c8827b04410b0e01a839d02d509ce1d18272827b074421783fc805704f4015428f87361894307408f85aa023c17340a7814e01a42c34071801e01c212cc42907f908c61cf8564844302140ea85f5072e0b7a0f6c2c907dd06b61d78441061a124a0d1c1db0a11050620c82070b7e173a045c40105bd002600280090116050403d80ae83330b6c16c8089093506461d081a282ff10641cd8582813f001400c809f0aa505ee00b8198822f10a421f410987661102083c429087a08440618255031a05ec0d840eb82760e840b740a589460f42051c0eb0c99025e0d68254801b0034014c5a3097d) (q (ReplayFast.packedGroup 6 0xe841b985cb06de067420782ab04ea007c09c81a309661324117859c80d301a400440518012021c2598051064604ec23782c30a62053c005405180a201fc272406987560ef406b84e280a30144004838107360d7403482810a9a1632028c0870966002419183090132071c028824b09050146004809907620eac05984e300a2035c272409982760022043c00902760ec42c6841500ae01fc272838106ba00342a684cd00a20a0203fc009082a138c035c13b0c3e0ec2034c35d00120c8c1848133079a0fa4155836c80a30024191826f00d20edc151843900a20f641e9406986ba0e04184823507990026034800880bf14d412e84a28013017c259800909ca01d40fa84cc801301ac2718009075a01fc11282190a061332035c05f09c6002403584e10432133403a808f09c901ae2d38433086a01d431982a3099a0864245405f89c6017c043800909c6023c272821900d5023e1cb8431075a0994028832b079e16141eb405f8142138c004805f099a18ec27281dd075901fe218855704ca112417f863280bf00241cb84e3038e0864052841b04c20114021805900be0f8411583ee80b70c54250404f81ee0cbc1aa4009809e133403f805b09a60e9426f838d06b200241f883ef07560f2c2be837b02361442004c04f099a01fc004805b09a6137c02b84b905920b1405283b30c4d013e027844f001212cc02b800d0b4e023c0778257044a026415d834506860c1c18d844707c6119a04cc4df071a01fc02d84d3074a0d641f883ef07560f2c282408f809e113c00484b300ae00342d3807f00b6134c1d284df071a0d64162840109c20fbc319844507960cac1a782ed09b614ec1bd84c90286076c0a0407f801212cc0d581c70a2e1332027c4e5009e071c03f84cc809f0024259805b09a6026402784c909ca023c05382db0999029e004808f00b6134c04c84e509be015c25c8545014b138c10c841b04c20344080408f80b6134c27283a509be015c25c82c500fe10041f784cd07520b3c047409983920412047c0bb01a501fe004849d0965013e27280090966013c035c49d0999013e26f80570972071c2e880bb04c1002602d84d300120b2402781db00d615bc272404f80b6134c02784df00d6139403f84cd011e06ac074408f806a0e940c3855f02da046c0ac857d07ba18a203fc06b09ca016c2698035074a071c19e81f50abe10ec0ac83dd0a7d01ae05084df00ae12e403a816109990026050805b09a600242728075099a0e9401a81c7067a18342af83ef09e215d40c78158801301ac023805b09a6137c1c6835900ae0e9401a807f001205ac0a1808f02b2001c1bd837d079609e430e83e8811f076c3254009838e13340d5803509e2165c004407f806a0e9402381870abe05b4278815903be02342a7406b80b6134c26f83a5006a161403f816f0092046c1b2404f8142016c26982c500d6133403a84e5009e03d407d804900ff0e942bb404f80b6134c16282f309be015c25c8357060e0424050806b099a01d4272805b09a60b14179835506ae0bfc2718315009e0a8a035c05b09a60bcc16280fd06ae0d5417f83a5038e175a02dc07f09b601ac26681c700b607d404782ef01fa099c112809906a20c1c08b409986360cb42dd84e4811f01ac266805b0b6607d202dc06b099a016c03484e30432021e2708433086a18cc040c48b054501a626f805700d212e202dc4df00ae12e4034805b099212cc26f806b099a071c02b84b909c6086420d8261044a0344008810103ae012c040406b80b6132426f80570972021c03584b2810f01fc26d80a100ea139420b805b09920a1c14180870a0e0bbc196808f08220b8c1a884f1014d021e050807509ca1324283841705de0cb404785d50b92104417184f10546029c156835480d7039400881d7044e094c0d7808080b7137c02b84b900b601a61d984f280b7016c266807f09b6107c0ed82870506138c03484e50b4e0cdc0358087088e0c1c04c80a50b9218b423282a3044a0ab415b859d0966072427885ad0bca02b423440a586360d041964099883e0c4c17f82d30baa0bac04982fa810f107c319844506660b4c182862d017901ae0f784490c660ee4088406980b61544266405b80fe136c20f82870506021c272809909c608641b081f100b605d417d84f100d201ac173409989be015c2a284b8810f076c2b580990a6a17fc236821909c610a42d8832d01fe0dd431a407f810e04940ed84df00ae12e4272841904f60a1c1c68359037e050c105820700fe08942e783790ae20b74025819507f60fcc1098211019605cc0524125810e09ec26f838d06b204940dd84cd06f20694228859c8377021c26f805709720fdc2a2817589c608640a2c4a709ba034a092c4df00ae12e42598075099a016c05dc2190289021e26f80570972132404384e50176133409284b302c315140fa412584f60a1c1c6808503aa17d42288570817707f403a408789be13241c6835900ae12e405d8143044212cc0b084cd010e0494136836a810f075c11381fb0112021c07381af04a5058626f80570972071c0fa83b306d2149c08d85470a9502ee0df84de817302e405d84fa81a7098413180f70a69015e02b84e3043a0ff41d5844c80af015c0ba80d3099904ce1ae838507be018421c84370545034e0698057026605541cb851281a7) (ReplayFast.packedGroup 6 0x2c402c85e8810f071c1d081b700a9010e043816c8043010c09f841d0042186a06cc3150a91015e02b84b8801b003425c404182ee010200cc0190971035608684b881a706d425c40cf81c612e2065c2d5097103260c884b8818f14b425c40c585d212e2061c5b5097103061ad84b8817f156425c40bd82ee14ca01fc177007d02ee0c484b8807700ec25c40b9830a12e205bc177044502d61dd84b8815f0f1c25c40ad878a12e2054c1810971029e0de84b880b30ed40588058814b002425f40a386520d0a012c2710049015e1e4821b038204341ad402d805a015a050c2c5070a11ca04bc1c30971024e1e084b881230b141ff408f826e12e2046c3ef042a02261668471008a0174043c55f02b101fe0eb82370af501f60d984b880f70e1c0aa812e80eb070425c4071889201be10d84b880d310bc10980c1017101960d6843d01620fd409081e680c7136c00084c880c310bc1c1405b896e14aa02cc425084e124a016c155070a00b202bc39502aa091c103405588ae099a026c2c900c50106111826080670354182402d847a174429a85bc804310740108032803b000c00584cc80330a84159803b0225003601681348017002c020801902c602a4026400b80aa015c00e800b001a023425f814d00de006408d81ea803b015429b8019003a05340488535009205b4100858e80af0064085855f0a6a08f40514055874a00640ae816500b2134c02a8057003a006c0a680c50126139426d83f701fa014c05b85d1069a11a202bc01902ba059402c800b021e04ac23e84db018a13941fb80fd00a61744165807b012d015602c81e3011a14f429c82050ad6136c32384e5016a0fdc2e881c5003214e43238041015e00740a2834d08d2060403d40418032056c01885d10409006602a84e500b2016c02b806100ea02d40e3818704ce05bc1d08203044a01c402a805b094e018403a80b5015e01940e382670ba20894177834d08d200640208069007e086c273407185060bd426f83590c62002409e84be80cb016c030807500ae050c253805500b2019403885c504ba05bc03e84d9037e13aa03ec07500b6129c02c805500ae018405780b500ca01c42e2825d0ba2089416b8143069a11a400c807d008206fc01f821b00d2135a03ec07500b6129c02a8061015e02d403285c504ba05bc2e8822505ae0d341d0806908d213a400c81b300f700fc020c2b7008101d602b805b0062057c0644071806a0bcc05a406580b2016c253805500ca17142e8825d0209019616b806100b601942e8803105ea02d2032c06100ae016c2c782670aba057c17a861280c3015c0a8806080af016c25380570a6a09740514061812208042c7804880b703cc185405580aa15bc11f858e80ab01540e38167061607fc1334055880a01540af820c80b3100c128405782ce0156185804d80620322020c29f05820d4c06e833a800308dc0004027838e0cf41f580350abe1212000c297063a13b42b484590af202241f9842d08560f2c0fc82d90286065413c837706c60af41c5833f009a11e402081990bee11dc24382a70516009c000814a809b0c742b4842d08b210ac27680890af207e40ca83f305b20ddc15e833f02860f2c13c836307160154026828b054e0a7202ac31d0ad211641f9842b05b209f4247819280a703f41334051833e0c9a01cc35f07420db200fc41f0ba2176431a400f82a6156a003c13b000e00b4125807d02d606e40ac400d80f602341e840038006002425f800d003e002425f800f09920154259838f00e212e4244818a801f002400784be801b0144271805309ca00e4264839b049e05fc02a84070966033c1c78489001901560bf8155081e05240ab405380a2138c214822d0072132422a83cb018e06c425284b880a3002425f843b011e13942a983150626146c1cb85a30c660c942098075058a0db2025c58507d900ae1c885f0803f03c4272400f844e0192001c009097e03840e8850d003e095412b8053017e000c272842f0425000e00484bf0a1a01cc30a8501001e074403284c900060634107401f801212fc28680730c2a1404007811b01c208b4113822909ca1324001804b01ce096c0d580550ade030c0c3840b07160e84269833709be0a2426d40038236124423d84df000604741d084b9037a030a004c009003e0ef427a84e2803f00241d08009003e139402b84e303b200ac02c80510992106403083d502760d9c15a85cf06060a8a02bc0090056133402884c9003e13940ed8057087600341b3856280b3007c2728009080e10e42c685f907420022028c05100fe138a028c01f09ca016426d841703ee00ac0288009077a0b440ec805b02760e842f0808706e60ad4030840d062e0f7417f8303049203640b8817905f5016e20b8313065a016a02cc1f700a2002402c84b300fe138c043c3bd02760e8411c853106e605ec005407f8056041a02cc02b0a761332015c00900a2007c272805902760e840e38267048200ac121803280b3002405984e3003e139402c83a1085216c407b804906ea0d242bb4059839601640754069884610fc2d88307059612ac1a9401f8012007c05984e3089e04ec1d0850f038e187c1b783eb034e170a00fc4cd045a01a4004801f073e04c4028844f03ca13bc13985cb00160674162850b0a6212ca00fc4cd00a20024034844f0276)))) (q (q (ReplayFast.packedGroup 6 0xbc00240a18a46001204fc4a9000902761378004812f02fc0024093876e001203ec371000901ee1df800480df0dbc002406b8126001202dc3a1000900c61de8004805b0e8c002401d800a00b400e400980d60016002801109c6137c00480e7097d001601885990009006e1e5862e800b00c406c84e301c201bc05680c101960014183801b00b60a0c17d840900f6136c00085190992037c03e407b8baa048c170405b81c203640608307015a01bc018800300b6033c1e582bb068a0abc06f84a70991006e03a806f015a030406a80c300f603e40d0801a812b071c16280a100ae012c147826700c60e9c1a980dd0271019605b806480f303c407a8111025d00c603c85b3006101e627180d901c201bc2d380c6808f002c2644031802200c4271404181e202f201dc09d038e0292018c03101c2071c02a8267008e0434092834900760024020403b838e0fb40928079016a02bc151403189be038402480ff012a00c41d982cb09020d4a018c09501c2012407f81170a6a044c087822509be008416580bb06b20d4c08081070216018c0258283006213240eb8259025207ea018c0b90a6a03dc07f803108d200ec05482a302ce0c0408a8158812b038402480ff022e14d40748105012e0b2c02b83ed012a0be429a8469013e0ae401f4097820a01e404b40f781fe14d417c82cb0129025e070811700920b2c04b40ef821a015a04bc097016a0a8a073c0e703a6047c09385730bfa13ec039854081cf0c4408c409d821e002c07780f708ae054429c820701ce078c01280e9013903ee04285a904f6065c2fa4021838e0e5c0104095812a0d5a06dc10506a502ee1a9806307d9008608483ef042a0b2c01040b981fe17ba01ec4bd0022130c1c8827b0bea11d431780850982089404384ba803702ec05c801b0079034625d84ad010a0b7a058c0fd06a9008607d8049004202c205ec0e9025d02c6084812a814b043c133409b8016168c25a409580c60d541f682ff02660412040c00309a101c600884e280db01a4264406380220eac183844109c5010e0d48135008600c4024c1170226012202bc3a5058a147a01cc3ef02de0b2c01b403585fe0c62019c5d104760974165813507dd0096077810f025d008607a80f30545003e1cb800501f6169c084812b022e14d40898049026e043c112813107d608541dc82a302220a041b1814309920e24052400580ae0e14002800f0c661482007c00500ae0e140108535026e0fbc024838502a60d8c148800e804310d401c802500660082012c02500670b4c038402580ae01c419a83da8043036c019400580ae00e41ce8005057e0f8c04082a2800b015c008828f000a09fc031400580ae04f41f2800508860f0c1d3839d007212a410c806f070a004404a8021004a183401a829501790096151804905ee0e641698335004a01b201cc05700e200441c2839904fe026c1788038813717542e9831680e3015c14780630021001603884350892001402b81c704d20984068838501620fbc148800f013502c61d3837f0b7e012204dc2c907ce150c02440958526185c14c40258a4a0f6a002c00500ae08c40a9802500420122012c1c70a850016038843508960bfc1808449053e015c118838500220d8c1d383e507c60094147833d05ee0f6c04d8005012a09dc058407180ae078415182bf078604f202bc10309a6029402b83ab015a0e4c26f405780ae029421a810300e204ec26f40578336002402b413d872e125202bc103097e0a8c26f8057027714542d184c9001612ca09bc38503d9048e17380db026d034e0918048816b02d40694139889e093209bc44f067104d6227830c8267113c19d413188c21392097c46509c904ae23184e4824b119c27241238662139208bc24309c9044e12084e482230ccc272410f847e1392086c3dd09c9042e1ea84e482130d74272410788ba1392082c45f09c9040622d84e481f70e6c27240f588721392079c43709c903c620b84e481df106427240218392008206ac2a101a9021e0058086813f002c04f40078742001a02bc2a100ad03261d08496801f0e5c00740a7814e0322065c06f019501e619584e480e701e403984fa81d30cb42724065838e0192073c40b0b5503962e8825d05960fc2071c01109ad007e26381cd003d01fe259807f030612fa03fc077097d00460088313095201fc06080d9814a166c26f4081886a111a03fc011062610d4004821e80d3185427e401181c2004401cc4b30b460292008c011001613240f0806f077210cc27c84bf009600e428a84de80cb03f4134403987720a8401c404b838e1002008c31f002208640404011863e012c27282a3054a0c5416085b70952030403284c1038e10041f883ed097a0e5c167830d034e014c259801101b2081c25d823703ae01fc0b9806881b3102c223406585460c7c160804b038e0fc41f68397059e014c2d184b280bf14d4200404b80be036402582a300be0c4c2a4405f80ca02b402f81230149017e02f83ab0afa01961de84de80bf0f0c025843104ca0cac151404b88620f541dc84490a92012c1a583ed00be0382025c3d50096119c07080650ac1038600184cc80970ee41ea854907720cc41a3804a802b103c00a85dc804b0a4c14c80250c2d02c620e804880f701d40378268803b007403d406581fe14a202cc065075e) (ReplayFast.packedGroup 5 0x71c00e8019098612cc07184cb010a0e4413d81cf011616a200cc0030846007c06b83ab07d60f2c22983210032035c1da83af09fe13f408e8072803f000400184bd095a12ec13d81d501a2114401e4019800212bc263807700560fe40f44017802e003402d801d00d9005e0008003003212f2007c00d001e016c0e3801700e100760018087028a0004019809301c9005e211843f01ae0ebc15483ab07d60f2c229845505fa0334028400f800200340358075002e03f402d808f00160fac0078266802f000425f8003002e006426a40178002003400b8019872202b4053826b05760a2c0118096802f000c2588077014e13f40f482cb003d003e0618042801b005c00680bf013e003c01282ff013e00c406282ad062d003e0078017802e002c00b800d0002000c02d81c700320234086864680330004001805b038e099c046810b0085005e00680170032026c18785b1088210841d58025018a0c6c30c4017803a005c27181d103ce07a4090860100b2019c0be401d802e003426184bb0002000c25e8391095a13cc0eb80830c020ebc1d583b508fe031424c849f057603ec05180ed0a3a08cc0a381f8803316cc26140178006016c0e3808f015a025c0b48017006e006413a400d803a07dc023800c803b193c007c0010006016c018809f038e0fc415680888007003c005800f000200b40018031004d003e00680b30005003601484b2800700840008003007e003c261801d001a12d403b84fd099602dc0a2402180020084142801d05e60244162802d0ba600d40584021803a0bcc04882c50081003e00780010007000c142801d0096018c010403f803a00fa020c04f00c6017a01fc001017a029402b802f834e04d2010c01d058a0034077804b005e115c03d803f06a601340694003803a0bb407482c7009201e402080f300060a8a007c00f003b16cc271400d80d6012a004c1430b21000e203809c8003038400e800100220004006800300020024040809901720e5c03e8095038e02a400b80ae80130024001c0030002003601080e08007138c00184cd097e000403084c9001a0194034400d80ea023c1cb80b90992003403440618002003e0e3861f0801003600680a88003038400784e300020e5c08481c709ed00060648003098a000403084ce8193003c3274061873202e41cb8060800b180c00240c788d6001200ac0150009031617280048187173400240c18a120012043c0870009023e0478004817f0b4400240b381660012003c007000902f606480048177126c00240b98646001205ac1a3000902be0758004814f029c00240ad818a0012054c483000902962878004805f)) (q (ReplayFast.packedGroup 3 0x140ac806f00fa04b403d848c801f002c001809900b6071c057800f00aa099c02280ab006e00540f9400f838e002c057801104be003a008c00b0006155405040098022002400580b30995002600580090149004600385990016000c04c805b018602940e380af001a00e40098015018100360178000800f000400580bb0132000c02d8007018e02a2005c00d0022002c07e805b001e1712008c00b001a00ec03f400f838e012416580c507de018c06d400b801a003c00884bf002e016c0e3800b00a6132c0e8822503ce046c2d08168802f016c0e38053044a035c1d5801b07d5003e00b800f00020034008800300b6) (q (ReplayFast.packedGroup 1 0x99a002c007001600040018099018602940e3805b015e02d4006801307de017401b4001800e002400780010012002c001809900b602940e3808d021a) (ReplayFast.packedGroup 0 0x708001000a043c00580010006071c05780b50156)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448948 : (runProg 5 (evenMask 217) (s2448948,get4 s2448948 0) p2448948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h14 h28 h30 h42 h44 h56 h58 h59 h60 h64 h84 h92 h93 h106 h122 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u29 := (R (R (R Z4056 u42 42) u93 93) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u120 := (R (R (R Z4136 u42 42) u56 56) u106 106)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448948 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1384,(R u121 Z2936 121),(R u1 Z6 1)⟩,⟨Z496,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3390,Z496⟩,⟨(R Z806 u78 78),(R u101 Z2307 101),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1119,Z2641,Z1119,Z1119⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1550 u78 78) u93 93),Z3105,(R u65 Z71 65)⟩,⟨Z546,(R u101 Z1892 101),Z3821,Z546⟩,⟨Z881,Z2394,Z881,Z881⟩,⟨(R u71 Z1169 71),(R u120 (R u84 Z2686 84) 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1588,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u14 Z665 14),(R u120 Z2051 120),Z4028,(R u14 Z665 14)⟩,⟨Z915,(R (R (R Z2458 u44 44) u64 64) u176 176),Z915,Z915⟩,⟨(R u120 Z1223 120),(R u120 Z2792 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1654 u92 92) u128 128),(R Z3258 u128 128),(R u71 Z370 71)⟩,⟨(R u14 Z761 14),Z2217,(R (R Z4135 u42 42) u106 106),(R u14 Z761 14)⟩,⟨(R u84 Z1006 84),(R u121 Z2523 121),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z1276 121),(R Z2858 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1390 u92 92),(R u121 Z2940 121),(R u65 Z31 65)⟩,⟨Z512,(R (R Z1843 u44 44) u164 164),Z3506,Z512⟩,⟨(R Z833 u145 145),Z2332,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨Z1126,Z2645,Z1126,Z1126⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u29 Z1555 29),(R u57 (R u29 Z3112 29) 57),(R (R Z164 u3 3) u20 20)⟩,⟨Z577,(R u37 Z1913 37),Z3866,Z577⟩,⟨(R Z887 u20 20),(R Z2408 u39 39),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z1175 71),(R u101 Z2729 101),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1600 u93 93),(R (R Z3206 u122 122) u128 128),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z714 7),(R u120 Z2056 120),(R (R Z4041 u42 42) u106 106),(R u7 Z714 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z2470,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2799,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1658 u92 92) u128 128),(R Z3262 u128 128),(R u65 Z415 65)⟩,⟨(R u14 Z774 14),Z2221,Z4156,(R u14 Z774 14)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z2563 u58 58) u178 178),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R u120 Z2906 120) u128 128),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R (R u29 Z1469 29) u30 30) u157 157),(R u121 Z2944 121),(R Z61 u130 130)⟩,⟨Z525,Z1851,Z3663,Z525⟩,⟨(R u65 Z847 65),(R u14 Z2349 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1137 7),(R u60 Z2655 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u84 Z184 84),Z1562,(R u121 Z3132 121),(R u84 Z184 84)⟩,⟨(R Z595 u92 92),(R u101 Z1936 101),Z3948,(R Z595 u92 92)⟩,⟨Z899,Z2418,Z899,Z899⟩,⟨(R (R Z1205 u20 20) u56 56),Z2770,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z1614,Z3231,(R u7 Z341 7)⟩,⟨(R u71 Z739 71),(R u57 Z2080 57),Z4077,(R u71 Z739 71)⟩,⟨(R u84 Z948 84),(R Z2484 u128 128),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z2830 u39 39) u56 56),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z443,Z1751,Z3322,Z443⟩,⟨Z778,Z2258,Z778,Z778⟩,⟨(R u29 Z1028 29),(R Z2591 u122 122),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R u120 Z2911 120) u128 128),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1539,(R u121 Z3038 121),(R u65 Z66 65)⟩,⟨Z538,Z1869,Z3752,Z538⟩,⟨Z859,(R (R Z2380 u78 78) u106 106),Z859,Z859⟩,⟨(R u71 Z1161 71),(R u120 Z2679 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u14 Z264 14),(R u29 Z1569 29),(R u121 Z3143 121),(R u14 Z264 14)⟩,⟨(R u29 (R u14 Z605 14) 29),(R u101 Z1941 101),(R (R Z4008 u42 42) u106 106),(R u29 (R u14 Z605 14) 29)⟩,⟨(R u84 Z904 84),(R Z2432 u103 103),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 Z2781 120),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z365 71)⟩,⟨(R u71 Z748 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4113,(R u71 Z748 71)⟩,⟨(R Z969 u67 67),(R u57 Z2490 57),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R u120 Z2837 120),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩⟩,⟨⟨(R u14 Z457 14),Z1765,Z3382,(R u14 Z457 14)⟩,⟨Z801,(R (R Z2273 u106 106) u124 124),Z801,Z801⟩,⟨Z1077,(R (R Z2615 u59 59) u179 179),Z1077,Z1077⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2927 57),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1385,(R u121 Z2937 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z499,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3488,Z499⟩,⟨(R u1 Z814 1),(R u101 Z2310 101),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1123,Z2642,Z1123,Z1123⟩⟩,⟨⟨Z141,(R (R Z1551 u78 78) u93 93),(R u57 Z3106 57),Z141⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3824,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z882,Z2395,Z882,Z882⟩,⟨(R u71 Z1171 71),(R u84 Z2689 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1589,Z3193,(R u71 Z320 71)⟩,⟨(R u7 Z707 7),(R u120 Z2053 120),Z4032,(R u7 Z707 7)⟩,⟨Z917,(R (R (R Z2460 u44 44) u64 64) u176 176),Z917,Z917⟩,⟨(R u120 Z1224 120),(R u120 Z2793 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z386,(R (R Z1655 u92 92) u128 128),(R Z3259 u128 128),Z386⟩,⟨Z764,Z2218,(R (R Z4138 u42 42) u106 106),Z764⟩,⟨(R u84 Z1008 84),(R u121 Z2525 121),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z1277 121),(R u120 Z2888 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1391 u92 92),(R u121 Z2941 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z520,(R (R Z1844 u44 44) u164 164),Z3545,Z520⟩,⟨(R u65 Z840 65),(R u14 Z2339 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1128,Z2647,Z1128,Z1128⟩⟩,⟨⟨(R u84 Z179 84),(R u29 Z1556 29),(R u57 Z3116 57),(R u84 Z179 84)⟩,⟨Z583,(R u101 Z1932 101),Z3868,Z583⟩,⟨(R u84 Z891 84),Z2411,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1182,Z2753,Z1182,Z1182⟩⟩,⟨⟨Z334,(R Z1603 u93 93),(R (R Z3207 u122 122) u128 128),Z334⟩,⟨(R u7 Z720 7),(R u120 Z2057 120),Z4048,(R u7 Z720 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2472,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u120 Z1228 120),Z2806,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z422 65),Z1712,Z3317,(R u65 Z422 65)⟩,⟨Z775,Z2222,Z4157,Z775⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z2565 u58 58) u178 178),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R u120 Z2907 120) u128 128),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u29 Z1470 29) u30 30) u157 157),(R (R u121 Z2945 121) u122 122),(R u65 Z63 65)⟩,⟨Z529,Z1865,Z3665,Z529⟩,⟨(R u65 Z849 65),Z2358,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),(R u60 Z2661 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u84 Z186 84),(R u29 Z1564 29),(R u121 Z3136 121),(R u84 Z186 84)⟩,⟨(R Z596 u92 92),(R u101 Z1937 101),(R (R Z3951 u42 42) u106 106),(R Z596 u92 92)⟩,⟨(R u84 Z901 84),Z2420,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1210,Z2771,Z1210,Z1210⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z342 7)⟩,⟨(R u71 Z740 71),(R u121 Z2102 121),(R (R Z4105 u42 42) u106 106),(R u71 Z740 71)⟩,⟨(R u84 Z950 84),(R Z2485 u128 128),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 Z1244 57),(R u120 Z2833 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨(R u14 Z446 14),Z1754,Z3324,(R u14 Z446 14)⟩,⟨Z790,Z2267,Z790,Z790⟩,⟨(R u29 Z1032 29),(R Z2593 u122 122),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u57 Z2924 57),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1541,(R u121 Z3039 121),(R u65 Z67 65)⟩,⟨(R Z540 u67 67),Z1870,Z3754,(R Z540 u67 67)⟩,⟨Z864,Z2382,Z864,Z864⟩,⟨(R u71 Z1163 71),(R u120 (R u84 Z2680 84) 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z289,Z1584,Z3158,Z289⟩,⟨(R u29 (R u14 Z609 14) 29),Z2011,Z4017,(R u29 (R u14 Z609 14) 29)⟩,⟨(R u84 Z905 84),(R Z2434 u103 103),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u84 Z1219 84),(R u120 Z2783 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3252,(R u71 Z366 71)⟩,⟨(R u71 Z749 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z4132 u42 42) u106 106),(R u71 Z749 71)⟩,⟨(R u84 Z999 84),(R u57 Z2503 57),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z1265 121),(R u120 Z2839 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z469,Z1773,Z3384,Z469⟩,⟨Z802,(R (R Z2275 u106 106) u124 124),Z802,Z802⟩,⟨Z1080,(R (R Z2616 u59 59) u179 179),Z1080,Z1080⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2928 57),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1388 u92 92),(R u121 Z2938 121),(R u65 Z21 65)⟩,⟨Z503,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3501,Z503⟩,⟨(R u1 Z817 1),Z2325,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1124,Z2643,Z1124,Z1124⟩⟩,⟨⟨Z156,Z1553,(R u57 Z3110 57),Z156⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1905,Z3825,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z883,Z2401,Z883,Z883⟩,⟨(R u71 Z1172 71),(R u120 (R u84 Z2692 84) 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1597,Z3204,(R u71 Z321 71)⟩,⟨(R u7 Z710 7),(R u120 Z2054 120),Z4035,(R u7 Z710 7)⟩,⟨Z932,(R (R (R Z2461 u44 44) u64 64) u176 176),Z932,Z932⟩,⟨(R u84 Z1225 84),(R u120 Z2794 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1656 u128 128),(R Z3260 u128 128),(R u1 Z389 1)⟩,⟨(R u14 Z770 14),Z2219,(R (R Z4139 u42 42) u106 106),(R u14 Z770 14)⟩,⟨(R u84 Z1009 84),(R u121 Z2529 121),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1288,(R u120 Z2889 120),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1392 u92 92),(R u121 Z2942 121),(R u1 Z37 1)⟩,⟨Z522,Z1845,Z3613,Z522⟩,⟨(R u65 Z843 65),Z2343,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1132 7),(R u60 Z2649 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨(R u84 Z181 84),(R u29 Z1557 29),(R u57 Z3117 57),(R u84 Z181 84)⟩,⟨Z585,(R u101 Z1933 101),Z3942,Z585⟩,⟨(R u84 Z892 84),Z2414,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1184,Z2758,Z1184,Z1184⟩⟩,⟨⟨(R u7 Z339 7),(R Z1605 u93 93),(R (R Z3210 u122 122) u128 128),(R u7 Z339 7)⟩,⟨(R u7 Z725 7),(R Z2059 u103 103),(R (R Z4070 u42 42) u106 106),(R u7 Z725 7)⟩,⟨(R u84 Z945 84),Z2479,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1235,Z2824,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z424 65),Z1728,Z3319,(R u65 Z424 65)⟩,⟨Z776,Z2254,Z776,Z776⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2588 u122 122),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R u120 Z2909 120) u128 128),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R u29 Z1472 29) u30 30) u157 157),(R u121 Z3036 121),(R u65 Z64 65)⟩,⟨Z532,Z1867,Z3666,Z532⟩,⟨(R u65 Z851 65),Z2369,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1148 7),(R u120 Z2674 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u84 Z187 84),(R u29 Z1565 29),(R u121 Z3137 121),(R u84 Z187 84)⟩,⟨(R Z597 u92 92),(R u101 Z1939 101),Z3958,(R Z597 u92 92)⟩,⟨(R u84 Z902 84),Z2421,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u120 Z1212 120),Z2773,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z344 7)⟩,⟨(R u71 Z742 71),(R u121 Z2106 121),Z4106,(R u71 Z742 71)⟩,⟨(R u84 Z952 84),(R Z2486 u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z1245 57),(R u120 Z2834 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u14 Z451 14),(R (R Z1760 u97 97) u106 106),Z3328,(R u14 Z451 14)⟩,⟨Z791,(R (R Z2270 u106 106) u124 124),Z791,Z791⟩,⟨(R (R Z1075 u69 69) u93 93),Z2594,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u57 Z2925 57),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1544,(R u121 Z3040 121),(R u65 Z69 65)⟩,⟨(R Z541 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3756,(R Z541 u67 67)⟩,⟨Z869,Z2388,Z869,Z869⟩,⟨(R u71 Z1165 71),(R u84 Z2683 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1585,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z2026,Z4022,(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨(R u84 Z906 84),Z2435,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u120 Z2790 120),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z1634,Z3255,(R u71 Z367 71)⟩,⟨(R u71 Z751 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z4133 u42 42) u106 106),(R u71 Z751 71)⟩,⟨(R u84 Z1000 84),(R u121 Z2516 121),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z1270 121),(R u120 Z2841 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z480,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3385,Z480⟩,⟨Z803,(R u37 Z2278 37),Z803,Z803⟩,⟨Z1083,(R (R Z2618 u59 59) u179 179),Z1083,Z1083⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1389 u92 92),(R u121 Z2939 121),(R u65 Z22 65)⟩,⟨Z509,Z1818,Z3505,Z509⟩,⟨(R u1 Z823 1),Z2329,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1125,Z2644,Z1125,Z1125⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u29 Z1554 29),(R u57 Z3111 57),(R (R Z162 u3 3) u20 20)⟩,⟨Z573,(R u37 Z1910 37),Z3854,Z573⟩,⟨Z884,(R Z2404 u39 39),Z884,Z884⟩,⟨(R u71 Z1174 71),(R u37 Z2716 37),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1598,(R (R Z3205 u122 122) u128 128),(R u71 Z330 71)⟩,⟨(R u7 Z713 7),Z2055,Z4038,(R u7 Z713 7)⟩,⟨Z935,Z2463,Z935,Z935⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u120 Z2795 120),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1657 u92 92) u128 128),(R Z3261 u128 128),(R u1 Z392 1)⟩,⟨(R u14 Z772 14),Z2220,Z4145,(R u14 Z772 14)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2537 u97 97),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u120 Z2901 120),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u29 Z1468 29) u30 30) u157 157),(R u121 Z2943 121),(R u1 Z43 1)⟩,⟨Z523,Z1846,Z3645,Z523⟩,⟨(R u65 Z845 65),(R u14 Z2345 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1135 7),Z2650,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u84 Z183 84),Z1560,(R u57 (R u29 Z3118 29) 57),(R u84 Z183 84)⟩,⟨(R Z593 u92 92),(R u101 Z1934 101),Z3943,(R Z593 u92 92)⟩,⟨(R u84 Z894 84),Z2415,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1196,Z2762,Z1196,Z1196⟩⟩,⟨⟨(R u7 Z340 7),Z1606,Z3211,(R u7 Z340 7)⟩,⟨(R u71 Z736 71),Z2064,Z4071,(R u71 Z736 71)⟩,⟨(R u84 Z947 84),(R Z2482 u128 128),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z1239 57),(R (R Z2829 u39 39) u56 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z440,Z1750,Z3321,Z440⟩,⟨Z777,Z2256,Z777,Z777⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2589 u122 122),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R u120 Z2910 120) u128 128),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1537,(R u121 Z3037 121),(R u65 Z65 65)⟩,⟨Z535,Z1868,Z3670,Z535⟩,⟨(R u65 Z853 65),(R (R Z2377 u78 78) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1149 7),(R u84 Z2677 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R Z189 u67 67),(R u29 Z1566 29),(R u121 Z3142 121),(R Z189 u67 67)⟩,⟨(R Z598 u92 92),(R u101 Z1940 101),Z4002,(R Z598 u92 92)⟩,⟨(R u84 Z903 84),Z2427,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u84 Z1213 84),(R u120 Z2780 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z362 71)⟩,⟨(R u71 Z745 71),Z2170,Z4112,(R u71 Z745 71)⟩,⟨Z961,(R Z2487 u128 128),Z961,Z961⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u120 Z2836 120),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z1763 u97 97) u106 106),Z3351,(R u14 Z452 14)⟩,⟨Z794,(R (R Z2272 u106 106) u124 124),Z794,Z794⟩,⟨Z1076,Z2613,Z1076,Z1076⟩,⟨Z1341,(R u57 Z2926 57),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1547 u78 78) u93 93),(R u121 Z3041 121),(R u65 Z70 65)⟩,⟨(R Z545 u67 67),(R u101 Z1891 101),Z3820,(R Z545 u67 67)⟩,⟨Z873,Z2392,Z873,Z873⟩,⟨(R u71 Z1167 71),(R u120 Z2685 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1586,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z653 14),(R u120 Z2049 120),(R (R Z4025 u42 42) u106 106),(R u14 Z653 14)⟩,⟨Z910,(R (R (R Z2456 u44 44) u64 64) u176 176),Z910,Z910⟩,⟨Z1222,(R u120 Z2791 120),Z1222,Z1222⟩⟩,⟨⟨(R u71 Z369 71),Z1635,Z3257,(R u71 Z369 71)⟩,⟨Z758,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4134 u42 42) u106 106),Z758⟩,⟨(R u84 Z1002 84),(R u121 Z2519 121),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z1271 121),Z2850,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z493,Z1799,Z3388,Z493⟩,⟨Z804,(R u101 Z2304 101),Z804,Z804⟩,⟨Z1089,Z2639,Z1089,Z1089⟩,⟨Z1378,(R u121 Z2935 121),Z1378,Z1378⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2448948 ok2448948)
