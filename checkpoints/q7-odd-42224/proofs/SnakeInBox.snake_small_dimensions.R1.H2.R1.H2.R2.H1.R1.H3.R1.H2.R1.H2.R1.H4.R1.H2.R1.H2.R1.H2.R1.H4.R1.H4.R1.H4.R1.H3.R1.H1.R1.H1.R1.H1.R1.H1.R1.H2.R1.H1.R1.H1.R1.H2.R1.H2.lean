import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 11208532131) (lf 7046995977) (lf 139104127639781)) (node (node (lf 647199) (lf 17046757502) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 46734814781461) (lf 16980598971)) (node (node (lf 99516339626117) (lf 16644472884) (lf 99516339626117) (lf 99516339626117)) (lf 97318457409680) (lf 123709890863261) (lf 3547567)) (node (node (lf 10478164982626875768844) (lf 14362992726) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1564735) (lf 13134568226422340206628) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (lf 12148056227) (lf 1925315) (lf 69826438324327)) (node (node (lf 5435957261) (lf 16644243480) (lf 5435957261) (lf 5435957261)) (lf 11068532859376786292748) (lf 122610110881943) (lf 141304224653533)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 12617949332) (lf 105784551419033653416149022) (lf 3227927)) (node (node (lf 4228112411) (lf 15435874388) (lf 4228112411) (lf 4228112411)) (lf 105015911309471) (lf 13208364209916567142438) (lf 3490121))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 1368103) (lf 15906480325) (lf 1657385143260282928)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 6241869907) (lf 1720444884026638398)) (node (node (lf 119307817394327) (lf 647232) (lf 119307817394327) (lf 119307817394327)) (lf 4362526773) (lf 12986944728738600452128) (lf 3457315)) (node (node (lf 18144022470681) (lf 16644866148) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 16712016103) (lf 3424599))) (node (node (node (lf 24740957921293) (lf 1695879) (lf 24740957921293) (lf 24740957921293)) (lf 15637733513) (lf 794705) (lf 17181909208)) (node (node (lf 46731190509587) (lf 126455380754476) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 53332555816989) (lf 141304291885280)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 1126004372998013082) (lf 6913040483) (lf 3473717)) (node (lf 88521357631641) (lf 112163408068740) (lf 9224444023324234498218) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 15235080355) (lf 1477237857751433224) (lf 139104127590573)) (node (node (lf 1302673) (lf 100065759117336) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 12544200348022960848916) (lf 16846250171)) (node (node (lf 810733705035423876) (lf 12214337590) (lf 810733705035423876) (lf 810733705035423876)) (lf 3557187603) (lf 1008927827197264028) (lf 3227913)) (node (node (lf 121506572230805) (lf 15302516836) (lf 121506572230805) (lf 121506572230805)) (lf 69823350956091) (lf 125909316706469) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 5436448837) (lf 140203773452463)) (node (node (lf 3288604689) (lf 98966515908636) (lf 3288604689) (lf 3288604689)) (lf 103915460059301) (lf 999917878962176150) (lf 1153060609606910172)) (node (node (lf 7896026205551422750854) (lf 12482895930) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 140202833862871) (lf 3522841)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 1071984270166999238) (lf 3260747))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 10846928735012479320070) (lf 1695823) (lf 1007699)) (node (node (lf 3422773267) (lf 98967589650476) (lf 3422773267) (lf 3422773267)) (lf 7449485359) (lf 104576584825608357357961242) (lf 140204578824383)) (node (node (lf 720660063086346376) (lf 15033172032) (lf 720660063086346376) (lf 720660063086346376)) (lf 171527438237720) (lf 1585320401323032608) (lf 3326245)) (node (node (lf 53330676293663) (lf 138553901154406) (lf 53330676293663) (lf 53330676293663)) (lf 1728707) (lf 7449976939) (lf 3359067))) (node (node (node (lf 9887797121270329483268) (lf 14362402902) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96768164659336) (lf 123709085556881) (lf 8523849851)) (node (node (lf 46730922074117) (lf 100067638165556) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 68725987057749) (lf 3195139)) (node (node (lf 120409073868947) (lf 15302418532) (lf 120409073868947) (lf 120409073868947)) (lf 103916399599773) (lf 6913024035) (lf 3408183)) (node (lf 123705863938201) (lf 6912925767) (lf 7315742765) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (lf 55528357404707) (lf 12175328519692063703106) (lf 1067481769849749676)) (node (node (lf 1433735) (lf 13087473688) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (node (lf 47832447049751) (lf 13893025846) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 1826911) (lf 3162383)) (node (node (lf 8117288054694580748428) (lf 2031823) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705591) (lf 1044961022799544484) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 5167947789) (lf 7449976913)) (node (node (lf 11879456909) (lf 10469531676) (lf 11879456909) (lf 11879456909)) (lf 130304812884133) (lf 136904298930391) (lf 1153060608667254972)) (node (node (lf 2214797335) (lf 123157785346106) (lf 2214797335) (lf 2214797335)) (lf 30239992635415) (lf 140202699612319) (lf 3326235)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 1144019320927797406) (lf 1071983720075411622) (lf 3375445))) (node (node (node (lf 1677860873) (lf 12214919222) (lf 1677860873) (lf 1677860873)) (lf 15503581351) (lf 909391) (lf 679987)) (node (node (lf 10403094675) (lf 11543273516) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14832853147) (lf 1153061709118423230)) (node (node (lf 972865490711117960) (lf 16912449600) (lf 972865490711117960) (lf 972865490711117960)) (lf 105016045559979) (lf 141302345490593) (lf 3391789)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 6778626117) (lf 109412288176133265261609002) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (lf 127555161325704) (lf 5839167571) (lf 8523833451)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 4362477615) (lf 68725987057693) (lf 3285391)) (node (node (lf 1286173) (lf 2031811) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 15369789603) (lf 3277113)) (node (lf 1008894837821505680) (lf 8486466157489704943750) (lf 7315693613) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3506547) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 1925325) (lf 8523735147)) (node (node (lf 927837191354318982) (lf 117657945423896) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 122610110882003) (lf 208915598770268)) (node (node (lf 118207768879251) (lf 125356540198966) (lf 118207768879251) (lf 118207768879251)) (lf 3557072917) (lf 53332690001951) (lf 3326223)) (node (node (lf 8117414157133615890572) (lf 17047347326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672799) (lf 61029808365639) (lf 3375433))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 100344827939109294114897932) (lf 7047094321)) (node (node (lf 11879587985) (lf 10469670940) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486564) (lf 136354476007638) (lf 69826438225983)) (node (node (lf 10330320810210796666888) (lf 138550948364346) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12752183462) (lf 53332690051153) (lf 3440927)) (node (node (lf 12819095703) (lf 16644833376) (lf 12819095703) (lf 12819095703)) (lf 4362477601) (lf 860263) (lf 3490133))) (node (node (node (lf 10268778629) (lf 1105984) (lf 10268778629) (lf 10268778629)) (lf 8486322024707295297670) (lf 1958095) (lf 1859795)) (node (node (lf 14161240211) (lf 11543412780) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 9224371956933029675162) (lf 141304359002337)) (node (node (lf 50029725442067) (lf 1695939) (lf 50029725442067) (lf 50029725442067)) (lf 855787295844155546) (lf 9445746397716005126304) (lf 3522863)) (node (lf 53330676293657) (lf 55531042086981) (lf 16040943843) (lf 3440993))) (node (node (node (lf 112711552966797) (lf 2031751) (lf 112711552966797) (lf 112711552966797)) (lf 58826892337187) (lf 5839151123) (lf 8255135803)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 4362477585) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 18143888187405) (lf 17047249022) (lf 18143888187405) (lf 18143888187405)) (lf 1135011022429913260) (lf 8634112179769926238370) (lf 3440955)) (node (lf 2885984291) (lf 7047094343) (lf 68726792429645) (lf 3506535))))) (node (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (lf 11476967587) (lf 1477237857751449668) (lf 130307900350637)) (node (node (lf 647215) (lf 85772107743256) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 1531274456545771588) (lf 17114816747)) (node (node (lf 702645114753925252) (lf 138550545711156) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691421747) (lf 139103322218653) (lf 3383707)) (node (node (lf 88521223397525) (lf 15033172047) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244535) (lf 13134550210374361710628) (lf 3326271))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 15369281699) (lf 1925339) (lf 69826438291503)) (node (node (lf 2214731785) (lf 138548666662936) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786243596) (lf 119311441649815) (lf 141304224653501)) (node (node (lf 118209782145171) (lf 12482773050) (lf 118209782145171) (lf 118209782145171)) (lf 12148048020) (lf 105785658228184424664121374) (lf 3277079)) (node (node (lf 6375596059) (lf 2031700) (lf 6375596059) (lf 6375596059)) (lf 140200551866551) (lf 13208364209366475784230) (lf 3162443))) (node (node (node (lf 581639) (lf 10469212167) (lf 581639) (lf 581639)) (lf 56628003266595) (lf 15906611405) (lf 1657385142991847472)) (node (node (lf 1812111379) (lf 16644276252) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 8255152219) (lf 141304358985919)) (node (node (lf 119307280507017) (lf 1695808) (lf 119307280507017) (lf 119307280507017)) (lf 3691421721) (lf 1585320401457348640) (lf 3178789)) (node (node (lf 35736342749213) (lf 138553766936676) (lf 35736342749213) (lf 35736342749213)) (lf 811075) (lf 16712016101) (lf 3473751))) (node (node (node (lf 24740957888517) (lf 688135) (lf 24740957888517) (lf 24740957888517)) (lf 15637815461) (lf 6510223377) (lf 16712007896)) (node (node (lf 46732801122323) (lf 16644407340) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 68725718605909) (lf 141304157634784)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665325) (lf 7181475939) (lf 3506485)) (node (lf 123705863954589) (lf 1026932878448541828) (lf 1941613) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 647245) (lf 130307497500845)) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 1531274456545656852) (lf 16846119099)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 1135030266232520860) (lf 3178765)) (node (node (lf 121506572230797) (lf 15435874383) (lf 121506572230797) (lf 121506572230797)) (lf 69823350956087) (lf 130307766132901) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 12148121765) (lf 6241787981) (lf 1076488969238724782)) (node (node (lf 5436088337) (lf 100066027552796) (lf 5436088337) (lf 5436088337)) (lf 130303739125925) (lf 972895731106496662) (lf 1153060609606910140)) (node (node (lf 1253401) (lf 13893058618) (lf 1253401) (lf 1253401)) (lf 3691405351) (lf 123710025162911) (lf 3195163)) (node (node (lf 86441664369572614550798358) (lf 125358687682646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551833759) (lf 1071984270166999206) (lf 3293515))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (lf 12282290339) (lf 663631) (lf 1007667)) (node (node (lf 5570256915) (lf 100067101294636) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 14967087323) (lf 140203773386943)) (node (node (lf 972865490711134356) (lf 15301640256) (lf 972865490711134356) (lf 972865490711134356)) (lf 1531963) (lf 123710025212121) (lf 3227943)) (node (node (lf 35736342732825) (lf 139653412798566) (lf 35736342732825) (lf 35736342732825)) (lf 1859779) (lf 7449960547) (lf 3277149))) (node (node (node (lf 86321394720901) (lf 15033171975) (lf 86321394720901) (lf 86321394720901)) (lf 127555161342116) (lf 123159329751244) (lf 8389615723)) (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 53332555767837) (lf 3227907)) (node (node (lf 981871590655615122) (lf 15435874371) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3424567)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 68726792478765) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 55528894275619) (lf 1695949) (lf 1135037413930401964)) (node (node (lf 1433759) (lf 10201194520) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 1540282755446358038) (lf 208915598884972)) (node (node (lf 84022336846697872777953286) (lf 12214501430) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187621) (lf 53332690034775) (lf 3211535)) (node (node (lf 8117414157133615939732) (lf 16912449615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705583) (lf 1062975421309026468) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (lf 15369412773) (lf 7315628109) (lf 7449976881)) (node (node (lf 14026940557) (lf 13087506460) (lf 14026940557) (lf 14026940557)) (lf 130303739076749) (lf 123709622509721) (lf 2089087)) (node (node (lf 2214797333) (lf 125356808634426) (lf 2214797333) (lf 2214797333)) (lf 11437260579116744491030) (lf 8265145767599913156766) (lf 3391773)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 4362592305) (lf 1908841) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 12482723847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15503646887) (lf 1712335) (lf 1666398938913718322)) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 14967070931) (lf 1153061708313116862)) (node (node (lf 1269787) (lf 17046683712) (lf 1269787) (lf 1269787)) (lf 138001528627387) (lf 9445746397716005191888) (lf 3457325)) (node (lf 53330676293661) (lf 6778691653) (lf 16040960235) (lf 3342687))) (node (node (node (lf 112711552868493) (lf 15435874311) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 6107603027) (lf 8523833435)) (node (node (lf 83417800140907063963435012) (lf 12080242740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605713) (lf 68725718556749) (lf 3293443)) (node (node (lf 18143888236565) (lf 16912449603) (lf 18143888236565) (lf 18143888236565)) (lf 139100905971869) (lf 15772475619) (lf 3309881)) (node (lf 1008894837821472912) (lf 5436399685) (lf 8389501005) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 10773132750418740527108) (lf 1794255) (lf 8523735143)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 119311441748167) (lf 141304224768237)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 1387137825643986964) (lf 69825498701855) (lf 3522835)) (node (node (lf 1302559) (lf 14362001492) (lf 1302559) (lf 1302559)) (lf 96111964126363120197550110) (lf 13208364209916567371846) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 14027432133) (lf 1657385143260479568)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 123159866687640) (lf 1720444884832075870)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 12752183446) (lf 53332690051105) (lf 3178785)) (node (node (lf 14966579351) (lf 138553498501216) (lf 14966579351) (lf 14966579351)) (lf 1441187619047604256) (lf 860261) (lf 3539285))) (node (node (node (lf 10268844169) (lf 1597575) (lf 10268844169) (lf 10268844169)) (lf 11208532105) (lf 1712209) (lf 16779067602)) (node (node (lf 945840594210685075) (lf 117659287601196) (lf 945840594210685075) (lf 945840594210685075)) (lf 12819243183) (lf 1810525) (lf 141304358969569)) (node (node (lf 50031738724379) (lf 688195) (lf 50031738724379) (lf 50031738724379)) (lf 1126004373065261226) (lf 9445746397715736690848) (lf 3211569)) (node (lf 53330676293649) (lf 46734412128261) (lf 16846282987) (lf 3473761))) (node (node (node (lf 918828892453707908) (lf 16912449543) (lf 918828892453707908) (lf 918828892453707908)) (lf 58827831877675) (lf 14698602707) (lf 17114833147)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 11215908654132681342992) (lf 139103322218715) (lf 3449251)) (node (node (lf 51129505521685) (lf 688207) (lf 51129505521685) (lf 51129505521685)) (lf 1135011022429913244) (lf 1876069) (lf 3473723)) (node (lf 3422904355) (lf 5436399625) (lf 68726792429613) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235063971) (lf 1477237857080344584) (lf 139104127639725)) (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 1531274456545771540) (lf 17114816731)) (node (node (lf 810733705035423890) (lf 139650057355316) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959857203) (lf 139103053652125) (lf 3178761)) (node (node (lf 88521223397517) (lf 15034081376) (lf 88521223397517) (lf 88521223397517)) (lf 35738356244527) (lf 13134568224772871192612) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 1053962173398220994) (lf 140203773485287)) (node (node (lf 3288473609) (lf 139648178307096) (lf 3288473609) (lf 3288473609)) (lf 97318390292645) (lf 122609976631495) (lf 141304224522429)) (node (node (lf 118209782210711) (lf 12482797626) (lf 118209782210711) (lf 118209782210711)) (lf 103366241058964) (lf 105785658223678075989245982) (lf 3326231)) (node (node (lf 4228112407) (lf 16912449620) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 131407277777123) (lf 3195211))) (node (node (node (lf 1122439) (lf 10470088732) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 14832738445) (lf 1657384043480219696)) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 6376087579) (lf 141304358887615)) (node (node (lf 119307817394325) (lf 688192) (lf 119307817394325) (lf 119307817394325)) (lf 4362526745) (lf 12986944728738600452128) (lf 3227941)) (node (node (lf 35736342749209) (lf 139653278580836) (lf 35736342749209) (lf 35736342749209)) (lf 1614019) (lf 136355080093924) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 1106004) (lf 42334217805837) (lf 42334217805837)) (lf 15637717129) (lf 663569) (lf 140754200363224)) (node (node (lf 29139004497941) (lf 138550008840236) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 51133398294557) (lf 3162371)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665309) (lf 6778806307) (lf 3522869)) (node (lf 123705863954585) (lf 125357547602052) (lf 7315742821) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (lf 1017906985415508131) (lf 745551) (lf 139104127393965)) (node (node (lf 1695889) (lf 10201071640) (lf 1695889) (lf 1695889)) (lf 1053937981860438178) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 3959840803) (lf 1135028616763637916) (lf 3195149)) (node (node (lf 121508719730837) (lf 15436734566) (lf 121508719730837) (lf 121508719730837)) (lf 69823350956079) (lf 1062977070778040516) (lf 3473729))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 5436448781) (lf 1144045712696787118)) (node (node (lf 5436219409) (lf 102265050841116) (lf 5436219409) (lf 5436219409)) (lf 130303739125901) (lf 999917878962077846) (lf 1153060609606779068)) (node (node (lf 13745439023113) (lf 12482936890) (lf 13745439023113) (lf 13745439023113)) (lf 3691405335) (lf 140202833862815) (lf 3244315)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 860289795624386718) (lf 1044962122311188646) (lf 3342667))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (lf 15503515811) (lf 647239) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 102266124582956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 14832853203) (lf 1153061709118554334)) (node (node (lf 972861642219094152) (lf 15435874368) (lf 972861642219094152) (lf 972861642219094152)) (lf 11585104751532957909034) (lf 123710025179345) (lf 3326247)) (node (node (lf 53328528777241) (lf 16913465468) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 7449960491) (lf 3211615))) (node (node (node (lf 95117487743109) (lf 15033491552) (lf 95117487743109) (lf 95117487743109)) (lf 127554490237064) (lf 114912791199888) (lf 8389615707)) (node (node (lf 46731190509573) (lf 12080119860) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622125) (lf 68725987057741) (lf 3252619)) (node (node (lf 981886983952629915) (lf 15436636262) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 15504023779) (lf 3506487)) (node (lf 123705863905425) (lf 963883583311200390) (lf 8389501029) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 1679555) (lf 1957999)) (node (node (lf 1695903) (lf 13892780056) (lf 1695903) (lf 1695903)) (lf 26941055131661) (lf 1540278906820018198) (lf 208915598884956)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 3557187605) (lf 69825498701915) (lf 3244303)) (node (node (lf 8117414157133615939724) (lf 16913129596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705567) (lf 1062977070777794724) (lf 3227975))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 6241755149) (lf 7449747505)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 130304812884109) (lf 136903762043033) (lf 69827243663455)) (node (node (lf 1677893641) (lf 126456320278586) (lf 1677893641) (lf 1677893641)) (lf 105015642742935) (lf 9371954918371161129118) (lf 3440925)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 4362592289) (lf 7047274597) (lf 3424597))) (node (node (node (lf 84122371432581) (lf 12483354682) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298467) (lf 1695943) (lf 2056419)) (node (node (lf 10403111059) (lf 11543371820) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 14967070875) (lf 1148555359906676926)) (node (node (lf 32437673631771) (lf 1695811) (lf 32437673631771) (lf 32437673631771)) (lf 105015911211163) (lf 8302034753247350751392) (lf 3522861)) (node (lf 35736342700049) (lf 5704818693) (lf 15906726115) (lf 3375457))) (node (node (node (lf 95118293049477) (lf 15436144742) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 5704933395) (lf 8523833403)) (node (node (lf 86321931657363) (lf 13893009460) (lf 86321931657363) (lf 86321931657363)) (lf 4362477613) (lf 51132995575837) (lf 3326211)) (node (node (lf 51129237069845) (lf 16913031292) (lf 51129237069845) (lf 51129237069845)) (lf 139100905906333) (lf 15504007331) (lf 3359035)) (node (lf 1335331) (lf 7047012421) (lf 8389500973) (lf 3424615)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 10773348923200854310916) (lf 1925327) (lf 7449927727)) (node (node (lf 1140957193) (lf 125354526933016) (lf 1140957193) (lf 1140957193)) (lf 59926403915789) (lf 119311441748119) (lf 141304224768189)) (node (node (lf 118208171548823) (lf 16644489270) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 69825364451415) (lf 3277077)) (node (node (lf 2214846487) (lf 15033172052) (lf 2214846487) (lf 2214846487)) (lf 96114251522628260181950494) (lf 13208364209916567371814) (lf 3424585))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 125906229436549) (lf 14832771277) (lf 1657385143260479536)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 1794139) (lf 1720444884832075838)) (node (node (lf 84122774184073) (lf 548928) (lf 84122774184073) (lf 84122774184073)) (lf 12282282134) (lf 53332555735073) (lf 3211553)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 565315) (lf 136904835916005) (lf 3359063))) (node (node (node (lf 684626317392527492) (lf 1695751) (lf 684626317392527492) (lf 684626317392527492)) (lf 15637733541) (lf 663629) (lf 141303956185305)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 53332555817045) (lf 141304224751841)) (node (node (lf 10404368998033204142098) (lf 1597524) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1126004373065261210) (lf 9445746396616225063072) (lf 3375413)) (node (lf 87045020344130017658339344) (lf 125907840311429) (lf 16040943787) (lf 3490145))) (node (node (node (lf 647185) (lf 16912539772) (lf 647185) (lf 647185)) (lf 32438747488291) (lf 14430134419) (lf 16980599019)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 139103053766813) (lf 3482023)) (node (node (lf 51129505521677) (lf 1695828) (lf 51129505521677) (lf 51129505521677)) (lf 1135011022429847708) (lf 59930162274341) (lf 3506491)) (node (lf 6644129827) (lf 7047094341) (lf 59930162339885) (lf 3441003))))) (node (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 1477237857751449608) (lf 139104127590605)) (node (node (lf 1187975) (lf 98966247473176) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 1531270608053633044) (lf 17114816699)) (node (node (lf 810733704834072708) (lf 102266795671606) (lf 810733704834072708) (lf 810733704834072708)) (lf 3557187619) (lf 1135030266232520908) (lf 3211529)) (node (node (lf 121506840682651) (lf 15301640271) (lf 121506840682651) (lf 121506840682651)) (lf 35738356244511) (lf 13134568226422339960868) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 1679437) (lf 131407411994799)) (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (lf 103915728511147) (lf 999917878962176198) (lf 139104127525053)) (node (node (lf 7895918115861830975622) (lf 13087752250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241058964) (lf 140202833862875) (lf 3408153)) (node (node (lf 6375596055) (lf 17046683732) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 131407143526599) (lf 3244363))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 1812127763) (lf 139648446742556) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 6107586587) (lf 141304358756543)) (node (node (lf 119307280490633) (lf 14362001472) (lf 119307280490633) (lf 119307280490633)) (lf 4362510361) (lf 1585320401457250336) (lf 3309861)) (node (node (lf 53328528793625) (lf 16644882534) (lf 53328528793625) (lf 53328528793625)) (lf 1630403) (lf 1925227) (lf 3539287))) (node (node (node (lf 9887797112474236461060) (lf 14362001415) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15637815433) (lf 6510223377) (lf 2056315)) (node (node (lf 46731190542357) (lf 139649520484396) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 53332555767885) (lf 3187075)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 7181492323) (lf 3359031)) (node (lf 88521223381137) (lf 1630279) (lf 8389501035) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 876623) (lf 1135037413930598604)) (node (node (lf 1302663) (lf 10201096216) (lf 1302663) (lf 1302663)) (lf 1053944579064430763) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 47832446984211) (lf 12214460470) (lf 47832446984211) (lf 47832446984211)) (lf 3959840787) (lf 1135030266232406172) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 2031695) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956063) (lf 1062977070778040484) (lf 3506497))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (lf 15369347237) (lf 6241755205) (lf 1144045712428351662)) (node (node (lf 10805715085) (lf 10469507100) (lf 10805715085) (lf 10805715085)) (lf 130304812916909) (lf 999917328870719638) (lf 1139548160517701820)) (node (node (lf 1677910037) (lf 117660227125306) (lf 1677910037) (lf 1677910037)) (lf 3691307031) (lf 140202699612375) (lf 3277083)) (node (node (lf 12819112095) (lf 16644751446) (lf 12819112095) (lf 12819112095)) (lf 1144019321196232862) (lf 1071984270166769830) (lf 3440973))) (node (node (node (lf 1677795333) (lf 12214255623) (lf 1677795333) (lf 1677795333)) (lf 12282355879) (lf 778319) (lf 811059)) (node (node (lf 10134659219) (lf 11543248940) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 16846135515) (lf 1153061709118554302)) (node (node (lf 972865490711134344) (lf 2031680) (lf 972865490711134344) (lf 972865490711134344)) (lf 11585104751532957909018) (lf 123710025179297) (lf 3326251)) (node (node (lf 35736342732817) (lf 17047683198) (lf 35736342732817) (lf 35736342732817)) (lf 5704884293) (lf 7181459499) (lf 3277151))) (node (node (node (lf 112709673787525) (lf 15301640199) (lf 112709673787525) (lf 112709673787525)) (lf 127555161342088) (lf 1728595) (lf 8389615675)) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (lf 3288719405) (lf 53332555702301) (lf 3260675)) (node (node (lf 981886983952621714) (lf 2031683) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 15772459235) (lf 3211577)) (node (lf 725166411895472272) (lf 1035941177349128326) (lf 7315693645) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (lf 55528357404677) (lf 1794253) (lf 7449960551)) (node (node (lf 1695919) (lf 10201235480) (lf 1695919) (lf 1695919)) (lf 24741897609229) (lf 1540282755446259734) (lf 1711436586065690716)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (lf 29140480991253) (lf 69825498701911) (lf 3260687)) (node (node (lf 8117414155484147122316) (lf 17046683727) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216672815) (lf 1892455) (lf 3342663))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 7315496973) (lf 7315529777)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 136904298930329) (lf 69827243663423)) (node (node (lf 2214797321) (lf 16644522042) (lf 2214797321) (lf 2214797321)) (lf 104465886920854) (lf 1843297) (lf 3522845)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 35738356162593) (lf 7047274597) (lf 3473749))) (node (node (node (lf 9731907717) (lf 524295) (lf 9731907717) (lf 9731907717)) (lf 127005875364007) (lf 1827023) (lf 2056403)) (node (node (lf 14161207443) (lf 13892943916) (lf 14161207443) (lf 14161207443)) (lf 11879702699) (lf 14698569883) (lf 141304359002361)) (node (node (lf 32437539397651) (lf 1597519) (lf 32437539397651) (lf 32437539397651)) (lf 138001260044443) (lf 9445746397716005191840) (lf 3457327)) (node (lf 53328528744465) (lf 6778560517) (lf 15906726059) (lf 3408225))) (node (node (node (lf 112710479093893) (lf 2031623) (lf 112710479093893) (lf 112710479093893)) (lf 32438613270563) (lf 6107619411) (lf 8255266875)) (node (node (lf 99516071190675) (lf 12080283700) (lf 99516071190675) (lf 99516071190675)) (lf 3288702993) (lf 68725718556701) (lf 3350935)) (node (node (lf 51129237069837) (lf 17046683715) (lf 51129237069837) (lf 51129237069837)) (lf 851282596235411612) (lf 15772442787) (lf 3391803)) (node (lf 2617548835) (lf 4765294601) (lf 7315497005) (lf 3457383)))) (node (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (lf 11611185315) (lf 1794243) (lf 8523735087)) (node (node (lf 3288473613) (lf 126454038577176) (lf 3288473613) (lf 3288473613)) (lf 11068532859376786292772) (lf 122610110881991) (lf 139105067180221)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 12617949348) (lf 69825364418591) (lf 3211543)) (node (node (lf 4228128799) (lf 15301640276) (lf 4228128799) (lf 4228128799)) (lf 105015911309487) (lf 13208337187768711561254) (lf 3457353))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 8412526040113556504708) (lf 14832738501) (lf 13577299093589848621104)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (lf 8707709974640019669132) (lf 6376104027) (lf 1720444884831944766)) (node (node (lf 119307280507029) (lf 1597504) (lf 119307280507029) (lf 119307280507029)) (lf 104465886920854) (lf 1585320401457348688) (lf 3359011)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 581699) (lf 15638257893) (lf 3408215))) (node (node (node (lf 1155085) (lf 1105999) (lf 1155085) (lf 1155085)) (lf 15637815463) (lf 6510223437) (lf 17181909224)) (node (node (lf 46730922074131) (lf 125355869110316) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 68725987057755) (lf 141304291885304)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1126003273486385306) (lf 1859683) (lf 3424565)) (node (lf 87046200935750735069642768) (lf 125358017388738) (lf 15772442795) (lf 3514795))) (node (node (node (lf 385031) (lf 17046683655) (lf 385031) (lf 385031)) (lf 58827831861283) (lf 981902380672499858) (lf 16980599003)) (node (node (lf 99516071190661) (lf 126455917625396) (lf 99516071190661) (lf 99516071190661)) (lf 11879686289) (lf 139103322218701) (lf 3514795)) (node (node (lf 10478164982626875818004) (lf 14362001487) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1135011022027194524) (lf 13134568226422340206660) (lf 3522875)) (node (lf 87650737709102135901454371) (lf 5436383241) (lf 68726792233005) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27641078a9f11ce17044e585f113cf15842bf49d98cf6254c2d983d30df626644bc867d0b0e17c447383710642279c35880dd137a136c4ec8a6308c2231c3d981d314d12ae61e9888112f2178c2c387eb0dfa1edc2458b37137a13ac55c88c68df719ec48286fb140322943dec34712a51bee5a1867b139e25e44cc8881096a0fb437d89cb0b821c0e33e867b0caa16a459385ac8df719ec4e78b43096a26cc23884b7137a2414340893b060a199c32a83e91402197c34d8b1f12a611842dc840310221e643cd879d138a1c0c37c86fb0b1e1ef43d9878b045e1254247848311ce042c29d82f5167a0eea500c67b120a273c5a184b5136612dc4de868112760c1433385b31022170c4e2481187d211c41e985611402204440987030df21e643d887bf0806120c29c848e968719ec48289cf0d0224ec1828999110225e433386610cc61b742d98953137a0d1c1a08461114a24842e185c1138a272c1f783d30ac22d0c4d983e9080628043cc883310212d0e32b8b41823e12aa59fc3d30b76161a59ec38107060cec4904b3b896a198a59cc0ef1665298e5318582966f12c44d98b3587a62992599c4eb16630f4c2454b2f8d3a197a596c38106712cae25a8660965312dc3304b2785ce18b258fc655079a0f4c58f4b2582460cf2591c0eb090d2c8608f833a963f16344e24b1d8c0e163a3d4c24b06711bc620886f10f512c6e03c82c096330b7c1038290962f0dac14382be95ff15b42df8afe962b08d4136858f0b22110401683e0941b07945064b13823e0cf24f3c6b10d5619f44f34ab58cde0e4455a8692962316cc2bf85870ac208542e088e0961f19a428b84e9161b1afc559869496171f9c4128b098b02191c3494b0786b60d6434581b302d52c1630d85170c86123c4018b0390661ef23c0c0d109a205aa1cec085073a1c5c40087809603170c11a826c942328443ba4aff8446163a418c83110661d7257ec5db0cb51e8e12985ac8dcf1b9c3d1841095f7186c28b86c095f320843744af78cd21a4a57ac5d30c5a0ba4171835a83ef07dc1244af3836e135429a4af188e2124a577c405014e100a576c5610b392bae33a834c85bb0b9c16e826e95d319bc1c1869515cf27ec1dd4ae590521ed640e87b495b72b6c04c816307420d7256dc28315b52b8e30d863a95c315c42c747a58f4a104256fc37315712b761b1835c95b70e7c1ad4ad98dae1ab256bc6f90f66121a56ac30506352b4e1d283a701312b4636c8acf8a521b42566c21f04d12b2e142835e95931c9420886f78dee1eb2563c61b0c852b1628b86be955b0d741af81af15592b0e17e809895830e0419d4abf87460cea55ec24f073e0cda55dc0f906412ae6190831f01f2277255bc38107752ad635f8ab39446208a558c26f040209c2522c4e90a911fc652287f0955f093c04c4aad85c20262555c22304d92aa61128a9e8e67209c3994aa78ada1642552c5e309b61aa2551c3ab06752a86129826c953f0dc418f4a59896e296254ec67b0d512a6e1a0891c95330d044894a9781ee0c8a54ac68706c12a4e33485fb0d252a464fa859e951f0e041b04a8d89ee2a2e3378694951313ac2a44a8793ea160a542c6490d2929ce1518a730d252a0e405882a95030ea419b47618ec21faa53fc7eb10161eda53ec7df105929ee519854094f30b6c53bc1af013129d6125833c8ec30c6c37e87608e6f1c0439b4a7390561d4e405875294e32014537c8270fcd29b6110831e94d71f9c37c88050c8929a637c87d70a91299e37d87d894cb11c4243472b90421caa3a8c8270ea1298e326848694c303dc1904a5f8a9228ce51987b293fb27f43f34a5d8c121aaa52dc22b11bd25764ae801894b31b743324a5790ca25f404c47e9903a1fa2493c92710aa006252ac6fb0f6a122a529c99d134e1b6c4d14a51942a0eea527c5c30cbd293635d8a4b94461f52524c5710b21291e0db816a948b20cc4014a438c3a185c520c08508221c4c51fc8210f4928f619c833d0372049a51dc67b0d5528e62de865e8fbb1f7c3ee4a378a8628d64128a33904e1f5a518c9f9100928be5118802945b1a8c18f4a2b8d3a0c7a50aca1510611fd640e87f49453045c19d4a278b86163a512c4eb03a6150a511c833106128863fa881d106d287e2b685bf0b551dae40e876a943b094c19c85ad0b5e15cc174862c9437124c50cc837142f20743e04a1590661e1a3b2c7010ec9284e3298695102228464198822941f13dc34a4a0d83da0262505c8110ca5282623884f709091e5e3cb8719810a1bdc38c4a07848209a2502c3cd090d280e11c858e940311c432946ff8dfe1ee24ffc2c1057a080c14849fd904e1e224fdc78913f3209c41249f784660c8a4fac7e513e720cc3f8476790661d9a4f8c2050af127be0c0817f00c6055c0aa89ed800a021437488210e251c3e0c0817f00d2055c38786ed800a1bae37686ea93d7202c3f547918e021e424f4c8270f65279e27d84ff08492796044808b0759278e00284110dd6206c3d349e181ba0c8a3afc6fb0ebd1bd600286f70de9277e337869283d708ac18f41e383d6078c04c49dd844208c400c49db926624b41e984828843108400c49d989fa14142124247848e18742ce44ef88be13bc2a444e189c2144c2a149d7863e0c8407b80ff044200624eac3411201274e1a08345110d) (ReplayFast.packedGroup 6 0xfc622a83f087db11541f643ef88aa0fba3d2c8610f490fae22683bf07d5109642d8424802f005c212400d801a109200ac015084900664b28018901725d400c480991220062400c97100311ffe48680188ffb24fc00c47f791e200623f1c96100311f7e4b680188fa322cc00c47c992d200623e2c97900311ebe46980188f4b256400c478592ae006220fc41f00310f1e1e3801887930f2400c4415882a00621e2c3c500310f2e1e580188f071e143c1474d8f0a1d323a4c7850e911cc63c287308e4b1e1439244118fa21042002c7d100091bbe40086ee8e97206c3a5474590361d12390c81b0e411e5640d87948f2720843d246e990421ba2386c8210e19021640f808485ab1e4c16a40cd8f2603323aac7930ea91cfe40e873e8f3b20743ce4739904e1ce23bbc8270eed1eae3ef87c48f431f7c3d0471b90161c6a38ac80b0e291c4640587108f3f202c404475990161fda3abc80b0f3d132641984c883ff20cc0ff4653902e194a3a0c8190ca51cfe40a86528e73204c32945d18ffa174238dc7ff0ba115ae3f1856a89931f2426444398f5e10e2208c7ab08210b563ac82d48e2b1d5c16a41ff8e7e07fa388c74103fd06ae39c81aa819b1c6c06640858e220212379c7150109001637980048ddf1bbc0024b15801a2c525b0c3c316c12bd622c8af4822b078408a41f7807a07da58bc605162d09260208248822700fc089456b878615aa292c44f0a49148622785208a47113c2914053807a014a1f5c04307d52e261d18bd687c30f141f0405d808a0172235c45308d5049e02381268253011c094462b88b218aa12cc04904b114d622b853488ff0f2423f43df878a0f7a1f1c3c507c50f961e283e48c5b1164316462f88b218ba4f8c3cb13e115e61e585788a67115c29943f1878e0fc21f6c3c707d90fbe1e383ee8f030b8c5c4418983121e02579c45715e5155622b84530aa92bb630d8aec97b32d7434a47178e2e021257cc00515f21c7a5ebc6870da92a9e2df8aa697ab15b42c74a3f882228fc3e646e98dd200125e9c05704d115562aa898497a318542ce477f8f261dfa3bac8330ee929e605c8a7895870bfc5614bcf8ae208323a1c12306751b96002821d0dca207c3a14a0b9066282a3a7c28506b51cb6344835a8def03c4375c15d000a1bac39642818502104437b874e979b01640a744cf824a0cea222c4cf09961b4215ec443088a0af25e5c5db049e0ce25e4c00f008e001c022810702912f1e29486d4978b08b41344bc384a60cf25e0c11f09592efe04c8337808e012419b4bbd82d60d725ddc47313c52e9e28f851d14811cee5d3848287e714fc1f9848e83bb02140ee8711103e1cea5dcc22f0b291436209841b0a191c5e4008716976f145c5c04bb5899e13441ae4bb3926224ec28b892e976301c40c74baf845a09c208ac0f5022a052a5d6c6690d292eae1e68594975301d411682be974f19342408582895304642544ba5845e2a9a5d1c47109090fd624a83f509052e8622c84550b5d2e7e19d833902362aba5cec11702912e6e26684cb094d2e66024804b0b5d176e36986d108b2176c19c82530c552e5e1d483ab013111b6229846c94fb016c05e47b98f7229f434c4b958d2a2e4e3248482972311c424a4b8f88c219125c6c2510c5216aa287c56d0b51142e28784170a152e2e3288315090d2e262ee828c970f08d42c742b7843e0a1415b4b85850a08325c1c4770a26123a5c0c6690d7d2dfe12985ab0d8a0ce25bec10b09291c2640d870896f716e41f48b798806123c5bbcb030f31299e2a187c194ce1f025bac4ab095a11ec29a4a6988c22096534882496e727cc4114b71868224825b7c34112092db61e989c496d713c434a47ad8f5a1042585c82716152da61a2892094ef0cf419d82e514ed2d3e5a78b5e96cf1f642a44b65809a083c1344b6388e20f4c2438a7f0afd2d862b3856913c52d7e274848496bb19242424b5b84820cf25acc34712092d5e41487e9167d279e1e989e696ab0dbc18f4b5388e22d462428b4f8f721f7c4168694969b1a5c5a5cae509092d262588660968f11845a2c693168728c43224b3d8b86164259bc3e90b3d2cbe1258a3c963f1fac2bf4a83839a15223f5ca830fd52c6e3ec87e68e5317b434947018e021ca2389c71301092b7e1f48ac18ac2166a55cc67b0d3a269a52fc7bb14571e441dd49d78c1a2c6a16bc2d7051d1bee12983388d3f0dc40f5469d93ae1a7433d869f138a1bec4eec233063d275e33d89cf0cf61a7c52789c48df3042c560469f8b761a7c37c46fd8dba26f234fc67b139e1a7c37d80dd0cbe1a7419046f98cf6273c34f86fb0df2083c515865e8df319ec4e7869f165e0f4c37e86f90fae19ec4e7869f0df619ec44089790cbe2b7c4eb86dd118e22944a989bd0396276627587e788c2152234fc67b0d3e273a3d9c20f06451e9e3d384108dfb1ecc3f38a628d3f1bec340867b12761a7c34e86dd0cba0c8418f86fd1379204652f8b308dfb16cc4cc888112f2199c32b89dd0b82097406789cb07de0cf4255892113660c2c408469f8b661bec33d86610dfa1a7c190831f01ba083c55c46fd8cc20f4c37d867b13b21fac37e87b7163e03741908373118e039c45284b7096a26f44d984eb164f11c42414b1f89162cdc26d89bd0d6213ac1b988c693b316cc1e986fb0cf6)) (q (ReplayFast.packedGroup 6 0x33e61188221124d30362a48c0d0c8933de36b866099eb1d5c3ed4cf3943a241a661ccc30d9933c649586010c0e27b2677c56d0b5933b6483866f123d33ae39f882899d30bd42fa8ce7877633963228ce38f3e1e32670c0e7169713dc5a58a8c93f70bd42fa83bb13f61a4a64ecc9d119d18ce27481d919c2191c23085b90a921f543f087d713e61e444fc859d077618cc34c4ce183b213a466fca690d290b9e17282e70d9d337636d8b4899b30b7c66c4cdb82ca0d7266cc207051933361f485170b36151c3ee87f8898316cc0738ccd0b82170c4e489c3098218c45a489b08c630f4c2b083e916c629943d887b713e61d5c2cd8631080513062e189c307a617044e48561199a039c2d986db12a227440e5861b068e240c26088e50be20bd466bcc110afd13062b0899312e621ec66a89390712313c33a883d106a1e443bf89e914de0eec243848b0afe0bc417c8651098213d42f2834f02aa290266ac22b06c60c7a669c17f03020684034870d0e253346288855a999f170c4e14ccd81ce26ec0e684eb0b8631144e14ccb88ee11e44f14cc985160832517ca2f0c75331e57b8cc5946218f2661c6150b35324e1b78321063e08946494cc193d620ac3494cbf8a2e1aea65ec693146218ea65dc48b187a0f3c5204a5581ce13dc52a8a8c997315fc3268482996f320c46e831f064208946404cb588e6138c64c869492b3300c4ac8590996728bc3214a4d949a14fa658c8a715761eba657c8c10202325a656c8ab02021ffa655c4e914aa1a42654c7570f6d32761b78c9c994f2a3451a8ca2994b119c0eb8a44838305540e0817e994711840e68a449943191431e846708be290a64fc4e908c21a44204879d1051327618f8321006a08946054c9b8f6a1fa42c3857f041e193419380dd090d13260ad84c894ab29544144c9990521ed42414c97918203e43ef4c9588ea121a649c10101f2204a648c30f08ea1ce2647c5630afd3236326859e991703e4080878499131e9c2b286ec98b31e4c1cb8c591481321e395815c990b11cc2414c83917a0dbc46e4c81917a03e4080801898ff0f041de848291ab235442388d1148131f64c3896710de290263dc47b0cb531e62b8859298ef17bc2f2857d0f5a1bd423a80df090d31d64ca8017001a0054405481b92fa206a56dc67f0cfa22540068ada98e719f433f8bda902f09042ce4399902e233a1cbc399072e1c4a638c0f90202249a56dc8950cfa19fc56d4c5f98be121421784f898df03e4080880898db0dcc4574429885610a42454c6b86e20dcc4534c6987920f2c32d4c678896113c2a347cb88be139c29f442f890a10bc24344f98de21f2c27c4c65885215222e5c5cb0d75318e1e083bd090d318630486ae98bf11cc25f8484899311cc26e851509913176228844f0d75316e1e083c314150e5633a851b07290e4e33a839318b3187c35e4c578c2a16aa62ac73f106d314e11b832698a317bc3d34c4f87123002626c61b17f5312e081832298930734275846117e9311e6068642988b11844084c438be22392620c61b0d7530fe2a386350d8130f623984dd09090e561ca86be9877054c28884d8987328bc31e4c3785d218b261ac67d0c021aba40dc00d103530ce1b986ac98630a8c14f806704f630be373870a97b7250c5ed4c2d896212aa615c9490962251a4bcc00d12f130a61c6838f0de5309e537879a984b12c44a484eb16620f4c611c7b713d6160a5f2c6070c022f92610c67507122b125f2c8f517c9307e2e9862a983b0ce419e81b91837033c0934c1987a6102260bc1d9039622f260ac911002e003400a87fe982729bc2c04c1194e218f2607c535094d2fd65fa8642981b1f744064c0b81f21ff2604c0e709d61212603c0d70cb5301633a8ac4980715b42de858e980319d45f94bff958a24525fec5a90b5a0b9c3164bfb8d7628642474bf987a6160a5fbc4dd09ce1eb250aca1517e52fd640687dd0a912fce30d86bc97e31e744034bef8ac2167a5f6c79d106d27b600689ec92e300344b84beb8a2a146c52041ff84ee15a40ff4be988ea12125f3c6d712a52f9600b8015001a1fda5edc017002a00343fe48178d5a19fc358860d0c0a250c5ed8017102d2f8e08080f910012a564958a9497c317c459f4bdf844a0c7a54acbdb15292f7622f8a4097b71ab4358867d0cfe18340064bd794461af256dc017002a202254ac6ad0d6219f433f860d13db005c00a892692f3005c00a87d09037005c40d4975870214443684971802e0054400496d8dba25224b4c27704ea27b23cbc44d0f2e0faa4b2c2f50c8925862de856d12bb16442c7895988820f824abc6250b5124fe27881d302fd24360d980d5025123c617885e71481234e38c87d291670bfc17e8bbe9123087c125833d0672046c1cf809900b60bfc134485b850a1cb400b48498ade196a422c3a3152920ce15682ab00750c2618383090dd9207e345881f06b9209e1d1868706b5208602b80bc903f05a420f481d92fa0a14143800d10370054409481985060a143d28098902f00543fe481586d22b6a00cc86d0031202e43e880a90132104404480190f220023ffc8510ffd1ff642c87fc8fef21343fb481390ca25723f1c8690fc51f7e43a87de8fa321143e847c990e21f223e2c8810f891ebe42487ae884b2184212478590be1e121e3c04b078d) (ReplayFast.packedGroup 6 0x214c49289290f1620a434c86930a72130c29e8649092632840d283ba9a7b13a434c4d2d8b9224e449684e908e21e6c4f485c313b5340e130814e99e70f84303843f186f1abc32a858e960b15c42c8858f0c0e0f823b6cbf30c8e166a3b5c63517ba19c435e470b8eda1dac3d588371a59172668186d71276248c2e489310e1624d461b85b308c22c1448383450682222c47585c3126633cc6ac88cc99e7186c17a85f10c86201453789e712592c162e489231a061b5c3858935186e16cc582893110aa0fbc32e893b0c3624ac623811f0246222c1a388eb19f22a7c18f88cd06e60bd44568c49125933362888546988f12b45ba81bd099d30de68186d70e1624d449185c90cc616e46238907186e23ac1a3888b096a2c1669e83b51609311e2dc893b068a0e2c44584b51a7930de38589351a061b5c2e486630b7230dc19c833d070206e469e83af02460b6c67c826a986f340c2dc86d71276186c49185c91262092c61b88ad03a62c1425a888b125a312417a869f11992c162dc893108c224ec30d892f1a7a0fa466683b30c9a2c1261bc37318e20c8250dc339067a0e040858a1b0d811c2e6a88d030dae24ec49185c91262214c492892908c2356c32e8d5f1aba24cc2dd8cf3111612d44978bb3125a11c465987cb0e1616a45fe86150b8e311c520867309ba2932385c9231a061b5c6ad865d1abe33cc4458d5d12661c2c46685731ab223ac1a0890704a616bc61b83389abb15b4681865d0dae35745fe470b8b761c2a679c92b068a33ca6afc85507da128c25a888b068a2f0c4834d5d8ada10643008d1f9806347c2c6470b92460bd42e4893108c217c43228805100e29bc4968c0d167e0f4c456821511d60dcc64d4085810a1c2c0334d59953e08dc554837114c2249a6a8cd030dae24ec49185c912620e3c28d8d590faa1f645818a230f3a1b0430d89351aa2356e2e086629aa3118449d851b12460e3c360861b126a185432e8d5b1aa216ac2dd856d1265356e49d851b12460e3c360861b126a35744978ac50c92356a6aec4b511160d1412989069ab7066c4978493021604444838257075e0cea6acc9230b9224c40e48d030dae24ec28d8d5788c2151a6aac4a30b5932ce1c6861f05e232cc36047cb89ce0f3c3e58d539466120a6a2c6711a8935462d585af0ada0f9c499840307a624b26a7c471091d3536201859b1a9727cc3cc4c51845e300a3cac7950bca3142623c46703b60be462385469a93186c5f986c10ce22faa6a3c4610ac217bc1e88ae314e215fa6a2c6731481350e28b8beb0f2e0f442014d4181fa0c8269fc835107620e453787a10f3e160c2048643041e013417582689a7b24ec30d8931125e2ecc57d83e9107620e43d58759091e34ee326859a9a7315cc32d4d378ce61aea5eec46717b934d632685849a6327cc2cd4d2d892619245624d1f80720f82681c5c912621184697865f0cc224d42d985c31266340c44584b5125a24bc1e983e908e2100c5bd879b1a3e34c2681c9231a060bd44668d2d0d3e23aa698cd2f0b9224c428885171a71340e69888eb1a5e24d42dc85c91262118432f85c3126634d44458d370c862014537892d1892279c45685e306e6340a69cc93b15721b3436886a90d4f174c3534d37924617244988d3511160764697893508c2185430d893b15721b3436785110702151c515ca2b0fc134d669789350cbe170c49985610cc216e42e4893108c212d4496892f07a60fa42388d2b16f22c1430a851117662ae43664d318b9224c42308d2d111634bc49a85b91a6a34c42f18645100a197c537892d0b86279c4994d358c86200c4f98d2f126a197c33085c3096a24cc56f892e9a670fa42cd4d319a5e24d42e486150c3624ec55c86cd0d9e1aa433081bd099612d42994d2f8b82197a696c347124534ae69186429a5314443664d278be218f254aca95119934964f484849a471fc42cd4d218976198268fc4db13d2276a68ec6150d99346e2cd87f90fea1eac41b848f1a33192465f4d0392561ac435584fd0a0a340a68bc4610213039c0e684eb102104160828009021134562388485091e344e4f487be99e31b7433045c98dba172432f4b238b6e2c8a353c2e90c5517262e485e30dba16cc5a4892f125a1a9c67889330b8224d4591c56108e22c8c1e984db1a2315fc685ca7f09051a9e68785c90d4e24b436e8b49125e16cc2f18b231a0f170c4994b2387d211c42b083d316c615fc3f287ed16061e8424a848f08061014288845b025a154c25b888a8b9324b46828d071a121b74499892b169224bc2388661096e222c1e98d0b0d5219fc34e867d13da109c2e484871646037419188ea8b930f4c36e8b49125e11c42d98853124a24a42e48d0f8b8224d22e4c7b713d61d5c3d889f3160615841f4857f091e166c57785c90c462e9a685c6dd169224bc2d989330a0622b407385c10c6224d2683c6dd1a0e3414491865f041e24cc36e8661096e222c1e98d0b115a0dcc1a388ea9a172d2449784711a16039c2434d0d88e2276a685c5c1126a1edc4f585b317f315845fc4d098dba197a683c92b0d561ac433f867d09fe27b2682c6dd149d340e33e89ec9a030fa44974c0d89d611840e98c0c99ff09ac13680b700b933f63d587f899f71b5c3674cf1925633ec33f867d19e227b427f86b099f71ab435584fb19e1))) (q (q (ReplayFast.packedGroup 6 0x147449884b70cc6170c49985c1126a16cc2e489391abe2dcc49d451d813a241c2e489390a3a24d42e08853125e276c2b6892d09d211c4491834111d608cc50185910d320f3464c49db9b16198a429c51d126a170459d451d93b6170c59d892d125e0fa44ed85c3013a241c29b85c91272214c49484e908e216e45d98923068223ac28e8b91065e361c34a86470b3e197c6a58c508a3b1efc3e189e913f21d5c28e4bb3925e24ec5d986691899276e4ed89329b272c0c5c849db8b9224e44ed892c984f15fc61384029b2319b45c18d830d29276e2dd85ed07a613a44ed86990c9a2c7a6afc6db1651280e2f185f50bda233450189329ab3172449c85c31ab134062e0861b126914766288661149e1472628c5c912721b6c498846118a2357c34c4c518b9224e42f185ed126608cc2e18c510b2a300c33183cd126a12d468084028a3b172449c84b5096e24bc498851d1259363e3f98d8d93d2120a518c6690d2228c45714d8b9266172449c84b7126224b423889da9b1316f43314d8788e20fa44118829160627cc3da84951706167c241810f07aa0f3c5b04d6d8c3635b26c2c0dd009a05426c1c9f90f7d1f063e0853e9b0314642898a409aff167c6bec7590f6d35e6085833c9a1b27cc5bbc511198514762748d0c813b1474475809d1a5e24d432f8a4f1266172449c85ed0b6624b44f387e910521fb437f87e516060f4c3308b7701ba0c8c12e8cf9067a1a4c08581230c9224bc674c3e9092931c60ec8ce88a3b24b404e851d149e24ca5a1cb430d312c8e2fa86988a3b172449c85ed16460f4c28e84b50962222c49880eb13b61924655451d8b9224e42f6809d125e11c44ed89311a5e14724edc3d30b7617b42bd84e913b61edc3da89eb105215fc323869096ef172449c8a65091624bc27484b112612d3e250833a96470274330451d964624d223bc4770a3a186c1f48bfa946b179c51a4a3785e223c45208a358cd61a4a492c61f0c32290242ac47109d22d3a390cb77080918ce51b86948b0328d434a453d805200d4136452b805a00e4136409d813a248a148c4610b722b8a04ec7210a56222c2e48939068e23ac319809d067a0cec125824f0a7a0e0418f832301ba31c449688ad06fa13dc0e58ba30f761ed43c8873710520eec0c086950d320bac02f86670bc6196c15d85df05210276295888b068e23ac2e489390e422494494810b10aa092c29e831f0646037463880cf125a22b41be810309ee072c149801b17461ec43dd87b516061c0439b882915e204e40bf81810d2a1a64262809c8a7b14ac4458253126a0d1c47585c912721c84107822b0466233449985fb0ac235f436d8d7912620ecc2da85810fca1fa458188070a7935f62b085c9127224ec57b88290fd230be2db858090ab14ac4458721091a30bc2e4893910aa28f419c8121019e0e04191820f045608cc46689330bf635d46bb89351af224ec3348af7104635ee5118bf29af315842e489390bf61b6c49882f50b6a07642c089fd93fa0eea6bbc5c10b5d35d63628d7385d20eba617c85507d918ce295888b068e23ac319846f0b9224e4390848d0a56222c42a89251252042c06b8cf9165e249c18f832300360374080892d08fe22b41be84bd09ee072c14984850f761ed43808737105204e40c086950d32027604e843700d219ac61746338cb214ac445834711d6172449c833d0676094c1c089350c6624c436d893b0cd22fcc41a89f915ee178c2f689330b8608cc2c74633925a14ac445833d04a624d419d838104821724319893887ff0ffc09a848a995332a42044c9f8bda0f4c2dd8cab026a327a692cd250fad31462e489390bea23342f185b918a11c864978721124535c62f685bb16892eae1e784028e431c845d58d6f12612eae6b889330e4214ac44581d90b9224e4496846109d229143eb89e913f21a6434a85e30bea19244668483045e2eaa6b8c5c9127214ac44585ed1ae224c40ec892d08c213a45228a350d3135c63908d6f8962198a390c52b11161c8449d86db126207642e089350b66172449c85c3126624b46b3c5ed08c2279c52287dd0fd9341e5598af68e4324b42d985c9127217042e18935126617b457b87eb13cd14ae39086db096e198c2958721096e198c2d985c912721b6c49d8d67126a2dcc6834d6d97e628842d04b738bda35745b98af69acf1c84687c4b71ab51c8649185c9127224c4687892d09d212d4497885507da19740958853124a24a42308d670c8e19ac336872110521f6434c853f0a92178c2f685f30bea14640ed89330f5a233438c88f11ad6314662889349ad716e41f4861d1a551c8623884e90652249449487b5142e34345af8483079e1e9c39087a3126a0fa424784950a3235a606081129acf118423884e90d2a208c414882d16061e743da87dd1a1a2d7c241854901ba06fc6b3804d07ee05240858b909acf11846b289350f4715b43d14d658b720fa42034d638fba0fcc2414d0f8cc6343c2e085c910aa1b841f78d2d823e12b4363833a9a1f198c6968d0e9ac31a4451a853e9a5b24bc49886630b6611841f4892d1a5a100c1e98d068f831f042474d5f89d224b2560c5b50c362b02576c5b515d914ae497811f1abe12b4295833b067a0b941d74d5f90aa17041f74d5d8c362b7a6acc5ed126535462e1866299431fac34c453d8c8a) (ReplayFast.packedGroup 6 0x397c18f81030a7a093c5514b4f87462d3c72e4aa3800e1b6c36b809d06fa2ebc551812514ae398404c4aa38db61b5c19d8aa3172e295c730c995130a329c45b4e5f8db6003c06980cf09760cec5cc86c707de12ba6f9c5ed0b6a2f466f989e683af1b6c6e9866317a2075c25d4e5b8c8e19242cf8cfd092939362f685610b3e1fcc3fc89f90f561a4c32484949c7717b46608df09b8709ac015826e9aab094c2d785ad0c5236ca0ebc8ed0cc61b6c6da8df903ae25341298dc10d8a18a419f8dc31aa9075e33186b31c7613a423080eb1cb21f5c29f85110f3612344a088570b2e16e472d81c7026e075c20483cd07a6252c72e809d0cde39345a8820f08e6165429285e30f9e2d1465e82c90e2d397634383a317120ce419d824f093a18ac2ec865a9cb313a44f489f91662122c6cf8e591295396e2dc84e908c229146b387d7129627a44fc848b1b3e39661e685e30bea165472bc22f119d2f4633186db1b6a374c36b834703b2240c2308e571bf213a452287d50fae27cc4fc86950c8e19bc04e83a306720cec1208253094223fc5c485b917a1395e36d8e558976198a5d7c2ff00ae2eba729c0cf0675323664684948fe31fc431e4e51907a1e44727c38903b20eea0d9c5f515ed035606a81b29bf337e447b4e4d860a03ac2748dc69c9723fc1a3894c9aeb094c2d58339067a06e46ba4cd78c3617b42da8cd70c7a0e04401833913e639261208dd69c8f23f41a3894a955f026c0ed83bb07020ce42678aae8c470e3431186bc9c8b08d41384e438bc617d42f6888517722272720c4e906321a645728b5e9a4b074c2758d2499af19a42f68cd69c7f1a6434a85f50cde221466a809c9c7b19bc04e4e3b92a637dc4a84e39844208c43e24e378c3616d47174e359576386c53680189c672aec70d8a6d0fc5386e0808e1a9c27145c7094e3189b613ac63686ac9c5f17b46634cd38e6e334a716c6150c8138ae18082709c53033c6d8833a9c4f0d9419047b981ce13dc3dc84849c4b039c27b8b50996f1a5434984f70bea32da711c9b7142b28541dd4e2186ce0274610838914a1387e3e480f9117d3876340836706b9386645583731c31386e11883269c3322ac55d831f064208846564c558cea30841858c549c2f136c2758c331155384e2388e13026604c47008b5e9c2b0ed43194e1389d2150c3ea87d7160627a4578812f174537766ee88349c23251c17a88da9a3311c468c4e0f9c1a0bd45f389509c1b239436b88e69a33145c68c861b0482286a705c94505ea2362704c94d05ea2382703c94b05ea237a702c6ff1052367a701c64b0635346630d8dd71a321fd4085883706760e0457d4dc79b8e0c6a700cd1315e135e66bc81389ba30d146e84dff96d2254a6fec2e1051937ee42a87e29817374c110823106ca302a6fcc3471289302e60583209bef1b5c32f4df58bda22726f9c4e9194137c62f68c2e872f0e5c389851b0d7d30be2b08c2e9a4b34942a14def93a622226edc5ed0cd2376a3dec7bd120937b633a8bf09bd713ac5f84de9868e25426f3c947068e23e26edcddb0d2137961b783269bc723d41a389429ba7374c6ea89089ba70d1c6e94de18fee0d1c3fe4ddf88b2115c3664ddd93f22a4a6edc61b104627cc6eb4d198a2e186c6eb87f90fea1eac41b8d190925376618583910665375e2b085b50b39375647683431119374e4e988e89ba30bd44654dcf87820ef42444dcd8e2e1cbc520815d0cee0d3a6e5c0fb00ee064249bc367126e0e244a741b38366049a6e4c25506792f5e334861b15ee331c41183b317ad371e3b1875f0dfe20a45ec40b784d602dc13644a380960cf425183ec9733094c16e8b990671039607780e5112d2e662e08b9904a60ba46d985ad1b8b012c1f64db39a5e094c6e14b9984a617046bb8b9907d92dae278863295fb19a45b5462d86720ba4362833d01ae370c57e862c85bb094c59285c10cc637046978db305ba094c6e18db99b7216b26e1c57306721b143164dc184a636e46bb4dbf8ada08d41118dbd878e16b26ddc3d30b76190c40289e914de298a6d9c5c10cc6094c6d98db989460cf26dbc8af068e22a26dac949068e23ea6d9c04504a617045d08d770b5a19542ba833d067231a40dc82e900ae02626d8c6d707460df24bcc8b712f136be35886af0cba1c0a6d6c64d07a6342c59f4dab9aa614fa6d4c6690bda16ec5b986190c3e1a4c6b8882308ba11945118ba70d7d369e3fa88370ff21eac24786490d75346e1f485171a36191c3268bfa9b4b2644300860712e131d6340868b18e9368e17082e5041931ee3428c7a9b4308a418f4d9f96ba1a4263bc4870c9a15fa2bec57d18ee11cc2434d9d88c214fa644c5631911366e08d833e9b33192c34941ad82a206b40a642c785920b1c2ce4d9787a6121a28ec937013b0274483851d068a248a6cac8250d31362e191802900b9361e120826c9af719ac2f586929ab31bc43e785249a0334bc3154cd78b6a1722628c5ed15ed2a164fc89e909d22a145af48f185f217cc4784c4d8f9a148a61cc4e90a852fc635f8a4b0a852ece1f48b9096e730e435e4b3b8bda335a501c0df01d21ba24edc4e31481214e5f884088b932fcc30d8c388a3b222c2e489390a3a24c425b86630b6617046ac893510a624bc66e893b0cd234043498cc71246208c1d98d7a90a7)) (q (ReplayFast.packedGroup 6 0x25446aa8e5d19ca0cec19c85db04ba12841918ce7136133962d9838119ca26c425889bb134a13044628ced063e0dbc47282f51a4717c465c4ced84ba0884118833d0246202a672c5b319ce0c8c12e822b067a23940858ce499cf037431889a499cb0fa42f889a513ce2e44661c7ab0fd932e60ec846119cd32ae30a8d288ec317c410a8761185d30c6073863097a313dc3dc86490d2f1a5c41487b50fd232e2353c2150635127e2dd83d30f6a1fa463b8319167d0c560eb8d2f113e198432f85b3149e227424f88a30cf6223418a86ad0d56178c5e8889b0a961b4435386cc97a319ec5e84315911a19ec44e83151136118461885e30be21aa444284db06e20dd4443888303a615243eb89e91672225a618c89b111a19ec44e865f0b662f4651a89e7112d2e36691863a946b11843f687e90fba14ae40386450c760ee430a8d291aad0c5633d85610cc2197c2d9888f11262d2444b889907a611c41f4852b146a220c1b9850306da0dd444386a9013a221418c80f1062a178c17a8c2f184e1f943f7845d08ca282c3aa8679186128d61f4847107a61584447883f112603bc4438371110a17c44f38c270fca1fb422e8465160627cc37f8b91091e166c24181a70c2e18742728a408a570fa423883d30cf615845b184870bc61ec435489f30a96330a24fc1d7149e22742f68d2f113e197c2d9849f11362f4444b40a387d211845a18699104620a441689f30f3a1f742cd82c7080e152429f86170146360224fc5ed0ac2223c41f88931692225c44c83d313ce11c41f487e50fda1fa46138b0313e61bfc414845d08ca1254247859b090628d40d3861d13b5075e36b86db03ae2104451888d113611842958cab113a08cc2e189dd1aa233b44418c2506de0d9404e866f19ca16e444f856d180616445c6844117323984309824d0d06255c312842107da127c36a802d13ca38aa676c46109e2074c2a487d713f238fa672c88d1146398c4424cab8b7617b42c4889698af088411883c896ff13c40e98d948b131184655452b83ae1b6c44d8461111a1b5c45188970a5616cc2e18df5195514ae36d81d711361b5c451889709d222344e9888908c21624129852b1c861a644168b7f0fba0ee45224b7f8d3220ac3cf8b430b7622742b68c570c8114ae129852b07ca15b45bf45898db6075c44d86d71146225c274888d13a622242308841113e0fbc2dc8cab0bc617d42f68e43110a22741e6822f1aa2163c25d86550cb215bc2c48e5d0c562e543eb853f0a221b5419a84ae972b27a44fc8b94995713a45a18699077220b43ee8a448d872d0c34c83b9104916262e1888d0dae228c44a884106720e8c3618b97013a196c05b866f0b1208bc721888505ea2d12651c20f1c7531c62f68a3d0482304e2b08e4d0b3e042c3f9833b13f20e8c524ce3d0d25075e36d86d703ae170c2e08a491b6a391c7258aa31be637e2551cde9120529260eb8a4915462d1e023804906792a8e551831f064617042e1865d0b661b6c36b86b3168e269426088c5184a0dbc080880b19ca0e043d44b4787de0c8c06e831f0db6328c65585ed168e36c460987a90c9231c464087b9133931c62308dad115e399445c4b478db60c8c18f8cab0bda2d1c36b83650202027472f866f04961ea4597869307021b1c4118829094e1dd43f48659041a09cc1a6864f0afe0f4c46c899d128a11846384cab81ba252c4da84611cca267a651c6db19aa0dbc04e866f182626d445f8ca7133d304e36d85ed182626dc46084611b59304e2f6869310521fa436d89e7133a302e2f6869310521fa44f384611b5a22e25a3c323063e30947144aa38b82170c36d86d70d66083c12e822b06720e041d1809d19ca19bc5a34a4983ae17042e186db0dae35546058a49068a245c6768918949325244a584610bda383c18f41d78db61b5c0eb8aa31aaa304c7338949064603744a28e590fae328c4578c2502021ff4536836506de0274467866f0bea327c655894b079a2922733c345122e118419180dd122639960ec8a45150a1f5a676c5ed08c20d146d688ab184a33b41938a6d195933b61a2836506de33b46e88d70984b03e41914c13841e08841188233045630941a28dd1122e246423085ed0b7619146b888050c8e304a612c66312921ff44a584610bda3094707cdad115e0d9404e866f193e25126d6c1cd09e23652612c5bb0bda25241908abb01ba22bc25d894509e236b46124c0b845608cc1078e0f12922534605894a9c1f0d146e889171232246c23085ed0b7629ac6f84d55923e0d144a84c0b841e37c43f488290bda38ec34c866f09e2027460588ae9547198c36d86d70d662a8c1078221046208cc1158e67067a0ce402383811cbe048c06b83ed1aaa3994672ce0f12a226ec4e489c31c1a07641dd84610b7217c46724e67845608cc11882210db61b5c024825307de397c25d812308fa0cec36384ae9ccb2d1c06ac6670cde196c04e85790746177c19d80d510892d1e5a389b511be26fc70384610bea16e45a24b478bda38ec2dd89b71c122d1a72fc7fd18d2006440587c90f5e199c23082f51ae12a8e5cc86630db612ec1918e5f063e397436b8b4f154605c41b781011cc2012412587fd18d21f7c64087af1016199c2dc84611cc70bd42fa8b449cc309ac05b83009cbb093c1d483389547198c36d84bb0646) (ReplayFast.packedGroup 6 0x30643fe8a6d04420d946254c1999aa233c2f685bb152620a43f48c19041e36c260ccc251b261c842ea4ae180f637fc6aa86690b0232dc2e1823315c2364c1918c19019e034c2ea89591c4a0fbc2388c2d14f53066625858096cf2acc6004ae1984a1ff42b1c57112b913be03d85811b5a37fc4b6869f119e350c17782f716ce1ff453682210d460d9c636809d15c224241c88675039a250442b893d0be230642778d5717d6186413d85630d7a1c6c41c4c198faa1f64511879d18312d9e4b684610b02374c0eb85bb0be2374463685d5039a13ac3908b669ba30c8418f8abb01ba083c6c985d5166629fc59f4d4380f616046d6896d08c237fc4848dd10ffa374c0eb85bb0be219144018805100e288c4f4879d183202741b38abb0642364c06e8b330ba930662dd84611212250442b893d0cea0e446008393072a1af435f86191a8617540288c189ba7160423086dd00f637fc65b85c30466309418f83230cc6364c3518367019e034c601809d0baa12ec1f788690cea13ac257861b0a2229326e8ca6d04421a8c1b3809d0cea0e446e88ae183ae170c5704dd18b7617c42e48b731b6b21a430a85c10aea09342d54dad9bfe0d146da8dd30dc228d46f181d70b761a7c6e888cb0be236b26f1c31f0d460dc41b38c031ba202744348e51189d374e36e8d55191e075c2ea85c3068a0c7c4ac88690b722f5c2f185f50b2a232c1e68cd506de027452a8d9292b315b44ac4c8f8cd20d14485884f121e16ec2f68af710521ed43f485d5167e0f4c63b8023196a323c2bf869701be159427989e29b6b0d146ff820f046608ac0eb8dd1119616ec2f88dad146a1b746aa8a9310521fa46d8cb3f0ba936b61a285370dc2386460685d49b2722ac1a288ae97df16dc5f74b2f80262cba6c5c47d02460cf419d80db049e06d41d74d83879e122a638c0b718e133b623e8123095d2fe62db8bf899cf3704331446388c6076c2a44b378b6e158459b4ce5865e167a65bc85910a20d144204c97928622541a2891098170fa41e985b70ac2302a638cd8b04d9302e5a7859e83730cf40dc8338969f1fcc3fc89e90f5629940978b9090e306f425747eb9bc622522c0cdd31bde223218ac03707c1075e4a58345123103561e9869680f70c540eb8a4f0cbe1984697807b0fd621c44df8e4712960d1448c85811692267c4d583e9169e0c8c12e822104560cf451e88df0216035c2fa8b9101aa360c3494b4f949e26ac2388ce707560e8c60d809d067a33841258865917e040470f4581936a11840ec84bb169e267c04e84e9148a19bc2c047eb80f6075c330865f0b6634bc18a88650962304c5a7809d0cde17b46058db5136e26744f387eb196d302e04e866f08c2327c4d08df9181635c46498e0a982717b42ea8a3509d2327c1e986470c9234425e8c68707461b3a432c31503ae34bc32f85b30cc201ec2f68ced0976293c4328bd1133626846fc83e918e2304c0098241067a035c06780d519460c8a5e8c5ed0cbe16cc69783d3192e379c4d689e717a21fa445d88291c6629261b28a48992f0f4c2f6865f0b6634bc672898d1c962f4472e88c103c6325c1b783651c12027433786930d2e35c4411882909b6116c58187b50ab22994288812f15e1325e4608a6d0642386c64b4ced94f617546728869929a0d1448d486590ea21944348ce593ce18c41f487e5025e364a390c7e90f6a0f4c0738c768ba312543d587408a9b185c13d85d08a83386c3d2426388e213dc0738b4c80f7075c5278263138634bc33083151c8e252c1a2891900f612c42a6854a84c7075c32f85b31a5e0c5467282631ba6150453d8ced129a24241f4810d0baa0f4c3188b91026a1c826cac537097533b6697854114f6197c2d9834512363864618891294f7251c1a289148a8319ec330865f0b6612c42a585110baa28d42a08e17068a38c22a0c4610a8204d409b8a7b1661150623083d310221024099879d0fb2150251ac917068a2522408c3d308c232a459845d592260d144a2454b8cf61b4436682e90ba9098e33d81d71a5e198418a82630a9601ec72e84b10a9a1b342eac62b0832108c2e986a90d560dcc284454d8cc212c433d8d2f0cbe293c250852f09320cf432d824b04ba15e418f84190baa0dcc28486a88a9719ec330865f0b66392c6f38561096236d46fc846107a6152c2048135026e15342f189e70fde1fb43b286ff1666121c598865109b61ab451a854f91da22bc18d821506ea233a2a6c4610cf61aa426d88108a970f4c230879b0f3a27a453787d90afe178c35484db166204cc2a4426384c60c540eb848d00f634bc72583e90ac219ec32f85b30da21b341d486150c56166c2ec85d30fe61fe435489e90f56196c26d846f092a37e4097848484c70c540eb848d00f634bc725867b0cc2197c2d984bb0a220fa42a58df90d5211c42f1848f1986279a03dc67b1bbe34bc330865f149e1a7c2a7832106460dcc12e8263044208c41328339067a0eac0238127172e035c32d85790832108c2ec807b0d9a1534299454f9cba19ec6ef8d2f0cc2197c5278ce70756306c19e80490496098412f8b9719da31a401784bb0a9a1b3431584230bb211fc32d454d8a9e153405e4ced8cf6034c25d865b0af217642ea86cd0a961aa2673ce5d0676176c0dd8c1a99cb075c32f85b31a5e198418a89c91546)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c10c858283af04ac0eb4a2f8682254a40fc999002e00543e2444789de23e2154c4ef13550a9655d8a6d1c361f120c3c06d001200e401582a9054a0aac1ae80bd088e061c0b54767837a134c29a416982d2004c0048423103e37f41af46c1960627cc69d849484d7013c13586bb868e253a316c9c70afb094c08244d98eea2baa1fbca2f0d810b761168bd284d7013c48041058b7e33ba027c04f05b901462fa89c2809f09ac02780410b72186c0828051068e11843b3893d1282391c2b0894501d60f4c1f583f705d613643db875713d610245b2858289b30f4c2438649165a2fca1fbc0eb0c8636ec40288070432084c4f4857d093d09ae2dc861b020a01441a384610ece170c26c8b25128a03ac13582eb0c862cb41fb426b84d6370c1118de087ef16e430d8803101e20144f98a230e0227a435e86c10c8e19242cd8485090e0fdc29d8d78809f1d9c08280510c5a013c26c8b250b86293c2dc834708c214dc35986e1128a03ac5578de104462c12027c347129616e430d834708c2375c3f987f914de1e844a2804f13cd18b62dc861b020a1d9c3d889f3144616743238b2d0d790416230876704820124129824b07de0b7430d85b9147a170c26c81050f621edc4f98a230f3e1674571855f0c8e178c35d8b870a2233b46f0410580a20d1c316895102561fac3b38a3d0d6614dc02484d9128a03ac2e182dd0b72094c1f7824b049e09042308a63155e37840918ced08fa0cec2888af3037a14d42a380db01320ebc211867f099606fc082836d06be0654038828c955f186c11a8a050b3a27cc4018ae30c86178c1758b570b2928162af864d140a1642531c61b0faa1f6c4f9879f0b3a2b8c2af864d0bc628142c64a3d80a20d1c51e894a809f15842dd80eb07a6318c6a6840914c6010c226804e947b01442dd876704a609041a38461127a215c4a08e4b0c36375c3f987f9128a27a453787a101d60f4c4f3840914c6013e02782130af918b63b3825308c22b847258e470b7218b216ece4b09b20b743b344d98ece04ac51e8dc509b128f60288347128e13bc72549598be21e543d1ca7115c518b630d86690bda32f226cc5c104a634bc2d783ed8c5a0cce5a38a3c826b15b42d48bfd0832174c68f40518ece04ac1f680510b6616e42dd88ff11fa094c2b68ce7149e2c543168dbf12b1014626c88fd026a158430d80510b3a09043b388f5109a212c47788f308c223dc19983d31a8e240c1f588ed03b2313c04e8681073e0ce40dc838101322fcc360809b0c9219c45f582f10c8620145a78a6f0bc6279a028c1350c36136447e884b11de23cc23087f913e61e843ee880315c6190c2f285ef11ee0f4c2048051026e355c47682f117d50e7e127839f067104d626c88fd02561d9c1f6848d109623bc479846111fe1704673861511ee04d43ec8807106e190c31d88ed05e20ecc17c83b90bca17bc5f58c3e87db213447c83ed09de23fc2e082531a5e16bc3168a3c89b321343b385c309b223e41f684ef0f4623fa26cc767149e170c23088f7155e199c32486690cea23b4481809d03b2136457f8e4b0c362d3c32182eb05ea2324117836b0b2a33cc5abc02d04e12d3e402880d13d21f7460485491b6e136c5ab44d983b211842f186a117ca182423d88c905ea30343228db7101a059c3ee8ccd09b12abe47b8a4f08c22b84476890303b22abc5a786a10d362f94304847b11920bd460686451b6e203c40687910fba151c28884d902ce393c04e4b4f83b211843b38aff1c962b8c5a788030a92288c26d84eb189e36dc04e868116af0db43574aff9aa2293c2e18afe955f1d9c52785c31aa2178c5578e4b15ff094c6e0856d15fe2c543168dbc955f178c3b385c311ee2b8447681d9120623d4426884b11de23cc230861b169e151c2a484db09d6139c6db8b5711920bd42f486431006203c51187910c462abc5f54b57845e0dd461b4b4f8c361f543ed8a230f3e2fcc1d9864295c3293c29b86b30d1e1b82544c7ed0fba355a53dc575079521a665484828f2b08542f88c2e8ecf04ac2c043eb8ac220e469f87591c910cce3348c9e83af01ec2c08dff066634bc43485b9149e075c3b38a3508c2175460981091aaa38646c9834506e629b455d83eb0ff91d9e2dc8b4914f635741f485d507a62d3a277c5b90c36346a199c58109de08c419981d70b861c8419142af855e174c3094721801600a429e803704e2164416c856d04b10cce2c084ef00f637fc65b8721013a2a241998d550dba28d423083eb021217521f5ce19068a364c6368e1a826b0f4c23085bb0f3a1ed43f48409080604d41df844d07d631dc61e8794866717043318dff0e42027433a85bb0d1e17b439486e1104620a42588c8f0ece1fa42ea8a7b07da24241e9810d07220c2c2bf83330abe09042d647218b7608c418f836706ca35546c985d50cd217b4394872110512a26434807b1bfe160433a8ae11212313c41a883b13f21f74394891f0dba386451a81cd08c22a242ea4ae180f637fc33a88690ac2186c2dd834507222fcc41a883913f21d646eb82410e5225444b684610baa0f4c69f44ef8b0201ec6ff8dad121213bc6aa86e115c2075c2f68c19013a0e4461687fd0bda17541e98a551b26309455d8a49041e2d5a616c6690d26208c5118c011b6a1af260ccae103ae01ec6ff8d550b02) (ReplayFast.packedGroup 6 0x128a3d1cd1913022c4c44a81d901d631120cec68106da32e42f1819d131a26146f786a112fa293c32f89890b66279c23087a29bdf1a041b68cb9130a360447a841b083a104c3568def1c2f0d0460a4def882610746ff8455012e115c005824b1bde0a1410686591c2e13bc4c04e17894e2c4c32e8cfe9bdf092c6f74dff8446087c3084cb98dba140c356462f85d218ba0cec68106da0674144828b06b60e042bb865b08460acc6c080130bc6180423f8cb91bfe383e47e8341123132e6125833d162612746ff86630b66381c4da8cb91139067615986b306da1a046c084271b6e141436e86af0bc6181c0ce865b04160d6c1af8af307020fbc6ff8e07137e26d415485b91972129c25a889c833b36040b8846f0d6606746ff8e0711fa26fc4da861b0b7218f440189f31c1e172465c8647113a0d042ce891904822c4a707c3810f5234fa6ffcdff0b6a186c70782f51c16279c3f4880711ba11845714e0f8b6a18f44028a6f1c1e2bd44f388d89c1f279c47b4dff91c223fc70489a1136e085459f8a6b8b761184535419d855237d44c5887311c223fc70489b7135a085428b85bb08c219146598803101e20144068b030eaa29bc3ee84930546161c6ab819d07ae076c0424df58c3637d447d88dd05ea2bd26fac61b088e37d457a8dfd89de236a6fac4ef1c210aa64df82a913690a26159836d0d02005c0b384fd06be1abc10382891bdf289c30848278b561a045b782b3104e37444e282230b862c126e8c68116de0db400986d71b761aac35684fd1ba2005a5b7c45908ae266436b86cc904f15ec2d5836d0d02360415f8b6f11fe272c36b8dbb0d561844145882719930d0448d4b6f8af616ac1b686811b02004c6648df51bde2dba664c24b199137d62bd836d0d02004c4908def8dae36ec35586ad0c2213f46e8c5770ba6196c366847f09321982664c5b506da1a046c08013067a0ce41d1890511ce0bd43ca85f1042a1fbc3f48755100e0a7c139835f02ce332432d87bd114a047c23f4cc98aee207c6db86dd0c8a11844de45ab9b020afc4ca89c90566239448189511992270c2d58dd104120d0419c891e9993265415985710446170c2c785910882184c6c0890312a2088c664824b1bab0d0448f4af58be22bd26e8c5f105ea0d0448f83a313a2186c57a45ab92a20afc4e48d811206265415988e50682247c1258339074616aa6c0c36514d916ae4a882f50b56002c4e8861b15ea270c1118c118b86257257ac7950b6a3042513c2230b8639822d5c5e30be2270c251c223144d126e22f8d48857f15d412685c10b5a16ac5d0801309461a041b686630cb634bc6de849b0dae0ccc57a82be959706e41cf8098902b12c46e246278dc234ba251c24d0aea17042d689510cc636f425188a3068a247a266cb3f0b761fa440384610c750afe2ba86570d5e13342828017051635742f0862706b6058c1d842b79b0230ba159cacb06d2004414282b31ba20adc53c821f102a0afc0b18dd49ba30da414282b31ba20d62565c36915960a1415980171ba235726f4c83717e5378e07e83269bc3095419c4dd386d20acc15b836900220a141598dd3102a058c1ac835f14f231d46eac4430329374e1b482850566087c15f4af981e2038c42dcaf91ad10ace565836900f20acc42d4b85849a2e126e8c16310292b0e30d8e2e902b004456182b68c1727042f689cc8c07180c30542b3850a0044565836900f201c400b8ad30aee357434481b5102a0ec46d182e9056617826e7c94912a613bc4a6460b8c16005a6e1c5ed135537065f988fe97ff2ffc48b4dbf8bda161a6dec4b51b8936ee36b867b1b6f1aac22186ac9b6b21fc36d886a9b63254c36d894895970da40b3868b159536b606f8be89b03186c6084d79900e18f26b3c2310ffd03562fd80d49abb1a241af4d558d16059c1ae472d8bae1cb26a3c06b033112a623e84a89a8716cc3314d3f938a0e2c48c4b5389e2074c28b8bf08aab13dc5a9450d8a1a1552170c1b90672083417083ae8d1b31a4210841f0d1934ee07e8e269a3f2aec5368e1b1015346e112823710152e162ba821f170933ce1b4835c814716e4051476b88961daa62fcc6318bd2246008889099cf17046734169801e05a2664c577199133be34386830d0a27b21f9c4e90cd21a544118b0308e2145c41487b5090620b43ee83f2946f0be451b4c5998ba316265dcdcf1975317e2278c5e8a9f31b42a74ccd8b72359a408c5bb10212496228892497bb112c5ee4ccb889e36025d3c44f174d2fae2278bea986316d46184b0580162c1223bc67308ed32de1e08cca8c6316e43184a77968e29da65ac5bf1b7d2cbe0088b2e995316d46ae46798cda32d2264c679099107fe18681fe82d31a2c0b442dd85fe0b724f3c5b713cd1e5e021879693a7274c6ea4c6f81fa31ba4abc57312ad27b649589ec92e326444b84c758d1231d21f8c04b07e10fbe02583ee903f2664006881e993f158423883e907a6167c647cd7d090d30fe1f484710ac216dc1e985830fca1fb458187a10dfe125420284870216013406e814c985b14e42414c1981ee1f12609c5910b1e11041f0800b18130164580827105b209625fec0ff17cb08c41914bd38fca160a5b2c3190b052d5e6c6879a969f0a1c1af4aff97ce1ab2570c1d30fcd2abe278869894c711842dc8402947b)) (q (ReplayFast.packedGroup 6 0x62c42e8dd91255062e28b870a8313013c2778720809f1c844a186b300ba265422a841b012e025422b8413130225f40278e33096a0ec43308d510cc612b425386dd13120f7c2d985c10232195c4c283d3131a118430d83eb189e24ac22485e30be2235c1b5874f06ba1abc3d2816b031606241168059007511264f38a710c75013e4c0872100ba265422c804f192e339c4c68449130a1b745a444498b72186c2f184610c76200c51184490b561faa027c05d132a26044aa86dd130a225422a845712fa1c844a189790c3616e464b8ced009e1a7c46b82f5189222dc1b98a6d0a8125e64c68ba1192d255644a8b49130a2554697898c92ab11842dc897d0e42186c4a1805d132a104c527898907a604241f588b7189e24ac63a836d0d552176488805d082631d439086b3132a025c04a894307620d0447a8cd506ce16ac6e886ae904f12dc678474785f20bc42f285ef17d51c8602e8995133219ec5b745ab80ba26541b3841d0826335418f82330c2111264958943012e02543598c4f075e1bec4c642bf879a0a2e1f48a6284b311c40778484843708c471541ef995227d44f340cb88c216e42748a30811b12d46a8405d92860174065898c80bb01744c485b5132207bc04686691bde266436d898500ba26242f6858912f9023604688d705ea26440f7805d131217b4065898d0b6a2b0c5a289991bde1b6c2308984819711244c881ef08aa11646bb824d051616ac64b408d889226440f7868f08aa025c04a845708b233541d6808d131a34bc2e085a90cc6195436a8978811b07bc488844919aa24ac1c1866f061601744c485ed0d26208c3ba834d069e20a43f482930622255442e85610b6a37c42bf8a0b004e07e40658005800a1d1c10d405d811a26442e181ef08920a2c11987210cc60964136814700b909662e182330e42143c04b841304b208241f085908517112415f828b125619bc04a81ef012e0eb4347845708b217b434988231446264441386d51332313c4c685c11a5e198c4bcc6e1096e325a413c449051624ac337899108aa116432a8323041e38ec4c685c10b510a2e0f789110892106c20e8413051619a44cc8ddf104e27b44c485ed1322335436d88d70642261417a836512f213c40e98ae70d3127b64fb84488517112414582bf93ee2622145c4490646328c22481ef1222106c20e8413064233541b288d712f20a2c4cc882713f6074c64b89851abe2642145c1ef12220e2c4fd8c971322074c2e08663096e26120f7c1ef0b660afc14541ef83de39644c641ef8892107420d841303de27b466a88d70bea0bd422c845717122664653c61b198d143630d82f5093717d4663428b8b7226320f7c68f08920d2c24d89891c9a2254119832301ba32e420d8095011a10742098e4f04960a2c4bc81ef12fa15546538981130a14342588990851730941454e4f9c9a08cc191831f012e107419e80cf1c9e0dbc080828f179e1e92727c23306460c7c1be8e4f0a7a170c4c84e4f84660c7c04687a50ae20834153805d04d139361198323063e03fc07e80f706fa1e941258571041a0cf4153813d04d1126e24d89909947328c4c6449b997217b4349882314462e844c685b5189e266403d8d5f12fa16244c244498892263424d8e5912211e8e1f4848e889323d43d1892b060a19bc1a087eb132224447198981089226242f685610d26208c505847112f9112647a8991068224443f58e33130239343d1892b060a19bc42e8449149e1b6c4c2897d0b720fa42c484e908e221542f98d91142603c40718b609c9b1e8c49589991c9e313a3d1c8f50d1e39344cc87a30716244472c898d0fd60ecc72889908f4723d472689990cd2393c5f9898d0f4639665d089909c9f2664334868f106a27e434987eb0bda393c4c84e5199ae393e4c48a4f1aa212dc3704ba184a617045d04e4d88b2115c5c487a29c930dbc6a04e438bea1a4a71fc649188138f634086ae9c67115422b84b5178129465288c009c5f11c428b8d249c5703fc1934cef883a104c1b98abb0d620c7c32f858b19de1842714c3d30bda120c57286909c2f0dcc6a0450f8b7a143a6f7c9991bbf025c04a845708b21b4c6ef8687075921860858496904f115c2098459104d206608b833c8313218404a808d01f603d40c4881906bd374604b8095083a0d6c1ae828d0312080c1924d8186ce0c826aec1db0e3133be11282370f492a462b083e91522279a65cc41b083a115c20984590cde19a44f68b8913312bd61798a408a1f115422c850e904f0e041c18cef0da918be1b3831e8bc329bc4f345ab81ee03fc3d2449b868223d215fc25317410a2e08087a485130afc2d5882712860a246e889528513360400888ed127a250442b82b3119e2534340836d1972252430d828904960e7c56587a9144e026c1c0894b0b6a1e5457a89590fca0bbc24d4289929a1a041b68cb91292360447682b3119e0a2c14485050d5e181c4a585b508c22562145c94d0c361acc49e894110ae0db43408577051635741ad8163070218bc1d885e10586368c2f18601041e252c61785b515ea1f944ac82f70937288c24d4c459b9e251a413c5ab057e067441347a3868224420cec6b30d020db465c8d81033a1abc26d850509fa128c3d182890aee0a2c2f0862f06b51e8e20e88f5131a26144be89891c2e092c3d144a38ae2) (ReplayFast.packedGroup 6 0x62438c8711d62045c09f8e789d7b088411888129d770c8c75cc22104621f8a758c8711ce63ac275bce7706453ad649b89cc9d67385c1f989cc9d630fbc25c8a751cee393c73c4eaf846627842454ead864229b407b80ff0fc53aae46289c31a4a08cc4f0487190e2253a488cb0313e6123c324864d0d7e24442cf4ea780b203ec75341e183c20262438c87113453aa602d81e702913a9e0a48c9783c2325a5e4c20f04d9263619b898d067d21c673988711d5205145e4814701ba12e408f83ef06760cf41c08241049624044b78877138e230c0e984eb1d4a14442578ced08de0f2424280350f621eec3da89f314461e4439b87d9077606042a4846305d610b431082710b663a9a754ce7310e212e408f83ef06760cf472783810482092c480896f10ee271c40088c300b2074c27580ef0292115c04d8ea50a2212bc23784850f621eec3da89f314461cdc3ec81810a9210b431086470d6a3a9c1fc85a28c431af4311862117d53a9e32386b50b393a9627581d317e219246ef48718972047c43880f501f60cf4751c24b100121c625c83ef10e13a8649a87df00b219d41c48149037e2fc2438c11f168e0cec19e8e6d1c9e092c172814900b2016c1e488710131342e2b083d31a16160a533c3e903a613ac5338e829d3f34ec28e8c2107e620ec4e487ab07d23a0a6f5c1d31bd53a761b38321063e04fc19e82011d113a6e1f989c898931a0462449858d621aac27e85050cfa261274cc72302253a5e0f0818e9d2b0fa44604bb1801e05945d880989d2713f40c94e9187d606d40c74e8f8aea2f941e54e8d84a60cf408b811f03720ce45a3832106460d9c1108231075e3a2e1e582e913d92dae0e98b6a9d132d1c1b38681064203dc07f8c6884b313ac12c4e8781f61fda742c1c3039e1bca741c5171a9d3a0601f80431722219a456c8bb184222b273fc9b1184224e273ec07510251cee1e98a6f13d21cec5984e7b8392150a73cce4d064539de07b80ff1001354e28b847107e623144e181d309d60f4c6a9854296a719a45a941798be22f843f787ed0f221d5437f83bb054605e42434e758a2e301450c8af096371ed458d4e7384a62c4c25c8a7984a636f42e08a789ce326ac45f8e6f8a2e398a6c6c3d31b19358e2388835107627a43d58d62826b16f409a4e6d82823942735c0f501f6202a734c0f501f61f8a733c0f501f6204a732c9011346398e2388dde9cbf05940c74e5987ba00ea72bc199007614141ef4e5183ce115a727c47d0246036c5798cec9c9b088411888009c671b843304df184a615d411082e09b6729b41908db3063d34e633e8d389bdf059406d4aef880a2bbc0294ddf81de34926e9c60d058132e600680171971374622d84029b7303745a84db3806a20026d7c05902a110fe21f85069b1f013406e81489a13094c19f4d038d0a14bc3664cfb8f36100a677c46107a636aa663c3d3184d331611a822310012b4e2f68ad2997300544044ca38296054408e805b0131325e0f3809898eb003400a80170f9131261b586aa930323743028980988f19ec67d4c3183ce052460ac0fb01ea20025dfc461184d2e8606e85f116c52e7e31489ec959b0b7417f8acd1001164e3048592972f026438184ce96eb2d1c38185409557092c5554b6f846a01ac01d4105820a36f46c44b1f896a34b433041f1811607c2573ccc50d252b4e2dd8b1e959701645e6814d0e1600d41344551896e356c08f86630cc20fbc25685511a062c4a561c11f0fd62b063318aad8b820fba052c0a517d529e62d685af06720ba46d94a77893e20a2518c5f1184d28763a18800941b19ec36c86cc93db37142d849998c4a15cc2d8499589fa141460a49918c02164a424c68310912636127809893130db41ae4985801a005400b87e2930300540068017003125f600a8017001a1f7a4bcc4ff09f625c24aac6870cb5250e4da89e7136d206e356860509fa206a46bc4db11ad24ae4e286db136924461208381067d1bf648886fd13a1244636b86db137523d64d386d71349235e2f18a9c916f056c52048b38f3e190244ac5e30bea395c60148918a2218ca027c04f15950ace02782b28c07013c301485d809e374a419c04f1b5d1fae0278c46801b013c0064015809e00523d2c04f11651c860278890802f013c00b470b809e29e2381c04f172d16ae0278ad28a83013c5cf450f809e2efa22cc04f0e05115e0278a7688ab013c5ba4453809e283220ec04f1559106e0278a1c8133013c04c41e3809e078a209c4e91c510fae0c7819909a205ba086c5bf0219062e4f5857e8313094c67385c1073e36cc6dc410d8ada32d458a8cfe812f35444df4095939a26ec25889b080bb150c2158546809f26444be805d132a02544c286dd1a5e26340278095130a025c02e8d091329025e04b889500ba265436e85c3131230c431888b701d6140c67788f4812f01744ca86dd0e42114c22b84b714b234bc2a985c3131a136c1f4898912fa2b041e984711b1d0256027872112861acc02e899508aa025c04a841d0826116428b8189131a143c5d08d770b8216a44c48911076209342af8655021a22541ef897d08c20f4c2388dab18aa136c275892b116e0db466d86af06b61e94308805901f620ca086c189131a2e84488804f021a250c3908189131a2e84488838b08aa11646bb8241009e))) (q (q (ReplayFast.packedGroup 6 0x214e08f83ef0fd5194e08f80c7829a052c05a8456815f3994461409f9ce6027c4de89cb015e26cc329886d120a031c07b80ff027e214a063c86d120a269c2388323041e08cc4e285b71a16031c27588c690db254c4d387db118e031c09f80fb01ea214e53a87c4818f0fa44d380c70216050c5c887bf0f8629bc3ab87590fe2214c4e285610b6e0f4c59b858304822f22429c11711022aac3e28b01066a15045b78831879a298a3f8c5c3138a0f4c53147db88e21c260e980ef09d6098658d8484818f29d41f489a711023aa4063804d00b21f1419e8241049e096c130809902c2036c32c895d138a16dc1e98b371a961012329c09f139d0d4e10f826905fa0bfc04c40af896a273a04fce7310e212d404f89b7129226a44ce835314ea02bc19e8241085a188e7588322885b083c11989b50ac216dc1e98a87166d02be438809f1ce626dc4a4835314ea12d44d4899d08e20fa44b18983065204ac47d80af01ba051c73c83a10b72186c23b8437136a10b43118106885b14f401a8037048209c42ca85a105d6178c3f840af90e2027c4ce8e73136e25241a98a75096a26a423883e910da258c4c18329025602bc45e80ef074216e430d8477086e26d421680190c4702fc19e833b04820e042d087f30ff21fd46d389e90f5620dc28f842f17221af40898671159110b602c842d029110de23883d3191e32a2216c23504e21c2c19d43a188e2170c0f889b50fe60f4c56b4353896a26a41f4899d10d6258c085811702862e443e18a170eb21e7c41b81f106a60bac2dc861b0b36190c323856708ca11743118ba718810d4e558826f04e200641208235166e26d20f8c5c3195226d2057c871013e267425a89a908e221b473989b71d5207c40048e6d067a0cec0a48241049e098412d80990742058449880db0cea0c1432c895d136a15840578b3683e329d404f801900b2031a0cec561195202be3ac8652813f21c4739809f015e373c28b81f1064613bc110822b046208cc4d087df033a354c08b88c11d3a0cec0e984eb013a0e046f641f1968e03dc07e80ff027e0cec53a8381102631a43e886671bd5067670b8d3b1d3e027446c899f134a377461040af896a26b405780f701fe04fc53a87e2815f12d44cd8323041e08ac1198eb911b626ac08b85610b6e0f4c19d833d0b06096c3f48149018e20a40f88a931d3a26c204fc871096a39cc057813f14ea0d4c25a809f11fe26844d684710a2e377c46080fb01ea1f7a04fc4ef01ba12d44cd897f10ce257c73488bb03a613ac2dc84610c361f9c3ea87e10fb6288c39b879f03022b8c321809f086e0ecc1788d48815f21c425a8e73188a02bc43884b51ce6067473784b514ce13bc0a1811b022e12d44cd88bb03a613ac21689850f521f8c429827105d616e4230861b17e910b625a88bb03a6170c4188e70833b02bc0a0811b022e011c0858871096a39cc21689a1135a11c474d851709262c0c50b87d5106e308428e839f06da02646ce819d09b6351c3ef442d815e21c427781430236045c02384b5133610b44c287a90e121f8a429c22d1be91c2600d886712fe04ac19c85410482026c5d7806b1bea09c401d82eb185a0f3461485b908c2186c384864300a6214a6fac2351d8930b617585b908c2289e30d8643100627cc511859d0c8e2fca4c2c047066a09bc16d809905fe3b145138b010fc510b62d9865d0b8626ac76284610c3611242f185ed13620dd44c240af90e212d473980af06a725342778946818f39440a440af90e212d473980af06760e041a980c711fe26844d68df51181031e27784b506a6299c19d8381001e22ec0e980c70292115c385809b0859031e25a833b07020cf4127800f0012013402d825b04c202641d081b5013a036c33a83050cb211bc4ae80c694cf23e447b88a90a2e299a216c4b5085a09c42e18e7109de20c625a899b11761c962758b1b167110b625a820f09de266c433895f11763a9407784eb085a122c24283cf0ca2192418d88310c4110b63d887bb0f6a288c3b287370fb20c6c0c085490c9610b4310435386760e0419e824f017e003c00484b5065204ac75481e1013205240cd83a102c2013412d8261013a036c33a865908de25741a988ff12d6262c4d089ad060a39d428b8c21022620f441a8d630e4a1dfc39c8bf70b9e0d321a9c09d096a0d4c182844686a719d40638517184220ec3d587a2818f266c4d585610b6e0f4c39c8a0b0f3620d43d88409185a1afa057c87114ea12d473980c706a601640578e6f91fe26844d68e6f11810d4e3fb87e3102639bc3e840af818e0524057833b03e306bc0f883ae815f0524063887114ea12d47398b470676115c1c0870b015e0d4c3fb87e310261f446fac5171d490d4e25a8ea1007609c42e183df1ce2105c20c844108fe15e432d8353058237d2750c4b5046a08b46fa8e7191fa39c44cf40c790e229d425a8e731d82027433a83891d8e23fc439896b131626844d687df060a11c473a85171842006c750883d106a139c26e877f0e720d3c1a685cf03fa031c4f14ec790e23b0404e8a75096a3b1c02c87e310263b2661083e910761eac7414ec79cda0522762cdf513553b0e12782689d833aa455e833b07422d1c04c4ebf844208c400c4eb181ee03fc00c487190e226e273cc0fb1cf1078675481e09223288c4884e7981ea) (ReplayFast.packedGroup 6 0x1e1c51184c9072a2f1208acd19013e24244898115119613446a88b1689a3244c25a8dbd122a134458bc91914d70854419c5f105ea29ac5f041159a32027c48989091066354448c81150e4a22aa4cac47d0232198c55684aa822b027c68c88331aa22464489890910a21a3c08a8995035a1ffc0fa8289013a03041828675121e242c42786630b661704230891b0c3630042b08449106a32442f285ef14de28f639c8a3d177506b61ba8d5100b203ec03a81ad02a200ec0f3809905fa374c1ef4995845a087c3ff4115813e242408a807901ea02740608675132a24545ff85171cea20ec08587dd029606fc6ab49958232198c55684549067244c484890f1216213c25a8dbd122a145c2388ddf1156351426889191066027433a8305184220d46b189e90e72139c26e8b3501e2038c64448339b7a12d448a837509a21a3c42e80790ffe016407d807509de2c5c01d891b132a0f7c30688329a8b242425a891508e2145c6ef88ab121e242c427820f045e08b410f89190ffe02fc03c809d0cea0c14610883d106a358c3b2873909ce137418d80f11911346604f891c9a131a7c4654147828e0c8a677c36714da36045fe80f70ffd32d61108d66991f13dc69d88bc98b3145c6ce4bab9b8a16ba5a7c35b169e0d7a3cbc67506160e2c23087e70faa1f843ec877514461e443ce8aeb17e61af41c983bb0b9a0be462c87971755214e27581d317e219244294c2d8b760f4c5ab840297db24946a286bc97d3038c5f44bc98f62120a5e2c6751216213c1dd87870f1e288c3ee86bd072618645ee8548969f06d40b54b0f9b020d6c18f80f701fe080c3ff4b0d81fe314a1d8c37306ea232203cc68106da03d40b28cdb06be0a1c14183b1031e064c03c84fd00292b5e0b28b4f00292b0e340836d18c213f4282807504762c5c0064a878cd238543348b0c9463145c51249078cea1472057c0f5015d05d60ba848290b70e041c8892310b60fcc4a8485b8d020d9c6c0831f06b603dc07f82030ff9214e33a8d25013a03746c047f1915622e446288bb07162c3a3f5c1c91ab91d3611c831e8e3b10cc25f8c8889a304d4277891a815f046405743b1835e0ec2079c6ef0e3a03ca21fc1671d25062e3db864703150e8603a8e56855301d40cc818f0076134421f41f787a6237a060c38b0712241a057c47d1bdd027e05789bd013e269c1548d511ab627144e585610182241433183ef0cc216cc1e987eb0dc226cc34f846107d228c447340c1815e269c04f82a91ab62b0c4d98471137a272c6a889c50ac2265c4bb887f065203042db83e9187e0f4c33187f108c21e643cd8c271a9a27cc4f485e50c3a2cdc2418bf70e9a07da154c9cf015f027c05783a11aa2356c33183ef0cc21fac37082a90d3e385c42989b7133a26a446e81f10be21fcc537894290a716cc64788530a2e2f2427789a108e213ac6774853935a266c24bc61b08c217c422443a1929e02bc04f83a1008a016402d849715ae094c2a0833d0372013c08b80991be23a2a24bc3a100b602bc04f849701ee045c68c4497813e0e841f787eb015e26e402d8059008a125c4e38d471002092c027449780b21f8c53a813d1d750e86057809f07422a1c4dc448f864603fc4ae43a19372027c1f787eb015e0e8424782a9135e145c27789a108e20f4c2308dab09d613a44608e171391123e1198323063e03fc42982e184961ea42b882e106a208321d0c0f7022e0532057c09f015e0e846ad8c2c81830fa42db812b08e20f4c61f8405042608643cc879b160627a45c8848f090e069c060885a8743027c0578d5b092e23ec4ce8d5b158626a46a889b5136e30fc33183190741125e24b80af013e2b0c2234853996a1f8a24bc0af013e354424b8ac31ce2214c45d899b0e4b074c39248538a2e13bc4d08e631181125e5e2804d00b2016c04f8853015e2d1c6a88d090216046c04c839f013a0e2433182a90b66125c4d6899b07a611846278bed0811342653a8d091a33115c0a54d0981ea34225e2c09f015e2d1c4298d190236042c6a58d51178a02640f3815101f637ac27787df13421ea41f98289075d2f16127839f013a0e245e284978a2e308473a883b092e26825e2c9ad1d8a0d4c17e8bc50fc537ae08d89ad1cd2092c1a98ec49a33352c0a68a7501f634267348cb589de1f7a057c0af1371286e71f8492892f1eac24b40af929e286c04f8d19168e34244d78517015d29ee12985bf196a2a8250dc09f1a322d1c6848253067a26bc08581171346145c12984710926285c41b8c210a3a013c50d805b03ce18540a889ed01f629ea6eec61514353426129811f0fd62c946848a7515960f1a6e4c3e10b19125e1f484969a97045c07a814c9a33027c1f787eb1a31351e4d18ec90a39111e22388fe9a3326bc27789c6991f37f44704bc991722f24460491191723a547414861960621844884c2d87de373c3f5894697eb13bc4604bc99a3222fa3f5c11f0fd52b5e08f86530fd63724564c0f701fe0f1a543cad7135e145c4d18ac91186074c27584710a861f545818a2309263084085851d06762a1c1c08bb713992b5e08f86531b9239da564c0fd1d66194c4d74a879d120d9c340831f0026002c2ba8203150e196c1af8ab189ae11fa543c11f0fd637241e3498591d6308447c487186c62392436c1631d2d017602e84e11481)) (q (ReplayFast.packedGroup 6 0x2ce2057c023115e017403c809f121203cc6a8894b060625442748669127a25041e9811d035a02bc491839115162e5433c8823105220d43ba87b50fd21af41ca8aeb069e2fa42418b310b9a057432683190e5e16142fc86f0815f02bc15987fc835b254402c80fb045a0aa40df8d5b199a253208ec951119e08542fd8a9303c220a2079c951096a02a61f989468047017403c809f035a04741c583a102e619a4274802303a62bf4411882f105a288c3c887dd0d7a0eec31a8548804701741d0817303a20e8404f805d00f206b46a880f3004602a447e88f302e613a4334811d0716084404e83d306162eb45ca8679104620a454387d7106a1dd43da851b0d7a2bac1a782cd0b9a212c231821b99760e5c0618c86842335440b98cd5015e0acc47e87f700b203ec11682a9037e356c66688fe8047008c079c8a914da086c53087d080470ec46a8817309d204ac5d688291a8213a43da8c7f109623f41e98b310bf6120c0f084750046084407943b1919229b410d8cb08743017403c809f035a0d0408ec09f023a247c04f84e9175a20a43da8d5112320f4c241846f0742144454343a19582129a0f0c7e90f6a34d424141ad896a04740d6834103a30fcc75688f8835b0d040b9c90314da086c530880a823b247c1f9891480f3027c03c894e822b3514476407980f22472054c22b1bc501e668c89d480bb045403c894507162eec054805d1ab626845e288f706e60d9c1b888b9013a382c0e98a5080bb0e2c4bd895b10c612d44cd8517068223dc1b9836706e222e404e88d903a619d41858c211c4220f441d82f305da1dfc3ee8aeb069e09ec0aa805c8153045403c89451a9602961a088f680f32eec08a83b1128224f442b8079015202946ad88ed129a0d9c1b88c6d0c36248c467867507220c2c5f9883d106a20ec3bf89e90fba2bac1a7827504ee09ec0aa815702b62f742758a4d0a9207440b98beb0de6122c1ed86ec815301e41d88bbb022a04ac25a8dbd128e145c05488ed06ce31b449184eb10b6377a054c0a9115e13ac12c87b50fb23162054c93d12820db41ba8923119e0e446e785c1026a252c2f880a880f30ec46a288ed00f202961d88bbb1ab631141d88bbb1ab6253430d8857127a04543318d510b66252c23084490ac225642f285ef119e047445784eb01de2ce440887b10f6e1ed44f9879f0fb2091c32180a51b3904766ad894d1aa2252c2b086630b662654181885910ae24f44a0811d035a248c3fe8675072207d45f9883514de324451e407987622eec6a288ed022a0c0c49e8941013e04ac25a8dbd128e145c2388dcf08c2170409a845912960f4c6d584db0d5e178c054839112460e8427588cf115e01e45c281e10ff90e8610a84cd17c2185435b87e50b52157c50541e181f60e840a081e08153145c230847107a636ac26e85bb0f960fdc30a86190b521e4c2af849f0e0e2d8c2bf87d9100e03c43f68d570c8a1e84054805308110fc617a85f116e50ec6223811507162eec1d881d306820fc46ad84970dea214c1b383710a2e027446d89ad05ea294237ac8f9131223fa24bc38b03a60d04275848d0ece198c429836706e216cc28a851b092e0272255c2f50be2172224bc4eb03a60e2c68488d1108e1e5a1f8c38b03a60d0427584b50dea214c1b885171a12236a1d8c447022a2eec4568d5b092e0fc41a083b117ea22ea1d8c3730761125e5dd8115088e22b46ad86631aa216cc1a084ab1152230445f849718d512ae1b984ab11fd22b625a8dbd06820ec41b9836718d622ec456883b10721eac3cf8911026a12b445f43b1915223e41d8836d130a20ec41c87ab0f3e3a0c1f488ff026a23f4256c5bb0be211844b24447822a0e2c5dd844714da298410d83c713ae1f4442985110a2e1f8c25a84ad094e0c7c0238c5693af298453680fd1c360c9c107822b04661ebc41987c8888f04541c58bbb088e074c27583410dea356c3b3498995f6292c51847679aa223f43f383d30faa1f5c51189e91726370237ac4eb02e212d46de8a6711f223fc2388a31026a1f5c6c688fc888f04545dd8a891ab6275c47f88a9088e12ae30d88f311de212c42689950cc635442d988fd08c211241e985610be217942f788c9023a06b404e87f70cea0c2c62781f5106a20ec5378c910e721e842c1847308121eb400e86f4823b198c55684ab023a011c4ca868f10ba06b41e4841f181d06b611681ac89571a0425584ad15e61d9c4c44a89871612d46de834111f22a243338ac510761eac74183e911fe170422c4a8991f211c428b88f311de212c22384610b8204d447e87cb07a616ec6d58cb309b6137435785e307ee185430c85a90f5a157c3f58a890afd078607d81e09bbf358c6024dd38ade18042c74d678a3639ea1d0c059045a0e826aec54905921daa5ddcbbb1345352e5368a6110263af47154bbb9776253a6a2ca6d14c2086c3fe4bbb977635144808d4786e234626a2c11513aa238c64a88c309d6074c1c58d089a3329b473b83209a130bd4677ca2b0fcd32561b980fd1576393419341e1845a016403a803b000e07841d04bff81c632524ebc341022907860f083df05fa275a5e2c34112892eee08a8b178682253a268c4dd191113261a088ce887f0db421f4115813e24244898d19022a23a46778e19013a030426482f51a11132627581d30776) (ReplayFast.packedGroup 6 0x2fcc30a889f19ce160200ec31100460a1c0118211068e007204fc51b1249007607980231126223c41f801d07020e2c1c4838f071a222404e83b3076a0cdc19c839f0482094c230889f0c3613bc2dc88990c86133c401880d013227cc3ee809b0b3a1f9c38c856717ed00760798311004604742c080e506ea008c23083110b0220fc4478893013e222c1828197107a20d441d88370eca27a43d08169113a0f4c2dd849f081217bc0c18bff0bca007418c8213187a278a0c1c3d314de0c6c07880e30b06134439d4169845e05a2072c883173203940e984eb113e1f9c3ea87d7144627a45ae8bf2813f008c3408359013e0ab444e8e3d065a06542f18605037e060c24f8cb906be1e2c3ec8837097a0aac1dd87e709ce07ca0cbc675180a0e5444c41698c12170c2c78c370ade141427e8cb8823b03cc1888023110a0a24441811d06da222c33a858105ea11840b4820f042a22746a88a4f09761a8c1ca8c031072227c3cf85b9158d05a617a83050cea20fc4478893106622746a884bb072a20f43c887650efe0eec18d834d0392076c07880e312d1047601180f3110a0a24441883f111e224c1888169111619d41828581032e0e4c18d820f042a22742e18d51149e12ec08e8c370d360e5c0e481db072a20f441a877f13d20d3413d827519761fac5fb439597e61af444f861519cd0e4e17a86750eba1d8c3af877514461bfc3c5834d072a1afc1c983bb04f614ec0ed8cba832f008c44580f305120c442c08b47060a220c06e8319106622742e18d51149e12ec08e83a10caa2b6c34d8b871aea128c0cb841487430bd433a8397037e1abc0c981990bc6054c02f834f05461d4c3bd411d8a0a13f43508cb90ade04746e4439785ea19d468483bb09b61e1c3578c350eea288c3038cb9069e1afc23d8c3a8513074c0c4c4eb1a1105a6011888501e60c442c082f508c2062414480e502d2220a0c4c39f110a083c10a889d0b86354473084bb0312090444f85b9144d0a2623082f5106622746a884bb0312227c2dc861b0c86200c4078a230eca380c5f941698d1e0a2444280dd063220cc44e85c302d2354411a84bb031220240cbc3ef1c9d05a60b4850509fa374c65c41698d021abc61a86071972059c0b4843f032e20240358007083907ce17882f905d620fc44788931a92227c2e08bed033607cc05a8270855b141430686ae832b1a04357860d0c0a32e40b38195055a0d7a1acc6810d1e21746308ac30a0a13f456b8808865b1a04357860d0c0a32e40b3843f032e01c415681f3035e0d62143cdf9112d08461a3889a81e7008c1a388a0815f1c4c17889250c79027e347885d0d02141427e8ad71972202430282871751008e01189cf01e6241404f89d1134e26f4274821110521ed405789b308e22d7c24180dd064608cc5b642cd81fa3792108c4e90d2a1a6433785e3127633545fe88e70bf6271411984a318320c8a04fc09f004624844a989bd01e624144d381f106e60dc41b388c711ce24ec17a81d309d60e0c67741f194da298471c8e2b0f8903ce04f8023145e2482011c02301e626ec4a4809f13720b3447d80af135238cc48b838b0cd22674108882314461af430a88290f6a11c46de81f1136e17042d4855f0ada1cfc4da830b07a624c46478482860713dc45e421180f22eb427b88bd190603f454989f7136907c61f48597133a11c448b8b0313e62e440f8832d065e282c1cb842d0abe304c4da419d8016084208ac61b13e6288c3b640f38046252404f89170716067408a8ac11ab626dc2dc82cd11f603cc03c830312620dc44da8675095623720cec0231292027c48b8115096a36f44d482cd11f603cc498807906e2237418189b5133a11c433a830b033a0f4c1c58397136e0bd42dd85f116e618542d4855f14161f942bf439787d216dc2b087390ba21fcc67243038b8608cc09a8b0504222a5c00c419d8b8206744db42cd813e008c154c91704370d044a442118b8630220d6c56f132104762b78601170d045601189b881e70d9c03cca6d14c22ff400c405d9536275447440238046251404f8913071601744d289a300f223dc057899b176e20d44fc8d4b16a622e407e836f11b22a4c4fb899e80f3008c4a2809f1531008e02e8079004625441f980af128d008e03c802300ba027c079838b022a02bc08e866909d20fcc5d6886712fe23e45438823105220b428a851b0eea288c3da87dd08c606b433484e9175a208c51186bd105a1f7441787910a3614541f9895f10ce074c0e8cd5d077506b61c586bd0fe20d9404e830b15d60d3c16685cd0435047607980af120626c42388517132625cc1c5811d013a39fc33a830b1cea315441e8d63021e04443bf84eb09ba2bac1a785cf02ba1cc45fb411d88e2145c69d8d530af63aaa08ac05d00f20d04079c09f123e0fcc48a80af896a38ca03cc02300ba027c4a789cd09d22eb441687dd1ace20a43da8c7f0cd2208c511882f0f2224741c58b810d7a145403c80af03a60eec2a482c910ee1daa057c9d506de230a03cc4e9175a0e2c417879113aa01e40e983bb01530bd4471407989d22eb44118a2307162e0428a882d0fba359c3348c5d10521ed43ba887711c6230c23183650a3a0c2c575834f04ea09ec10d40238046045402e802312a202a402e8079004603cc4a88d51129602bc57e88290f6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220c27b869510521ed4417873713c2224c41f83b5071e0e341c4818102fe0184389872b090a057e263847502bd07461c4888b071622241c0831f06760c8419c80cf006a0db408140f3871203cc0ed81d103e624e41b888cc83e70d9c43841db910a1a7c45140f387160e2407981db03e603041b188ca83e70e241c081f3119a08ac19180f7066e03fc493824b0676046c09e835283e70e041b18365114e19a419d811703e6065c19141f3823e236c06e855483b7222c1b1888481e703cc0e8c31f14c2065e115822104621eba079c38911163354442409f813e1acc011801d11f6065c07940e585da03920cbc89b0d6628d44dc819705ea07444dd839306ce0dcc04e8c17173219d471141d18d661a3c2fa86e115ee34bc52788290fd2250a0cbc8dd19060dc41b189bb0dc202745278a5507a626d2079c09f0d66007447d80f31376065c107831e81e703cc0e8809f0d66007447d80230cd2226c14381cb13f503ce04f86b3003a23ec1c0838b01e6245a0e8c6b3003a027c47d81eb11b906560ea8712831309cc26c40f3863e0cec1908339006a033c1008018813f1acc00e802303e6027c0e8839701e6065410789cd0d3e0c7c47183730312230a0cac1db01e70d6404e8675072e027c0e8820f01e607640eb831f032a2a7c15584eb0659065635986e10cbe293c69785b30982270c4e48461118a186c1b78c43089103ce1cb809f0d66008c451819501e6220c0e984eb1a121a7c4424359813e074410786b300460d621cbc09f03a21acc01183970712083c1edc9cd0c5e14721cbc3890d6602741078359863e0d9c1b288a3118a1304370865e813f1acc00e809f06b10a6e5f188c2813f027c0e8839709d20d1448e81d90cd2083c19180dd175a2a1441487890e4e1f5c41a87b50a920a6c35e863507750a6e1c0833b02160a6a1cbc09f03b71acc0ed409f872e027a14dc3ff0271027e27481d1041e1acc011883f111e2eb441687dd08c62a1c28a829b013a27842748bad1046288c33483890a2a20b43ee846310521ed424583cf013d0a6e2748bad105a1f746b388290f6a20bc39b8791112620fc107834b06460c7c06e836306ca2d7c442888308ea074c49f815f03021cbc14d8717071a0eea0e8c6b3032e0f6c01181d1003a0fcc1ac441d86ca347a1fcc36f063e0c8455d8035044a202a1fbc36f063e0c8455d8035044a1a321f9c8a30dc2197c52784c11386231441988e504562d521edc6b303a2065c011866909d20e5c34a882d0fba1b843f38461149e0ee46b8889c87632d1c191823d0452362c34643a186c61d321cbc1d909d219a466f4395870234fc72987c886db0d94190831f040231ba1acc02303e709ac44341d1832e0074011890103a20e041c58389076a22844c7896f10ee273448e851d0cd213a47098633175a26bc35c8823105220b426783390f520e7c4f987b50fba143c1208253143a36b42a4809b138e006c61486ed0ad2168c1fc859c83a307440ed81d9139a19a44fd41db804622820e8c1db03b225bc43b89cd0cd213a45f885150a3607420edc023114622142748a870a2a146c11581db03a62d5444141db89d219a441f888f03a32eb4411882f105a288c3c887dd03a21af20cbc19703e6076c1ac836d03960e4c51a869f173223744db82f507761e1c3c48a230ea2300404e83670d02360418f8ebf046603444da835f0be209cc14f439387020e2c1c48917059f027434083671c3a0b3c1ad436d83b607cc45e83731c690d660ed89b8850f29b4640832083b707cc0cb81d903b60dc41b38287013a19d41c482ab09d6075c196c189173223843f38a4b17e50aae1b3809d071219d41b981d918d6364c5cc88c105ea2852143c1f303b60dc41b98197118624dc0c488e283b7065c0f98023050e075c190831f006a0aac0b88103019e0cec1c088530a22145c0ed818983b206220edc69f1732076c46d42ab85560cb404e838903ae0c840ec82f507761e1c5118c4f14da2e64657432d9b020c7c01a8a6d046620cc70f42cf8642034418f8b47006a080c63442ab864229b418f869f006a32c2143c1f3050e0e041c4851d1c3a36040688db2852b1ab43408a9485131a7c4714287832e07640f98287131e25bc43b88c301ce13ac1a2891d0d3e36cc18f88e3017e08cc4e08e2f135e2c941208253138e1584144883d106a20ec41c87910e6e27a43ee83bb030212146b382ed05e6018c14a86510e261c44374428989d60a241dd87890f1e1ccc4f487dd0302122c5ae8a2508620184310428989d60bcc14487e10fae1cdc4f4818109162d74218862117e10a26512851103b50a1e0f98211957636ca0f9c01d11f609ac0cbc01d0046221c44d88a1032a03740cb888303a613ac3f387d713d2122c59983cd113a08cc2e18a4f145a16520cac1951136065c190888306e2074c2758d091109076e1f78cec832f0dcc0798320832b0e041c583891112027419d833906ce360418f80cf040200d440440f386e629b4637401d80460074079894883070b3c2ce41698c1a2f6a08ec56d1ae903ce446831104d5027e35e809f0d7d00761888023003a0a1a072cd7b15e90076079801d01ca0e041c583470dc2008c44d88a3111213a45278d2f113a0ce444f82411bb5039600e80f300460d1c188889b114619a41f984e911322eb44118a230d7a) (ReplayFast.packedGroup 6 0x27c0f784b7019223fc04b85ed14ee2bda064c669013e07bc1f6802f0a6e07d44378967130e26ac23883e90157186c2dc8bd708ee032408a8bfb0be61cf43c388031046147c5078a370776190c05581de86b303d474342df83de0b7c1ac43ff8cd2283c0d988c111c2065c16643f3846e0894400438f8caa15d45fe8c6886b3027c1ac8dc5071e18b41f6c4b71aa10e3e359835907da271c4e0825307a60ce419e81b9022e39341c789cd1d1a18bc6f88e76871f39344d7847110f21acc334838d071e230c747832706ca35cc4f643ed86b212dc3318d5b19e216cc4df89ad139219a41c987b306fd05ee3f787ed0f221bfc1dd848702f6120a1cacab3141d0e4e06e80fd0aaa23021c7c0dd01fa1554461438d89ee3264507437f87a617b46608dbe86db08cc31743598966047c329835914ea2b22196c4f507b2120a0e7c1cf06590d66259811f0ca62d045a38a7501fe03dc1e443498d6a166a196c2f307750b7e19682df062207bc194802f013e27344b7898f06921a7c3b98d1911c60d9c28e867506b226bc2dc82f508ee17242f485f708210d66259811f0ca629d473b432d805e07bc16f866917e620d44fc8a0f03660cb20fac5b503e90cfe45f8e4911bd0cb64718e4911850b7e18881ef065200bc04f84b719e215446a883490ede0b7c4e189b1187e083c4f0843685bf027c25b86630b6607d44b3898701910aae1df83c30b3509e623887a283eb17b45eb41ef914200bc04f81ef110e07d445186dd1a5e2d24527865f113e226444e85b307d215841e98437022a0c645e941f583ea227c0fdcd2f04a6356c258881507da35da0fac6690c3616e45f98bd71072178c2fa85ed0eb2221444e822f0b8635442c784b10abe34cc44c41ef865200bc04f86b306220d243b7816b113e07d445186dd0d3e2d245278885113222742f881ee83eb224c44780c882d717046ad88150835032633485b917e62f5c41a85f30bce27e43c980c189c61a52017c09f0716030401780c90b0223a448f891d096e296436e85c30b822d2448c891b122a041e61f8319086d0326017838101920ce41c08107164226bc1208253138e0cec085813d8c3616e40e8413b8b6e327a083c09f096e0cec19c8cf10216047c12089b11aa2094c4e189c90c3616d40e840c9813e228c45086dd06760ce46978b490cbe042c120889f113216cc0b5402f81820ecc1c5809f005e160448e84b71aa2198c48c85c11c6e246a017c0c1019200bc1c08b21135e11c419b8669071e0e341c5809f020e0ce41258253049e114c5148801003601640a4810b0a8204ec04d896f10ee263c4e38c2907d20c245c885d10f7e159c4fc8af70d2a10cc4ed413b87020d62079c16b11fd00be1c083b3013e12dc017833b0672045c10080f3006a0db2079c4b71aa2094c07987c8820f2c844d7833908e20374334813b01ea041a09dc24b08e20374334880101f6041e5a884f7118500be1c0809f096e041c1b68389013a0e0419d811b022e0ce425b833707661acc09e813b096e1a3c07d802f160e0b7c04c8d5103ea336417f82c114fa11a430741f588461a245de41078702027c25b810706d905ae30d81d0820f0e0419c82410676046c08b811f013e12dc19b86690d1e0ecc06e813b02d60dfc083802f0a82354412987a5175e29f42d9845b03ea07ec6b8809683f719a42aa8c9f117d07d66e181da82d70e0419d8117067212dc1d986b301f604f63d48d5104a60e54079ccd70fbd03261d98381013e228419d833902160904129889f19ae186c2dc889d03a23544258889881830e2c1c080c901e60304444891f06ce1a0458740f3819203cc14983890702027c09e81f503f6298467c8a61066e0c8401a80fd0442202c210841f0d0238741ad816b01260a320fdc381066e0e2418e81fb19f2045c19f825b049e10b20fdc31d066e0d9c1108231087e202a0fac88b114636041b386811c3a00d41ad80d10406202209ec0c9071204f418f8381071207d41918bfd01ee1ea449341f586ce0c8c07f80f70f52202a0e8c3e9172233f42d041598be20ada09ec88b0c5e228a064c0f307660e2c04f866903a204f4060884f121e242c064820f046632d448c80bf01ee2a4c2fd882f14e61d5402f829f02b222ac1b281e91cbd0566334838f071a13dc031806500c230a4376856504f207ec5208473142503261da83230716242c487884f0cd20e3c1c6809f0a6e037407e80ff01ee22ac3ff84f703ea1a54411882f1052288c39b87b5030205fc5d1806300ca018461487190dda1f4c23a81590192290429085cb142504f60e882ab027a0c8453080fd065a29b41ff413d83a20aac0798327072603f409e42ab83a20e3c1c6838b0702027c1f982aa887f045c19f8abd04b610b6229814887e70c741f9831106b10ffe11887d086b3263c1ac43f3896e0db2155c1d10d1e03cc14982ab06fa0e5e07e832285570744079836507260c8c09ec38101fe03dc3e8824b067604f413685b305550e4e0e8832d06450db619b854100b607b40a84359866e21dc1a485410ee2026c38b432d8cd213dc34a88290f6a0e0406e80ff01ee2e8c19d811f0f521f8a155c3810fa237842fa8bd71181076e5eb89ac83a3076c10786690712222c07981d106ca220c27b869510521fa4119828797c222720edc6690712222c07981d106ca)) (q (ReplayFast.packedGroup 6 0x16e430d847107d205d41c081150f0e1ec4502859b027a35b46d381310ce20eec21782f905e22e9a0bdc53d19fd05d619d83390216090409e41738006075c119832301ba027c6a884b10d660c7c170812b02d619a40b989ad0aaa32ba0b9c66904660c7c35982e10646170c5a385b90c362f5c2f1858f0b2a157c32a803718d233fc0678241067616741c087f51bd10326359809f0006075c0b580c90646083c11581731392270c47285b905ea05620b9c669028e26fc70388df0b72186c24d41478b760dfa064c0dd00061acc04f81d702d62d1c06484b10cc616cc0a389c91386130430d88c5083a0fe404e88e50cea0e241f841478d6619a408c89bf17ae17d446f8cd5013a0fdc1c48c01072a22fa08cc5ed07a61a4c41487b50fd231da064c0dd0256075c59780c91362272431889c28193037433480c91356155443240c98cd217b41e985bb0d26076c5728a64805f283c1c48b668007027c0178003019205cc0e7805d03de24740e189cd1a320d9c28e830b0cea0dc44718c951186270443b896f013e16ec17a85f116e618540a3817b077606fc0ba8e4d063a05440a5826504b604645d5417587a621e40ba832282f719d45b987870f1a1dd4511879f069e1afc322815b0346119422e892482eb037407b8e77071e0934106827315d61de43bd87750f6a1fa43a987870afe0a841dd864d02fa12220a3c5bb07a60c2c33a8879096637144d7847102f62cfc2bf820f0abe051c0c485b1048209442298149021637643b4877713d205d20c4c0dd1cee2cd4126820d03121ec20e1c91d0cd21a3c4e0898f10ee25bc188809f0d6617b436f81b30c3e09140e181f3118607a407e82cd064e238c1b282f50a3a35c455a845b19a107ce2dd85ed07a6283c27b882906fe1ed43f4857f0c9a159424480ed01c200143768e8513f5070e334824507a612cc0e189af03e6230a122c5bb041e0dfa0f9c98f10ee25bc16688e305ea36a20f7c2330b7e15b424741758afe31dc327864d02ea0d3a0e7c09f005e000c0648d0f02e506ce3348d070d7905ce359883f111e224c2c088a10b8234bc33186dd102a12c44518135113219a444e8da907a617b42dd82f5039e2bdc442888310520dbc64d40c9800600bc0648173138e06cc02e41cf88e20e320e1c4b3071a11c44d741b38c3616e40d9823303de27341b6891d12de21dc4c78c951a32147446183710cea300418588e3107a20e417a87910efe1e7c31e83bb039e2bac1a785e90bee070c13a88b683df16e43348bd717e617d441a89f9141e230c16688e2836716e40d989cd138234641b888e305ea17c42e48367120d05ce0648003005e05cc0f78cc911fd07be0178003019205cc04f84b71aa2027c25b8e0f03ea33c46ea890282e7027c25b81f303de35440b989bf048a33c44e4424587a625ac4c5887308e219a41c68393118236a4704836f064106ce33481b283e7027c25b899519e2354433185b302e627244df85ed07a60ffc41487b50fd2161c2bf820f0c9a0c8c06e80fd091213dc4604173813e12dc33185b31aa233c4188861b048a19a433a89c302e602740f9804f0be2178440242458c36027c25b86630b663544678831117e620f441a8839106e1dfc53787590f3e0aac0d989c3132605cc48f8561009e279c6eb824703e617942f7832b048a24e439f8aeb08e60a020d9cbf3106a27e40fa8a0f03660cfa0f7c4b703de26b2055c61b1356013c055869f11b507be6788d5101550326001802f013e22242c0889f114203246788d51114607d444e40c98b7212c444c83e9022a1f9406486690cea228c44586dd19aa18bc5278885041e0a1a064cbf31ada20ec19780af8f562e42027c2f51a4d000e16f81ef005e000c04f8d0f12022d1c1298299067a047c08b89af1b8a11c42be89c107a616ec06480af0c8e19d428e839f009e114c02d8acd02a22e844714299813e343c4808b4704a612cc4d78dc508e215f44e083d30b76032458180af0cea147419e804f0216045c0a18af1159a1ad447182f50be2127c6bc40c99b8a15f44e085bb07a611c44c7887712de094c3d887e5166a120c5ff831901e22cfc2c1855f0e3a37744f640af94461af430a89ed0abe282c1898c23171502ae4d881f51355000e16f81ef005e027c1f780c91202271c0558459015e10b44d783e9087e192c32386710ce619d41a4851d0eba1e1c3cc87b10fca200c21b83e908e221e404f839f0006114c21940af85be027c0f784b3135e0fa4238898f12de24040178537088e192c32386710ce60d243ae87870f321ec43f28803086e000c2018487090603bc21584f880070fa4238898f10ee25bc194809f0a6e0f541e787930f5a1c7c3a4861b0b361fec3fc8da70f56147c5c88d690216044c18d8c5f067a000c10e81cf04820bd438980af05320b521a4c64713e60d2443044598b72271a223c09f03de12cc4d7843f805e0fa430d8bf3107620e43d58759172216840858b5a886f15841e98b651669077e4f98b5b17dd02ae064896f10ee263c4e3809f03de0fbc0ef842d015510ce2028d85090d10b643c811f16820cf453a847d0792093c2298bcc83bf03244e3896f10ee263c04f81ef096602ae4d783e908e219a4017809f0a6e02aa083c1f51381032616f81ef013e12dc1f68cf10aa2032448189c31392041c4d840c985be) (ReplayFast.packedGroup 6 0xcac39387d70352152419d810b027200f4053839d05a60b2c0af896f00f625da0afc4f701ce2a143eb85490e4e04e43df832b02be0fec5c8415f81ce000c0d085ff0bd6057c0608d5882bf20bc41487370f6a24fc5af8c3d18c6057c398838a834313dc07386990f7220a441586490782193423987b50e3614942148a3e80c304ac001838107fe0a4c1a28433040e0ecc27b80e7070201842388ba31c4a1ee43d887bb0cd619b42ff8b030e6e05fc0d0833b02160efc578406189ee039c1a5838103ea17d434c882f0e6e05fc0c081a100c20e7427b869910561e7c41487b501ce10b42454207866e106c21b835d06b60c8419c80d1040e33642108035063d10de1b288c700f6230a219c34503ae2472216c2d30c820ff431e441b8d0e1a24345841b11022484463881f01f21ea40808414877f148c5c887cd077e1e4a215c9b9178e26ba20ec5ff0d31106e3438e27118d0ffe001812b19aa0f6a1fcc4f701ce283c3338add02a605fc39a87b516b90f6e473807b11c50cae54287d718710b3e36d8ace85130e242178a4083eb21dc43f886b1b6a219c3438ace818319b4060412189c63212079c2f505110086386802080070cac07983db000503ce0fa80030242341452782330c5e1474014899d01e626845538c0312c21a8c01b832681e70764079869f1c15048616780030d6604841fc83ff0a3a19d4014899f10c6256c4ce81d9083a26840eb8d2f0b82339c20d85a71ae910762dd84610c362fcc41d88390fba1e7c6ab82910e8e190a1ffccd50052267c4ce88d90b76382c69143f9800604ac25d8d5b0052266c4d084ef1339048616781f50dba2d2469780291336267c4d083f90a3a19d409043f98d020d9c3178d810d5a36dc3558ebd09f6034400a85d706bd0fc66c483ee859f07d400181d7059e0f6e0148df8871717fc2f587ac8713138c2398b5083eb07d4195c029134507d60fa8029134907ee2b3859a83eb07ec0fa86b30dc2293a0fdc1f500060cac28e8389068e04ac0fd432b868e04ac1c581fb83ae170c33481fb1ade00a447b899b13420cac09e438b87160f6c014891287b704ac0fd802911ee268466a85b90a1a23621e1c6fb136d0ef617c84651ae10ebe68d88e4872b2c0c3d143938a8e33d420341f5800600a44cf85d500522694359816b03e90e3608f837f97860fba1acc61b0b72166a01cc03907890d4e3778e9880070c6400189a286330c6401486b300460d4c1f6899e86a71acc0118d0f00521acc0118827134a07d60fa89a0869312dc011433f84560c8a195c24107d216e46b643198052225a021c0ff047a0c8a020c0430082167a189c34712010b8619d831f064229b419b8123006a31a216fc5df041615e216dc4eb16350b561b98210859f0e041c482ce81b3036455842b7801a005c63442ad8bda38a427980de853315fc3f488290e510a1e27581d319dd0a0653c8d5a82d705ac3134249914234644804187882e061a123c22305c109162db8d0a833b08d40ce41958bd206520c3c089030d07ce26f8d9083df16d415b411d8b7e04720efc5b90891076e1e18c88839f0da45d841c3800e2b2a0d9c5b71521065633b854c8313001c753417d80220d4a0bdc05716dd05e61ba82ac82eb12d44ca41738b7e2e920b0c0fd06b101a602d8268804300840344125808e049404c41598b7e2f5204ac09511c104f62e1823318e103a61f48b0316fa077a06fc3d30b7631dc2bf80df01d23222098c1c5032904be3a58248813f091404f412197e62884654411592fe11c42268451089e2fea083c3bd078615fa081c8fd1a7622fa04ac8c104720dbc1938da1195d00be0068501033100a60018095005e0d1c480869f11c61a3c17a802906420c8c75a8373041e08cc46189c1039627f45f04029868e24041a2891d02561acc014834712020d1448e869f11c60bd4347824b04a62f8c4e388c3039603cc22c83db041e08cc0ac89c081e70e24528402986720cf40dc80cf1c9a36cc3178373075e040c16d802904d102be090816101b502ae3d48a1c813b08ac18f8cd506de147452a88c2805f000c1a28095123a0d1c480812b005e271c129833d013a043411980cf064502760018345012a247401789c7068e2404129833907022734334898f10ee25bc4e0860b048a16ec0d9861f03e6230c04e832706de0464471813313f502762dd809c813f16ec191809d81ba0462017c003012a27343348347120216e404e8233063e2f5c2fa88e307420dbc28e802f1185027604a810713990256001809f012a027455186dd169234bc5278de71c96391c1f48631195204bc05787f8813b000c09581d7013e07ec00180951c9619a41a381d7013e07d447e8d510962379c1f4809d04820ce419e83810216370450c8b90813b0fa42dc80f30df235b204ac00303ae027c04a86dd149e34bc34f865f0b662d2408a83231b020c84107825d013a0dcc19e8389021602ac4df89ad11c2382446083d308e205e2055c389180220ec41c87ab0f3e2ecc05541158006075c095809f012a1b745a48b2f149e34bc34f865f0b66037460e824104ba18bc04e8389022a26fc4d68caf1c122cd40e58a5e822b0e2433a8c011ada20e41f4879f01550326080868c812b000c095809f019208cc2e181d7064605ec12080dd1aa21acc0b5853702e621ec4b989c9012a))) (q (q (ReplayFast.packedGroup 6 0x8441b2851d0cde000c1b783db00c200bc05489fb0bea07140ea81330a3a19bc34988290f6a0e2406f84f31b05037e28e866f0d2620a43f487b512de263c43b80df138204744e385b914862b9a030c34702560184171807b0347240416a88c280c304ac03d8061005e000c0958313118621dc4c7896f137208440ec84e906ca0dbc28e83db0cde18cc34a882f105220b43c887b50fba0eec6d6854905e60bb40d180dd0646083c11989c10bf60f4c0f041a38cde1a5441487b510461dd41c48b51085219441a781a31b990186095807b08660d1c0178003025624044618877131e25bc108836506de397428e83db0cde27ec2fa82f5038a04cc349882f0eaa078c59789af053611c41918061041e09d414f41e390f2078c2948b97053a185468186cd0d0625c428084690ab10a76349882b0f3e20a43da8ae70c82116c2ac84db07fa122a105c4fd130106862658d2f0a9505fe0d783ac82731bc43e7852281cb0e8c19c40c18cb608cc4f8406783420304072405f939a2a144dc402180421c4a017c067091a000c017805f13a20e04095817f08662e6419c89cb0482302c4e28d0509763542053c3730549019e02f800316b2000c017805f13a2019c05386a313661a741c082e10271029e02f800316b2019c02f8003136600bc4e8838102fe1bf409c833b0672048c10586a5063e029c190420b8676048c4e8869d0d5e0dcc46387a91c721f141918461006e04244e285c30b2905fe02f8003139d057e0e580e702fd019e02f80030f7a017c00189b302720ca401789d10d3a0e040af89bd0676273c0918067149e231c68b89c482bf017c00189b31692273a09cc00300be2da2093c0d91089017e1a3815f000604ac01782e30d3a10cc1d983b5068a0e0419d8325059e0d9c1b8851d07b60e141c3812700be082a093c33b02160ce4001869d0256230c4b788770df6397412589c70142049c09c87d516062eca09cc4eb144a13842a4851117ba1b542e3862a824f13ac37d89c706723974073887712de263c120833b02160cdc4d78b97013627643ea87e10fae1c0439b89e9027206044f7848b080207fc14e8c0c81430adc4dc86d90da21b3c29681271836035c191865b04660282167c321063e0b3c0678e4c864b0dcc167821085c701ec4e642cf8dae1b3c35684451b6e1aac2e9828885971774171862a8513109414442098026082432d84d308fd0ade568891700be26e2105c6d70676348419c82e704150a8623984848513005415b405f8dae017a11ec06d057507d6275817e805f000c01787bd068e07d2100cb351a2609e20fac02f02bf04ac03d8900807b25bc43b898f12e2109c520402f8702000c017803d0cce07d449d8385070e0e0c49089cf000604ac19c82010676042c001893b11021a3c0af89b308e2338446383f711ce17d4349882316061bec67489ca83eb00f41c0843303ea3974333812b00f61a3c37189b90bb60764274889083eb0e04219803d06760ce43d4802f0a3a199c11e8cdd131e07d211ece5d0df604ac10589c7135e11c411e8ce105360c8a11ec20f046638ec4e0420b8db6197c2ed825d0a5a306c19141f5870210cc01e833b1cba1ea4017851d070a1a0c342868f19ba049409180ab10ee25c404d8e4d1b66006c213832301ba040414d837d03962a3427b829319a620ba01ec02f070214741c28387070600f40018921139e0ce428e866f025607d4100c9bd03b213a434a8633105220b43da87dd040226cc42a80dd0646097472a4201937a13a44cb887f0d1e123423187190fa6149461e867901ba0f4c1d889c483eb000c4e788810a3a19bc347815f136611c467088c707ee239c490833904821bec03389cb184a08cc4e285fb0365057e6b780030b86027c4e2403d805e14741c18387070a0e0401e8131825601ea050c5d90af1019e0b883370f5231a40fa8be480bf0cec36884a10cc100f628e866f000621dc4c7891d007a230c0e580e7151a13dc4178829105a1cdc3da87dd030205fc5d1805f02b6019c4dc832b0a92149405088d280cf26bc43c853702be10ac11586fb1cba2e5c31582ff0ba6177415d403d8a3a19bc347803d1372076427486330a221b8c368403d923a14740958131007a0dbc0b88067045603e4193403d86de00f2098c66f11c6057c4d785f505ea1a4c411882b16061e7c19d810b15e2144436a86150261057e4718537091a10ac30a85f505ea1a4c415879f026318f437d845880c319bc34988290f6a20bc3aa81d502621c3410082a102be0182100c66f04f609dc501828880cf3934597829b064d00f63a18e4d064e0404055402f870200f4227898f005e260c0ec8067116a039c1954067931e00bc4c18003132e1a1c42f840f081a102c041808100fa0d9466d835b00ce23543a7820118d1019e0ec8c670fae27e4274885f089e0cac34c80dd0bf60c944c38203047a31a2017c003132e1a1c227844d059e1b6c4bf802f116a039c27b8d14805f1a1c367836500ce217c1b28d5519b60d741ad816305c6177404c81e30e9e01c4645802f0f09081e26a8a468403040462941f5820232b419b8c68834313cc20e415f89e610c424140a7806a08043e240678d0e355466d86cf06b611fc3c0820b0cb50186150829f003e019a01ec3b506960e04001812b07fe0a4c1a28433040e039c27b8061150a) (ReplayFast.packedGroup 6 0x1b6c4e5802912990fde44f802112990f6e1ed89a087c7272c001894c87b725341ed89c907c60fb64df83e789d20f4c2dd85ed0d321a5c41486470fd20d821f1c021113e2ff411989f71aa22a5c09f8a750fbd0f6e4a6800313961b5c527894d0042227c00189cb19ee12d44d684711c2e230427581d3137e0f4c58d848280d3092c0348b748783045c7548b74877f03f41d043b193920dcc18f43a19342008444f439d869e2844349438b8dba0ccc01143858c0631e21b0c5ed0b7615fa1afc4f116450cde59b89f5185d0cce33d8ad880bb01744a7432b86822132192c169119d0c4e2fe82a30862161a179cb031446286a171c63d0c8a186c2308db085c3047c55f42d58dba1b5c15741698c0a05a2167cc730a0a22ba153c35d054e0d8215bcc2316690abe00e8952854b04fc55f42478146091a14ec1cd115d0346068835c848f075c44641e186ca22ba051c945048e008c05181e112a20a6e36b8a4e848f091c051c1e107da0784046894903c2170c6e2868f03c2028c4a6856d0b5207842b68d45046625842c8858f00b209fe1ee82af04e1028e230894709d2215c4a0893d07d216e412183cd079e08cc2c885950abe178c0514243972a33ea0f0c94b03c2090c123c82712a1090e4a581e11abe254c25b85ed18a220a43f489e71ab625320f0c3d3129207844a884e91be625346ad84b5128e11c424187b51052090a0f0c02312920f4c33d86d719ee12d44a384711c62120c69781e10f61090e2f68af70486254c6af894884871a4c34c866f09e2248c69d88ae839b039c27b8203039a1f5c27b87e6840727a44fc8bd881a71a1c1018c6901a2034c1ae865b074a177c14683a113e1030618f8a611a821a1c1af8b4f0846135c060423d851e0832108c1570dd907ee30b81fa83f3170c5dc41e3957219ec00e41e196061b5c4a2894d04f214442a541d98006269c01088a483ab209c33d802283971a0435641c594fe2cd20e0c96d0d5506ae4f98a2315da2fcc1208b2c82fb092c0be41778006233a0b5c94b12a2233c49185fb13bd057e1288b9e826700241f1412593a2000c4a840f383da008a062c0c51415037e1ba817910361aaa06bc66f0a39032627887e6815717b44cf40a983f21b92050c22d04790146050851c809f0bd402780510c7902861b28abb1d7a0c7a04fc24f15010276519848a80af083c419402f80ae08b401d4021805e000c01087bd0866273c04e868f0d3e029c47388c717320bd407389cb0b72027c4e285f10c6230344d989bd0dfa2d2204fc0a7118e341414389bc813b000c01089cf08661ef44e8809f013a271204fc021000604ac3de809f0bda192433787b91276231c21b82a4813b05ac4e585b913a222040958a4f027a27741198d51013a1b8412083230962231c06e89b30aaa017c1f486471afd02761b28233048e3094064832280c317b42dd8b630c8e0462010c12b00f6008202fc0e7141100860108061039600bc001812b068e240402f89b909d61b8c34f8d0907b5017e095806100421b64171843310f2017c12986fb07461c0c050851c80bf04ac03080210db20b8c2198e5d10f2271c02f83a30d8e1c0c28e80a119c20cd42378471015226ba02fc4f7068e24044b7898f10ee039c0e5802f000604ac19d805f0ca21924326847308e2283c4fd89af104620bc1ed812501561dd44f987910e6e335404e8baf0136006c1dd815f030214742d982c702aa10c41a68a4104fe1c3a02fc4f701ce072c001812b090a33843dc87b50a3a17d441483f907b500f60fc834c804310cc1a3890110f20184017812b004226e401e82530df60e8c381851d01420b8c0798286807b018401089b909d60d1c48081cb005e000c095803d0d3e0f6c2a582f50a2228ac2a1403d938e018401089b909d610cc72e887901ce072c017812b05c6017c19587890fe61f5c28883bb0a92176c31c86350c6e0e8c38187b90a3a193440b80a0804310cc1a3890110f2018407381cb005e000c095802104a61bec5e183a30e06042c28e809b01420b8c34e869f01e60f6c0998979153a178c0e089af183a0ccc19180d7041e08cc32d89c10c22157c20b846902ee037c2ac86cb08e2039c36685af0a220f9c24887bf13d22e8c272803c82ef16cc5b1403d8f8e285c3aa82a3053e05dc13d8275035600f20e0c253026625e454e869f10f21bec3818bc31cba14a45928a0d1c9a043473086110b4a11a432d849d0aa504ce31285731a72266436684a513d9028621983471202072c0b8802f000604ac3378ce113f611c41ed89af04560b745928c4a804310cc72e806101ce000c09589c700420b8c34e80a1183e1b342948527135e369431889c0814310cc43c812b068a0d1c29b80611202008417180030d3a0284381809b0746147434f83db01e6271c4b7898f10ee039c35484db09fe13ec4b885c7038a039c0e5802f0f761edc39b815f030207040ab815b00c6019452089e30c3a04ca0e2c4fb09fe25c426d8ba3090a26bc23785290cb6176450640a192021ea4050833a8043263c43c887701ce072c01784f7038a0e8c381851d013619bc5468a5513f620bc3c88737077606040e082f1086200820e2ce5d0676176c08585110a5226bc7008ba2826709d4121871481bf1c2c05a826e81530fbc2574061825601ec09583470866068c17189011186)) (q (ReplayFast.packedGroup 6 0x4627b80ef001f003c18d87630ebe3812007c64b0ca22d32003c00f000e004402283a1101101160088007001e0d4400c88790092118416f85c30f9215842d98091011e021c02284b50cba1f8c52b84ef07d20f4c1a5847105ce1f12022c8790022001c00780490b861f2416f8351003202440478087008a011c0a781bf00961f1467b880b199a295a025c011000e003c16f83510032023c02580470d6613bc22a87e285bf21e41fe80488597165c16f415f8b2e0b2a00ec15f003905660ac801c892f165c60f4281850200721c7c38f0039124637d801c891f15f400e411d823a00720cec597033911fe53d801c826b04d400e4477943e007223ac895003911962cb894288b3266400e4105820a00720b9c1730039114e5e1801c889327b400e44479ab60072086c10d003910fe4b0801c886f165c2a5443197320072216cd77003910ae550801c885334bc00e442798060072212c9570039095e12b801c84a3094400e424d849a007212ac25500391076314801c8837189400e44138aea0072129c253003910062de801c87ff16fc00e43fd8b8200721fdc5970c550fd62d6801c87df16a400e43ed8b2e15e21f1c56d00390efe2cb85c48773165c1f7432b94720072161c07b0f89062e0c584828093004400780070ffa0b0c048808700920114137826d060208ac19543a190f20b0c19481d686a32164008800f000e204c43c800300421f146af8840869711c4333869d082621f2150c4e305410b9e5bc8cab1a990b0e5a38850854b00a440941fd83f62e9a078c2150389019e06e8060803b00744db83a1138e12dc0338660812f19bc7214067803a26dc36d83e2803b00741a889c6803b019c47f834b138e007426d8537012e12d44d089ad08c203c44e483b10cbe16cc0fe87b70f6a1e7c3ec8c5913962ae44a687e70a7e0ee42888d1d0c8507f6238801d09b6120c1e983fc81e3268400e84db01e21f5c4fc8b950d320f341e983ec81e31a3c03388ff0a6e008c4a6801d012e142c0b889a1096a26b4238846109b625ac4398a450a7e0ed40e48513054a0e8c49a8305151619bc41183bf14261dd407880e3069a0d3c0fe86ea854b025c25a89ad003a136c230853f0a2614444a689a1148a07240df84630a6e008c15a868f0a16262c4b5887510e61ea45e5865d054a0f040a487df0216046c17385f30bea179c52088e105862ebc04c40978a6e0fd44e480970bda350c23089c9003a136c361894c87eb0ec4330401d938e0d4400e89a087db26fc2f185f503f223821edc4e91515007603388ff0a6e008c4a683411236007415ac05b16e900761f689c909d2271c15a8461096a26b403388ff129a0d0448d8537004600741ed8abf029224d40df882515150fb64e3846100ce23fc4a6853700460ec40ea8df7153a293c2d985e3137e127c3ec852a87b7019c47f83411236045c08589c710ea0b9c2f685f5137e23842e18aab045e1f7c1368baf066a1502173c4e908e2162434c882310522c0c3da83f4856b019c47f85370046271c67b8097139217b42748a770d3103260e980c8828b08bc2c9401d938e0d441ed83fb07b6268406e83ed13920f6c4d083ff0b8626fc1e985b308c2037459a87b70eae1024026879f13d614dc03388ff10ea00744e5869d19ee2a7419981450bc6191459f8b110c760bac10780c1056a1814306861504d225f423586cf0d9a0b9c2988a7d0e060eb200ec53700ce23fc359801c87ff0f6c32f43ed80c20ffa1edc9a106a20a9603388ff0a6e0ec44e484e901ba0efc32586490cde19a46e38935139639042f6894d137e0d046a882a512350efe274846104061f5c29f851107de21545a889ad08de12d425343898cda0e221d8c6d700450d4644f806704d601ec4e5434b92360d044a640c185260d2c1b5838b0529025602c8e4480cf271c0338875129a025400189cb1342008444f83b11392357c4db89f707d9019e4a6800313962684010889f1abe26dc43a80950762272469d88c10d0e262c4b5887301ba030418f836311c20efc23880671a4a0d4428882cb0da90efe4708875129a025400189cb1342008444f83b11392357c4db8d3b118226b425a86630b663824069c5f51819019e0e984eb08e22d7c69282030f761ed428c87890e6e20a40fa806702a62a3c1dd40c181fe0c7406980c087630d9c6c0862f018203fc06943a18742253204ac94d0006272c4e383db123624d41c189a10042227c6af89b7012a0efc4e48df70802106c4df858b0c120ec470482871181106e4e3894d0006272c010889f1abe26dc4e486d70cf6106c1fd84711bee16cc1e984830f6e1ed44f587d90b0e083c1d88ae11181106e26d84eb186623021dfc9a1138e253400189cb0042227c6af89b707da26844a6841b11820efc4fb441b812a24d4337894d138e000c4e58021113e357c4db8693105a1f742748ae0812b271c4a680031396008444f8d5f136e0f6c48d893507060c2c4c5896b10e6178c20089c90cde13a434a88230eea0d3c2fa85ed137e02540e9815b02aa23c45744401938e253400189cb0042227c6af89b707b6246c49a83830dae19ec54e86ab09b60dc41b988e11182074c684402b805602f21ffca4f137d0ff62e189be87f72cac4d641c5838a2f821fcc4eb15050fde07b8b9c87b7271c4d083db136e0fe459483f687f3) (ReplayFast.packedGroup 6 0x13e41cb88c7041e34ec0a3866f1275029e05384b6872f13e41cb88c689f30bd42dd85f1181a1bf420a84f7045113be00189a314a60aa2105c7dd0a8904be55c820b025e000c11985c309c7008c47642a9882a1982097c2a9129d01f603e812e89b301f427c44d780fa278a156c07d0559076e03e81da83bb01f40ee44d380fa3522042c07d0109134603e8cb6899f01f465d44c780fa2902208c07d0821130603e86e6897b01f43c944bb80fa1eb2227c07d0e31113603e8716881f01f4389440d80fa1e9a205c07d0de50e5603e88f0855f01f45b042a980062ae210dc48f04a62c946e2420b9572000c33f867d0caa253c5ed85c31639012e00a8017001a012a0d0c0fd0436068407c810104161ff210dc0fd034203f4010810101f22024105c36f17bd06864428021119d049e1198a5a822b1874177864280fb01f44c7408384662a5a03ec07d13260aa44bd807d13260abc1ca889280fb01f44a040818796198203ec07d131e000c4cb86d702622cac449407d92fe082c03e8083130e158409387f90f5602044bd40838106170c4c74083931e37dc10d4081889e11346a7407d92f616cc4c7820b034223cc207840d0816020c040807d0b6a31f41198df70c5e265c49486750229082e4c7820b132e12e636b8428823316ec08c439d8cde0e72171c5b905c50aa615483fc896f14dc37044b38a6e12e2258c5370a1112ae29b850688d714dc23544a58a6e14d2251c5370a6500662ad8018893f156400c449b8aae0062244c55d003107b60f6801883cb079400c446989f60062232c4b300311156234801888a314b400c444b8a4e006221bc529003110962808018884313fc00c41e983d2006220fc5030031105625b801887e31b6400c43cb896200621e4c6dd00310ec636d8018804737dc32f86dd00450abe010894083430abc0d08986855f0abc449834712810abe4c789410006265c6af8a4f1aa20ec41578992872b0abc33141a1834225ea157c44f089a112c25a84b712f625fc00c84e908e21f02154c451089a112c2d985c3130e17b42b08b8c8437265c105c00312810686228844d089615842db83d31a99049e22684510b3501e60b38cf280470abc0018023140100664dc80190342226a00cc079117a049c72488fb0552082c03c88bd024e086c1ca83c90f52006473c822d00b201d401d8269049e001c0478821087611aa1e4c079117a049c011821b072a0ea40e5805b02fa00640c4833505b90e5607a83948437082c03c88bd024e024c08d81890436006473c83958782008a10dc21f00d2008a105c079117a049c72488fb05fe2524011834116ea245a0bcc2ff05fa023a03cc1271372082c011807904362dd417f805b04e2170c0bc421b9372049c1178179936a05e44ce40799372245c03c821b11f505e603c88fb01de05e427b85ed07a616ec245869705a31edc32389eb06c104be2b085b903f62fbc2cd87a705a204ba150c3d3091219341b0428d822e2afa12bcb190575049e09388fb00f226e212ac9f913d213dc6cf41279372082c10d891702f223744b1886b072a26d409386b31aa236f425a813503fa26a2093c21b122e082c1ca89b5137a04e4093899c827312d41f88b1e824f26f41ca89b502f223742fa820b0436245c095898312c621ac4d48dc508e2049c349882310522c0c4f987b5091e16e41f4827903f6125408581a7157e24c41828a0b0ad22be4150842f0271049e6e289a902f219bc4988abf01ca042c12083c307c61004212825704aa25541468126878716e41f48e5a872b05e446e85f50416086c48b8215072a26f44ce81470cde24c41d18abf05c20f0c08583c513510e5646e821502f219a40a3899c8417226c105899c83fb0fa42dc85f50cd22bdc30d8ca7104632f417782f713e6218422e81fc863715c418d43039b62293a114c3cb088d01e60d0889b00f2267420a83c900160c0c4da8229087d0c0e0bc81a1113617b41e985bb072a20a43da87e9167e15fc107864d0646037407e8303091110560d0889b0792004c75f8323133a05e407e88bd09ee002c20a8571182110564ce8179136a17b41e5cca113cd0e560bc83950d310f260d0889b0792188a13fc08d033a170c02c8b3d1b8a056413f83ee879305e41078233136a17b44ce8b3f07a6051c3f687e90c921bfc4148483072b2924181420b804225220d0c9490256000c03d89bc82f305e44dc894900061bf45274179936a068446e85f11372252400186fd137a26ec0bc88fb133a008444d8b2b135211c4214843708ca14441ca87e4834326e44a480030dfa26ec55c89bd02f223ec1498371066636ec35581a1130105e60bc89b8840306240f1c11b011d05e64dd899d02f225b401486fc82f326744dd8949005200840f189bd11360f240bc88bd01de293c6fb8b2b085226d42d989a90ac20fa459a82011a1a1ec20bcc8dd06ea05e4199820b0d550f264ce89490042226c52789b5165610a44d483410f2a11c448b80e90fc90f161f48b911986279a1d0cb0313e63232003c007192d00e60038038871f001c1c74351800e328a1a5c00707890c6e00383ca85cf001c20f42df800e1082161c00707910a9600384148397001c3814099800e16aa048c0070a81023e0038098810f0f8c200859080970a943fe4049800e31a2023c80100060b0a022c3670395)))) (q (q (q (ReplayFast.packedGroup 6 0x16400d80b70a2200e407984b502c20e04057811f14ea000c4d189cf157e072c28e8c311186074c51287d713d21f845fe80a9934613ac43b896f120203bc59c8b5d01de0c1427587650efe1cdc56a818103ea055c1a68297015104ce01c80f3096a0584057811f14ea11bc32b847d162601241278bfd0312268c4808709118503ce01c8b1304a603cc05b81330072194c08f845703ce03740d78161015e14440da8b4108f6129458f846f1346349446141b5871a00e2099c0b70072047c0a7805b1626093c099825282c302dc01c811f08ca2c4c127825301a604ce04781bd01e70ee45e040d380b607b40a740b7964200e2057c039015e00e408f8a75016e1ff402c814f1642070c0d7824f04a6023c1dc80f31a5a19844a740b780722c94129847d07722d04057c4b5129d022e3298465023e11f405780db19da06d426a8397157e05b2039c8a902c23aa201cc08b03e200e400583e4807307c429480b710320ad401c826d00e60ff44d740738a5202dc40c82b503e200e41a5803704da01cc04589ab128e0efc19188f90a6214b205bc1f1016e0d2c01b80390a520ad4129824f00e6022c11182931356251c1df83230a6623e445d8531000e10540a840b783e2022c00483e480e707c4045852911b602dc146881901a62dd472e82ff026610642208073040e27fc12e822b06f637dc4d74207883211040398256816f236c0f88529056a00e41a580b704d20b740bc81cb1b3502de46d8529056a07c401982fd011602dc45d800704020bfc05e843b07bd02de04589ab11b614a412985b50ac209040f883cd02e202dc103836b136217b42bf87e50fd227cc4148dd70d3218544d784f107622f42103c68707460d6c1ae82070a4502de0f88033011626ac29485350832110458c82bb04be02da14cc5b50ac217b433782988a6b022c1ef81f18a5207c45ba4531895a29c43ca41f1844626bc1fe808b135614a44a3805b0a62236c2f885331176079c29a87ef0fd21d944148807095a10540f88cf702a223e44d880dd1b321a9a29ac9e7133514ce4d588db0be238442d989470a5a30344cd453180b602244d789ab0a52251c0be8533045a01b401d80ff1cd223e44cd8531117514ce4d789ab0a52251c3f1881904ba034c45d899b0a622a5c47c45318e4a14b2069c0d30a5114b620a83eb87621982111c529011626ac05bc9af1bee26c44cd83e7082a0ec4332408b8a52022c125822316ea02dc2e189ae811714b44978529128e022c3f189af149e13e44cd86d713620f6c41687dd019222ec069ce690781022e0458b750a51022e5fe80091b8a123c2968529011602244cd80d31176001c734806b07d626bc52785c30dae2ebc1bc40d38a52251c4d78a4f0b8613e436b8095175e26c417588db0b72034a296c529051a0e8c3d487e309222dd44cd89af149e170c27c86d7012a2ebc4d882eb11b614ae2dc84610bea13a45a14529928e000c4d94527962611f412780ae85fb0bf4761452382be1b545c486831631148668982588a3f0c143b0450f8f620962260c99f117226942f68aae8927132c251447989ee080a0e2c901138226bc4d188e3118603bc0e243a7938624cc04b88de871707b40f2808e839f000c34e40f58d0e0da407a8cdb01320e941d381e7039d043e23c810f0925031615980c483c3078449142cb86ce248a15cc4150cc906c64e881b10df9099e260870484cb0bc46b541b1808624142308be7134e0764535834911ce111c39288c706ea0e2c26d81b1037626ca0d8cbe703b2010c1a48ac1120a008c4d38a6b11ce1a7423085bb0d4a1a840d841bb88e20fa461641b189b60f4c223857b173606c4026826704ca21a415c846f0596196a0d8c50f094a06ec0d8814e8a1f010c4828bc116e114365308b0d17be1f12021c04309df2294114c9530042269a0f8c0fd09dd010e02189ce814f15fc07680e103b5010e4d38043138a07c405388e71c920dc446389d109ee0f9c2f68228814f254c02189c5134e0f4c0538b2b0cc210a44d984150b6a15841f485f1177d08a620a82288087020c119850d0086158c3e2450d8b86273a057c11701ea3aa4057808e8a030fa4411882916061e743da8b911aca2e8c0858d8e89f310546a8447f88a6045c23f43559346293c1aa44ef83d20542208c4210d510d564a289a30006269c280899f082224b44d18003134e0d5446c8661082a12b4230880f100a20343c889f90fba025c4d28ab909de0ccc3558db709b6184429f85d31a5113be1aa88d9134e0bd427c817103a60df41dd8d57157225d2208c35511b217c4208836706ca269445c850b112e141c277450b8006269c09889a28a1312b467183ba8823000c4d389a30262104227dc15702b6135a1aac9a309f6178c1aa89a70a0a269452780aa8a0f11845bf450586e228ea27dc4fb0d3e269227dc94509f63354496866f0d2620b43ee89a3192622e4064850389de1406098889689ff251427dc003134d10466a58896854f0f8c11983ff162a25720dbc179074e1b540db82a686af10543328a5306ab000c4a2418787963712062ce6709f502ee20884d70ad6031205ac357050620741aa808f017602d40c3803b08820b0227dc2b3032606640b28e7c89f30dcc45c404b88d21084025439789aa1292053c9c5072e029c46384f9134d0e5e4e286fd134e) (ReplayFast.packedGroup 6 0xbc4e08067129e000c4e7824b00d22f3c16b84190bae0f8463c402f803e238c4a789a30006273c5ba805b0af600ba037ca971001019e4a78003139e0a3475180e480a7104c22c823c8017253c00189cf00162dd2017c9c1077e17c46c381b28017007c24680011b8a0164471894f0016094c2478269138202c4017841713460f7c5fe803b00520374078402f93460024044894f0006273c005825301ca05bc00f848d0002371422c800d11c6123c4e0805904d202e421585b3005e2ff40148215038a10946e5402f8002238c2f8894f05ea29ac1f38c0d03462732005c01f091a253c1f4802f134612cc00581bf03ce230c2758bfd0fce00a43eb89e904b1002e02c800b129e007c0a8814f01fe30540858029118614845c8402f83da00042dc801f07d20164471894f0006273c09580530292042c4d18b910f7e1f0c3d589e914de1d5c3ac81fb17fa00a423885b907d2006c43b896f0f2a270401788c302f60f342418bff08062bbc22e8707097a1ba426183070ad21d02017c47101de2e8c24384f7079a273401d83f1035a02cc037802f12e1014e2dc801f07d2026c00d800b129e000c4e7887712de037407f8c151346230c029813f157e0cec19e851d06ee0e04120806708e2121468a87b10eea27cc1d0859f0b42069c2b4808b0c3a0844205406789b613dc4e6867b07e21ab2029c47103da0fa4069810b17221efc4f48d971746270426d84f7139a0fc424d8a9d08963692000c05300e620040338059045a0bf400388c3037e253c00f8bfd005200044d182db04b101ce00f848d129e000c4e7806716ea07b408b809f000e230c02d81bf134612cc23884eb029a0374130406780a6253c00189cf003e1234033811716ea016c0a4814f01ee12cc0004053929e000c4e782b500a5019e4008059129e000c4e78b75159a090412980671cee2f92033c01f07d212344a78003139e2dd45d785b300b200a400089a30966053c0a8810b182a0e8428788c280a7004c1258acd16e900be2258469093d000600081ed03ca023c17e822d049e05f4001802f131a072c40c87c480030004001802f029e10545ba89ce805f045c08d808f02fa0bf411688010a5a1f12000c02900a61054000825310322b32000c415134602240be801f0002019c4e08801022e20640a4824101ba04ea000c415003e0fa400189cf134621dc044817d05fe026c149812b065215ec11782690b720904017810b02922afc61880dd0a3a230c0398d151746069c3d887bb13e61d942cf85a115aa15a430e844d08161c8c3a2811300020872039c003139e136c27b89cd039e18241f886a8805f0bfc1178269048216e400f83e908e221dc4b7808902fa2e440e883a10f8e1f0c30b87990f621d642cf864f0ad200bc0a48abf1862037428e88c3090e2e8c21783d509ca0abc27d80cc805f02240be82ff022e04fc400806d005e02f41e68dd080a702240be82ff0136007c09580d302a2042c08b80dd00e608bc23f826904e209042d985c312de268c4008c1508e2074400d806d11860fa430b80bd0742116c3cc87b1080e2e8c217805309ca099a039c0d3022e02240be82ff00e6094c16e826f05be0a9417383fd12e101ce0698117011205f40398067100101ce001807312561982039c01f02a2000c06e82ff00e6294c3304073987e04ec1078a0680cf0efc5d74029803e00a403988fd11ee02dc0f6805b00062414480841519ee05440338902816f2dd401c40a9897a3132039c02909f22402014c0730216212c47788f7120200a448280a911fa02dc0e5809b01c102de05488f7120200a4482843111fa007c05b88f6815303b402c88f7120200a4482801f00e6042c5808a4f1aa211fc12083350dae050409f89030152118427483c31152140450740ed91ee2404014890500e6045c3fb8b7500b603b42e18aaa81db01cc48088f7005224145ba809b0216212c47788fd01c3118400f847107a60a041e2856116f617942f78265199502a603988f7022e1ea43fb805901520504003824f120200a45808661120a23f436b83e7120502a647b801f091a01640a880a90966016400f8b01069223f424880b787a616dc1f384610ac20fa44818d4d0c2a311a057c5f1078902a647b80730236042c120824f04a6023c00f83e917221f0c3ab8759166e23f4418817a80e70cec19e825304960e0442588ef003e00e455f81cb11d6026c03981d311ee11c427580af0c9e191c2b380a909061ec43dd87b50eea1e443ec808b069a0eec270854902aa0b145ee40a991de212c32385690ace02a4481856111fa157c1e6814511920f3c2b381d3016e1e3c3be83bb01160bb40ad8155098d02de27584710dfe1f7424284e101da038415740a989d611c40e983db015221545b5882d004a038428987dd18ca135a057c33d049600e40e5807311ee13ac00f8471157e23ac129884b11de04ac194890107d202bc481866f07b602a4509885516d6208c012830d16062e44187851906a502be36b8a4f08c206ec47e40a999320f6a045c64f0c8e0d3a01cc0031209007e01c811f06fe04cc01c80f3096a058405b8381015e047c2578511035e2c94293824f0116037407b80031346273c4618901157e074c275851d144a1f843eb87650e6e27a456a8181003e02a20d7c039023e03cc25a8a75100200e408f8133095e)) (q (ReplayFast.packedGroup 6 0xa5e5ef803081830304018428f99e600c20fcc1f9006105f60be803081430284018416b852605aa142c33f006107ae0f5803081bf037c018428387e600c213ac2cd006109be6a3803084db0acc01842698e9e00c2133c2dd006109865d7803084bf1a7c018425d8526381a12bc29319b1093e3908030847f0af4018407180e200c2036c06d006108f6149861284771814018407580ea00c211cc285006108de1ba8030845f0a4c180422d85260a3a115c2c10061089e149837c844b0ac4018422386c600c210fc22d0061087610f8030843708940184211846e00c2103c23b0061081617f803083ff08ac01841f786d200c20fac36f006107c6236801883db0ba41fd41e583a21472071c0e30ded074666a8030823f047c01841cf850600c20e5c01f121105a61b885050d5a11a40b441c586aa23da0e1c385006101161b380451b6e1aac5da872d18e906d61f48c470da218542888d2b0c9a1e8a0d7c371006106965f484d6834722840cac1131119060e527889c830308e40184177955200c20b7c4610bda2dfa0adc645059218ea0aac0391201053e4e2814d8006252a0a2c469084225c209dc227006104ce00b800d002a0f1a093c0211139047e0978a5c823708bc0184113800601ec452410d8146223205cc2a505ce12aa045c567032901ce28b8a2313e6186c2b08afb05e631040458073034a19d425d8783073500e605c803881e3086c129810c819b0f4c33485ed1c521a443268ad2817323dc098888701720ec423086d7120623b41f384e911fa03c4066803105ea17d45a186990b7220ac3cf808d0c823714079c61501a503c605c86d712060ec4098888707ce23f423880f0819b02e436b8903076204c444383e711fa0334078c08d11f1033606683cf079a02e436b890307620f9c47e84e908c223b4477884b01e216e41f487c10a32144c04281f881e302e436b890307620f9c0b988fc819b02e436b8903076204c444383e711fa13a423084830f6e1d5c3cf808d0b8608bc47c8dc50516034c213843f0c2a178c04a82eb0c8102e621480cd149e02e2066c131110e23b4066841511f211840788a4f11ee018c47e40f191ee240c1f38a4f11f903b61f48b0313e62ddc13c40e188b6127a017c6d3005e1b3a069c3e308020fba066c4b511ee008444340bf88e20f4c24182d11c5100e601c88ec817302e448180bf19ee241205fc00311d902e647688fd0006241433083b107ce23da05bc7dd037e2912059c5e30be2312401840b1874a0d6a04fc90d031d0266501840e80c70fa42da856107a6018c0dd408b8a2a34da039c2d3030501be23984e50905019e1fe802280a7006c48e40318062014c4674031910a238c01885c311be05dc47380670762022c706403191c601bc47280730062022e1f388d880e72394471803100e6234442388df011a236c0458127119e236423085b909d211c41f482430f8207cc1e683cf0a321654042c5e30109022e47288c900e6238c04688db00622344423866311b213a423883e9119e0d240f984610b721f04288851904860f341ea83cf010a178c2f383950b1a10342af8655061209946958a1319961854337809b0daa026428e40858d322d0c41182f913e60bc40fd84c680e7238c039808511be022c14088cb09922322045c28107c6049c18f827f087d021647188d907fa00c403983e711c900c647184150cca0ec4018407391c60ff4037cdf70061019e52788d911be019c1fe8df70cca23941f3841480cf293c46f85b70ac223640fb8b2b0cc2236c20a83e707d211c423088e5185a018e46b8c2680a7238c001813111cd00c60bb88e6805f1a1425140298772129a00dc0011142004e4a7800b8042268a004c8a10d762402000c00111c6253c00189cf003e002c1078009051a0394662824104a627042f8833680130004471894f0a3a002c00189cf003e2dd402d801b0026045c40c833b1862094c1c088c300122704119802906ee00bc0f6814913460374045809f139900be46182f503a60eec3c489e904b2268a004c013022e30c44618819048202fc00488e3041e0bd443b896f0af617c42da823f1cee05240df81ed07761e1c3c4878f13e607fc3a88a6f0fba375c151831309c2185c03184d68037253c00189cf16ea016c00088e30a3a002c10782f5003e12344b78e4d198a00a44e085f1005e200400d8031006a019c0a4810b00a6124403789a3038a11c459f83d302e23a443f287ef0fda0de458187550dfe1a3c578829f0546120c25f827b086a1362037c4910702253c00189cf16ea026c43b85f105ea16ec256880f100a1e443aa8a6f07760c4c14f82a303a6072413a808480cf253c00189cf16ea0bd40df81ed00ce12441c0850880cf14c40f6402f91c633144e0801f14ea042c01780538be20f144d1402f929e000c4e787a9040a092c662802916ea007c24684490c2a1b14364841b0d96238c4e085f1129e147417a85bb00a627340178a6b134500be0f6802e80a719bc573402f841e071420f849f0d5211546ff400b8002253c00189cf003e12340058e5d00ce00bc12988191b8a014c400402f91c6253c033851d1346000c4e78b7500b60bd400f802f138201cc400806f022e00a419d8c310702230c1bb80ef0116273404f81d314be096204fc67b07e21ab435584691b49022e2388b4a80e7) (ReplayFast.packedGroup 6 0x10416a80a30071010621481250276010c30d81350b6a158409284ff000604ac33886750ce61474051803905aa02cc0b480c109b6060410c821300821fcc4f989e914de200c083857f15c618f41ec8467097a1d6c17d807f0349010609a8043000613fc092812b0cea147405180390ce219cc16a80b302d2030426d8649165614a42da861b0556158402081810426086428b8d1107b2135c5f487b11606043c03941818c3616d42b08c2f03de1f943f687e913e6288c3ee880700820aac1638ae317ba119c22f851b09a6067c2a141698c360854266412b800604ac0b4810d007105a62b0800305aa05a441a883713d229bc3ca818108e2096439f8063060a08dc28e82950166136c61783170909060616a8b2b128d05a630d86bd197e000c16a8169016614741c881ca82d3279c3f488070521049627f813502d20f9c09241698086000c4a88043026a314441485ed082a04d427f87e913ce111a0b0c1e900c504d61a482b481df03bc4f4847904b226c2021c135008628bc482415180ea00ea09ac9cf12a6269c01088a502a2274409a83491aa20f9c4e241518d1e24840a889c5003606c43308229069222920a8c9210086241400d814b8b86008a078c48f1b8a123400f80f0826b04d427789cf02770f241544135939e27444908229114a10540b084f9138a04d409d80dd02960e7c49d866f1c76010c482887f0432084c18b814e82970e2c0a8814b00b6078a0a7c3e90ac216d42f689df0cde0a6441183d113e6282c0fd84d0827713e44e285ed124213e44e281350ac216d40b08b63134d04d620a8446823f042c36040ff81fe36ba031c063118503b61d881870269035e27480d388c2034a042c2e90715018e04288bf115e000c46380d700c60ff46fb88b907ce2312031c085117e22bc06b8003118e04c444188b908c20f9c46286d71656018c45d40d7915e000c46381310a5a220a042c5c31162210c4578003118e04c4441808d09f222ec6fb8dc51172231423084e908e2034c06b83e90b72090c0f987c1079a0f3c28c808503f1035e4578003118e170c09888831bee13e40468dc5118a118445c84e901a6005401c828101ad034e17a85f50d322d0c41585b90f3e38b406940d7868222aa03dc13b0385012e19180fd044d00c645180211349005e5fc87ed0f421f9458183d307d230fc2388279082a100c29c8244801b005c006401580f60d5414280310342035c086801500f60d5406b8031021a012c08f894b050a068468b88ae81af000c03d8355050a068406b80ed01fe03dc330813f029e202c0e08a75123d053e0d782a3050a03dc07f8031035e05dc6dd833305ce12c2076c0d700f60d5401081d911460a940d78dbb0cf60ccc11d8cb90996111436682e91a01035e03d8355050a068403d8355006213a406b828501ba11e43eb8ae081af01ec1aa803109d2008414280dd110603fc07b8b2b0fa222ec10d8471032a035c5a8407b806203b403d81d9029e05a402581ea829f03b403d81d9021901ee03d80ed81da0a1406e8031025603f407f80f703fe074412f851d021a000c02181811226247c0a788aa83032dd410280691016204c1e38049163e199c6fd40ed83ca060c08682b100f6060c08682b10dae0604142803101fa03dc076881304360a5c45c89a509e2074c19487e70fae27e4260857101d103b614280f701fa060c08682b10dae060401881c109d20f6c41687dd01da2b843e840ed850a03dc0c1810d05621b5c0c081c101fa00c41ed8197105a1f742748329052e0844076857115c222fa108c3e70061070614280fd01ba00c446284eb03a607043f38a331665070614280f710160a5c1d78329138615c4076418183060a1407f818102190656111831e8307060c095813102d1060e01082b2824f049c4cf418180f60762076c2230a3a07d40d7803101da22fc4e1814f89d6074c5348a8c81db06bc074c5c304fe2572025c1af03ea005614e8950801b005400680468063012c1d8866101d2043402583b106aa00c40fa82230a3a06bc4a8866f0796053c2f68a4f129503a602583b106aa0aa401881f5035e008407688a31106199c27b83eb07962264238819501d222740c08db9064503a61f4847107a6158424187b1160627cc0748a0b17222cdc198888881db0ec41aa80211146220c27b86610cbe0f2c2d98899032a060c238856107a603b45e4419586aa0084451832b017e049a02fc55f06c100c602583b10cc2197c14b8355079610542d9831f041e060410881270062017c40488a315760c8406e81c080bf00844a389510ffa17b459f8abb0fda22bc37f805e8063012c1d88661082a0d54359869d032a008401841c19132220c23882b709ee191c2f68b4c824f049c4a5414f8042251c13188ae8097053c15d81c112a6043402589510cd2198464e83cb115e251c15e8354829f0aec527814e857b17b413142b787a60ada0e0c661082a0762025c1af0732012c33e823b03810aee0f282b1050a03741e480a3021a254464e88af02d22a3427b88290f6a1fa402f894707960a8415acd51029d0ace19482468563000c021416983b22512018c16900610abe17e8030836f06dc018429385260e9a062c0c500610a962828030816b02d401840f581ea00c2151c50d006101e603c8030853f0a4c705417982f200c20b9c1730061))) (q (q (ReplayFast.packedGroup 6 0xa340038d5116ea1ea4736813f0286012411a807700d60154002802703210156343816701b2212414440078d0e07dc07a826d01120124003820700ea03ec436818f0332023c0b3805500ee12aa00ec0c500660d1c18c80430d0e02d403480f504da007402c804880d303146a88dbd00f200bc05a834101ae247a019c079018a00cc034802f09d235446de80d280d300cc17a851d016a01e406283470632010c2bd887b12e6333c04689b1005e11846ea82810b720fa403487990f3a2c0c403808b04f22e0c08a86450a3217dc5ba809b098d01a61408461011a26c46b2828b009a0f345558e6b0782202c04a817b16020b641174033818a02d41a3831900860d04019891f050201a402c8e6b0782202a019c51d068205c403c80c5068e0c64021802f07b6208c5818033006f0f6c41687dd10521ed4411807f0eea13a4337830508c21f9c29f846317d207241da834f069a13140ae872f0e5611343e6827d0a4a038c42a4033909e04e4740401d823602340b983e3003a10fc019803701d2027a03cc0c5068e0c6403c40c5868e044a05ec461068e0c6402186d70cf6136c54e85e3171e200c4078b030f2209e40da853b156d02d61a383190536010a058c44b008502ae1f88042814b00bc4d1405183ee018a01dc36500c500be00180b100a2005447b8003008600bc098811b0b86225c527808d11ea266c0528063007601644ae85711026399c1e08a9880b3170c08d819d00b2098415782008077293c36b808d023604141f1803b087e094407480fb00ea027e0c48007013d0296230811b16fe03242f187d902b207e43ce82be80a3000c017805111ea293a028c5f5053e000c021802f0262225c6a88dbd08c2014440286450c8216e40794051805e000c0218131112e35442fa8dbd011a266c4fc89df0d2614740288913091e039455f85b907d209040858e5a80a300bc00180430262225c2fa846116fe018c05280fd13ed00be0018043133e00bc4d1829f015623dc0e288f50dae0ec42568461100a35c44fc866f00a21302055c99f015600bc2988003134602c628180428157268c0018043097200bc4cf89a30006010c4d280ab042a04c41fe889706ae17c425685bb16162012055c9a3005e267c2f88003008623dc0e283b10262225c6a584ad02de201403189f9149102260e780b080d308741258069037205e201dc25316ea2064044805b04ce05f4409402f933e16ec4d1850b112e267c0018043005e185401d89a511ea19ec06f80630156178c35484db0a5a268c23081d308522cac2b0899b0a920fa469887d4815718544d1899f015611842148b2b0ac22e341f4899a8157000c03cc52d008500ee01786151346000c021850b112e1a3c09a852c805f268c2858897005e0aa401789a30006010c2858897133e118401d89a50cf6311c06f86cd00c614440de81d3085205e4595899b0926355c1f483330d521f541c9822513e601345038b368077268c01780150072000c021850b112e267c431803b17a210a400f851d053219bc18283d71c76084c0a7403b9346005454c8038805f00bc4d180150072000c021850b112e267c47a83b10156054401d8a9907462dd41d5851d00b605f4182839d02de054c0318e6703ce01c405e8191087a11aa01dc8971346000c02188f50762118403c8913003e1ea40b7849100c615841f48e67184e0f041e6881300b201d410f803a80f3268c00a8341007100be4d1850b112e267c0018043021e2694055802f076204ec2dd8461026a01e433383b3168901e60018043021e26941c0815108c21b5428880b5021e269427684df05a60e04001804312b6218c03c851d0cde0e1c1c183bd098e244c30b8490816b1a645a1882d076e082a03cc4db09e2018c03c80f504da07dc1478e6710260d6c0628163030a02d20a8c46105d635c4333866f036e147209dc9a30006010c01783b10a16225c4cf810f0c2a04d2017c50b112e268c4cf810f134a02ac1c080030086256c431802e826b267c2dd89a50156118431d8cbd100a191c3378a6f13f21474584857f098203d4136820f079a204c733805902a100be2dd852d08522cac2308561133609941f48c2703e62e341e886150c2e1b3c01784bb0cce066c1de844e821f0e044d18003008619ec36b8c470da2037c30a851100c6043c0e9865f165616cc4cd8d570faa27cc56f8428821f04ec4d1407f8cde0c1462d407b99d61a4a01ec4370085009e21184aa800b039412b8844800309bc4e6813503ea088c031851d13462a3413789cd026a088c28e8001123a0c2c4a7838310521ed40fa8063021e0c444b78877000a270401389a309ee0f347574027850a268c188896f10ee09bc4e6810f026a07d4031894f04461474000891d07060c2c00289c10cde01fc02180dd1cee15c403d8c7b0aaa26ba002c66f0bda0a6471d8729073a009c41181570eea00f4002413594c20a0c18f410f83fe3adc000891d02ee086c20989cd04ea018c0b4851d061619bc4a789a3026a283c4118775069a09cc08741698436065209ac00300860e041c1851d04461a1c134412b8332018a00cc0190912144426d8d14824b13f4031403180622542087c24d0419041e1c5846506a103062b085b7198d02ce1e2832f03650106296804080ef01dc72c407f8006253a039c3e9074101060218003024a) (ReplayFast.packedGroup 6 0x2564e08025012a1e3c3ee81270082074c4ec80a4812b049c4e0808105ea009402081d307760e0419d811717fa1ea43e4407f80d20cea012c025024d01ae219889c804b020403f8095062221bc05289c10082040c191806b0bea13a449982f5012e026448c866f06160e0c411882908c205d41ce87750f6a2d146b089ab098a0d345938ba30b7209dc13d8025079e02ea04cc23104421f22035c32317fa08843e481171032031c12d806b07ed02564e180e30641023602c86aa810300544e0407f81b2049a03bc6ab0d5a36dc11d812518e901b602880d306b901ae0a080e508ad017e2dd89c0805701b4221843d005608aa02ac0210149013601e80b480930444054400d801a2f6a01ac65500aa012409983ee805f02c4056401d8c2a186c01f8069013d0046214825309220314035842c801f009c007894b006a23b400e801100822cac1f382d512a10046008803513a50076008800f129600d4476894706862234017801d12a100be01a88ed0022003c4a58343005e2232008c00f129600d44768909002222340e5801d12a200be16a81d5008210a423083e903762a94060401d87ce0102008c00f12960f4c01a88ed01d600444a38dc5166a18c43db83fd04a627ac01183f500be2542008c03511da03ac007894b0022007416a84290cc2186c08983cb08c2077c08485e301f21aac16786b0803b03ac4a8866902310046007894b006a23b404083e712a20b543308429003a128419d800f129602041f3895100d20044491401d806a23b416a8ab9014202d4056806900fe125c20c842312461aa435581010a3e03e2008c00f129600d44768ab905aa008c040866108522ab428f801100f201fc047801d14ea00bc03b8499064a196c35486ab07da03e420c8100805f02d42578ced02be125c01782c2803b004403c807f011e048c19a849d0942099c32d80ad0aee1ff2008c33b09420282007c03511da003c0a58950801f0254046800f0b862bdc2f185950b1e157c1e6804d006a23b400e888d01d600442e18099128e0f2c331409987d229946be8358812b0234026803511da007444680eb001e00442e18823105227cc3da8663079628140878946811b0c0c026c03511da007444680eb001e00442e18857009a254427485b908c2080c1c4879b0fae20141358ca50fce14fc0e38137081235941e685250b2a1f3c2f1815b089901362e1803509c500762e1803511da008c020808d128e11c400780110b86254427483e9003a178c2ca83cd16ae298a00ec01d12a1003e08d820f0022170c01a88ed127a215c01189510bea0074446800f0196160433181fd185500760088041011a13a42308d3d128e20b405b8500801f170c01a88ed004625440758a4f1b6213a400740118b8600d4476802312a211d41f1801d111a01046a8808d09d211846de894707de11c430a8011010e10fc1e6809509060bac45987b6802325442748857041e046c0088d3d105620b43cf87dd0c82291429f82ef05ee14640ee401d81e2007201ac10d009a00d404c809d007610a408e801c813b02740268099006a04340e68951085208cc3518158813b0264026842901da111a04cc04d0852252c01a810d002a24f442b809918da078401d89510cde05ac41487b50fd20f4c1b081210c9a0ab204cc94b006a043404c8d17059636c44a884f7019900d60268321048e0c7c53680350ffa033c229409987a6345c52a83c912a1013604c809d0606027402680a2815b02d40f680a08147028c6ca8d50809b027404c85b9021a005449e88570b86293c119808117ce0c7c23089510bea13a40e68d3d16860784414882d05d60bbc17b866f0f3a1ed43ee8271197a1f9c0268617038e1024203840f099e12042cc8a03061a1cfa04ec099021a00544a585f107a6279c04e87ef0fda251c3b286ff015a02046cb848b16660f9c32884db12a2153c55c8afe815b043407380dd01020f9c4a88c6d064102066d88080813b17c44f387ed0f420f4c2dc83e90c6202bc09684048133043400e810d002a02b4089894b0b86293c11989f713ba037404c8461018a1a8c636859509d60fe41e6809c813300541e489510bea026457b41138be2279c3f287e913e6201c6548291185502b630d80150cc235444a585f113ce077c3f284610792254433481aa8133043400a80a310561e7c41487b51046288c4f9893d10ae293c6d886690c362fcc62081a90b8608cc09e85b905c6090431d859d015a0bbc50285690131043e1f483588177316c05d410582e2089a080c171096103f60b8816c80c7063c03140fb8326018a07cc23700c503d620f806280e301c403140f381f6018a077c10100c503a60c6806281cb079c03140e386e6018a06fc0f900c5036607e806281af059c03140d382c6018a064c16500c5031635984b680871b5402140b58d9a010a050c6d10085027e367804281371144021408b8762010a044c41b008501fe1d4804280f30eac02140778a5e010a03ac41d008501ae362804280d30e8c02140598dae010a02ac685008501263418042807f1a1c02140178b6e005a019c03f15f100be10280a0803b10cc00e4001802a0002013c0a5128900760eb894e800f301c0944005816a031403c800500c6074c046802f09d603bc3eb87e6800b01e406280b5068e0c6402180330d0e007417083a3157e)) (q (ReplayFast.packedGroup 6 0x364002402f80a60012014c4650009008e5fe800480430a1c01340159a320012009c485004d002e1dc800a801f13dc01340098052253a002c0030032001402a88a10116008a002c009000a00c2004c01900aa0022002c00b0032001417a852b004d002600788a0800b0014000c01500260002002c019000a002200fc00b084600ba00ec00b08e20fa42fa84f704aa01945a68d150f7e19ac33680491721002e010800b001f000c02c802280170084005800f0072016c00e801f006200b62fa8506803b00b4010400b8016008400e802d8852000c045401d8042010c00a83fd008e00b421480c50cc636f4006804b07de01140198089003a08f2016c021008600541fe8047001e000c013803105ea13a42fa84610d3220ac416879f0fba190429f800d009a1854288804500660c7c00e802d007600d413889e5045d010e01c80218016008200bc057002e1042010c9a3129e0084450805d003f013c023800d003e0144029824d17fa0d2a01ac0350085013603a804c80970034025404d84a2013202dc0150073003c002c0050071001e18d8006800b00140034057825e001a029c083000d01461538006809f0ffc003404d88ee001a025c159000d011e1f18006808b021c003403f93ee001a01bc36d000d00ce4ae8006805706b400340259b4a001a011ca4f000d007e2c88006803b0f7400340178c0e001a008c5c3000d00361198006801703c4003c0070007000c00c4007803200340058007002217c417a80270b763032006c0170016001c00c800d003a038c1908a6d004500760718019002203641938057004d005e00c8011000e009c010801707ce228a00bc027001a0064005800701b200443d98832801b001c00581550032009c5358010801700640038011002e002c029801500721c94013400b802e001c005805301f2005401c801d001a019c11d801e802f00641a28016801b03e455c800c803f2ae402c80ad0d5a2cac2498093037a0fec04f401d9572023200bc0010039003602c8db70d561ab411d81250019002e00c8017068e055400a800a802f009c01288a30002273401c80190682247c00f8973000e004414083d308c20fa400b81bb0516084c26e84e70f3227cc03e402993aa014a012c011000e0f9c013402381be0092000c0150002228200ec01906820552003c0290032009c01081a30082006c48e80070682055412483670055001e0148019004e00840d180410036247402389af068209240aa83670d1e008c43b82f5002217c40558ab900be02cc01987bf100a001c05a861500ea022431f838b028a0382003c9af004e144404d80b115e203f40858007071e03dc01f40078136006c003801d006d00fe32c80db071d00ce1e9847113d229bc59a806f065a029a003c01b013600dc03a8089000e08b4047805b029239dc18e8209041900a600c80270042068c01380470066119401e84a9091a007c02080190022273402281551c9a00fc01e846500520f4c2fd84a900820bd42dd804d00a2012a014c4a90cb200a41c7404d87020bd47268465009e13dc591882f10521e443da87e907760a840df80dd0099013e726846502c20364026c0ff020e368c400404b95ce191c59d403f807e012c68c4033809a00cc02089cc80670064008804f02aa01044d7891d006613dc05f40518c2a010a019c471008221dc00885fb02c2036402f83d30066018433c84db09e6014428e830b0cde0e0c1ce814700f6030c10b81da80a300ec19380fb01923932027c215008a022c15c83fd0682005c48a40478032009c01081a3008e0136020801a808f00040aa8041008b2c5c48e4037813e112417283ac805702ac55c803d08ca00ac02680a108420ba40bf89e503e100ce23885fb07a6062c06a402b81562ae401e804d09360214050402581de011a011c1550082273455c80ab01ea038c3564019801e253a008c14d1382009447e894b068e227400c804503a6008c4e184f10682246400f848d0fce37143ea87d7002227e42dc8051151624ca00ec075071500660a6802b004a270412e8023138617d401b8e47113a007c24680191b8a118400885b9171e2d14401866f00a224ca00cc14d006e0ca401288fd0046270c01589671296391c44e89c1003e058420a808b133e17d412e866508e210a42d983e9003a24cc14983050cde208c5a2807b1606116c2b484950f4600640d38032803b00740288803009d0146034807f0672042c1208072806f246401288fd0682252a015c94b004a23f400180450046270c43780a5005600dc499402b9296009400188fd068224641a3889d008a008c028803f049e01a4036806b012205e407280710256018c06b80c9095608fc0158239017101ae06880f30f91008e022806b1296000c55c802511fa0d1c44e89c100b20bd41a0802316560ff448c85b313560294238807708c20fa405e87c10a22028405a80ad070201e417486150ba6342404786430d521aac0df805b100603a408f814880d701ac4e08045133e01de4a5800300b2009447e8347113a2cac3ed89aa808b27044a5802511fa0d1c022406b81f2252c0018ab91382016403b406589ea01941e7842f08ba1ed421c404580822272012c94b012a01ac04a89190102270417a8003004a010404b8ab900b2029414383810706011428e409783a6270c2788a6906bd) (ReplayFast.packedGroup 3 0x2001400d4001801200040028003000e00c400a800b020a015c055800d003e0092006c005000200240038003002a00c400581050156005c02b800d0d5205140158315007d002e00480110002001400380030062247401b803f139a0374007802710521ed4005801d135e00a401e84a708de004a008c96f000b0014003c00900460064017800d0022001a00cc01b0032000417a8031123a00b428e8383004100b60008019001200c401b802d139900c6018800880030004004c039001100c6018803e800f001c0194027801e2c8a00ec01d004d001602080048063))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h56 h58 h59 h60 h64 h84 h89 h92 h96 h100 h106 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),(R u36 Z1834 36),Z2784⟩,⟨⟨(R u7 Z315 7),Z3938,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),Z2126,(R u121 Z3138 121)⟩,⟨⟨Z483,(R Z4031 u60 60),Z483,Z483⟩,(R (R Z1232 u96 96) u120 120),Z2370,Z3339⟩,⟨⟨(R Z678 u30 30),Z4117,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1553,(R Z2563 u58 58),Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z892 84),(R u101 Z1899 101),Z2817⟩,⟨⟨(R u7 Z338 7),(R Z3957 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1100 u30 30),Z2203,Z3198⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2404,Z3425⟩,⟨⟨(R u7 Z719 7),(R Z4135 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1591,(R Z2619 u59 59),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,(R u101 Z1937 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z389 1),Z3975,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1128,(R u37 Z2281 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z579,(R Z4068 u96 96),Z579,Z579⟩,(R u28 Z1395 28),(R Z2457 u44 44),Z3483⟩,⟨⟨Z759,(R Z4155 u60 60),Z759,Z759⟩,(R u37 (R u1 Z1677 1) 37),(R u84 Z2682 84),Z3719⟩⟩,⟨⟨⟨Z261,Z3920,Z261,Z261⟩,(R u84 Z1006 84),(R u56 (R u36 Z2028 36) 56),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z447,Z4012,Z447,Z447⟩,(R u71 Z1169 71),Z2333,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z626,Z4088,Z626,Z626⟩,(R Z1499 u89 89),(R u57 Z2490 57),Z3568⟩,⟨Z785,(R (R Z1760 u100 100) u106 106),Z2748,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z853 65),(R (R u36 Z1844 36) u44 44),Z2797⟩,⟨⟨(R u71 Z320 71),Z3943,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,(R Z2142 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R Z492 u106 106),(R Z4035 u96 96),(R Z492 u106 106),(R Z492 u106 106)⟩,(R u57 Z1245 57),(R Z2377 u106 106),Z3353⟩,⟨⟨Z685,Z4121,Z685,Z685⟩,Z1557,Z2577,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,(R u37 Z1906 37),Z2850⟩,⟨⟨(R u7 Z342 7),Z3962,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1107,(R Z2219 u123 123),(R Z3205 u122 122)⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,Z1341,Z2414,Z3439⟩,⟨⟨(R u7 Z725 7),Z4140,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1597,(R Z2641 u123 123),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z938 u20 20),Z1958,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z404 1),Z3999,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u7 Z1139 7),Z2299,Z3252⟩,⟨⟨(R Z593 u92 92),(R Z4072 u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R Z2461 u44 44) u64 64),Z3496⟩,⟨⟨Z768,Z4160,Z768,Z768⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37),Z3733⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3924,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1017 84) u92 92),Z2052,(R u57 Z3106 57)⟩,⟨⟨Z455,Z4017,Z455,Z455⟩,(R u71 Z1175 71),Z2341,Z3319⟩,⟨⟨Z644,Z4092,Z644,Z644⟩,Z1534,(R u57 Z2503 57),Z3574⟩,⟨Z797,(R u36 Z1773 36),(R u56 Z2757 56),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,Z871,(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z328 71),Z3947,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1075 u69 69),(R Z2192 u44 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,Z1288,Z2382,Z3382⟩,⟨⟨Z700,(R Z4127 u60 60),Z700,Z700⟩,Z1566,(R Z2591 u122 122),Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z904 84),(R u37 Z1912 37),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z363 71),Z3966,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1120,Z2255,(R Z3210 u122 122)⟩,⟨⟨(R u28 Z552 28),Z4058,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1355,Z2424,Z3449⟩,⟨⟨(R u71 Z740 71),Z4145,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1604 u96 96),(R Z2646 u123 123),Z3707⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3906,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u84 Z950 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4003,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u101 Z2311 101),(R Z3260 u123 123)⟩,⟨⟨(R Z598 u92 92),(R Z4077 u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1475,Z2471,Z3528⟩,⟨⟨Z773,Z4167,Z773,Z773⟩,(R u36 Z1724 36),Z2722,Z3756⟩⟩,⟨⟨⟨Z287,Z3928,Z287,Z287⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2067 57),(R u57 Z3116 57)⟩,⟨⟨Z460,Z4021,Z460,Z460⟩,(R u56 Z1191 56),Z2345,Z3324⟩,⟨⟨Z652,(R Z4098 u60 60),Z652,Z652⟩,Z1544,(R u121 Z2523 121),Z3585⟩,⟨(R Z808 u96 96),Z1817,(R u56 Z2766 56),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,(R u101 Z1892 101),(R u56 Z2808 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3952,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,Z2197,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z523,Z4044,Z523,Z523⟩,(R u28 Z1302 28),Z2389,Z3390⟩,⟨⟨Z704,Z4131,Z704,Z704⟩,Z1572,Z2606,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1931,(R u56 Z2878 56)⟩,⟨⟨(R u71 Z368 71),(R Z3971 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1124,(R (R Z2270 u100 100) u106 106),Z3231⟩,⟨⟨(R Z568 u44 44),Z4063,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2437,Z3463⟩,⟨⟨(R u71 Z748 71),(R Z4150 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u28 Z1623 28),(R u56 (R u36 Z2653 36) 56),Z3713⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3910 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,Z969,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z431 65),(R Z4008 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1161 71),Z2325,Z3293⟩,⟨⟨Z606,Z4084,Z606,Z606⟩,(R Z1494 u89 89),Z2485,Z3543⟩,⟨Z777,Z1729,(R u101 Z2738 101),Z3760⟩⟩,⟨⟨⟨Z293,(R Z3934 u60 60),Z293,Z293⟩,Z1030,(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨⟨Z472,Z4026,Z472,Z472⟩,(R u56 Z1202 56),Z2353,Z3331⟩,⟨⟨Z663,Z4102,Z663,Z663⟩,(R Z1548 u96 96),Z2537,Z3593⟩,⟨(R u1 Z817 1),(R u36 Z1824 36),Z2770,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z843 65),(R (R u36 Z1839 36) u44 44),Z2786⟩,⟨⟨(R u7 Z316 7),Z3939,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R (R Z2138 u44 44) u58 58),(R u121 Z3142 121)⟩,⟨⟨(R Z488 u106 106),Z4032,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u57 Z1239 57),Z2371,Z3341⟩,⟨⟨Z679,Z4118,Z679,Z679⟩,Z1554,(R Z2565 u58 58),Z3612⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z894 84),(R u101 Z1901 101),Z2824⟩,⟨⟨(R u7 Z339 7),Z3958,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1102 u30 30),Z2205,Z3199⟩,⟨⟨Z535,(R Z4050 u96 96),Z535,Z535⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2406,Z3427⟩,⟨⟨(R u7 Z720 7),(R (R Z4137 u60 60) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1592,(R Z2620 u59 59),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z930,(R u101 Z1939 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z3977 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1129,(R u37 Z2284 37),Z3241⟩,⟨⟨Z581,(R Z4069 u96 96),Z581,Z581⟩,(R u28 Z1397 28),(R (R Z2458 u44 44) u64 64),Z3488⟩,⟨⟨Z761,Z4156,Z761,Z761⟩,(R u37 (R u1 Z1678 1) 37),(R u84 Z2688 84),Z3721⟩⟩,⟨⟨⟨Z264,(R Z3921 u106 106),Z264,Z264⟩,(R u84 Z1009 84),(R u36 Z2029 36),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z450,(R Z4014 u60 60),Z450,Z450⟩,(R u71 Z1171 71),Z2335,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z628,Z4089,Z628,Z628⟩,Z1531,(R u57 Z2493 57),Z3569⟩,⟨Z788,(R Z1761 u100 100),Z2753,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z856 65),(R u37 Z1873 37),Z2798⟩,⟨⟨(R u71 Z321 71),Z3944,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1067,(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z493,Z4036,Z493,Z493⟩,(R u57 Z1248 57),(R Z2378 u106 106),Z3372⟩,⟨⟨Z687,Z4122,Z687,Z687⟩,Z1560,Z2580,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z901 84),(R u37 Z1907 37),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3963,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1109,(R Z2220 u123 123),(R Z3206 u122 122)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R u28 Z1343 28),Z2415,Z3443⟩,⟨⟨Z728,Z4141,Z728,Z728⟩,Z1598,(R Z2642 u123 123),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z945 84),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z405 1),Z4000,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1143 7),(R u101 Z2304 101),Z3257⟩,⟨⟨(R Z595 u92 92),(R Z4073 u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1447,Z2462,Z3501⟩,⟨⟨Z770,Z4161,Z770,Z770⟩,(R u101 (R u65 Z1704 65) 101),(R u37 Z2712 37),Z3746⟩⟩,⟨⟨⟨Z284,Z3925,Z284,Z284⟩,(R (R u84 Z1018 84) u92 92),(R (R Z2058 u100 100) u120 120),(R u57 Z3110 57)⟩,⟨⟨Z456,Z4018,Z456,Z456⟩,Z1182,Z2342,Z3321⟩,⟨⟨(R Z647 u69 69),Z4093,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1535,Z2511,Z3575⟩,⟨Z799,Z1791,Z2762,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,(R u101 Z1889 101),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z330 71),Z3949,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,(R (R Z2193 u44 44) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z514,(R Z4041 u106 106),Z514,Z514⟩,(R u28 Z1290 28),Z2383,Z3384⟩,⟨⟨Z701,Z4128,Z701,Z701⟩,Z1568,(R Z2592 u122 122),Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z905 84),(R u37 Z1913 37),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z364 71),Z3967,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1121,Z2256,Z3211⟩,⟨⟨(R u28 Z558 28),Z4059,(R u28 Z558 28),(R u28 Z558 28)⟩,(R Z1367 u59 59),Z2430,Z3452⟩,⟨⟨(R u71 Z742 71),Z4146,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u28 Z1611 28),Z2647,Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3907,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z952 84),(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z422 65),Z4004,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1149 7),(R u101 Z2313 101),(R Z3262 u123 123)⟩,⟨⟨Z599,(R Z4078 u96 96),Z599,Z599⟩,Z1477,Z2482,Z3531⟩,⟨Z774,(R u36 Z1726 36),(R u101 Z2729 101),Z3757⟩⟩,⟨⟨⟨Z289,Z3929,Z289,Z289⟩,Z1023,(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨⟨Z461,Z4023,Z461,Z461⟩,Z1196,Z2346,Z3325⟩,⟨⟨Z653,Z4099,Z653,Z653⟩,Z1545,(R u121 Z2525 121),Z3586⟩,⟨(R Z809 u96 96),(R u36 Z1819 36),(R u56 Z2767 56),Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,(R Z885 u20 20),(R u101 Z1895 101),(R u56 Z2811 56)⟩,⟨⟨Z334,Z3953,Z334,Z334⟩,Z1088,Z2198,Z3186⟩,⟨⟨Z525,Z4045,Z525,Z525⟩,(R (R Z1313 u30 30) u58 58),Z2392,Z3410⟩,⟨⟨Z705,(R Z4132 u106 106),Z705,Z705⟩,Z1574,(R Z2615 u59 59),Z3653⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,Z909,(R u101 Z1932 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,(R (R Z2271 u100 100) u106 106),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2439,Z3469⟩,⟨⟨(R u71 Z749 71),Z4151,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1630 u30 30) u64 64),(R u56 (R u36 Z2659 36) 56),Z3715⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3914,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z999 84),Z2011,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R Z436 u89 89),Z4009,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u71 Z1163 71),Z2329,Z3296⟩,⟨⟨Z609,(R Z4085 u106 106),Z609,Z609⟩,(R Z1495 u89 89),Z2486,Z3546⟩,⟨Z778,Z1730,(R u101 Z2740 101),Z3761⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3935,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1032,(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R Z1203 u20 20),Z2358,Z3333⟩,⟨⟨Z665,(R Z4114 u106 106),Z665,Z665⟩,(R Z1549 u96 96),Z2541,Z3594⟩,⟨(R u1 Z828 1),(R u36 Z1825 36),Z2771,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z847 65),(R (R u36 Z1842 36) u44 44),Z2788⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨(R Z489 u106 106),Z4033,(R Z489 u106 106),(R Z489 u106 106)⟩,(R u57 Z1242 57),Z2375,Z3351⟩,⟨⟨Z680,Z4119,Z680,Z680⟩,Z1555,(R Z2566 u58 58),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,(R u101 (R Z1904 u69 69) 101),Z2843⟩,⟨⟨(R u7 Z340 7),Z3959,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1103,Z2207,Z3200⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,(R (R Z1339 u89 89) u122 122),Z2408,Z3430⟩,⟨⟨(R u7 Z722 7),(R Z4138 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1594,Z2621,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,(R u101 Z1940 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u1 Z396 1),Z3978,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1132 7),(R u37 Z2291 37),Z3246⟩,⟨⟨Z585,(R (R Z4070 u96 96) u106 106),Z585,Z585⟩,(R u28 Z1400 28),(R Z2459 u64 64),Z3491⟩,⟨⟨Z764,Z4157,Z764,Z764⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u100 100) u120 120),Z3722⟩⟩,⟨⟨⟨Z267,(R Z3922 u106 106),Z267,Z267⟩,(R u84 Z1012 84),(R u56 (R u36 Z2030 36) 56),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z452,Z4015,Z452,Z452⟩,(R u71 Z1172 71),Z2336,Z3317⟩,⟨⟨Z631,Z4090,Z631,Z631⟩,Z1532,(R u57 Z2497 57),Z3570⟩,⟨Z791,(R (R Z1762 u100 100) u106 106),(R u56 Z2754 56),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z859 u89 89),(R u37 Z1879 37),Z2799⟩,⟨⟨(R u71 Z322 71),(R Z3945 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1072 u69 69),Z2170,Z3155⟩,⟨⟨Z503,Z4037,Z503,Z503⟩,(R u57 Z1253 57),(R Z2380 u106 106),Z3373⟩,⟨⟨Z697,Z4123,Z697,Z697⟩,Z1562,(R Z2588 u122 122),Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z902 84),(R u37 Z1909 37),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z344 7),Z3964,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1112,(R Z2221 u123 123),(R Z3207 u122 122)⟩,⟨⟨Z548,(R Z4056 u106 106),Z548,Z548⟩,(R u28 Z1344 28),Z2418,Z3445⟩,⟨⟨(R u71 Z736 71),Z4142,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1600 u96 96),(R Z2644 u123 123),Z3670⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u84 Z947 84),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z410,Z4001,Z410,Z410⟩,(R u7 Z1145 7),(R u101 Z2307 101),(R Z3258 u123 123)⟩,⟨⟨(R Z596 u92 92),(R Z4074 u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1469 u30 30),Z2466,Z3506⟩,⟨⟨Z771,(R Z4165 u60 60),Z771,Z771⟩,Z1712,(R u37 Z2716 37),Z3752⟩⟩,⟨⟨⟨Z285,Z3926,Z285,Z285⟩,(R (R u84 Z1020 84) u92 92),(R (R Z2060 u100 100) u120 120),(R u57 Z3111 57)⟩,⟨⟨Z458,(R Z4019 u96 96),Z458,Z458⟩,Z1184,Z2343,Z3322⟩,⟨⟨(R Z649 u69 69),Z4094,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1536,(R u121 Z2516 121),Z3578⟩,⟨Z802,(R Z1813 u100 100),(R u56 Z2764 56),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,Z882,(R u101 Z1890 101),Z2806⟩,⟨⟨(R u71 Z331 71),Z3950,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1079,(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R u28 Z1291 28),Z2385,Z3385⟩,⟨⟨Z702,Z4129,Z702,Z702⟩,Z1569,(R Z2593 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z906 84),(R u37 Z1914 37),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1122,Z2259,Z3225⟩,⟨⟨(R u28 Z560 28),Z4060,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1384,Z2432,Z3454⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u28 Z1612 28),(R u56 Z2648 56),Z3710⟩⟩,⟨⟨⟨Z178,Z3908,Z178,Z178⟩,Z958,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z424 65),Z4006,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1151,(R u101 Z2317 101),(R Z3263 u123 123)⟩,⟨⟨Z602,Z4082,Z602,Z602⟩,Z1487,Z2483,Z3534⟩,⟨Z775,(R u36 Z1727 36),(R u101 Z2732 101),Z3758⟩⟩,⟨⟨⟨Z290,Z3930,Z290,Z290⟩,Z1025,(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨⟨Z467,Z4024,Z467,Z467⟩,(R u56 Z1197 56),Z2347,Z3327⟩,⟨⟨Z659,Z4100,Z659,Z659⟩,Z1546,(R u121 Z2529 121),Z3589⟩,⟨Z811,(R u36 Z1821 36),(R u56 Z2768 56),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z887 u20 20),(R u101 Z1896 101),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z335 7),Z3954,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1095,Z2200,Z3188⟩,⟨⟨Z526,(R Z4047 u60 60),Z526,Z526⟩,Z1331,Z2394,Z3417⟩,⟨⟨(R u7 Z710 7),(R Z4133 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1579,(R Z2616 u59 59),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z910,(R u101 Z1933 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z386,Z3973,Z386,Z386⟩,Z1126,Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z574,(R Z4065 u96 96),Z574,Z574⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2450,Z3470⟩,⟨⟨(R u71 Z751 71),Z4152,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2675,Z3716⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3918,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z1000 84),(R u56 (R u36 Z2023 36) 56),Z3095⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,(R u71 Z1165 71),Z2330,Z3302⟩,⟨⟨(R Z621 u5 5),(R Z4086 u106 106),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1496 u89 89),Z2487,Z3563⟩,⟨Z779,Z1757,(R u101 Z2742 101),Z3762⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3936,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1034,(R u121 Z2106 121),(R u121 Z3136 121)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R u84 Z1209 84),Z2365,Z3335⟩,⟨⟨Z667,(R Z4115 u106 106),Z667,Z667⟩,(R Z1550 u96 96),Z2560,Z3595⟩,⟨(R u1 Z830 1),(R u36 Z1830 36),Z2772,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),(R (R u36 Z1843 36) u44 44),Z2796⟩,⟨⟨(R u71 Z319 71),Z3942,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R Z491 u106 106),Z4034,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u57 Z1244 57),(R Z2376 u106 106),Z3352⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,Z1556,(R Z2567 u58 58),Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1905,Z2845⟩,⟨⟨(R u7 Z341 7),Z3961,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1104,(R Z2217 u123 123),Z3204⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,(R (R Z1340 u92 92) u122 122),Z2411,Z3433⟩,⟨⟨(R u7 Z723 7),(R Z4139 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1595,Z2632,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,Z1957,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z398 1),Z3979,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R u37 Z2294 37),Z3247⟩,⟨⟨Z587,(R Z4071 u96 96),Z587,Z587⟩,(R u28 Z1406 28),(R (R Z2460 u44 44) u64 64),Z3495⟩,⟨⟨Z765,(R Z4159 u60 60),Z765,Z765⟩,(R u101 (R u65 Z1698 65) 101),Z2700,Z3724⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3923,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1015 84),(R u56 Z2031 56),Z3105⟩,⟨⟨Z453,Z4016,Z453,Z453⟩,(R u71 Z1174 71),Z2340,Z3318⟩,⟨⟨Z635,Z4091,Z635,Z635⟩,Z1533,(R u57 Z2499 57),Z3572⟩,⟨Z795,Z1765,(R u56 Z2755 56),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,Z864,(R u37 Z1880 37),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z327 71),Z3946,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1073 u69 69),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨⟨Z509,Z4039,Z509,Z509⟩,(R u57 Z1254 57),(R Z2381 u106 106),Z3375⟩,⟨⟨Z699,(R Z4126 u60 60),Z699,Z699⟩,Z1563,(R Z2589 u122 122),Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z903 84),(R u37 Z1910 37),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z362 71),(R Z3965 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1117,(R Z2222 u123 123),(R Z3209 u122 122)⟩,⟨⟨(R u28 Z549 28),Z4057,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1349 28),Z2420,Z3446⟩,⟨⟨(R u71 Z739 71),(R Z4144 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1603 u96 96),(R Z2645 u123 123),Z3674⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3905,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u84 Z948 84),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),(R Z4002 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u101 Z2310 101),(R Z3259 u123 123)⟩,⟨⟨(R Z597 u92 92),(R (R Z4076 u60 60) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1470 u30 30),Z2468,Z3525⟩,⟨⟨Z772,(R Z4166 u60 60),Z772,Z772⟩,(R u36 Z1723 36),(R u37 Z2719 37),Z3754⟩⟩,⟨⟨⟨Z286,Z3927,Z286,Z286⟩,(R (R u84 Z1021 84) u92 92),Z2064,(R u57 Z3112 57)⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,(R u56 Z1186 56),Z2344,Z3323⟩,⟨⟨(R Z651 u69 69),(R Z4097 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1543,(R u121 Z2519 121),Z3582⟩,⟨(R Z805 u96 96),(R Z1814 u100 100),(R u56 Z2765 56),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,Z883,(R u101 Z1891 101),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z332 71),(R Z3951 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1082,(R (R Z2195 u44 44) u59 59),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,Z1296,Z2388,Z3386⟩,⟨⟨Z703,Z4130,Z703,Z703⟩,Z1571,Z2594,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R u37 Z1915 37),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,Z2268,Z3226⟩,⟨⟨(R u28 Z563 28),(R Z4062 u60 60),(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1388 u89 89) u92 92),Z2435,Z3458⟩,⟨⟨(R u71 Z746 71),Z4148,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1614,(R u36 Z2650 36),Z3712⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3909 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,Z961,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z428 65),Z4007,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1158 71),(R u101 Z2320 101),Z3291⟩,⟨⟨Z605,Z4083,Z605,Z605⟩,Z1493,Z2484,Z3540⟩,⟨Z776,(R u36 Z1728 36),(R u101 Z2736 101),Z3759⟩⟩,⟨⟨⟨Z291,(R Z3933 u60 60),Z291,Z291⟩,Z1028,(R u57 Z2076 57),(R u57 Z3123 57)⟩,⟨⟨Z469,(R Z4025 u106 106),Z469,Z469⟩,(R u56 Z1198 56),Z2348,Z3328⟩,⟨⟨Z661,Z4101,Z661,Z661⟩,(R Z1547 u96 96),(R u121 Z2532 121),Z3591⟩,⟨(R u1 Z814 1),(R u36 Z1822 36),(R u56 Z2769 56),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z891 84),(R u101 Z1898 101),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z337 7),Z3955,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1098 u30 30),Z2201,Z3193⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2401,Z3424⟩,⟨⟨(R u7 Z713 7),(R Z4134 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1590,(R Z2618 u59 59),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z915,(R u101 Z1936 101),(R u56 Z2882 56)⟩,⟨⟨Z387,Z3974,Z387,Z387⟩,Z1127,(R u37 Z2278 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z576,(R Z4066 u96 96),Z576,Z576⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3477⟩,⟨⟨Z758,Z4153,Z758,Z758⟩,(R u37 (R u1 Z1672 1) 37),(R u84 Z2677 84),Z3718⟩⟩,⟨⟨⟨Z247,Z3919,Z247,Z247⟩,(R u84 Z1003 84),(R u56 Z2025 56),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z444,Z4011,Z444,Z444⟩,(R u71 Z1167 71),Z2332,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R Z625 u5 5),Z4087,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1498 u89 89),Z2488,Z3566⟩,⟨Z780,(R (R Z1759 u100 100) u106 106),(R u101 Z2745 101),Z3763⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3937,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1041,(R Z2112 u106 106),(R u121 Z3137 121)⟩,⟨⟨Z480,Z4029,Z480,Z480⟩,(R u84 Z1220 84),Z2369,Z3337⟩,⟨⟨(R Z675 u30 30),Z4116,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1552 u96 96),(R Z2562 u58 58),Z3596⟩,⟨Z833,(R u36 Z1831 36),Z2773,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
