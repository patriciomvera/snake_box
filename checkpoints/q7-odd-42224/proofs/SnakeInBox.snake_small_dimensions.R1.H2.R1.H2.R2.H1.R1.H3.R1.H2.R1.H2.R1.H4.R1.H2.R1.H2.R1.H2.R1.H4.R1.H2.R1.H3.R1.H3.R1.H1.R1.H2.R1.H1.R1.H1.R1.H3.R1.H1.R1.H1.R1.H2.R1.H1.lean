import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2481744 : Store4 := (node (node (node (node (node (lf 286725) (lf 4161159190) (lf 1024077) (lf 286725)) (node (lf 12013723795) (lf 43985364615176) (lf 17181941980) (lf 12013723795)) (node (lf 6375858207) (lf 119311441764505) (lf 3244363) (lf 6375858207)) (node (lf 26391030841380) (lf 53332622934048) (lf 26391030841380) (lf 26391030841380))) (node (node (lf 13221568645) (lf 33539064438813) (lf 909393) (lf 13221568645)) (node (lf 5838659603) (lf 13758931085) (lf 3187075) (lf 5838659603)) (node (lf 53328528777233) (lf 14698569883) (lf 3252619) (lf 53328528777233)) (node (lf 2213825486369090469900) (lf 15369789603) (lf 2213825486369090469900) (lf 2213825486369090469900))) (node (node (lf 110512261111941) (lf 140200551866527) (lf 2056403) (lf 110512261111941)) (node (lf 972865490711134344) (lf 14430134419) (lf 3326223) (lf 972865490711134344)) (node (lf 55528088969251) (lf 139103322218715) (lf 1523770) (lf 55528088969251)) (node (lf 16040583343) (lf 60480052543558) (lf 16040583343) (lf 16040583343))) (node (node (lf 2214731789) (lf 125908377182341) (lf 8523833403) (lf 2214731789)) (node (lf 51131384569883) (lf 52232641470487) (lf 3309867) (lf 51131384569883)) (node (lf 125905692565637) (lf 1826911) (lf 125905692565637) (lf 125905692565637)) (node (lf 3959840803) (lf 128108407095464) (lf 3959840803) (lf 3959840803)))) (node (node (node (lf 1335429) (lf 12416516248) (lf 8389435437) (lf 1335429)) (node (lf 46730922074131) (lf 181426532859980) (lf 69827176546398) (lf 46730922074131)) (node (lf 10671579287) (lf 119311307448473) (lf 3277149) (lf 10671579287)) (node (lf 101716705222823) (lf 141302345474265) (lf 101716705222823) (lf 101716705222823))) (node (node (lf 882795696314450053) (lf 1423205656064114716) (lf 7382630448) (lf 882795696314450053)) (node (lf 118207768879251) (lf 53331750363153) (lf 3252619) (lf 118207768879251)) (node (lf 88521357631641) (lf 53332555816989) (lf 1245208) (lf 88521357631641)) (node (lf 96768634421388) (lf 1876069) (lf 96768634421388) (lf 96768634421388))) (node (node (lf 95118293049477) (lf 55531042054213) (lf 1728691) (lf 95118293049477)) (node (lf 10404224882845128286226) (lf 51132995510293) (lf 3277079) (lf 10404224882845128286226)) (node (lf 10773096719422698307588) (lf 139103053766813) (lf 1736788) (lf 10773096719422698307588)) (node (lf 26941055115281) (lf 128108608413863) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 3288604689) (lf 56630687899719) (lf 16980599019) (lf 3288604689)) (node (lf 87971467575436) (lf 51682885648406) (lf 3326269) (lf 87971467575436)) (node (lf 2751782947) (lf 53332690001951) (lf 2751782947) (lf 2751782947)) (node (lf 1466515) (lf 7449960491) (lf 1466515) (lf 1466515)))) (node (node (node (lf 1409359877) (lf 4501275802401721630746) (lf 8523735147) (lf 1409359877)) (node (lf 46730922074117) (lf 15705260236) (lf 141304358887615) (lf 46730922074117)) (node (lf 14966579351) (lf 6376104027) (lf 3277151) (lf 14966579351)) (node (lf 102816082665643) (lf 6913040483) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 40133852209157) (lf 4228341791) (lf 811091) (lf 40133852209157)) (node (lf 1253401) (lf 6107603027) (lf 3326211) (lf 1253401)) (node (lf 6644080675) (lf 53332555767885) (lf 139648446742556) (lf 6644080675)) (node (lf 4228243495) (lf 128108474179749) (lf 4228243495) (lf 4228243495))) (node (node (lf 253969) (lf 11953868503918762827780) (lf 16577781975) (lf 253969)) (node (lf 120409073885339) (lf 414377900465750036) (lf 3211553) (lf 120409073885339)) (node (lf 15369281699) (lf 139103322218653) (lf 1884262) (lf 15369281699)) (node (lf 11215841098488869093392) (lf 9076843046387410583718) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 11879456905) (lf 127008023060679) (lf 17114816731) (lf 11879456905)) (node (lf 1302559) (lf 9076798002144061571270) (lf 3178821) (lf 1302559)) (node (lf 6912532515) (lf 12913288357382577635358) (lf 6912532515) (lf 6912532515)) (node (lf 1507506) (lf 876645) (lf 1507506) (lf 1507506)))) (node (node (node (lf 4630683653) (lf 1126004372998078634) (lf 69826438324327) (lf 4630683653)) (node (lf 1677910035) (lf 6241755205) (lf 141304359002337) (lf 1677910035)) (node (lf 53328528793629) (lf 16846135515) (lf 3342691) (lf 53328528793629)) (node (lf 1053937981860438178) (lf 6913024035) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 40134926016521) (lf 8523341871) (lf 2023651) (lf 40134926016521)) (node (lf 17593863946248) (lf 14430150867) (lf 3211535) (lf 17593863946248)) (node (lf 11476967587) (lf 53332555702301) (lf 117659019165736) (lf 11476967587)) (node (lf 12819243183) (lf 125909249589412) (lf 12819243183) (lf 12819243183))) (node (node (lf 1433745) (lf 117111478853765) (lf 8389615707) (lf 1433745)) (node (lf 981886983952621714) (lf 118761551708356) (lf 3326245) (lf 981886983952621714)) (node (lf 15369314469) (lf 139103053652125) (lf 139651399532616) (lf 15369314469)) (node (lf 1466419) (lf 128108608659625) (lf 1466419) (lf 1466419))) (node (node (lf 1543675923) (lf 1646665) (lf 68727664771132) (lf 1543675923)) (node (lf 2080595991) (lf 9076798002144061472918) (lf 3260743) (lf 2080595991)) (node (lf 127005338443943) (lf 1843297) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228276263) (lf 7181475885) (lf 4228276263) (lf 4228276263))))) (node (node (node (node (lf 286739) (lf 3355754518) (lf 1024045) (lf 286739)) (node (lf 14161240211) (lf 7969930299079227113608) (lf 2089087) (lf 14161240211)) (node (lf 3468267126628559306774) (lf 119311441666201) (lf 3260747) (lf 3468267126628559306774)) (node (lf 22542538801160) (lf 53332622835744) (lf 22542538801160) (lf 22542538801160))) (node (node (lf 11074117765) (lf 68723570860077) (lf 909361) (lf 11074117765)) (node (lf 5838725143) (lf 53331750395977) (lf 3195139) (lf 5838725143)) (node (lf 53328528744465) (lf 1810525) (lf 3187075) (lf 53328528744465)) (node (lf 792728653582860428) (lf 15772475619) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 42334217707533) (lf 139650795946142) (lf 2056371) (lf 42334217707533)) (node (lf 1269787) (lf 14698569875) (lf 3277077) (lf 1269787)) (node (lf 24741763391493) (lf 123709890977949) (lf 109963645616186) (lf 24741763391493)) (node (lf 26941189365801) (lf 60480052543526) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 2214731785) (lf 954875284611965060) (lf 8255266875) (lf 2214731785)) (node (lf 33537319477269) (lf 47834326425623) (lf 3326251) (lf 33537319477269)) (node (lf 15369281669) (lf 53332690034775) (lf 15369281669) (lf 15369281669)) (node (lf 3959840787) (lf 1925227) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 1335443) (lf 1531963) (lf 13429788190295175299116) (lf 1335443)) (node (lf 46731190509587) (lf 1794253) (lf 69827176546366) (lf 46731190509587)) (node (lf 12819095707) (lf 1008925627905638600) (lf 3162463) (lf 12819095707)) (node (lf 1400875) (lf 141302345474257) (lf 1400875) (lf 1400875))) (node (node (lf 1122313) (lf 1423205656064000028) (lf 1007715) (lf 1122313)) (node (lf 118208171548823) (lf 6510223377) (lf 3260675) (lf 118208171548823)) (node (lf 123705863954589) (lf 68725718605909) (lf 125354526933016) (lf 123705863954589)) (node (lf 4228259887) (lf 6778806341) (lf 4228259887) (lf 4228259887))) (node (node (lf 112710479093893) (lf 46734143692805) (lf 1126035161941164210) (lf 112710479093893)) (node (lf 10404368998033204142098) (lf 50583239802948) (lf 3326231) (lf 10404368998033204142098)) (node (lf 10773348923200854310916) (lf 139103322218709) (lf 1753174) (lf 10773348923200854310916)) (node (lf 3288703017) (lf 9076870068535266394310) (lf 3288703017) (lf 3288703017))) (node (node (lf 5436088337) (lf 179226167279687) (lf 16980599003) (lf 5436088337)) (node (lf 120957017759898) (lf 47834259308566) (lf 3211583) (lf 120957017759898)) (node (lf 56627600613411) (lf 69825498701855) (lf 56627600613411) (lf 56627600613411)) (node (lf 12550824099) (lf 16040943787) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 2483101701) (lf 4501284809600976371738) (lf 8523735143) (lf 2483101701)) (node (lf 46731190509573) (lf 5436448837) (lf 9445881521099734106334) (lf 46731190509573)) (node (lf 14966841503) (lf 4501428942933745877018) (lf 3318163) (lf 14966841503)) (node (lf 102815948431523) (lf 7181475939) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 40134925950981) (lf 8523341883) (lf 811059) (lf 40134925950981)) (node (lf 18143619768329) (lf 5704933395) (lf 3350935) (lf 18143619768329)) (node (lf 2886000675) (lf 68725987057749) (lf 102265856147496) (lf 2886000675)) (node (lf 7449468967) (lf 127558718603460) (lf 7449468967) (lf 7449468967))) (node (node (lf 385041) (lf 11953940561512800755716) (lf 139654554501334) (lf 385041)) (node (lf 102815008776339) (lf 50583239688212) (lf 3326241) (lf 102815008776339)) (node (lf 11611218085) (lf 139103053717709) (lf 2064508) (lf 11611218085)) (node (lf 97318457409704) (lf 9076870068535266164902) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 11879587985) (lf 14362935495) (lf 16846250171) (lf 11879587985)) (node (lf 2214846487) (lf 8191327264458147414166) (lf 3195205) (lf 2214846487)) (node (lf 6912598055) (lf 140202833862871) (lf 6912598055) (lf 6912598055)) (node (lf 12349489316) (lf 1024107) (lf 12349489316) (lf 12349489316)))) (node (node (node (lf 4630814725) (lf 1126004372998078618) (lf 69826438324271) (lf 4630814725)) (node (lf 47830433718291) (lf 761933) (lf 17249059040) (lf 47830433718291)) (node (lf 53328528793625) (lf 14832853147) (lf 3178861) (lf 53328528793625)) (node (lf 1053944579064422562) (lf 13060772241828668530722) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 40134926082057) (lf 8523341855) (lf 2023635) (lf 40134926082057)) (node (lf 17593863929864) (lf 14698586323) (lf 3244303) (lf 17593863929864)) (node (lf 11476983971) (lf 68725987057693) (lf 125355600674856) (lf 11476983971)) (node (lf 11745452199) (lf 1892455) (lf 11745452199) (lf 11745452199))) (node (node (lf 1433759) (lf 125907571875973) (lf 8389615675) (lf 1433759)) (node (lf 1286173) (lf 120960574963908) (lf 3211559) (lf 1286173)) (node (lf 125905424130181) (lf 9298167940976811344076) (lf 139652204838996) (lf 125905424130181)) (node (lf 483379) (lf 128108608430249) (lf 483379) (lf 483379))) (node (node (lf 1812111379) (lf 44535120437257) (lf 17181942010) (lf 1812111379)) (node (lf 6375596059) (lf 9076798001593970114710) (lf 3342663) (lf 6375596059)) (node (lf 95668787273890) (lf 53332690051153) (lf 95668787273890) (lf 95668787273890)) (node (lf 4228276247) (lf 1024101) (lf 4228276247) (lf 4228276247))))) (node (node (node (node (lf 141839281831940) (lf 4161060886) (lf 630829) (lf 141839281831940)) (node (lf 945853788618670227) (lf 745549) (lf 69827243663423) (lf 945853788618670227)) (node (lf 10805829787) (lf 123709622493385) (lf 3293515) (lf 10805829787)) (node (lf 26391030841352) (lf 53332488618016) (lf 26391030841352) (lf 26391030841352))) (node (node (lf 13221601413) (lf 68723570860061) (lf 7449747505) (lf 13221601413)) (node (lf 10256777031044749778962) (lf 6510223437) (lf 3219847) (lf 10256777031044749778962)) (node (lf 10625473221738958618640) (lf 53332555817045) (lf 3219847) (lf 10625473221738958618640)) (node (lf 96768634470540) (lf 15504007331) (lf 96768634470540) (lf 96768634470540))) (node (node (lf 24740957888517) (lf 1613893) (lf 1859795) (lf 24740957888517)) (node (lf 32437539397651) (lf 981902380739747986) (lf 3211543) (lf 32437539397651)) (node (lf 55528357437477) (lf 139103053766869) (lf 116560715481146) (lf 55528357437477)) (node (lf 3288719405) (lf 56631426072614) (lf 3288719405) (lf 3288719405))) (node (node (lf 3288473609) (lf 1026932878649892996) (lf 8255135803) (lf 3288473609)) (node (lf 51131384602653) (lf 52232641372183) (lf 3178801) (lf 51131384602653)) (node (lf 8412490009117514285188) (lf 69825498701915) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1532083) (lf 909419) (lf 1532083) (lf 1532083)))) (node (node (node (lf 10872832132) (lf 4501284810151336230954) (lf 1957999) (lf 10872832132)) (node (lf 15944596496389) (lf 1925325) (lf 69827176415294) (lf 15944596496389)) (node (lf 14966579355) (lf 1008925627905540248) (lf 3211615) (lf 14966579355)) (node (lf 32438613270563) (lf 141302345474209) (lf 32438613270563) (lf 32438613270563))) (node (node (lf 22541129293829) (lf 1564735) (lf 1007699) (lf 22541129293829)) (node (lf 86871620378770) (lf 1728595) (lf 3285391) (lf 86871620378770)) (node (lf 123705863938201) (lf 51133398294557) (lf 139648178307096) (lf 123705863938201)) (node (lf 7449485359) (lf 6778560549) (lf 7449485359) (lf 7449485359))) (node (node (lf 112711552966797) (lf 55531042086981) (lf 17114783975) (lf 112711552966797)) (node (lf 102814874558611) (lf 50583239802900) (lf 3195163) (lf 102814874558611)) (node (lf 11342749859) (lf 123709890928797) (lf 1835104) (lf 11342749859)) (node (lf 3288702993) (lf 9076870068535266394278) (lf 3288702993) (lf 3288702993))) (node (node (lf 5436219409) (lf 179227241021511) (lf 16980598971) (lf 5436219409)) (node (lf 120956816408716) (lf 51682885550102) (lf 3277119) (lf 120956816408716)) (node (lf 3154452519) (lf 69825364451415) (lf 3154452519) (lf 3154452519)) (node (lf 12550824083) (lf 15772442795) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 105015911211163) (lf 7449927727) (lf 4630585349)) (node (lf 10182728842672787832836) (lf 6241787981) (lf 9445881521099734106302) (lf 10182728842672787832836)) (node (lf 1318945) (lf 14967087323) (lf 3342687) (lf 1318945)) (node (lf 129205167038635) (lf 6778806307) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 22541666230281) (lf 69823216705583) (lf 679987) (lf 22541666230281)) (node (lf 17593863946260) (lf 6107619411) (lf 3178761) (lf 17593863946260)) (node (lf 3615787041520735256611) (lf 53332555767837) (lf 1376296) (lf 3615787041520735256611)) (node (lf 7449600047) (lf 127558718603428) (lf 7449600047) (lf 7449600047))) (node (node (lf 148437157003280) (lf 125907840344261) (lf 2056315) (lf 148437157003280)) (node (lf 120409073868947) (lf 990910679573217476) (lf 3178789) (lf 120409073868947)) (node (lf 125905692598437) (lf 121510330736797) (lf 2080894) (lf 125905692598437)) (node (lf 97318457376912) (lf 9076870067985174806694) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 7674638256168252833928) (lf 15436677319) (lf 16846119099) (lf 7674638256168252833928)) (node (lf 4228128799) (lf 9076798002144061571222) (lf 3211591) (lf 4228128799)) (node (lf 10847144907794660253730) (lf 1008928926708973726) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1458340) (lf 876589) (lf 1458340) (lf 1458340)))) (node (node (node (lf 2508919334607006007301) (lf 1126004372998013082) (lf 13503584176538450182190) (lf 2508919334607006007301)) (node (lf 2080579607) (lf 14832771277) (lf 17249042656) (lf 2080579607)) (node (lf 18143888220177) (lf 14967070931) (lf 3244399) (lf 18143888220177)) (node (lf 1417261) (lf 15504023779) (lf 1417261) (lf 1417261))) (node (node (lf 9740061028098951421956) (lf 11732696719070832476190) (lf 2023603) (lf 9740061028098951421956)) (node (lf 119309428007063) (lf 14295916691) (lf 3260687) (lf 119309428007063)) (node (lf 1351717) (lf 68725718556701) (lf 1409068) (lf 1351717)) (node (lf 12819226795) (lf 61029808365639) (lf 12819226795) (lf 12819226795))) (node (node (lf 11678236816) (lf 125908377247941) (lf 8523833451) (lf 11678236816)) (node (lf 18143888236565) (lf 120960776315076) (lf 3309863) (lf 18143888236565)) (node (lf 11611185285) (lf 8265136760400524181660) (lf 139652339056726) (lf 11611185285)) (node (lf 417827) (lf 128108474212521) (lf 417827) (lf 417827))) (node (node (lf 1812127763) (lf 43985364631620) (lf 140754468946140) (lf 1812127763)) (node (lf 4228112407) (lf 123709622509781) (lf 3162443) (lf 4228112407)) (node (lf 1384489) (lf 53332689952801) (lf 1384489) (lf 1384489)) (node (lf 4228177943) (lf 827469) (lf 4228177943) (lf 4228177943))))) (node (node (node (node (lf 1204357) (lf 12416524441) (lf 8389435469) (lf 1204357)) (node (lf 15944596496403) (lf 876635) (lf 69826438225983) (lf 15944596496403)) (node (lf 12819112095) (lf 123709622493337) (lf 3342667) (lf 12819112095)) (node (lf 26391030824968) (lf 141302345490653) (lf 26391030824968) (lf 26391030824968))) (node (node (lf 13221798021) (lf 68723570745373) (lf 663601) (lf 13221798021)) (node (lf 87421443301523) (lf 6510223433) (lf 3227907) (lf 87421443301523)) (node (lf 10625756950164884652048) (lf 68725987057755) (lf 102264782405656) (lf 10625756950164884652048)) (node (lf 95119165653132) (lf 15772442787) (lf 95119165653132) (lf 95119165653132))) (node (node (lf 95118293082253) (lf 46734412161093) (lf 1859763) (lf 95118293082253)) (node (lf 50031738724379) (lf 46734814781461) (lf 3227927) (lf 50031738724379)) (node (lf 55528088969221) (lf 121510733455517) (lf 1638472) (lf 55528088969221)) (node (lf 3288719401) (lf 60480052314150) (lf 3288719401) (lf 3288719401))) (node (node (lf 5435957257) (lf 1630279) (lf 17114833147) (lf 5435957257)) (node (lf 51131384569877) (lf 51682885648454) (lf 3178813) (lf 51131384569877)) (node (lf 1368103) (lf 69825498701911) (lf 1368103) (lf 1368103)) (node (lf 1466531) (lf 7449960547) (lf 1466531) (lf 1466531)))) (node (node (node (lf 1089541) (lf 4501284810151336230938) (lf 7449960551) (lf 1089541)) (node (lf 46731190542357) (lf 1925339) (lf 69826371108926) (lf 46731190542357)) (node (lf 12819095703) (lf 1008925627771322520) (lf 3244383) (lf 12819095703)) (node (lf 10994736874783114616866) (lf 1859683) (lf 10994736874783114616866) (lf 10994736874783114616866))) (node (node (lf 22541666164741) (lf 4228341807) (lf 1007667) (lf 22541666164741)) (node (lf 117658348609682) (lf 5839167571) (lf 3293443) (lf 117658348609682)) (node (lf 2617548835) (lf 68725718605853) (lf 1277980) (lf 2617548835)) (node (lf 7449468971) (lf 55531914428452) (lf 7449468971) (lf 7449468971))) (node (node (lf 918828892453707908) (lf 55531042021381) (lf 17114783959) (lf 918828892453707908)) (node (lf 120407060603027) (lf 46734747664404) (lf 3178785) (lf 120407060603027)) (node (lf 11611185315) (lf 139103322218701) (lf 1867876) (lf 11611185315)) (node (lf 3288670225) (lf 8781695141208057757862) (lf 3288670225) (lf 3288670225))) (node (node (lf 2951695242168969035784) (lf 179227241136199) (lf 17114816747) (lf 2951695242168969035784)) (node (lf 120957017759884) (lf 119311441748167) (lf 3350935) (lf 120957017759884)) (node (lf 6912548903) (lf 12913153249393756520478) (lf 6912548903) (lf 6912548903)) (node (lf 12349489316) (lf 1126030764498763946) (lf 12349489316) (lf 12349489316)))) (node (node (node (lf 2483200005) (lf 855786745484361882) (lf 8523735087) (lf 2483200005)) (node (lf 1237015) (lf 663629) (lf 9408965512754617893054) (lf 1237015)) (node (lf 18144022470681) (lf 14832853203) (lf 3195235) (lf 18144022470681)) (node (lf 129205167055019) (lf 7181492323) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 40133852274697) (lf 69823216705567) (lf 67076786634802) (lf 40133852274697)) (node (lf 13745371906056) (lf 5839151123) (lf 3162383) (lf 13745371906056)) (node (lf 11208532131) (lf 68725987057741) (lf 109962437656616) (lf 11208532131)) (node (lf 11879702699) (lf 1044961022799544484) (lf 11879702699) (lf 11879702699))) (node (node (lf 1302673) (lf 125908377215173) (lf 8523849851) (lf 1302673)) (node (lf 981871590655615122) (lf 120960776315090) (lf 3309861) (lf 981871590655615122)) (node (lf 11342749829) (lf 139103053717661) (lf 117661166649416) (lf 11342749829)) (node (lf 97318323159184) (lf 128108608659657) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 1204243) (lf 15436792007) (lf 8389369917) (lf 1204243)) (node (lf 6375612447) (lf 9076770979996205891734) (lf 3227975) (lf 6375612447)) (node (lf 127004935774371) (lf 1144037465621479582) (lf 127004935774371) (lf 127004935774371)) (node (lf 1507492) (lf 8389484645) (lf 1507492) (lf 1507492)))) (node (node (node (lf 11074084997) (lf 1126002723126591642) (lf 140203773485287) (lf 11074084997)) (node (lf 5838675991) (lf 14832738501) (lf 3162371) (lf 5838675991)) (node (lf 53328528777241) (lf 14967070875) (lf 3285391) (lf 53328528777241)) (node (lf 3020251173) (lf 15772459235) (lf 3020251173) (lf 3020251173))) (node (node (lf 110511187370117) (lf 140200551866543) (lf 2056419) (lf 110511187370117)) (node (lf 119309428072601) (lf 14698602707) (lf 3293455) (lf 119309428072601)) (node (lf 24741763391523) (lf 105181121517887267174711324) (lf 139649520484396) (lf 24741763391523)) (node (lf 16040452263) (lf 61029808136231) (lf 16040452263) (lf 16040452263))) (node (node (lf 1187857) (lf 117111747289221) (lf 8523833435) (lf 1187857)) (node (lf 33537319477275) (lf 1761367) (lf 3162411) (lf 33537319477275)) (node (lf 15369347237) (lf 9298167940976811278492) (lf 139653278580836) (lf 15369347237)) (node (lf 417811) (lf 128108541313192) (lf 417811) (lf 417811))) (node (node (lf 10403111059) (lf 43985364631560) (lf 16980590812) (lf 10403111059)) (node (lf 6375596055) (lf 119311441764553) (lf 3195211) (lf 6375596055)) (node (lf 22542605918217) (lf 53332622934096) (lf 22542605918217) (lf 22542605918217)) (node (lf 4161159206) (lf 827437) (lf 4161159206) (lf 4161159206))))))
set_option maxRecDepth 524288 in
private def p2481744 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6b40c0433d88b6089419e45d583b61752356c43107891aae2808395094d176620185d88cbb13cc33d865d0b051aa60da85828d4f093c0a382ce8d4b111c0fa46a383b608cc10946a185620b2a20dc41b0915046e08d809d017119b60e3866c8d3f1044245469d846607fa2ecc53d0c62057c337447788ee17641dc469b873a0f5c1da4699806e02ea34bc233091516ce22885b28d2b103c1e046938d22129c281c02f0a051a4609f81690301148e0ff852304011a3e02480288d1b047c05a468b813a076c344c23104011a1e1f883fd09e51a162f7847c8d0707240c34681806a047405d467f845a125233ec1cb0a7919ee11d8239097119e607e80b48cef04841c240138302004c0c246758b1207d2339c399078919c60f481f48cdf08240fb4499893215520d8c1c703620eb40c040d383c2034c129466d82da0612335c2a506620dfa26dc4a309b5039607282cc8cd30ac4063832d0cca0c4a333c36f0ccb0ac418882cc80df048c037466385620c941b28312846f118407f823685f303d407b848c824f0be4093406f806a073c155806e8cc311841b582368cbf118411a865d882e122a316c1670c59196e1fe85008767104c244425585620c941664237846e123202dc2550765015e02d805703a91966234847e8caf0abc2f5c08f0bd5195623085ac8ca7118431a46518962193e19283310a0d193625784f704d9192e0b78391078919261b2836b0b05191e01d81868c8b06341cc81348b1b0acc16640cb854a160a03ec07d019616340524643888a0bc2317c13d03e9149611981db0b6e148c0ff40458076173a00ec093008a092c01981430039148e0b681690bfd14862ff816d03860612260c169027e060a084c4c104dd01fe084807f015d147e22082d68a2f064c31782908a270bcc17a845104e9142e0f681eb001913fe23a84ff043514161c9843681a70e5421b40a783da0af405380d3010910e60f5821e87a7112416d43cf879e10e41e944ff81aa0032277c195052112c627784b089d313bc27444e389de138a26cc4ef09b1134e27784d2899713bc26542898a260a2202ac51300a9001628980048957147c25544c78a42131a27bc52109ed0e6e292839a89e7149427f44a38a4a128a26fc52509e512de29184b6897f148c26f44bb8a46142a1cdc51707350a26282828880ab12fc02a44b7896e0152257c4bb00a900162578004895712ac00244b189620012320c1e70b4916de0ed85b68c7f0e441e1463d88a209c41e5463b855e027c17444bd897a015231cc2b3086d18de04f82028947128c00246358826122a083c073020d18ce19984788c630fec2a74519800a0e6c25884ef0a3118be2398218894b129402a42c7858e0b2a17cc2f900a918b620683d4899f015409282f9896e148c26742f385e610ec17c462b88a209c417c43b387ae0eca276c23d09da015225ec51f097918a617283c4843b0aac0e78428842f08742218216858f10c416383ae862f02a417a4315862e0c54178462784d2189615782ea8c470a3c1ad462188ae11e230fc09705e9187612482ce81d70334075461b856a0d8c173461988ae123224fc523093e001230bc2a70851185612282ca8c27110423d461188b6183e19d84788a0f141c144460d83ca07d2305c32308fd1826154827e8c0f0b6422481f48c0b0e5c1cc84e48c070ccc1664601885a0b322ffc09d013212a22fec03b0bf70a9c14045f9813e080210ac269078907460e8821500a917de08f83848beb16ac22085f4897312e402a45f584ba0b6a2f9c391078117c622082da8bdf119c2aa410d821a03622f6c0a9010917ae19a82cc8bd30abc16645e782be07d22f2c2a10771178e15383848a03140414445e1855e0b2a2efc1670301177619a85da859f0ebc21882ce8bb7092416945d9848a0b4a2ebc3d90769140e0a18186895b0a2425685028bab05b411781fe8ba7096c1db45d1832a069a2e7c2a704fd17360b781fe8b97115c2d645c982de06022e3c219042e11d408480d68b8b05bc0c145c3868a170a276c4bd0a3e13b22e1c2bb05b517061ce825707ae0eda27ec15b04c20eda250c4a109fa0a2213bc27707b609ca2dfc10d063e0dda2dec2af05d116ee230820c8b7310bc24645b7846608022dac257076516ce13882fa89ff13fc1444241847e090402e45b1846615522d7c193043d16b61b3848c825b04b42a645ab88d211ac14845a98572113c17b45a7873a0eca2d2c14f03e9168e0af83b489f3147c27c45a184e2114417b459f857a0b622cec257076d166e2a885998b2a153a083c1b9020e01720f7c14d03dd165e2a8859587220eba2c9c1e703dd164623d848108d215aa2c7c13902c9163626284cd8a4a13322c5c33505a51626221847e893312642a64587840e14d22c2c2330919160e02a82890972149427f458186ae11f22bfc46708f515f60f481f08af711b42254579821201fc056457782de0f0a2bac2b905e115ce15e82d6867b0cf423c4571878610cc10144c189f612ce02a84b3098115be12282ce8adb0abc21b44a9800a015425185250971129e00284a9094d15ae1a28353052113960028289094e14842804215896e148c27241a5842a06922b4c1390019129625c84a5094605a40024567813e0baa2b2c173082a0f0a2b1c2e9086a08022b0c2a506720e1216ac25705a9) (ReplayFast.packedGroup 6 0x153c1ff853c829f02a438f414582ae09b204ac249058e176c1658141028e0acc25584c30129012e025854c826f0f441e58137037d033e0b786950a2e011c31440c383ca01e40fa838f027a0eba042c5e708861c8a03cc1e50af5012e2ca83bb0a6a1524025830b0a9609e41b385bd0e0e028c13684f500f208e40fe864d0dce0614036c06900d901e61b385ad08ba117c33584f28097152405e80bf060611442a3804b088e07940f481e70a820034230823304821754330800f0916059c0b4840d07aa099c2c684b3094a1bcc0f1867707ce193a025c54900f208cc2a0871f0e76153c025800d001214f40a282c706460ccc3848552809715243a1853d028a0b1c19183330aa6012c23f40798a92030c2a7807907fe14f40fa8451027a053c163800d06460ccc1608085019e03bc2a98721009a0a4203cc5490492003c3a1853d028a0b1c30e83af06620c9421986ab00f20802061c39d08a21cec2f3800700160b0438f80850a7a112c2a080c308aa0bbc0ed820f0446154a3a1c15d03e91d060ff82010142129237dc24f075d0d6e02480ef01d200a418d835a8cef128c35b82b3040201e416642ef88a20e7437d82ef08961c84235829106b219da37dc4510df600322cac5510b2a0d9c05e85350a9205bc1578695048216f4116854103f6079439e873b0a9e0e4439fc437090a0f0a39ec0cd0d7a110404245958aa216542a383030a95165605e8279061614d42a4816f048215040f2871f0e76153c124862f0b291cee35881f48df70b0437d80848e3f0b0438f468f8df2009c16c416184b605843474739878610ac1d9470b8e160ba21cfc39f07dd0c861ab851f0e4d0b1619082c48b6b0f5c2da41138226086a2cfc16302a2095c2cf800c8e6f0724398406d80da0e0a39ac70107020dfc17c873380d6133a398c6e7030d1cbe23687268d630544358472d82ba0032395c5db0a9d0aa609082a88e530c8c37545dd866a1774163808b012605042534727893611f22f8c35701de11a4235804b0be2097415082648b03126c2c0404b88d611a41488359009603ba392c49b0e190b1e12482c70bb51c8e24d847a8e4311a4365471f819a021230ac3230c291c7613082d886b70a7c1ad471b84c205841dc415582aa0ed213bc3d504ee0f322dac39d0b691c66160844a84bb097414843a18742112a12fc35504bd1c5e07e80b882f704dc0bd411182220bc2188c38506220dc216ac2b905a91c5607480ef0636036212fc25f05b90b5617f82d48bcb00942f282628cef126c240429587020a541c142ab855619da26bc3350bc5055e25884fa8293055c0fb4005800a135c0a4471384d20b9a388c4a50405039e07380e307011c3e08f838081cb038c072470d88da11ea385c42d07651c26236847e8d3b05440b18643857a0032311c395026904ee09d817a8c130cec11386208b5f057c30645678c860f5228bc16f040910e617183c48833106427943a780f2080a121c1df0132080a120c1db0d3902ce059818481a30abc2b34047886607fa004c1930012053c0d340098012034402680470a2d07062a781b987f6154a083c1eb0b4901c6085810703720174038807f0181011e0c9800901a20134023829104820e9c21c847302160704121458d80721822285c28d0c4511d60f281f081a3034423a850b0b5d024604886a6811302242c64707855e0d9c173470584c20f4a381c15103e91c0624681b5091110e62398438862f0b0418b46958b7217320ebc0370c11074e199862080b3074c02c81d68cd31194334451783d6145a308c2250c2119160f0864481ab11d406a466388be198a02dc39d00b517b616085ec838307041f7468d85620acc25884fb0a0e09ac34a44ff832a087a18ec09f0d190666153827c8227044c18e837681ab03540f6800b000e0a3c27f8199043d1aee1b383650d7515be1c784310ade0eda301c4130c051bfe04785dc85530aa41c146fd8722085237dc5bf05f5125622b848886eb1254249811306e91be616c82d7053e099237bc1e903e51bd621583c48d5b1ab417541ef83ce07ba377c46d0ddd06f61198652833306f40cc46f38cf612e41b5848c8de30c2416e460f88ae183a377c1e50435180e1348367078210ac24444778c0610b423b86328b2705442c946ed8442083a375c2a706fd1aae1c986aa88b3104c1e1432f865e1162374c0e301ce0e12194c32906ca0dfa128c49f09e20942373c06700c60e0a372c6ad05cd1b8e04785e8894b05b42524111822202b236ec09f04d21b72370c1e70dbf07a400646dd840610d417546db87ee05042724627813e189a23cc2930b05116622c84788db30da41b185828daf105c20885828dab09a413f45f3882617ca369c2a707051b3e22e86ce8da30abc173465b87e2196a324c4130c6a123c22e86488d9f117c2c146cd812e0bca365c3a308951b2622f848884b3096416c40cb8556032a363c09f0bf210d417446c5885a1ad2323c1cb0c8d1b0e04b83610a251b0622482d68d7f0c2416c46bd83da033410d46bb84d602be27b85008103020405746b9885e122a35bc1dd03be128a35ac3670911091e1698255048e160a0dfc1bf02f51ace0f881f703d2079c358c1630019195611986548d5f076c11985cc8c7308c411784ae85870b0c0f4844a81ff03cc07f838083c7078c31c41ad8366)) (q (ReplayFast.packedGroup 6 0x10bc10041a5882e05b420c40fb81f603e42dc820082ab0f640aa4195855e1a320c8c30904b105fe15083ca827706ec09d4155873a05520b2c43105a1058612283230bc1053e0ae860c829300ec0c24139855e1c4a089c6b70a45042e37380b8820f0934169410586620a941c240e788be0d9424640cf819e155206fc25701be1702071c2570c0e037e34e82d881af04f4306403980721292067c0a7003d01c61648070817b0ab417840a7840e07bc2be8149001901c61c983ae803f007c2a6404b84d21b92011c3670dd5007e025802300e214bc00f855308ae0cec053854b06ce18842e586b50e020e041bf823b07ca048406f82970b060ad418940a78a5e154c15c82d705b20a7c1af860f0c220c6c18c82270a8214f40f2860d0bda087c09c872c803f01c429a804b0046029c2a580bd045a08cc2a0846d03ca1bbc0fa821900fe04e400f82d705b20d141a98027052213bc1f5819707da059409d807904ae0ec42298273079d007e15d82bd001a035c00f8105018102f61b380bd0ac616b42dc82d70146117422f81ff064605b4065837e817b10ec1568445019e0b9c2dc848f0aa2099c08940a7809614d401182b905ae0b641a28353052211a405e822d046615040f281f50432009c05381950b1d030e361848c817b0ae405e854108c2076c2db848d0b9a025c1b085510c56144a05ec2b905ae0d1415c82d9048a07940fa813d004e029c2a786f9017a165a053c1e50572167c39d80a701520ddc28940718096008c05880db0642154c22b80c30a960d9c2e58735045a08cc19185410a3e0b740f282d70d7a07d410c80710e76009c2c740c38aa614d415c82d705b20d541a38291018608b41198541029e079423981f50432009c2b440c3857218641b084c302fe07b439d81f50aa205843474071820e112422082bb057a030c006825f00920a440ca821f00e20692061c1070892110415d82bd001a086412f84ee80bf086402f821e817b168413880e68157104c39c4085855e0acc052405f8216035a025c0230a6a152402580db010a08b4119823b04721504071836106ca0d9c243854b03ca0afc2a88451062e030c2a781b90aa6074c30483f7017a101c29e85830a8e017c31580ab0b8e064402e41b9857e154422883170186153c06d86ef05e6151c13881b90c550bce06d854907f2177409084ae857f05bc1e3857104ce1b32071c0850466038c2a041b981560bc415f80d681c7152419a837f0e4a154c2108494810b152419a80db03720d841b3854b02fe07b42a8845102c20c5c2a380850aa6074c26b873b01c61caa0f6c16f0a2e011c17941b9866a12342dc838106fe10b422e845f03fe048408c82cb02da11e2025c5490a6a008c058804b046608ec11c854106f6153c0f681bf06c20d9c243854b012a151c1be855108a209c417881b90936184a1bec16f0c7d0dee0118535009608cc2a08239047614bc2a480b103da06fc1b083670a96130c061c1e50e75012e2a480b10956153c025836106d60d9c2a5837d0aa205842288547012a0924199837b0aa609f414080c3007215042ea81088097152424685b9085611740ff8201048e05b40b4804b0142028c258864f037d012e2a486190aa6123423085410b72080404b86950aa211542a584510096151c12480c2895714bc05884ab06c20d9c2a584c302fe1cea261c2c10152053c28985a10a821abc2a844ab8c3212342dc855308aa07fc100816d0e4e0c8c07f81be88331ae40ff417f887a05fa1bec39102de145c179c09705e6099c1e24247828e1bea0bfc1d90892187c100416184e218ac073c09701cd044e31681fe81cf1144102820102ce10bc2dc848b06c210342b3404b8c5616842df8449022500fe01f81608047153402583010612008c297854b0a8e0d9c07382330a8205fc2a9833b0dd505fe2a5846d0e4e0d9c39440e786ce0aa42b185ad0b72123c37580a303fe06cc19c86ce8097012c2a640e587ae0e742d140c388da1c9c19182cb055a030a025c0230a6a14bc2a4833502fe154c30481d3067a14f42a0804b047608e42d7854f017a151c181854b06ce039c2f440bd880e0fdc05e83650bba140205ec335092a0aa407383e5048d012e0e985cb0c32152c1b583030a8e02f426b812101ca10d4159804a82ff1524297833502fe08ec11c837d0a8e0c0c2a58367055e1784383838106fe0b34149812101ba1b3c33d864d0cc61064244437d82fe08cc2a0823904761524297837d06ca0fe409084af0bba153c2d784aa87f3152426b852e86fb152429783350dd505fe2a4852f066a0214181854b06ce0abc2f083810b720b3400c812102321d02042c5490a5e0cd42a383f902420464375837d010a153c12482c705960a0421a817f03fd02162a386eb06ca0214255c53d0cfa185c20286d687f3152426b8546817b024c125858a809712940ff40238a9a012c18080db016214d42a583670956154c22b85cb0e021cd4116823304760c8c19b83270a8207940f881f5017e02f409e80ef0e7a008c39d800d0a9e169429e873707f2160a255c04b09560d5c0f884430e4d12ae18480bf0be216021e5c02504c90e4e1ca83930ca10c2e00682ef82ba14f20f6c32306661cbc2a941bf87021ccc1bf414f83da053a025c04b037d078e23a8540837f07dc2be81f103ce00340abc16302ba) (ReplayFast.packedGroup 6 0xd9c03640b783d21c6200dc09f013a006c2ac803b038e073c084842704fd006e2ac803b02fa05bc0a6811702920dec09e81c7016e0be40a3801b0abe0a0421283c3071e0ed205bc0b70172005c0b7824306b2145c07a811285f315640be814d02de071c2ff8117039614fc1cc803b027a05042af83c3084a0a0412283b7088e179a123c09f013a12bc2ff84f705f1044e25c84ed02250596049824f02ca091a1ecc4a503050dee01a837a822311240f4811087af0f742ce43cb840e0f2a016c1cf005a061a1eac3cf08f50cbe0b786fc818b031406384e4844b089419743d3834a0bcc2f283b8862b09ec138831487a305bc01d8117029213040a181c3039217fa1b4c341069e0a42175c4f90a210ade30585e2806309a415386d505d60bb401882b706d212a21e7c3cf07a605441e843d382c60f3a1e8c46908d617bc14883d100b6151c00683d30a6a11b42a08077079e04f40af867d0302061c2db823700710f4e0ac83ce87a30f3c1e881590a690f4623685410d5e17ba1e7c43f0b560ee414f8674838b10540e28428879b0dc4113c50f0a1a13dc279826b044d0f2e0ac86f687930d3c2404379869611f200ac11f002906be23081ae85830c0c1604193860a064a187c379061d0d761bc835c861b0de418643c186f2126a1ddc379093904ae095854c86870d0c2a64341868215321c6c38d0a990bf617e854c87170e2c2a6437386e615321c3c3870a990d3e1a7854c869b0d342a6435186a215321c4c3890a990c1e183854c86970d2c2a64305860a15320c9c44108d2064a100c27b04e208021d8c2b905b50e96223826107710e8e3498185006a12ba1cec40d0445065e1ee85d281bf0c2406f405d832e01721cbc1a508950e4e2f7849908f50dd62b5847e858309c416041938ad60b5a02fc2410b6e05d404c84da8017027c2db40098016064c004805e86b70ae413d844a85f309ac339403f8d0200ec01f80b685ef0dac17c83808223044417b4347872615420aac1550aa1037e06f8550826f04dc2a840e581ca1542199c7210aa109de13b8550865316d42a843218b66154218dc63d0aa10c5e2d3855080b7016c2a842f38d361542154c5c10aa105e60bc8550854b0f242a8417782ee1542138c2710aa10a8e20f855085430e942a84293889a154213dc4510aa109d61ec855084af0f6c2a8425387ae1542111c3d50aa108561e6855084030f442a841ab874615420d2c39d0aa105761dd8274829b0eec1ef4065830201940c14129854e1ba208bc03b0b89042e091810a81fb0a9c194802306ce0ce41c182a902321b5c0d5842881e703d407940cf8396140a05dc23903490256230858480cf027408b80b4802b0cd404780bb016a162c12a86010702025413d8067013a0054149825309e212ec25b84a106e208e420d4095866a17da044c25706ae1bc201fc4c10a4100960f3814d03e9007e2a9801f080614f200fc553003e1524199803f019e153c04a85290122022401240958666036c0588094819f007c2a483790d66057c33880cf0bce16bc3208447001a0ee4111802100920d6c147850b0251033e0be8208807f154c0be854707f6153c0af866f02be19c401f86410019009620382490549007e0be801f004a009e29e86410cde057400682090af900962a9801f062e05f4337816304120c6a00fc01f004a14f42a982bd0892102439d854e804b0af422486410e86003200fc379003e152c06782a30612151c0258551040208541a380fd05b6009c0f481e7017e00940064215889a0a44237841f093a0dd2100c30906aa0b6c01382a1017e03ba07ec44d06120d1c23882db004e112c05f839d0401012e0b782690096085430d83c706d210cc1cc8397008e080c0da80a101f90a8e2a582d705b20d541a3824505220f8c19082f30aa205bc1d882570a8e09a402582150b1a186c13e83c706d2011c15186a8876318bc2cd42f3889a0bca190c2d90762154a00fc55306020b5c1918355068e0a44190801f08a20b641bc80cf05e60ec60f481e7001a0984318401f8a8e0c041bc817d04ea007c227857506c21baa190c30105b2154c12b854f06420ae416c8245032219040068671015204f42d08596844715342a981f503d207940f3800d0a82116c3198223009206a40d381b703350e4e1ce85d6863f04fc0a184e4821b0c7c08642c1858202a417b40fd8b1a160c25c82a3094600cc13f40a5840607fc07e80a486f7073c0c240c38466030a1bbc4610d2d0d7e124854686b3076c3458710866316ac195c3590a5d0c86204853c863715f42c9800c8633073c0e38582803f007c2aa423586ce0bb2113c40f044d06be11a820d035e122a145c4230b91051615785bd05ce02840a241ed85d20b9c051864c8357122424781ab0d9d009e0fb8319004e07b40bf8265051611d42be80ef025303b409480d883db0c640a8857d03d90c661e981f08447154c29e82230a810c5e204854e85e711bc36542f181ea1c5a168c2ad0bd50a5e0fa829703e10b2615882cc858b03d433c41e182c607d20c6c1e1031a16ea152c2a50d561b6c1d742bf88e613fa152c32b0d410a5e0a9820884bf0d9c3634025804a03ba113c3970781030e23080c30b6d08060bf80ee83df098416e41ed804e003201cc033007106ee172864a8373054c306408381060b12079c0f305f2))) (q (q (ReplayFast.packedGroup 6 0x5bc1218143027e128c27a8055008e08141e2809f04d5015609f816f0486050c25181b50096080c04e85ff03920e8a025c1b509d613d421981db078a09ac31d8487020208f201ec16f0076045c1e881490982050c28b81c90386129c17884ae8037068c29e401985620d9422f82850912105c33182f7025e095407a86eb00d60e0425784df099a006406e807b094e034c0644013882602ba008c45d0d3d000e0ef80110006007c233852f02de17540ed85cd0462006c0588063045a080c057840d00260d8424b844f0a96012c17282e10a8e192c2a7803d011204142a440138022000c0b785d503b61734118801b0162018c05781bf0706004c192840f0195004e001801100d2007a008c1df003602c40b7800303b61734118822d040609042ea80af0c2202cc19a8085002201542a980e30a7a0314233816f03b617341168203081a0d8424b844f081e072c2a581810d220b9437a801281c7119c206840f01c60d8424b843d089e179c2a581bb0a9d038e19a838106fe19ac06e80cb021a119418940c580d6031431c8645094d02ce00180b300d3077c233801b02de000c0ed8203012e173411882410baa02bc2a4840f01da0c24071854f0722192c23f82670646075c2a582e305ca10dc034837e81db15240ae85470096152c18081d6818b08c40a1813f094e058c0e48638816718442a940858bd2095416680850992131c25e850f06e201aa01ec40f02de076c2e6823104061754059861b039e00f2059c40f077a0b9421b838300d31194065401b803614a2031c4cf00c601a40c2401b800605bc0ed8203013e173411882410baa02bc1bd84bd0a22108421180b30299000e0ed85cd0b62000c0b78241003615fc2a9401b8932154a009c1db02de080c251849f098a1354052801302960e440af864a802708840cf8405018a0842001c1db02de080c057845b01da006c0588113044a0fec1f984030802108c27985070302004c26284d90296000c09880a5078a057e17184368227076c10180970a9214bc183834d025a0b7406085730056008400681850c8219f200dc0ed03b61734118816f040609042ea81130a5a156c00d8531044a0fcc1bd84010b05006e04f855d02de0d341fd855f05aa006c0a48558822705bc0ed82030a52025c04f85490a960ae417e844f06e60bd2076c17d0bb202bc0ed85cd045a08c422d81df01620cf40b78203041614bc2078401021a100c21b80ed0a79043615880850996141a076c40d07220ef42a7815f0bce1904338843d08860034089849700920e1c08680ec83bf076c2d885cc83af15242d4855482c7004c0c284a70dce12ba0a6c311070502be0eb8577071e06cc0a681e90bce02ba0a6c17d001a058c1da83b904b605320ebc37d0a9d073e18c80128367079c381410b821609ba0d0c2410916059c1ce417783b610da0b9c34f0b5611ea0b5c3b9028f057c29e410382c6094c2e940fb869611fa079c36b047603fc07d80f302050396072853c8267076c11985ba825f1c0403584b8822b0e640b5845882270f1c1e2840d0cfe011a018c26903ae1b7404f817102e600c2061c2b90185042e27b865a81fb0d9436440f5864a0b2a075c2cb05660ac427240c385fa030a05cc22108c21bb40c680c4815f07d409e81590a6a19f42e440ab86c60512051c5f304d613dc1f883fd0cb61aec22f83b280db047c2f1406185ba0ec418640178db207b2008c011002e060a02ac1df074d01461e783968047095c011403d8d5a186c1e280a10c09008e1508177040100061b3800100aa1b4401e85528003008c02a80010466154c030806d00a2027c01e823480db11d42a2854303e20c2422482590dc101861b3800100aa008c0368553092a028c0ba801f803e14ba01ec367092a000407a8457004600f40358337064e02ac171843700c20f9c057826c8157080c1df826d09ea0f9427940a386ce027c085803d05d901b602a806d0676154a036c05506ce01b424a855280db000411d8367047201ac1c0811f0046051c01ec36701ea08e411d864d01560efc051402381fa008c30182a70d6a10a403681328047000424280230822000411985410a5e0d9c36980550aa60454191800104760c9c19b865d0c1a048c09e80eb025e1ac41fd803c80ab044c02a8001047208ec1b38483017201ac19183c10901065e1e7847e82eb161c29441478c36051a0adc15b032d01ae035838081730d9c05c864d03da186c362814788221b5c065829506fe0ce426740b986ce03f405c413386ce000411c823b085a1b3c0f6829b004504be1b3806d0e61044e1b3809f05da000402a82e9085a1ad411c823b0216193415a802305361b5a07ac43503f60ba2051c0a3040502ae1b3843100c20b9a051c4390e7d018621583bd0d69015600083670e1607f4055405188ea149a01ec53b014e14aa000c25f06ce158c2d6848f0b72028c050842d08be11740ff82e703660efc065837f00a212dc02a81ed0d9e12d426e8299050200e401e800102e901461b385ad08be123c22e8563014616e40ff81b3085a0b9c1df80cb06fe0e0c05085cb0caa014403686e70242018414082990a0e12b4250850109d2142428d833f0492092c20584a7025e04cc11481a080d701ac1bf405180a20d9c2d6842d08be117417380cb04da0dfc27a829b09e502e626786d280db) (ReplayFast.packedGroup 6 0x139412483ab0562151c04380c502c6152c1b681448123077c0028323065a1c2423f85070a821154271823303b609040b480c7031e0384109400b8a52077c0488535013a02342a4808f000a153c0338669001602541b786870a19027606a854081230014294808d0a92153c3188553021e023c048809d06460b34169810706be09e408a80bc813b023431885530e12001429485490a9e023c34080910a4a1502046c631000a02340be80ab060e0c14294820908ea0272055c55303be0d2c0a9408d8a6a153c1fd808d0aa6064c07d408d8a9e02ac1fd83070aa60d2c3848541000a023411980c304e604b416b40ab8a52077c02380050c1a027604e8540813f0d2c3848540813b002c061854a811b00141198653000901061108040810f11840bb404183b608cc099837707d202e201bc4f30cf500a60cf81ab034e0852011c4030aa5006e0478335023e195c38780b50a960d8404b82d1064100260f3800c800b153c1ff802303aa027401b811f0ac2006c2a481c1001205f406a854103b600a42a580310c6e0c740438171011a001412885988047070400d80230a9100de04e801b0a92070400480370a96067c2f7804703ea111c0ec863702ce09dc0d38374806f075404e801b0a9207040048023023e00a615c85ef008e0adc2a382ff04b20092011c5ef037611fa00dc54f03aa0704004809d0036047c19a86ff011e0c742f58067020a1c3c1648547016a152c15683cd06c2034404b812705f5006e2f7817d01aa15040ed868b003618ec04f85f9055e18dc1b083630c4a08b411780ff0196008c1df842903a211fc09183230709008e2f7819f035a069c066847e803703542a0868b00360e442b280230a8e0e442b2804703ea009402480410052091407a858907e20ff419180cb079a0dfa011c24901ea17ec1f883fd006e160a00dc54b008e02ac2a38257004607d401281f7088e0124100831b031205e40d3819b003502ae12482a701ea042c13e409d801201de0538528804b009436f81f4801314d42a783ff001201c60588026802f067c0d081a302f6088a004c54f07fe01dc29481c103aa153c00b80090a91005e0ea81c10a9e17bc03180dd01f2005c122847f0ad601c409e80d703ea150422381e90006053c0068267032206642a340718a9e02bc1d7819f034e06ac0f583ef03d204ec006821503220f8200bc5c30d7e0b641488301039d002619a808b02ca00240a084a7075a03d432d4009866a0aac0b2808b0a5217bc23f8071048a0b1c2a383f1015e005c2a5830302c609c40d483150522002414e8541050603b401583d88013079406480090019005e12682af0156005c0ee8169036207fa03bc54f07fe14a40e081d50a9e01dc0dd80be80ef018c2a4807703d20794006804905de018c33a807300a901de03185ef019207d4006813d00ee02bc1f8819f07fa11fc19180cd058e0ccc04e82ad0a820b2c0ed824f0a8e06a40d581a707de152c0c580ab02d2188a05fc06301ba054c16d830902fe055407780e3017e07da0aac1530612037416d81f1019202fc0aa826483d70e3c1c8819f0895077e1ff854e83af18342a041d58c6206720e7c54b0a8e09cc19781c98356053a0dcc49906f106a60d58271029d06761c985528297067c0ce814a832b070c24c868482ab06e402680ee829f067c0d3819d029e088a0a4c04901dd005632b80148273029c29a40bd81620c8c0e18389070e0524047854b059a09ec13880bc80db0c8c03681ba819b0cac09c409d819a0272041c44b0106086a0a5c1ab034e06a4111815504e5045608a81948273052c14840d184ce09c4068854a81b70d840aa81390a95013e06d804e81d303a4297412b825614ba0e1c3510a5d06fe1a1852e8093012429741bb86ae14ba026c04d0a5d06e61aa852e819b033429741b789060f020d6c4970aa906a62498554834f0a8c2aa41a3847e15520d0c4910aa9067e1498554833b11bc2aa4127889e1552080c101024d06562188194830b17d423f40f5856203d20c1c4490e75044621e8110801307ac0044103834a040a0b9c469073d058e13d82c082bf0b7c13940f986a611fa03ec0f900f905561b9855480330c9400c40dd889203720a9c2d70d820372039c04b00ae06dc0ea819b00e60a34147871506b903be077852e829f04ec1f7414b869214ba096c43b088a11840d040c7841a083c0c780c7025905261a8852f06461b8c294401f803e14d2096c28909c1043e0b98480810304b4297407f80fe087c10b810f010104fe32182d682631474257841d043904be1a08480822f0d3c23f411383ce0e82086c4b30a2902ae05584e48203042402284ce81ff118c28240af851602ba04dc1e900f5021e04d8087016903b60ed80ff0d11022e159808b05990316031800d018a1502038c3f1059e0ebc1fe8071072a03aa06ec06301ba07d2071c1e906150376177864281ab06e429e40d38e3614f2064c7430a7903160a7853c8013002429e40b3852e14f204ec2bf0a7902260aa853c810b16bc29e407b8bce14f202cc19d00b101ae0ce80d480d3067433e40658ba214f2031c6410a79013e0ce804e8093012429e4055834e14f2026c04d0a79012e0d4853c808f054c29e403d88da086201ac0350d0500be0b78243015e00f4023818300ca06b401782470a2e080c35b804a808f)) (q (ReplayFast.packedGroup 6 0x3c01240058002004c000800d000e00142a48529003a023c20284030aa60224033800b0a8e189c008801908561594367400b880a03ac13c80850156002c30586008017000420983c30c6a002c0fc856c801b14a40028549002a0072002c0070806154c0048547001a001404f400981121a9400440078036001c29a401d803a100c2a980eb08fe11ec0db81c2803b009c00dc0050139004e00985348033000420984890c6a199c11c810c8023047434c400d8002104c07e82a70852071420283f5039a00dc324400b800218d41d982c50cca089c333400981120392003c013000100160de8001800e002c06b8001001212640e48019054a0012004c499079200241484005834e00a409d8004801312640974001800e002c06b80010a9203ac29a80090a8e00342a085b7012e004400d81c308fd0046075800101aa03d407c810f022e02fc131838d07120084060866e801b00042a480090a8e14d407580d503ca03b4008805903961c241918369069e070c1c683890716022c00e80350a520374131804f011a04f40498181030e00340158039018201d407880a900ba01fa008c0eb000203d4384811701c601941a08290801300042a4853501760324070805b0012072c348854b055e00cc2a082330b6e021c00880a1046e03fc04a84b9028600b2019c0010a9200ec14880330cb100ee0f2806b017100d6047803e8037007401a400b8aa6100c00d8007001600ec20180f500ee026c031800d010201240a480e9037e036402b804a8077002c2ec4035880a010200dc0010a92005e07a833d03ad002e0118070800f00ec005801b01ae001c0008549066a14d401a854700d2178c08c8121003a1a4404584a7095e175400b8540806b00042a4819f0069005e08180eb033e000406a81e501ba07d400680b704e6020c00b847a806b032407986e100a20ab401a80be8037002c01d80d701d6035429a800700d200f42a382a708fe0c8c06685e306fe053c07b801a807b14d4075819f01aa032402d80f3020600340f482c303ea0a4409e85df0051001e00080d501ea03e407080bf01c60a7c131805500c601dc00380728077008c01d85530c2201dc2a0403b81ae007a00dc15f003500ce0b080d0803700ec019801b050e09bc175837080770a9c01d8045023619b401e4033803609bc27d84f709a604c402981248037173c2c68033020204940b681c709a2185c35b81b503fd002e005801a806b1854068401b8aa6100c07080010a92035c0e980d501ea029400f81290a8d002613d80d5019209c409b80ca8003006c0268001006a01ec0048273039215ac00080090392067c02180af05b60af405e807c808703ac06a82bb068a0b0c02880fb020a003201ac01b033e0134075800101aa0c0415c80b5016e03ec006401b809a000400d834b060e030c081813e80370134005c0eb001500660a580c90051003e04880608003000402680eb037214a400d854700da02fa000c04d00020d2c0514001809a035c0078529003600640ab8093027a03ac00080350086191c29c404381d6035413d80b7017900d606a800d0aae07a41ad400f8a52035c0268019018e03ac06a8001006a010c29c800f04f60ae41ad80b700f203ec299800d044206ec0824043820e17f2007c0eb01aa14e413d82b906b602dc03c80fb03b214cc0068233035e0634007805e806b035429b8557019e09ec15c80790a8608cc2db852501ce004404c803500de010c18f4107848a023206bc08901ad034e0dd80be80330354069809b00c6003200ac019002900160b98004820b1c1400241038366001204dc09b000903fe00c851881f7044c00240f982d6001207ac1470009034e069800481e7040c00240ef83060012028c051000903b61ea800481d70f3c00240e587ae0012071c3d300090386072800481bf056c00240dd83c2001202dc05b0009035e1a3800481ab069400240d1862e0012065c2f3000903261298004818f0aa400240c383de001205fc197000902f6358800481731cec00240b58e3a0012057c25d000902ae2b78004814b11dc00240a3830a001204ac0190735024e0a8800481230984002408d87720012044c159000902161ee8004809b01342a9407d800a06941dc814f04b901ee06f8004801300140d2827509fa081c0ac83cb001207ca03bc085000901c60448004809b100c023c0050366051c04d807b074a003201ec26f021213dc091850f0299006e194800480330ea4002400b836e11ea002c00500321522002c005001607040db859080330064002854f001618c42a981b7000200f437f85470146006a01ec481066211ea00cc5290272002c002854f008e0cd400c80910556022c000803d01e602ec2544047808e01dc29a4047808e002c002865f08c218c40ef800103b609041bb8095046616dc0b4841106ca01f4351820f031e08ac25f84e6808f0704002800b036e1c342a0403d807a1a1c262403d82d20774052400b8c62002c01e80810aa6070c0ef80ef08fe01342d5403d807a14a40be81df00e100f629a854f07f6002c0ef80470aa6070c33a400b801604e4005808d007a1522048c0930d4d00f6002854f0c62154c01e80bb00260ff41f8809102ca022c055403d83be00142a78395028207740b48241026a07fc0628541031608b40f4803c815700142a781df01d6) (q (ReplayFast.packedGroup 3 0x314000c0030001001e0038174800b029c002400982de0002003c0b1000b0014003800b004500160038005033a011c2a480170011002e00283928013001c0028009032a17642a94009800e00140ca85530806000400280890a52026c0238549001202cc01280ef0a8e057421e804901b6189c2a582fb0af202b409580e8800f000400385490a52002c29a802f004d002e00080070a520224004854702ba0c3c018854b022207d2004c08903ea009422380de800f14a40038009000214d4104800303c5002608f80470806154c00485470bc60c8c05f4007800e034c00f4007808e001c0768022800f02241dd81bb0012) (ReplayFast.packedGroup 1 0x3000a01a4000854103ca001a002c0050a69001e002853503ea04f400481808007026c07a81f7000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481744 : (runProg 5 (evenMask 217) (s2481744,get4 s2481744 0) p2481744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h64 h74 h94 h96 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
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
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u90 := (R (R (R Z4019 u26 26) u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481744 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u56 (R u54 Z2767 54) 56),(R u1 Z6 1)⟩,⟨(R u65 Z427 65),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z3210 u94 94) u118 118) u122 122),(R u65 Z427 65)⟩,⟨(R u7 Z725 7),Z2253,Z3665,(R u7 Z725 7)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),Z1508,(R u56 (R u54 Z2862 54) 56),(R u65 Z65 65)⟩,⟨(R u27 Z509 27),(R u101 Z1938 101),Z3318,(R u27 Z509 27)⟩,⟨Z773,(R u101 Z2320 101),Z3854,Z773⟩,⟨(R Z1097 u150 150),(R u121 Z2523 121),(R Z1097 u150 150),(R Z1097 u150 150)⟩⟩,⟨⟨Z183,Z1595,(R u121 Z2940 121),Z183⟩,⟨(R Z594 u74 74),(R u121 Z2106 121),Z3390,(R Z594 u74 74)⟩,⟨Z868,Z2358,(R (R Z4050 u32 32) u96 96),Z868⟩,⟨(R u71 Z1175 71),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1758,(R u57 Z3118 57),(R u7 Z336 7)⟩,⟨Z662,Z2183,Z3524,Z662⟩,⟨Z909,Z2382,Z909,Z909⟩,⟨(R u57 Z1253 57),(R (R Z2699 u120 120) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u54 Z2771 54),(R u65 Z22 65)⟩,⟨Z444,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3232 u59 59) u64 64) u191 191),Z444⟩,⟨(R u71 Z742 71),Z2264,Z3746,(R u71 Z742 71)⟩,⟨Z1001,Z2473,Z1001,Z1001⟩⟩,⟨⟨(R Z87 u74 74),(R (R Z1523 u26 26) u32 32),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z87 u74 74)⟩,⟨Z523,Z2029,Z3322,Z523⟩,⟨Z785,Z2333,(R (R Z3945 u32 32) u96 96),Z785⟩,⟨(R (R Z1128 u94 94) u118 118),Z2541,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨Z290,Z1726,(R u121 Z2944 121),Z290⟩,⟨(R Z620 u5 5),Z2135,Z3427,(R Z620 u5 5)⟩,⟨(R Z885 u26 26),Z2365,(R (R Z4070 u32 32) u96 96),(R Z885 u26 26)⟩,⟨Z1194,Z2630,Z1194,Z1194⟩⟩,⟨⟨(R u7 Z342 7),Z1773,(R u121 Z3136 121),(R u7 Z342 7)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3604,(R (R Z699 u74 74) u94 94)⟩,⟨(R u27 Z919 27),Z2389,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u37 Z2716 37),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1472 u157 157),(R u56 Z2808 56),(R u1 Z37 1)⟩,⟨Z455,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3246,Z455⟩,⟨(R u71 Z749 71),(R u37 Z2278 37),Z3754,(R u71 Z749 71)⟩,⟨Z1051,(R u57 Z2490 57),Z1051,Z1051⟩⟩,⟨⟨Z156,(R u27 Z1565 27),(R u57 Z2926 57),Z156⟩,⟨Z546,(R u57 Z2070 57),Z3327,Z546⟩,⟨(R u1 Z821 1),Z2340,Z3979,(R u1 Z821 1)⟩,⟨(R u7 Z1146 7),Z2583,(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1734 u33 33),(R u121 Z3039 121),(R u7 Z304 7)⟩,⟨Z635,(R (R Z2142 u58 58) u170 170),Z3470,Z635⟩,⟨(R u90 Z899 90),Z2371,(R (R Z4074 u32 32) u96 96),(R u90 Z899 90)⟩,⟨(R Z1203 u32 32),Z2644,(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩,⟨⟨(R u71 Z366 71),Z1799,(R u121 Z3143 121),(R u71 Z366 71)⟩,⟨Z705,Z2217,Z3632,Z705⟩,⟨(R u27 Z932 27),(R Z2408 u39 39),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R u56 (R u54 Z2754 54) 56),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1495 u94 94),Z2817,(R u1 Z44 1)⟩,⟨(R u27 Z496 27),(R u37 Z1910 37),Z3293,(R u27 Z496 27)⟩,⟨Z762,(R u101 Z2310 101),Z3774,Z762⟩,⟨(R Z1072 u69 69),(R u57 Z2503 57),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨Z160,(R u27 Z1571 27),(R u121 Z2936 121),Z160⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 Z2093 121),Z3384,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),Z2344,Z3991,(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),(R (R Z2592 u118 118) u122 122),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1753,(R u57 Z3111 57),(R u71 Z321 71)⟩,⟨(R Z651 u69 69),(R (R Z2167 u74 74) u122 122),Z3496,(R Z651 u69 69)⟩,⟨(R u90 Z905 90),Z2375,Z4113,(R u90 Z905 90)⟩,⟨Z1235,Z2677,Z1235,Z1235⟩⟩,⟨⟨(R u1 Z389 1),Z1818,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z389 1)⟩,⟨(R u7 Z716 7),Z2221,Z3647,(R u7 Z716 7)⟩,⟨Z950,Z2435,Z950,Z950⟩,⟨(R u27 Z1352 27),(R u54 Z2760 54),(R u27 Z1352 27),(R u27 Z1352 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u56 (R u54 Z2768 54) 56),(R u1 Z15 1)⟩,⟨(R u65 Z431 65),Z1866,Z3211,(R u65 Z431 65)⟩,⟨(R Z728 u143 143),Z2258,Z3666,(R Z728 u143 143)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),Z1509,(R u56 (R u54 Z2863 54) 56),(R u65 Z67 65)⟩,⟨(R u27 Z512 27),Z2022,Z3319,(R u27 Z512 27)⟩,⟨Z776,Z2329,Z3866,Z776⟩,⟨(R Z1123 u94 94),(R u121 Z2525 121),(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨Z263,(R (R Z1604 u91 91) u96 96),(R u121 Z2941 121),Z263⟩,⟨Z599,(R u121 Z2109 121),Z3417,Z599⟩,⟨Z876,Z2359,Z4053,Z876⟩,⟨Z1183,(R (R (R Z2616 u52 52) u59 59) u179 179),Z1183,Z1183⟩⟩,⟨⟨(R u7 Z339 7),(R Z1760 u97 97),(R u57 Z3123 57),(R u7 Z339 7)⟩,⟨Z664,Z2185,Z3525,Z664⟩,⟨(R u90 Z910 90),Z2383,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z1254 57),Z2700,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,(R u54 Z2778 54),(R u65 Z31 65)⟩,⟨Z447,(R u101 Z1891 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z447⟩,⟨(R u71 Z745 71),(R Z2270 u124 124),Z3750,(R u71 Z745 71)⟩,⟨Z1023,Z2475,Z1023,Z1023⟩⟩,⟨⟨Z141,(R (R Z1526 u26 26) u32 32),(R u57 Z2923 57),Z141⟩,⟨Z526,(R u56 Z2031 56),Z3323,Z526⟩,⟨Z788,Z2335,Z3954,Z788⟩,⟨(R u7 Z1137 7),(R u54 Z2547 54),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z291,Z1727,(R (R u121 Z2945 121) u122 122),Z291⟩,⟨(R Z621 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3430,(R Z621 u5 5)⟩,⟨(R Z889 u26 26),Z2367,(R (R Z4071 u32 32) u96 96),(R Z889 u26 26)⟩,⟨(R u56 Z1195 56),Z2641,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z3137 121),(R u7 Z343 7)⟩,⟨(R (R Z701 u74 74) u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3608,(R (R Z701 u74 74) u94 94)⟩,⟨Z921,Z2392,Z921,Z921⟩,⟨(R u121 Z1279 121),(R u101 Z2742 101),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1473 u157 157),(R u56 Z2811 56),(R u1 Z38 1)⟩,⟨Z458,(R u37 Z1906 37),Z3258,Z458⟩,⟨(R u71 Z751 71),(R Z2299 u173 173),Z3756,(R u71 Z751 71)⟩,⟨Z1054,(R u57 Z2493 57),Z1054,Z1054⟩⟩,⟨⟨Z157,(R u27 Z1566 27),(R u57 Z2927 57),Z157⟩,⟨Z551,(R u57 Z2074 57),Z3328,Z551⟩,⟨(R u1 Z823 1),Z2341,Z3983,(R u1 Z823 1)⟩,⟨(R u7 Z1148 7),(R (R Z2588 u118 118) u122 122),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1735 u33 33),(R (R Z3050 u91 91) u124 124),(R u7 Z305 7)⟩,⟨Z637,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3475,Z637⟩,⟨(R u90 Z901 90),Z2372,(R (R Z4077 u32 32) u96 96),(R u90 Z901 90)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2645,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3149 121),(R u71 Z368 71)⟩,⟨(R u7 Z710 7),Z2218,Z3633,(R u7 Z710 7)⟩,⟨(R u27 Z935 27),Z2414,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R u56 (R u54 Z2755 54) 56),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1496 u94 94),Z2821,(R u1 Z45 1)⟩,⟨Z497,(R u54 (R u37 Z1913 37) 54),(R (R (R Z3315 u96 96) u120 120) u124 124),Z497⟩,⟨Z765,(R u101 Z2311 101),Z3810,Z765⟩,⟨(R Z1075 u69 69),(R Z2511 u33 33),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨Z161,(R u27 Z1572 27),(R u121 Z2937 121),Z161⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u121 Z2096 121),Z3385,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),Z2345,Z3993,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z2594,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1754,(R u57 Z3112 57),(R u71 Z330 71)⟩,⟨Z652,(R (R Z2168 u74 74) u122 122),Z3500,Z652⟩,⟨Z906,Z2376,Z4139,Z906⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2683,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z1831,(R (R (R Z3206 u94 94) u118 118) u122 122),(R u1 Z392 1)⟩,⟨(R u7 Z720 7),Z2222,Z3651,(R u7 Z720 7)⟩,⟨(R (R Z964 u67 67) u91 91),Z2437,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u27 Z1353 27),(R u56 (R u54 Z2764 54) 56),(R u27 Z1353 27),(R u27 Z1353 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u56 (R u54 Z2769 54) 56),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z436 u74 74),(R u37 Z1875 37),Z3226,(R Z436 u74 74)⟩,⟨(R u71 Z733 71),Z2260,Z3668,(R u71 Z733 71)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),Z1510,(R u56 Z2869 56),(R u65 Z68 65)⟩,⟨(R Z515 u3 3),(R u56 Z2025 56),Z3320,(R Z515 u3 3)⟩,⟨(R Z779 u32 32),Z2330,Z3868,(R Z779 u32 32)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2529 121),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨Z264,Z1712,(R u121 Z2942 121),Z264⟩,⟨Z605,(R Z2112 u97 97),Z3424,Z605⟩,⟨Z877,Z2361,Z4056,Z877⟩,⟨(R u56 Z1186 56),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1761 u97 97),(R u57 Z3124 57),(R u7 Z340 7)⟩,⟨Z668,Z2188,Z3545,Z668⟩,⟨Z913,Z2385,Z913,Z913⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u54 (R u37 Z2703 37) 54),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1469 u157 157),Z2806,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z451,(R u101 Z1892 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z451⟩,⟨(R u71 Z746 71),(R Z2274 u124 124),Z3752,(R u71 Z746 71)⟩,⟨Z1028,Z2477,Z1028,Z1028⟩⟩,⟨⟨Z153,Z1553,(R u57 Z2924 57),Z153⟩,⟨(R (R Z540 u67 67) u91 91),Z2064,Z3324,(R (R Z540 u67 67) u91 91)⟩,⟨Z797,Z2336,Z3959,Z797⟩,⟨(R u7 Z1139 7),(R u54 Z2560 54),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z293,Z1729,(R u121 Z3036 121),Z293⟩,⟨Z631,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3443,Z631⟩,⟨(R u90 Z892 90),Z2368,(R (R Z4072 u32 32) u96 96),(R u90 Z892 90)⟩,⟨(R u56 Z1198 56),Z2642,(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z3138 121),(R u7 Z344 7)⟩,⟨(R (R Z703 u74 74) u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3610,(R (R Z703 u74 74) u94 94)⟩,⟨(R u27 Z922 27),Z2394,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u121 Z1280 121),(R u101 Z2745 101),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1487,(R u56 Z2813 56),(R u1 Z39 1)⟩,⟨(R Z461 u26 26),(R u37 Z1907 37),Z3259,(R Z461 u26 26)⟩,⟨Z758,(R u101 Z2304 101),Z3757,Z758⟩,⟨Z1058,(R u57 Z2497 57),Z1058,Z1058⟩⟩,⟨⟨Z158,Z1568,(R u57 Z2928 57),Z158⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z2076 57),Z3351,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R Z833 u145 145),Z2342,(R (R Z3984 u32 32) u96 96),(R Z833 u145 145)⟩,⟨(R u7 Z1149 7),(R (R Z2589 u118 118) u122 122),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1750,Z3105,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z644,(R Z2164 u122 122),Z3488,Z644⟩,⟨Z903,Z2373,(R (R Z4078 u32 32) u96 96),Z903⟩,⟨(R (R Z1233 u96 96) u120 120),Z2646,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z386,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3150 121),Z386⟩,⟨(R u7 Z713 7),Z2219,Z3644,(R u7 Z713 7)⟩,⟨(R Z940 u3 3),(R Z2430 u103 103),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R u56 (R u54 Z2757 54) 56),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z1497 u94 94),(R Z2832 u39 39),(R Z61 u130 130)⟩,⟨(R u27 Z499 27),(R u101 Z1933 101),(R (R (R Z3316 u96 96) u120 120) u124 124),(R u27 Z499 27)⟩,⟨Z769,(R u101 Z2313 101),Z3821,Z769⟩,⟨Z1076,(R u121 Z2516 121),Z1076,Z1076⟩⟩,⟨⟨(R Z162 u3 3),(R Z1577 u32 32),(R u121 Z2938 121),(R Z162 u3 3)⟩,⟨Z582,(R u121 Z2100 121),Z3386,Z582⟩,⟨Z864,Z2348,(R (R Z4002 u32 32) u96 96),Z864⟩,⟨(R u71 Z1169 71),Z2606,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1755,(R u57 Z3116 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z653,(R (R Z2169 u74 74) u122 122),Z3505,Z653⟩,⟨(R u90 Z907 90),Z2377,Z4146,(R u90 Z907 90)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2689,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3207 u94 94) u122 122),(R u1 Z398 1)⟩,⟨(R u7 Z722 7),Z2250,Z3661,(R u7 Z722 7)⟩,⟨Z970,Z2444,Z970,Z970⟩,⟨(R u27 Z1358 27),(R u56 (R u54 Z2765 54) 56),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z1434 90),(R u54 Z2770 54),(R u65 Z21 65)⟩,⟨Z441,(R u37 Z1885 37),Z3231,Z441⟩,⟨(R u71 Z739 71),Z2262,Z3670,(R u71 Z739 71)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2464,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),Z1520,(R u56 (R u54 Z2875 54) 56),(R u65 Z71 65)⟩,⟨Z520,(R u56 Z2028 56),Z3321,Z520⟩,⟨(R Z782 u32 32),Z2332,Z3944,(R Z782 u32 32)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u121 Z2532 121),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨Z287,Z1723,(R u121 Z2943 121),Z287⟩,⟨Z609,Z2126,Z3425,Z609⟩,⟨Z880,Z2362,(R (R Z4067 u32 32) u96 96),Z880⟩,⟨(R u56 Z1189 56),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u7 Z341 7),Z1765,(R u121 Z3132 121),(R u7 Z341 7)⟩,⟨Z671,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3598,Z671⟩,⟨Z917,Z2388,Z917,Z917⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u37 Z2712 37),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1470 u157 157),(R u56 Z2807 56),Z35⟩,⟨Z453,(R u101 Z1901 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z453⟩,⟨(R u71 Z748 71),(R Z2275 u124 124),Z3753,(R u71 Z748 71)⟩,⟨(R Z1046 u5 5),Z2488,(R Z1046 u5 5),(R Z1046 u5 5)⟩⟩,⟨⟨Z155,(R u27 Z1564 27),(R u57 Z2925 57),Z155⟩,⟨(R (R Z545 u67 67) u91 91),(R u57 Z2067 57),Z3325,(R (R Z545 u67 67) u91 91)⟩,⟨(R u1 Z814 1),Z2339,(R (R Z3965 u32 32) u96 96),(R u1 Z814 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R Z298 u69 69),Z1732,(R u121 Z3037 121),(R Z298 u69 69)⟩,⟨Z632,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3469,Z632⟩,⟨(R u90 Z895 90),Z2369,(R (R Z4073 u32 32) u96 96),(R u90 Z895 90)⟩,⟨(R u56 Z1201 56),Z2643,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R Z360 u136 136),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z3142 121),(R Z360 u136 136)⟩,⟨(R (R Z704 u74 74) u94 94),Z2198,Z3613,(R (R Z704 u74 74) u94 94)⟩,⟨(R u27 Z926 27),(R Z2404 u39 39),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z2748 u118 118),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1494 u94 94),(R u56 Z2815 56),(R u1 Z43 1)⟩,⟨Z493,(R u54 (R u37 Z1908 37) 54),Z3263,Z493⟩,⟨Z759,(R u101 Z2307 101),Z3767,Z759⟩,⟨Z1064,(R u57 Z2499 57),Z1064,Z1064⟩⟩,⟨⟨Z159,Z1569,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z159⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u57 Z2080 57),Z3382,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z840 65),Z2343,Z3987,(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),(R Z2591 u122 122),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1752,(R u57 Z3106 57),(R u71 Z320 71)⟩,⟨(R Z647 u69 69),(R (R Z2166 u74 74) u122 122),Z3495,(R Z647 u69 69)⟩,⟨(R u90 Z904 90),Z2374,Z4106,(R u90 Z904 90)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2676,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z387,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u54 Z3178 54),Z387⟩,⟨(R u7 Z714 7),Z2220,Z3645,(R u7 Z714 7)⟩,⟨Z947,(R Z2432 u103 103),Z947,Z947⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R u54 Z2758 54),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1498 u94 94),Z2843,(R u65 Z64 65)⟩,⟨(R u27 Z503 27),(R u101 Z1936 101),Z3317,(R u27 Z503 27)⟩,⟨Z771,(R u101 Z2317 101),Z3823,Z771⟩,⟨(R u54 Z1083 54),(R u121 Z2519 121),(R u54 Z1083 54),(R u54 Z1083 54)⟩⟩,⟨⟨Z182,Z1594,(R u121 Z2939 121),Z182⟩,⟨Z591,(R u121 Z2102 121),Z3388,Z591⟩,⟨Z865,Z2354,Z4016,Z865⟩,⟨(R u71 Z1174 71),Z2613,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z334,Z1756,(R u57 Z3117 57),Z334⟩,⟨Z655,Z2170,Z3517,Z655⟩,⟨(R u90 Z908 90),Z2379,Z4157,(R u90 Z908 90)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2698 u120 120) u124 124),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z3209 u94 94) u118 118) u122 122),(R u65 Z424 65)⟩,⟨(R u7 Z723 7),Z2251,Z3663,(R u7 Z723 7)⟩,⟨Z973,(R (R (R Z2456 u44 44) u64 64) u176 176),Z973,Z973⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u56 (R u54 Z2766 54) 56),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2481744 ok2481744)
