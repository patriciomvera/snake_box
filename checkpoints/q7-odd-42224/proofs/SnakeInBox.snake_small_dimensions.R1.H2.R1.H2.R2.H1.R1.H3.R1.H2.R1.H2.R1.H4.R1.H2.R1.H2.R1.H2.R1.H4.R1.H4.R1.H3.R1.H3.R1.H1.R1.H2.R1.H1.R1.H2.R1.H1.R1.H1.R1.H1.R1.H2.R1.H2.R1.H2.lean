import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2353593 : Store4 := (node (node (node (node (node (lf 286725) (lf 130304007577771) (lf 140202833862875) (lf 12886278208)) (node (lf 1695903) (lf 101716906541208) (lf 139104127590573) (lf 17047289982)) (node (lf 101715094462613) (lf 7969930299079227113608) (lf 140203773386943) (lf 101715094462613)) (node (lf 106113677893785) (lf 46734747664404) (lf 3260747) (lf 106113677893785))) (node (node (lf 4630683653) (lf 7449600047) (lf 141302345490641) (lf 1409103)) (node (lf 7674638256168252833928) (lf 69823350956079) (lf 7449976913) (lf 15033172052)) (node (lf 14698143899) (lf 1925315) (lf 3187075) (lf 14698143899)) (node (lf 11476983971) (lf 123709622509721) (lf 1278087) (lf 11476983971))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 15504007331) (lf 123157382692916)) (node (lf 10182836929063844724740) (lf 35738289143856) (lf 17114783975) (lf 16913318012)) (node (lf 2214846487) (lf 15906611405) (lf 3195157) (lf 2214846487)) (node (lf 125906229469349) (lf 53332555817045) (lf 10470227992) (lf 125906229469349))) (node (node (lf 112710479093893) (lf 32988905898004) (lf 7449960547) (lf 1638595)) (node (lf 2080579607) (lf 1728707) (lf 68727664771132) (lf 2080579607)) (node (lf 1318945) (lf 123709085556881) (lf 3244349) (lf 1318945)) (node (lf 828759099802173604) (lf 1008927827197264028) (lf 1409180) (lf 828759099802173604)))) (node (node (node (lf 1335429) (lf 130304007577741) (lf 140202699579551) (lf 1695912)) (node (lf 2214731785) (lf 1556650) (lf 1135037413930598572) (lf 14362992726)) (node (lf 119309428007049) (lf 972891882211803272) (lf 1153061708313116862) (lf 119309428007049)) (node (lf 123708011454621) (lf 51682885648406) (lf 3277149) (lf 123708011454621))) (node (node (lf 10000375941) (lf 16040452267) (lf 141302345474257) (lf 15033794656)) (node (lf 10134659219) (lf 12953575599) (lf 7315529777) (lf 17046683732)) (node (lf 88521223397517) (lf 5436448837) (lf 3260675) (lf 88521223397517)) (node (lf 1351717) (lf 123159866687640) (lf 12886007872) (lf 1351717))) (node (node (lf 110511187370117) (lf 864788446912512144) (lf 1062975421309026468) (lf 139650057355316)) (node (lf 86321931657349) (lf 106115691389105) (lf 8523849851) (lf 86321931657349)) (node (lf 6375596055) (lf 1695823) (lf 3326231) (lf 6375596055)) (node (lf 125905692565637) (lf 68725987057749) (lf 105563317338136) (lf 125905692565637))) (node (node (lf 918828891648401540) (lf 12148048020) (lf 15906726059) (lf 14362894422)) (node (lf 10256777031044749778962) (lf 125907840344261) (lf 17181941980) (lf 10256777031044749778962)) (node (lf 53328528744465) (lf 1728595) (lf 3350935) (lf 53328528744465)) (node (lf 828759099802157192) (lf 1826911) (lf 1638556) (lf 828759099802157192)))) (node (node (node (lf 1335443) (lf 1062946280693907596) (lf 53332690051105) (lf 1867944)) (node (lf 5436088337) (lf 68723839311925) (lf 7449960495) (lf 1867983)) (node (lf 7969822186296669536392) (lf 1486246157188972620) (lf 141304358772929) (lf 7969822186296669536392)) (node (lf 8265006124671624741008) (lf 122609976533143) (lf 3318163) (lf 8265006124671624741008))) (node (node (lf 13221798021) (lf 8781505959783715651750) (lf 9445746397716005126304) (lf 17047060606)) (node (lf 945840594210685075) (lf 140200686117023) (lf 811091) (lf 138552827412566)) (node (lf 121506572230797) (lf 7315628109) (lf 3178761) (lf 121506572230797)) (node (lf 125905424130211) (lf 8255168603) (lf 1695879) (lf 125905424130211))) (node (node (lf 110512261177481) (lf 417827) (lf 1108016365720846534) (lf 13893107776)) (node (lf 702645114753925252) (lf 141300197695649) (lf 8523833435) (lf 702645114753925252)) (node (lf 12819112095) (lf 909391) (lf 3227941) (lf 12819112095)) (node (lf 161631296610338) (lf 139103322218715) (lf 10201235480) (lf 161631296610338))) (node (node (lf 647199) (lf 3355754518) (lf 1071986469458690218) (lf 16913031292)) (node (lf 711652314142883974) (lf 918844288368394372) (lf 69827243663423) (lf 711652314142883974)) (node (lf 10625756950164884619280) (lf 6107619411) (lf 3342661) (lf 10625756950164884619280)) (node (lf 11611234467) (lf 53332690001951) (lf 14362574934) (lf 11611234467)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 53332622934048) (lf 12081004596)) (node (lf 14026940557) (lf 1564735) (lf 131407411994799) (lf 16913129596)) (node (lf 10671595675) (lf 1925325) (lf 1157564759124213952) (lf 10671595675)) (node (lf 6644080675) (lf 9076770979996205891734) (lf 3252619) (lf 6644080675))) (node (node (lf 1368199) (lf 1369129474381430800) (lf 15504023779) (lf 12080242740)) (node (lf 46732801122323) (lf 1581121) (lf 2023651) (lf 139653010145376)) (node (lf 990879889489084564) (lf 14027432077) (lf 3244303) (lf 990879889489084564)) (node (lf 99517413531813) (lf 14967070875) (lf 1867911) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 33538661720085) (lf 1108016365720617126) (lf 15302393920)) (node (lf 810733705035423876) (lf 1153027620231053472) (lf 68727731888189) (lf 810733705035423876)) (node (lf 12819095703) (lf 1958095) (lf 3309863) (lf 12819095703)) (node (lf 1035923583015338118) (lf 123709890863261) (lf 15436283928) (lf 1035923583015338118))) (node (node (lf 1302673) (lf 101716973658265) (lf 139104127639781) (lf 1638484)) (node (lf 17593863946260) (lf 21878128711) (lf 69826371108926) (lf 17593863946260)) (node (lf 123705863954589) (lf 981902380672499858) (lf 3342663) (lf 123705863954589)) (node (lf 15771984035) (lf 105784551419033653416149022) (lf 16912711804) (lf 15771984035))))) (node (node (node (node (lf 141839281831940) (lf 95119232770189) (lf 140202833862871) (lf 1597608)) (node (lf 1695919) (lf 105565532782744) (lf 130307497500845) (lf 688207)) (node (lf 119307817394327) (lf 936859236700815496) (lf 1153061708850118878) (lf 119307817394327)) (node (lf 123705863938201) (lf 50583239688212) (lf 3293515) (lf 123705863938201))) (node (node (lf 4630814725) (lf 12819243183) (lf 141302345490593) (lf 1695916)) (node (lf 1204243) (lf 8523341871) (lf 7449976881) (lf 1867860)) (node (lf 14698111123) (lf 1925339) (lf 3195139) (lf 14698111123)) (node (lf 15235080355) (lf 119311441666201) (lf 1376391) (lf 15235080355))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 15772442787) (lf 15302295604)) (node (lf 86321931657363) (lf 35738289143840) (lf 17114783959) (lf 17047535742)) (node (lf 4228128799) (lf 14832738445) (lf 3211543) (lf 4228128799)) (node (lf 125905424130181) (lf 68725987057755) (lf 11275534360) (lf 125905424130181))) (node (node (lf 112711552835717) (lf 12349513892) (lf 4501501009324950700074) (lf 1597519)) (node (lf 5838675991) (lf 1859779) (lf 68726725247036) (lf 5838675991)) (node (lf 35736342749209) (lf 123709085524113) (lf 3277117) (lf 35736342749209)) (node (lf 792726454291169416) (lf 1135030266232520860) (lf 12080873524) (lf 792726454291169416)))) (node (node (node (lf 1597573) (lf 130303739076749) (lf 8265145767599913156766) (lf 1376340)) (node (lf 3288473609) (lf 1556634) (lf 1135037413527748780) (lf 15033172047)) (node (lf 6789122479188201341064) (lf 647245) (lf 1148553160883421374) (lf 6789122479188201341064)) (node (lf 106113677861009) (lf 47834259308566) (lf 3211615) (lf 106113677861009))) (node (node (lf 13221601413) (lf 12819226791) (lf 141302345441441) (lf 1867948)) (node (lf 10403094675) (lf 12953575583) (lf 60480387940400) (lf 123159664394326)) (node (lf 121506840682651) (lf 6241787981) (lf 3285391) (lf 121506840682651)) (node (lf 160531180961796) (lf 119311374549144) (lf 1597575) (lf 160531180961796))) (node (node (lf 110512261111941) (lf 434227) (lf 125909249589412) (lf 13087801408)) (node (lf 99516339658901) (lf 141300197744825) (lf 8389615723) (lf 99516339658901)) (node (lf 6375858207) (lf 663631) (lf 3178785) (lf 6375858207)) (node (lf 125906229436549) (lf 68725987057741) (lf 13087473688) (lf 125906229436549))) (node (node (lf 253969) (lf 101167217803412) (lf 16040943843) (lf 15033983072)) (node (lf 87421443301523) (lf 112713432342661) (lf 16980476124) (lf 87421443301523)) (node (lf 53330676293657) (lf 5839167571) (lf 3178821) (lf 53330676293657)) (node (lf 1400875) (lf 53332690034775) (lf 1278031) (lf 1400875)))) (node (node (node (lf 1597587) (lf 1062944631225090188) (lf 53332689952801) (lf 1884328)) (node (lf 5436219409) (lf 173727132655668) (lf 8523735087) (lf 1884239)) (node (lf 7969822190145161576584) (lf 1695949) (lf 141304224555201) (lf 7969822190145161576584)) (node (lf 1335331) (lf 9076798002144061571270) (lf 3342687) (lf 1335331))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 9445746397715736690848) (lf 105565196386356)) (node (lf 1220629) (lf 17114325167) (lf 811059) (lf 15302656096)) (node (lf 121506840682645) (lf 14027432133) (lf 3227913) (lf 121506840682645)) (node (lf 99517413499043) (lf 14967087323) (lf 1106004) (lf 99517413499043))) (node (node (lf 110512261243017) (lf 417811) (lf 1108016365720846502) (lf 12885590080)) (node (lf 810733705035423890) (lf 869299194036617376) (lf 2072701) (lf 810733705035423890)) (node (lf 10671579287) (lf 1712335) (lf 3260709) (lf 10671579287)) (node (lf 127004935774371) (lf 123709890977949) (lf 117657945423896) (lf 127004935774371))) (node (node (lf 647215) (lf 4161060886) (lf 1941613) (lf 17047249022)) (node (lf 963853893275631750) (lf 1026930679425286276) (lf 69827176546398) (lf 963853893275631750)) (node (lf 10625756967207516225552) (lf 14698602707) (lf 3211591) (lf 10625756967207516225552)) (node (lf 15772000427) (lf 69825498701855) (lf 15033663584) (lf 15772000427)))) (node (node (node (lf 2483101701) (lf 3154468903) (lf 53332622835744) (lf 12886310976)) (node (lf 11879456905) (lf 4362592303) (lf 140203773452463) (lf 17046683727)) (node (lf 10537361555) (lf 1794255) (lf 141304291655872) (lf 10537361555)) (node (lf 6644097059) (lf 9076798002144061472918) (lf 3187075) (lf 6644097059))) (node (node (lf 1630343) (lf 97318524526761) (lf 15772459235) (lf 13893009460)) (node (lf 46730922074117) (lf 35738356260913) (lf 2023635) (lf 1884388)) (node (lf 990879889489084556) (lf 14832738501) (lf 3260687) (lf 990879889489084556)) (node (lf 95119098552453) (lf 14698569883) (lf 1884295) (lf 95119098552453))) (node (node (lf 112710479126669) (lf 32988906012708) (lf 9076870067985174806694) (lf 15436611648)) (node (lf 1237015) (lf 1153027619828400288) (lf 68726792364093) (lf 1237015)) (node (lf 14966579351) (lf 1712209) (lf 3309867) (lf 14966579351)) (node (lf 101716705222823) (lf 139103322218653) (lf 138548666662936) (lf 101716705222823))) (node (node (lf 1695889) (lf 106115288604825) (lf 130307900350637) (lf 1867976)) (node (lf 13745371906056) (lf 127008023060679) (lf 141304358953151) (lf 13745371906056)) (node (lf 106113677910169) (lf 51132995624981) (lf 3162443) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 105785658228184424664121374) (lf 17046929534) (lf 1053937981860438178))))) (node (node (node (node (lf 1106053) (lf 130303739125925) (lf 140202833862815) (lf 1638568)) (node (lf 927837191354318982) (lf 12819194011) (lf 139104127393965) (lf 1695828)) (node (lf 119309428007061) (lf 972888033719779464) (lf 1153061708850118846) (lf 119309428007061)) (node (lf 106113677893777) (lf 1761367) (lf 3342667) (lf 106113677893777))) (node (node (lf 10000343173) (lf 11745452199) (lf 123709890961617) (lf 1409108)) (node (lf 1543675923) (lf 8523341855) (lf 909393) (lf 1884244)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 3227907) (lf 981871590655615122)) (node (lf 15235113123) (lf 123709622395033) (lf 1409159) (lf 15235113123))) (node (node (lf 110510650499205) (lf 106114751766673) (lf 129757741859012) (lf 15436513332)) (node (lf 99516071190675) (lf 35738289045536) (lf 16577781975) (lf 139654889193596)) (node (lf 6375612447) (lf 15906480269) (lf 3227927) (lf 6375612447)) (node (lf 99517413499013) (lf 68725718605909) (lf 11543969816) (lf 99517413499013))) (node (node (lf 112711552966797) (lf 12349513876) (lf 16040960235) (lf 1695939)) (node (lf 5838659603) (lf 1613893) (lf 141304224653533) (lf 5838659603)) (node (lf 53330676293663) (lf 941365585509941392) (lf 3326269) (lf 53330676293663)) (node (lf 828755251310133384) (lf 1135028616763637916) (lf 12886179904) (lf 828755251310133384)))) (node (node (node (lf 1204359) (lf 792728653582860428) (lf 9371954918371161129118) (lf 14362673238)) (node (lf 5435957257) (lf 12752076954) (lf 1957999) (lf 15034081376)) (node (lf 7969714099905612644488) (lf 745551) (lf 141304359002337) (lf 7969714099905612644488)) (node (lf 123708011454617) (lf 51682885550102) (lf 3244383) (lf 123708011454617))) (node (node (lf 11074183301) (lf 16040452263) (lf 8302034753247350751392) (lf 1884332)) (node (lf 10403111059) (lf 17114341567) (lf 1007699) (lf 15302574166)) (node (lf 86322065875085) (lf 6241755205) (lf 3326211) (lf 86322065875085)) (node (lf 95119098552483) (lf 123159866572952) (lf 1638535) (lf 95119098552483))) (node (node (lf 92919001391241) (lf 3557187619) (lf 1062975421309026468) (lf 13423345728)) (node (lf 99516071190661) (lf 141300197744817) (lf 8389615707) (lf 99516071190661)) (node (lf 10805829787) (lf 647239) (lf 3244321) (lf 10805829787)) (node (lf 1368103) (lf 68725718556749) (lf 13423018008) (lf 1368103))) (node (node (lf 647185) (lf 4161159206) (lf 16040943787) (lf 1867971)) (node (lf 118207768879251) (lf 125907571875973) (lf 140754468831452) (lf 118207768879251)) (node (lf 53330676293649) (lf 6107603027) (lf 3195205) (lf 53330676293649)) (node (lf 163830319898658) (lf 69825498701915) (lf 1695900) (lf 163830319898658)))) (node (node (node (lf 1597603) (lf 1062946280693858444) (lf 53332555735073) (lf 16912810108)) (node (lf 10805715085) (lf 173731159212093) (lf 13503584176538449985582) (lf 1884367)) (node (lf 7969822190145161560200) (lf 1679555) (lf 141304291885280) (lf 7969822190145161560200)) (node (lf 2617548835) (lf 8191327264458147414166) (lf 3285391) (lf 2617548835))) (node (node (lf 1122439) (lf 4362477615) (lf 9445746396616225063072) (lf 13087703092)) (node (lf 29138736029715) (lf 17114325151) (lf 679987) (lf 15436873824)) (node (lf 121506572181645) (lf 14832771277) (lf 3162383) (lf 121506572181645)) (node (lf 125905692565667) (lf 14832853203) (lf 14362402902) (lf 125905692565667))) (node (node (lf 86321394720901) (lf 1482805) (lf 1071983720075411622) (lf 117660629778496)) (node (lf 810731505810817156) (lf 1153027620231119024) (lf 68727732019293) (lf 810731505810817156)) (node (lf 12819095707) (lf 1695943) (lf 3211559) (lf 12819095707)) (node (lf 127005338443943) (lf 139103053766813) (lf 123155503644696) (lf 127005338443943))) (node (node (lf 1216014783430770704) (lf 106115288703145) (lf 8389501035) (lf 1638479)) (node (lf 1253401) (lf 1026932878448541828) (lf 69827176546366) (lf 1253401)) (node (lf 88521357631641) (lf 14430134419) (lf 3227975) (lf 88521357631641)) (node (lf 11745452195) (lf 69825364451359) (lf 1867932) (lf 11745452195)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 53332488618016) (lf 1597612)) (node (lf 11879587985) (lf 4362592287) (lf 1076488969238724782) (lf 17047347326)) (node (lf 14698127515) (lf 1925327) (lf 141304157438144) (lf 14698127515)) (node (lf 11208532131) (lf 9076798001593970114710) (lf 3219847) (lf 11208532131))) (node (node (lf 1122313) (lf 106114751783085) (lf 15369789603) (lf 12080283700)) (node (lf 46732801155093) (lf 35738356260897) (lf 1859795) (lf 16913301628)) (node (lf 990878240020267148) (lf 15906480325) (lf 3293455) (lf 990878240020267148)) (node (lf 125905692598437) (lf 999920078253867162) (lf 16912539772) (lf 125905692598437))) (node (node (lf 112711552868493) (lf 32988906012692) (lf 1925227) (lf 138551351017536)) (node (lf 17044108140563) (lf 1614019) (lf 68727664902236) (lf 17044108140563)) (node (lf 14966841503) (lf 6510223437) (lf 3178801) (lf 14966841503)) (node (lf 101716168335497) (lf 139103053652125) (lf 139648178307096) (lf 101716168335497))) (node (node (lf 1302663) (lf 105565532881064) (lf 139104127639725) (lf 1884360)) (node (lf 17593863946248) (lf 110514274869385) (lf 141304358887615) (lf 17593863946248)) (node (lf 123708011454623) (lf 50583239802948) (lf 3195211) (lf 123708011454623)) (node (lf 97318390292645) (lf 105785658223678075989245982) (lf 1409192) (lf 97318390292645))))) (node (node (node (node (lf 1204357) (lf 130303739125901) (lf 140202699612375) (lf 1376335)) (node (lf 1187857) (lf 12752076954) (lf 1135037413930598604) (lf 14362001487)) (node (lf 119309428072601) (lf 972891882211819656) (lf 1153061708849987774) (lf 119309428072601)) (node (lf 123705863938193) (lf 51682885648454) (lf 3178845) (lf 123705863938193))) (node (node (lf 11074084997) (lf 12819226795) (lf 141302345474265) (lf 14362706006)) (node (lf 3025491222364862709779) (lf 11732696719620923834398) (lf 7449747505) (lf 16912449620)) (node (lf 88521223397525) (lf 1679437) (lf 3252619) (lf 88521223397525)) (node (lf 1017906985415508131) (lf 123159866687688) (lf 12080701492) (lf 1017906985415508131))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 129757741858980) (lf 138550545711156)) (node (lf 99516339626131) (lf 35738154827808) (lf 139654554501334) (lf 99516339626131)) (node (lf 4228112407) (lf 8707854109071898083468) (lf 3277079) (lf 4228112407)) (node (lf 125906229502117) (lf 53332555767885) (lf 98966247473176) (lf 125906229502117))) (node (node (lf 918820095555379332) (lf 101167217803412) (lf 15906726115) (lf 1597524)) (node (lf 5838725143) (lf 178125984538628) (lf 17181941996) (lf 5838725143)) (node (lf 35736342700049) (lf 1008921229322190992) (lf 3277119) (lf 35736342700049)) (node (lf 828759099802173576) (lf 1135030266232406172) (lf 1597596) (lf 828759099802173576)))) (node (node (node (lf 1335431) (lf 1062946280693907620) (lf 1843297) (lf 15033761888)) (node (lf 3288604689) (lf 1392794) (lf 8523735147) (lf 1867855)) (node (lf 7969822190145161576596) (lf 876623) (lf 141304359002305) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 119311441748167) (lf 3277151) (lf 123708011454609))) (node (node (lf 13221666949) (lf 16040583343) (lf 9445746397716005191840) (lf 16912842876)) (node (lf 14161240211) (lf 140200686117039) (lf 1007667) (lf 15436791894)) (node (lf 121506572230805) (lf 7315497029) (lf 3350935) (lf 121506572230805)) (node (lf 99517145063587) (lf 6376104027) (lf 1105999) (lf 99517145063587))) (node (node (lf 110511187435657) (lf 3557187603) (lf 129757741613220) (lf 12885549120)) (node (lf 99516339626117) (lf 141300197695665) (lf 8523833451) (lf 99516339626117)) (node (lf 10805829783) (lf 778319) (lf 3178789) (lf 10805829783)) (node (lf 3154436131) (lf 12839492374438441861196) (lf 13892780056) (lf 3154436131))) (node (node (lf 385055) (lf 4161159190) (lf 15772442795) (lf 1884355)) (node (lf 118208171548823) (lf 1026932878649893058) (lf 2089087) (lf 118208171548823)) (node (lf 10625612834976808763408) (lf 5704933395) (lf 3227973) (lf 10625612834976808763408)) (node (lf 11745468587) (lf 69825498701911) (lf 1278036) (lf 11745468587)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 53332622934096) (lf 17047027838)) (node (lf 11879456909) (lf 173731159187508) (lf 140203773485287) (lf 16912449615)) (node (lf 1269787) (lf 1794253) (lf 141304291885248) (lf 1269787)) (node (lf 3422855203) (lf 9076798002144061571222) (lf 3309935) (lf 3422855203))) (node (node (lf 1237127) (lf 4362477585) (lf 1859683) (lf 13423247412)) (node (lf 46730922074131) (lf 1144019871287591070) (lf 67076786634802) (lf 138553498501216)) (node (lf 720662262378037388) (lf 15906513101) (lf 3211535) (lf 720662262378037388)) (node (lf 125906229436579) (lf 14832853147) (lf 15033491552) (lf 125906229436579))) (node (node (lf 95117487743109) (lf 33538661834789) (lf 1108012517094375590) (lf 123158187999296)) (node (lf 810733704834072708) (lf 1153027620231119008) (lf 68727732019261) (lf 810733704834072708)) (node (lf 14966579355) (lf 1827023) (lf 3227943) (lf 14966579355)) (node (lf 783718705347707014) (lf 139103322218701) (lf 15302066200) (lf 783718705347707014))) (node (node (lf 1187975) (lf 106115288703129) (lf 8389501005) (lf 1695944)) (node (lf 18143619768341) (lf 1630279) (lf 69827176415294) (lf 18143619768341)) (node (lf 106113677910173) (lf 14698569875) (lf 3293511) (lf 106113677910173)) (node (lf 15772016811) (lf 69825364418591) (lf 1884316) (lf 15772016811)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 123710025212113) (lf 1638572)) (node (lf 14027202705) (lf 8523358271) (lf 1144045712696787118) (lf 14362001492)) (node (lf 10671579283) (lf 1794243) (lf 3162371) (lf 10671579283)) (node (lf 11476967587) (lf 123709622509769) (lf 10201653272) (lf 11476967587))) (node (node (lf 145136608681988) (lf 106114751783081) (lf 15772475619) (lf 117659824472116)) (node (lf 46732801122309) (lf 35738356162593) (lf 16510632146) (lf 17047519358)) (node (lf 990879889489035404) (lf 13758931085) (lf 3326223) (lf 990879889489035404)) (node (lf 99517145063557) (lf 1810525) (lf 17046757502) (lf 99517145063557))) (node (node (lf 95118293049477) (lf 29140413874196) (lf 7449976939) (lf 139650862661696)) (node (lf 1677910035) (lf 1630403) (lf 68727664902204) (lf 1677910035)) (node (lf 8191210140627843104918) (lf 6510223377) (lf 3195197) (lf 8191210140627843104918)) (node (lf 6789194545579406164104) (lf 1135030266232520908) (lf 1376412) (lf 6789194545579406164104))) (node (node (lf 1433735) (lf 105565532881048) (lf 139104127590605) (lf 16913072252)) (node (lf 17593863929864) (lf 972891882211819716) (lf 141304358756543) (lf 17593863929864)) (node (lf 88521223381137) (lf 50583239802900) (lf 3244363) (lf 88521223381137)) (node (lf 97318390292621) (lf 123710025195735) (lf 12080971828) (lf 97318390292621))))))
set_option maxRecDepth 524288 in
private def p2353593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137425084930e6e05a43ce47fd89a60f8c0c28245101d159e269880307c60ffc2b385a50c52092c3fe8811103e17f411f88218de2021240fc2470bf92046314824b0ffa134c24c82d304f617f23fec299102209b431381cd0c5a1de4315456789a60ffc24c87fd103e159c120823d0b46134c40187d307c6202e04287a782320a340f881ff0f4e04da2b3c3ff09a61ff424c82d304f6168c1ff84d309321ff440f8286854f0a9c2b380748a77165429d47fd89a612641df881f0ffa0b244058037006a044c08583a301661e442da47fd903e202c01a881f09a60f8c24c8803101600dc2db8817021a0e8c2da82ad0b7e0fbc3fe481f89a60f8c24c8245009e016440ec0a1066a0f7c1db813709a6205c1f1481b830a014414082d2901f016440b8137076e203c369481989a60f8c40b880987c6200c404812b02ee02140f7828c902f0efc05981350f360dfc0d484ad042a205623984dc902706a436e47e98fd20e0a408c299055a1ddc31842878fa60f8c40480c3025e0324143801690132014404880f86820f7a406c1a90429202e26988030e35202640183e3100a0f7c1a18137100f1d341084805876e0a2a401c31306360f7a400c24b04d91ffe02c81368ffb0a643de85bf0e351fee050834300b20f923fcc0bd0b811fde15682d88e8b00dc01a85a10e8a167a3fac0bd06fd1fce04485308fe302f43c843ff87fe18023f7c439088d1fb606d82708fd707cc14447e985ca113a3f3c1bb04251f96098828e8fbb12b426e43ff877e0ffc2e480bd0dba0dfc1c181a9095a0b9432c84dd0f4311cc22743ff8cb6014c30d85a90ca2192c1df84d307fe19541b5837d05ca1964224c1bd0872112a20fc1bd087211221ffc3ff083d12660c0818d07c5107e1d184c505f61f941ef83b507660e4a1ffc3a5098a0bec1ff87e5060e1e84192841f06c612643ee839a8fcb0cec19a82fe8deb131417d843908a20e6c24686f48e330b5c16d81590e311f8e30186f30bbd1f8616e82df05fd1f7e12387188fbb03bc04247db809a028236bc3190dad1f6627087d7895a0df23eac36b07151f4e18a831f07bd1f4619183de87cf075424d845287c70f9c18b83e28f9f132427047cd88da07ea3e5c0590f92005c02181bb014208341b081f306491f260d687c783e208323e2c1f1034d1f0e0d481ad03761b7400b80b30f83046c09c47bf8eae09721b8c37107d60e1a3dec4c909ed1eee02c817f027d15be2cc856e8f73085c13641e780a6079a299c5990a651ede2608441097d1ed61cc839b06e610323ccc79904b91ece13a826a8f630a4432f45858b0a0c423d7c24b04e11eb625e845a8f5702f407f47a981fe097c01e81a903bd1e9e06480c3002d1e9602983048f470f241bf47a185f60ffc228843f06491e7e256837e8f3b038406f85268f37097c3ccc4b506fd1e5e1f4839c8f2b038c137455d848a08f404242398472157403a45378a6e01d23c9c4850efd1e461b5837e8f1f070413a82628f1b071c134457f8afe0c423c5c36b06f91e2620880f88f0f05ac07c478585ca0e0a3c1c0b3027d1e0605e83808b031214318452b862214ac2c0477f80ca08523bec2ed08951dee0f982128ef310e426282fb08ad1dde26487408eeb02f4130477381560edc09245678a7616542b34771813a02121ffc3ff06e60e4a3b7c29f05810e460868391060115ee173857b0b3615aa290c5210af60c423b6c4c909bd1dae11482888ed30b74171844c8ecf022c04482c48ecb055c1dc840c8ec70dac1c44761840607bc09f817f02ea02123afc25d096a0e023aec4af09ed1cee0c0873b0c351d6e0c081830cad1d2e120874a8eb308ec0ef4745874a1d123abc4af09c11d360f7874c8eab143c273475385f60e72143c1f1050d15f62be831082bf04640af473b82ea1cbc042823b03de1cea36ac2b30da91d46286874f8806130c283473b823604a439d474d823202123a5c1ad03bd1d261e483828e8f07c4147473b8e76005a3a2c18302191d0e15b828a8e370aa438d474187de13da397c28b051e0544397473f8476021239ec2b305111cee0d6820c8e730abc15880848e6f0f2420e47358522176a399c2910c5d1cc614c828a8e5f089c042472d88721112395c1c70e53120422347278366098a392c3bd06491c8e17d84c507311c860dc82628e3f005c38ec2dd05be0c1238dc2ab01091c6611f80848e2f06bc13142f5860e0c1419982f48e2b0dac1c0439789860e5a389c0c504c91c4624084e68e1f06f40f1470d84f609040ef470b837218aa384c27904f618ca333c667002d1c1e2d9868501091c161d2818d02251c0e13b82790c011c0613c81c103c91bfe26185028dfb055c09246fb80ea0c4429b86f98b3a15f237bc43908a502b60a980ad01e11bd61f484f28de70f641e983248a6301d401f85350b3614c2378c11905151bbe23983bf09c514fe0dc86e28a5f01d4297853e8ddb06840ec46eb82fa063c04246e985ca0e02373c16b05851b9606582648dc7016410a46e186ee12fa293c00300ea148c2ce85368a4b000c29385248dbf092c12e46dd8496097a36dc0b304d11b6600183110a4a16642bf46d786460f9236ac2b50109157629a859b0ab91b4e14282108da3061c0bc80848d9f062416c46cd8642005a365c0e307151b2607383f1053a1b1e1c484b504dd) (ReplayFast.packedGroup 6 0x27c1a347a9823a194432585198a3219623b0c5c9017a16a4328864b009e095436e81a90e3211cc3a6820d0e4a07bc36886570e8b0f243ee87a28e4b1d1409f813b041a047408d846901aa0c94012833701411c66107821503e2017c2c6c0170aaf046c14545178b52194402785570446145a2abc2990b92155c0b080bd049609b40e687a90c01155e2e48299017a092c2d486510c9e192c027879504da09bc36e80e103521b5c03280590daa197c26484f50f7a0fa42ab83c906c9155e26e837f08e60da4107828503e61c921b2c21f032a0f141fc858d0b32155c0e8409d86ca19442d487190f4e1d8404e8175010a08ec30047a783fe0a223b0c5a90c96013c3b0813e8ed3036c0e682708e3316a4328871902fe05d404281ef05111d8606180c9002e1c160f88288850f1c14143876104060a223b0c80702750a1e02c87bb0422030c06482868e33092c2d486510c96013c3b0875b03521c6412f47618b52192c027873a8eb71c143a2874d840e0a223a2c13b0e9a083239dc0590f7602cc06180c90dba005c0d487c68e0b085402c87048e3302cc3b082888e0b0854107877f00be07bc0f881f3010a005c1928119018603ac1bb80b086cb0d9402782230b52194428bc517010a090c3004519890611ec192451782a2055409d81ff051d0d961b285a90ca2134c28b818302fe1b5428c46f387d213da2bdc3630859145e1b285a90ca2013c26985670daa145a1b2c3650c01159e02c87bb0dae0e6e059881286cb013c2b3839b081e0d921cdc57b053216a43288657073605840bf841d0daa197c26484f5094213721cdc2990496195c13681cd0af616a4328864b009e1f0c36b805900be1b5432f84c90f7a0fbc26e865508e6196c32c877907351b5e09d86cf850a08322b3c299049616a4328864b009e09b42b381bb0f8605fc39d457b809e0f242bd83658eb6195c14c85a90ca2192c1b283e902ba1ef432f82b3080202143e580c30f750d962178431074a04143dd813f00ca0d922bdc04f0eb60a6412585a90c9609b43e18567839a07821a1c341068608422a5c4c909b9126605e825c886702f43df4429817a1e6a143c1f1002d013e02782870c3d0c26234828885ff02f436f428785fe0a1c02786770b5a17a4184823d048a1c6c41043098cee1984379830908f619ea212c2ad05110c2637981f30fca0842143c04f050e187a06bc0d700e90a1e02782ff09a6200c1f182870612203c2d68424884f16d41f48394884b091411e8820861316b418443ff8986142a184c4d30932091411e83e310061f4c184880a850f013c17f84d310060a1c1d683ff006e00ec03e85b70b3e02f43d1836906d616d41ca83990766130c20643ff89a60f8c40b87d304aa0c24404818500b20b4c402813705020f7c08d87c906821dfc0dd8016850f0bfc02785ad050d0e6e3bf82f1089d0a1e26983e3102e12643e98309050e201402c83df026e0cd408d87fb00820d0400b81f104210c2626988030ffa1c6a17fc04f0c9905be03a816f01af14d42cd854a809f0efc1ff8567009e035c310861d0c46171405e81150de611743cd837f070612b41b680230af6137206bc3bf01ae04562e080bd0f360dfc1c181a9095a0b9426e847301df113c2fa40d781ae09042d182410c120954122823d0312021438d8119051a07cc0ff86f3026e004c00580d481af0efc06b85ab0b62167c37980bd0f3607cc1bf81a9041e12b440a40d78312095406b828105b60b4c288860903121c6c02c83bf102e04dc14286d3041a11cc0d484dd0f36132405e85dc81af0efc26980d706a60d542e780bd06fe0e0c1b582e50d120e7c17f40d787a6062407781150e361b3c21480d681df0d8c077411583120f4c212842705b21c6c077c0510ff5013e02784d3093204542fe86230b4a0e941df823f048e09ec02980850e0a1c6407784290c4e0e6c184411589a6126412585fd04f6014c38280db05a60a64137404f822a013c12085de822b013c1208609009e08f4122811509a6126407a84330b561d12219c0850f4e046414681fd04021da43364115874a134c24c82cd0592045438d835706a610ca08ac037006a1c12027c04f022a134c24c82d304f6134c1f286d70fc51d163a286f3025e07cc146439b85ca1e2a08ac4d30932013c367842905a609ec08a4395872a12ec1cd41158c120e9406bc7e10fd61bca027c3a509a6126412a804f022a20440068037000a00d406b810c9023134c1f2871a822b03d41ec83d3022a16ac2d88745064a02cc09a86dd03520854234820c901b131417d839a822b0954269804f074a12641df82ad0e361a74264824b022a1374059813508e6203412f43e586260c6c1f2411585320d5c1a98433049609bc16580db021d013e1d2849906c6013c05087fb00b2015c1d9843305961c1408a80a901ad159e1ff83bf0ace204431085c5017a1b741bf8383095a0db401184dd08ea15ee23b857b06212046269880307c6203c408881d02ee2064120823d0b46021240cc80f1022206440d85a29033203c40c481d901e204426983e310062074120823d0b46208240ec80f1022095416982811032206e01a80390e1e16e2408c4d307c609540c2824500b2206c40e480f89a6200c1df82990ffa1c6c15685af0b6e167c2df824b04da09bc05e879b0706132427a8023032a)) (q (ReplayFast.packedGroup 6 0xf243e747e38abe20543f186fa9067038407c48318a4a1584149482f86da0df2416c44308e120ae0b382c690530fa4236850a904f066425b48258be6031c067801690470f3423b84dc90430d2c1a784168f0b11cc26d87850899207e31086fa903b1a3c37d481b873e10ba3a9c4c50ea5206602f803281bb02dc06e80f8902f1a6400a800b0026180a31ac6850c69205615282a30a6d204e126857e9023051c07c480f8a7a0a5a1e7c32d079d202e06380cf0b95124619085250a6e12442bf4809878210622c3c16b0b0d162617082e3097d161e1a5834f083514d61ae83c7082d0cb61bf832d07010f3e2958589079d0fe61d785350a2e161c2c783f906d61c541bf832d079d201e31886bf1007120427547fd8642162c1fc47fb82c6052407c43af86da0ebc1bf47f78286051427b47f381ae05ca3f2c351069e13ca3f1c49309e91f86304800b002a004c2c847dd8836129c27c444586da0f041bf42e985d211123e9c47909d518d600586348f4b19443d2475b80161d6a3d3c63b0f4d1f360b585f28f97114422b822d093d1f1e1e083c70b091eb6294856d05f1037e3d6839c814f0dbc06f80a68ecb002c3b247c386de0dfa3d3c0150026002c2d947a5802a004c00585e68f37033c09f477b818e09923b9c35d0df51d9600980150b051d8625e83928eb70054009859a8c6b005431a474d87d210623a5c58f07f11cee3ca871d8a760a641f485068e33112c223833d05e11c06260849708a11be602c820c8ce708d423a86fa821f073413880db021a077408746718a5e164a337c497087e11c221ac43509fe10b2336c24104f60b4a335c7eb00250936126824f0a491986330828a8cd3010c0504667847a091438d808502320a32332c3b7051d198e125826e88ab115425c84588cc3048c18f464b8d0a07c40f9800b0c6b004c2d5461d83de07c42bb8084802f16dc00b46038b7a18d22e5c59f0b95179e2d4861c8b67169c30145ab8b66199a2d0c5b50bcd16762dd859c8b3716842cd45998b7216622cac5bf0b2916462d185908b0716942c1457d8b5a15f2192c5b1064915a62d7856885bf00ec16f4519807214622bbc5b10aed0be61a682f8864b16ac1924015802a0c92005c00b0649004e0098324802f19ac00b46358ce2005a2e5c5cb002d187632580168c0718d400b45e78cd2005a2cec66f002d166e2f380168b3319b400b45958ce6005a2c8c603002d160e30e80168afb198400b45778cca005a2b4c663002d0c7e18f801685bf0b7c00b42e185c2005a16ec2dd002d0b8e17180168a5b15a429645658ad215922a4c5690a910c462c8831080eb164403a45758b2215da001c5950005154e2ca85528aa316642a845458b3215122b6c5990ae9157e2ce857c8643167419045418b3a15b229ec59d0abd14e62ce85408a6b166c29a43118b060c4203ac53d00e914d629a80748a5314e403a40038a52000a296c52d00050bd638e82f48acf09ec2b343e789820f9a376c47d0ef519de0298700892b0d4424a43fd869e0ff21fcc34f07f10fee1a783fa85e30b74178436786a60d9a078c03701e1146611286ec893b0d6424e41d78072075a0ecc03903b110361ab840c86f30b841bc42ef85ba0bba179c2dd05e5127e1ac849e88170d5c20540f3806e03ca1cdc2290f990d960978772850f0d5c3b240ad806e02b208ac35706a61cea077c79f09c1027614385ed050e0e6c04e8115050e17ec1cd85c1017a1b740d483650a960e0c23982e501dd0d961258719099202f436e85eb079217cc1b282a30bee17a42fa86770be20e7c28c467781c61c5407c80fb00461fca2c6c4c505f6114229dc36b01c60e2208ac7f70a2217cc1e4811487370a1c1cd809c8a470bec3d2439b8bbe092c13d82d305321c6c136826f009a073406d81df0736042a28cc7790ed21bd228bc53b00e90c56246850a850f0c5412582870b9e027402780bd06921b7428b868d06ae0d4c21885110d3a1c64332825506ca0a6428c805f051207c42c64519827604fc08d80d5004a00bc1aa8353060619da28bc1a906aa19941ab83c90f460e0c1b484ad06d60b9436b868908e6083c10a869103e2017c00b811b027202a41ce84b9089908c60ea8230890f0c4437c858a86cb02f4264824b04da09bc27a87bd0f2a065406f821f03a20d942aa83830b3a008c190c52300050c56143809d009e095428b82d305020954027809d050e145c269851905c60b7418a80130642002c2e580d5017a04fc09c86dd00b204640d4808503de083c22584868e4b010c0ef451984aa1f0c28c45178a2e1c6a143c09d009e1c94143473b885a1a32392c35306ae1c9421683a50ced1c96269872504f61822392c2db05a60ab428a4567809a1d2a143c09d009e159c169827b050d1c66152826f02921ef2143c2870e32180c3a6875b073604fa38cc6030e750a1e30182868daf0f2426e4567809e02742b3871a8a9f0f243cd451f87921382100c2010511146638c874d0e49145e02c86d7027e04ec016811b01a9027e00181ab0a3e166c2a7409d8bca095404e827f0b92013c28b87610f4e027c32885a90f4e02f436e81a90a32084c0f786d10cae0f243d4c38305ca113c32c45198ca2192c100828d023a146204fc5a90ca2192c12a813f0276046408e811b01aa00b401787a9042607bc0f98085064a) (ReplayFast.packedGroup 6 0x208c120809d02c2062407c868d01c21b5c421844508ea1f8a033c0670d2101ee30481b90b62020403d884504d2033c30e828f025a084a033c2b90c1216c4041808100f60d4c1ab83490972019c148863b0c4617b43c681c1018e033c05986850c3a1e1414782890d1a04bc09382b709f610c2033c6230c1224340e08349097209a4100806708e61db4172844a840308cc1608893053208023b6c26901661db434e84c30d121c5434243498c1216c4040807b06920a4431d86230bda07043c68721018e033c30e8577051e10f409681a703b608321a4c609069224340e088f30ede08cc311872100ce09e423985cf09be1db427184cd0d3a23d416181630ce60f34342476f8ede0b0447a869c80cf18242d8808100f60c4c10a820f11f21874422806691e7243447b8690914b2294479490d8c76243434e829f0c76244634a890f90020734245490d921e08d411b88810dbe243400f83490586198c40080a50282149e0ca852687cb11dc1f2490f8582243647a84c10d29242e23b84e29213017c09e490786ae0d64156850a91ef1e34311488d8636020418e8277111a1b94131812511ee198414540df86aa0d5c1ac80de920b1a6418d831d06a60d5c18988ef0eb5240e43a83f8920302e412e48ff80be032409f48fd819a09aa47ac35706b223d247dc16d0a5d232e0dd88ca91f306ec01482148f6706e43d948f7836607142bb41598986056247ac2990a1523ce067857681bf131406f48f186360c7418981810eb523be289818907b610c2476c2ad11d7143c284474784ea1c5a39fc6a3017a175a105c747041607c414781190e7e224430848e9819609aa473c04f0ca5239614888349153004445448e3817a153a365c36b0d95238605c832084471d1c0f8820b1122088c14482b50e7e184246ec10b01b6198a111c74703e2082c448822311b9237e28d84e6844707c40078289051e055411148dd8422237c35e420b84161c123e2c1d30f891f2614c82c08e7f003c3e482430e7d22460da8891042508be11782c4912311ec46e422f82d60b0439a85c6841707c4007874700ca016400a871b0daa110c1478155056e2244117820b08e1237e242847d0029237624180148447088c33382b691b7139c1a084e891b30014007857c8fa30c643e84747823a1d1a46bc0b70f852356154828c91a70f6c27448d186d20dfa0eec43d036207740d348cf83f20a3a466c11d0275232e02f8214844313dc11084f283ef07dc14448c983de0832463c11d051501560c28055027d0f961e584e282e30f9408a40d781ae05c2462c1b3038a180a3e2c441035a1f12461c11d077921a61a58868814f02dc0534123801a048a429c44310a5122e1aa835908a912262448319091519ce11b86728fc71f943f14205869608121fcc34f07f112461a8849090db0d4443640d986960362460c69b0df522fe2f586fa9093133442440a784a6029a374c2430dd10ba621c82e89017032c4054701887e1c023b2c6230ec922f609f813900be046c2ca44a78d3a002c25348078522201c36248bb819a06fc13348b983e60a3a44ac47d09cd129e34e801500261652102c4a9094d001e02b80070062009c0fe8205051602841a3812b02491986154828f033e07ea091c1230022001c1918661112a0a3a45bc091011e12aa449c4b9088d1c9612388928dd306ec3924437886e12c4374844a916b091c02181e89167046c09e48b187de1d042568386915f176c2e382910b9122b626484f2915717d4067889c91530de425f48a7835e06fc17048a5818e099a451c243008606ec0f448a180960bb4181489f835e06fc2ca489d8b32031c2fa489b877e13a244cc48d08a9225e17d8304912b089c0fd4815902a14dc1f984f6912701440f444a781b2129c231409b83c2026c0f247718872070c0d882df08ad1d6e2f6875a829b05343b84459898a0bec22c478587921e8c44484ad0f0a147a379c369095a1bcc1de4891844e08ac0d3488f836e098a446c2770e2503c61928013002a0b8416f85a10806130c1ce8393074203c2445c37701560ef2444c79f09b9221e260849b055e1412442c185110903ae075810a910b05dc042488388721de40eb858c811b0234044841a9103092c12d487f84961e522c5c58b07f521f607180fd02861e5243dc15b01e105662018393072a0dd407881590a0d21e61e4841890ef214429b438b896a0e2a43ac0b701760c82439c29f100121c61e184cd09c1093616082c7044a0a6c0b686fa816b14dc2948321049a02d412e486f88ea21ba339c2350ce61bec437c4cb09bd21b6249848f0df521ae1b580bd0f4502a61cc839302b602a40784869894e036426784f490cb133c432486786d60e1a150c2a1046a0b12432c4d10df5203e40785368ee700f411981de81b30d7c3b940d381a6001c06c4863836a072436648618872115a42fc1c10f65089614e81650585068611281a090bb008c3c0485b8aae1c1430141a1834207ea42cc24b053e09ba42bc56d0afd215625784f490a707e40d3485184a2094c190484f8992213614f84f690970fbc27941d7845a075a424c3c509c1211e0e58582908317dc0678840908b031c134484386be05a439b48418bee031c2ce483f848a1b8a41ec1410292106241dc0cf018e16aa41cc0c7019e15a241bc0bb0a49206e201881a906b))) (q (q (ReplayFast.packedGroup 6 0x211a024c049019617f41a48067125a1642423c29f09ee1d7427c84ad099e134413688ed043e0efc20b841906fa0ca447d858485eb0bd40188304836f09a40db884680930a7c024892f9262182a024c27d125e17fc42c834901b618142fe80670b22032402481109213032448449278092249a1a4c0c306911cae21c872a91f7059447d49338fae13d2427c3ef109d24be497860e9263215c30648f9883223e420b414d80ce16a41a485e70392017c1098215027e04f40f7814c869303b440c42b786920be20a8c151056d23ce194837c83af0474479419d88ae11440ce81d6925f1804305829f10ae18341d18604925b0714134492b891a073422a485791621d041a682f9099e134442b8573078e157a42fc05f10bd1f2e02f813f026e00cc1db87ca92530c84428836f04de02941bf481986ea2062493c2ed0f6307243d849218a362482492c8e50c05248e06485e692431c44346c4e911b61a342734907887e241a48fc3bb06f1243e487869e91eb046447a491d8c8e237c41a480987da202248dc287081a0ecc09c4919835e06fc00b491381922462488c911122524660618016922f06bc0df85aa922b011c06489110216244e0ba8084922301340bf810a921f18fc47286b0921b178c47285f88ec305d43b048f1865623c2208c4110585241e0f98470920b088420c84170fee23e6048816e91ef0af420c48f582ea04da3f1c3d50fc51ffe006811b0ffe0212479c3d5027115d606485b28ab315d42ac48b187de219a3d6c34d0f59215e1f7874111621e2c20b84cf09a20be4194885691e317bc41a85f891df0efc476c51b09d123ae02f85aa91bf1ccc30c48a58bfe22661488614912f146c388489388f2237a448c1650831223606180c90c05221606180c90b4121ee06180c90b55217e09f803307ba0bba40cc11b01612016017844a8edf002c00a876e8fc70f7400547df819201040bf810c8f970cec1ef47b5839211320bdc18b02f602123d8c0c910311ca60de87288edf004c2e5476d853608d4160476182fe02123a3c00b002600542cc466f83e619ba3a1c805118503c600580f08e730c542554737839a0bdc44c435989d2236c27385fb06b218c239ac7350b911cbe24280df87ba037a38dc50d0a051bfe07a873f04b91bae1cf82fb0ec2115a22dc497087e116a36ac00d000a1672368c65305221a9a34ec4790899053e09c813d029e02540c846998a221d3a34ac00b002600542d046918026002c00a80168d1b11e41ea87648d13004c00a859c8d0b004c00a800b0b3919ae148825c8ccf00dc01d83988cc31ae41ed85fa8ca313a423e83d50c6918ee43d83928417046c2c4406780ce082a311c0670fbd187603388908447019c111414d80ce0532078c06701e1182603388848017019c005401380ce004a2f6c0670cd51576033855c8b9f019c333401580ce00522d8c0670da915e603387388aef019c3da44c780ce1baa250c0670e5d122e033871a810b019c04243ff80ce1b421f0c6c10522196a1b2c04b05d6225a1acc3d508fa129a1a1c065041a0d0c016813e86af1ccc30d432b8bf20a442f2431d8f621b1218dc0bd0f0d0c4e21c87d30f95065e1e9817186e6230a06fc51b09d9020e31288030d45020635684810c4d01ee20c832b0835019e18e80df02e218ec34283bf00ce1a64304808301020d5c1ac8623037201ec13484e501660d943c8828b0d121bfc15b407b80ce1a6418984e70c120c6c0418081037201ec13483e106ca14343a1417181be19440b8868912220a641ff829f0d3902d624c8775096a065c1c08023016a113e11b882a87ff0d5c1ac83fe82e3019c342869906d6113c0b8837c889f188c17280670d32182434881bd0902113a1aac237058905c61df81710c450d4e07180f8863b188c033869902e3200c348411582da08dc16340df80ce1a641ab835901be23b434e40df822a05c4344831d0c760a64331880101b6073406f431d8c120c7413a874704c61c8413281bf0cc202ac2bb417180ce1a641ab83530942045414c868d0e820fbc25686950712038c2e7888d121e18ea08ac0670d320454245869d02e20d5428985b1098e04521aac355098f131434a43558af21a34245869d0d120fbc03386990c120d541ac84e9077e10640b082d705b2076c22a84c68917019c34c835706b223aa0b8c31d051205c40d0848a822b0454245c48b0d2905c60b8860881bf037c34a45b18d12173c34683ef0a761a122bcc0671209128647785ec869314b42bc4201830219b208ac1150c120c7414481a102e323c43364115839a182418e85cf022a1a24071827104960a2431d81a104ea1c8208ac35506ae0d6408a828b015a05c41ce84bd0b1905c6033869906aa0c6c040835306ae02b41ca839d06ea049447783ac822b14641444067822a1a7403386510d2a130448341158d0a13bc26982010a2a0454215869100ce194430485b10c46090404e878f0c75045627784d304021454033865106921a1434884ef09a6080428a840f00ce1944304811502e2013c31d8275094112e6120809c8403019c3288609040218ec13a85ed0d2212860e0888f114a217a1a4c1890bd9080626486850bda080403386510c1216c43118241013a0b540b0818905321a3427a86d709421cda100c4c900ce194430485b104f6173c05e85ed0c46) (ReplayFast.packedGroup 6 0x1ff218dc52d0b25000e47780490636000c2e883a7853e1b9a001c31b0f3202f4001431b80920e9c2e085e106360efc40185f48aa7065410b879c863717bc18d80db017a05ac3fa84190f220da41f485f10bd21d4c2fb43a791de0e9a293c01b032a1e721d3c049043e0a7c43983a702d624842eb43a79042154a10fc4d107da23dc27b406f803e198c052821e8093012435c806f0d52149c32483a70c2d149e32f86c507921a6c18e824b12021e64440851f0fb2089427180bf09961334197821f0abe093414d82bf012614da1d3c2790e2e1c4c44f88fd0b290bbe491859481bf01ac3ea406f80de012406f85fa84cf0bac019421f85820b0c400808f042e149a06fc4d30c62088c0a885950376017c376821f0e5e129a037c0490c2d01ae2b982f8809301ac06f865700921adc34580f50be601bc320827901962214314406f853e0a44331806f10e505d60d48880821309e408440df80d6037c2f9806b009218a4029815100ce244c00b81bb00be1bb401982eb0d2204741ea813c81bf01ac02485f30c5205440338913002e011c0dd88fb00be00cc177833d01bd05360628266822310ec34e41098e2e1c4c45d801680df0b041618217011e050406b406b809201ac03786530d4e17bc2088291020718f4423862480df01ac0248109020601bc1d385f1121e09e4065826b0372189a037c38501ea05340ba872104f206e43d8826b00a602cc08887a3079212d40374175853e23c447288590b7a215c06d80470192017c0dd87df02ea1f2a0a6c85f10d104462fc80cb04d604440d781bf01da180a081c1030213179408487090c66032c13581b90c35042632e83c90992179432780f5120a0fbc32a8349029a1962081c1030212213c39b4885837209aa427c3a7109e17c4423c279108d04261d1886902121ec2423c1b911d11ec639081b904d6032c2f4472181ea191c2f183c9108e12d41a4806706fa16cc17280470f62190a084c279020a041c08485e30e420d2403385b290d3178448e8869019609ac48e81bf035e0d242c1486984f22472081c255121a217c4428857000a011c064805f0376040c434488584aa0e9c487486984aa243442f872110ad217e472862e90af0d2403389248e4306ec3e5421f823a0f54484406b843e0124390804900d6087c329829f09a618f433180db0bde18940a882230b5621ec00280470376017c3ef810d02eb05840ba82c5010a08cc464421f843e186c44b8658843f087c02480d984f21c4c38b80d90b3606fc1314847874e01ba001c3a70496097405f8002843f087c30c88970c8501be14f8759104201ba2a9c2c50aa61072037c26d00de09ba410c3f311212056162841d043221a22a9c21710d1087e14f806b09a6012407a885901b6087c1d386270be2088c0a88553104222142d08003008e06ec02f83bf021a1bb409e8161023a0b1400582330f25087e1c280f5043e154c41088ef00070a7c1a8887310b21f0c41e80e90006151c0e785170eb305b416280938126107210fc8930c5501ae024806b043e18f4390c2790e2e1c4c2d5891711f9087e0358049043e1c2431987170e2622ec2f3421f843e01ac0248759074e1c8431f4759843e01243ac872184f21c823acc3a300d618da39bc627074f0a7c42b421f80d6012430c82790e2e098c0df8265018a160a06cc2790dc901be1a8806f06fe12b41b784f50a8e087c28b406f86a2029407485430a8e14e428b80c1043e0084499406b89a6012449b806b0ca6216443980db039a17bc111815110f616ac02381bb00be23ec01986ed00de0e8c46c82eb01b218d40b081d680df06ec023805f00660014423885e80d724dc269804901ea1d64327806b074e195402983ef0ec6179439b80e7054623e41df822302a2179c0dd80c900be242401986ed023a0bac3d2406b87461932001c52d00060c842a380e900de01ac41e8815099e1f1a3acc0490eb20e9c14f893710e6073442b88d989a617c446c82231109236602984d30be2088c0a885a10376017c01986ed05d6079434a810703ad211e083891105de08ec3c9475987460e1449b84d3009203d442c887301b607342a985e90eb2088c0a880c90af9208626980190bea088c0a8859886a30d441a784f88eb3134c2f4822302a223642be80470376217c08387591221154e4398859053e092c2408821032a211c12e8225017e02e407481ab0aa6151a423c25909d60efc3e1883d070603a401189290a8520864398859053e092c12f80bf017213ac1df8821107a211c07483ed0a86151c47081cf0a2e05b41628869083924de49b86248e6f0fbc39b865a926f186c14f89370746187a449c5e111da0f541ee88930ec924de42b8626926b24c404241038206041c488893184762322024c0490c1d199609b813900ca080c33283de824b0a24092828e8fa71d943e9862a909f191c427863e81b30fbc14f884d095e133c268826d0d9213e420d821f01b124be0e286cc8823132414f87cf08222132458c86d10ca13d21b7c36b06de03a23e1c0b90f8504960aa81248e6f2004458873709f10546061811b0aae0a3c0f981ef02a204dc09c806507aa004a491c11b1172004a47dc80307aa0f7402f81c90dda002a024c0490c01053632e84c90dae11cc41a804f06ae053403389228093177c14f8049125d211e14f84f906a2)) (q (ReplayFast.packedGroup 6 0x17fa402c11902750f3e1e7829f06a202cc385c2690847070438543cf853e03dc00183510166177c469889f1176108c0eb4351812e0d541a88003081e03dc26983ce8b230e7c40643a790aa1e52057c0af123d0c5e00580150b1106c62ab859c82a309a44028718812f0e9c277800301ee0ae4419818307b6054418b862d0c56187c150869100a6075c39081230192160c0d881d300d2025c0f141518bfa054403388ff0b2120ce07b87d38bbe17842fb849388b217d21d3c5c101ee17141d385d6862f0544033880311fe166206bc4930c31023e16182c1011e035a037c25900dd001e18b800680f302fc470400780f2001a3e7c06711791cde00289148a470e8c291473387aa200a2bac0cb0ae9116e260845a89ef09dc47444938c86191422cc4390e510fd602681de85431f4c348862a844717d440185e081ef000c20783f50d2e088c07b80bd053e0d541e740b5817a02d207bc3f504461a5c14f835509ee02ec07b80e30f2a1b1c257885107ee13d4249853681ef1a5c14f84f701761ccc1aa845901c203dc150880e88b31b0435884c504e6073422c473385861db43ef80f70dd7214413744f786aa000c20783cf879e058c41944598d82000c35884f709f2123422c867e89ef1ac436083e90dd619fa111c3f509ee000c15c85db0e6e191c3e787330656060c111888d109e1ac44488603008e06ec02f8033027e216617288ec909f22340c183a10692180c023885901b604323e7c29f0d2e216416186df109e220239bc4f707ea176c360862f037209e43e2826b019a031430143f587ea193e1488555853e1cda251c23b01090fd6327829f09921f943de882309ea123c24983550f9e02ec2aa83c507ea137429b84a310a20b1407b826e8f9f1fec1d786fa86ab059c1aa477581b61f52327c4f7053e1dd4327473789921cdc27a47758006132427a848d01b2178c30c86450306019c2ba8893077e0f4c1ec84dd0f4e11cc48347379156137a327c4f70b82171c2e281b900ce193a27bc7370c290f3e27b84cf09a20f3a27bc4f509ee124c1fc43cf895a0f3a39bc8e5053e181c14884c90f9e208c1e282c105861fdc339443384ba10cc25a83cd0e6e21743ba48e591ca1852476c3bf0f15239626480030bfe0a7c27b83e9113d087e2e285c1043e1e32471c6e10b652336241847b0f4d1556247886d0abe03842aa88cd04dd1f7e0b187de88ff11fc3b248d987ae121427648d788fa0f443ad489f8bbe227c45d81b307a60ddc46148cd84e609440e848bb8bbe17f444f87a90366217c459806512451b562fb86d50c5922c6142813681af051406b43ed87da17e2455c4a3058121063d4889f108206ca44fc7a904d122762fa862b00ce22ac13481c51082166244bc3ff0275224e033813f0272017c08d85b29123046c42f8138910b231c40b4841801a221236ac0670daa210413481c50b3a221608d885f116621ce09c886980b2128242fc3d307b2248a42bc5f700ce21043c6484f828201ba39bc86f0e6d2136005884787b204fa2bac0c30ae920d626484f4904312fc09283bb051d20560d78602902716440cf82889013021c28b41b383661ff60dc81af037e160a0d9c5fd038a06cc2c847b182ce0fe2001c21909de0ae400186410c1e18a42f981b90f611f7e0b385368fbb0a0c132414f84462092058c11b029e22cc058806506ee248a3d8c067104a09a23b9c2bd01f11d66103828c8e27008c1c1402b80560bc2327c80b04d1086627782b9043111de13182650ef600b40d9860286bb17d4315806711390866024800306ba0a7c10c43ed818e033c301421f80ce202a10cc21f02d6086426483c909ee0fb4327421982d61a5c10c83c707821c4a10fc5db09920f2441a86d7043e13d43ac882108ed193e410864e8d230f743d843cf879e1e7a1aec77306ba18a42f985b700ce23b42a9882507aa09a43488923125d1ea62ef85fd00ce031c06785908f3b03fc00e83828ee70a7c3b980030a36226c269821982d610744108759058a0d44161879d09ea0864407479d895a23cc26784d1052e15942c2435d800619043b9816b101218e41ae829f0e270b1411b871282e30f540b847738006012428d879d11361dca3cec2990516139c27488db076e0c243b747738ee60dfc256836b09ea174c24685d90bae173421c858c8ee702cc2eb85c704d2071c2e24003800601242e486570ca61dcc3ce865d017a06a41e484c90dae11cc3d4479d8092195c2e488e30cb911de23b886c8ee7000c3b986530a36226c3ce47738006194c02485c908520efc3b947b188fe13aa3cec0490b9202f41c185e511da1e7417281a9022219623cec3dd07aa1e923b9c61b100619623a9c08d01f91cde3df825d078a204a39ac0670b6e1a4449186ed00be1b32397c47d03e6083a390c3d511990d761e3835d08391c4e15082c511620fcc3ee47098876111a2a9c3dd0823121427543a789a6088c40188fb07ba0f5449185ca8007000c1d386a10da2104435343a7800601242a983a705fe17521d3c3a711ca176a2a9c00304aa012439a8291017a1adc34b816b0f0e03fc384825700360a7c136822f0ece154a384c0bd0db9093e12789008c9f205427a400380061a84477864e8d3b03fc3b982c48c9f01242ea80bd11ae10a43fa8791070612b41b6802310e62164070884d032a) (q (ReplayFast.packedGroup 6 0x191a0d1c1a31151035e01780e3053a0a6c14c82b901ea035c20787630bf2155c144848704d202cc3d880f881af00bc071829901ea1adc3c385f90166155c13480d70491121e0cf80d707da1f72219c05710b5102628688d2862b0db41bf420580260c5a0f6c5f907b21ada02ec05d053200bc323863f0ea219040b585ff058e08cc30c87050bc6155c2d9805f0376232c37684850f4e07ae203817080eb01d42ad85290a6603fc10281ed000200fa02ec31505320174355829b053a0a240f5816b0d0e025c163860d046e189c0dc82690166081202ec315005e0a6415c80f5051201740b587cd0aae0c0c0cf8919104a1f72181c269029e18a202ec29905160ae407a805d0506099413180ab005a204a02ec05d062a0a6414481eb01ea0a2c0568303012e0a6c14e8267058e08dc10280b304d206e40d988190bc1081628b858f088a03fc1fe841b0a6200741c084ad09620812181c5f30aae231c48c86290aa61cd202ec315005e1adc0b5829905121adc2de84c3057214742838505058e18541f48407081211b41148233102e021424e862f00ba06e420d82150cfe0d6c19e805105f60c0a18ac02f05320c54022c6b10a1a236c27384e9051211a40224315853200bc3a7850d080603d414580ad0986142c144846d045212742c8867e857706e41f6826884930ae4141838b04d501161e88694805f025c01780450c92025c05e84d305720c7434d84328287050c40841f5828e052c3b1412190921b62017c04509a60a6415c81f5057a0a44017864110f20fa4090806b89821912017c04503ea0a442f184d311be019c14c85570b66169c15e802f0986231c144863f03e607bc071800b07fe1bf407c402f83ea0a4402282990bc6134c46f80670aae16cc2078639057a0aec01784ad0996133426b84d906fa01ac31f80e30ec6121c1f483290e7101ae2018315105500be14885e309a6237c03385570b660064017863f06d6038c3ea80f90f3a01aa017c2910bc6134c46f80670aae16cc02f85a70572100c285848d105611cc32181c9042608540f981ef07fe12740178243114900be02f81c9042607bc10a80850492046420f802f026d20ae255835b0c8a2294321863705f622820fac04505360a7417f863903e91e7643a819b90a2066c25b479b8d0e1bea37ec3d910e5161e30381f591262124437867310561bea022c045053207d4133c5870d1507d604b869b069a0d3c433868709860c3c186830b00e601c403684030a16207c2f585af118e155c1458289023208a4236808507fe1c1402c8839109a15a208fc3b90df9015e067892c808b0a6404b828b0512015c2df86310bf61c140f981ef118e155c08c8595094e0214067805f038a01143404057823e015c26085f680af227c02b8299081e0af426982b910f20fa40904045808a099a08fc89f0532047c382855700ae0f2420782bd057203d443c83e903ea130c17586b984ca213c13442eb8166033c3c885a083eb134c090c51d0a0d047e14c889f051604642ab811700ae0af415c80f505360a74090811f0792003c0c98085010e14dc43a80a70f3a0c82090c55705120ae407a81f5023f160c067826504d206fc14140578532025c14480570b7e1ae431885fb0e0a07cc0f788c70aae165425383ff0f35015e14c889f05120a2c15e809701ea0a6c14e80ad108e17842f981f303de23842f8836b01c6015c00680a3023e021404385170b1e1d8c1fd882f11c6007407e4057913e211c14c80f5051602b42f085f3051207cc0f788e10be2038c1b58705053a0a6c08b82bd012e166c0028019038a015c3b180a711c603e407e8087016600f404280330bd20484175875a91c3130c201850b093a23162c885e8908f0a6442380f50516049c2ab88c488570ffc002803b0b42100c3a7842b0729211e14c889f057a238442348e38a2e14a429b858f0a4a21441fd819b099a12da470c0e30aae03d407c80b3118b0ae413282690ffa0a0a423c28b0232155c46380f5015a0a2426982b9118a1c140f981ef108e16dc4128017010a07143e5826b00860a0a423c0f107b20194423813f0806033c16f83950afb0e7c2be48c58c52189c26184030a1608a4236839b0eca003c1ec808506c210b41cf861e917b033c2c448478b421a540678846913f227c14d88ab9092059c0b188aa9167072c134479b87b201943cd48b1918e155c282828906f20e6c0d284be915f11b40d04487812e0a7429d848707f5066e0cd8270915721bc44986fa913f0a741638897909219cc449c3cd121521ce05980bd10d3178c42ec8930c311f963f284c90d2d018e0df826880af001402b8063010a04843ad4555801a031c459886911210cfe439813c844f047403385a7097a12ec47188c7051e017c113889681a3002c00980d080570cfc015421f80ce1672081c2b9043e22ba001c003012e17442f7818310ba025c30585ef0ba20ae42aa86d10205155604b85550d4d21761ed862500ce21ec09f889111d520be1e2882e90ab003400285ca800713bc15c804900061742427c1b9050520ce31680671246167240ac469051d20360328896879f016445886f886a3038c1a843a780ce20ec3c6438b918a18ba1a8c38b0f290b7607183a7125609ca018c03105b9035e0df8814812f0f3c07b8097053e0d4405e80d7079e025c14f8351017a) (ReplayFast.packedGroup 6 0x14041b08099040a04fc09d81eb019e031c142882d0d9905660c8806700ae035c16f857d02b106463a782b30806140c0cb819f07fe16c40c8843110360d8404c8205027e11ac06780c7097e0bc4453844d0c5507ae2338815015e12fa0cfc00d000a003c2c1403380ce169c2ab8289118e0a2c2d981ef03e61e9c08c805f010a090c4658337067a19a40938032822f046c42f855712460acc40640f188020f4c11388c28087177c42085fc8067010c0dd8032805f025c01780f10c921a6c08b40f1805e025c30b802f012e02d62fd86310372019c02b88450b29017610b82c0808b0e7c2bd402f803200bc022805d0a1a1b9c00c868b0169017602280bd005e226c3cc4045808a0174078864080bb01142f18409005d011600c8045033e011400c86e7005e134c345860f00ba1aac0f586290aa606e439a4045805e143446985eb09a6017427485f107a2130c20182490e3500be01780450c8e1a5c08bc019016b0b0411a82c302c602d2022c02f05fe006431c804481af046c42f855480a316d403380570b42031c448855705660ffa017c02f00a21a5c02ec0e300321d8c3ca827305860b04128821702c6059c0b589030fbd01460178019012e0b0c160884902c6059c0b580e306a214ec139834d07f6085c338402f803200bc02e847301ae13fc02885f90d620b0c0b586b7032e18bc45d80670575014600c811709fe006416182c11092138c26f816302ce08cc1e684af099609b40e68217117e1e6c37d881f032e16bc2d888bb0cea2274028870e81af0acc00c80d70b7a17e435881910dce1ada0c8c4c307fe100c281819708ca081419b83410861035e23980d70032045e13380f10b6e16c416182c11092138c26f808702c60f3425784cb0f721bea06bc47300320b0c160884909c6137c0b0816302ce0efc1e684af099609b410b88bf0f361bec26184030b5e140c21881970b6211941b0820480bb00bc00c80d709fe01742de85f90d6216c416182c102d608cc0c886b680bb006402e8117033f1f341614117803203c42db85b105860b040b08233022d03c600c86e680bb006402e84ff056a006416182c11092058c0b382330eda224c43785870f36207c0dc81970efe083c0f980f081af006416182c102c6035c2fc85eb112d035e00c82c104660b0c0b580d70b7a1ac435b85b1080606460cb862f0a7e22ea06bc019058208cc161816b02c2035c2db85b1022f18a403380590dc62094369866481af006416082330586058415a80d70b6a16c4313806700ae01642d086d310be04ea06bc84900320b0411982c302ce058c26184030a06065c449876d10de161c40f81b90efe083c23680f0805f00bc00c85f900bb17ac022c2c3058208d4455402f8aae231c1448019005e10cc382805703e615a42d084c3040a0c9c16182c11092058c339402f80320b0c16081630c5e188444b40198032025c01786c5008a17ec14c88c7061216042534045808a0ae400c805d015b103c28d405d8032025c01786c50cc213aa022c097003200bc1ac86c48033017402280bd06a60062053c34d069e219a00cc01900bb0af402e40198032029c2f886270532155c03385a111f61ab2053c0a7008a0a6400c8751098602f414d829d04ce1b743d5801b01ae0a7414d8299015a1cc206bc53106be10741df8222815b0a2446381190a62021c1af808d083a0fa41df850b054208a440185b90109029e14c80190ea2011405e85f30c521b74035c1a90aa607ac39a405d85fe011200cc045017a0ae412580190656097200cc02f008a01ac071824b053a0a6c34b85bd017a0a6415c805d0d6e05ac12e835705120a2c42d81ef023200640428087014d01ae05e877305fd01760178045049616f405e8299057203d412e835705120a2c2ab870510b607cc0f78119015a10ac02f8885010a18541b082430cd101160c885e3053201741d8819f118e01141c2828b0232102c0c88641057a0e1414580af118e0a2403581170a1612fc275846d0452069406b81fa833f10241d84191808a01740cf82bd05320a2c15c80f5032202ac1348265050606e42f0419f80ba0af402282990aae064607180f9016606cc134411f86be107208bc3bf07ba106441487a6808b01142f1829900ba01141458289053a0a6c31c85a7005e046430c829703de158c4048084808b01142f883b1008a130c14c828b0512045c0c881f303de06e413480ab023e142c249849c8323187c316862b05f61de421c88af08a1045e30986110e5617f2022c0450986130435740a78a6203fa022c299005e0ec402283b10532017415e802f05720a6c14e82670aae0c0c14488c70516046408b80a7032211b4114849d040a154c1cd800f0326067c3db808504d20da404380b303ea14da0c8c28b0232231c07a850b07d210641df84eb061208141a2880f010e02340c8878301fd018e0d281fb00fe0b8c45e80628607183c48c8302808b1d4402243b1805e17e401783b10c8d07d60fa832087630a6401784330c5d07d607f801d0701035e23284850f4d017602e81f501ad092646d84e708ca08120fac2490a1a113c0fa802f012e0a6c07182670a7614dc2978593076205ac3c380fd017614c21d8c0e306d60fe41fd80bb07621e72124c2990e3a130407184e70ec60fa428484650ed61272102c3250409035e02e802f01ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf8443783c90a3e224c08284e282431ca43164117900618b2082c3c909ae133429087d90ad603bc01082e68203093c09040f180a60792076c10502020e62073c37501da0e62072c2db05aa062c24540dd8a1e13a206bc27104da051c07440d18b52169c14885bc816302ac14540af87de0e3204dc0970ba102660f985cf0421025630481ef11a9022e260845280eb0dac3b1838701ca0ada035c389070e039c3d6403f8aa61944273403388f61c22017c1bb0065006604d84a303c1002604b80090c2e002404b802f007e192415c831d003205ac3308806803300fc15c80f504fe025c0048649017a006404c405780ce1ccc47d82ee807f002404b85fb0012025c15c80f5007e1b1431880670aa6015c031859501ae02c41ea892280c7033c0638594807f025c00480f5057218c401f806701161ae201fc06701ae015c2ca4009801200fc03180750f99018e004806b012a0064162823506aa018a04ac03f001201d628685e111b213a446b84e680d7006416280f5057200fc03585e10d7202cc04a8237046a025c13380f901c2038c03a4095807e17cc035c009007e0ae407a850d09d2139c46d83d10bc21ae423e80d0807f002400c82b9007e05ac04a80af0c8202f443f86dd0c5201ac35540af8812002204ac4d301ea1024314814f0d7100fe04a8019058a0d5411a80ae8037006c01f40af80121024031c01904ce018c05e86630f56200429386dc80c7099c00c84d3005e190414b85610ac6145c07080dd04de018c3c34095801200bc204825509a6006415c80f5012a019c14b85630d7202cc41c814f06aa0b143c3823501c2145a04ac009081209542698019058a00bc00c8235046e18a431082970ac2158c28b80e104de1e1c129806384a220da004c02f0572002419585f90bc2178c00c85df037202543e685f3058a1b6c03140958bc2178c0dc86db005e02540b381630bd60064057827304de03ec25784b3096a094c128882306fe0e041e284db003a1b6437584910fbe086c23140af81b6038c2f88403015d02562f185e103721b6c00c82c501fe03e43b380db01c2038c2f88403046a03c400e85e9012a0e02078c5eb0a6102be46285f6812b0da41cf83968013002412a802f114a00bc0048291012a1adc0b580bd04aa006415c80f504fe026640086dd039a06a434e4095805e002414882b906ae02f412a801901ea09fc04a85bd0b620ad4159825501ea21fc40086dd0d6207340d48403032e1ba4019811701a902560048255057203d413f802f06ae0a4400c885b0376017c49885bd1002073437481f881170064059882502d6018c162404387b20f4c1924033810a0ffc12183ce801300bc00488a50012010c320802f11be00cc32383c902d600bc46f80670b4e006415c80f50b6209fc117841d00c602cc04580db01c618fc40c88a30b65022e13784af09521b5a031c3c9083a12a44444043801200bc46f80f1114a019c2d381170b66017c0dd893107fe010c2d88032808706ec02f82430dc619a437c846906c21e9a004c2b901ea0024021806700ae018c261809503720a0c23b877b04ca022c00b409580ae211413480170c06022e1e482ea80c7010c15c80f500c61f7402187a900c7015c03381b9108a09a42c4801705be180c059803702d60f241bf82eb10f20da43cb4043803218a40b580430986189c07182670f0e03f4364827304de0b1405d8767042e21da021c2b901ea018c02187dc80c7067c0218269035e1ff408d8557051e0acc2d8805b0fa207ea02dc13d012a04e2021c62902d6067c00c80970166033c063858304ce0b143c380ff088a08cc04580e1007a010c1b484b5097e09b40d2821705120a3c29785b1025a049c2c980a106b6106c07183fc808718a43d1862e801300240214051911e18aa004c00909821b52004c051033e00241ec83d3040a07d406780c7025e233c2c44051881e006404b80670372015c13480d70c0622f4059805b00a20bac071853b0f2a1c541e280fb0ff607aa02dc03700ae035c03382df080601161ca839f0b5900260ac819f0012011415983ff037e05640cf8009019e031c2c481af00b60c8c0d1885280b7067c0ac80090c4e01142d882b307fe03d427f84fd00c60d8c02d8205023a230c14784bd0342114c316405b80b604fc09d80b3019e031c05787150b1212fc172843d09120d1a031c3ab032210b404c813f0276031c0ed811d062d01162ab8289118e0de425f846f00c50026201800903ba0ffc02285b103f31bc404241dd85660a24114850a8013100c0cb8009056613f42d883ff032208140ed81bf84d204e40df81af0415076e06780c705e216240d781f9088611c4225848883230d8402d813f0276033c06382850b1206bc38b8191087a07740d381db01410026201819705120a2c2858229115e0464236839b07fe0214102849d00120d8402d87b7085a0e3c430819189120bcc1a3415982b20f641e98205032206e4134812f117106460ac8191077e189c3c880b303eb09a40e0862a83230f4c1ec82050806140c235846d097e0a3c1ba812f04d206e40cf88a682b3103c00c809701ea05640c881b900a209a405980e30a761e5407d87fb0e2a0ebc0f5c25304a2007418d83fa832303d4458819f05660ffc2d8819107560d8c21883e90a76189a0c8c5b105660ffc21784350802) (ReplayFast.packedGroup 6 0x60401a803702ea06a436e80b3032f042c13d85a282eb1694002800d001e166c0b3c1670b7105ae01c80350e19059e3998691064a10ec23c844682b304fc09c811d064a01942d2415382a616f20a2c0a9075a05142da80390b721de42dd40dd816603720a2c0a9070a0ea2076c2f90ab2074205bc1690ea502a605b8145001e03b4002800d00fa00ec01b80b302ce05ac2da83950152166c261883b0b7e0a1c206837f07660562054c0b30076003c002800d015223442d5416b8166003c002800d0f2220ec2cd416781da001400680d4816f051400780ed10aa0014006801700fa00ec01b80b70b6a0e541f4841902c2166c0b385a702d6130c48d416b8076003c0028037001a0e642d583690fe9059e002800d001e005c0768855028a00ec01b839507d210640b585a901bb0994069c2750b4502de03f807d00ee1c1c00780ed10aa038c0a28005001a005c00487910a76166c2d483ef07e2165406980b70b7a1d541ee83d5064a11e42dc40b7817a002405b80bb0b5e059c1378271043a210c15340d3801e0014006853b07de16543c880bd001216a405b80bb01ba16f4069816702c61cea0b3c25110621d5a069c0090b521e440078005001a14ec1f7859501ba16f41f583e90b3602dc05d85af01a61e54257825109ba208c0dc40d3801216a40078005001a165405e85a70532059c285800f084a0994134839b05a2034a0b3c00f000a00342ca81638982009a0a2c00f000a003400b80ed10aa05142da83bf0b5600241e4853b0b5216f41f784e90a1e16520a2c3bf001e001400680170b5600241e485a90b7a0514017866682b31cc4379414580fa00ec01b84bb01ba15da076c00f000a003400b85ab02b200140068035006e058c08680b30226003c2d580f5002e00ec2d781450f220dfc3cf85b506d20e5407683e90986105c2df809104321fdc110816e82c7003c00680050b56005c01d8035006e05840b18419083a0fa41ad83950b6a1e2c17283010b59058e007800d000a16ac00b8159877e0f242de800f001a00142c18153900616e20a2c03b006e1e442138418825f169400782550aea1e342dc412d801e001400680e4820b144c46940e5812e16aa069c203027d00be2628027805e196c08286a50d8200bc0a28645009e18b401385f6815709ec07282d7048e122a013c0270d6a02ac017865b031a076c0a9813e805f18b42fb80270d6a02ac0c181db00ce22442ce805f027e0f6415c81450c8a034c1f083d3001607cc017830902ea084a017c5f7004e1ad4055818303b6019c448859d00be1a9404b86c311ea16ec159802f0c25034e2fb862d0156009c35a818307b6076c09f812f027102ae352812d0d821764004865b028a191406980270d6a16ec2fb81890c5a02ac167809c81571764004865b004e1ad40a28645025a1b042fb8189009e16ec0a980aa825b176400481050cb5034e0698612820b18b4013816681a7051432285d9004e1ad42dd86a50012196c06985130d8217dc0c4812c81a71a942ec80090cb6058c2ec80090cb6051432280bd004e1ad42dd80d305b60b5412f8161098e06a43d5822b007a077a069c14504961912055c13f01560482013c61302b21764069840f004e1b042fb83d507ba18b4342847d035e012441981f303461f9a013c62d09a605642ec80d3081e009c024819707c616ec03381db034624c447a81d9010a090c02681e2804f05642ec8027020a065e0de86ba820b090413d85bb041e07bc0bd866d0a320fd42454027804e1bbc069402782b217640a28645020a0f840ee80d30bee06043168153026e0edc47a80670236167401383410d0a11ec35d40278b7615740a980d3081e084410a83df03de009c19a80a101090416069819701a617dc1ea86850bee04140d7c62d0b7611f40a98098820b051432281050d49056606983bf028a19140ac81af0d4a10a41c181a905ca17dc1ea83dd0d0a044435d415981a605640a286450d820ae402786a4837311d436c41af828a06e4322415982b2196a0a9c0670b7606ba069c0d30d7504be02f8065025d045e0dd893081a71a9430985f7028a19142dd80d30bb2002405e865b022e1b041e4888908e618b412081a50971034e0a2864501a617dc20785bb02a601240fa8881035218b43dd81a311ea24d20fac1450c8a045c1f041eb817e1d7c011826082a7051432280d30bee16ec0c0827b03d6042c06d8663053204e416981530c4507ae2fb818101a6011c026813f03d61b04348880300d107ae15c81450c8a16ec096c4b90c59034e0a286450d4a18b408286bb0cfa184c0de8241025a034c0f4c05304f607a2096c6130c5a1aec35281450c8a041415c85bb10061b0409384b88157034c09380ab023204b406a855d005a1b3c16c4127824e02520f2c2db05ae091424541dd8c5a17dc0edc0c30192087a0dfc48b03f106e605e86a4836309ec07241af80b2017c24581b0834b182404a81ef025208420d1c62d0b76017c02c8065106616c4463419f819a09a20cbc3dd0bed051631688570d75038607080f9028605143634191855a1a620b3c6b50a26236427484e707a211f43424163848218b20acc0090d49053e112806e825f04744194121812a04ea082c6130d760414097843b024104be32d80090bb217dc08286bb0cfa18b43998553124e1a22082c6930d82)) (q (ReplayFast.packedGroup 6 0x1452153c40f07bd0a5e207851c850f103c1b34277881e1032139c40f0815005e2168016831f063c00b417982f2005a0bec17d002d099e1e9801684c30f4400b418d831a005a12fc39f002d094e1d2801684a30d8c00b4249880a005a11dc403002d08de1ec8016846b0f5c00b41838306005a0c3c187002d08c61ed8016845f143400b422b8a22005a0c4c189002d08a62898016844f065c310421f802a004c0058568843300bc021801c83fb06f407041d981c60e320e8c34f0696105c1e4868283571b7c12d801f035505ae23e816a824b0024353411782ee08040fc88c8821307f40ec4017802e183a024c2430476021200bc5f30c52012432b8067002e045c0848640822f18a441287b2802f18a40338201012a046c0948117002d042609286290cae090410f405b80b6074409c40498d42042432082b9043217540248125052218a4345886f1092224c2bf85510d6606f41138229024a04243208291049e1a2c4378849112615fc2a2856f04321efc3ab80bf04b61b640ca80d705ce1e2a114c1250522135412586df110202fc1bd88270355089e314812509a6138c1df85f300ce244c3dd81d50aae005c023805f0f9624c410b4109843204242ea40458496220412e804504dd084e0f9847b042501be169806f0271079e13d81e6843f0274350421b801a12fa0e2c1d903f207fc08c8120833f07140cf40e78086039a066c0cd1165086600486a0828b04ac14541258c1e1adc31481970d6502ae07084e5028901be08c8204808b01140374011802207c40338124800b00140554127800a049a0f2c00503c906fe00281be836300140d841a5800a0692090c005024102660028098812b001404a4217800a1d82018c0050061084600284b88033001400c420b800a0cfa0bdc00502f5081600286228403001430441fb800a218a0fcc0050ab907d6002831e83bf001438f41dd800a1b320edc00505c1076600285ce813b001404e41d5800a16c20e9c0050af1074600284a0825700142454085800a0212003c005066a0d0402f8119025615741a182150da607bc003808483730fcc3fb84188347172c00485aa811718ec1cc40278116009a0cec2dd004d065e22c80268323067401341758e56009a0b9c6f7004d05ae337802682cf112401341598a46009a0a9c453004d053e1b28026828b0c4c01341418f8a009a09ec861004d04c63b88026825f221c013412d8b1a009a085c72d004d041e4418026820b0ba401340e18fde009a06ac701004d034e118802681a30f9c01340a9883e009a049c6f5004d01fe3bc802680fb1c8c013407783aa009a034c1d3004d010e17d80268077126c0134039892e009a01bc441004d00d622a8026803b115c013400f887e009a006c439004d0016049801d0b4e092c01b8005001a010c007825d0166056400e85a7006e024c002800f0496096c0d482b9007200d40b08183058e09fc09e400f8572034420480a8801b00dc054803b0072116c0134005801e0014006859a806f003c002800d0b3601dc03f807d0e0e00742d3803701661b740d4800d000a03542d4800f0b0605ac2d14037812616a40c4801d0b4e003c002800d006e02f436e81a900d2144c06985bc81bb0f1418a4069803a169c01b80bd0dba06a404985a90312003c002800d00d2034e0278139027e160c08e8065064a07cc069820f0482168a069c47b0b7101a62d4818900ee00142de83db09da04fc1a2815300d100de04985a9031200d401b81970b3d01160a082c2803b01dc03f807d0e0e024c01d8037003a16d402280090b3e0e841ca8403015304b42df40458b5203742d48005001a003c049801d0b6a01140c88594808b16a4002800d001e166c049801d0152041414c85bd0f7a024c2da803b006e0fa402240a9812600742da803b006e01140498005001a003c2cd8189003a16d42d680a901a60b5a054c39f007600d401b842106020b942dd838106d21c8a00ec00f001a001400e85e70012167c0498035006e166c4058183021609e42d1401d801e0954002800d0b36068c42a80dd06d6038c04982b9081e03841c0832d01f203ec044801d02e615342b782e68127003c0068005028a02a400b81070b7a024c0978299055a16fc3bb81b8825f024c0a28005001a003c2cd85830402168a049c00f000a003400b85ab020e16f41e481450b5e179c024813105360a740a7812f0a3e212427184cb065e093437d82bf012504be007800d000a041c0a2859b025e03420a7c00f000a003400b85ab079200ec01b878b06fa1f642da8369057a130c3a6839c8263003c002800d002e041c2de81450262169c002800d001e04bc2cd4131801e003400285e70b5e092c148825d029e096a083c005001a003c2cd8145020e02cc2ba800f001a0014098413d8466077c2d141318b061b740d48166820f05d40078005001a166c2d280a9028a04c40838161001e001400685e7007200d42d1813d058a08cc0e881de827b04c414c855303b20c941ea811d09d61d6409e41d988fa07cc275812b051904c62d281d9026204fc03281d7064a11f4275413187aa0f7419286ed026222e20ecc00f000a00342d1858303a306f42dc4175800a0034007859b028a05d40d141b98b6a0e8c2d641af85960a220d1c181006a003c01b85a70aea09dc0854175828a0014006800f0b36) (q (ReplayFast.packedGroup 6 0x92c05980250c62025c264861b009e208c0c08139027e047402a852500de0dec1e483c5096e0afc230845d09e61d941f48339002e094c30f406f8046014430c80b9017e01542968571004a18c4264882309ba11d417782e7105d015601180510c32178405980bd0b8a009431880970c36060402781390232046c08e813f0326160c02a8061025602140fb8764804b17f402886190046178405e85c5049602cc012806f04b500962f080bd0b8a02e405f82591092224c43782ef0326065431588010f5e003414c814701b6034410b85570b061cdc13d861b0eda0b8c16f824d010e0094042406f89a60d5c46f8181055a09ec027806e81270b8417340518bfa008c028807304f202cc2f0826b0ef606ca028c275004602cc132402382921d142fe80a700461e3c3154023814e17f42f08189015e008c318822b055a0b642ab82fb040a03cc012c24902bd008e05785c500a2052430c888909b20f3406e80a7057200940a182a3005a008c06d86270c3e18ac12f8092804b092c43f8024815f186436e81a9014e17840c4824b0bfa09ec30f80f10ed202ba028c0510dbe1862028c5fd0846029c13a85e104d6031c06780510b05029e2fe814909a601cc2f0888903060efc0df86df0c32029c0b7862a837f01cc30d80d911bd06de07187ae82df18642f087c1036d056e13a842304c505262fe862b08e6052430c824b04ba1b7426d81a90fd1052621180e0822302f4214838303520b94088862a826b0b943d0412982b609da093c47908fd045e007847081f708bc27440f985ee1dd205bc2cb0b1502be029825302250266061855703aa0acc15a817f0ffd00de01b80690431022606d87ae8047038c1b58781017a1b7407d80f900460224113407b8bea1e3c2ef406d86a20bdc0ce40358122092c03d803505460fbc03686a700d60dac1f78867078e0f0404c82f9109615cc26782ca813313c409a406d80da03d401a829f07de22b405b80990ca617bc0318181077e189403382f280db00d4057806d0ba102be05b80ae81330a8c152829f07de04a404c40af80f60fbc2ed853b0d4d02461f780910a7600d408b829f00f60a6443381270cba17e42ed8557071613da048c11700f61a9c04881490ba2038c09380ae82931b942f74091806a0a7c08b806d0121049e1f788ad006a132414f812900c60f2c1e18126826b12dc23082f90ada0afa093c2f90ae614f409382ca82530a8c15287ac824f117c14984de824308fc0bd411780f6191c31e80b7806a0a8c15283ef0792025643380630f5901ae031836b00d500a609c80290275024638185c904ea170a03dc091006a0a8c152829f07de02dc42584ad09a2133c1c3809500c60be42b982cb00f60cc445b4095812a0baa05bc3ef006a024415182a5053e02dc3d6809986e2026205bc3ef094a021c20b83bf016d04260e1877c816f00d414c84ef044613a40568289118e06fc0f782a080c7018c20c409990da02560b7807a812300d4036c2a3054a0fbc071838d016e1eb201ac3ef0e8213e43ae84ad091a09b41c381cd05ee00d2031c091082d00b607c806d01f5009626487bd09ea09bc2478149059e1d2a003c6310bf6019c00383190646248c2ca805f013211ec35f4007800e07140318127004a129c08e812100b20512012c06700ca04ec08d81190b2a00b41a18025042a07bc19b80a10109018e00380670f9e0254094811b022e16540e486be800f001c04a81090682129c1da83b300c61d0c0e8813680c7001c04a82b9026a018a084c007012a0ae4084883f02560aac14681ff00c5042615c8201000e0a341018108800f047400384a6821304240d282b900c5001e033811b000e1652155c067042a017c154c5570b290806033865f025601641548201055607e40318285023604742ca8343094d018e033865f026e048403186490616129c1ee830886171c84184c6c5009e1aa20a6c27902990c163e7863086070324061859486030c1c1998304830f061c042417d82fa1892105c1c701c105f60be86a2831f058c283417d874e17ba0aec17d031e0212099c5ab023617ba041c11d118e189415c8067060218f436888b9051e082c0f780830606017c09a805900ca16ac042864b02ba222a041c13301050c0e39083030275082e45c820b07aa0c0e1ee86348603019c41d830101ea000c35481d500b205fc09b430185721ae217dc4c30476141a179c87b00ce04e409f811b11d50bc61308235043d0b862b782be80db0224170404580da0112080c06d02010bbe03686d8811f01b404742eb80da21920b7c06d02dd08e6036823885d301b43e342e380da19ca126c06d04990b8603687f285bf01b437d42dd80da0c42168c06d0a410b3e036852a859701b42af42c580da1612161c06d0a2d0b060368536857f01b42bf42bb80da14a2113c06d0a61087e3d28013002a002c07241d180b204aa06ac3bb097d029e05380cb00e6031c06780670bcd029e06580730012033c06380670b9501ce2e280090c3501b6036868e80e3097c1c9406d8cea181c187830d061601cc038806d014e1e6c017804300fe01a40e8825f05761a6c06a823b07260dcc1ba81db029e087a0a6c1c10299074611381d10d2d0aee11387e4814f029c3414227861e01b4039830b061a01c440e82270c0d084615c821081cf0e8c07342b7881e) (ReplayFast.packedGroup 6 0x193c353409f8c020024305407b819601aa023c0350c19001e0a4807b024213a2002c0e70c2e04543628125000a04bc02386a9016a1924003824b04ba096c00f81af0172197c035809f008a064c14c82a8800b00141298680825f049408a86c5016a1924003824b04ba02cc086825b01b6007c3d78195013e02e4354412785da0562092c00501a50456002805700d619840c183030609015e033806a806f0e8c0178036800b001436286bf00ae01aa002c4d3056e0454002865e822b02d4324800710e204543b6822510de0f94460402187920082073c1250bb9034e0c1806a80df01bc03540578d22015a05ac0b50c2d03360c4806a80f708d4110406b80d617ba007c08b001d01ae3e9806b01ee01ec2f2406b8bf6058c03d85e5001217042fa806b0bc600340b680cd018a06642cd407b80d601ec2f1403780a600dc07381de80d71f4c2fc80d30bf603dc2f2806b0bbe04bc09385c0825f177c03587d30bf2034c2fd80f70bca02f436e81af0352022c0b0815d01fe01dc01e81e280d7177c3e985f901a617ec2fa80f70bca0adc04581b10ff201aa069c7d30bf2034c2e080bd025e0f243a488890bbe0b942fa8473015104be06985c10fa617e400485e5055a058c1158507025e09240ae81f10139049e0c681ae81a713bc09385e50bbe1f4c2fc81af031605ec04581d30076034a093c7d30bf20a44127884910de224c15f82dd0b2e154407a824b0dbe22043b681ab017e049c24a819510021ebc14e818705c60b7c25b82c7116e135401040d3834a034a113c1a5010906660df882082eb069414441278332027a092c6a9001205d208fc1250bb5005630685c310d61852005c0150015034606886a28027047c21186108017004c00581a281a3034432c400f824e003a111c8cd001d01be037800e8133026400742218822003a109c213001d05ae0b5800e838b0714007419f833e003a008c011001d0126024800e83fb07f4007416782ce003a0a0c141001d07960f2800e842b1e4c00742119262003a00cc019001d00ce019800e80af015c007403f807e003a107c8b9001d0836465800e8417154c00742098e5e003a103c927001d080e491800e80cf019c00742018e0a003a0ffc6e9001d07ee30e800e83f3192c00741f78bda003a0f9c66d001d07c60fc800e813b027400741ef8ace003a0f6c7bb001d07a6387800e83af081c00741d18406003a0e5c209001d07260ff800e838f08f400741c388f6003a02fc05f001d06fe0f8800e80cb019400741bd8906003a0ddc20f001d06d610a800e835b06b4007414b8486003a05bc245001d02a6054800e80b30164007408f811e052c05b41b3838209aa0d7c211001d06960f7800e8343083400741978376003a003c4d3000e0c720c3c36d06de15241624175800e197a0b8c711001d02063588655010208a4273416f82fa18f2091c123001d05b63c6800e82bf07cc0074147828e08bc11485dd02af026c2e4414789d205240a3414f88fa003a0a4c895001d051e13082350edd050e0e5877c826b121400741298e4e003a077c803001d024e0cb800e8043212427084e30fb203bc265832f0042024a093c1bd03d1048e02786d7038a11cc0d2809c824309843a3411f838e003a06fc0e310ea037a088c175001d02be13380ae81f71ccc00740f38416003a06ec1b5001d034600485d6818306f400740af815e08d40f640af902e08c43ad40ab8f221e2c01080c0814f1fac00740a58442018c16040958f6a003a048c0090b8d022e120800e80e705940b682c080df08c4401406b8792153c0d48889026a1d22025c179030d00c60fd800e804b12040074023806a1a7a00bc0910c7d003e30f8625014a005c313800f0c36009401a86310a1e01ba00bc00f0c36005c30c80730c55005e2f080230c4a005c31783a30b8a097c007861b0062143c31880170c5e003c04a862b0d2202f422282950aca012c16282e90a6a04441f481710ec9012e22e84cf091e1d9427983e902e100c6312801700d618ba011c625014a008c2f0400583620484002402380d6003c30d80310c62143c01140318bfa13bc05382b7005e010c01b804b0b0600c40e180aa8097010c0178375024601f409483928063029c0188037008600bc007861b0b06022c0a7804b097a0c1c17a8219025a0a1c45781af0e4900c601b8043005e003c30d815901ce014c13d858300620c0418388b5050d029e007861b0452008a04ac023012a18641258625001e186c31586df04b60bfc2f080b303521714348818103ae049c3848764814b005c31740958c56003c30d80738f1e17f2037c5e100d71a343154025801e186c114802509d1009e1dc815704e5003e0078023804618ba007c00f0c5611e40938625012e18c415c80730bfa036430c85e107aa04742748027118e13f427d8172804f07340d0880105320a32007c625012e18c4007822f09da009611885e0801f13ac312806f0bc2025c31883bf07aa0f740358765001e00e4013824b010e0024400829b0586151c0124027839a009a012c1630f86092c40080d7053202541f4802480f31f0c19080790e261b72043c83d053a09ba037c625057201cc30c80d90bf901ae0b6811e80ab0dbc20a841300d60dfc05280e880a308c407d40258072142a011c625002f014430c80230bc202f42e280b9017e)))) (q (q (ReplayFast.packedGroup 6 0x4ac331804d0cf6036c1d18112821b049408f806b0256075c14640eb817a038c3f887890a75025e04b865901d609d4308400580ce001207cc0a100c607c404280c305b103c602f859881d703ac13240ed815a062a075c0c706b903460a280af010902660618084812f0ae404b80d080c7026403140a1814205d204bc19f00ae16640628089802609a201cc039022d01f627384e911b6053c0ac874680c702bc14540378082195200ec05f0192060a000c6bd001a185433f80eb003a176c00081cd00d200dc32381b70d62097c029808900f9014e1ba810903b500de30a801d0d7a1e3c090401d8cfe185435e801d0cee01a4031401d8cfe1af430a86a7006e1ac402980eb04a6191c125800f0cba025c001806704ba02cc069801d021a03e409e4037824e00da00ec00304960974059810e80031af4006867f04321ac430a85db01e2191c35380e3001a0dac05e832d0e2a1b2c17b82f9003a15cc0338541033a0b9c15187af000203b2078c1c1024209d404581e081d719fc30a86bd001a04ec10c86b101d6176c01a80e300ce04f417b87d50d4d03ae00682190d62014c33b8029026e00d432e806704f605ec0f380f1040a04c405c80ea827719fc30a86bd00d204ec0318029001e197209fc0b90c05018e0a680630c0504ee090861500d219fc35e813b0c8e09d41f681b2827701a40e6800d10020a6409d81090c0504ee056828a826f003403b82190d6200d4033803b02e5026e02c805f0256080430180ad0289021e020809a8107021c04180848017002c3d2411f80b201aa08ec06b03920a3208dc0ad0bcd04660a481b4820b031c05a85e681f7032405c85e680d704ec03540e982f201aa072c23700d5033e133806a819705dc035405980b201aa02fc05f00d50326064806a818f033c03540c3830a01aa05fc18100d502e6061806a816b031c03540af823201aa056c11b00d502ae277849e800b141c00240a584920012051c22b000900e601c800481430acc0024099856a0012043c2b10009020e157800480f3101c002403b8076001203ac2ad000901ce287800480cf058c0024063801a050a01fc097007d016e01f865280ab000c440405184b6138c0d480b48097012c0354041801200fa001c2550082000c01f80090052051a001c04100d6095407a805500b205fc033872100a20c6410181dd00060324002806301c90146035805502fe016402087210572014402d4063805208c2028c25500d60104014805080bb08bc002405581ea015405580a680ab01ac02082b900aa047408c80850106016e002820b043d015607a80ac808301ac148825500ce015444680411132018c039805d00b501ce033811b0232180c042805f034a032a031c067111a016402681ed02fe052c09b80a1023a0cd440b405d805202ba020c06b00ce0a4418c83230406180c02f815f00aa083c08c80cb00ba05fc4468041014e0a6412a82b904fa237202ec055014e03d405540558522047a014c055007e029407d8029083205943e1841700c60024125807503d60174400829b00e60aec2a0854501ae1e2c19482e680bb059403a819500f201cc14d805c80eb002412c82bd06fe2004331836f032a01e42a140298052009a02ac0a5004e03ec44086dd007e02e405f824b001200a420c8063082e021c15e88010cc6015403c854300ea03a202ac1cf0576151402a4029807e041403582b9077e0552013c0a3007e00242ed80a500d60ae407b8297000a019c04c816b01062234301821700be00a447a813f023a009c04282a700820cd419d867f07460e4207dc03f014a01ac051800905720fa407d85db01ee0a5c002816b80ce02640c78083111a180c14c81d5056a085c02f8041026e237414280cb04f9039604181ed01c903ee01f810500d60ae40aa83dd07aa05ac07d874682ab019c04180ef01a202640728599019207b207dc0fb01261a443f040a5814a01aa082c09700090296052803f0012171c001800500ce02642d940e5810a075437840ad851602ae00181d5000902960518647007e00242e380c900060014041821710ba05ac3f140a3807e0024056829100d6019c05180ab0b65028e2e3806b07920d2404c80a30c7e001429c84c903720fbc05240ab815a0a4401f864300d600242e382070c6d028e2e3806b01460d24055863e815b008401f406581aa061a01fc60b00ca02b401f8634815b1a8c060803280cb1a8c0568678807f00fc00281630d4619e40068109097e0ddc03240b588e60382056c1bd0209020e0d2873c80cb05042d5403f807e134c05a816e807f01ac353803f0c1608c4072808300ca0854108804900962012041c6a7057205c404180670c1607e410f814f02a9020e04187c9118d00fe35384ef057201ac056803e82e305c435140e5835a065c072806b02360a3c0d281d1009604ea0b8c2330c161a9c15c84ef02e203bc0608209015a0bc20aac289051e0554024806b041a046c072411782be045a0c4c23b00090186035818900c1048e15c84c90245062e09b806a830f06fc1474183827e01aa09cc13900d505b601a86b08247048c035415987aa01aa0a4c06500d504be057806a824b0474035409585da0252090c11f0cb90456071869e80c30ae402781c5013900a601481370766018415340e78c66239c32e40cb8092065c0d040b5812e) (ReplayFast.packedGroup 6 0x1e00480cd000e0382004c0a7015a005c31a40078352037436e80b30131000e00782b900020a040018615019a0ae40f28027014a03342e8869f10fe0a6416981f100ba02bc06780e503f20a32001c63d0c8e171c2648021004e18fa000c00f000e0064000802d0076012c0608003006a033c097811b0071000e31b803b00960024001802e806b003400e80c88013002402d402f81ea016c326801f84961db402a824f0dbe224c424886f011e007c15f81010ada15140ca82f910ce035a016c0010032001c007805b0056048401d804b028200b40018008805b092c02d849904ba17240598085077e0142015c0910c650066003800f00020064069805b01ee1974319800981ce002200cc00100b6001c0078087024209fc31980e701820024074804b00ee0062004c09d009202bc035802b039602a2003c00f005a000402c805b00ae001c004824b024200ec025802f0b92036c2e9866b109207ac0598085112621bc1df82d10f1615ac173402f8182092c02d80bd093200dc05b86dd0f220dac022400780ce00340c48043000e01c2004c05b0c66002402c85c6805b003c000803f01ce00b40698141010500b602d800d010e055c09084c900421954081812702310006007800080430dac071853b00da1f541fb82a305f200b42b980bb0336037a000c0cd0572046404580a7015a000400b810b013a18d200bc0cf00e5005601a80f2801f003c0888014801f005c0078601002a0084014c07b0111008602d80090242036c0104017802a003c21180d9002d009613c8262802f016c00680410241005600780170052024c326805b002a195401280ef10b203ea00bc00f0052016c006865d0c020304020400f802e018c01e800f02fa00bc30a404181560284172847307921f5c36b403d82b6003e00b8063001d0056012811c801f003c30a8017001e17fc01e86050572013c03a805701e2005405f805d013900f6007860a804f015c078400f802e003c013803b008200f4358804d01d6176a01dc067007603fa020c6470c7e0f243c582e5021d009e0138041018611cc00083c9035e222405f80bd0b990106006812d0076000401ec08d035d009e323863700fe073408c847302161b5c02084af0fd9003e31e824b002e009c33c808b0d3e0ae4033800d001e17443ca811504e2073410e80b101f2054c01e82f705fa123443e80fd03b202a40b4841308e608e425540278496046405380ad0c6a19e403f87690081005e00b8025002e024c0238017012604743024017802e016c01380f70cb9009e013805b09921b5c239802301ee1802013c05b004e197430084c90dae11cc08c4017802e0002011c42301c1005e00b8023005f003400980b501660222011c17d002f008c0658017005e19fc31b81230cf1032e23980a7015a046c2a583c90c69030e060808b023e02a2017c1190239008e0178017802e008c091816c805f0dcc017810880e7049408680c3019604ac0394035801a00d2093c00d018200d4064411f805606d208ec02f001a010c0c880e081ff01dc07f411b814e02b440b40d5834e03540eb806a80bf0494035405380be060a003c053000d01be0378006812b0254003405180a2001a060c0c1000d003e0078006806300c400341118222001a012c025000d024e0498006815302a4003411983fa001a089c1fb000d037606e800681df03bc003410f82ce001a085c223000d042610d800681e703cc00341078426001a081c109000d03fe0b98006801b003400340fb8216001a070c0e1000d03e609e800681e3041c003407f80fe001a019c033000d036e081800681a3054400340c98e32001a05bc437000d02d63c28006816307a400340ad8386001a055c44b000d029e0de80068143111c003405d80ba07c204cc1830272017c099408381f6020a04bc09d016e07c4057812b0239021609c8183015a017c0d14083830604e402f811a80e702140d2828c806b04b401a8219045a02aa031c07300c5013605f864704f607cc14c8083100201340e688dd03de07fc09f408d8196026203cc27500f2091c102808301960b5a03cc2d505b6030c041404180ce0dcc03c80430739006e05a8040800b028c03a80a102ba0b6400d800480c701d407c405981a6018c0508049010a016412887da80fb015c082870a808b095c26c84b68083031c0d14007800e025c0148040800f196402086a3008a001c35e80970246190a022c6a30cb2001c35e80970c86013c02080070d7a1a8c1e480970c8601d402285d70e7e10a444481a908e618440d7808b0186032c11381ba808b080405f808d00f9010602086a30cb2033402280070d7a025c32180a5809e02740f882cd00bb02bc08e404580ba010602085d7008a034c100808d00fa033c07280a70e8d023605880c90b3101f609c8183015a03c2022c299012e190c001804480bb196406686a30cb2079400386bd012e190c02e82d9016e071c068405d8592027200dc0a503e1001e00d8659012e00a400d8659007e0174003403588ce1194096401b812e190c125801b0dfe036a00dc6a3012e190c03e822900e6036c05e86dd035200d435682b909a60a542b085330c22022c104810f0e8e0dcc0ac8125077a13ac1f4810d02c203fc046801a821f04d408c40db80fa08a404b864300e600d42eb80bf0d5a184413d81f30532)) (q (ReplayFast.packedGroup 3 0x2400a80d08013004c134801701661c5434a400780b6003400980090141000e000815b00b603dc03e4001801e00040018019000e185402d809f0c02229400f40078006001a00cc003001e18f4003802b01a6006406780e5021600e43d3401980ae21a400e80b90b65001e0078004800700040038001001e000c00c80610c290066000860a800718dc0008003000f00fc30040038002003c00185ff000e1a9c06682b90136009c0408019077e04bc3c88107016603b401840198136007402f81830172180c0df8112800f033415c8007009e025a003c00d0012001c06780e50c6a045c008848d106a0a640fb80950b55) (q (ReplayFast.packedGroup 2 0xc0028283002604a4134801b0029001e0008423004a003c0008003000e00ec0258023001a108c055833d00ce00cc00580cf0dc200240fa80c700a500260118423001a01a406a4007814601e2001c0010006003c0048007002603dc0148015850609a409481048013001c006801300660284055833d05ca) (ReplayFast.packedGroup 1 0x7806f0002000c0028067001a004c13484bf033e03140ed8065002100160038001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2353593 : (runProg 6 (evenMask 217) (s2353593,get4 s2353593 0) p2353593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h27 h28 h33 h44 h52 h56 h58 h60 h64 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2353593 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1106,Z2411,(R Z3984 u20 20)⟩,⟨(R u71 Z331 71),(R (R Z1444 u91 91) u124 124),Z2797,(R Z4113 u36 36)⟩,⟨Z575,Z1866,Z3257,Z575⟩,⟨Z796,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3666,Z796⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1149 7),Z2469,(R Z4006 u22 22)⟩,⟨Z386,Z1562,(R u56 Z2862 56),(R Z4133 u106 106)⟩,⟨(R u93 Z641 93),(R u101 Z1899 101),Z3318,(R u93 Z641 93)⟩,⟨(R u65 Z849 65),Z2256,(R Z3898 u14 14),(R u65 Z849 65)⟩⟩,⟨⟨Z178,Z1219,(R u121 Z2529 121),Z4027⟩,⟨(R Z461 u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3036 121),(R Z4160 u51 51)⟩,⟨(R u7 Z710 7),(R u101 Z1939 101),Z3413,(R u7 Z710 7)⟩,⟨Z905,Z2330,(R Z3939 u14 14),Z905⟩⟩,⟨⟨Z291,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2712 37),(R Z4080 u36 36)⟩,⟨(R u27 Z499 27),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u27 Z499 27)⟩,⟨Z758,Z2052,Z3601,Z758⟩,⟨(R Z1018 u116 116),(R Z2377 u106 106),(R (R Z3961 u14 14) u22 22),(R Z1018 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1118,Z2427,(R Z3989 u20 20)⟩,⟨(R u7 Z339 7),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z2801 u120 120),Z4117⟩,⟨Z592,(R Z1870 u116 116),(R Z3261 u125 125),Z592⟩,⟨Z800,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3746,Z800⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1171 71),Z2475,(R Z4010 u22 22)⟩,⟨(R u65 Z415 65),(R u93 Z1581 93),(R u56 Z2875 56),(R Z4139 u106 106)⟩,⟨Z680,(R u37 Z1906 37),Z3323,Z680⟩,⟨Z864,(R (R Z2272 u106 106) u124 124),Z3910,Z864⟩⟩,⟨⟨Z182,(R Z1233 u120 120),(R Z2590 u116 116),Z4033⟩,⟨Z477,Z1637,(R u57 Z3106 57),Z477⟩,⟨(R u7 Z723 7),Z1958,Z3430,(R u7 Z723 7)⟩,⟨Z909,Z2341,Z3945,Z909⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1339 u89 89) u94 94) u122 122),(R u101 Z2736 101),Z4088⟩,⟨(R Z515 u3 3),Z1750,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z515 u3 3)⟩,⟨Z776,Z2064,Z3613,Z776⟩,⟨(R Z1022 u116 116),Z2382,(R (R Z3968 u14 14) u36 36),(R Z1022 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1126 u94 94),Z2439,(R (R Z3993 u20 20) u50 50)⟩,⟨(R u7 Z343 7),Z1513,(R u56 Z2810 56),(R Z4121 u50 50)⟩,⟨Z596,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3300,Z596⟩,⟨Z809,Z2214,Z3756,Z809⟩⟩,⟨⟨(R u65 Z71 65),Z1177,Z2485,(R Z4016 u22 22)⟩,⟨(R Z436 u89 89),Z1589,(R u57 Z2926 57),Z4145⟩,⟨Z687,(R u37 Z1913 37),Z3351,Z687⟩,⟨Z894,(R u37 Z2290 37),Z3920,Z894⟩⟩,⟨⟨Z186,(R u57 (R u27 Z1250 27) 57),(R Z2641 u116 116),Z4069⟩,⟨(R Z488 u106 106),Z1651,(R u57 Z3117 57),(R Z488 u106 106)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),Z3491,(R u71 Z739 71)⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),Z2358,(R Z3951 u106 106),(R (R (R Z940 u3 3) u20 20) u51 51)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2748 u125 125),Z4100⟩,⟨(R Z540 u91 91),(R Z1760 u106 106),Z3226,(R Z540 u91 91)⟩,⟨(R Z780 u14 14),(R u57 Z2076 57),Z3641,(R Z780 u14 14)⟩,⟨(R u93 Z1054 93),Z2389,(R Z3972 u14 14),(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1139 7),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3999 u22 22)⟩,⟨(R u71 Z364 71),Z1553,Z2845,Z4129⟩,⟨(R u93 Z628 93),(R u101 Z1892 101),(R Z3313 u124 124),(R u93 Z628 93)⟩,⟨(R u1 Z821 1),Z2220,Z3854,(R u1 Z821 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1203 u20 20) u22 22),(R u121 Z2516 121),Z4023⟩,⟨Z450,Z1606,(R u121 Z2936 121),Z4152⟩,⟨(R Z701 u94 94),(R u101 Z1935 101),Z3385,(R Z701 u94 94)⟩,⟨Z901,(R u101 Z2317 101),(R Z3928 u50 50),Z901⟩⟩,⟨⟨Z287,Z1305,(R Z2645 u116 116),(R Z4073 u50 50)⟩,⟨(R Z492 u106 106),(R Z1656 u94 94),Z3168,(R Z492 u106 106)⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),Z3505,(R u71 Z748 71)⟩,⟨(R Z969 u91 91),Z2370,(R Z3955 u51 51),(R Z969 u91 91)⟩⟩,⟨⟨(R u71 Z320 71),Z1434,Z2784,(R (R Z4105 u36 36) u106 106)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z788,(R Z2112 u106 106),Z3651,Z788⟩,⟨(R u93 Z1067 93),Z2404,(R Z3978 u14 14),(R u93 Z1067 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1108,Z2414,(R Z3986 u20 20)⟩,⟨(R u71 Z332 71),(R (R Z1445 u91 91) u124 124),Z2798,(R Z4114 u106 106)⟩,⟨Z579,(R Z1867 u116 116),(R Z3258 u125 125),Z579⟩,⟨Z797,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3668,Z797⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1163 71),Z2471,(R Z4007 u22 22)⟩,⟨Z387,(R u27 Z1571 27),(R u56 Z2863 56),(R (R Z4134 u50 50) u106 106)⟩,⟨(R u93 Z644 93),(R u101 Z1901 101),Z3319,(R u93 Z644 93)⟩,⟨(R u65 Z853 65),Z2258,(R Z3900 u20 20),(R u65 Z853 65)⟩⟩,⟨⟨Z179,Z1220,(R u121 Z2532 121),(R Z4028 u50 50)⟩,⟨Z467,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3037 121),(R Z4161 u51 51)⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),Z3424,(R u7 Z713 7)⟩,⟨Z906,Z2332,(R Z3940 u20 20),Z906⟩⟩,⟨⟨Z292,(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z2722 u181 181),Z4083⟩,⟨(R u27 Z503 27),(R u101 (R u65 Z1704 65) 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u27 Z503 27)⟩,⟨Z764,Z2055,Z3602,Z764⟩,⟨(R Z1019 u116 116),(R Z2378 u106 106),(R Z3962 u14 14),(R Z1019 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1121,Z2430,(R (R Z3990 u20 20) u106 106)⟩,⟨(R u7 Z340 7),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z2805 u120 120),Z4118⟩,⟨Z593,(R u37 Z1873 37),(R Z3263 u125 125),Z593⟩,⟨Z801,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3752,Z801⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1172 71),Z2480,(R (R Z4011 u22 22) u50 50)⟩,⟨(R u65 Z418 65),(R u93 Z1582 93),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4140⟩,⟨Z682,(R u37 Z1907 37),Z3324,Z682⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z2273 u106 106) u124 124),Z3914,(R (R (R Z887 u20 20) u22 22) u50 50)⟩⟩,⟨⟨Z183,(R u57 (R u27 Z1239 27) 57),(R (R Z2591 u116 116) u122 122),Z4066⟩,⟨Z478,Z1639,(R u57 Z3110 57),Z478⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1962 7) 37),Z3469,(R u7 Z725 7)⟩,⟨Z910,Z2343,Z3947,Z910⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1340 u94 94) u122 122),(R u101 Z2738 101),Z4090⟩,⟨Z520,Z1751,(R (R (R Z3209 u94 94) u122 122) u125 125),Z520⟩,⟨Z777,(R u57 Z2067 57),Z3632,Z777⟩,⟨Z1023,Z2383,(R Z3969 u14 14),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1127 u94 94),Z2444,(R (R Z3994 u20 20) u51 51)⟩,⟨(R u7 Z344 7),(R (R (R Z1521 u14 14) u22 22) u29 29),(R u56 Z2815 56),(R Z4122 u51 51)⟩,⟨Z597,(R u101 Z1889 101),Z3306,Z597⟩,⟨Z811,Z2217,Z3757,Z811⟩⟩,⟨⟨Z87,Z1182,Z2486,Z4019⟩,⟨Z440,(R u93 Z1594 93),(R u57 Z2927 57),(R Z4147 u50 50)⟩,⟨Z691,(R u101 Z1932 101),Z3353,Z691⟩,⟨Z895,(R u101 Z2304 101),(R Z3922 u106 106),Z895⟩⟩,⟨⟨Z187,(R u57 (R u27 Z1251 27) 57),(R Z2642 u116 116),(R Z4070 u106 106)⟩,⟨(R Z489 u106 106),(R Z1653 u94 94),Z3158,(R Z489 u106 106)⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z3493,(R u71 Z742 71)⟩,⟨Z947,Z2359,Z3952,Z947⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2753,Z4102⟩,⟨(R Z543 u91 91),(R Z1762 u106 106),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z543 u91 91)⟩,⟨(R Z782 u14 14),(R u121 Z2102 121),Z3644,(R Z782 u14 14)⟩,⟨(R u93 Z1058 93),Z2392,(R Z3973 u14 14),(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1141 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4002 u22 22)⟩,⟨(R u71 Z366 71),(R u27 Z1558 27),Z2850,Z4130⟩,⟨(R u93 Z631 93),(R u101 Z1895 101),(R (R Z3315 u120 120) u124 124),(R u93 Z631 93)⟩,⟨(R u1 Z827 1),Z2221,Z3866,(R u1 Z827 1)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1209,(R u121 Z2519 121),Z4024⟩,⟨Z455,Z1608,(R u121 Z2937 121),(R (R Z4153 u50 50) u51 51)⟩,⟨(R Z702 u94 94),(R u101 Z1936 101),Z3386,(R Z702 u94 94)⟩,⟨Z902,(R u101 Z2320 101),(R Z3930 u51 51),Z902⟩⟩,⟨⟨Z288,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2646,(R Z4074 u51 51)⟩,⟨Z493,(R Z1658 u94 94),Z3178,Z493⟩,⟨(R u71 Z749 71),Z2011,Z3524,(R u71 Z749 71)⟩,⟨Z1001,Z2371,Z3958,Z1001⟩⟩,⟨⟨(R u71 Z322 71),Z1437,Z2786,(R (R Z4108 u36 36) u50 50)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1799,Z3244,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z790,Z2124,Z3661,Z790⟩,⟨(R Z1072 u69 69),Z2406,(R Z3979 u14 14),(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1109,Z2418,(R (R Z3987 u20 20) u36 36)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u93 Z1487 93),Z2799,(R Z4115 u106 106)⟩,⟨Z588,(R Z1868 u116 116),(R Z3259 u125 125),Z588⟩,⟨Z798,Z2170,Z3670,Z798⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1167 71),Z2472,(R (R Z4008 u22 22) u106 106)⟩,⟨(R u1 Z389 1),(R u27 Z1572 27),(R u56 (R u52 Z2865 52) 56),(R (R Z4135 u51 51) u106 106)⟩,⟨(R Z647 u69 69),(R u101 (R Z1904 u69 69) 101),Z3321,(R Z647 u69 69)⟩,⟨(R u65 Z856 65),Z2267,(R Z3902 u22 22),(R u65 Z856 65)⟩⟩,⟨⟨Z180,Z1222,(R (R Z2588 u116 116) u122 122),(R Z4029 u51 51)⟩,⟨Z469,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3039 121),Z4167⟩,⟨(R u7 Z714 7),(R u101 Z1941 101),Z3425,(R u7 Z714 7)⟩,⟨Z907,Z2335,(R Z3941 u22 22),Z907⟩⟩,⟨⟨Z293,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u101 Z2729 101),Z4084⟩,⟨(R u27 Z509 27),Z1712,Z3198,(R u27 Z509 27)⟩,⟨Z768,(R Z2060 u120 120),Z3604,Z768⟩,⟨(R Z1020 u116 116),(R Z2380 u106 106),(R Z3965 u14 14),(R Z1020 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1123 u94 94),Z2432,(R Z3991 u20 20)⟩,⟨(R u7 Z341 7),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2806,Z4119⟩,⟨Z594,(R u37 Z1879 37),Z3293,Z594⟩,⟨Z803,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3753,Z803⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1174 71),Z2483,(R (R Z4012 u22 22) u51 51)⟩,⟨(R u65 Z424 65),(R u93 Z1583 93),(R u57 Z2924 57),(R Z4141 u50 50)⟩,⟨Z683,(R u37 Z1910 37),Z3327,Z683⟩,⟨Z891,(R (R Z2275 u106 106) u124 124),(R Z3916 u36 36),Z891⟩⟩,⟨⟨Z184,(R u57 Z1244 57),(R Z2592 u122 122),(R Z4067 u36 36)⟩,⟨Z480,Z1641,(R u57 Z3111 57),Z480⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1971 7) 37),Z3471,(R u71 Z733 71)⟩,⟨Z917,Z2346,(R Z3948 u36 36),Z917⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2742 101),(R Z4092 u50 50)⟩,⟨Z523,Z1754,(R (R Z3210 u94 94) u122 122),Z523⟩,⟨Z778,(R u57 Z2070 57),Z3633,Z778⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),Z2385,(R Z3970 u14 14),(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1128 u94 94),Z2450,(R Z3997 u20 20)⟩,⟨(R u71 Z362 71),(R (R (R Z1524 u14 14) u22 22) u29 29),(R Z2832 u51 51),(R Z4123 u51 51)⟩,⟨Z598,(R u101 Z1890 101),(R (R Z3311 u120 120) u124 124),Z598⟩,⟨(R u1 Z814 1),Z2218,Z3823,(R u1 Z814 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1191 56),Z2487,Z4021⟩,⟨Z443,(R u93 Z1595 93),(R u57 Z2928 57),(R Z4148 u51 51)⟩,⟨Z696,(R u101 Z1933 101),Z3382,Z696⟩,⟨Z897,(R u101 Z2307 101),Z3924,Z897⟩⟩,⟨⟨Z284,Z1288,(R Z2643 u116 116),Z4071⟩,⟨(R Z490 u106 106),(R Z1654 u94 94),Z3166,(R Z490 u106 106)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),Z3500,(R u71 Z745 71)⟩,⟨Z950,Z2365,Z3953,Z950⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1431,(R u56 Z2755 56),(R Z4103 u36 36)⟩,⟨Z546,(R Z1763 u106 106),(R (R (R Z3233 u59 59) u64 64) u191 191),Z546⟩,⟨Z785,(R u121 Z2106 121),Z3645,Z785⟩,⟨(R u93 Z1060 93),Z2398,(R (R Z3974 u14 14) u50 50),(R u93 Z1060 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1146 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4004 u22 22)⟩,⟨(R u71 Z368 71),(R u27 Z1559 27),(R Z2855 u120 120),Z4131⟩,⟨(R u93 Z635 93),(R u101 Z1896 101),(R (R Z3316 u120 120) u124 124),(R u93 Z635 93)⟩,⟨(R u65 Z840 65),Z2222,Z3868,(R u65 Z840 65)⟩⟩,⟨⟨Z141,Z1210,(R u121 Z2523 121),(R Z4025 u106 106)⟩,⟨Z456,Z1609,(R u121 Z2942 121),(R Z4156 u50 50)⟩,⟨(R Z703 u94 94),(R u101 Z1937 101),Z3388,(R Z703 u94 94)⟩,⟨Z903,(R Z2325 u125 125),Z3936,Z903⟩⟩,⟨⟨Z289,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2700,Z4077⟩,⟨Z494,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z494⟩,⟨(R u71 Z751 71),(R u56 Z2025 56),Z3545,(R u71 Z751 71)⟩,⟨Z1004,Z2375,Z3959,Z1004⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1442 u91 91) u124 124),Z2788,(R (R Z4109 u36 36) u51 51)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1848,Z3246,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z794,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3663,Z794⟩,⟨Z1103,Z2408,(R (R Z3980 u20 20) u22 22),Z1103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1112,Z2420,(R Z3988 u20 20)⟩,⟨Z334,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R Z2800 u120 120),Z4116⟩,⟨Z591,(R Z1869 u116 116),(R Z3260 u125 125),Z591⟩,⟨Z799,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3742,Z799⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1169 71),Z2473,(R Z4009 u22 22)⟩,⟨(R Z410 u137 137),(R Z1577 u29 29),(R u56 Z2869 56),(R Z4138 u106 106)⟩,⟨Z679,Z1905,Z3322,Z679⟩,⟨(R Z859 u89 89),(R (R Z2270 u106 106) u124 124),Z3904,(R Z859 u89 89)⟩⟩,⟨⟨Z181,Z1225,(R (R Z2589 u116 116) u122 122),Z4032⟩,⟨Z472,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3050 u91 91) u124 124),Z472⟩,⟨(R u7 Z722 7),Z1957,Z3427,(R u7 Z722 7)⟩,⟨Z908,Z2340,Z3942,Z908⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1338 u89 89) u122 122),(R u101 Z2732 101),(R Z4086 u106 106)⟩,⟨(R u27 Z512 27),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u27 Z512 27)⟩,⟨Z775,(R Z2061 u120 120),Z3610,Z775⟩,⟨(R Z1021 u116 116),(R Z2381 u106 106),(R Z3967 u14 14),(R Z1021 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1124 u94 94),Z2435,(R Z3992 u20 20)⟩,⟨(R u7 Z342 7),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u56 Z2808 56),(R Z4120 u50 50)⟩,⟨Z595,(R u37 Z1880 37),Z3294,Z595⟩,⟨Z804,Z2198,Z3754,Z804⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1175 71),Z2484,(R Z4015 u22 22)⟩,⟨(R u65 Z431 65),Z1588,(R u57 Z2925 57),(R Z4142 u51 51)⟩,⟨Z685,(R u37 Z1911 37),Z3328,Z685⟩,⟨Z892,(R u37 Z2278 37),Z3919,Z892⟩⟩,⟨⟨Z185,(R u57 Z1245 57),(R (R Z2593 u116 116) u122 122),Z4068⟩,⟨Z483,Z1650,(R u57 Z3116 57),Z483⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1973 7) 37),Z3488,(R u71 Z736 71)⟩,⟨(R u27 Z928 27),(R Z2353 u14 14),Z3950,(R u27 Z928 27)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2745 101),(R Z4094 u51 51)⟩,⟨Z526,(R Z1759 u106 106),Z3211,Z526⟩,⟨(R Z779 u14 14),(R u57 Z2074 57),Z3635,(R Z779 u14 14)⟩,⟨(R u93 Z1051 93),Z2388,(R (R Z3971 u14 14) u106 106),(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1135 7),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3998 u20 20)⟩,⟨(R u71 Z363 71),(R (R (R Z1525 u14 14) u22 22) u29 29),Z2843,Z4128⟩,⟨Z599,(R u101 Z1891 101),(R (R Z3312 u120 120) u124 124),Z599⟩,⟨(R u1 Z819 1),Z2219,Z3824,(R u1 Z819 1)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1202 56),Z2488,(R Z4022 u36 36)⟩,⟨Z444,(R Z1604 u91 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4151⟩,⟨(R Z699 u94 94),(R u101 Z1934 101),Z3384,(R Z699 u94 94)⟩,⟨Z899,(R u101 Z2311 101),Z3926,Z899⟩⟩,⟨⟨Z285,Z1293,(R Z2644 u116 116),Z4072⟩,⟨(R Z491 u106 106),(R Z1655 u94 94),Z3167,(R Z491 u106 106)⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),Z3501,(R u71 Z746 71)⟩,⟨(R Z964 u91 91),Z2369,(R Z3954 u50 50),(R Z964 u91 91)⟩⟩,⟨⟨(R u71 Z319 71),Z1432,(R u56 Z2767 56),(R Z4104 u36 36)⟩,⟨Z547,Z1765,(R (R (R Z3234 u59 59) u64 64) u191 191),Z547⟩,⟨Z787,(R u121 Z2109 121),Z3649,Z787⟩,⟨(R u93 Z1064 93),Z2401,(R (R Z3975 u14 14) u51 51),(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1148 7),Z2463,(R (R Z4005 u22 22) u36 36)⟩,⟨(R u71 Z370 71),(R u27 Z1560 27),(R Z2856 u120 120),(R Z4132 u106 106)⟩,⟨(R u93 Z637 93),(R u101 Z1898 101),Z3317,(R u93 Z637 93)⟩,⟨(R u65 Z843 65),Z2254,Z3896,(R u65 Z843 65)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z1213,(R u121 Z2525 121),Z4026⟩,⟨Z460,Z1614,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z4157 u50 50)⟩,⟨(R Z704 u94 94),(R u101 Z1938 101),Z3390,(R Z704 u94 94)⟩,⟨Z904,Z2329,Z3938,Z904⟩⟩,⟨⟨Z290,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2703 37),Z4078⟩,⟨(R u27 Z496 27),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u27 Z496 27)⟩,⟨Z754,(R u56 Z2031 56),Z3599,Z754⟩,⟨Z1017,(R Z2376 u106 106),(R (R Z3960 u14 14) u20 20),Z1017⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1443 u91 91) u124 124),Z2796,(R Z4112 u36 36)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1865 u116 116),Z3247,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z795,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3665,Z795⟩,⟨Z1105,Z2409,(R Z3981 u20 20),Z1105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2353593 ok2353593)
