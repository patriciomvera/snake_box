import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2483666 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9371806279240076607646) (lf 1080994218402152652) (lf 123159530176596)) (node (lf 7748434236364146507923) (lf 14027432133) (lf 1144050660901912768) (lf 7748434236364146507923)) (node (lf 4228128799) (lf 9150593986187843141784) (lf 1695879) (lf 4228128799)) (node (lf 4228259887) (lf 130307497681093) (lf 1695930) (lf 4228259887))) (node (node (lf 1630343) (lf 55531042054213) (lf 1007715) (lf 139653010145376)) (node (lf 30238650343447) (lf 62128917192781) (lf 3244303) (lf 30238650343447)) (node (lf 53328528744465) (lf 1567303803656110156) (lf 100065759117336) (lf 53328528744465)) (node (lf 450611) (lf 9076870068535266394278) (lf 15033958496) (lf 450611))) (node (node (lf 1433745) (lf 127008023060679) (lf 17114783975) (lf 1433745)) (node (lf 18143619751945) (lf 46734814781461) (lf 3178821) (lf 18143619751945)) (node (lf 6778298373) (lf 12913153249393756454942) (lf 1523868) (lf 6778298373)) (node (lf 105015642742935) (lf 136904835916005) (lf 15302418532) (lf 105015642742935))) (node (node (lf 9731940489) (lf 12175328519692063703106) (lf 69827176546366) (lf 9731940489)) (node (lf 120407194837147) (lf 9076798002144061571222) (lf 3219847) (lf 120407194837147)) (node (lf 96768164659336) (lf 6913040483) (lf 12886392886) (lf 96768164659336)) (node (lf 69823216672815) (lf 15906726059) (lf 14228774996) (lf 69823216672815)))) (node (node (node (lf 2483101701) (lf 106115624206496) (lf 69826572574823) (lf 136353669906516)) (node (lf 5704425491) (lf 13758931085) (lf 3252619) (lf 5704425491)) (node (lf 4228112407) (lf 8255168603) (lf 15033171975) (lf 4228112407)) (node (lf 11745452199) (lf 1062977070778040484) (lf 15302344804) (lf 11745452199))) (node (node (lf 9740205138888510980100) (lf 97926090784102505085681668) (lf 811059) (lf 139653278580836)) (node (lf 118207768879251) (lf 132505178546321) (lf 3211543) (lf 118207768879251)) (node (lf 106113677910169) (lf 121510733455517) (lf 13087473688) (lf 106113677910169)) (node (lf 12550856883) (lf 9076870067985174806694) (lf 16644571256) (lf 12550856883))) (node (node (lf 1433759) (lf 1646665) (lf 16577781943) (lf 1433759)) (node (lf 88520954929289) (lf 46734747664404) (lf 3195211) (lf 88520954929289)) (node (lf 10847144907794593103878) (lf 1843297) (lf 13423050824) (lf 10847144907794593103878)) (node (lf 1107989974220161174) (lf 136904835915977) (lf 16107724912) (lf 1107989974220161174))) (node (node (lf 1812111379) (lf 1925325) (lf 2089209) (lf 1812111379)) (node (lf 102815008776339) (lf 119311441764553) (lf 1278087) (lf 102815008776339)) (node (lf 127555161342088) (lf 6913024035) (lf 13893025846) (lf 127555161342088)) (node (lf 106115691405487) (lf 1941613) (lf 15034081376) (lf 106115691405487)))) (node (node (node (lf 1105927) (lf 811075) (lf 8855513644349823500462) (lf 15436791910)) (node (lf 86321931657363) (lf 663631) (lf 3326211) (lf 86321931657363)) (node (lf 14966595743) (lf 14832853147) (lf 15435874311) (lf 14966595743)) (node (lf 16040452263) (lf 1892455) (lf 17047175294) (lf 16040452263))) (node (node (lf 900803498022609030) (lf 125908377215173) (lf 2023603) (lf 136355548954736)) (node (lf 118209782145171) (lf 14430150867) (lf 3178785) (lf 118209782145171)) (node (lf 106113677893777) (lf 14832804045) (lf 14362542104) (lf 106113677893777)) (node (lf 303125) (lf 57731273498697) (lf 1695939) (lf 303125))) (node (node (lf 1187857) (lf 468418346611146760) (lf 136905708339416) (lf 1187857)) (node (lf 972865490711134356) (lf 990910679573217476) (lf 3195229) (lf 972865490711134356)) (node (lf 1035927981531652230) (lf 53332555735073) (lf 1753244) (lf 1035927981531652230)) (node (lf 8120639543) (lf 15638241481) (lf 116561655005256) (lf 8120639543))) (node (node (lf 10403094675) (lf 1925339) (lf 17114734785) (lf 10403094675)) (node (lf 720662262378037388) (lf 123709622509721) (lf 1572871) (lf 720662262378037388)) (node (lf 129205167055019) (lf 1053968771944571074) (lf 125356540198966) (lf 129205167055019)) (node (lf 140200686117047) (lf 7584194661) (lf 15436734566) (lf 140200686117047)))) (node (node (node (lf 581639) (lf 1859779) (lf 508967238281003056) (lf 125359358771296)) (node (lf 116558434312338) (lf 1695943) (lf 3178765) (lf 116558434312338)) (node (lf 14966579351) (lf 1810525) (lf 16644104312) (lf 14966579351)) (node (lf 7583703057) (lf 468430992672604198) (lf 1572943) (lf 7583703057))) (node (node (lf 385055) (lf 1026937276964839618) (lf 135255098540210) (lf 385055)) (node (lf 7896026205551422750854) (lf 14430134419) (lf 3309863) (lf 7896026205551422750854)) (node (lf 303139) (lf 8265136760400524181660) (lf 131951596797976) (lf 303139)) (node (lf 279253966913945638) (lf 66528037642341) (lf 1753283) (lf 279253966913945638))) (node (node (lf 5435957257) (lf 8560226109437932765320) (lf 1933532) (lf 5435957257)) (node (lf 1269787) (lf 990910679573102740) (lf 3318163) (lf 1269787)) (node (lf 15637815463) (lf 53332488618016) (lf 16107405424) (lf 15637815463)) (node (lf 104466155454618) (lf 1925227) (lf 126457259802696) (lf 104466155454618))) (node (node (lf 12013723795) (lf 6241755205) (lf 1974497) (lf 12013723795)) (node (lf 990878240020267148) (lf 136903762026697) (lf 13422362631) (lf 990878240020267148)) (node (lf 892977) (lf 486445941139456036) (lf 139650191573046) (lf 892977)) (node (lf 140200551866543) (lf 15906726117) (lf 16644694136) (lf 140200551866543))))) (node (node (node (node (lf 1204359) (lf 12953575601) (lf 1957999) (lf 125358553464916)) (node (lf 1220629) (lf 15906513101) (lf 3162371) (lf 1220629)) (node (lf 6375612447) (lf 9150593986187708924056) (lf 14227767303) (lf 6375612447)) (node (lf 4228243495) (lf 130307766132933) (lf 14228602964) (lf 4228243495))) (node (node (lf 1122313) (lf 55530236715013) (lf 1007699) (lf 126459138850916)) (node (lf 10256524826167014998022) (lf 62128917192777) (lf 3260687) (lf 10256524826167014998022)) (node (lf 1297054836638023696) (lf 123709890978005) (lf 12483493912) (lf 1297054836638023696)) (node (lf 417827) (lf 8781695141208057757862) (lf 15302393956) (lf 417827))) (node (node (lf 1695889) (lf 7896134315035445444742) (lf 17114783959) (lf 1695889)) (node (lf 252219172996694036) (lf 51132995510293) (lf 3211591) (lf 252219172996694036)) (node (lf 1368103) (lf 122610245099679) (lf 1573020) (lf 1368103)) (node (lf 135802505322663) (lf 128108608659657) (lf 15435874371) (lf 135802505322663))) (node (node (lf 10805715085) (lf 1695949) (lf 69827176415294) (lf 10805715085)) (node (lf 102814874558611) (lf 9076770979996205891734) (lf 10200743943) (lf 102814874558611)) (node (lf 127555161342116) (lf 7181475939) (lf 12214362166) (lf 127555161342116)) (node (lf 69823216672799) (lf 16040943787) (lf 1753167) (lf 69823216672799)))) (node (node (node (lf 4630585349) (lf 565315) (lf 62129856897071) (lf 139652204838996)) (node (lf 1677893637) (lf 15906611405) (lf 3260675) (lf 1677893637)) (node (lf 6375596055) (lf 4501428942933745877018) (lf 15033491552) (lf 6375596055)) (node (lf 12819226795) (lf 1044961022799544484) (lf 15436562534) (lf 12819226795))) (node (node (lf 10268844169) (lf 97926681079912863791333380) (lf 679987) (lf 131956831289446)) (node (lf 100615985504407) (lf 1728595) (lf 3277079) (lf 100615985504407)) (node (lf 88521223381137) (lf 14832853149) (lf 109961363914776) (lf 88521223381137)) (node (lf 12282388627) (lf 1908841) (lf 17047224446) (lf 12282388627))) (node (node (lf 1695903) (lf 468418346611163204) (lf 16577650871) (lf 1695903)) (node (lf 119307817394327) (lf 414377900465750036) (lf 3244363) (lf 119307817394327)) (node (lf 12282355879) (lf 53332690051153) (lf 1278031) (lf 12282355879)) (node (lf 1107986125593821334) (lf 16712016103) (lf 16644595832) (lf 1107986125593821334))) (node (node (lf 1812127763) (lf 1925327) (lf 2089201) (lf 1812127763)) (node (lf 120409073868947) (lf 136903762043093) (lf 12214255623) (lf 120409073868947)) (node (lf 127555161325704) (lf 15504023779) (lf 116560447045686) (lf 127555161325704)) (node (lf 106115691405471) (lf 62129722712165) (lf 15301640271) (lf 106115691405471)))) (node (node (node (lf 73735) (lf 1614019) (lf 9372026984762365821102) (lf 16107880560)) (node (lf 117108257235091) (lf 647239) (lf 3350935) (lf 117108257235091)) (node (lf 10671579287) (lf 14967070875) (lf 15436144742) (lf 10671579287)) (node (lf 16040583343) (lf 61029808136231) (lf 1572931) (lf 16040583343))) (node (node (lf 1207006482650996740) (lf 125908377247941) (lf 1859795) (lf 139654083887216)) (node (lf 118209782210711) (lf 14698586323) (lf 3277089) (lf 118209782210711)) (node (lf 106113677861009) (lf 121510330736797) (lf 123155503644696) (lf 106113677861009)) (node (lf 30789681315860) (lf 66528037642343) (lf 14227767363) (lf 30789681315860))) (node (node (lf 5435957261) (lf 128107668906183) (lf 8523833451) (lf 5435957261)) (node (lf 972861642219094152) (lf 990910679573217428) (lf 3277149) (lf 972861642219094152)) (node (lf 11879637157) (lf 53332622934096) (lf 15033663584) (lf 11879637157)) (node (lf 66524279136281) (lf 16175145161) (lf 14362935368) (lf 66524279136281))) (node (node (lf 12013707411) (lf 1053962173398220994) (lf 2040049) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 136903762043081) (lf 1572999) (lf 8117288054694580748428)) (node (lf 15704899755) (lf 1876069) (lf 126456051843126) (lf 15704899755)) (node (lf 105015911309487) (lf 7584194637) (lf 16107044943) (lf 105015911309487)))) (node (node (node (lf 1122439) (lf 1613893) (lf 508967238280806448) (lf 126458870415456)) (node (lf 1237015) (lf 1827023) (lf 3244301) (lf 1237015)) (node (lf 14966841503) (lf 53332555817045) (lf 17046683655) (lf 14966841503)) (node (lf 12953460911) (lf 495453140528185382) (lf 1695936) (lf 12953460911))) (node (node (lf 9961593105864873607174) (lf 1630279) (lf 16712130791) (lf 9961593105864873607174)) (node (lf 1253401) (lf 14698569875) (lf 3244331) (lf 1253401)) (node (lf 6778298403) (lf 1826911) (lf 136349643374616) (lf 6778298403)) (node (lf 279253966913945622) (lf 62129454227529) (lf 15033172035) (lf 279253966913945622))) (node (node (lf 3288604689) (lf 8560262138234951729288) (lf 2089087) (lf 3288604689)) (node (lf 155033153003538) (lf 119311441649815) (lf 3285391) (lf 155033153003538)) (node (lf 11879620745) (lf 15101321433) (lf 16644276344) (lf 11879620745)) (node (lf 104466155389082) (lf 4501501009324950700074) (lf 131954818023496) (lf 104466155389082))) (node (node (lf 14161207443) (lf 5167947789) (lf 1974465) (lf 14161207443)) (node (lf 990879889489035404) (lf 119311307448473) (lf 13422878792) (lf 990879889489035404)) (node (lf 892965) (lf 468429893160960036) (lf 1573050) (lf 892965)) (node (lf 140200551866527) (lf 16175177957) (lf 17046683727) (lf 140200551866527))))) (node (node (node (node (lf 1597587) (lf 12953575585) (lf 62129856929895) (lf 126458065109076)) (node (lf 1677893651) (lf 14832738501) (lf 3195139) (lf 1677893651)) (node (lf 2080595991) (lf 1794139) (lf 14228185172) (lf 2080595991)) (node (lf 7449468967) (lf 130307497435301) (lf 1753274) (lf 7449468967))) (node (node (lf 40133852274697) (lf 55531042086981) (lf 1007667) (lf 131956697071716)) (node (lf 10256632915856606773254) (lf 62127843385361) (lf 3293455) (lf 10256632915856606773254)) (node (lf 1297089471455674384) (lf 15101305051) (lf 12886147096) (lf 1297089471455674384)) (node (lf 417811) (lf 9076843046387410583718) (lf 15436611686) (lf 417811))) (node (node (lf 1302663) (lf 8486430125394151096454) (lf 17114783927) (lf 1302663)) (node (lf 252215324504653832) (lf 50583239802948) (lf 3227975) (lf 252215324504653832)) (node (lf 56628540137507) (lf 9371954918371161129118) (lf 1278019) (lf 56628540137507)) (node (lf 855784546461073558) (lf 15638257893) (lf 15436636262) (lf 855784546461073558))) (node (node (lf 11879456909) (lf 1679555) (lf 69826371108926) (lf 11879456909)) (node (lf 120407060603027) (lf 9076798002144061472918) (lf 10201653272) (lf 120407060603027)) (node (lf 1044931881714614408) (lf 6778806307) (lf 13087719478) (lf 1044931881714614408)) (node (lf 1432213954964602910) (lf 15772442795) (lf 1753295) (lf 1432213954964602910)))) (node (node (node (lf 4630683653) (lf 581699) (lf 69826572574767) (lf 15034138720)) (node (lf 5704458261) (lf 14832738445) (lf 3285391) (lf 5704458261)) (node (lf 6375858207) (lf 14967087323) (lf 15301640199) (lf 6375858207)) (node (lf 16040452267) (lf 1062975421309026468) (lf 16107651184) (lf 16040452267))) (node (node (lf 13490069641) (lf 117111747322053) (lf 2023651) (lf 136354877866086)) (node (lf 118208171548823) (lf 6107603027) (lf 3195163) (lf 118208171548823)) (node (lf 106113677893785) (lf 15101305045) (lf 13892780056) (lf 106113677893785)) (node (lf 12550824083) (lf 62129454243941) (lf 13423370312) (lf 12550824083))) (node (node (lf 1695919) (lf 468414498119122952) (lf 9372063017957162926262) (lf 1695919)) (node (lf 119307280490633) (lf 50583239688212) (lf 3260747) (lf 119307280490633)) (node (lf 15503581351) (lf 53332690051105) (lf 1695900) (lf 15503581351)) (node (lf 1107989974220062870) (lf 15638257865) (lf 17047249022) (lf 1107989974220062870))) (node (node (lf 3025491222364862709779) (lf 1794243) (lf 2089185) (lf 3025491222364862709779)) (node (lf 981871590655615122) (lf 119311441764505) (lf 12214919222) (lf 981871590655615122)) (node (lf 3154468899) (lf 15772459235) (lf 14362787894) (lf 3154468899)) (node (lf 106115691372719) (lf 7584194667) (lf 15302516836) (lf 106115691372719)))) (node (node (node (lf 188423) (lf 1630403) (lf 1974385) (lf 16644751480)) (node (lf 117108525670547) (lf 778319) (lf 3178761) (lf 117108525670547)) (node (lf 12819095707) (lf 14698569883) (lf 16107044871) (lf 12819095707)) (node (lf 1450033) (lf 495453140528414790) (lf 1597632) (lf 1450033))) (node (node (lf 13691388045) (lf 954875284611965122) (lf 1859763) (lf 139654620758136)) (node (lf 6715326495144419672198) (lf 14295916691) (lf 3211559) (lf 6715326495144419672198)) (node (lf 2617548835) (lf 14832803997) (lf 125354526933016) (lf 2617548835)) (node (lf 1499191) (lf 62129454243913) (lf 14228676692) (lf 1499191))) (node (node (lf 2214731785) (lf 128106595147913) (lf 8523833435) (lf 2214731785)) (node (lf 972865490711134344) (lf 972894631594852500) (lf 3277151) (lf 972865490711134344)) (node (lf 11208532105) (lf 53332622934048) (lf 15302099044) (lf 11208532105)) (node (lf 8120639513) (lf 16712016073) (lf 123158724870216) (lf 8120639513))) (node (node (lf 14161191059) (lf 1679437) (lf 2040033) (lf 14161191059)) (node (lf 990879889489084564) (lf 119311441666201) (lf 1105987) (lf 990879889489084564)) (node (lf 352293) (lf 59930162274341) (lf 131953610063926) (lf 352293)) (node (lf 105015911309471) (lf 7315693645) (lf 16107823216) (lf 105015911309471)))) (node (node (node (lf 1237127) (lf 46734412161093) (lf 508967238012370992) (lf 131956428636256)) (node (lf 17044108140563) (lf 1958095) (lf 3162383) (lf 17044108140563)) (node (lf 1318945) (lf 53332555767885) (lf 17046757502) (lf 1318945)) (node (lf 12953460881) (lf 128108608413863) (lf 14228652116) (lf 12953460881))) (node (node (lf 1187975) (lf 12027628456416746422278) (lf 16712130775) (lf 1187975)) (node (lf 18143619768341) (lf 8043744303020015894674) (lf 3277119) (lf 18143619768341)) (node (lf 303109) (lf 69825498701915) (lf 139648178307096) (lf 303109)) (node (lf 252231819058266134) (lf 66527500738633) (lf 15033983072) (lf 252231819058266134))) (node (node (lf 5436088337) (lf 8560262142083443769480) (lf 69826438225983) (lf 5436088337)) (node (lf 155037179559963) (lf 9076798002144061571270) (lf 3252619) (lf 155037179559963)) (node (lf 15637815461) (lf 15101272225) (lf 17046929534) (lf 15637815461)) (node (lf 102816283967642) (lf 16040960235) (lf 136352864600136) (lf 102816283967642))) (node (node (lf 12013756563) (lf 7315628109) (lf 1843393) (lf 12013756563)) (node (lf 2214846491) (lf 136903761928345) (lf 1695751) (lf 2214846491)) (node (lf 486415150853947404) (lf 486445941139210276) (lf 1597626) (lf 486415150853947404)) (node (lf 9371810785588751483038) (lf 16175177933) (lf 17047347326) (lf 9371810785588751483038))))) (node (node (node (node (lf 13020315782) (lf 12953460897) (lf 69826572574827) (lf 131955623329876)) (node (lf 46730922074131) (lf 15906480325) (lf 3227907) (lf 46730922074131)) (node (lf 6375596059) (lf 6376104027) (lf 1753223) (lf 6375596059)) (node (lf 7449600047) (lf 1062977070778040516) (lf 15033909344) (lf 7449600047))) (node (node (lf 9739988966106397196292) (lf 55531042021381) (lf 811091) (lf 136354743648356)) (node (lf 100615582834835) (lf 62128917192721) (lf 3326223) (lf 100615582834835)) (node (lf 106113677910173) (lf 14832853205) (lf 10201096216) (lf 106113677910173)) (node (lf 3691405331) (lf 9076870068535266164902) (lf 16107700336) (lf 3691405331))) (node (node (lf 1433735) (lf 8486466157489704943750) (lf 16577781975) (lf 1433735)) (node (lf 252219172996677640) (lf 50583239802900) (lf 3342663) (lf 252219172996677640)) (node (lf 56628540203047) (lf 9371954918370892693662) (lf 1597596) (lf 56628540203047)) (node (lf 1107989974220161190) (lf 16175145191) (lf 16107044931) (lf 1107989974220161190))) (node (node (lf 1543675923) (lf 1794253) (lf 1148553160883421374) (lf 1543675923)) (node (lf 120409073885339) (lf 9076798001593970114710) (lf 1277959) (lf 120409073885339)) (node (lf 127554490237064) (lf 7181492323) (lf 109963377180726) (lf 127554490237064)) (node (lf 106115691405495) (lf 1071986469458690218) (lf 15033172047) (lf 106115691405495)))) (node (node (node (lf 4630814725) (lf 680003) (lf 140203773485287) (lf 15302574180)) (node (lf 5704425477) (lf 15906480269) (lf 3293443) (lf 5704425477)) (node (lf 3468267126628559306774) (lf 14832853203) (lf 15301927012) (lf 3468267126628559306774)) (node (lf 12819226791) (lf 1062977070777794724) (lf 16644522104) (lf 12819226791))) (node (node (lf 13490135177) (lf 125907840344261) (lf 2023635) (lf 139653412798566)) (node (lf 118209782161559) (lf 5704933395) (lf 3326235) (lf 118209782161559)) (node (lf 123705863938201) (lf 15101304989) (lf 116558433779736) (lf 123705863938201)) (node (lf 417829) (lf 66527500755045) (lf 1695811) (lf 417829))) (node (node (lf 927837191354318982) (lf 468418346611163144) (lf 2039929) (lf 927837191354318982)) (node (lf 720660063086346376) (lf 121510599237781) (lf 3342667) (lf 720660063086346376)) (node (lf 15503646887) (lf 53332689952801) (lf 14228357204) (lf 15503646887)) (node (lf 3825655833) (lf 16712016101) (lf 13422420040) (lf 3825655833))) (node (node (lf 10134659219) (lf 1925315) (lf 2089153) (lf 10134659219)) (node (lf 981886983952621714) (lf 136904298930391) (lf 1523847) (lf 981886983952621714)) (node (lf 1342130966160039970) (lf 15772475619) (lf 123157516910646) (lf 1342130966160039970)) (node (lf 106115691372703) (lf 62129722662989) (lf 15435874383) (lf 106115691372703)))) (node (node (node (lf 319495) (lf 1728707) (lf 508967238281003088) (lf 17047404670)) (node (lf 117108525703317) (lf 909391) (lf 3211529) (lf 117108525703317)) (node (lf 14966579355) (lf 999920078253867162) (lf 16107233392) (lf 14966579355)) (node (lf 7583703087) (lf 495453140528414758) (lf 13423345736) (lf 7583703087))) (node (node (lf 385041) (lf 1026932878649893058) (lf 1728691) (lf 385041)) (node (lf 7895918115861830975622) (lf 14698602707) (lf 3227943) (lf 7895918115861830975622)) (node (lf 1351717) (lf 14832738461) (lf 126454038577176) (lf 1351717)) (node (lf 34638307581975) (lf 66527500755017) (lf 1753155) (lf 34638307581975))) (node (node (lf 3288473609) (lf 128107668906121) (lf 1941725) (lf 3288473609)) (node (lf 972865490711117960) (lf 990909030104334484) (lf 3293535) (lf 972865490711117960)) (node (lf 11879637129) (lf 53332622835744) (lf 15436316774) (lf 11879637129)) (node (lf 104466155454634) (lf 9150666052579048063176) (lf 125357748158536) (lf 104466155454634))) (node (node (lf 10403111059) (lf 6241787981) (lf 2040001) (lf 10403111059)) (node (lf 990879889489084556) (lf 123709622493385) (lf 1597575) (lf 990879889489084556)) (node (lf 401445) (lf 486445941139456068) (lf 136351656640566) (lf 401445)) (node (lf 140200551866551) (lf 16175177963) (lf 16643981391) (lf 140200551866551)))) (node (node (node (lf 1368199) (lf 55530505183301) (lf 508966138500743216) (lf 136354475212896)) (node (lf 30238247673875) (lf 1712209) (lf 3211535) (lf 30238247673875)) (node (lf 53328528793625) (lf 1567305453124927564) (lf 10470227992) (lf 53328528793625)) (node (lf 16174817457) (lf 9076870068535266394310) (lf 1753280) (lf 16174817457))) (node (node (lf 1302673) (lf 12027736546106338197510) (lf 16712130743) (lf 1302673)) (node (lf 18143619768329) (lf 1744981) (lf 3350935) (lf 18143619768329)) (node (lf 827429) (lf 69825498701855) (lf 12215091254) (lf 827429)) (node (lf 105015642841255) (lf 66528037642313) (lf 15301640259) (lf 105015642841255))) (node (node (lf 5436219409) (lf 8560262142083443753096) (lf 69827176546398) (lf 5436219409)) (node (lf 102815008792731) (lf 8191327264458147414166) (lf 3187075) (lf 102815008792731)) (node (lf 15637717129) (lf 1859683) (lf 12483739702) (lf 15637717129)) (node (lf 1564735) (lf 15906726115) (lf 139651399532616) (lf 1564735))) (node (node (lf 14161240211) (lf 6241755149) (lf 16175079617) (lf 14161240211)) (node (lf 2214846487) (lf 9150593986187843240136) (lf 1105999) (lf 2214846487)) (node (lf 3288719399) (lf 130307766132963) (lf 13423296584) (lf 3288719399)) (node (lf 9371810785588483047582) (lf 15906676941) (lf 14363033684) (lf 9371810785588483047582))))))
set_option maxRecDepth 524288 in
private def p2483666 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c62395c43705cd1ca6204845e8e4f0fac1b183788e4b0ab418d82c6845f08bc1e183868e470fe422c450b8b36142a390c0150026031238fc569000a13da38ec39f074a0644209471b86360c741304719880e129238bc36b083e10741f48403070e0e7c10d87158476092a389c40908c11c4619e833f0ca51b3e36782e680db0abc04f806c8e1f001426c470d855e0b1a385c3f10d6d1c2615086528e0f001426d467f800a1402332c4770cfd129e14984a7047d02e6089807701710b8616f82e1088e09122e6c1ad04d9172e07386a28b93068c0d2848685130a2416b45c585160a1c16b45c18aca07622dec1a903ee075a2dcc43103b116d606b80cf05da02e22d8c43705ad16b60d081ba8b2b06840dc43a3874610b41d3456581d609b22a3c00509d114a610982d68a17001427040078a2e001a282c50b0b29139627285288a0314642b244f789da151a270c4f309c113a628285b489bf141c26f44dd8a26137226dc4e909b5136628784d889af147426b44d189f61342189c299062509ce2808272842b008410a4151803e0542123c299048d090e14c8242848b0a6412244bf8a0212fa11fc293047d08f6149823c847f083411f423d841a08f2139c4f704e500160028272800f172400345958b7a001a294c529000d15962e580068a8f159400344e18b2a001a26fc5b9000d13762e2800689b7151c00344d98b82001a26bc5cd000d13462d68006897f16c4003426d84da001a10ac215000d085e10b800684cb099400342138426001a10cc219000d12be25f84ae8077136401d400189b20002264c4d909ad122e26d848a896f137425b44c589ba1312252c4e109911216270848489431384268449d89be127201dc4a50075127624e803a891f128401d4001891e0002245c48b0001122600a848886d308441b44193853a064a11cc66504711a661d786988627085418941f3835207ca0a4c017029108ae105822a86830a541a04229841608a2014c0130051009e0098026847f006411f423d803208f2052c0150149028e00a80a2846b084c11a4031803600c205bc01d016d02e600e80b8816b007405a415183120542208c29d08211c1600f8150868b0a6c1a242bd842e0af211bc213046d104e14e841286e308641b8434785360d1a123c215048d090e10a8242848b085412246e5831a1b9208bc29b022d1a3e204868e8e07111c120839e8d97090436544a3894600ea34bc0010d2e12a2339c3c50ce51c06216838c8dff0dac1c44485890a000237ec0830cdd1bee05881c88df30de421481b28167112c05981c889df160427746f7811a1b1237ac02b019d193e16082c4896312c401d41238076048c258c49d09be12c225ec4470c9d0b96020803f04010b7e16f842f05c907960f284bd0075128e26d84a286230c440ec46f383a2075429046f184820b72160c42705820dea33cc1c9038e02ac33c46ef8296071a376c3b3077e1762187c30f061a0b72375c0af05ea00bc06a41ed83de07b4027425d833a0972374c0af01a91b9e151841e89df13bc02746e587c605ca371c02d02d1120e26f848300011b860bf84188dbf07442b046dd811a048a36dc2e305ca0adc1a246d9866a133e16b82d905620c02130c4cf04c11b5e18c86d587d21162369c1a103791a0617486808da30ac417482d28d9f10cc1d446cd83aa023406346cb805e096a1b4c36706d21902364c423058d1226050809f09111b1e0d081b28d77088435d46c5836610ac16343d585e60f54228449f893e00ea361c36107291b060a781c68d7f0a8c1ac46bd8162072a265c4cb04c11aee1b083768d7302bc17142fd85fa114235bc22107760df232ec65d06f51ad611082cc8d67086c16646b1811a0b22357c0af03911ab614780fa899b03240b0448d84c2123426646ab815e072a354c36b088e09041e183a48d4f0f140b146a5802a005c0de469f864e1a7a351c1a903ce0762350c31101d912f625184db09791a7e15982d68d3b0dac11883c307151a6e1b683868d330d841bc469789c2121234ac2a7083d0c4e12383cd0485064e1ee8413032606340eb4117822e0c4c1a24693849a0164125469188560b22347c361072d1a362128462825f04b409785a0831f066c104818f02d11a2e11883868d13102420b468784820b9a342c4770a49132626482608d07025c340c33505620b4a331c1e90cc507ce0a581f3038919fe23a85a08cfb11dc2cb467b83ce072233cc14b009d19de21f84508ceb0dac1c3467386d60e2a338c241088e0b8a337c1a103a206ca336c361075e0dea335c46f0a3919a60ef82088ccf001c332c213042a096a331c1eb009d0a060a5828103da198621881cc850307b40e2425d8336013a11cc25d04b60a0411c465f84820e92256c4e10959197621382c88cb70bec04980d28b6b16d4003457d8afa13bc003465988da168232bc2fd05ea185232ac40b080a194e01d8261093e1384264465185620b8a327c36b078a0e82326c33508b1192e15882dc8c93024c15a82d2894f131c249c03b0926129a323c21b0591191615d84388913000401d848509c2127a243c0010912121a321c2250c830004130848709ba132a248c0010926124231fc3c7029e05a2137c26f000d18f60a3840b072d18ee11882d08c7318e431183b30c4918e61dc83af0c5518de2b883b90ae9) (q (ReplayFast.packedGroup 6 0x1360d481d6806300c42fc84770b3500c6018859a80970cd436a4043889606a435740318bfa09ac14c804d00960a6c22d85e500621cf4100403184d617942fa81df089e0a6414d826303ce15a40e885ad0b2a026c0a1829d05be17c41d984090e26051c0a2846508460c24229810b0406033401881370d8e010c296808d0a9a178423e87a505620ba436c8385046d010e03385e505360a6404d82df0b5e13f405d82ed01461784254808f090900c62fa809b053a17c414d829905be10542d784fd04c605840b1825707ae00c417882ed0bd208d4384868907d20e3438087a68063010c01840cd83ce15a4041866f026e010c0b0816304ae0334018426b8b0209ac0eb81ad097d09ae026826b02e51ec6042808b09211b3e0ef85b8853b0a6414d829d0d9d17f623785fc80ef071c03b81c48f5f04b410447ad88961aba39ec73d097d17d62fa847b0b351eae176864a8f5308841be46cf888e1b3a3d3c43305cd1e9618c83350ea617823d1c3ad0b451e8621481b88f3f023429d4793845a0ccc168406381ea03e403180348f030be431d4375811a1d7c1ba81b2810f021c38647758e4611641ff871e8ebb0ef411083ea8eaf118c0c3845e8e93039c0ec473587c2075a399c0e7062d10b621983868797083421642db87960b6a036c08700d903ae00180ea84571ccc11542cb85961d5a32ac7350ca91c4614b87808e130a443844707811e1d7235dc2950e2110b614a842c8453082c114454b8a961d220d3c3c50e0d01b60d3806c87630ec435d46b988961ae2185c455061508be1b5822e894f006425346bd88961af239ec44b0f2519661fc873c8c43188432c467f8bf219fa189c0210625091e0108246848b0084122458f8eea163a3c6c08d036517062fe800509ad062e1b083b106f103ae07581ad04e217040c581dc83d307a40b9405b80ba016c20d411b8f1a046c0ea85a90b1e079c0d4879f089602c60e480b10a011e7e08d81d50c291e760a7844903f91d1e0f381a9038d197e0d5850080ef112c03b402d879a11240a78241005a0e940ce819b0f3d00b60a783cd005a197a216c33d0e8d00b621a842d029e0f34016476582a6082234dc2310cfb0f4434d41fd878a1d9208dc11b0f1a10fc3ce86bd08ee138208dc4770f1a116c1a4867d0492007c3ce814f048a052c21f84e1035602c43c981c9022e046c1a281fd04e205cc0ee464786be109c323838a86eb04ec1ba479f886a1e6a3cec4770b3d090e01082428f3707b4059804e8f330c6422c467d816e19f21d6c13f07e20eb23c6c78d039f073c0ea85768f1b02ec23b878c8f270ae405882e685b710fc16d845087ab007400f81ca816f11dc1ea859e80ef01dc05b402d8f26071c0b4802d03d9044e0d481e70392071c0a58799033a013c08986a28f330a34104479788ee11cc2d3479588ee16720c5c18b02e51e4e00d801f02d11e4639c849f067e118a1d6c361075a0de23c6c78d0ac11e3e1b083ad072d1e360e785248f1700bc0b542cb841e082c16540b7822602da129c3a104a60ea23bec09705f60b6235ec1ab0d790b6e0a783cb0efa0e8416d843503951c1e1b58215074919862a68706838b19840e2474b8bf20fe41ff867e874f111c1e68241074d0fae164842706ed0dd61ba83eb055a0b22328c42906f10d8e1b1874a839b06740cd81ed009e02ac0e644c1815e112c17686508453120c2608228890f04ec243428d8262049c02740f181ea03c4146803480af015c02c841e86af016402a83568f1300b412c476385620bac21e87630ca20b7408c82d3061a0d123c3c1430b290f5621e83d48f0b019c2424783823a08221e0c43b078211423c0c40d080e194a3bfc2a3076a1a223bec3cb074d1dee10e824a8d870eb420486c28d1f0eb43474779850a116216ec2e305ba046403780b48eef1c4c21083948eeb11dc2bd4773846a0e1a35bc13f0d6d126624e849900651dc615183568ed7114c3b5476f85620b423b6c4090e26119422987108ed711543294769864e0b4a3b3c45508bd1c261538708871f0a141c7476586d60e921c2c2d7070a11623b1c43d05d6192a3b0c18902e51d7e0a081b28ebb00240d9475b835a038c0ec467b835219ea3acc1ab04251d5e1668725043a194a3aac377084e0b123a9c08d058d195620f8419054e0a8432a47518baa0904306474f855e0b223a6c0ff02160d523a5c4cb06ca121a3a4c4e70a8a194a3a3c4cb098a08f23a2c40708c11d0e148829506a51d0635284ea87870a4414b841687130dac1e183888d0f111c343409d810e027406143eb87de0fac1ba826109220abc04382c88a8f17842a345ed8e7a17b239fc50b07fa169a39ec3fb07fe1c3e2fa8005000d17b631285ed07fa1c3a39dc55907f6155239cc1e303c2127a25dc11f0212030a0b7c487097605ba38cc41f0e320a9c24f473784f20c7a310c46f08fa188232cc6590b551cd61488297083917ee10b82190871134e2fd846f0b311236150831d06a509e6163827905910c7e24684d3063d1a5e23e847b0c390d0634b83408e67083c10582c88e631cc42d5846b0b4d1cc6237847b0c651a5e1568307058d0c2e156831b067a0c2a052c697014908ae24e849f0982121415782c7059209e411544b18202040c231412589620492397c297052a117a396c40708bd1c6620f84190542) (ReplayFast.packedGroup 6 0xb2e1e0862b05461c942f785c30a22107c20b8195032e0664165833f0ee20474080820903ce15cc0e880fe8597101c165831d0e2101ee2c582990c5a0f0431586ed0c720f3c391845907fe166c075855700f602621f5c1990e310f5617a86e8879f155c04a84dc878f0e1402780df03b10f0623d85a4877b079c3d743bb84360e3203dc07b010e166c19584dd01220394031407b805e113c28983f906da19f410985a5012204b423780d7019e0bd4053807900f6113421c43a9812e03ea199c333045a1df20a0c02f079a059a09dc3b903aa0234355814102760fac112870d0f85068e1de83bb03450bf601783d485df0f1c33082da85d70ae405482e2814706f40dc81090145009e1df802682fb116c0be859e84f710841bc424f879e09ec2348677078211d4127427b84f610cc1b683a90f0109ee118868b07f21c041d482d8849f1ee412287630b3d05f617582ef00cf002c2d5405388760bf201dc405049d00ce337800d034200cc0cc8197007605242ca81bd0f0a1ce201dc4b50972121401d806703c616b2019c17d0832107c13d840d00a600cc24c849b03c612dc0a487a08e6f0cd42a147018dee150a37fc26704e2100237dc45f08ca06043b546f7812a1382327c221077a1974044808f0d82193a085c10b0b591bd636c87b88de306ac37d418b827e062a243c141090d00a600480288d830c7418d82c30d810fae046837507d51ab62ea86b70c31196618e87c68bdb19642f683f70c49104639a876087c71ab422c418d87c6063420846cb84e600142fd46c184220dea272c221077a1b040d883ea85a7000c2724145837206ec0a38145091101ae042806b01850b461f081dc849f0d9c1ca401985a20b4a009c0190026093a212c0950a090b46168809504250dc609c8640857b0f941b8410780fe0af207fc0ff096210940dd4105820e041434681ba8d93112438046c1877a1ea2357c4490e7d1aae0ea86f68c870f34321436388961aba108c21106c5198e224873c8cc310c4331464385ea1b2a2fcc4310bf114b609986f489930cb43304073835201ca239c02b02c110f61e286fe853b114c22a842305390dde0488006869b112c35542c7858e0522105c20b04220dda058c44b01610bce01580d684ef09dc18f420d841a08441ca42db88921b02163c4c90971021e19b8086853b1cdc364416d82da05f2131c32b04c5002e005857b014b150c0ef87be810f0ffc22c400b814a1e5c2d0859d0f720b1c00580870a5a0d32043c7b90a4a16840468725059a021c2a1829d0f6a0d3214ec2f305b5029614e85a10f720b1c005859d0af6029418c8459069a0fe41ff842b8a1603ac27040a58f7214942d0808d01490d3609f85a285e7003c10d813709e2164c2cc83d9071a168c09d864285b70cdc195850a858f046c29241a38b4e11cc2d4400b8f7214942d0859d0016068c3cb40a58e4a13c42c98599058e108c2cf846308c210f419f840d080e0294384859706b2048416541a38f7214942d0800b011a06cc3638425034615820d2c2270b91068e23087130b3e100c16d85a4814b0b1c15584230b3e118c38982f306761bc42d2400b811a13c42c985a90dee06cc363842b0346069434686b1067e0d3436680c3001602921edc40707b51f1e11282cc8f8b0c7415083588f871c943204497890a125c014452788aa0cf4231420f841e082c2d986b10a4d1dde2048776871b0db41c6476985661da23e0c09b0b591efe3ad84e08f7b102423247bb811e1d7a3a7c0890e9d1ee62cf857b0a860204270404380861582394c4090e511c36044870c8c8b06b432242fd87920bf2040c091010119861938660810306b405480808f4f039c3d347b7800a13421c9c39308c9020615c808084ab09541224729872e108439447938126137a32dc14f0892069a12dc02f04620f4412d452d86321ed21eac0af0cb61e4a1d4c3270a590af618a82bc83eb06ac26b41f38122135a095c633075a18a2021c043015e167a021c59f0af6150c22581a907aa07cc02181f5009e0ea40954529842e14a2095c02b0256033a3dac45907f612023d9c3370b811e9e19580f48f4b029c2824733812e1cca35ac34505cd193e110864f0d691e6e04884de8e670244274469385661cca040c0e30101009e1268693004d1e4e10a84c08e7f053c0fe85f103951cf60a781cc8e03053c0e681688db7053c0e246d9826604a402746af815e19ea33cc6790ab51a0e176868281a3001427240ad81a2035c056802b009d197e00284d88753024427040b18cbe02c2189c3a906260e8233fc0950a0119e619583370cfd044e089801f0e8d0e361fc838c8cc710d40a785f10749198619885e08bfb17f431283bd0bb517f61df83b90bad17e60a785f103f917d615882e90f2517c60d582148bd308fc12545e5800a137a2f0c0050a0916be1198273000a084a2cdc00509b916062d383f70e7d15a600e802105c5153600e801f038914b6198850a84d706b42824031856209aa016c03100590976018825c839b00c40e641138062044a27ec0310f350a36018828c800b00c400241ed806207b225fc0310cf112a601886da870b00c4331404f8062013a184c21b05b10a7620a848085370dac391871c853311dc2d2407380e613da135c2e90c75098e15b873284af15ac19a853e819b0cd419383310cc1))) (q (ReplayFast.packedGroup 6 0x866001821884db000c13643d78006199a137c00304dd085e001821684cb000c13242e180060b820f6c00303d90f3600184be870b000c1c2404f8006013a12ec00304b90f262e2870e878b11bc2d343c18b4e172c2ac43b784ce02742ac43a7867e12c41aa439180060afc13784db019a1ccc29442bd88961ae405782f10d690aa61e982a90f1106361c882bc80a70e440c6400b80a6002a1d2c43d001505060a0800a85df0bbc00543a3897a002a16dc2db00150e863ce800a873f19cc0054255872209521cec65b00150e66331800a872717e400543898db6002a1b7c64300150dae364800a86af1abc00543138626002a14dc29b001500b6016800a84a7094c00541fd83fa002a0d3c1a700150d3e381800a85a71c7400542cf8cea002a165c751001508be117800a85830e2400542998e2e002a139c69d00150936353800a848f1aa400542458ce2002a0a6c14d001509061ce800a844f090400541d3881e002a0a7c14f001506ee220800a835f111c00541518876002a09dc3c50015045e1e6800a817f112400540bd8792002a04fc39102a101661c8870480970e8c00540478742002a022c3a5001500f61cf800a80530e4431c402186de002a00fc36b001500761c8824680370e441eb401187220912004c63f0015000e113800308ee1462001c4f308fa089c00184db0a0e002402582f509f606bc09680030a0a007c00d801d019e020c337813702c2059c0ca819f0756145c0bd86e6801306bc0d08507035e0b4c0e9804b000614142278029007a13a41818249011a1b34061866f013e002416080bd00220cec04681af0042006c27a84ff003a0d643a982cd053e0164155842704361a1c12c800b0756051422e81b7072d00460d781d304921b34046866f0186027c05e80090e4a13cc18e845b026e011c27a84ff002205ec09c8641022e02fc1ec85170826011205ec00909ea00441ab8139092d011600f834b0d120e9c289403d8a0e012c17484fb056200a40d780030a0a01141f4803d0a2e0fdc1fe83fb04e6143c11b813f0dfa1a7a022c00308b20cd426d403d804200743b8833b05ce111c221800b0efe1472014c2d3005202f4001850509e6047c09081af03a6012c227801f003619bc09b803d09d20c0c0228167035e13d427f83cd07a2002c28787bb0289045e00f801b07a6067c0b240bf803e006c1d5811702ca067c28b4045835e0b4c337809f0a0e13fc0088003036e011405f848f03c2135c08b84710a2d045e00f83b90766143c3548512817f0eac09b801f003613d400884870a1e0594354819f059501160d7866f0a0e007c27a84ff002211bc28e804503c2144c24786a9053101161248137035e13d427f80110a3a0784249848f098e121c11e850f07320f44323403d835e0b4c0e98029017a19bc05f80030a0a136c283804b008e011401e8021003a0ac417484fb022e0b9c2238443001614741db81bb03be04ec27741bb824206bc27a84ff0b2a05140078251049a0d3c1c941178006136c08e8116830705ec20f41178096011401e83c107d6045c1a282cf04ce00d407b402980060b4c26d8507035e074c025844f008e011401e8021003a06ec0de81df00520c0c15883c109de04ec1738117068a076c1388172827710c409d4029800614141698121023e060c283804b04920ba427484ff0022127424a84a3096606bc0e986dd018a00a433743eb822e0d1418680f487ab022c3af404b8a0e008400e82df0676011c022803d09e60f542b48443022e11ec28b84ef0d9e012a1eac04500420074217846f09510f3e0e980a1023e030a1e0c46f09e50b2e00583b30a2d0b0633582268533121c28741af89da011401e804709de06bc0f38227800613820d7c54d09d904ee023864d03ae1cd40b9404b888e110c00587bd0a39002e005861b08fa169201bc02f015e0f5414086d88017162c2ab8611001614dc04084dc8017002c18c83c10c5617bc2e185110b4a012c23b862d006e181435582cd026e06bc10d855706560cdc2cd83d9071a04ec3114037806e002a06cc13f0df101360f3804c809702343028037866a155a005c00b053218b2005c00b0c0a0f0411386390c4600dc025807b04360b5c15886108097012c2ab407b827e0df2005c2270c460f0431c855700f603640058227027e188a12dc12d007300bc17a80d680170f043158725057e0d2422d800b0cba089401c861081b30f0411386230c72155c15f807b0692116c00580370bde14440468089011e14dc09680f501b20c2c0d882c10d820b1411282110daa0de2113c0370aae1c8c043859b00c6039c2c540cb8db2032c140422185f6096a04ec0e700c501ee317846f0b4900e62f785c30a2219bc393865d0ae6132c11082270bb217240d981d50a6e04b43754037879e181414c862d078218ac04185ef0b86144403d87250b161694237862f0daa027429b8037067e123401c84a508a61cb201cc039096a18441b1857303a219bc0f181390292165201bc5110b8617bc1e0862b013a14dc1658725006e0fac30883630ae607443378499027e04e409e840d0455027639281d5013a00dc1f58499081a1c4438c831d0899126620b8419069611360bb86c487d712341b84037806e0faa1b8c7110df6106204ec1d50e4a047c19f84bb0f8a031c04e84630d1a114c0d9870706e1) (q (ReplayFast.packedGroup 6 0xd2418042fb8692120217bc349068900ce192803285e70c8c01942f186ba00ca177c2f100650bae197803285970d6c01942c788fe00ca14bc32d00650a5623c8032852311b4019428b85ee00ca0bec28b071d019e235847900cd02762cc817d0582173c04e82910e46007c08b85e3035e089c237847b05a50a462cc831908fa1d0c019422f87fe08ba04ec2930bee0bac01982cb013a17ac14b829108d617cc1dc841707d20a5414882c685970b2c1758033052617dc2f58295052e0a441dc83530dae105a175c47d0b310b7e0d7822700890b062cc82c105bb11f401942c1852617dc1a484d308b6019c16082cb88f617ca160c29505220b041f482c78f320d4a160c3bf07850a4e23a829282fb05f42fb866502fa17dc1a4829388ee11a4033417d82fa134a110c2fb044105f60be84210e5d05f614985f3076605f2149c47b0b3105f614982970729019e04e85a900ce16ac2a1833502fa006414dc2b509c1027603387370536113c22c8481082a0ff42bd8543013a160214dc70100cd09de0ea852480b710f40a584cd0501002602d800884e306bc11382dc84d70f4c3c54233817e1d1a114c13305e502f605e8450844308c40178221003a0f5c158809305a905be00f84388097089c1754033809600cc2a98587084a04d61938267013900ce0258665026a09c42b7861f0b42188434b80330992178413a816f0c3208cc1ff8229084a154a114c2d7099e0f44216416f8a660afc30f8509027e0ee412083f10cde086c0068083010a133c1bc824901370d9411440338ade068429981d50a1216ec2f383d9013609ac13b8619027e0ee412083f107aa06cc0888379010a0d940b7803284ef0fe409d82ce81370eb404d42718b42154c2c381a903ce1a8c026864d082201da09ac04b0cca168430f8135043609c42d7861904821a5a138c1350c3e09ae2d0847b0c3a086c120809b8c320fe404d4241827e0ee41f8837c826b04d419a8552836f0fe434d419b83da0f3209ac135056a141209ac13505ad059621e80d4826b024c282411183c210343708594813f0bf400884c0813719342a9407f870a076202dc2ef005607b2025c5a10d2e1884300804b00b615bc2d086650c3e14cc0ea808d00fe030c08e858703ce1a8c0d4820900ee0b6c0a9815902860ecc04f407f8b0e026c33d844b0c19016e332861f009614cc0ea8601011a168434b8621034219bc09b807f0046031436680a1022204d40f081b700b60ecc0cd809e80b7199430f808d022219bc28485e702ca117c1a084d5094605ec02d4165880618340d7808d0cca187c337813f02f618640b2813b003e0b2c01e41358e26118423181b9081a0d0409a82c6822316ec2f3829c813f102434783970c8e186203fc6650c3e012c29981d5034206d42d086970c4201fc0a181b9037a077c04d85870c1a04441d98409013e1ca41cd81d7067608ec218872a8223012c29981a10cca187c0ea8601028606f4306809b0372077c046866f0b421a5c2378621022209040bd8164848318340d7808d0cde04dc23d846f0baa0b2c101813f0c31080e16084570535059604686650c3e19bc09b85bb0bce0efc2728619073e086c0bb81410d620b3420f8407055a09da088c1af02b2045c120820906060b7c08884a880ff1804299808d0c3e075433781370342168434b86210a1216ec2f3807f02ca066c09d81170c3217541ba875c83370eac3008533011a187c0b3c66f081205060bd8177083101fe09b819502ce04fc0bd83ab0c321064204813a8097168434b86650c3e012c0a0856f03a2161c03f819b0b42080c0158385041204b42a9407f8c3e15bc2c381a103a2050c04f81b903be01fc0eb419b8b0e06740cd807f078e154a101c5a102c204dc36380830aa604bc10480cf03be1f020a0c5a1028218320f5c20304ba07a605581c482830d8c2c3404b80fe012a040c13f01061be203fc26b0b0d012e30f804b03a215bc05f814f00fd012e2d0804b0286053c0a6856f087a16542c381df0412076412e80df0aa5012e0258601010215bc0f481410c320fc435641e98b4204dc36380830aa604bc0f4809b019e14b40ad8209070a161a0f4c5ad0b0e077c0a2c20903b2037c12e4081817e01fe3d281ca8097168409d807f028a14142a9858701c602040ee82430dca012a0a2c143029e05342b7843d0b2a161c0ef820903ae054c3b083f9074901fe09d85a1005e0dac2b785870aa604bc0c783c7033a08240b481df0f0d01c612e8208806f16342d3827108ee18c401b81d10aea1a8c003807f00e21a8c0e88574806f16342d38271006e10cc226807103ba07a40ec4071800e0fdc03883c8806f0f142c685a704e200dc22684490bda0f0434b8349028a15643a4869303d60d1a0a2c575034217cc2e3845d076e04f42ac874903be0e140288683028a14e21dbc6c701060eda224c44d08ee18c41f4847084e311341f4827107be17b42248471827e1a64309845d856206bc21c444d835a001a224c4770c610cc63d78076806f0cc4193870e8007000c01b40cb8006032a1e3c003078d111e00186f48033000c00c4441800614a21ccc003073110f600186d8815b000c056436b80060daa016c0030059073600181cc8877000c27e428d80060a32207c0030eb10fee00185fa87ef000c2b243eb80061732109c0030425) (ReplayFast.packedGroup 6 0x272032c59d0f2a182400cc01903aa14ba00cc00303a215aa003c00701ba0b7423b82490032018c01981d50a62112c089852280c7073c379853a80330cd4341832d025a025c00180f5017214b401a80650c99001e06e8081000e19341248477066a019400c872300c601b42d780e5088101b619a869f05ae065c10b4065866a0a1c14785c505b20cb40364019849211ec37f8477066a006416b82d905620ad417e832d025a03d401a803f00ca018407783bd0b6900661248236800f037423b8095012e020c06e846f01020cd4124821709ae140410c801905fa15f4033864d000e0fa415183bf0efe107c22e8073024b05dc3374115806615da06ec6f7066a037410d81150c9a0fa403382930b4e16a41df807b0b461c8c2d7823f01ca138208ac21b066a0acc326809f07d2168c0d1807a81bb0cd414d82d6813f021c391850a81030cd416e864d0522199414a85a90b4e0efc04087230b460fa409f818b06f20df42bd8429043606cc04182d70b6210bc39a82d1061e04540a7814d03fd020614a85a70cca16a41df864d07d20cd404f808701ba02042d1409f8a160acc04f82cb064a15ea07ec2a5083d0376143828f05b20bc407d406d85620bf2035c3c104c201b4257806b01fa0372050c11f03c60282038c2b104e21da40d7807082330a2c12840cb87661952064c1430ec2165405ec1df03b502860508105067e043a058c1d10f82033a057c3e907060e040928416815701340d48207051a0624179401b829e045c00d407185620ba403840a7817e053c1c981c680a7014c0eb409f866a0062038c227048a01c4325407585f202f2038c11905ed010604a8264806716a402080b10c29006e0f781ed04ba1b8a008c21b0cd900263dc80038036000c0ad80cb019201d2001c009006605640388003015e112c1a686bd0022055c0e2843705ce0bbc0f8826d05ed01c601984df014e07140f385848067006c0a58153087a00cc0a5843d028602ac04f82bf089e00240aa80d502ca077c0f681f1037e05ac04881f304260854137826d04ca085c03883470e1e0b1c15482fe82d7079c0ef8143015600240b5807108f616320b5c1f10ab9059600d814b087a1d9204fc09f09d2029c0aa80910a9d05660f781e8813f0564004809f09bd0566053809302a9055e140816482ab0a0421e80ce815702ac1b1858e815702ac05384770a0102ae05586148197006c0aa802b03da0712055c43f0cf6163a038c3b300b710243898421072d00ce0e082088037006c02d814b087a01c406a802b02ae00ca038c05b029610f405581c100e1016e0f5805b02c201d6015803383da082200dc01b006601060f3858e8067032c01980ab00e100ce02087ad0036072421f861480370b7422780cb008200240ac801b04ba06740f580ab04fe055c067819b05fd006e23d800902b2004422780cb008208240f681ef03e200ac0b0816b0382070c00d80cf07f601d421c837f08b2024c17f80330579066e00884c10f2505660ac819f04d50566001802f0196056412e80ab019e1e6c2a84159800600bc00480cb04121e2c0b081f107a2050c099c6130c2e1a3c3074041808204cc0b0805b037e0822099c46f086207340ac8143033a067c0d584350012103c003819b071610243c784d8808310c402081570399010601581ed00b60822004c14f02660d3416d81f1017e072c053832100820e64004826f0432104c1894133864200fc21b81ab026602bc1c481f10be209b415e4133835610d41908041073200240a780bf062604cc0f8826f082504ce190813307320822190c39903da0e2410480af025a1542187c02107ba117418940c58d960cdc1f1405d86aa01741a94055818601540624233829e08ca074c1ad00fe03a4027430d86561eca184c06705f50c1e046866e85e7079c19886a2851310740bc841684ff112c0f686ef087507d612e819d01be01fa0cdc1f5033509f61ab80a7073900ce2258033061a0adc18782e7015e0c0a121c2430079095e39180870a8d094615982f30c7508fe031828901f1065e3918087000905b629f809509ed009619784150c6e15c4227816d039e009437c416d827e15c2012c08309d6158c15f85610a7e095c2378579004a04fc09c85710f62021c39184c70c9a1c7c1f4869f043608c42b383bf05461dfc2f440258a7e0afc12b8083004a0eb42b880870e461c7c09a855e81830c241be40258a7e15842378579057e095c042808b010613ac2b1856d05621a0416b856704360efc151824b04a208fc01280c109861afc3b884a1090a0c1c19f8321094e09fc13e819702d90cbe1f88570824b100c01e405580aa049204ec09d065d0c7e04e831e8787027436043c1813a190214ec09d0539084604e82108247027409143b7813a1c6a1d5c09d0f210ea604e876c83cb02740f24125813a0492115c09d04550e3e04e865286eb02742524261813a09821b8c09d09250dae04e849e86d30274265435d813a0da21adc09d09110d263cf8608868f1eb40f782bc868b0e840a786bd04850d0615184090efe05e420e4315862a10e20a8c40b032e107205ec15101790ce61e18370865f040409142c18582193a07fc10101fd0cb609683a886530fc435b404b85ea012a192c3290d250c8e020844680cf11ec03342ff86920bfa181c34906050c061a4833885fb)))) (q (q (ReplayFast.packedGroup 6 0x1514273813b0c8e0e7c09e813902f605d410d874f059a0b24248842308de0b742ae83db076d013604b855b009a074429f404d8a8200942a1401b803600da01dc5430a82025c2ad854509ce009429f847b0ab20ecc01d846f05ba077c1c2855d00b6026c29380510812051c23283a9067e013201dc0970ab6025423d85590766009429f81d1057e1514273846f05ba15742048019016a15242a880a9018211641f481110d1202e415382a10eee00ec0f1854a8153068404b855b026e1e3433784db0a3e020c054802f05ea034a060c3d102fa0c041f58310816b11ec2ac8409012e156c1d982a30efe10741f4819508b20c643c186be812b0254056c47b0ab102562a0855508de157404b855b075e0b742a284e7004a14fc04a83f10761025e23b854280b301640b4409389c613ac00184f080231c9c1be865d06f60fbc1e18365002101962ac85a705ba02b429c80930c6207542c680250aea06840328607011a06cc09b80930c620f14319858d004a15d430980ad0a7207542e38515000e04fc09c82bf0e4a01ac31280870182025c05a826306860972060c31906560b341dd870e816b1c8c04b80eb01ce098c15b80c906760d0c0b08163049a118c05a83d104aa077c18185b905c501ae046842308a60b2413c800f00d502b61bb85a7025a02b4104825d033a03c406f858c815b024c31880030aea077c058802b070a1632049c4770b4d012619a8327052e0ac4176809304520b540248385018200bc06980a90425024e04983908093012409480ac81830bb417b80c1009d031614986348183012415882e101521a842dc82150f5502ce176876f0c92084a055c185030e1652053c10d0215027e1e8822080d306bc025802f022e0f5a020c33d08aa0c2c1d380410e4a12b403480da8137114c3a2406f81aa01bc06b40978bda116204ac3610d8618f405c408b8d0a14ea042c525004a148a026c3f30099020616e85248037006c0534077833203f2038c2bf000e1542036c33f03c61d3408280ff021d017e1748070800b001410a405d8c2e18a412385de809b1c2420b40418eae01741b54037868a053c0d3402d88de1644012c0030352079c02686a3015601dc016876106da00942a8402d8006079c0d486a300ee050c026846f046611ec0c68133004b079c0d486a30156112c05986f1062a03b200cc33d0ecd004616282af055a0f02003c02d00320cd400380110b2e0094391803700da16bc09a857e806f02542684025804a175a014c0030acd009623d85db004a0fc419a808b04360b5c15885d2804b0fc404180970a56075402f4011805a006419a801105ba0a5432685a7004a168c1dc83e9051604fc37b80c0804b0b7419a8119013d0046016844f003200440338309004a08c437b806c804b169c00c80410c9a00b419a85a3080204fc1ef83dd07c2009433780830da2167a012c5a30c9a0fa42b085bd088a009404b808080230104016801908f6004401480850c9a100401b83350c9a0f741ef83e9013610bc19a86d10c1e009619a808b075a086c3be82d9004a053c12940b783321a5204dc6d105ae086c307808b877201ea012c0250a410216014816d08f6019404b864d07d210041f0804d0103020c04081d50a45020602f858880cb00dc3264029846201b40b6833500621c8c2f285cb0b09004623d801908de00b4008823100da19340418095006e19bc09b82730766050420484d6802300b40da847b003211bc19a80290c4a184c09f82e90d061dbc008807080530064016846f00ca11ec19a80290c1e04fc1dc83f10cde020c03d821b05ae16c421782b507f500a60da833505d21b443418071010600a40b34075828219ba032c1b5066a1cc430b8629075a0ba436882b10d0609c2020c02d0032001c19980410a4a0754278827500ce169c326808707d2168c1dc805f027e01ec042808b01360de2020c5f5008211ec3268087006e0eb4307404188f611bc116826904ce0cd402082d905ae16c4219842f056a03143268127040a0a3c07c80ef0326075c3b0825280bf0ee406c402d8032001c01685dd0c2a0cd433f86d0805b006400384770b2e1e5c03a82f9049e1e8a00cc0070b3a17440168019016e1822016c02d00ce181a016c0070b3a00b430183ad0ba2045c23b860908de182c1dc83f10b6604fc03d83790436160c1af842906ca02ac0d9856b001a04442ff834f05be0dbc20181430a5e105c20c86d300be0d6a016c59d082a1744032801f07a211bc2ff834f035e089c123802d0322080c0a181530ad60a34334859480cb11bc30584770c120ecc16e85030b6601942b585830102051c05c877703be1d6c27440b9881208f426384c501721a2420c805f05420dc40f183a881730fb41f983cb0ece0da2040c4090e5216541cb839b067a0cfc0f083670e120f2c1f9841680cb02ac2c14007800e01942ce87950c1202042b582dd08de11ec3058607077e02e2055c0ab03ce06a40a240b9868208cc2c140818c12140c2d9846f08f60b743058607077e0a8c2ff80730c06021c05c808106820a24146813b003e06bc201814d008d02e60d8809d824a060a040c5b30a0601cc30183bf049219bc1a080830b0604ec00f87a70ee6115c12b4073877e0a8c09f83f10df21c9c03d837904f6044420f821f04460d940cc83ab0d7612142318771010a) (q (ReplayFast.packedGroup 6 0x322007c1df0e25003604981d10029002e14e80548013035c04340018002003c04b813f0e16001a000c00700120004007809707e2002c20a80a7027e0114040800d0006011a022c1d50089011e007813f012e105400580a707e2010c05a8524801b0b742b04001800e003c04b84150016029c09f83f103a20de41b2866f0482003402d820b03421a941d6808d0112000424584b909560524051400980be011c0048567004b00942bf4009808e001c007800b012e0fc409f8415014e082c1bc8727085200240348085011707543c6406989d61bcc04e85208013003c04b800b027e0fc4120821b0d320022023c007001e025c1f8800b082a029c03480c1036a04fc0e881a10cde00543dd80890082011a02fc597001e002c04b83f1027e1a6408b805f0ac2053c04b800b082a029c00783f106f20d7c16f859e80bf003c005809707e204fc34c80a90155002e149802d0c12002c2ee80970652003a005c02d00160a4c00780bb027e00cc02f400b8116034c08b80c50015034e00783ad012d002e0058614818b089c0458657005e08e2060c31d07ea031204ec08d0cb20272055c00f0a4a02ac003409d811a0272023c65106f21d041084021816200840608046819711ec032408780e2151a034c07b00d1017e08a806306921b1a004c00900bd007612f801d04b101a601c80cb0a4a003c09f81d5010e169c05383f100d1032e016800f027e00e42ce80870b4e1c2c2cb83ad015302a412040b9819a10e40ec81dd01720f940b940a98152167a062c2250ea902ce0598072814f029c00740b584ee0112055c13f060d029e1dc8064814300ec07280de808b19443c64039852616a2011c0b5009d003e2d1800f0ae200942c4400f8b12008c22c807108ee189c0e882dd0072001c04686c708f6189418c80d7059a1c3432f83d9001d008e23b862703a20b7403d8039000e023436380a102f616fc23d86250e4a14340bb80cb014e045c307822708ae0114200828f050e0a0c12c80230d9a047407a8010808b0f7c1ee834e8073162429a84770c4e01140158071018a14d423d807b05ba11dc31381d101b2183c015831901ae01b432f80390a6a00ac18c81d10c4a14342eb85fd05460d0435f82890042100c05583e7024605c402880e909b1031629a84770c4e115c015804581221362015c0d901be034c12e802a807b089c0d78117008a00f40a683dd0189029e31285d70bfa1b9a007c00f03aa1c942df850d027205dc0bd8589004a0f042b882a1091a1f1410e841b014e0484055822a80ab015425880c281eb033426c40db8572085a04cc7610dca011a03fc3f701d601fc06d809901bd007617a801c81e71a440d940538166014c059802681db035c07640ef81de10e2078c3f701bd03be08381d881db01c428540e7844e167a072c09109c1004607b801081c703cc00840e181f2004206fc0f500210376175801081b704c400840d9825a0042048c0910021035e19b801081ab038400840d381be0042066c0e30021032622d82fa818f116c10040c588b6104a013c467004d03060e98026817307e401340b583f6009a059c1f7004d02c60dd8026815f110c01340ad888a009a02ac72100a9012e0d7804a802f0a540324015802a005c36984ea813b1c940d9865d034a0da204bc06700c90256202840b0e11021e235802680f711bc013404186360102039c749002101c619580108053074401440698ca21e34003405f86de15b202ec0a701fe1dc201dc12f0021009e0628621000e00ec29e80670c66017c1df85df077218a41d9802703a2068404681b3026e08bc1d283f90b22004402e85c101ce032202fc03b0a7a009c033863303a2068428d805f03660f3c09f8139000e02740bd813d054e0a8c02d822a80af048402b80c680bf00ec29e808d000d013617a8068807700ec003402b8412077c1c2802b016100ee01d8629009a086c00882bf0b56017c043872306320b34041861704b608d2026c0110b5600ec3148027025a017c1fc81f30099017e01d8629010e04b401381b5061a170402f808301ea03ec3d380e104ba0824172803480bf00ec31480870b82009c0e8866f026e164407383eb019201fc0fa8472809b0db41c6838702ba057c104804983be02c201dc06700ca00b4305803b0652177a01dc06700ca0ee41b9812b07e201ec10d836f0c2d00b615f8007800e0042013c5ab005a15e2008c543004e147c2a080110a9e11bc2a880490165009e05d803b0ab2150c01385410aaa025c2ad804d0022153c2a284e7075a08cc29f846f05ba1574038807300be152202dc0ab083205fc0c085948063086c38a80ae804f1504008854f004e03341b9854308de0b7422c855d07d21cec2a880310a921dfc04a40278022153c01381b70a91009e2a0803b0ab2009c2a1846f0aba102404a8550807711ec2a140278a860b7404b855b077e0a8c144401180761504008853f0466150a008c0970ab601342a0803b0a8a139c2a181a100b611ec2ac82dd0aa2009c0d9808f011202542aa83b9058200442a480a984360dba04ac1af09b606b415c816e804f00ec0d780970ab611ec2ac846f017615142738137027a04e409f8555003e04ec1cf83a504360fe43a782d3090608ec1138495004e152202dc543015a150c0d0804d0a3e02340d9805b027e155202dc1370076) (ReplayFast.packedGroup 5 0xbc32b806f0a010006149800101f6002c00080bf010a00dc00080bf022e03e400b814f01a600842f8800501fa0aec10b4017805a16740468593000202fc00f8045002e03742bd81a901fa01e41558305056e1d4c13c80ef063e077c04d400b80360006005800105ba16a2005c0010c420004018800a807f03c405c400b805a0a542b0859d00ca00fc2cb857b077e07442c980dd08b20fa405c807700b60fdc00580a10101002e0e881a1011a022c005813d02720d6a01fc57b01f2037404e842a807b03ac136403180020b72008c17b0cdd0006000858f000218540d780db00221402000c03d00021b7c27885610162007c07b803f00ce165c03283bf0546024c0bc82890062100c121403f8dbe02c42b080e7016a15ec0a180a50b2900f6000807a8063068402d80b7082e100c07a8143037206f408481e4800300042cf81af0af6138415c8011835a03f2000c00103a215b40d784f7057203f40d6855e8003012402f8087007a000438f80d90ada01c40d782b701fa13dc04880608003001c05d808700be0fa423d80f700ca005400085b70bca0c1403880110ba60efc151805d016e016c20b812300f9004606c802f031e004401f819d0412137c07580c6802300d402780d50021000623d8065017606bc01883bf0546017405b805b0002048c253813706b2092c161866e806306bc02687b7006209b201ec049010e017c016803d0e3e01c4020855e807b0124043805f005a00f42f280710b0a01061f5807e807b11ec024803d010e017c1f4802d000e03dc0328015041e012c1df82a300ba010402d80b7082e129c3bd8710809700b4107801f035e14ac3db857f011a0c1415b807107ee1b1c18b813900d6026419d80bd08c50126003802d003e03dc06280c1042604dc10d80cf0092116414280ab009a15b2024c00701ee030400f8213018a04dc10d80cf005a012c06c809108b2161414281ad019a02ac0ec802f0091012e060802d003e012c3bc80aa819f033c290808d01e5033e06783070a61033e0d782b901fa06b4183852280fb1f14388403d803e00f203cc459013a017c365406180fa01e407180cf00c200d205cc05f010e142a034c1ad0171000607b801f018a00040344031803e19142bf40018062000201bc037000103f60b7800081f709f4000409f813e000207cc22f000103de09d800081eb0e8c00040d387420002062c3a50001007e00f800081830b3c00040b583fa0002055c773000102a63ba8000814f19f400040a38e96000204ec7230001024e14c8000810f0fe400040698716000202fc3ff000101561b68000808f0f44000401b800202fc00d404580ce))) (q (ReplayFast.packedGroup 4 0x158422c80c9035202e414e800f00e5000e23b82dd00f6000400280030bba032c1da83408007000400380cb08120ecc10680090026000c00640138002102400c82a30efe004c20e815107e60fb40cc83a9071e1aec0808770801b000420480190766083400284f90052159c005857f01060224047802b0632035c038806d0f6e0f6400682a10e120d7431e400d80020ecc20482888013000400380cb07660014006834100110036000840907660d042958567011a002a004c025000b11dc16e8009002a03640024009802a000c00a801b00f60004017804701b2063c02c819d032a032c20483b3017609241068019083210741f483ed07e60a7c22c8375003a0c64261821b001a0024166874f011e08f41ae83948013160c00480e904dd006e000809f002b0b7403d80150066005404280cb000210241d9811b00320834003808d0e42005c18c831d08b20fa4344805706a20d2c061846502120ce200bc0010766005a00ac02d00c6032c00a801b014600f42c7401b8692182422c83190cf21acc053401580020ecc00a84090032083400d85210a5e148c01e801f0632035c03680d107b2021c053821b058a109c144863d0e11007e22c809d00be034200dc00107661024003808d0016157c01e80a90632005e0a086aa801700041d98074800b) (q (ReplayFast.packedGroup 3 0xfa003c097000600242bd800d063203b422b859f00060004003805509e20ecc057800f0b2e0a8c35f815105120d4c08184030676048c1f3802700a205c4011400f815e029c10980db00d100360018459013a017c28583f7000a000c22c805f01ca001406f80e1064600d2004c003082a113c06440078176001600380050c41001e001802d0b3a149400380050006000414985a9082a13c42c9808d0e4a15ec0048561015a06a4059805300f20cec18c835306aa005c08f8094801300041d9808d0e4a004433783cf02ee1952003c731000b000c000803900ce0194204844f0a4a00b42ce8593011a005c18c857b0016) (ReplayFast.packedGroup 1 0x80030071000600380970006001401d80dd008618840008003081215ec00584590106)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483666 : (runProg 5 (evenMask 217) (s2483666,get4 s2483666 0) p2483666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h26 h30 h43 h44 h58 h59 h64 h66 h81 h84 h92 h122 h125 h126 h128 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u30 (R u26 (R u22 Z1505 22) 26) 30)
  have u32 := (R u30 (R u26 (R u22 Z1511 22) 26) 30)
  have u14 := (R u30 (R u26 (R u22 Z1517 22) 26) 30)
  have u62 := (R u30 (R u26 (R u22 Z1518 22) 26) 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2483666 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1605,(R Z2802 u86 86),Z4133⟩,⟨Z436,(R u101 Z1932 101),(R u128 Z3315 128),Z436⟩,⟨(R u7 Z713 7),Z2274,Z3920,(R u7 Z713 7)⟩,⟨(R u7 Z1137 7),Z2573,(R Z4055 u29 29),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1726,(R u57 Z2923 57),Z4152⟩,⟨Z499,Z2025,Z3385,Z499⟩,⟨Z776,(R (R Z2354 u14 14) u62 62),Z3943,Z776⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2642,(R Z4072 u32 32),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1799,(R u121 Z3036 121),(R u71 Z321 71)⟩,⟨Z557,Z2126,Z3632,Z557⟩,⟨(R u26 Z884 26),(R Z2404 u43 43),(R (R Z3964 u14 14) u29 29),(R u26 Z884 26)⟩,⟨Z1384,Z2675,Z4092,Z1384⟩⟩,⟨⟨(R u71 Z361 71),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z361 71)⟩,⟨Z629,Z2219,Z3868,Z629⟩,⟨(R (R u84 Z1017 84) u92 92),(R u57 Z2490 57),(R Z4035 u32 32),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1571,(R u101 Z2736 101),Z4115,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1653 u92 92) u94 94),Z2811,Z4137⟩,⟨(R u26 Z450 26),(R u101 Z1938 101),Z3322,(R u26 Z450 26)⟩,⟨(R u7 Z722 7),(R u37 Z2290 37),Z3925,(R u7 Z722 7)⟩,⟨(R u71 Z1167 71),(R Z2589 u122 122),(R Z4059 u29 29),(R u71 Z1167 71)⟩⟩,⟨⟨(R Z164 u20 20),Z1734,(R u57 Z2927 57),Z4157⟩,⟨Z523,Z2056,Z3424,Z523⟩,⟨Z790,Z2362,Z3947,Z790⟩,⟨(R u121 Z1274 121),Z2646,(R Z4076 u32 32),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1818,(R u121 Z3040 121),(R u71 Z330 71)⟩,⟨Z577,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3663,Z577⟩,⟨(R Z940 u20 20),Z2435,(R Z3968 u14 14),(R Z940 u20 20)⟩,⟨(R Z1390 u92 92),Z2681,Z4096,(R Z1390 u92 92)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1892 101),(R u128 (R u126 Z3291 126) 128),(R u1 Z392 1)⟩,⟨Z637,Z2251,(R Z3898 u14 14),Z637⟩,⟨(R (R u84 Z1021 84) u92 92),(R u57 Z2503 57),Z4040,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1581,Z2753,Z4119,Z1581⟩⟩⟩,⟨⟨⟨Z88,(R u37 (R u1 Z1678 1) 37),Z2855,(R Z4142 u43 43)⟩,⟨Z467,(R u37 (R u7 Z1962 7) 37),Z3327,Z467⟩,⟨(R u71 Z740 71),(R u101 Z2311 101),Z3929,(R u71 Z740 71)⟩,⟨(R u71 Z1174 71),Z2594,(R Z4064 u29 29),(R u71 Z1174 71)⟩⟩,⟨⟨(R Z189 u66 66),Z1752,(R u121 Z2938 121),Z4162⟩,⟨Z535,(R u121 Z2093 121),Z3469,Z535⟩,⟨Z798,(R u126 Z2372 126),(R Z3952 u43 43),Z798⟩,⟨(R u30 (R u26 Z1305 26) 30),Z2650,Z4084,(R u30 (R u26 Z1305 26) 30)⟩⟩,⟨⟨Z334,(R (R Z1844 u44 44) u164 164),(R (R Z3102 u92 92) u122 122),Z334⟩,⟨(R Z595 u92 92),(R Z2164 u122 122),Z3743,(R Z595 u92 92)⟩,⟨(R Z969 u81 81),Z2450,(R (R Z3972 u14 14) u43 43),(R Z969 u81 81)⟩,⟨(R u26 Z1398 26),(R u84 Z2689 84),Z4105,(R u26 Z1398 26)⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1901 101),(R u128 Z3299 128),(R u65 Z418 65)⟩,⟨(R Z699 u94 94),Z2256,(R Z3909 u32 32),(R Z699 u94 94)⟩,⟨Z1064,(R Z2537 u81 81),Z4044,Z1064⟩,⟨Z1586,(R u22 Z2766 22),Z4123,Z1586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u65 Z1704 65) 101),(R (R Z2881 u64 64) u184 184),Z4147⟩,⟨(R (R Z490 u66 66) u90 90),(R u101 (R u71 Z1997 71) 101),Z3372,(R (R Z490 u66 66) u90 90)⟩,⟨(R u71 Z749 71),Z2329,Z3934,(R u71 Z749 71)⟩,⟨(R u22 Z1198 22),(R (R Z2618 u59 59) u179 179),(R Z4068 u32 32),(R u22 Z1198 22)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1763 u66 66),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z314 7)⟩,⟨Z545,(R u121 Z2106 121),Z3505,Z545⟩,⟨(R u26 (R u22 Z869 22) 26),Z2377,Z3956,(R u26 (R u22 Z869 22) 26)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2658,(R Z4088 u43 43),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z341 7),Z1867,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R u7 Z341 7)⟩,⟨Z599,(R Z2169 u122 122),Z3756,Z599⟩,⟨(R u84 Z1003 84),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3976 u14 14),(R u84 Z1003 84)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2700,Z4109,(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R u37 Z1910 37),(R u128 (R u126 Z3304 126) 128),(R u65 Z427 65)⟩,⟨(R Z703 u94 94),Z2263,Z3915,(R Z703 u94 94)⟩,⟨(R u30 (R u22 Z1091 22) 30),(R (R Z2563 u58 58) u178 178),Z4049,(R u30 (R u22 Z1091 22) 30)⟩,⟨Z1594,(R u126 Z2784 126),Z4127,Z1594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z1641 128),Z2806,Z4134⟩,⟨Z440,(R u101 Z1934 101),Z3317,Z440⟩,⟨(R u7 Z714 7),Z2275,Z3921,(R u7 Z714 7)⟩,⟨(R u7 Z1146 7),Z2579,(R Z4056 u29 29),(R u7 Z1146 7)⟩⟩,⟨⟨Z141,Z1728,(R u57 Z2924 57),Z4153⟩,⟨(R Z515 u43 43),Z2028,Z3386,(R Z515 u43 43)⟩,⟨(R (R Z779 u14 14) u32 32),Z2356,(R Z3944 u29 29),(R (R Z779 u14 14) u32 32)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2643,(R Z4073 u32 32),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u71 Z322 71),Z1813,(R u121 Z3037 121),(R u71 Z322 71)⟩,⟨(R (R Z569 u44 44) u140 140),Z2135,Z3644,(R (R Z569 u44 44) u140 140)⟩,⟨Z917,Z2421,(R (R Z3965 u14 14) u32 32),Z917⟩,⟨Z1385,Z2676,Z4093,Z1385⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1889 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z362 71)⟩,⟨Z631,Z2220,Z3895,Z631⟩,⟨(R (R u84 Z1018 84) u92 92),(R u57 Z2493 57),Z4036,(R (R u84 Z1018 84) u92 92)⟩,⟨Z1572,(R u101 Z2742 101),(R Z4116 u43 43),Z1572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1666 1) 37),Z2813,Z4139⟩,⟨(R u26 Z454 26),(R u101 Z1939 101),Z3323,(R u26 Z454 26)⟩,⟨(R u7 Z723 7),(R Z2299 u173 173),Z3926,(R u7 Z723 7)⟩,⟨(R u71 Z1169 71),(R Z2591 u122 122),(R Z4060 u29 29),(R u71 Z1169 71)⟩⟩,⟨⟨(R u84 Z184 84),Z1735,(R u57 Z2928 57),Z4158⟩,⟨Z525,Z2064,Z3427,Z525⟩,⟨Z795,(R u126 Z2365 126),Z3948,Z795⟩,⟨(R u121 Z1277 121),Z2647,(R Z4078 u32 32),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1839 u44 44) u164 164),(R u121 Z3041 121),(R u71 Z331 71)⟩,⟨Z579,(R (R Z2142 u58 58) u170 170),Z3665,Z579⟩,⟨(R u84 Z948 84),Z2437,(R Z3969 u14 14),(R u84 Z948 84)⟩,⟨(R Z1391 u92 92),(R u84 Z2682 84),Z4098,(R Z1391 u92 92)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1896 101),(R u128 (R u126 Z3292 126) 128),(R u1 Z398 1)⟩,⟨Z644,Z2252,Z3905,Z644⟩,⟨(R (R u84 Z1022 84) u92 92),(R u121 Z2516 121),Z4041,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1582,Z2754,Z4120,Z1582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 (R u65 Z1692 65) 101),Z2856,(R Z4143 u43 43)⟩,⟨Z470,(R u37 (R u7 Z1971 7) 37),Z3328,Z470⟩,⟨(R u71 Z742 71),(R u101 Z2317 101),Z3930,(R u71 Z742 71)⟩,⟨(R u71 Z1175 71),Z2613,(R Z4065 u32 32),(R u71 Z1175 71)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1755,(R u121 Z2942 121),Z4164⟩,⟨Z538,(R u121 Z2096 121),Z3472,Z538⟩,⟨Z801,Z2373,Z3953,Z801⟩,⟨(R (R (R u26 Z1312 26) u58 58) u154 154),Z2652,Z4085,(R (R (R u26 Z1312 26) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z338 7),Z1852,(R u57 Z3116 57),(R u7 Z338 7)⟩,⟨(R Z596 u92 92),(R Z2166 u122 122),Z3746,(R Z596 u92 92)⟩,⟨(R u84 Z997 84),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3973 u14 14),(R u84 Z997 84)⟩,⟨Z1404,(R u84 Z2692 84),(R Z4106 u43 43),Z1404⟩⟩,⟨⟨(R u65 Z421 65),(R u101 (R Z1904 u69 69) 101),(R u128 (R u126 Z3301 126) 128),(R u65 Z421 65)⟩,⟨Z700,Z2257,(R Z3910 u32 32),Z700⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2541,Z4045,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1590,(R u22 Z2769 22),Z4124,Z1590⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1712,(R (R Z2883 u64 64) u184 184),Z4148⟩,⟨Z493,(R u101 (R u71 Z1999 71) 101),Z3375,Z493⟩,⟨(R u71 Z751 71),Z2330,Z3937,(R u71 Z751 71)⟩,⟨(R u84 Z1213 84),(R (R Z2619 u59 59) u179 179),(R Z4069 u32 32),(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1765,(R u121 Z3027 121),(R u7 (R Z317 u5 5) 7)⟩,⟨Z546,(R u121 Z2109 121),Z3521,Z546⟩,⟨(R u26 Z873 26),Z2382,Z3957,(R u26 Z873 26)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2659,Z4089,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z342 7),Z1868,Z3211,(R u7 Z342 7)⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z2205,Z3823,(R (R (R Z620 u5 5) u14 14) u29 29)⟩,⟨(R u84 Z1008 84),(R u128 Z2467 128),(R Z3977 u14 14),(R u84 Z1008 84)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z2722 u181 181),Z4110,(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R u37 Z1912 37),(R u128 (R u126 Z3305 126) 128),(R u65 Z428 65)⟩,⟨(R Z704 u94 94),Z2264,Z3916,(R Z704 u94 94)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R (R Z2565 u58 58) u178 178),(R (R Z4050 u29 29) u32 32),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z1595,(R u126 Z2790 126),Z4130,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z1642 128),Z2807,Z4135⟩,⟨(R u26 Z443 26),(R u101 Z1936 101),Z3319,(R u26 Z443 26)⟩,⟨(R u7 Z716 7),Z2276,Z3922,(R u7 Z716 7)⟩,⟨(R u7 Z1148 7),Z2586,(R (R Z4057 u29 29) u43 43),(R u7 Z1148 7)⟩⟩,⟨⟨Z159,Z1729,(R u57 Z2925 57),Z4154⟩,⟨(R Z519 u43 43),Z2030,Z3388,(R Z519 u43 43)⟩,⟨(R (R Z782 u14 14) u32 32),(R u126 Z2358 126),(R Z3945 u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2644,(R Z4074 u32 32),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1814,(R u121 Z3038 121),(R u71 Z327 71)⟩,⟨(R (R Z570 u44 44) u140 140),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3645,(R (R Z570 u44 44) u140 140)⟩,⟨Z932,Z2432,(R Z3966 u14 14),Z932⟩,⟨(R Z1388 u92 92),(R u84 Z2677 84),Z4094,(R Z1388 u92 92)⟩⟩,⟨⟨(R u71 Z363 71),(R u101 Z1890 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z363 71)⟩,⟨Z632,Z2221,Z3896,Z632⟩,⟨(R u84 Z1019 84),(R u57 Z2497 57),Z4037,(R u84 Z1019 84)⟩,⟨(R (R Z1577 u29 29) u32 32),(R u101 Z2745 101),(R Z4117 u43 43),(R (R Z1577 u29 29) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1672 1) 37),Z2815,(R Z4140 u43 43)⟩,⟨(R u26 Z456 26),(R u101 Z1940 101),Z3324,(R u26 Z456 26)⟩,⟨(R u7 Z725 7),(R u101 Z2304 101),Z3927,(R u7 Z725 7)⟩,⟨(R u71 Z1171 71),(R Z2592 u122 122),(R Z4061 u29 29),(R u71 Z1171 71)⟩⟩,⟨⟨(R u84 Z186 84),Z1749,(R u121 Z2936 121),Z4159⟩,⟨Z526,(R u57 Z2070 57),Z3443,Z526⟩,⟨Z796,(R u126 Z2367 126),Z3950,Z796⟩,⟨(R u121 Z1280 121),Z2648,Z4080,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1842 u44 44) u164 164),Z3050,(R u71 Z332 71)⟩,⟨Z587,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3666,Z587⟩,⟨(R u84 Z950 84),Z2439,(R Z3970 u14 14),(R u84 Z950 84)⟩,⟨(R Z1392 u92 92),(R u84 Z2683 84),Z4102,(R Z1392 u92 92)⟩⟩,⟨⟨(R Z410 u137 137),(R u101 Z1898 101),(R u128 (R u126 Z3293 126) 128),(R Z410 u137 137)⟩,⟨(R Z647 u69 69),Z2253,Z3906,(R Z647 u69 69)⟩,⟨(R u22 Z1024 22),(R u121 Z2519 121),(R Z4042 u43 43),(R u22 Z1024 22)⟩,⟨Z1584,(R u22 Z2757 22),Z4121,Z1584⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 (R u65 Z1698 65) 101),Z2859,(R Z4144 u43 43)⟩,⟨Z473,(R u37 (R u7 Z1973 7) 37),Z3351,Z473⟩,⟨(R u71 Z745 71),(R u101 Z2320 101),Z3931,(R u71 Z745 71)⟩,⟨Z1182,(R (R Z2615 u59 59) u179 179),(R Z4066 u32 32),Z1182⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z1760 u66 66),(R u121 Z2943 121),Z4166⟩,⟨Z540,(R u121 Z2100 121),Z3500,Z540⟩,⟨(R u1 Z814 1),(R u126 Z2374 126),Z3954,(R u1 Z814 1)⟩,⟨Z1341,Z2653,Z4086,Z1341⟩⟩,⟨⟨(R u7 Z339 7),Z1854,(R u57 Z3117 57),(R u7 Z339 7)⟩,⟨(R Z597 u92 92),(R Z2167 u122 122),Z3754,(R Z597 u92 92)⟩,⟨(R u84 Z999 84),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3974 u14 14),(R u84 Z999 84)⟩,⟨(R u26 Z1410 26),(R u84 Z2693 84),Z4107,(R u26 Z1410 26)⟩⟩,⟨⟨(R u65 Z422 65),Z1905,(R u128 (R u126 Z3302 126) 128),(R u65 Z422 65)⟩,⟨(R Z701 u94 94),Z2258,Z3913,(R Z701 u94 94)⟩,⟨(R u30 (R u22 Z1081 22) 30),Z2560,Z4046,(R u30 (R u22 Z1081 22) 30)⟩,⟨Z1591,(R u22 Z2772 22),Z4125,Z1591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1723,(R (R Z2884 u64 64) u184 184),Z4149⟩,⟨Z494,(R u101 (R u71 Z2000 71) 101),Z3382,Z494⟩,⟨Z758,Z2340,Z3938,Z758⟩,⟨(R u84 Z1225 84),Z2630,(R Z4070 u32 32),(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1787 u43 43),(R u121 Z3028 121),(R u71 Z319 71)⟩,⟨Z547,Z2112,Z3610,Z547⟩,⟨(R u26 (R u22 Z881 22) 26),Z2385,Z3959,(R u26 (R u22 Z881 22) 26)⟩,⟨(R (R Z1365 u59 59) u155 155),Z2661,Z4090,(R (R Z1365 u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z343 7),Z1869,Z3231,(R u7 Z343 7)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z2217,Z3854,(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨(R u84 Z1009 84),(R u128 Z2480 128),(R Z3979 u14 14),(R u84 Z1009 84)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u101 Z2729 101),Z4111,(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R u37 Z1913 37),(R u128 (R u126 Z3306 126) 128),(R u65 Z430 65)⟩,⟨(R u7 Z707 7),Z2269,Z3918,(R u7 Z707 7)⟩,⟨(R (R u22 Z1099 22) u150 150),(R (R Z2567 u58 58) u178 178),(R Z4052 u29 29),(R (R u22 Z1099 22) u150 150)⟩,⟨Z1603,(R u126 Z2793 126),Z4131,Z1603⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u128 Z1652 128),Z2808,Z4136⟩,⟨Z444,(R u101 Z1937 101),Z3321,Z444⟩,⟨(R u7 Z720 7),(R u37 Z2278 37),(R Z3924 u43 43),(R u7 Z720 7)⟩,⟨(R u7 Z1149 7),(R Z2588 u122 122),(R Z4058 u29 29),(R u7 Z1149 7)⟩⟩,⟨⟨(R Z162 u20 20),Z1732,(R u57 Z2926 57),Z4155⟩,⟨Z522,Z2031,Z3390,Z522⟩,⟨Z787,(R u126 Z2361 126),Z3946,Z787⟩,⟨(R u57 Z1251 57),Z2645,(R Z4075 u32 32),(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z328 71),Z1817,(R u121 Z3039 121),(R u71 Z328 71)⟩,⟨(R (R Z572 u44 44) u140 140),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3651,(R (R Z572 u44 44) u140 140)⟩,⟨Z935,Z2433,(R Z3967 u14 14),Z935⟩,⟨(R Z1389 u92 92),(R u84 Z2680 84),Z4095,(R Z1389 u92 92)⟩⟩,⟨⟨(R u1 Z389 1),(R u101 Z1891 101),(R Z3263 u125 125),(R u1 Z389 1)⟩,⟨Z635,Z2222,(R Z3897 u14 14),Z635⟩,⟨(R (R u84 Z1020 84) u92 92),(R u57 Z2499 57),Z4038,(R (R u84 Z1020 84) u92 92)⟩,⟨Z1580,(R Z2748 u125 125),Z4118,Z1580⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1677 1) 37),Z2843,(R Z4141 u43 43)⟩,⟨(R u26 Z460 26),(R u101 Z1941 101),Z3325,(R u26 Z460 26)⟩,⟨(R Z728 u143 143),(R u101 Z2307 101),Z3928,(R Z728 u143 143)⟩,⟨(R u71 Z1172 71),(R Z2593 u122 122),(R Z4062 u29 29),(R u71 Z1172 71)⟩⟩,⟨⟨(R u84 Z187 84),Z1750,(R u121 Z2937 121),Z4161⟩,⟨Z529,(R u57 Z2074 57),Z3449,Z529⟩,⟨Z797,(R u126 Z2371 126),Z3951,Z797⟩,⟨(R u30 (R u26 Z1293 26) 30),Z2649,Z4082,(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1843 u44 44) u164 164),Z3052,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z593 u92 92),Z2156,Z3670,(R Z593 u92 92)⟩,⟨(R u84 Z952 84),Z2444,(R Z3971 u14 14),(R u84 Z952 84)⟩,⟨(R u26 Z1397 26),(R u84 Z2688 84),Z4103,(R u26 Z1397 26)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1899 101),(R u128 (R u126 Z3294 126) 128),(R u65 Z415 65)⟩,⟨(R Z651 u69 69),Z2255,(R Z3908 u29 29),(R Z651 u69 69)⟩,⟨(R (R Z1049 u5 5) u29 29),(R u121 Z2525 121),Z4043,(R (R Z1049 u5 5) u29 29)⟩,⟨Z1585,Z2765,Z4122,Z1585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R u65 Z1703 65) 101),(R (R Z2880 u64 64) u184 184),(R Z4146 u43 43)⟩,⟨Z479,(R u37 (R u7 Z1974 7) 37),Z3352,Z479⟩,⟨(R u71 Z746 71),(R Z2325 u125 125),Z3932,(R u71 Z746 71)⟩,⟨(R u22 Z1186 22),(R (R Z2616 u59 59) u179 179),(R Z4067 u32 32),(R u22 Z1186 22)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1761 u66 66),(R u121 Z2944 121),(R u7 Z305 7)⟩,⟨Z541,(R u121 Z2102 121),Z3501,Z541⟩,⟨Z864,(R u126 Z2375 126),Z3955,Z864⟩,⟨Z1358,Z2655,(R Z4087 u43 43),Z1358⟩⟩,⟨⟨(R u7 Z340 7),Z1864,(R u128 (R u126 Z3198 126) 128),(R u7 Z340 7)⟩,⟨(R Z598 u92 92),(R Z2168 u122 122),Z3755,(R Z598 u92 92)⟩,⟨(R u84 Z1002 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3975 u14 14),(R u84 Z1002 84)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2694,Z4108,(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z1907 37),(R u128 (R u126 Z3303 126) 128),(R u65 Z424 65)⟩,⟨(R Z702 u94 94),Z2260,Z3914,(R Z702 u94 94)⟩,⟨(R u30 (R u22 Z1087 22) 30),(R (R Z2562 u58 58) u178 178),Z4047,(R u30 (R u22 Z1087 22) 30)⟩,⟨Z1592,(R u126 Z2781 126),Z4126,Z1592⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1724,(R (R Z2885 u64 64) u184 184),Z4150⟩,⟨Z496,Z2011,Z3384,Z496⟩,⟨Z765,(R (R Z2353 u14 14) u62 62),(R Z3939 u14 14),Z765⟩,⟨(R u84 Z1226 84),Z2641,(R (R Z4071 u32 32) u43 43),(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1791 u43 43),(R u121 Z3029 121),(R u71 Z320 71)⟩,⟨Z551,Z2117,Z3613,Z551⟩,⟨(R u26 (R u22 Z882 22) 26),Z2392,(R Z3963 u14 14),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1378,Z2664,Z4091,Z1378⟩⟩,⟨⟨(R u7 Z344 7),Z1870,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z344 7)⟩,⟨Z628,Z2218,Z3866,Z628⟩,⟨(R u84 Z1012 84),Z2488,(R Z4034 u29 29),(R u84 Z1012 84)⟩,⟨Z1553,(R u101 Z2732 101),Z4113,Z1553⟩⟩,⟨⟨(R u65 Z431 65),(R u37 Z1914 37),(R u128 Z3310 128),(R u65 Z431 65)⟩,⟨(R u7 Z710 7),Z2270,Z3919,(R u7 Z710 7)⟩,⟨(R u7 Z1135 7),Z2568,(R Z4053 u29 29),(R u7 Z1135 7)⟩,⟨Z1604,(R u126 Z2796 126),(R Z4132 u43 43),Z1604⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2483666 ok2483666)
