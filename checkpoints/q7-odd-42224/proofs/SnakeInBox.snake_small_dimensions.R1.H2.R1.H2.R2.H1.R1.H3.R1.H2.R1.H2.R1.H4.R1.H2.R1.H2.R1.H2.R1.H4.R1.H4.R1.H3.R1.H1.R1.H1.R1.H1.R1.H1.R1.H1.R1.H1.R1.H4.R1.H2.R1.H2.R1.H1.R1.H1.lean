import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 990909030104334484) (lf 3244315)) (node (lf 3288473609) (lf 3288719401) (lf 1153045214564941984) (lf 3391829)) (node (lf 10330320810210796666888) (lf 12953542837) (lf 13355938164705535475754) (lf 1597575)) (node (lf 106113677861009) (lf 1026937276495052932) (lf 16846119099) (lf 126455380754476))) (node (node (lf 10000343173) (lf 10920940892388331929608) (lf 14832853203) (lf 3522857)) (node (lf 29138736029715) (lf 3691421747) (lf 13134568226422340206628) (lf 3539297)) (node (lf 10404368998033204142098) (lf 12148121757) (lf 139104127590573) (lf 10201096216)) (node (lf 12013838499) (lf 1925339) (lf 25636552798) (lf 102266795671606))) (node (node (lf 1140924421) (lf 10994736874783114616866) (lf 139103053766869) (lf 3408183)) (node (lf 99516071190675) (lf 6863008549520194945170) (lf 1892455) (lf 3408241)) (node (lf 6375596059) (lf 21475368992) (lf 7449976881) (lf 13087506460)) (node (lf 55528894341157) (lf 1695943) (lf 3326211) (lf 125356808634426))) (node (node (lf 42334217707533) (lf 7449485359) (lf 1008928926708908190) (lf 3547567)) (node (lf 7822230220957683957892) (lf 11437512780695877238806) (lf 7047274537) (lf 3408255)) (node (lf 53330676293663) (lf 1859779) (lf 1859795) (lf 116559507521576)) (node (lf 125905692565637) (lf 14698586323) (lf 3293455) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 16913170516) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 14094483606) (lf 3490077)) (node (lf 10805715081) (lf 3288703017) (lf 6913040483) (lf 3539285)) (node (lf 10330573015638421438472) (lf 12550840493) (lf 9224444023324234498218) (lf 15033491552)) (node (lf 7084274890716363292816) (lf 5436383241) (lf 17249050875) (lf 102266661453876))) (node (node (lf 11074183301) (lf 97318121824393) (lf 9224371956933029675162) (lf 3326251)) (node (lf 46732801122323) (lf 3959873587) (lf 130307766132963) (lf 3457381)) (node (lf 18143888236565) (lf 864793395117523100) (lf 1135037413930401964) (lf 123155503644696)) (node (lf 24741763391523) (lf 6241787981) (lf 141304224555201) (lf 13893025846))) (node (node (lf 22541666230281) (lf 837765199746654370) (lf 123709890928797) (lf 3522871)) (node (lf 117110136283283) (lf 169328347856916) (lf 128108608643271) (lf 3506545)) (node (lf 14966595743) (lf 17248559295) (lf 1657385142991847472) (lf 125354795368476)) (node (lf 99517145063587) (lf 6510223437) (lf 3424517) (lf 12885450816))) (node (node (lf 253969) (lf 11879702695) (lf 53332690018337) (lf 3408201)) (node (lf 10256524826167014998022) (lf 100617327796375) (lf 7047258153) (lf 3539327)) (node (lf 35736342732817) (lf 6778691653) (lf 974951) (lf 16644374568)) (node (lf 8412526037914533249156) (lf 14698569875) (lf 3277077) (lf 2064451)))) (node (node (node (node (lf 1335443) (lf 16913268832) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 53332287332377) (lf 3211559)) (node (lf 1204243) (lf 4362477609) (lf 15772459235) (lf 3318163)) (node (lf 87971199107220) (lf 16980074669) (lf 59930565189677) (lf 2064519)) (node (lf 8265006124671490523280) (lf 12101532535098593296392) (lf 141304224653533) (lf 12080242740))) (node (node (lf 188423) (lf 1044928033423917192) (lf 51133398294557) (lf 3522861)) (node (lf 29138736029701) (lf 12282405043) (lf 130307766132933) (lf 3408231)) (node (lf 10478164980977407000588) (lf 105015911309487) (lf 7449960495) (lf 16912678936)) (node (lf 55528894275619) (lf 14832738501) (lf 3162371) (lf 126456051843126))) (node (node (lf 84122371432581) (lf 24741897609229) (lf 121510330736797) (lf 3522875)) (node (lf 117108257235077) (lf 12148170917) (lf 1071984270166999206) (lf 3539315)) (node (lf 12819095703) (lf 1153027620231053472) (lf 974899) (lf 94569274638376)) (node (lf 125906229436579) (lf 6510223377) (lf 3514795) (lf 116561118134336))) (node (node (lf 1302673) (lf 12819226791) (lf 12986944728738600452128) (lf 3539273)) (node (lf 100615985504407) (lf 100617260679318) (lf 136904835915945) (lf 11274616839)) (node (lf 53328528744465) (lf 46734412128261) (lf 17181909224) (lf 102266124582956)) (node (lf 30239321546787) (lf 12544200349672429731908) (lf 3293463) (lf 15033172047)))) (node (node (node (node (lf 1089541) (lf 16644882534) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 6241869851) (lf 3408169)) (node (lf 10403111059) (lf 106114751766697) (lf 15772442787) (lf 3440993)) (node (lf 1269787) (lf 16980123829) (lf 59930162339885) (lf 98966247473176)) (node (lf 2886000675) (lf 1794253) (lf 1153060609606910172) (lf 125356405981236))) (node (node (lf 1237127) (lf 32438747504683) (lf 51132995575837) (lf 3473717)) (node (lf 46731190509573) (lf 12282388643) (lf 1062977070778040484) (lf 3359083)) (node (lf 2214846491) (lf 860289795624386718) (lf 7449960551) (lf 100066027552796)) (node (lf 29139809902597) (lf 647239) (lf 3260675) (lf 12482797626))) (node (node (lf 684626317392527492) (lf 11068532859376786292772) (lf 6510338079) (lf 3440961)) (node (lf 117110136348821) (lf 1499191) (lf 7047274597) (lf 3219847)) (node (lf 35736342749213) (lf 811075) (lf 1666396739890462770) (lf 105564391079976)) (node (lf 125906229469349) (lf 1728595) (lf 3162383) (lf 16644571200))) (node (node (lf 1433759) (lf 1450033) (lf 123710025212065) (lf 3342667)) (node (lf 12282224791) (lf 172627285393450) (lf 136355080093864) (lf 12482723847)) (node (lf 87046200935750735069642768) (lf 125908377182341) (lf 16980599019) (lf 13892943916)) (node (lf 56628540203047) (lf 12544200349672429617172) (lf 3473689) (lf 2031695))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125358553464916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 120960574849172) (lf 3277083)) (node (lf 5435957257) (lf 4362477615) (lf 1153045214564843680) (lf 3424597)) (node (lf 10330573015638421454868) (lf 12953542829) (lf 16040960235) (lf 1695879)) (node (lf 123705863905425) (lf 1630279) (lf 1135045110511911098) (lf 16644407340))) (node (node (lf 11074084997) (lf 10920940892388331913224) (lf 14967070931) (lf 3195179)) (node (lf 46730922074131) (lf 3959857203) (lf 107598382910851810972958756) (lf 3375461)) (node (lf 10404369013426501148690) (lf 16980025517) (lf 139104127393965) (lf 10201194520)) (node (lf 15235113123) (lf 1053962173398220994) (lf 25636487262) (lf 105565330604086))) (node (node (lf 22541666164741) (lf 10994736881380318601250) (lf 121510733455517) (lf 3424567)) (node (lf 117108257235091) (lf 1482805) (lf 108203214782563847118798918) (lf 3441009)) (node (lf 6375596055) (lf 175926222913568) (lf 7449747505) (lf 10469629980)) (node (lf 55528357404677) (lf 1827023) (lf 3350935) (lf 126456320278586))) (node (node (lf 24740957888517) (lf 3154468903) (lf 1843297) (lf 3227975)) (node (lf 1237015) (lf 1396180759362191382) (lf 7047274537) (lf 3441023)) (node (lf 18143888220177) (lf 1613893) (lf 1859763) (lf 123156577386536)) (node (lf 125906229436549) (lf 14295916691) (lf 3326223) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 14899789974) (lf 3178785)) (node (lf 11879456905) (lf 4362477613) (lf 7181475939) (lf 3359067)) (node (lf 88520954929289) (lf 12550840477) (lf 1941613) (lf 2031623)) (node (lf 8264866511433774596240) (lf 12101532535098593296452) (lf 139105067180253) (lf 105565196386356))) (node (node (lf 13221666949) (lf 128104447402121) (lf 1810525) (lf 3391789)) (node (lf 15944596496389) (lf 3691405331) (lf 128108474425541) (lf 3506533)) (node (lf 18143888236557) (lf 106115691405495) (lf 1135037413527748780) (lf 125354526933016)) (node (lf 29139809902627) (lf 7315496973) (lf 141303956119745) (lf 116560447045686))) (node (node (lf 1677860873) (lf 1053944579064430763) (lf 139103322218701) (lf 3359035)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 128108608413863) (lf 3539313)) (node (lf 10671579287) (lf 141300197744801) (lf 1657384043480219696) (lf 126454307012636)) (node (lf 125905424130211) (lf 663629) (lf 3449251) (lf 13087801408))) (node (node (lf 385041) (lf 12819243183) (lf 53332689952801) (lf 3424585)) (node (lf 10256632915856606773254) (lf 105015642742935) (lf 860201) (lf 10200743943)) (node (lf 53328528777233) (lf 5704818693) (lf 974903) (lf 16912810024)) (node (lf 8412526040113757855876) (lf 1744981) (lf 3211543) (lf 2064579)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 5973385241) (lf 3227943)) (node (lf 1812127763) (lf 3288670225) (lf 15369789603) (lf 3342687)) (node (lf 84122707067016) (lf 16980074653) (lf 7315693645) (lf 85772107743256)) (node (lf 1335331) (lf 12101532535098593280008) (lf 17249050861) (lf 13893009460))) (node (node (lf 319495) (lf 1044931881915957384) (lf 53332555767885) (lf 3375413)) (node (lf 46730922074117) (lf 12148170915) (lf 130307766132901) (lf 3424615)) (node (lf 10478164982626875768844) (lf 864796144299327662) (lf 909415) (lf 92369446043676)) (node (lf 29140078370853) (lf 15906480325) (lf 3195139) (lf 16644489270))) (node (node (lf 92918464454789) (lf 59926403964965) (lf 139103053717661) (lf 3350935)) (node (lf 117110136316053) (lf 12148170901) (lf 1044962122311188646) (lf 3252619)) (node (lf 14966579351) (lf 565315) (lf 811091) (lf 98967321215016)) (node (lf 95119098552453) (lf 663569) (lf 3522821) (lf 123158187999296))) (node (node (lf 1433745) (lf 16040452263) (lf 12986944728738332016672) (lf 3195211)) (node (lf 10671562903) (lf 104465886920854) (lf 136904835899561) (lf 11543085063)) (node (lf 53330676293657) (lf 55531042021381) (lf 2097401) (lf 105564659515436)) (node (lf 30239724216359) (lf 12544200349672429731860) (lf 3375385) (lf 15034081376)))) (node (node (node (node (lf 2483101701) (lf 16913317990) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 6376087579) (lf 3424553)) (node (lf 7748434236364146507923) (lf 97318390276241) (lf 1876069) (lf 3473761)) (node (lf 32437673631771) (lf 12953428125) (lf 139104127639781) (lf 100065759117336)) (node (lf 6644097059) (lf 1925325) (lf 7986864223) (lf 126455917625396))) (node (node (lf 1368199) (lf 32438613270563) (lf 12839352759550854397980) (lf 3506485)) (node (lf 46732801187861) (lf 12282388627) (lf 1044961022799544484) (lf 3391851)) (node (lf 2214846487) (lf 1581121) (lf 7449927727) (lf 102265050841116)) (node (lf 55528894308389) (lf 778319) (lf 3285391) (lf 12482895930))) (node (node (lf 756683911430455428) (lf 11068532859376786243596) (lf 12913153249393756454942) (lf 3473729)) (node (lf 117110136283269) (lf 1396146124410372118) (lf 7047274597) (lf 3416479)) (node (lf 53328528793629) (lf 1614019) (lf 2056419) (lf 11274838056)) (node (lf 125905424130181) (lf 6107603027) (lf 3211535) (lf 16913006656))) (node (node (lf 1695919) (lf 26941189365801) (lf 141302345490593) (lf 3440973)) (node (lf 6715326495144419672198) (lf 172627285393434) (lf 1925227) (lf 12483354682)) (node (lf 106113677910169) (lf 1026937276964839618) (lf 16980599003) (lf 116559775957036)) (node (lf 88859811084653856798556166) (lf 120960574963908) (lf 3490073) (lf 2031823))))) (node (node (node (node (node (lf 1106053) (lf 126458065109076) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 14899888326) (lf 3326235)) (node (lf 3288604689) (lf 35737416605737) (lf 1153045214430625952) (lf 3473749)) (node (lf 10330573011789929414664) (lf 12953542813) (lf 15906726115) (lf 14227767303)) (node (lf 123708011454617) (lf 12027736546106338197510) (lf 141304224768237) (lf 16912842796))) (node (node (lf 13221568645) (lf 92919941079177) (lf 16846151899) (lf 3244331)) (node (lf 29139004465171) (lf 3557187619) (lf 13134550210374361710628) (lf 3391845)) (node (lf 837756402579759250) (lf 16980025501) (lf 1135037413930598572) (lf 13892780056)) (node (lf 8338730055520019054755) (lf 1679437) (lf 141304224751841) (lf 12214362166))) (node (node (lf 1677795333) (lf 102816082649251) (lf 123709890928845) (lf 3473719)) (node (lf 99516339626131) (lf 1387137825643986964) (lf 108203214782563847118798886) (lf 3457393)) (node (lf 10805829783) (lf 175926222913568) (lf 1657385143260479568) (lf 116558702215196)) (node (lf 55528894275589) (lf 1958095) (lf 3391749) (lf 16644522042))) (node (node (lf 42334217674757) (lf 7449468971) (lf 53332690051153) (lf 3342663)) (node (lf 30238247673875) (lf 11437512780695877238806) (lf 860261) (lf 3473791)) (node (lf 35736342732825) (lf 5704884293) (lf 1728691) (lf 125355600674856)) (node (lf 6641602578041397330052) (lf 1794259) (lf 3457297) (lf 2031683)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 122059885166742) (lf 3277089)) (node (lf 14026940553) (lf 3288702993) (lf 6778806307) (lf 3178845)) (node (lf 720660063086346376) (lf 16980074677) (lf 7315742821) (lf 2031751)) (node (lf 8265006124671624773784) (lf 12101460473105837752328) (lf 16980599021) (lf 12080144436))) (node (node (lf 13221798021) (lf 792726454291169416) (lf 53332555817045) (lf 3440941)) (node (lf 29139004497941) (lf 3959840803) (lf 130307497681061) (lf 3539301)) (node (lf 51129505521691) (lf 106115691372719) (lf 1957999) (lf 126454038577176)) (node (lf 55528088969251) (lf 100344827939109294114897932) (lf 141304157438144) (lf 123157516910646))) (node (node (lf 2751602697) (lf 1417261) (lf 139103322218653) (lf 3391803)) (node (lf 117108525703317) (lf 1387137825643986964) (lf 127008828350631) (lf 3359091)) (node (lf 12819095707) (lf 17248559281) (lf 974947) (lf 16644276252)) (node (lf 99517413499043) (lf 6510223437) (lf 3457285) (lf 12885549120))) (node (node (lf 385055) (lf 16040468655) (lf 12986944728738600517712) (lf 3457353)) (node (lf 100615582834835) (lf 104465887019174) (lf 136904835916005) (lf 10469212167)) (node (lf 53330676293661) (lf 6778560517) (lf 7986798647) (lf 98967589650476)) (node (lf 1368103) (lf 46734814781461) (lf 3227927) (lf 14227767375)))) (node (node (node (node (lf 1597603) (lf 16644866148) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 6510288921) (lf 3309863)) (node (lf 10134659219) (lf 4362477585) (lf 15772475619) (lf 3375457)) (node (lf 87971199107208) (lf 12953493677) (lf 7315693613) (lf 92369177608216)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 17249050845) (lf 116560312827956))) (node (node (lf 581639) (lf 1044931881915941000) (lf 53332555767837) (lf 3391797)) (node (lf 46732801155093) (lf 12148170899) (lf 128108474179749) (lf 3457383)) (node (lf 10805813397) (lf 864796144299327646) (lf 7449927727) (lf 94568469331996)) (node (lf 24741763391493) (lf 13758931085) (lf 3227907) (lf 16912924726))) (node (node (lf 92919001325701) (lf 59926403915789) (lf 1826911) (lf 3375425)) (node (lf 99516339626117) (lf 12148056213) (lf 1071984270166769830) (lf 3449251)) (node (lf 14966841503) (lf 581699) (lf 811059) (lf 100066832859176)) (node (lf 125905692598437) (lf 6510223377) (lf 3547567) (lf 125357211287616))) (node (node (lf 1302663) (lf 16040583343) (lf 12986944727638820388896) (lf 3244363)) (node (lf 12282175639) (lf 855784546461073558) (lf 136355080093924) (lf 12080701492)) (node (lf 53330676293649) (lf 125908377247941) (lf 2040040) (lf 11543273516)) (node (lf 56628540153895) (lf 12544182333624451366932) (lf 3408153) (lf 15302516836)))) (node (node (node (node (lf 4630814725) (lf 2064632) (lf 4630814725) (lf 4630814725)) (lf 89464347790445215167578120) (lf 12765570287955625000986) (lf 3457321)) (node (lf 1220629) (lf 106114751733905) (lf 59930162274341) (lf 3490145)) (node (lf 32437539397651) (lf 16980123821) (lf 139104127639725) (lf 102264782405656)) (node (lf 87650737709102135901454371) (lf 1794243) (lf 210014640652382) (lf 16644472884))) (node (node (lf 1630343) (lf 58827831877675) (lf 123709890978005) (lf 3522869)) (node (lf 46732801122309) (lf 12550824099) (lf 1062975421309026468) (lf 3285391)) (node (lf 6375612447) (lf 175926222913568) (lf 131407344681134) (lf 105563585773596)) (node (lf 55528088969221) (lf 909391) (lf 3293443) (lf 116560715481146))) (node (node (lf 24740152582149) (lf 8707655931444491223180) (lf 15101321435) (lf 3506497)) (node (lf 6641530511650192507012) (lf 1396180759362289702) (lf 57731273498665) (lf 3359103)) (node (lf 35736342749209) (lf 1630403) (lf 2056403) (lf 11274936360)) (node (lf 99517413499013) (lf 5704933395) (lf 3244303) (lf 14227767363))) (node (node (lf 927837191354318982) (lf 3288719405) (lf 141302345474209) (lf 3490125)) (node (lf 1253401) (lf 1414162721943142426) (lf 7315742763) (lf 12885426183)) (node (lf 123708011454623) (lf 954875284410613892) (lf 16980598971) (lf 123156845821996)) (node (lf 96218610196643) (lf 120960574963860) (lf 3522841) (lf 2064463))))) (node (node (node (node (node (lf 1204357) (lf 16644735060) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 14899888278) (lf 3391773)) (node (lf 82209907429036952849055752) (lf 26941055115281) (lf 1859683) (lf 3490133)) (node (lf 10330573015638421454856) (lf 16980123835) (lf 16846250155) (lf 14228185172)) (node (lf 123708011454609) (lf 1035941177349128326) (lf 141304224768221) (lf 100067638165556))) (node (node (lf 13221601413) (lf 128104447402149) (lf 14967070875) (lf 3309867)) (node (lf 46731190509587) (lf 3557187603) (lf 13134568226422339960868) (lf 3424613)) (node (lf 1286173) (lf 16979959965) (lf 1067481769849749676) (lf 116558433779736)) (node (lf 1351717) (lf 5436448837) (lf 141304224751809) (lf 12214460470))) (node (node (lf 2751537157) (lf 129205167022243) (lf 139103322218709) (lf 3506487)) (node (lf 117108525670547) (lf 169328347856932) (lf 108203214782563847118569510) (lf 3482023)) (node (lf 12819112095) (lf 175926222913568) (lf 1657385143260479536) (lf 123155772080156)) (node (lf 95119098552483) (lf 1712209) (lf 3416479) (lf 16912957498))) (node (node (lf 42334217805837) (lf 7449468967) (lf 53332690051105) (lf 3375433)) (node (lf 30238650343447) (lf 105015642841255) (lf 7047258153) (lf 3506559)) (node (lf 53328528777241) (lf 6778626117) (lf 137454121795762) (lf 126455112319016)) (node (lf 8412526040113757855906) (lf 1728659) (lf 3490065) (lf 2031811)))) (node (node (node (node (lf 1335431) (lf 16644833376) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 6510288981) (lf 3457315)) (node (lf 11879587985) (lf 35737416572945) (lf 15504023779) (lf 3293535)) (node (lf 720660063086346376) (lf 12550774941) (lf 7315742765) (lf 2064391)) (node (lf 8265006124671624773776) (lf 12101532535097922191368) (lf 16980599005) (lf 13087703092))) (node (node (lf 73735) (lf 1044931881915957412) (lf 53332555816989) (lf 3457325)) (node (lf 46731190542357) (lf 3959840787) (lf 125909316706469) (lf 3359079)) (node (lf 10478164982626875818004) (lf 106115691372703) (lf 909419) (lf 16644243480)) (node (lf 29140078338083) (lf 14027432133) (lf 141303889002688) (lf 125356540198966))) (node (node (lf 2751668233) (lf 59926672416811) (lf 139103053717709) (lf 3440955)) (node (lf 99516071190661) (lf 169328347742228) (lf 1071984270166999238) (lf 3391859)) (node (lf 14966579355) (lf 17248559265) (lf 974931) (lf 16912711708)) (node (lf 125905692565667) (lf 794705) (lf 3482023) (lf 13893107776))) (node (node (lf 9961593105864873607174) (lf 12819226795) (lf 12986944728738600517664) (lf 3490121)) (node (lf 10268893331) (lf 104465887019158) (lf 128108608659625) (lf 10470088732)) (node (lf 35736342700049) (lf 55531042086981) (lf 17181909224) (lf 100067101294636)) (node (lf 25841275035683) (lf 51132995510293) (lf 3277079) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 16913301604) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 6376104027) (lf 3375401)) (node (lf 12013707411) (lf 106114751783081) (lf 15504007331) (lf 3408225)) (node (lf 87971199090824) (lf 12953493661) (lf 7315497005) (lf 94568200896536)) (node (lf 2885984291) (lf 1679555) (lf 16980484317) (lf 123157382692916))) (node (node (lf 1122439) (lf 1400875) (lf 53332555702301) (lf 3424565)) (node (lf 29139004465157) (lf 12550856883) (lf 1062977070778040516) (lf 3539303)) (node (lf 1302559) (lf 864796144299262110) (lf 909359) (lf 98966515908636)) (node (lf 55528357437477) (lf 663631) (lf 3252619) (lf 105565599039546))) (node (node (lf 92919001391241) (lf 11068262641749675245580) (lf 6510338139) (lf 3408193)) (node (lf 117108525670533) (lf 99517749035156) (lf 1908841) (lf 3187075)) (node (lf 1318945) (lf 680003) (lf 679987) (lf 102265856147496)) (node (lf 99517145063557) (lf 114912791199888) (lf 3383707) (lf 126456722931776))) (node (node (lf 1433735) (lf 8781505959783715651750) (lf 141302345490653) (lf 3260747)) (node (lf 12282159251) (lf 1531963) (lf 128108541542568) (lf 12214255623)) (node (lf 87045020344130017658339344) (lf 125907840311429) (lf 17181909224) (lf 11543371820)) (node (lf 56628540137507) (lf 12544200348022960848916) (lf 3424537) (lf 15436734566)))) (node (node (node (lf 78582687194285503361908741) (lf 10920940888539839889416) (lf 14967087323) (lf 3506473)) (node (lf 15944596496403) (lf 1466419) (lf 13134568226422340206660) (lf 3514795)) (node (lf 50031738724379) (lf 16980123805) (lf 139104127590605) (lf 105563317338136)) (node (lf 11208532131) (lf 1925315) (lf 25636552814) (lf 16912908340))) (node (node (lf 1122313) (lf 58827831894059) (lf 139103322218715) (lf 3359031)) (node (lf 83417800140907063963435012) (lf 12550824083) (lf 1062977070777794724) (lf 3375473)) (node (lf 2080595991) (lf 21475369008) (lf 131407076245678) (lf 10469531676)) (node (lf 29140078338053) (lf 1712335) (lf 3318163) (lf 123157785346106))) (node (node (lf 24740957921293) (lf 3288719403) (lf 15101321375) (lf 3522881)) (node (lf 7822122132367603810436) (lf 1396180759362289686) (lf 860263) (lf 3383707)) (node (lf 53328528793625) (lf 1728707) (lf 2056371) (lf 13892911144)) (node (lf 125906229502117) (lf 1745107) (lf 3260687) (lf 14228676692))) (node (node (lf 1187857) (lf 35737416622121) (lf 1153045214564942032) (lf 3375445)) (node (lf 18143619768329) (lf 1414162721943142426) (lf 7449960491) (lf 12886007872)) (node (lf 123705863938201) (lf 1026932878448541828) (lf 16846250171) (lf 125355869110316)) (node (lf 100616656707747) (lf 117112082825364) (lf 3195163) (lf 2064591))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16601b8058877f0efc1eb40fb807203ea107c03b041d083601d820c842300ec1084461878611821bdc35b06f50dfe1ad837e87030d6c1c0453d878a14f229fc3c50a7d0e1e1ae8386813300e404c498f8a66263624484c48bbf177c03748dd800623742f545b38b66000a029c0530459262e32686db0dc109de296827693130da41c546518cc21942325c6df0c95228604788a0930f124c0d246cd8aaa1282314c0f705dd170e2aa82ca8b6b1b7c36643358242000c2da860086670cd403c8332872b09041ca85c30c51188e22a84048bff1b642ff8623000304840008240930b03e4177489b91360b2236bc0f50815182e38a81bb0e550fb61f683f08bb301bc2ec86d70c15260e03980710671177e35e85de930306ec3bf497f854223c24bec2cb12f7187410d43ed8aa60fb4252497981de101a4bbc0f5080d13561e283c109a9230617782ed01e223024bac20305d925ce296859e8843108420f840492e30cbc196807c92df07040d9876492db0a844274899853a22624b5c54f07e525a624784ce92cf15442a7895c92cb038c203496381c61154203496185460b322d8c6d70b62000a31ac0ad0c69257e204840b07ca11824aec2c910ae0fca4adc3df080119e633c83948c6b0b2431a810092b3104405a895492af06ec273822291f7041c47d834692ab042431a82c892a70a841704951888210a244fc2f105de09c444f494f85ae25362b283fe92971a6423a494985420b1a4a3c0e701ca20e2462c1bb1189247e1b4891e9137155c1f9461d913618724a2c16708e917de2fb86d50d32250e20a892e928316ac2b9490f882a243a2fec6d50bed17562ea85fc8bb7176c037493f905619a249ec489098524ee2ae8485075e0fea49cc6590c8623c22e7c5cf0c3924de10382ec907b157c0088095107a0bc413882ee8c371b5430d4935815e243a41dc223068a20ec30d4933879e05cc1c98345126320ec335492f879e11d2496c0f705e119d633a8394925705941a0492980e60cda493c87b122124960b98291009e088c491c1090c3a1b1c2fc49218be2186248fc489093d247607a840892370da427284a69233139c01f8222922f10440b98102922b02ec21a8910922712942a983f49223103c1b483f8921f059c484490d86c60fe2485c4131213013c084490781ea0bba482c4ef0971240e05a83f49203042c11648ff8a3e12e233bc1ff05d916ee1ca85bb0ced23f60f982dc8bf71a7c2fd48fb907617da47cc2a3109d23de47481db046212e425d83b3004a0df247ac4eb079e0e42479c0f505e123c62b681f505b923be018803305c122362a8888c90870a8442141eb816a0b3a0f3c1e7001207aa476c181053a0d42475c4f303b608c2474c1db06f212ea473c45d07ca1012472c0f100f9238e1f083fa8dbb1b7436f863291c303441ff48df85460b1a46ec6d90b65236e14a88d987aa152a0c8c56b0a661384413418d831a01c40c848d7871e020c1c548d58aa21682469c4a511a320dc16348cf8f3a06ec40a46838daa1a0a0e3c299038d23362b582de8ce714cc2a246098ce60e522e8c5d10c11071e0e3822c91970334464c453118f0f7c1fe45c38b8619e2462c2a10599230e19582ee9183080c03e48bf8912229a45ec85707e922ee44a83469173123c25b48b78a4212e2303c6db0c0d22d61a388b3912a0b3a458c48f0975062623f848502920622457c3b30762166219ec2a1067922b60ff82b905e122ae31e82ca8d531aa42e78639059922a616588a7906e1292452c6a90d8e1a12451c203065a0bca450c26b113f051c03e489d852e080c119489b8b9e18e2317c6c70c5d226614b807c912f152c25386a58d8217c636d86a48b7f16fc2f846378bd61b642ff462b8db618aa316c6370daa18b243dc4750d0321ec3404847908e1a9219ec33d058a22564158656912717ac448c6d90c45171e35285c70d82152a3efc7df002d15de2d385768d4f1b54353488f8f161e7c2d3879c911b21d419f488b8b3a22264378694910f20fc30b463f820618fc36f85f2910b01bc1ca85db0db219ca2ebc63f0bae19541a0488388920ff2440c44707f921fe27685709087210c19f487d8cba1a7634f869c896b12d41ff487b8db61a5a43cc3df081121de43786be90eb216c2cf4873868a216e42d86dc8d671b5435946498baa1922438c379097921be36f86dc90db1acc36a86e290d715f42b3414b891e13bc26840998296026407d48698a66151a433c165068d219622a859c90c7123c26848618dc6190e36a864290bf0f842b3485d82e60d1242dc6df0ca918f62ea863c90b30f7c20246358c6a1b6c2fa48578d0e18ea42ac0c307c60ff2366c6cd0ab1214e0d384b890a319942f1c06f0b86178a427c1b3058d21360e082c6909706ec16346878ba21a1a424c2a30591211e36d865687d30fa42b346af8dbe1aba422c56d050a07d419e884385ba210632a883f8dbe18fa41ec017041e0254178483b8daa1962097c133025e018c08e811b1073000c03785b30db2176a2dbc0030b6b16dc2da48378c7220d636386a890670a84164465f8baa197a418c6db0d0120be00183950b6a1b4c33a482d888e16622e5c5cb0c6d20ae36d863490530da41f8439f873e005a413c1f5104b13142aa82dc83f307e429a84c490470f3421b847490431e0c40fc28b067d) (ReplayFast.packedGroup 6 0xc9407280e70f1a2652377c6ef0e761ef44df871c8ddf1bd400c82a90fce169437787170e4e1c8437587230e261ca44a5895102da15ac32a865d136620fc325869d023a047c16e82f9104607c43c7c23d105d1bbe2d286ef0e6a1dec4a889ae8ddf0aa42d289b50caa20fc437864b0ad60be422d88ef0476039407386ef0f1d1f9e37a8019107a1c9c38989510fcd20f641e87350ef626fe0b280af12a21faa41ec94b0caa21bc325883f055215ac17c845b11de168411d80e501ce11543c784810ddf05944a586550c961c0432c85fd0cba26fc377841110791e3e39f89948ddf0a143a2878f0ddd26fe400896b0e8d1bd64df86f493870c943c449c1864a1c624dfc9bf024e1c5c38e828505520cfc32a865b107e21bc33688f10e5a1f8c394856b08b616844d9814308ae024c31bc1210c6e03a24dfc5730b4a0c944da87950f2e26e632c865d02e626e24dec17313770d1432c865d137317f44dbc66b07df1a74208804f09d60f3c485839307de11d24dac94b0efa05cc148834493670a1419f82fb0c9a195a4a5c285067d1bd616c86f4926b059c21a8411129624d2443c8f1110e086a4cec56b0552116c4ce82dc935f0aa40b2892b0caa195c32c865d107e20c42fe869d0fc1224e4d7824d13661c7438982a90ad60a4419f8655107e192c437845b05ba0bec17c859f03e607c408e811b09fe090444980e8936725ac39b83230e9d26c602788f492d702bc0b2892b0fe319642fe890a8fc302bc0848103008601243f0843508ea0fe41db8353133a25ac16e47e18fc21fc44ce8702935f1e541918808935b013c20a88f48d3f005434f49a786321d622dec0b900c60dac02381b50b7926760f9899c93471edc3e383190f112656154856b05f20bec2d0823b0e0f106c19a46f58e0e1bd44d189a7082626524d5c01500261a2a4d4c5a70b4a1f4a4d3c759134b1dac3e5876893471cc438f87cb0e5d268611c8838933f012402182a9107e192c16e8701133b07c44a3499b8a2a1f5418c8798932b26543ec8999903a0c643ce4995932a1cf43e5874e932b02bc4cc87db0ae616ac4ca8810933315cc4cbc0af0b4e16943e98995886a059c487894b879e17f44a54993820a17cc41f845a92130a242a5427b8a96087e30d86c28353013c30b866703520e441c9835507720dac4a381f304f608820d4c1f10352087a428c3b910a20e1237ac7070dea1dbc3aa871b0e72104c1428165068e19642fe80af12111bd637a895108261c524c8c28b0a9525464a884130e2d254614284130e621c7439782a9067e195432d883f0cda23c439687e3081e1ca237ac6f50e6a1cec3a687130e660a14154804f067e195432c883f0c3623c43a584eb0446069c0db8749124b13b42478845897612e41d9837c8deb21143a887570eba1d6c38a82a9125602bc0b286550cb2192c2fe81030212011402586f5119b08ec17c46f585521bd44a34845907a1cc43f3872e907b02bc0b287eb868219642fe89088fcf1c5c38e828505520cfc32a865b0cba20fc336869d11e21cb43f18729086a05b449747e38b4a12142b7887f078e135c39585150a951c1e3de87951012201c38387aa8fbf017c1e885d28e0f1dec3a287610e4e1c1c3c787d10f97169c2b9478f855224ac0b282850cb2211430d8805009e105440085a50ade21fc26b88030e8306dc11147078ef61d143b087270e0e1c2618c87d08e0f24ac0b282850caa196432e864b0bfa186c380804f0dde07c40d482188e0715ac16e46ef8fda1f740278109020e1bbc05589468e030aa437ac23905f11bbe02f83d30ba51b7e2ae83fc8db70a8436282c90db320ac32046d58922159a369c2bf057a0e72368c2a5054e16da367c56508011b1e39981bb0e911b1615082de8d7b0a8416e469f80261a7a35dc35b08011ae620a89248d6b003441e40178e12005a347c7110d1d1a2e386868a8cfb1bfc33e467b8dea19ea34fc7070fbd194e37786528d2315ec46643a38e060e8a1aec03d06b90e1e1e08386870b0ee41aa838487471c041d14015802a0e8a005c00b0745004e00983a2802f1f8c00b468f8fd6005a345c7e7002d19f63e580168cf71e3c00b46538e82005a1cec39d002d0d761ae801686bf0d7c00b4397872e005a1adc35b002d0d861b080168b83194c2e046058ca61812037c69100dd000e34880028cc71a4434745b98d7a16e2309c6d30c2517b636985ec8cc31b4c33146098db218222d9c6d90b65007e330801e8c43198431046318cc218c22e4c6d50b9119ae36a866a8bcb1b6c2f245e18db617822dec6db0b79193636d864c8bbb1a7c2ee45d38d3e174a337c69f0cdd0676363819c810f1b1c04345c58d8e1712336c6c70d89183e36386b48bcf1b1c33645018dbe140220ec6df0839156636885588bcb1b3c2ac45018d7214022f0c6bb0a011076345841c875b19ec1d645dd8cfa0eb20cec60f0339021e2f280868ba7179c043406f8bc201ba2e6c5dd00dd007e2e9801e8b93172400f45c58b9a007a2dec5c5003d000e2de80028b7316e400145c18b82000a492c4eb124920f6009883c928f00c44a348f7801623da421c56b108524d620789349277111449d41f98ada07e2466c3e112a1116e15488cc83f700cc0fd43d78776116a1c2c035070903ae01880ea81d300c4074437d86b60df202dc03700b5)) (q (ReplayFast.packedGroup 6 0x6446f872d034e182c380c48f09da22da07fc71901fe15ca313c5f10d8221a22f9c6c90d3a11d21f7c52f0c1106d624781b484ab123c2f3866d036b152c2a4850b0a5a12dc26781a986c60e0c1c540ff8b4e1c7c148833f0cba1a742d287290b4e1c7c1e7840f064a1c4c21a816d08e900662b485330b3d000600c80ff10121cc43e3881d000215ca097c4e906d2244a02ec0af00b90186219806480bb0c5c3a74001903a1f6c2d5881100ba223c18b8001015e1d3a02ec7fd0fd21c3c030864100ba20ac47c4061816a10442b582a911e20b7440d81ed009e13ac1e783ef102e123c27684d109a614b41c1859f11ea19ac371405d816a0aa42e884110ad61904323883f0c8620ac32688310bf6095437182cb009216842cf81ab0372116422b852f025e06d4233872280031f6c15485d10b562044208856b0ffa1fa438780010c4e116c16e80e503e213ac1e781a910de16842cf84570a5e018402e851700c906a620885f3009206a2313c2890ffa1fa438786450c8e190c33685fb0dc601242d0859f0a5e019428b83cd0fc500063ed85ab102210442b582a90ffa1fa43878785000223c422d82dd103603940f8804f116213ac1e783930cce19a42f3886f1062271c2d0846707f1000615485d1082215ac323883f0c8617ec12a86e30092168422c806f0bbe189c301800081ff006407f87b70f7a1c744d1831d0ee206cc15080b5059618e431d85fb0c6620fc18e87710f761ee42b582df05ba07cc0f8804f12160c7c39d8163128e018c3f040ff803203fc3ec856b0e5e1fe440387e5063a1e0c14483190f3a02d40d988f90db618cc31c899f0b9e1c022fcc00b13550eb618f874c85ff0c743c141b580de177c31386030482048417f406588ae11644424049809205c4084406188b60394208805d133a06d4032405d851201240b883d5021217e4043806100ba20ba032c45b01ce26742f180430cf20f34219806506e217241d6493f809e1c06275822284ab10d40b385d1082215ac2f9867f0d2a1c04411846f08ea190c22b86e30b3e14bc22c83d5110904be08481030092251a07fc019025e095407f4287850e017c12d47e186d61712380c41108c6059c3f042558ae6169c4d4870104aa1f42391c3dd07e5095615485d1016a15ac208804f09d60f3c4c980e704aa23c435e87d703da0fbc3ea852109da123c25c84d1034e14b416586dd0b3d0fbe0dd8369078f0b2c49f839284ab013c20886fd0c8a190c1f785e70dc605c447a859f0a66214207fc72301fe0c6438082a9139a1e5c2b583190eda0a2412a88f10f3621fc24284810ade266c1e3845509ae26ba4e6c3190f2a24d418f873693970054009800b0cf503fe39180ff0fa61c04154856b0ee60a2412a88f10fae13ac43f84850902266c1e38455135f152c43b85a084ab15ac32186e3135e168207fc7730fa2104407f856b0f9a1f2437e82a90512174412a49c9802a004c005867c8e030aa42d389a90fa21bf43e487cd0ee61044144856b0ba203fc12ac3ef11e2116c16e80e503e2013c27583cf0e02271c2e7866d010e088c12a854a938f0f3c208869b0bf21b9423a890b0b3e10b421980b30a5e20ba1f7c6450c8e179c2fd83ee81ff0aa42e8856b05121f343e486fd02be05c42f189c711e2116c4ce885101fe06d427588f50446188433849c785121f343e486450c8619b437185a10b3e115c235852f0cf2145c3f1c4eb0a951c8e191831d0f151c06027845b01ce10444ce885101661c02000c6410c86193437182fb05f216842cf841b09fe0002380c1090dde23d22e8c56b03e614dc16e815b90c2167a097c71f06321c6418e871705521c9c42786390cda18cc325883f0e461bac39088f10e021cb418f87130176056c09784350fc504be31d85d10c66192c099805f119a04ba0adc31d0e2e0aa44278633107e18e4478872d0cda056c3f1c72905121f8a0adc633107e192c18e87170e021c8c375816b02b6177c2f782a908b60bec08e80e880330064403872f0f8a270400c872f100e20743ce8325138b25ac3a649c386461e72034c0d5018a1a2a00cc01900d2202439887c7138302d4035c8ef109101a615080690f7a1c74035877113661fb614282c59056195c19f406b85420c9c4d9873b1056059432b834080d30a8403589bf11de26cc38287dd0fda1dec4a581b30caa0b1441f864b10de02b40588068937f1c5c4ddc94b12a3195c415884e80d70a841268951064e23bc4d98745015a0b140dc806a936702d4164495185421c9c193871301760b24477c82b0cae1a4e148833e8033006440487310f8e1e7c4a8878511de049c39882a91296195441f88f11036195c2f888090d2626ca034c45b01ca01a24d9c87f102e26560db88938a2a246a349c2a91296195441f886f112615ac22d89b30b420394073841b02420f5c302869280d32654034899c92a325444044933809e0a44275893291630d8c1b4881709da077c45849af88aa12024a8c731064223be4b5874e91270cec23185ac8ddf179c2fc401980320c9c377483d879a22123f3c173052226ea035c2a90e0a1f743f68745125615ac32a883f0c9621bc22d899d05ba0be42cf80e500d607c427f86f58006189c12046ef9126006637a86ef1386270400c83250ed9006600c894b0caa21bc325883f0552049c2b5845b11de) (q (ReplayFast.packedGroup 6 0x50c2d048bf827a16822dac3bd0776167227ec35706b216d21f7c4590b41057e2a58547079a0fba030c5370b3d0006000876b00c21da207fc52d09a101863ab80ff0ea61d8438a85730eae169c3ac85a50ec605cc20884fd0de215d445f876500c2057a45fc4ed0ece0064374865f13e113f605783250e6501862a98557079e10440b9875b0de21d741b484e5117e006437486e10dce197c32888310be21a741a182f91222127c2398295050613f403048bf89ca0da41e7841102e61bc445f89f186860a2c1918750917f153c2ab86550cb2192c437866b05f20bec2d0859f07260e2c1328141009621420afc3cf06d213941fa867f0d121a14418886f0cbe179c34b801906860e2c23982950506116442840ff8ec21c543e58759016a15cc2d289bf0ec501761b488bf0599000600080ff103a1ed4404815f00ba15ca2f9c167086a0f3c2f9405d80ba0a2414889e98f0a0c543ed49c5879e249a02ec73100ba1f6c12ac33f0cb217f430d804f082613ac4e8405d8e6201742d588110822271440b83170e9e059c21a84eb079e11d434d866d0a9214cc40d84ed04a9271639885ab1022104427389c5009e0da41e783930cd220c42f889e8938b06dc18a878482bf057c2b9490d854626ca0afc73110121e7c05a87c702be01ac3ed415f8e6220242d5881102be0a243c289350ccb0c6c3a7415f8b5620443e3879f05461cc440480b50592104405a87fd0e1e18cc31d863910de17ec337866d0092013c275890b11ea24340af8665070903fe07f87c5138a27c24fdc569103127c639788070f3a02d44f8806b0fb127e6336863893e31cbc40389f10f3a0a8c05a831d059227d43c149f78a6615a42ce49f5836627b24f8c28905fd27be286848b094127ae1ed842d07e5057e0af85e30a6e152423585a2939f14bc2868546938b1cbc4038319064a27143ec48bb8232115421448538a66006430fc8770a8d06d60b289ce81ff000407f87bd0e4e1eac0da87950546187c3e88795063a1dec0d9828913da0b1a30fc7bd0c3e1c9a3bfc895058d1a7e005869e8c3f1e54148877f0ef606cc30f477f864e1d14056816511751ae6148893e836b1c9c2b985a70b4a1f44400817305220d1432c85fd0c36013c275841513a103fe07f81b48d57129435686ab0c7a1a1c1658557120503fe07f8853016a27ac35c8981059e18ec31c8687106a27bc144877e93df03fc05a885313d61ae44c089f08d731ae44f5857109da27bc14489f493df15c427689ef036627d63b8878113e70a8c4d989df0c6527c649f861910560b3a4f7c1eb13db18e42e7893e93931f3c4e449eb8d7202d42b789eb063a1edc3ea82a3037626cc31d86390d0e20d44f449eb816a13b42908599063a157437f87b7070e0a8c0278413136618ec2fd810501c610223bfc77f13d3104c09749c1816a25664ac8848930306cc4c0485390a6135c14880b51382013c4f483270e7605944da4853852202d442989eb02ca27043e0873b03760c9c3b881eb0a2a18e441a891a93d722ec3e081bb1169214e14886b9016a214c0b289c10e76013c275832713d31dc40d981eb13c7187411149dd836624fa429c8bb13c614842cc88b50ab6214a45dc8bb109126fe424817312b322541a046b98b4e1ae44ac87b6932f26fc20449598b4e256414489970ee5256615189a90b4e02d44ac89dd09ae13b43eb89e7879e14cc2a489e58d7e277e437801892b30a8c2d380b512b227763ea81bb059618e42e7804f12ad256615189a9082202d44ee804f12b1265e4d484110b4e0c9c4cb873c93bb0a8c4d485a7059218e448687d709d60f3c12a490d8c7219b4319886f09c214cc2b4854908d6167235cc5a5016a0a444ee86b90f7d1b2632a886f0b451ae60b98291016a243436486b90f811b2626b84ed0f8614cc364490d816a0a440b989e30822277c3e08521064e22d41a3873b034e195c21a84bf106224324f1c77113c306cc45a49df816a1ae60dd86b89247248c4ab49dd858a21224edc48909ba12824ecc5f10cd1275e35684a4836b06d42b949d58a3e146c4e5c7931395274e0db84a093a30ac41118221034e07b416b82f1013a038c08249cf815e242a4e6c17302ca1d1a4dec291064a1ce40b289b7815e26d63f883468d930f3c2a486cb0d861b242ea89b6836b03fc0da888f136a26f24e3c6a50a8d26fe07c8461080926f62d387d70a6613844d48411079e0c8c19287730e7a0a240b384350be717cc2a449ab856207440f1867d01ee26aa4dcc411015e10d41f949b5936a169c0d383230b261dcc4cf81b70fa926d64d485a709d626bc3ea8369112e0c8c3b949af89da15d2439c873003106d60da80fe93570bbc1788271041d267e24784ed097106d60da82910b4a0cfc32a89b910de0064406485b90b60cfa0dac2910b4a06d44cf89bd0f2e202c0db89a386461df24cfc2910c3f013c27582230b9e196c19f41b5891e13b40da81a70b2612e20dac4ed05221694027841309d6088c30f85cf0c3619bc32d86c3036a0f3c3cb832313691f8626784d304e614f207fc71d0fc203fa4cdc0a9017a20ba4a3c291128d1f863f08572912f0a2428a83cf112d264e1b484a48b83170433cc42d086619e24a3c2c511bd244e285852d0a8d22c619f87e390b600623f0c2a30b4e1c7c148833f137e195432b886f1056) (ReplayFast.packedGroup 6 0x2a4632c833e842b0a8432f863d0c92085419f415b8ad6134c26781ed0a5a056c35e4a8f819a100a546c4f10ae927664ec838a85bb13cc2ba421585ba08541634a8b90620fc249cc9390a660a444464a8988560ff2543c5db0b9a16cc36880a105912a0e2f886cd8d9a0b1a355c3690d5529e629b852f110929de43785a0946f18f41634a2f804a00b41184a29879e137c33949e784ea0cda051c109020e028c07547c794520e4a0c8c1910f8d247e26c891e931f0d941c5493d89b215a4299893c90fb13644c7487788aa21623e1c56112391f0624984bb0972147c1be463f8c7e1b123dec409080a054c04a80fa8f7729c450647b98b4621dc53947a190fa11ca39dc40b0812257c2b2815513091bee247839b0a361be64cf866194f212da261c02b07320dfa24fc3cf08e50e1629b8283145e168a19ec38b09861abc333419194c61f2c3db857509ae0cf43df86f90f721eec0c8875709e213cc3e187c10a6615a424483cf13ce0a54141838500321b9c372869d0c1e19b4262854503da143453e806506c60da423687bd0856105e1ef83fa870b0f3c244851306ce127a0c8c1910f42298c3e587b70aea1efc37d8291070a1f0427687c3070e14cc53986bf0d9621bc32f85a310ba115436b871c870b1f2c3db829103221e84531857509ae0cf43df86f90f721eec42d8a370a6614dc29783cf070a0d1432c865b0cba19ac336869d0a9611d42398513082e116453b8a7e870b298c3df87cb0f6e15d419e81910f42216c51b8533079e14dc14884d70df21eec0ab816102e605b40ba871d0e761734330833f070a1962455c671013a22aa1c2c66b070a0e2c1c88369007e1ef4066811694ff01944288367071528de14884d70f7e168c22a83cf14e61b2c361865f0cd621741a2871d02ae03d42058115070600fc1c8485b8522216a0c8ca630f961edc2ba84d7067a064426084ed09e21d5c148885b0f7e1f04359852f052215ac37c87b90f76168422c8457146e0f3c2b586710d96152c2898a1714ef19d40268661070a23d2359c56b0b3d06463e185330f961edc5318575067a1efc37d8387079e1acc0c88a7710b21c7422a81730b46222423946b38d661b8c00c41918f7a0f3c0c885330ad6135c26281ed03ea1d5c27987c106d2006453ec6e10dce1b942f8866f0cda12941c98549034e00fc13c822c8323122400c87c10dd21b9427986490c1e06443ab433d94c61efc53e87a1067a1f0c2998a7f082a103c38e87bd14ef15ac53183df10f2216407180f308aa11842d184410dd20ff432480d314ed0cf63d0857314c61f2c2ba87b70f7e13b427887c10eae105420782910e3a1ef41ef833d0b2a0ff23c4c4950acd0cf604e80d3019a1e2439d81bb02da0cf2540c0d107fe00940894a7d94c615d43df8a8314fa10542078a810e3a1ef426580f507be0bc420382bb057205541ae846101a22a1622083fc95071bec1c38a81882a103c38e8a3d0f7929fe37d838694fb1054207871d0f7a03d451e84cb05e520f61ea883c94f702b448749db8376276a4cdc42d0866266a53cc02d06f929de362878894eb21f41a24a73879e13ac2a44a71912a0b22537c65d0d3a29b61e78a6a858b0b1442545478a2a151a425c2a1109529ae2078474893f127c534c6a70d8619ca493c0af02ce10d44934a67851224fa532c621127d1aae05a86aa94c716942b94939852224e419f47eb882a05cc3f54a618b4a15ba52fc22f0462022c02c4a5d82ce040a420c8f110820d12525c4e1052214cc5254a5b89e615c252cc5950ae524ce20a893294a70b5c4a782b50566294a52bc48f09a529562b283fc94a70de41ad4a518686152c527c66d0cb522961b484e9122222942534a4d8ad602ec36d4a438ae629343b584f11036290c2d587db0fc624aa526ca430ae616ac4b587da949715a40fa8345098a183c32d48c385620bb245ec2b711851aae0dd86ab0aaa154c45e82ca8d5706ec35549c5886a059c20880af138929261658a478c7629162fd869d0206258c2374a43902210d40b38411015e290c3b58a45125d290e20884f31485291635085d51215290e4e2881694830fec1fe8a3f80560dfa021c04301560422472c97105da0bbc10588e4947b03d443c4247848e069251dc2b905760d6a51cc59d10ee151251bc65f067d28d62fe869894670ac4083810901c602741788a2b03da069c10c4a31881e0fe44f58365110909ce26984cf04e60832517c8770a91222e445846c945b25044064a2b85620b5a514c5e70d09219e1488866944f0ad4159868a944b0aa44788a2390c200624fec11f13f928861ee83f48bcb04ec0a1846e827304e41a042af855e0f742f2413982720bea50fc48b093d23f615488fc943b0aa407382de943719d424685b694331bb439f8884942f0184442427f84fe0cfa50ac04b0211284e02181bd044528463ff80150016004c3474a0f88aa1682506c17306811a7e3f7869e941715e42bd89c894130a241488772940f05ac23a415f8a96057c1ea85da940b05b41a045318b6616dc2ed85310ce9280e216846e805f00c4017810693ff0c64192873c874f0ea41d383f888630c8c192873486c30d7c1b08566879b0f34219846c883b16cc30843db87b6047c21889ff083928060ae834093ff0f6c20b83f293fb0f6c21684570839237646e80ea93e3)))) (q (q (ReplayFast.packedGroup 6 0xf3c207853314fa0062352c91f0d4a1512527ca4f0689281e14a82830a1a144c032487d817621223afc295068d0f561ea8a0680f701ec3af47cf85062a1a3c9c6e90ef3197c1a044d580f61d7c10384f109a901ee03d87fa8e4b07d443e46d796120b3a03dc5730ef21e4c36b87a90ffe169c03d87ce8daf15cc36b87f30b4a1ffa36bc5730dae2c843e746d78dae1c941e083c310b21fbc3bc8793016a1faa592c17316470a4453a849e8daf0f041e186d6963b05b443944b581a615d452984b503a2078c4b4c3e306bd1de63bc87f7164621d43e7477992d21de419187fe92d325a43fa857307820f0c3ff85a50fe61f1c58e4b238ae62c862d387fe90eb14cc2b48874963f0c443e24951911a254419f42e18a2e0b82527ca4f0a9125a6276896880f70a4410982d912721fdc03d84ed058a1fd2381c1b3059d133e0fa82da83ef07dc2d943c585521c0a106c5f1123d01ee1e0807b078a133c26a849704192c7642c87ee92d30f041e2896896370a8438142e1850a06cc12c42ab855603941704529862614a22e3c4e5079e171a564c2a1138f2bd40e088d08a530c2c546881b061e1e7c18287db0f0a0a2c29989c7102e124c0e584f3097212ec1d98529048e07b40ff88430f69271e28a8af509b2271a434caf50d4e1b0c26c8515051621a2198c151066201f2313c62715912c6640180b50e550b8e44a883285b70b8c2a882da93ef197c42e487590ea1a4a311c6af10de24f44fb83830c452c5e41f886f13562c564b185a084db09b429e4b13816a1cba588c2910ea513de27b8574961f0a443b14b0d89d613943b24b0b80321e6a45ac0ad02ca22d2584c0b70da12c1e23080710292016c0874b05816a0fca575c293050201923e3c3690f8d25e61f389789463177c2f780ea942f16b42b9458382a20bb40d2826f066d0e7e1b0839f073a160a2ecc1b9035616da0bcc5d902f123c646a88f08e8313a43a040fb87be21643de81530762001c07d49ab8ad61b1207fc1ed01fd16d62b585b4912f07644d547c7836e225a295c40f0f8d14961ef8880848f1264123439b8a4a0e6c29545b58b6a285a1fbc3f7146114c61de85308be7104c2f9489789d6225a53cc35315d51f1e27287c6907b0ef453c43b7876e20f2413c56d104d01961dd8064924f104c49347c180121f0250cc74314312bf610980008fbf05ac3ef489f95be227a55bc4ef156d1ad600386b485370a6c57e42e58ad60b92123c2bd048d214601a88508bf31fec2fc4abb80762aea1c3c03d070d23ae30e82c684d3038c01f809d0225084602a88eb046a09a41084afb819e075c16b4a8b951619a22ebc5d70d7929fe1b681c5094928be08881130112016a281c3df100d140615d868a80a70a7402940238ff61c34103848f09de2bec496802309a21a2c55b853d145e140c25f44a38a2a070422c845709ca0f3c20a82a30a022c1c2a2854b0a6e0a3453f80650cd22c141b385f1091a128a583c6cb0d8218f42f882cd0942129c050848d15d5140628a852f091627bc11e85010d452c1628a81c109ca19c4334863d0be20b344f784a701422baa581c0b506d20fd2580c32b056e0bb257fc2990ff61c3449682f305e225c415c868b15fb074c0294afb8cee072c045897094af13bc52b489d90b2227420f8996913b15d41ef8859132e0fec21284ab06f228ec42f44c3860e00020d4c3df098606a41fd44c387be231c4cb84c307f5103618e877a80b31594174840c80472274101829700b2008c1174a698a2a29a457a46f9891e133c3f0839b0a061be202cc07300b2227257cc971130a01f2198c2b704060cc41764af78aca101257ac1c10a2a2b22579c57507be13cc278838715b321644cb8399083e290253ec4890dca29f43078ad895e3125c10084d095df0d8c25d414d829a0cda576c3e701ee10321e8c3d102ea11d2575c36706da20ba0a8c2f102a20bb23e3c369079e1f1c4884ae9864e1dca573c02504592b9628a81c10d522b22571c3e315c2159416b4ae18392075c1af43b187fe0ff41d8837e95bf00e401d82f0818b0ad406282d6846708bc01182328cef0ae433b4add87c602542004adb8fa215dc40449e7840e134417682f102a2279a56cc1ed107114ee2b4853b0b3d2b5e192873895ab1f44145877a95a71f442d3880895a30ff41fd80c906b52b3e4d48810959b18f44b04acb8ad60fbc2ed4ac98912136425042e585520b9241cc48909b213121fbc35706a60fda12fc17505f2065c12f8838958f05cc5584ac581620114084423f8cea08fc2e64ac3857208241784ac180b6045255fc0cd118d2af6088802102292aee26583868d570ae41ae4231882613a435541e9800e00440f4408b845e022c1184ab9817602b4393492d857624b255bc48f03b6072c1ae84d2956b0f7c2238a4095671fec28d851f0bf12ac6027841502112abe009800b01b92ab60dd82a701420b2a217c42f08ae11ba555c3cf08d9286e2458a1a95530a7414b897100fa03c41794aa7885e115c23645c387f60ff41b1809d0b861292552c0f102292a8e08b81450225229e22383fd07f602741b188a7059d2a860d881c50da216cc54fc0a505912a760dd84a68f8b06443e24a9b834e12ea432c86508152a662d0888908dd2a5e1ef885910f21ef40a983fd152b107c2304a9381b2220a30fc61f0b3d) (q (ReplayFast.packedGroup 6 0xfec1fe88af147d0dee2478ab711ee297a0c4c1a90ad615a41bd87b10eaa13c40c483c194c21ed20c4c56b06f61ed42b5818906f61eac3d685690f6206a43aa84f10aee1e8c0b98813138210d43e283130e710dee2b4837b0f5201ec2b4837b101a06244028411016a06a41e0854f0ae60e1c581873b0d12038c2ea89170fae169c40d437b83521d5c0c48a8d0ec20dec0d487f686f7104c2a785510b4a21fc3b2837b1605204e208854f160a1a0c34c8173125d1d5e0d48a8d0ec606243b08411016a153c2a8857509da130c58186890c7a0b2c4b787510ed60c744098759137e1d5a409c3cf0eca249c1898732831315a42b581a90ffe06241ef8813070e21642b9841f08ee265a409c18903522a3440984470ed5204e546818908560f7c0d485510ec610543b584530e6602b40b38a450c760b220c4c5690ad606a40c487ff8f621fd65468754831315a43fa81890f5315cc2d2881a83131fd407e81a905861ea424d81890fef15d4278876a831325041ef83fb0b4a06223fac56903521fd43b3838710f200e457947f58352231c1ef83fb00561ea424d837f0732265c01e8a3b070613941b1809d0aea13c426487630ace10541e7838b0ce218f43b5857d10921d5a3d4c1a90aea130e27884ed0ec90f063b382dd10250bd6212856683530f040d4881d0986205427382c3119e0fac281855105ea10ac2398447015a203c165841502ce291a221c3df05eb15342a888c707f602741b188a8835315a42b582f507821fdc26180fd058606a422189410ddf2b3c2b944438f461f6c3e983df0b4a111c1fd8189831204d20d4c0fd0ad60f0402784c307d6118c20a83cf035222ac2218a970fe60e0c056890f0dde26c2221c3c10426013c20a81a909860f3c4558b0d0aa215cc2d3881703761fd43f483df08560f3c20a846307d615343ff8443132e13ec1c189b10ce219a433586210be21a6449f84a508da0a4c14083670f511fd605687f49157084c5868551118e105c04e8363072619c431e82cb0376260418e8816835315ac10982f507820f3c20a846309862c342a887a30faa1f6c1ef81bb035210ac229873d015a059c52441a98aa206a445588c68fef10343eb44c389861fdc40e48eb8af215ec2fc47f789860bd43ec804f09d60c743c181b3051223aa3fac16712a9130e17a8569098626bc3eb44c38ad226bc206c7cb10350f062b487f7078210344028a2d126a1d2c18f881a881b0f04261890b1006202449d86ad0fea103249dc1bb0aa228da485c4c30fee0bd42768ada89871fdc4d784c304620f043fb89411015130e05a8551059210441e0854f0c7617ec3438b05085602d410980fd1276242c0ab84c2927708c440b43c18fee0bd42b487d70fa20f0411887d4878313b41e0856f0df326a43ed43c189da123c3e880b50a9e154420886f9009e0e0c47a86710cd218f441883c09253069c4cf47f78aa2201c05a89290fee1e0a3fac54d0fe924a640e82f5063a1f62490c4e709411fde0d982cb051227d23fac51509ce274a3f0c7830df70c7440e446f8aa20b2404e83fc85eb15a44ae82f5103611bc3f0809d016a1352237c81d0376286217ac95d0ad229f417a846f0fc228440d9874b064e1e02237c09d016a1fd217ac7f705ea105c2378801016a1bec118880a8df7123c27684bb034e1f82237c0fd0b4a15bc43f84d70df611bc50887490fc20c9c4c047e18aa20b2c30e86b88df706ec027829111d50e0627686f886f71a2431e89b285eb1fdc2b582f514c61eb217ac3630fee0bd41bd83eb0a9e013c118841309d6202c481848f09da1bec34287e10bce0e0c1c7437b87d6169443f837b075e22bc242857d02ae27043e242f586c61fdc07e82c30a9a0bd41c085a50ade21fc26b813510060a4402781bb12ae248425241358a4a2ad401588af127604d406e438190020f7c463809d0056005c15c84970ace15f403587be85eb1fdc19d80fd031220044638a11018e1d1a0c4c3e701ee102420382bb000e169422f856f10fe132c264838106fe0bd42b38525075e15f40638929031129f64ae87f70676084c2b5856901fa0b0c40788190f6629f440385030a4a0fec54d82bb01ee24b4203887905de082c266845f10d60cda54dc02b0d16037415c84970412159c2bc857b0afa17e42c18375064e079a53ec55111de26ca4b3c74d06261f124aec56912ba259c40e881b14221d3c224880914e308c450cc9af102d259e2158447089a15a450c8967100d28662d2804f14e20a4450c4a71900a259e05a841312cd28662b784d710fe23ac1098a110d8d23ae2a888eb0445257621587f70a9e15444088a110e8e114c40080b508262572508c551015a29c443347f7882a1fda3ffc3a10882110a3fdc3fd005628ea3fbc29102e62c9427583cf0b36293a3fac8c7100911be04e88c7163111460b9855112b20d0404e80a10caa196432e84510c9617f434e82fb005e11bc20d85b908b2180c09047f38f6a1eac22987388fdf15443bf834688e7201c3a6845310390ea623783a908e51ea622b845900ca286438784530e09114639f87dd11921fa2221c8090e9e11442218a1089ab231c40443c3856e0bc21e0c90305960d8c54d407b80f61fec2b4856b0fee13543d4407b8ff61ffc03d83c1078621643f7857305ba15d42d287f509ae13c43f983690fee) (ReplayFast.packedGroup 6 0x1fb640e832706261e0c3e28665836619923c4c0a904bd19963f688de8b1f07240eb868a8aa30b5c0eb83b08a9b081c15884970392160a266c5790f11036606c88c8872303dc469892c8697008c3f38752843b19943c2420b8a161484504854a8303081c179410d86f22382065c8510721008e47789fb11de008c40e40518a2e019c12d4023804623bc39780cb0ad61ecc07a810d063a01443c188150382032c01188ef0e5e15ac3d988bd0f8a03d4086870d0a9a15441058115157a044421d803f00ae140404e876905e20b340f686330c7213a432585cf106a128417c824f0439043638681810876082a028c0cb11de008c397810d0ad61ecc24780f50e1a082c08a8abd065e10ec280808d05e208240288567080e15ec2c7848508c1043647789fb11de032c1a585a91039014638683e507ce0d7c5598051021a00ac01484bc869723bc06580230e5e15ac3d980f50946082c197834b157a140417884cd04121a2c1f3840705ea1182105c70d05de0bcc280820b157a29160c0817b00f923be4778572947f15ac3da48ef8196008c2d588ef132e26a43f94a378ad2206a477c0cb135e169c2d588ee93b300941d848bd81ea22f2477c57509e2135c011876b0e62205c408856b03760f3c3da89bf01ea202425188ef081e0da41c189d8945b076c0e5868a916f075445b4a118222045c079805700f927d6141833e878319b41e049b18a5a0f0211fc55105f60be408e811f023616dc11f49938e1a264a493c453151d111622285f891a301cc0c7444380a2045a12fc16104bd0f061488a728197032c1e0856b0f650f063f98a8d0fe611bc221856b0eaa0f042b5855109ae13b43d781bb0f6a249c3d588d111dd0f062b587f308de0f0422147f38ad215ac3d8446f8ad61e8a221c56b0eaa15d42b587ad09ae13b43d781bb052211bc3da873908861f1c3f7c3270edd110e3d587f3088511be0b687ee8197008c065846f0e1a1cbc2b48819040e03d44c9c2f105e6140420cc055157a044c20c80290459260654687d688df2604237847b951a03d42ba8573070e2474205856508f623cc1158114930311bc07a84a30ff715d42e0c4f1070d0206040806488df008c54689968197032c3ec876908de207416185510b82205446782c70c7220d43fd880711df15344c947fb89d2249a2e0c56910321c342a8848f0b82201c47781b30f061a4c32b882b059202ec3abc3270e99170622387fb0b5f105c2bc857b11ed11be065881d01961f6423780cb0b5d166e0b6895888df1da4148880f0e161f943fc8551079e11bc4038981081e19b4539859b0a5e1a4c32b865d10561a7416382c908da06e40d580a90b8111be1e780230e5e03d42b488190aa20fac1ef8757080e1f1422a86930caa195c32e864b10561a7417d846f059210ac239812908e1264e27489928197032c2b9415591e6132c48e40cb936215a440d80cb136227d44d780f502a926fe07a89bf0ae905563b5881702aa13ac0dd83df088611dc20349f580461cc24f3c65f0d2523be2a888ee9363298c06548d38996128a065c573019616b20aac54d0aa2202440b81bb06d213a446940cb936213dc4d889e701ea15d425184cb11e60bcc1e185650d56101c5408155066e01cc55e818f064e032c450c75915a62b3c3ea87c70ee5032e2a880cb0222055c1a08657064e20ac45049e78046154438a871f0c1623be47782c6937f0f7c51e8a8109961aac47949b1804626bc4cb89a981ea0e1c25149978ad21cb24c0c65b0d2518a628086290d1502c610382ed057602c24b8c51b097925be277848f11d2159c10386ab14ad257e0d388de8d570aec355495d91ee105a49dc3631171249e22384428ff7111c1ef85670ff6105a485c00b03c923de1bc83750746004c00a835a91cb124c2b3450185721402460c039007a1022457c03900760bca450c8a1058d22ae2098b02914f113c4e447a182e61e841a040fb87be03ec20448a192de26043a8489f8806226625885988eff141c0d2407b80f6226239dc07b15511a3603d8aae8b6301ec57c44a380f61cea228c07b11c9002e03d800a802701ec009401580f6005221dc07b12e1106603d88a0875301ec460437b80f6227a198c07b12bd01f603d807c83530a044284189816a245a011c1890046207209ac48f06ea159c2bf85810bf1008e2a78023031206a43b48569103215ac3d9841301fa081c49680b1102a2c0c344863d0aa226ca058c4ef06f5008e2b581890f6615a440c81a90ed2081c07e82c30a9a201c2818023088e0fec409892d0d160ae424b85670af215ec2be85f906ea205409a85a913ce160c26b81a7114d008e0c48503101e0cc43e280b10fb2008c05683ac80470624407850306621f1405887d90ad61ecc2b4881903521da407e855100462054164863b0bf61a741d4816707590ea620a8819040e1c2c3f287f90206127c07184a315fe1e0a058c189082a1c2c3f2855102e602c44df433180f606242b587b30ad220640d48769040e24b42a882b70afa2c0456f83310ace1f64247849702e62054345829b0f0607043bf834081630d0405880ad0142195432b865d0c9620ac34e82f905f6237c0cb84510b6216e420c868d0c0610ec0908459075122a60818963093d204e1fd802b07f91d5e15b857d0ace123c24a87570f53110422785f88eaf))) (q (ReplayFast.packedGroup 6 0xf063b08381080a1d941ec882884bf1d5415086f10eb61d744d58b1b01c607b42058407070615841ec87790f720c4c37486e10322197c31e86511062237c19f83c107e2007412f477989ca0da4545838a8c8f1d543b0845508b2115c378875b0ef21e4c323883f0c861a7432a86e314da0d1421982950f111e4e3b087930eaa26ac07184070ac2102c1c18b1b03da0f3c20786f10eb61ee427283690fde0e2c3c4866b086623ba3f7c295068a196433588d68f73130c3c6c97309a11e2641e859e8ef311543b3c767070e102c0718a230d891c8e19287528ca702fc39986530b411b263bc86a08ca71ba432f881f064e1d422e8c3dd01d10f060548722817f0b7c05f83c1142e1744502865b0cda194c3ca85751272135c1488805135e200c1e7854b0a2a0c8c3bd4653940a196c33686571056195441f897f1636212c40281ed100613b424789b109a117460b6843505220fa65378344878302fc03587ab02c2115c22c843502da0a44121c7a50dee0d0c32a865d10de1a742cf80610a5e0edc5354161886a05b42078a9881970a4429986c9068902fe16f8243017e1d140b08a1701961cdc0f9874b135e1d243e38430819711544bc873f0dda0a844dd873507821d2c1f480cb0e910fa6290899f03c2073c3294161817e1d1439f87430dda058205fc0bf070b285c16f41f38a66138400c8a2310da209a065c4590776103c1b484e9025e195c32086690d2e1b844d586bd03e6032a10ac2bf07d104be207812e817f090c16f80bf062606444f386e90b3e0c940d58794817f0b7c1218385042a0c4c0c885d10f1203f416d845b01c60c9422a840b070613ac148878d0f32103c1e78369071619c4334865f017e119c1a245d188aa17443c4c83f0caa252c31545d18322116c071840b09fb26bc1c3421584860b7c18981ad83220854374859f03570a844dd8693128e17442978655035606e441f864b09fa0b6c22d82fb05f2024c37a40cb819606b2170c40f05c118ae19285e3864e1db21c2c85b0b4105d6216883c82c30a4420784eb16460f3c3dc816102ea0e1429785e30cf22aac53b869485ef25fc29986430dc6168a121c2df00d61eac39c892500d6285c192878708ae1e9c3d286f70486064433287890ede1ba417b8b030f5d0bde2908019128e24a43d842438f4e1e9437b82f704861fba170c4e7025e0da41e786690d820e4c2a4838b009a14dc299885084870a444a58af91376254432b80bd054a1b4429b852f0c56189433a824305c1249603587b5064a1e1c47087ee85bf0b7c3ec491183ea2632269c1f507890b7e3b48807081e0b7c4fd880688cb201c3ce82e381760b8c1a042df8e9a2964269428f853e15944b282de8197119c2328345051e085c06544d38ed2134c4034083810611d23f6c1b71126211c4a545e9817620ca16dc03100660b6a1f6c06b0f65009e013837e84e713b413943c192fe14cc1e08644835b0f442f28851071e0e2c10b834508d6168205fc36910620fb448883f1035a06f41ee85b90bd202fa269c7ed0f3909ce247827309a600240cf892494b30c9440e48f1907e21bc47849a983c607443454969876200b41ff48af83820b3a44fc533079e145435240ed85621b7c07683c28dbf015401b80d305ae07240ec896907610f0e069811305ae2bec01c81c915c20d6c1ff40ed818203b4089406b80d626a401d820701ea2abc4968181115a10641ae407781a21a2a01dc039007601d403b88af07860cda1c8c6df113d0776248850880d701ac1c887d2839b0c240ee81cd07620f8c1cf48d1864a0ac456f80d314b20c3416b840307fa00b41f1835f033e0544176833711a201cc02d811680d701ac56d83910fa201ac2ba89a9135e2adc3ea4b038376251a57fc3110ed92bce1a086550cae21bc41588d5058d2b6e4df8a8e956f0da420783cf09ae03d4557838315760e2c17886670aca29f64378a0f080d0e4603589a90aea03d41c88aaf15b62aec55e82f10aca101c22a85a10dd2197c53e4aaf81ea128a035c80f00d61f62554c4cd07fa229e22088a6948f0ac407a837b09462b0c06080cf06b901ae55b881900d625de15880f506f62b0c523406b80d60fac554874d02da0d0432a886f0b42140c22a897684ff197c31e827e95530fac0938aa9103901ae40e87690f3a2bcc3a68aaf013a2be43c1830f00d61f1257cc1b31166252a579c8070f3a05b405d88d312b22c7c3c14aaf8ed21e7455787c50cca0c9c3c14adb81ea128c561835c959f038c5614a9f86121e1213fc27f1337266c1538a9e84ff09fc0b48340956f13044d44aaf856e0dee07a8113022202241bd4a8f81ea2a3a554c8071537232c3a64a8f870e21e23c4c2a30cbe18f432887890681280e22b8a0295031594355891c94fb055c1a04a75912a0d0252fc435125e226c34b48d1828e234419b46bb86be1aea29dc59f0a7614e40324a57886a05b454c4a4992b21f1244dc82b1062226a470c28511c105a60ac81690b99266e2ec86d78dae0b1a3c4c8df10920cfc0dc8788825f0da42f88831037612941f6812f091612344cd43ed86d217c441883ed1221291e06080cf0d1527ee40784350fb205b414889e194ea24ba477c699125d225644a88de91c30cfc32a865710de20ac46a884e8fdb1fb43a6816d017625643e2881d06221e0c469c28513c1) (q (ReplayFast.packedGroup 6 0x47408f83b7081e10d4445847502d604a403285cd07f20dc42db40818456016c0018a8d0fae14cc37e87c9034215d416e84d70faa0f3c352848914d214342898773064e1cf421a80bb122a14ac33f86850d061abc336869903f2152404081608457103c0d0805b000608ac546816d05c610d417b857514ae0c3419184d708ae116413b8190870b0a2c28a885284ef10d40b681f30eea1bcc1ec422b80b6000c0d08a8d00d615d416e84d7045609dc39b874b0e92227c2184277864a09dc3cd422b85ba15d4115831306221d2c3a48ac90e6908ae15080fd04550cce2728515079e264217bc92f0d2a21bc58542778a6615d416e84d70f320f3c35285150bc508ae199819105ee18cc32a884906820cfc04e815704f2045c08880370456038c50886c50c82190c32686e305f2167c11b827685ef0a8441f864b10de26ac170c2fb07de1684049841b0c6d090e42b83f88007201c00187d883e70a2c4f0400380061e74192874d03c305b421a8a6f1409000e00187d8835b02a451040038342000c161875702da1192036c3bd0776168a001c8070342016c3c187d9042603f43f2870b103e0a2c32a8657108620fc437882b135620cc4a480bd015206bc00185b90c2a17bc074806d003207ea0d0c06b0f461eac1f681a10f0e0c3456b8191035a0a2c191876e835b10d40b683430caa21bc4fe83ef048506861f6805b00d61e8c3d581a10ede0b743d781c10a2a0a2c2e3889283430fb402d806b0f561e8c16e87af064e1ce40b68435122a1a04536410f87ce03bc2ba85c10811016e02d810f0227285c407410f835a016c0f0879701a61f4c3b1806b0f5a043c18687bf06461df414281a11016252c0db86550cb220fc30d845b01c6246408941e180b6204408781ad00b61f4c3b1806b0f5a24e440687ad0ec61f4c58781f30efa0784162880a83c31d8c290848f133e069c0e781e1128e005c1ef87bf057e21aa0f9c2a1137506b60878a1700b620043e9876300d606b440581f30f2e1fb44d142df8bda03a20f9c7630f5a2c3c16241ad821e016c3b1806b0f5a06864d781f31019043e407805b80b6285c16f40bf918e0e1c42c840902a62a5202dc05b0eb201ac05f82df04fe1e2c1ef87a3021e027458b863310960b3c3ea81a703661dcc29082e0821f016c3ac806b017e0b7c13f878b07be1e8c4638441089e27242bc810f162e18cc42587d5021a1b5428d81ad05820684170c99f03e61f5a0d6c0ef160e25e2087c8c7088201ac13f878b0f46043c31982a1109e0c443b9410f87be0ffc03587a3107e06b436287d701c62aa40d48407057e118433e8149004a043a16fc05b0fb105d6230840680b705d402d8a16819713041c3405b80d6032c3aa80bf02ea232c13f873300b61d4a065c175017e032c13fc0d30ae61654463420b85660d6a065c0bf119605d41ef806b01961e1c39b816d0416195432e883f10de06b434e879b079e09fc4638813018619ec0d48191051f2c5422d427f87be10ac220844f08e2272c22a828f0999082e5028736835b20fc4788963099d032e03580bf02ea032c15089bb00b6082c0d642738dd2167a02dc3df02da0d0432a8657107e20ac4d5883301c6027420388c707fe107c23080710292043c012805a8417232c18887348353125c0d440cb8dee1e9c46587390f4a09fc365816d0682195c32e882b1336032c3d882910416115c22c8a7309d60f3c297853702be19d42e683ab009a174a105c8e115e61dbc0d381bb0e021eba065c4c1019611541c3885883530af44354175903a1da405f817500d6232c1ef87b30f3a1d3406983fd0f5206a440a820b103213345028655107e21bc507828e84171d340b687b30912292a0d4c3df01a60ff43d48579021a289c36a4175903a1da40ba806b0f660b0c0d4816d0682195c41588cf129106a654d80be82eb02fc1ef810d00d6232c3d982a10e9a05b41a086550cae20fc41589ab0592038c04e8a2e827710d407fc3130e7902fe1c282df017e1f443ac806b0f4604ec07f878b02ea15cc2ba830d09ae1edc0d487d7135e0c8c45041a988aa07d42998a2300320b9437280e30c1e102c1c184c682eb10d42d086e70d3a05862078aaa827702fc07f89ff0f1503fe03582df017e06a40b087d1081e1d643d186fd0f921f3417b83cf0fae04ec3ea84ed091e09cc1c1820b0c8a1b9435e80ff0b4504ee1e784eb081e04bc1b486410cd21a5c37083930d8a2aac1e685a3009a04ec0ba41a98fa2103c3ac87a30dfa1f243e681f3079e1f5c0d487d509da09cc1c1820b0c8a1b94170420b89d6179c336838b041624ea170c48f09da1e8c35e825f83da1e320d4c3cf09d6103c22c812f06d20b84334838b052606a20b0c06b05be02fc3e887590f46103c37e87c90f9a0bdc275849f0fae1a5434b883f10de04bc35e85a30faa07b429684ed10c502fe16f806b017e1d543b0825f02da0b8c3a98a170ec210d40b686f10eb6058422b84590aea135c186819107b30aa420783cf14da1a5435086990c9621bc32f866b05f200642cf8061068613fc14a85b510a2263a1e0c7e3140905860b0876084bf0b7c50b80bf0e6601ac16f86530e461154323846908ce11ac3aa87610ece097c3208645107e20ac41885e70caa207c3a883c107060f64272898887b31d94261848f062614840c8895f0971) (ReplayFast.packedGroup 6 0x2104395859510fe1cb200ec33b00061c8439886eb0226064405181a714560c8c1928277013a1c5c38986550cae05b421a886f13fa181c099805f00ce0072089c33b00060c341a940b38676044a051c33b07d602cc133876b0006075c00b879f0e6210440b987fd0fd20d5c0c8802f0e9e0c843c28a0d0caa196432e883f0c9621bc2fe869d07de280c1c2843301460aa422d82f905f6039411e81608147167c2d0841102e61ff43f4870f151a206c29c853b0b76012c2f780a2870b283432a886f02e6104432e869d0b421fa4387847507a20f2429d8371951a206a1abc33b07d602cc00180170f3e0d4e398830b005e1d3a133c33b07d602cc00187e70e6100c60188a308433287443083ee83d70f9c07b840683af02cc40e412186121f1206ac0d50d1d02ce0f58219016604840eb81a104cd0bde1eb86630c2906861918a8d0efa0684406427182ca02bc3f842678ec602bc0b28b0f1369075e0598219064a1d1a090c80f016708640f581d7010700bc19286ed0e7e1d0c218830d032205cc20883410caa197441f864b10de1a741f7859f140609c439c82a908b60f1407282f905f6099c0cc823d0242180430186050b6e177c33c80b3010509c61a086590c3617f4218832504e22a340d0874a84e310c41928733050a013c51941d784320a940f5414d85620b5c0eb81c90b1e18a407b83e7125a026c138814c854b0c943a6802f886a02bc0b98411140a020c32e869d02e600ba041c6590cba17f434e8083021100be20884751406195432b865910de20c42fe8411005e0fe41d38353003908660f580170f2e086415282b582e60bdc39b86c905690bde3a9862b051622c4171ca8d0f350ad621a8173082224ba10cc1eb002e1e5c0b982190e6e06d42fe86590681086631582851296195432c886f0c36167c296804f04461d0410c84d709c61e640f688630f350a9600b879c84ef0c8c19f82850e2d07ae00180170e321ca40f5843504570c9438941eb80061ca420781ea842324e439641eb802e000c3948719064a0c8c389871702da07ca089c0030e5d005e00b81130fb506e60b38a5e832b148c4e4413b8a5e19d2089c003002e1f4c0f5871f0fa2104405a8277022610cc216813b0f6e2434319863b10de08aa09dc13b0227104405a86fd0f921f3444d85f50d2e1b8410886890c7a26cc15288d50b3e11640ca85370eb206e40894277802e1f620f5c01703d61f42047c12109fe023a0f5c7d300061c7c05a81eb0c761a74319886f0d0e0844219841113d608ae2fd86fd0f92168400e84671429084620889eb0dfa1f243e685a10b3e116429b852f076e11d40b883f6832b00644c0401d8b3e08ac2d04017802e0074404411380922a1a00bc01d00061cc400b881082232a3438a401d803a20040018727022606540c8811104221d12088c8010e4e05cc1a0865510de006419381110ef5065618883130ef62b543a288b5038206cc40182dd0ec104464028a8d0cca1d8200ec113000600743948195064e04420cac0b50efa0a2c0c4819106261d1c4e688b511a607040ca8762831324342e58659103d04464e683410caa195c437882b03d6069c00c880d151a1d8c0d981bb0efa1c04405401d8312000c00bc173082202d41a087bb0caa195c32c855705420a94153886f105620c42fe85a1120607ac0888017122e116400e88dc8457116441e41898312000c19383110e261c74108cab90b35062608980030e2e062438983130e3a199438a828b11622a34396418982da10d420781f28227044c40e416b840e052a089c0030e5e203c4038113086a203c0b989c112cd0526189874c8227000c397880f100e104405a889b0cae2832088c35706a61f744818720802f00c438281890dd5000e0018113002e016c09b8148821f0cfc1a089f5010a05640b5401780061f4c035805b02921fec546880d09be043c3cb80170646202c1c2877c806f006445886e9052a0a0c32f863d0ca20d041648139006d043e001806b0f5a1f4c40082c300b605241088747149a0b8c071815702222af408780e084232a3440687ad064e1df4564819585ba202a00bc4f303b20e043e08195002e082e15a80c105ad068614588b0832b13cc108418f892225c20a4c003101d00de05d8178800700dc001810b942e1f62052c3e11509020627784ba8007000c02d81370fb200de0408037142d020640e80378006016c09b800300b6029406983df11960ffc1fe8441006e05244bc818f05662bdc20388c106b6042c0eb8081045a0e1c2658234831f1b7c1e14149829211820bac2d703b2154201bc0d3022e044401b80550dbe03bc10540a58f3a000c02d80a5026f1fec1ef885910f20b740a984610732110452040a587da000c07e88cb0fca1c2c3a6816d140a175c32a8657107e20ac4d580e307be25244198195013a029405b83fd0b6611042f580e9026e05d20b5c5db0b9a2a8436b41618242023e30286788007000c50b80031039020608b8aa3011e063a001c1a101021f4402d8003151a20143fd81610f2a0c94191874515aa2c720b0c5330fa205843a28a050caa20fc43789ab0b46038c22a840a82c31f441938ad511610206001805b034208ac3e687c90dfa0204546878b0fae0c3419189ff0a661edc3b982a900321ba437086e70ca220c434e82f905f608e411d823d0236))))) (q (q (q (ReplayFast.packedGroup 6 0xdc01987b30f8a1c2c3f287f90552031405e86550cae20fc325886f0c0e0f1422d82f905f6018400c859f0332024c27f811f03f6184430988910b6618240b4824100c610e405c8132817b0314019825310420cfc1a080bd1385031601980370f6602a43e28291067e1954437859f02720aa432582fb023e20fc22d8093078a03141294139806606ac3ce40c5818a0c8c3c140c583e20aa43fc87e50e160682054c0a90cae20ac01b80330f6617a40198253061a1e72054c0a9067e0d0434980bd82b20a0c05d803700661ecc38587f90542293441981690c6618f42f68613107e174458d886f003207ec0cd85588153094c19f828b061500de01b830f018a195432b864b10de20ac09c8085815200cc3e2870b0fca0a8c42488df0b420be417d80bd032e021209cc25300661d34192879c825713bc18440c5818a0c3c01b801d08c600cc19f8295050604aa096c06d0de604b2095c3410f8a1c2c3fc812a818b00dc019833f05160312096c13d0b4104ae0bc813d05461684060c98b027102160a08706806f0a9c01982b5006e195432b886f10561f1400c80c110fa1e7201bc253056a0cfc145834102b202140e6801d08c600cc3e2870b0fca1fe43c183230f3a0a8c05d803705922064319863b040e192c43782fb0b3e04b408f812b0a5a15042a1883d029617741b78814839b0ad401987c50ed20a4419f8657105621f443a82a7006603043ce413d86820cfc042813c8157077c0e6401f8156007a168c56d066d073616881cc831b136c0c643ab80462c5a097c4e9025d007e1b6801e874f0ae42c143958ada20921c2c4df0d490d661ac8a1a86f7001420c437189b229a21abc0230c7d0d4e01186da866f137448843218ad21c92040c48f0101009e1da8026861f0ad40a4c25300660522184c48f116d0ad612982b500660c22185c30d15fd0c2618683110f3a1e0c05d816b903e0a2c32a865710de20ac16782c90382223440a801902d50b7e4e18782856b094c019830d06221e0c01987690f3a02ec57c42a780661cba054c0a9054e0b22129c033103905fe0b280af020505ae40c852d02d505be0b7875e818b03143ce41618b4a296a019c17f05ba00cc531801c806700cc0b0819102fe094c3cf890d055f18cc437827180320dc2129c17f003a118c38787fd0f3e00dc1b841618066058440b408f82ba023a0dec2a1136505860bf870f0fd21ff43cf8a8d103621a43c2830f0e9e055c374801882af197c31e810e806700cc40b817f06e214cc00c84d90dd21b9432f866d125605543c283210e9d00ce0bf8157032200cc1b8817e8067205c00c86e50c1e1b84299817f003a122441c82af0066006439886e50c1e24f41dc866d0a6613640aa86e90c92197c3c2832108f61d3c45883410f6a0a0c0ac845b05be05a20abc309151a206c40b85330f0a137c0b04001809e104c27580010f3206f43d7400189d6000412a89bc80032c4402780fd07d625ac39b844d062600040ab883b036e18aa0dec2910379068632a886f0b3e14bc32b84eb034216f428b882e8423084438d421986261cda0bfc01d14c605fa09ec13d02f105fe10c876b02fe29c410c876b02fe1e7c12a87b505220fac19f86590c3619ac129881709da123c1c0841309d6013c35c8383034e2bbc1c7425385220cfc32c861b0caa21bc325883f0fd21c3c2738a1304e2094c0c882a9143a0f1422d82fb0b4207c4072870684a709c41294255852209520deca910bfa186c4e8417f8ed6086439881bd003a05fc50c42a5933e244c268417f8d26196430d865710560a440dd8957059e00fc04e80bb022e05fc3a741bd803a1ff43f4870f0ed60864260879f135e205c275803b0f6a0a940c882a905220cfc32a86570cb620fc325886f0be219b44e783c511fa116c17c82fb0b3e16840f889f10836024c0de85130a2a0e520dec91b0a9606f41e983cb0a610a963f6808284ef0be4135c19903f5099e027822084bf24e43da425386161d3a059c4e1016500de151803684331dac43a881a841b21d4396401f80c6070c022801f13ad054615882ed05e2054404a858f061a0c9419b80df04d60786010822c814724b405141d78cee18a20c6c369091219342f8818d05f1068630f86550cb6192c437866d05f616842a5811f02820f4c1e5883c831b247c12984a482c3055428a820d0d81055614585468227137c40c40d5935e206a060c01d019e00ee158833b0aea00ec53180c11035033e4bb8818818323cc1bd81550412033c060835e818b1e0c190874c816706dc28a86268147163c3b44083861a2a7a00ec01d06760fac00b87971022020c3b181a1101d020e00e833b00061ca41f580170f2e020c3be828510220c943a389cd136d023e0b785da81070c8c4084067907e21bc12f83c4803b0cec1f58017003a1e7419d800307d6005c00e87190f3e0ad400e833b07d6005c00187e70e3100be0498030803b007401782a5103900be059801d8146069c0898191003a0cec00180d5010600bc3f487fd0ed6019c3da82a9043228341c28655085a20fc325886f08b60be417d859f01ca023a033c74f018a28ac04e8067141a22b432c80e30bfa245a06ac731064a0784389401d8fce0072033c0d50e9d0076089819101460cec00183eb0e62007438d82a906460c9438b8713031a0a140db816d15fa) (ReplayFast.packedGroup 6 0xb41ad4085806601be00088068067021416e80850066016c0378139067602e4011800314c6035209cc05b00de00cc04280b900460cec0018a6300de00cc3b5813904bd04fe1fd84ab0acd04f62ae857f0b0223dc1fd413989822a3a05cc0b9135e1e6a05cc753098224e45478786810b00cc19d805b00de021401180030172298c40b40b980b601bc019808500460cec00180b9151a298c40d80230676000c09c83eb019a112426a41398a661c3c3f487fd0e9e055c35b86e9127a168c076c38310ed02e602d806f00660214011833b000604b405c80ed14c61daa076c1bb128e1f1414882c509ce0a443da831101da1dba05cc0230676000c2b985a5017104b626084f68227034422140858f3e0cec042811194c6000a042c5690ad61e6c4df8786806701bc088802300660cec042411180b602ce000879480df016c398806f0e2a1c640118033011e1c9a037c7190e6201bc43a89af0e5901be39582130c1601bc4a3871d01660c4c38940bd8d961b0431e8a8281671ca4273829102da0d1c06783110e2d01be2d2856f00de13b4106406f84261cac30589470e3a0c44059871680d7139c0db85151296211c253405b80020cec035806f00b6201c38687b301a615ac001881d088e21541fe856515c60b5c191876913521e0c40a80b3850a139c076405b80de01ac19d80b300b602f409c8002817b034c53187110ed62b8c16e83fd0156045c23e8572815701541d8405b80de02cc035833b042602ac02d827f147d02ae0698a630e221ed449c881b135e15cc40b84eb02221e1405e80aa82230a44076c94b019f14540db86570cb2196c2f8861b0cda129c11183890a9502f62b283fd07fe0ec423e80bc815702ac16b40bd804a045a059c00100de01ac19d87ab0ad602160018a63101101be03580010e4e1cbc059873100de1cb414889af0aea298c39584d70e520f3c192871302da0212037c4c1042101ae000806f017a01ac40380ed0ed101ae05e806f00020cec03580ed0ed6298c468406b8ec220245468a63100a15a403540bd80de0004393872f01671c54398808f94c604da037c2b105860004037808f100e207406982df05ae033c142833b0ad2000c2238855135202cc40a408f80de084c000833b011e02f453188d1148e201205ec00100de023c40480b9937e206a047c2b115be084c19d84c10ad2000c5318809096a13da037c0010e4e1cbc3988a630e5201bc396829101b215d44d7871309ae1cac0b683cf010b0c8c38b851514a101be53187290522036458e8712808b0f7c4b4403b85520be411d82390caa196441f80bd0c2218542d9806f0172018c0e183730082172201bc0f50e61000600080230066011401b87c50e161fe448689c103120a8c319816502ba192c43782f905f601842cf85a10836023c29785fe800300ec3ce80330ad21e6c546803b0f3a00cc01b811100761d4c3ce80330ad21e6c2b58085000200da088c34b0f2d01160228085007604440118218822301140a4402f827e00ba022c045006e02bc01d80850226008c01981110caa195c437882b10620b2441985570f6605ac00c8783103204ac455881482271e74019856905c50446022803b0222008c2b482e30f39044601b8165068e00cc042828b01d30c443c14045807600dc02286590bfa03a401b81b50ed103a60198023036a1d4a022c03700760594022803300462c441a3404590ce1da201dc085025a04f40888045098204b409e87b30ad600742318037007603a43e282a91256195441f864b10de287417d80610b42047c17b80bc808b04b409e8085022200dc096813d0f66104c01b80af02ca206429987f90e16056414a828300321ba437285d50c92183c0bf810901ce03942ed88190fca1c2c089804503ee0e520acc03702ca21ca09ec03b006604e62b587f50fe504b601b812d010a00ec3b483250e9a05941918783051603f41f5833b068a19544378139040e0544186814c8273006440c412d8076021401b80330a9e15a45318325139a04b454687630e66104c1e789b9086a21ea096c9cd101a1d2c1918411086a07cc3c0403b810a00ec096801d0ad61eb456b80370a9e0a444dc89f70d1104b601d803704260b0c042812d0ad61fcc3d9800194c213b4000412d810a00cc088896b006d0446192874c81d30c3404240a9801600541b0408584a6008c3cf8085147e094a042c81d00761fdc51b82528077095401bc0370a9e008c2b4856b022200ec042879d0f0e1e6c05480f514c626bc25187970f320e0c20783cf0f8e1de43b68435064e1cda042c03b006e15ac04287f30f66298c54687ad0eaa0a440748ad6810b044401b8569019e0444099803b822200dc2b58569004600ec3ce80850f6500ee01b80230f3e00dc2b587b5022200dc2b4803a822300dc4cb872f022200dc01187190e5e1cc4531812d0e5104ce53180f50946291c1c3412d852208ac074c43502da0fa2054c0230f3a0b8c3a94085819e00ee19d803b142d00de12980a901d200dc32a86570c9621bc41580330e9a0c94042879c806f03a40548037003a118c129803301831d3440f8327067e0d043bb87710de61dbc14a8283055205e4060812c81d302a40a440c58552116c03080bd13e218542df82fb012603a2036c83f0c9621bc16d806d02d2184c00c80bd855209dc1e240a98152)) (q (ReplayFast.packedGroup 6 0x5440a6402f802e009c386802f0002201c28184470a4a04ac2d782d311c900be00b8027064a1d341918783061a1f143868815005e111c1ef8ab502560fec1d283630326005c01383250e9a0c343e280331256196c33686570be21954437864b06461e0c3fc870b0fca0cec272851505160064035854b094e20643b483d30386153411f80830f6500be019892b0cb217f432b88310caa21bc3258017102a05943fc870b0fca201c2098369015e25ac0bf810907ea012c2ab854f07ba0be417d818d13e200ec11c802e819f203c1e787a0810b00cc00b802702721d3419387830382225440f4017804e005c0478084816706a40ae4085804e02cc00b8027010a058452d81d90002200406788050b26267a067c32507821d12042c017006605ac00088030e0a1f744008173082a021427283cf0a66006437386e50d3a19b424f8a29140e152200bc027006603f400b80cf00021d8407680d902b1033e00b8027006603f406780ed02b204f4090838681db16945308447082e16bc44c40d989fa04f2067c033004e005c531800110020a4427583cf025205cc52783830a660e0440240178066009c0678a63067603643a98023002e1d943b1841502e61d6c378875d079e03b439988c90626027452440ed804605cc05680c502ae1e843dd81c50d421ba422b86d1104604ec2cf40d9819e00cc0138a6300021d8406c87330ec610540b98b0d079e24ac3d086590cba1154335869d10b224bc1c1842b02020e2a067c033004e05ac08787c5019e05b4148804f01da232404e87eb0f2e05a440540cf89d605b402780d9139a03f414883450cb217f430d80cf082a04a45198383152d033e14889cd068a202c06789a2821f0c340b6831301db273414883450cba1a740878415025203b424f410f821e1e5a0b6c4eb009e000414888030e0a1f74400885d02e610541e789330cb620ec5918a4f06ce1274336845908ae236c41e416b94c6009a0b4c1bb09d2278c0dd88de82bb21ac15f835c82b326bc0aac387152d05262d28447105a15bc28f851b09520e4442f868c826b0a2c0e088b481670cec059802314c6005a087cb0d0522013c4e68347107619640dd86c70bfa202c0568ac6804f009c40e40d581b60324345406d87be0354036857f0da903561ef841701aa04d2013c02705ba1dac0138033052221d419f810f103504f61ef88c1113904e60b280ad12b104d609e83df11ce1b544ae40678ad6019a090c291067e043e32c865b0c3619b4148848f09da013c27586b90442069c0f682a480ef008c00b4027804e0cec50b402782421dac013881700ee00cc08781c503621dac38787e90ffa2a34138881b0dd2197c31e88b102de28043e7410f8066043c3e282af11bd043e38880c50e9e0f7c294810e8243009c40b803300ee013c090881102e604d2074c0e907f904d640b84e903760a4441d412189d206ec01983df05221ae445a86190e9e20ac2f884490b8504061b18416818b059405688b30681009e03b803301fa1e7c01380fb070e1fdc01980770f3e009c3da833b147e205c50b84e900660f7c549874f052205941a28655019e1e14090808390de20fc147402787be205c19d82b1142e15d42b98a9309ae1d3c0b281010ed605d454685c101b6032440d88590d1e14cc22a8477039207fc20b802706fe168c1d986e90dca197c336834302aa09e43c28083018a0972080c57509ae205c109804f09ee0a440b282b10e2220ec43381a7036e196451585fd0106027406d80c902022b3c1cf412b90262b42094c291135a24c442e410f8892220c074c3fb1026031c1ad40c583460e9a060c3df15b10216546880480ef0004404406d887a111202dc0c300ed00ce019872f00b61e74011833b000602140608139088e03a424981350ed201b43e2810f05461ecc062812b10320c9c00c874d0dd2197c31e865106820bec0948832818b00cc02d80850f3a030409c81350ed21cbc011833b0006111c074849300da043c3d987c50f0620841458655116220fc325886f018901b601981350ed20304397808500b61e74011833b000604e422380e9092601b40d38311057a1e0c14581590f66210c0f68247034a091429e88b1103213bc578413580661cbc042805b0f3a008c19d8003018204e422380e9032601b438587e503661e0c18883270f8a1d3415186930caa192c43782f905f601842cf84ff048204742ec8624821f01b40d3833b03fe0e9a074c14910aa1a2a060c06d00661cbc02d879d004602143fc870b0fca205446781c10ed21e0c09c83270e9a0c443e281590f66055c3748019018220fc32580c4818318cc32a810e80db016c019879d02ba084c09a87b30272008c19d872f0006118c07487c511be29d431985cb10de1964030806d018103a609c805b00661e7409a87b31292172c32c881f01d1057609a803300b61da43d9879d0e5e0a4427586930caa195c32c883f1056186c4d582cf04d2088a09ac1350066057209ac03300b61e743b4816b00661cbc042805b0f3a008c19d80030272111c09a816882930de40a4416b928e1f120b4c033102a00cc3b484e900b61e74042802306761cbc0018139088e0fac4f386930a061ab432b882b0b850576397808502b328f407a8387040e264a0a4c0d1080504e6019881c826b0adc1ef8a3d082e035609a83868173) (q (ReplayFast.packedGroup 6 0x3a4018809d0faa0b2431982110c4607da037c73d0e3e059c05682a3059218ec2fd869d07be01bc38f42118f4604de1ef83aa82530c443b981e70fb201dc01887d5025204dc3ac420f8d3a250a106c1c50406240445141c98566072416b420980ea159a0f3c1e7101d081e05c8ae6818300bc06042058b2a0d420fbc15103ed08061e2845b03f6039420e41f78572159a0f9c19706a104ae144812a83d30c1c3e241e7802e1bba0f1c5750b8221e20e8c3df0acd073e41b84a6800b001425a4095800a025205cc00501710216002808481d3001407441cd800a1aea0e2c0051489070e0028a1080f7001403d41b5800a0e7a0d8c0050e7506ae00285b08353001451d4169800a05a20d1c0050da50686002835a833700141ce4199800a0e5a0cbc0050875065600283a880fb001403e418d9502062607a8abc830702b452e413986021f12087c289021d04160828138816702cc09c406780ce04e20c0caf1027105fe49b81388103020409c4179870204e20bacac3027105ce2668138816302c409c4171830204e20b7ca8d0271056e0ad813882db22e409c416b935e04e20b4c45102710596260889682c3267c09c415d89821ad20acc2050271055e100813882ab082409c4151892e04e20a6c2070271052e2768138829313bc09c414389e204e20a0c4c1041d04f6260853e8277125409c4075891e04e201ec4c109e900e626084f8801f21fc09c400d8a660e12002c00f000a003409d870d00ea00f401c8941066104ee00b867c8093287402488fd10a226b209cc0170fae103440c413580821712099c435128902a62d380a88253118c0118003024f1454273812713a61ab431081b314ce1c7a093c7db05121c7c0d989ed0aaa1c7c0d982cb013a025c05a88c70fa10416247890481ff008c473800281df06cc14482cd0c5a096a062c3e701de1022060c2fb05f2046c08e89a081432af45604093824e1dca047c3a3002a002c009835b06be0fea022c2c7059e0a8c05680ff0f6d00c62ba8031088e16942d785990a3e146c258859711c62722018c57509da13cc022808f00621d62047c0a102a901161c3813c80631f4c050871f082a0f7c027803105b215ac0628a970f6e0e0c47a86710cd6175434c80450e7a0c4c50b4045921e059c04e8a89128500c61ef87a300621f5443f848f09da04f409485ad0ace1aac40983790b2212da018c7a301421c7c02787d3082a0f7c37f849b01820e0c47a86710cd219ac31e85d50c4217c434c80310f1615cc0228a170aea023c06d830d0b2a132455d83a715a100c638f804f09d610543e681bb155a024c2e18281052610ac0188105012e1f6a095c1b3043504a6050812910fe0e1c09e8a96825316b42c385ae818b118c16c80fd152e0f7c1c180c4820f012c0b88106824f14740ca40bf89c6099a050c121014101165158045024e1bfc52989af03a2078c33e83e3017d049e1ef88810fb504863ed8133024211bc001412194c61f6a087c1b3054207d44bd82c682070bec0a085a081db0a8c42640dd8ab615742bc8a0b114e147c200808f097903663b98a0913b9033e2d28076818b020c33389ac812f02d405687d108a61cf2047c7d90fb6033c3ea808f0eb20b543c58029013a069c06c871f059e18ec31c85fb0b9e031439e80dd121e025c3e98149088e16ba06cc2d50f16008c08840cf811e0b543c580230052126c0f381e9019e04443ed40cf81ba0c9c3ed408f8fb6023c3ec40cd85f209942cf40c58052069c06680c70e3e19f449f81cf141102a62d280028143000c011878a813f005c3c185a70ee502660a189aa812b060c5228002812706ec11140858ac60aec474839c80df105445440318bca00c2036c1c11235010e1d18013015100ee3f2870b0ff217e41d2888480670d64252402f855a2332013c661097100760df82ce802f00cc00b801d0f3a008c38587e5004e0cec01d87c5054600bc4078173082a283432a86590c9621bc2fe82fb05f20fbc2cf85a1158a13fc1328457008601b43c186f5064e065c062874c80db093411d8329024e0cd2021c0a10126040a017c02f07be009c0198017003a1e7401180fd088e149440980430f060c9c3a680dd1256025453e86548087005c0138043005e111c2d78525013a00ec3e283df003a1e74011828b103e2be445886550ed22064041896f0f65010e00b801d0f3a00ec3e28085102900ee00b8033004e0c4c3a68165003a1e74056803b101e105450686590bfa0424025865d0d3a10bc32a886f00461c2c3f280cf104611643c4403b807600cc00b8027062600bc1ef801d01fa111c292881301ba0afc036403b802e00743ce8033004e0c4c3a683110f0604d440a402f802e01ba00ec033002e00bc407841502e6009c3fc870b0fca0cec1868323064a1f143c1874d01b2007450286550cb220fc43785fd00761da404c87b30ad60f142cf81ed0a5a052c1e088188077281432a864b10de03ac32c85fd107e197420a8173009e0a1455880430fbe23ec04f899d007503ae08d845911aa0bea01dc03101d608e42f582f9055a16ca00ec017004e0c943a6830d005e00cc07e833b100e007401d896b0ed1036600b8027064a1d341918783005e203c40a8a050cb619b41994099829a027406d80c902061a2c07188ac80d70264203403b8ad215ac40c87b3040e) (ReplayFast.packedGroup 6 0x1b3c01481e08173053403d832f016303e4179403b8ed2045437d82a5029a004c40a8147016200ec158817f14560c6419680db019206d41ef8151034a07dc283824a80771bec3c180130e5e20740a6879d00760bcc071817f0abe0a943e282a30172166418f834d021608b43a68167007e18d205cc2a5011502c63b48115002620540a386fb0f060a940a6872f0162230c0bf86770aca0aec28080b900521004045c7c5102a207421583eb01160844239863b02ce083a058c769022a004c40a81470df61e0c0a680a300770a943e2819700fe20543ce802305462074045803b0c65022e076879c8077192c43782f905f60334081859f0b4208dc11e81190a5a115420d8691007615e409d85088027053405881490026065c516808a828f04543b486fb0f060a943e28147133105c618c881c828f201c15181c1026a1aa403641418a1e076a08ac76900ae030203ec11f0236076a039c01700ae03d445681b10cfa06543c58055004604540a0837b028e080c039807c828303d448381710aca05020d8c92d029a0f9c0a0419580ae04843ec411185462b9202bc0f51146015c0e2811481e304ac2b9405781e2089402b819705e503c60788111032a0452078c1b104060a9c07841b1854e06c40f940f181e20bac476807c82230444106419580ae065c1148194854f0d24483822984520a9c116820d05d20452015c02b03510a9e03d817b154a08a6153822903610a9e106818c83e708b4106805703e50a5e108885482230a5c0e240ff81fe0442152c14d1601086e01189528357065c4ba81aa83cf08442cc417d82fa086c0f3429584321662149c0170fa20c644044291879e0a3e4f28672851701ec1a842718c9601da0efc11d023e0a120bcc17d030e01f20b2c0170fa10226044807c822303cc12a401581a625a408b89d9129d003e056827c80170ac42b34001801e005400b800103b213cc00181108003005c14589a7001e0a2c0ef8015002e00040d382710ab60a3c1488121141213ac38f804f0826002c0a58179096e0e0c1b1838f14ca19c2005c015002e003c145829109d6077c504857d0322069c00581650f450a4618c828a851f0a2c00b82710e11053e07b8aed0136053c12a428b802a005c145888f0ae50a2e1388015019f033c2b94015802a030600b87d880ef01dc060428580ee20ba019c077006509de03b8a7884e701dc565426980ee0fda0afc07702bd076e03b8884837301dc304419f80ee177a0ccc0770bb5057603b85cc826b2c4c403409185e20bbc1968134802b024410982710632003c0d3857b0af215f418f831d04d20e943e288070f061e743a682a301760b3431986390c960bec08e80148283032c48e4135833e0502048c769063223ac18e831f074a09c400781a70af615e42be81db0396066404887c5100e1e0c3ce874d054602ec16686330c72192c00ac0770e161f9417d82f9005e046c08f8239047a00ec417805f06d604d2009c14d1259002e15481f5110d00062bc857b001e12cc28f801300160054138869f000219f40ae89d50aee26a20aec00f0af615e428f800b002a14842c282c303ca296c55940cf8b4e033a007c00f0b1215ca007c8eb0ab615ec55984bd06c60e94007827102ba1da4403857d0f8a01dc00b87d90e161f94151831f063a1d343c180bb03660b3431986390c960bec17c802f023e047411e882f00c6011c2e2415d801e008c2be87c504e215ec0ae80dd100e2acc47587e50e1604141d28533063e1d3418e80bb0f0609cc03b82a30c7a194416682fb05f200bc0df811f023a1e3a0b0c413017606e20aec0170af615e42ad815c801f005c2bd85790ab6003c088831902bb1f644e484f311fd04464478a5b0f39003e00b800f04ee0c642be87c5002e15ec2bc87d913921d643d1851f144a0582007c01705020c643ec81110b12003a088c569002e09c42bd85790ab628ac2c68319064a057425e811113920ddc06f4281802e09de44785730f3909c62bd85790ab623dc1408271089e16ba138c5790af623dc14282770026005400b867d04e20c644e542858af615e42ae80290016113c2004283802e272213bc5790af623dc2ad8277096e162c2d742818b1a12f213bc4f3050109c62bc857b11ee0b0c1388277050315e43d485ae84ef0b0c2798277029509fe2858a2884fb0a240d989ed0e0509de3e585790af623dc01c82718af615e42ad84b70976147c2908269802a242a133c42305e9099629a827d0a91097e0be807c84170764105407780ee1ff212ec3df148101de03b8791002e0c643e6425b8ad6020a097c077025d041e20a810680db145403640958ad61682039c0730129062e231818a84ab118c23041e78906079a129c48103cd091e23f81e6848b12140f34187830e079a0bec17d03cd090622e81e6847f10fc0f34185830a079a115c47903cd086e22f81e68433112c0f34211888e079a095c5ab03cd04a62d281e6821716a40f340778ff21ff45318076800715dc2b885a5000503a653181e681bb169c52d407780ee15cc3fc40778b4e000a037c61d0255000e00b810b0fb2008c001807701d215f43e2806f01ba1f5407681270c721d6441a8af502dd03762bd857911ee0372037c1e70046000c03b80e90afa1f14574806e81d3079c3ec8023000601dc09487c5054601bc22983df1192)))) (q (q (ReplayFast.packedGroup 6 0x4e0c3802307d6004c0bd822d03da20e4358821d10622452009c68f002607f40e281c302220382026c76b0fd21c3c0458005002a020c076812f0d6201c43da8321009901c60458005002a020c076870f0fd21dac097866909ce0da420783cf07160e0c00b87db01ea01c2026c12f0cd2139c2078369079e0e4c026838b0dc21a5c32080a10a6e214404cc023013222fc24f40a1825e19a4273840f06d20f3c1c986c10c8229cc10b8b1a8117005c045408d84da08ba045c0f10fb5020e00b80fd023203c40b980378a2a0f3c3e3800d0119005600a87cb002a00141f580170242033c3c54015802e1f6c40b80f1002e1f6c0b580cb01fa0b74038876b01c600dc3da81f5002a03b4511821a802b07d42998173051229cc35f883f05ca04e2002c01701fa03fc04180ed02320c6400a8005102d005624d80fd002e046400a8572810702a407f80a10426005c3ed80f10116126c07c802301fa03cc3e283df080e00dc3da884b010618ca079c0a90142005c3ed80f1079e022c27488bd0f6a03cc08140a9815215ca079c12b02b1022e07f808b0f9603fc050808b01e2205c0b580cb07be216443c80c5123a03cc0868255084a1a3c3da803b0329022e00b808b0fb502a601180a8825727e44b640ff802e03fa050c017014203fe56985728143005c0bb80a10fb61d643fd80e903c603fc0da40a18f961dac2b9812b05ba078c0da80f3014105de00b80fd01da05cc08c80f106321dac04682dd102e14540bb401587be0d3c00a41b58ff621620d8cabf033d06ae088819e80a30a240d98050833f067c3a641a58216079a0cfc5730e9e169c0cf40718812102c1f2807104a906863fd80fa833f005c39e4109882a17dc08440a787ba029c1f94197928628d4558417382e6005c4f44195944a1f1203fc24d00fd036612680d8831709345044013838e004a0c3c2990025060e12681e482ff148c009417b83a6004a0bcc315002501e603c817b038501be18e817900de004a0bcc31d109e004a0bbc4d9052105ce191801282bb1cbc00b87cb0e3d056628a890882a30f3c0cf806503b6183424f8aa702ed0536074872e828f205c279876a828b152c1308544827b005c3ea413b847e08642fc41278442087c5394069836e13a414483cf00d104960ea80128233048438f411585520be2088c31b002503b6076857282070c0c00940f980e2028612a8399083e0972038c07102f6054c05040ed802e223a06fca290d7e0f7c31140db8a2a035618880128193068425d40b9863a004a058c1e70af215ec14140a38a2214640dc409f88ae1672046c81d02de1daa044c28d11b101fe03f831f0fa101fe009831f064a1e2c18987b700fe1f643c58089011700c43ea40898546271c0938759010b050c001407f8fb2249c01883630faa13940e08515039e03b2034c51504f624fa02ec1590459016600587b280a70aa417d88bb012900f6309815c8077124c15e856680530004104401f8572239200ec15304a9004e00985730f05004e04f87848023018c02f82a900ed002e06081710ed20454005803b0182004440e831d0406007c40e813d100e1e7439787830026007418f8783003e201c3ce81ff0e5e1d3405683070f8a00a4088856107c60f8440a868b145a2acc43840298f061e743a6872f015a07fc10187c50492044440a8001003e201c3ce802303fe080c014834f007a014c2cc81dd0f51014e0008ab3010a159c17784ad028a022411a403d800214cc26b822701960f3c0eb8379031e1ea42cc850b095228e42b3845500b100a6000874d0e5e007c40385330f3a008c0f6820506a2164c01484d7044e10540eb8379097a121c2b184c505de1adc07185d5030500a60148a2d0576159c17784af15b900a625f837903ad004e101810b042200a40bc831f060e0b9c0cb874d0f8a02b40888013102a00042cc8ab307c2159c25484ad0469007e40e801f03d100b639781610759007e00f872e8053042c010825f06a1007e4f9879c8023002c06080110f3a007c403811500520bb4397832b13e61f12014c011003e1e7408a8135100e1da4060803b0016158c2af856505760adc15c85010466081c26b802d032e0bcc014803d145a12f440e8ab3063e164c1a88145031604941208428805b140414f806900a620540d3805c8053207417980cb0aca08140a280290842095420240298456032c202401f80221da4060803b00160454397881d003a0bcc00f81ab05760ae428080f9040e00a410284530316084200fc72f003a1e7403f83eb0e5e1c2c3f2808b102a2c0417687c50a020a6c029802d0f0600a400f847281170bb4034c2bb0a0228b40294021830e042c1a8401f815a0a8c24481c109b60b3400f82710c6500763ce881d00321ba431e865105fe0cac3e2819700fe207438587e5075a0a8c056801d00ed004e108808d0489004605182b10ed200ec08a822d00220b5c0098069004224b406f401181821da401d800b022a0024008822f05622c04461832d062a0c5c01e898704960b5c04583df01bd022e24c877f0acd00ee0058769018201ec19780b100f600ec2b282e90196102201dc32f1309004e06a8a2a801703043b481150e5e1bec3c18013007620541cd814707be002c3d4852707660fea005c0b9054a05342bc850502e6002c280808b005200b457340298a02) (q (ReplayFast.packedGroup 6 0x21401e80b9000a011402e8731015a02aa042c069050200f400280b70142021438a40b7808a0a8405682c9013304dc31940898f66001438d40338132003401e817301da011405d805d07d600cc04b81bb01121f144b0863b0d0e2452044c3eb007a0224006817301da011405d805d086a025c01981bb01b62292050c0410e61026604b805d07d600cc006803d02e608c40764089807a00143984003802e1f840014045802e0112034c00d02e501960bc828080c302e43b5405d802e003400180b901e2207202dc0c701d100ae52a802b082d0156210801d803a1012019c0170066025c01a88090e622714022c00d0356000a019c01700062694019816f007900d600b8045000500ce017809709b6122400b8003006600340b9828100460da41e78533070a0cf4289850d006a0d5406c8055086a245433f86830d5e1a640fc83d500ca11b202ac00d0355011600680b8807b005c001800d0fc100ce207802f81fe201a012c9610dba1aca009c3c500c20282006c013002e000c078800d0026005c00180250502001401783190e6100be0348096804b025c00684e7036e14541e780bd01d500360098017000603c40128015002605bc00680970a2a037a006c0250526009400a8013079e05bc04b85150019009601280130502025c017876b079e0dc40b7402f802e000c3e58012804b005c00180f10027005c001881d0632005c0018013103a00cc0798211021600bc109870b0fca025c28a828101aa033c0c2829704a60c1c22a87c5016e00f43d980250a021a2c0aa88f2807b025c01e884a8067005c001881d008a025c28a83cf00aa00bc144854b0d8606dc019402f8026207402a80170006025c28a805906320a0401781c1054208441638639106a0404253403d8c6621bc04a402f879e01643b48013103a015438587e5012e145414081c106e200f4397806d005e1f142be80890942121c02e805b057a0742044c05905421da4356863d01120b32017c097079e0dc402c82a103821da400980550e161f9401789610113027402ec3eb002e000c281805c807b025c1e78371054207042b58515082a0b1c01986330c7618e434c86c30dc620fc2fd88350112051404c84a7094209cc1b6848d007a16ca036c0fb1039004e00b8003103a011404b880700da2654356863d103a004c07dc01701e6000a036c81d002e000c18c80170006016440380970502070403682a10d5a18f416680bb01e503960388114807b0aac07281fb020e00f207cc5390bc102de04b81c113b602dc56686ac816f02dc15180970382276c35186ad0c9618c4143807681d3035c34540ab8e62025c462863b0cde26b41c180fa80f707d424482a109ce06ec462897d0c6618e4357883505a21504490405d92d202ac03c811700f601740e240d9800a016206ac769001e0a02066c2f905f608e4066811b0079033e0a687308163005c001c0030fb1025e40b80970279028e00780f280fb08fc0c2807c812f1f2c40a405589ca2052020c005103900ce2e586a70d9900c6419870300b1002600482c0805f18cc31d86390c9620d408a82fb005e015411c811d0236047c13b84a70a32093c019803100821f7a022c319050100c60cc81db0146287a001c7db0006033c0b28031024203a2001c1190f1601140014093882a013c0dd84e7015a059c53d8923032e17d42fe84370be21a644f78aeb093d011609581190f16033c0b281430eb2001438f80d9008a024c0bf8112808b033c0b280050e3e04643c5812b0faa050c3ac81bb09ae008c04b82110252079c058855d008a0fec319863906c60ebc43785cf106a091c49f8a9d08aa15042ce409782861d640678165000a1c7c02781190f1604ac3ea81bb09ae0f3c20a809701aa1edc15188c7082e02741b183c6812f10ac088809701f104ae08c878b0296000a08cc0cf02ca00c42b9812902320486090812c823304642b981290faa05cc0b780690eb1029605282548243033c0b281b503c6054c12a83990227110412e40f982ce065a00ec01d081103660d980d90c3a0112067c0f90f160fac06787da81f3044c07c816a822715cc08989ff0fb5044e3ea8119138a1be207cc0f902e60b743ea8515123e277c35140f98eb205cc0c5853309be04642b987db025217cc07c4049882a012206bc0d7033d0446229819e82070c140cf40f9864a067a079c31f033d031e063819e81070aec0414045802e0112048c0570121036600b80d8806f000401b40eb89ce0562070c411026503462c08214812f005c04b40c58af20312066c26304d5031628d81dc815310d4207800f01760a240d9802305462584319863b0c72192c43789fd0d3a18bc33680eb019a057c1ea80510a1e0542050c03d03f501fe05680b500fe067a047c3c50db217a2045c317033d020e13381ea806f079c28f851b006d00960688113022e05a4012894c80d70904035842880fb09041294071847608f4142405589161444250404d85f20bec11c807c806f08440474015802a0c643b54015802e1d62009c0bb115d00160028013002e03f400a80ed0632046200ac3eb019d004e0458005002a00dc00b87db0fd21c3c0458005002a020c0768023009a05bc24484d90a6615d42e0840f079e0da41c280c50a1a144c009803f00aa0e4c34786670cd2064c43788310be2027c0d68a7f0509) (ReplayFast.packedGroup 6 0x20240698760802300040798809001a20ac08180ed121a0642005c0b90e62001c001800101da02e426f8533101202d40d58167086a24d42f98a4302121dac13c803f01b608d2003c0030002032c003800990b20f7c2ba801d00aa109401580aa800f000c06583df00aa1ef41fe40018002001c0048003019628f400180570072000c0c280cb01ea06340c487c301220282004c00305021ecc26f87e1021e0004003881d021600243b4830700160efc08583070012061403e85f902fa0a2c19c827504de0312005c29d13060082003c2810e5e001c005881d014602e2003c0030e5e0a04065833b0f66207405c807f000614cc011803106a618cc071886f10c90006001833b0002207438587e50502137c00380b90022002c45e87c5015203ca008c0030fca103c05c800d106219344158607079e14cc38585690f660a8407980bb086a0b3405383f907e627ac0df81af06ca154c44580e50b6e0a1422c86010a1e03e4091825102610036370800c800f0004140802d1039000640380030022032c51e881d0002004416c872f00b2084c05c850301aa007c088805b00060f7c065805d12b6073403081a900a603dc5768007084e026a008c81d00220a0400185330e161f9440387b309be0f3c05c82a100f20c1c3e2800d051e1ba437285170a1e1944336804d051a1522008c81d00920a0438587e50e5e1ecc05c800309be0f3c29982a102ce02b420a856910660d5c4aa86330c7618e4073804b10de1a74336809f104619cc1328140801b006400140078ab6158c01e8042800700dc00d80c10006207400980070016003400b8807050202ec0d980010fca1c2c08583070f8a0a8c4b086330c72192c31780110b32142c077828700c601da008c0070016000c40e8013002e084c06a872f021600240c280110275005e07980c08027030414080070016000c0d9881d001a201c3f2870b05120c1c3e282a3009202ec21a89610c6618ec31c840f0c961a1c31783db014e0fcc1fc80510aa60dac038825904ae0bf4287805f0236077c13481ef03390046039800d01ea05d455e8032800f1ecc3f2870b000e003403a80c1103a042c05c80f300120c6414082a1002202242fc8307004e13ec3e284d701921da414481b3109e01bc319863903e2192c2e7862f05f6088c028804703bd004600380c1103a0c64008810b00f90046397881d018203cc05c87b3001a201c3f2870b05020a840de86330c72192c2e780dd060e1f140478011019a058c02583d3051a021a004c00100d20a52003c81d01820c643d9856b002e003440387e50e160a04150800300261f1401d80fd000e1da447c84eb0c6602a441f864b10de0b8422d400780261f143d9800d100e103c14082a1103a1c2c03a80c900da10d405d800908b2019c0448029000e02840d382cd004a18ec29b852f0d0e1a741ea826880cf032406380bd034e0d8c12182cc809303cc40e402987ca00a201dc0130f8a0a043d9856b001a201c03a872f026a06f4319863b107e17ec3378067009203243b4403386fa060c04b4013903a0c1c06040099556222404a4007800e0022006c013000a2074006800100f50036009881d003600cc060810b00fa003200dc01b103900ce3d9803300d61da4001881d05020f7c01d87c504b618cc4b6406b903a030404480c700d60362019c281103a11041d080c10f66000c01d88c7006602743b480990e0501ee0098075147a0f7c0e880930d5501e608881b0806703240098033000201d40e8806b058201ec03c406b8026030c03540798302055c046406b92f201e4052403b802601d41ef803b012601d4059801c80770f84068803b0126066a009c03700260b6405b815d00b2005c0608319050202e403f827c80a70aec1ef8053029d017602e80d712b5014e041819a80271f9440e80010182004c10881a500d60222009c81d0026006e18c80c080272074060872f002e1ecc001800100ea0a0403f801b0192004c0d380d9059e18cc0e88067057e1f1200dc72f01aa03ca009c01700fe10541e7870b000201d410980c90102031c0428363011211041f0807503a2068c3e2806702b618cc3338383059e0e3400d81af0096004c08a805304721ba43248200802715ac327864d0c861b8450e801280d70f8403540dd8366299a01dc581007502de40e8037816e15d2006c0370019007e00f800c818b031400640db824a0032017c02f028d0366516800c807700ec006402980520032000c0010019034e06e800c8193052400640c7820a003203ac075001902f60b6800c816f052c006408181020032013c027001902ae09f800c814321140064097831e0032049c10d00190226559800c810b23a4006407b83960032034c51f001901861ba800c80bb0de40064045897e003201ec491001900d60ec800c806700340698075029223a40ec820b03920322017c49b001b003405880b90fd200cc01780b1001a02e4404402f801a02c405c80a1012e0034058802f02f20a0401a804500ba1c3c0494035806a017406583df00aa00741cc825c806b02c4005800d02de0182017c035006600ba01ac03d006a1ed201ec08500d20a04058800d007a001404480b9008a025c39880ad00f50226058800d017200140d0876a810b01a4140804500ba025c04286f70112024c3ff87b2810b01a414080b1001a))) (q (ReplayFast.packedGroup 2 0x1c005c04106320002003c001000e0c643da400780060004161800703ea002c0678065051202fc30b883f09a604e2005c0030a66000418c800309c207d43988173009e0a24093400780020c6440e802f0ae900160458001800e00140004007800203c4003815d0e61001e0058007000203b40088161001e) (q (ReplayFast.packedGroup 1 0x1c0bc80cb0b4e1cc429984df079e1054006800910620a4c0028a43086a17cc05780e105120fe434d801506c619b401a827f0089003e0b88000800f) (ReplayFast.packedGroup 0 0x2c4001800101e205c2001c00b001e15cc001800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h36 h43 h56 h58 h60 h61 h62 h63 h64 h92 h94 h100 h107 h108 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4133,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,(R Z2168 u122 122),Z3445⟩,⟨(R u7 Z340 7),(R u56 Z1189 56),(R Z2484 u108 108),Z3708⟩,⟨(R Z567 u28 28),(R u94 Z1527 94),(R Z2722 u61 61),Z3914⟩,⟨Z801,(R Z1762 u100 100),(R u121 Z3150 121),Z4012⟩⟩,⟨⟨(R u65 Z63 65),(R Z995 u28 28),(R u101 Z2307 101),Z3515⟩,⟨Z443,(R u57 Z1239 57),(R Z2563 u58 58),Z3764⟩,⟨(R Z621 u5 5),(R u94 Z1543 94),Z2797,Z3946⟩,⟨(R u65 Z845 65),(R u101 Z1901 101),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4034⟩⟩,⟨⟨(R u36 Z154 36),(R Z1046 u5 5),Z2361,Z3574⟩,⟨Z469,Z1282,Z2594,Z3827⟩,⟨(R u7 Z720 7),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u56 Z2863 56),Z3967⟩,⟨Z882,(R u101 (R u71 Z1997 71) 101),Z3327,Z4059⟩⟩,⟨⟨Z263,(R u7 Z1139 7),(R Z2432 u127 127),Z3620⟩,⟨Z491,(R Z1365 u28 28),(R u56 Z2654 56),Z3882⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),Z3990⟩,⟨Z909,(R u121 Z2096 121),Z3388,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4138 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3456⟩,⟨(R u71 Z365 71),(R u56 Z1195 56),(R u57 Z2490 57),Z3715⟩,⟨(R Z572 u28 28),(R u94 Z1531 94),Z2748,Z3926⟩,⟨Z805,(R u36 Z1831 36),(R u94 Z3188 94),Z4018⟩⟩,⟨⟨(R u65 Z69 65),Z1002,Z2325,Z3525⟩,⟨Z450,(R u57 Z1248 57),Z2568,Z3780⟩,⟨Z653,(R u94 Z1547 94),(R Z2803 u120 120),Z3953⟩,⟨Z865,(R u37 Z1907 37),Z3306,Z4040⟩⟩,⟨⟨Z158,(R Z1070 u69 69),Z2368,Z3579⟩,⟨Z476,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2623,Z3831⟩,⟨(R u71 Z740 71),(R u94 Z1636 94),(R (R u56 Z2884 56) u64 64),Z3974⟩,⟨Z892,(R u36 Z2022 36),Z3332,Z4065⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1161 71),Z2442,Z3653⟩,⟨(R Z515 u43 43),Z1381,(R u36 Z2663 36),Z3886⟩,⟨Z772,(R u36 Z1726 36),(R u63 (R u57 Z3010 57) 63),(R Z3996 u60 60)⟩,⟨Z914,(R u121 Z2109 121),Z3417,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4151 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z2236,Z3500⟩,⟨Z387,(R u56 Z1200 56),(R u121 Z2519 121),Z3756⟩,⟨(R (R Z595 u92 92) u108 108),(R u94 Z1535 94),Z2760,(R Z3936 u62 62)⟩,⟨Z810,(R u36 Z1843 36),Z3198,Z4023⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1020 u92 92),Z2336,Z3534⟩,⟨Z454,(R u121 Z1265 121),Z2579,Z3786⟩,⟨(R Z677 u30 30),Z1590,(R u56 Z2810 56),(R Z3958 u62 62)⟩,⟨Z873,(R u101 Z1936 101),Z3317,Z4045⟩⟩,⟨⟨Z178,Z1082,Z2373,Z3596⟩,⟨Z481,(R u94 Z1319 94),(R Z2642 u123 123),Z3841⟩,⟨(R u71 Z748 71),(R Z1657 u92 92),(R u57 Z2922 57),Z3980⟩,⟨Z899,(R u36 Z2029 36),Z3337,Z4070⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1172 71),(R Z2459 u64 64),Z3660⟩,⟨Z525,(R (R Z1391 u92 92) u123 123),Z2682,Z3899⟩,⟨Z776,Z1730,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4001⟩,⟨Z919,(R Z2138 u58 58),Z3428,Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4159 u60 60),Z35,Z35⟩,(R Z991 u28 28),(R u37 Z2285 37),Z3509⟩,⟨(R u65 Z424 65),Z1219,(R u121 Z2532 121),Z3760⟩,⟨Z599,(R u94 Z1539 94),Z2772,Z3942⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),(R Z3205 u122 122),Z4028⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1025,Z2347,Z3568⟩,⟨Z458,(R u121 Z1276 121),(R Z2589 u122 122),Z3801⟩,⟨(R u7 Z707 7),(R Z1605 u127 127),(R u63 Z2817 63),Z3963⟩,⟨Z878,(R u37 (R u7 Z1971 7) 37),Z3323,Z4051⟩⟩,⟨⟨(R Z189 u100 100),(R Z1098 u30 30),(R u63 Z2392 63),Z3616⟩,⟨Z485,Z1341,(R u56 Z2648 56),Z3868⟩,⟨Z761,(R u37 (R u1 Z1678 1) 37),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3984⟩,⟨Z905,Z2064,Z3382,(R Z4076 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),Z1182,Z2465,Z3670⟩,⟨(R u107 Z538 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2698 u100 100) u120 120),Z3907⟩,⟨Z780,Z1758,(R u121 Z3136 121),Z4007⟩,⟨Z935,(R Z2143 u58 58),Z3436,(R Z4126 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z948,(R (R Z2169 u108 108) u122 122),Z3446⟩,⟨(R u7 Z341 7),(R u56 Z1191 56),(R Z2486 u108 108),Z3710⟩,⟨(R Z569 u28 28),(R u94 Z1528 94),(R u101 Z2729 101),Z3920⟩,⟨Z802,Z1765,(R Z3155 u127 127),(R Z4014 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),(R Z996 u28 28),(R u101 Z2313 101),Z3519⟩,⟨Z444,(R u57 Z1242 57),Z2564,Z3775⟩,⟨(R Z625 u5 5),(R u94 Z1544 94),Z2799,Z3949⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4035⟩⟩,⟨⟨Z155,(R Z1049 u5 5),Z2362,Z3575⟩,⟨Z470,Z1288,Z2615,Z3828⟩,⟨(R u7 Z723 7),(R (R (R Z1630 u30 30) u31 31) u64 64),(R u56 Z2869 56),Z3969⟩,⟨Z883,(R u101 (R u71 Z1999 71) 101),Z3328,Z4060⟩⟩,⟨⟨Z264,(R u7 Z1141 7),Z2435,Z3645⟩,⟨Z493,(R (R Z1366 u28 28) u31 31),(R u36 Z2657 36),Z3883⟩,⟨Z769,Z1712,(R u121 Z2943 121),Z3992⟩,⟨Z910,(R u121 Z2100 121),Z3390,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4147,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3469⟩,⟨(R u71 Z366 71),(R u56 Z1197 56),(R u57 Z2493 57),Z3733⟩,⟨Z577,(R u94 Z1532 94),Z2753,(R Z3933 u60 60)⟩,⟨Z806,(R u36 Z1839 36),Z3192,Z4019⟩⟩,⟨⟨(R u65 Z70 65),Z1006,Z2329,Z3528⟩,⟨Z451,(R u57 Z1251 57),Z2570,Z3782⟩,⟨Z654,Z1580,(R Z2805 u120 120),Z3954⟩,⟨Z866,(R u37 Z1915 37),Z3309,Z4041⟩⟩,⟨⟨(R u36 Z159 36),(R Z1073 u69 69),Z2369,Z3589⟩,⟨Z477,(R (R Z1312 u28 28) u58 58),Z2630,Z3832⟩,⟨(R u71 Z742 71),Z1642,(R (R u56 Z2885 56) u64 64),Z3975⟩,⟨Z894,(R u56 (R u36 Z2023 36) 56),Z3333,Z4066⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1163 71),Z2444,Z3654⟩,⟨(R Z519 u43 43),Z1384,(R u56 (R u36 Z2666 36) 56),Z3895⟩,⟨Z773,(R u36 Z1727 36),(R u63 (R u57 Z3012 57) 63),(R Z3997 u62 62)⟩,⟨Z916,Z2117,Z3424,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u36 Z2238 36),Z3501⟩,⟨(R u1 Z398 1),(R u56 Z1201 56),(R u121 Z2523 121),Z3757⟩,⟨(R (R Z596 u92 92) u108 108),(R u94 Z1536 94),(R u56 Z2765 56),Z3939⟩,⟨Z811,(R u36 Z1844 36),(R u94 Z3199 94),Z4024⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1021 u92 92),Z2340,Z3563⟩,⟨Z455,(R u121 Z1270 121),Z2580,Z3787⟩,⟨(R Z678 u30 30),(R Z1601 u127 127),(R u63 (R u56 Z2811 56) 63),Z3960⟩,⟨Z875,(R u101 Z1937 101),Z3319,(R Z4047 u60 60)⟩⟩,⟨⟨Z179,Z1083,Z2374,Z3613⟩,⟨Z482,(R u94 Z1320 94),(R Z2644 u123 123),Z3854⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z3981⟩,⟨Z902,(R u56 (R u36 Z2030 36) 56),Z3338,Z4072⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),(R Z2460 u64 64),Z3663⟩,⟨(R u107 Z526 107),(R (R Z1392 u92 92) u123 123),Z2688,Z3901⟩,⟨Z777,Z1732,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4002⟩,⟨Z922,(R Z2140 u58 58),Z3432,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4160 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z992 u28 28),(R u37 Z2291 37),Z3510⟩,⟨Z436,Z1220,Z2541,Z3761⟩,⟨Z602,(R u94 Z1540 94),Z2784,Z3943⟩,⟨(R u1 Z827 1),(R u101 Z1892 101),(R u63 Z3228 63),Z4029⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1028,(R Z2354 u62 62),Z3569⟩,⟨Z459,(R u121 Z1277 121),(R Z2591 u122 122),Z3803⟩,⟨(R u7 Z710 7),Z1606,(R u63 Z2824 63),Z3964⟩,⟨Z879,(R u37 (R u7 Z1973 7) 37),Z3324,Z4054⟩⟩,⟨⟨(R Z190 u100 100),(R Z1102 u30 30),(R Z2404 u43 43),Z3617⟩,⟨Z486,(R (R Z1362 u28 28) u31 31),(R u36 Z2650 36),Z3875⟩,⟨Z762,(R u101 (R u65 Z1692 65) 101),(R u121 Z2939 121),Z3985⟩,⟨Z906,(R u57 Z2070 57),Z3384,(R Z4077 u62 62)⟩⟩,⟨⟨(R u71 Z332 71),Z1183,Z2471,Z3674⟩,⟨Z540,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2700,Z3908⟩,⟨Z790,(R Z1759 u100 100),(R u121 Z3137 121),Z4008⟩,⟨Z940,(R (R Z2164 u108 108) u122 122),Z3437,(R Z4127 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4135,(R u65 Z19 65),(R u65 Z19 65)⟩,Z950,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3449⟩,⟨(R u7 Z342 7),Z1193,(R Z2487 u108 108),Z3712⟩,⟨(R Z570 u28 28),(R u94 Z1529 94),(R u101 Z2732 101),Z3921⟩,⟨Z803,(R Z1791 u43 43),Z3186,(R Z4015 u62 62)⟩⟩,⟨⟨(R u65 Z65 65),Z999,(R u101 Z2316 101),Z3521⟩,⟨Z446,(R u57 Z1244 57),(R Z2565 u58 58),Z3776⟩,⟨(R Z646 u69 69),(R u94 Z1545 94),(R Z2801 u120 120),Z3950⟩,⟨Z859,Z1905,Z3302,Z4036⟩⟩,⟨⟨(R u36 Z156 36),Z1060,Z2366,Z3577⟩,⟨Z472,(R (R Z1309 u28 28) u30 30),Z2616,Z3829⟩,⟨(R u71 Z736 71),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R u56 Z2880 56) u64 64),Z3971⟩,⟨Z884,(R u101 (R u71 Z2000 71) 101),Z3330,(R Z4062 u60 60)⟩⟩,⟨⟨Z266,(R u7 Z1145 7),Z2437,Z3651⟩,⟨Z496,(R Z1367 u31 31),(R u56 (R u36 Z2659 36) 56),Z3884⟩,⟨Z770,(R u36 Z1723 36),(R u121 Z2944 121),Z3993⟩,⟨Z911,(R u121 (R u107 Z2102 107) 121),Z3395,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R (R u107 Z2222 107) u123 123),Z3472⟩,⟨(R u71 Z367 71),(R u56 Z1198 56),(R u57 Z2497 57),Z3742⟩,⟨(R Z593 u92 92),(R u94 Z1533 94),(R u56 Z2754 56),(R Z3934 u60 60)⟩,⟨Z807,(R u36 Z1840 36),(R u94 Z3193 94),Z4020⟩⟩,⟨⟨(R u65 Z71 65),(R Z1017 u92 92),Z2330,Z3530⟩,⟨Z452,(R u57 Z1253 57),Z2574,Z3783⟩,⟨Z656,Z1584,Z2806,Z3955⟩,⟨Z868,Z1931,(R (R Z3314 u120 120) u127 127),Z4043⟩⟩,⟨⟨(R u36 Z160 36),Z1076,Z2371,Z3591⟩,⟨Z479,(R (R Z1313 u30 30) u58 58),Z2636,Z3833⟩,⟨(R u71 Z745 71),(R u94 Z1647 94),(R u57 Z2920 57),(R Z3977 u60 60)⟩,⟨Z895,(R u56 Z2025 56),Z3334,Z4068⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1165 71),(R Z2456 u64 64),Z3656⟩,⟨Z522,(R (R Z1389 u92 92) u123 123),Z2675,Z3897⟩,⟨Z774,(R u36 Z1728 36),(R u57 Z3014 57),Z3999⟩,⟨Z917,Z2126,Z3425,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4155 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z971,(R u36 Z2241 36),Z3505⟩,⟨(R u65 Z415 65),(R u56 Z1202 56),(R u121 Z2525 121),Z3758⟩,⟨(R (R Z597 u92 92) u108 108),(R u94 Z1537 94),(R u56 Z2766 56),Z3940⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),(R u94 Z3200 94),Z4025⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1022 u92 92),Z2342,Z3564⟩,⟨Z456,(R u121 Z1271 121),Z2583,Z3789⟩,⟨(R u94 Z690 94),(R Z1602 u127 127),(R u56 Z2813 56),Z3961⟩,⟨Z876,(R u101 Z1938 101),Z3321,(R Z4048 u62 62)⟩⟩,⟨⟨Z181,Z1095,Z2382,Z3614⟩,⟨Z483,(R u94 Z1331 94),(R Z2645 u123 123),Z3861⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z3982⟩,⟨Z903,(R u56 Z2031 56),Z3339,Z4073⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1175 71),(R Z2461 u64 64),Z3665⟩,⟨(R u107 Z529 107),(R Z1393 u123 123),(R (R Z2694 u100 100) u120 120),Z3904⟩,⟨Z778,Z1755,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4003⟩,⟨Z926,(R Z2141 u58 58),Z3433,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4165 u60 60) u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,(R Z2299 u61 61),Z3512⟩,⟨Z440,Z1225,Z2560,Z3762⟩,⟨Z605,(R u94 Z1541 94),Z2788,Z3944⟩,⟨Z833,(R u101 Z1898 101),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4031 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1032,Z2356,Z3570⟩,⟨Z460,(R u121 Z1279 121),(R Z2592 u122 122),Z3823⟩,⟨(R u7 Z714 7),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z2856 u120 120) u127 127),Z3965⟩,⟨Z880,(R u37 (R u7 Z1974 7) 37),Z3325,Z4056⟩⟩,⟨⟨Z259,Z1125,(R u107 Z2409 107),Z3618⟩,⟨Z487,(R (R Z1363 u28 28) u31 31),Z2651,Z3880⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),(R u121 Z2940 121),Z3988⟩,⟨Z907,(R u57 Z2074 57),Z3385,Z4085⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1186 56),Z2477,Z3677⟩,⟨Z546,(R (R Z1472 u30 30) u61 61),(R u37 Z2710 37),Z3909⟩,⟨Z794,(R Z1760 u100 100),(R u121 Z3138 121),Z4010⟩,⟨Z944,(R (R Z2166 u108 108) u122 122),Z3439,(R Z4128 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4137 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3452⟩,⟨Z360,Z1194,Z2488,Z3713⟩,⟨(R Z571 u28 28),(R u94 Z1530 94),(R u101 Z2746 101),Z3922⟩,⟨Z804,(R Z1814 u100 100),Z3187,Z4017⟩⟩,⟨⟨(R u65 Z68 65),Z1000,(R u101 Z2317 101),Z3524⟩,⟨Z447,(R u57 Z1245 57),(R Z2567 u58 58),Z3778⟩,⟨Z652,(R u94 Z1546 94),(R Z2802 u120 120),Z3951⟩,⟨Z864,(R u37 Z1906 37),Z3303,Z4039⟩⟩,⟨⟨(R u36 Z157 36),Z1067,Z2367,Z3578⟩,⟨Z473,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2619,Z3830⟩,⟨(R u71 Z739 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u56 Z2881 56) u64 64),Z3973⟩,⟨Z891,Z2011,Z3331,(R Z4063 u62 62)⟩⟩,⟨⟨Z267,(R u7 Z1148 7),Z2439,Z3652⟩,⟨Z499,Z1378,(R u56 Z2660 56),Z3885⟩,⟨Z771,(R u36 Z1724 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3994⟩,⟨Z912,(R u121 (R u107 Z2106 107) 121),Z3397,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4150 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u36 Z2234 36),Z3483⟩,⟨(R u71 Z368 71),Z1199,(R u121 Z2516 121),Z3755⟩,⟨(R Z594 u108 108),(R u94 Z1534 94),(R u56 Z2757 56),(R Z3935 u62 62)⟩,⟨Z808,(R u36 Z1842 36),(R u94 Z3194 94),Z4021⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1018 u92 92),Z2333,Z3531⟩,⟨Z453,(R u57 Z1254 57),Z2577,Z3784⟩,⟨(R Z675 u30 30),Z1585,(R u63 (R u56 Z2808 56) 63),(R Z3957 u60 60)⟩,⟨Z869,(R u101 Z1932 101),(R (R Z3315 u120 120) u127 127),Z4044⟩⟩,⟨⟨(R u36 Z161 36),Z1080,Z2372,Z3593⟩,⟨Z480,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2641 u123 123),Z3835⟩,⟨(R u71 Z746 71),(R u94 Z1648 94),(R u57 Z2921 57),(R Z3978 u62 62)⟩,⟨Z897,(R u56 (R u36 Z2028 36) 56),Z3335,Z4069⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1169 71),(R Z2458 u64 64),Z3658⟩,⟨(R u107 Z523 107),(R (R Z1390 u92 92) u123 123),Z2677,Z3898⟩,⟨Z775,Z1729,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4000⟩,⟨Z918,Z2135,Z3427,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4156 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z976,(R u37 Z2278 37),Z3508⟩,⟨(R u65 Z421 65),Z1213,(R u121 Z2529 121),Z3759⟩,⟨(R (R Z598 u92 92) u108 108),(R u94 Z1538 94),(R u56 Z2769 56),Z3941⟩,⟨(R u1 Z817 1),(R u101 Z1890 101),(R u94 Z3204 94),Z4027⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1023,Z2344,Z3566⟩,⟨Z457,(R u121 Z1274 121),(R Z2588 u122 122),Z3792⟩,⟨Z705,(R Z1603 u127 127),(R u63 (R u56 Z2815 56) 63),Z3962⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),Z3322,Z4050⟩⟩,⟨⟨Z184,(R Z1097 u30 30),(R u63 Z2385 63),Z3615⟩,⟨Z484,(R (R Z1338 u92 92) u122 122),Z2647,Z3866⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z3983⟩,⟨Z904,(R (R Z2060 u100 100) u120 120),Z3341,Z4074⟩⟩,⟨⟨(R u71 Z328 71),Z1177,Z2464,Z3666⟩,⟨(R u107 Z535 107),Z1447,(R (R Z2696 u100 100) u120 120),Z3905⟩,⟨Z779,Z1757,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4006⟩,⟨Z932,(R Z2142 u58 58),Z3434,Z4123⟩⟩⟩,⟨⟨⟨Z61,(R Z994 u28 28),(R u101 Z2304 101),Z3514⟩,⟨Z441,Z1235,(R Z2562 u58 58),Z3763⟩,⟨Z609,(R u94 Z1542 94),Z2796,Z3945⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4032 u62 62)⟩⟩,⟨⟨Z141,Z1038,Z2358,Z3572⟩,⟨Z461,(R u121 Z1280 121),(R Z2593 u122 122),Z3826⟩,⟨(R u7 Z716 7),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z2857 u120 120) u127 127),Z3966⟩,⟨Z881,(R u101 (R u71 Z1988 71) 101),Z3326,Z4058⟩⟩,⟨⟨Z261,(R u7 Z1132 7),(R u107 Z2415 107),Z3619⟩,⟨Z488,(R (R Z1364 u28 28) u31 31),(R u56 (R u36 Z2653 36) 56),Z3881⟩,⟨Z765,(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),Z3989⟩,⟨Z908,(R u121 (R u107 Z2093 107) 121),Z3386,Z4086⟩⟩,⟨⟨Z334,Z1187,(R Z2482 u108 108),Z3707⟩,⟨Z551,(R (R Z1473 u31 31) u61 61),(R u37 Z2716 37),Z3910⟩,⟨Z797,(R Z1761 u100 100),(R u121 Z3149 121),Z4011⟩,⟨Z945,(R (R Z2167 u108 108) u122 122),Z3443,(R Z4129 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
