import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471332 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 105564659515436) (lf 141839281831940) (lf 141839281831940)) (lf 3020202019) (lf 1630279) (lf 9224444023324234498218)) (node (node (lf 385055) (lf 17047347326) (lf 385055) (lf 385055)) (lf 15772016811) (lf 663631) (lf 2056403)) (node (lf 10256777044239291973655) (lf 3691405331) (lf 14967070931) (lf 3252619)) (node (lf 10805829787) (lf 35738356211743) (lf 15772442787) (lf 3244381))) (node (node (node (lf 1409392645) (lf 12080300084) (lf 1409392645) (lf 1409392645)) (lf 125905692565667) (lf 3837319128084159954952) (lf 1067481769849749676)) (node (lf 2214731785) (lf 130303739076749) (lf 123709085556881) (lf 7986667575)) (node (lf 101715631349911) (lf 3557064724) (lf 69825498701915) (lf 3326223)) (node (lf 53330676293663) (lf 140200686117039) (lf 1062977070777794724) (lf 3342703))) (node (node (node (lf 1677795333) (lf 109964048269376) (lf 1677795333) (lf 1677795333)) (lf 6912663591) (lf 745551) (lf 16040960177)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 14497235140) (lf 8255283293)) (node (lf 10537361555) (lf 531458844581478422) (lf 1843297) (lf 3211559)) (node (lf 123705863954589) (lf 106115691389105) (lf 9076870068535266394278) (lf 15301927012))) (node (node (node (lf 9887797121270329483268) (lf 13422420040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26390829498376) (lf 6241787981) (lf 1153051262549885104)) (node (lf 29138736029701) (lf 35737416605713) (lf 48934106505241) (lf 140203773386943)) (node (lf 87971467575436) (lf 106115288703129) (lf 1013431976446263456) (lf 3211591)) (node (lf 8265006124671624741008) (lf 1728707) (lf 15638257893) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 13892943916) (lf 1597573) (lf 1597573)) (lf 55528894275619) (lf 1468229559387799623) (lf 7315742765)) (node (node (lf 1187975) (lf 17046683734) (lf 1187975) (lf 1187975)) (lf 26941055082509) (lf 1712335) (lf 1728691)) (node (lf 100615985504407) (lf 12148170899) (lf 16846119067) (lf 3350935)) (node (lf 10671579287) (lf 69823216672815) (lf 59930162274341) (lf 3244383))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 119311039013061) (lf 13503516619794991923246)) (node (lf 5436088337) (lf 1062944631225090188) (lf 15101206673) (lf 139654554501302)) (node (lf 828750302635278472) (lf 101167217918116) (lf 69825364451415) (lf 3277077)) (node (lf 35736342732817) (lf 17114325175) (lf 61029808365639) (lf 10201653272))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 100617059360931) (lf 1695949) (lf 16040730801)) (node (lf 5570207763) (lf 12819226795) (lf 52232641470487) (lf 8188166236)) (node (lf 14698143899) (lf 135802505339063) (lf 53332555735073) (lf 3309867)) (node (lf 88521223381137) (lf 106115288670369) (lf 9076870067985174806694) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 57177826181128) (lf 7315497029) (lf 1007715)) (node (lf 10182836931262867980292) (lf 11879702701) (lf 6510288921) (lf 9445881521099197104318)) (node (lf 10537353356) (lf 105565532881048) (lf 1153045214162190496) (lf 3195211)) (node (lf 6644080675) (lf 55530236715013) (lf 128108541542600) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (lf 3557072901) (lf 44535120453701) (lf 13429720636300764741676)) (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (lf 216197523944275980) (lf 1712209) (lf 974951)) (node (lf 1253401) (lf 1466531) (lf 6241869853) (lf 3195149)) (node (lf 14966841503) (lf 11732696719070564040734) (lf 486445941139210276) (lf 3178861))) (node (node (node (lf 13221601413) (lf 12214460470) (lf 13221601413) (lf 13221601413)) (lf 1026915284114751620) (lf 8560262142083443769540) (lf 16040943791)) (node (lf 10805715085) (lf 3288719399) (lf 5839151123) (lf 1007707)) (node (lf 7969822190145161576584) (lf 34638307680295) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 53328528744465) (lf 140200551833759) (lf 4353927054535982596166) (lf 12214919222))) (node (node (node (lf 84122371432581) (lf 13423370312) (lf 84122371432581) (lf 84122371432581)) (lf 819750800901554310) (lf 1794255) (lf 17248886961)) (node (lf 10403111059) (lf 16040583343) (lf 4353854988144777773078) (lf 69827243663423)) (node (lf 18143888236565) (lf 9076653869361651925158) (lf 436899747296051232) (lf 3211583)) (node (lf 123705863938193) (lf 869299194036617376) (lf 7047274597) (lf 13087473688))) (node (node (node (lf 112711552835717) (lf 1695830) (lf 112711552835717) (lf 112711552835717)) (lf 1342130966160039970) (lf 14027432133) (lf 811059)) (node (lf 47830433718291) (lf 11879686289) (lf 14564270233) (lf 17249067201)) (node (lf 6375612447) (lf 104465551409306) (lf 6778806307) (lf 3342667)) (node (lf 12013838499) (lf 125907840344261) (lf 7315742763) (lf 13892812828)))) (node (node (node (node (lf 872488965) (lf 13087703092) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 3837319128084159971396) (lf 15906676941)) (node (lf 1695919) (lf 97318390292645) (lf 12396576851988690042896) (lf 8523800663)) (node (lf 396334361072549908) (lf 3557179428) (lf 6241755165) (lf 3211535)) (node (lf 35736342749213) (lf 17114341567) (lf 1062977070778040516) (lf 3211631))) (node (node (node (lf 1237127) (lf 125356540198966) (lf 1237127) (lf 1237127)) (lf 3691307043) (lf 8560262142083443769480) (lf 140203773485287)) (node (lf 14026940553) (lf 4228243495) (lf 14698569875) (lf 17114816731)) (node (lf 1270064574955216914) (lf 279253416822489110) (lf 140202699612319) (lf 3178785)) (node (lf 87046200935750735069642768) (lf 4362584112) (lf 131407277777063) (lf 1105999))) (node (node (node (lf 900799099506311300) (lf 15033983072) (lf 900799099506311300) (lf 900799099506311300)) (lf 7046750245) (lf 1925339) (lf 1153052362330144944)) (node (lf 29138736029715) (lf 35737416622125) (lf 53332287348809) (lf 572024230804963390)) (node (lf 414348759850500116) (lf 9076653868811560468630) (lf 123710025113761) (lf 3350935)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 7047258185) (lf 10201251864))) (node (node (node (lf 918828892453707908) (lf 15302516836) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611234467) (lf 13758931085) (lf 2023651)) (node (lf 47832446984211) (lf 3691421747) (lf 6376104027) (lf 3162371)) (node (lf 4228112407) (lf 137450900242586) (lf 15772459235) (lf 3260753)) (node (lf 15235080355) (lf 15369609413) (lf 15906726059) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (lf 3557072931) (lf 56630687899719) (lf 1941613)) (node (node (lf 647199) (lf 15033172054) (lf 647199) (lf 647199)) (lf 15771984035) (lf 647239) (lf 2056371)) (node (lf 10256777044239291965458) (lf 12282405043) (lf 16846151899) (lf 3260675)) (node (lf 10805829783) (lf 69823350956087) (lf 8634112179769926238370) (lf 3277149))) (node (node (node (lf 2483134469) (lf 123157382692916) (lf 2483134469) (lf 2483134469)) (lf 125906229436579) (lf 114912455614661) (lf 1957999)) (node (lf 3288473609) (lf 792728653582860428) (lf 14027432081) (lf 17114783975)) (node (lf 119309428007063) (lf 101716973740197) (lf 69825498701911) (lf 3178773)) (node (lf 18143888220177) (lf 140200686117023) (lf 1892455) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 876623) (lf 17248936169)) (node (lf 1204243) (lf 12819243183) (lf 1720516) (lf 8188166236)) (node (lf 120407060603027) (lf 101717107957927) (lf 53332690051153) (lf 3227943)) (node (lf 106113677910169) (lf 106115691389089) (lf 8781695141208057757862) (lf 15436144742))) (node (node (node (lf 9887797121271134789636) (lf 13893173320) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 57177826181156) (lf 7315529805) (lf 1007735)) (node (lf 29139004465157) (lf 4362477585) (lf 5973401625) (lf 9445881521099734106334)) (node (lf 87971467575436) (lf 105565532897460) (lf 1153045214564909216) (lf 3227975)) (node (lf 1335331) (lf 1859779) (lf 128108608659657) (lf 94568469331996)))) (node (node (node (node (lf 1204359) (lf 11543429164) (lf 1204359) (lf 1204359)) (lf 3557138469) (lf 927851487757353094) (lf 7315693645)) (node (node (lf 1302673) (lf 125359358771296) (lf 1302673) (lf 1302673)) (lf 59926672416805) (lf 1695943) (lf 1126035161941164210)) (node (lf 100615985488019) (lf 1499315) (lf 1126021967331868826) (lf 3211529)) (node (lf 12819095707) (lf 69823216672799) (lf 486445941139456068) (lf 3277151))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 128107132035269) (lf 13503584176538449985582)) (node (lf 5436219409) (lf 1062946280693858444) (lf 8265082710607389065360) (lf 2056315)) (node (lf 972865490711134344) (lf 12148162724) (lf 69825364418591) (lf 3326229)) (node (lf 53328528777233) (lf 17114325167) (lf 61029808365607) (lf 10470088732))) (node (node (node (lf 4899086345) (lf 125357211287616) (lf 4899086345) (lf 4899086345)) (lf 127005338427555) (lf 1679555) (lf 17248919785)) (node (lf 3422740499) (lf 16040452267) (lf 47834326425623) (lf 884828)) (node (lf 14698111123) (lf 101717107859607) (lf 436900847076180048) (lf 3211569)) (node (lf 106113677893785) (lf 141300197695665) (lf 1908841) (lf 98966247473176))) (node (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 57177826164744) (lf 7315628109) (lf 1007699)) (node (lf 10182836931263069331460) (lf 12953460911) (lf 5973286937) (lf 9445881518900173848766)) (node (lf 10738704524) (lf 12819194011) (lf 1859683) (lf 3244363)) (node (lf 3615787041520735256611) (lf 1459208065542299652) (lf 1925227) (lf 13087506460)))) (node (node (node (node (lf 1597603) (lf 139649520484396) (lf 1597603) (lf 1597603)) (lf 6778429477) (lf 48933166964805) (lf 15906726117)) (node (node (lf 1433735) (lf 139653278580836) (lf 1433735) (lf 1433735)) (lf 486415151055323172) (lf 53331750395977) (lf 974935)) (node (lf 18143619768341) (lf 1466515) (lf 6510321741) (lf 3260685)) (node (lf 8191210140627843104918) (lf 12953575607) (lf 125909316706469) (lf 3195245))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 1026919682161262724) (lf 7969930299079227113608) (lf 17114718439)) (node (lf 14026940557) (lf 4228259887) (lf 1522266157846519826) (lf 8523833451)) (node (lf 972878685320454280) (lf 34638307680279) (lf 140202833862875) (lf 3326231)) (node (lf 53330676293657) (lf 9371810785588483047582) (lf 4353927054535982596134) (lf 12886007872))) (node (node (node (lf 110511187370117) (lf 1597519) (lf 110511187370117) (lf 110511187370117)) (lf 1035923583015338118) (lf 1925327) (lf 15638077617)) (node (lf 14161240211) (lf 8781505959783715651750) (lf 4353827965996922093590) (lf 69826438225983)) (node (lf 18143888187405) (lf 9076653869361651925142) (lf 123710025179345) (lf 3244351)) (node (lf 123708011454621) (lf 1153027620231119024) (lf 7047274569) (lf 109961363914776))) (node (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 96218878664867) (lf 15906513101) (lf 679987)) (node (lf 30238650343447) (lf 12953460881) (lf 123709622395033) (lf 141304358772929)) (node (lf 2080595991) (lf 137451705614506) (lf 7181492323) (lf 3178833)) (node (lf 15235063971) (lf 15369576645) (lf 7449960547) (lf 10469687324)))) (node (node (node (node (lf 1409359877) (lf 109963242962996) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 3837283095438648967176) (lf 15906676909)) (node (lf 927837191354318982) (lf 95119232770189) (lf 12396644407632502292496) (lf 8523800631)) (node (lf 396330512580509704) (lf 3557179412) (lf 12839366271999406604316) (lf 3244303)) (node (lf 53328528793629) (lf 106115691372719) (lf 1062977070778040484) (lf 3244399))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (lf 6912532515) (lf 8560262142083443753096) (lf 9372022478413690945710)) (node (lf 11879587985) (lf 7449468967) (lf 14564352197) (lf 2089211)) (node (lf 87421711769747) (lf 531458844581576742) (lf 1144037465621479630) (lf 3244321)) (node (lf 87046201075363972919820304) (lf 4362584096) (lf 131407143526567) (lf 1695879))) (node (node (node (lf 900803497552822404) (lf 15302418532) (lf 900803497552822404) (lf 900803497552822404)) (lf 3288653833) (lf 1053962173398220994) (lf 1071986469257216176)) (node (lf 29139004465171) (lf 4362477615) (lf 6510288983) (lf 572024230268092478)) (node (lf 414348759850500108) (lf 106115288719541) (lf 123709622460577) (lf 3178821)) (node (lf 123708011454609) (lf 1153027619828400288) (lf 860261) (lf 123155503644696))) (node (node (node (lf 253969) (lf 15435874383) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 15906480269) (lf 2023635)) (node (lf 47832447049751) (lf 3557187619) (lf 6241869907) (lf 3187075)) (node (lf 6375596055) (lf 1126004372394033306) (lf 15369789603) (lf 3342673)) (node (lf 15235113123) (lf 13758931077) (lf 16040943787) (lf 139648446742556))))) (node (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (lf 6778298403) (lf 1468220762757857351) (lf 7315742821)) (node (node (lf 647215) (lf 15301640278) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 778319) (lf 1859795)) (node (lf 87421443301523) (lf 1482931) (lf 14967070875) (lf 3285391)) (node (lf 12819112095) (lf 69823350956079) (lf 1876069) (lf 3342685))) (node (node (node (lf 2483200005) (lf 125356405981236) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 119310502125765) (lf 69826438324327)) (node (lf 5435957257) (lf 1062946280693907620) (lf 15101206729) (lf 17114783927)) (node (lf 119309428072601) (lf 101167217918116) (lf 53332690001951) (lf 3195157)) (node (lf 35736342732825) (lf 12819292335) (lf 61029942616135) (lf 3187075))) (node (node (node (lf 4899020805) (lf 13893107776) (lf 4899020805) (lf 4899020805)) (lf 56628540203047) (lf 876635) (lf 16040927441)) (node (lf 1543675923) (lf 16040468655) (lf 1769668) (lf 999532)) (node (lf 14698127515) (lf 105015777091751) (lf 53332690051105) (lf 3309863)) (node (lf 123705863954585) (lf 141300197744825) (lf 9076843046387410583718) (lf 17046757502))) (node (node (node (lf 86321394720901) (lf 13422477384) (lf 86321394720901) (lf 86321394720901)) (lf 468400752076029960) (lf 5436448781) (lf 974947)) (node (lf 10182728842672787832836) (lf 11215908654132681342992) (lf 6510288969) (lf 9445881521099734106302)) (node (lf 10738704538) (lf 101717040857240) (lf 1153045214564843680) (lf 3342663)) (node (lf 2617548835) (lf 1613893) (lf 15638257865) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (lf 3020201989) (lf 1035941177349128326) (lf 7315693613)) (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 59926672416781) (lf 1827023) (lf 2023543)) (node (lf 711652314142883974) (lf 12282388643) (lf 6510321755) (lf 3227913)) (node (lf 14966579355) (lf 11732417495893667069982) (lf 486445941139456036) (lf 3318163))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 810742502000967812) (lf 128107668906181) (lf 16040943847)) (node (lf 2951695242168969035784) (lf 1433647) (lf 1728595) (lf 1040507)) (node (lf 972878685320454294) (lf 12349513892) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 53330676293661) (lf 17114325151) (lf 56631493189671) (lf 11543830572))) (node (node (node (lf 4899151881) (lf 126456722931776) (lf 4899151881) (lf 4899151881)) (lf 127005875298467) (lf 1794253) (lf 17248919761)) (node (lf 5570224147) (lf 12819226791) (lf 52232641372183) (lf 2089087)) (node (lf 981871590655615122) (lf 135802102669463) (lf 436900847076180000) (lf 3244337)) (node (lf 123705863938201) (lf 141300197695649) (lf 7047274597) (lf 100065759117336))) (node (node (node (lf 95118293049477) (lf 139651399532616) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 6241755149) (lf 1007667)) (node (lf 1237015) (lf 106114751766673) (lf 15101272265) (lf 9408965512754617893054)) (node (lf 2214846487) (lf 16845889691) (lf 6913040483) (lf 3260747)) (node (lf 11208532131) (lf 1459221259950268420) (lf 7449976939) (lf 109961632350236)))) (node (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 6778298373) (lf 40136939708425) (lf 15906726061)) (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 486415151055323148) (lf 53331750395921) (lf 974903)) (node (lf 13745439023113) (lf 1482805) (lf 53332555702301) (lf 3326221)) (node (lf 1318945) (lf 12953575599) (lf 128108474179749) (lf 3244397))) (node (node (node (lf 882795696314450053) (lf 12214517814) (lf 882795696314450053) (lf 882795696314450053)) (lf 1026919682631049348) (lf 8560226109437932765320) (lf 16040911023)) (node (lf 10805715081) (lf 7449485359) (lf 1794259) (lf 8523833435)) (node (lf 1269787) (lf 30239992635415) (lf 123710025195679) (lf 3244315)) (node (lf 53330676293649) (lf 1581121) (lf 4353900032388126785574) (lf 1597575))) (node (node (node (lf 110511187435657) (lf 1695939) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652230) (lf 1794243) (lf 17248690353)) (node (lf 945853788618670227) (lf 1450033) (lf 4353854988144777674774) (lf 572024230805094494)) (node (lf 51129505521685) (lf 9076626847213796245654) (lf 141302345490649) (lf 3277119)) (node (lf 106113677861009) (lf 1153027620231119008) (lf 860263) (lf 10201194520))) (node (node (node (lf 918820095555379332) (lf 15034081376) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745468587) (lf 14027432077) (lf 549504032302579762)) (node (lf 47830836387863) (lf 864788446912544912) (lf 123159866572952) (lf 17248821441)) (node (lf 4228112411) (lf 137451705614490) (lf 6913024035) (lf 3211601)) (node (lf 11476983971) (lf 13490495621) (lf 8255299691) (lf 123155772080156)))) (node (node (node (node (lf 2483101701) (lf 12080242740) (lf 2483101701) (lf 2483101701)) (lf 88255274414894044026257412) (lf 3837319124235667931144) (lf 15906480301)) (node (lf 1187857) (lf 130303739125925) (lf 14027432137) (lf 7986798679)) (node (lf 396334361072549896) (lf 29140413874196) (lf 1826911) (lf 3260687)) (node (lf 35736342749209) (lf 106115691372703) (lf 1044961022799544484) (lf 3285391))) (node (node (node (lf 1630343) (lf 139650191573046) (lf 1630343) (lf 1630343)) (lf 3691372583) (lf 647245) (lf 16040960233)) (node (lf 14027071633) (lf 7449600047) (lf 14497235140) (lf 2056427)) (node (lf 10671595675) (lf 531458844581576726) (lf 1008928926708908190) (lf 3277089)) (node (lf 88521357631641) (lf 35738289045536) (lf 135805726941351) (lf 1106006))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 7046832167) (lf 1679437) (lf 1153052362329948336)) (node (lf 15944596496389) (lf 4362477613) (lf 53332287348761) (lf 572022031244836926)) (node (lf 414347110381682700) (lf 101717107974297) (lf 141302345441441) (lf 3227973)) (node (lf 7084274890716363292816) (lf 1614019) (lf 7047258185) (lf 125354526933016))) (node (node (node (lf 385041) (lf 15436734566) (lf 385041) (lf 385041)) (lf 15772000427) (lf 1062963875027648652) (lf 2023603)) (node (lf 10256632915856673923090) (lf 3557187603) (lf 8255152219) (lf 3195139)) (node (lf 6375858207) (lf 1564735) (lf 15772475619) (lf 3227987)) (node (lf 8338730055520019054755) (lf 15369543813) (lf 15772442795) (lf 98967589650476))))) (node (node (node (node (node (lf 1335429) (lf 11543371820) (lf 1335429) (lf 1335429)) (lf 29140078338083) (lf 1468229558850879559) (lf 59930565189677)) (node (node (lf 1216014783430770704) (lf 15435874390) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1417261) (lf 909391) (lf 1859763)) (node (lf 100615582834835) (lf 12148170915) (lf 14698569883) (lf 3326211)) (node (lf 14966595743) (lf 69823350956063) (lf 59930162520101) (lf 3211615))) (node (node (node (lf 4630683653) (lf 126455917625396) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 128107668906183) (lf 69826438291503)) (node (lf 3288604689) (lf 1062946280693907596) (lf 14027399313) (lf 16577781943)) (node (lf 119309428007049) (lf 12349513906) (lf 69825498701855) (lf 3227925)) (node (lf 53328528777241) (lf 12819292319) (lf 57731273252903) (lf 3219847))) (node (node (node (lf 1677860873) (lf 12885606464) (lf 1677860873) (lf 1677860873)) (lf 10847144912193109418018) (lf 1486246157188972620) (lf 16040927409)) (node (lf 3422724115) (lf 11745452199) (lf 52232641470535) (lf 999516)) (node (lf 10671579283) (lf 105015777091735) (lf 53332690018337) (lf 3195179)) (node (lf 123708011454623) (lf 141300197744801) (lf 9076870068535266164902) (lf 85772107743256))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (lf 57177155076104) (lf 6241755205) (lf 974899)) (node (lf 10182836929063844724740) (lf 106114751783085) (lf 53332287234073) (lf 9445881521099733975230)) (node (lf 87971467575436) (lf 105565532897432) (lf 9445746397715736690848) (lf 3162443)) (node (lf 3422855203) (lf 55530505183301) (lf 15638241481) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (lf 6778363941) (lf 1646665) (lf 7315497005)) (node (node (lf 1695889) (lf 139653010145376) (lf 1695889) (lf 1695889)) (lf 59926403915789) (lf 1958095) (lf 1040503)) (node (lf 819742003734659206) (lf 12282388627) (lf 53332555816989) (lf 3178765)) (node (lf 12819095703) (lf 11732696719620923834398) (lf 468429893160960036) (lf 3342687))) (node (node (node (lf 11074117765) (lf 109963377180726) (lf 11074117765) (lf 11074117765)) (lf 1026919682631049378) (lf 128107668971721) (lf 17114718443)) (node (lf 9731940489) (lf 3288719403) (lf 6107619411) (lf 1007723)) (node (lf 972878684850667656) (lf 1499191) (lf 105785658228184424664121374) (lf 3227927)) (node (lf 35736342700049) (lf 140200551833775) (lf 61029808136231) (lf 12080701492))) (node (node (node (lf 9740205143287027277828) (lf 139650862661696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875364007) (lf 1925325) (lf 17248886993)) (node (lf 3025491222364862709779) (lf 16040452263) (lf 4353854988144777773126) (lf 69827243663455)) (node (lf 1286173) (lf 7010591510958326464662) (lf 436900846807679008) (lf 3309873)) (node (lf 106113677893777) (lf 141300197630113) (lf 57731273498697) (lf 105563317338136))) (node (node (node (lf 112710479093893) (lf 704591) (lf 112710479093893) (lf 112710479093893)) (lf 1342130966160048171) (lf 7315496973) (lf 811091)) (node (lf 30238247673875) (lf 12953460909) (lf 15101272217) (lf 17249067233)) (node (lf 4228128799) (lf 16845725851) (lf 7181475939) (lf 3293515)) (node (lf 11476967587) (lf 13758963909) (lf 7315742819) (lf 10469629980)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 44535120437257) (lf 130307900350637)) (node (lf 1695903) (lf 486415151055273996) (lf 53331750363153) (lf 8523800679)) (node (lf 18143619751945) (lf 29140480991253) (lf 6510321693) (lf 3162383)) (node (lf 18144022470681) (lf 12953575583) (lf 130307497435301) (lf 3342701))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 8560262138234951729288) (lf 17114718383)) (node (lf 11879456905) (lf 4228243499) (lf 1728659) (lf 17114816747)) (node (lf 1270064574955225115) (lf 34638307581975) (lf 140202833862815) (lf 3277083)) (node (lf 87045020344130017658339344) (lf 35738356162593) (lf 4353927054535982366758) (lf 13422878792))) (node (node (node (lf 684626317392527492) (lf 1597526) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288653861) (lf 1925315) (lf 1153052362330144976)) (node (lf 15944596496403) (lf 3288719405) (lf 1777753) (lf 572024230805094462)) (node (lf 51129505521677) (lf 9076653869361651826838) (lf 123710025179297) (lf 3326271)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 7047274569) (lf 13892780056))) (node (node (node (lf 918828891648401540) (lf 15301640271) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361732267) (lf 15906480325) (lf 2056439)) (node (lf 47832447000599) (lf 1466419) (lf 1794139) (lf 141304291655872)) (node (lf 6375596059) (lf 137451705548954) (lf 15504023779) (lf 3244369)) (node (lf 12013854883) (lf 125907571875973) (lf 16846266603) (lf 125354795368476)))) (node (node (node (node (lf 4630585349) (lf 13893009460) (lf 4630585349) (lf 4630585349)) (lf 99517413499043) (lf 3837319128084159971336) (lf 130307497500845)) (node (lf 2214731789) (lf 130303739125901) (lf 15101206733) (lf 7986798647)) (node (lf 396334361072533512) (lf 29140413874196) (lf 53332690034775) (lf 3293455)) (node (lf 53328528793625) (lf 140200686117047) (lf 1062975421309026468) (lf 3309935))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 6912598055) (lf 745549) (lf 16040960209)) (node (lf 14027202705) (lf 11879702699) (lf 1769682) (lf 2056411)) (node (lf 120407194837147) (lf 531454995955236886) (lf 1144036915530023070) (lf 3178789)) (node (lf 106113677910173) (lf 4362469408) (lf 9076870068535266394310) (lf 15033491552))) (node (node (node (lf 9887797112474236461060) (lf 17047249022) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288637449) (lf 5436448837) (lf 1153052362061512880)) (node (lf 29139004497941) (lf 3288702993) (lf 5973401673) (lf 141304358756543)) (node (lf 88521223397517) (lf 106115288719513) (lf 1153045214564909264) (lf 3342661)) (node (lf 8265006124671624773776) (lf 1630403) (lf 860233) (lf 126454038577176))) (node (node (node (lf 647185) (lf 17046683727) (lf 647185) (lf 647185)) (lf 11745452195) (lf 1695823) (lf 2056419)) (node (lf 10256777031044749778962) (lf 3691405347) (lf 8255168603) (lf 3227907)) (node (lf 3468267126628559306774) (lf 35738356211759) (lf 15504007331) (lf 3277139)) (node (lf 1351717) (lf 8412634141899923931268) (lf 16846250155) (lf 100067101294636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225e41a84db106d 0x1f6244cc3f30979 0x219a44dc4db09d2 0x219244ec88309be) (w 0x227444fc4db09ca 0x143c28f854c913b 0x1344339833c8a1f 0x3ec29283811143)) (q (w 0x3dc26e84d29147 0x19c419d48a58d42 0x52453c2410b66 0x70404d445788ae) (w 0xdac15348a983a2 0x22b611385e89157 0x1c1e00087090e0d 0x1b12457c2d50771))) (q (q (w 0x1e8c3b548b18c06 0x22ce00084470dfe 0x1bfa45ac2f90635 0x1c6237fc0010e02) (w 0x404386fd0f4e 0x1400782308e03 0x22e6107858c916f 0x12e434548bb8ada)) (q (w 0x22fe0d683ba917b 0xeea460c4a90ac9 0x84c18c48c38366 0x229e34f88a6918b) (w 0x231e30d82270b35 0x26a464c2410675 0xc62465c1c703b6 0x1a406048cd8432)))) (q (q (q (w 0x23461058318919f 0x1532469c1ff0631 0x1c2439048d58a2e 0x1c863b28709810e) (w 0xcfa46bc0690555 0x236634f85b30ce2 0x21aa46dc03f0239 0x75c04d48dd8baa)) (q (w 0x238625b84be91bf 0x16ca471c4e310c9 0x62c28548e58482 0x23a628e86d491cf) (w 0x1532475c1a5077d 0x17415548ed8a46 0x23c6184832691df 0x23ce34284bb0b39))) (q (q (w 0x43247ac3e50981 0x23de1a88355031e 0x111c38c87a70ed1 0x6340a648f9810e) (w 0x23f62f3882491f7 0x23fe42581d91115 0x15a2480c4b701a9 0x1a1425e4903894a)) (q (w 0xfcc483c599120b 0x15b42e6858e9213 0x243629a850a9217 0x8c23a3c7a70e8d) (w 0x764095490f83de 0x244e25a84be9223 0xdd248ac3070649 0x122c21c49178732))))) (q (q (q (q (w 0x61404d44398912 0xd5a48dc2c31233 0xe5c04d491d8cfa 0x248617c833a923f) (w 0x1a9437249238d2a 0xbe418e4925873e 0x24a61f9859c924f 0xd4c495c67706e9)) (q (w 0x24be25b84c0925b 0x24c6356860d0d89 0x1b5a499c6bb06f5 0x87c19549358706) (w 0x24e62bb8598926f 0xa9249dc2c90135 0xe4c1a9493d84f2 0xe841d1809a927f))) (q (q (w 0x129427985689283 0x251634284be9287 0xa4414b85f104e1 0xa5e278812a84e3) (w 0x24ea2f8c3a906a5 0x24ee1ba8379030a 0x247a4a3c5230db1 0xe9c496491f872a)) (q (w 0x116a4a4c30b027a 0x734095494b828a 0x253e13c8378929b 0x25461d583ad0135) (w 0xdca4a9c13d0325 0x1da42234955874a 0x25662bd859a92af 0x16624adc1411201)))) (q (q (q (w 0x9d44aa495d87e6 0x4f41d3837492ab 0x25864aa809b12bf 0x21224b1c66d0d8d) (w 0x163a4b2c1cb039a 0x19b436c49678cd2 0x198c36d49698cce 0x29420c46db8dba)) (q (w 0x17cc2c546dd883a 0x1ab4362496b8bda 0xdd428286ec92db 0x25c62b6858c92df) (w 0x1bee37d8767088d 0x25ce05d82c50135 0x26a4bac4a90acd 0xbac04d4977894e))) (q (q (w 0x19fc372497985e6 0x14c1fa843692f7 0x184c2bc859892fb 0x26061c183b892ff) (w 0x15a24c1c1950775 0x26a4c2c6f503b2 0x15f42df49878212 0x178c2ce49898c5a)) (q (w 0x1c8a4c5c57707e6 0x407286f90f4a 0x263e05d809a931b 0x264638e879d0ea9) (w 0xc924c9c0870722 0x265e1b08995860a 0x8be11780070469 0x8d6185839306e9)))))) (q (q (q (q (q (w 0x266612085d704cd 0x1afc4cdc1890299 0x266a4cec37306e2 0x266e345837b096a) (w 0x98a4cfc99d06b1 0x1b124d0c5d10482 0x23224d1c58d0cd2 0x71446f48c98d3e)) (q (w 0x1b24334858c91bf 0x269e1fb859c934b 0x26a602684eb0235 0xaaa4d5c2410b69) (w 0x1c143b649ad80e6 0x1db63c18705888e 0x167a4d7c20d04d5 0x1a4444a49b187f2))) (q (q (w 0x26d6026811e9367 0xdf41a849b7834e 0x26ee0d283ba9373 0x20f23b5c76b088d) (w 0x17842cd49bd8d2a 0x270616e826a937f 0xefa4e1c2270655 0xf9420e49c5835a)) (q (w 0x272616e83be938f 0x21a4e5c56d0b61 0x139c4db47198e32 0x2736311865c936f) (w 0x273e17682e70135 0xcf24e8c4030b69 0x249a4e9c0f70d42 0x3bc38049d58426)))) (q (q (q (w 0xbe418c49d781e6 0x15cc2ba88b293b3 0x277634484c093b7 0x1a2419549df8652) (w 0x1af411a49e18982 0xd4c166891893c7 0x125c20f491986aa 0x279e27684c493cb)) (q (w 0xcfa4f4c67b0979 0x180c36549eb85f2 0x27be182832a93db 0x111a4f8c0df0635) (w 0x145c36347718ee2 0x27d627a84c493e7 0x27de351857f0d15 0x27e635186330b7d))) (q (q (w 0x46a386c7a30e19 0x6542a849fb81ee 0x27fe1be833a93fb 0x133a3aec7a30eb9) (w 0x1be40004a018cde 0x7240b546f98f4a 0x1ab436c4a0380d2 0x12bc28f84ce940b)) (q (w 0x28260a08164940f 0xaaa505c5fb0509 0x258c18d4a0d8c36 0x28462bb89f8941f) (w 0x1662509c6ad0d8d 0x276441b4a158bce 0x28664b188d0942f 0x197a50dc9630631))))) (q (q (q (q (w 0x1ba250ec48f0912 0x26a374c6eb0cee 0x2762375c3af0762 0x177c3db4a1f8416) (w 0x23762ef88dc9443 0x288e1ce839b0135 0xd5e1be80ed06ad 0x26ca512c0ed09a1)) (q (w 0x188c36b49b38d1e 0x4a2514c37d144f 0x7fc4ec4a2b820e 0x28be17c88c4945b) (w 0x197a518c19507ad 0xf5a519c5e50c66 0x1f1448f4a358732 0x197251bc37d140a))) (q (q (w 0x1a40b04a398c3a 0x233e25388ce9477 0x281251ec2f91191 0x84c4074a3f8a46) (w 0x26f634789bc9483 0xdc61bb868306e1 0x25ec4fc437784ea 0xd941e8497b8c66)) (q (w 0x29162f2883a9487 0x134a523c4cd0b69 0x1e7438e4a49866e 0x26464c880868e3b) (w 0xfc0954a4b871e 0x1c5c3d28738949b 0x293e04381b70e73 0x133a528c23903d5)))) (q (q (q (w 0x21a529c54b0822 0x18cc32c47398e72 0x28344454a558de2 0xc4450586e4941b) (w 0x4f41b883750cfa 0xe6417586f112f2 0x14a447c4a578d76 0xd941ed4a598a56)) (q (w 0x29761cc86e894b7 0xdca52fc14d06e9 0x295c51a4a618cfa 0x299630d85a094c7) (w 0x1b92533c2130fb9 0x9f41b94a698c5e 0x29b61858a6b8d7a 0x29be34286810c01))) (q (q (w 0xd62538c0170dfd 0xe401d87c50d4a 0x29d6227828494e7 0x18a43b487a70f31) (w 0x9ec0fe4769888e 0x233e02a88ce94ef 0xdca53cc6bd06e5 0xba404d4a7b84f2)) (q (w 0x19243744a7d85e2 0x184253fc5370aca 0x111c3b387a50f22 0x1e4635686c28ecf) (w 0x7f2540c6710b19 0x4841ac4a838af6 0x2ec48d412186a2 0x2a1631185b29237))))))) (q (q (q (q (q (q (w 0x99a543c27b0549 0x158443a4a898482 0x1bf637e80009517 0xcfa546c6790b3d) (w 0x26441c64a8f81ee 0xbec10886fe9323 0x1aec3764a9185fa 0x28d254ac6a51527)) (q (w 0x1c740434a978de2 0x2a6637a87f48e3b 0xf6254dc56d0b65 0x252a54ec39f0de2) (w 0x1eec3da839314da 0x12342448a8a9297 0x282e1658a0a9517 0x18ea02dc03700b5))) (q (q (w 0xf7c205463b891e 0x10361ef840c8817 0x14f229dc48d0a75 0x123429f453d891a) (w 0x160e1f185828a7f 0x9421ffc3dd07fd 0xec12942518076 0x95601d825484a7)) (q (w 0x432087c039021d 0x1224255410d8072 0x15e01b80568957 0x25ca02cc03700b1) (w 0xea454a4973891e 0x126e240849a952b 0x14b2297c4850a5d 0x1214298452d890a)))) (q (q (q (w 0x18a624386288a63 0x18aa24cc4810931 0xc2c4aa462b890e 0x25c62e6897092ab) (w 0x2a5a4bec4f112f9 0xc2c4964a9785de 0x2a7e2e888ba925b 0x1da24b7c6bf12dd)) (q (w 0xbbc52b4769890e 0x228e35088a294af 0x267a4b0c30b12c1 0x2a5c531499f8616) (w 0x294e26c8a5294c7 0x21a000c7030001 0x1c5c04347038e36 0x21e38f80868e2f))) (q (q (w 0x12ca223c76f088d 0x1df4259471b8efe 0x1c5e3d287168967 0x1c92388c7a70e21) (w 0x1e9c3c9471f8f4e 0x1bf63d386fc8e4b 0x1d8a3b7c7a712ad 0x1e8c39347638f46)) (q (w 0x1cbe3d1872e8e4f 0x12ca3a1c7a30e85 0x1e7438944b38f46 0x1de63ce87788e27) (w 0x21a000c79d0001 0x1e3422340878f1a 0x1c563ac8714888f 0x1cca395c7590e55))))) (q (q (q (q (w 0x1d643ab47338eb2 0xf8e1f180148eaf 0x521eec3dd0029 0xf8400a444b8896) (w 0xf7e1ef801487c3 0x5222ac4550029 0x215400a475990a6 0x1dfe42880148efb)) (q (w 0x523c6c8030029 0x216c00a479390be 0x1e8e3f580148f3b 0x523d2c85d0029) (w 0x206400a47a790ae 0x200e41f80148fd7 0x5240cc82d0029 0x216400a47d18fa2))) (q (q (w 0x46008845a802b 0x116a004c00908b5 0x1ed422d40138026 0x1016241840488b7) (w 0x1022203c483080d 0x1eec3be44098906 0x102e245840a8efb 0xf7a206c48b0819)) (q (w 0x1ee43ac43df807a 0x116e3dd845a8eb3 0x1e323bfc7b70efd 0x1f143c9478d8f5a) (w 0x1e763e0879c8f27 0x1e923d1c7ab0f45 0x1ef43d347a58f86 0x1eae3d787ea8f4f)))) (q (q (q (w 0x20623dac7b31005 0x1ea43e847eb8f62 0x563df80148fa3 0x1ed2401c6f114c5) (w 0x211413c827d0022 0x2066422827d0012 0x186c00980090465 0x20b615382a30c2a)) (q (w 0x9d413c877d0135 0x21461ee84c2907f 0x2202429c6890622 0x21561be8399147e) (w 0x171a42bc14b08a9 0xcf22e1c5c30cf2 0x84c3fb485985f2 0x217634484c290b7))) (q (q (w 0xde242fc10f0251 0x1abc3b549578622 0x1b2c36285110a32 0x26c09e8370947f) (w 0x51c06a4a63923e 0x41618984b7020a 0x19d254bc3131201 0x1c1438d87070ae2)) (q (w 0x2a8629085230ee2 0x298a495c67d1255 0x2432551c2e705da 0x243625a86bf0292) (w 0xdca552c6bb122d 0xc2c1d48aa78d76 0x1afc42b83749553 0x2ab623b84c29557)))))) (q (q (q (q (q (w 0xa9c557c4790985 0xbf437f4ab1955a 0x1afc11a4ab385f6 0xc4422a4ab5828a) (w 0xea449944558626 0x15e434549338616 0x13a427287d2956f 0x1f6c27588669573)) (q (w 0x13ac3ec4abb9572 0x238c3e94abd89be 0x13ac43648e3957a 0x136c4384abd8fc2) (w 0x2a2e26b8a8b157f 0x2b0644784db1111 0x1f6a561c6bf0a15 0x2b1644d888309c6))) (q (q (w 0x2b1e41b84e90f99 0x2b263e884e30f4d 0x2b2e43184e510e9 0x1f5a55fcabf10e9) (w 0x42566c87509d2 0xf5a567c31314d6 0x4a568c2ef0dea 0x94a569c27914f2)) (q (w 0x19dc353837304f2 0x2b56185834f06a6 0xf4417389cf0212 0x1582173c39306be) (w 0x12fa56bc5690dbe 0x3440874ad98d02 0x176c4454adb8312 0x145c0d6815895bb)))) (q (q (q (w 0x1a8c31c85be95bf 0x2b8e107826a95c3 0x1c8624187210811 0x2b9611c820104cd) (w 0x275c11e82d704d1 0x2ba611c89d695cf 0x2ba2575c0f7108d 0x443d14ae9847a)) (q (w 0xb741dc4aed8026 0x44009878c95df 0xc1c10f832495e3 0x21c3cf862895e7) (w 0x4400487b495eb 0x243d54af78026 0x2bc257cc0130022 0x1041334af18012))) (q (q (w 0x46402389d695f7 0x6c408f4afd823e 0x149c47c4aff808e 0x7cc3454b018a42) (w 0x2c162b685b49607 0x2c1e34f82410ba2 0x2c263818763080d 0x94a4a3c699128d)) (q (w 0x443f54b0b859a 0x2c3641980130012 0x2c3e0d981a50fe9 0x9ac588c1ff0651) (w 0x207c57c4b138606 0x126437d877295f3 0xe141c38702962b 0x2c661058320962f))))) (q (q (q (q (w 0x2c6e20086230b7d 0x2bb2520c20b1481 0x172443e4aed8012 0x2bde4228af6963b) (w 0x2c7e11b80ed06b1 0x98c2b582370b81 0x178c2cc4b218b1a 0xfc450a4b2387e2)) (q (w 0x2856248854e87e3 0x153a592c2371535 0xe744bc4b278932 0x2cae112832c9653) (w 0x2cb624384850da9 0x1b62597c7390375 0xef2598c16f02e2 0x98a599c2e3035e))) (q (q (w 0xa41354b3585aa 0x12142a74b378082 0xf8c3454b398902 0xc0c1b34b3b87c2) (w 0xc9a59ec32b065a 0x16d259fc30306b6 0x1341334b418aea 0x2034113888a9687)) (q (w 0x98c00e8268968b 0x2d260bc8118968f 0xd6c1924b4b833e 0x8142c64b4d8606) (w 0x2d46559876a969f 0x2d4e1c583890e31 0xf5a5aac1b3077d 0x12942b24b5785aa)))) (q (q (q (w 0x11c0d1811e96b3 0x2d7616f826a96b7 0xd4a5afc2dd11d5 0x1a94181835b073e) (w 0x2d8e039847c96c3 0xeea5b2c1a70231 0x1b401a4b67833a 0x10410a826a806b)) (q (w 0x2dae2bd859e96d3 0x8725b6c1af0e05 0x2ba419e421d8e7e 0x8e4131473f8676) (w 0x29fc4bc4ae98402 0x1044d74a7f87ae 0x2dbe57486ff135f 0xd6c1ed8b2907a9))) (q (q (w 0x2d3e2b88b4e9653 0x152a5b8c11504cd 0x107a5b9c481090a 0x1db428d4b75809a) (w 0x2dde0f486748edb 0x4725bcc04d0839 0x224a5bdc19f01e6 0xefa5bec88b0dde)) (q (w 0x47a5bfc2e3035e 0x1d3c1724b81814e 0x2e0e10186fc8e9f 0xc925c2c5ed12d9) (w 0x9342e04b87844e 0x17945c4c6a70afe 0xb6c1c283b89717 0x2e3e16e8b54971b)))))))) (q (q (q (q (q (q (q (w 0x1bfa5c8c33704d1 0x1b8a5c9c76b0ae2 0x8725cac62f0d6e 0x19bc2da421d8df2) (w 0x2e6615a8768972f 0x2e6e15d82b504c5 0x5aa5cec4f91409 0x15bc45c4b9f80d2)) (q (w 0x2e8e2bb88c69743 0x1ba25d2c6230da9 0x284c44a4ba786fa 0x2eae03b816a9753) (w 0x1a2a211c4230cad 0x1e325d6c4b90612 0x89c5324baf8456 0x2ece16782509763))) (q (q (w 0xf6a5dac60d1171 0x2c6c36a4bb785de 0x1b5258dc699099e 0xf5a5dcc6990a46) (w 0x1a6c36c4bbb85de 0x2efe3568bbd8706 0x2f061f989050b39 0x28e617884a31471)) (q (w 0x23224d5c69f1355 0x26ae2eb89ab0ce2 0x1bf25e1c0f70681 0x1c025e2c2ff0602) (w 0xf725e3c0f501e2 0x7f25e4c30d061e 0x12c44594bcb8506 0xd741aa4bcd895e)))) (q (q (q (w 0x181c5d04bcf8606 0xd4c12789868c0f 0x261e1af8a2306a2 0x47a5d0c66d0dad) (w 0x12fa5e8c04101ba 0x2f562778bd38d12 0x24fa4dcc2371371 0xe0c19e493f8616)) (q (w 0x7d41424bd785f2 0xc4c0a0837497b3 0x29ee1888a7a97b7 0x2f625eec21b0639) (w 0x127423e4bd9858e 0x1bf43b0840497bf 0xb3416786e497c3 0x5e439880fe97c7))) (q (q (w 0x2f9619f833b0002 0xe045f3c1a10775 0x2fae1fe83dc97d3 0x10825f6c4f10981) (w 0xc1c5f54bef809a 0x2fae19489df0612 0x23e24d5c4031355 0x9045474bf188c6)) (q (w 0x2fd60d983bc97e7 0x13525fbc4030b61 0x84c4b84bf98802 0x26de06f89b697f7) (w 0x198432b82c50c75 0x274c33984d0858b 0x130231dc0f709ba 0x1ad436a4bfd87ea))))) (q (q (q (q (w 0x30062be868a97ff 0x23e2601c66f0b61 0xfa45594c058d6a 0x30163598c04980f) (w 0x302638b870f00bd 0xd62605c1ff0655 0x303618686a7049a 0x3f2607c0271319)) (q (w 0x31407e4c118e5e 0x30560d388d49827 0xd5e1dd83570239 0x2a461908a910635) (w 0x23e260bc3e50985 0x131260cc385070e 0x84c2c84c1b87e6 0x307e302876a983b))) (q (q (w 0xc6a610ca810631 0x1c0c37e8ab301b2 0x4341ac4c238e32 0x309e0708ab2984b) (w 0xc82614c3210632 0x2e6c3154c2b81be 0x30be334858a985b 0x30c6292851f11f1)) (q (w 0xb8c619c1b5077d 0x30de0da88f8986b 0xee41df8be906fe 0xdf40ca83d09873) (w 0xcec12b83189877 0x30fe286876a987b 0x310636386c508d6 0x1434621c6b10d8d)))) (q (q (q (w 0x311e0e5812c988b 0x592624c5ed1165 0x310c61c4c4b95b6 0xbe461e83b8989b) (w 0xe0c34d8920987b 0x31465e2833e989f 0x4725c8cb910239 0x19cc2694c5381ee)) (q (w 0x15fc166825098ab 0x18cc4bd89f90b8e 0x315e5e287188b8f 0xcfa62cc239067d) (w 0x138420184d30ce6 0x1c0262dc69f01ee 0x14ba62ec23d0472 0x67c08e4c5f8f0e))) (q (q (w 0x318e104831898c3 0x319607080d90df9 0x319e35786090d89 0x142a634c66d13a5) (w 0x2e5c267413f827e 0x294050854e98d7 0x1b8c0c886e4814b 0x30e2636c6330d46)) (q (w 0x3132637c50d0a26 0x1b1c36586af0c1e 0x2842626cc6718de 0x7c1f64a118bc2) (w 0x31c62b5859e98df 0x25de5198c6d12ed 0x1342639c1bf0135 0x15f42e04c758cd6)))))) (q (q (q (q (q (w 0x73c6394c778c5a 0x2e8e2f08ba298e7 0x163a63cc2090dfd 0xc6a63dc3190ce2) (w 0x2acc37e8c7d81b6 0x231263fc2090436 0x137c2044c818ce2 0x16ca20dc4210836)) (q (w 0x1c0a641c2b50562 0x5f438147438e86 0xacc2a8854d0156 0x4cc0c1812e990b) (w 0x32260be854e990f 0xfaa645c5171435 0x24923adc6f90eb6 0x1a9c4c34c8d8c5e))) (q (q (w 0x147e28f8a52930f 0x294e18c866d0d89 0x324610c8c8f8c1a 0x1b142888519183d) (w 0x19b417d89630dfe 0xc8418c80db01c6 0x310e2888c42983f 0x145c649c0df141d)) (q (w 0x325e0be838c992b 0x2e4a64cc6810985 0xbe44664b938ade 0x183410c8c209937) (w 0x1abc30286c48433 0xbf406c831c993b 0x13b4481431d8426 0x327e1b083269207)))) (q (q (q (w 0x88c48a4ca18612 0xb2416681fc922b 0x134273811e9947 0x263e0c0898e89cf) (w 0x148c2d886690da9 0xd3a652c4030d32 0x1fc4576434f923a 0x247618283748fe3)) (q (w 0x8ca576c6ad13e5 0xd52653c005001e 0x1722654c30d049a 0x1b9a655c57d0c5a) (w 0x47a656c5330d72 0x1312657c0e10086 0x109c2e44cb189e2 0x62408644278b82))) (q (q (w 0x123c24686e28313 0x1c6429386d89967 0x289265ac69b16a6 0x18dc3724cb78a3a) (w 0xf4a65dc3a11973 0xb241424cbd8726 0x330650586ec997f 0x1a5c1c286270dad)) (q (w 0x62606881889987 0x130a5cbcb9709a5 0x6244994cc58d0a 0x69c28b8550998f) (w 0xe401d83549993 0x1b8c0c8853c86ab 0xe846394ccb8dca 0x1b92666c3db07a6))))) (q (q (q (q (w 0x1b52667c6bb0752 0x19ac2674cd18d5a 0x22ca669c523128e 0x108266ac3e707d2) (w 0x32746204cd7892e 0x173c2b689d099b3 0x336e0a0816893a3 0x154266ec4970a9d)) (q (w 0x2c1266fc497036a 0xf420545cf8b9e 0x23de1aa88f68817 0x2c161c9830b06a1) (w 0x134a670c6790b35 0x32fc1bc4c039806 0x3c00284591556 0xa120a5c14b0626))) (q (q (w 0x2aae1ca837903de 0x19c019829d08f9 0x32fe33d84be80cf 0x220400980110f25) (w 0xfa410d858e99c7 0x12c022870099cb 0x33a61208c5a99cf 0xc6c18c80e31705)) (q (w 0x33ae237815a9707 0x2d9607b84dd16c9 0xde2676c01b1319 0x2d402c4cef84fa) (w 0x321e643810e99e3 0x19d42d985f50c55 0x11c0208c568beb 0x33ce0fa825298af)))) (q (q (q (w 0x338e440800919c5 0x1b467ac1410f25 0x2a1a67bc16b02ca 0xf42064a878442) (w 0x2bc64048af0881b 0x32fa570c57d15c1 0x18641f84cf989de 0x2c8e2bb8b2287e3)) (q (w 0x2f2a67dc3090655 0x15dc4df4bcb8622 0x32ee3788cba937f 0x2a1a0a5c6bf0295) (w 0xc4c4294a878c2e 0x25ee351897a90a7 0x2b4a48cc3551231 0x1fbc47c4ad38622))) (q (q (w 0x33fe43f88f899fb 0x300a2e3c6a30b8d 0x12145804c038d3a 0x2d2e2748b4a9603) (w 0x2f0a52cc48514b1 0x1a8431d4bc38d42 0x228635088a08c77 0x334a618c4851861)) (q (w 0x1bd453f4cd38d32 0x321659c8c8494ff 0x2a8228fc4af0a3d 0x123c2e14aa1890a) (w 0xf42e14d018916 0x16045e54d038076 0x52e005814a9797 0x34161f984f11209))))))) (q (q (q (q (q (q (w 0x1a142cc4d0792ba 0x342e0a28ac29a13 0x9f430a862d0c01 0x343e0a281689a1b) (w 0xcfa5ebc69b17ad 0xbe434f8d118482 0x2b8e2ee8ae29a27 0x102268ac9691191)) (q (w 0x1ce40dc440981ee 0x1ce61af83528373 0x345e10882030dfd 0xc8418c8c2719b1) (w 0x182c28688f8984f 0x1ab464e896d0d8e 0x346e28986ca9a33 0x17445da4d1d8c16))) (q (q (w 0x224c1c188389a3f 0x1c7439881029a43 0x73c032816a9a47 0x29e62fc8a7880cb) (w 0x176c45d8a4513e9 0x1ba245dc3cd0cbe 0x5141ba4a458a7a 0xa8a693c6bf1a4b)) (q (w 0x184c2cd4d2984ea 0x255e35e89569a57 0x2f6c1b982830fd5 0x247c14083709a5b) (w 0x29a635b8a689a5f 0xf942158bef105d 0x2502215c4910b96 0x34c61ed83d505e6)))) (q (q (q (w 0x34ce1ca828106e5 0x47269ac0870f3d 0x34e60d88d37808e 0x34ee36c82bd0da9) (w 0x333469881bf12f1 0x4f40b24ccd8de2 0xa0442e83729a7b 0x5ac018891f0d7a)) (q (w 0xa0641987b10136 0xa0458685070985 0x34f40b5803102ca 0x130a140c16b00ee) (w 0x88c19540d381a6 0x9fc64c83729a7f 0x50404d87eb0622 0x1ec4419891f027a))) (q (q (w 0x5ac037847902ca 0x180c4b642818502 0x1ab44a388349933 0x14741be8a049a83) (w 0xbcc37a88c107ae 0x35061be8d409a87 0x51458686bd1a59 0x1ec44298d411a5b)) (q (w 0x5ac035883700ca 0x350a032c28102ca 0x1b341408065137a 0x194401883c80cb) (w 0x2c32032c7b11066 0x514140c61d0c2a 0x247c03481671156 0x19417787b11066))))) (q (q (q (q (w 0x34b64298d2c9157 0x5ac039806d02ca 0x19603288ab0f62 0x5140af8281054d) (w 0x20f2140c27506e2 0x29e433e8cbb12da 0x22ea455c6030d7a 0x83c4b8883b0c6a)) (q (w 0x3334498883c9177 0x11dc23988391176 0x180c4558b0d0c32 0xa043ff81d30396) (w 0x20cc63981bf12f2 0x22ae03281450f62 0x27d445dc5e71a11 0xff46964ccd8986))) (q (q (w 0x324441c8ccd07f2 0xc141934d2d8f62 0x72c69688151a83 0x25e414087ff03a6) (w 0x1ec44198c73037e 0x2912696c8ab00ca 0x10bc4fa4a458c6e 0x197432c842b098a)) (q (w 0x20d2215cac70f9a 0x20dc21586231772 0x20f435681cb12f2 0x20cc6398145148a) (w 0xf340df81d30f62 0x10be45580651a5a 0x11ce32f84730cb1 0x2172455c6bb1975)))) (q (q (q (w 0x1fac0b48a458062 0x1ec4419893b17b6 0x2c34556842a958f 0xf3456386810d7e) (w 0x73c69781d30396 0xa041b8827f1416 0x31cc21781bf12f2 0x10ae3d8883300ca)) (q (w 0x33341fc803100ed 0x32444b688390c06 0x10ac6a0881502d2 0x10bc49588ab107a) (w 0x73c63982810ffe 0x20cc3d881bf12f2 0xa0603281d30396 0xa02215c3fd10b9))) (q (q (w 0x20cc03281cf123e 0xe541b840658f62 0x10be1cc8aa68503 0x2a9e37e8741048d) (w 0x253a563c0a3023d 0x253e0a286bf08aa 0x1da696c0e31565 0x34be0b281690162)) (q (w 0x34e408d8c650e31 0x19bc36984ce98cb 0x137c46485b50b6e 0x175c12084030d42) (w 0x279602589e49a87 0x4a6a2c6630d89 0x18744164d478c3e 0xa84300482d854e)))))) (q (q (q (q (q (w 0x25841d98ca305a2 0x16044ab86bd0316 0x1a4009891f12a2 0x1c4a7831100e6) (w 0x274a150c279001a 0x185c6a342d185f2 0x328e356894692af 0x26c6110861f1361)) (q (w 0x1c4a78a7d1059 0xde40c582a1001a 0x351e188827906e6 0x4ac099834715b5) (w 0x246c161809b016e 0x275441d40b78316 0x24dc48d882c9a93 0x253c13c82a10622))) (q (q (w 0x351a6a5c00d000e 0xa846a5816706da 0x2ac2150c311126e 0x16326a3c68114fa) (w 0x351c5694d4b83fe 0x29ec0068007129e 0x9e41508371027a 0xa8634a8c3c800f)) (q (w 0xcea4a7c4670ed1 0x992332c6710cca 0xce2132c2bb056a 0x209a19cc3410cce) (w 0xa9a1a0c8910426 0x482569ca7d0c3a 0x2092090c98f0582 0x25b44404d478bb6)))) (q (q (q (w 0x21d428b87f09a9b 0x114c22481d90396 0x1a8c6594d4f88a2 0x25b444086bb1967) (w 0x944680864b1aa3 0x9e443e86030132 0x114c22485850c42 0x17845ec8d008c43)) (q (w 0x35326a9c4530c36 0x3556247848d152a 0x354c43c86030c42 0x3bc19f462190fa) (w 0x123c52e4d538602 0x355e6a68a5d891a 0x180c4f78bfb103d 0x356630d8879053a))) (q (q (w 0x18826adc6f11a99 0x180c6ad46219ab2 0x30226acc6031aae 0xdfc106815708da) (w 0x1b2c419809f02de 0xefc1dc8293052a 0xb743568881152a 0x11fc246848f0d8a)) (q (w 0x11b61be83b882af 0x20246ac81571089 0x55e13686030c42 0x25b41be86e91101) (w 0x1886246848f0772 0x328a549c37d1525 0xb8447c4c0986fa 0x356e062833e9ab3))))) (q (q (q (q (w 0x22026aec39f0dd1 0x123424786ad152a 0x29763788a5c9abf 0x26026b0c21304cd) (w 0x29744404d6385ba 0x31344194d6592da 0x1bbc43a86c51abe 0x28746a682dd08fe)) (q (w 0x20246b2884505ea 0x180c04c808f0c36 0xdcc12089fe943b 0x19b43558d5f1066) (w 0x207c18286910d8a 0x9424ffc9710426 0x27e4680857f1aaa 0x326444089ff10fa))) (q (q (w 0x55c301848b0132 0x21c250eca1d10f2 0x16fc33b837310aa 0x123c12881f903ee) (w 0x3404347848b0132 0x12342478d5c83ef 0x355611b85c883f3 0x359611284b70ef9)) (q (w 0x21f26b3c69310e1 0x55c3018d5113fe 0x55e43c8a1d0c96 0x2112310c2dd0c41) (w 0x186c40486211aae 0x180c50e864b02ae 0x251c61d854c82af 0x353c1e846218a46)))) (q (q (q (w 0x1ab44a3837d0c42 0x22044ffc8710c43 0x21d41af86510de2 0x353c1ea4a1d957e) (w 0xd7c6518a1306fa 0x21c40fc888110ea 0x7642b24a1d943a 0x12242468a1d0dea)) (q (w 0xc961818324943b 0x7fc1058b4d103d 0x179c431804d04d6 0xb544b6860d10f2) (w 0xbbc40481f91102 0x28743eb85cb0dea 0x55c24786f50cba 0x138c43841f98912))) (q (q (w 0x14342898b509877 0x11fc50c88d118ce 0x353e112877c96a3 0x123424786f11ab9) (w 0x355e07083209aa3 0x26426aec20b16a2 0x2d2e23f8aff1696 0x1dba6b4c47f1321)) (q (w 0x17943ba887d0c4a 0x144c02688630932 0x15342a7811d0a1a 0x11fc6b4819f01ea) (w 0x345c1354d698a46 0xe342a787530156 0x35a403d80470362 0x2d2c06c85230b96))))))))) (q (q (q (q (q (q (q (q (w 0x357c6518cd11a76 0x22042918b3f103e 0x21d443886931aa2 0x28743eb8c3b03f2) (w 0x1f5a0fcc845065e 0x9a40ff8c57132e 0xbe4198881f04c6 0x1343eb4a1d88fe)) (q (w 0x207c2f3899710c6 0x7fc107820b10f2 0xb542e5826304d2 0x21e25a5c2ef1012) (w 0x90443e85e11262 0x220417788091696 0xd844ff4d5194ba 0x35a602687d713ff))) (q (q (w 0x27bc3f881411a9d 0x148c42a8c1506ea 0x15fc5da880910e2 0x123c2e4856b0cfe) (w 0x122c22884530892 0x297444088330d2a 0x1f5c18285411596 0x12c453883fe90ab)) (q (w 0x34e426884c10e06 0x21c427a852301ee 0x1f5c5bd88550cf6 0x11fc2248d6913fe) (w 0x297444088330d2a 0x1504565886310f2 0x1d9420489e490ab 0x2dec3838c5d18ca)))) (q (q (q (w 0x11fc026831d01c2 0x275411e82410472 0x12c4672898c8813 0x148c19b84d10cde) (w 0x307c2048871128e 0x215440f89d50426 0x179443c88631596 0x90411e887d0bc2)) (q (w 0x1a5423f82370472 0x354452e88810d5a 0x7e441985410b96 0x1c7c0724409908a) (w 0x11402580c5196a 0x35841098c1f067e 0x1ab423f82f913aa 0x18861b086208e3f))) (q (q (w 0x179443c871f10c5 0x4442e586950bc2 0x215626585b48e3f 0x179c43c856d0cea) (w 0x1c7c43e8d4310c6 0x188440f82f9067e 0x1a5426d89470712 0x297444086ad0b96)) (q (w 0x327a310c8451aa2 0x1884438471f860a 0x46a310c1f91066 0x315c5e28267004a) (w 0x34e41c4838b196a 0x275623f833f0672 0x2b344ea80f710e1 0x1ab420486210fae))))) (q (q (q (q (w 0x21142e58a5d1102 0x15040fc88330d2a 0x21f41208b4a8813 0x3532310c8330bc2) (w 0x83c4d0887d1966 0x20cc31088790c1a 0xbbc40482d50dea 0x8dc1208b1c8c43)) (q (w 0x19dc33f848b091e 0x197441986211696 0x7e420488750dea 0x21140ab8489091e) (w 0x6d40d08d1883f3 0xb5423f83bf171a 0x20cc181832a8813 0x178417a88ad1302))) (q (q (w 0x23c20488790bce 0x102616a83b50132 0x1972310c2410671 0x123c36686f70812) (w 0x7e41da81570912 0x11b437444098a82 0xb54328848d091e 0x1b467d883e915b)) (q (w 0x25c04782ab054a 0xa6c1bc49d58f76 0x1df40a08cdb13ff 0xc144ea821f044a) (w 0xcc21683fe8efb 0x275626184bf0b2a 0xee43be82dd1011 0x19ec34086ed06fa)))) (q (q (q (w 0x1234224848f13aa 0xcec6aa887c8efb 0x19ec376837d1192 0x122c246848f0d0a) (w 0x2844305887894bb 0x6d416d887d11f2 0x11fc1dd83b91192 0x1df2538cbe90916)) (q (w 0x55c2048881115a 0x29744ea477d83f2 0x1fc428b89630d76 0x114422984490efa) (w 0x20cc34a84091102 0x22b60da87088efb 0x17d426687a10a9a 0x19a4335833f0b6a))) (q (q (w 0x17d623f86c712c6 0x220454a877d13dd 0x1026246848f0812 0x197437482d508d9) (w 0x1224246848f0dde 0x6542b2446d82ae 0x123416a8651077e 0x302c13546518912)) (q (w 0x13b43eb8863009a 0xefc0ca856109de 0x21f23bec489091a 0x179c2f0886317ee) (w 0x17bc2f6860510f2 0x35944ea4a5d8b96 0x2024224832b126e 0xc0c43a877d05ba)))))) (q (q (q (q (q (w 0x1df620481f90b96 0x13e459880a711f1 0xeec2f682b508d6 0x1b6436b896d1426) (w 0x220435683831302 0x27ba565c47f08da 0x2b2c4194acd844e 0x102443a8d670efa)) (q (w 0x284c440440983f2 0x9042fa477d88da 0x1a8c43e8871157e 0x29c41be837f0dda) (w 0x357c440883317d2 0x258c35586b10d5e 0x123c36586c71426 0x172c3be8875091a))) (q (q (w 0x17d433186c68beb 0x1df655983188beb 0x33641098c8119ca 0x17842f2887910c6) (w 0x29c62e5887508fe 0x1d9c55fca5d10e1 0x359c23f85e90b0a 0x242c0138ab29597)) (q (w 0x336410983190642 0x21f456585e710f2 0x144c286847f14e2 0x207c43a85f50d8a) (w 0x230a538c1f90812 0x2f6c0728acb86fa 0xaac036883f0186 0x1c9c61c82d5054a)))) (q (q (q (w 0x1dac41981ff004a 0x1abc6af83190636 0x1fc4538866d0d56 0x21d428685130a2e) (w 0x25c04784530892 0x55c3dd847f08a2 0x102440f82870bea 0x8244594a7183f2)) (q (w 0x29743b6876701b6 0x2c76235847f10e2 0x1b5c36a83870a59 0x29763b585ed14ba) (w 0x2c7418c8ab30f12 0x2c7623586ad08fe 0x2acc4c68b7f162d 0x11fc18c82fb05fa))) (q (q (w 0x1e5a5a5c46d1102 0x20fc30880c30e0e 0x19d403681e90b0e 0x7fc18b82a50556) (w 0x13e43f88a051696 0x2c7422284fb1886 0x25c04784530892 0xa1c0ab87bb08a2)) (q (w 0x11ac35686510a82 0x25e236888112da 0x19465598c630dfd 0x1e24356847f14b9) (w 0x111410986108f2f 0xc8455987950f2e 0x150414380970636 0x11b4440896d08d6))))) (q (q (q (q (w 0x47c00e8320812f 0x7343eb8c3b01c2 0x6bc69a4797832a 0x218c2018caf0c52) (w 0x13bc27684cf0fae 0x21c43cb85611516 0x281469d86d5070e 0x13ec62184f90fe2)) (q (w 0x12242468449088a 0x359c23f845108a6 0x2afc3b647978d5a 0x1e5c108832101c6) (w 0x22044b6846b012e 0x29c42a08d6708da 0x102440f847f0bea 0xe1c673409783f2))) (q (q (w 0xbec17e83b904d6 0x2e3410588d105ba 0x220443c85e710c6 0x172c23f846d1922) (w 0x17d6022826a88db 0x218c10582dd16a2 0x172c64888790bce 0x25c404846d10ea)) (q (w 0x25e0fc8409103e 0x1c0a0fcc2e11865 0x23e2204c04f0e1a 0x8fc134446d8156) (w 0x1eee1ae83268f2f 0x2a5437b483f8606 0xf3c00b8baa94bb 0x112440482f516a2)))) (q (q (q (w 0x297204cc099011e 0x145c3f8809905de 0x1234224848f0d8e 0x357c43a845108a6) (w 0x26441f881e8133 0x12342478a928133 0x21e40ff8ce085eb 0xee417a8a2f13b2)) (q (w 0x1754605826290f3 0x19f4351887d0482 0x211252ec83305aa 0x297417a82ef115e) (w 0x211437b8879103e 0x26441982d505de 0x1224247865b0cae 0x313217ac09702ae))) (q (q (w 0x202443a82d508fe 0x1fc46258c4690f3 0x114c2248a130a2e 0x2f640fb444988a2) (w 0x28746a1887d1a02 0x328c2ef83890716 0x114c278887110c6 0x220443a84491066)) (q (w 0x21141e783cb0de2 0x26441982f510f2 0x25c32b865b05aa 0x266247848902ae) (w 0x7de181835d0651 0x12341df81950ac1 0x211416a82f58912 0x196c04c86f509de))))))) (q (q (q (q (q (q (w 0x12240ab80970cae 0x100c3144099891e 0x21c443186d5099e 0x13b422284fb09f2) (w 0x1e143d085410a36 0x11ac0d28b310e12 0xefc5c6896d16fe 0xb5423f82f51426)) (q (w 0x21146b380990fae 0x1bbc44086ad0dea 0x123c04b865b0cae 0x15a17ac1570912) (w 0x218c21c8431005a 0x23c17a84d709d6 0x1f5c24480970916 0xb545aa408f8132))) (q (q (w 0x35746a0881e85eb 0x202417a88450796 0x211217ac8750fae 0x1f5c16a82ef16aa) (w 0x196c04782f510ea 0x12240ab80970cae 0x1352047c099091e 0x7d4128409781da)) (q (w 0x55e2b881ea8133 0x8ac0f5c4b707c1 0x1d0c12342f58446 0x10e669683208797) (w 0xd7c224c1cb07a1 0x114e0c4834e88a3 0xcfa23fcaab06e9 0x3e437e448998ba)))) (q (q (q (w 0x123628c86ca8917 0x133a247c1e50e01 0x38438345718806 0x23bc0ad470181b2) (w 0x1e1607b8c028e87 0x1f5e2a684610a9d 0x3432404c1d102d5 0x1a2a40fc57d0d7a)) (q (w 0xf9426245038a06 0x21161fd84c49067 0x218e2bb861b12b9 0x22a2438c50d0edd) (w 0x23c04d4875811e 0x21e6047891e8137 0x24ea43ec08f12c1 0x23c4654881811e))) (q (q (w 0x22be04788de9153 0x2462465c08f12f1 0x23c53e48df811e 0x24660478a3691df) (w 0x295a401c08f1005 0x23c4a0491f811e 0x250604789509277 0x246a375c08f0dd5)) (q (w 0x23c511491b811e 0xb9e04782e692a3 0x298a009c08f0025 0x23c5514961811e) (w 0x273e04789ce92f3 0x4250ec08f159d 0x23c0044011811e 0x288e0478b288013))))) (q (q (q (q (w 0x261a51bc08f14fd 0x23c6394987811e 0x25de047897694af 0x1a4c7c08f131d) (w 0x23c6984007811e 0x2de04780b694bb 0x255a416c08f1059 0x23c5694957811e)) (q (w 0x23e047812094c7 0x14c2090cc850775 0x52538c55109f2 0xff43d14a7d8626) (w 0x18cc1a285c294ff 0x1744435497b92f6 0x1a743fc45dd8bba 0x18cc2e04a8b8fe6))) (q (q (w 0x2a560f682509527 0x1082551c18906e9 0xdf41a74aab87ca 0xacc6114abf846e) (w 0x2b4e1be83ba959f 0xd3a58ec1790239 0x26a594c0390076 0xfd42624b4b8c6e)) (q (w 0x2eae185868a96a3 0x1dfa5ecc3fd0985 0x1aec5d54c338026 0x7fc30189be9877) (w 0x27e2623c3191a8a 0x199c6234c4b8bca 0x18cc2f28656988f 0x318e12688f6989b)))) (q (q (q (w 0x17c2632c8c51109 0x243d245f18616 0x32be008801318e7 0xf72659cbbb1021) (w 0x116c65ac0110026 0x152a673c3fd07f2 0x241164d018932 0x177c2ed88689a1b)) (q (w 0x2400980149a5b 0x4c3d34d318022 0x339a6a2c0090022 0x2b4c1ac4d4d8d7e) (w 0x60c05881e095a7 0x16726a7c16502d2 0xc2c1ac4d5199ce 0x119c20c4d558752))) (q (q (w 0x357e0a28d309abb 0x359625f84250985 0x333a6b3c6b7156d 0x176410c4d698c46) (w 0x1a4434988869ad7 0x2c00187a49adb 0x18e42be85c89adf 0x35ce501887c9ae3)) (q (w 0x196a6bac5ed1731 0x7240994d7785aa 0x35ee02a809a9af3 0x4ca6bcc0551af1) (w 0x14743744d7d80a2 0x36061be86231aff 0x171255bcab719cd 0x1aec6b94d83849a)))))) (q (q (q (q (q (w 0x361635c8ce69ae7 0x233a05fc0bf0cb1 0x1e72467c2f10392 0x361e00480110026) (w 0x1f426c4c1c90135 0x70c04d4d8b8022 0x8a42cf4d8d83aa 0x1aec5ed4d8f87fa)) (q (w 0x364e17986609b23 0x10626cac04b083d 0x311c6324d978922 0x4a623c6930cce) (w 0x362a632c6b70d72 0x5aa6c5c0090026 0x1943f3406b80d6 0x311e6238d6c80cb))) (q (q (w 0x35b63fd86990fe5 0x10d2631c00f18c5 0x360a6ccc02b0066 0x72446f4d838afe) (w 0xd626cdc16b024a 0x3676353824f074a 0x367e6ce895f0135 0x256e185810712b5)) (q (w 0x1c0a685c4b51a15 0xe1c0da8da18efa 0xb745c683b9077e 0x93c1a84da38416) (w 0xd5443e809b06da 0xd5609e86a70616 0x369669d87690da9 0x614094802b00b1)))) (q (q (q (w 0x1a9c65441298116 0x144c2f68da49953 0x25b42918bb90a1a 0x36a63568da79426) (w 0x30241ac4dab9016 0xe4001803b0f4e 0xf741fd80089813 0x1a0435e86bf0986)) (q (w 0x1c5018c0910fa 0x1d22604c95b0616 0x5ac02e8271010e 0x6540d081b5165a) (w 0x23441df866d05f6 0x30246d582dd0416 0x17635385a3171a 0x33dc0b4812506a9))) (q (q (w 0x1c3c9806d1406 0xae44c9427192b6 0xee413181a1036a 0x204c16e820b1392) (w 0x21fc43685df04e2 0x208202ec32f00ba 0x17441486ad1b4e 0x6b44e4405d8b46)) (q (w 0xd5621c831884e3 0x143428985ed0ed1 0x25b43f98bb90873 0x2e3457686ad1426) (w 0xb6c4c947498b46 0x27141dd817d19be 0x1fec0d688d50a2e 0x135c3a4887f10da))))) (q (q (q (q (w 0x20a457687e48e93 0xcbc02e874899bf 0x1d262418b0880bb 0x304c07e80cb0635) (w 0x2f9e1c38be69613 0x284c4b6843919a1 0x17221cc523171a 0x15dc2cf405d89e2)) (q (w 0x7fc10983e51116 0x12c054826b0842 0x2cc430181b905c6 0x177c43986ad12da) (w 0x53c4478b8d10ce 0x7fc1098a0c9b4f 0x5c0368ab30632 0x203458b8007002a))) (q (q (w 0x27241dd82d505c6 0x4444ad8da7077e 0x31f2506c88f10e6 0x345c1aa4c7d85fa) (w 0x6640d487029b4f 0x36b61718b169b57 0x36be6d583bf0776 0x36c63fa8c7d1b4e)) (q (w 0x21cc2788b8d141a 0x135c02e8823111e 0x212c2bb85c880bb 0x9ac1348213046e) (w 0x345a506c0a70096 0xc6c18c84d1018a 0x6dc336866b0e76 0x33420dbc07d1a76)))) (q (q (q (w 0x293a39dca0d0c46 0x31d459841b7836e 0x210c39d81b702da 0x213a0dbc5df0a46) (w 0x80c4c6473b8d5a 0x12c418d83190422 0x1ab469d4a0d8ce6 0x31d658487310e3a)) (q (w 0x31d40bc873b128d 0x153c24b8a0d09a2 0x211c4208523036e 0x4440a784f10816) (w 0x135c42186a7065e 0x174424884f102e 0x13443968c12836f 0x19b4335831b1706))) (q (q (w 0x6ac66e473b98fa 0x1cec69d87028357 0x1fa239dcc7d1b4e 0x21240db8b8395da) (w 0x1b5a02ec05d109e 0x20fc02e41b78d5a 0x4a6094832880bb 0xeec16e81ad0fc5)) (q (w 0x1abc5f84c138772 0x6640d4870897e3 0x310c63389c90ee2 0x36ce112801499bb) (w 0xcc2614db5843e 0x88c11587b49b6f 0xdcc16382529b73 0x7d41b94dbb86b2)))))))) (q (q (q (q (q (q (q (w 0x28ec04d41f586b2 0x35ea51dc00b0282 0xb8c58a4d7b806e 0x36f61de87d70a9e) (w 0x36f416d84030ed1 0x36f624183bd0fae 0x36fe3fe82710fc9 0x37063f982711015)) (q (w 0x201440381ab0e75 0x33b20d5c5230fc6 0xc8413582fb05fa 0x82c46889c50e77) (w 0x37046df81ab05ba 0x36b20d5cc13070e 0x31f44e283bb1b4e 0x208443787f3035a))) (q (q (w 0x33b620187ec9827 0x7d46dd4dad8ff2 0x6d411f899283eb 0x82c4e482630342) (w 0x36ee2ea82dd15de 0x9ac6dfc0a10371 0x82c4e48b8d070e 0x6aa6e0c2dd15de)) (q (w 0x135c08884f111ba 0x370e0de81608357 0x30de6338c371391 0x37162918a0d0ae1) (w 0x144c61b880b100a 0x2f9c5c68a130a1a 0x82c2fa8da29b8f 0x371c435881105ba)))) (q (q (q (w 0x368e052826a8beb 0x1d9c47c821305c6 0x21f26e3ccd10c4a 0x302450180030cee) (w 0x148c4ad80070f4e 0x2f9c289850d1b8e 0xa1c4b68a13171a 0x372421c88869b93)) (q (w 0x1740a784f10bea 0x218221cc11109ae 0x21ec43785f5994a 0x13c446e8439090e) (w 0xaf42db443980ba 0xb6c11f83b9194b 0x149458487310e3a 0x100c26784d313ca))) (q (q (w 0x175450684f110da 0x10e443f88951112 0x53c02e832f0222 0x1cbc584443989ae) (w 0x2c5a6e6cc411b97 0x279426a84b11822 0x13c440d8403099e 0x20842918ca3070e)) (q (w 0x207441488270baa 0x135c19781110872 0x371c3fc443980ba 0x284c4b685130a1a) (w 0x148c5c68be715da 0x121c2fa887a9823 0x304c0d582871822 0x6ae26b84f111ba))))) (q (q (q (q (w 0x271463e8da70241 0x17d60d681218a2e 0x337c26b81ab0ff6 0x6ae02e832f0872) (w 0xee41dd82e30371 0x19dc0768d9a8873 0x5443e84d300da 0x219c4ad8a030806)) (q (w 0x1c4418a0d09e2 0x53c6e0880d0616 0x17543df88730222 0x36c426b888f111a) (w 0x223443986ad1986 0x1740d58823111e 0x2cc40548a4e8357 0x304669d854d0a96))) (q (q (w 0x13c44238dc51081 0x213c424884d15da 0x135c08881ab102e 0xb1c679405d80ba) (w 0xc2c1b983510357 0x186c47782aa99bf 0x366e2a283ba99e7 0x2f3a02ec83f00b9)) (q (w 0x88c00a4b0b9616 0x1b3c2d94db18456 0x6f46c446cf8cd2 0x21461f088509b13) (w 0x1fe26e2c4030839 0x2afc2da4dcf95da 0x133c335866f0db2 0x37464988890957f)))) (q (q (q (w 0xee405382d90371 0x24c44454dd38776 0x16d26ebc80d1bab 0x3142694dd983ca) (w 0x151c1dd4ddb8962 0xc2c0fa45478db2 0x3776171870283eb 0x371a526c1951499)) (q (w 0x1b14291846b0a1a 0x201c40586ad1426 0x377e5f38b8d0baa 0x82c4e48a4d04d5) (w 0x17546ef8a4d85ba 0x378465f8c089bc3 0xfd46584de180ba 0x256c00387a71bc7))) (q (q (w 0x378426d889d1016 0x379602e85d5149a 0x1fcc29184db1b8d 0x1b14509846b0a1a) (w 0x2f9c57687ef0d5a 0x1745268de5171a 0x1cec4684a4d8baa 0x377a39dc2dd0416)) (q (w 0x1754088873b1812 0x30244054dc7829e 0x371c26d873b1bcb 0x371e2ea8111029e) (w 0x136c6f3ca0d09a1 0x371c57687f30a46 0x44452680ed069a 0x2936055854e869b)))))) (q (q (q (q (q (w 0x189447c81b5077e 0x14346618cd117ce 0x148c26d8a130a26 0x20744108dc78d5a) (w 0x1d6a1a6c35d069a 0x179c6834de988d2 0x135420184989bd7 0x1ec59881790a9e)) (q (w 0x1c143b98755071a 0x1894289850d0df6 0x328c5dc8d3b1822 0x444423852309b6) (w 0x2bb43568843065e 0x13421a6c34d071b 0x2d446f47558a46 0x377a46fc12f025a))) (q (q (w 0x21bc410873b1b92 0x37260a785d50222 0x4446f080ed1bcd 0x377e6e48523029e) (w 0x37246ef881d1b8d 0x2ca456c887c9b93 0x151c39d837d1016 0x22744108d790d5a)) (q (w 0x4440a78dc909b6 0x371a2a3c5d500ba 0x151c6098aed0fde 0x1cee57687f28a8f) (w 0xd3418583270a8d 0xfcc2f38430869b 0x304e2b68d1e8a8f 0x368a1a6c34d0719)))) (q (q (q (w 0x2e346d7438d85be 0x35e663e8da69a3f 0x23c1534d1f9a3e 0x5a40b5836f06da) (w 0x1af435f8d3100e6 0x180c501887d0cee 0x23e18587bf12da 0x347c3fa8dc1101a)) (q (w 0x368e2ea88730222 0xc2c6d187bb1045 0x370a1a6c34d1092 0x30dc6f247bb827a) (w 0x2f9c5c6850d08d6 0x21bc353896d1426 0x30de3f9834d110e 0x28342f68dcd09a1))) (q (q (w 0x1ab44b68cd117ce 0x30dc1a68da89b47 0x53c39d4c3795da 0x369e05282688e77) (w 0x1ab44008c671b49 0x14342898c091b53 0x211c29184db1822 0x210c088814f0d5a)) (q (w 0x1342604c84d0d4e 0x30245c14daf82f2 0x219a1a6cc37069a 0x37042ef8add1836) (w 0x347c3fa808f101a 0x17441188730222 0x23e41f834d1092 0x1da1a6c9690631))))) (q (q (q (q (w 0x12b426740af815e 0x2afe04b8abe9813 0x2afa61bc037025d 0x4c255fc5d30806) (w 0x8a401a41319306 0x17846c1403587ee 0xab404d4dc18d4e 0x1cc40de81c90e3a)) (q (w 0x14940768b090256 0x53c50684cf09a6 0x21fc3e2805d0222 0x2836047832f111e) (w 0x1c0c292817909a9 0xefc1dd8d7905b6 0x279450687fb035a 0x21b427288890806))) (q (q (w 0x223c44a85d510fe 0xf82506c08f109e 0x2c2626084b7000e 0xd63e283f3006a) (w 0xc8417d82fd181d 0x84c4858c0f8632 0x53c01a8dc39126 0x36ec409805d0222)) (q (w 0x213c447887f112a 0xd6506808f065e 0x1c0c28a8525164d 0x30d416d8c850eee) (w 0x6b41df83bb1af2 0x103c01a85158ff6 0x213c447887f141a 0x1742624035811e)))) (q (q (q (w 0x1754201841d07ca 0x1f141f98b08941b 0x174088814f1b86 0x21fc44a8dbb1026) (w 0x23c197884f111e 0x283443680530a2a 0x2b044448035007e 0x213c447887f112a)) (q (w 0xff40f54035811e 0x1f146e084c5097e 0xbec17e898c83d7 0x320418c832119ca) (w 0x7ac44982130a2b 0x444436840b0bbe 0x7ae02e808f029e 0xbec17e80271bd1))) (q (q (w 0xc64190858f0b1a 0x2c261098a0d9902 0x103c60d88930bb6 0x176047805d03d6) (w 0x7ae6bc85171909 0x223c0d68ac10241 0x48402e87fa8243 0x20a4047884f006a)) (q (w 0x2d1a01ac83f011e 0xcaa02ec71d05c6 0x8ac3f5408f9b72 0x2f6c34080d48243) (w 0x1b442d94ac18282 0x121c57a4db98cea 0x2ef436d86b315eb 0x188c11b85c29b77))))))) (q (q (q (q (q (q (w 0x58434089fe9b83 0x29320b0c14101aa 0x17437e49ff814e 0x189c07f872d0e62) (w 0x229c17f830102f6 0x9044648d150c42 0x1994523405d8706 0x9042ea8d150c42)) (q (w 0x1cc605481b881ff 0x17142df81ed1765 0x29362358590948f 0x20325d9c1610029) (w 0x148c5df4d1595de 0x541128d14977f 0x23c41968327060e 0x370e01883fe9a2b))) (q (q (w 0x31d26e3cce70985 0x368a63ac4d117ce 0x20c441a88150a46 0x20826d1c4d70222) (w 0x36f26e4c383187a 0x36f611e8dbb036a 0x2efe6d18bbf1b91 0x1faa090c2230241)) (q (w 0x24c43ff8007044a 0x48c56081211072 0xc141be83270656 0x1e9a6d1c8351946) (w 0x27bc003822502c2 0xc9c0928123060a 0xe0c577880b060a 0x1ad46de833a82c3)))) (q (q (q (w 0x334c4b486db0d66 0x3fc451c8a3128e 0x334e291838309ae 0x53c5df8da302c2) (w 0x11c42554161806a 0x186c2f086570b32 0x212a5dfc6230aee 0x280c5df8da3945e)) (q (w 0xbe46a1884d1b52 0x3044286851319a2 0x210c291814f0d5a 0x23e2501c8410222) (w 0x24dc400838d0c0e 0xbc04787b51096 0x48c0ff816b1582 0xc14193832b024a))) (q (q (w 0x144c2868a03102e 0x34ec608837d0716 0x177c37b86ad1946 0x20ac42388410a46) (w 0xd408881611086 0x586278814f09ae 0x1c18282251765 0x3454092812313de)) (q (w 0x2bbc61e880d1046 0x58441b88490706 0x6844564161806a 0xb8c0d483bc871b) (w 0x148c4d588a2877b 0x1f9c3f987ed0706 0x148c46a48a389ae 0x1cea456c1ad106a))))) (q (q (q (q (w 0x228c26b88ad19a6 0x1cee01a816109e2 0x2e0a451c24113a1 0x36ea39dc1610e76) (w 0x1b6c07d833b0576 0xe0c07f88a112d2 0x11ac6ba48ad906e 0x25b436b8a130772)) (q (w 0xef445685290d5a 0x1fd4441838301fe 0x58439d88371092 0x1e920b0c03509ae) (w 0xcaa39dc2230456 0x87c49e48ad844a 0x26ae1208a9a927b 0xc4c0a08cef0021))) (q (q (w 0x2ece1c18c3c9537 0x53245ec3131179 0x366c5de418b8316 0x2efe35683831426) (w 0x30d4256852318e9 0x20c425f8835112e 0x58401a8bb30222 0x1e8424a8708912f)) (q (w 0x48224ac6290ed2 0x1e86182832b11c2 0x894608c8e10fd5 0x20e449887ff043e) (w 0x2054182832b0f42 0x58401a8897177e 0x225e010898c8f43 0x62e1b9818b06f1)))) (q (q (q (w 0xdcc422827d0011 0x1a0425a84b707c2 0x13125dfc0070d12 0xde405b82a30066) (w 0x2114036800904fa 0x12d425b8bbf07c2 0x2de00386890d02 0x136c50183f31b45)) (q (w 0x23c019890e9407 0x2f6c1958373016e 0x280c40b8305097e 0x328c1be8ad9098a) (w 0x20ac0b086f7108e 0x2e0c01a87a10f66 0xf942c847a18f42 0x175c2018c6a921f))) (q (q (w 0x3fc02e44d989b2 0xcaa02ec3830baa 0x2ecc41b4a039b66 0x2e0e3d08849006a) (w 0x1efc3fa80b7097d 0x11ac5cc40b7901a 0x1b141dc8a13193a 0x222c36b80b71886)) (q (w 0x1ab41c1880d1746 0x444439805d111a 0x2e0c411838315de 0x5843d088371092) (w 0x81c18c405d806a 0x85c4c640b79566 0x17344e54161840e 0x1efe16683728f43)))))) (q (q (q (q (q (w 0x38c232828900c1 0x1c3c09c815902b6 0xd5438e87170e6e 0x5662a88c850156) (w 0x1c643818c7f06a9 0x11962ec896a8513 0x19d462785ab0dad 0xca22d5c2f90706)) (q (w 0x1324502496b8d0e 0x1ab41c185ab10b2 0xefc6bc8ddc8b57 0x29c158848e9397) (w 0x123e1dc83bb1242 0x81c37e81f90e31 0x12e0258c5c83f3 0x278417ac2f50981))) (q (q (w 0xbd44c5492187e6 0x8ac19642f587e6 0xb6c67f49e18f26 0x9044df88949707) (w 0x180c37f80c5067e 0x7fc10182110e06 0x2fa44ec837f0d96 0x21fc5078c35187a)) (q (w 0x1b125d9c88f05f2 0x1abc06486750bde 0x80c1088cff131a 0x30f45f489d906fe) (w 0x145c17c831b186a 0x223c088850d0a26 0x2ecc5178892987b 0x3142474bb3987a)))) (q (q (q (w 0x30e2247c02510b2 0x30f65f48c671ab2 0x1a0435f86bd1b8d 0x31ae1fa8792989f) (w 0x213c01a8bb31079 0xb6461e4bb380ba 0x204c3078c759872 0x1b2c35786b1159a)) (q (w 0x31fe447887f0d8e 0x334e61c8c351705 0x1b1c36586b10c16 0x224c43f8be9193a) (w 0xd441e888f18fe 0x1744278bb31052 0x31d66338c7498ff 0xc1c42e83fd0f25))) (q (q (w 0x204c11389c319f6 0x334a63ac87f18ea 0x31d44498be9193a 0x20a463f85130a1a) (w 0xd441e887f1766 0xd602e888f109e 0x293202ec2e31705 0x148436c4a4d88ce)) (q (w 0x746114b838d6a 0xbc446b4bb38146 0x82c3b348d790fa 0x29408e4c758426) (w 0x334e6338d5898ff 0x340268ac2b90b65 0x1dee3848b010ef6 0x1afc0a2845506e9))))) (q (q (q (q (w 0x3566184878c9a03 0x1b0a6cdc23d18ad 0x177c1354da38c0a 0x8a46794da9809a) (w 0x36ee2f987689b67 0x1cc34084b91535 0x5046a78cdb01aa 0x256611189588973)) (q (w 0x334a6a7c1af0e31 0x1af452f4cd385b2 0x1b4c2db4a5f88b2 0x36f655f85d30806) (w 0x3520f9c1f307c5 0x10e21f1c10b0276 0x2e3421cc3bb02e2 0x123e0b6848e9b93))) (q (q (w 0x2a6e54d86bd0021 0x1cc03488810d7e 0x1e940a08cdb02ca 0x1c6b789ef044a) (w 0x373602682689adf 0x59403681410f55 0x202a6eec00702d6 0x6745b64ddf81ee)) (q (w 0x1fe46b7881096db 0x8944f74d6f860a 0x379616a86589bc3 0x30ce00880091865) (w 0x353a6f3cbc709a1 0x2c7c08e4d4f833a 0x37266e486d8963f 0x27626f4c6a706a1)))) (q (q (q (w 0x2f5c1dd88b5091e 0x37b60d483be891f 0xf726f7c2fd0635 0xb1c04c4df18022) (w 0xb1e23c8dc28133 0x360a49bc307126d 0x1a8c6b84d838d4e 0x17c635285f09ae3)) (q (w 0x36726aac6a51aa9 0x311c42c4d9d8616 0x26c62bd89b090b3 0x30ea431c5e110c5) (w 0x1a744e84c3b8d4a 0x257e185895e93a3 0x2972187c30f07c5 0x311c4f543e38de2))) (q (q (w 0x29761868c6293d7 0x228a560c3131581 0x17444d548a38d42 0x1b3e33186ce9357) (w 0x33da631c0031b65 0x1a642d54cf7800e 0x1cc624087308b57 0x367a630c0f518c1)) (q (w 0x1a7426c4d9f8616 0x4a60c7812889b3 0x125207fc69901fd 0x2dcc3bd418f890e) (w 0x5661598158892b 0x26aa3bdc6a714b9 0x137463049ab8d3e 0x7e610b81f894bb)))))))))) (q (q (q (q (q (w 0x5dc0b989690679 0x2cc4336833c82e7 0x35ec2194b7382da 0x240098b3a98c3) (w 0x1a6c5d089d29b67 0x370e0a087a49743 0x162a6f9c13d02cd 0x17344344df58c16)) (q (w 0x8ac1944df78ba6 0x37ee28c86c69bf3 0x2f2c30082cf04a9 0x349c6c542558506) (w 0x339a167c30b14da 0xc626fec4c5096a 0x1140254dff8ce6 0x1afc67384bc8097))) (q (q (w 0x380e3408e018d7a 0xf72702c2071165 0x16646c18e078066 0x38262bb85e1137e) (w 0x13126f6c2e31bd9 0x15e46954e0b87fa 0x2e846e083389a57 0x18745b14dc181ee)) (q (w 0x133a706c49f16c7 0x384627c8e0f895e 0x5aa709c60b1831 0x12bc2684e15858e) (w 0x315662a89d29c2f 0x12fa6dbcdb70465 0x3645484e19977e 0x3152548cc291a2e)))) (q (q (q (w 0x15cc2d84c5581ee 0x1afc3454e1b8bda 0x387e30c85989c3b 0x388638b87730935) (w 0x1dc2711c4a90ac1 0x1db2712c60f0c12 0x284c6338e2788d6 0xc0c4e14e2992da)) (q (w 0x38b62868e249c57 0x284c23584f91ae9 0xc40b54d7592da 0x7d44af810c8063) (w 0x2d8a717c681096e 0x2f025b1c3ef093a 0x10c405c80570056 0x1e92015c3f3086e))) (q (q (w 0x2e640880071536 0x23b221bc5230c75 0x1f5c24c44dd89ba 0x38c61098c7a91db) (w 0x38ce00580030fa1 0xc8205bc0b70dfd 0x100c1234e35842e 0x336c0398a9a9c6f)) (q (w 0xaa603682a89c73 0x2cb2677c6bd19dd 0x2e4c2c74b2d8d5a 0x2b1e56383be9c77) (w 0x1b2a0abc26f02ad 0x183c365426f8c16 0x38fe50586e49c7b 0xa54149802300bd))))) (q (q (q (q (w 0xa56115832a8047 0x1e9a720c5df1b99 0x26a721c8750006 0x26a722c00d04fe) (w 0xa0c009887500d6 0x7bc505406b84fe 0x23ee28288fa9c8f 0x2d2a724c1b31671)) (q (w 0x1bbc37386e50a6e 0x392e43788f89697 0x2d22726c81d11f1 0x18cc3764b4982de) (w 0x8e15b80229c9f 0x39460c685050a79 0x394e22d80111b65 0x14f40c6818702cd))) (q (q (w 0x39561b3832682cf 0x230272bc3a906a1 0x1b9c31b894110ea 0x1c0a460c6bb0dc6) (w 0x21f44084e599522 0x10b43304e5b8f86 0x31563508c549cbb 0x2d2e35286eb1695)) (q (w 0x32e604d89411971 0x235a72fc5010a7d 0xb2c3764e6180ce 0x592731c3ab06e6) (w 0x1dd2732c1690162 0x7fc46b4bc5978a 0x4fe29c813e91af 0xde229cc21b18f1)))) (q (q (q (w 0x2da63cc3ab050a 0x1b1a733c31b01b2 0x30a4336876b0a1a 0x2acc7334e698632) (w 0x1dac3588c409ccf 0x36b66d684d49cd7 0x22d270fcce71c3d 0x12d47294e6d81be)) (q (w 0xc4c25c4e6f8d12 0x39c60a281648973 0x24ca6d6cdad0fe5 0x24ce35286bb1c7e) (w 0x38406c850d1c09 0x2d243eb854d1cd2 0x319c4c981b302fa 0xefc17082d91186))) (w 0x702c4e90366 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220454363217924),(3,11611168925),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(17,5435953191799048394387106935570448),(21,8560320693276646097048),(24,108312634040453),(26,1144037463540572278),(37,23576746954839452496838665),(43,83572548509828),(44,109960827576452),(45,109961364447364),(46,628911625031406149846450970654),(50,106115086336028),(51,62871706564247692854304901),(53,68010120903944185524232326),(67,1824000733125787664),(71,8449473576405178662976),(75,5571448186699267104838),(76,12215214247),(77,95668115996806),(82,436900846807162889),(87,918828891447042180),(91,1787958192144269316),(92,69521278327077959415676972),(95,9445804952208547651729),(105,13154607251),(127,572013783363862583),(130,10671562899),(134,86871620378770),(135,100066162565266),(144,8449428540408032542774),(148,60453338465729464969191577),(152,65288783350142316036235326),(159,9408965497909331353757),(165,14698250387),(171,6044420535703748113821091779346467),(172,1081711380995362125482150440997936292927086610),(176,16019927483509051410784274),(179,1008928926708506764),(185,4686004453566807531547),(196,10403119255),(197,9224353919441487233170),(199,274854729019146898384798203934),(213,15436439719),(219,69826908110910),(220,237708063293524588113074257936),(245,29319698036367647238783005),(249,1022407834921386116),(250,9224480048819698327702),(251,100617461989529),(252,1967586869847340681245629293510674),(268,57181383073837),(270,30225064149928122012286980),(279,125356406571173),(282,137451906982042),(296,100067236438178),(297,126455515504802),(298,619041354937053067385683345571),(306,499956736397180936),(311,6778749005),(312,53330676391965),(320,106114617524378),(324,30528254876060956382961680),(330,125906229543045),(331,905311496300576904),(336,35738289102901),(340,8707642418995938959493),(354,77380624464303882124443856),(355,125357748953229),(359,61662227387347947641569304),(360,391847256133115929),(371,7121267466302190198918),(378,8523427205129226854534),(391,945856537733341331),(398,55528894177299),(402,101167352160420),(412,34088551759894),(416,1035953270701211685),(422,572008833883742244),(423,855785096552431766),(426,218256615178269),(427,4989928379747248906986446492213256),(440,12752076954),(443,104465350107290),(454,15089873544343584096289),(478,35738288889873),(485,252563344060155608334577418256),(494,887298196832829572),(495,109412279795844),(496,950348591616016516),(497,1148524020200898694),(504,125909249663177),(511,1026932878649892996),(514,179226167279687),(515,179227241021511),(516,193140408490507962174721302532),(517,1638599),(518,1884359),(525,98531291680770756681695240),(529,77380034168492421826535621),(531,74357719596934553291792550),(533,15369396357),(535,140200686010538),(539,4685909891718998056985),(540,237713202408993703785947955224),(547,1824016129241759820),(548,7121298997547969519769),(549,923326993851793540),(552,7121298996998213705881),(553,7010591510957521068184),(554,120408536825988),(555,1058434982672908420),(557,128657491853447),(562,499958389288804420),(566,262470492148165809931658051614),(569,1153052362061488304),(575,75566497671433415650746522),(580,2393517468501600458577266679611396),(581,14499532685342140456964),(582,7248388125),(583,38387748555682380975104053),(586,21103644608691702721597055422102224912),(588,1513254010118275088),(589,1513262256791060496),(597,1008921229187940496),(601,1787978535861379090),(604,8265006131268627398803),(620,3800466180030908145702),(622,4685909894469454659609),(627,436889298177040404),(641,9076816020391130185906),(647,3579078226250094084125),(650,31435797881075160144117784),(655,35666890761363059643064389),(662,12913153249393756520478),(663,12913288357932669026334),(664,12913288357382577635358),(668,1787984580960362514),(669,139653010940122),(670,123160269373598),(671,139652943790238),(675,1031443075883933894),(696,35667112131297494145056841),(705,1053968771944571042),(725,4685936913316963606581),(737,1071984270166769830),(739,9445881511203122495670),(743,4353895527687310065702),(750,126457259827301),(760,140200082071702),(762,436897546729070621),(771,58830852235309),(784,56629010030614),(788,1648378493627318318),(789,1648386740300103726),(797,3579091736497542848537),(808,1787984580960206852),(818,54429986775078),(871,4686026994657910317094),(877,69826371108926),(878,3837319124235667931153),(884,1153061708313116862),(885,1148522920622030982),(892,213857293451268),(893,1751958535203831884),(894,216056316706820),(895,218255339962372),(896,1842001386934575125),(897,1783468336479453200),(898,1806001730732277836),(899,224852409729028),(900,1842015131635269648),(902,3252489),(904,3219725),(905,3285261),(906,3350797),(907,1751943139087859728),(908,1765453937969971216),(909,1801489334743490578),(910,1805986334616305680),(911,12953493657),(912,3763523139640452431888),(914,3219821),(915,3252501),(917,3350805),(919,3252503),(920,29017208250474767954706456),(921,3350807),(924,74356059205296692592320662),(925,8486533697737938059366),(927,292177425612476220754058412036),(929,584360897662074623858149924890),(931,3219755),(932,3763460089245669244944),(935,14905257468874591666192),(938,38387748641263419956805654),(939,3350847),(940,89070240825423),(941,2804229396312455528452),(942,3252549),(945,3252551),(947,32947139744651717431099436),(948,4095654622005155168302),(949,1783483732595425356),(950,32040076413534073967443996),(951,1769972933713313868),(952,1837526928123871308),(956,3285329),(957,1040432681274597528),(958,218256615178244),(959,900808995714924616),(962,272378244514519284621179805721),(966,774708206148550700),(968,8523710556),(969,1144003375592931454),(971,468430989316972552),(974,1026909785281298532),(976,531485236082286662),(977,729668911339962396),(978,1035916984536039526),(979,89070240825430),(981,810737003167514676),(986,864780198695960640),(989,87421711753356),(991,1125997775122940071),(1000,729666712316706840),(1003,436900846807654432),(1013,819744202422255670),(1016,1053962173263609884),(1025,1148524018590261382),(1028,123705595404428),(1036,8043699256026075586624),(1039,15772475565),(1046,8043591160838925664396),(1049,1769541),(1055,12282405017),(1058,14497194117),(1064,89070240841860),(1065,12013584516),(1066,292185285143130405016711774231),(1067,986377389238960260),(1068,34088551882774),(1069,1026906480504512540),(1070,1605811),(1071,55617303037778584379998344),(1073,127008962584749),(1080,14499618276828764553292),(1082,1013405584475791494),(1084,106115691053190),(1086,9224196290704877682822),(1088,9224173766109469737094),(1099,1254504710997364850701),(1100,125908578615497),(1101,10201342041),(1102,15034024025),(1103,13422567513),(1104,3468384250457521315862),(1105,463926292795433015),(1106,3579060208551909056537),(1107,495453140528119863),(1108,1013416030708703366),(1109,140204242903215),(1110,99517749108869),(1111,1013405584475758726),(1112,1941626),(1113,32039854985043495507607556),(1114,3691421716),(1115,125355869642899),(1116,486445941139456045),(1117,1062975420302434500),(1118,1126035161941237907),(1119,53330676531229),(1120,77380661402823077343240326),(1121,53330676531225),(1122,6778429490),(1123,1044961022799421613),(1124,56629010030642),(1125,106114751643782),(1126,55528894382125),(1127,905318643394617489),(1128,3557179437),(1129,11073396786),(1130,436900846807285789),(1131,75566571413370964429291557),(1132,4058752127205888016406),(1133,617041529609068566),(1134,15436677225),(1135,74356907728502485467472022),(1136,1769619),(1137,13423018073),(1138,4353927054535982596151),(1139,9224371956382669725855),(1140,1004372544080232558),(1141,35737349365785),(1142,831925026319285446649355436048),(1143,97318390186118),(1144,12349513875),(1145,1044961022195687588),(1146,14497235013),(1147,74355727132375418844414098),(1148,32039854985043496313012240),(1149,122606016749714),(1150,1049449226176331828),(1151,8412440461270913384512),(1152,97866870866067),(1153,140752589496480),(1154,15235481796),(1155,1062977070777958596),(1156,1062977070777958601),(1157,56631627382820),(1158,15101288607),(1159,887268507200036900),(1160,8302007716801951219848),(1161,1794264),(1162,125906430894243),(1163,1148555356886417562),(1164,9371815289185559822430),(1165,105015240040582),(1166,137451705639066),(1167,1148524019731112070),(1168,1031443075414007942),(1169,34088551882790),(1170,9445881521099196866743),(1171,30240126828564),(1172,1044961022799585444),(1173,16577446042),(1174,855785096552333462),(1175,14497120403),(1176,8523653165),(1177,77380661150598405110907034),(1178,4686022498755333857335),(1179,12148121763),(1180,1062977070912282820),(1181,1148524020670529670),(1182,1062949029674328227),(1183,1107991623554752662),(1184,140200551514246),(1185,1153045213155164313),(1186,1859800),(1187,572024229395619902),(1188,828762947421708438),(1189,61662338067812389898903687),(1190,8302007697010741919880),(1191,33551602663467881345884206),(1192,869299743725060230),(1193,8191210140627843129494),(1194,137451235827885),(1195,1067479020399337635),(1196,1062977070777671843),(1197,100615851286675),(1198,1062977070778040521),(1199,137451235696797),(1200,7121226932256075022470),(1201,753715),(1202,725165861937872960),(1203,553999935549767716),(1204,69825297104947),(1205,124806919266468),(1206,1040492),(1207,9408947493956786569394),(1208,59380540940324),(1209,1076457628526428294),(1210,9445746397715736297617),(1211,633902378359527612239668691078),(1212,7121240444705097097350),(1213,77380661339775979484553399),(1214,1044945627757355141),(1215,129208187396292),(1216,69823350890544),(1217,10805059646),(1218,1013428677374386329),(1219,69822587350213885338714246),(1220,1108014716520554694),(1221,127008962584740),(1222,1254504710997364850692),(1223,797232802361991302),(1224,23576414949483170154922000),(1225,38084041293692784118841360),(1226,12349513892),(1227,106115020128409),(1228,463910897484857352),(1229,5071211535723565385790823821664402),(1230,7010564482212260143250),(1231,74355948493299905312555154),(1232,463926290647744548),(1233,59380608049188),(1234,486445941139406884),(1235,8560320698774203957381),(1236,40133852315668),(1237,60480052568119),(1238,8707786537483153735837),(1239,468400752545701893),(1240,125907840114851),(1241,17047535735),(1242,396356901530705940),(1243,436889299586359321),(1244,9076626847213795401767),(1245,35738288889881),(1246,17047142519),(1247,129757876101284),(1248,468410098394628104),(1249,125906229543085),(1250,53330676416541),(1251,7268485587786221010952),(1252,4362444832),(1253,23576451797930922314285085),(1254,1153051260939010159),(1255,869292046472691846),(1256,463926292795432998),(1257,391847256133091353),(1258,128107199168677),(1259,193135270555792614949463916548),(1260,3691421732),(1261,31133492715770148257153028),(1262,14497120435),(1263,972885284001063076),(1264,76775238983076559679799422),(1265,129205569773722),(1266,3837359664878852816913),(1267,15101141188),(1268,16577659076),(1269,30240126844950),(1270,1941596),(1271,1482916),(1272,29140413816857),(1273,8188076061),(1274,123158725689496),(1275,9408965504506401276067),(1276,1148545463832297670),(1277,3247018800378709966856),(1278,725132872495333456),(1279,436900846807425041),(1280,4353877509441516658758),(1281,67706524421509768941813856),(1282,69826907979838),(1283,4353868500592994476102),(1284,10738704531),(1285,131403183644834),(1286,468429891416006692),(1287,6174449684),(1288,140203236565190),(1289,1040476),(1290,941305654743334944),(1291,1008906378532003876),(1292,6174449709),(1293,6174449700),(1294,981896881704902803),(1295,3691421741),(1296,13422878825),(1297,9445602261084834889862),(1298,5571448186699267104850),(1299,1076430138118160446),(1300,1076465322825826422),(1301,6789226065828122878088),(1302,11073413173),(1303,6778445877),(1304,1153027620231053345),(1305,9445881510651823202480),(1306,1153061705292841120),(1307,9408852893623653761158),(1308,1153052360249286801),(1309,6420246148357993767059),(1310,56629010030645),(1311,217710550695965),(1312,125355868725285),(1313,58337681378907967349588120),(1314,12013641861),(1315,74357498236005667501949093),(1316,292180448849484069200078495783),(1317,38084041298201331548536848),(1318,468429892825489444),(1319,193137990638882247014594314256),(1320,3615809563917187055651),(1321,7248191524),(1322,9408902454662783312048),(1323,869290396399935622),(1324,38387305910397901178519568),(1325,77378373718302819108520088),(1326,436896994691325960),(1327,8670825496439829004434),(1328,137455530918058),(1329,7563944286425543966854),(1330,1044961020786090148),(1331,1026904281481256984),(1332,1153061708850094270),(1333,129205368406189),(1334,129205368447149),(1335,1071986469458567338),(1336,7099155351487940967603626408411166),(1337,855784546460819582),(1338,923333592666693794),(1339,71032730632416633300484259),(1340,130307900031154),(1341,137451705573539),(1342,1008904733694394464),(1343,8449496083956478656540),(1344,486445941139071012),(1345,8449410519962276364451),(1346,8818075149170713051174),(1347,1058471818326024355),(1348,468430989786644488),(1349,126454307151900),(1350,1112518865702125732),(1351,4353823444802960932889),(1352,26642653209),(1353,9408947490659057287334),(1354,100067236438181),(1355,10335994003),(1356,1157531217576067100),(1357,981896880563921043),(1358,9408708773487305949344),(1359,59380540940333),(1360,172883715516359266454637735780497504747524),(1361,1126004372393885847),(1362,140200686010522),(1363,30829600855720030204215300),(1364,17114259626),(1365,7268485587786690797576),(1366,15906521293),(1367,14094540941),(1368,945868633502228650),(1369,218256615301124),(1370,120409476751517),(1371,75566940555442764048277682),(1372,109961364119641),(1373,123158725328985),(1374,1144024266716463193),(1375,3732416491514034475475223639154761),(1376,104464141959315),(1377,122060489244826),(1378,15033630809),(1379,3246919708542524096529),(1380,729666712316706905),(1381,105009870544921),(1382,15369412781),(1383,1582183945549855294934464673742852),(1384,1013416031782543520),(1385,74355690216362675144237088),(1386,7010591510958058086550),(1387,9408852906269245694112),(1388,2056408),(1389,12215083159),(1390,125359358812256),(1391,436884899929210900),(1392,1148547113166889158),(1393,454903697760428040),(1394,468404600836481032),(1395,17281546109339997169396254134755196932),(1396,468404601037889571),(1397,864726316518416407),(1398,8523620381),(1399,4362584109),(1400,1053962173263740972),(1401,101167217877155),(1402,4095654622002202001424),(1403,1053962173263904832),(1404,1053962173263806516),(1405,468395254383583237),(1406,1785045180391902789926156002033668),(1407,436897544044445713),(1408,38387305919409498479771664),(1409,9224480037823776596131),(1410,1107991623554752678),(1411,56631627399223),(1412,57181383229493),(1413,609136019610515430833447444630),(1414,1053962173263822902),(1415,1008892082800304153),(1416,101167217917989),(1417,6789226077369705824264),(1418,32039854998555396720361488),(1419,14610393306415957008400),(1420,3557138452),(1421,40878466961410817424006821977403351122),(1422,3246910701343672049672),(1423,4989943235028163053393220659781640),(1424,4990062092083231185158362884341796),(1425,1062976521022054601),(1426,6161744005855139651685),(1427,831925026319285443900576366608),(1428,104465954168967),(1429,101167217877125),(1430,8523792463),(1431,237708063957665923211175624720),(1432,572024230804463647),(1433,35738288857105),(1434,97313758691364),(1435,468412297619120133),(1436,53332220174368),(1437,75566940325728392431321220),(1438,105565264314520),(1439,12953510069),(1440,4353900032386247475235),(1441,468414495971377177),(1442,8264956587270854148140),(1443,57177826181125),(1444,396351403905458196),(1445,9408965501206054174854),(1446,106115154485412),(1447,59380608049187),(1448,14497161349),(1449,14462819353826146312208),(1450,53330676416537),(1451,1153027620230922289),(1452,1153045214564786336),(1453,396332711805091857),(1454,468399102674214920),(1455,35737148039193),(1456,1148524020133961878),(1457,112713432146077),(1458,3579060193705750372372),(1459,35738288906265),(1460,468429889805164549),(1461,1062975419295498403),(1462,14610172622886114959385),(1463,119989724767243647980871698),(1464,3837093923910314024981),(1465,4686004453566807547935),(1466,3837319128084159971353),(1467,4501537023824492797987),(1468,3837319124235667931161),(1469,3579064697305511960584),(1470,1157550457016320096),(1471,4362280977),(1472,3246847647099859902472),(1473,572022030372397118),(1474,8523735147),(1475,1031425481885761709),(1476,1071984270166646947),(1477,1071983718397567139),(1478,8523358255),(1479,53330676391961),(1480,257518126863928096678197010440),(1481,30529029805962833669799940),(1482,1153061708850094302),(1483,292185285143085369019565654038),(1484,4095654622005155168305),(1485,61029875048484),(1486,572022030103961662),(1487,95118494507153),(1488,4685968438514153873433),(1489,127008962420909),(1490,1076430138118160478),(1491,1153061708313116735),(1492,139653412601948),(1493,1126035161941164215),(1494,9224480046622621212819),(1495,69217681669002059599462444),(1496,1044961020786155693),(1497,1582159185540033100762893500227593),(1498,57181383442477),(1499,1153027619828375712),(1500,572024230268117079),(1501,1153027620231028896),(1502,572024229194113079),(1503,7969943803829117231238),(1504,1044961022128496804),(1505,391847256132993049),(1506,185271400685572),(1507,215425142586392244015402713092),(1508,887309743919513732),(1509,129203757678755),(1510,32039744327098153717481476),(1511,9076622342513851834518),(1512,396334361341009925),(1513,1769651),(1514,15100960921),(1515,571992890495377430),(1516,15369650309),(1517,137451705442451),(1518,454892702778163205),(1519,1062962225491771532),(1520,3173164278886158188548),(1521,9445881521099733590183),(1522,2393537275542229060697059556999172),(1523,69825498456095),(1524,53330676473887),(1525,8449581664445704470662),(1526,115462211403929),(1527,3837319128084159954969),(1528,304566196213566813991772340240),(1529,4353895519989520547865),(1530,436884902143983641),(1531,35667370430758769427931209),(1532,7342335617775384059926),(1533,59380540940341),(1534,118761350307973),(1535,572022031244836955),(1536,9224480051571229081778),(1537,33249297426088779860983830),(1538,38387933023129164310626320),(1539,14647169698224553762867),(1540,7785057475544413298758),(1541,12148162597),(1542,1040435979809480854),(1543,310777513762848792),(1544,972877585942872118),(1545,6913040429),(1546,436900846807261209),(1547,1720389),(1548,314468809833471633321965903888),(1549,15369699529),(1550,486445941139210293),(1551,454906446874968093),(1552,486445941139087396),(1553,193134666092882810383789850628),(1554,609123930057148853117605052562),(1555,36875964177441127523450905),(1556,218256615178265),(1557,29139474292761),(1558,13503584176538450198564),(1559,554002134774620228),(1560,32040113316027771239383056),(1561,1053962173263970376),(1562,6510092305),(1563,972878684850667655),(1564,262472608100391528860559532080),(1565,140202900865207),(1566,240187571330339487295050465325),(1567,14610298741271021862988),(1568,1783492529762345038),(1569,745501),(1570,794715),(1571,974901),(1572,274855635270704175494994214916),(1573,1148544913740734662),(1574,9445881513402145833161),(1575,2056421),(1576,14499672296930857369604),(1577,3247018800379179769864),(1578,3247018808627530489881),(1579,23576082854042248734253065),(1580,531454995955212310),(1581,3800421132487614578713),(1582,23576082799990256307404804),(1583,14462814860124271362078),(1584,534852968530387177594783252633),(1585,1031419433027993733),(1586,140204578537635),(1587,876589),(1588,553990587083579417),(1589,9371851321282321858686),(1590,1153061709118496927),(1591,1459221259950268425),(1592,1062975419295498339),(1593,70730646931626592939688038),(1594,32947139699609123953221669),(1595,1108014716520554662),(1596,631424986533206366414949335194),(1597,468429891147571236),(1598,3557007379),(1599,29319919509874975954878481),(1600,6778806325),(1601,4353900032388126613551),(1602,119687235224578136406892576),(1603,65288783480748355504717960),(1604,3579064711051554848799),(1605,53329871011869),(1606,9445881521098995540151),(1607,55528894341156),(1608,6778429485),(1609,50581091885081),(1610,53329870954521),(1611,11732557108032475414574),(1612,1941631),(1613,55529028624429),(1614,876645),(1615,106115020243097),(1616,106115020038291),(1617,69825498636350),(1618,35667149065308140994945062),(1619,125356406513811),(1620,1040432681274597526),(1621,1108014716453175462),(1622,9445881518899301408958),(1623,1053968771273293926),(1624,13490487449),(1625,77379738826909366000336940),(1626,8634058123378244501636),(1627,8227927965295285297234),(1628,77380661420849016429740166),(1629,1148555360443310255),(1630,1153027619828457648),(1631,2023640),(1632,631424986976067842369496899746),(1633,572024229798092847),(1634,1859780),(1635,1148518521703170199),(1636,436897547735506969),(1637,77380661420849021799104730),(1638,1062975421174808728),(1639,1153061708850118839),(1640,69826908110942),(1641,27203708975713964217704478),(1642,262473817026211141840735059986),(1643,31435650374687562141933576),(1644,1783492529426800718),(1645,10537296012),(1646,2878034384807585488925),(1647,9224480048819698335927),(1648,1112518865903722660),(1649,1144042962843959422),(1650,3837377684774920298501),(1651,128658230165701),(1652,463918595274367001),(1653,4021804581567745728538),(1654,7379400247656378327068),(1655,129204563058842),(1656,109961968427140),(1657,8449387998665067561094),(1658,9371675658906151977086),(1659,1144009423846613118),(1660,16577732761),(1661,12148048019),(1662,386269332112014665571836854288),(1663,628911625031406149845175746576),(1664,986392782535966852),(1665,130857454854279),(1666,125909316739225),(1667,1062977070777835673),(1668,1062977070777917636),(1669,14899962013),(1670,70730204146705235658973346),(1671,14698127500),(1672,531481384569946134),(1673,56628540252182),(1674,35667370430758769427734575),(1675,218256615186450),(1676,38387121451959413522022416),(1677,7248552013),(1678,6778789965),(1679,572000037992046621),(1680,9371972910221762240575),(1681,212949262803023434589264822288),(1682,1126020316118007965),(1683,120409275383965),(1684,792729753295814796),(1685,129208187396260),(1686,15302459497),(1687,918828892520923268),(1688,1053965472738410592),(1689,1126029112412356783),(1690,1652863947285708816),(1691,396334361072549905),(1692,436897544044462097),(1693,572024230804963375),(1694,10738720925),(1695,125906229543075),(1696,1507509),(1697,4685936913317500477490),(1698,128657491853398),(1699,125356406022196),(1700,8486321985120446619668),(1701,743153319124181090),(1702,138004414636229),(1703,14462598670296438546457),(1704,8634121187518869880996),(1705,531454995149824019),(1706,140200014823574),(1707,29139474259973),(1708,6678527593585029709868),(1709,4353679326865300561939),(1710,31435502800738821360656454),(1711,8634085144973324542048),(1712,468429890140815368),(1713,69823350890541),(1714,14094508231),(1715,9408947492308190380210),(1716,1153061708849668207),(1717,55530236583981),(1718,139648446685212),(1719,1035927426942992412),(1720,1148547113099509926),(1721,9408663731441973272710),(1722,572018182417276977),(1723,1071986469257216049),(1724,26642653213),(1725,905319193217540233),(1726,7969822190145161535621),(1727,1153061708312854623),(1728,1153061699789250623),(1729,1044962120432017571),(1730,1148555909394112709),(1731,1053967671761666148),(1732,783714856385847430),(1733,1053962173263577112),(1734,869290396399902854),(1735,1062975421308838021),(1736,140200484511891),(1737,9445795942808658911377),(1738,3837319128084159971345),(1739,7711207445555250249796),(1740,8560226109437932511365),(1741,23576082854038400443555849),(1742,127005875363990),(1743,75566386945921430771073158),(1744,23576009044542458200981508),(1745,67077390770268),(1746,314473646569893875051563532364),(1747,31435650401717404901359633),(1748,40135395934233),(1749,14610172622886114959389),(1750,569512870118171285348694589462),(1751,35666780062882019517390879),(1752,8449617691592382103648),(1753,619044377214654560520776073350),(1754,8264956591673263145056),(1755,1026936175842336930),(1756,2576158204948905274243567503949862),(1757,4095636605957378244654),(1758,30575955898482970423066009903496159270),(1759,237708063293524588113074257929),(1760,574474000999981850562608422937),(1761,8486231943368093499494),(1762,31435871735624143573909512),(1763,128658230165714),(1764,2576168112700201581438598411157528),(1765,14646958018044333588503),(1766,468414496642482201),(1767,1035913684725842017),(1768,1035953267144441901),(1769,237708063994631475549702422552),(1770,1026943868866396205),(1771,1026943871886549088),(1772,35667149065323534627414051),(1773,4353827965996116385811),(1774,810743051421196340),(1775,774649375430483991),(1776,12148121733),(1777,13490135173),(1778,1153052362330144817),(1779,160628897400700898990259289275616456736772),(1780,8523251547150365376678),(1781,129757741654169),(1782,4362313745),(1783,3556933651),(1784,70730204146714580836466820),(1785,87971601817740),(1786,468429893161033796),(1787,125357748199527),(1788,1031425481885761669),(1789,8187912221),(1790,128658230149331),(1791,5570469924),(1792,138004078985426),(1793,16846201048),(1794,311990209229026323196906151961),(1795,887299847174111366),(1796,71335146784458353721622662),(1797,15369699461),(1798,1013422629254963357),(1799,4353854989794112364614),(1800,4353850486194484994118),(1801,2576135922632587224198643160965136),(1802,1026930679425007773),(1803,4353854989794112364566),(1804,972881984727785606),(1805,4353922552585689817158),(1806,1108009767845642418),(1807,8634121187518869881037),(1808,29017208394613596604317712),(1809,1013431976445870225),(1810,1837528577391312941),(1811,32947139726638968994381852),(1812,4685905389769711788060),(1813,125906363785389),(1814,15053034109838933213229),(1815,74357424358937587900194968),(1816,57181383196725),(1817,89070643503128),(1818,29140078198789),(1819,727935039929924639850274021410),(1820,119858378547347),(1821,2109620689871418346621656369348612),(1822,6174646317),(1824,40135395950617),(1825,68008497549932202858528854),(1826,94019184214160),(1827,131403183644837),(1828,436897547668693017),(1829,32039855021072293331976208),(1830,445690453997712922066603458576),(1831,9408965512754148131006),(1832,15034212507),(1833,9224480051020600803506),(1834,864791196161425560),(1835,9408947464267556602022),(1836,2877930791569721597968),(1837,75566350052433282948972588),(1838,77379960295934539928740016),(1839,139652943732894),(1840,340321583366062926772019314854429312729221),(1841,9408965512753543790767),(1842,10537353361),(1843,1787958192144326660),(1845,1783483733065187404),(1846,30240126771225),(1847,1126035162478043340),(1848,14698152093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38fe1bf82d90771 0x19ac358852f09a1 0x399c10b8c289cd3 0x39ce73288809ccf) (w 0x3c0fd88fb06f5 0xdee1c08b6683f7 0x2d9e2438d350c55 0x2c7269ac4670b15)) (q (w 0x84c1354e7582de 0xc0c1ad83509cef 0x100c2e985b49cf3 0x363401a4e7b8d26) (w 0x7c41a84e7d83ae 0x13bc09941f183da 0x300635b8c009cff 0x224732814307b9))) (q (q (w 0x4fe729813f03c2 0x2aa2740c4f5097d 0xc0c345813f0bfa 0x37c209fc0330d4a) (w 0x4fc35c86b708b6 0x2cfc261803307de 0xc0c195832706ba 0x24418783dc827f)) (q (w 0xd7409f8e80861f 0x43209fc303064e 0x8ac1ef410d8306 0x2c0a2fec98b0446) (w 0x13a43ef4b0398ca 0x3274633880e98cb 0x7bc29e8cc09be3 0xc0c1d4837312be)))) (q (q (q (w 0xec6aa4e838d4a 0x24dc4568b3b0072 0x12dc25a89ef1d06 0x3a0e35283030d02) (w 0x4fc0b5829b1551 0x4fe18189370656 0x4fc4f78b030461 0x12fc27a83f507de)) (q (w 0x1a941818e830986 0xcc0f9413f86ba 0x27bc61d8bdb14e6 0xc0c36683a90d76) (w 0x83c6d441f38986 0x200442587cf1082 0x3a0e30689a29607 0x3a1e2ed8e85841e))) (q (q (w 0x21446cf802f1011 0x29cc717806b0312 0x2f6c4af8d2703e6 0x1aec4f7837306ea) (w 0xc0c366813f0752 0xf82035c35d0d4a 0xa54539813f8446 0x1aec4f78bdb03e6)) (q (w 0x7ce18186cd0752 0x2132404c37d15dd 0x37124afc81115de 0x36143454a73809a) (w 0x1aa6c2c4c31ace 0x13b425f406b83e6 0x4fe115813e83e7 0x38be181806b064d))))) (q (q (q (q (w 0x3a26407890b1021 0x2002745c6330b91 0x30da746c84b041e 0x321c0974c378072) (w 0x3a3e3518e8a990f 0x1aec5ed814118f1 0x3a4627784be98f3 0x37b46218e130d89)) (q (w 0x5f42364e138d5a 0x154459c84630d5e 0x310c36586c7182a 0x13a428b8b550566) (w 0x2fc4363446d8366 0x5f459c85510d96 0x2fc60d984e90a9a 0x1b94341809706b1))) (q (q (w 0x319c6204e938d4a 0x1b6c1598c049d2b 0x3ec3a44e978daa 0x2a4a74cc4d1099e) (w 0xa0c1b94a938d46 0x3a760c0816a9d37 0xa0274fccc50b3d 0xa9a750ca5704ea)) (q (w 0x29e2751c27d12f2 0x144c3b54a7990f2 0x2872752cc670d96 0x21444298ea79a4e) (w 0x1cc034806d10f2 0x386c3b34ea9800e 0x386e36286c708d6 0x395a755c16f1b7d)))) (q (q (q (w 0x2cc41dd4e578d4a 0xaec1238745010e 0x19b434787d50dae 0x36823a2c7cf05f6) (w 0x8fc1dc8be704ae 0x12e400387d1002e 0x2bbc04d87c9013a 0x1ea41be83a7074a)) (q (w 0x9043e683b50a82 0x36863ea8d1f0f8e 0xd44229c4531255 0x1f341858da11d5b) (w 0xed41b482370482 0xc2c6f44da1862a 0x123e1c1848e9bd3 0x37a43e64eaf988e))) (q (q (w 0xda43ea82371d5e 0xc62758c315076a 0xdf41dc82570e8a 0x168c7588c351d5e) (w 0x1f7a3a2c3b50faa 0xd323a2c7451b42 0xd361dc843904ae 0x1f34185837d1d59)) (q (w 0x8dc5c68eaf069a 0xc541da83690faa 0xd363ea8d1f0e8a 0x334c6d28545077d) (w 0x1ab45f3868f18ce 0x13523a2c50d0a26 0xfd45644da18a46 0x135c25f84c5096e)))))) (q (q (q (q (q (w 0x3abe3d482f49d5b 0x281436b8d750771 0x1f22758c6ad0d1e 0x3ab43ee89371262) (w 0x3ab626b88e31d5e 0x32443ee8c1b11c5 0x135c3d48e190f92 0x3ab4758837d0f96)) (q (w 0x347c3e34e198b46 0x3ab43e587d51c32 0x3ab635e868a9c33 0x368a757c4a70cbd) (w 0x95c19f4da38d5e 0x3ad60ff89ee9d67 0x1ed26a6c6bd1a99 0x21f275bc8f1122a))) (q (q (w 0x1af430a82a705e2 0x3ae63d98af71032 0x24dc45684b90f69 0x360426a4ebb860a) (w 0x360607b8c551806 0xcfc75ec2bd18ad 0x3afe12086211356 0x212a6e6c5d71b99)) (q (w 0x4f45314ec19d0e 0x3b0e039816906de 0x2bda667c633199d 0x12f2762c61f0c2e) (w 0x2400883dd07c2 0x212a763c45b0026 0x1a4c4104ec9953e 0x23ec1b84ecb988e)))) (q (q (q (w 0xfd41f78cb49d9b 0x386670c87de996b 0x12bc5e68cd51be9 0x7541ed4df58962) (w 0xf4c0ea88789d9f 0x25ac2cf41d587b6 0x107a4b5c3fd0456 0x1c6424986fd008a)) (q (w 0x22ca768c9e511f2 0x1ed2100c201041a 0x1c54d88190552 0x3b4e27d86748553) (w 0x1ed25cfc1d1173d 0x5ac0b2806d0282 0x180c60e4ed5800e 0x36dc1f283fb0552))) (q (q (w 0x1c2c2831510ba 0xdcc3da81450d12 0x9d435d8d9106e2 0x7346c480350756) (w 0x200400387b31daa 0xaa662385db1922 0x336475c8e0d1091 0x28bc55983e51056)) (q (w 0x210c36083191c62 0x84c2ed8c911002 0xac45758246983b 0x1346d48267023a) (w 0x164437e875b0e82 0x293460e8b4f12e2 0x5a40a28017063a 0x176c648880100da))))) (q (q (q (q (w 0x128c03342478426 0xaac13a88190136 0x1ecc30188ef105a 0x91a40cc14500da) (w 0xf9436184c509ae 0x20642c685910cd2 0xc5403681690302 0x176c1098c911002)) (q (w 0x1afc57b4247832a 0x33bc732888100e6 0x214c3da814119b6 0x200400387b3048e) (w 0xaa43e78ed51922 0x35a2123cc911002 0x20ac2d882a98d4a 0x311c18c89d90ce2))) (q (q (w 0x102c508884d0806 0x1bbc4a18841108e 0x180240cc54112ca 0xa0c50984f9174a) (w 0x13144a287b519ce 0x13bc4ad8ad91c16 0x25b427b882b0c06 0x3b544008e2913b2)) (q (w 0x210c40c884f0d5a 0x15044b28c47029e 0x306a40cc2471096 0x20642ef884109e6) (w 0x384240cc2471096 0x3b544004aeb8806 0x82c3e7854112ca 0x37ba40cc7cf1032)))) (q (q (q (w 0x3b142cf496581b2 0x30762618685096a 0x1b40af88531101 0x21d44778275054e) (w 0x3b545cf8c4f0382 0x91c425861b0f66 0x284c5ce8e2890eb 0x308c72b8e75109e)) (q (w 0x99c16f82b1046e 0x210c275804d1b52 0xc540888369188e 0xc6417b89d91056) (w 0xfcc4f34b9d8416 0x21042ef8b9c93cf 0x53c43a880113ce 0x20642a082471096))) (q (q (w 0x80c17d831890eb 0x21d41088d56973b 0x211a40cc819173a 0x99c13582b11c6e) (w 0x37ac42085df083a 0x38400d80270f9e 0x1b1445987410c06 0x19b417d82fd0ede)) (q (w 0x276418c832118ce 0x210c50c85130a1a 0x211a3a0c8490416 0x20043a0887589b6) (w 0x206442482471096 0x33be0a08e728e83 0x30741fe88530f6a 0x1c3d98ed5189e))))))) (q (q (q (q (q (q (w 0x12e44ad882a983b 0x8a418c87b505f2 0x212c0038c1d03fe 0x33be1898cee983b) (w 0x1d0440c82471839 0x1d063518c00848f 0xcfc15e80f91da1 0x19c42ba85730cca)) (q (w 0x39ec50385b70a4a 0x1a4c120840309b2 0x15dc70a46658bbe 0x130c6a0868b024a) (w 0x206635184f10d72 0x350423c812502d5 0x192c3004c1d8986 0x2b846b88ccb0132))) (q (q (w 0x2bdc35b857d0c72 0xc43da4ae18d46 0x35041848307024a 0x307457088190986) (w 0x21042058665109a 0x38bc41584bf09e2 0x210c4238693006a 0x21d412388170a82)) (q (w 0x20660f682308063 0x5ac747807300de 0x1a14092832b011e 0x2b846a084b70d12) (w 0xd4717840b096a 0x1be2a088470d26 0x200460ec60d0b21 0xfe449b884b1d1a)))) (q (q (q (w 0x211426287b507ca 0x19944268ae100de 0x210c420840b0bbe 0x38bc41584b7096a) (w 0x91c40b8541006a 0xc4423869310ea 0x24dc45687b480df 0x1ba570c4b70d12)) (q (w 0x176c60e4d579962 0xf941f9884b1d1a 0x1bc57088011aae 0xc612388170062) (w 0x213a037c5db1d05 0x2b864b6836700d6 0x4fc2cf83290c06 0x205c3d98ec107e6))) (q (q (w 0x12dc3448685048e 0x1a240474c1d8062 0x2934438408f896e 0xb7c16b89a50e32) (w 0x2c0c746860d0c0e 0x13452e808f1096 0x211c60e88410bbe 0x1f3c12388171086)) (q (w 0x1642047c2870062 0x3a343068871982e 0x213a581c2871096 0x20ac5028c1d9c5e) (w 0x348a6abcb7b1cea 0x30726b4c7210482 0x2dec6ab882b0d1e 0x8ac5708eb6983b))))) (q (q (q (q (w 0x307447c4ae1967a 0x213c5098b010a1a 0xb7c16b836700d6 0x7fc1158da91d6e) (w 0x18240268843167a 0x1f3c5818ae10c1e 0x21d4018808f0bbe 0x1ae4208247102e)) (q (w 0x130a43ac5e712b9 0x176c5814ae187e6 0x23c0358ae11096 0x130c2148e5c80d7) (w 0x3aec400408f897e 0x91c40b803100d6 0x2ac13540318a82 0x1ae0d880470aa2))) (q (q (w 0x1a442e984031b01 0x6945638288848f 0x14e4613428981be 0x21ec4b286ad19b2) (w 0x2c0e29c8c28958f 0x13e436a86290f36 0x284c64e860b0eda 0xa2456386ad12da)) (q (w 0xe1c4b28c4710f6 0xa2c3084289870a 0x2db428d83bf088a 0x21ec54887810f2a) (w 0x2b1e235814f0b0a 0xefc62782e11cb5 0x30a458b8b6d013a 0xe0c41d838510f6)))) (q (q (q (w 0x284c4b68ac7183b 0x2b1e75883850a82 0x1fe2613c4e3110d 0x2b1e43d8ac71a3e) (w 0xbec1908bb3023d 0xc6c1df8387070a 0x2ece0d280df1376 0x2e7c26186811cb5)) (q (w 0x307c71887f907ca 0x294c41d860d1022 0x21ec413834113b2 0x35ba1a0c8910bb6) (w 0x2fbc3ef4b9f850e 0x13bc1f2849b10d6 0x130c3ba84d709da 0x182c25b876f097e))) (q (q (w 0x7fc11289a310a2 0x21ec3e189ef126e 0x37b46218c9d0a82 0x22442ed8341173e) (w 0x2fa441f883a973f 0x11b441388f90fbe 0xefc1dd8d790566 0x1b2c305876b1bda)) (q (w 0x21ec5cf888d0a2e 0x355e4488c43193a 0x355c0d68b9f1119 0x2e7c7428810973f) (w 0x36fa5cfc8910bb6 0x98c135816f0572 0x38b43624d578772 0x349c6394d818d8e)))))) (q (q (q (q (q (w 0xea41858a6d1b22 0x255c5b54c73800e 0x2b9e5728ae69b6f 0x37be30986190011) (w 0x176c3408c171c61 0x38566278e0d9122 0x38b635f86bd195d 0x26cc446803518c9)) (q (w 0x3196036816a9367 0x38de112821f0f49 0x35d436b4e5d8656 0xd4a6bac6ad140a) (w 0xc0c00781071616 0x1cec4484b0b86ba 0x38dc39dc8111d0e 0x11b623688be9ce7))) (q (q (w 0x1fe4192835d0fbe 0x2c2c3d243259c5e 0x11b411582230fbe 0x38bc3fc8325173e) (w 0xc9644a86a5109a 0x221c408874509b9 0x6cc2a0887b0972 0x27bc739884d0fbe)) (q (w 0xd43ef846d0ff2 0x150419286cd0d1e 0x3a1c4484325909a 0x397439d89ee9d07) (w 0x12dc748473b8606 0x1cec192888d0fbe 0x2e7c4988d6e9cbb 0x35be42688951122)))) (q (q (q (w 0x6943fc8c4f17b5 0x20444af837d1392 0x39746b7884d159a 0x32b46e3473b8e76) (w 0x6941dd837d0dde 0x359c25f84ef0fbe 0x18bc673495f8d4a 0x1bbc30d86e50b3e)) (q (w 0x27241dd881106fa 0xca41ae87df034a 0x1a0425a84b7027e 0xc0c3e1895f0d0a) (w 0x1fe43528325111a 0x2e7c426873b1c5e 0x1cec4268e2f0ff2 0xbac4544325967e))) (q (q (w 0xa1239dc3d307aa 0xf4a15fc299057e 0xe6444a495f85d6 0xac43904d678d5a) (w 0x19ec65d8e5e9adf 0x12fc2af88a9038e 0x13b437a890315b2 0x65c08c4dc7894a)) (q (w 0x8f46284e5d81e6 0x397e20387490ec2 0x134c33984b10911 0x26a408d80411cbe) (w 0x3dc34a8b5b1cba 0x34de0d18d368913 0x4645a481711141 0x29c5974e5d81e6))))) (q (q (q (q (w 0xd8461387de9cbf 0x3740dd4e8d9a82 0x315c4d4873d023a 0x14ac3a4871d18ba) (w 0xe6443c8895013a 0xce44508301047a 0x21ec3e18c5513a6 0x15041be80f7076a)) (q (w 0x129427685468377 0xa140f7832a8e7b 0x371e6e3886a9d23 0x1f0c1eb82d51b52) (w 0x1346e34eb78dea 0x7fc75b8195023a 0x3dc0dd83050656 0x1f7c3e18e8d110e))) (q (q (w 0xc9441d8d4106c2 0x359c1828d268377 0xc140a289169b8f 0x32bc6e386c4922f) (w 0x27b428b87f90c06 0x10ba4f6c1bb111a 0x25b444a4dc7860a 0x180c4f685f91b8e)) (q (w 0x221c07b875493db 0x22342748aad095a 0x1a541b087df0376 0x1d56192883b1a82) (w 0x19ec340853d1cc5 0x2ab442e81bf14ae 0x1f0c28b87f902d6 0x11ec22681bb111a)))) (q (q (q (w 0x1b2c3aa889508ee 0x126223dc60313da 0x3174026833f178a 0x149469b811d01ae) (w 0x21ec44380f716ca 0x22523aac1a717a2 0x1d542a849ed95da 0x1fe40d38517182a)) (q (w 0x1f7c0dd888d09d2 0x20ec6a0869506c2 0x221a5b2c45d064a 0x22540dd888d0a46) (w 0xf246f988ca978b 0x113c162865908ea 0x194c518854e858b 0x3a444b046538922))) (q (q (w 0x197417582ef05e6 0x188c18282c50ca6 0x2f145028cd106fa 0x6ec44684e90f86) (w 0x350434a83610fbe 0x113c23d83251076 0x1ba2162c89516ca 0x295c0af82cb02ce)) (q (w 0x200c2178399154a 0x14743294167860a 0x2d940b382c48ca7 0x59e0dd87c3089a) (w 0x196432e86530dd1 0xb161eb8a570c6e 0xf041ba813d1195 0x38b41828d410f86)))))))) (q (q (q (q (q (q (q (w 0x7fc13243c182ce 0x107c1f287210b3e 0x17a402684210af2 0x172c24884a710d6) (w 0x149c31186590cba 0x27450286d71946 0x359c1cc8879112a 0x34cc52b83d706fa)) (q (w 0x6ec44684e90f86 0x350434a83610fbe 0xc1423d83251076 0x9961e081671c5a) (w 0x22541be8ca3110d 0x32bc48b8d270783 0x22341828e2d04ca 0x2232132c1670376))) (q (q (w 0x23c43546539b9e 0x52428384931196 0x194c44a8aa50eaa 0x69c2a887c3195e) (w 0x13a43fc8c150a2e 0x194e44686950fbe 0x10bc1cc85fb0dd1 0x1474182865313da)) (q (w 0x59c13287f9182a 0x13a4192883b08f6 0xd843ef81bb111a 0x83c4d241679a82) (w 0x143436142658c1a 0x1bc45d4447b8d62 0x282473945fb82ce 0x17ec28b87f913de)))) (q (q (q (w 0x35041e681bb111a 0xc24480416782ce 0xeac6c48a3a8377 0x2e7c08287f917b6) (w 0x27bc35d8e37044e 0x59c42687c3006a 0x3954192883b0d2a 0x15040b38325060a)) (q (w 0x1ac47128292879b 0x1c241b98d8104da 0x2fa471f8c3506fa 0x7fc2fdc2dd15de) (w 0x21ec01a86bb13de 0x1a540b3884d060a 0x20442a083251076 0xc946a08367079a))) (q (q (w 0xdf419e43cd82ce 0x1c8671f8cdc8ca7 0xc943aac3051ca9 0x2384739416782ce) (w 0xf3444684ef13de 0xbc697416782ce 0xc962268d0f028a 0x32ba1e6c2371505)) (q (w 0x245e155861d0c2a 0x1f0c68787bb11de 0x2e44a08d009463 0x1f0c036806900e6) (w 0x234c51840b99022 0x59c41388110172 0x59c4ec88269477 0x2d960b388270416))))) (q (q (q (q (w 0x28ea5cfcc9b1121 0x59c41382f916ca 0x2e468789169477 0x7fc06c81f91022) (w 0xc6418d837f05aa 0x28ec3ef88c316aa 0x209c5f482f910f6 0x310c0ac41f982ce)) (q (w 0x221a0acc51718fa 0x6b40ac891789b6 0x21ec0b388270ff2 0x7e43fc89c5117e) (w 0x123a0acc89517d2 0x59c4138c4710f6 0x74567415982b2 0xeec1df81790146))) (q (q (w 0xc840d98119023e 0x7aa0fcc31b05f6 0x271445f81ad122e 0x7ae3fc8167104e) (w 0x82c40880b91461 0x28c60b3882703fe 0x22446f588dd1381 0x180c6b988111922)) (q (w 0x6c33687c30d8a 0x53c08882fd131a 0x28c4190831905f6 0x20ec0f58167104e) (w 0x39843d241eb82b2 0x22c531861d0946 0x2e425c8c73000e 0x1aec3e188111cb6)))) (q (q (q (w 0xed42a0887b1c0a 0x225441d8167104e 0x7e406f87f90fbe 0x225448b81eb0fbe) (w 0x5640b3882710f6 0x307446b881083d7 0x25b470a87450c06 0x56441d87c31426)) (q (w 0x224443d8bb30ff2 0xd43ef88c30512 0xed436689b3188e 0x7ac0b388270a82) (w 0x7ae33689f282b3 0x1dac51a846313f9 0x1b2c62188950d5e 0xbbc576851713e6))) (q (q (w 0x35e40f588d11022 0x59c413887b09ca 0x27b20f5c159109a 0x7ac0ac884d0de2) (w 0xa2664a87de83d7 0x32c23a2c4f11781 0x7ac43588d787e6 0x22440b388270512)) (q (w 0xa2648f82c483d7 0x22546b386030de2 0x1f0c50986c70d96 0xa22162c159109a) (w 0xe640ac884d0f86 0xa263fc8159109a 0x3a5248bc0e11c69 0x2ee4443491f9cce)))))) (q (q (q (q (q (w 0x25b448f87670bda 0xa244d9c8950d5a 0x144c0b3882710f6 0x1f7c27482c50a1a) (w 0x26ca144c1eb0ff2 0x144c43d82890de2 0x209c27482c50a1a 0x7ac3fc87df02ce)) (q (w 0x3a92144c159109a 0x180c30d88111cce 0x13a4162850d0512 0x1fe40b3882710f6) (w 0xa263ef889103d6 0x144c2868b850ed1 0x251c5dc8a13057a 0x200c44a42c58d5a))) (q (q (w 0x72c3e18887058a 0x1fe41448159109a 0x57c15341eb83d6 0xa2652b8ea104ea) (w 0x3082228c39308a1 0x28bc41d49b38bb2 0x213464a87df06be 0x7ac0b3882702b2)) (q (w 0xe641e987f91383 0x1fe44f68159109a 0x24b406f8d4893db 0x263c6c681830fbe) (w 0xe5c17581eb07aa 0x56442687c31196 0x27b44e08167104e 0x21e45dd498f8ff2)))) (q (q (q (w 0x7aa467c1cb119e 0x27060b388271922 0x20424f6c2f310f1 0x263c3e188cf1382) (w 0xd92467c159109a 0x73c1ed83d70726 0xd924e0c16705e6 0x295c1ea816713c6)) (q (w 0x270443c809b027a 0x21344c787c3119e 0x38341ba49e382b2 0x4f44f182850622) (w 0x295c04d89611776 0x7ac2c28167104e 0x263c46789c110f2 0x278e0ac884d0f86))) (q (q (w 0x209c70682191cb5 0x7ac2ed858502ce 0x27f64c7816706ca 0x21e44f182eb07a6) (w 0x1f0c4c788cf1382 0xf6a467c159109a 0x257a4e0c3d513da 0x27040e78a5710f2)) (q (w 0x72c0e789fc92bf 0x564426898f12be 0x200c1e049e38f86 0x21343e1898f13c6) (w 0x86441343c182b2 0x7ac46785dd02ce 0x21341e08bbb1022 0x221a0f5c9e302b2))))) (q (q (q (q (w 0x7ac3788895058a 0x370a0acc159109a 0x7ae003816518ca 0xc7a162c5390ed5) (w 0xc7e1f680270052 0xf061c9830b06e5 0x107a2eec36906ca 0x144450748cf8142)) (q (w 0xc8417d821b1166 0x181430589650636 0xd04446498f81be 0x257a4f1c16702b2) (w 0x56444686f50f86 0x20ec1c9873a92bf 0x257c3fc80df116a 0x22343ef87c30dea))) (q (q (w 0x1cee0b3882702b2 0xefc12f8c27023d 0x1f7c06f81a50642 0x5a24afc167104e) (w 0x204405c8cf31d3a 0x209c3e181ff0416 0x32dc46040b982ce 0x1a942f8888711c6)) (q (w 0xc6441d867313ce 0x311c3e180b913b2 0x1f7c56388950dde 0x1cec426895f0ff2) (w 0x209c0ac888d13c6 0x37c58c40b982ce 0x22343e18a368e77 0x2d2c41d48c182b2)))) (q (q (q (w 0x138c08c80f70d76 0x74c3fc80df110e 0x1f0c460819503b6 0x22340b388270fbe) (w 0x20ea460c39902b2 0x59c41382d10726 0x257e443837d0fbe 0x18a43cd8e671965)) (q (w 0x311c69d86d50bda 0x1bd40b388270fbe 0x22543568159111a 0x38a465949e39182) (w 0x107c26689a901be 0x147429485650922 0x13435686c513c6 0x59c413887b11ba))) (q (q (w 0x21ac27588c1112a 0x56444686f51206 0x2306443895f0fbe 0xc8410589551021) (w 0x59c41387df01be 0x22a40b388271c2a 0x23040e987f90f86 0x1f7a454c159111a)) (q (w 0x59c41382f913e2 0x74c3fc88a91076 0xda40ac888d1182 0x25d205cc1670172) (w 0x3ac444a47df83ae 0x22a61be89410ff3 0x13bc3ef88c18f86 0x1f7e0ac888d0172))))))) (q (q (q (q (q (q (w 0x22bc13a8bd306e5 0x56444684ef0f86 0x13bc3ef85630172 0x38b405c8159111a) (w 0x287413e8ecc8fbf 0xddc04d4903995e 0x1f0c481890d0a0a 0x22a41bbc159111a)) (q (w 0x56444687c30952 0x75c2b448a98fbe 0x223427788c1121b 0xdda460c0b902b2) (w 0x1f7c45488c1121a 0x2e40ac888d09de 0x240c28084be86ef 0xddc0ac888d0aaa))) (q (q (w 0xdf436f87f88aab 0x1fe22aac3770aaa 0xdf40ac888d0dde 0x564377888c8fbf) (w 0x524711809a9153 0x29b41ba88af195e 0xe0c41d830b12aa 0x13bc45488950ff2)) (q (w 0x38b41bb85550fbe 0x2e40ac888d0f86 0x382c47087a486ef 0x2e40ac888d09de) (w 0x385453d83410aab 0x5644468167104e 0x75c2508ad68683 0xdf427787f91282)))) (q (q (q (w 0x22343e183770682 0x166a1a0c0b902b2 0x158c2b0864f0c9a 0x7bc13f88fb115e) (w 0xdd4470857b06ef 0x3a0c70a855506e6 0x223427787c30616 0x204440480b902b2)) (q (w 0x12860b388270682 0x15ec1b9837706e9 0x38542aa88e10622 0x56444684ef0f86) (w 0x59c41388090172 0x20ec5cf83411022 0x20440b388270942 0x23ec1ba43418682))) (q (q (w 0x23ea1bbc00f0622 0x282c1b983710626 0x1aec37286e706ee 0x2e40e681ea86ef) (w 0x12861a08159111a 0x2372326cd57077d 0x44443d864d1286 0x2e41a081cd029e)) (q (w 0xb740ac888d0dde 0x19360b388270416 0x128632684a11021 0x188c36a85291c51) (w 0x36cc309828314de 0x12fc4708887096a 0x21ec3e1855507f2 0x33e4356814f188e))))) (q (q (q (q (w 0x13bc56c84c517aa 0x128444a81eb1022 0x2e40e68167104e 0x37441a08159111a) (w 0x128444a81eb1022 0x5644468341039a 0x13bc44641eb8172 0x28921a0c0b902b2)) (q (w 0x221c256812b09be 0x224470584bf00b2 0x12a426283e51c62 0x158c28e886b130a) (w 0x1bd44a188dd0682 0x22340f5884d03b2 0x209c62380b902b2 0x2d8c4a540b982ce))) (q (q (w 0x1e8c11a891f0f1a 0xd6c3d786ad182a 0x1ee400680030016 0x1f1429184db0cee) (w 0x1ef401c803b1aaa 0x27fc5aa41598f62 0x1f5c312850d162a 0x1ee466884dd0a9e)) (q (w 0x1ed40d9852309b6 0x564006800b0006 0x2e434684f5081e 0x35543e28b290d4e) (w 0x2c00a80390076 0x1ec43de800d0006 0x56633d84bf0222 0x5643d4835f0069)))) (q (q (q (w 0x1a3401c803b1aaa 0x1ea20acc7b11652 0xf94539416799f2 0x12fc27684c30f6e) (w 0x1a9c05c867b0baa 0x59e3de816709c6 0x1ec20f5c6f516b1 0x4c20acc15902ce)) (q (w 0x4c601b803909de 0x25b429486251c4d 0x1ee450986d90dae 0x150435687bd0d1a) (w 0x26ec7194167829e 0x1e8c0988341801a 0x34001800b02ce 0x328c00a41318172))) (q (q (w 0xe4c1a487b50262 0x1a9c3de815906fa 0x1f1400680030016 0x1ec401c803b1aaa) (w 0x284c713896c8263 0x14a44a387b9029e 0x1a3c36b86250db2 0xc2c1ac837d0d5a)) (q (w 0xe401d8d550f8a 0xdf41a087a31d62 0xd641c987b50f7a 0x3400580030616) (w 0xe401d8d550f8a 0x1ebc68f8dc882b3 0x44401a8bcf0a82 0xdf43dc86ad02b2)))))) (q (q (q (q (q (w 0xd641c987b50d1e 0x3400580030616 0xe401d8d550f8a 0x2b42098c7b10262) (w 0xe4488415983a6 0x30da0b3c4d7006e 0x135c197834186c6 0x12fa0b3c1670262)) (q (w 0xdd41a4c14d0a0e 0xe0c18287930d76 0x4c404883bb06fa 0x30dc1b087b5032a) (w 0x135c0b3812b039a 0x2c00680370072 0xc0058ac90006 0x136c3de4167801a))) (q (q (w 0xc0058167002a 0x3142684167801a 0xcbc0e583628943 0xdc01c812b186e) (w 0x180c3a145558262 0x145c51f85250272 0x35e43c6873511aa 0x31f428783c911a2)) (q (w 0x7fc2aa87a303be 0x24404487b90632 0x34001800b002a 0x59c3d782f90f7a) (w 0x4ac0ca8c370262 0x1eb209cc0370072 0x3a2c3e145559392 0x7fc4e187c11216)))) (q (q (q (w 0x193601e803b0656 0xf94344867b0aaa 0xd44a284c5097e 0x4ac1b081950f6a) (w 0xe40058139186e 0x1a5401b800d0006 0x12b425f41398262 0x4642a2855589a2)) (q (w 0x1a36098869501ee 0x148c3c986f10dcd 0x2c25f84ad09a2 0x5439ac00d0006) (w 0x1ef400680030016 0x784048853d06fa 0x2443de80f70112 0x3409c8e3302ce))) (q (q (w 0x116a0f0c1310d2a 0x1bb4317816b08f2 0x1ed426283830f26 0xdf428b87350f46) (w 0x3dc048853d03c2 0x38cc34a81670f7a 0x2c00a81310272 0x786489800d0006)) (q (w 0x4394851701d1 0xc042a2811d0036 0x274c31d82d105fe 0x543de813101ee) (w 0x600680030016 0x2b640008cbf03c1 0x2c00a87bd0d1a 0x3409c8e330006))))) (q (q (q (q (w 0x90405c400182ce 0x2e20f0c1310d46 0x16543db85c50806 0x229432682311836) (w 0x1a24256867b0656 0x251426284bf07ca 0xf401d800d0006 0xc00580150262)) (q (w 0x18ee00681391c66 0x18ec3e285230aa9 0x59c001800b002a 0x38cc09880f70d2a) (w 0x1f022aac00d0272 0x340c20884650bc2 0x16bc3e1818f0e92 0x19ac2578bb90c46))) (q (q (w 0x13742a584d10362 0xae42918da10716 0xb4407b82f9067e 0x1196098869502ce) (w 0xf401d89450b91 0x11943c986330d46 0x38cc00085550f5e 0xc00580150272)) (q (w 0x3845ee4001801a 0x3dc17c8d1088cb 0x1ebc00080b90262 0x38cc09886950aaa) (w 0x63de800d0272 0x19cc05c85af067d 0x368431184d1084e 0x1aec3e28bb90a46)))) (q (q (q (w 0xec33f86770d56 0x1d2209cc13101ee 0xcfc5dc85af1a72 0xe241c586730cd6) (w 0x148c21b8da109a2 0x109e207813101ee 0x18cc681842d0985 0x162a216c0010f86)) (q (w 0x31fa2aac9710052 0x904216463b8362 0x2c00a84270f26 0xcfc256800d0006) (w 0x1a540b3867301ee 0x3af446c442d8262 0x4c434a87b9067e 0x175426885250482))) (q (q (w 0xc0058015085a 0x59c07b800109ea 0x3471981310d2a 0x1f0c3518e4e8c9b) (w 0x109c3c9837d0c9a 0x10b4268851d0272 0x38cc07b800109ea 0x54098869502ce)) (q (w 0x4e600680030016 0x193609887b91b35 0x149409c89d30672 0x427a842d09a2) (w 0x1a540b38e3301ee 0xc00580150262 0x258c4e94139801a 0xae4525468d8262))))))))) (q (q (q (q (q (q (q (q (w 0x1ee43468963067e 0x149409880f70d2a 0x1a360d985450362 0xcfc15c82410e91) (w 0x1cd607b869513a6 0x134409c868d0239 0x13d421380f7085a 0x59c00a8e330002)) (q (w 0xc00581310d2a 0x35bc1334139801a 0x109e0268da91332 0x1ef2216c04d1511) (w 0x1a3638f81398272 0x116c03985fb0f59 0x1ee40b58165028a 0x17ee19581ff0262))) (q (q (w 0x15ac3428c170b1d 0x1e3456687c11d1e 0x17ec3d181ad1392 0xc9c195812503fe) (w 0x1f0c6b883050d76 0xec3dc8a210cca 0x1ef427887b7007a 0x1ed409c80350002)) (q (w 0xc005801502ce 0x4c434a868d001a 0x1f0c50887c08bf7 0xf43dc8665145e) (w 0xc0058aed0f26 0x540988167001a 0x1edc00680030016 0x409c87bd09e2)))) (q (q (q (w 0x1e4a346c5fb0f5e 0x31426885231422 0x1f0c3e0898d0192 0x1a343328a2f0406) (w 0x1ee418d8319004a 0xc0058015007a 0x13c43db8111001a 0xbe400081390f7a)) (q (w 0x1a540b385fb0f5e 0x51422d40018262 0x4e60b5816500e6 0x17ee13180a304cd) (w 0x19d20f5c1eb1441 0xcc646c83310b5a 0x127c30e82ef0cb9 0x1afc22d82850dea))) (q (q (w 0x341b883750bfe 0x2abc0b545ad8126 0x1af40a6845b03a6 0x24400586810a12) (w 0xa6c53a807688b7 0xc0e989ef02d6 0x17fe0498089001a 0x474339804d0e69)) (q (w 0x3dc26884d51a6e 0x340ca81d91c66 0x4c400081670d2a 0x297c1428ad10d1b) (w 0x116c1b985ff0f46 0x1b541c586230b5a 0x1ab450283051232 0x34001800b0f8a))))) (q (q (q (q (w 0x24400081310d2a 0x16b63de80890126 0x1a3446c80f31c65 0x2b4412085d503b2) (w 0x1ba435186230172 0x297c47d82850dce 0x1aec1cc8dc7154a 0x4c40498091060a)) (q (w 0x1e8c00086f30f7a 0x1a36001800b001a 0x38cc12381f30f6d 0x59c098800d03b2) (w 0x7ce00086f30f7a 0x341b08bf31c65 0xdf44e947358262 0x1cd473f83d51c66))) (q (q (w 0x1a5401b800d03e6 0x437987bd0262 0x7641b08e7e83e7 0x1a3634685ac8e6b) (w 0xb1c6568d7119cd 0x7cc26181e10f86 0x12fc0e9816b09da 0x1bcc01e803b0d1a)) (q (w 0x22841be84ad0b5a 0x59c2688673067e 0x1cd471980f70d2a 0x4c400680370002) (w 0x55408e41e18f7a 0x16b64d4804d03e7 0x18343e0873d0f6e 0x38cc07b8167007a)))) (q (q (q (w 0x3401b80010e6a 0x3afa346c7bd0262 0x1ee4244811b1cba 0x4c407b81670d2a) (w 0x22cc17f8c588913 0x327424480d701ba 0x1a343c68acd0f82 0x310c36386c50a32)) (q (w 0x1a543dc80030016 0x439a8e3301ee 0x1ef4098800d006e 0xc005800d0f46) (w 0xe3c3ab878e8913 0xcfc0be82b90a5e 0x19b435684ff13a6 0x3dc2a086950912))) (q (q (w 0xdc00087351c66 0x7843de8131001a 0x397c13544898f66 0xce45cd864d023a) (w 0xdf429589d31742 0x371c1b981eb0f8a 0x27bc2ff845b03fe 0x14740b387b9060a)) (q (w 0x3dc0f08165029e 0xdc39a8e330f7a 0x74c0988541001a 0x78600084890f66) (w 0xed4098832f1ca9 0x7ae0f083050222 0xd26048800b0691 0x242c1d98e8f0f85)))))) (q (q (q (q (q (w 0x251456c83e506ea 0xcbc01e803b098a 0x7fc1a48305076a 0x1e3456687c113de) (w 0x4ac0ca81cd1392 0x4c40f080370072 0x34001800109de 0x2440f587a90016)) (q (w 0xe44a640918126 0x13bc48841e1806e 0xdc01c80df0f52 0xe627781e0806f) (w 0x1ef4168837d02b1 0xdc3d180391c66 0xc6c001800b0f66 0x1ebc006800105f2))) (q (q (w 0xdca0acc1310122 0x1f04142885d189e 0x1dc466844f08f2 0xb441be81590f5a) (w 0x5ac01c8e330f7a 0x1e8c0e980930112 0x4c417c831b006e 0x3400080910f5e)) (q (w 0xde3d980030016 0xd0203bc36507a9 0x1ea4277832f076a 0x343d1831b01be) (w 0xbe401b80030016 0x409880910f5e 0x13b467487b68007 0x3401c84bf1c66)))) (q (q (q (w 0x22600180010262 0x1bf419887871cd1 0x134c12185af0b4e 0x3dc4b2837b067e) (w 0x12b401c8e3305a2 0xc6c18c8089004a 0xbe40008541001a 0x1a540b380910f5e)) (q (w 0x1b3400180370262 0xf401d8d710172 0x123c3e240398f7a 0x2443d787b90072) (w 0xe601b81310d2a 0x38cc72180f71d65 0x24c0ca81cd077e 0x400182f90632))) (q (q (w 0x2443d78695006e 0x6006800b0262 0x4c417c88d10f59 0xc01c80010272) (w 0x1aa2000c0910f5e 0x178405c40038b46 0x362d1840c8017 0x2e201bc5770171)) (q (w 0x168c2c140398afa 0xf62dd80b88077 0x2e2044c5bd0171 0x16fc05c40918c66) (w 0x4c62e280b88127 0x2e209cc5c10171 0x172405c41598b86 0x7862d1825282cf))))) (q (q (q (q (w 0x2e20f5c5e50171 0x1a9c05c42538bc6 0xcc62d185e8850b 0x2e21a0c6a30171) (w 0x18b405c43498afe 0x103631c80b88767 0x2e222dc5b90171 0x93405c44898c6a)) (q (w 0x93e12780b8849b 0x2e2125c24b0171 0x27e405c448f9316 0x15de4fb80b889ff) (w 0x23722beca330171 0x2c8405c457f8b46 0x169e5c480b88b07 0x2e22dccb8b0171))) (q (q (w 0x2c8c05c45bb94aa 0x16fe4c380b88b7b 0x2e22e0cb1b0171 0x31b405c45c39422) (w 0x17264df80b88b8b 0x2e22f0cc770171 0x171c05c45e3981a 0x17964bb80b88b8f)) (q (w 0x2e22f4cba30171 0x207c05c45ff9956 0x18ce43180b88c5b 0x2e20d5c5a30355) (w 0x25ec05c46359b06 0x193662580b88c73 0x2e2346cd710171 0x24e405c46a3989a)))) (q (q (q (w 0x1aa62d18a8a8d4f 0x2e239ac77b0171 0x367405c473d9952 0x1dee52380b88e87) (w 0x337a0fac5a303e9 0x367c05c47a58b46 0xbd617a80b88f53 0x9523d6ce090171)) (q (w 0x370405c42558b46 0x1ec64c480b88f5f 0x2e23d9c5a31b59 0x168c74447b79526) (w 0x1ef660080b88f73 0x2e22fec5fd0171 0x1d0405c47c19d1e 0x1f0e66780b88e83))) (q (q (w 0x2c2a05ccde90171 0xe8437445a38b46 0x1ab448f47c58c6e 0x1fe66bf8e928fbf) (w 0x1532404c00110a1 0x20aa408c5271662 0xfec23e481f80ca 0x134573811a904f)) (q (w 0x10145a0483b96b6 0x21461058a52909b 0x180c431c5170d95 0x26e000809a90d7) (w 0x21f243cc00110f1 0x4440487b8002 0x220600088ca90fb 0x23ba443c00112e5))))))) (q (q (q (q (q (q (w 0x4401488d8002 0x2246000893a9007 0x1baa44ac0011281 0x448d46eb8002) (w 0x22a60008950914b 0x2582173c00105cd 0x422548af8002 0x230600089788897)) (q (w 0x115a1f0c00107c1 0x41ee44578002 0x214e000885287bb 0x1152465c001139d) (w 0x442b44558002 0x23360008a2290af 0x2faa46ec0011675 0x42df48ef8002))) (q (q (w 0x23ee0008bc88b7f 0x1792481c00114ad 0x41f145e58002 0x24360008a6287c7) (w 0x35ca488c0011b19 0x467949198002 0x1ea600087a89237 0xbd248fc0011241)) (q (w 0x45df42f58002 0x1eb600087ac9243 0x75249cc0011971 0x470341d58002) (w 0x25060008cb49277 0x3a824a1c0011d51 0x453c494b8002 0x4fe000813e929b)))) (q (q (q (w 0x3a8a4a8c00119dd 0x4761495f8002 0x25ce0008e7c92c3 0x2702144c0010511) (w 0xa141ac40018002 0x25de25684c292eb 0x12b420784f50979 0x1354268863b0e92)) (q (w 0x10dc07b83890716 0x62a21bc5230a82 0x62e0078279000e 0x2edc0ea81c31195) (w 0xacc051840892f3 0x28f40bc89a11ac2 0x90417c8c47067e 0x60c05d809a8813))) (q (q (w 0x46a05dc3d50582 0x28a41a8497b81e2 0x355a4c2c24d0b4e 0x29f24c3c3bf0416) (w 0x4241a749898622 0x17c388870a9317 0xbcc454405f809e 0x1c2e1af83d507b6)) (q (w 0xf62388c35f1539 0xe6c48849a19152 0xdd21cdc70b07a6 0x6641dd49bf90f2) (w 0x262442b83749383 0x278e2058130939f 0xd24142830d0d15 0x27b604886e293cf))))) (q (q (q (q (w 0x37e24f8cb0f1391 0x168a4fbc35d0606 0x70c44045a38d4a 0x524fcc39b0387) (w 0x23ca4fec3070612 0x4b2508c4b7027e 0x2443724a218212 0x23cc2614a238682)) (q (w 0x3332479c3f31782 0x28966988ce70c32 0x28a600580370f6d 0x18aa518ca1f1019) (w 0xae41304a33857a 0xc845b68117146f 0xb741df8aef1cce 0x115a51dc20b10e6))) (q (q (w 0x28941b983fd0506 0x8d455a8ccd0282 0xe4c62787f50c06 0xbdc33680df0d8a) (w 0x3a1c44588d10642 0x1f6c51d88490416 0x28ee481880288af 0x28c441b84571019)) (q (w 0x291e647888a88af 0x8dc72b4a558416 0x395a52fc2f714af 0x295c2da4a638616) (w 0x311c18c82f70ce2 0x174c44184030416 0x28c441b880d10ce 0xae40cc870294af)))) (q (q (q (w 0x35e44e48ded04c6 0xb74105898715de 0x444439835f1092 0x219c2e98a5714e7) (w 0x115c5188837101a 0x1bac53981f094af 0x1d14253822d0baa 0x20342f3854712fa)) (q (w 0x20dc3528457062a 0x222c0068a571462 0x115c40684f11922 0x29cc2f841f194ae) (w 0x1bb4728837492fb 0x2442f883430d4a 0x7c451888371452 0x28c441b86bb0752))) (q (q (w 0xd0c56e897c8687 0x28c441b8457101a 0x129c278843a8687 0x28a41fb824f0136) (w 0x16e400a805303d6 0xfde08381090122 0x291a4bec60d1841 0x222a1fbc20b07ee)) (q (w 0x102c2ef85c312fa 0xd0c10583f710ce 0x28c441b880d03e2 0x5c45941f188ae) (w 0x18d42e080150a52 0xbec17e86090c1e 0xc64362800b0ce6 0x24c444580370416)))))) (q (q (q (q (q (w 0x1ab4439889d0816 0x25721a1c2851106 0xfde01b896d0c06 0x41c1a1897d84a6) (w 0x180c683434394aa 0x1b72523c5e70d8a 0x29643ae831f863e 0x25b4339860f0ed6)) (q (w 0x300c26986250c4e 0x174c2018abf0a52 0x222c5238867113a 0x3b444183431262) (w 0xd7c3568c4710e6 0x19cc18f8a588687 0x311c60184d30c4e 0x31f407e431f8806))) (q (q (w 0x1ccc2958e29063e 0x183c3b5875d1c4a 0x14a42e98c6712da 0x21cc441889d157e) (w 0x20dc1af8111188e 0x223c623803510ce 0xd7c142893e81fb 0x311c01a834301fa)) (q (w 0x3f62c28837111e 0x3f444786ad148d 0x2034518845703e2 0xc7e278812c81fb) (w 0x7c444780fd1ba9 0x20fc41140fd901a 0x327c01a41f181fa 0x208c0f888370d2a)))) (q (q (q (w 0x3f4411830501fa 0xd840e583e28687 0xf8e07e88230686 0x27c1368c0b0521) (w 0xdf41c081b906e6 0xc1457789c91c7e 0xf8c42482dd0d76 0x4444068873029e)) (q (w 0x208c0f888370686 0x146471e409f81fa 0x203443987210687 0x21220f8c1f1106e) (w 0x27c3fa81f10e3e 0x2a5204fc0fd1046 0x16ec2cd81f18582 0x17921f1ca29006e))) (q (q (w 0x115e65d85c51102 0xd041f88d310d72 0xf8c309840b006e 0xf8e005803709fe) (w 0x220a2f2ce871019 0xacc31547218d26 0x23242d981ff04c6 0xf8c19582410baa)) (q (w 0x1dbc37883050f32 0x19a428c888f106e 0x1b2c4b6835b0cda 0x310c6a086c518ce) (w 0x21cc2f2888b0e42 0xf8e07e8823101a 0x332a2f2c5e711e5 0x243a399c681096a))))) (q (q (q (q (w 0x24a2479c80d041e 0xa2c6e6490f8bce 0x2034433804d04ce 0x90404f87db0baa) (w 0x179c68484c29463 0x180c5188a4787e6 0xf8c406860d1116 0x36c425b8ae09463)) (q (w 0x20341f1860d1116 0x130252ac0fd1046 0x220c27a8403138e 0x29544338abb009a) (w 0x18344458db1096e 0x175404f87db101a 0xca407e882307c6 0x28c441b830306b6))) (q (q (w 0x35d24e3c0fd1046 0x28a4710888f1cea 0x108411b82b105be 0x177c02682671b52) (w 0x7fc4338abb07ca 0x2c2e488750d4e 0x222c39089c7006e 0xf8c301860d0c1e)) (q (w 0x27c3ed880d10e6 0x12dc04f8e8087c7 0x2b8407e88231b62 0x3f44118db1096e) (w 0x16741fe89fc8e43 0xdc00587210656 0x208a390c0fd1046 0x28c607e89c793de)))) (q (q (q (w 0x130c1f9842d10cd 0x28c40ff8db1096e 0x2cfc40f87210baa 0x3f441183e3076a) (w 0x222a390c09f0fb6 0x295640687211826 0x130a52bc93b0985 0xd04048873311e6)) (q (w 0x183456e8a550de2 0x23ce390888b101a 0x2b1427c85c11105 0x27d43b6867b03d6) (w 0x19bc1f28a4d0986 0x181c2c886c30ad6 0x23cc44786ad1172 0x27c1f1887315ba))) (q (q (w 0x2034390888b0c1a 0xf8e51881ff14aa 0x1bc44558a3b06ed 0x1c861428b048b83) (w 0x219a479c3831d61 0xb7404f87db1c82 0x28c61f18849101a 0xbd41f98a110985)) (q (w 0x8dc07e88231462 0x3a1c4454a318016 0x98a518c80d1462 0x203416e85d51d6a) (w 0x3f44118a31046e 0x36c2518c3e31092 0xdf44f78c4f17b6 0x3a144f88aef1116)))))))) (q (q (q (q (q (q (w 0x3f4411880d0baa 0x27c3ed83e31092 0x17840a58a249477 0x223c6eb800b1b62) (w 0x28c41b38e2f050a 0xf8c4f78d411476 0x27c407e8823013e 0x212404f87db101a)) (q (w 0xdc43a409f87c6 0x19b44c786c481fb 0x521f1c0df0636 0x203604f80070972) (w 0x174c441889d1b89 0x21f40b2498f90ce 0x540a089f19cca 0x289604f80071312))) (q (q (w 0x252c30e86151abd 0x24b2518c09f0512 0x12aa0c1c1830302 0x3a9a496c0b308ea) (w 0x1b4034801510f2 0x27a51dc09f000e 0x72c17349199232 0x246604f8919006a)) (q (w 0x240c465839507a5 0x28ea1cacbb7037e 0xaac4d6806d1312 0x1cc51d49ad813e) (w 0xa644604a3b813e 0x1b4144816a8533 0x34a2144c09f0532 0xa660df89031196)))) (q (q (q (w 0x4c2460c8c10545 0x8a414c4a558802 0x250c627816b144a 0x336c00a4299813e) (w 0x27c00388ad1476 0x8944fe4943860a 0x27f604f832d064e 0x147436986e9111d)) (q (w 0xdf4339862309a2 0x3dc310833f11b2 0x1a442e88883158a 0x222c41b87db0482) (w 0x249c01384088da7 0x21cc10985d11216 0x242a204c111081e 0x188c4d54a3b9d6a))) (q (q (w 0x27f253ac73314e7 0x29d401a8a7986c2 0x28ec1f289e90982 0x1b4c27884091046) (w 0x10264458691106e 0xe6a369c213183d 0x27c01a82ef06be 0x28ee419890a8737)) (q (w 0x36d41944a758426 0xd741818a7d8b46 0x13c41cd8a751046 0x52544c691013e) (w 0x7d453d891d01a2 0xeec1be8de10d76 0x27c3528e2f161e 0x296410a8de69517))))) (q (q (q (q (w 0x220c562890b03ce 0x131425683e50cea 0x32745bf860b097e 0x1f6c2b6887312da) (w 0x79e34886ad1986 0x38c430582fb0eb5 0x84c18e8bfb0632 0x203400b8de11046)) (q (w 0x2a4e2e887db013e 0x208c7098a8b111d 0x1fd458783e30776 0x21cc4248c9d1526) (w 0x30aa1f1c7db081e 0x208c3fa8a938426 0xf4c1eb835b1462 0xf8c04f82ef0726))) (q (q (w 0x222c2048a890fb6 0x20dc75a899887c7 0x10261f18867009a 0x2a2c44784f503cd) (w 0x1f6c2048b3f1092 0x29f20f3c3e31116 0x27c181839b06ba 0x228c44144098d22)) (q (w 0x222c0f38409106e 0x2c1a0f3c3e310ce 0xe6a204c999082a 0x10543ed85b10552) (w 0x102441b8691009a 0x84c2e8856d0b1e 0xf8c43381e71046 0x100c44142a99116)))) (q (q (q (w 0xb5432c86230b62 0x2fec30182a904d6 0xcc40f388230426 0x222c2b685d10d22) (w 0x1fd20f3c3e310ce 0x27c25c832101be 0x273c69842a98fb6 0x1984253849d10f2)) (q (w 0x5468282a905de 0x15ec41181ff0452 0x2ec4532897f0cfe 0x186c2f383f310ea) (w 0x3d460142a9813e 0x2ac32e8e210c46 0x36a413382d50562 0x124402684030baa))) (q (q (w 0x7fc482859e8737 0x107422f83e50736 0x1f6c27a804d083e 0x227404f861b10e6) (w 0x175415488670806 0xeb4374439b83ce 0x1974177888d006a 0xf9428e84190922)) (q (w 0x19bc311859f0ae2 0x186c73d85b70ad6 0x219c201889d013e 0x1a740f385d50552) (w 0xec43fc43e38736 0xbbc4468647006a 0x1e44297449d813e 0x10fc23184610f1e)))))) (q (w 0x15c40bd8e210e12 0x100c2d88c030cde 0x127432e44b98d3a 0x124425c86230cae) (w 0x227404f861b10e6 0x175415488670806 0x8dc1cd81e70d3a 0x12e61208837047e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,140750441873568),(1,139654554108007),(3,11611168925),(4,128657491853445),(5,15638241382),(6,1630311),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(17,5435953191799048394387106935570448),(21,8560320693276646097048),(24,105563653152832),(26,1144037463540572278),(27,15369789542),(28,15772442726),(29,1053967672365301863),(30,131406874599526),(37,23576746954839452496838665),(43,83572548509828),(44,109960827576452),(45,109961364447364),(46,628911625031406149846450970654),(47,188188647669256628425568886788),(50,106115086336028),(51,62871706564247692854304901),(53,31435650392710204841205777),(55,6778363940),(59,77378373754332715907547288),(67,1824000733125787664),(68,135805726416998),(71,1153051261073432752),(72,17114718310),(73,9076870068534930620518),(75,5571448186699267104838),(76,12215214247),(77,11678236816),(79,15033794656),(82,436900846807162889),(87,918828891447042180),(91,1787958192144269316),(92,855785096552431718),(93,77378373754333815217905815),(95,9445804952208547651729),(105,13154607251),(126,129757741654118),(127,572013783363862583),(130,10671562899),(134,88520887820434),(135,100066162565266),(144,8449428540408032542774),(148,60453338465729464969191577),(152,9076843043636752203878),(156,9076870068534930358374),(159,1031440325292630162),(165,14698250387),(171,6044420535703748113821091779346467),(172,1071984267951915110),(176,16019927483509051410784274),(179,9076870065234516426854),(185,4686004453566807531547),(193,855785096552390815),(196,10403119255),(197,1126019765556846755),(199,274854729019146898384798203934),(213,11476983911),(219,69826908110910),(220,237708063293524588113074257936),(221,99516138307731),(225,106114751668377),(234,1153027619828400281),(240,95668720124007),(243,1153046863965642848),(245,15638012006),(248,100067437764773),(249,28110772063615235758661640),(250,9224480026828995739751),(251,100617461989529),(252,29319698103928238987485204),(253,75566239552130970010542236),(256,32039854985043496245960722),(268,57181383073837),(270,30225064149928122012286980),(279,125356406571173),(282,137451906982042),(291,633902372935540777143270563865),(293,96218475946086),(294,100616522457190),(295,100617059360870),(296,100067236438178),(297,128108474212454),(298,619041354937035028796710084711),(306,57181383393325),(311,6778749005),(312,53330676391965),(320,106114617524378),(322,16577388646),(324,71334888367893591515766880),(330,125906229543045),(331,905311496300576904),(332,1031447472923451488),(336,35738289102901),(340,1153047413722259552),(351,1053939631060721826),(354,262473817026211143488928784402),(355,125357748953229),(359,61662227387347947641569304),(360,391847256133115929),(371,869295345007591577),(378,1031443075414007910),(391,63475874371180876157657220),(398,55528894177299),(399,905324690909896854),(402,120408067317917),(408,128108407095399),(412,34088551759894),(416,17114783846),(417,5167751197),(420,15235047526),(422,5608382191298064736280),(423,855785096552431766),(426,218256615178269),(427,4989928379747248906986446492213256),(440,12752076954),(443,9445881518896952213660),(445,35737819144217),(454,15089873544343584096289),(458,1153027619828375709),(461,9445741855625618128983),(473,16040943718),(478,35738288889873),(480,137451906982058),(485,252563344060155608334577418256),(486,8449410519962142138407),(494,108312768168068),(495,109412279795844),(496,116009349562500),(497,77379517335328259241074726),(504,125909249663177),(507,1044961021121257574),(511,1026932878649892996),(514,179226167279687),(515,179227241021511),(516,3800484182883337429028),(517,1638599),(518,140203773485158),(525,98531291680770756681695240),(529,77380034168492421826535621),(531,2109583546532046702841018705977360),(533,15369396357),(534,3837386678229071593497),(535,140200686010538),(539,32569169137462630993785622929049313305),(540,237713202408993703785947955224),(547,1824016129241759820),(548,7121298997547969519769),(549,112710814679172),(552,869295345208893593),(553,9113547357509070930072),(554,14698307716),(555,77380661420849019315822694),(557,131407277252710),(562,454892702778204165),(566,53330676260889),(569,1153052362061488304),(573,7248552027),(575,75566497671433415650746522),(580,16040452198),(581,14499532685342140456964),(582,7248388125),(583,125907571605606),(586,21103644608691702721597055422102224912),(588,1513254010118275088),(589,1513262256791060496),(590,2854812565799986077980582474801085234230779974),(592,35666780062882019517046803),(597,1008921229187940496),(601,1787978535861379090),(604,633893003760474792564722294800),(620,3800466180030908145702),(622,4685909894469454659609),(627,436889298177040404),(639,1148545463496523878),(641,9076816020391130185906),(647,3579078226250094084125),(650,31435797881075160144117784),(655,35666890761363059643064389),(662,12913153249393756520478),(663,12913288357932669026334),(664,12913288357382577635358),(668,1787984580960362514),(669,139653010940122),(670,123160269373598),(671,139652943790238),(675,1031443075883933894),(682,3984965150914137309189),(696,35667112131297494145056841),(699,9408965492959381577830),(702,9445881498006969516134),(703,13422633063),(705,4990062092078693268100732313534500),(721,9408663735839751299175),(723,1071984266945257574),(725,4685936913316963606581),(726,3431490754611305979926),(732,1071967224515027046),(733,9408902454660233035878),(734,1062975419899781222),(735,7121267469050499432550),(736,1148553157863260332),(737,140203102093414),(738,1153061709117907046),(739,9445881511200907772006),(740,129757741351014),(743,4353895527687310065702),(750,1126001623749181592),(752,1108014716520022118),(753,855784545454309478),(754,15369576612),(756,125906229502054),(760,140200082071702),(762,436897546729070621),(765,57177155076113),(766,8449514118697630974054),(767,1108014714238320742),(771,58830852235309),(784,56629010030614),(788,1648378493627318318),(789,1648386740300103726),(790,15772000358),(793,125907571679334),(794,1044943977483362406),(796,77380661339757836670263398),(797,3579091737044815364113),(806,1148542163283918950),(808,1787984580960206852),(809,860252403705200662),(818,31133418919791602101198903),(838,1148547110884655206),(849,9445881513400602271846),(851,1062977070777794662),(852,85769893765148),(871,4686026994657910317094),(873,55530572128285),(877,69826371108926),(878,3837319124235667931153),(884,1153061708313116862),(885,140200551833744),(892,213857293451268),(893,1751958535203831884),(894,216056316706820),(895,218255339962372),(896,1842001386934575125),(897,1783468336479453200),(898,1806001730732277836),(899,224852409729028),(900,1842015131635269648),(901,1153027619761160345),(902,3252489),(904,9408708772937080242329),(905,3285261),(906,3350797),(907,1751943139087859728),(908,1765453937969971216),(909,1801489334743490578),(910,1805986334616305680),(911,12953493657),(912,869295895434543206),(914,3219821),(915,3252501),(917,3350805),(919,3252503),(920,29017208250474767954706456),(921,9445881518900173865171),(922,828762947690102886),(924,74356059205296692592320662),(925,29140078272537),(926,828762947690086502),(927,292177425612476220754058412036),(928,1148547111690059878),(929,100617059221606),(930,1044961021121560729),(931,3219755),(932,3763460089245669244944),(935,14905257468874591666192),(938,105565331562648),(939,3350847),(940,89070240825423),(941,2804229396312455528452),(942,3252549),(945,3252551),(947,32947139744651717431099436),(948,4095654622005155168302),(949,1783483732595425356),(950,32040076413534073967443996),(951,1769972933713313868),(952,1837526928123871308),(956,3285329),(957,74357498213472275128426598),(958,218256615178244),(959,900808995714924616),(962,272378244514519284621179805721),(966,774708206148550700),(968,8523710556),(969,1144003375592931454),(971,468430989316972552),(974,1026909785281298532),(976,531485236082286662),(977,729668911339962396),(978,9224480026829063118951),(979,89070240825430),(980,9224196281908314898534),(981,810737003167514676),(982,8707894635969509474406),(983,574464024742419781414476505113),(984,1108014716520284262),(985,495223168175012604337488887830),(986,864780198695960640),(987,1148545463496261734),(988,8412489973376875855908),(989,87421711753356),(990,9408947492306915049574),(991,1125997775122940071),(992,1148542163082330214),(993,1153061708849668198),(994,1153061707239137455),(1000,729666712316706840),(1003,436900846807654432),(1007,4685909886770591670297),(1013,819744202422255670),(1016,1053962173263609884),(1025,140200685863069),(1028,10872832132),(1030,8265006122472198668384),(1032,38387896309796549945917471),(1036,1026915284248993924),(1039,100059853537308),(1043,1062963875027189893),(1046,8043591160838925664396),(1049,1769541),(1053,17281748990389738748818615044338253828),(1055,12282405017),(1058,14497194117),(1062,807172572763133256171920867363),(1064,7248191533),(1065,1466500),(1066,292185285143130405016711774231),(1067,120407396147332),(1068,34088551882774),(1069,1026906480504512540),(1070,1605811),(1071,55617303037778584379998344),(1073,7248551965),(1077,15905595421),(1080,945815302355853348),(1082,129757741859017),(1084,12953575568),(1085,1126000523767685264),(1086,1125997774183284880),(1088,12953460894),(1091,131403519107230),(1094,11879686302),(1096,140200686117008),(1098,17114325136),(1099,1254504710997364850701),(1100,125908578615497),(1101,10201342041),(1102,15034024025),(1103,13422567513),(1104,3468384250457521315862),(1105,463926292795433015),(1106,12819243169),(1107,495453140528119863),(1108,106115691372688),(1109,140204242903215),(1110,99517749108869),(1111,869290397003915408),(1112,1941626),(1113,32039854985043495507607556),(1114,3691421716),(1115,125355869642899),(1116,486445941139456045),(1117,1062975420302434500),(1118,1126035161941237907),(1119,53330676531229),(1120,7121222428656917520524),(1121,53330676531225),(1122,6778429490),(1123,1044961022799421613),(1124,56629010030642),(1125,106114751766686),(1126,1153027619761332384),(1127,31435318297265438485389329),(1128,3557179437),(1129,11073396786),(1130,436900846807285789),(1131,15369576601),(1132,4058752127205888016406),(1133,617041529609068566),(1134,9224480020230516654212),(1135,74356907728502485467472022),(1136,1769619),(1137,13423018073),(1138,4353927054535982596151),(1139,9224371956382669725855),(1140,1004372544080232558),(1141,35737349365785),(1142,831925026319285446649355436048),(1143,1031443074273157284),(1144,12349513875),(1145,69825834000439),(1146,14497235013),(1147,74355727132375418844414098),(1148,32039854985043496313012240),(1149,108314177724548),(1150,1049449226176331828),(1151,8412440461270913384512),(1152,97866870866067),(1153,106114550341789),(1154,15235481796),(1155,1062977070777958596),(1156,1062977070777958601),(1157,56631627382820),(1158,923333042776555660),(1159,125909249630372),(1160,106114550341785),(1161,1794264),(1162,125906430894243),(1163,29140078239749),(1164,8264965590075619328096),(1165,1031419433430794380),(1166,137451705639066),(1167,125908578541749),(1168,972893530740859037),(1169,34088551882790),(1170,9445881521099196866743),(1171,30240126828564),(1172,1044961022799585444),(1173,16577446042),(1174,123159329702029),(1175,14497120403),(1176,8523653165),(1177,77380661150598405110907034),(1178,4686022498755333857335),(1179,12148121763),(1180,9445881521099733450896),(1181,108312969625746),(1182,1062949029674328227),(1183,1107991623554752662),(1184,128657491828933),(1185,1008912431551062112),(1186,1859800),(1187,572024229395619902),(1188,828762947421708438),(1189,869289846644121754),(1190,1067482317256540304),(1191,33551602663467881345884206),(1192,137449759285395),(1193,8191210140627843129494),(1194,137451235827885),(1195,1067479020399337635),(1196,1062977070777671843),(1197,100615851286675),(1198,1062977070778040521),(1199,8707921654817823629452),(1200,138002468020381),(1201,753715),(1202,3556974611),(1203,553999935549767716),(1204,69825297104947),(1205,1062975418490331269),(1206,1040492),(1207,9408947493956786569394),(1208,59380540940324),(1209,9371729704300569567350),(1210,7010587004609114587238),(1211,1605715),(1212,1153027619828375705),(1213,3247018783885699997704),(1214,125907571302502),(1215,129208187396292),(1216,69823350890544),(1217,10805059646),(1218,40878466845031459660372780120577851494),(1219,2109608306843768315035317463908376),(1220,123157315879008),(1221,7010591510957521100953),(1222,1254504710997364850692),(1223,8265042121578645061640),(1224,23576414949483170154922000),(1225,38084041293692784118841360),(1226,12349513892),(1227,106115020128409),(1229,5071211535723565385790823821664402),(1230,7010564482212260143250),(1231,74355948493299905312555154),(1232,77378373727311667630702736),(1233,59380608049188),(1234,486445941139406884),(1235,8560320698774203957381),(1236,40133852315668),(1237,60480052568119),(1238,71334888367899639299678304),(1239,468400752545701893),(1240,125907840114851),(1241,486444289992597540),(1242,396356901530705940),(1243,436889299586359321),(1244,9076626847213795401767),(1245,35738288889881),(1246,17047142519),(1247,1126006021661343888),(1248,35738288906269),(1249,125906229543085),(1250,53330676416541),(1251,123156308951092),(1252,4362444832),(1253,23576451797930922314285085),(1254,1153051260939010159),(1256,463926292795432998),(1257,391847256133091353),(1258,128107199168677),(1259,193135270555792614949463916548),(1260,3691421732),(1261,31133492715770148257153028),(1262,14497120435),(1263,972885284001063076),(1264,76775238983076559679799422),(1265,9076843043636886421606),(1266,3837359664878852816913),(1267,1126015367845797990),(1268,16577659076),(1269,30240126844950),(1270,9445881521099733975142),(1271,1482916),(1272,137450900136090),(1273,8188076061),(1274,123158725689496),(1275,1031424932129742981),(1276,9445602261634724929689),(1277,3247018800378709966856),(1278,123157651824736),(1279,436900846807425041),(1280,4353877509441516658758),(1281,67706524421509768941813856),(1282,69826907979838),(1283,4353868500592994476102),(1284,10738704531),(1285,131403183644834),(1286,468429891416006692),(1287,6174449684),(1288,1044961022195687605),(1289,1040476),(1290,941305654743334944),(1291,1008906378532003876),(1292,6174449709),(1293,6174449700),(1294,981896881704902803),(1295,3691421741),(1296,7969822202790015131801),(1297,1153061709118160998),(1298,1126023062682108000),(1299,1076430138118160446),(1300,140203101831270),(1301,6789226065828122878088),(1302,11073413173),(1303,6778445877),(1304,8265010636517790687328),(1305,1648386740300103743),(1306,1153061705292841120),(1307,283753167957819400),(1308,1153052360249286801),(1309,118754168840228),(1310,56629010030645),(1311,217710550695965),(1312,125355868725285),(1313,58337681378907967349588120),(1314,12013641861),(1315,15839568073),(1316,292180448849484069200078495783),(1317,38084041298201331548536848),(1318,468429892825489444),(1319,193137990638882247014594314256),(1320,3615809563917187055651),(1321,7248191524),(1322,9076843043634604195911),(1323,115459795206290),(1324,38387305910397901178519568),(1325,77378373718302819108520088),(1326,436896994691325960),(1327,1148519072330571815),(1328,137455530918058),(1329,140200082071718),(1330,1044961020786090148),(1331,1026904281481256984),(1332,1153061708850094270),(1333,129205368406189),(1334,129205368447149),(1335,1071986469458567338),(1336,7099155351487940967603626408411166),(1337,131398552559671),(1338,118754168840245),(1339,71032730632416633300484259),(1340,1008912431551029344),(1341,137451705573539),(1343,8449496083956478656540),(1344,486445941139071012),(1345,8449410519962276364451),(1346,8818075149170713051174),(1347,1058471818326024355),(1350,1112518865702125732),(1351,4353823444802960932889),(1352,26642653209),(1353,55528894210073),(1354,100067236438181),(1355,10335994003),(1356,1157531217576067100),(1357,981896880563921043),(1359,59380540940333),(1360,172883715516359266454637735780497504747524),(1361,1126004372393885847),(1363,30829600855720030204215300),(1364,17114259626),(1365,7268485587786690797576),(1366,15906521293),(1367,14094540941),(1368,945868633502228650),(1369,218256615301124),(1370,120409476751517),(1371,75566940555442764048277682),(1372,109961364119641),(1373,123158725328985),(1374,1144024266716463193),(1375,3732416491514034475475223639154761),(1376,104464141959315),(1377,122060489244826),(1378,15033630809),(1381,105009870544921),(1382,15369412781),(1385,74355690216362675144237088),(1386,7010591510958058086550),(1388,2056408),(1389,12215083159),(1390,125359358812256),(1391,436884899929210900),(1392,15369650377),(1393,454903697760428040),(1394,468404600836481032),(1396,468404601037889571),(1397,35667112126795543852277833),(1398,8523620381),(1399,4362584109),(1400,1053962173263740972),(1401,101167217877155),(1402,4095654622002202001424),(1403,1053962173263904832),(1404,1053962173263806516),(1405,468395254383583237),(1406,1785045180391902789926156002033668),(1407,436897544044445713),(1408,38387305919409498479771664),(1409,1787984580960264210),(1410,1107991623554752678),(1412,57181383229493),(1414,1053962173263822902),(1416,101167217917989),(1417,6789226077369705824264),(1418,32039854998555396720361488),(1419,14610393306415957008400),(1420,3557138452),(1422,3246910701343672049672),(1423,4989943235028163053393220659781640),(1426,6161744005855139651685),(1427,831925026319285443900576366608),(1429,101167217877125),(1430,8523792463),(1431,237708063957665923211175624720),(1432,572024230804463647),(1433,35738288857105),(1434,97313758691364),(1435,468412297619120133),(1436,53332220174368),(1438,105565264314520),(1439,12953510069),(1441,468414495971377177),(1442,8264956587270854148140),(1443,57177826181125),(1444,396351403905458196),(1446,106115154485412),(1447,59380608049187),(1448,14497161349),(1449,14462819353826146312208),(1450,53330676416537),(1451,1153027620230922289),(1453,396332711805091857),(1454,468399102674214920),(1455,35737148039193),(1456,1148524020133961878),(1459,4649079464410648657936),(1460,468429889805164549),(1461,1062975419295498403),(1462,14610172622886114959385),(1463,119989724767243647980871698),(1464,3837093923910314024981),(1465,4686004453566807547935),(1466,3837319128084159971353),(1467,4501537023824492797987),(1468,3837319124235667931161),(1469,3579064697305511960584),(1470,1157550457016320096),(1471,4362280977),(1472,3246847647099859902472),(1473,572022030372397118),(1475,1031425481885761709),(1478,8523358255),(1479,53330676391961),(1480,257518126863928096678197010440),(1481,30529029805962833669799940),(1482,1153061708850094302),(1483,292185285143085369019565654038),(1484,4095654622005155168305),(1485,61029875048484),(1486,434211),(1488,4685968438514153873433),(1490,1076430138118160478),(1491,1153061708313116735),(1493,1126035161941164215),(1494,9224480046622621212819),(1495,69217681669002059599462444),(1497,38386641751037957797814297),(1498,57181383442477),(1499,1153027619828375712),(1500,572024230268117079),(1501,1153027620231028896),(1502,572024229194113079),(1505,391847256132993049),(1507,215425142586392244015402713092),(1509,129203757678755),(1510,32039744327098153717481476),(1512,396334361341009925),(1513,1769651),(1515,571992890495377430),(1516,15369650309),(1517,137451705442451),(1519,1062962225491771532),(1520,3173164278886158188548),(1521,9445881521099733590183),(1522,2393537275542229060697059556999172),(1523,69825498456095),(1524,53330676473887),(1526,115462211403929),(1527,3837319128084159954969),(1528,240188176235921611682650202128),(1530,436884902143983641),(1531,35667370430758769427931209),(1532,7342335617775384059926),(1533,59380540940341),(1534,118761350307973),(1535,572022031244836955),(1537,33249297426088779860983830),(1538,38387933023129164310626320),(1539,14647169698224553762867),(1540,7785057475544413298758),(1541,12148162597),(1543,310777513762848792),(1544,972877585942872118),(1545,6913040429),(1546,436900846807261209),(1547,1720389),(1548,314468809833471633321965903888),(1549,15369699529),(1551,454906446874968093),(1552,486445941139087396),(1553,193134666092882810383789850628),(1554,609123930057148853117605052562),(1556,218256615178265),(1557,29139474292761),(1558,13503584176538450198564),(1559,554002134774620228),(1560,32040113316027771239383056),(1561,1053962173263970376),(1562,6510092305),(1564,262472608100391528860559532080),(1565,140202900865207),(1566,240187571330339487295050465325),(1567,14610298741271021862988),(1568,1783492529762345038),(1569,745501),(1570,794715),(1571,974901),(1572,274855635270704175494994214916),(1575,2056421),(1576,14499672296930857369604),(1577,3247018800379179769864),(1578,3247018808627530489881),(1579,23576082854042248734253065),(1581,3800421132487614578713),(1582,23576082799990256307404804),(1583,14462814860124271362078),(1584,534852968530387177594783252633),(1585,1031419433027993733),(1586,95118494507141),(1587,876589),(1588,553990587083579417),(1589,9371851321282321858686),(1591,1459221259950268425),(1592,1062975419295498339),(1594,32947139699609123953221669),(1596,77077654878394408502534291),(1597,468429891147571236),(1598,3557007379),(1600,6778806325),(1601,4353900032388126613551),(1602,119687235224578136406892576),(1603,7969822202239789449352),(1604,3579064711051554848799),(1605,53329871011869),(1606,9445881521098995540151),(1608,6778429485),(1609,50581091885081),(1610,53329870954521),(1611,11732557108032475414574),(1612,1941631),(1613,55529028624429),(1614,876645),(1615,106115020243097),(1616,106115020038291),(1617,69825498636350),(1618,35667149065308140994945062),(1619,125356406513811),(1624,13490487449),(1627,8227927965295285297234),(1629,1148555360443310255),(1630,1153027619828457648),(1631,2023640),(1632,631424986976067842369496899746),(1633,572024229798092847),(1634,1859780),(1635,1148518521703170199),(1636,436897547735506969),(1640,69826908110942),(1641,27203708975713964217704478),(1642,262473817026211141840735059986),(1643,31435650374687562141933576),(1644,1783492529426800718),(1646,2878034384807585488925),(1648,1112518865903722660),(1649,1144042962843959422),(1650,3837377684774920298501),(1651,128658230165701),(1652,463918595274367001),(1653,4021804581567745728538),(1654,7379400247656378327068),(1656,109961968427140),(1658,9371675658906151977086),(1659,1144009423846613118),(1661,12148048019),(1662,386269332112014665571836854288),(1663,628911625031406149845175746576),(1666,125909316739225),(1668,1062977070777917636),(1669,14899962013),(1670,70730204146705235658973346),(1671,14698127500),(1672,531481384569946134),(1673,56628540252182),(1674,35667370430758769427734575),(1675,218256615186450),(1676,38387121451959413522022416),(1677,7248552013),(1678,6778789965),(1679,572000037992046621),(1680,9371972910221762240575),(1681,212949262803023434589264822288),(1682,1126020316118007965),(1683,120409275383965),(1685,129208187396260),(1686,15302459497),(1687,918828892520923268),(1688,1053965472738410592),(1689,1126029112412356783),(1690,3984965149814424313933),(1691,396332711805108241),(1692,436897544044462097),(1693,572024230804963375),(1694,10738720925),(1695,125906229543075),(1696,1507509),(1697,4685936913317500477490),(1698,128657491853398),(1699,125356406022196),(1701,743153319124181090),(1702,16846201029),(1703,14462598670296438546457),(1704,8634121187518869880996),(1705,531454995149824019),(1706,140200014823574),(1707,2109608306843768292510721451982872),(1708,6678527593585029709868),(1709,4353679326865300561939),(1710,31435502800738821360656454),(1713,69823350890541),(1714,14094508231),(1716,1744480366020302750053676689276944),(1717,55530236583981),(1718,139648446685212),(1723,1071986469257216049),(1724,26642653213),(1725,905319193217540233),(1726,7969822190145161535621),(1728,1837535724686655533),(1730,9408947489009454170290),(1731,1053967671761666148),(1733,1053962173263577112),(1735,1062975421308838021),(1736,140200484511891),(1737,9445795942808658911377),(1738,3837319128084159971345),(1739,7711207445555250249796),(1740,8560226109437932511365),(1744,38387748641263419956707350),(1745,7181475932),(1746,314473646569893875051563532364),(1747,31435650401717404901359633),(1748,40135395934233),(1749,14610172622886114959389),(1751,35666780062882019517390879),(1755,8449590678241492107427),(1756,2576158204948905274243567503949862),(1757,4095636605957378244654),(1758,30575955898482970423066009903496159270),(1759,237708063293524588113074257929),(1763,140200686035114),(1765,14646958018044333588503),(1766,463910897015111705),(1769,237708063994631475549702422552),(1772,35667149065323534627414051),(1773,4353827965996116385811),(1774,810743051421196340),(1775,774649375430483991),(1776,12148121733),(1777,13490135173),(1778,1153052362330144817),(1781,129757741654169),(1782,4362313745),(1783,130307497607301),(1784,15302230123),(1786,17614380564842424918034218487638147076),(1787,125357748199527),(1789,8187912221),(1790,128658230149331),(1791,5570469924),(1792,138004078985426),(1793,16846201048),(1797,15369699461),(1799,4353854989794112364614),(1800,4353850486194484994118),(1801,38387305937414550402359325),(1803,4353854989794112364566),(1804,5608382211641445982232),(1805,2474746156930646931135429555568684),(1806,1108009767845642418),(1807,8634121187518869881037),(1808,29017208394613596604317712),(1810,1837528577391312941),(1812,4685905389769711788060),(1813,125906363785389),(1815,140200014946461),(1816,57181383196725),(1820,119858378547347),(1821,2109620689871418346621656369348612),(1822,6174646317),(1823,35737819275309),(1826,94019184214160),(1827,131403183644837),(1828,436897547668693017),(1829,32039855021072293331976208),(1830,445690453997712922066603458576),(1832,15034212507),(1833,9224480051020600803506),(1834,864791196161425560),(1835,1148519072331612326),(1836,2877930791569721597968),(1843,218256615251993),(1845,1783483733065187404),(1846,30240126771225),(1847,1126035162478043340),(1848,14698152093),(1850,396351403905458184),(1851,468429890140897288),(1852,9076667383459068944550),(1853,463924643527991334),(1856,123159396810904),(1858,6980149293),(1859,827437),(1867,2576158206761961872196892472098832),(1868,19608181976366408559500213862661472272),(1869,1126029112211030179),(1871,129757741613220),(1874,14610307748470075277357),(1877,237708063920772435063622270985),(1878,1108014716117729458),(1879,9445804950007443751057),(1880,69825834000446),(1882,1482789),(1887,2393579379407244783421764080418825),(1891,128657491951820),(1892,8412580048120551309357),(1893,1474679),(1895,9445602261634255102097),(1897,4501537032623471943730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c32e892d0555 0x167c24e856b0b62 0x227404f861b14ca 0x175415488670806) (w 0x8dc1cd869d03ce 0x12761f18241106e 0xf9420c86dd0971 0x100c44e83e3093a)) (q (w 0x79c2ea82a910ce 0x1ab46218e1a87c7 0x24646aa87f5111e 0x8dc1208837020e) (w 0x175404f828710e6 0x39ec3388318893b 0x8844118015093a 0xf8c0ff8b450452))) (q (q (w 0xaa443384030736 0x161404f82870d3a 0x242a0f3c88303ce 0x2db417242a98812) (w 0x37fa1cdc0a70e9a 0x39d40be84d104be 0xb8c2718e5901ea 0x144462443e385b6)) (q (w 0x1b142d9898d0a32 0xbec17e89630036 0xc64190866d0ce2 0x1754348825f04b6) (w 0x22741f9888a8813 0x48c2688a75098a 0x355472b817902fa 0x264c17b8673106e)))) (q (q (q (w 0x99c18c89d9046e 0x220c2ea869110e6 0xf94638449d8d9a 0x37ac433898f1cf6) (w 0x95c109888b0c36 0x1f6c204849d03fe 0xeec17182db07c6 0x21cc42486f7077e)) (q (w 0x220c0f38691013e 0x255448882e684af 0x37c62788370fb6 0x1fd418c832105f2) (w 0x8ca14cc09f0532 0x180c00389ad0512 0x222c60f8bfb0fea 0xbbc18a88730532))) (q (q (w 0x90464b4233813e 0x16cc36a86d7047e 0x11ac30885ed0bde 0x28fc50987530f2a) (w 0x21cc4d687f51af2 0xed42ea8691050e 0x1bc444786ad05de 0x222c30d81ff03ce)) (q (w 0x8ce04f82330426 0x65404f8c651449 0x8cc37b86bb04ae 0x243c43341e783ce) (w 0x16dc2d984030ad6 0x7fc10982bd1116 0xb6c11f82630772 0x79c3fa8d791b56))))) (q (q (q (q (w 0x21cc119884904ae 0x79e44185d50d22 0x3ad44114233938e 0x12dc261425783ce) (w 0x87c11280150513 0x27c48583e50466 0x8ce12b81e71046 0x208c1438b4513dd)) (q (w 0x79e119809f03ce 0xdc3458285142d 0x12dc0ff85e91046 0x88400586a71276) (w 0x27c0f3861b0b92 0x186c00586a71a9a 0x2622119c09f03ce 0x79c30d85c90452))) (q (q (w 0x28c2119c233013e 0x5ac12bc09f05de 0xa6416389f48533 0x28bc44542998466) (w 0xd7c41188370466 0xf6c14c83e386c2 0x95e04f82ef04ae 0xa6600a84b71d01)) (q (w 0x10264118de1126e 0x8cc44587db1526 0x95e12b87f5013e 0x27c12b83e312f1) (w 0xd043e1883684af 0x311c109803513b2 0xf8e119888b03ce 0x1b8c0918e510375)))) (q (q (q (w 0x2441a086bb097e 0x1a5400a8035096e 0x20fc4f78837044a 0xf8c41189fd126e) (w 0xf8e12b81e7013e 0x24dc59e82250531 0xe6c1ab4299813e 0x20dc16d8237050a)) (q (w 0x27645488e7704ce 0xa6441183690426 0xf8c3ed8abb009a 0x21cc43382571092) (w 0x222c0f3809f050e 0x283212bc23315ba 0x8cc445821315ba 0xf8e12b840f06af))) (q (q (w 0x27f46b286390b8d 0x1ccc0f583e31046 0x95c0f383410122 0x3ac470987f4893b) (w 0xd46f0880d193a 0x212424e888f0d1e 0x222c0f3809f10e6 0xd61f188230466)) (q (w 0x12dc4388603011d 0x37844f7801503fe 0xbbc1198add1116 0x208c04f8257126e) (w 0x130a01ac03507c6 0xcaa047c4bf0852 0x19342b586871a96 0x23c32d86031aca)))))) (q (q (q (q (q (w 0x2441198add1116 0xd5c41181e703d6 0x6340dd408f881e 0xd2c6cc86ed002a) (w 0x1a1c128832b0dd6 0x359432681590cfe 0xbc4174888d0caa 0x7ac1a08091011e)) (q (w 0x208c49b89fd03ce 0x27c01a840f06ae 0x1a2425b8a02811f 0x208c04f8937011e) (w 0x20da047c40f06ae 0x28bc18c826714be 0xda402688230426 0x2b7444587db0532))) (q (q (w 0x1bc404788670466 0x1b4c28a4257806a 0xdac55842998426 0x394442b86ed1a62) (w 0x414091888d0376 0x12dc25f87410d76 0x24dc1918225002a 0xa6441189ef13fa)) (q (w 0x23c43382570222 0x27c43980910682 0x8cc56e888b03ce 0x28246328014811f) (w 0x1fd40e5800704af 0x21cc53c88230da6 0xd437b888b013e 0x95a14cc233011e)))) (q (q (q (w 0x1b4c3fa80071462 0x1bdc177888b10e6 0x8cc047809f006a 0x59c321813084af) (w 0x163c20e856b0802 0x27c12b840885e3 0xe2452c43238532 0x3a621a5c6d70daa)) (q (w 0x2e6c3b48a59095e 0x220c07b8d370696 0x12dc43886050c16 0x540ff840f158a) (w 0x37844f783230fea 0x2cfc49b88371286 0xa643ed82571046 0x223c37b86ad0d1e))) (q (q (w 0x79c04f8035011e 0x561198add1116 0x334a01ac2c50ecd 0x284c286851317ce) (w 0x27e4bf8ce2811f 0x79e24985130aa1 0x12fa119c21314a5 0x2ac61842579242)) (q (w 0x2fc214cc5510a9a 0xefc36382b30d62 0xb160d988c3186a 0x2ce46428513187d) (w 0x120c24385b08647 0xf8e26f857086af 0xd5a204c4eb16e9 0x3922214cc470baa))))) (q (q (q (q (w 0x136c267449d89d2 0x21ba257c4850906 0x243a25cc86107c6 0x21dc338856b11a6) (w 0x19bc25c84290ada 0x10a62428c470852 0xd5a25cc1550635 0x102228ac4cf0cde)) (q (w 0x2cb443f44098bbe 0x21bc4bb84ce8ba3 0x4400487588c73 0x39444df46558026) (w 0x1aec65d867d039e 0x74c37889030f8a 0x13b400a46eb9006 0x74e0e9801489db))) (q (q (w 0x52379c6f30029 0x1bd400a44ef89de 0x7460e880148deb 0x520e6c1cd0029) (w 0x127c00a46ef8dde 0x14ce2998014893f 0x5229ac5350029 0x129400a45378a6e)) (q (w 0x15662ac8014894b 0x52254c4a90029 0x154c00a455b8ab6 0x13ce27980148aa7) (w 0x522aec55d0029 0x76400a45578aae 0x71e0e3801483b3 0x520e2c1c50029)))) (q (q (q (w 0x76c00a41c18382 0x75e0eb801483b7 0x522b4c5690029 0x158c00a455f8abe) (w 0x15962b280148ac7 0x522b0c5610029 0x150429d40158ace 0x14f62a0853c8a77)) (q (w 0x13d2255c5410955 0x15040ef44f58a82 0x15062a086f683bf 0x60a2b3c08d12e5) (w 0xea44994183830a 0x1a6634c8da08def 0x27e22b8c69d0ae1 0xe642e0473386be))) (q (q (w 0x5ce34d81728b83 0x10b23a6c44d1c3d 0x1a741f1442d8bae 0x1e3e0b78b728baf) (w 0x35a2354c6a90f65 0x138412347b38906 0x1f163508e98848f 0x36f23edc697157d)) (q (w 0x1a6c1a547f58d2e 0x1a7e34f8ebe8697 0x1fe627981d90ad1 0x26c44084890cbd) (w 0x121424185149007 0x2f42af45158d3a 0x13b417a480d8ac6 0x1a4c2e185d09047))))))) (q (q (q (q (q (q (w 0x17442e985148ba3 0x21dc2ec8b748ba3 0x1f54430840b0ba2 0x135c27784ed10de) (w 0x23d22e8c4830902 0x12042678419095a 0x20de26f84850906 0x392a424c49f0abd)) (q (w 0x12942af48678d26 0x220e3478b2c90e7 0x1452445c5d110e5 0xd042e9886f09be) (w 0x21fc4898655172a 0x21842e888491106 0x1fc433488b9116 0x110421e80850106))) (q (q (w 0x14542e148678886 0x21fc437840b09be 0x177c2078867165a 0x223e28084bc8a2b) (w 0x223c32a890507e1 0x13b41f985e712fe 0x195428a88608cab 0x2d8441845159116)) (q (w 0x2cb407680f710fe 0x138c242848309aa 0xd5e2b683568cab 0x180c403820f0b05) (w 0xd0404882d5111a 0xd5c0f5857d0d46 0x1294596887f0a6e 0x222c433851510ee)))) (q (q (q (w 0x160c41b88608b07 0x176c2e8886f10ce 0x21fa28ac51510ee 0x145628a88830dde) (w 0x21842e9840b0b85 0x2cb443f841907e6 0xf941f9886109ca 0x160e28a84830902)) (q (w 0x174624284830c71 0x1fc31cc4db1c95 0x110421e80850106 0x1a8e2e885150886) (w 0x17341ab45838b06 0x145427485d086af 0x201c65887d4900f 0x12fc25684ae900f))) (q (q (w 0x2184326842510de 0xd5c668841910fe 0x121424384830902 0xf942c188770a2a) (w 0x160c43b85db0d46 0x121e2ed8e30884b 0x110428a86390849 0x1fc0428083087a)) (q (w 0x13c447044258886 0x50c04b8900895f 0x12bc3ea8c950fde 0xd2401c87591282) (w 0x1a1c24284830852 0x145443784db084a 0x210a04bc80707ea 0x12bc3ea849d0caa))))) (q (q (q (q (w 0x20741ab83490eb2 0x21bc40383f5012e 0x10942c188770a2a 0x17441f28418812f) (w 0x25c43084e50bb2 0x120c240858310ee 0x27cc67e40978a2a 0x207443f88311c5e)) (q (w 0x198c623868f0d2a 0x214041807f012e 0x14542218441087a 0x141c284868a80ff) (w 0x21628085028107 0x25e33883350b69 0x343219ac7330e15 0x3c11643578026))) (q (q (w 0x7642b1422d800a 0x10a624f8568884b 0x264a21ec1ed03c1 0x1fc4eb444180fe) (w 0x120603f89da8887 0x2bf2241c07f147d 0x1fc381448580fe 0x12be03f876a893b)) (q (w 0x21a280c07f0e2d 0x1fc38c408780fe 0x141e03f871c8a07 0x1dc2284c07f0e11) (w 0x1fc3b7451580fe 0x174603f87048b07 0x111a31cc07f0df5 0x1fc3b6444780fe)))) (q (q (q (w 0x195603f87668c9b 0x2d4a331c07f11f1 0x1fc58b46a380fe 0x1c0e03f873e8df7) (w 0x2f1a382c07f165d 0x1fc525470980fe 0x1c5e03f8bcc8e17 0x308a38cc07f1871)) (q (w 0x1fc62e471d80fe 0x1cfe03f8c408e67 0x33523acc07f183d 0x1fc66c476780fe) (w 0x1db603f8d188ed7 0x6e23b7c07f18ad 0x1fc6d541b980fe 0x1f5603f8a4e8ee3))) (q (q (w 0xe323f7c07f1321 0x1fc5c9438d80fe 0x207603f8d1e900f 0x3372418c07f1809) (w 0x1fc6e9483780fe 0x218603f89ca9087 0x30f2433c07f1a45 0x1fc63a486f80fe)) (q (w 0x21fe03f8cd290ef 0x10e2441c07f1b7d 0x1fc5b6443980fe 0x223e03f8d4e9117) (w 0x3062025c07f0095 0x1fc71d489d80fe 0x23d603f8e2091a7 0x22ca47cc07f1c51)))))) (q (q (q (q (q (w 0x1fc71248b380fe 0x80603f82009233 0x2c52490c07f1c25 0x1fc755492d80fe) (w 0x250e03f8e969267 0x386a34fc07f0d3d 0x1fc752497380fe 0xf2e03f83ca9313)) (q (w 0x19924c7c07f1be9 0x1fc0fc466580fe 0x1f7e03f87de83f3 0x355a41dc07f1075) (w 0x1fc5d9499180fe 0x266603f8e589327 0x261a4d6c07f1b01 0x1fc1cd498780fe))) (q (q (w 0x1b4e03f86d28737 0x23a01ac07f0069 0x1fc735408f80fe 0x271e050870480ff) (w 0x321a4e5c23f1861 0x242c1a049cf91c2 0xee429b8ba693af 0x276e37782d5111a)) (q (w 0x5c44fac2e30cc5 0x28141dc83bb09f2 0x27f63ae84ae93f3 0x2abc0b44a0387d6) (w 0xd044f64a179a5e 0x76c17983d693db 0xc0c142868a944b 0x2536182894c9463)))) (q (q (q (w 0x354251fc4b51131 0x71c4014a4b9a56 0xd5a401c6f503b6 0x208c31983f112fe) (w 0xdc1f98a3f091e 0x297e0f7893a949f 0x1af4300862d045a 0xecc695897f0c26)) (q (w 0x5144f84a79806e 0x327449049f18d7e 0x11ac2f6865494fb 0x2a2e3cd86289513) (w 0xbf433a80c90635 0x2a7662385390b0e 0x2edc1e981db10f1 0x2abe35d887a954b))) (q (q (w 0x268255dc4031b29 0xf5a4d0c4a90ab6 0x2342554abf83a6 0xb5c16f8442811b) (w 0x10b46e68ae5041a 0x26a106c241009a 0x1972562c1c703b6 0x1a3c5024ac7911a)) (q (w 0x175407b88d89593 0x29f44dd4acf8482 0x2d6c271852c95a3 0x188c563407b80f6) (w 0xe5c43c86d70952 0x14dc373452d86fa 0x1c5c2684ad78762 0x137c29187da95bb))))) (q (q (q (q (w 0x2bf616e8da895cf 0xf5a583c195077d 0x2dba1cbc1bf072e 0x2bfc16f8d39018a) (w 0x14f2585c663095e 0x1a9a587c9ed0b8a 0x2442e1800b0846 0x27b629989ec8847)) (q (w 0x220258ac87906e5 0xd6c4668cbd0306 0x140c24588d88307 0x319c1c080a116ce) (w 0x38fc1348b4715d2 0x175412083bf15de 0x246468d448b85ba 0x16642388656919b))) (q (q (w 0x2c6e0e8809a962f 0x2fda590c4a50865 0xe043b74b238ba6 0xee23b7c339067e) (w 0x30d424e82db06fe 0x85c05b4b2997d2 0xa40138320965b 0x2cbe15d8b668053)) (q (w 0x268259cc6f5176d 0x13b41ff49a18dea 0x2cee00284bf0986 0x2d062018ddb1319) (w 0xa6636386af0531 0x2d162f785ed1645 0x257a5a5c6af0d8a 0x31f401a495f8c2a)))) (q (q (q (w 0x2d4e30586051886 0x36c23387670eb5 0x1ac418d858b0d96 0x1b1433686690d5e) (w 0x73427985688eb7 0x85457d4b59894a 0x9d44868ce295f7 0x604481815f028a)) (q (w 0x26a0c0ccf71296 0x1b44af4b5b8182 0x113c22c8a9b0f26 0x99a0c0c0070302) (w 0x37408b81970e66 0x29420aec15d02b6 0x1bfc403820505fe 0x26fc0a3809a92bf))) (q (q (w 0x23c44f04a518626 0x1d8c42649e1922a 0x3dc079849d0886 0x8440708926909b) (w 0x31ec603807e9537 0x2d8652986050632 0x2cae4788b2b0f45 0x271e08c89c70235)) (q (w 0x130a579caf31655 0xe0c1504b2b9556 0x2d9629189fe96c7 0x2db637a81d907b1) (w 0x2dce2918b651b4d 0x10825bac5ed0d89 0x1d8c545494f929e 0x19ac35984cf080e)))))))) (q (q (q (q (q (q (q (w 0x148c26d89470db6 0x2e16054854a9517 0x172c54580a5129d 0x8dc311840102b2) (w 0x133c2d7818f0a96 0x25a419d82bb0cd6 0x1b6c35988a101f6 0x1a5426d89470d6a)) (q (w 0x12c210494f8a46 0x253c3e2883108ce 0x5640c785cb0a96 0x8dc15d84010b5e) (w 0x1acc311833b099e 0x3ec07c866b0d6a 0x22844a386db12d2 0x3ee29184db0d2a))) (q (q (w 0x16a633485a91771 0x133a359c8551b71 0x133e291866f0b52 0x1342359c6b3067d) (w 0x166a199c6730666 0x2fe40ac46b5806e 0x15323e2c237066e 0x10dc3e54831970a)) (q (w 0xfcc26d86951962 0x133c19986b2886f 0x136c34a82410baa 0x10de21b80fb0a46) (w 0x1e44418860b0929 0x3dc3ea44959b46 0x1264203854f0d32 0x198c3b987650c4a)))) (q (q (q (w 0x215629185010a12 0x32c44a0885313e1 0xcfc07b87cb1bc6 0x17ac31281eb0f8a) (w 0x13524a7c6230666 0x173435983370b5e 0x148c07d8333099e 0x1da24b4c69509b6)) (q (w 0x1f944b48389129e 0x125428b850d0a26 0x148c26d86951772 0x1ab407d83890716) (w 0x10de2078437104a 0x124c07b8e170cc5 0x20c42a585ed0faa 0x136c34a87910a9a))) (q (q (w 0xe241c583830a46 0x2dd4331476981f6 0x1ab41c4838b129f 0x209400587c49517) (w 0x350c2ef8ae316e6 0x2945b28ddd0ffa 0x148c19981951516 0x144c28687e50c46)) (q (w 0x2ee407d8aed0ed2 0x206c34a84db0d5a 0x125c4a740a5886e 0x143429180a50a9e) (w 0xe2457687690a26 0x1ab45dc80fb0716 0x29621b881b09b6 0x112221bc69519a1))))) (q (q (q (q (w 0x148c21b444986c2 0xc601887e8886f 0x19d23e2c0fb0706 0x12fc25685d71b76) (w 0xe243b4850d0a26 0x148c07d83330da2 0x10dc368c69509b6 0x103c3e2836109ea)) (q (w 0x1aca21bcaed1a82 0x1d2426785a50b5e 0x148c19983890716 0x126423187908b4b) (w 0x14043b9854b086e 0x148c05283891062 0x145c07d838b09b6 0x18ec2d284d48a03))) (q (q (w 0x160a3b4c52301ee 0x16bc203876116ea 0x1d8c25747c5867e 0x19d42d485f3080e) (w 0x144c28687c50996 0x29421b85a51062 0x334407d83330d5a 0x132e34a852309b6)) (q (w 0x16a614a82230fa1 0x176c2898b7310a9 0x2b042d487dd092a 0xd843e3830513de) (w 0x281c07683370062 0x33443b484cb0d32 0xe241be84db0d2a 0xe2c05284370a02)))) (q (q (q (w 0x350429180fb0706 0x13d425f40a5814a 0x13442078437895a 0x334407d80f70ed2) (w 0x125634a84db0a46 0x1f5450387d710a9 0xe2c1c185230b4a 0x2dd40c744cb8712)) (q (w 0x26c1608a42831f 0x153c0ca8165027a 0x188c18a8159031e 0x10046048d64831f) (w 0xe2c0f5818e8583 0x14341be86ad0712 0x1f3c3e3809d0582 0x2bb426588310706))) (q (q (w 0x1f4c07d832f19a2 0x136c29180a5092a 0x12b4570418f8d2a 0x133c4b486750fba) (w 0x1ab417c87d3031e 0x125434a852319a2 0x1b420c7c0a509b6 0x33440c7840f09ea)) (q (w 0x63e57686950a46 0xb0641887d50a99 0x1cac07280c90941 0x25b401285ed0a2a) (w 0x134224ac3190636 0x125207cc4b101f2 0x2bb416085130a1a 0xbe40c7811119a2)))))) (q (q (q (q (q (w 0xe0c1c58389014a 0x1a5426d852301f6 0xb061298a4e81f7 0x188c0058cbf0125) (w 0x13bc160840b006e 0x2a54670449581f6 0x128601b81590126 0x1254265ca2f0fed)) (q (w 0x13cc2528546892b 0x15b43f687f7099f 0x90446486b31a86 0x1a5424a800d0baa) (w 0x1b5224ac2f901f6 0x16cc46c8669099a 0x1a542ea82410b6e 0x153637a85628a03))) (q (q (w 0xe0c28e87e903b2 0x125434a86d70daa 0x169633480fb09de 0x107c2488a990029) (w 0x13240ec89eb0096 0x14743f484b1098e 0x1b541c1838b0cea 0x177c35686d70b4a)) (q (w 0x140416087ed09be 0x3ec34a84ef0996 0x6e2025c49505f2 0x1b5c313878f014e) (w 0xe0c75889810776 0x1fa2160c6ad0d2a 0xd840ec86f50002 0x44407d82c10fd2)))) (q (q (q (w 0x22ca025c04b0fca 0x188c1a542c185fe 0x129430586050cba 0x13456687ed0fee) (w 0xf5c0ca811d008e 0x180c37a852d05de 0x1b1407b87e90d5a 0x1ab427180fb0d2a)) (q (w 0x1f8a1a5c04b0f8e 0x47224ac34b1262 0x13416b82df0e0a 0x200c2b244b19b52) (w 0x13262f3802a898f 0x132e41184ed001a 0x4743c78c0b0961 0x1fdc26587ed009a))) (q (q (w 0x1a541a587e3092a 0x3dc18284e301f6 0x3ac21a5c04b0f8e 0x31545d083390b5e) (w 0x3dc271834b0706 0xfb21a5c04b0f8e 0x1ab424ac6c508d2 0x123c05487ed0842)) (q (w 0x90412c87f7023a 0x1d7c38e8a2f008e 0x27ac0ff81e50e02 0xe2c1c489c701c2) (w 0x3dc2718bd710b2 0x1f9402587c701f6 0x1f9417c83190696 0x39c429f404b8696))))) (q (q (q (q (w 0xf5c43c84a90aca 0xd2e37a81d3072e 0x74c1a58d3d1101 0x15940c8853e8697) (w 0x15a20c8c44d093e 0x132e2768397894a 0xf82280cb530eb5 0x78c25f88e11c16)) (q (w 0x120c28b86ff09de 0x1dc4430452d8d96 0x35e4150837f0702 0xb8416c849c8b4b) (w 0x1ace25b83e08b53 0x1d6410d82090a01 0x75c0e2809a8413 0x319c10b88b2838b))) (q (q (w 0x118c20c421b8642 0x13b460d450188d2 0x2d8454e873e8da3 0x176428986c50c0a) (w 0x1a445cb47058d8e 0x137c20185d30eb3 0x1da633485b28eb7 0x1d6c3c7cb2f1805)) (q (w 0x1e3c5cb475b8806 0x1f1615d862a8f1f 0x15a23eac39d1315 0x216645488558952) (w 0x317a4a7c4ef0989 0xf946cb49698b06 0xd4c21e82849317 0xc7c094434f869e)))) (q (q (q (w 0x614084835d0606 0x4a41a783288253 0x42404a835d0606 0xd7418188de8253) (w 0x77e2b381de830b 0xc7e48583e51641 0x198a1a7c2b90771 0x102c0b3443d8c16)) (q (w 0x1edc04881eb0acf 0x271e01c860091bf 0x2c12521c51d0029 0x2b141ec445388a6) (w 0x331c2f84a8b8dea 0x33407b84b28be3 0x12ce2778562819b 0xbd44074a99839a))) (q (q (w 0x22ca560c5db0baa 0x43c14b4b21808a 0xd9c02a81c9116e 0xf141d68297912a) (w 0x1312597ce2f1a82 0x2cbc1b981ef1276 0x2cbc6c886bb060a 0x14f46604b2f85ea)) (q (w 0xdd41b9813d03de 0xf141b34b538d76 0x2cbc27684f116a6 0xc141928e2f1a82) (w 0x2d4c1cc8366965f 0xc9418284ed09e2 0xa5a5b0ce2f1a82 0x38bc6a083ad0732))))))) (q (q (q (q (q (q (w 0x1b947238372852f 0x2cbc5b082f5052e 0xdca14bc3050d76 0x2b6426284b714be) (w 0x259c4a34a5f897e 0x19a45138a6e92cf 0x1a3c2c8858f0c06 0x24ec4a081ef1582)) (q (w 0x12fc26284b707ca 0xc940ff82f5101e 0xbd465184ec85eb 0x289e409880b05eb) (w 0x28ec4074297852e 0xa5c0ff891f1477 0x328c5b08812852f 0xa5e14b84ed1016))) (q (q (w 0x130c1f283f30f71 0xa5c33d81ff05ea 0x18841a042f59016 0x204c35287ff01ee) (w 0x13c43e4829705ea 0x275c51342f59016 0x27a440783e50f72 0x7fc14b82f5123e)) (q (w 0x4343d48366852f 0x5ac0e681d303a2 0x13141f282c712ce 0x201440785d91476) (w 0x1efc54a410d9016 0xaa417ac7c10132 0x4344098e2f0ffe 0x1a1434084b70816)))) (q (q (q (w 0xc140ff880f097e 0x43614b88051a82 0x88c11588e10f19 0x228c17a410d821a) (w 0x20141828e2f0ffe 0x1a14205880b101e 0x32c3b342a98d02 0x189411d867509a6)) (q (w 0x59c2b6890b0806 0x188c0268267046e 0x13bc36b85290f92 0x1a4c65186ad140a) (w 0xaa440985d909ae 0x7fc34284ad0cf6 0x202c407810d100a 0x1ffa17ac2970816))) (q (q (w 0x1f2404d89d30e86 0x19c409e818903a2 0x163c50b816b09de 0xcc16389671216) (w 0x202c0ff84c307ca 0x1ea6402880f0bb2 0x1ef42bb8c7914ad 0x228c2bbc6bb0682)) (q (w 0x1ea44098e2f0ffe 0x434182880b05ea 0x43614b8805101e 0x285a14bc0391d59) (w 0x8ac3c684b70282 0x2202086c10d0446 0x24440f087110faa 0x1bbc51142f586be))))) (q (q (q (q (w 0x29f45c689f88e23 0x20fc3fe47a99426 0x208c00685468f73 0xc7a3dec4a509da) (w 0x1f0c01f825f001a 0x110435286ef1cea 0x1ef44078ad11026 0x23ac16d82e31376)) (q (w 0x11b4276832f09c6 0x2a245dc431f9016 0x13b43b6850d1016 0x2dfc4b68a1314be) (w 0xdf41c283870d5a 0x38bc1958813021a 0x1ee43e487fd0606 0xc7c3f147bf9002))) (q (q (w 0x1ee43e487fd0f7e 0x88c5d7431f9002 0x330c36786da8f7f 0x1b3e313823f070a) (w 0x300a36dc3a903e9 0x39d422047c18806 0xacc02682e3123f 0x6941df89bb12cf)) (q (w 0xcbc4098e2f0fc6 0x1f2427588010ffa 0x275e18f88050f72 0x1f8c4fcc10d13dd) (w 0x2f6c3df4a179376 0x289e3fe87e313de 0x250c43384cd0811 0x146454480d711ea)))) (q (q (q (w 0x2dfc1df89b5023a 0x11b46218a1312da 0x134275868f034a 0x250c6278a269287) (w 0x285c1c28387101e 0x2bac08149438ffa 0x293432680c512ea 0x26d408e80ed0e5e)) (q (w 0x1bec509876d193a 0x36a411b82e3076e 0x29f44f781ff04ce 0x1a3c181832f1286) (w 0xe141c3804d0bbe 0xdf43fe84eb142e 0x20044eb87fd142e 0xc7c40287b90f92))) (q (q (w 0xe163778376863f 0x1ee615e82b50771 0x18aa4a1c6bb0e21 0x320c1a749d78f72) (w 0xeea1a7c56d0b66 0xb6c1cd871d163a 0x1346d482fb1566 0x283418c802909d6)) (q (w 0x176c1098e3116fe 0x263251dc31f1002 0xa417d82fd0da6 0x84c71883190642) (w 0x28ee51d831f0bb6 0xee454882db0735 0x6ac2f8439b8776 0x395c35287c30be3)))))) (q (q (q (q (q (w 0x12646444a4d8616 0xb6c4b389990a26 0x13a40d98b55190a 0x1bec4098a4d0dde) (w 0xe6c5bf8a910eee 0xc540888369065e 0x19521cdc801063e 0x1eb45a284031c22)) (q (w 0x28ec407860308d6 0x293626f831f188e 0x170c10882031681 0x19b4409831b0632) (w 0x137c52686c512da 0x1f8c4ad880b0816 0x28ec1cd880f0f92 0x293618f8c47081e))) (q (q (w 0x204c35283a90709 0x29340a78517103a 0x2bc21c2c31f1002 0x25fc48284b50e9a) (w 0x179c1f984f11132 0x24141c28804920b 0xe6c3e48a3b101e 0x137c2018500870b)) (q (w 0x19540ff85c91016 0x1abc35883190c06 0x177c36389630d96 0xe1418f8a3b101e) (w 0xc7c4828804863f 0x28ec407839b0f92 0x30ec0fd86f6863f 0x1bc4373830b0dd6)))) (q (q (q (w 0x141425a86a5073e 0xe7c37886b90dce 0x20121c2c6a5063e 0x2b14265880b1646) (w 0x1f8a1cdc6f11446 0x1bde18f86eb0da6 0x28ee37886b71919 0xe6c17a8c950f91)) (q (w 0x1b9c623856b03f6 0x1a9465d839f1446 0xc2c37889250c46 0x7ee18f86eb0fc6) (w 0x201425685d71015 0x18640fd88751876 0x1bc4373851d1446 0x1aec352831f073e))) (q (q (w 0x28ec57886f7101e 0x1f220fdc385063e 0x38c06f80db0a5a 0xbd6362866d0636) (w 0xe160fd896d1025 0x175440280fd101d 0x1eb21cdc5df0bb6 0x3f42e4822d0816)) (q (w 0x14a4707452d862a 0x100c5a285010caa 0x118c21046f789be 0x1bdc405446988d2) (w 0x180c1cd8c47100a 0x180c2968a470b0a 0x1bd40e984ca8a5b 0xb546d487c88def))))) (q (q (q (q (w 0xc7c37a8abf066a 0x1f8c50686ad0e0a 0x14b44078a410da6 0x180c0fd88130736) (w 0xe4c18f41fb870a 0x2cfc18f41fb83f6 0x22020fdc1fb0ffa 0x2ec1e9431f838e)) (q (w 0xf5418f83d28177 0x177c5a1431f8dea 0xe6e44083d6870b 0x140a296c6a30e05) (w 0x175447247038e4a 0x14742b047258d2a 0x24961808d5a91cb 0x28ee00d802504cd))) (q (q (w 0x291e35786b1095d 0x202a128cbe304a1 0x2a644c6851d01f2 0x7ec3ff86950222) (w 0x39ec40540f9829e 0x29f65148a40949b 0x7ec3ff8923046e 0x1a046c28a409533)) (q (w 0xdf4511867f0d06 0x2a6637783411532 0x1a5440582471681 0x293255fc1fb0ffe) (w 0x9455f81e503d2 0x13b460d8a4083cb 0x2936123880a83d3 0x2a640f481e51009)))) (q (q (q (w 0x16ca0f2c14f0dde 0x1fc36285730bda 0x1bfc08981e7148e 0x9449289eb131a) (w 0x174c17c86950632 0x7940a782030482 0x7ec3ff82f90632 0x1c1440741e9900a)) (q (w 0x1a0c34086ab1b0a 0x248c1be8a230cfe 0x7a41a08a7d046e 0x1ffc17c831903ca) (w 0x202a0f4c80503f6 0x2443764a7d89be 0x2afe28086549533 0x100c17a8c431696))) (q (q (w 0x202c53e86950ba6 0xbd60fd87ff0b0a 0x19ec1fc87b115e1 0x13bc25f84c51226) (w 0x2c2e1881315da 0xbd6207840b05ea 0x1e3401281e301f1 0x382c47083190dea)) (q (w 0xc6c5b184ef1002 0x7ec3ff82f901f6 0x22d433281e481f3 0x3e440985c313b2) (w 0x202c53e82f50fc6 0x7ec3ff840f0816 0x184c12a800a81f3 0x1efc1fc8af11496))))))))) (q (q (q (q (q (q (q (q (w 0x251426289130f1a 0x13bc70588e115b2 0x7960fd87ff01f6 0xfe4578861304a9) (w 0x1314489878d0f7e 0x7ec70588e1128a 0xbd433284ee85eb 0x170c0fd87ff0d76)) (q (w 0x29f440581e51026 0x175a0f2c40f0816 0x7943fe42f58a3a 0x215404d40f981f2) (w 0x171446f8be3038a 0x12fc4a2867b1146 0x1ffc27786ef15b2 0xcaa0f2c80b03f6))) (q (q (w 0x2bc4422878d03da 0x264587864b14de 0x244c34484ff11be 0x238456c84bf128a) (w 0xd0404887fd03f6 0xcac01788188b8b 0x2645378af108fa 0x13fc46f864f0c96)) (q (w 0x2440fd86850976 0x13fe3fe83050682 0xf942b58c0b0b1d 0xd0427f84c30d16) (w 0xc1435d880f0b8a 0xcc19544ff8ffa 0x12d426185c587fe 0x102c18284ff089a)))) (q (q (q (w 0xcac3fe44ff8ffa 0x113425a89d48c97 0x130c0f6893a8c9f 0x2c3c33f868111be) (w 0x193e1a088b70c9e 0x1a0c183825111bd 0x171c327864b0d0e 0x13fc1a087fd03f6)) (q (w 0x1ffc0f288a30816 0x1764405840f03f6 0x15a20f2c0f9101e 0x7b424881d705e2) (w 0x7fc49d842100b2 0x273c194803f005a 0x13141f2867b11c2 0x13bc20784bf0d12))) (q (q (w 0xd84479880084a3 0x204c07d88a304a2 0x7ec3ff87fd03ca 0x203c2ec880b14fa) (w 0x3e44078a2f01f2 0xcaa07cc1fb0ffe 0x103c27a41e5827e 0x214c6c2425181f2)) (q (w 0x14cc28588570af6 0xd02178c6b9096a 0x94440582f119d2 0x1ffc07c87c91226) (w 0x3562128c3fd03f6 0x2a2436a42f1860e 0x147436386c509ff 0x1a2c2bd88571586))))) (q (q (q (q (w 0x1ffc34a86ad1a9a 0x115427b858503f6 0xff425a82511026 0x171e0fd80028a17) (w 0x28943c681491c89 0x1bd40a5837506e6 0x63c1be83831002 0x2c405840b0f5e)) (q (w 0x142c33e86770b8e 0xff467382511026 0x1ffc07c87c9081e 0x2c2ce414983f6) (w 0x377c4d44251806e 0x7ec3ff80f90f92 0x1ff425b81e48a17 0x142c06f885d0986))) (q (q (w 0x202a285c0f90f92 0x171e0fd87ff01f6 0x1ff45eb834b1001 0x202c07b86cd03ca) (w 0x130c25b81fb0ffe 0x142c3f185c710ba 0x142e0a480f90f92 0x12dc34481e50ff9)) (q (w 0x134c20185c28b8f 0x103c20588130d2a 0x7ec3ff880b01ee 0x130c53e84ad0c97) (w 0x142c0a480f90f92 0x130c55685c48293 0x1ffc1c18a168a17 0x1ac432645c583f6)))) (q (q (q (w 0x37c436286cb1cda 0x30ba327c1fb0ffe 0x193c36286cb08ce 0x1b1a327c80f0f92) (w 0xd4523867509f6 0x259418c86510b0e 0x193c305860508ca 0x1a540a4880f0bb2)) (q (w 0x1ff417c80f90f92 0x14ba01ac1fb0ffe 0x3dc4e984d102fa 0xf9c2c1880b0f0e) (w 0x19a433586b10b16 0x37c44b686c50cda 0x52440785d914fa 0x1ffc07c87c90d2a))) (q (q (w 0x1343e4446583f6 0xaa42bb464f81f2 0x17144f788130eb6 0x6940d787e3060a) (w 0x176453e840f033a 0x1ffc40580f7101e 0x13dc57842a983f6 0x1d2c1cc81910b06)) (q (w 0x8f416a82e507ae 0xcac0ff83851b52 0x1bd40ca860b060a 0x193c08e82a91002) (w 0x7ec3ff880b01ee 0x1f2401a860514fa 0x524407846501f2 0x10842c48da8806b)))))) (q (q (q (q (q (w 0x47401a80a9014e 0x119440580f70c9e 0x52440785d914fa 0x7ec3ff80f90f92) (w 0x91c1a085c0806b 0x1f240c788130de2 0x202c0fd87ff01f2 0x182c28a4191806a)) (q (w 0x204a154cda30d86 0x202c07d84658dd6 0x13bc0fd87ff0aef 0xfd41f780ae8c9f) (w 0x3e42628163100a 0x4b409981fb15b6 0x2832057c1cb0c9e 0xfcc4078a410bb6))) (q (q (w 0x193c07c84c5100a 0x2be05783610ffa 0x13b4405818f08c9 0x2be0fd87ff015e) (w 0x27bc086837d14bd 0x10f2086c7fd060a 0x37b43658c9d1886 0x10f6252865c87df)) (q (w 0xfac013801f023d 0x5cc293817e803f 0x14e40ab417381e6 0x140c24e87470dfa) (w 0xbe44f5892302f2 0x5fe2768a3e82af 0x20121f5c4b515c1 0xfae22c83eb0292)))) (q (q (q (w 0x474120837f0edd 0x3dc30c85bd0c42 0x25fc3e48af10366 0x1a541f585e7120a) (w 0x7ec3ff880b07e6 0x289c1be89f887d7 0xdf45488a2688cb 0x6cc0f388c300fe)) (q (w 0x17ac35e87c908da 0xfac402814901f2 0xfac26d880a87d7 0x149e07c880487d7) (w 0x13b4262464f920a 0x1bae1f983eb0ca3 0x12b42e38b630c95 0x7ec3ff8a7d0f92))) (q (q (w 0x171e32786eb100a 0x2d8c4098ce90e81 0x202c37588050292 0x214c0fd87ff0f92) (w 0x193c2e384c307fa 0x53c23287fc8b8f 0x20140a486bd0b8e 0x293451144658dd6)) (q (w 0x204c35d86ef0b8f 0x1f8c4dd837d0706 0x1f24375880508ca 0x7ec3ff83eb0c9e) (w 0x1bbc4518a2287d7 0x1f22232c1fb0ffe 0x17162e2864b81f2 0x192a327c2db07dd))))) (q (q (q (q (w 0x204c232837d142e 0x176410487fd0b8a 0xa62232c3eb101e 0x271445f81e706fe) (w 0x29f42328517035a 0xfba14cc1fb0ffe 0xfac407838106fe 0x193a1f7c1fb0ffe)) (q (w 0xfbc1dc83bb0332 0x204a1f7c3eb101e 0x1584377851d140a 0x1a541dd81950996) (w 0x1ffc28b84a509da 0x37c44fa446583f6 0x1bbc2658195077e 0xe0c1c0837f1026))) (q (q (w 0x145c28c851108ca 0x7ec3ff83eb07de 0x1f8c4058299100a 0xe0c38888128533) (w 0xfbe0fd87ff06fa 0x11964a084ed0979 0x204c07d8035100a 0x1a0435e86bb0d7e)) (q (w 0x202c0fd87ff0532 0x27e451787fc806b 0x1ffc01a83eb101e 0x349c5a9429983f6) (w 0xfbc1a0830513de 0x2d9c51789ab0ffa 0xe041be8035101e 0xe0c40986bb06fe)))) (q (q (q (w 0x1ffc1f58df10532 0x149a2e2c2e303f6 0x223c37787c916b2 0x1ac430585830e32) (w 0xd440786c70d96 0xa641c1881306fe 0x17141df83eb1be2 0x201201ac1fb0ffe)) (q (w 0xfbc265880b1146 0x1aec1f5880f0dde 0x65414c83831026 0x7ec3ff85c5077e) (w 0x144c28687188533 0x37c42e280350532 0xd60fd87ff07d6 0xa662b486df0ac1))) (q (q (w 0x27621f5c6ef16b1 0xfbe0fd87ff1482 0x2a742c38ed3095d 0x181430583191426) (w 0xbe434a86ad12da 0x17160fd87ff0b0f 0x78c296c6fd0a59 0x50404d878d013a)) (q (w 0x1f8c6978d33027a 0x3e43e480df01b2 0xfcc42988050292 0x313c74f83f907fa) (w 0x180c18c81ff004a 0x1714407896d116a 0xbe401a88010d2a 0x263a0a4c1fb0ffe))))))) (q (q (q (q (q (q (w 0xdf451e45c58cde 0x1aac1cc8a228c97 0x193e01a88010de2 0xc6c06f81e90fc5) (w 0x29f437880f90f92 0xbe401a8801100a 0x52440981fb0ffe 0x5242f283ee8293)) (q (w 0x1ffc17c831903fe 0x3dc689414983f6 0xfbe0c6853c83d3 0x2ff417846df8a0a) (w 0x344432742f18d12 0x1ffc34a86c712c6 0x2bc3f146eb83f6 0xd440086eb0a2e))) (q (q (w 0x204c27887c901ee 0x7ec3ff880b01f6 0x145c37540af89da 0x2bc07b810d0fc6) (w 0x7ec3ff80fb1026 0x327c3e4410d8292 0xd4400810d0dd7 0x5243fe80af05e2)) (q (w 0x12165e88484821b 0xcfa086c10d1015 0x1d1e5e187418666 0x1bd434a857d0482) (w 0x138c25280351002 0x1d6e0fd87ff01ee 0x22043ad89130a7d 0x132c2af81c70a3a)))) (q (q (q (w 0x129401a88010dea 0x1bac08680af1016 0xd440080af05e2 0x43a057c1490ffa) (w 0x6341ba410d896e 0x17fc29f867d0cee 0x6441be84590d1a 0xccc201833f046e)) (q (w 0x1ffc34a88a109aa 0x29f401a880103f6 0x202c07b880b0a3a 0x149c3e488050816) (w 0x43e0fd87ff015e 0x2204318894d0cb9 0x15940ed81c7158a 0x43c01a88010dea))) (q (q (w 0x2002087c1490ffa 0x201408780350322 0x22442e3410f815e 0x20140fd87ff0d6e) (w 0xbc601a88010dea 0x3dc1a585ad0fc5 0x7ec3ff80351002 0x3e43e4880b14fa)) (q (w 0xbc44098a13100a 0x2bc40280f90f92 0x20040c8810f0952 0x3e60578805006a) (w 0x204c3788a4d0c9d 0x20040fd87ff0d5a 0x15dc3f1410f806a 0x327c3e4810f13e6))))) (q (q (q (q (w 0x20040fd87ff060a 0x20140a487fd006a 0x5ca01ac0f9015e 0x3a6a057c19f0716) (w 0x131207cc6bd0622 0x294410410f89ea 0x1f620a4c815014b 0x16e42b34173831e)) (q (w 0x63e1a4824d050a 0x4be0968cf1025d 0x2c6a05fc0bf0955 0x85c18c41918382) (w 0x1b1405b866d03f7 0xaf468a42f19312 0x32e06584d28667 0x11663cd86fb0c55))) (q (q (w 0x472293c52117fd 0x14fe024841f0152 0x1fba2b3c9fd07d9 0x1c5428a45779692) (w 0x223441645ad80c2 0xbbe17780348b8f 0x1b92327c5731395 0x472346c6bb0732)) (q (w 0x299401a46eb814e 0x34ec41885028eb7 0x1a3c29586d88a07 0x1efe27188208f1b) (w 0x21bc3e4c5131c79 0xa623f1cc451c7e 0x12a40ca87cb09de 0xdf444a83bb13a6)))) (q (q (q (w 0x20942ec881a8ffb 0x20060e280148fff 0x201625286ef0abd 0xeec1df838110fd) (w 0x203e0cc851a9017 0x26043f283eb1051 0x203c331887f0352 0x1e0c405888f0f96)) (q (w 0x319c3f185830ba2 0x24221f5c8171c7e 0x180c306882511fa 0x288a27ec4fd0d8a) (w 0x1f8c37787fd0916 0x1aac41488171042 0x183c47c86c50cda 0x13b427e83eb0a32))) (q (q (w 0x108a1f5c8170fc6 0x183441286ef0916 0x284c36588290c06 0x205c41087e307d6) (w 0x19ac5248e7a87d7 0x100c26f86950cd2 0x13f605488ce8847 0x384430786631016)) (q (w 0x100c21186c70d8a 0x1aec3778a230ba6 0xdf41c183811052 0x137c34a8c671c7e) (w 0x20843f183eb1036 0x123428a43eb902e 0x210c2848c431232 0x12361dc82e118ce)))))) (q (q (q (q (q (w 0xfae40b83eb15dd 0x8a3c1c5251b5d 0x1e0c1c7807d0566 0x144c28a87150eae) (w 0x319c36286cb0cd6 0x5bc2a7402388f6 0x1a443b4407d8a4a 0x1da64a9809a8e2b)) (q (w 0xa4c00c846f00bd 0x6c19040198522 0x1ac4466871880bf 0x17c3be4293935a) (w 0x68461a820b093a 0x6202fc2dd077e 0xadc10582630bbe 0x30d41dc89c50572))) (q (q (w 0x6602f82dd16aa 0x30d41dc8a1f0881 0x17e16e83bf0342 0x2212149cc670525) (w 0x441ef42b79452 0xd21efc0130012 0x13b452742218442 0xecc205815888df)) (q (w 0x188c49581388efb 0x14745028cd106fa 0x22023c1cd0b028a 0x200c33085650a6a) (w 0x16c5ad47fd8dea 0x15a42b284ef0a6a 0x1224320863f158a 0x102c1a5815900f2)))) (q (q (q (w 0x12d45ec86f5089a 0x12943fc405b82fe 0x35143c187f280f3 0x208c43a861315da) (w 0x222434a886507e2 0x8dc01b85db056e 0xade2e582410bbe 0x1fe615b85db1109)) (q (w 0x9643fc89d91041 0x1ab434a89348ff3 0x19044ac8a0a9017 0x1b5c1be83d706e6) (w 0x1bd43568695118e 0x188c4058841158a 0x21b407d8489006e 0x202c4ec881a9017))) (q (q (w 0x564098867d0cee 0x1fe42ef82590816 0xdc11b85cb0f6e 0x8ac3c9480b8482) (w 0x338c0a589290446 0x20a41f880fd0c26 0x11bc01b80fb13b2 0x1edc3fc82590c66)) (q (w 0x90401b82370b96 0xcdc1dc414b9016 0x194c54c425984ba 0x1354269851d0ce6) (w 0xd043fc869504b2 0x56420087b70cfe 0x8dc2e582410122 0x288c452829882b3))))) (q (q (q (q (w 0x136c25286ef0afa 0x34b43fc815909ae 0x9042e587b70cfe 0x115a0acc14b046e) (w 0x212a12cc3410de2 0x1edc33f825902b2 0x176c2e58241046e 0x26020acc14b1a5a)) (q (w 0x52c0ac889304ba 0x1bd426542598bb6 0x212c40180fb04bb 0x224c07d84a504b2) (w 0x1fe40a58d2d02b2 0x52e12085cb0bb6 0x56620f8c6f0831 0x217426186811629))) (q (q (w 0x5040af88c11276 0x73c481894b04ea 0x12944004259800e 0xcde34887a08533) (w 0x16c220fc61b0069 0x238a22bc5b70c9e 0x11be26b84bd1176 0x180c23783f311c5)) (q (w 0x1ea2237c6ad0d8a 0x15f6302860b0d1e 0x7fc5338b3d0f95 0x186e3ee83b51216) (w 0x130459e82250d65 0x104c2e7464f926e 0x193c3e5834d141a 0x1a3c26b83b50b12)))) (q (q (q (w 0x1f7460980350baa 0x3864237861b07ca 0x22621a6c6ad0d8a 0x177c595441389da) (w 0x24c43ee84130fa6 0x20dc49983870e62 0x2e344e4896d0c1e 0x1f4a237c34d15de)) (q (w 0x1f6420587ad0ae2 0x11bc34284b710ea 0x20dc47c84f909f6 0x180c35686c7171a) (w 0x24c43ee896d0c1e 0x66421c434d869a 0x2ef471f83bb091a 0x1ab41a687cd0706))) (q (q (w 0x1f2c56687dc869b 0xd3401a881d0afa 0x10e436c446f92da 0x156c413457d8d1e) (w 0x1cc3e8816b108a 0xc2c00389f11c72 0xdf41c187cd059e 0x2e3423787c70afa)) (q (w 0xd4356896d0c06 0xe341df434d869a 0x2e34356808f135a 0x22742f68cd0811f) (w 0xee41df81b50a8a 0x1b620dac5130d1e 0x11be34783b70a8a 0x5ac41380bd10f5)))))))) (q (q (q (q (q (q (w 0x38e4039844b12c2 0x1c1858d27059e 0xeec1be83830f9a 0x23c01a81b508de) (w 0x1b1c4b687c70c06 0x1ab41a689f3188a 0x8ac12989a6836b 0x89e1138034859f)) (q (w 0xd21a6c6930fb1 0x186458b444b9472 0x7ac401457d8016 0x6d43e74589894a) (w 0x25bc1f786ec8b9f 0x17b611587d087df 0x26ac3ee87bd11c5 0xc1c69f461b9136))) (q (q (w 0x130c42e81e48c9f 0x1f4c1f9828907e6 0x26ac3ee87d90cca 0x24945f242898c36) (w 0x194e27684c88c37 0x194c3e984030fb1 0x1f742db84010512 0x9042ea86951356)) (q (w 0x28ec492898c8513 0x28ec2ba898c8ca7 0x344c18d80c50e4a 0x1cc617c82410baa) (w 0x19523d0c2890f96 0x19a42b984831bf6 0x1c944688d791886 0xa242c287cb05f2)))) (q (q (q (w 0x26ac3ee42898f42 0xacc22142898512 0x4540898a3b1722 0x37345a38be0822b) (w 0x236407b88848f43 0xa2412085d51356 0x142451d8afe8f53 0x1ede3b087650dfa)) (q (w 0x12523a7c0870e9d 0x108451d87070ebe 0x13405380ab136a 0x1d3c1db89b4814f) (w 0x175410680a7022a 0x45615980f30482 0x14240208a3b1701 0x10143b087650dfa))) (q (q (w 0x1e8415980f3022a 0x238a08ac5d50482 0x100408a84d70992 0x16dc45386690aea) (w 0x1a546a988d90e4a 0x1ea42c282410baa 0x4561448acf0512 0x1b1c61a846b0cc5)) (q (w 0x5e41bf86c5188a 0x15cc334824111b2 0x1754453820d8e4a 0x11240ff8b348513) (w 0x1cc43fb8825132e 0x444144884b13e6 0x19a412089ab022a 0x1754453837d0e4a))))) (q (q (q (q (w 0x24544b588088513 0x206a1dbc3611942 0xedc410866511ae 0x27cc36280310c06) (w 0xa243928669022a 0x249468b873e8513 0x1a5414488b50632 0x15cc33486710482)) (q (w 0x9d43b442898e4a 0x1126159874e876f 0xa2224aca710a9d 0x8362ea88a7041a) (w 0x1302144c5d5114d 0x13261b089df027e 0x1cfa383cdb70069 0x136c20287630ae6))) (q (q (w 0x16dc392866909ca 0x83434a85d50482 0x1da620185b6841b 0x10a23d4c8211036) (w 0x23fc5dd47f9838a 0x200610681151096 0x1b1c398815510c1 0x454088831b06fe)) (q (w 0x1bd4400473185f2 0xdf433487311096 0x28f439289ab02f2 0x13cc252854713d6) (w 0x200610681150482 0x1bbc42085ab10d9 0x1c5439845ab8dea 0x175412082890702)))) (q (q (q (w 0x28f41be8bba8e2b 0x1c5442081d90b56 0x1a542ea82410ed2 0x16ae4008115041a) (w 0x16ae2d58a1f0069 0xc6445a82110c35 0x1c942ba861b85f2 0x45408882410d2a)) (q (w 0xc7a2d5c00d0b56 0x834453837d06c2 0x20da38ac5d5022a 0x1b1c134888308d6) (w 0x175416e89c90d8a 0x200656680348e63 0x1c54423837f0e62 0x5e439286690222))) (q (q (w 0x45410688a711b2 0xd2392c5d50482 0x26ac44247319672 0x1c962d588210e4a) (w 0x1da44d5807910d1 0x1a542ea82410e4a 0x200e10686f5022a 0x1c54267c4cf0f51)) (q (w 0x9042ea86951006 0x16ac006820d022a 0x175434a84ce8e2b 0x3410681150482) (w 0x8343de44cf8b56 0x122c40047a9899e 0x1da442082890706 0x1ea434a85d50482)))))) (q (q (q (q (q (w 0x133e38a8725099e 0xa6429b8d7b0255 0x3b41b98275038a 0x236418286bb006a) (w 0x34841c186ef0916 0x2094434884b09e6 0x133c14489ab06fa 0x16ac39287690e2a)) (q (w 0x9042ea8695065e 0xc6208ac20d022a 0x4ae17c861b0406 0xa263e380f70fe5) (w 0x319449b8cfb1011 0x11c4ff8b908533 0x133e3df87ca8917 0xd212bc2570069))) (q (q (w 0x1cac07242a38546 0xaec15e892281cb 0x9d613a80348b57 0x29da30dc39907a5) (w 0x24f401a47158b02 0x180c68484128e4b 0x86a209c3f312da 0x2dc523421b85f6)) (q (w 0xa2c362472b8c1e 0xa2e026838504d2 0xd23d4c04716b9 0x8a401a42ed85da) (w 0x89611280348453 0xd210fc21f0069 0x185401a461d8c3a 0xaae15580348c2b)))) (q (q (q (w 0x8ba152c2a50069 0x187c01a422f850e 0x1c603880348c3f 0xd2039c0730069) (w 0xa1c11842a7854e 0x9e613c80348463 0xd2036c06d0069 0x185c01a429d853a)) (q (w 0x9ee13d80348c2f 0xd213ec27d0069 0x9cc01a42e985d2 0xa6e14d803484e7) (w 0xd214fc29f0069 0x1a401a427784ee 0x200e4aa803480d3 0xd2405ca6d0069))) (q (q (w 0xa1c505480f911a 0xb9e17380349027 0xd240ccab10069 0x232c01a482795aa) (w 0x211650e80349087 0xd2430cb870069 0x26c401a486f9776 0x11fe143847e90f7)) (q (w 0xd2033c0670069 0x33dc01a488394f6 0x22565438034911b 0xd2416c82d0069) (w 0x255c01a48a1926e 0x22ee4e18034914f 0xd2003c0070069 0x246c01a48c1921a))))) (q (q (q (q (w 0x232e6318034918f 0xd2456c8ad0069 0x1c5401a48cd9c56 0x233e1438df08e2b) (w 0xdda45bc287116d 0x319401a4377850e 0x18ce319803491b3 0xd22f4c5e90069)) (q (w 0xa1c192462d8c5a 0x237e5358034864b 0xd5a116c2870459 0x62c01a4357850e) (w 0x23f66f080348317 0xd22e0c2870b81 0xe5401a490392f2 0x24165578034872b))) (q (q (w 0xd2484c9db0069 0x363c01a490d9c72 0x246e5798034922b 0xd2492caa50069) (w 0x60401a4929958e 0x24c61438b528303 0x16a2e3c5c70069 0x96401a405b850e)) (q (w 0xa1e1db803484b3 0x24ea01ac2990069 0x229c2cd4299843e 0x229e4f8890c876f) (w 0xb0e16482c30545 0x2022164c2250d65 0x202249ac309044a 0x24de00880098012)))) (q (q (w 0xb2645082c90655 0x24f6112821f0d65 0x252e42e82c90985 0xf861f083dd17d9) (w 0x228438f88fd0f69 0xf861f0877e929b 0x9ee2c0827b0c01 0x1eca3bfc013126d)) (q (w 0xeec08e8e7516fe 0xcdc2d9888f082a 0x275c2758b23069e 0x1bf43cd898d141a) (w 0xbec0638ab30412 0x242c19083190052 0x173464e856d1922 0x29988e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140750441873568),(1,139654554108007),(3,10940031020),(4,1053962173263659154),(5,15638241382),(6,1630311),(8,128657491853459),(9,128657491853475),(10,9445732883617782431840),(12,436884901539979273),(15,97926238358055094761816089),(17,20937734525370024079131586439827267612),(20,4649043432866125881380),(21,8560320693276646097048),(24,105559626350620),(26,815241703246241836),(27,15369789542),(28,15772442726),(29,1053967672365301863),(30,131406874599526),(37,702631366697082908),(43,83572548509828),(44,109960827576452),(45,42207796371720541722718925015078404141),(46,628911625031406149846450970654),(47,4649016391476346994733),(50,106115086336028),(51,62871706555237193722404908),(52,86321394720812),(53,31435650392710204841205777),(54,86321126219820),(55,6778363940),(56,112709405286444),(57,112710479093804),(59,77378373754332715907547288),(60,1153032018478702688),(61,866587045224723657445454544913),(62,3579064714900986650655),(63,217710416633932),(65,1108009767845380251),(66,1108009768114151602),(67,222654191878160),(68,135805726416998),(70,941364485729673313),(71,69825498456109),(72,17114718310),(73,9076870068534930620518),(75,35667149065308140458106903),(76,12215214247),(77,11678236816),(79,76775349866223328952877182),(82,810717758425063476),(83,166075077049822033953259987283279096201233),(87,572010482681241625),(91,1787958192144269316),(92,855785096552431718),(93,9445602264933326971031),(95,633897239908289924001361887329),(101,35666558697446785790926867),(102,14647120164125271072791),(105,13154607251),(114,15089562766279528562692),(124,15772139683),(125,69825498636343),(126,129757741654118),(127,572013783363862583),(130,10671562899),(134,116010691838103),(135,109964317360225),(138,7382818871),(144,8449428540408032542774),(148,100617461948569),(149,4353818941203534888984),(151,7969894260933339037828),(152,9076843043636752203878),(156,9076870068534930358374),(159,1031440325292630162),(164,819754096751550516),(165,7046881319),(171,17614319603709528420488620353375043588),(172,802216581217981573987859767366),(174,17281830063071728025225120442807877644),(176,16019927483509051410784274),(179,9076870065234516426854),(185,684616968858689560),(191,125908779868256),(192,1144020418761310252),(193,140750441865397),(194,9076770962402073321622),(196,10403119255),(197,1126019765556764716),(199,130854165962854),(200,95668317429856),(213,11476983911),(218,83571407069208),(219,69826908110910),(220,29015916919841163728584720),(221,99516138307731),(224,88521357631584),(225,106114751668377),(226,95668317397088),(227,106113677910112),(230,88521223381088),(232,88521223315552),(233,106113677893728),(234,1153027619828400281),(235,88520954880096),(236,106113677860960),(237,106113677795424),(239,628931574336877928096916750433),(240,95668720124007),(242,1031440325292736658),(243,436897547534540832),(244,463918594066391065),(245,15638012006),(248,100067437764773),(249,28110772063615235758661640),(250,9224480026828995739751),(251,100617461989529),(252,3579064702804546494484),(253,29140413947909),(256,3911115109377350344722),(262,60480052535351),(268,57181383073837),(269,27203635085147181099941906),(270,30225064149928122012286980),(271,99516876611628),(272,125905155678252),(274,99516876365868),(275,125906229436460),(276,125905155432492),(278,98967120666669),(279,125356406513709),(280,1026911435622481965),(281,7248584757),(282,137451906982042),(291,77380660758732454326886425),(293,96218475946086),(294,100616522457190),(295,100617059360870),(296,125907236061286),(297,128108474212454),(298,619041354937035028796710084711),(299,118760007770156),(300,106113677893676),(302,110513871913056),(306,57181383393325),(311,6778749005),(312,53330676391965),(313,96218744381484),(314,11745452076),(315,129204361715756),(316,11476951084),(317,9224444023324233981996),(318,15771983916),(320,106114617524378),(322,16577388646),(323,549702807728647672411785920556),(324,702645108444725271),(325,4501473968481571749913),(329,15052980049048668340269),(330,125906229543045),(331,1108014715043725414),(332,887308643468460076),(333,94019318292524),(334,130303604858924),(335,130303604662316),(336,35738289102901),(337,792727003912568876),(338,1062946280492531756),(339,1062946280492335148),(340,1837535724955205722),(341,1062946280089681964),(347,8449423995021660971047),(351,1053939631060721826),(352,32039854976024752521625604),(353,860283747102195756),(354,53332488495129),(355,125357748953229),(356,116010624892972),(359,8449626709787826757734),(360,391847256133115929),(371,869295344135118892),(372,11879702572),(374,106114751537196),(375,12953460780),(376,3984933618566698475538),(378,1004359347591594057),(391,63475874371180876157657220),(398,55528894177299),(399,106115624271968),(401,119687567288489461315674144),(402,120407597490221),(408,128108407095399),(409,4353900032388126728239),(410,140750441865369),(411,60480052568134),(412,34088551759894),(416,17114783846),(417,5167751197),(420,15235047526),(421,139650930024544),(422,10201522200),(426,218256615178269),(427,8634058123377103904813),(440,12752076954),(443,9445881518896952082477),(445,35737819144217),(450,40134724845593),(454,1842025578270933025),(458,1153027619828244524),(459,1153040265352839264),(461,1153027620230922398),(473,16040943718),(475,70126147164367624667947052),(478,35738288889873),(480,137451906982058),(485,30829600855720030204313616),(486,8449410519962142138407),(494,108312768168068),(495,128657491853511),(496,729667262072520776),(497,4353895523839958990921),(501,864790088193048621),(503,631424986976139899963937349729),(504,125909249663177),(507,1044961021121257574),(511,1026932878649892996),(514,179226167279687),(515,179227241021511),(516,43985364631577),(517,1638599),(518,140203773485158),(521,1044961021121257568),(525,98531291680770756681695240),(527,15906676780),(529,4538362960727824130103),(530,9445732883616775741536),(531,2109583546532046702841018705977360),(532,1153040265621274720),(533,15369396357),(534,463910897484857369),(535,140200686010538),(539,109961364119635),(540,29017724844893168734535704),(542,9445804952206467006560),(544,4648863263041232551952),(545,16624427273292065200537604),(547,222658218901580),(548,2361466995152334864400),(549,1153052360249057324),(552,869295345208893593),(553,7121298997548439355544),(554,14698307716),(555,19608344260406572399388202315152932880),(556,119687751796449950673780752),(557,131407277252710),(562,1053962173666631776),(564,4021858630813608386568),(566,53330676260889),(567,38387896215218756935622689),(569,1153052362061488304),(573,7248552027),(575,75566497671433415180894253),(576,3800475185030400983044),(577,26575994909),(578,217894071341500224296139825172),(579,6778552373),(580,16040452198),(581,2109610787560398759521618292318225),(582,29016618026729151119212568),(583,125907571605606),(586,866596112242148767599620784158),(588,1513254010118275088),(589,1513262256791060496),(590,217706389553168),(591,14027432032),(592,589330793883518957353056976998),(594,14027399264),(596,14026940512),(597,941364485729419361),(599,217710416576588),(600,15952520982222702030991458998543392790),(601,1153043561136201824),(604,418863905759305757),(611,77379812744499947851530336),(612,69218973049189004762882194),(613,140750978547808),(615,98966247776308),(620,3800466180030908145702),(622,4685909894469454659609),(627,436889298177040404),(630,14564270176),(631,14563876960),(633,119310501748832),(634,119310434631777),(638,3837319124235667644433),(639,2576168112700681295879651661135916),(640,4021858630813608386630),(641,7951019038278024659525579240570910),(643,220455168622608),(644,224853215133712),(645,8744783627115512111282),(647,3579078226250094084125),(650,224307486343244),(655,35666890761363059643064389),(659,572022031244861531),(662,2576158190137608340830831648047108),(663,12913288357932669026334),(664,12913288357382577635358),(665,140202699612256),(666,122610244640864),(667,140202699120736),(668,1787984580960362514),(669,139652943790177),(670,122610177523809),(671,31435318265738588806365201),(672,141304291393633),(675,1031443075883933894),(678,999917877485371488),(681,122610110832736),(682,3984965150914137309189),(683,122610110439520),(684,122609573568608),(685,119311038685280),(686,141301808111712),(687,1153043564894748768),(688,999917878492004448),(689,1153043564894355552),(690,1153043564357484640),(691,3911160153072286081028),(692,1153040265822601312),(696,3800452665933491224649),(699,217896792051873735406767996944),(702,9445804948359854268518),(703,13422633063),(705,216061149134924),(707,69825766809653),(708,905329638778912864),(721,9408663735839751299175),(722,35737819324445),(723,1071984266945257574),(724,1783461189855322142),(725,61026586763311),(726,32039854976018702858821636),(732,1071967224515027046),(733,9408902454660233035878),(734,1062975419899781222),(735,7121267469050499432550),(736,140204242903085),(737,140203102093414),(738,262474724126444760328699133956),(739,8043591157539383902252),(740,129757741351014),(743,105563317854232),(744,220459195646028),(747,463922444504809545),(750,1126001623749181592),(752,1108014716520022118),(753,855784545454309478),(754,15369576612),(756,125906228920364),(758,69217681637475212269338648),(760,9408668240539829862503),(762,436897546729070621),(765,57177155076113),(766,8449514118697630974054),(767,1108014714238320742),(771,58830852235309),(778,15906725932),(779,130307900350508),(781,1153061705292906672),(782,15906480172),(783,130307497500716),(784,56629010030614),(788,1648378493627318318),(789,1648386740300103726),(790,15771418668),(793,125907571097644),(794,1044943977483362406),(796,213862125879372),(797,3579091737044815364113),(805,105010273116213),(806,3911142140323983622172),(807,15369412771),(808,13490487392),(809,292185283371972728822203351061),(810,4021867644610805334060),(817,3911115109377417396240),(818,3800466176732373262391),(838,1153061708850118849),(844,4685909892270431715350),(847,31133566345094064435806217),(849,1765480877145907216),(851,1062977070777794662),(852,60452046828804900686888982),(857,14161297540),(858,1062977070777532518),(871,572014334193442863),(872,15369576544),(873,6778429469),(877,9408965512750926315623),(878,3837319124235667931153),(879,14966546529),(884,1153061708313116862),(885,3246847647099994120200),(887,17249067104),(889,141304358510688),(890,17248559200),(891,110513871888480),(892,213857293451268),(893,1783495275789672464),(894,216056316706820),(895,218255339962372),(896,1842001386934575125),(897,200663959322640),(898,549494686386561077),(899,8449590678240888119340),(900,26295833830209098598187012),(901,4648867771588662247440),(902,3252489),(904,1148555356684468320),(905,3285261),(906,8670771446647633502252),(907,3911101602428839280644),(908,32040113293503725050454064),(909,1801489334743490578),(910,16019964363487499526471684),(911,12953493657),(912,869295895434543206),(914,1062949029674246188),(915,3252501),(917,4538389963632011264004),(919,3252503),(920,869295893890465836),(921,2029317504987400634372),(922,828762947690102886),(924,74356059205296692592320662),(925,29140078272537),(926,828762947690086502),(927,217711490449505),(928,292182262275129493440568803350),(929,100617059221606),(930,1044961021121560729),(931,292182262275129489041381335062),(932,3763460089245669244944),(934,1053969871523299533),(935,2361403943108284235792),(938,105565331562648),(939,3350847),(940,31435871735624143372337174),(941,1044961020786016300),(942,3252549),(945,3252551),(947,32040260867454665727688722),(948,35667370430758768689618982),(949,217711490408545),(950,4685927911613991731216),(951,292173496345267517183590842377),(952,1783461189653897245),(956,3285329),(957,74357498213472275128426598),(958,1058473469204021350),(959,15705260236),(961,574472490617646262244678221926),(962,272378244514519284621179805721),(966,572024228724326431),(967,171521921191283753743001431220664599232528),(968,8523710556),(969,1144003375592931454),(971,468430989316972552),(974,1026909785281298532),(976,2109625640422391287993812482465810),(977,729668911339962396),(978,9224480026829063118951),(979,89070240825430),(980,468399102674280465),(981,810737003167514676),(982,8707894635969509474406),(983,574464024742419781414476505113),(984,1108014716520284262),(986,864780198695960640),(987,54334303938494181765334109536196435986),(988,7449616431),(989,87421711753356),(990,125907571744864),(991,98962019614745),(992,33249297426088779861008406),(993,1153061708849668198),(994,1648386740300103719),(996,6510190637),(1000,729666712316706840),(1002,7121271975399778410649),(1003,436900846807654432),(1005,455617247499204227614418591817),(1007,572010482547138585),(1009,53330676473901),(1013,819744202422255670),(1015,2361466997901248151568),(1016,1053962173263609884),(1018,3732416491513481005595168644522022),(1020,9445705855970422497376),(1022,71335183632916003095887968),(1023,1026930678283706420),(1024,15369412652),(1025,137451235827756),(1026,1148539965267320928),(1027,3726688208735562776580),(1028,10872832132),(1029,129205368447020),(1030,1153043564894232672),(1031,11879563308),(1032,38387896309796549945917471),(1033,131403116462125),(1036,945868633502203948),(1038,69823350874141),(1039,100059853537308),(1041,1031434827733975136),(1043,7010591510958057898028),(1046,8043591160838724091948),(1048,436900847076179985),(1049,1769541),(1051,342309308895436829),(1053,2109588498291613503511914696835076),(1055,12282405017),(1057,106114751643692),(1058,981896881704689708),(1060,1153043564894724192),(1062,160630559239894627827267003932194306654212),(1064,7248191533),(1065,1466500),(1066,1153040262601252960),(1067,120407396147332),(1068,77379222318075853432684640),(1069,1026906480504512540),(1070,1605811),(1071,55617303037778584379998344),(1072,1031425481885761580),(1073,7248551965),(1075,25993897577256564964868112),(1077,15905595421),(1079,1153027620230922284),(1080,945815302355853348),(1081,1153043564894691424),(1082,129757741859017),(1083,4021867639112307482661),(1084,12953575568),(1085,125907840032812),(1086,1125997774183284880),(1087,3320756242576816054302),(1088,12953460894),(1089,137451705491500),(1091,131403519107230),(1093,1783461189653897241),(1094,1144002276819451948),(1096,140200686117008),(1098,1058471818325942316),(1099,1254504710997364850701),(1100,125908578615497),(1101,10201342041),(1102,38387305887873854989656080),(1103,13422567513),(1104,12148039724),(1105,463926292795433015),(1106,12819243169),(1107,97867072167980),(1108,106115691372688),(1109,140204242903215),(1110,99517748781100),(1111,869290397003915408),(1112,1941626),(1113,3911115109376611991556),(1114,3691421716),(1115,125355399733293),(1116,486445941139456045),(1117,125906229542956),(1118,1126035161941237907),(1119,53330676531229),(1120,923331392703660076),(1121,53330676531225),(1122,6778429490),(1123,1031414485225668652),(1124,56629010030642),(1125,1031411185482768428),(1126,125906363785260),(1127,15301697581),(1128,3557179437),(1129,257522056869060610790890029060),(1130,436900846807285789),(1131,15369576601),(1132,87971467403308),(1133,617041529609068566),(1134,9224480020230516654212),(1135,129205368406060),(1136,1769619),(1137,13423018073),(1138,972891879459520607),(1139,9224371956382669725855),(1140,1004372544080232558),(1141,35737349365785),(1142,831925026319285446649355436048),(1143,1031443074273157284),(1144,12349513875),(1145,69825834000439),(1146,3542139695506580029456),(1147,74355727132375418844414098),(1148,572009935274352668),(1149,108314177724548),(1150,12147793964),(1151,8412440461270913384512),(1152,97866870866067),(1153,1153027619828211756),(1154,1148518520830689324),(1155,1062977070777958596),(1156,9408911431616407543852),(1157,56631627382820),(1158,119857304723500),(1159,125909249630372),(1160,106114550341785),(1161,1794264),(1162,1062975421308510252),(1163,29140078239749),(1164,224307687669805),(1165,828761847707828252),(1166,137451705639066),(1167,311987488592480324074149642248),(1168,4685950431812427178013),(1169,34088551882790),(1170,9445602261634254635052),(1171,30240126828564),(1172,9445804952206936621100),(1173,16577446042),(1174,3911115112128210075664),(1175,14497120403),(1176,5172623581323972098678553016279085),(1177,29016544167688114276597769),(1178,815249949919035436),(1180,9445881521099733450896),(1181,108312969625746),(1182,116010624786476),(1183,1107991623554752662),(1184,128657491828933),(1185,140200484061280),(1186,1859800),(1187,572024229395619902),(1188,828762947421708438),(1189,13154820140),(1190,815235654992003116),(1191,13154590816),(1192,137449759285395),(1196,1062977070777671843),(1197,100615851286675),(1198,1062977070778040521),(1199,982954919890293444735353896964),(1201,753715),(1202,3556974611),(1203,311987488961464754492037013529),(1204,38085074460002242498494494),(1205,1062975418490331269),(1206,1040492),(1208,59380540940324),(1209,302093036734698111710867800108),(1210,7010587004609114587238),(1211,1605715),(1213,3247018783885699997704),(1214,125907571302502),(1215,129208187396292),(1216,69823350890544),(1217,10805059646),(1218,40878466845031459660372780120577851494),(1219,257520544789345295033002328088),(1221,7711626289117695385670),(1222,1254504710997364850692),(1224,257520544789322770436990402584),(1225,4685869347227119624217),(1226,12349513892),(1228,238716071031545872),(1229,5071211535723565385790823821664402),(1230,7010564482212260143250),(1231,74355948493299905312555154),(1232,65591937322412338755010656),(1233,59380608049188),(1234,486445941139406884),(1236,40133852315668),(1239,468400752545701893),(1241,486444289992597540),(1242,396356901530705940),(1243,436889299586359321),(1244,9076626847213795401767),(1245,35738288889881),(1246,17047142519),(1247,1126006021661343888),(1248,35738288906269),(1250,53330676416541),(1251,9224444023324234039398),(1252,4362444832),(1254,1153051260939010159),(1256,463926292795432998),(1257,391847256133091353),(1259,1648386740300103745),(1260,3691421732),(1262,14497120435),(1264,1144040211783000190),(1265,9076843043636886421606),(1266,3837359664878852816913),(1267,1126015367845797990),(1268,16577659076),(1269,30240126844950),(1270,9445881521097921052768),(1271,1482916),(1272,14698299549),(1273,8188076061),(1275,1031424932129742981),(1277,3247018800378709966856),(1278,178677753790540),(1279,436900846807425041),(1280,4353877509441516658758),(1281,3911115109379162546180),(1282,69826907979838),(1283,4353868500592994476102),(1284,10738704531),(1286,468429891416006692),(1287,6174449684),(1288,1044961022195687605),(1289,1040476),(1290,941305654743334944),(1292,6174449709),(1293,6174449700),(1295,3691421741),(1296,7969822202790015131801),(1298,1153027620230799456),(1300,140203101831270),(1301,6789226065828122878088),(1302,11073413173),(1303,6778445877),(1304,9224389965831564861542),(1305,1648386740300103743),(1306,1153061705292841120),(1307,283753167957819400),(1309,57177154953221),(1310,56629010030645),(1313,9445705857618749947999),(1314,12013641861),(1315,26576117836),(1317,1044961022799724708),(1319,8560320693276645310560),(1320,1126006021392851088),(1321,7248191524),(1322,9076843043634604195911),(1323,115459795206290),(1324,38387305910397901178519568),(1325,77378373718302819108520088),(1326,436896994691325960),(1327,118760007942309),(1328,137455530918058),(1329,140200082071718),(1332,1153061708850094270),(1337,131398552559671),(1338,118754168840245),(1340,1058473471150293094),(1343,8449496083956478656540),(1344,486445941139071012),(1345,8449410519962276364451),(1346,8818075149170713051174),(1348,4095668131704727093292),(1349,7121298997547969658976),(1350,1112518865702125732),(1351,4353823444802960932889),(1352,26642653209),(1353,55528894210073),(1354,100067236438181),(1355,10335994003),(1356,9408965512753543888998),(1357,30240126738437),(1358,14647264293610085326885),(1359,59380540940333),(1360,172883715516359266454637735780497504747524),(1361,1126004372393885847),(1363,30829600855720030204215300),(1364,17114259626),(1365,7268485587786690797576),(1366,15906521293),(1369,218256615301124),(1370,120409476751517),(1371,75566940555442764048277682),(1372,109961364119641),(1373,31435871735624144043712529),(1374,1144024266716463193),(1375,2211045121522121640995979331682348),(1377,122060489244826),(1378,106114550341728),(1380,8523595838),(1381,105009870544921),(1384,572012682375569433),(1385,74355690216362675144237088),(1387,77380661420849018107584608),(1388,2056408),(1390,2393586804932229390399764057735172),(1391,436884899929210900),(1393,454903697760428040),(1394,468404600836481032),(1395,55617339782617703767531593),(1396,468404601037889571),(1398,8523620381),(1399,4362584109),(1402,4095654622002202001424),(1403,1053962173263904832),(1404,1053962173263806516),(1405,468429889134075909),(1406,328798509946142745),(1407,436897544044445713),(1408,38387305919409498479771664),(1409,1787984580960264210),(1410,1107991623554752678),(1411,10805059632),(1412,57181383229493),(1413,144297005506039699775274166959535571583001),(1414,1053962173263822902),(1416,101167217917989),(1417,6789226077369705824264),(1418,1126006021661474960),(1420,3557138452),(1423,4989943235028163053393220659781640),(1424,32039854976034646985424905),(1425,4353927053985891147849),(1426,6161744005855139651685),(1427,831925026319285443900576366608),(1428,217709812391991),(1430,1787958192144424978),(1432,572024230804463647),(1433,35738288857105),(1435,468412297619120133),(1437,1026936177452802144),(1438,105565264314520),(1439,12953510069),(1442,4353922552585622577225),(1443,57177826181125),(1444,396351403905458196),(1445,531483586814730313),(1446,106115154485412),(1447,59380608049187),(1448,14497161349),(1450,53330676416537),(1451,1153027620230922289),(1455,35737148039193),(1457,69823350890549),(1459,4649079464410648657936),(1460,468429889805164549),(1461,1062975419295498403),(1462,7121298997547969486944),(1463,119989724767243647980871698),(1464,3837093923910314024981),(1467,4501537023824492797987),(1468,3837319124235667931161),(1469,3579064697305511960584),(1470,1157550457016320096),(1471,4362280977),(1473,572022030372397118),(1478,8523358255),(1479,53330676391961),(1483,292185285143085369019565654038),(1484,4095654622005155168305),(1485,61029875048484),(1486,434211),(1490,1076430138118160478),(1493,1126035161941164215),(1494,9224480046622621212819),(1498,57181383442477),(1500,572024230268117079),(1502,572024229194113079),(1505,391847256132993049),(1509,129203757678755),(1512,396334361341009925),(1513,1769651),(1519,1062962225491771532),(1522,2393537275542229060697059556999172),(1523,69825498456095),(1524,53330676473887),(1526,115462211403929),(1527,3837319128084159954969),(1528,240188176235921611682650202128),(1530,436884902143983641),(1543,310777513762848792),(1544,972877585942872118),(1545,6913040429),(1546,436900846807261209),(1547,1720389),(1549,15369699529),(1552,486445941139087396),(1554,609123930057148853117605052562),(1556,218256615178265),(1557,29139474292761),(1558,13503584176538450198564),(1560,32040113316027771239383056),(1561,1053962173263970376),(1562,6510092305),(1565,140202900865207),(1569,745501),(1570,794715),(1571,974901),(1575,2056421),(1576,14499672296930857369604),(1577,3247018800379179769864),(1578,3247018808627530489881),(1581,3800421132487614578713),(1584,534852968530387177594783252633),(1587,876589),(1588,553990587083579417),(1589,9371851321282321858686),(1597,468429891147571236),(1598,3557007379),(1600,6778806325),(1601,4353900032388126613551),(1602,119687235224578136406892576),(1603,7969822202239789449352),(1604,3579064711051554848799),(1605,53329871011869),(1608,6778429485),(1609,50581091885081),(1610,53329870954521),(1612,1941631),(1613,55529028624429),(1614,876645),(1617,69825498636350),(1618,35667149065308140994945062),(1619,125356406513811),(1627,8227927965295285297234),(1631,2023640),(1634,1859780),(1636,436897547735506969),(1643,31435650374687562141933576),(1649,1144042962843959422),(1650,3837377684774920298501),(1651,128658230165701),(1652,463918595274367001),(1653,4021804581567745728538),(1654,7379400247656378327068),(1658,9371675658906151977086),(1663,628911625031406149845175746576),(1666,125909316739225),(1669,14899962013),(1671,14698127500),(1673,56628540252182),(1675,218256615186450),(1678,6778789965),(1682,1126020316118007965),(1683,120409275383965),(1686,15302459497),(1690,3984965149814424313933),(1691,396332711805108241),(1692,436897544044462097),(1693,572024230804963375),(1696,1507509),(1697,4685936913317500477490),(1698,128657491853398),(1699,125356406022196),(1702,16846201029),(1705,531454995149824019),(1706,140200014823574),(1710,31435502800738821360656454),(1713,69823350890541),(1717,55530236583981),(1718,139648446685212),(1723,1071986469257216049),(1724,26642653213),(1726,7969822190145161535621),(1731,1053967671761666148),(1733,1053962173263577112),(1736,140200484511891),(1737,9445795942808658911377),(1745,7181475932),(1746,314473646569893875051563532364),(1748,40135395934233),(1763,140200686035114),(1765,14646958018044333588503),(1766,463910897015111705),(1772,35667149065323534627414051),(1773,4353827965996116385811),(1778,1153052362330144817),(1781,129757741654169),(1782,4362313745),(1783,130307497607301),(1787,125357748199527),(1789,8187912221),(1790,128658230149331),(1792,138004078985426),(1793,16846201048),(1797,15369699461),(1800,4353850486194484994118),(1806,1108009767845642418),(1816,57181383196725),(1823,35737819275309),(1829,32039855021072293331976208),(1830,445690453997712922066603458576),(1833,9224480051020600803506),(1834,864791196161425560),(1843,218256615251993),(1846,30240126771225),(1847,1126035162478043340),(1850,396351403905458184),(1851,468429890140897288),(1852,9076667383459068944550),(1853,463924643527991334),(1858,6980149293),(1859,827437),(1879,9445804950007443751057),(1880,69825834000446),(1882,1482789),(1891,128657491951820),(1892,8412580048120551309357),(1893,1474679),(1895,9445602261634255102097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471332 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a063c0c90e35 0x32618583750312 0x1662104c01904d5 0x70c0ea434f9276) (w 0x21645b641c387aa 0x10560ec8a211102 0x70c0ea82f310f1 0xa4e1c6829283ab)) (q (w 0x2fa468e805d0e31 0x107c483438d993a 0x1c6e1be8d248db7 0x291a3d9c14302c5) (w 0x19823b5c76b1a3a 0x76c00048599342 0xbe440f400190f2 0x2c0c3b5488f876a))) (q (q (w 0x24de496854e920f 0x349c3bf49539862 0x259448349559016 0x255e2718888920f) (w 0x224c4b0c2130641 0x3430c85bc92df 0x151c0bf897f19c6 0x13b425285e707e6)) (q (w 0x98c2fb8d768a8f 0x8dc34585db0426 0x23ec0c785e10d66 0xe61d98039050a) (w 0x250401c8a2f1079 0x224c252865107ea 0x84c48540398a8e 0x1294006843107ca)))) (q (q (q (w 0xe42a3889309da 0x213c38d83ba8073 0x2b645e987fb0dee 0x224c276896101be) (w 0x2c2201cc0390a8e 0x224c01c840f0b96 0x74c0b540398a8e 0x17641f28e30831f)) (q (w 0x1cc46043f590da 0x7040c8877f04ea 0x217444688df1a4e 0xdf44da80df0ff6) (w 0x17644ab83bb0432 0x86601c83f510da 0x1fea1fac0df12dd 0x35ac1fa84318302))) (q (q (w 0x21b42c28219109e 0x22a41b242198072 0xf6c437818f00d2 0x4440e982ef0dea) (w 0x9d4152418f862a 0xe4c4378ac507eb 0x22d4190883d03fe 0xbbc0c787fb01be)) (q (w 0x864449841f0dea 0x202403682a68b7b 0x313c0c8895104ea 0x37c3fd8007111a) (w 0x213c1df82d5136a 0x21b44ab841f0b7a 0xe610c88930072 0x2c6401c42199392))))) (q (q (q (q (w 0x37c1a587fa8073 0xe610c884f0072 0x866190820b0301 0x319c05b872b0e7d) (w 0x3840c082f185e2 0x259464a87fb0432 0x5f44b38b268b7b 0x12743bb8b290a26)) (q (w 0xb6c1718a9117e2 0x16f442783bf1186 0xe601c8957188a 0x176663380b70645) (w 0x2f4c4498e870591 0x21b42768547097e 0x138c07b811d009a 0x178601c88291112))) (q (q (w 0xa6459d844d1219 0x233419582c91296 0x2cfc181884f1392 0xe441485e1107a) (w 0x178627684be889b 0x259c268886d095a 0x1a4c220817902fa 0x222416d8b7f1376)) (q (w 0x255c22687fb077e 0x87c47888088ca3 0x87e1b3899511fa 0x4444278651065e) (w 0x21b2328c0391052 0x3dc08e804d0bc2 0x23f435989571112 0x20a445080391052)))) (q (q (q (w 0x2cfc41e46f78072 0xe441486510dee 0x201c06b89b48ca3 0x22242718bd1003e) (w 0x22e42c884af0eba 0x1bde2ed820f0c0e 0x165c07b8b4d1079 0x12d408e84c31112)) (q (w 0x21b455e8ce3009a 0x224c2a386190c26 0x1b2428c85110dee 0x11343fd81110c06) (w 0x20a432889c9109e 0x165442c45978072 0x12fc6d484c305aa 0x25ac0ff82230d66))) (q (q (w 0x3dc41e835b169a 0x151c43686f51112 0x151c436804d023a 0x1b2428c86f71126) (w 0x213c4ab844d0ff6 0xe441486511392 0x35c45945958b2e 0x177c02689b515ca)) (q (w 0x165e449854710da 0x1654306860f0c12 0x60c41e895717a2 0x19444e4884f0dea) (w 0xe4414844d0ff6 0x47407b88888b2b 0x1bde2a3886d009a 0x1444364860d1126)))))) (q (q (q (q (q (w 0x255c22687fb0b2a 0x213c37a8183107a 0xe441486511392 0x183430785968b2b) (w 0x60c41e895717a2 0x19444e4884f0dea 0xe4414844d0ff6 0x11362ca86af0d62)) (q (w 0x60c41e89570ded 0x19444e4884f0dea 0x22e22cbc0391052 0x11342cb88930bb6) (w 0x113632885950cd2 0x165607880d70231 0x3f40ff8da910d9 0x35c10045978b92))) (q (q (w 0x1682328c9b51b52 0x179c1f987a903fe 0x1754328886d0932 0x180c74388930b2e) (w 0x319c62186390ee6 0x1b2c2748cc908c6 0x56a328c44d0a2e 0xb5c1468cff02ee)) (q (w 0x1b2c231865105be 0x332460a8c4318ce 0x5de22684e90a2e 0x96c6a982c1067d) (w 0x33fc0798b7b0082 0x88c67a847e851b 0xc141958c4f052a 0x342c04f42958bd6)))) (q (q (q (w 0x21b428e85e707e6 0x27e22e81e70fae 0xb7c16b8c450519 0x254c444428d89d2) (w 0x13a42848b7b009a 0xcfa160c515107a 0x125445980f705fe 0x36a4130892d0082)) (q (w 0x20411e8d530402 0x20f44de84e90582 0x982040c5d10f16 0x3bc1008b6f056e) (w 0x2040238d3901ee 0xa5414684e9095e 0x27841ad89bd107a 0x27c62289c9109e))) (q (q (w 0x3a1c44981770ff6 0x113427480391052 0x27e622844c8103 0x234a0bbc17b0a61) (w 0x213c0ff805d16d2 0x20f41818b3f0656 0x80607b80f101ea 0x34e408e804d1259)) (q (w 0x153c4a583e50402 0x30c635894a8403 0x24b466480e91142 0x474026804110da) (w 0x12bc39381191a72 0x1745aa428d9052 0x17459f884e80bb 0x80429280f7107a))))) (q (q (q (q (w 0x27c14685db1112 0x20a422684e90102 0xc2445d405d8072 0x245434388ba813f) (w 0x80445087928403 0x107c01c8829013e 0x17444980398102 0xe464e889280bb)) (q (w 0x154423186ca8073 0x17422684e90a26 0xecc6f240398072 0x176309800b0b2e) (w 0x2c4a040c0a90935 0x9a4399883d06b6 0x197c04480848153 0x107c440845500b6))) (q (q (w 0x12442b287fd0a6a 0x130c1f283fd0842 0x1743a68ce3096a 0x2224674800b006e) (w 0x65437a804d0bbe 0x151c55e886d0072 0xdfc150405b8222 0x276454d82030e3a)) (q (w 0x4441b38d411052 0x6bc0ce884f065e 0x16e01c805b109e 0x1ecc13482dd00d1) (w 0xc3c67382370136 0x4c424487930d66 0xa1404986350f62 0x2224201800b006e)))) (q (q (q (w 0xff42a3886d0bbe 0x177c1f2841d0802 0x1c1a02ec54710da 0x1c243e040858442) (w 0x26bc15c83cb16ce 0xb745778c6704d2 0x177c02681e3010a 0x24540ff8afc8113)) (q (w 0x2243c98def0b3e 0x130c34284b5096e 0x1fec026805d1112 0x6540d7819d034a) (w 0x151c55e886d0072 0x17602d883d0222 0x19cc258817109a1 0x864468820b0226))) (q (q (w 0x53c59f8829031e 0x2224349805b107a 0x44455e805d109e 0x22601c854710da) (w 0x12746bc81831051 0x213c37a883d05ae 0x80606b897a831f 0x1cc40c789af0151)) (q (w 0x65c02d883d06b6 0x2243fd82010346 0x17442785df1112 0x21b40268039032a) (w 0x8660888547157a 0x37c58c839310dd 0x2243fd82191052 0x16c41e8039032a))))))) (q (q (q (q (q (q (w 0x16e02e884f0dea 0x1763fd8c911119 0x24f40398b3b0531 0x3a1c01a816b1296) (w 0x6943fd805d1052 0x213a01ac893032a 0xe402d80350696 0x83c224833880bb)) (q (w 0x3740ae87330152 0x3dc08d815302a2 0x8040d18197109e 0x1cc40c78ae28113) (w 0x213c0ca883d06b6 0x2240aa811a8153 0x13444480a901ee 0x68c265886d157a))) (q (q (w 0x44402e87fb032e 0x1bd444985db032a 0xe402d8035109e 0x183406f843080bb) (w 0x20a41098c210642 0x176c01a884f00ba 0xd601c805b1126 0x60202dcc450b79)) (q (w 0x69c3fd85db1d0a 0xd401c81b3109e 0x88c504879280bb 0x224c0ca89ef0456) (w 0x20a40d387fb00ba 0xe40d9884f00b6 0x179c2554035806a 0x196415584750166)))) (q (q (q (w 0x107c37882ef0cba 0xd9c4ca4039844e 0x89c10686230072 0xe619781110bd2) (w 0x2a245b386af0d89 0xb141bd8c350f72 0x205a02dc585188a 0x83202ec031192a)) (q (w 0x17420f85c900b6 0x1dba02dc0350072 0x99c2fd8041109a 0x1754120842d1736) (w 0x196a044c695041a 0x2a541fc808d811a 0x2c35380fd03e2 0x7fc04480911452))) (q (q (w 0x107c197805d00b6 0x16ea02dc0350072 0xe543f640898016 0xf94546868c8153) (w 0x1341c2842103fe 0x12442f38cc90152 0x904311865d0cb2 0xbbc044820d0baa)) (q (w 0xe41b2805b0de2 0xcbc01a8111083e 0xd9430d403989d2 0x1d2a02dc32f0222) (w 0x104172884d18a2 0x2e6c13385fb04c6 0x2262ea82410d2a 0x1344310817d0d3d))))) (q (q (q (q (w 0x97c10e87a101ee 0xbfc3398d530082 0x2a612086710b6a 0x1d3c20280f71a71) (w 0x2dec13482b50f6e 0x19c417f85b50152 0x122a054c2411aa6 0x1ba438581950a3a)) (q (w 0xdf40bc82bd07ae 0xed405488c9067e 0x16c18a86230482 0x83417780350de2) (w 0x16e27486950baa 0x197c239809d0955 0xcc45bd82b50e9e 0x904207804d1b9a))) (q (q (w 0x16c04440a98c46 0xed4274820d0152 0x16e17780350de2 0x1a32054c9ff0e9d) (w 0x1bc402d80910682 0xc6201cc039006a 0x258c36586af10ee 0x24f4260405b8d8e)) (q (w 0x148469d87ee8167 0x2a8428140dd9706 0x311c27488110b06 0x18a20a8c4af1566) (w 0x1fbc3cf81570486 0x140c41880870dfa 0x2e0c2908527057a 0x311c274881102a2)))) (q (q (q (w 0xe4c51e87e682a3 0x17cc73d415386fa 0x28f43cd812b1466 0x1a4468b81150482) (w 0x1e637a80788257 0x23220abc17b12d1 0x1e640aec1151466 0x6063528ad682f7)) (q (w 0x28aa0c7c2db0f2d 0x12c3f9419786ba 0xd04106c7fb0347 0x8760ec82e68433) (w 0x210a121cc990cb1 0x2b143738a350a6e 0xa361cc86bb0de6 0x1fec35d82930e21))) (q (q (w 0x272416e89811c7e 0x98a149caef06fa 0x2eb214ac3051622 0x184c3f887a30d7e) (w 0xdc07e83f1059e 0x176c2ef87f70fda 0xd4411b824d052a 0xdf414987e7050a)) (q (w 0x1fa418282dd15de 0x8643f342959236 0x208c03787f68533 0x7fc6d481b30fda) (w 0xc0c1ae832b0f8e 0xb744e482930fce 0x1b52037c7e9052a 0x21c27c879f0c52)))))) (q (q (q (q (q (w 0x2e345098387113a 0x24da043c6ad0d1e 0x6cc62284e912ce 0x2a644a1851d16aa) (w 0x182c04387fb0d76 0x2dfc4f781ff1346 0x17a43fb85db193a 0x1f1c3f3828506fa)) (q (w 0x2472149c7e706ba 0x1aec048894307de 0x8641c187fb060a 0x1fa414a837d0526) (w 0x494060429380de 0x128c1f280b3024e 0x15ac3f8809b0b1e 0x1a2c42b82750536))) (q (q (w 0x7fc182891d06e6 0x1e8c082880f13de 0x1aec10640c191fa 0x215c40c87f0824f) (w 0x48c14dc1bb06d6 0x15ac2c783e50166 0x203c093868b0182 0xb243d181ff020a)) (q (w 0xc1431688fd13de 0xa54197821906ce 0x1bc2f487f70bb6 0xd1c407829a8183) (w 0x1e8c18182c9074e 0xf432d421991fa 0xdbc3f68a3103d6 0x26c40c83850946)))) (q (q (q (w 0xd643a1880f046e 0x7fc14280d1028e 0xc0c1648aad13de 0x2e6c3028662807b) (w 0x2b2436b88710a52 0x1fcc6b687fb0f1a 0xf448e86ab0d76 0x17a43fb85db08ba)) (q (w 0x7fc18182c91666 0x215c48e403d93de 0x86401e87f10d7e 0x1f1c31688fd0f46) (w 0xa4c06087e706ba 0x228403782950fd2 0x107c2e4403d80de 0x2764060c85b00df))) (q (q (w 0x9e40fe824d0fce 0xf43f283110692 0xa440888896828f 0x7f405c826d06d2) (w 0xbf41be87e7049a 0x234416e8aef143e 0x78c0a3820b1632 0xf43f283110692)) (q (w 0x1afc4cd41478fd2 0x1d342f1828506ae 0x2c53c837d0fce 0x3c1178aef143e) (w 0xf43f283110692 0x7f60a381ef0fd2 0x2634088836911ed 0xbf43f38ce5050a))))) (q (q (q (q (w 0xc842ed8a0d1902 0x8843fb831913b2 0x51c0ff81ed03fa 0x1f9418881e3001e) (w 0x45c4c64147807a 0x2724135801b05fa 0x6e1058b1911a2 0x7fc01e80c10fc9)) (q (w 0x78e14282988183 0x180c34589150d65 0xbdc33686c5189e 0x78c0a380370632) (w 0x7f601e87e50182 0x2acc23e876b093d 0x1fc400b83fb00e2 0x1b1430184b50d66))) (q (q (w 0x176c63d40178cda 0x5c261821987ca 0x3040a383190c5a 0x7f43fb803d0fca) (w 0x172425b834e802f 0xdc627868b0016 0x324436287f70c06 0xc6433682f703c6)) (q (w 0x5c0a3820b0fca 0x6a00bc03d0fca 0x399c246403d973a 0x1272060c2d90b52) (w 0x17620a3c1b91cce 0xeec1df81f901c2 0x7f64b281b309d2 0xf2117c5d5002d)))) (q (q (q (w 0x8bc3f4803d85ba 0x9b629185d6845f 0x1ef4148c3e30fd9 0x13ec149c6910fe6) (w 0xa5650988f909f2 0xa6611787e5002e 0x384432684611ab9 0x55e0ab84d28537)) (q (w 0x19ac358860f0526 0x137c14d86c70d96 0x1ef43f68ced0ba6 0xa4e63386910fe6) (w 0x8bc3f280170532 0x65c09481de8533 0x3a45a441298b46 0x1bfc37c849d0e46))) (q (q (w 0x13a43d48bf5135e 0xfc06181290f8e 0x9ac3d1823f0476 0x7fc111822b04c6) (w 0x8bc3f282990d22 0x1fa416e80170baa 0x7dc5c787c6807f 0x1f943f48299007e)) (q (w 0x319c5b3403f845e 0xee45f4838306fe 0x5c16e8115186a 0xfc3f387e90532) (w 0x22d41208652807f 0x194c5bf84428253 0x344c1bf82030422 0x22d44ec82410542)))))))) (q (q (q (q (q (q (q (w 0x10e20cbc5d50d22 0x2b24598846f1332 0xee41dd86ad1426 0x8be0ce899883bf) (w 0xa6624e8dcb0f1d 0xa640b681710d51 0x1fcc67684df1696 0x8bc3e38deb0fda)) (q (w 0xb6c171841f03be 0xfc34883bb0772 0x1fa400b81970baa 0x5f40bc86a882e3) (w 0x77e3f687f309be 0x1ab45098e1112e5 0x33b426f81df0882 0x1a446f587ed0fe6))) (q (q (w 0x298a0efc41f0b0a 0x2a4437d87fb0be2 0x1fa400b87c706d2 0x1da43f94299862a) (w 0x77c3f682bd0572 0x175434882991bd6 0x1fa400b81970fce 0x5c601f841f02e2)) (q (w 0x1fcc67684df09f9 0xefc3e38deb0fda 0x107c0b882e316fe 0x1fa400b85d5007e) (w 0x33b426f84d282e3 0x1f920cbc6910fda 0xfe01f81711002 0x1b5c56484f91511)))) (q (q (q (w 0xc820b8c96d0d5a 0x1fca0efc03f10b6 0xc5c50682998bae 0x1b1c27c84fb0cea) (w 0x15b42e686910d62 0x77c01f87f7002e 0x182c326805a856b 0xad401f87f7193a)) (q (w 0x119c32642b78fca 0xad415b858b0d96 0x327400b856d0b9a 0xad601f87f70fca) (w 0x31420781970fe5 0x1b1429c8a030cd6 0x17342c685550b16 0x32740ef80170ada))) (q (q (w 0x2832062c03f0fee 0x1b043828197953a 0x1dac00b85cd018a 0xfc3fb8d1d188a) (w 0x3144b188c4818b 0xfc3fb87e5056a 0x1fdc75a8970818b 0x77e0628017007e)) (q (w 0x242a15ac9ef0189 0xad40ff893d182e 0x31401f87f7002e 0xfc30687f6802f) (w 0x4fa00bc1df002e 0x2cfc00b403f896e 0x259448b82f0818b 0x1f1c06287e503bf))))) (q (q (q (q (w 0x132215acc4511ae 0xade1f984f1125e 0x1d5c0be82b9071d 0x24644e9833f09a2) (w 0x1b1c36589630cd6 0x188451981148583 0x31a2162c60301fa 0x1e7c16286c50046)) (q (w 0xa241608513088e 0x287c3f282b70f8e 0xed415a87e70096 0x8e6228c67002e) (w 0x12c3fd86650b85 0x115c5008b228513 0xaec28e84d8856b 0xad4311862b0dd2))) (q (q (w 0x174c6768159092e 0x1fec1cf86f10b86 0x102c3f68585002e 0x15c41af843682b3) (w 0x1ab42918da50fb6 0x1e7c14487e702b2 0x183c25784470eba 0x1fb46338c45002e)) (q (w 0x2c8a0acc0230816 0x1e7c2e18e7b0f8a 0x1fec3348513088e 0x5644b686c50d96) (w 0x311401187ed0816 0x1fc2011c7f318ce 0xdc00582970e9a 0x136c3f9415983c6)))) (q (q (q (w 0x185c3f840238046 0x2143d189150c3e 0xa2634284b5096e 0xa5e01183f30986) (w 0x219c6aa8ca30ff5 0x1f9c2bb80ed02da 0x249c4d484e715fe 0xac42728017076a)) (q (w 0x5b61c282371b52 0x215c67384f50981 0xdd215ac6b3152e 0xad406884f51c02) (w 0xad618986b31016 0x1d7c66b81e707d9 0xf443808733032a 0x1f9c1b2823916f6))) (q (q (w 0xb540b680e1056a 0x1f1c6d48385009a 0x30c2ef84e50b0a 0x1e8c11387e5002e) (w 0x7fc01182210452 0x1a2a0b6c2970fda 0x49e0f18037024e 0x24fc41386771005)) (q (w 0x27643f3835f020e 0x89c3f2801702da 0x8c11082290f46 0x49c3f3416d83fe) (w 0xc4c0b6839302a6 0x8843d187e50d66 0x8c00b8229044e 0xade21685c882db)))))) (q (q (q (q (q (w 0xdc66b83e50b3d 0x29a15dc2410e66 0xacc1c784430d5a 0xaec134892313d6) (w 0xadc68b82030ea6 0x5c1da8a9b16f6 0x1342ef84e50b0a 0x1f9c1c982b4814f)) (q (w 0x1400780c3014e 0x5c0b682970fda 0x3312002c7c70046 0x2a0a007c91507fa) (w 0xc2c00787a304f2 0x9e400787a2856b 0x8dc13482d5054a 0x1f1c02685df056a))) (q (q (w 0x36407789a8801f 0x1400787e7014e 0xa5c3f680230f8e 0xbb4152400582da) (w 0x9e41888d4d162a 0x19943f9400f96d6 0x29e2728915006e 0x80c332824117c9)) (q (w 0xc4c4ec81270422 0x29c3d186b30186 0x29e08884e505f2 0x240c48883cf07e9) (w 0x29c3f3835f05ce 0x8c00b8005001e 0x160b682970fda 0x1f92011c023083d)))) (q (q (q (w 0x5b4011800513de 0x8e34987f2800b 0x1400b83991285 0x1afc0ac40a78046) (w 0x1f9a06cc6830d02 0x1a2c18581278346 0x29c3fd803703c6 0xa240c58a7e82b3)) (q (w 0x56434484b5096e 0x29e4673415981b2 0x180c27b800b0d4e 0x140ac896d11f2) (w 0x56605387fb0046 0xc1c184842b0f45 0x12c5a687e682db 0x1a2c3f984b7027e))) (q (q (w 0x5c06c815902da 0x29c3fd803703c6 0x29e2f384128097 0x12c00282950525) (w 0xbf446840d98046 0x1bd4000831e82b3 0x1fcc43a82908003 0x5b600b85c10cf2)) (q (w 0x1fec05382990fd9 0x193427c84fb02da 0x183c30486030096 0x1caa053c023000a) (w 0x29c363896303f6 0x29e06c87e502b2 0x26343f382470fd9 0x81c35287f30bca))))) (q (q (q (q (w 0xc642e081ff042e 0x19b43fd81590636 0x364362896d0fca 0x8c00280170dea) (w 0x532053c0a70096 0xdc435f8d4d01a6 0x71c1b282751006 0x54c43781d9158a)) (q (w 0x5c00086f50fca 0x27c39287a281b3 0x5c17780d911fa 0x29c0118005083e) (w 0x304c14640058096 0x1a941cf89431156 0x8e00b80050fee 0x2b141b282751b8d))) (q (q (w 0xc7c1eb8c1303b2 0x143fb83991286 0x8e01180170de2 0x224429b80910dd1) (w 0xbbc17988811826 0x1bc400287f70046 0x1b7c1ba4023802e 0xe6434686e90cfa)) (q (w 0x8c00b86f10d76 0x8c53980908047 0x322025c0050fee 0x1f9c3528b0506be) (w 0x5c1cc86bb0096 0x1a4c2b685b3046e 0x2442e686230fe6 0x8e00287f70046)))) (q (q (q (w 0x2cfc3f3404b841a 0x5c64887e50096 0x267a025c0050fee 0x127a04fc27903da) (w 0xa745ef847d09ea 0x1a0425a85dd0fe2 0x24ec0178a5f0986 0x14653809f0f46)) (q (w 0x12c1c9880b0616 0x27e00b835f018a 0x1e8c30e80710555 0x12d425b88830fe2) (w 0xe4c40582ef0d02 0x862038c04b002e 0x1fdc06287e50426 0x27c03884c3000a))) (q (q (w 0x1f1c0268a0c80e3 0x8dc127891104ce 0x78c038872107a2 0xe4c2ed804b05de) (w 0x3143f28213002e 0x267204fc0050fee 0x24fc0d5837101a2 0x29e1858393160a)) (q (w 0x200c0d5891108a5 0xf4405386770782 0x19ec26140a78726 0x242c1f280a700e2) (w 0x3143f28213013e 0x12c17780050fee 0x8c3fd8127002e 0x5e562886e800b))))))) (q (q (q (q (q (q (w 0x210c1eb40238dea 0x1c601a87e08097 0x27e4f7893d097d 0xe5a053c1d30009) (w 0x432062c4ed0b12 0x1f8202cc0590116 0x27a045c0350e3e 0x3262ed8e8509de)) (q (w 0x39540648c450719 0x22c427832f060a 0x1f8441f883d1126 0x3664f080d1806a) (w 0x20fc41e87e31001 0x89c59e410d81a2 0x4343f08b8f024f 0x362086c0d1076a))) (q (q (w 0x1c4086884f06c2 0x43641f807081b3 0x24cc130814b1321 0x2bbc71f82dd03fe) (w 0x34440089ef1392 0x20f4038811101b2 0xd844f040d9821a 0x34403880d9109e)) (q (w 0x38fc1a1883681b3 0x22c42780d11002 0x43441e408b81b2 0x1464675408b8116) (w 0x8841e685b281a3 0x37f42ef827913ce 0x380c470886d0f26 0x311c27785471c16)))) (q (q (q (w 0xd43f0808b1052 0x17ac2f780d98616 0x16c25785171512 0x27241dd817501a2) (w 0x1b4c4498771093a 0x37b46bc84831886 0x36202dc08b1052 0x12bc58c86710bd6)) (q (w 0x35e428c81550972 0xcca06cc08b1052 0x82c334806f0baa 0x36450d86c703fe) (w 0x27141dc83bf057a 0x224c623805b05b6 0x22c4148c430da6 0xb9c401891080b7))) (q (q (w 0x286c363820b0d56 0xd43f0808b1052 0x105206cc05b109e 0x36428b86f509de) (w 0x1f8402d884f06be 0x252202dc83d006a 0x1422888810212 0x213c01a87e106be)) (q (w 0x21b201ac05b107a 0x6c30185df1bd6 0x19b417d88930d8a 0x16c16e88d11922) (w 0x6e0458829006a 0x1e4c03687bb1195 0xd6002800712b6 0x176c06ccc0f18f5))))) (q (q (q (q (w 0xd4449810d8426 0xd6088808b1052 0x54e12482731505 0x16c41e801b0069) (w 0x31f4095401b80e2 0x311c2ef806f0252 0x80c0ff8a1f0222 0x28bc44982f90632)) (q (w 0xd604588290036 0x224c01a88d710d9 0x22c414801b145e 0x249c5b889ea8037) (w 0x1c201ac2030472 0xcc161401b8036 0x1b446c84c50322 0x1c12b84bf0d66))) (q (q (w 0x16e35984be8067 0x12038c09d10f1 0x27b400d408b839a 0x26ec0cc848c8257) (w 0x10ea0acce3f0776 0x41c118893b00a6 0xd740c281f7130a 0x2db2029c2850606)) (q (w 0x5fc042416d9102 0x183c4b6408587e6 0x6ae1c3887e8347 0xefc621834310fd) (w 0x1d120acc1590702 0x2e5a0e6c899007e 0x21e41b841d38806 0x7ee1f5881483c7)))) (q (q (q (w 0x10f2101c3dd129d 0x1294619420785aa 0x1fe2106c4290ad2 0x2a7c412421189de) (w 0x86629a88e6842f 0x198432e83310911 0x8e62448658844f 0x91e25481d10ad1)) (q (w 0x259419080e1016d 0x92613b8600816f 0x1a1425b89150f4d 0x3762042c899010a) (w 0x44447142578aea 0x16fc01689dc84c3 0xb61af8d7d0266 0xfc425a897f1a89))) (q (q (w 0x23c0bf427387e6 0x25fc30c8d4504ef 0xdc1f9895d0c66 0x177c2e58865110a) (w 0xa2600d85db0baa 0x176c2ea88f31071 0x17542f4428d8036 0x293c150881a8523)) (q (w 0x177c2e5838309de 0xa42149c0fb0baa 0x2f0c0da82931ac6 0xe0c144814b051a) (w 0x9dc58642918036 0x3f431983f10c26 0xa3401b8291105e 0x9de00d85d50bbe)))))) (q (q (q (q (q (w 0x3872146c6ad1771 0x30cc148c4b50616 0x25f420587b10e9a 0x9dc14285df0b96) (w 0xa4e00d85d5006e 0x178457689f10009 0xa5600d84b50606 0x250430e807317bd)) (q (w 0x23c002862d0efe 0x18b4232429795da 0x2dfc04342998592 0x1b1450987dd08d6) (w 0x1a3c5778053119e 0x13b418182990d5a 0xa5414b84a50036 0x13b401940538036))) (q (q (w 0xa5440e8004852b 0x2e942dc42958036 0x2d44356895b0406 0x21a101c00509da) (w 0x21e758860f0c12 0x6740d78b8d028d 0x14744e482030fba 0xb7440e8b070ac2)) (q (w 0x1a3c27684a5052a 0x14e02988250036 0xa566228a8912d9 0x14c146808f1426) (w 0x9dc14988690036 0x177c2ea85db0512 0x41c3ce40538b96 0x13c40e5812d005a)))) (q (q (q (w 0x1ddc476402d86be 0x1d243b1819f00fa 0x148c34c863b080e 0x14ec14388ae833f) (w 0x2ad412c8743013a 0x67c07680f50fde 0x6c01687dd0fbe 0x20e4442884b10d2)) (q (w 0x169c6518d3b06fa 0x2bb441c8623000a 0x136c07d8523051a 0x177c2e586ad110a) (w 0x176c029868f0baa 0x3ec442402d8036 0x2cfc0cfc83901eb 0x14c2ed82599096))) (q (q (w 0xb600d802d1a8e 0x212c016858904b9 0x17542ef805310d2 0x2bb4018402d8bb6) (w 0x25fc57b817f04bb 0xdc42083f307e2 0xb41fb801a82ff 0x219213bc5cb0baa)) (q (w 0x5fc59f882f01f6 0xb400d80530bbe 0xa1e2e582770baa 0xa02144c8b10b91) (w 0x2ad43c18a950132 0x29e43a68c33028a 0xa1c57680050512 0xb40bf80370d1e))))) (q (q (q (q (w 0x172c02985df0baa 0x26613b801b0d5a 0x1d2213bc6f50305 0x134c69b83890716) (w 0x3dc5e180050ce6 0x1a3c432834b151e 0xa0600d882f04c2 0x1f4c143c4ef097d)) (q (w 0x9dc417814b0502 0x26411582230d66 0x6c02985df02fe 0x9de2e585d5005a) (w 0xa4e277836111dd 0x1f4c417814b0501 0x5fc04c82770526 0x172c00d80530baa))) (q (q (w 0x1bd40c185df005a 0x1754016817f0132 0x172c00d80530bbe 0x1a2c142882e80a7) (w 0x1afc18c82f705f2 0x29e43a68c33096a 0x14c40d828903fe 0x177c2ea802d006e)) (q (w 0x104c00d86ad0b96 0x172c00d802d0132 0x7c40468a94805b 0x19dc10c8a8a80a7) (w 0x352046c77b06ca 0x23ec3d6810b0106 0x13bc205808d050a 0x192404d85350ac6)))) (q (q (q (w 0x339c25a87fd0952 0xdc24483b3158a 0x1bd435383fd0d6a 0x26630b8914811b) (w 0x364a06ac00d0869 0xd840ea410b894e 0x1c6416d866282ff 0x7c60b580048307)) (q (w 0x1210cc6830655 0x12d414342779a4e 0xa4e34482c88503 0x289205fc0bf0cad) (w 0x3d400d42978dea 0x1e740f7842f0533 0x109c20e429d805e 0x3ec05787a9009a))) (q (q (w 0x250400d802d10d2 0x24ec0f780f9085e 0x3e627481ff07ca 0x130c33d89310531) (w 0xa740b583c301f2 0xc9445b83610fba 0x20e44f78d41060a 0x287c41240f9967e)) (q (w 0x276407c882482d7 0x3e600d8d631096 0x3e46b1834b1095 0x20944f781ff0036) (w 0x1a8c36b40f9943e 0xa662c182df1732 0x354c434820716dd 0x188c0bf87dd0516))))))))) (q (q (q (q (q (q (q (q (w 0x1ab434781150482 0x212c37a8a1f104a 0x81e016801b1ac6 0x3bc19e807b0d45) (w 0xb45b7830101ae 0xb63c3801b0d1e 0xb43ee84ef0849 0x81c6d282990a3a)) (q (w 0x25b457686030dea 0x12bc2c180f9000a 0x358c42586ad0d1e 0x3e4002402d8036) (w 0x3be0d1801a80f7 0xb203dcc4300f5 0xb603d80ef119e 0x1ee5b380a104d1))) (q (q (w 0x250c08a82410baa 0x319c1be83810d9a 0xb744e483b91c7e 0x1b9a016c7e3005a) (w 0x15742ab827514c2 0x364440488d90322 0xce00380330d76 0x2b241c38b7f0e39)) (q (w 0x28619080e1171a 0x197424f862d0efd 0xa437780911212 0x13dc27c80a10036) (w 0x84c19080df0c9a 0x258c36286030c16 0x3274648866d05f6 0x2662014c907118a)))) (q (q (q (w 0xefc159817916fe 0x272401940a18776 0x28c4cc83870036 0xacc1be80a1023a) (w 0x37c00283bf0776 0x28608886d111c6 0x14cc2688ce712ed 0x1a9453486e70a3a)) (q (w 0xdfc00d882f0dde 0x313c73381470df6 0x37c3688c4710ca 0xdf4089819d035e) (w 0x3bc2e9803c81df 0x37c08886d111c6 0xf406083b8807b 0x21c4b6403d833a))) (q (q (w 0x102c01e85c30036 0xf605081af0da2 0x6c61486fb1d61 0x21e03785c303fe) (w 0x30621f84450c21 0x134443285d308d1 0x3be23586c70cd6 0x3bc523851b0d8d)) (q (w 0x1e243c080c10a5e 0x174c21040c18f2a 0x119c23084d110ca 0x19ac3588a470a5e) (w 0x2e3406086c50d96 0x238c01487891116 0x2a440ce8c470222 0x45c089803d010e))))) (q (q (q (q (w 0x1b4420580a1035e 0x13ec5bb403d81be 0x1ac43ca86c70dfe 0x6a043c6550c22) (w 0x118c2c840a18dde 0x9f44e340c188be 0xe0c6b1817081df 0x3e6356868f0d8e)) (q (w 0x2a4444586fb0775 0x51a089cb8d16fe 0xeec0b889bb033a 0x45e356868f0d8e) (w 0x45e08b83871331 0x310c64e8d1d0b59 0x51e56f815b0042 0x261a0b8c20b0411))) (q (q (w 0x113c3a641a385ba 0x1a941d48376840f 0x39e405d83528413 0x22ca05dc35b0606) (w 0x60a06dc0e301b6 0x229a0c1cd1d188a 0x14cc402429d8626 0xad627188848543)) (q (w 0xade30f86170efd 0x135c13082a1056a 0xa444242a18052 0x135c150808509c6) (w 0x6a042c26109c6 0x2df410442a18226 0x22d44c988390036 0xa464a814f01be)))) (q (q (q (w 0x47a104c029056a 0x2141df832104be 0x8240d280df192a 0xeac01940858542) (w 0x1e72019c8d90322 0x36446928d0f148a 0x361a104c6b9000e 0xa8c15585f90c3a)) (q (w 0x129c03342bb80da 0x2414554895510d2 0xc6441c82f712ce 0x1e7415d81ff13b2) (w 0xb540038d910412 0x13a446183bf06fa 0x1b3404280050366 0x1e72033c2a10052))) (q (q (w 0x19c003829d0066 0x21400282a10052 0x91c3528938800f 0x2df441c86bb0302) (w 0x222c37d8e3f0036 0x1473383bf035e 0xb741dc8007010a 0xa6c3634033800e)) (q (w 0x37dc59184030cd2 0xdf4168883880cf 0x19c1a089430f86 0x21a404286ef13ae) (w 0x1e6c633888509da 0xcc26b80071cce 0x1162019c6cd188e 0xefc1dd86d505c2)))))) (q (q (q (q (q (w 0x284c47c888b09f2 0xcc00d8b8d0d5a 0x1c0428e6718ce 0xa400381fd188e) (w 0x13a43688260800f 0x1b440034029800e 0x19e61d82a08067 0x932042c5330035)) (q (w 0x2f2c3008237150a 0x30cc2e586b30506 0x244c2cd83f907fa 0x380c4a284c5097e) (w 0xc840ff8671000e 0x180c01988b5105e 0x311c18d866d0d8a 0x1a1425d859e8303))) (q (q (w 0x2a5c65b8ac283fb 0x15ec55b83dd10ae 0x130c03383fd0cf2 0x20bc33982f7189e) (w 0x7f40198865116a 0x19b436286030302 0xa419081ff0636 0x1c01e8007188e)) (q (w 0x1c01e89b50067 0x6bc11740678052 0x174c3388c8300ce 0x19b419081ff0512) (w 0x311c003803d0636 0x45c22040678066 0xee40d7819d0666 0xa242e98067077e)))) (q (q (q (w 0x22d4336867103fe 0xcc01e831b0642 0xce62380070b0a 0xacc4cc825f1ce9) (w 0xcc0148b551186 0xf60198b5505c6 0x96c1c88a5d0809 0x25cc2d9811312ce)) (q (w 0x19c43a989d90566 0x321433686c51512 0xbc44618b551852 0x1d940038585188a) (w 0xf418c82fb0e02 0xcc0d981f901c2 0xf6623802912ca 0x8a411084f500b5))) (q (q (w 0xf4033c63300de 0x7e407082f10222 0xcc0148965188a 0x444033403d800e) (w 0x31140fc80e105e2 0x1c019802912ca 0x60a003c03d0baa 0x2452014cc9d17d2)) (q (w 0x6440024033856e 0x138c07b8746807b 0x19ec2a984be80cf 0x44e0f782be81c3) (w 0x26208bc35f0fa9 0xc440c540998af2 0x54e11081528303 0x3ba0c1c4f10399))))) (q (q (q (q (w 0x1afc45e40ef8d7a 0x64627589b48317 0x2cea04bc667012d 0x1a240f2419d896e) (w 0x73611083b6835f 0x3a0f2c0370af9 0x1a74591400f8442 0x7e60058a7883df)) (q (w 0x74a0fec6931689 0x1a1413941d38d3a 0x8be37a84c68413 0x1b52123c58104a9) (w 0x1a843a042558d1e 0x19e350806684b7 0x68a12fc4df0fb5 0x137c3fa41a3800e))) (q (q (w 0xa0e35d801a84e7 0x6a14ec6a50035 0x1ae400d42a18d6e 0xafe1a0801a8577) (w 0x6a160c6f10035 0x1b8400d42c38752 0x246048801a858b 0x6a164c62f0035)) (q (w 0xe7c00d42cf8c6e 0xb661cc801a85a3 0x6a170c3b10035 0xe8400d42e5875e) (w 0xc1e1d1801a85db 0x6a187c3ad0035 0x103400d43178756 0xc96379801a863f)))) (q (q (q (w 0x6a19ec5370035 0x1b9400d433f8dd2 0xd0e373801a8683 0x6a1a3c6e30035) (w 0x1b3429d401b8dda 0xe36680028693 0x121a5c6cd0a81 0x50c00241418282)) (q (w 0x57e0af80048287 0x1209dc13b0009 0x514002413d827a 0x1ce0398004828b) (w 0x120e5c1cb0009 0x73c00241c98392 0x1b60368004839f 0x12034c0690009))) (q (q (w 0x6f400241bf837e 0x7460e88004837b 0x120e0c1c10009 0x5a4002416582ca) (w 0x160b1800482d3 0x1d20a6c14f0299 0x53c0ee4075829e 0x58e0e8887c829f)) (q (w 0x26a0eec3310121 0x15b40f7434f859e 0x19821b5c6230122 0x13b42a9865d03ba) (w 0xdbe167834083bb 0x64a1bbc6151251 0xdd20c9c3a7027a 0xb0c3d243898586))))))) (q (q (q (q (q (q (w 0xe360a281648717 0x6a1c8c1410f69 0x27ea00dc2830586 0x4f41b8439589c2) (w 0x6040a28378872f 0xb0c1a0437984f2 0x100c270841c8733 0x2c43a80be873f)) (q (w 0xe864b6812a817f 0x2bdc1d088630061 0x8cc42586190c26 0x25b415d43a18c06) (w 0x212c2ed8c208747 0x2bdc30e86190416 0xe842fb86030746 0x1aac4f980308743))) (q (q (w 0xe9e34082868747 0x1b4c42543a38746 0x339c20587b08753 0x131443a89130cf6) (w 0x2c01b84ef050e 0x7c21d5c0310742 0x131426583ad858e 0xc404583af89de)) (q (w 0xb342ff43ab8756 0x127c205809b15ee 0x242166c4a50952 0x2c10380bf15da) (w 0xb3432b40bf806e 0xd1c1a0812b067a 0x1ed2166c2bf0122 0x2454037822111c2)))) (q (q (q (w 0x14642578c6709de 0xdc6bc8c430d8e 0x2fc16683b18d5a 0xeac369884b0016) (w 0x2bda05fc3a10746 0xc54103828103f2 0x212a166c0370016 0x212a1d0c6d30762)) (q (w 0x4441d082cd021a 0x1ab445880bf0142 0xc2086c0bf0142 0x24a166c10d10d6) (w 0xdc07e83a18816 0x24416683a90016 0x434018834b057e 0x325401840bf817e))) (q (q (w 0x211a086c0bf0f9e 0x1b42166c7cf09c6 0x180c119884b021a 0xa1400589e28697) (w 0x287c1c2882b046e 0xdc05f87cf0416 0x212c20f83a39082 0x8ce1a586030466)) (q (w 0x1acc6a6818b156d 0x1cf42cf82850f6a 0x3b40ff882b05ee 0x46c19088b50636) (w 0x58c0b2411b806e 0x214c1bc87b50282 0x245408d80df189e 0x210402683a3006e))))) (q (q (q (q (w 0x43411982cd01fa 0x2fc3e7831506d2 0x33941588aa6821b 0x19c417e8e77070a) (w 0xc640268a2f173a 0x84c2ed80bf0f9e 0x84c506810d1096 0x2fe086884b0bb6)) (q (w 0x12086c06903e1 0x134420411b80d2 0x183476481ea82c7 0x12fc16282930cbe) (w 0x4740b184ed101a 0x3dc2718e6d102e 0x22940ca882b108e 0x75c3e781d1017a))) (q (q (w 0xb0c18783170136 0x7ac75740bd9096 0xf5c488836482c7 0xbac11c418b87a6) (w 0x8ce1ef809283af 0xafc33f82bb0542 0xa7416883428473 0xb3601b8a30858b)) (q (w 0x361a1a5c29d068d 0xd2a1d1c2bb0542 0xafc119434b8142 0x8ce05082390256) (w 0xea618382ed0135 0x1f321d5c4ef11dd 0xd845b643b1822a 0xe6614e83988767)))) (q (q (q (w 0xcfa0abc1570bad 0x5431f84a90752 0x30ca1dbc0a103b2 0xd021e0c2bb0542) (w 0x212a172c29d05ca 0x5b2016c839005a 0x5921e5c35f022e 0x8ec37f43cd8282)) (q (w 0x35c07689750df6 0x64408e823705c6 0x1345e883851b52 0x7fc0da8261034a) (w 0xc0c1be832b107e 0xf7e2ae81f0836b 0xf8e34186810a15 0x130c25f82c707bd))) (q (q (w 0xfae13a837287bf 0xfb604882c10681 0xfbe17982c107b1 0xfc642380071041) (w 0x21741d6c4ed0759 0x230c0ca842b097e 0xfde34489bb0776 0x14c21fdc0910681)) (q (w 0x1e1c4ff80a318a6 0x327468e85830cc6 0x28c21588248147 0xdec0d98c4516aa) (w 0x20541bf83830f7e 0x28e00383f70616 0xdee31181150121 0x1a0c33e80a10682)))))) (q (q (q (q (q (w 0x20541c180a306fa 0x28e00383f70616 0x28c18983110f55 0xd1a051c305000e) (w 0x95c13343f78122 0x40c37f84030476 0xea411c83ec8207 0xd0212bc2bf0122)) (q (w 0x52200c2d1053a 0x158200ac1d90dea 0x147400a88171306 0x137c40d84a50db2) (w 0x101e4a3869109ae 0x14243058d350551 0xaa6295852914b2 0x2ccc2b0808b0f95))) (q (q (w 0x22ca1dec4ed077a 0x1f2c0ca80a70b2a 0x1e42b2821508ce 0x2d3c4b8858b0f22) (w 0x1bd4177865d0c06 0x175425283bd102e 0x188c4128c130ada 0x85634881b70c4a)) (q (w 0x1d9c2e280cb0ce9 0x274436e823b07d2 0xaa410a881b0806 0x1894313851d0a52) (w 0x175434881b70db2 0x32e412856d128e 0x32c10ac407099d 0xaa6368881a8197)))) (q (q (q (w 0x296440d84911575 0x25b423580790aca 0x17540ec86f51426 0x100c4b940798a3a) (w 0x175457786d90a52 0x4240c943bd8d22 0x205c1de82a88327 0x1b64312862700f2)) (q (w 0x16143488ca3036e 0x40a03cc2150196 0x14fc3968b3701e2 0x29642c184af0156) (w 0x1024026839f08be 0x14a4368881b0806 0x6dc36c86250c4e 0x1a443c680ff1946))) (q (q (w 0x1f2c10a80cb0baa 0x12a443c407980f2 0x281428e80cb8aca 0x3fe347837d01e3) (w 0xafc0f282390681 0x172c3ff85d30122 0x3dc26a41039036 0x27a210ac8150f96)) (q (w 0x76427785691316 0x100415f8403042a 0x137c765851d0682 0x197210ac33f1042) (w 0xa8457c849f155a 0x220404282150d02 0x2be2154c33f067a 0x85c1dec6150c3a))))) (q (q (q (q (w 0x12940f5865d0c06 0x214154881b0da2 0x85e19f833d1102 0x2be440d82a10429) (w 0x85c32f8473094a 0xcfc042833d1102 0x13bc3c287ca842b 0x158c26f8403102a)) (q (w 0xaec0428821058a 0x2441648ac515f2 0x85e10a8623059e 0xa9c152802f00e9) (w 0xaa605381db00eb 0x14240248aab0979 0x156c4b682a91232 0xb2c15684910c7e))) (q (q (w 0x2be425a84f70f96 0x6dc0be8ac50c62 0x76426782550d1e 0x1982154c6230d5a) (w 0x90c35682a91162 0x1bd44374217842e 0xea434781b68487 0x188c254824306fa)) (q (w 0x15b40f788208487 0x90a154c62304ae 0x2094154896d0c1a 0x129440d86450952) (w 0x198c0558b368487 0x10241cf845f0ace 0x6dc2b982b9009a 0x14a419b85b10b6e)))) (q (q (q (w 0x174c20182550a56 0x2ae40d86ad0d1e 0x191431f808d0485 0x2ac2448ac50aca) (w 0x1bd427684ef0f96 0x158a121c8210c46 0xaa637a8489158a 0x7643e588730155)) (q (w 0x1bd412182a90a9a 0x1a3c47488210c46 0x17a121c6230d5a 0x2bbc16e8019146e) (w 0x361c225809a8033 0x4ac172833d00bf 0x284142862d068e 0x197417482108553))) (q (q (w 0xaa41d1849f0c3a 0xaa600387dd0142 0x4f415cc0690135 0x2b640b281f11006) (w 0xaa4277881d0116 0x17a154c0070fba 0xd04095830f062e 0xafc05082830c5a)) (q (w 0x17e154883911e6 0xa9a154c13d06e9 0x361c3ce827d00da 0xfaa165c1450282) (w 0xaa2172c283062e 0x247a187c283061e 0x13b4434804d036a 0xb6c17189bb013e)))))))) (q (q (q (q (q (w 0xcbc44284e311d6 0x6d641f87dd08da 0xb8e04d880f044d 0x5a40f8813b03a2) (w 0xb1c556847107be 0x27c4a5819d09da 0xcac11288090526 0x4ee0da88a10606)) (q (w 0x144c283849900f9 0x230c36383bf0566 0x1ca43bc81b309d2 0x46469c804101d2) (w 0x5040dd80ed023a 0xc5427a840f110a 0xcac11288090186 0x13a40da88a10606))) (q (q (w 0x20fc3ee813b0366 0xe2203ec293097e 0x1f435586ad0282 0x228419582251012) (w 0x12fa03ec303036a 0x3a60a08a970246 0x1f418488f11caa 0x1e72091c3b50526)) (q (w 0x48e450812311fa 0x2474331813501a1 0x1b1c1be837f0d5e 0x145c5f488bf0d96) (w 0xa0c1438c43035a 0xa4c72a80f91bda 0x1f441c8123060a 0x20fc016407d876a)))) (q (q (q (w 0xd62068c07d076a 0x13b40f684bf0cf6 0x62401788690462 0x7fc0b281f11b52) (w 0x2bbc1be87dd0656 0xc145c783bf032a 0xb416e80d10fba 0x1f2016c07d076a)) (q (w 0xb0c1a9402f9392 0xb241cc407d853a 0x48e083807c81f3 0x3443ee81a5005d) (w 0x21241d1402d805a 0xea017cb7d0686 0x34634583410592 0x2ea09dc1cf0135))) (q (q (w 0x212a05dc2d1053a 0x34b20b4c02d05b2 0x95a062c5d5018a 0x24432f84730952) (w 0x6d634a8a8e833b 0x26a0ddc6f51095 0x1e72118c9bf027a 0x13b41ef42b380da)) (q (w 0x7c2184c09f0526 0x1b7c19f435980e6 0x27c1d6894a8713 0xf7e18282e4875b) (w 0xf5c440813d02c9 0xfae016884b014e 0x101e09e80a70735 0xcfc33d8557097d))))) (q (q (q (q (w 0xb0456282cf0682 0xe6c016884b0506 0xdec19f8389067a 0xc14160828306ea) (w 0x19721cdc02d1096 0x2b72206c3d70ab2 0x2ba444284e301ee 0x188c20682d5135e)) (q (w 0x20e434a851d0daa 0x104e016884b06b6 0x1af41b881130431 0xbcc118818d0227) (w 0x2bb418282eb1102 0x35041ad88390736 0x28520c6c02d1096 0x6341eb865d032a))) (q (q (w 0x1b54311841309d2 0x180c35686950a3a 0xe6c4b686090c1e 0xb4425835b1072) (w 0xa3c056418d9a82 0x2c043d482df008e 0x45424442198a9e 0x864248865d0c46)) (q (w 0x73c0df809b055a 0x13a430183d7032a 0x8c409e81128433 0x864175888105e6) (w 0x1824307830515da 0xd6c41c839b12da 0x44e6a0802d1096 0x35c252883b10d1)))) (q (q (q (w 0xfac62188b30aca 0xf5c16a89af15d2 0x25b4304860f158a 0x212c1ad88390736) (w 0x44c0c68d41005a 0x2dbc06b8484831b 0x3cc19c40d795d2 0xa6433186a30482)) (q (w 0x160c25780d705be 0xf5c0ca80a71886 0x1a540c682ad05d6 0x25b4304860f0d5a) (w 0x212c1ad88390736 0xad40898d41005a 0x3ce2748b0a81af 0xb5c11e8d5316dd))) (q (q (w 0x311434a84af01e6 0x182406b86f5015e 0x20e41cd896d0c1e 0xb44258d4106b6) (w 0x7fc044811481af 0x13443489ef0b12 0xad444280f7023a 0x20e437a83d7032a)) (w 0x35c1778d4106b6 0x44c02d1096 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953518176),(1,135801900884071),(2,87971266134044),(3,4362510361),(4,1053962173263659154),(5,15638241382),(6,1630311),(7,1062975419094163500),(8,128657491853459),(9,128657491853475),(10,8191327260608715497568),(11,9445602264932655300652),(12,4649016391476346986532),(13,1108016365116514430),(15,97926238358055094761816089),(17,869299193364873260),(20,454916893040893968),(21,8560320693276646097048),(22,125356473090113),(23,609135416291452379821941489760),(24,105559626350620),(25,1031448574112604204),(26,468404601373351961),(27,15369789542),(28,7121010719334940901401),(29,1053967672365301863),(30,95668316930076),(31,125908242833573),(37,9445602264931716284460),(41,4827797863492864970439756063481953),(43,83572548509828),(44,7785426819096597569668),(45,14496841860),(46,864790091011719193),(47,589328371235145248495347605548),(50,106115086336028),(51,423386197419933721),(52,79724055724060),(53,31435650392710204841205777),(54,77524495597596),(55,125905088069676),(56,12953575441),(57,112709404557340),(58,71334150421572197374328861),(59,77378373754332715907547288),(60,54406347905148820314898484),(61,2555858464789203186591459415695390),(62,828762948696719486),(63,217710416633932),(64,1513262256791060513),(65,1108009767845380251),(66,122610244370528),(67,19608323982947821435528651774466605060),(68,68915782295990586458243097),(69,88520954478620),(70,4848080273097438978073436978200672),(71,69825498456109),(72,16040050790),(73,9076870068534930620518),(75,3837386676579804274711),(76,129207985283116),(77,11678236816),(79,14496997420),(80,17248010336),(81,12013019161),(82,810717758425063476),(83,106113677393948),(84,240188780625039931406190739486),(85,495230422062003215584436060185),(87,572010482681241625),(89,972885283799605292),(91,1787958192144416793),(92,855785096552431718),(93,1153027619761332350),(94,633894215970242734963747979328),(95,105559961894965),(96,468429892020183076),(98,1153046861885284448),(99,1801489334743490581),(100,99516070797408),(101,9445732870972257861728),(102,14647120164125271072791),(104,42540367076653636699141234609739513959),(105,13154607251),(106,8560226109437798056039),(107,68915782295990586457825305),(108,3837377660033425440792),(109,32039854976023651869237269),(110,2576168112700238533472990693408784),(112,135804653019232),(114,15089562766279528562692),(116,945857636842233884),(119,1071986469457674284),(120,633883637832287988530367168574),(122,1026890540740517943),(124,1153058959332401278),(125,69825498636343),(126,129757741654118),(127,9445602265481471844448),(129,77378632008748644705312820),(130,10671562899),(133,9445795942808189149329),(134,87970661367836),(135,109964317360225),(138,7382818871),(139,869295344537821337),(141,720660612505763868),(144,8449428540408032542774),(145,6789226075723727528062),(147,1031429879932059692),(148,292185285142936731537748754456),(149,9445858986051112845408),(151,7969894260933339037828),(152,9076843043636752203878),(156,9076870068534930358374),(157,869290396399943708),(158,10671579164),(159,1031440325292630162),(160,10403078172),(161,120406926319644),(162,14698111004),(163,2048763558144132202634033806655504),(164,819754096751550516),(165,7046881319),(166,981871590588432413),(167,7084274890716094791709),(168,11602029736067659326799610603258907861601730314244),(169,8449433042359063699500),(171,1405107578398976210922508022773821847672266822),(172,3542067626367602917405),(174,13503584173789469401138),(175,88521089064988),(176,16019927483509051410784274),(177,9445804932963335544934),(178,10738679836),(179,9076870065234516426854),(180,1026925730548662372),(181,1026919677798309933),(182,7121298997546761527392),(184,3837359652233126740013),(185,684616968858689560),(187,12913288357382577635351),(189,14462814865622366085170),(191,140750441848985),(192,137453584539692),(193,1044961021121699993),(194,9076770962402073321622),(196,10403119255),(197,77378373754332715907678382),(199,468430990457823240),(200,40134322102292),(201,8191178615430451503132),(203,119990389093255471486795829),(206,77379812613877961975447648),(207,1026920779122245729),(209,3837355148633499344924),(213,38386715529007054052532269),(215,125908242833554),(218,391843407506751513),(219,69826908110910),(220,29015916919841163728584720),(221,1157550455271456832),(222,88521357598748),(223,106113677910044),(224,88521357131804),(225,1153027620231119001),(226,95668317397088),(227,106113677910112),(228,88520954880028),(229,106113677860892),(230,8560320698775344799788),(231,106113677795356),(232,88520417607708),(233,31435871735624143573663766),(234,140750441873561),(235,9445795942807652130918),(236,106113677860960),(237,106113677795424),(238,633896635150191683506942230624),(239,436898645435326489),(240,95668720124007),(241,106114281848976),(242,1153052361860161638),(243,436897547534540832),(244,463918594066391065),(245,15638012006),(247,495452590436966473),(248,10738565148),(249,28110772063615235758661640),(250,9224480026828995739751),(251,100617461989529),(252,129207985668198),(253,864791196093284397),(254,490951190168395849),(256,3247018786085058797576),(257,4077217462634462809129136312533020),(259,127558718603469),(260,1044961021792952406),(262,77379886513466240012124232),(264,1153034216226889824),(266,5192886176331208839412424760885300),(267,2854811201347651261051148566279802251658207284),(269,27203635085147181099941906),(270,869295343664889900),(271,864791196161212460),(272,125905155678252),(274,99516876365868),(275,77379960345474135762534575),(276,125905155432492),(278,98967120666669),(279,8560289163680670335072),(280,9224241329451071307804),(281,589330189420595642534363709536),(282,137451906982042),(284,9261337509270549151846),(289,72240844862849859338371124),(291,75566571647563093324882023),(292,75566645439072129009442860),(293,96218475946086),(294,100616522457190),(295,100617059360870),(296,125907236061286),(297,128108474212454),(298,69827176546398),(299,8560208090637752320102),(300,8412530518969809641536),(301,28413003779748564375486486),(302,105561639886912),(303,55617339782617703566205001),(304,13422501913),(306,57181383393325),(310,4685936918815998361673),(311,6778749005),(312,53330676391965),(313,455617247499204223765121064998),(314,11745452076),(315,120409275383836),(316,11476951084),(317,9224444023324233981996),(318,15771983916),(320,14698094688),(321,2056318),(322,16577388646),(323,14094114912),(324,125905088233574),(325,4501473968481571749913),(326,69826371133527),(328,135255098613943),(329,14161453100),(330,4685972949262955946028),(331,106115623952480),(332,21103969179243074555250347984275513389),(333,19608263130766042024916703137822720028),(334,16577388670),(335,130303604662316),(336,16846250110),(337,792727003912568876),(338,1062946280492531756),(339,1062946280492335148),(340,1126004372393943068),(341,1062946280089681964),(345,68914749120716812730073116),(347,130307497607212),(348,783713206043770908),(349,16846119038),(351,16576921702),(352,17248559230),(353,12819292286),(354,9445858987704877244542),(355,125357748953229),(356,16040943742),(357,4787213228781419137385297472749596),(358,9224403476630446973030),(359,16040452222),(360,106115691372670),(364,12953575550),(368,105015642677374),(369,633896635150124120165475024940),(370,97868279955500),(371,869295344135118892),(372,11879702572),(374,106115691307134),(375,12953460780),(376,3579073703406194540548),(378,1004359347591594057),(387,106115691176062),(388,9482653374113995128860),(391,97867206213660),(395,12819226750),(398,55528894177299),(399,131407411134566),(401,119687567288489461315674144),(402,141300197212256),(408,128108407095399),(409,4353900032388126728239),(410,140750441865369),(411,60480052568134),(412,34088551759894),(414,122606217838688),(415,1153052361390276734),(416,9445859000902036734078),(417,9445859000900962992254),(419,9445859000902036996222),(420,122610177269857),(421,9224444015624162623584),(422,10201522200),(423,131402243899518),(426,218256615178269),(427,8634058123377103904813),(428,112710679625756),(437,1076429586952806473),(439,9445859000898815385726),(440,12752076954),(443,9445804951657180807212),(444,1125997774316601372),(445,16040050743),(450,40134724845593),(452,9445804926914612150369),(453,9224480023530460659815),(454,14698151964),(456,7084279392665111887900),(458,3210062261836507676680),(459,104465014448156),(460,1153058959533727870),(461,8412571081055014780983),(463,31435871731112847029248008),(464,9076870068534930636902),(465,1130528864486801508),(467,16845578336),(468,106115691053182),(469,8449437547607220232288),(470,8412530537111482630172),(471,9445759874425529565212),(472,819738702447960088),(473,7121298995898702045280),(475,71637046139419138295054432),(478,1067472970534256684),(480,1130515670078832712),(485,7121298996997542584416),(486,10738622492),(494,108312768168068),(495,99517547397164),(496,729667262072520776),(497,1130533813900345525),(502,9224480028478732746854),(503,7121298997546895679614),(504,105565196566553),(506,1062946280828076076),(507,9445859000900962467942),(509,9445859000898814984294),(511,1026932878649892996),(512,9445858996500970266750),(514,179226167279687),(515,9445602264931380232220),(516,43985364631577),(517,1638599),(518,633897239908249382807682809952),(525,98531291680770756681695240),(527,15906676780),(529,4538362960727824130103),(532,1153040265621274720),(534,463910897484857369),(544,4648863263041232551952),(545,16624427273292065200537604),(547,222658218901580),(549,1153052360249057324),(557,131407277252710),(566,53330676260889),(569,1153052362061488304),(573,7248552027),(576,3800475185030400983044),(577,26575994909),(579,6778552373),(580,16040452198),(582,29016618026729151119212568),(583,125907571605606),(590,217706389553168),(591,14027432032),(592,589330793883518957353056976998),(594,14027399264),(596,14026940512),(599,217710416576588),(601,1153043561136201824),(613,140750978547808),(615,98966247776308),(622,4685909894469454659609),(630,14564270176),(631,14563876960),(633,119310501748832),(634,119310434631777),(638,3837319124235667644433),(639,2576168112700681295879651661135916),(640,4021858630813608386630),(645,8744783627115512111282),(647,3579078226250094084125),(650,224307486343244),(655,35666890761363059643064389),(662,2576158190137608340830831648047108),(664,12913288357382577635358),(670,122610177523809),(671,31435318265738588806365201),(683,122610110439520),(684,122609573568608),(685,119311038685280),(687,1153043564894748768),(688,999917878492004448),(689,1153043564894355552),(690,1153043564357484640),(691,3911160153072286081028),(692,1153040265822601312),(696,3800452665933491224649),(703,13422633063),(705,216061149134924),(707,69825766809653),(708,905329638778912864),(714,3247018787734594723859),(722,35737819324445),(723,1071984266945257574),(725,61026586763311),(739,8043591157539383902252),(740,129757741351014),(743,105563317854232),(744,220459195646028),(747,463922444504809545),(756,125906228920364),(758,69217681637475212269338648),(762,436897546729070621),(766,8449514118697630974054),(771,58830852235309),(778,15906725932),(782,15906480172),(784,56629010030614),(790,15771418668),(793,125907571097644),(796,213862125879372),(805,105010273116213),(806,3911142140323983622172),(807,15369412771),(810,4021867644610805334060),(817,3911115109377417396240),(849,1765480877145907216),(851,1062977070777794662),(857,14161297540),(858,1062977070777532518),(871,572014334193442863),(872,15369576544),(873,6778429469),(877,1044961022128455724),(885,3246847647099994120200),(890,17248559200),(894,216056316706820),(895,218255339962372),(897,200663959322640),(898,549494686386561077),(901,4648867771588662247440),(902,3252489),(905,3285261),(906,8670771446647633502252),(907,3911101602428839280644),(915,3252501),(917,4538389963632011264004),(919,3252503),(921,2029317504987400634372),(922,828762947690102886),(924,74356059205296692592320662),(925,29140078272537),(935,2361403943108284235792),(938,105565331562648),(940,31435871735624143372337174),(941,1044961020786016300),(942,3252549),(945,3252551),(947,32040260867454665727688722),(950,4685927911613991731216),(957,74357498213472275128426598),(958,1058473469204021350),(959,15705260236),(968,8523710556),(979,89070240825430),(980,468399102674280465),(981,810737003167514676),(982,8707894635969509474406),(983,574464024742419781414476505113),(984,1108014716520284262),(986,864780198695960640),(996,6510190637),(1000,729666712316706840),(1007,572010482547138585),(1009,53330676473901),(1013,819744202422255670),(1024,15369412652),(1025,137451235827756),(1027,3726688208735562776580),(1028,10872832132),(1029,129205368447020),(1031,11879563308),(1032,38387896309796549945917471),(1033,131403116462125),(1036,945868633502203948),(1038,69823350874141),(1039,100059853537308),(1041,1031434827733975136),(1046,8043591160838724091948),(1048,436900847076179985),(1049,1769541),(1051,342309308895436829),(1055,12282405017),(1057,106114751643692),(1058,981896881704689708),(1064,7248191533),(1065,1466500),(1066,1153040262601252960),(1067,120407396147332),(1070,1605811),(1071,55617303037778584379998344),(1072,1031425481885761580),(1073,7248551965),(1079,1153027620230922284),(1082,129757741859017),(1084,12953575568),(1085,125907840032812),(1086,1125997774183284880),(1088,12953460894),(1089,137451705491500),(1091,131403519107230),(1095,869294787197820956),(1098,1058471818325942316),(1100,125908578615497),(1101,10201342041),(1103,13422567513),(1104,12148039724),(1105,463926292795433015),(1108,106115691372688),(1110,99517748781100),(1113,3911115109376611991556),(1117,125906229542956),(1119,53330676531229),(1122,6778429490),(1123,1031414485225668652),(1128,3557179437),(1129,257522056869060610790890029060),(1130,436900846807285789),(1131,15369576601),(1133,617041529609068566),(1134,9224480020230516654212),(1136,1769619),(1137,13423018073),(1138,972891879459520607),(1144,12349513875),(1145,69825834000439),(1146,3542139695506580029456),(1148,572009935274352668),(1149,108314177724548),(1150,12147793964),(1151,8412440461270913384512),(1152,97866870866067),(1153,1153027619828211756),(1157,56631627382820),(1159,125909249630372),(1160,106114550341785),(1161,1794264),(1162,1062975421308510252),(1166,137451705639066),(1168,4685950431812427178013),(1170,9445602261634254635052),(1171,30240126828564),(1172,9445804952206936621100),(1173,16577446042),(1174,3911115112128210075664),(1178,815249949919035436),(1181,108312969625746),(1182,116010624786476),(1183,1107991623554752662),(1184,128657491828933),(1186,1859800),(1189,13154820140),(1190,815235654992003116),(1191,13154590816),(1196,1062977070777671843),(1199,982954919890293444735353896964),(1201,753715),(1204,38085074460002242498494494),(1206,1040492),(1209,302093036734698111710867800108),(1215,129208187396292),(1234,486445941139406884),(1241,486444289992597540),(1243,436889299586359321),(1244,9076626847213795401767),(1245,35738288889881),(1248,35738288906269),(1252,4362444832),(1254,1153051260939010159),(1256,463926292795432998),(1266,3837359664878852816913),(1271,1482916),(1273,8188076061),(1275,1031424932129742981),(1278,178677753790540),(1279,436900846807425041),(1281,3911115109379162546180),(1282,69826907979838),(1283,4353868500592994476102),(1287,6174449684),(1288,1044961022195687605),(1289,1040476),(1292,6174449709),(1293,6174449700),(1295,3691421741),(1296,7969822202790015131801),(1302,11073413173),(1303,6778445877),(1309,57177154953221),(1310,56629010030645),(1313,9445705857618749947999),(1315,26576117836),(1317,1044961022799724708),(1320,1126006021392851088),(1321,7248191524),(1322,9076843043634604195911),(1323,115459795206290),(1325,77378373718302819108520088),(1338,118754168840245),(1344,486445941139071012),(1348,4095668131704727093292),(1349,7121298997547969658976),(1353,55528894210073),(1357,30240126738437),(1359,59380540940333),(1361,1126004372393885847),(1366,15906521293),(1371,75566940555442764048277682),(1372,109961364119641),(1375,2211045121522121640995979331682348),(1378,106114550341728),(1380,8523595838),(1381,105009870544921),(1384,572012682375569433),(1385,74355690216362675144237088),(1388,2056408),(1391,436884899929210900),(1395,55617339782617703767531593),(1396,468404601037889571),(1398,8523620381),(1399,4362584109),(1402,4095654622002202001424),(1403,1053962173263904832),(1404,1053962173263806516),(1405,468429889134075909),(1414,1053962173263822902),(1418,1126006021661474960),(1420,3557138452),(1423,4989943235028163053393220659781640),(1424,32039854976034646985424905),(1426,6161744005855139651685),(1430,1787958192144424978),(1438,105565264314520),(1439,12953510069),(1443,57177826181125),(1446,106115154485412),(1447,59380608049187),(1451,1153027620230922289),(1455,35737148039193),(1457,69823350890549),(1459,4649079464410648657936),(1460,468429889805164549),(1462,7121298997547969486944),(1468,3837319124235667931161),(1470,1157550457016320096),(1471,4362280977),(1478,8523358255),(1479,53330676391961),(1486,434211),(1493,1126035161941164215),(1498,57181383442477),(1502,572024229194113079),(1512,396334361341009925),(1513,1769651),(1523,69825498456095),(1526,115462211403929),(1527,3837319128084159954969),(1544,972877585942872118),(1545,6913040429),(1546,436900846807261209),(1549,15369699529),(1552,486445941139087396),(1554,609123930057148853117605052562),(1557,29139474292761),(1558,13503584176538450198564),(1560,32040113316027771239383056),(1561,1053962173263970376),(1562,6510092305),(1569,745501),(1570,794715),(1571,974901),(1575,2056421),(1578,3247018808627530489881),(1581,3800421132487614578713),(1584,534852968530387177594783252633),(1587,876589),(1597,468429891147571236),(1598,3557007379),(1603,7969822202239789449352),(1604,3579064711051554848799),(1605,53329871011869),(1608,6778429485),(1609,50581091885081),(1610,53329870954521),(1612,1941631),(1613,55529028624429),(1614,876645),(1618,35667149065308140994945062),(1631,2023640),(1636,436897547735506969),(1651,128658230165701),(1652,463918595274367001),(1666,125909316739225),(1673,56628540252182),(1678,6778789965),(1686,15302459497),(1691,396332711805108241),(1692,436897544044462097),(1693,572024230804963375),(1696,1507509),(1697,4685936913317500477490),(1698,128657491853398),(1705,531454995149824019),(1713,69823350890541),(1724,26642653213),(1731,1053967671761666148),(1733,1053962173263577112),(1745,7181475932),(1746,314473646569893875051563532364),(1748,40135395934233),(1766,463910897015111705),(1773,4353827965996116385811),(1782,4362313745),(1789,8187912221),(1797,15369699461),(1800,4353850486194484994118),(1823,35737819275309),(1829,32039855021072293331976208),(1830,445690453997712922066603458576),(1833,9224480051020600803506),(1834,864791196161425560),(1846,30240126771225),(1847,1126035162478043340),(1850,396351403905458184),(1852,9076667383459068944550),(1853,463924643527991334),(1858,6980149293),(1859,827437),(1882,1482789),(1891,128657491951820),(1893,1474679),(1895,9445602261634255102097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471332 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c04480f50071 0x212c6a0835b1072 0xb412c4089805a 0x3ce044816901af) (w 0xb442582d90111 0xf0c1e280ca81eb 0xdf436c851d01e6 0x1a5407a86ad0112)) (q (w 0x212c6a0835b1072 0x290c12d4089805a 0x138c07b833909da 0x1bd42528589110a) (w 0xd6c41c814b1a5a 0x212c6a080890baa 0x35041ad819f005a 0xe6c044c02d1096))) (q (q (w 0x212c6a0835b1072 0x2260448169005a 0x1f74065c2c102fd 0x3ce016884b0112) (w 0xb0419f833d02d9 0x406b80f281eb 0x212c04487dd06c2 0x22047674001805a)) (q (w 0x22604282c4805b 0xd0206bc2d90685 0xa7c1b840f385b2 0x51408d800510f2) (w 0x46e18883788227 0x12a0a5c0851b0d 0x1cc002836d027a 0x29c35f86bd1b0e)))) (q (q (q (w 0xc2c143807682d3 0xf5c42182a90d12 0x40b4810d10f2 0xaca0b4c84b014e) (w 0x5fe0b281f10282 0x13bc5e98ad906f2 0x63600387dd0116 0x5a6000882502d2)) (q (w 0x5a2086c10d10f1 0x4412818d0376 0xf54183884282d3 0x24ec151418d87b6) (w 0xdc4189815f10ba 0xa0c441827505ca 0x210c13c8396833f 0x43442583d702fe))) (q (q (w 0x57c2e341bb9096 0x21e413a8371028a 0x73c0df809b0002 0x78a0ddc84b0376) (w 0x60415382cb00d2 0x361c35e827d0c2a 0x212c1ac838d05de 0x5140af882c8303)) (q (w 0x6fc04d827506e2 0x6041e383cf039e 0x6060dd884b0002 0x5fa0ddc2c31015) (w 0x67a0bfc2830236 0x6f404d831705d2 0x1c3ee817f0392 0x5fe0c08001104a))))) (q (q (q (q (w 0x1ab414682950d8d 0x5a40bf88850303 0x5fe1d4834082d3 0x5a40b5c00102d5) (w 0xc940ce41bd9072 0x209450f8838833b 0x2d8c42541e38002 0x361a10cc001104a)) (q (w 0x158c214808501f2 0x22c2778ad916fa 0x209442580070fba 0x8d207cc1bd0002) (w 0xc941688283080e 0x6407cc1bd01f2 0x5a400088250416 0x96e19a81bc84b3))) (q (q (w 0x96612c884b0582 0x144c05b8c6700fd 0x82c12c87dd1432 0x3e4000882502d2) (w 0x3b411b81d2816f 0xc2c161807d06a2 0x239410140f9853a 0x68c69685d5094a)) (q (w 0x1c3ee808b09de 0x20940b48c471096 0x74e05b81bd0002 0x9aa101c6f504b5) (w 0x21a4026839316ae 0x80c3ee84cb018a 0x6f40e980a70dea 0x5a400088250416)))) (q (q (q (w 0x5a4047884a818b 0x2e20e9c0c5016e 0xc8451d8ae7046e 0x182445988850726) (w 0xbec17e8c450c1e 0x21a469688d112da 0x74c0de835f0416 0x44128169018a)) (q (w 0x22a41e840b9816e 0x4cc08480551102 0xd7c05c84f1025a 0x1560e981bd0396) (w 0x31402a87df0fb9 0x2dc0b48001104a 0x20942d2883880ab 0x2de42580550002))) (q (q (w 0x4412809100bd 0x7f42018abe80bf 0x310c02f888509be 0x21a46968d790906) (w 0x2e6000882500aa 0xcf4042894118c1 0xe641a182cf0592 0x13cc14e82830586)) (q (w 0x1f7402f800d094a 0x44128b7d000e 0x55450d405f8172 0x2e616e83bf1632) (w 0x212c05b805f0416 0x17e02a8001104a 0x10a425483a302fd 0xeda05bc3250ad2)))))) (q (q (q (q (q (w 0xcc432c865f01c2 0xdec17780b7057e 0xc941da88ff09de 0x1f74468883900be) (w 0x209417c80551cda 0x157a05bc8390002 0x197430a861d0296 0x287c062c32505de)) (q (w 0x2dc276837b094a 0x17c00088251072 0x4b61af8b6c816f 0x21a40c8819510dd) (w 0x154000882501be 0xb24562820c8267 0xbc0628085059e 0x4cc20784ed094a))) (q (q (w 0xa74177812d0fba 0x17c05b82d1064a 0x5b4084893e805f 0x1cec3ee40c586be) (w 0xb4401780c5025b 0x209402f80b7053a 0xb12017c0550002 0xdf40db405f8506)) (q (w 0x284c6218a8910de 0x39b43ee86f511fe 0x209402a8c470d8a 0x20e410c83b50d5a) (w 0x2de0f18001005e 0xbc40e884b043a 0x52e000882500aa 0x1f7437a83930265)))) (q (q (q (w 0x207442580b70296 0x44128055005e 0x28841c9816c8267 0x2dc1af88ff09de) (w 0x154017881d1096 0x4b405bc001104a 0x15400088250266 0x12bc5968354825b)) (q (w 0x15440e884a8267 0x52e0178001104a 0x25b4649851109fd 0x1ab4623855f0a3a) (w 0x13b4252814b0dea 0x15401780b70fba 0x1cec0968001104a 0x209402a80b70fba))) (q (q (w 0x124c06d402f8002 0x2e7450785510d5e 0x21a427289f3188a 0xbc02a81ad0a2e) (w 0x24b205bc001104a 0x1b1c2a886af08c6 0x218c26d8c35188a 0x2214096c1ad0a2e)) (q (w 0xbc42580b7081e 0x66c29840b780aa 0xf5c0ca81e68297 0xbbc35780db05b2) (w 0x31143638a0f173a 0x145c43484e51432 0x209402a82c1005e 0x95a0aac0b70002))))) (q (q (q (q (w 0xb040f5816308e6 0xa0c495834082c7 0x58c51e837d0712 0xbc1bd816b05de) (w 0x2dc00088250582 0xb04481415582aa 0x55441c835f02d3 0x209402a8c950fba)) (q (w 0x286405b802f0002 0xbc28b8001104a 0x1540178aed00aa 0xbc404386ca8003) (w 0x1abc07184930632 0x1b1c50785510cda 0x311c2728c4518fa 0xdba017c1ad0a2e))) (q (q (w 0x7c202ac283062e 0x21e18782e50572 0xa0c08d81410f55 0x556141811a816f) (w 0xeba0b5c2830731 0xb8a0bfc08b0142 0x7040e881918a16 0x26cc42041bd8ab6)) (q (w 0x24a430e8af683a7 0x26c04282cf06ee 0x13b40e081d10abe 0x78e05084cb094a) (w 0xcf407080550135 0x2842b485630952 0x100c15f83f681c3 0xfc42b284910812)))) (q (q (q (w 0xa0c05080e103ba 0x2f40cf809a8407 0xb5410181c103a2 0x21040e986031b52) (w 0x418a821303c6 0x2f6050817f0f9e 0x7040e889350321 0xa4c4508b3d0ab6)) (q (w 0x205c04f81e3075a 0x2f60bf80a1017a 0x176c109800701b1 0x142c1a7892881b3) (w 0x156c0e081d1126a 0xa4c4508b3d09da 0x646050809f075a 0x5940f8806d016d))) (q (q (w 0x26a05bc00101b2 0x7040e8819f85ca 0x3643e580a3016e 0x5fc05e81910002) (w 0x205a05bc0011d0e 0x1f3a05ec4ef14ea 0x84c05f80bd1856 0x32400040bd902e)) (q (w 0x5fe00080b7017a 0x24a40c8c61d0efd 0x59c1a283408383 0x24f42eb83290122) (w 0x2b6425f8945095a 0x74e420829d0606 0x65420484cd0239 0x14742af85630922))))))) (q (q (q (q (q (q (w 0x210402684e303a6 0x77430a819083a7 0x64619e8085101e 0xaec15082e10381) (w 0x1dfa0e0c34b067e 0x70415d82a1093e 0x74c0c8836b0696 0x211c10f88410816)) (q (w 0x405e817f0f9e 0x112c3bf40bd816e 0x34219419186ee 0x64416480911282) (w 0x61c042814f016a 0x13b425284cb0abe 0x5fc2ed8265017a 0x1d9a05ac001016e))) (q (q (w 0x181c1008591169e 0x2f4026820f0c1a 0x138c05a85111082 0x5fc3e780b7108e) (w 0x11f205ec0010bb6 0xb243bf89410c3a 0x53c04280b10322 0x2c626584a5030e)) (q (w 0x2ed405884ed0abd 0x6542ca8bd1100e 0x144405e84a50996 0x211c05a84e30a32) (w 0x2dc0bf87cf0bb6 0xafa058c0a10002 0xdfc1a08b67022a 0xefc1dc819906fa)))) (q (q (q (w 0x84457c40b59bda 0xafc095862d00aa 0xe041dd40bd8506 0x4545b3812b8332) (w 0xa0c05a82db017a 0x37b4742837b145e 0x205205ac5db193a 0x714070414f8da6)) (q (w 0x2d40a7829d00aa 0x2dc050800109de 0x146413740b58162 0x406480b481c3) (w 0x198c1bf89ba816b 0x28bc6218c9d0f96 0x32609580e11bda 0xd443118b250121))) (q (q (w 0xa74161830b02d6 0x3240508ecb029e 0x342064c5db06d2 0x5ac14980911106) (w 0x34614e82830586 0x3240bfce85043d 0xc0c06841918bb6 0x405b80c90322)) (q (w 0x176c74280b1016a 0x36a058c0a10002 0xc3c0cf40b59886 0x3261778a5a816f) (w 0x7ca068c28301ad 0x35e07b839509c2 0x316168829d0189 0xcf404284b70299))))) (q (q (q (q (w 0xc141a1868b06ea 0x362a0a6c3250506 0x112c1bb8565010a 0x21457c41918952) (w 0x12a422583770aca 0xea40ed8a2f06f6 0x8520cfc325060e 0x28bc0e0c32506f6)) (q (w 0x405885db033e 0xc9442a83a8833f 0xd840c641d383b2 0xea20c6c32503b2) (w 0xc941eb83070322 0x18746c5419185de 0xcfc20680850c2a 0xbbc0c88ac505da))) (q (q (w 0x67c0c6832506f6 0xc7c1a0418d8162 0x74a0c8c2bf0542 0xb64058419f89de) (w 0x3d41b0821483a7 0x2c41928c9b06f6 0x20edc0010bb6 0x2ab40ee41e39826)) (q (w 0xfb46c5868115b2 0x2140f182bf0322 0xc9419f833d1102 0x74c0ed837b0162) (w 0xcf4025418d831a 0x158c0ec83250097 0xb640ec832509de 0x29c1eb41db8162)))) (q (q (q (w 0xc94168886e83bb 0x11dc49441f38162 0x155c2ac84bd1b16 0xcfc34082bb0542) (w 0x71c56282cf0802 0x76c3e682d103e6 0x71e0c680b1064a 0x45c0f0830d0e71)) (q (w 0x67c05841098212 0xcf43248014822f 0xd841d9816d01ea 0x3244062881509de) (w 0x71c0c68001022e 0x304c04840158162 0x220419e80f5867e 0x93a08bc32507b2))) (q (q (w 0x39e408b8ac51826 0xb4464887cb06b6 0x400a87cd053a 0x560e3818d0162) (w 0x77410980df124d 0x37c04f81c081bf 0x210c1eb85570bb6 0x2c3206fc325067a)) (q (w 0xb3c49483770c3a 0xf5c562855901be 0xc9419e80851086 0xafc141834281bf) (w 0xcfc1678016822f 0x2c419281d301be 0xb4410a40178002 0xb4402540df864a)))))) (q (q (q (q (q (w 0x2a4c0ee404b864a 0xc94168833d1086 0x40588015002e 0x5b416780de82db) (w 0x42ed804b158a 0xc9400a80170176 0xc9400b805f0162 0x219200bc0150162)) (q (w 0x59c11b8385036a 0x58c1a0840b0cfe 0xdec54f8a81057e 0x83c2ed860d064a) (w 0x8dc1c2404b85b2 0x102c417867f02ce 0xafc04881630682 0xcf4440804b153e))) (q (q (w 0xb64107860d064a 0x45a025c0010162 0x12c07a405f953e 0x2c4000832505b2) (w 0xd6c61082148097 0x102c0b3824f1516 0x2441f681eb0cfe 0xcf44408a9f033a)) (q (w 0x83c2ed860d064a 0xa7400080b105b2 0x17c00a80170096 0x1834058832505b2) (w 0x2da00ac001002e 0x8f413340178392 0x154442384171862 0x2fb426b884111aa)))) (q (q (q (w 0x163c30583e50166 0x368c14989ef0b1a 0x145c13286d3102e 0xafc345404b8bb6) (w 0x257a02fc56b0ada 0x198c2578263055e 0x211c1f4851f0e66 0xf940cd8bed1082)) (q (w 0x16342c7804b0c16 0x41404d809d00be 0x368c4a68eb50186 0xa0c182829307be) (w 0x1a54369881704ca 0x42ed85171056 0x1b4c40b404b802a 0x1f3c025883f0163))) (q (q (w 0x12e00a80010062 0x217c02880290fd5 0x27403480050282 0x3a140aa830f016e) (w 0xa440a40058bb6 0x14617b8c35118a 0x2314095837f1c99 0x38461a8c4312c6)) (q (w 0x145c0a788bf1b46 0x3a1400b80048167 0x1602880b30bb6 0x2cc00280d90f95) (w 0x145c072400586c6 0xbf44b180270a2a 0x23141908c7b188a 0x84c52986050c16))))) (q (q (q (q (w 0x51457c40278bb6 0x5c0dd837506b2 0x14618582c30506 0xb6c3318175028d) (w 0x368c1df8c351a3a 0x145c0d688bf1886 0x9c74380510167 0x1f2a028c0150002)) (q (w 0x40028051004e 0x1e9a002c04b002a 0x23741f082bf1146 0x23f418282830fd6) (w 0x1c4c39440279142 0x8422e80e700c2 0x215c56f815b108a 0x22fc1be891d026a))) (q (q (w 0x145c0d6809b013a 0x9c06180e9020a 0xa4c19388a105ca 0x418a801511fa) (w 0xffa010c3050506 0xc9c456812506b2 0x27c27882930986 0x24d4092832c804f)) (q (w 0x13c4163802703e2 0x2284149809f0986 0x47438020804f 0x5fa010c0050096) (w 0x1400080210bb6 0xb0c0a0891c8043 0xcac11288090506 0x176c74280b31142)))) (q (q (q (w 0x400280210606 0xee2002c04b002a 0x242010c2631372 0x6ec34588830076) (w 0xd9c14e801b0586 0xa0c1828293064e 0x205c1328c150a3a 0x145c64a85db09d2)) (q (w 0x1408880150062 0x27f400f401b8002 0x16442c685130ade 0xee274847b134a) (w 0x205405b809d0051 0xa60038e870146 0xa0c03e82c31545 0xda401480a30222))) (q (q (w 0x3b456940298222 0x1341c2811d046e 0xcac0ff84e90366 0x3224331404b8146) (w 0x2dfc62282db125a 0x181430583bf0776 0x13a40d985db0076 0xcac14e81ff0096)) (q (w 0x408880291caa 0x1400d80150146 0xa423680148053 0xe12002c0050036) (w 0x21a00dc04d163e 0xc7c0774017802e 0xee15f83fa8053 0x2052025c6c10e09)))))))) (q (q (q (q (q (q (q (w 0x43a028c7cd000e 0x42404d406187ca 0xb4414e891107de 0x21e167807d86be) (w 0x70c183802d0751 0xd0c0c3813a805b 0xa0c16c805507ae 0x61c44340558582)) (q (w 0x3cc1a183d507a6 0x204a04ec28305b2 0xdcc1c4823104fe 0xf5c33e892b039e) (w 0xb0416c828300aa 0xf6c0e783a88167 0xaec29e40df87a6 0x39e14180f281cb))) (q (q (w 0x3a615f82c10122 0xf5a077c1e3000a 0x3ce16082ef05b2 0x19f407340f58396) (w 0x3bc07a800481cf 0x19f40e780b6820b 0xb64160805500ee 0x1004072833e80ab)) (q (w 0x1de03e8087012a 0x62c1a0867d05c9 0xa0c16082ef06f6 0x4140a7807d85b2) (w 0x4077800506be 0x1a40e781f0810f 0x1b4c04ac30b016e 0x1404387cb06ca)))) (q (q (q (w 0x37a043c00101de 0x322c06fc2c105de 0x5a43e540e58426 0x54000808701ca) (w 0x152043c0ef000a 0xb3c0b582ef0222 0x3cc0df81cf0136 0x57c1b840558582)) (q (w 0x3bc02a800481cb 0x325400a4055810e 0x2052079c08700aa 0xa0c1608039058a) (w 0x133c02a8c150a3a 0x54043811101e6 0xb202ac0ef000a 0x188c1d8402d8582))) (q (q (w 0xb0401d80bb0712 0x32c16c8283123a 0x21e0028055002a 0x5400280ef0071) (w 0x2cfc40f40bb810e 0x1402a83b50176 0x10442878a028177 0x3042c78835066e)) (q (w 0x17c19f81ff0c46 0xb6418289ef0076 0xa4c59f82c10506 0x145c6d18bd10072) (w 0x33240d388d50a3a 0x21c05d84e90bb6 0x5400280ef00aa 0x4f444040058002))))) (q (q (q (q (w 0x14b200ac3d706ea 0x1a3c17c80351536 0x18344b680048077 0x125c05640558002) (w 0x132a024c1b10092 0x281202fc6f5014e 0xdc2043c69b0d46 0x12056c09b04ea)) (q (w 0x161c00040bb9426 0x9d416940c1800a 0xf424480ef874a 0x3ce02a80010da6) (w 0x9d458a83e3044d 0xf5c01182970ab6 0xc1402a86f505de 0xdf41e180f0820b))) (q (q (w 0x2494002868f020a 0x3c602a82ef0dea 0x3ba082c055013d 0xe42077c489049e) (w 0x4260f8816500da 0x7c40a0806d1011 0x5041ee411782ca 0x7c4262816500da)) (q (w 0x36a092cad90236 0x1bd41ed412b85f6 0xbbc053831506ca 0x4d600086d300aa) (w 0xbbc1c986f503b9 0x4369813500aa 0xbbc37a8924826b 0x4f602a813b86ca)))) (q (q (q (w 0x3c409e4147820a 0x206410b40f1828e 0x9d440183310d02 0xe4c011886f01de) (w 0x1bd402a82ef1036 0x3c459f80010bb6 0x2b6440140ef826a 0x15409e83930046)) (q (w 0x13b404f80ef09da 0x21ba077c05501de 0x3bc0ec800501fe 0x21ba077c6f500aa) (w 0x13bc09240f190f2 0x456880b0824b 0x2045e84135800a 0x198c49089c0827b))) (q (q (w 0x37b46218001000a 0x25b40708605171a 0x1400081050162 0x14a42eb40b181de) (w 0xfa43b383e70e2e 0x27441cf86250476 0x176c002856d03de 0x234a082c04d0002)) (q (w 0xf940ff841b027a 0x1d843ba894b167a 0x38464e8c430b06 0x804082813500aa) (w 0x211c2768841009a 0x173c00085db09ae 0x1407780b109de 0x14568800081c3)))))) (q (q (q (q (q (w 0x2c427785cf01c2 0x6f2058c00501de 0x1d541d683090606 0x15404f84ed0526) (w 0x121a04fc0ef0162 0x404f88171066 0x3cc08440e181de 0x2c402a83690e6a)) (q (w 0xb54423831d020a 0x21041c282371b52 0x142e780e109da 0x3bc04f88170426) (w 0x1bac01d40f38002 0x36a4079881f01ee 0x13b44238841009a 0x84c18e80e109ae))) (q (q (w 0x176c2e7809f102e 0x3bc05880050002 0x84c48580be8077 0x131401383e5102e) (w 0x154000803b09de 0x206a01dc0b101de 0x11f41f2894117de 0x23d43bf8073093e)) (q (w 0x1441be83871016 0x13dc27c8bbd1592 0x2dfc301860b0c9a 0x25b45c68a13193a) (w 0x173c2ed86ad00aa 0x36426780ef000a 0xee00080b10076 0x1ce43e81411011)))) (q (q (q (w 0x49201dc09f0075 0x154058803b0116 0x27e31189288077 0x141da80fb103d) (w 0x9c41040b18076 0xed440f80c100aa 0x4341e840278162 0x3660a28d8a8183)) (q (w 0x9e05880270fb1 0x2c61ac80d902c9 0x1a0435f88191b15 0x210c04d880304ea) (w 0x202c05881bf039e 0xb9a058c0550726 0x2c401380550396 0x3941534027804e))) (q (q (w 0x210c43c809b04ea 0x2022058c1bf039e 0x1b40a083651142 0x3060f881650182) (w 0x5040a2824b0011 0x122413a837105a6 0x26c43c861d0c2a 0x3040df81cf0162)) (q (w 0x9c088805505de 0x368c30581508013 0xec35680550f22 0x47a060c001000a) (w 0x15140434025804a 0x21e01d80050362 0x31e06680c70231 0x25c485801d0239))))) (q (q (q (q (w 0x3ec2748405003e 0x42e680050076 0x10c012890a803b 0xc0437f801d07d2) (w 0x21c063867505fe 0x12bc2c1875d0ec6 0x1ab4274868f0ba2 0x42b6800501f6)) (q (w 0x7601d85130a1a 0x2ea00fcc9d0001 0x9c004801f003a 0x65c257400980ca) (w 0x1ab400086050096 0xec289850d000a 0xec2918820803b 0x1ab46d28025800a))) (q (q (w 0x144c28680050d1e 0x10e0008c9d0076 0x95469d883115e9 0x10c6d18811004a) (w 0x401d86ad09d2 0x2a2021c0050d1e 0x1540208b691cea 0x401d85db09d2)) (q (w 0x1b413c87aa8083 0x30c30182ab054a 0x7fc10288b30b16 0x15b42ed80551216) (w 0xec289850d0002 0x198c4ff80488097 0x12c501804d1cea 0x281469d804100c6)))) (q (q (q (w 0x7c31c870f004a 0xbbc356850d0a26 0x1434783b50086 0x2cfc013803b09d2) (w 0x308200fc0bb00aa 0x42ed8213003a 0x2da41588afa803b 0x30430580dd0cc6)) (q (w 0x1b0c6d1881100d6 0x7c109831d003a 0x2419783b50bb6 0xec274868f0002) (w 0x2600286ad004e 0x2600480310075 0x2e3461a8be70ed9 0x2400280010076))) (q (q (w 0xec28b80ba8003 0x162c280018002 0x1282004c2d90299 0x102c12182eb0c06) (w 0x29c07f83d912da 0x3a405286f500be 0x205401b800b040e 0x7608883650002)) (q (w 0x107c177808d0cb1 0x436886f50016 0x284c06b8820803f 0x2bb4368881b009a) (w 0x74000881501d2 0x94c10484c2803b 0x2012c00107e6 0x8dc3be40278bd2))))))) (q (q (q (q (q (q (w 0x244c2ef828b1a8a 0x2c10384f510ca 0x9c0008111006e 0x9635680fb004a) (w 0x3a201dc8010001 0x961da881f004a 0xa0c195803f0d15 0x1eba01fc001060a)) (q (w 0x102c432840706fa 0x10600086f50016 0x130c49d814319cd 0x4c433e867b0656) (w 0x177c14582370efa 0x193c01b800b0082 0x1ab420580a702ca 0x10600088230076))) (q (q (w 0x10401fc2bf007d 0x41da8037103e 0x10e28e80668083 0xfa012c0250081) (w 0xfe000803715da 0x12a449d867714a1 0x75c11786a70ef6 0xdc00586f50b92)) (q (w 0x4411840b0c9e 0x369428e896d0c06 0x284c6338c430a32 0xfc34786ad0076) (w 0x10415f80088083 0x94000803f006e 0x23cc40a4009803a 0x21ec3bf401d902e)))) (q (q (q (w 0xcc15b87ab0052 0xa0c34584b7096a 0x7ec051801d057e 0x760008037102e) (w 0x1d52012c1270001 0x26004801d0222 0x81c04887b10465 0x415f80370016)) (q (w 0x102c25b85fc803b 0x81c11c80930d16 0xafc01b800b0122 0x235c00040298002) (w 0x102c00587b08067 0x306c33d83f915f2 0x13bc14384c51226 0x3a440a80a50002))) (q (q (w 0x1064798816807f 0x1bc10380530271 0xdc005841f0122 0x7ec0198001057e) (w 0x12405080bc8093 0x205401f81fb0082 0x1f3201fc0090f96 0x5042f6404182e6)) (q (w 0x193c0b2800113de 0x2c82024c001014e 0x24ec574826b0186 0x16644ac829903fe) (w 0x401b800b0d6a 0x319c62186030c1e 0x1f4c2ef80490d8a 0x1f341a680411046))))) (q (q (q (q (w 0x1e9a024c0010d5a 0x23c4327832d0456 0x12e07d800106c2 0x1240258aed00c9) (w 0x12e01f8009004e 0x14e115822300b5 0xd8402583ab09de 0xfc00480270092)) (q (w 0xa2013c0e90002 0xfa014c5cf060a 0x972024c0010bd2 0x23c415404b9ac6) (w 0x14c525404b8096 0xa0427780370016 0xa4024804b0002 0x12601f8009004e))) (q (q (w 0x2c04881830741 0x12400082bf006e 0x2401f80270052 0x107411b8a548013) (w 0x1342ef83e5070a 0x1bc40d86a703fe 0x1f2c01b8633083e 0x9e000800b099e)) (q (w 0x123c4bf829106ad 0xdc103828507e6 0x2be2014c0010016 0xa2c11b877d0522) (w 0x9c014881b0bbe 0x81c3e582850d5a 0xfe000800b006e 0x12619282bb0111)))) (q (q (q (w 0x41c48080830021 0x24543d688fb0f62 0x18cc20f85990816 0xa1401b800b040e) (w 0xa14013404b8002 0x24c014840a804f 0xa1401b800b0122 0x9e013803f0002)) (q (w 0xd5a014c0090096 0x180c2e4829103f2 0xdc005820712da 0x102a01fc001050a) (w 0x244029c0930066 0x414280370016 0x240138029007e 0xa61f98000804f))) (q (q (w 0x201fc41f0001 0x15ec00040558af2 0x18e2c9800080bf 0x2032c5a10001) (w 0x166c000406b8b3e 0x21e2cc80008107 0x2044c3fd0001 0x1430840938c32)) (q (w 0x2a62f38000814b 0x205dc2230001 0x167400040bd8456 0x30e30980008183) (w 0x1952063c75b0001 0x21ec00040cd800a 0x36644a800081af 0x206ecce70001)))))) (q (q (q (q (q (w 0x231c00040e18242 0x3be705800081cb 0x2015c02b0001 0x144b940f3956e) (w 0x41609f800081ff 0x2084cc4f0001 0x1724000410d8f5a 0x2e00580008233)) (q (w 0x201bc0370001 0x21d4000411f921e 0x4964fb80008243 0x2093c97f0001) (w 0x7e400041319422 0x4e65258000826b 0x159a09fc0051511 0x3f40004141800a))) (q (q (w 0x50e128800081fb 0x20a3c1af0001 0x2184000414d9132 0x5461108000829f) (w 0x20adc1cd0001 0x2454000415f83ca 0x59645d800082c7 0x20b3cd050001)) (q (w 0x54c00041698452 0x5ae36d800082a7 0x20b6c64f0001 0x3c000406f80de) (w 0x2360468000801f 0x20b9c2090001 0x26400041758da2 0x5fe10380008133)))) (q (q (q (w 0x6020c1c2890001 0x140174181800a 0x61668000800b 0x34e400d860f1259) (w 0x2d34365855103fe 0x13a436386b10d5e 0xd4c076814f034e 0xbe28b835b0606)) (q (w 0x30604480bd0181 0x30435981090001 0x4e2000c0370016 0xa1401b80bb0522) (w 0x2401380010016 0x202403681f08003 0xc84621812a8013 0x1b644788d0804f))) (q (q (w 0x3064b686030231 0x2bb440f412b945a 0x4e61da8315003e 0x183c30480270631) (w 0x3040ff806d12da 0x9e000812b0272 0x2fa095c1cb0719 0x401385cf000e)) (q (w 0x3ec5b188468273 0x20d207dc001004e 0x3ec415808f0302 0x23cc05f40fb804e) (w 0x2240f68c10829f 0x5d458681270efa 0x13bc01b800b02fe 0x3ec0a780c10502))))) (q (q (q (q (w 0x9e09c8001004e 0x77a060c2830d15 0x287c03740fb988a 0x3a4415406f8002) (w 0xc5403780e980a2 0x72037c0270002 0x3a200ec1750816 0xc54013806f145a)) (q (w 0x177c5bc406f8002 0x49e64c80fc81d3 0x1ec408689130021 0xa1401b800b02fe) (w 0x49c03784f50816 0x43e044810e8023 0x43ef803f0021 0x5fc09a8d8a8023))) (q (q (w 0xdc00882910016 0x418a806f050a 0x7e18a801e8023 0x40038011017e) (w 0x169c116893a824f 0x2c0468183010e 0x23607e8315006e 0x1c05f8c990d5a)) (q (w 0x44000806f024e 0x7e00f85ce824f 0x7c36286030119 0x4409385cf0d5a) (w 0x4a008c00100de 0x35c12681510e2a 0xc2c06084b50d66 0x4e01b8163050a)))) (q (q (q (w 0x1bc14280371755 0xa0c03782851cde 0x4c30e86150022 0x2009c06f0022) (w 0x309200fc01301f6 0xb14200833d08b6 0xc6417b84c30d02 0x21c03581ff045a)) (q (w 0x37418a8285006e 0x12416883250322 0x50a046c06f0022 0x24c04640c186ae) (w 0xc940c880dd0182 0x1bc008804905a2 0x4c000801f062a 0x7e0008007017e))) (q (q (w 0x2c1f6815f0471 0xa1416882c10122 0x6610580188093 0x4c02487cf003a) (w 0x4008806f003e 0x464116810c8023 0x326418a80fd0816 0x9c02580108027)) (q (w 0x740098000803b 0x2142b14001804e 0x24400580528027 0x415f8011006e) (w 0x321c02c812e8003 0x522005c0ef097e 0x2b2008c04101f6 0x44c0e781bf10f2))))))))) (q (q (q (q (q (q (q (q (w 0x1bd4064401d828a 0xc2c1c98276803f 0xd741818122804f 0x6140838104806f) (w 0xe4c00a404983ee 0x26430e8e528097 0x1a0425a86b302c6 0x14e261885d0d0a)) (q (w 0x16600080290006 0x14e261867b00a5 0x47a02cc05901bd 0xd9402c805f02a2) (w 0x149415e870a80b3 0x3dc0338d390c42 0x1f2c4108241022a 0x1f32033c001102a))) (q (q (w 0x19e03380fb143e 0x226c1da80590022 0x16601480528023 0xc2c0dd82831ca5) (w 0x6240fa406f853a 0x19ec046c001046a 0x2461c984c30212 0x232049c6030241)) (q (w 0xa4048408d8506 0x1acc26140118022 0xa4182832b017a 0x12dc0a3409182da) (w 0x4604880108133 0x9a41918625071d 0x1bfc02381b10ea2 0x16ac0bc84430dfa)))) (q (q (q (w 0x45451e8d131aa6 0x175454d80350482 0xef201ac0010d22 0x5200ec0b1003a) (w 0xb6414180158792 0x2202023c0b30582 0x9c1a483d10326 0xd7c01681cb0726)) (q (w 0xb0407380468123 0xcc008402d805a 0x20c49d80868023 0xbcc52886870622) (w 0xa0c02382cf0c82 0x5d2023c02d0166 0x236c06a40118022 0x208440a849101ee))) (q (q (w 0xa40d38c951992 0x180c03240878002 0xbe418c86cb03fe 0x145c04387cd0f96) (w 0x21e054889b0052 0x148c14182c10589 0x325460a88210a3a 0x7fc05480c6815b)) (q (w 0x2b43e58a191436 0xa428b889b010e 0xb0419f40878022 0x4543118aed05b2) (w 0x15a05fc001106a 0x180c0858065017a 0x2a416080d510c6 0x2fc26e80010052))))) (q (q (q (q (w 0x15442488c150a3a 0x440d3889b0a2e 0xa74168802e80af 0xbe008805715da) (w 0x188c1ba82c10711 0x10408a828305b2 0x2cfc00083050f9a 0x5aa017c087005e)) (q (w 0x24c36540418152 0xbc00881670a2e 0x13c401480408023 0x460088174805f) (w 0x10663e821b0635 0x15e56283c907e9 0xf42043c0cf0901 0xbbc00e874f00e2))) (q (q (w 0x2bc313828b1b9a 0x1f2c35681150482 0x15fc1da88151036 0xf4200ec0010022) (w 0xfc00080b10c96 0xed440f8a1f05de 0x765768365003a 0x28f41be88450011)) (q (w 0xfc0008359001e 0x72c1da881f0256 0x740a4888f11a2 0x3ec3e9400995da) (w 0x2c41ac8af8801f 0x761c9880b004e 0x9e02f81510105 0x133c056803f0039)))) (q (q (q (w 0x150c12a401d8f96 0x13407484210b5e 0xa2c50980610002 0x133c2bf86ad003a) (w 0x4008881b0f96 0x3644898ec6803b 0xbbc087805b01ae 0x9b202dc01109ea)) (q (w 0x1f7c46887d90ce6 0x16c008800f0002 0x2082007c009003a 0x76000881b15ce) (w 0x240078aed0121 0x15c433781ee8013 0xe4417400f8002 0x37a02dc0110fa6))) (q (q (w 0x205202fc00906ca 0x1f3201cc7cb0072 0x17c01c89b700fa 0x25401cc00900b6) (w 0x1474068405b8012 0x17e3e582c1182a 0x34422e850500dd 0x35e43558a47046a)) (q (w 0x17c16085170d8e 0x2455c8039053a 0x19a01cc01100b6 0x4455c8009076a) (w 0x38c178405b8072 0x145c6228c7d141e 0xc2c00a809c80cf 0xa7416882830166)))))) (q (q (q (q (q (w 0x2402d80390582 0x54033805e802b 0x2ae401c805b053a 0x11a00ac0090022) (w 0xb405981d50c8e 0x2052016c0f50582 0x160c0bd403980fa 0x319c36589630c1e)) (q (w 0x205428b8039188a 0x62a01cc001005a 0xc640ff82d907ea 0xbbc004851712c6) (w 0xe401682c1007e 0xe40338009002a 0xb600a8009005a 0x416882c100ed))) (q (q (w 0x260048015005a 0x249200ac01110c9 0x2409d402d85de 0x1f4423c80d28073) (w 0xa9c1b886770036 0x200c0ff816900ea 0xa5c02b819504ea 0x21bc011815303ba)) (q (w 0x1bd41858393124a 0x27a00dc2ef007e 0xe7445486d70952 0x8e01f86f506fa) (w 0xe4004801b0029 0x223a00ac01111c6 0x12a00dc7cd0e76 0x2d405386f50212)))) (q (q (q (w 0x183c17b82fb0036 0x287c18c83210c12 0x5401cc20b10a2 0x2aa00ac0091042) (w 0xfc177865d0c46 0x11e00086f50022 0x11c5098e1111f1 0x1f2c00484090922)) (q (w 0x238c348881b0806 0x12e0008011002a 0x160c5e887750101 0x12c1008c671166) (w 0xa2c509823b1c22 0x3a4248845f008e 0x1f2c201804d0812 0x1ab434880091036))) (q (q (w 0x4400a88e30baa 0x29c00f40478002 0xbbc01181dc803f 0x1a44004801f0dea) (w 0x127200fc0010d5a 0x35e429584cd1a6e 0x6dc36a87d30666 0x3fc09f81fd0bde)) (q (w 0x1b1c621846b019a 0x1ab4348801f12da 0x4400a88e30baa 0x11c01c8001008e) (w 0x27340db40158012 0x21bc078837d0952 0x417786f50d22 0x7e4b6860303b2))))) (q (q (q (q (w 0x20846a186711cf5 0x4440d88150482 0x8dc1e540238002 0x208403c827306fa) (w 0x206c356802306be 0x223a011c0010022 0x182405a86f5066a 0xc8417d896d0c1e)) (q (w 0x7c011820b0632 0x23200ac0150012 0x208200fc29d05a2 0x206c3e5881519d2) (w 0xc9401640238002 0x287c00d88d0805b 0x541b28023005a 0x5400f80110012))) (q (q (w 0x19bc17a833e8037 0x25c19d8e7b06fa 0x1a4420184df0eb2 0x208400fc0010ba6) (w 0x206c192824106f6 0xb600088150022 0xf0461980550491 0x15415082488073)) (q (w 0xe400f8d45008f 0x24a4254849f0136 0xcfc042833d007e 0x412081150c46) (w 0x2c34023809a8073 0x21419e84a9093e 0x11e01f833f0cba 0x147441a84df001d)))) (q (q (q (w 0xbbc02386230966 0x7641928039105e 0x287c01cc19f0022 0x17ac6164047805a) (w 0x35e458681ef0f36 0x13bc21480130ce2 0x20d4036800111a2 0xe4023882f0416)) (q (w 0x76419280110afe 0x6c00a8001005a 0x5400d80c50012 0x18c34540098012) (w 0xcac08484c30006 0x400483050132 0x26452b832a8007 0x4e18283cd02da))) (q (q (w 0x14fc122817d0e15 0x3dc62d8c5509aa 0xa0c1c48374802b 0x24160830505b2) (w 0x408a86230006 0xcfc02188648037 0x1f4c192801105b2 0x4408a86230482)) (q (w 0x3ad4004402d8002 0x7c3ec8001085a 0x188c00d8325005a 0x400181150482) (w 0x5043b9813c8037 0x117c6338c430c72 0xe64f78008805b 0xf9401c80d301c1))))))) (q (q (q (q (q (q (w 0xa0c1ba8835073e 0x1342e9830505b2 0x4441780030012 0x46000801b0f9a) (w 0x2400880030195 0x2102001c009167e 0x26001881b000e 0x13a44158035102d)) (q (w 0x1c0a440118006 0x4600185cf0022 0x441581e9102d 0xe0c62a401b8006) (w 0xfc4201801b00a2 0x440ba82610012 0x4600180010b9e 0x23c00180fb102d))) (q (q (w 0xd6001805c8037 0xfc054802700b1 0xd4003801d004f 0x442e7801b06d2) (w 0x3fc000401b8006 0xb601688f8803b 0xe7c2048529003a 0x1341f8840304be)) (q (w 0x1a5c00485d30d5a 0xc000817504c2 0x442e7801b06d2 0xc12e40118006) (w 0x6c04780248037 0x87a00dc0030022 0xc0c0b2401d8006 0xb200ec011003a)))) (q (q (q (w 0x100c1cf84091c22 0x13400e8a13108e 0x98434b88410ba6 0x42e7801b02ea) (w 0x6ac1df402d8006 0x2f40e880728073 0xcac08480130176 0xc2e780138146)) (q (w 0x26ec6218038807f 0x25b4307803f034a 0x173c00d8011003a 0xd2008c003005a) (w 0x6e00187cf004a 0x1754008836901f1 0x1f3c674882b003b 0x211c01d80010006))) (q (q (w 0x6c0ba82611082 0xc200dc0030f9e 0x7fc3d440258006 0x2a4014892d00ca) (w 0x5dc08e402d881e 0xb4420804d073e 0x30542c181410f0e 0x1b2c35786030c1e)) (q (w 0x27cc622855117a2 0x17540d384e90a2e 0x1f3c01280030002 0x6e00180110036) (w 0x100c2e986910029 0xc00e40158002 0x18f41a3401d8002 0x175c082851d00d6))))) (q (q (q (q (w 0x12b434084b70262 0x7426184c50d0a 0xa7420180e907ca 0x210442380151056) (w 0x6c050817504c2 0xc00080110f9e 0xb24150834a802b 0x7fc03480e48037)) (q (w 0x205421680b7061e 0x2b2c1a9401d8002 0x474076801d053a 0xda40138009009a) (w 0x1c05184e90366 0x2600180150022 0xe2a00ec1290001 0x144000829d0506))) (q (q (w 0xda42ea8b9d003a 0x5400880090f96 0x2600180010d22 0xf4044885305c9) (w 0x240aa811700a6 0x4b43ec40098022 0x5423687cb000a 0x3e401140058012)) (q (w 0x40c40d882106d2 0x1400881750142 0x1c26789bb06fa 0xc00080150012) (w 0x291c28084828047 0x100c62180ff1af2 0x238c3e985d30fb2 0x24002869102ea)))) (q (q (q (w 0x1600080230f96 0x260028b8f0029 0x4400480190f95 0x55a004c005002a) (w 0x1b2c33586b10c1e 0x2084201829b0d8e 0x5d4633881b0ba6 0x243488011099e)) (q (w 0x58200cc001000a 0x258c50783191bb6 0x1f642018c670536 0x5d447187d30ba6) (w 0x1a4400a8019000e 0x1e0008009000a 0x1c00a8b5f0009 0x1b2c071872a8013))) (q (q (w 0x6663e86c7141e 0x319c00c85190265 0x243e58c7d1886 0xec002c005000e) (w 0x540d989c9000f 0xac09884c28013 0x1401480a9001a 0x3ac043400d8002)) (q (w 0x4dc338866f0202 0x1cdc1998403008a 0x106421087270e5e 0x152403f85d10cc6) (w 0x68400283150a26 0x110200cc001002a 0x8e00086690666 0x8c36380610031)))))) (q (q (q (q (q (w 0x30d43f18aef0342 0x31142e98c671392 0x440068ab90fa6 0x2400380150d22) (w 0x9c400340098002 0x4c004c0150012 0x1a002c015000a 0x1600a800516be)) (q (w 0x7bc73d823f16cd 0x1a4407f86690d5e 0x3600084030ba6 0x5bc27e83330371) (w 0x1b1c4e48aef0cd2 0x174c3488c670536 0x5d43e987d90806 0x140048015000e))) (q (q (w 0x108c6fd40138002 0x6640d4848d0cc6 0x310c63381591c7e 0xaf400740198002) (w 0x1b1c28c883712d2 0x2bbc6f681990046 0x4c62180191392 0x5d43e985d30fb2)) (q (w 0x1a44008800718ce 0x400a80050012 0x140ba88e2800b 0x3cc26040058012) (w 0x260888004800f 0x79c2a584030295 0x291c3c484930a02 0x27cc6bc86cb188a)))) (q (q (q (w 0x205c420851715da 0xc00085d50062 0x461858016801f 0x7441788650302) (w 0x2400285d50d22 0x206c5ce85f50002 0x4e002802f001e 0xdf4029827701b9)) (q (w 0x1b5c084811b0616 0x2d8c09f85eb106a 0x284c5f3846b1c96 0x175435686cf12da) (w 0x43488c45186a 0x740088834802b 0x17544108b9d002a 0x14017800f0d22))) (q (q (w 0x175a008c0010012 0x3fc006866b0a4a 0x420185d50d22 0x100c4f28a070302) (w 0x4c34885d50022 0x1c0c052400d8002 0x19a4357833302fa 0x37b443188d503ce)) (q (w 0x340d689f30776 0x1754017800f0026 0x3600280010d22 0x3292007c2dd02e1) (w 0x20843318403047e 0x319c0d0800f1036 0x2bbc3e48c35188a 0x175401980311392))))) (q (q (q (q (w 0x1400180010d22 0x145c50c8816801f 0xc006800f04e2 0x5340548172801b) (w 0x3426b84db113e 0x3e0ae8000801b 0x7dc01b80bb0f69 0x1e7c007882b024a)) (q (w 0x2bb44b1860f088e 0xec3658c67188a 0x1400180310a2e 0x100c41a400f801a) (w 0x16dc0ff804f03ee 0x8fc15e8263168e 0x40028663031e 0x1fc3f1870d0012))) (q (q (w 0x319c61a87c915de 0xb744e481a1188a 0x42ea86910076 0x2a004c00d001e) (w 0x1400484ef11c2 0x5d4197800b86c6 0x102006c0030012 0x22c28c80ff01b6)) (q (w 0x15843568a130a52 0x175c248851d0036 0x37425684190bd6 0x13bc26284bf07ca) (w 0x137c00482810d22 0x2e7400280010806 0x2104006882b108e 0x2440b85d502ea)))) (q (q (q (w 0x54a006c0010006 0xd8c0ca81c51392 0x3b4248812f0ac2 0x100c28e84d30832) (w 0x206c41085d709be 0x5d42ea800d0d22 0x2384077880917a6 0x12fc25684c507ca)) (q (w 0xc002800909de 0xc005400f8002 0x190c32285688017 0x54c0ad827b038a) (w 0x14061800909de 0x175405c81a28023 0x2c00880010416 0x251440480dd001e))) (q (q (w 0x3bc56c84c517a6 0xa0400684ef11c2 0x2e002800902ea 0x124123400d8076) (w 0x2f4c06e810511ba 0x23840778ad9097e 0x25b4301894f197e 0x24005828109de)) (q (w 0x7a007c0050002 0x46000824106f6 0xc0c14e8049000d 0xe9c42380111056) (w 0xa04277800f0142 0x240ba88410016 0x1ea001c003000a 0x5bc08a82411c7e)))))))) (q (q (w 0x416e85d50772 0xb2465f8340800f 0x13bc0508429161a 0x65400483a70502) (w 0x82004c00506fa 0xc0c0fb829d03fe 0x319c003800906ba 0x175400589c90772)) (w 0x34000800505ba 0x3001e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h20 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h94 h106 h107 h110 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4002,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u20 Z865 20),Z1765,Z2748⟩,⟨⟨(R u7 Z314 7),Z4131,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1064 93),(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨(R Z518 u3 3),(R u57 Z1251 57),(R u101 Z2313 101),Z3322⟩,⟨(R u71 Z733 71),Z1559,(R u121 Z2532 121),Z3745⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4026 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,Z897,(R Z1844 u164 164),(R Z2804 u126 126)⟩,⟨(R u7 Z339 7),Z1121,Z2052,(R u57 Z3015 57)⟩,⟨Z578,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2385,Z3390⟩,⟨Z768,Z1588,(R Z2593 u122 122),Z3825⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4067,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u20 Z926 20),(R u37 Z1879 37),(R u120 Z2889 120)⟩,⟨Z386,(R u71 Z1161 71),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u62 Z3166 62)⟩,⟨(R u93 Z631 93),(R (R Z1366 u28 28) u155 155),Z2435,Z3500⟩,⟨Z788,Z1637,Z2642,Z3928⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4103,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R u20 Z991 20) u28 28) u148 148),(R u37 Z1907 37),(R u120 Z2911 120)⟩,⟨Z454,Z1196,Z2232,Z3257⟩,⟨(R (R Z699 u74 74) u94 94),Z1432,(R Z2483 u110 110),Z3644⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,(R (R Z1791 u3 3) u33 33),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z319 71),(R Z4146 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1088,(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121)⟩,⟨Z525,(R u121 Z1271 121),(R u101 Z2322 101),Z3328⟩,⟨(R u71 Z742 71),Z1571,Z2560,Z3753⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1855,(R Z2829 u56 56)⟩,⟨(R u7 Z343 7),(R Z1127 u94 94),(R u120 Z2057 120),(R (R Z3050 u107 107) u124 124)⟩,⟨(R Z593 u74 74),(R (R Z1338 u74 74) u122 122),Z2394,Z3417⟩,⟨Z772,(R u93 Z1592 93),Z2606,Z3896⟩⟩,⟨⟨⟨Z159,Z4072,Z159,Z159⟩,Z954,(R u101 Z1889 101),(R u120 Z2895 120)⟩,⟨(R u1 Z396 1),(R u71 Z1169 71),Z2183,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u93 Z641 93),Z1374,Z2450,Z3524⟩,⟨Z795,Z1649,Z2646,Z3941⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R (R (R u20 Z995 20) u28 28) u148 148),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨(R Z465 u42 42),(R u120 Z1212 120),(R u60 Z2242 60),Z3261⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z1446 u84 84) u124 124),(R Z2487 u110 110),Z3663⟩,⟨(R u1 Z821 1),Z1728,(R (R Z2697 u84 84) u124 124),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z878 20),Z1819,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z327 71),Z4153,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1097 u30 30) u150 150),Z2011,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z546,(R u121 (R u93 Z1279 93) 121),(R u62 Z2339 62),Z3373⟩,⟨(R u71 Z751 71),(R Z1579 u29 29),(R (R Z2567 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z913 u84 84),Z1865,(R u120 Z2836 120)⟩,⟨(R u71 Z362 71),(R u7 Z1135 7),(R u57 Z2080 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z597,Z1352,Z2408,Z3427⟩,⟨Z776,Z1598,(R Z2615 u179 179),Z3906⟩⟩,⟨⟨⟨Z178,Z4080,Z178,Z178⟩,(R Z964 u84 84),(R u101 Z1895 101),(R u120 Z2903 120)⟩,⟨(R u65 Z424 65),(R u71 Z1175 71),(R Z2193 u171 171),Z3226⟩,⟨Z653,Z1389,(R (R Z2461 u64 64) u176 176),Z3608⟩,⟨Z799,(R Z1653 u94 94),(R u20 Z2651 20),Z3947⟩⟩,⟨⟨⟨Z292,(R Z4117 u107 107),Z292,Z292⟩,(R (R Z1049 u5 5) u29 29),(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨Z497,(R u120 Z1224 120),(R u106 Z2264 106),(R u120 Z3299 120)⟩,⟨(R u7 Z714 7),(R (R u93 Z1494 93) u94 94),(R u57 Z2497 57),Z3670⟩,⟨(R u65 Z845 65),Z1750,(R u37 Z2710 37),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4021,(R u1 Z36 1),(R u1 Z36 1)⟩,Z882,(R Z1839 u164 164),(R u120 Z2791 120)⟩,⟨(R u71 Z332 71),Z1103,(R Z2034 u56 56),(R u57 Z3011 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u62 Z2349 62),Z3384⟩,⟨Z761,(R u93 Z1583 93),(R Z2588 u122 122),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u20 Z919 20),Z1869,Z2843⟩,⟨(R u71 Z367 71),(R u7 Z1146 7),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1362 u28 28) u155 155),Z2424,Z3469⟩,⟨Z780,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2627,Z3919⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4090,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u20 Z974 20),(R u101 Z1901 101),(R u120 Z2907 120)⟩,⟨Z443,Z1184,Z2228,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z675 u30 30) u142 142),Z1393,Z2470,Z3613⟩,⟨Z803,Z1657,(R u60 Z2661 60),(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4121,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u93 Z1054 93),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨Z509,(R u57 Z1239 57),(R u37 Z2278 37),Z3317⟩,⟨(R u7 Z722 7),(R (R u93 Z1498 93) u94 94),(R u121 Z2519 121),Z3692⟩,⟨(R u65 Z853 65),(R u106 Z1755 106),(R u101 Z2736 101),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z866 20),Z1773,Z2753⟩,⟨⟨(R u7 Z315 7),(R Z4140 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1067 93),(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121)⟩,⟨(R Z519 u3 3),(R u121 Z1265 121),(R u101 Z2316 101),Z3323⟩,⟨(R u71 Z736 71),Z1560,Z2537,Z3746⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4027,(R u1 Z41 1),(R u1 Z41 1)⟩,Z899,Z1845,Z2806⟩,⟨(R u7 Z340 7),(R Z1123 u94 94),(R u120 Z2053 120),(R u121 Z3036 121)⟩,⟨Z582,Z1316,Z2388,Z3412⟩,⟨Z769,Z1589,Z2594,Z3854⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,Z932,(R u37 Z1880 37),(R u120 Z2890 120)⟩,⟨Z387,(R u71 Z1163 71),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z632,Z1369,Z2437,Z3501⟩,⟨Z790,Z1638,Z2643,Z3930⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4104,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R u20 Z992 20) u28 28) u148 148),(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨Z457,(R u20 Z1199 20),(R u60 Z2233 60),Z3258⟩,⟨(R (R Z700 u74 74) u110 110),(R (R Z1442 u84 84) u124 124),(R Z2484 u110 110),Z3645⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2676,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4009 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z875 20),(R Z1813 u107 107),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z320 71),Z4147,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1089,(R u101 (R u71 Z1997 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z531,(R u121 (R u93 Z1274 93) 121),(R Z2325 u110 110),Z3352⟩,⟨(R u71 Z745 71),Z1572,(R (R Z2562 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,Z1856,(R Z2830 u56 56)⟩,⟨(R u7 Z344 7),(R Z1128 u94 94),Z2059,Z3105⟩,⟨(R Z594 u74 74),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2401,Z3420⟩,⟨Z773,(R u93 Z1594 93),Z2607,Z3898⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4073,(R u20 Z160 20),(R u20 Z160 20)⟩,Z956,(R u101 Z1890 101),(R u120 Z2896 120)⟩,⟨(R u1 Z401 1),(R u71 Z1171 71),Z2185,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u93 Z644 93),Z1375,(R (R Z2456 u64 64) u176 176),Z3546⟩,⟨Z796,Z1650,Z2647,Z3942⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,(R (R (R u20 Z996 20) u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨(R Z466 u42 42),(R u120 Z1217 120),(R u60 Z2243 60),Z3262⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u93 Z1487 93),Z2488,Z3665⟩,⟨(R Z833 u145 145),(R (R Z1734 u33 33) u42 42),Z2700,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4016,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u20 Z879 20),Z1820,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z328 71),Z4157,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1098 u30 30) u150 150),Z2022,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z547,(R u121 (R u93 Z1280 93) 121),(R u62 Z2343 62),Z3376⟩,⟨Z754,(R u93 Z1580 93),Z2577,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z914 u84 84),Z1866,(R u120 Z2837 120)⟩,⟨(R u71 Z364 71),(R u7 Z1137 7),(R (R Z2086 u33 33) u42 42),(R u57 Z3116 57)⟩,⟨(R Z598 u74 74),Z1353,Z2411,Z3430⟩,⟨Z777,Z1604,(R Z2616 u179 179),Z3910⟩⟩,⟨⟨⟨Z182,Z4083,Z182,Z182⟩,(R Z966 u84 84),(R u101 Z1896 101),(R u120 Z2904 120)⟩,⟨(R u65 Z431 65),Z1177,(R Z2194 u171 171),Z3231⟩,⟨Z663,Z1390,Z2466,Z3609⟩,⟨Z800,(R Z1654 u94 94),(R u60 Z2655 60),Z3948⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,Z1050,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨Z499,(R u120 Z1228 120),Z2267,Z3300⟩,⟨(R u7 Z716 7),(R (R u93 Z1495 93) u94 94),(R u57 Z2499 57),Z3689⟩,⟨(R u65 Z847 65),(R u106 Z1752 106),(R u37 Z2712 37),(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,(R Z1841 u164 164),(R u120 Z2792 120)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1108,(R Z2035 u56 56),(R u57 Z3012 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2351 u42 42),Z3385⟩,⟨Z762,Z1584,(R Z2589 u122 122),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u20 Z921 20),Z1870,Z2858⟩,⟨(R u71 Z368 71),(R u7 Z1148 7),(R u106 Z2145 106),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z626,(R (R Z1363 u28 28) u155 155),(R Z2429 u107 107),Z3471⟩,⟨Z782,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2633,Z3920⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4092,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u20 Z976 20),(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120)⟩,⟨Z446,(R u20 Z1187 20),(R u60 Z2229 60),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z676 u30 30) u142 142),Z1421,Z2479,Z3632⟩,⟨Z804,(R Z1658 u94 94),(R u60 (R u20 Z2662 20) 60),Z3953⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4122,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨Z512,(R u57 Z1244 57),(R u37 Z2281 37),Z3318⟩,⟨(R u7 Z723 7),(R u93 Z1499 93),(R u121 Z2523 121),Z3696⟩,⟨(R u65 Z856 65),(R u106 Z1756 106),(R u101 Z2742 101),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z868 20),(R (R Z1787 u3 3) u33 33),(R u62 Z2758 62)⟩,⟨⟨(R u7 Z316 7),(R Z4141 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨Z520,(R u121 (R u93 Z1268 93) 121),(R u101 Z2317 101),Z3324⟩,⟨(R u71 Z739 71),Z1562,Z2541,Z3749⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,Z1846,Z2817⟩,⟨(R u7 Z341 7),(R Z1124 u94 94),(R u120 Z2054 120),(R u121 Z3038 121)⟩,⟨Z591,(R (R Z1336 u94 94) u122 122),Z2389,Z3413⟩,⟨Z770,(R u93 Z1590 93),Z2600,Z3866⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4069,(R u20 Z157 20),(R u20 Z157 20)⟩,Z935,(R u37 Z1885 37),(R u120 Z2891 120)⟩,⟨(R u1 Z389 1),(R u71 Z1165 71),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u93 Z635 93),Z1372,Z2439,Z3505⟩,⟨Z791,Z1639,Z2644,Z3938⟩⟩,⟨⟨⟨Z284,(R Z4106 u107 107),Z284,Z284⟩,(R (R u20 Z993 20) u148 148),(R u37 Z1909 37),(R u57 Z2920 57)⟩,⟨(R Z462 u42 42),(R Z1206 u56 56),(R u60 Z2240 60),Z3259⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z1444 u84 84) u124 124),(R Z2485 u110 110),Z3651⟩,⟨(R u1 Z814 1),Z1712,(R u120 Z2679 120),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z876 20),(R Z1817 u107 107),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1092,(R u101 (R u71 Z1999 71) 101),Z2999⟩,⟨(R Z541 u107 107),(R u121 Z1276 121),(R u62 Z2332 62),Z3353⟩,⟨(R u71 Z746 71),(R Z1574 u29 29),(R (R Z2563 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z911 u84 84),Z1858,(R u120 Z2833 120)⟩,⟨(R Z360 u136 136),Z1129,Z2064,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z595 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2404,Z3424⟩,⟨Z774,(R u93 Z1595 93),Z2610,Z3902⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4074,(R u20 Z161 20),(R u20 Z161 20)⟩,Z958,(R u101 Z1891 101),(R u120 Z2899 120)⟩,⟨(R u1 Z402 1),(R u71 Z1172 71),Z2188,Z3211⟩,⟨(R Z647 u69 69),Z1377,(R (R Z2458 u64 64) u176 176),Z3547⟩,⟨Z797,Z1651,(R u60 Z2649 60),Z3943⟩⟩,⟨⟨⟨Z290,Z4113,Z290,Z290⟩,Z1023,(R u37 Z1914 37),(R u57 Z2925 57)⟩,⟨Z493,Z1222,(R u106 Z2260 106),Z3263⟩,⟨(R u7 Z710 7),(R u93 Z1489 93),(R u57 Z2490 57),Z3666⟩,⟨(R u65 Z840 65),(R (R Z1737 u33 33) u42 42),(R u37 Z2703 37),Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z880 20),Z1822,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z330 71),Z4161,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1100 u30 30) u150 150),Z2026,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z548,Z1288,Z2344,Z3380⟩,⟨Z758,(R u93 Z1581 93),Z2583,Z3813⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4042 u107 107),(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z916 u84 84),Z1867,(R u120 Z2839 120)⟩,⟨(R u71 Z365 71),(R u7 Z1139 7),(R u121 (R u106 Z2096 106) 121),(R u57 Z3117 57)⟩,⟨Z599,Z1355,Z2412,Z3445⟩,⟨Z778,Z1606,(R Z2618 u179 179),Z3914⟩⟩,⟨⟨⟨Z185,Z4084,Z185,Z185⟩,(R Z968 u84 84),(R u101 Z1898 101),(R u120 Z2905 120)⟩,⟨(R Z436 u74 74),Z1182,(R Z2195 u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z665,Z1391,Z2467,Z3610⟩,⟨Z801,(R Z1655 u94 94),(R u60 (R u20 Z2656 20) 60),Z3949⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4119,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1051 93),(R u101 Z1935 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z500,(R Z1229 u84 84),(R (R Z2274 u107 107) u124 124),(R u120 Z3310 120)⟩,⟨(R u7 Z719 7),(R (R u93 Z1496 93) u94 94),(R u57 Z2503 57),Z3690⟩,⟨(R u65 Z849 65),(R u106 Z1753 106),(R u37 Z2714 37),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,Z889,(R Z1842 u164 164),(R u120 Z2795 120)⟩,⟨Z334,Z1109,(R u120 Z2049 120),(R u57 Z3013 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3386⟩,⟨Z764,Z1585,(R Z2591 u122 122),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u20 Z922 20),(R u37 Z1873 37),(R u120 Z2886 120)⟩,⟨(R u71 Z369 71),(R u7 Z1149 7),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u93 Z628 93),(R (R Z1364 u28 28) u155 155),(R Z2430 u107 107),Z3472⟩,⟨Z785,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2638,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,(R u20 Z977 20),Z1905,(R u120 Z2909 120)⟩,⟨Z451,(R u20 Z1193 20),Z2230,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z677 u30 30) u142 142),Z1423,Z2480,Z3635⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),(R u20 Z2663 20),Z3954⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4123,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1058 93),(R Z1957 u110 110),(R u121 Z2938 121)⟩,⟨(R Z514 u3 3),(R u57 Z1245 57),(R u37 Z2284 37),Z3319⟩,⟨(R u7 Z725 7),Z1553,(R u121 Z2525 121),Z3701⟩,⟨Z859,(R u106 Z1758 106),(R u101 Z2745 101),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,Z869,(R (R Z1788 u3 3) u33 33),Z2760⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4142 u107 107),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121)⟩,⟨Z522,(R u121 Z1270 121),(R u101 Z2320 101),Z3327⟩,⟨(R u71 Z740 71),Z1563,Z2548,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1852,Z2824⟩,⟨(R u7 Z342 7),(R Z1126 u94 94),(R u120 Z2056 120),(R u121 Z3040 121)⟩,⟨Z592,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2392,Z3415⟩,⟨Z771,(R u93 Z1591 93),Z2604,Z3868⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4071 u107 107),(R u20 Z158 20),(R u20 Z158 20)⟩,(R Z943 u3 3),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2892 120)⟩,⟨(R u1 Z395 1),(R u71 Z1167 71),Z2181,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u93 Z637 93),Z1373,Z2442,Z3519⟩,⟨Z794,Z1642,Z2645,Z3939⟩⟩,⟨⟨⟨Z285,Z4107,Z285,Z285⟩,(R (R (R u20 Z994 20) u28 28) u148 148),(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨(R Z464 u42 42),Z1210,Z2241,Z3260⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z1445 u84 84) u124 124),Z2486,Z3661⟩,⟨(R u1 Z819 1),Z1724,(R u120 Z2685 120),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z877 20),Z1818,(R u62 Z2773 62)⟩,⟨⟨(R u71 Z322 71),Z4152,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1095,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z545 u107 107),(R u121 Z1277 121),Z2333,Z3372⟩,⟨(R u71 Z748 71),(R Z1577 u29 29),(R (R Z2565 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z912 u84 84),Z1861,(R u120 Z2834 120)⟩,⟨(R u71 Z361 71),(R u7 Z1132 7),(R u57 Z2076 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R Z596 u74 74),Z1341,Z2406,Z3425⟩,⟨Z775,Z1597,Z2613,Z3904⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4078,(R Z163 u3 3),(R Z163 u3 3)⟩,Z961,(R u101 Z1892 101),(R u120 Z2902 120)⟩,⟨(R Z410 u137 137),(R u71 Z1174 71),(R Z2191 u171 171),Z3225⟩,⟨Z652,Z1388,(R (R Z2460 u64 64) u176 176),Z3550⟩,⟨Z798,Z1652,Z2650,Z3945⟩⟩,⟨⟨⟨Z291,(R Z4116 u107 107),Z291,Z291⟩,(R (R Z1047 u5 5) u29 29),(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨Z496,(R u120 Z1223 120),(R u106 Z2262 106),(R u120 Z3298 120)⟩,⟨(R u7 Z713 7),(R u93 Z1493 93),(R u57 Z2493 57),Z3668⟩,⟨(R u65 Z843 65),(R u106 Z1749 106),(R u37 Z2706 37),Z3969⟩⟩⟩,⟨⟨⟨⟨Z35,Z4019,Z35,Z35⟩,Z881,Z1831,Z2786⟩,⟨(R u71 Z331 71),(R (R Z1102 u30 30) u150 150),Z2029,(R u57 Z3010 57)⟩,⟨Z557,Z1296,(R u62 Z2345 62),Z3382⟩,⟨Z759,(R u93 Z1582 93),Z2586,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,Z1868,(R u120 Z2841 120)⟩,⟨(R u71 Z366 71),(R u7 Z1143 7),(R u121 (R u106 Z2100 106) 121),(R u121 Z3142 121)⟩,⟨(R (R Z623 u5 5) u29 29),Z1358,Z2418,Z3446⟩,⟨Z779,Z1614,(R Z2619 u179 179),Z3916⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4088 u107 107),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u20 Z971 20),(R u101 Z1899 101),(R u120 Z2906 120)⟩,⟨Z441,(R u20 Z1183 20),Z2223,(R (R Z3233 u64 64) u191 191)⟩,⟨Z667,Z1392,Z2468,Z3612⟩,⟨Z802,(R Z1656 u94 94),(R u20 Z2657 20),Z3950⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4120,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1053,(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨Z503,Z1235,Z2276,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z720 7),(R (R u93 Z1497 93) u94 94),(R u121 Z2516 121),Z3691⟩,⟨(R u65 Z851 65),Z1754,(R u101 Z2734 101),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,Z895,(R Z1843 u164 164),Z2798⟩,⟨(R u7 Z336 7),Z1112,(R u120 Z2051 120),(R u57 Z3014 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2383,Z3388⟩,⟨Z765,Z1586,(R Z2592 u122 122),Z3824⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R u20 Z924 20),(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨(R u71 Z370 71),(R u71 Z1158 71),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z629,(R (R Z1365 u28 28) u155 155),(R Z2434 u107 107),Z3488⟩,⟨Z787,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2641,Z3926⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4102,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u20 Z982 20),(R u37 Z1906 37),(R u120 Z2910 120)⟩,⟨Z452,(R u20 Z1194 20),(R u60 Z2231 60),Z3247⟩,⟨Z680,Z1426,(R Z2482 u110 110),Z3641⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),(R u60 (R u20 Z2667 20) 60),Z3955⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4130,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1060 93),Z1958,(R u121 Z2939 121)⟩,⟨(R Z515 u3 3),(R u57 Z1250 57),(R u37 Z2290 37),Z3321⟩,⟨(R Z728 u143 143),Z1558,(R u121 Z2529 121),Z3703⟩,⟨Z864,Z1761,(R u101 Z2746 101),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
