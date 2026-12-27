import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 155653) (lf 26940786663461) (lf 68725987057749) (lf 3457353)) (node (lf 10805715081) (lf 4362477609) (lf 15638257833) (lf 126454038577176)) (node (lf 88520954929289) (lf 1126004372998078618) (lf 17248887001) (lf 126458870415456)) (node (lf 88521223381137) (lf 5436448781) (lf 3244303) (lf 88521223381137))) (node (node (lf 13221568645) (lf 32438747504683) (lf 139103322218653) (lf 3342687)) (node (lf 46730922074131) (lf 3557187603) (lf 8389501005) (lf 102265856147496)) (node (lf 102814874558611) (lf 4228341791) (lf 16980599003) (lf 102814874558611)) (node (lf 11476967587) (lf 6510223377) (lf 3522841) (lf 11476967587))) (node (node (lf 92919001391241) (lf 130303739125925) (lf 8302034753247350751392) (lf 3457393)) (node (lf 117108525670547) (lf 169328347856916) (lf 909359) (lf 100067638165556)) (node (lf 990879889489035404) (lf 175926223028272) (lf 8255299679) (lf 990879889489035404)) (node (lf 11611185315) (lf 119311307530437) (lf 3260715) (lf 11611185315))) (node (node (lf 385055) (lf 11745452199) (lf 127558517031076) (lf 3359103)) (node (lf 30238650343447) (lf 100617327796375) (lf 1007699) (lf 116560715481146)) (node (lf 35736342749209) (lf 116561924366468) (lf 3252619) (lf 35736342749209)) (node (lf 56628540153895) (lf 15101272217) (lf 3522871) (lf 56628540153895)))) (node (node (node (lf 1335429) (lf 10920940892388331929608) (lf 68725987057693) (lf 3342667)) (node (lf 1812111379) (lf 106114751783085) (lf 7315742763) (lf 98966515908636)) (node (lf 119307817394313) (lf 1564735) (lf 1900760) (lf 119307817394313)) (node (lf 123705863938193) (lf 15906513101) (lf 3408145) (lf 123705863938193))) (node (node (lf 13221798021) (lf 10994736874783114616866) (lf 139103053652125) (lf 3490145)) (node (lf 29139004497941) (lf 12282405043) (lf 16980484331) (lf 123156577386536)) (node (lf 981886983952621714) (lf 106115691405487) (lf 2072701) (lf 981886983952621714)) (node (lf 8338730055520019054755) (lf 6107603027) (lf 3326235) (lf 8338730055520019054755))) (node (node (lf 24740957921293) (lf 1062946280693907620) (lf 7181492323) (lf 3359091)) (node (lf 117108525703317) (lf 12148162724) (lf 16040902830) (lf 1474612)) (node (lf 4228112411) (lf 141300197744817) (lf 1720442135784570974) (lf 4228112411)) (node (lf 11611218085) (lf 121510330671253) (lf 3178801) (lf 11611218085))) (node (node (lf 1433759) (lf 16040452263) (lf 108203214782563847118798886) (lf 3473791)) (node (lf 100615985504407) (lf 104465887019158) (lf 679987) (lf 138550948364346)) (node (lf 53328528777241) (lf 12101532535098593296452) (lf 3326211) (lf 53328528777241)) (node (lf 10847144907794660253730) (lf 6376087579) (lf 3350935) (lf 10847144907794660253730)))) (node (node (node (lf 872488965) (lf 128104447402121) (lf 105180088500219139439820828) (lf 3424597)) (node (lf 10403094675) (lf 106114751766673) (lf 15906726059) (lf 116558702215196)) (node (lf 972865490711134344) (lf 35738356211743) (lf 8389615723) (lf 972865490711134344)) (node (lf 8265006124671624773776) (lf 15906611405) (lf 3227927) (lf 8265006124671624773776))) (node (node (lf 1677795333) (lf 129205167038635) (lf 1576312652513886238) (lf 3424615)) (node (lf 46732801155093) (lf 12550856883) (lf 16980484269) (lf 100067101294636)) (node (lf 10478164982626875818004) (lf 105015911309487) (lf 1711436586065690716) (lf 10478164982626875818004)) (node (lf 29140078338083) (lf 119860996235410) (lf 3227943) (lf 29140078338083))) (node (node (lf 9887797121271134789636) (lf 3288719403) (lf 1859747) (lf 3219847)) (node (lf 99516339626117) (lf 12148048020) (lf 1657385143260479536) (lf 102266795671606)) (node (lf 10805829783) (lf 1153027620231053472) (lf 1720439936224313406) (lf 10805829783)) (node (lf 99517413499013) (lf 990910679573102740) (lf 3473717) (lf 99517413499013))) (node (node (lf 2214731785) (lf 35737416622121) (lf 130857454854310) (lf 94568200896536)) (node (lf 18143619768341) (lf 11584834533905444192282) (lf 2056371) (lf 138551351017536)) (node (lf 53328528744465) (lf 745549) (lf 3514795) (lf 53328528744465)) (node (lf 100617059377319) (lf 9224371956933029675162) (lf 3473729) (lf 100617059377319)))) (node (node (node (lf 2483200005) (lf 1044928033423917192) (lf 139103053766813) (lf 3277149)) (node (lf 14161207443) (lf 1466419) (lf 1941613) (lf 138548935098396)) (node (lf 32437539397651) (lf 34638576148527) (lf 1007707) (lf 32437539397651)) (node (lf 2885984291) (lf 663629) (lf 3408153) (lf 2885984291))) (node (node (lf 2751668233) (lf 1053944579064422562) (lf 12986944728738600517712) (lf 3285391)) (node (lf 86321931657363) (lf 12550824083) (lf 1957999) (lf 1409068)) (node (lf 8117288054694580748428) (lf 860289795624386718) (lf 140754468946156) (lf 8117288054694580748428)) (node (lf 29140078338053) (lf 12544200349672429731860) (lf 3424553) (lf 29140078338053))) (node (node (lf 112711552966797) (lf 7449468967) (lf 15638225093) (lf 3441021)) (node (lf 7822122132367603810436) (lf 11437512784544503578646) (lf 1007735) (lf 123157516910646)) (node (lf 12819095707) (lf 5704818693) (lf 17248821441) (lf 12819095707)) (node (lf 1368103) (lf 5973385241) (lf 3408183) (lf 1368103))) (node (node (lf 5436088337) (lf 3288703017) (lf 7047274537) (lf 105563317338136)) (node (lf 10330573011789929414664) (lf 11585104749883086422042) (lf 137454121795762) (lf 138552693194836)) (node (lf 88521357631641) (lf 1925339) (lf 3178765) (lf 88521357631641)) (node (lf 819750800968704162) (lf 68725718605909) (lf 3342663) (lf 819750800968704162))))) (node (node (node (node (lf 286739) (lf 10920688686960707141640) (lf 53332555767837) (lf 3195211)) (node (lf 11879456905) (lf 3288670225) (lf 1908905) (lf 138548666662936)) (node (lf 119307817394327) (lf 1126004372998013082) (lf 17181769944) (lf 138553498501216)) (node (lf 106113677893785) (lf 6241755205) (lf 3260687) (lf 106113677893785))) (node (node (lf 11074117765) (lf 32438613270563) (lf 139103053717709) (lf 3375457)) (node (lf 29139004465171) (lf 3959873587) (lf 8389500973) (lf 105564391079976)) (node (lf 120409073885339) (lf 4228309039) (lf 16980598971) (lf 120409073885339)) (node (lf 15235063971) (lf 663569) (lf 3195163) (lf 15235063971))) (node (node (lf 83572548509828) (lf 130303739125901) (lf 9445746397716005191840) (lf 3482023)) (node (lf 117110136283283) (lf 1387137825643986964) (lf 7449960551) (lf 102266661453876)) (node (lf 2214846487) (lf 175926223028256) (lf 7986864223) (lf 2214846487)) (node (lf 12148056227) (lf 121510330785989) (lf 3309867) (lf 12148056227))) (node (node (lf 148437157003280) (lf 12819226795) (lf 129757540286628) (lf 3383707)) (node (lf 1252017190694215698) (lf 105015642742935) (lf 1007667) (lf 1523770)) (node (lf 53328528793625) (lf 21878325319) (lf 3260675) (lf 53328528793625)) (node (lf 30239724199971) (lf 123159866671256) (lf 3359035) (lf 30239724199971)))) (node (node (node (lf 1335443) (lf 10920940892388331913224) (lf 68725718556749) (lf 3490125)) (node (lf 3422724115) (lf 106114751783081) (lf 7449960491) (lf 100066027552796)) (node (lf 720660063086346376) (lf 35738356244535) (lf 17181769944) (lf 720660063086346376)) (node (lf 123708011454621) (lf 14832738501) (lf 3457297) (lf 123708011454621))) (node (node (lf 7231862348606289805445) (lf 102816082665643) (lf 1826911) (lf 3514795)) (node (lf 46731190542357) (lf 12550840499) (lf 15906726061) (lf 126455112319016)) (node (lf 1286173) (lf 106115691405471) (lf 1711436586065690716) (lf 1286173)) (node (lf 1351717) (lf 5704933395) (lf 3391773) (lf 1351717))) (node (node (lf 42334217707533) (lf 1062946280693907596) (lf 6913024035) (lf 3252619)) (node (lf 99516071190661) (lf 12148162708) (lf 7449976937) (lf 123157382692916)) (node (lf 6375596059) (lf 106115624206496) (lf 1720442135784570942) (lf 6375596059)) (node (lf 99517145063557) (lf 990910679573217476) (lf 3375413) (lf 99517145063557))) (node (node (lf 11678236816) (lf 16040583343) (lf 130857454854370) (lf 3539327)) (node (lf 86871620378770) (lf 100617260679318) (lf 13651140118577370775602) (lf 116561118134336)) (node (lf 35736342732817) (lf 12101532535097922191368) (lf 3350935) (lf 35736342732817)) (node (lf 10847144912193109418018) (lf 8255135771) (lf 3375425) (lf 10847144912193109418018)))) (node (node (node (lf 2483101701) (lf 128104447385737) (lf 105181121531399715726917660) (lf 3490133)) (node (lf 12013707411) (lf 106114751733905) (lf 16846282987) (lf 1277980)) (node (lf 972865490711117960) (lf 4362592311) (lf 8389615707) (lf 972865490711117960)) (node (lf 8265006124671624741008) (lf 14832738445) (lf 3277079) (lf 8265006124671624741008))) (node (node (lf 22541666230281) (lf 102816082649251) (lf 1843297) (lf 3457383)) (node (lf 29139004465157) (lf 12282388643) (lf 15906480301) (lf 102266124582956)) (node (lf 10478164982626875768844) (lf 105015911309471) (lf 208915598770268) (lf 10478164982626875768844)) (node (lf 29140078370853) (lf 1744981) (lf 3260711) (lf 29140078370853))) (node (node (lf 86321394720901) (lf 3288719399) (lf 15772475619) (lf 3375485)) (node (lf 117108525670533) (lf 1499191) (lf 1657385143260282928) (lf 105565330604086)) (node (lf 12819112095) (lf 140750441808032) (lf 17249050849) (lf 12819112095)) (node (lf 12148121765) (lf 1777753) (lf 3506485) (lf 12148121765))) (node (node (lf 3288473609) (lf 3288719401) (lf 1908841) (lf 98966247473176)) (node (lf 18143619768329) (lf 11585104751532957909034) (lf 1859795) (lf 1736788)) (node (lf 53330676293657) (lf 876635) (lf 3547567) (lf 53330676293657)) (node (lf 127005875314855) (lf 1810525) (lf 3506497) (lf 127005875314855)))) (node (node (node (lf 4630814725) (lf 1044931881915957384) (lf 139103322218709) (lf 3211615)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 8389501035) (lf 94569274638376)) (node (lf 10404368998033204142098) (lf 34638576148511) (lf 1007675) (lf 10404368998033204142098)) (node (lf 2886000675) (lf 6510223437) (lf 3424537) (lf 2886000675))) (node (node (lf 9740061028098951421956) (lf 1417261) (lf 12986944728738600517664) (lf 3375473)) (node (lf 99516071190675) (lf 1482805) (lf 909419) (lf 123156845821996)) (node (lf 990879889489084564) (lf 1581121) (lf 140754468946140) (lf 990879889489084564)) (node (lf 99517145063587) (lf 12544182333624451366932) (lf 3457321) (lf 99517145063587))) (node (node (lf 918828891648401540) (lf 11879702699) (lf 15906709669) (lf 3473789)) (node (lf 7822230218758660702340) (lf 11437512780695877238806) (lf 974931) (lf 126456051843126)) (node (lf 12819095703) (lf 14295867589) (lf 141304157438144) (lf 12819095703)) (node (lf 30239321546787) (lf 6510288921) (lf 3424567) (lf 30239321546787))) (node (node (lf 5436219409) (lf 4362477613) (lf 860201) (lf 116558433779736)) (node (lf 10330573015638421454856) (lf 94905178124557991190806554) (lf 974951) (lf 1835104)) (node (lf 106113677910173) (lf 15705260236) (lf 3244301) (lf 106113677910173)) (node (lf 1035923583082487970) (lf 51133398294557) (lf 3375433) (lf 1035923583082487970))))) (node (node (node (node (lf 141839281831940) (lf 10920940892388331929636) (lf 68725987057741) (lf 3244363)) (node (lf 11879587985) (lf 4362477585) (lf 1925227) (lf 92369446043676)) (node (lf 119307280507017) (lf 1126002723126591642) (lf 2097384) (lf 138553901154406)) (node (lf 123705863938201) (lf 7315628109) (lf 3293455) (lf 123705863938201))) (node (node (lf 11074183301) (lf 58827831877675) (lf 121510330736797) (lf 3408225)) (node (lf 46732801122323) (lf 3959840803) (lf 7315497005) (lf 116559507521576)) (node (lf 120409073868947) (lf 4228309023) (lf 16846250171) (lf 120409073868947)) (node (lf 11476983971) (lf 6510223377) (lf 3244315) (lf 11476983971))) (node (node (lf 92368641532036) (lf 130303739076749) (lf 9445746397716005126304) (lf 3506545)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 7449927727) (lf 105565196386356)) (node (lf 4228128799) (lf 1441187619047604256) (lf 7986733119) (lf 4228128799)) (node (lf 99517413531813) (lf 117112149942421) (lf 3391789) (lf 99517413531813))) (node (node (lf 1302673) (lf 16040452267) (lf 129757942939812) (lf 3408255)) (node (lf 1252030385236402194) (lf 855784546461073558) (lf 811091) (lf 123157785346106)) (node (lf 53330676293663) (lf 7047094341) (lf 3285391) (lf 53330676293663)) (node (lf 56628540203047) (lf 1794139) (lf 3391803) (lf 56628540203047)))) (node (node (node (lf 10872832132) (lf 92919941079177) (lf 51132995575837) (lf 3375445)) (node (lf 1812127763) (lf 106114751766697) (lf 109412288176133265261609002) (lf 102265050841116)) (node (lf 972865490711134356) (lf 4362592315) (lf 2056315) (lf 972865490711134356)) (node (lf 106113677861009) (lf 15906480325) (lf 3490065) (lf 106113677861009))) (node (node (lf 1122313) (lf 102815948431523) (lf 6510338139) (lf 3539297)) (node (lf 29138736029701) (lf 12148170915) (lf 139104127639725) (lf 138549740404776)) (node (lf 51129237020685) (lf 106115691372719) (lf 208915598884972) (lf 51129237020685)) (node (lf 24741763391523) (lf 14698586323) (lf 3522845) (lf 24741763391523))) (node (node (lf 24740957888517) (lf 1062944631225090188) (lf 1892579) (lf 3449251)) (node (lf 117108257235077) (lf 99517749035156) (lf 7449976913) (lf 126455917625396)) (node (lf 6375596055) (lf 140750441922736) (lf 1720442135784439870) (lf 6375596055)) (node (lf 12148088997) (lf 990910679573217428) (lf 3391797) (lf 12148088997))) (node (node (lf 1187857) (lf 1450033) (lf 1071984270166999206) (lf 85772107743256)) (node (lf 100066162565266) (lf 104465886920854) (lf 2056419) (lf 1572928)) (node (lf 53330676293661) (lf 12101532535098593296392) (lf 3449251) (lf 53330676293661)) (node (lf 100616656707747) (lf 14832853203) (lf 3408193) (lf 100616656707747)))) (node (node (node (lf 4630585349) (lf 792726454291169416) (lf 139103322218715) (lf 3539285)) (node (lf 14161191059) (lf 797232803100295312) (lf 15772442795) (lf 123155772080156)) (node (lf 1269787) (lf 4362592303) (lf 8389615675) (lf 1269787)) (node (lf 1335331) (lf 1712209) (lf 3326231) (lf 1335331))) (node (node (lf 1677860873) (lf 129205167022243) (lf 53332690051161) (lf 3359083)) (node (lf 46732801187861) (lf 12282388627) (lf 139104127393965) (lf 105564659515436)) (node (lf 121506572181645) (lf 864796144299262110) (lf 141304224653533) (lf 121506572181645)) (node (lf 24741763391493) (lf 51132995624981) (lf 3375401) (lf 24741763391493))) (node (node (lf 95118293082253) (lf 4228259887) (lf 15504007331) (lf 3391869)) (node (lf 117110136348821) (lf 11437260579116744491030) (lf 1657385142991847472) (lf 116560447045686)) (node (lf 14966595743) (lf 1613893) (lf 17249050817) (lf 14966595743)) (node (lf 11611185285) (lf 6510288981) (lf 3522869) (lf 11611185285))) (node (node (lf 5435957257) (lf 4362477615) (lf 860263) (lf 100065759117336)) (node (lf 10330320810210796666888) (lf 11585104751532957909018) (lf 1859763) (lf 123159530176596)) (node (lf 53330676293649) (lf 181426532859980) (lf 3383707) (lf 53330676293649)) (node (lf 127005875298467) (lf 53332555817045) (lf 3522881) (lf 127005875298467)))) (node (node (node (lf 10000343173) (lf 1044931881915941000) (lf 123709890928797) (lf 3277151)) (node (lf 1220629) (lf 3959857203) (lf 7315742765) (lf 98967321215016)) (node (lf 87421711769747) (lf 4228341815) (lf 8255266875) (lf 87421711769747)) (node (lf 6644129827) (lf 5436448785) (lf 3473689) (lf 6644129827))) (node (node (lf 84122371432581) (lf 90673421184014633310388236) (lf 12986944728738332016672) (lf 3408241)) (node (lf 117108257235091) (lf 1387137825643986964) (lf 909415) (lf 126455380754476)) (node (lf 990879889489084556) (lf 35738356162593) (lf 139105000063196) (lf 990879889489084556)) (node (lf 11342749859) (lf 12544200348022960848916) (lf 3522857) (lf 11342749859))) (node (node (lf 253969) (lf 11879702695) (lf 129757943185604) (lf 3506557)) (node (lf 1237015) (lf 11437512784544503480342) (lf 974899) (lf 138550679928886)) (node (lf 1318945) (lf 117111747289221) (lf 3195139) (lf 1318945)) (node (lf 56627600613411) (lf 15101272277) (lf 3473719) (lf 56627600613411))) (node (node (lf 82209907429036952849055752) (lf 3288702993) (lf 1908967) (lf 1245208)) (node (lf 10330573015638421438472) (lf 855786745484361882) (lf 974903) (lf 1884262)) (node (lf 106113677910169) (lf 5436448837) (lf 3162383) (lf 106113677910169)) (node (lf 1035927981531652258) (lf 68725718605853) (lf 3408201) (lf 1035927981531652258))))) (node (node (node (node (lf 1204357) (lf 10920940888539839889416) (lf 53332555702301) (lf 3260747)) (node (lf 1543675923) (lf 91880723694654925561987088) (lf 7449976939) (lf 94568469331996)) (node (lf 88520954912905) (lf 9224227823600260169882) (lf 2097368) (lf 88520954912905)) (node (lf 106113677893777) (lf 100344827939109294114897932) (lf 3326223) (lf 106113677893777))) (node (node (lf 13221666949) (lf 10994520702001000833058) (lf 139103053717661) (lf 3440993)) (node (lf 15944596496389) (lf 3959840787) (lf 68726792233005) (lf 1376296)) (node (lf 981871590655615122) (lf 106115691405495) (lf 16846119099) (lf 981871590655615122)) (node (lf 12013854883) (lf 1728595) (lf 3277083) (lf 12013854883))) (node (node (lf 1155085) (lf 792728653582860428) (lf 1859683) (lf 3539313)) (node (lf 99516339658901) (lf 169328347742228) (lf 16040935598) (lf 116560312827956)) (node (lf 2080595991) (lf 175926222913568) (lf 7449862207) (lf 2080595991)) (node (lf 95119098552453) (lf 121510599237829) (lf 3457325) (lf 95119098552453))) (node (node (lf 1433745) (lf 12819226791) (lf 1892455) (lf 3441023)) (node (lf 100615582834835) (lf 104465887019174) (lf 811059) (lf 126456320278586)) (node (lf 35736342732825) (lf 5436383241) (lf 3293443) (lf 35736342732825)) (node (lf 10846928735012546469922) (lf 6376104027) (lf 3440955) (lf 10846928735012546469922)))) (node (node (node (lf 1089541) (lf 128104984289447) (lf 68725718556701) (lf 3391829)) (node (lf 10134659219) (lf 97318390276241) (lf 16040960235) (lf 105563585773596)) (node (lf 972861642219094152) (lf 35738356211759) (lf 1024123) (lf 972861642219094152)) (node (lf 123708011454609) (lf 13758931085) (lf 3211543) (lf 123708011454609))) (node (node (lf 22541666164741) (lf 129204227498147) (lf 6510338079) (lf 3359079)) (node (lf 46730922074117) (lf 12148170899) (lf 16980484301) (lf 98967589650476)) (node (lf 10477894764999764770828) (lf 106115691372703) (lf 208915598884956) (lf 10477894764999764770828)) (node (lf 29139809902627) (lf 14295916691) (lf 3178785) (lf 29139809902627))) (node (node (lf 9887797112474236461060) (lf 1062946280693858444) (lf 1925347) (lf 3187075)) (node (lf 117110136316053) (lf 99517749035156) (lf 1657385143260479568) (lf 138550545711156)) (node (lf 10805829787) (lf 140750441922720) (lf 1720442135247568958) (lf 10805829787)) (node (lf 11342749829) (lf 972894631594852500) (lf 3424565) (lf 11342749829))) (node (node (lf 1140957193) (lf 3288719405) (lf 127558852821158) (lf 92369177608216)) (node (lf 1253401) (lf 855784546461073558) (lf 2056403) (lf 123158187999296)) (node (lf 35736342700049) (lf 12101532535098593280008) (lf 3482023) (lf 35736342700049)) (node (lf 127004935774371) (lf 14698569883) (lf 3440961) (lf 127004935774371)))) (node (node (node (lf 2483134469) (lf 1044931881915957412) (lf 139103053766869) (lf 3244381)) (node (lf 10403111059) (lf 864788446912544912) (lf 9224444023324234498218) (lf 126454307012636)) (node (lf 32437673631771) (lf 4362592287) (lf 1007723) (lf 32437673631771)) (node (lf 2617548835) (lf 6510223437) (lf 3375385) (lf 2617548835))) (node (node (lf 2751602697) (lf 1053937981860438178) (lf 53332690051153) (lf 3391851)) (node (lf 46732801122309) (lf 12550824099) (lf 1135037413930401964) (lf 116559775957036)) (node (lf 720662262378037388) (lf 864796144030826654) (lf 1153060609606910172) (lf 720662262378037388)) (node (lf 29139809902597) (lf 51132995510293) (lf 3408169) (lf 29139809902597))) (node (node (lf 95118293049477) (lf 7449468971) (lf 15772442787) (lf 3416479)) (node (lf 117110136283269) (lf 11437512784544503578662) (lf 1657384043480219696) (lf 1490998)) (node (lf 10671579287) (lf 5704884293) (lf 141304224555201) (lf 10671579287)) (node (lf 12148056197) (lf 53332287332377) (lf 3359031) (lf 12148056197))) (node (node (lf 3288604689) (lf 35737416605737) (lf 7047274537) (lf 102264782405656)) (node (lf 10330573015638421454868) (lf 11585104751532957843482) (lf 1728691) (lf 126458065109076)) (node (lf 87046200935750735069642768) (lf 1925325) (lf 3227913) (lf 87046200935750735069642768)) (node (lf 127005875364007) (lf 68725987057755) (lf 3547567) (lf 127005875364007)))) (node (node (node (lf 11074084997) (lf 1400875) (lf 139103322218701) (lf 3318163)) (node (lf 29138736029715) (lf 3557187619) (lf 68726792478765) (lf 100066832859176)) (node (lf 102815008792731) (lf 4228341807) (lf 16980599019) (lf 102815008792731)) (node (lf 11208532131) (lf 794705) (lf 3490073) (lf 11208532131))) (node (node (lf 92919001325701) (lf 11068532859376786243596) (lf 12986944727638820388896) (lf 3441009)) (node (lf 99516339626131) (lf 169328347856932) (lf 7449927727) (lf 138550008840236)) (node (lf 990878240020267148) (lf 1441187619047604256) (lf 140754468831452) (lf 990878240020267148)) (node (lf 99517413499043) (lf 12544200349672429617172) (lf 3195179) (lf 99517413499043))) (node (node (lf 385041) (lf 12819243183) (lf 129757943185572) (lf 3539325)) (node (lf 30238247673875) (lf 105015642841255) (lf 1007715) (lf 105565599039546)) (node (lf 35736342749213) (lf 14295801989) (lf 3227907) (lf 35736342749213)) (node (lf 30239724216359) (lf 14564368537) (lf 3506487) (lf 30239724216359))) (node (node (lf 9731940489) (lf 35737416572945) (lf 15638257833) (lf 123155503644696)) (node (lf 119307280507029) (lf 1126004372998078634) (lf 7986798647) (lf 2064508)) (node (lf 123708011454623) (lf 6241787981) (lf 3211535) (lf 123708011454623)) (node (lf 1384489) (lf 53332555767885) (lf 3424585) (lf 1384489))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190c300448d8cc618d424645898c6e12321c3c60b070d01f62c4807c8b0b162c03e45818b1a01f2031c58500c515f62be80628acf160403140058ace00122b1c563000915a62b48004900b11ec402471b89fa1c6a3ddc2b10f75217615882e88fab12b43ea47b585621ed23cec2ad0f391efe15187be8f330ab43cc472f84c21cba42dc59306070c0c031485981c61f2600287c90b1d215e150829f036e158242ac115027915762ae800490a7027409d485183c2081a2f1c6630bc51e2e042878a89d7198c275484f845a0bfa2d2c52505fd157e08d80050abe1692001c11b000608a2412c82505810e4e1c88393049521362978613058d212e15888498a4a08c417f41a7834e13e22d7c0630afa193c2d74465839211922c1c50f0a5d0c0e31c858285fb0c0c27882fc908f0a6c3f14845858616ec102484385d20b9c07487a4865b0cbc196806a90830a6c398478385261e0a3eec50f0a9915de02a818102810fb63258576820f13bc29d853907da1f72040c081003a041c021483f85821cd639a83b88c13102429743758c120dd241ec2ab059d20ee07d87e7068d20e607e85cd058120de14d82da906b109c1e6478985d60ba4133878885cb0b9410682cc906713dc16743cf859a13dc1e748318c4e10fa417c401077120b627083b890570a6c15f482981c2037c38a48278586209627483b88f0b1f7c2ddc7850b75208e296875309ad17260f685d685130a44144806a850f0a1c2e48062904305a421f459b8b36193431383db10111ff61ee85590a0d1e361ed87fc8b3f1e342cf45a18c9a166a2b9c5730b4115fe2bf8062903f173407e481d819e0b2a40dc0d5059520662f785db0fc515be2b785ba902f13c416448158e2e082a2dcc64d0b71204e0e682c890231d6421f480f84160d1438bc7170b7120361cf817306de0d14405c7170bfd20261cf843e8c0b18141ba480782ce0d0a402c173050200e410580fd100716ec321859c90030f5c0b980f68253025c09447ff86120b9a3fec1690ff11fee1ec87f9807203f23fbc3e10a0d1fd62aa853e8fe711fc22f47f181620eea080c10104291fbe0f682e68fdb0d6c23146078c3215961ba85650c0d1fae0ef831905ad04a60ab81288fd318ac2cf433f867e1f9e38b859a8fab08c412647cf889a11fc3e740218faa073c01047e585520baa010c21908be11841c6802106c10db623d839f06d91f8e27f81e105ad1f8639283408edf138c26e876e8e370a6c38d430789f20c1c1d68157024d1d6e0b9875b0a591f7e05882c68fbb0e44248837a8fb7120c3ecc1cf04311f5e042806a8fab073c1af84608fa703a403547d186260d023e7c1bd08bd198633086630b951f3624984f88f970a7415f47c98ca215723e3c50f0a59099624784c704d6099417f47c589fa0c4c25e84770e11154605883d9058213a41dd454f8aa213642a747c38a360bca3e0c4dd09c61532308c64d0c211efe27e831d05b11ef6271852e8f771ed4035811f823e0ccc18047b584561ed21dec3a907f20ef23dcc4bd099d1ede228845e8c07180c1ba47b586620bfa3d9c1cd05991ec615482ca8f5f07640d4432b845a0c12194c32906551eb614d82c48f571d1c32947a9880210fa3b2c5550a0918be3b2862e8f4f0c9c17447a583e201aa3d1c777068d1e8625e84688f3f113422e479d837e0b3a3cdc4b108bd1e660df82c88b57195c2d54797868e1e563bb82c68a170f842854793881e145628a852e8b8f08fc2e3852c8f2307b415982ea86570cac035478f83e20cb4176478d8c5619723c5c25f0f13054c0354787851607c410d47858ade17422d6c5730b59171e32d86430b8d1e0e145806a8f0306ec164477f855a0b223bec3ad07991d562c785a38ca2168a2e2c6570b89183e21f87550c1d1dee15780bb05951de625885388eef1c2c2f647758b1e16fe32885be8ee70aac164450b8aa6142a3b8c1cd05a117062d386390b8116ce31c85b28edf1d341a0476d88fa140a3b5c5490ed31d1c3114767855e0b2a3b2c6630c751d8e03183750afe194430145d785ce0bac0ad80ea8aeb15d42eb476189e60f0423045758aea17ac1a1475f883a0f323aec47d0a091d6e39283468e370c4c38d83408eb317cc314c62b0c511d5e1ef85088cab19543aac6570c491d4e391863c8ea31d1c31d474f855e030c165474d8e6e152a3a5c3450e6f1cdc33045e18ae617823a4c11505e91d1e33186608c6318c432686668e8b0aa417447438a4613e23a0c167068d1cfe33385db8c9a176a39ec3ad09f11cee0f084688e7305cc1a247378cc617aa2eac5730ba917362e686570b311cd62b885d2817b02f41d783cc8c93103c29744eb8c9213aa399c4ff08d2139c16d45878bf215ae031856b0b0d1cc60d982be8e5f06940fe472d813a0b2a309c56d0cb115c62b886128e570a74160472782e61c9a394c72506851c9e1a1852f0e4b17b4391c6570ca91c861ef85068e3f198c317471d89fe09dc0f0833f0e370b5c2f587198cc6175a38bc64d0bdd01360998131009a046408b8715800a018c2ae86510afd1586002855f8ac2157a389c29b058117d62b985f48e23195c307470f800a0dd42af864b0c09173e20d85368adb15b42e7470d8a2a14b2385c6570b9917262be864f0b911c260f0846909ce0b5a203c39b080e10fa383c27b0681) (ReplayFast.packedGroup 6 0xb5c0ef87bf01c2146c3f18281068a00e41ec847b02de03c42f4830307d60d6430e836b0bf617f43a387110a9a0efc1f38430822f02340ed8858814f05cc02fc28110e9013618582a30d22201c27e851b0bd61c642f187470f7e17a416b87c30a96037c02f81db0916001600285c3045100be08b8023809a00bc05380230d85029e05380230ce5029e05386af004703440a0802305a1029e18587750bd61d1c2f18719088a17c2017c02f0d1a1b8433b81671062198a017c04d001e0e2433e80a70d0e1adc01783190719029e221830b0546154c43685eb0e321d1c2f187c30f7e088c06f80e1014e1a8a1c4c04d001e19f41c486870d6e059c18c866381560e34430438986161dd42f587470bc61c6415184fd0a361f0c3df854d0446037c070842b0d460e24221c8310de50e2622180a782ce0c2c3ba85eb0bc61c6433185ef0b4217cc1c480a707ae219a053c2770d221c7405343898dea1bc434a404d809a0e2435986e10cee0c4c13b878d0aa61b940b988748f1b14ec3a4c53f0b47147c29083b7895e0dea1c4c12b05460c2c1c486710eea17ac38c8747076e154c43c43b786161dd42f587470bc61c64151812b0a7614fc28684990f1a1efc432808d028e06d4351438986160e242a9886d0bd617bc2f885f30e32178c3a385a10bfe18a422287490d7605cc1db44458616198c15184fd0a361efc2a680df01c2168a1c4c30b0a7614fc286851f0a4213f443d87190bb617ac333854d08560dec1c4844510d921ee27e830b05461efc16b80df01c2077c35c87750bd617c43a385a30a9921e633f84fd0a361efc2a6878d029a10b4046887782361d5407148718bde17cc0b9887090eb0d14439c5ef0be621c62d0861b8bfe18a41dbc3d7007211ec1cf87fb06de0edc21f45a38a3604ac13b878d022a0fa409e811b008e169c2d183030c3600cc0b78585074a10c2436c7750d7621ae0b982810689219613b878d068204542f6813d0b8a011c11f478d84ee0d0417a85e50bd91d2618582a30d6e1bd413b81730a360f6c1a088610bd602742f1874902751dd613b8340809b0b4c02646f187b2219a2f4c31d09fa0a8c3df806505ad04660d585e8805f0c2c1518167100e17ac2f787190b4200ba08bc6f304761bc433b866d05460c2c27e851b05021f442f587190bc61d1c3df82d705ea0bcc2a581df03b6046408b848b04521dd407146f18de21a3437480ab02ce0bc42a986e506260a041a285ef0b421e32378c6f10d251afe05581670d7d1bc6055816706161afe40386998bde16843fd402f815603f407b802f0066019432b458780720f6c1b642f18a7614fc28f8521096a0dea026c6a705e21bcc02686bf0ce21ac418c82950d690c6634383d310cd013617886f3009a1b7433a868b06320a54369431981560f4c13b816710c90136178867d0de620c4026406583be21aa026c36507a60134032855510de0c64347404d86ca013434c406586ca0134032868e86cb1b7c14a86e8809b0f4c43688690de21564381847b007202ac20181690f1a165c2cc859d0e32178c2d5856f0266161c024804c863305a420180ab00721e342cb85990b3a168438c85e30b561c442b7862702660efc21f804906ca161c026c04d0632198a436c0650dd920c61e988670d251a8e15184fd0a361f0c17a854d04460fa42af42f18de60bc443686a307b220c2437c5550aa61bba351c6a310921ab2436c683109219e2435c1db105120c6418868f10921a62418c0ab10d61bc4283855910621c0a435c50710d302ac2aa85530dde20c620181690f1a0e7c3fcc5a110611a862dc863e8b0f076c0d6820687d7161c1b142f18de60bc4358869f0cea1a2c1ec827702ce0d1c2f785a101561fe2178c2f1071a0f64337438d871a0f64338438d84ee0f64341867705460c2c1a085eb0e321f8c340880507aa19fa178c2f10d0e1a34336868504ee0a8c1858039068217ac2f787190b721f8c34b847b041606ac23e844d0673118422f838d06c10bc619c869b0d4219bc151830b100e02ac0b385eb0bda17bc2f187110b4203dc07e8031006a0bc411187c285e3037c05582a30ad220a411082f105e60fac270851d077210341ba433990ce0ce434148678156059c430c86106161acc13b886580720d1c431c7e701f921861a185ef0b421fe219cc6710cee09dc151830b068217ac2f987190c521f8c34088050cfe100c0b68808852b1554032c34f06a6097c19c80650529217e1d0858090931554283471d85460c2c0b3871d0dee0f6c37a88058aa61db222dc2c908b614fa32bc4fd05ad029e01c80fd01f6195c05388288cc70a8c0ef822105ae1364179465780920e8c2c0465182ae025c076464f89de0f32326c27509361d8a325c28d0695190e11685a506f5190615c884906f50fc629383f08c73113c27c46038572180a31bc29f05421582305c5270c160c0230fc61f0c6b0adc182463385360b62315c29b05ad187e293800d0c160ae4182460b824a0032301c2b7001917a61ed88048ad317a42b445a98bd216a22cac5e90b29018e30f8062800b187c00245638c72158a2d8c64b0b61164632585908bef1944301455d8ca215722bec64f0af916f62fb85bc8bff19342ff45898cae16222f2c6570bc90e1e31583868b0318ac2c045858c861612300c6430c81163632186328b17)) (q (ReplayFast.packedGroup 6 0xbee4408694833b13ac0ce82fa9133102c44bc4a10a55225615487b10592075c0e981c3001a02fc3434893855e0032448c03501f9223e16b806505b122360b785669107220c236487190e2082218dc31b05b1222e0b9834288830c3430e4395872a1102444c0dd05d1221e19283230afd221631b8604808f147c023488383b206ac102461982da0d0a1d4c3a907720e0c30c4881817e0eee068800c86ff0fd421d437d86fe0df41df438387720e0c1dd46198aca1864209485f86120a523e4c4b10a790ea61d483e7077116ce0b885b28b831f2407245b380660a0c42f45a78a3610bc2e0430b8a360c7c12cc4c10a95000e00186a683d312e4236419b8a3613f418582a3068617ac38c85e30e8e1efc16b87c305ea21f42a6854b01be038412c819b07d2046c0f485b30b4d21fe361869a90fb0c3433b400380061bfa43dc16908060e7c18c4859868217bc2d085b900720f6423d885890f3067c012880c90eb0aa437482cb03ae070c4064873853a1a320f5c5b103d521be25e84fb0a9120c61d483f507711706190854c86cb0c3435f42f185521b0a08cc75109a1000e00181190dc219ec36a83650d8e0a742e086c705e21adc0d9827910da0afa35ac30d0ee91ace18688068b8315542a986eb0dea0a040b984ad068e1bdc2f785b90b8206ac0d983970d6d170637585bb850201321b2c6e10cf60d942aa85530dd61bd40b9830d05020d142f785a10b7200e423d83db10b1046600181190b810d461a9834f065e0a2208cc67d0b760464418850508fa21bc13682790d6a1acc35e829d0d1a0d442e583090e8e19da437c50508fa11cc058886f03661acc35886bd053a00e41ec868d0b96174c2e887470fd215bc07c820901ba076417683090ced21c60ec82ef81ba0bba437c7df10db17442b7804c9063046417846e78162186e395870b0bda170e18683428b770a0408c85c3007211ec17886b303661f7c2dd820a8b870a0405885c2823320c42a980b10502170c372817305020464239847d0dce12f430d411981620a040b981190d6621ae0d9879690d310bc0724867862a0c5c2b34119896214f4276811908bd170e2e1872a8b8317043c6486582e60d1a430c4af09520dea42cc2a9041608240d581d9059a0bac04e80dd01f1215617382eb02b6214e04780ea8dbf05cc0b386948b8319f42e085550aa61b7a30dc39f09aa191c31f86450ae6186a36fc6df0dca05cc1408871068d17062aa80030b821bb218cc31909a920c62aa86ec901b02fc00647fb87ae02ac20183b88d4706ac37445c18cfa1704351471d84ce07ea378c44d08fa117a33bc51b0529170614085530b8219dc0d586e90d951706140803908f6082c2b785f10b811ba615482c88d87074c16446a38502154c36c867782e60c3443a45fb88d611bc13484c68bbf0a042ef45e987ea0ffc1ba45df8f96170e38585ed0b830c341a0458b893212e426844ad8a360c3422dc3410e6e0a521cbc44d08fa1e6a1b6c3a1072e03ca1b2c5050552116a18cc6450c5210fa15ec601073e135214ac4fb097a152a001c0030dfd008e2ff863e8007008c16980030dbe1554178836482c7148429d406380c60c0c2e185a70452046c17d40f3885a10bc3b14089806605c407e404d807211ec10540038046000c026407d87560ee2001c0030dda0b4c14a4003863a000a023c52106f5000e11d82f10aaa000c375402f896a12b41bd40038aaa21bc1eb800310d20a8c28d81df0d1e02243f18039073e00bc14180f30ff6027409d8141022a011c17a85e500f903ce2cb859d0bc6161417a804710a900be01c87bf01c20f5c2f483eb015e00ba044c51b09fa0f5c15185d90bbe176c15e85e50fd2199c2d382f50a9a052c1f4808880070a8c28d81df09fa05a40b181710606018c2b585a70b8617e400187e30f7e0d8c06f80f306da17ec2f1874705ea15341f4811a8007146c2ec85db0bca199c17a87c30a9a152c1f4848b000500be07e802f06d90af62ef85db0c52199c2a6854b085e10b425d83030aca0e941ff843e83bf13f40ef84c105ae017e39f854a809b0b4c33c855505e20a52011c023009a1be434183190dd1013614d804d0dc219dc02f82f10d661a3413b870b0bda1f42026c29b0616013435185c10d1a1adc3ba81b30bd60af438c85e30e8e02a4056858a8d4719c42fec77506d717b43858730809b0a6c11d85fd06d61704346869101520af40db804c8d1b02c416045c18616198a1b5c5fd04760c2c14d812b05e2154c18c836b09fa146c2f587190bc61d1c3df862b0f860bd42a6854b01be03840ef81db09160fa408d85c104510c66185829b01620b042e5870b0e3217b418c45fd86160a6c33d85fd0cda02d416086638e1617b430ec281068117f6185829b0a360a043e885eb0bda178c38582f505820454429402380461bfa2c5c7bf01be1a8c02e85e8888b00e4140847b1019110e219855a805f162c2ce4023804600bc22186e10cee0bc402fc5530dca05cc189805e88871114339844300ae03440a0444586160bc42a98445001e015c0a0809d01a21b1c365817307ae0a041a285eb0bde1c642d085e9006603f2222c5530bfa05cc1858281068a21cc22245fd88861b2a222c6c708871e641c6c00d07130abc05f82ca8113046c04480df01ed0dae43586f4863321ac151830b09fa) (ReplayFast.packedGroup 6 0x22ca28ac4010a29259e0dc863692cb048c09e496382e200cc07d49618b7a082a289c7110e46144a413c711104d18d629286348b4b149c0918300892312442d243038606257e2c980e492bb156c28345af836e06bc2b041778b5e05da1d4c4bb0751256e3e087e291ab13f446a41e983b207a21f8c12307e12566279845c92af0104085425989fa0962491c285124521ee1ec887a8e1313fc38448ef801623ba001c1ff0005190e15b8642824b149c09249438a4a250a472c1a503f5227e01f87db043a09740fe415182a203b2305c231060915d616082bf0166227a131c5750c55049609282b90016001c1bc860b04c60c123c3c4b1049d11fe23f88e488e3147c021c4a90a71007e3c381f10516010c00f8216813311bc23884f50132175a2bec44d08d617ec1bb848f0af9249e22683e308d617ec249848f08ba0d7c493404380ce010c3c34955856207c419882e692a710a429f493f869a0d3c145893e92a3002400e891b004e0874230825d089a07f24a7c3dd0a11172600585c887430e840ba843e929b048409f465587b60e7c32a494b8e460fcc29948b1855e22c232ac1690812195421f4083842e020c14b45c9856617223f7c2b30fdd03ae25187c6812f025c075494989f60c54262854a91e305b420188f083970e240e5800d0f030ab43c041cb81a2072a3ebc5230fad06ee345838903760ab400688b30397072c16841bb8d160e2416482cb037622ca4a3c6eb0aaa1be24a2c31d0ced098e1318236923b13f4443857f085e1532478c8f108752456376827b0d71094625186b0833305d419e82f30332094438a415782e62512075c15701d500c6056803101f9020e10b808304311f360f984810f9a0b9c27a846e8f9b12043e681f304d6247423747cd83e6245204cc2b505ce09ac1758099123a1f3426347d785560c020a7c14f0fad251601c83db01f9250e293837a8353098c13381a89283070c3bf4513905a14aa21cc39f08710a4e149828b065a01ac07482ec87fb0ff428941518226054408740a381460b0249fc18702f601aa288c511093e14b249ec629101124ee20083d70e69193614284a10c990b6e27f82da91270ab4449473f83c21cfc14a47698a9a1da421d473f8e7e0b7249cc0d50ebd24de1fc87628047008c1b7483381aa20cc3af4119852a12f408c4201853617d42ea85e104020d0202fc4fd08de11ac0ec84b900be18aa3d5c7ab052924d62418508821b060c064810c87ef0fdc289c5130a5d24ce297852d070a0fdc302420185ae080415f493189321bc23a9c50f0a561d4c3dc459d8626167425e82810edd24be0548167103f207c163492d858e0afc0568636925715fc2b3855d125318dc04f82c08ff31fe407e473581621cd432f86590baa1844412473581621ef4297868d09c21cd2493c3c1119213e2492c315062e1d8a490c49b1241248e13a864d0ec62486288852c8983130448fc4bb0ec5215e16388570581247622984c68fcf0d0c3f380fa9237007401282189233120c0e48216922f0e7c23a87b8922b120423848f191e218923c2c7850b75195632a853292271eac3e3491186be0f2a487c0cf03a60f3a486c4090b05242e25e88c686c30d84257838b0a7a13b422f48f791ee222a3a8c54f0ea223e247ec1c5059115f6378857991fa1172027c57d0af2013a484c39f0879134e1a288dd09a522ee18a84c104ea22ec2a749038a2e240a483c31504ea0d12465c8cb0c59241625e82950a9e145c07949038a321d8a480c47d0a1123fe28c854891fb00a41b048fb890214123acc759068923e61cf847b09a923de3bb82c091eb17cc479c629073e0f5421f48f18e220ee2465c5f5068d20660c3829306a51676140831310321f422a3c3db02e60a0401c839f08f603f42ce85a10c0217bc31384d5068a151c21e42db88ee078425e82db119611a2477c2ad0b9123b610b82190106010a471c41711c523ae39f829491d3120c28248e7839606ec006444587b61112470c1d500190f3e16683cf055e0ab447048e5889a11ba40ac815068d238e211837a91c30d7c00645318a621d4c26943118622237e0b2834291bb18042f848db86861ddc4394863815a1e5c1a3801310c5235e13088d6909f0adc42748d98572048418048d7834a08da46ac29b06260b62469c4830d5923460e28772919f1cdc43e48cd838a1ba22a8c70b0e2215423d3c2b10f4d22860db88a0919716342ee47d3865a0b9c17481f70fa5232615982b50019231e3e3875309a123162968753099d184e2968613057d230e15480fb01fa037404e82eb115e07640d5820291830f541df883106ae1d8a28ac8730c26145245fc46f08d622f613481f889130bd404682f305ea122408d85a906e9208e2518279104522ee3a884d48ed71dac21c48b985960b4445bc2af055a22d60eb800c871b0e3434348a78d2e034445348b387761a2a458c0bf059d22be15482cc8e830a043a048ad8f261954455c3d9073e05a43d4480d859600940df880c8e4f100439348a985460c743f1873f0ced229e4068696914b181c452414d8286053421d47eb85461faa18dc2a301c20c6a12cc5f7110e09643b148a584e21d8c0b08317068509c613883150681228e2df857e914315fc44fc1af0ab9227615187e291370c742a5460784fe05bc1a344118c0e1042275c14705e9))) (q (q (ReplayFast.packedGroup 6 0x1c08587890f1601b408e4007856a0ba417581f1000e0f7c020820d042201ac0ac809a823b190c0d583d313a21a4c2e680b5080604741df83b906ae13a427082c50cc218e208ec60d0c2a18443a385d50b5a189c1628133087e138c1c0863882070ad417581f1000e0f7c39887a500d6042c08e820d0422026e04d84f3067102160598791001a00fc08180b30f22042c38e819105da0ba40f884f5001a073c4748483043a02142ad879b052d06460a9819106691c76059810b0f220ac4174878b001a073c321c4830439040e0598791020605e601f800c820702cc398810b020605e438e84830c851e96398817900d51cc6020818102151c763d282ec8c870ac416f833504be086a31cc54b1292130c079454189be150423445cd880605b43b484e1137d02ce05982a905960b2407f87e5033e237a059c6ed0df61b244e480b30b99186e158899f0e3a0ba22e6c9d10d4e0f4c1d0c6ff0dfa143c20085830ca6197c32c865d0e8e17d43088629129217341d0808b0afe159c0d781b70b5e190c1d5882e81671a9c4e480b313a20f4c349863902da02d430d86e28c73148c349816d080602d41b585ed0686131618489d286d71c2c3888824816727444e480b30dc625dc37e40b38dfa0ac4291811f13a60cc4035806d061218e411d827706820dac2f585ed098a1d1c38587310f8210bc05949d385620bfc173826184c223924e8c3df0de5125e11884968c730ac41d985230d7206a43da87bb03f60bac07380ff0aee106421483b10c720dea4e7c1d10019271e13b86ba91bf1ec405d88a381960032114c8a3045105ae13f886682bf057c0b5856680ff16bc03f45cd862e237a059c6b90ace06cc2e6873080ff02cc15f403d866601ac01e807f138e00324e6c759101113ae29185388207040c27549cb8172031400649c987be20124e3c121026d21ae13b886a8117143c200852f0cbe17543298747057e0b1c045829f016e15742b0857f10ce10bc3ee44eb83021e22244c4eb091107d600581f4938b030c4e1c0d7001927062a186c8937f02d447849bd804e11824ddc1f3052526e60f98293043526de0c6817d00d526d627d87048f3707243cd430f861e09d41a0456f8c0226b2102c28108f615bc300820503d226b20c8c067032126ce31c842493630f54379419982ca06624d6c28111f1150e2a189a28afb13ec27e86da8a8715f42a183e1135926be1f08900935b24044d545438a8619f2493c99707c219f22bec9ab08fa249c2be49ab89f61bf2493c90107be249a4d4c0a50b5d269e214837a828f051c2a245d789ea07cc237442586b60dea1aec42506b907d60fa85d6934b15cc06e80fa8f5f09ec43246098f5e08221e1c4f30786118a2fcc4d90c110d8e2fc8362872701641238393004a05021aec0d306ba0f424a7c84b06f5150e4d184fb0a861bf204cc1f3090202622a1c543090203bc0f980988a87150c35347fd8a461f223d1c27b0f461a322a1c5430dda253c27d80ef13461ff437e892788fa249c48049a389fa1b5a4a7c4fb1263201437e48cb83661af23aac7c7035624c22a2c08d02361d54072454389f61bf423e8545129e150a452c1eb0411150e2a186fa8a8b201427d86f70a8a136426e868d0ada17bc32c8583124222641fc88a48a8b1bfc27d86fd0a86151437d83dd100b11f42be45458a86201437d454387b60a040b988cb08f60e7c2a28543133524f649e85f29343148c29e499f85620baa4cec4810ead266e40c83449333155429c49978aa6141a4cac175050a0d1a2fcc5690bf1264e0c1864a9323027c05685688ea70e7c23a84010ea5263e0ec874c931b128c4c5c27b121525be13d896e832f065c38a413f81a2015c09f4989894614b2059c0b3058d261e06387b0930b16bc31b80a50581260e02b80c5028123ae475884693031284139497f8162151a465c1730502232c484497d8b5e18124bdc1c303ae25e61d7800c92ef0a04256497581960b424b7c4a3118d07e606382d0834b06940fc493f813e16ba1b5c76f06d60d0246ec50f0c7618f43a387230a920f9c297481991ba1352401c1b3058d1dde0e9883c85ab078416a474d854625ba32bc29b0626195a22bc7d10e4a1f1a135c429046710641bd41ef83de08cc37f42358aaa23a2119c74d0a4608d43bb8232846b148c15b8457046a0bfc13584a9092d1d362aa874c8993154c210853a84d709ac2644777885212bc29e42338352148c15b837b02460c140d28233010706f424180828e9b2064194893e83df11540f7848108dd173616380b70c6d0b763bb871285ab0b7426e82d481f300e41ec8209100603e2267c50f0e9a1872195c39f099d07062e680f683530024195822d03520702321c0a50ab907ae0f588668353002419580590352190a31ac635109e13b4004832b0966190a31ac1a900120cac11681c1838218d412647ed85021a72259c1c109661fb24b9c2810d510136339804d0d3918d62558972835308b4004832b056e016402a837b0652115c31a852502b21eec19b81a904d6091424b497389660dea4b8c0a902ce1e5a1c8c539072214ea4b7c31d0cad1ef638587230f7a0b024b6c2ab059502ce05986368657048c2938603065501f6050807c84e70a0c13980f2916f0e2445b82cb128222ca4b5c3a7077122de0958389116e25a616882c9055a) (ReplayFast.packedGroup 6 0x1d1c2fa85d50c52235432b835d06221c4c05b806082eb0b8436440b98de61bb41ea800505c20ccc18980b902da0b7436440b98666001c36480ef01721b8c28d83130536078c2e585eb0c461cac3e585c306220d0405b80a502ea06642f385e50bb6199446a80610cad02e6349831301721ae440286fd0e0e24541cf847504210cc622784a908bd078e28d829b06261c642f1874711aa0bd42d3854d011a0fa443b40e3814a0cc2030c06101c6078c42d435d82ea0d1403d843e85c31e043bd800d11ce25d2118c27b139905360b6840311ea1862030c5690ac615742c980e300c201740a6891d0a2e17a2108c4bd10310816345838912d1075610282010cbe19ac3e385830a96121c1c283e70c0a104409bc66300fd041e1898106823b1a5417d8389139e0b42002c0050dde1aa400386d9062608444808701020f075409b4005800a1bb2063c4f7075e057c1664083894614ca002c211000a2572029c63509ee13bc1d683af001a0bfc1ae823106f5001635380c70422001c00280530dc604cc36b80830d92033c3ce82d10e9e273a041c0830167240437e408385461f8c38c85eb0105014e36480cf12d9001606382110666014c371851b06260012029c0530a460a6c18980ef023a1a4c0b6861904c608042f585ed03c219ac38c870b11aa1c4c15f8087013a06ac08383cd082e108c17084b101650b8621780e30aea163a059c54f09720dec05986fc820f148c27b83ad075e049c08387c90a6a0f0a093c2ff024e0c1208ec29b06260472029c29b0626014c08ec5fd0d71014e08e8053075a00ba063c0c70dd90a3e23e844d034617ec25486f0807712f401d4233880605b43b484e1051d05ae26089030a9505662a7854d0a321302063c6a70422031c199815905c205ac11942e182da0c4c2018281057323d41a2416b862607520acc31302b218642f5816b0467240437b415988060c4c0b68281068a17cc31483d50875049e0ac81268243068400640c784220ccc063812106260754480869683ab075415c84e30fc5048606381210d21031e0638232857312f423b829503aa18c4384423384222572102c313040219ac3ee41658eea08142f840c782ca031c36441d58bb6199c2ee858d03c211dc2a0829482cb0ccc18981650dc6146c002c2010cd6152c28d8313053617f422085df03be12ec2f581af036e1c642f187bf05ea0bcc046800482cb0c4c14d85fd000e1ae405cc1a90172054e0ea800c82430ccc14083d5024104de18984bd0a9e19ac33485e10b1a1f12090c31308f60b841cf875102ca05d445d84bd09760fac2b5839f0bd210e431186270e8e17fc2a6836906ae240a05cc52301720ae409088d9060a08c41158153026e04ec02c8232866f0ae4090860b06f5075629187c9083210a402b81d50faa0dea19ac50f080214bc32f85f504e217542b38985011509062918231048209ac29e4333800e1b5a198c3ab107d0c66391858285bb02d416e834285c701d421f421187be0842170c2810eb22422108c6fb04221bb214bc1bf00190a3e28d88f10dc6097e04e896c8423084400383d30d26097c18986d684bf1bcc0b68403127a186210dc7290b0508461ef86fb0d4e001c37686d70422031e063838905960ab445a82d084231b244988313108e12f42b785dc82a7054c19b41a388de11ac0cf88bc83230aac3a14181896213aa0b5c7190e8e256a0afc1d703860032099c313061a1b4208fc22b11c900ee38f874708d2137c43740078076001c49a411d819220d2062c40f01fe197c2c1403b8df6001c283855b0076047406286ec823b0aa440e40c5800e00ec01e86e3130e2404353830d0dfa1a4c43e828102da1d2a01ec2a911be148c00586e90346047201dc6ed00761c842ad803d0d4d02ce2298496807b001c480803c80a70324029403d8dfa25dc25e86e3135a148c32385f5098a187201dc8050d4e00ec36489b107421bca01dc6a7000e240437e80b3007a1b2429186930de602d4201803b13a502ce4bb86e2807b1b2429189d3061200f404e80c5017202cc0af86b8807b0ac4291811f13a60cc403581810a1211cc01e811302661ae401685ef04ee06cc2dc820a814717542fa80a30d25057e0d4800c807b0ac429181a9023e1ed44e9806b030200f408941338d721ad4371852313a60c243ba411d834213e418283ef0761040e32f80ff8bea175405140b383661e543ba40a3813601fe03f82a10145026e138815f068605ac1a3408588121ef2041c6b50d71014e213864f0a7900ee0b6830906660cc41a1806b0bd617b403687470b561c2c09982c1058e005c27187c10c6e25242178566805710b41bf40078df602cc003802b0176032c07f8791001900ae0e688ae800f02cc00380ff0f221bb404e83d313a21b244e5869302da008e201880906d61892003c6ed000e02cc4e480230dfa041407480e707a62744349816d0806120c04187ef001a073c10e826d08ea0e7c25e83188047272437e80070166041407480e707a6120c04187ef001a008c17087d88047003c0ff80ef05ce210c0ec806d00a6073c10e802b04da02141aa886708ea0e7c25e83ed09aa00ec011408584da11d41cf84bd09aa18ec38f874708d2137c14a408385c6086c12f806b051e020c3ed800c800f1bb405989c9010a1bf408186c9056a0ba4184869302da)) (q (ReplayFast.packedGroup 6 0x90403a872d01f909061eb843f00560aac396823787ae20b41be808a84671ac4120868a80230044027421b8c5a17d444540178562148c00b41ef890612c4232416b802a1b220b2c0070cfe005433981ef02d6100c33681cb0cde001c00a86730cfe07bc0b584030cda05944a0888082cb001c00a86730cfe05940f7c309062619d415481e38e8a0b9c16582c9011e067c0e3c025001905ae003867f07aa0054003867f0ce6078c04e81c70cde07bc336816d046610b421788090c4618b431287470bea1c441a28907077e0a141ab816a83df1e0444041c783c6001c00a8673038e1ba433a81070d0211f42268461004e0d820e3c0070cfe074c0e186711102071c33641e3802a001c33981e30ee219ba0f1c015000e19fc0b28672838f05b41184165838e1ba4167867509ea041c34086f108fa12c40b28670838f075c0e18767001901f61eb80b1106201f44be402382d2008a0c9c0df0ad105d62418330802b0054376413d8a4614ea045c54b03c61532024c50f02e624b4163857b10ce02b4303827f006617ac2f685f10eb61d1c391858312661014288848700a2152421b8584802b012400a80070cf61bd437c850f0ab6022c09e8155850206dc432875b0bda126c3858723126624a42d7408b8a1e022c140813d91d21a92045c8650eb617b424d870b0e4624b4499406d8d2a1b7c207821a809300540248317062a022c036855b0e0623a4354897301c606bc0db812f0f8e197c2fa85d50c0e24aa097c0b10942126c09185ed0c0e24ac3b1856d07f219642c141238e161ef416083f91109038e28780b10fbe1e5c2b6816f0cb2160c44c8921126d022e00a8049062e0c5403680b10ab624ec1eb808b11d21ab2045c173050221943cb88630bda17bc0d7870b0b420224495406d8ab6001c33f86830802160c32f85f511d219bc4ca808b036e0cd2024c015000e19f418880070cfa156c381804911d21aa2024c61d099e17b425e870b0e461c043aa87de802f0c0404b82e8802b1bcc00380150cfe038c1848313061a1b6437182b10a460c0417f8115043e012411b86950dbe0f6405880170b32222407b4017816216ac385836b025e1a343ef83f307f6103400b84e309ce0a7c150853d0ac21264036404986120c4c36c830d0dc6148c1588301022a0c5418b80b10d7609ec09186950dbe25c43d18347036206e415085ed0e2a16ac024812e82471aec13d83d9061a1b8c291830906261b64158830102461aec17f80b1027a17b41a3816f10ce05542e9857106ba148c17f8491092a268427c83f312d5055634689670fbd04f6058836b07e6218429e40e3800e005433f813d01c61b9443988db0a360a742e5816f02c2178c3a382f5061615341f481538ad61884218413d8d2a1b7c16e83430db217ac2f687470e161a343ef84e303560a5438087cd0d5206cc1cb86ba81c70f6409585230a5204f435d817502a617b42ec80e282a704ac05885290e161c441b5868d0fbe13a414f82a103561fc41c1815500360f942b08617082504f6058827b0e0e17ac2f687470e161c4434684e90f820ea43b740e38d2a148c0ba80e30db20a6c0e3815d02de064c20c8123027a054c29e41938a4606a419b8193001a1aa4007888e838f148c1a28973032610643e441938a4606a419b8155038e0032071c6950a4605d40d487bb00aa038c0ae813d066e23840aac52303520dec19b87d500ae00320a9c0570486187a09ec41912c9038e1a2826d12e607243c3401586660c5c1898309033205cc37386e307ae02c400a813d0bda16644ca880110ce03742c881550806038a09ec52307ae02c4385871106d61a343ef883107e60ffc14c84e309ce13a429e82ff0fe2126410f801b0c6e01b61b38604802b0ccc1898309033205cc37386e30a4602c446c80150bda16643d7880101ba054c09e401586660c4c0cc817307ae02c4385871100da1a343d785ef0be616843148801002a03f20aac85d0d1504f642e86b080db06640b986e70dc60ccc184852311b2001c1eb8313016207bc03683a505de06a40ba800d001e015c16181ab0faa09ac1bd8123060204f427b819302aa0fc2161c71110621c2c29180e505860fcc1ff829909c6139c31b853d05fe181424c821f06cf12ec2c442ef8e22148c05886b105620bfc1b3817307ae0ee421f83a70c5a13e42b984951002235c177436787e614f4248835d91ae0b9a0f7c1730dce1b8c184852311b20c5418b831303de054e0d48152846f148c0ba82b10602048c4a741ef82e61b9c37185230e2202c429486b10ad60ac417f897f0d3607bc4aa8237090a17a4460433383320c460b983d701620d0c47b85eb0bda17bc27184e905360a7c15087470e161c442d0854d0fe21f7c400842f00361702166c3ff073610fa108c48103e6085a0acc4c102d608440ac4253897a24142a7821184ea10dc26941e3885e1302098c403026216ac2f6827b068d0666003867c832f113c22f4175885212d429e40e58e16209a071c0e50542038a05cc5e90b2a039200ac4e9053e0a843f880150aba163c1b388690879021e00c8633010e0d041a1862b00ee094c0cb406189ea0b32004c00900c1001e00386fa80c3120c44f4007800e00141ef8934800f1bcc37680b9000e001449a83d301de1b5c37f817508020c4c14d80e30b06194c32f865d0e32) (ReplayFast.packedGroup 6 0x144371851b0eea17ac031c7190e8e1d340f4854a80a31484155819104ca0fbc23687d7060a099c0d2402f84ee013c19d8007001e19fc1a084570bd617b424c849f094e1c643a387230de21f742c1870107ce0b540c983748007003c19d83b3002a1b2c03d81ab05a2003c19d83b3002a1b2c03d81ab0ee6027400780630e061aec19d83b3002a1b2c03d81ab009e001c33f81ff014e04ac17d8973005e000c0ae8050814f1afc34a4063801e1aec19d83b3002a1b2c03d81ab0dd21b6402780070cfe143c036812b1162029c17d800d107a015c37180630b0614b41f98499027e0504126824f04b6053a053c33b000e003c33f804f00da04ac28786bb07660054365807b03561ba436c81a901721b8a03dc33b0766003c027802b0e06143c053800f06760ecc015870300f61b8c003867f009e01b4095850f002a1b2c08a82fb0f621b6405cc2a30172018e32980630e32076c3a64115801e1aec19d83b300561c0c03d86e3000e19fc027806d0256143c00a86cb032a06fc37486d90546018c05cc5830a5a102c1fc80b90bd61c642f184890f7d02e60ff89730681018e151850f0ca6197c38c85e30e8e17d43df87eb06361f0c17a87dd0a96181c046848b07d2018a03dc33b001e013c1d9802b0e06143c03d80a78eea17b439189888123070c3db407b8676001c007867f009e0ecc015870300da1aec0d480150d9604ac17d8776809f0cec1d98015001e1b2c18686e505560c4c36c830903c5003e19d83b3002a003c364402f826a1064135802f045e0932007c33b000e02e404886e3001e029c027807b03561ba410281730335029e33781cb029a19b2007c00f0172029a007c0910dc602e403d81ab0676001c08a86750546146c16482d1055e0ab4440800d0cda003c30c85eb0e32178c3a382d70f7e0bd42d38116822b1a8c03d4091812201ea05cc07b061a024437140af8676156c47440ab89da11344e9409183561dca03dc07b06760ecc01586fe81172034164407b8802143c19d83b3002a00ac045800700f60c2418683130dc60aac055867505ce0244297866d0cba05b447940ab81560f5c0b98401101102ae20080a18632189203dc33b00f60662048c7b110f21ba2045c0070122156c4748673061a1b8c18986c105620c2417480dd0d3a1b3c200817307ae160c32f857301150246367850f000e1c9c339408b807203ea03dc50f0e4d01d61558812803b01cc36c812b0d76234447e81c50ee21b9414c82af0a36036400e86b30bd61c643a382d7052a07643808481043101ce0e686e880bb1b8c15485230fae01cc17f40518d320d12015c02b0df5013e20180ab061a05cc1eb804e805705940b9816b00a200ac1848313061a1b8c3eb811500ba02ac09840738f620244039405d8556148c17f87d712da024403988b303420b22015c17307ae00ac0558403009f1864120805c805705cc1eb80750dc6146c1a185eb0bda17bc2f985e30e8e1c442d086290b4e00ac02782d30f62027407b854505ea0bdc27482a7044a02e41dc404f82e60f5c1a185f30c5200ac28d85eb0e8e152c2d3830b059a12ec027891f0142066c0dd869e809f0f5c0b983430be618a4166827b0bda17142f580af011601ec21f804f099a08fa03ac96d013a01d40b983d704f60d142f785a101fa00d40b983d7013a17bc2d080f701c217cc31482cd005617ac3a3852300ba0fcc29e849902b101d64b6809d0556148c11d817307ae09ec1a285ed0bde17142d080fd01ee037408d807b074a028403783f30a7a1264269823d097a087c182809100ea1e0445388b303e6267a03ac0750d3d046e0b983d7013a17bc2d080f701ba17cc31482cd0bd61d1c155852300ba0fcc29e849902361e040dd825305d607cc453411b8a460fcc29e80dd00ea029c34f407585561ba41758025033e003425484af024a0dea02ec5f30c5205cc11b405182d6001c028830906260c34371852305561f5c17f805d025625b4048807301b21ac40e882c880bb0aac29182ff0fae017404880730d62213c45940738dd20094090405d85561ec411982ce80a305940b5807300ea017402840a182e6022413f833e80bb146c02e817307ae0a141a285eb0bde1d1c2d0854b09762244045c5e307ea0ffc20180af01420ed42f486050ac216a4152811b03390146371817307ae0a141a285ef0be616842dc889107e6148c29e82ab07fe100c04e80af01421ec43b882cf0436090c01985b3040601440ed85610af501d60b2816b00e60fd41ff80750a36222c2f587470b4e152c185891e80eb1b8c15584030116029c03a408b82e609141a285eb0e8e1c6404542458dc60aac2018245050201d612f878111a201d4164425f8d0a1a6c0d4888081171ec41fa83ff08060fcc0b986e30a460aac29e82cf0932086c04582d901c20562045c4e30115086e358821b0d1509163b8840307e61b8c29182ab0a7a0b3c14082438d0a1a6c10dc1a9048a07444a6800c80e7086c03942418bde17cc2d0862905c603f210dc3d702e601ee14283a510220d1203ac025071901ce0b980730dc6222c1eb85eb0be61d1c314851b0ed210b4166808a80e705cc1eb807504be086c03d80730ff1086e10d825f02e6222c11bc3d7087e00ac2f585ed0e8e1c4411b4075855605cc1eb83450bd617b42f785f30e8e1c442d08629087e)))) (q (q (q (ReplayFast.packedGroup 6 0xe2437481c70f6102e601e800109f613644da80ab01f100f600089c10002268c33e8143076600f4371830d01720a0409f41438cfa000419d813d135502e609f827b017104fe04a89870d261bec201816d057104f63ae89af0ab502e615480b9059100260e78008826b13ec39f41318a86098a037c32303bd00ee27d803a802301bc0084123839e2542090c2b303e904560c68956820f114425940998a8618aa03cc8d9109e260c006406185420b02015c27b0fc203aa009c1d300f1003e35381070dad000600083b31261000e07780990df90006001800f0056048400980030866000437f4013801e000c009802b8aa623a2009c121002600aa010c483039a23b408a8061004100ae37f86d70a1e0c4c14a866b0cca17d4391802a8027003c36486ff055212f423a896f00250486007800300f619f2009c8fd0d71000600983130001004e2878013052a198443940138162143c25e82950cd619942fa87230f7a0d040098342823f1c1422b86da801f003c353411d8b3a1b3207ac9770d79003e07a8003001e0ecc2a98805023e1b8c1b2811d08421d24264411f8a4614e429d8391095210541bd411d92ee1a5a07bc421027903d60018927001d038e15882e713a60bf4292811f11ad03660b0888c818b0a0442c40878de2162c236407984be20f2007c00f00e30ecc402406d8932132c23e844d11061bc2017c16f0c0e00cc2f785a10b7221c407a401391320fe413a8161005d00062878315062e000414288670ad61884009864d0f8e194c3a3843110dd00be32682850afe16fc13d89230bee194c32f8449091a1754113829f0d19004e05883f9005e2132000c317062a02c425e850f00020dc420584a10f7a14c4332839d02a621ba000c317062a038c058806d02de0d1c2f685ef0e4604743de85a11242000400983f90aca257c07a406d862e0c5407184bd0a1e219c0178925093611d4463402f81620fe4297865f0cb21754308868d077a006c31b402b8a1e226418987d1061e0d0c2978921050a058449b400f805e003c3568705020e1b72007c02f0a1e00ac34f86ab06260a5433586650bea17542f0872301d61924342800f0d3a20ac31983430e26050c043400f8712003c16482d1055a0eea015c02f01ee143c140802b0db61b34189829b0402187426784570cbe17b425d84a10a5e1c2c1fc882b058226a4302402b8502041c23b84bd0d82133c4638315062e036408380c50d1612f423b82810a1e000c33a83e1030a01b42f585ed0be21d1c391860110de00ac297406d8502231c250849b018a000c219834700da01e403884d50c8e18f446e85bd0c0a082c0db85af014a047207bc50f050203dc36d81210d0202ac09186bd025f128c22b412383a60b444a088a682430a0428787d108ae17b425187230d7a19240e981f90d2d03de0838477097a25bc35889770dc6023e15586c2805f00bc04786ad0d56143c090869d01620f6439a840b07f204bc332887d052a1b8c18482b105d2037407b8122825f0f6439a840b016215441ac811c81ef0c5c19e89230b3e03da091c475097a143c463849b0246249422d412382de00d441d408f805e0b4c04787050a1e0a0405580f90d9a02c41ec847b00721e1439a81b7035e102c08e85ed0b6e09c430e8607114904763918921024503e637487b10386229a047c02f050212b437186ff056212f423b82810a1e02ac4b78895023a023c05884cf06120ba417380dd03b203e2047c477097a25bc35781a90a1e0ac414088c7024a1264184808f05cd047628780ab05021a2426788c7062a0c5c06cc0e3036e06bc09740ab8e821c94324402f8d4e00bc37f406d850209c430e8347062e05da017c02f0df9019e14080eb0366258432f402f805e000c1408477097a12b4371806d01560f8415884bd08ee0a042878003024a231c18484a305ce1ae406c81850352212c08981fb13a6019c115825d0a4e011406dc39306f5036636480c50d2502ae15882810ce60314267866d118e0c2424c84a305ce19c40d4808f909607ec4e9822b04ba149c125805906f501b614084ad0dc600bc25e84770502143c1d98125118e0c2424c84a300da1ae436480c50d2606a44e5406d85620ba404780db004e00940558462805f047445781d3005e1ab4355869b01b211d44c5402f823a22bc0eb81d303860aa4017806d0e0a00344bb80e70c361b8a036c00300da0f842848473050212f446384a30d710496140845a823b047435686ab024312f406c8475118e09ec08d411d855200bc06580bb1282003208dc2a9022f1b0c35c402f8d061a041408477097a00bc4634115923623b206cc2a9094621fa05cc77b001d029e0208112812b154c3fb407b87c224d2036c00300a30f84059404f83221dcc4b68095038d00be36184a30ce100ae26a842b07e60e5200ec4a31215003e473869b03a20a5a001c00f00061aa419d83b3002a1b2c003801d009e00bc381802b035619fc0e586e905a21dcc16486df0db21b8c15780d904f612b41a187010bd6120438c898f123500be027800f00061aa419d83b3002a1b2c003867f039601b200ec33b0766005400786cb00061aa435d81c5000e19fc3c088d10dd20474099801c8007003c03d8003035a06d419d83b3002a1b2c0d586e90db2013c0ff802f0e06041c38086f108fa113425484af06f6) (ReplayFast.packedGroup 6 0x18742ef85eb0bda06bc0db85e30e8e1c2c17a87dd0e56052c1f4809f0abd00ae186803c8023000c1ee8013002224042a1802b007a01e4355402b80060f7400280130022240402e84330626013436d401187ba240400283dd002200ac017841d024200f435e81a90f76030402a8189075e034c0a0403d8a1e0494353402f805e1aac0338696805f143c0928295007a1a12008c05d05620f742198005062e0c54017812b00a6014435580110d79017623a847b0d55014625e896f0d7100be18482d3009a1aac34b828101521d0401785ed10ce1c2c03f404d862a150c1d9850f097a01342f585ed0e3e1d1c385872310de1f1c2c1892109420f9c30284110b6202a416084e7053e11a403f81e6809b1a9c25e850f0502181c46384a1093603fc492865f0cd6160c1f3886e8027000c1ee893500060f7400280130dc60134028869d120225dc3664051861a0f7428780510d3e0174355847d089a018c2f587d10d6609ec342806d0d3501761868295095a19ac13d85f50d361acc0e988330d090146186805d00a101b60e9883280c713f4031405d85020d042f785f10b721804140844d08fa00e423d805d0b7501462be897700f1013600986e3061a000c1ee800501de014434e87ed007225dc23d83410d9a17bc2f8847d089a16e4300804d00bb08240d581d9010d0146284890108e60144178813c80a32404371805105e203d2028c30d047604fa009c003000a038c1ee80130d3a1b04480811c80270f74009847d089a0174028869b0d3e09ec097405187ba11f4226805d0502014435884fd00d9017615581d30eee11841e283c9024213e2028c467094600ac1408313007211ec02e868b02ce1d0440a85ef0be206b42dc86010412135c1d1805080bb24e44bd88328027143c2be805d0d561a7c25e83130a9619ac2fa87d1068609ec0b380130d350176155850f0502017408386bd0db600e423d81d30eee1f4406b80c30bde00342dc822d08a21822083c59d024a1ac4184877701ae030c006884f020e250a02ec2810946017408f40e380061b241ee82b10a1224040478473027a038c0ec82e7061204fe287812500561af2071c00500720a0410485b90bde1d04071413d8d56263434d41378a86005207fc5f50baa181c43380f9925a16bc04f88568137059c054892f107203f40db809a81c7225402e80f8812f025c071405386120c3402986e281f70f6c0b980390ba615b43f485ef02ae03ec303809f0605026e2d086370bde026a029c05301fd034e069800c82670cfc07d40ff8352030206dc2810b0e202c39c40c1883a1d7c48880c10019033e154874505d60c240ec83430e2e081a066c3db0df5026616882c9055a2202001c0030de501ee33585e1013101c61af80cd07a1019e287854301fe197c33587c70a5e0ff42a58385090e04dc3024051862a07aa002c005067619f40338935000a19f4038805080f30a0437e806d0dad01463648543067601440034071800a19f403d86c90a860cec00380710aa61c82038c6ff0d4e001433e807b0d920cec03380cf0a86143c19d8007097a167423b812512de036c18481330d620484038868b030a01e2067c6c90676019c0678756824313bc2928527023310941e540cf88ce11cc19d850f0a86001c25e812512ee25bc18486e305620ba417380e704c21ae4067811907e6107429780a38146197a08cc3cd079603241ad845912860c1a036c50f06261f442f585ef0e8e16e42a584b900da115a081c27704fe08a206dc50f07e6107429781030d15033e27984ef00a60c1a03dc33b000a19f403380cf0a86001c000807b0daa036c37c85530eda1bdc08c84830a1504662ce86a481b7150c000833b000e036c49a86a481b7143c1898543000210cc0ea407b8a86000419d8007012a1be4287807b135e142435286f708e625dc25e81250dc225bc038830905621adc34882e905ce212c0c281a901ce09840fd85a5001a097406d40cf800a031e00186c680cf0f844e08006802311ec140850f094606cc41180670b8e0e6400840718502231c24d84a101fe191c32f84d507fa0e8c49240058cfa01c419d8121000a031c067800709fa15f44ce869e819f0f7c04a89350d59031e067850f0a520f7c19d813d023224d435587ab019e031c48783cd0d360fcc041411982660c4c15587b30d3d001633e8071067607fc08c813f1346001209fc0950dba16744d78704823319f409080cf0a520f7c038833b023204f436d8313079e243c14081d703861af41a0800d094617b44a580bc823319f409083df00e204fc287859d050211dc08c890f04a104fe067896d02650486001867d00e2048417086a482431b5419d84fd000e04844d786f68243167436a40718cfa000c03840c587ba265a05cc9d10a0d01c63d880cf0de5017623b898c8007000c4e080008007000c05c403d8e6e201a001c071000600f400084db09f6017406288750dbe04843e686a90d0a0f641cf87fb0806183a090c6df0d561c0434b88cd07ae100c11886bc818b154c28286a7090226aa02ec309061a0172038c0710173268c00040718006000405c89ab089a250402740038002150c00184fb00e21b32001c0010006268a055c8b70d15000e1d988050156000427d803d00061aaa05cc6e3061a031401e40ab817200f400084d901de1bfc09080ab0d26)) (q (ReplayFast.packedGroup 6 0x4c423183db035601220a7c279036621b4401414d8de61554390867c829712fc13784d4828f049c2834143826214fa029c51b00a5019e28d8066813711e404d403788f600da02cc4fd00b104fe21983e2827b063c37d413782fe1bea099c4150df504c620f86fa825f108437d412d87c21bea095c5590df5049e1ee86fa824b062c37d41238aae1bea03cc1c900f104863b2811f80021bb2031c31d00c504064db81f102021e3a053c18d014d0456154878f022a26dc19682e50215047609188928017033c39e800a82330ebc0af8760803b09e400e400b801608b40d48126821f028c066846081df140407740058a1e001203cc0790df9000e23380028027119c009406380c61bf2083c2110df9002623380088207119c4e940ff83461bf207dc9bb0df903e62eb86fc81ef26e437e40f5933a1bf202fc05f0df903be2fd86fc81c71e7c37e40dd91f61bf206dc8bf0df903663e986fc81af1bc437e40d58f9e1bf2069c1f70df9033e22a86fc819b11f437e40c789021bf2062c4670e5d030e23381fc818311bc37e40af88d61bf2051c44d0df9027e3ae86fc813700e4428409987b21cd204bc3a50506135a021c04700860dea04ac353069e0a44194403d8aaa1e3200cc1ed0031003e14e82f8800b00f400280ad001d02364e182d080ff1dec0af894100fd022e1a9834f065e1e0a043c4a30ca901fe45182d0805b00b41b7404982d20122030c09f00c101e622687f280db005415f4037806e01a6141820880b3146c44d402b8a4a00aa02bc1a900b2015402b8329001a180c2d2864080cf0c8417a814b0a990196133821480bb154c09b40038552000c42a40078a86001a029c31f05e6095c2a5401789da147c290842506f6108c257801708ba140429f4007812a001a028c71f0e3212f423b81e10e6501362a4854f04aa240a01ec511126500c60a8810e805f0f044ac40218956065a00dc1c10e2500660de8216800b18dc160809f0009005614d829d0da1000e00181fa802315e422f400f83720b1a002c5610c6e06c415f400385522154034826710a61d12000c00f0006000400a8011000a006400d86e30d9200bc37d86d7004205cc09881d908fd00be3e680218df61bf4467888a8037006c364833b0dae00bc010891508fe076438d402f83de07243fe835b02ea00f200dc4830f9a142400d802186761bec37e891502e60e7c23a84bd1335006e0f783c70ff900660008483000600442a983dd0a05003e0008003002a00140778021039a07643b980990dc6003c36b874d0e3217ac4038692801f23bc0174001802a004400280010dc61a9c0078019019a00e44e0851b0d921bec14e817311161f9c2f585ef0bc61d1c2d082f50a9a169c0ab803107d20234054855f028e076c0984019801e154c00183dd08361db400b85cf093212c4028401789de147c2908118801f013400180cd08f6006406a87b1001d000635380170002014c364828108f600e437d8173073e036c2228547101e266c00d809f035e12f41b140538a46154c1ee85cf03021db424c805188f60a041a085ef0be216e430085bb09a212f446586cc802f0aac0778003002e003e147800e803300e436f8281101e0d1409985ef0be616842dc862901fa230c10480190dae01941d185810df61a4c096843e809b031400140498152207a01ec41706f5005e37487b110aa067c4e2401580220014184830d0626005c37140018002150c063400180020cec35286c7002a154c07b81810d221adc0b380a910d5005e07780170dad004e158809705d1004637f8011015e004a017c1cd138a22ba009c01100260cec4ae40138022000c287800507a6004c371830d005e268c353803d08fa113423581a309721bc42a58499122500f618686fb111617ac38c86d7113a1bf2017c6a7061a143c017847d089a11ac25c803d0092150c2a5866b0bea175413883430e561f2c49f80d880930c3437d8173111617ac2f785e30e8e16842dc86c90a96153c34982a909ba10bc04580390f861ae44618221044a088c081402f861a00bc37d8173111617bc2d086fd0d92055c23c8039013a1f9c45780dd0356033a009c013009a11f4226846b034622fc22f84610ec20adc024404d8026003e4d1800f0df9012624784f90057149c21240138a1e004c2a1802b0d4e00bc23e844d08d612e42a5866b0bea1754138834301f20362017c5430a1e1bec44586fd0bd617b43a3870b0e46152c07c84c3126500ae1e986a700561bec18a83170a860b4c28780fb02aa0122015c12b0056243405186a680571aa401c809a8027004c23e844d08d612e4015803d005e1a4a01ec50f02ce0d0c2f585ed0e8e1c8c2a585f90df500ae1e98309007a00bc1e986890d0a023c3a2802b0d0d00f609586a70d92023c3a286b9005703740154013805e004c1e986df0d260d0c2f585ed0bde17cc39185a10b7218a4026803d0d51013628789ab0e8e152c3ee84090a6610fc37e848712920db201ec6cb0072023c4e388c28027004c017c6c90562206a009c30907a600bc3448685112a09dc009402f8dbe0c2401e802e8027004c06e87450d9100f648686a70d92197c01c89a50e8900be36586a90e8a023c06e86bb005709dc009c6df007220ea008c00307ba24d4009800307ba001400886e312020a7418685430a1e00bc095802b0d56) (ReplayFast.packedGroup 6 0x1c4403e80e480ef028c06680c1015e036c13484c7091e0242038c12f0d25016e0bd869280ab0154349405781a21a4a025c1870d2501162138692808302fc349400b856e002a01fc0cd010900f627d80d8804b13fc39d401f804a007a016c1330246058a007c0a9016200f4349400988321a4a000c07f00121b2400089c1007e047c2aa812d03fe00b41d98931000e041c25e847704f206cc47c863b0c8e19142f1871f0e8e175406c80e710821b5c00781030dc5003e1cf829d00ce0c2c16280b7016a02942b48561001e17a41ba856706ae12940258386807f00240168001025a0ecc49886ff080212f41e985830cb619743008629122e23e4065843880130004016811f076624c435384830a0a04b41d9812100121bfc251875280130094004848302b204140b58339043a114408480c304ce0d2a000c03f00020104376403f805a0ecc498802d007e0ecc4d884fb0802143c00084bd0ea60e7c23a84a30942126c3b5842f01421ea42c186530cb61d1c300829509aa09541398077050d00fe37f8849023d00b601686f2806305641a9402d80021bb401683df109100b637f89d1023e00b4379812b0e4100b605c86f30a52110c018850f0d4e02cc016886f0cca19a43918601122e128c48686930192060c089858307e601c40b08044805b02cc23b84bd0a1e00fc016852b0cb61804195402d881203f421b84350d260d543dc80c9030618fc08985ff005900fe25184a1093609cc01f890d0d26032408681830b060fcc09d81410efa015c094403f88ee12f415e865a8063009401880f70a1e14ac04580f4806300941f9840901fa02f434980c903060434053803101da194401f815b027205b41c7805a81fb0fcc20483d101921a4a034c007024d01460928692809b12640ab4037897a143c2a1829b03c2014403482db026a16d431d86530bb61124192803711f2040433382730099032e24d8980813f06bc414409d8c5e245a047c12b11d1021605180b3013e03bc07c80d68103143c088406587b6166c07e405d81520212013c065004e01742838081027d0236136874710be0d32013c027011e046c046408f80ca009c047811b0da9023e2aa808f004e017415d811b0dba04f40a38773022d023e0408027023619d2046c0010da5020645c80cb0101009e0b980270103050c046800c804f020445c8065004e054c06880cb0cda19ec0a486830f26194c3a3831d0cee043a040c08d010202740474117915a1b8a04ec153059222e4013815300ba0f5c068809d09ea118c24c81550dfe1004289862511561a4a047c0650de5023615781168103050c0064065828e1dfc046405d80021bb445c816f00ba027c0a3808f0dd21b8c35388a90dad01760a8813702b20d4c02e808100c905ce04786e282df04ac08f416d93261ae2005c00b0d7101e603c86b8812b025435c405780ae1ae2010c0210d71023e04786b882d7246435c41678c961ae20b2c2890d7105862bb86b880ab015435c415d847612da0acc28d0d71016e11d805a82af092435c415589621ae20a9c1d10d7105460e286b882070c9c0814107820e1ae20a7c2470d7105262aa8148829b0cb41a64149800219e20a3c1d30d71050e3cc86b8824f1f2435c40938256024a088c4a30c25042e10486a111f1041e0038778820b072435c408d8e9e0232080c405112d036622580d881f70d4435c40f9891e02ba07bc4990946031606286b881d304ac0a340bb817610fa073c42d11fd02ee1f3843c807b00f429489470175003e14e8373044a147400782f30292157a01ec6ed084e00f2031c51b00c5038e204882081b307743d0406983c201a2063c0cd01c502ee00385390a7610644304093824e140a045c65b0c02245a02cc49d0ec5009601280e70116073c0de800c808304ac28340258f1e26dc020811107a601041ef802502590106045820d00820cb417640258f1e26dc08586f30f4e1b8c3c889cb0d26146c201808b004a06ac063800d0176024c23a80590d91022e06c808b0286040206cc93501b20cb41a4804101ed036606c80e9020a1e0c07bc5010439036617480d901ee085408082df069503de3c1817d01b203a40858293041e13d44de88c881b30ad41598178818f03ec08380c70082084c07c80d8818f031c07b4143851626da09ec0ab0d8104862808120822b06dc05687ac818b0a3424181c90492085c06280d680d3150c41b4033806601a205dc0bb01ce0452001c7b11282000a098c1310a6d04de1a6834f026e1e0a02ec137027a01aa024c0a9029d011e15484f8800f001c00bc4830241001e00086ed029a001c0e181d70b46005c290851f0aaa141c1bd800d02861dec09f40078002005c00386c700921baa003c001008e1b1400b805d0b4614fc28f852106f6000413581310d1e008c0038678808f168c3fa801709da011c22e838b0021011e36485230dc6168c3fa814d0356148428f850d09e211cc06681510262011a0a8c3f307aa01644d3869280b30a742a180b5058a172c2e9871f0e8e15c41dc84e5097a11a402c829503b21ffc36b41438246050a0a6c5210a3e0edc00b814d00ba148428f84ed08c614fc1c5837a80bb155402e402387b202d4011414d8002148428f84ed102e21841bd86c508c60e2c3fa4049829a148428f84ed06f61a94257855512a61a4401c87f50716))) (q (q (ReplayFast.packedGroup 5 0x1bfc287839f08ea018c33e83db00ba0134353803900261b8c462849b007a172c32987cb035e006a01ec00b053a12f42a1871f0e8e00f4073830b0b4e1d8c1ba8171132220e2009c01300150136241805b02b204142e4801f004208e402688c480270c9c009401b8e560fdc490899106e9005636486d7002a01a400d867c80d30054364867d07b601843858723000a1bfc0038555016500563648015073e19f41ed805d0dfe019e2aa8106802b005437f80670cf900ee00581e1097a0a6c38f803b08920092031c00b0a1e0404250808a8077002c01d854300c609cc0db884480cf002c1ed8475073e1b2428784bd0dae0a6c46284990936128406286a700720784475806f006e0c9401987131072172c0b880f3007500ce06f8543015a03c403185970b6a188c05d803280c7002c25e871f0e8e00f4073870e808b0114023405d80ba18940714061801611d4312863d0cca002c27d84bd01ce0e7c48b84d50296129424e827d120a1d8c07981451211016624c88c48037002c23a839f097a0a6c0b480a907b613ec389801b1072172c2e985d101c200d43a386290c02039c20387b90296016202fc4a31189000e00580730005014e454800a808f251400540458cc21caa008c6f9010e19ea005c0cd0016028c2828509015e03bc1bb848f002101061578041059500fe00384af026100be091800700e214ea015c123020d00a6409811d0ee1002e000800a802b0114034400b823e002c00380cd014608d400a85550a0603fc06d80c10ec20282005c015001619f200ac0cd01461414284803f015e03bc0358379091e02440178029119226ca005c00b002a033405180f9019a00ac051815d06b6014a015c0cd014603740528508802b002c06680a301ae03fc06b80c7005206ac06680470d92028c06e80d50a1225e405780ef06f2124c4d9829901021bfa005c0cd014601e400a800b0056014e07f810e802b1b8c28d80470d9201dc06680a3002a1b7418e805e802b1b2400a86e3023e01e424c80cd0126150c38680630ca6197c32d869f0bc61d1c2ea860108f6014c033806100d9002e03c80cd0146002c06d4063819a028c38680630ca501e6082803e80ef033405180d700f203fa023c0cd00ee142408c806b008d01860308097114101de01f81cd00ed01ae05180c1015e034c04240338ec6029c0ed803280b70c9c02d816680ab0154196405b92aa015e02d806a801b015c00640b3808a14ea04cc40f013102560288094814f1d8c38780df12c5012e07d805b009605940a6406b809601aa052c0af091e03ba023c0a3008d028606781a68123033407c80c6810b124c263407d8162) (ReplayFast.packedGroup 4 0x2600580090812003404184a301150036013800480130014020894102be00341684005800219f4004800502561b2400786ff005e012447486a6801f002c0048475000a04ac28784a301d6242c0468652801319f4002802b0dfe1b24007800901321bca004c67d000a04ac02586d70022001409580530011004636480050256012c0288031001e1a7c35280b1008a0022007c00501d1002604a86e2800b19f400780050d9200240118049002208d4352400980160e7c23a80130dfe001c2aa853b08e20e44004837a8027002c25e850f00bd003e33e80670dfe001400783db0d920e7c02e80150de6145400986e2802b120c02d8159020a007c00c802100ae08e40b38055029d003e03386ff00160f6c3648475073e12f42a1850f00c6003c00a801708021d4c3b5849b00160f6c25e827300fa18f447c40178016018c00b850f07b611d436a8037053601bc06f803b0b2e16d42e580890136045404f40178016143c1ed8475073e12f405886d5006e0a6c03780e10066112424d809d00490056005850f07b60e7c25e85430d3e1a9405884010ea61dac24d842f085a17dc00a80f304b2221c0f2807a802b05c401a8064801f016406240058d920cec00a867d07b601843858723000a1bfc0078017058e06cc3534015801600543648067097a)) (q (ReplayFast.packedGroup 2 0xb4021400f801611dc0f084bd09f60014007802704f2250447c863b0e3e1d1c2348047088e013c371400f801611dc0f08683004e00e413c810a801b1a9c047800b000a1a9c03a86e3008e19a43008917093200340038998801b002400286a711a600a2004c00b001211dc002801d004d0026004808f0d4d) (q (ReplayFast.packedGroup 1 0x12003c00b097a0024002800d015619d436e80270aaa11d400388e90a7611c41c8869f11c60dec13c86f310f600b2006c009001a003c37f8123007e) (ReplayFast.packedGroup 0 0x47c000800700060012003c00700fe))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h36 h43 h50 h56 h58 h60 h63 h64 h92 h94 h100 h107 h114 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z971,Z2341,Z3656⟩,⟨(R u71 Z365 71),(R u56 Z1200 56),(R u124 Z2682 124),Z3955⟩,⟨Z577,(R Z1496 u94 94),(R u124 Z3095 124),Z4148⟩,⟨Z795,(R u37 Z1909 37),Z3385,Z795⟩⟩,⟨⟨(R u65 Z65 65),Z1025,Z2371,Z3757⟩,⟨Z444,(R u57 Z1245 57),(R u56 Z2767 56),Z3983⟩,⟨Z631,(R u63 Z1569 63),(R u121 Z3137 121),Z631⟩,⟨(R u65 Z843 65),(R u36 Z2029 36),Z3439,(R u65 Z843 65)⟩⟩,⟨⟨Z184,Z1109,Z2483,Z3829⟩,⟨Z473,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 (R u56 Z2815 56) 63),Z4017⟩,⟨(R Z704 u94 94),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u63 Z3225 63),(R Z704 u94 94)⟩,⟨(R u114 Z897 114),Z2145,Z3522,(R u114 Z897 114)⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1167 71),(R (R u114 Z2591 114) u122 122),Z3880⟩,⟨Z499,Z1381,(R u57 Z2924 57),Z4056⟩,⟨Z764,(R (R Z1760 u97 97) u100 100),Z3322,Z764⟩,⟨Z926,(R u124 Z2268 124),Z3579,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z995 u28 28),Z2345,Z3670⟩,⟨(R u1 Z392 1),Z1210,(R u37 Z2710 37),Z3962⟩,⟨Z590,Z1553,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z590⟩,⟨Z799,(R u101 Z1934 101),Z3393,Z799⟩⟩,⟨⟨(R u65 Z71 65),(R Z1046 u5 5),Z2375,Z3762⟩,⟨Z452,(R u121 Z1265 121),(R u114 Z2784 114),Z3992⟩,⟨(R Z651 u69 69),Z1581,Z3158,(R Z651 u69 69)⟩,⟨Z859,(R u57 Z2070 57),Z3449,Z859⟩⟩,⟨⟨Z261,(R Z1124 u94 94),(R u57 Z2499 57),Z3833⟩,⟨Z479,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z4026 u43 43) u107 107)⟩,⟨(R u7 Z719 7),Z1641,(R (R u63 Z3232 63) u64 64),(R u7 Z719 7)⟩,⟨(R u114 Z903 114),Z2161,Z3545,(R u114 Z903 114)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1174 71),Z2616,Z3884⟩,⟨Z525,(R (R Z1390 u92 92) u123 123),(R u57 Z2928 57),Z4063⟩,⟨Z771,(R u36 Z1839 36),Z3327,Z771⟩,⟨(R Z940 u3 3),(R u37 Z2291 37),Z3613,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1006,Z2351,Z3710⟩,⟨(R u65 Z418 65),Z1222,(R u101 Z2736 101),Z3971⟩,⟨(R Z597 u92 92),Z1559,(R u57 Z3110 57),(R Z597 u92 92)⟩,⟨Z808,(R u101 Z1939 101),Z3425,Z808⟩⟩,⟨⟨(R u36 Z156 36),Z1058,(R (R Z2404 u39 39) u43 43),Z3787⟩,⟨Z456,(R u121 Z1274 121),(R u114 Z2797 114),Z4000⟩,⟨(R Z675 u30 30),Z1590,(R (R Z3182 u30 30) u64 64),(R Z675 u30 30)⟩,⟨Z869,(R (R Z2112 u97 97) u107 107),Z3501,Z869⟩⟩,⟨⟨(R Z272 u5 5),(R u7 Z1132 7),(R u121 (R u114 Z2523 114) 121),Z3868⟩,⟨Z483,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R u56 Z2881 56) u64 64),Z4034⟩,⟨(R u71 Z736 71),(R Z1657 u92 92),(R (R u63 Z3236 63) u64 64),(R u71 Z736 71)⟩,⟨Z907,(R Z2169 u122 122),Z3568,Z907⟩⟩,⟨⟨(R u7 Z339 7),Z1187,(R (R Z2645 u99 99) u123 123),Z3941⟩,⟨Z547,(R Z1468 u30 30),(R u121 Z2941 121),Z4077⟩,⟨Z776,(R u37 Z1875 37),Z3337,Z776⟩,⟨Z948,Z2325,Z3617,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1020 u92 92),Z2365,Z3746⟩,⟨(R u65 Z428 65),Z1235,Z2753,Z3978⟩,⟨Z605,Z1564,(R u63 (R u57 Z3117 57) 63),Z605⟩,⟨(R u1 Z817 1),(R u56 (R u36 Z2023 36) 56),Z3433,(R u1 Z817 1)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1075 u69 69),(R Z2456 u64 64),Z3823⟩,⟨Z467,(R u121 Z1280 121),Z2806,(R (R Z4009 u43 43) u107 107)⟩,⟨Z700,(R Z1605 u127 127),(R (R Z3206 u94 94) u122 122),Z700⟩,⟨Z881,(R Z2140 u58 58),Z3510,Z881⟩⟩,⟨⟨Z293,(R u7 Z1148 7),(R u114 Z2570 114),Z3876⟩,⟨Z488,(R Z1364 u28 28),(R u57 Z2919 57),Z4043⟩,⟨(R u71 Z745 71),(R u36 Z1727 36),(R u124 Z3309 124),(R u71 Z745 71)⟩,⟨Z917,(R u36 Z2238 36),Z3574,Z917⟩⟩,⟨⟨(R u7 Z343 7),(R u56 Z1195 56),(R u36 Z2657 36),Z3945⟩,⟨(R Z570 u28 28),(R Z1472 u30 30),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4138⟩,⟨Z785,(R u101 Z1901 101),Z3372,Z785⟩,⟨(R Z964 u67 67),Z2335,Z3651,(R Z964 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z991 u28 28),Z2342,Z3663⟩,⟨(R u71 Z366 71),(R u56 Z1201 56),(R u124 (R u114 Z2688 114) 124),Z3958⟩,⟨Z579,(R Z1497 u94 94),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4151⟩,⟨Z796,(R u37 Z1910 37),Z3386,Z796⟩⟩,⟨⟨(R u65 Z67 65),Z1028,Z2372,Z3758⟩,⟨Z446,(R u57 Z1248 57),(R u56 Z2768 56),Z3984⟩,⟨Z635,(R u63 Z1571 63),(R u121 Z3138 121),Z635⟩,⟨(R u65 Z847 65),(R u56 (R u36 Z2030 36) 56),Z3443,(R u65 Z847 65)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1112,Z2484,Z3830⟩,⟨Z476,(R (R Z1312 u28 28) u58 58),(R u63 Z2817 63),Z4018⟩,⟨(R u7 Z710 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u63 Z3228 63),(R u7 Z710 7)⟩,⟨(R u114 Z899 114),Z2148,Z3524,(R u114 Z899 114)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1169 71),(R (R u114 Z2592 114) u122 122),Z3881⟩,⟨(R (R Z515 u3 3) u43 43),Z1384,(R u57 Z2925 57),(R (R Z4057 u43 43) u107 107)⟩,⟨Z765,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3323,Z765⟩,⟨Z928,(R (R Z2271 u100 100) u107 107),Z3589,Z928⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z996 u28 28),Z2346,Z3677⟩,⟨(R u1 Z395 1),Z1213,(R u37 Z2716 37),Z3963⟩,⟨(R Z593 u92 92),Z1554,(R u124 (R (R Z3104 u92 92) u122 122) 124),(R Z593 u92 92)⟩,⟨Z800,(R u101 Z1936 101),Z3395,Z800⟩⟩,⟨⟨Z87,Z1051,Z2382,Z3763⟩,⟨Z453,(R u121 Z1268 121),(R u114 Z2786 114),Z3994⟩,⟨Z652,Z1582,(R (R Z3179 u58 58) u64 64),Z652⟩,⟨Z864,(R u57 Z2074 57),Z3452,Z864⟩⟩,⟨⟨Z263,(R Z1126 u94 94),(R u57 Z2503 57),Z3854⟩,⟨Z480,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u56 Z2860 56),Z4027⟩,⟨(R u7 Z720 7),(R (R Z1653 u92 92) u94 94),(R (R u63 Z3233 63) u64 64),(R u7 Z720 7)⟩,⟨Z904,(R Z2164 u122 122),Z3563,Z904⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1175 71),(R (R Z2641 u99 99) u123 123),Z3886⟩,⟨(R (R Z541 u67 67) u107 107),(R (R Z1391 u92 92) u123 123),(R (R u57 Z2929 57) u58 58),Z4070⟩,⟨Z772,(R u36 Z1842 36),Z3328,Z772⟩,⟨(R Z943 u3 3),(R u37 Z2296 37),Z3614,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1012,Z2353,Z3713⟩,⟨(R u65 Z421 65),Z1225,(R u101 Z2740 101),(R (R Z3972 u43 43) u107 107)⟩,⟨(R Z598 u92 92),(R u63 Z1560 63),(R u57 Z3111 57),(R Z598 u92 92)⟩,⟨Z809,(R u101 Z1940 101),Z3427,Z809⟩⟩,⟨⟨Z158,Z1060,Z2435,Z3789⟩,⟨Z457,(R u121 Z1276 121),(R u114 Z2798 114),Z4001⟩,⟨(R Z678 u30 30),Z1591,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z678 u30 30)⟩,⟨Z875,Z2117,Z3503,Z875⟩⟩,⟨⟨Z284,(R u7 Z1135 7),(R u121 Z2525 121),Z3873⟩,⟨Z484,Z1341,(R (R u56 Z2883 56) u64 64),Z4035⟩,⟨(R u71 Z739 71),(R (R Z1658 u92 92) u94 94),(R u124 Z3302 124),(R u71 Z739 71)⟩,⟨(R u114 Z908 114),Z2223,Z3569,(R u114 Z908 114)⟩⟩,⟨⟨(R u7 Z340 7),(R u56 Z1189 56),Z2647,Z3942⟩,⟨Z551,(R Z1469 u30 30),(R u121 Z2942 121),(R (R Z4132 u43 43) u107 107)⟩,⟨Z777,(R u37 Z1885 37),Z3339,Z777⟩,⟨Z952,Z2329,Z3618,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1021 u92 92),Z2367,Z3752⟩,⟨Z436,(R u57 Z1239 57),(R u56 Z2755 56),Z3980⟩,⟨(R Z621 u5 5),Z1565,(R u63 (R u57 Z3118 57) 63),(R Z621 u5 5)⟩,⟨(R u1 Z823 1),(R u56 Z2025 56),Z3434,(R u1 Z823 1)⟩⟩,⟨⟨(R Z162 u3 3),Z1076,(R Z2458 u64 64),Z3826⟩,⟨Z469,Z1288,(R u63 (R u56 Z2808 56) 63),Z4010⟩,⟨(R Z701 u94 94),Z1606,(R (R Z3207 u94 94) u122 122),(R Z701 u94 94)⟩,⟨Z892,(R Z2141 u58 58),Z3512,Z892⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1158 71),(R u114 Z2580 114),Z3877⟩,⟨Z490,(R Z1365 u28 28),(R u57 Z2921 57),Z4045⟩,⟨(R u71 Z748 71),(R u114 Z1755 114),(R (R Z3314 u120 120) u127 127),(R u71 Z748 71)⟩,⟨Z919,(R u36 Z2241 36),Z3575,Z919⟩⟩,⟨⟨(R u7 Z344 7),(R u56 Z1197 56),(R u56 (R u36 Z2666 36) 56),Z3951⟩,⟨(R Z571 u28 28),Z1473,(R u63 (R u57 Z3010 57) 63),(R (R Z4140 u43 43) u107 107)⟩,⟨Z787,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3375,Z787⟩,⟨(R Z966 u67 67),Z2336,Z3652,(R Z966 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z992 u28 28),Z2343,Z3665⟩,⟨(R u71 Z368 71),(R u56 Z1202 56),Z2700,Z3960⟩,⟨Z581,(R Z1498 u94 94),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4160⟩,⟨Z797,(R u37 Z1913 37),Z3388,Z797⟩⟩,⟨⟨(R u65 Z69 65),Z1032,Z2373,Z3759⟩,⟨Z450,(R u57 Z1253 57),(R u56 Z2769 56),Z3990⟩,⟨Z644,(R u63 Z1572 63),(R u121 Z3149 121),Z644⟩,⟨(R u65 Z849 65),(R u56 Z2031 56),Z3445,(R u65 Z849 65)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1121,Z2485,Z3831⟩,⟨Z477,(R (R Z1313 u30 30) u58 58),(R u63 Z2824 63),Z4019⟩,⟨(R u7 Z713 7),(R (R Z1631 u28 28) u64 64),(R u63 Z3230 63),(R u7 Z713 7)⟩,⟨Z901,Z2152,Z3528,Z901⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1171 71),(R (R u114 Z2593 114) u122 122),Z3882⟩,⟨(R (R Z519 u3 3) u43 43),(R Z1388 u92 92),(R u57 Z2926 57),Z4058⟩,⟨Z768,(R u36 Z1830 36),Z3324,Z768⟩,⟨Z935,Z2276,Z3591,Z935⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z999,Z2347,Z3707⟩,⟨(R u1 Z398 1),Z1219,Z2722,Z3964⟩,⟨(R Z595 u92 92),(R u63 Z1557 63),Z3105,(R Z595 u92 92)⟩,⟨Z801,(R u101 Z1937 101),Z3397,Z801⟩⟩,⟨⟨Z141,Z1054,(R u63 Z2385 63),Z3764⟩,⟨Z454,(R u121 Z1270 121),Z2788,Z3997⟩,⟨Z670,Z1584,(R (R (R Z3180 u30 30) u58 58) u64 64),Z670⟩,⟨Z865,(R u121 Z2096 121),Z3458,Z865⟩⟩,⟨⟨Z264,(R Z1127 u94 94),(R u121 (R u114 Z2516 114) 121),Z3861⟩,⟨Z481,(R (R Z1338 u92 92) u122 122),(R u56 Z2862 56),Z4029⟩,⟨(R u7 Z723 7),(R (R Z1654 u92 92) u94 94),(R (R u63 Z3234 63) u64 64),(R u7 Z723 7)⟩,⟨(R u114 Z905 114),(R Z2166 u122 122),Z3564,(R u114 Z905 114)⟩⟩,⟨⟨Z334,Z1182,(R Z2642 u123 123),Z3939⟩,⟨(R (R Z545 u67 67) u107 107),(R (R Z1392 u92 92) u123 123),(R u121 Z2939 121),(R (R Z4071 u43 43) u107 107)⟩,⟨Z774,(R u36 Z1843 36),Z3333,Z774⟩,⟨Z945,(R u101 Z2307 101),Z3615,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1017 u92 92),Z2358,Z3715⟩,⟨(R u65 Z422 65),(R Z1231 u120 120),(R u101 Z2745 101),Z3973⟩,⟨Z599,(R u63 Z1562 63),(R u57 Z3112 57),Z599⟩,⟨Z811,Z2011,Z3430,Z811⟩⟩,⟨⟨(R u36 Z159 36),Z1067,Z2436,Z3801⟩,⟨Z459,(R u121 Z1277 121),Z2799,Z4002⟩,⟨Z696,(R Z1603 u127 127),Z3198,Z696⟩,⟨Z876,Z2124,Z3508,Z876⟩⟩,⟨⟨Z287,(R u7 Z1137 7),(R u121 Z2529 121),Z3874⟩,⟨Z485,(R Z1362 u28 28),(R (R u56 Z2884 56) u64 64),Z4041⟩,⟨(R u71 Z740 71),Z1712,(R u124 Z3303 124),(R u71 Z740 71)⟩,⟨(R u114 Z909 114),(R u36 Z2234 36),Z3570,(R u114 Z909 114)⟩⟩,⟨⟨(R u7 Z341 7),(R u56 Z1191 56),(R u56 (R u36 Z2653 36) 56),Z3943⟩,⟨(R Z567 u28 28),(R Z1470 u30 30),(R u121 Z2943 121),Z4133⟩,⟨Z778,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3341,Z778⟩,⟨Z958,Z2330,Z3619,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1022 u92 92),Z2368,Z3754⟩,⟨Z440,(R u57 Z1242 57),(R u56 Z2757 56),Z3981⟩,⟨Z626,(R u63 Z1566 63),(R u57 Z3123 57),Z626⟩,⟨(R u1 Z830 1),(R u56 Z2027 56),Z3436,(R u1 Z830 1)⟩⟩,⟨⟨Z178,Z1099,(R Z2460 u64 64),Z3827⟩,⟨Z470,(R (R Z1309 u28 28) u30 30),(R u63 (R u56 Z2811 56) 63),Z4012⟩,⟨(R Z702 u94 94),Z1614,(R (R Z3209 u94 94) u122 122),(R Z702 u94 94)⟩,⟨(R u114 Z894 114),(R Z2142 u58 58),Z3515,(R u114 Z894 114)⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1161 71),(R (R u114 Z2588 114) u122 122),Z3878⟩,⟨Z493,(R Z1366 u28 28),(R u57 Z2922 57),Z4048⟩,⟨Z758,Z1756,Z3319,Z758⟩,⟨Z921,(R u124 Z2261 124),Z3577,Z921⟩⟩,⟨⟨Z360,(R u56 Z1198 56),(R u124 (R u114 Z2675 114) 124),(R (R Z3952 u43 43) u107 107)⟩,⟨(R Z572 u28 28),(R Z1494 u94 94),(R u63 (R u57 Z3012 57) 63),(R (R Z4142 u43 43) u107 107)⟩,⟨Z790,(R u37 Z1906 37),Z3382,Z790⟩,⟨(R Z969 u67 67),Z2339,Z3653,(R Z969 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z994 u28 28),Z2344,Z3666⟩,⟨(R u1 Z389 1),Z1203,(R u37 Z2703 37),Z3961⟩,⟨Z583,Z1499,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z583⟩,⟨Z798,Z1931,Z3390,Z798⟩⟩,⟨⟨(R u65 Z70 65),(R Z1044 u5 5),Z2374,Z3760⟩,⟨Z451,(R u57 Z1254 57),Z2773,(R (R Z3991 u43 43) u107 107)⟩,⟨(R Z647 u69 69),Z1580,(R u121 Z3150 121),(R Z647 u69 69)⟩,⟨(R u65 Z851 65),Z2064,Z3446,(R u65 Z851 65)⟩⟩,⟨⟨Z247,(R Z1123 u94 94),Z2488,Z3832⟩,⟨Z478,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z2856 u103 103) u120 120) u127 127),Z4025⟩,⟨(R u7 Z716 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u63 Z3231 63),(R u7 Z716 7)⟩,⟨Z902,Z2154,Z3531,Z902⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1172 71),Z2594,Z3883⟩,⟨Z522,(R (R Z1389 u92 92) u123 123),(R u57 Z2927 57),Z4060⟩,⟨Z770,(R u36 Z1831 36),Z3325,Z770⟩,⟨(R Z938 u3 3),(R u37 Z2278 37),Z3593,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨Z35,Z1003,Z2348,Z3708⟩,⟨(R u65 Z415 65),Z1220,(R u101 Z2729 101),Z3965⟩,⟨(R Z596 u92 92),Z1558,(R u63 (R u57 Z3106 57) 63),(R Z596 u92 92)⟩,⟨Z804,(R u101 Z1938 101),Z3424,Z804⟩⟩,⟨⟨Z155,Z1056,(R u63 Z2392 63),Z3784⟩,⟨Z455,(R u121 Z1271 121),(R u114 Z2796 114),Z3999⟩,⟨(R Z673 u30 30),Z1585,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z673 u30 30)⟩,⟨Z866,(R u121 Z2100 121),Z3469,Z866⟩⟩,⟨⟨(R Z269 u5 5),(R Z1128 u94 94),(R u121 (R u114 Z2519 114) 121),Z3866⟩,⟨Z482,(R (R Z1339 u94 94) u122 122),(R (R u56 Z2880 56) u64 64),Z4032⟩,⟨(R u71 Z733 71),(R (R Z1655 u92 92) u94 94),(R (R u63 Z3235 63) u64 64),(R u71 Z733 71)⟩,⟨(R u114 Z906 114),(R Z2167 u122 122),Z3566,(R u114 Z906 114)⟩⟩,⟨⟨(R u7 Z335 7),(R u56 Z1186 56),(R (R Z2644 u99 99) u123 123),Z3940⟩,⟨Z546,(R Z1393 u123 123),(R u121 Z2940 121),Z4072⟩,⟨Z775,(R u36 Z1844 36),Z3335,Z775⟩,⟨Z947,(R u101 Z2320 101),Z3616,Z947⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1018 u92 92),Z2361,Z3745⟩,⟨(R u65 Z424 65),(R Z1232 u120 120),Z2748,Z3975⟩,⟨Z602,(R u63 Z1563 63),(R u63 (R u57 Z3116 57) 63),Z602⟩,⟨(R u1 Z814 1),(R u36 Z2022 36),Z3432,(R u1 Z814 1)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1072 u69 69),Z2437,Z3803⟩,⟨Z460,(R u121 Z1279 121),(R Z2803 u120 120),Z4008⟩,⟨(R Z699 u94 94),(R Z1604 u127 127),(R Z3205 u122 122),(R Z699 u94 94)⟩,⟨Z878,Z2135,Z3509,Z878⟩⟩,⟨⟨Z290,(R u7 Z1145 7),(R u121 Z2532 121),Z3875⟩,⟨Z486,(R Z1363 u28 28),(R (R u56 Z2885 56) u64 64),(R (R Z4042 u43 43) u107 107)⟩,⟨(R u71 Z742 71),(R u36 Z1723 36),Z3306,(R u71 Z742 71)⟩,⟨(R u114 Z910 114),Z2236,Z3572,(R u114 Z910 114)⟩⟩,⟨⟨(R u7 Z342 7),Z1193,(R u56 Z2654 56),Z3944⟩,⟨(R Z569 u28 28),(R Z1471 u30 30),(R u121 Z2944 121),Z4135⟩,⟨Z780,(R u101 Z1892 101),Z3353,Z780⟩,⟨Z961,Z2332,Z3620,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1023,Z2369,Z3756⟩,⟨Z443,(R u57 Z1244 57),Z2762,Z3982⟩,⟨Z628,(R u63 Z1568 63),(R u121 Z3136 121),Z628⟩,⟨(R u65 Z840 65),(R u56 (R u36 Z2028 36) 56),Z3437,(R u65 Z840 65)⟩⟩,⟨⟨Z181,(R Z1102 u30 30),(R Z2461 u64 64),Z3828⟩,⟨Z472,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u56 Z2813 56),Z4015⟩,⟨(R Z703 u94 94),(R (R Z1627 u28 28) u30 30),(R (R Z3210 u94 94) u122 122),(R Z703 u94 94)⟩,⟨Z895,(R Z2143 u58 58),Z3519,Z895⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1163 71),(R (R u114 Z2589 114) u122 122),Z3879⟩,⟨Z496,Z1378,(R u57 Z2923 57),Z4050⟩,⟨Z761,(R u114 Z1758 114),Z3321,Z761⟩,⟨Z922,(R u124 Z2265 124),Z3578,Z922⟩⟩,⟨⟨(R u71 Z361 71),Z1199,(R u114 Z2677 114),Z3953⟩,⟨Z576,(R Z1495 u94 94),(R u57 Z3014 57),(R (R Z4145 u43 43) u107 107)⟩,⟨Z794,(R u37 Z1907 37),Z3384,Z794⟩,⟨Z970,Z2340,Z3654,Z970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
