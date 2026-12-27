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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (lf 123705863954585) (lf 106115691405495) (lf 7315742763)) (node (lf 1433759) (lf 127004935774371) (lf 14027432133) (lf 7986798647)) (node (lf 117108257235077) (lf 130303739125901) (lf 123709622493337) (lf 3162383)) (node (lf 18143888236565) (lf 12148170899) (lf 123160269373598) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 2885984291) (lf 1441187619047604256) (lf 16980484331)) (node (lf 14026940553) (lf 10920940892388331929636) (lf 6510223377) (lf 1711436586065690716)) (node (lf 100615582834835) (lf 7449468967) (lf 14698569883) (lf 3326231)) (node (lf 990878240020267148) (lf 99517749035156) (lf 9445746397716005126304) (lf 3227973))) (node (node (node (lf 2751602697) (lf 1245208) (lf 2751602697) (lf 2751602697)) (lf 29140078338053) (lf 14295867589) (lf 131407411994799)) (node (lf 14161207443) (lf 25841543503907) (lf 51132995624981) (lf 7986864191)) (node (lf 10330573015638421454856) (lf 35737416605737) (lf 68725718556749) (lf 3178785)) (node (lf 10671579287) (lf 104465886920854) (lf 15906709701) (lf 3440973))) (node (node (node (lf 9887797112474236461060) (lf 123159530176596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11611185285) (lf 876621) (lf 1007715)) (node (lf 46732801155093) (lf 129205167055019) (lf 990910679573102740) (lf 3252619)) (node (lf 32437539397651) (lf 106114751766673) (lf 139103322218653) (lf 3195179)) (node (lf 53328528777241) (lf 35738356244535) (lf 128108608413863) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 106115691372703) (lf 15906726059)) (node (lf 2214731789) (lf 100617059360931) (lf 15906480325) (lf 8389615707)) (node (lf 117110136348821) (lf 1062946280693907620) (lf 6241869907) (lf 3293455)) (node (lf 85837127537679366701088780) (lf 12550824099) (lf 12986944728738600517712) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 141300197630113) (lf 16980484269)) (node (lf 1543675923) (lf 10920940892388331913224) (lf 14027423888) (lf 1711436586065690716)) (node (lf 12282175639) (lf 16040468655) (lf 53332555817045) (lf 3473689)) (node (lf 2214846487) (lf 11437512784544503578662) (lf 7181492323) (lf 3375433))) (node (node (node (lf 92919001325701) (lf 1277980) (lf 92919001325701) (lf 92919001325701)) (lf 11342749859) (lf 116561924366468) (lf 7449976913)) (node (lf 1220629) (lf 32438747488291) (lf 12544182333624451366932) (lf 1720442135784439870)) (node (lf 119307817394327) (lf 4362477613) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 14966579351) (lf 11585104751532957909018) (lf 129757943185572) (lf 3424597))) (node (node (node (lf 112710479126669) (lf 1884262) (lf 112710479126669) (lf 112710479126669)) (lf 25841275035683) (lf 1925325) (lf 811059)) (node (lf 46732801122309) (lf 1053944579064430763) (lf 122060287918230) (lf 3318163)) (node (lf 87421711769747) (lf 1466419) (lf 139103053652125) (lf 3440941)) (node (lf 35736342700049) (lf 35738356211759) (lf 1044962122311188646) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (lf 106113677861009) (lf 864796144030826654) (lf 1941613)) (node (lf 5436088337) (lf 1035923583082487970) (lf 15906480269) (lf 1007675)) (node (lf 7822230218758660702340) (lf 1062946280693858444) (lf 104576584825608357357961242) (lf 3490065)) (node (lf 10478164982626875768844) (lf 169328347856932) (lf 12986944727638820388896) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 1153027620231053472) (lf 1957999)) (node (lf 1812127763) (lf 128104447385737) (lf 1522266157712302098) (lf 141304224653533)) (node (lf 819742003801809042) (lf 16040583343) (lf 51133398294557) (lf 3195163)) (node (lf 6375596059) (lf 93696104730988573316399126) (lf 1925347) (lf 3490121))) (node (node (node (lf 1155085) (lf 105564659515436) (lf 1155085) (lf 1155085)) (lf 99517413531813) (lf 7047094343) (lf 1657385143260479568)) (node (lf 29139004465171) (lf 10994736881380318601250) (lf 117112149942421) (lf 141304224555201)) (node (lf 720660063086346376) (lf 3288670225) (lf 139103053766869) (lf 3309863)) (node (lf 18144022470681) (lf 102816351084699) (lf 1892455) (lf 3359067))) (node (node (lf 112711552966797) (lf 56628540153895) (lf 5436448837) (lf 2056403)) (node (lf 117108257235091) (lf 24741897609229) (lf 1777753) (lf 3424517)) (node (lf 120407060603027) (lf 3557187603) (lf 1826911) (lf 3375413)) (node (lf 87045020344130017658339344) (lf 4362592287) (lf 7047274537) (lf 3342691)))) (node (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (lf 8264866511433774596240) (lf 1441187619047604256) (lf 8389501005)) (node (lf 10805715085) (lf 22542605918217) (lf 663629) (lf 16980598971)) (node (lf 30238650343447) (lf 4228259887) (lf 14832853147) (lf 3211543)) (node (lf 720662262378037388) (lf 169328347742228) (lf 123709890961569) (lf 3473729))) (node (node (node (lf 1677795333) (lf 3441023) (lf 1677795333) (lf 1677795333)) (lf 29140078338083) (lf 5704884293) (lf 7449927727)) (node (lf 12013707411) (lf 1044928033423917192) (lf 1794259) (lf 139105000063196)) (node (lf 10330320810210796666888) (lf 3288719405) (lf 53332555767837) (lf 3391773)) (node (lf 10805829787) (lf 855784546461073558) (lf 15772442787) (lf 3244363))) (node (node (node (lf 24740957888517) (lf 123157516910646) (lf 24740957888517) (lf 24740957888517)) (lf 12148088997) (lf 12101532535097922191368) (lf 1657384043480219696)) (node (lf 29139004497941) (lf 102815948431523) (lf 990910679573217476) (lf 3162371)) (node (lf 972865490711134344) (lf 106114751783085) (lf 139103322218709) (lf 3424553)) (node (lf 53328528793625) (lf 1126004372998013082) (lf 108203214782563847118798886) (lf 3293535))) (node (node (lf 385055) (lf 10847144907794660253730) (lf 5167947789) (lf 1728691)) (node (lf 86321931657349) (lf 11068532859376786292748) (lf 6510288921) (lf 3547567)) (node (lf 120409073868947) (lf 3959840803) (lf 1576312652513886238) (lf 3506485)) (node (lf 88521357631641) (lf 4228341807) (lf 15638249640) (lf 3457383))))) (node (node (node (node (node (lf 286739) (lf 3539307) (lf 286739) (lf 286739)) (lf 123708011454623) (lf 106115691405487) (lf 7449960491)) (node (lf 11678236816) (lf 100617059377319) (lf 14832771277) (lf 2056315)) (node (lf 117110136316053) (lf 130304007577741) (lf 123159866671256) (lf 3211535)) (node (lf 51129505521685) (lf 12550856883) (lf 1843297) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 175926222913568) (lf 15906726061)) (node (lf 11879587985) (lf 89464347790445215167578120) (lf 663569) (lf 208915598884972)) (node (lf 10268893331) (lf 11879702699) (lf 16846119067) (lf 3375385)) (node (lf 990879889489035404) (lf 12148048020) (lf 9445746397715736690848) (lf 3211591))) (node (node (node (lf 2751668233) (lf 100066027552796) (lf 2751668233) (lf 2751668233)) (lf 10773096719422698307588) (lf 117111747289221) (lf 16040935598)) (node (lf 12013756563) (lf 32438747504683) (lf 51132995510293) (lf 7986733119)) (node (lf 10330573015638421438472) (lf 26941055115281) (lf 51132995575837) (lf 3277089)) (node (lf 12819095707) (lf 855784546461073558) (lf 15637979301) (lf 3342675))) (node (node (node (lf 9887797121271134789636) (lf 1736788) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12148056197) (lf 876635) (lf 1007699)) (node (lf 29139004465157) (lf 129205167022243) (lf 14564352199) (lf 3260675)) (node (lf 50031738724379) (lf 106114751733905) (lf 139103053717709) (lf 3244331)) (node (lf 35736342732817) (lf 35738356244527) (lf 127008828350631) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 105015911309487) (lf 16040943787)) (node (lf 5435957261) (lf 127005875298467) (lf 13758931085) (lf 8389615675)) (node (lf 117110136283269) (lf 8707655931444491223180) (lf 6241869851) (lf 3326223)) (node (lf 10478164982626875818004) (lf 12550824083) (lf 12986944728738600517664) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 106115624206496) (lf 15906480301)) (node (lf 1812111379) (lf 92919941079177) (lf 1728595) (lf 208915598770268)) (node (lf 100615985488019) (lf 11745452199) (lf 68725987057755) (lf 3490073)) (node (lf 4228128799) (lf 11437512784544503578646) (lf 6913024035) (lf 3408201))) (node (node (node (lf 92919001391241) (lf 1376296) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499043) (lf 1630279) (lf 7449976881)) (node (lf 15944596496403) (lf 58827831894059) (lf 12544200348022960848916) (lf 1720442135247568958)) (node (lf 119307817394325) (lf 3288702993) (lf 123709890978005) (lf 3211559)) (node (lf 14966841503) (lf 11585104749883086422042) (lf 1062977070576468132) (lf 3473749))) (node (node (node (lf 112711552868493) (lf 2064508) (lf 112711552868493) (lf 112711552868493)) (lf 30239321546787) (lf 1925339) (lf 679987)) (node (lf 83418980732527781374738436) (lf 1053944579064422562) (lf 118761350283414) (lf 3326211)) (node (lf 102815008792731) (lf 3691421747) (lf 9298167940976811344076) (lf 3457325)) (node (lf 53328528744465) (lf 35738356211743) (lf 1071983720075411622) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 860289795624386718) (lf 8389501035)) (node (lf 5436219409) (lf 1035927981531652258) (lf 8707854109071898083468) (lf 8255135803)) (node (lf 1237015) (lf 1433647) (lf 14967087323) (lf 3424531)) (node (lf 88521223397517) (lf 169328347856916) (lf 141302345490653) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 1153027620231053472) (lf 7449960551)) (node (lf 82814444134824463330082835) (lf 792726454291169416) (lf 1745107) (lf 1153060609606910172)) (node (lf 1253401) (lf 8781505959783715651750) (lf 68725718605853) (lf 3244315)) (node (lf 4228112407) (lf 105015642841255) (lf 1859747) (lf 3539273))) (node (node (node (lf 24740152582149) (lf 1409068) (lf 24740152582149) (lf 24740152582149)) (lf 95119098552453) (lf 12101532535098593296452) (lf 1657385143260479536)) (node (lf 46731190509587) (lf 96218878664867) (lf 121510599237829) (lf 17249042656)) (node (lf 7969714099905612644488) (lf 4362477585) (lf 121510733455517) (lf 3326247)) (node (lf 35736342749213) (lf 855786745484361882) (lf 61029808365607) (lf 3342685))) (node (node (lf 918820095555379332) (lf 30239724199971) (lf 6241787981) (lf 2056371)) (node (lf 99516339626131) (lf 11068262641749675245580) (lf 6510288981) (lf 3449251)) (node (lf 120409073885339) (lf 3959873587) (lf 6510338139) (lf 3391797)) (node (lf 87046200935750735069642768) (lf 34638576148527) (lf 7047274537) (lf 3359079)))) (node (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624773776) (lf 175926223028272) (lf 8389500973)) (node (lf 11879456909) (lf 57727112241189) (lf 6510223437) (lf 16846250171)) (node (lf 30238650327059) (lf 7449485359) (lf 14967070931) (lf 3227927)) (node (lf 8117288054694580748428) (lf 12148162724) (lf 141302345441441) (lf 3506497))) (node (node (node (lf 2751537157) (lf 3473791) (lf 2751537157) (lf 2751537157)) (lf 29140078370853) (lf 5704818693) (lf 909359)) (node (lf 14161191059) (lf 1044931881915957384) (lf 1728659) (lf 140754468831452)) (node (lf 84628054144109948558278664) (lf 35737416622121) (lf 68725987057741) (lf 3440925)) (node (lf 10805829783) (lf 104465887019174) (lf 15906709731) (lf 3260747))) (node (node (node (lf 42333143932933) (lf 1490998) (lf 42333143932933) (lf 42333143932933)) (lf 11342749829) (lf 12101532535098593296392) (lf 1007735)) (node (lf 46731190542357) (lf 129204227498147) (lf 990910679573217428) (lf 3187075)) (node (lf 972865490711117960) (lf 106114751783081) (lf 123709890928797) (lf 3457321)) (node (lf 53330676293663) (lf 1126002723126591642) (lf 108203214782563297027211302) (lf 3318163))) (node (node (lf 148437157003280) (lf 10847144912193109418018) (lf 7315628109) (lf 137454121795762)) (node (lf 99516339658901) (lf 11068532859376786243596) (lf 15101272277) (lf 3383707)) (node (lf 981871590655615122) (lf 12282405043) (lf 15101321435) (lf 3522869)) (node (lf 106113677910173) (lf 4228341791) (lf 1925227) (lf 3506535))))) (node (node (node (node (node (lf 141839281831940) (lf 3285391) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 106115691405471) (lf 109412288176133265261609002)) (node (lf 1187857) (lf 127005338443943) (lf 15906513101) (lf 1024123)) (node (lf 99516339626117) (lf 130303739076749) (lf 1794139) (lf 3244303)) (node (lf 51129237020685) (lf 12282388643) (lf 53332690051105) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 6644097059) (lf 141300197744817) (lf 139104127639725)) (node (lf 7674638256168252833928) (lf 10920940888539839889416) (lf 6510223377) (lf 208915598884956)) (node (lf 100615985504407) (lf 11879702695) (lf 9224371956933029675162) (lf 3408153)) (node (lf 1302559) (lf 1499191) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 116558702215196) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552483) (lf 13758931077) (lf 16040902830)) (node (lf 14161240211) (lf 32438613270563) (lf 12544200349672429731908) (lf 1720442135784570974)) (node (lf 119307280507029) (lf 3288703017) (lf 68725718556701) (lf 3326241)) (node (lf 14966579355) (lf 1531963) (lf 15906414757) (lf 3375445))) (node (node (node (lf 86321394720901) (lf 1835104) (lf 86321394720901) (lf 86321394720901)) (lf 6641602578041397330052) (lf 181426532859980) (lf 1007667)) (node (lf 46731190509573) (lf 837765199746654370) (lf 14564352151) (lf 3285391)) (node (lf 10404368998033204142098) (lf 797232803100295312) (lf 121510330736797) (lf 3309867)) (node (lf 53328528777233) (lf 35738356244511) (lf 1071984270166999238) (lf 3473761)))) (node (node (node (node (lf 10872832132) (lf 3457393) (lf 10872832132) (lf 10872832132)) (lf 123705863938193) (lf 105015911309471) (lf 16846250155)) (node (lf 5435957257) (lf 127005875364007) (lf 15906611405) (lf 1007723)) (node (lf 6641530511650192507012) (lf 1062946280693907596) (lf 6376087635) (lf 3375377)) (node (lf 10478164982626875817996) (lf 6863008549520194945170) (lf 12986944728738600452128) (lf 3473723))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (lf 15235063971) (lf 140750441922736) (lf 139104127393965)) (node (lf 3422724115) (lf 128104447402149) (lf 6107603027) (lf 141304224768237)) (node (lf 12282159251) (lf 12819226795) (lf 53332555816989) (lf 3522841)) (node (lf 6375612447) (lf 11437512780695877238806) (lf 1594332549051342882) (lf 3424585))) (node (node (node (lf 83572548509828) (lf 100067101294636) (lf 83572548509828) (lf 83572548509828)) (lf 11611185315) (lf 21878325319) (lf 7449747505)) (node (lf 29138736029715) (lf 10994520702001000833058) (lf 12544200349672429617172) (lf 1720439936224313406)) (node (lf 119307280490633) (lf 35737416572945) (lf 139103322218715) (lf 3227943)) (node (lf 8191210140627843104918) (lf 94905178124557991190806554) (lf 127558517031076) (lf 3490133))) (node (node (lf 95118293049477) (lf 30239724216359) (lf 15705260236) (lf 13651140118577370775602)) (node (lf 86321931657363) (lf 1417261) (lf 122060287819926) (lf 3350935)) (node (lf 120407194837147) (lf 3959857203) (lf 8265136760400524181660) (lf 3522861)) (node (lf 53330676293657) (lf 4362592311) (lf 1908841) (lf 3228003)))) (node (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (lf 123708011454617) (lf 1581121) (lf 7315742765)) (node (lf 82209907429036952849055752) (lf 1384489) (lf 1712209) (lf 16980599019)) (node (lf 17044108140563) (lf 3288719403) (lf 14832853203) (lf 3490067)) (node (lf 121506572230805) (lf 1387137825643986964) (lf 141302345490593) (lf 3408193))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 24741763391523) (lf 140750441808032) (lf 909419)) (node (lf 10134659219) (lf 1044931881915957412) (lf 14698586323) (lf 140754468946156)) (node (lf 18143619768341) (lf 1450033) (lf 53332555767885) (lf 3277083)) (node (lf 6375596055) (lf 100617327796375) (lf 15772475619) (lf 3162443))) (node (node (node (lf 24740957921293) (lf 1474612) (lf 24740957921293) (lf 24740957921293)) (lf 11611218085) (lf 12101460473105837752328) (lf 1657385143260282928)) (node (lf 46732801122323) (lf 102816082665643) (lf 119311307415701) (lf 17249042624)) (node (lf 972865490711134356) (lf 91880723694654925561987088) (lf 139103053766813) (lf 3375401)) (node (lf 53328528793629) (lf 1126004372998078634) (lf 56631493189671) (lf 3211615))) (node (node (lf 918828891648401540) (lf 56628540137507) (lf 5436448781) (lf 1859795)) (node (lf 117108525670547) (lf 11068532859376786292772) (lf 53332287332377) (lf 3482023)) (node (lf 102815008776339) (lf 3691405347) (lf 6510338079) (lf 3424565)) (node (lf 87046201075363972919820304) (lf 34638576148511) (lf 860201) (lf 3408231)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1335331) (lf 175926223028256) (lf 7315497005)) (node (lf 10805715081) (lf 57727112224777) (lf 5436448785) (lf 16846119099)) (node (lf 1252017190694215698) (lf 3154468903) (lf 16846151899) (lf 3277079)) (node (lf 990879889489084564) (lf 12148162708) (lf 8302034753247350751392) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 24741763391493) (lf 46734412128261) (lf 7449960551)) (node (lf 10403111059) (lf 1044931881915941000) (lf 14698569875) (lf 8255299679)) (node (lf 10330573015638421454868) (lf 3288719401) (lf 53332555702301) (lf 3490077)) (node (lf 12819112095) (lf 104465887019158) (lf 15906660549) (lf 3293515))) (node (node (node (lf 42334217674757) (lf 1523770) (lf 42334217674757) (lf 42334217674757)) (lf 99517413499013) (lf 12101532535098593280008) (lf 974931)) (node (lf 29138736029701) (lf 129205167038635) (lf 972894631594852500) (lf 3195139)) (node (lf 1269787) (lf 106114751766697) (lf 139103322218701) (lf 3506473)) (node (lf 18143888220177) (lf 9224227823600260169882) (lf 131407277777095) (lf 3342687))) (node (node (lf 1302673) (lf 96218610196643) (lf 7315496973) (lf 974951)) (node (lf 117108525703317) (lf 97318390292621) (lf 14564368537) (lf 3178765)) (node (lf 981886983952621714) (lf 12550840499) (lf 15101321375) (lf 3359031)) (node (lf 123705863954589) (lf 4228309039) (lf 7449976939) (lf 3539303))))) (node (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 106115691372719) (lf 16040960235)) (node (lf 1140957193) (lf 127005875314855) (lf 14832738501) (lf 8389615723)) (node (lf 117108525670533) (lf 792728653582860428) (lf 6376104027) (lf 3260687)) (node (lf 10477894764999764770828) (lf 12282388627) (lf 53332689952801) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 87650737709102135901454371) (lf 141300197744801) (lf 16980484301)) (node (lf 1204243) (lf 10920940892388331929608) (lf 15034097868) (lf 1711436586065690716)) (node (lf 10671562903) (lf 12819243183) (lf 1810525) (lf 3424537)) (node (lf 2214846491) (lf 11437260579116744491030) (lf 1859683) (lf 3342663))) (node (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 99517145063587) (lf 14295801989) (lf 7449976937)) (node (lf 7748434236364146507923) (lf 58827831877675) (lf 12544200349672429731860) (lf 1720442135784570942)) (node (lf 88520954929289) (lf 35737416605713) (lf 68725718491165) (lf 3457315)) (node (lf 12819095703) (lf 11585104751532957909034) (lf 129757943185604) (lf 3391829))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 1794253) (lf 811091)) (node (lf 46732801187861) (lf 1053937981860438178) (lf 122060287918278) (lf 3293443)) (node (lf 10404369013426501148690) (lf 864788446912512144) (lf 139103053717661) (lf 3391789)) (node (lf 53330676293661) (lf 4362592315) (lf 1071984270166999206) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 864796144299262110) (lf 9224444023324234498218)) (node (lf 3288604689) (lf 819750800968704162) (lf 14832738445) (lf 1007707)) (node (lf 7822122132367603810436) (lf 1062944631225090188) (lf 6376087579) (lf 3457297)) (node (lf 10478164980977407000588) (lf 1482805) (lf 12986944728738332016672) (lf 3522875))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (lf 11476983971) (lf 140750441922720) (lf 1135037413930401964)) (node (lf 5570207763) (lf 128104984289447) (lf 5704933395) (lf 141304224768221)) (node (lf 12282224791) (lf 12819226791) (lf 68725718605909) (lf 3162395)) (node (lf 2080595991) (lf 11437512784544503480342) (lf 1892579) (lf 3457353))) (node (node (node (lf 92368641532036) (lf 102266124582956) (lf 92368641532036) (lf 92368641532036)) (lf 12148056227) (lf 1884359) (lf 7315529777)) (node (lf 46730922074131) (lf 10994736874783114616866) (lf 121510330785989) (lf 14093861976347205419070)) (node (lf 119307817394313) (lf 4362477609) (lf 123709890977949) (lf 3260711)) (node (lf 1318945) (lf 105015911211163) (lf 129757540286628) (lf 3539285))) (node (node (lf 112710479093893) (lf 56628003282983) (lf 1679437) (lf 2056419)) (node (lf 99516071190675) (lf 59926672416811) (lf 122059885166742) (lf 3391749)) (node (lf 102814874558611) (lf 3557187619) (lf 9298167940976811278492) (lf 3178801)) (node (lf 53330676293649) (lf 4362592303) (lf 860263) (lf 3309923)))) (node (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (lf 123708011454609) (lf 35738356162593) (lf 68726792478765)) (node (lf 9731940489) (lf 26940786663461) (lf 6510223437) (lf 16980599003)) (node (lf 30238247673875) (lf 3288719399) (lf 16846135515) (lf 3178773)) (node (lf 121506572230797) (lf 1387137825643986964) (lf 141302345474265) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902627) (lf 1613893) (lf 909415)) (node (lf 10403094675) (lf 8560081976655523119240) (lf 14295916691) (lf 140754468946140)) (node (lf 13745439023113) (lf 35737416622125) (lf 68725987057749) (lf 3326235)) (node (lf 6375858207) (lf 105015642742935) (lf 15504007331) (lf 3195211))) (node (node (node (lf 42334217707533) (lf 102266795671606) (lf 42334217707533) (lf 42334217707533)) (lf 99517145063557) (lf 12101532530699875680264) (lf 1657385142991847472)) (node (lf 15944596496389) (lf 129204361732267) (lf 121510330671253) (lf 17248813248)) (node (lf 972861642219094152) (lf 97318524526761) (lf 123709890928845) (lf 3408169)) (node (lf 35736342749209) (lf 1126004372998078618) (lf 108203214782563847118798918) (lf 3277151))) (node (node (lf 253969) (lf 56628540203047) (lf 6241755205) (lf 1859763)) (node (lf 117110136283283) (lf 90673421184014633310388236) (lf 5973385241) (lf 3514795)) (node (lf 120409073901723) (lf 3691405331) (lf 6376087583) (lf 3473717)) (node (lf 87046201075363972919787536) (lf 4228341815) (lf 15638257833) (lf 3424615)))) (node (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 2617548835) (lf 1441187619047604256) (lf 68726792233005)) (node (lf 11879456905) (lf 10920688686960707141640) (lf 794705) (lf 2072701)) (node (lf 1252030385236402194) (lf 7449468971) (lf 14967070875) (lf 3293463)) (node (lf 990879889489084556) (lf 99517749035156) (lf 9445746397716005191840) (lf 3547567))) (node (node (node (lf 1677860873) (lf 3539327) (lf 1677860873) (lf 1677860873)) (lf 29139809902597) (lf 1459212463857246212) (lf 7449927727)) (node (lf 12013723795) (lf 1400875) (lf 1744981) (lf 7986864223)) (node (lf 10330573011789929414664) (lf 4362477615) (lf 68725987057693) (lf 3522845)) (node (lf 14966595743) (lf 100617260679318) (lf 15906660517) (lf 3342667))) (node (node (node (lf 42334217805837) (lf 1572928) (lf 42334217805837) (lf 42334217805837)) (lf 12148121765) (lf 745549) (lf 974899)) (node (lf 46730922074117) (lf 102816082649251) (lf 990909030104334484) (lf 3227907)) (node (lf 32437673631771) (lf 97318390276241) (lf 123709890863261) (lf 3522857)) (node (lf 35736342732825) (lf 1564735) (lf 131407277777063) (lf 3375457))) (node (node (lf 1433745) (lf 100616656707747) (lf 100344827939109294114897932) (lf 974903)) (node (lf 99516071190661) (lf 95119232770189) (lf 15101272217) (lf 3326221)) (node (lf 1286173) (lf 12148170915) (lf 14967070879) (lf 3408183)) (node (lf 106113677910169) (lf 4228309023) (lf 7315742819) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5a51cc6850d9128de033820503451e8640e87a0946b06740cc8515091e15aa519c4eb09da12e42c04a31872628be45784c6945b12cc26f47bf8f7e1192515c3930ee604e2514c4f501c22882513c37d0741289613383c2944705044d284229443050c3b98392943f184435c4a1d8aa2149250dc4a108b5245e1df83bd065e245a50cc4bb018d285e1ef83c2942b0e7c33c84dc94271f8c2c84a118b5216ac43f4a0f8a6e131a506c663098d282e1b583909413046408b8884940f0e54502c66b098d1d6e2b884ee8e771cec3ad4a038d5228064b384c693ff1a8c4fec8dd0cb11dbe1b0835901050d561aa876f00f527ee0f085908e4f1c9c40f87e3139b13e44ee491989f22732395c9190e551cb640f87268df31be439647038e0601ea4fcc8790f5527de3b9814293eb040c1ce49f3838a05f24f8c7970f02264a4f7c071061d1bd637a875a93db0c8c17449eb850e0eea4f4c48509061aea4f3c67307351d6640f875893cb09641cd49e384be0e824f0c48b0b9d277e06d89cc911322243d649dd893e16424edc44b0bd1276609683be8f731ee423249d783be10724eac75b101e1ca24e9c12909d5274627a81ed027926ae05e89aa939f0bbc1e349cd83c2271a4e5c4370999272627b89c78086050a4e2c2070345270e09483bc938317dc2e449bf81c213224dec069033d26ee1e482fb07be26e619a842a936f051c15949b584fe0eea4d9c4410b9d1eee11e82a88dcb119437287ba936301c418849af84da0fcc1d449ad865608bc17549ab838205f24d4c7e90e55269e09e8419134b222439349a385ba0c3a4d0c36d1145267e4c1825b133526761bd83be93370ae42e485cd091226660128448932f17d424f845a932b04a41df49938d0209c41d449438d160fdc33f89430d4526462fb82b4931f224420d44d189a2112247ac6650cbe23d2446c36b1119263613885f3054926162a88984931703841cc4989870610041eb4717816e14640bd40eb800a03ac36c88210e2d261e22084d8930b12d426f498384b6111c2e649818af612e4273497f824a020a4bec1cf083925ee1f6841a916322c43c34833906620d43b847b58202137236dc6db0f6a11924bcc36d072125de41186dc92eb1a14351497386da0e5c44e86a292e3207c415496f8cfe0fb431b85f110e925b60e2851f0b011b3607084f7072619ac26446cb8d9a196c365496b8d220f1a4b4c65f0cca1b224b3c82b0f93207c3e449658cfe0fdc1d549638cca1a924b0c73d12bf020c4aec16b081a0f5a39ec2d50e79256e256852f0995256631b865092af19bc35c48f982de23e24aac5b30b911ede3db84648e7b102c1ea46f78dee1cf24a9c259073d25461bd839c929f0b641ed494d81fa159c25984da923b100c48e493783720f5c1ed81bd126d252e465839c92930a0c1dcc40b0771251e1b58396928b19d426d49438d9225064698824927f0aec11482bc927b14dc2c8493b88020ef249cc283010524de1968082926b16bc2e3493384960e82498c6290b9124be125839a8e7320a439c492d884624ae480839892530a1c15c49278a8a249634586a49247186c489c2fb12261a8a490c27f070a0efa48fc27f05652476202808292370a0c20383c092331fa44174327864e245e0de8082922b0d6c14182ba8e771bd43bb46f38a72064439d86f30eea1f241cb866b09951cfe37c873e922720b43b5c80f0ed5244617d87671011243e1ad8082921b091c1cd490b86fe0e6a38fc4b509b51ba6374871e92131c64483c8230e611d9e41487668ed31dd440f8768920b0e04077839c920718a435a490190f21e5247fc8230ec123f633986b8912b225439c48fb86fa0e6a47cc4b7018d23de12c83a28ba7174c363474f900a1d3a47ac8c3083523ce36288f191a61f7a477c3f70d911df63be88350e4523b603d84650e0623ae41187b68df71df437d8793083923a62ad84da91cf1a642b386b691cb156426d488d87da223420d48e38f361f9e3f487e691c3162c413c82710521f8246fc4b309d52376447880891b7234c40348d9870203dc1ce48c38d8e22e645c88328f3b1e7446186c88fef207c3fb47858df21e1246bc4470b9d23560ae83c891a720d441948d18fee207c41c48cf8d3219ea466c5af0bee179a465c38111930dfc00648c7838202f409848c583be108a461c6f9107d23062b386b8917f20e43c0c81f0f0122f613885d8917707b421048b9906a1e4a45bc3930ef71be43bd48b58966139a459c13f0ee71dcc4148724902b19b43528815116320d441248af8f9a1de2456c0f1096e136a455c5450d4922a640a866c914f04241d048a58a4e1a823d3c06706211c2e3d386ed80f61bb438548a384760e42450c22f0525227e10182170105227643e882a8f9b1bdc3e6489b86da0e4a44cc311061a08ac175489383da224a44bc8910839225641487949127107435288918f2a223e41488268fe720d43f9488d87521e4c445c8350ef9222640f8796910f06440c5805902c2057c442c00500f61b7441187028dc3001436fc6e10dbd220e1b5839291031be43ce47c790521f1a43fc00508ca1b7c40e87b890fb1bcc3ba487b8d161a8a43cc8290ee51dbe38088210edd07f610681fd010521de115800c90eb09c4439c5d90cd20ea2438c49b0a7a1642437c85d10a60f84436c3490835) (q (ReplayFast.packedGroup 6 0x161e3c1878110721b242b985750f7e1bbc24d803d03d6025214ec8070e460d141b9869115b213d433f8aeb047a08d457381eb158228243c08aab10720a7436485870cb12bae3aa8ae9808617d41544ab98a72078456c84f50cfe1c8c3ef8ab910e2162c2c887810ae620e436386350aea12944764add90be1b4443289df10a6215456e884895cf050c09e803d14110d0e1a1805505f52ae627a81e115712b961a282a895c712bc2634ae18c6a21fa56fc75f0f652b6633f826d0c760ea4531c8bf0d8d213e431884110ba0f8442780e115b1213e42e884110c62b7c4298a63109e212256fc86b10aa21741f0884110c62b7455e884895bb228456d839d0746068c33983050d712b6e08280f300192b66568889a95af284c56ac79510f2228a569c0e107252b4643c8795159f0d3c20d4acd8ae2167a565c38101e60e72261c1ed069e130a564c603158f00143b282ce94c70f84509879311a61e1c445879907c2298c1b9867f0d2224bc364811702322b1a484c16512120472261c4210f2e1e6c39687ad0fce13d402185f5093e272422e84c30b212b1e348817f06822b1c0ae850f033e05940288735120e0f643ea803d03d202542528578958f0d0420d83c90f121e5246ac8d50339284e1a0841a909f13dc42749df83c214e427a8a1313bd2b1635b86bb0d2a1a5c561c62d08d92b061fb867f06e624bc55783a8957f010c4cb4abd81b6077c4eb8abb8f2e1cb44e44ab981b6050c09e8037007a2abc5384ab7808613e44cb46e781ca016421d803b047a1b9a557c26d155d1f5e3eb8578956b143c36f488786e61c8c392888b0f0e1ce41d48a63032209ac02a888695670b0c4424ab1807a00dc1b9888b0f0e0ea45318aaf84d62822556c43b0999284e24f872d14252aae09f8723111624ba554c659154f1d64405470b8e161132552c5cd0b92122422449c7858a25aa427c0db03be271c1f0884f0682010c2118aa3934a050a4e3c41d0f2e1cb44e3436580fa0d92550c05509421c1254fc37f073929c633f83a894c70dcc13682c30752196c1e349a380ce0c1a4b9c67109b520d619f861311d920a61338a630759208e1c1824504fe0efc1dd81250816020c025835f05652086200842b0ede049450e481f86ba10aa40ec2d9150211b240dc38b14e211b240cc36b0fda0e4c40bc8790efd203e34e8524901b0f3c212830c900b1a740bc857b0a49200e2d8867a90030e2c1c4800c8fff0dbc1b886e08ff3123424484de8fb71a743ed83d6808f011c05247f187120f6a3f7c67909bd1fb61b583aa8fd30dac1d447db82f200323ecc02b00e51f4634589728f871a5c4d144d1805e13423c8c331153d1bae3c886ea8ea71e443a947458f221d1239bc7910e6d1c863c887208dff1e4437f44658fb6119203dc7db00f500163ed80048f6f1f6c3ec46e3900a1b8a387c81d0e1d1d3640e874c8e37207438d47a5903a1e923cfc8230f6d1b7641186dc8de32084378472f90421cba3afc79f0ebd1db63cf876c8e8f207c3a340b3903e02ca00ec81f00391eb640f87ac8e2b20a438a471190521c42373c8290dcd1e2641487888e131fa438447058fd21c123d8c7e90f61089e4078226812b203c04a47c1901e20323dec80f0ff11ebe40787ae8c0b20d43024511906a1442336c81b0cd91d1e40c866c8e2b205c33646058ffe1812389c8030c091c4640086048b5b1fbc2d6470f8fda16b2386c7f10b5914463e8851089631f0c258447f8f8211fa232c7bd08c9089e3a3822681671c4c05947098e2a02ca04ac70f01291c1638880948e031c3404a407b8e1201ea378c70100f51bbe382807a803b1bc400e46e78dde0072002c6e700091b8e37180048dd71bac0024a9f8c0e190a446c67f111925861c189608de7039c37949df89e6277a50ec3830779172e2fb85ca934712d450e49658c4a268a39ec3830e7925261c1894892670dfc499492f86e62592450c37f125d1c5e19588a0832b065438b4a9d941a1a9254dc71d07b30f6403d4a99823a25de00289770e3129162a28a44952f0dc41b7823f0dc123ae23288eb0fa91b7636e8004952b011c1594a938f1220a441b4a9184e20a92547c6510cb218d41a888ec951b0b6c1844a8b90561a8a3c7c79f0f1d2a261e487710f0f20d43c3432781460c9a543c19f016e068a3a4c5b304611b6609683bc8487001412186d910421d22454c83511512a1600285ad0dd61e443f84a8385b20f52540c69b07a929fe16d82308ec303a436fc165000a1b7c399473190461cc43b0816500060b3a53ec12f077929ee502839294f31a9453bc89d0731280650086a494eb26ac0aa4a73870629c634d82dd07a929be0bd83d694d329a403d4a6d8b5e17aa535c07b03e229a638088210e81299e03f807d082529160738a4494cb1a143524a6382260552383c03502a50f66402870687a70f6433983d294c30dac4c94a5f8a2e14641eb4a5d872a296e39d82a094b3048c27445cb84aa16bc2e54a57825213a252ac0250b9924e61de83bb024a24e2529c28307751dd634287748a27145428984e694a310242038082949f0dac451490f86c6243a526c04b0149292e01181509493127c32c4a478cbe19745184a458eea0e4a4b8c11309d11dd63ba89710d49290e089857109d1290612282d9060d28fe16c8230947b05bc0ce4a3b86da) (ReplayFast.packedGroup 6 0x1a440da8af0965f06ac0d686c8965b1a442ba8af08de71964329849b0de52cae34883f9165318ec363495792ae173a00ec01d10952c9e21b80328e9f18c42f3473584ba0e8a1f0c6910cfe0f841b9841d0f26222c3c388d3125e0ea44b583c916461b24363811702320c84111850f02ca09e43a78734964b15d43854b2387ce2ac200ec01d10d52c8619a84348e03078429c849f0e012c7e1b68ad2949316141ef842a8647002408841158bea292200ec01d10ba0c8c08a46f78cfa21a20e0c7c10eed045608a884110c6070437b4b1b8726124c4294b198ae226c631b867d0d891bde42a836d158a214c569849384761c220e0c34500ad0456431884110b6215407087e510be1b4443284f506da045433786730d2a1a5c356846d03820e543bc86f70f9a1f9c58c8335068a214c4d8884903c214e424949b1936201c4130824d0346067c05b800c9633218c4208855038217d427a80e116362c620e0c2330476173c429848b0622277c212876f10920ef40e0819e96330e5452e877904ce26a458c4b1b9082218c42a80e103c2212458d82330b9e122c22281a3033e2c7605b811096371c241ca4b19827a044c1df464d8b1e19343654b17895a14a42634115822a1ae2578c3fb0d9104563088863108213d4348885506da038424486290c4e214c236823b068a268428287710ef21ddc08a878713521f343b5884900ba0bec17a8051058a0b0c0d1819f02ba02dc1e4811107f6003c37886ef0dfa1b842578af08fcb0d3c3f24b15909226f61f38abc864704dc42d837b1082218c191885f0da20e741cd8865046600b427a8b1310a60d1458a86950d2e11b44de8849021e078429c80b5077e099c2fa8043093e0a8c2c887e70eb926f61bd8adb04520eec1df8a51135626f258ac37b07360e7435c802d06f62c5408780bb0b7e19ea58ac24f15b52c4e1bd898c89270644266859100a210dc24a849286470c8c42d4b0f82ba15c4292436791b6194a191c841082a0dec42e832310a62c2c587823316260d9a56ec1df15b92c4e2f68841069e1e5c3d687590e5a0dec43183a10192122458986b90cde173c394843710d2010c27b8459054e04fc225826702260f0c2f583310c852c4e35686270b7619ec25c846c89131a5431086b886cf21045878233069e2c2c3ca876706ce0dec1d085af0b9a1724244802f0c221ab4310867b08da02ec290800d021e067c145805104622c4615f82f8961f0d3c58587970eb22ba21b3c72910d10c8e12f862907421ae433786950d2e173c236802f09160c3c188832305d60d9c005807d02fa067c0874b0d92020e42585c3e714252c261f389d6822b08ec4c587770ed61de41a182fb05ea017c02c8114960f10d421784090edd2c16574875710f20e62581c70915a52c061ef8ab095f70d1457d4aff84ce2bf608983c295f7262c384c7770dea2ba208ac0e106da0b1416182c70f721efc37086ed095e058408a870895f3262c3b989c895ef038457ac89b10f21e54579c3e708392bc64df801708f20182577c23b12592bb61f783f10ddd1f963f2889a95d707b42114ae78c4e18842364add81b62722380c7010cad2ae627a80db0a72131a558c6910b09272e1bd839a931b097c1cd484f869e213a45cc6eb110f14a429a87be909f25e43f2c8790f2a0f9c20d47298d220f9c391c41b1172161224bc4a1092e04d2380c8110fce1642379c6350f3d161e2d787af0f82196432b86110c62171c2f284370896114a2c2c67d0c6e1b1a00ec01d10d511f63d6880a887b03841ca87770dea010c4c680e1072a1de43bb89a90f621bd427a805d008617d44e482a5132e0764136870a803b217442783f7003a04da14ec6970d6d0a6e0e181cb0a4904de35b86bb012b1a5434b805b8c4e11b202bcac510a50076420886310be0dcc36888650cfe1a4427a8ad9026e038402d8057134221243b88779003a234c4d486150c3a1b2402e813480b703841b9869115b213d433f8853053a222c3c388d3125e1fa436486c7022e09ac2b9863500b600f41a881eb094a017414d87250e5221e404a839508fa005443f405b8ae619fc3f4826b125e046408b869106e62b0409a847f047e016c21e81e10de50a6e1a884a500ba1c9439488790f820e5414d865888ff01ec1ec87650e6a0b3c0b283cc853b038427a86910cfe0dcc39187710f8a01741ca8233046e08fc5608ae70c521e0435c88390cde1b242e78585139504de431884110be1b4443284f50d2219fc56e834500ae212400e86110c2a187435c8671026e222c469892f0d92044c2b8850309d104de39187a9026e00f40f584a500ba1c040648051034504de1b9869115b219fc09a86c9107e1e144c9892f1582046401b870b132d04d62b9857511d9017601e81eb0285015e27a86910cfe0dcc06d81e10a722ae4443813d1562050a00ec34506e61a4456c84f50cfe0a7444588d3125e0ea436486c7022e09ac2b98635003a032406f8135026e068c56086eb00a212943df80950a6a1f942c8401d925e045c27a8057158208f400e4057868a00f40f584a502861ca404a805700a621fa00ec92f02322b0437680370f7e126c29a805d087a007423f429d868a0dcc3488ad90cfe0a7406480cf01be068c0ce805102ba2bac3bf8789079a0b1416386eb0dc2161a575c92f158204d409b84a50e01))) (q (ReplayFast.packedGroup 6 0x23743504c758cfa0fbc31f86c698e7096c15e4bc183ce14e45e0490d86fe2432632c0db0a8a3192623c699188d31c6615842a98df19ac626839698db0fdc5584c6b89b631a607b800c98cf0cb41734c658d0a280a631c60905cd318633f8b430e0615d43644bc19782162a095c38714a204ac0414c5f8e5604ea20bc37307ee0ec2095c12b07790c560f78417078e088418a888498bb07b46224c5b81ba00e40a142cb8f720b2c37748e589f6239262cc4090b01315e1c28c5585160efa629c04f02b131460aa802102b1313e2f0844e989b1de443e87cd10562a7215cc2b5013e0ae2470c6850a7e23824ecc38713b1312e12d82490019312606c8392988f0df41eb4c45808613e40a14c43865a0cbc11849e189222782620c24f121512f625e80b70a4930fe50686a0987b127c2c44c3b86c60d6c5288083187304941e04c37825213f446f4c3581920e5a607c533181d30ce33286a28a5b14b42b985888633056c0dd815681270c642c8858b012606dc3774c318e9a1bba617c0d1072530b606886dc9857082c6154c298aaa30a2615c1fb010530a62b4846c984f08e45ff4c258d0e185c3514c23911e14dc5324c218a6e13d45174c1f8c8601fc026483586a6186441a4c1d84da09ac4424131839204c2601c39318061a9260dc6c911e2162a60cc10911d10d9e1b386c6982f033c06f86dc982b14bc476447d8cb211f422e4c0b971e0eb2531c5e910621a922f4c36b11021dec3c28c0b0835179633f85e90bca099c3188a630fd1304e4a08584982314ac607c6890d49303635286a308f614ac3dc4c0b87520a5c1c84c09839e10aa603c6850d4223744ac49f187da27c431b834f11e930161a289fc93ef27dc1cc4c038192149c26d4c0187320e4406e87fe97ff1c0c37786dd0ffe03341c94bdf841607ec5288bde93fb27f43554a2f81c228bc418882b0ef61f2453d4a2f81c2258c3528ad30cc628ba5fec52714c92fee1f783f111d92fe62f886390cad2fd63098bf497ef0cfc41a88ed17eb1a1c3514bf38c7618d44764a9787322a5c1c948e191c21a924d2c41d134a05025f8c021005a0ae25f7c49f0bde25625f6c4cd164b2c9422e4bc197821f82413c8270d552fae22384d897d3040c12f86a697cf19d44e94be58a7e29925f1c97507da225a5f0c38505160f0a5efc76f08592f7635c866f0b912f6e2d985cd0b92189c2244a33978e2d222ebc5850cc2175a276c4ed09d628cc33c81cb14f92f2e5e585c68de31bc437e80608b1f127c2c74bd58d1a2f525dfc3ef067e10823f5cbbf0fd52f6625984d897af18dc2c286cb0d1a04d25eac68f11d92f4e08084dd004a055a5e8c55109b52f3e34786c495f3038457c4bcd81b224625e5c0310891238e47184209793127c2fa8656978f24041c94bc58f362f0e3f3849f09e616425e0c7c7098d2efe4408422977b0e645ddc77312312ee634a86b4976f0d145744bb5869e25ea4f8c34f07da27c44bd4bb3856a0ae404f804c976322fc2c24baf849a098400646a7873e28541c0837f0d4d2eb633c84da9757137c2e286b88d4f111c00646558d4e237432a43eb87d62ea60ed841c83670eb41d486e303661c7408e4ba7915e0e4a5d2c7c10f312a8e06e892d0846004c5514ba186562e82541c38915052e8e1c5816f07ad2e8611782e6973f0dac1f683aa973b094447d4b9b84a2272a5ccc8790f8e1b325cbc37b077524ee1c1893a81af140433c855b01fa136a01bc03701ae050a5cac6650d8d25fe52883bb077a0a344bf4b9385c608c25c8c385070e00325c7c37506ee1b725c6c67509b92e2e36288db0ca12e264ba8b8791ba194a5c2c72d0fc52e0e35188dd0ca12e06351889d07212dfe27984cd162e2df621c88ec96f72c7c5bcc89d12491cde1e480b10c030f1c1e4860102ca1cdc3df4b778c360d144ff48f391e616225bac39d0746210e1c0837f04c60032294c52910852dce1bd839e964b1ebc3e548c5869e231249ec4f5094a07ac49e4997893e17d4350882b105a20bc3d687c10fce265c32c86510b120cf41a8863716492dc627a8a0e912714dc44943f586e60fdc4c988bf15610fce1fa83f30ddd2cc60b18b30899312bc2644b6b96ca2daa5b3c0c916cd0f960d481b50b15069e1f281a708392dbe24a85a4834f069c1e44b6d835204fa4d7c373135d2d3e1b98119169d2ca63cf8b43165223b25b5c33b11da075c1f8841c86770cec1f7841a8f4f1e9c21543cd86e60f325b4c3f70d8d0f361fb83cc96cf097c1d14b65869a07a42114b638c6a1b1a5b0c1af07912d7e2a08b5d8c321a82426c36906e60e8412f884c8f4f1e9c52847bb96b61b8401b87ba96b708d413582a096b30ea455783aa96af07a43774aff95fe05025aac5b30b9d2d4e154821f054d2d4613d82a695ff2bfc1534b4f87ea0eaa5a6c0cf10fd2d2e2b886c8969307b420e4b4787ce2b3a5a2c4370b9d077601e81dd028521461a2834f10a12d0e1ff83fd0e052d063ff87b8944b0f7c5124b3f83ca1642379c6590de612943814b3d83ce1072294c105001911ce294858a88e311cc23884cc88ef131c23b84c896671b743a54511895a058c2988b330a212cee599857896730f7c2c243e386760f8c20d4b378c521ae259ac691165e2bc409e4b33895a141c2634b31895a14a42b9851092ef12bc4bb811e95e3) (q (ReplayFast.packedGroup 6 0x13d4048886b01c219fc42d850b10be197432f84010e8a29cc429823b072a1de43e68cdf0a4e12223a2c67f10b6142c42f8863012221ac070865d0e8a212455c87cf0df224623a2c40107061a641ea898902d61dbc5d08ca2812319f443485af0cbe2b4c43e882b14ca14bc4ba847b0c22196c522865d01c21de43e68b710f6226a4285804309ee272409f89bf035210dc2e385ed17ea1efc3cf87450f4607d4226809108b5142e2858a4710c5142e3f58865108e196c32f850b0a4e156c3e9c6a5109220c406c88b68a171fac43284fb0966211c2a4887d1056142c53245498cbe15241c9450b8fd6219427d84b3108e25d423d80430a16152606484da8a17197c1c9887d0f2e1de44d4867f10b6142c57a841d027221741ef81131439142e43e879716ca0cec3b887870fd6219427d84bf0cfe216c33e886903ae077c37688490fa61524282850b0966196c32f85af17b2136c223844101ea00342368385051619ec1dd869b07be0f2442e4a47908e196c32f8ad310fa1e5c4158a6517ea2d7c2978b6a908f211c4354a17968e2172423c8470fd6105433f867d10ca21a442d8a17148e218c63388e509b234d41c3812d13b213a446f83bd051a178c2be88cf081d34d6017800d070a16dc33d8d338d2a34c634b8bc7888211b2523c8470cbe2b4c43e87970cfe216c5a38acf10ba0f7c34c838307aa2cdc1dd84891741285e33f885b0fd6219442381330cbe13c427d886301c2010c5698a210ef21ddc43e81cf13521bd43cb813f02260d3c2fa82a719722b3c13388678706285a423c84710d6149c2ac886301c213dc523473b8cbe1cec15448478a4e1fac32e865f10ce2f1c423856710c2038427b8a30978f197c06c8bc711891fae27c87ea974b136c0178b908fd70d3c0f687eb0bea127c36186bf174934be43188490ace21aa696c6990d7134ae1c183be9a530e0c1ea4ba5974a1082693c0e7113534961c189c283df07bc691c35308452cfe2528b3e980f127c2f78537180d0a3e1a4828e9a4301341594d1f8c321aaa68ec10500da068268dc6190a8e1aaa68cc61b0d45345e32582a88fb71f6c1eb4ce399c60e6268acc3104f52ec607d895094c32ec453047eb83da0d3c3f5858e9a270d3c3944d118c6e17c41a2828f8c362e22117c22f051d343e60680cd14d12b5647a8ad50835340630e8d00974b2e9432b4d0d84760e62685c25f144d342612980270621341e13a86dc9a0b09441d14ce986e633a21d6c0a90759340e1a388ec94e30dac1f68a709a030d0411d82f499ff0ddc08b83ac99fb15542364cfb8ad2189c35c4c91990a32440414cf98c6e21a21d7c90111050e9e1d7865f074d26ce44088ba91871a144618ace929f0a2c1dd47738ee604f23f8c009129e0b643f889b299ef290c36443298652190a678c0d50db9207607088408fe300244a780710fe2207251fc281147d26ce1268c43061d18ae126862b13652aa6574849f1551310e3118cf08fe30b64004894f071201c4033846d123a16e43f8869b038625842088c4306620c143074cf58c5a18942364cf3890a129a678c62b08d92c361b58b0d12f533be35a848d0d6d23f647e83a099db196c3514a1b8082286a675c19d0342026403a4ce987ee29c2673c879111e258c1c94ce586fa0e72671c0e30ffd2ef606c8bbc99c318a434b86b8929f05cc34e8801129d337e07084c6819f033c5714cdd86a20cf409a4cdb888e1fba66cc25f114d335e12087fe99ab0b8c3f84cd382e6067a668c5370999333e34d840305c20f52666c75f055130fe3e3888f187d332e3e38a068fe31a6c3f84cc98d1628ec44e86a8998f0b541834cc58d3a05cc1eb4a818c122a0252cc4bb14b128f607782091479330e1ec8cc18e3a047a65fc34f15d532f664283bb04620cb42074a69847e08dc37041f394d207ca3bec77d075528fe1c485b7048a28fa5cfc67f173d1d3e133874e997705cc4074bf780960542594c67f1651239625988e4972716e45c9487586a62fda21ec36b08791c0627b87008d271a0443a45118d2614425edc00917b532e614a801c95430794550481d871220725fcc33d17f12cc63498b30951b188c54641798d3a05e2650c35f1941105e33f841697270e245c948058976201249bc07d126d1f6624587d8951b09345464cb783de1bba39dc73b072132d608980350192055a659c2dd07b532c631286b48df71bec3f44195838606520e0c1c10cb132be0aa8157013a013a656c4810951319e25988628fb7100c1ed822b05cd05e60bc838b0016001c23587db18ce0f6a655c0f5109132a63148310952b0d8c54a4ca7820e0032652c78712d5328e2008383077532861298a94993f287c3294c9d888e173c4ab85b1193715442b1846c99331a5431086b4992f19e41da84ee992b15c45c54915922a0a0c1ad8c9500460ad264ac07f009a2452649ca5114fa020a648c3830506102c1dd4c8f8fce163a592cb250989229644788a497e315a435d43258cf2139a149c00900422fc401782bd0b9a0c942d78292991b25045584c8b8b6e0a042f34c898386103a643c4bb025a13ba250c4a103de1642642c3bf038e0eea641c02f0891320601282b2904f078429f88270b2131fe15a8023057531f612982bc936b0e144da4c7b896e02d426f4c6f98de280263cc067033d31de30d897491bb) (ReplayFast.packedGroup 6 0x20a1f4c3e9067e106a699c4bb001933861028151170f03e45b7c0ed00190b2e32d865f07920f1c0b0816302be1b841654a2b877e0f041938b90933f218c633899f09fa19ec26e81011721289629b886318ce13f435f499f90c6319c2238ca09333155c236431583b60c5248ccb870d4507be0f7867f10b507be04881ef108219f44348867850e04a41df86770d832e442fb899e864f01246288157064e00b415945a58836289414f41ef90be212c0f7891910d61b54433823b10a608cc1a7867d10d216bc048884109fe04a432d865f1456218c5228849041217d436083930192054c5b785a50abe153c23686231332173a5b7c65b092a02844ff84a90c2212042e746c1869e1ddc43e87c10f2e20ac5678a650d82149c5b7865694570d3c33e88690b5e12cc51587950bea2b3c5a386c110ba2e241c186110fa6173a433c091108204a42fa88669233024442084ff025219f4434865f0b5e17d4611886310ce08ec429862912321e5443c83930192039c42482090ac2338424481a300e211b248ccb47159e21741ef8699070629cc35c855d1231219e1a7865f07221ddc43e86f50f2e0a845a38acf04ce219c42e4c238ab22e942a4cd3317b107be42f884b03de152443548b987ce217235fc5270a7e136c2c6c0fd1091152643280911082163427e8863184615222c6c8650a92223c532853710c6319c5154549869e1e544048d3683df217c425834f10ca0244420865f0a9213c427e8863093e16340f74549869e219432f849f0a92218c0f784f30b1b1f045e486bf0d8218d456787950f3621e43f383910726162411f823701aa22e22a4c49f0d3e024442081290cfa21a432d865f097e12cc32784e910ba15c41f38b470f261e543cd878710f21f9c1e485490726149c69781810b1934de5e486c1159d34d6094844f09d907be32f87990eee2b3c0f7839307222bb406a8a688db32e4436c800c8b870a1c1dd83870b85329e07a8ca69a2b18842e74c7f850e31fc5c84d0f8c22186c2e48cdf84aa214a65dc5f70b5e260c650cb910cf52f7e25d867a977713ec5e38bd8974b156425984fb0cf62e945ec4b718ee60e525b5c5b30cf52c8638584589637159422084de90c32f7c583484590c215844224afd8b5e09542e64abf86922baa515c65b0cbe21e44478c02899f19d426785ce826304c427349db8cea18442e449978c1a08c24c4c96d09d1246652f846c9167328400640918cfe216c33e88690122212c143813313b2170a44fc3df0d951f4e2d784410cf61e8e34d87758d3a11b22e1c5f70b851cee25c8ae68c9f0e0c326c6990b5e19ea2e1c5af1896267c5d9451d8d322cda285c51d0cf507663ba83908123076429387d310ba22cc33e80910cbe2494418882b0ef61eb444d839101ba0364066823710921b742ad87a310ca13e42268abe83b3024425f8c670fa6217445981d910ca13ec2a4887d10561ddc37a87790f621dc446984db01922f642208447086e010c33e88690b5e19fc42d850b10be196c32f85f50d46186c429864d0b861cec22585e108ae2e4432781cf113e28ac2038afc8e7713ec46f8981025a11b45c8800d051629fa327c5f5092a128c324864f0b3a2d4c15385710d960fec1fc8d148c9b18442fa85af0b9208cc39d82a50c9e099c4ed845683b3024425f8c6700861f4c42e88b30cfa21a42d7865b0cbe13e448c85ed093e2ddc42981d90c22184c326843708ba1ecc3d5877b111e226c68783908c9b137c2e780c9049a09844c48cab0019076624f84f90086196c4cb8b8312ea27fc29d852b0d7e1b0431a863b104a20bc1a888ed11a61f9c0ec864c948f109c1de49199166160c34f867d10d216bc285885f0cb61b4c02184f90bea127c5238611170625d448c86bf105e073c6474a478cbe171c2e48437046611744fc83909233196c59089fe9167024425f865f10d622cc2ac8d2f10ca03645dd8392916719f4434850b10be024448c886509f61b4402185f517b2110445985c10d66287634a869708d9246633e88690b5e024425f8c67148e17b40218a1d0cbe18a459b84890d2e11b4220862b09be255c064802d046600341ca80f50ef221244d48918948f19f44348091008617d4459c8b3143b214c11d83450e7522ce3148b37091234c449a47d38cfa21a42d78091097e319c33f885b0a16217c32d865f08020e0c33d86990d361a74435846d1166149c2b287d2916711042d7865f09b2137c27884fb0192219402189891092041c07a800d0c562f844298113047622cc1c849898cbe078451047458a4e1ae2249c4b91975024632f886301c20244249885281231d14431809110d619f44348989046616bc31485cf062226fe01589e108912626285885f10c60244435898910ca13d4070867f10b604cc32e865f072a1de43e68ab919be26fc4248527086e18a44ab8b3704c209343398699001a32e4096820b122d2626048886b0a16217c3688989108e214a4c4c0e10cbe124e11d8395068a124a3a2c863012221ac070850b10be197c19a874510ca2c6c3688847958a15742a6846d0fd71a54658474590c6024443580e10cfa21a4285885f052a04cc32e865f09ea1d1442e87eb10a6211c66f87cf0ef60e5411985af0c52173c2e484370bda010c24f8b24908f21ac293801d08522b123f5c33504761c244d0474590c6)))) (q (q (ReplayFast.packedGroup 6 0x238c4ee48f98d321ad2433c4fd10c5052e433814a91cf05246a147a38dae239a0a7c383024223e20a5c4f1025213f442a886510be218c0a780c902961e8c42481e70a722bd432685af10ba21ac1c183b91a561a641de828b0cf6103452580828f4703b407c8b9112211bde1a08aee8c9b039c3428a450cd62802271c23b0ded053e42a885f1096219427e886309e2138c43585370d0a1a94418882b105e22043e487e7067612840568233047608fc4298b0b10ba19341c1814f1091193652280e71409053e3f884f110ca13f4431886b0a6e1a14352882f0fce12842d78129029e19340068671184502b634285370d4a20c43bd882511a60e441cc80ad06de03a436e86e10e062bb42ba8a388c9b04a433d864d09760034102828b04622f841e78a34829f1a1429b86a510561f24418877b1102003c585885d029e08cc130839110a61ffc1a08aed0835053e2d784f1029e1e8a585c6850a6e1a94418877b110220943c3836d07ce2bcc4bc889b08360c5606a83148f471e8c585414f80de111401985cf029e12340d14b0b8cf61934255804500ca2c9c26244e390aa217c425886509fa218c27183690ce62e441c1885d12be21240f380e715e9257e42f83e710aa1a444af823300520e443b8887d0f0e1e5c1e4841d02ba073c0cc495f90be21544af823b1772214a4afc3e712f21bdc3b8887d10a61e1c3cb806d12d6106c15f8335060d1bde4bc8901161519364af83b9851a0ee2271c85510be212c432812909c6029c25d80c702ba1bdc326885c8def1a441b683e707921e2c3c3878910fa1e4c41b8391067610745968a69196d138e425812909c61bdc488cc5500191bde42a885f10ca13f443186f710a6244442481e701ce2bd46a0c85d0d322ee636b89029223215437b8853025201b46a046f790be219427e8863068208ec6a285af10be0d0443286d7093e17d45dc80510056173c30889110ded138e42a885f1096219427e8863025208cc271800d0052098442983410dae2ee46a2c84903ce039c4964bb982522ee46a1c205122d2ee60cc81a30a3230a45738bb89a8335040d18a37122d350661486950c4a34c636b86b489c708cc2db828b17c20f7c12688530682106c56a87950c6221e42f5897909c6233c42e4cf3897604b4063896d190d2d86123825700191cde5b0873693130e1c25d812d1312031a62cc90d073a161c1cd4bab975612246984c2382de031a5e9c12909fa2f4c00646c18cee0a1c3604a1981ce2f024dcc02f0b99214603481a28f6b00bc2e746f78c2218a442886588bc703e4022820502a50b2e14383c083df111c3da401f803e1bda048c2871875007e00f886b0596024442081ef0cba196c32f867f10b604a469e809f10ba178c27884fd09fe218c4328537124a280441280c90f0e05444dc83df14a20f24022815d17220efc1458a19001926e604f842e8bc7007c43581ef0122210433f885b1a7a2174094809f0cba196c32f8d4102b231440aa83df14a2012c5c880c910960efc145800d014e03c425d80ed10c613a442485710a8a249c412883110561e1c469877b0f920f243658a3b0996058c31a8a6908721ee22c3c02d00190aee30e805f05f5007e048884103de19fc42d8129003e027e1088a5119e6350200fc1ef01222104165867f10b63164094801f14a2027c2c3884b0bee012c15d409f8192027c0a84587812221040f782cb0cfe216c62c85f5160e214c1a2823b003e294420484ff10ca127c2788c230252197432f83970ef21ddc3e68587098e350c2f18b90803f024442084ff10ca127c27881ef0cfe216c611801f137131660948d4102b2294404fc09f0869308e2d7812910c6319c4cf84fd0d2e35042748c2318b10b2e16586f685770a1c61d82ba99e708440ff814901060a341e047919722253c006456b890e15aa276c447084f09842e742cb812221040f7865d0cbe19fc42d81291a7a217421384ff042a1b446a0815502b2314443583df14a203245c8808500960efc425828b001a03c407688631092249c2a28825106220ac3c3877b0f9225ac51d84cb044208fc21c82ca884f1b4c048884109da13f443184f110ca19fc42d812903de0e3c24f85af0f22007c2048a51084e10946a18b91008a05440178027005a029467985ce9a8716bc09483bf0bc20a2c525867b09de1a5c2c04a4b897212ec0068ae7008a0544017802d0b9d007e4328091108219fc42d812903de0ef41e0867917220a342f084ef0ae225b469f8091108219fc42d81290cba178c2c487e10f8e131c06480e702a2212400f81988f2319fc42d8d3d025216bc4dc8407084a1e4433986950d2e1ab41df846d126a17241458287088a122c13282eb061926e633f885b02520f044dc828710951e462d7812914a2109c5258b91076601142f381510f2200bc49a4a4b8b5e04a41df867b051612e425d800d15ce011449a802f02a126e633f885b02520f041468d3f0cfe216c09483bd172217d42d7849f0bc6292c3e589b90b0d292e32e84c5098e10dc0648a4b0b99178e2938539109203e40d1801f02a113b60f78091108219fc42d812909da3504204842718a22e441df85e30516003425d84e90a1616026a0c3bd07822e441468c511a7f08440ff80829a7b04a449d4d3b98522122498c255126134e627e894c9a6f05540ad81270096) (q (ReplayFast.packedGroup 6 0x218c42a894f81ce0ebe1d7841c8bd321244258a8f10c617a443585370f3b29944188881176917a654785e907da03ec3f1879d0ae2286442e894f10a6284c3c9888b125e25c408983a109d2093c1318d328f3b0fb407d8a19129e217442986910f3a284a4b8c3690cf225c41d54a1981f619841be89dd8f460e822f4c84b13ba2a3c1f68863143221522d2c5e90b4927764ee884a97c32154429836b15ad277654783ed13b92ee604685908cc303b433047e389fa1f8c42f4a0781ce281c26384af14d11f8e3f1884a9697039c4414897912e29923f1c7e31092218c54783ed09e2238a2b5c0e501a630742b54a8f815a216a531c49f151d1f8e27e87e294af2c2c24486710d2e292e5e384de946b1a6458547e390ca212c3f1885e8cc30e2c33047e3815a1f8c51a80fb16e919860918660946b217c43180ad10aa216c4ee8a1990d61a1429b8a6293bb2154056885b06d62b5c4c4c85317721a5461486d7158925b61c5866092bf06f4208495d8be621a24a9c1731a8d253e4f18673177124ae1be88ce9253125c229491783461ae4248807490cf1fc4006456b971e0ea2019c06d0346066401985190ad51f961f683e710ad1f8e1f6885a8f47098c383c24f0019198625d8c22864f040c4a942058fe6234c2ec86611361055e07e815702aa08140248b91122d05162fb8c4b125102b60a280ad0fc60a1c09489d905962484193800c8def1adc35a8a811851193e080800c87c725e43b8887d0f0e1e5c1f145e38a8a0cec2d2c83114c911d616e84738b62183a18ac0fd0b4902b6432885f10ce051443480ad029f0dec09486bd18ae2442056c86710d2212c0a28855015a12fc0a7884903ce11cc435831510ba1a441f38af30f26234c3648c670ae2295a239cbe5077320c419dc8810ef6257218ac4bf18ce193a0a7c4bf10aa05140bf814f10ba0f9c23a886b025212cc2748571147220dc44781f8829f21a40a287a310d603f40a7838302520c544298473106207e65128a64815b212c42a886303f221ac29b8a65106220bc440877b0fce0cec5d484f3094202b438186ef046e08fc3ff8cf107250c561c187f10772178c00641f9909621544338869062a21240fc80c901f203b45c8800d129e0f7c27188530fe21f9442e44e3847624ac509431590c621540f380e70dee2bd46a0885283f3218c425885510ce21a40a2870710ba1a441f3836d09c60c54429883f0252262436481f90ae213a433a86790972257c006824d051633d411886b905b630a20fcc6710d2a1a5c274896d0b0207e4614819c88e71d7c44084728bc701b42f1808302d635324aec95d133b2f841b88c2e92bb0cec62a841d069a108a473c53f19cd219e2e887e3828a34d2383c14507061af6094815702aa027448b45a58ace25cc35c447590c625344244473868208ec6a185a5039e1c1a18ac36d11021dec3c783150839107e2b98472829b14e44ee8a7b0fc105160a288648297107420d808f066e07ca0a2c14d06f60514525814d028a052c20f445192220e7a20fc44f06f62484488841f1469053642f814d10cd0816025820502a1107e1c38cf2829b04a40a5844f028a13c4473814d0cf20e0c277857110aa212442e83e7133905360a5814511ce11440a680c90252113c27883bd077e0f7c133827f10aa21a442481e70a7226742b884ef190e12ac00684c7005a1f143e787c90fe6234c440873f0fc6107c0c8859109420cd423a8a19057a17b450745db8956198c5a584ee88a3052c0a288e70252113c27884510cf20e1c1c2838309de15c44ae8539109111460a5814511ce04a422784f1077a0efc67983df04ce09fc42a8869001a212402481e70a72039c0a88917010a26742b884ef0956131c3e287cf0f921fcc469873f0fc606442c884751432198435e8a0f08a2176a50cc6c718ea18f409a4a0f8cc21af42ec499d8a72079c60d86631431239e09488e701da03e45c883bf04fe0032473c129089e13c44738679070e0e141c184ef0ae2003442e80490d220f9c0a886c9039e323c41e495d801a2174024869107ce05440e78c1a91cf04a41df88e719e609fc0a88049001905164ae837b073a0e6c0a2899d0452338a4aec85f12ba2192326c5450c99257642a814b12ba219c2788869109621ac342853714ca2094418882b105e234c44087c90fce31d45d484a1015a1c0c3778237047e29a467884af141d2576425814b12ba219c278884903ce14e40738af510ba1a6453d8795084610741a083df10a60e0c0948a831a8929ee43c87c714f525760a5895d10ba344c434495d89fa218c434812907061a644ae8d5110a60d0411d8d4b07be102c5098ad501061e4c3ca863f010a234c43c88a307320dbc1b8896901d21b742ba87029a971a641c18d4a9aa304a41c186990fe21cf414883be9a9f28dc0414d4d83f206621f1c69106da2bcc1f181a703e60f9c047841a9a97351434c83d505c630a45854d498c522d526a3c555033935161e183d506560a426a1c3410845338e4888950996f06041e4434d869a2bb262ac1d303c61bba5f0ca69164d2ea61f88ba8964f338c1c84b0b8dae1ada18ac9791136106c11f831495df1604277406f80de068a0edc1db0b15292e0908145146b2d841cf414b82960dec094899d051628161ce891181de03fc00648e390ca14e442f81e7069e) (ReplayFast.packedGroup 6 0x2fca030c84903da1084584834f10ba2e74425405398c21b5c0438853069205fc0f684f508421e4c3ca87970f36234c3b3872d0fce107c24d80610a4e1adc5e886bb0d0621743088053117d018627a81ed0f361f9c24d841f0f2a1f1c3b3879311a60d240ed8591094a2ed445f86830cc61a3406786b5098e1efc30880df0dfe1bac03082c105ed021e56287eb1851014e17d82f500a6021c16382c5169a050a249c5550925334e04988548d5f1abc65c4ccb889e321a663cc4115b5323e4868ada98c300cc4204c1b8c322fca0a6c1e10299024e049885e97a31a6435b48bf8d8e22fc3644ba9984a340a5d3c545112d2a6e25788a88007000c08f4a8f94be08dc11f8a8f12ea20c4440877b16ca2ffa547c0e10c32184c538879516ca2ffc476887d0a5e20ac5324a7190f2339c1c9852f1681297e34280e1131624b443e81e9105629945af8bf51829292e58f83e710fa1e5c436494d8d6e33bc4a648c981c21ce443c8a7b030e2b4c4c585270a62150c00a86650cd20dbc1b886b90dc218444644a3595a6335c4c54a118dda1f742bc46258c4a0b7418449d18a4e19824bec55519a5253e12a8ca8919323243dc494d94be15b2464c6350e21126e29a849b0b2122fe2ba8bf290cf16c42e4466d8c5a1ae2330c8791995024e4318093006621944208c2110d50fae14388cc812700cc42088630126149c43281ed15ee0faa049c0331082219443184f501c207b453d87950e4a1f845d48b49084627441f680930e36047c0f2c37103c9175e3ff83908ba71a3c2b986c8896319c434e869b14950c9e07f826307450c6606a8ba700f109ce0208c1c82971a141b58a4504e61dc43c988251416220c0a58a650032035429785410486284410f866d0f0a29c2139c36b07da222c46988a90ba629c20a5c3ed083a052c0d48b2f117e2e7a122c6370fe6234c2eb421b848a0a0415b41898d222c8c394883f06a60cfc440877b0f1e10741c981a7031106fe1c080ef073d06962d88d14806700cc432418981ce07ca0aac4b517a102b62fb85cc806700cc42f40778dd612c2019c033031202b403b414784b21a9a056c103074623645b0407790aa00cc25980ad00ee13f442d83ed06d621ac3ce868506d61dc44128c0280ef00cc0c4821b034a040c259894d09b615440aa81bf14b20c9c1bf832509d200340a3825700ee0acc22785e1057906fe0df858082ab040c0ad815500920c9c09188c8834b215410d8a8f07da00cc099894d1092079c59e86fb0f261e544458879173e044c2598a0b1106087c06480d101c6136c36e85510e3204740d28c1a843713f4019c03310c5028e089841680ef056c18c80a3043500ce1398189015a217c42d894f09e6216c1f6813310d6212429b807712e20dac4338a6503b219844188233009203e4019888112f901de09980771109253e1f681e7129e22124c4c0c9074525c642a82510746242607d8848910b1b8c42a486790d61a1429b86a510ba2214412407790d614dc03b46618cc2219a139c86304e6217a457c21f04f109ce0c486e304e501de03b885284e721542798272910b1a441b583ed11161e1c4698b9f0e3b0f2459686c90162143c4844273951e0fb44b88849026609cc4c443eb946a21720edc57503b50f9645784cc84e701dc2938b0b0d2e2b9c647407786d60fb40f280770f260fac442407786d607941f6888b11a62e7c53882730f2a1e6c53d87e701d201da139c41b07d60d1c19b8a9b023901de1f284a100ed079606a81e480ef01dc08e827315351b8e486891111ed132607d8acb16c20e8a03cc0d5099101de37586e30dba1c7408e807900ee0f94630868d110d25c60f38970991f1b5c35d48858ee21e4c4418a0b083603a411c8347066e221263ac7c10cad2b461ab8cc692df2b444ce469387da1a4c4b74189831221922d2c4b30b661692617c88b11a633dc3f641898312217a60dc58109d11aae30d86aa94871744227417b87aa05ec1ed47e38d2233dc49746bf8b6e16961c488ce8313212c2d281890fc602b435f479d9116234c1d58a4314711afe259885b10d61afc3ce4a0f83ce283a2d2c1890fc6169460d8854984701fc2084c1b8966040c26d8c9b0d2a07bc46588028b4b02b40c487e31836212c259885b07da308c2d281e701920eba611c58d0b4b0fb426d85270b4a21aa60dc7e3031212cc0f780ad129a216c1b583ed1092079c20e87930f2a222c43c8b9f0726044c0648cae9437112c50d42058c6e08125e2c77111052ed65f98bd50d8d2e56257811c95c703545714ad786d6222c4548a7104ee2f52507c41d0f2a223c5f248d1978a10823c1c3d507b612e40bdc1c302f51cd607f87348d271e0c349866513251a4e31b85f10b0a1e0c46886928f071e0441c87830f7a09c42f88a0f0b092b5634883ed06d62b5c5a3884f15b218d43c98237047e222c3c3892f07920f1c0588ac692df0fb431b86cb107e20ec3c287bd12dd257e34c80ed071605bc5d183db05ba0b544af8199033a01c467e4a07871605bc659846c8bd30d3c50984e315ae2b543ca80e906de1ffc31d86350ece1d8c3dc82d11a0107962578a30831317a442f408b8a72039c50384c70e661bbc25781e502ce16440458188943309c467445e98bd2212a18dc3170636238e5ca83a88bd3218c27985e9151e218c1f688e292e3))) (q (ReplayFast.packedGroup 6 0x24e1128451174e178c044829510aa214c128828f10ba272c42d837307c2075c0f4871b11161e1c0498ce9044625aa38dc793104a29c2049c3730d0a222c3c388d3125e0f244b58a390d8e2cac08b8092851f11442f1885310aa08945d3828f01111af63f88cc507aa2e8c16a82dd001a07f435e846c88a3114404446bd80da2f42228c3e710aa107c42e428f88f23412112c08900a6160c147822508a1178e1a4898f18ed1146420865512e231dc42942258d0a0a542a288ab112e209441881e303a6222c46988810b0a1b1c20d863b069221a442a884110a61bbc38d874d1576216c228885d125e33a41b98b9504f2089440a445184a228fc48883a2851f02241f6805310aa210435e885a811321ac147808910961a140298583159e230c3c987950c6a234c4478a3914ca2d7c297879f08a21f5459785788113212c547834f07e20fbc1f683e707be1a1402985831082217442d85e3109211440f98089010a20d4429823b124520d610489610fe229cc34e846d0abe16a60388b87034511461a7868508461e544478bf514ca2d7c496852f01d203543dc8a690b510a3e435884b08a20a3c3428891069e2154424827b08361e544478c7710a6097c66383a284f71a14448834f07ce0fb41f78b1318ee20c44408b6515da1d342fa88310ebe20d40218b5304f51146425828f069e2154420886908a22154342841b0f261e544458787111e22ac63b8b5f12ea29944248b1312aa14bc07d884d10b61cdc1d5445187be0f9c1f6885d10b60df41de83bb02420a2c3d18450997f068c036800c96272154349c85310ba11e4685428f90d60a3c425869310b50a3e42586370be20a3c42a8b1310a531861f686850b0a20cc44149a783be036c4d342cd8d0a0b342c2874190662c7a397c1650e5e1d0260ac88310fa1e5c4158a70859b038434286370b0a20fc41b8881111e339c20d82cd08392dbe3cf874b04f114660eb851896af0dac5694a5f8ffe2ffc52f8d2296a31ec422c4b418f26234c34886c70c6a1e542fa8b6f0dce187443f4a798eae0a920d6c1ad03e5297e0eb8b56940f2d4c5a8495b878e21d61118278906b20c43af845e8cab1a14412883111a622043638a390836107431d81ad06a607ca302c16f140e06722d4c879111e0e445fa8b4088bf010c15342cd96be14bc19f81d70599000634283ef07e200041a98aed0dda1f7422f883512ea2094469849d8af226c2166c83506a61c0c47f834910ea1e7c41288310b5218143bd82cd06de2b4a22fc0e10a5e256c53c400187e20fbc07086370d0a000422f85410c32339c32a8837093a28444d8400187e20fbc52f80e1182a07a421187950f2e223c6308ce70e5a2fd400080130a5e1b946608138982b0fc41f78a5f0c6e1a14576895b17f6184c2f78b8892b7038429786a5106220ac3bd87c915a6256c00d87fe94e31a145af83ed12f60fa420e86a517ea0d4c0eb8c14925b108c4968795047e29c2547c34f07de0fc45474a078a9e157c503869b08d9323e1be898c973313dc517854101c22e6421d8c608e571cac09e4c898bde0a3a630c88f17ea29c25d3c1df174d22464628891115506261b683e703112f462af81a28e470d3c3914bc386f60efc05a8c58977300841594b9d93b21d3a4dac9b50db12dbe34883670f261e643c388d30f820f24364865902c606c4251849917e52d362f78868958b2dbc42447838d321e0c4954abf84ba092c0064abb80a621a427f814e94df24143d146bd86f613fc09486bd124224424c4c8a1140925565d88848917f08cc4c448958a5e1a92449c3df1a491fae235869b14dd1d3e5b0884a8a5324e4025821302b514660f4870280a7014c432447f9116234c674874f0d8d024e301850f08fd0186127895480a7105425f809310aa014c11983a300c21fac4258c8f10910186294851900c11fae29484c30a33014c1f3851910b91ede01584488dff2b6c424447990a611e44244529882a318228cc23311f5014e20a84bf00a5126e25d812d09d111e63f88ada80a700cc049805310aa126c23c8519108221ac29b8a651062220455f451987ce214c5ce885c893700cc0298841109621ac29b8a651062220465f4479908221ac342889288e315e43db8750883f0df44f2441984b2272a160c41903be036c55d405380a6219212bc37b073e095c1238b610db204b425d89d9018e0cbc64440618a72036c0f684f500c102361be869907aa311c67280b7058214a4115839a80c32cf4046879b0fce07b403042c1939600b443b408d8f2e1e6c39687e71772050a043c43917e5018627a8591083e1e4c3ca88d30f8e13d45068471117d014e02983e707da0f7c66980610a72216c42e884906f6021a030c06118c2014c1f383ed07be334c42d885d06f6311c067884b06820232043c699010d033e1bd8ce5016e3162046c699188e05740f680cf011a076e21188950315033e34c80db011b2124043c6d70ded018602983e707da0f7c669885b10ba214c5398699188e2c2c28c8c290ada1b5c677405380a6212429c8c6101b607b427a8061167a1e4c3ca879b11a61ce43e387e703221334506841f08f2015445f406180a6212429c8c6103da01845e1883c80c3214c02988490a72318406d81ed09ea334c03087950f2e1e6c3e3872d0fce28340a1841f03b6164424d86c7011a) (q (ReplayFast.packedGroup 6 0x21740c48af308360fa404781a681f701bc03d814504a20004029841510b6210442482090ac206240d6885310da1e5443c836b0d320e4c0648953044901be0e9806f00f60944000805310ba210442483730d2208242b08a170f261e1c46986c7031a03ec46a406f80f605140298251000201bc0e941a983522cbc33283aa80df10544208849041215840378be1035b257c3f88b87197d01be2b082090d320df451e80fb035a0f5435c895307421af4037822b18c5074e0a2885a835b1a641be80fb0d72068c1d0819d00520c140b58c23122d03be1b98691125e2cac0448af10ea21ba41e480b102390396445878711a631543a68b2301130dcc348895b19d101ee03d814504a2216c42e83730d2203bc04487930f2a222c3c388d30e7233a449783c707922cac59186c7044602c4301816304f21d2c3a688ff0dba1e7c62a82cf00b2150c072819081df051442d807b10ba1a44128834f08361e4c46986c7031a0dcc3c383c902c60f1c15f888b125e02c467489f101de00020c6cad510a903be434817f0b5e03bc429825f0c52173c187830901361f62077c26b06e62d0203dc0890f2a21e40a2885b169601ea059c8d3111618ec13688e280f7000442a884102fe014c03d80ef10a501ee12880890f26222c0a2885b000221540c481ad13e221a41a7837d0f321f043cb87950ece1ce434c818d00f6074c0d780b301920e8408dc5af17be1e8a059c7590d320b44059818b051e016429385310d7218442fa8b5b15c2194a059c377095e046c05941af91a6222c0d881af12d20eaa0c6c37d0d32078c02a82d101920e84119834305e6184415f86b907b6149c0ae818c85a31a640c881870a4e057435c83db0c222c4203dc85b0f26222c381856b10b617d43cb875916b601ea0d6c34f0c7609b447a83a880f71e4c46987950ece0f1403d8765035a102c230861d00be0b4417c440b8f26234c37787030f2a1f1c5ea8bb508c612b438784cb0e2a10ec5c741ad8a62150c5da408984a206b4436841b083a2b3c0e9833f06a6039c0a280530b060944000885b10a6220c37687710fba234c4258089074f08b443443758aee06d41d583a70cca0dd436385850c6a2dba077c37d0d32278c59b80ef1222153416c817a835b094420d834f0311022631b80890b0906264258885108105161288841031205140d687930f2a1e1c469887907c60fae170885d0d220db444d89790d920f1c1e480e9044217a21f1c84917622152116c5f707d506b612881ad028a0624029858308360d4c19f81a7883a069c42e41ad845a0624420825108360d244b88852828b2104116818904a20004029869910922ec4104856110aa102c429801b069221b406487950f3206744a988790f8205bc0a288690c6e06b447a85ed07222b9c1198bdc828b0a1c3f6804b028906b631b8c9e834f07cc0d6869106da1b2454981a6845b08b40c4884100a6160c128885d109621243488bb110aa2d1c1f1836d0f261e5411b823f0f0e234c43c83c90d920b842f4c1b1156908b60c4884104a200040298699078a212c4248bb10ac22154244840b19f6214c23685050bd10626420822d03121e4c3ca88d310f221745918abb1a4e21520c4c22d04a2106c1a4872300a6160c42e88530d222e6c42a836d01ce06241c988690ee20a1c46986c70c622332391c22d04a22174425834f08361e5443c8d27045a217434882510e46210455d8854835b107420d808f03590cde19b8ba88fdb0e0c64847e9849a35223c1c5f514c51c6e00f8c2e8df70e1465e46f78d0221ca2edc65d0bb51b8e34c86f68d9b007c37d46c187fa2b62102c67d0409091633e82448c5712cc5e9429384b60a4a2d4c01f10310c661b88318815b16bc05644c18bee2bf223ac21117ed11462d9862a881b007c3f6432b803e1fa2117c32b045d102e3f88961170e28da1f5c5af126108b60008251108208b402986990dc62154073801b10a61cf41f58645166e18a42ae854d08ea11b21f5c82307060a1c6958c91024222ca00dc86d06921e4c3ca88d310f20e4c33288f50b0a006a1b7c85313122152116c001045a0e0c34c884b10a60d3c20d879510f21f1c4c4885501ce0e641c982330cd623d459b862919f2149c2d78b45099508b60bf836f12a203fc48288fb0706244443b822d0f050dbe425885501ce138a170c0d5059b0dc41c9428f8a86017c0c7425184a22102112cae70d7100563bd873f164e0e4c0c380150ffd01be16f82e1170e0034037846c8297198c0a54001800221aa0a5c47717a9024e0ef80db02790226365868f0af10006049814b01c2000460a885a80030004049814b059a21a43428089050e233431886c7173220da0a5c00101261a14044829500a6160c112885b06d6291432a897514ca052c14788688297014c2c1814b09823182112c8410002178c42980930112014c2c1836f04aa089442e818910d20a1c2fb86c1190a264415c83e186ae020a112ca650a4e1a144558849104608945c3840b081a353a1b7c685104a234c2c286c7003721a431883ea80030fc41f783ed01260224029858304a221040008869003625d4147c5f70b5e343a00dc831105622043bd87c915a6262c147801b0d990a3e1b78a5e84a30f9c42e83ed1126216a112c3830d0a22ac53288490a4e08245398cc50b5211b20f4c6371911) (ReplayFast.packedGroup 6 0x210400f84150066053c28084bf109606340d6884901fa319c47441ad8d0a007c19d8831107e25d43528c0f0d8e11ec2fe896f0f710636420807b10aa007c20a8033029e14041f383ed10ba216c0c68527034f0e0c2598c3717b206463e9844e806300c4006418d829e0fb442d807b109621544358841003e10540198501097e2994418877b06760e6442480c90ab625144b9899e829f0054431408f803e1e543bf883712f61074195808f062e06320a3c6710d361a745e384d8812717442278c36811b2404505403b807609ca043c36b0d0a1dc44128a0b180625d411989da80f7005420a807b1082218c42d81030cfe00cc280808710d6156445684db011319e44ee408790820054431841500f6216c33f80330a02040c04381471095021e420801510c6040c20a807b10b619fc019850107da1a9c5f487a310a612dc4568a130a4e1e4c3ca888f12c61e7203dc37b002a21044fa886280df11ec3004015810e007c03d801500de217458f8af70d22292c1b6877103be075c3c388d312d60f2459586c70d92143c28c86350e61021e044885480f7005445c401b850e0f0a00ac089010e024c00a808900f601bc09984bf082a014c42a884901c2053c046885310da1e5400d8879030f220c42d408d8ac21a643f8808d03220034036818706be0d5c04181fd02d6067a0c8c38b02de2e8c1ed832d05ba07f4208819f0c0a072c03884bd08d9061e129806d0c4a0c1c18882d50c5a07f44be846c811b158434c8961011a0834033835f033e068c0b783cf022200b44d1414f80f6014c00a88490ac201bc044885501c2024c34c884b09c6052e59b88528127022404383ed07be005403d80531092216c1c1814e811b0e0c6628699174625843f886bd14e60d7c0068ac31a110056046806f01b6022403d8855002a1e4c3ca88d310f20e4c441866510b6024c00d8585019f0e9c42940938112215403780db002a1e5443c839306d21ce40ef807b0d320f141ef809310a60f5c0ae818b0a4e2cda049c3f105c2036c0ef8a350e662bb402a8187032214c40b3401580de077c20e8089002a021e00f8854802b01bc0ef8bbf084601bc044885503be01ec34c83ed10b60e0c1ef83d702ba0f5415f84f711921c941a98aed00de036c0ef8015107e1f3c1f886ed0fba014c2c183ed029604f459d8cc30d8a079418c8531010d023604687970e5a01bc56e884a811b01bc462884a811302340c480930ba2033c42d867f00a6160c1f6806f011a069c42e83730d22275c3c9888b0f0e234c5a783c916561b240b184710111069e049808d109601ec2d785f704b224ac39d85c881270234049818983122122049c06f019e216c27b806f01b6077c434863707da069c1a9833f035a20fc41d86f90f0a1ef404981430232045c3818869169a00e468386f6835b18dc33f80530b060fb403785850d96199434781ad023228420d6c77d0125069e03780db03be18dc33f80530b060fb44d3842102321e4c3ca88d30f8e161436586630d1a1a3c59d847711d50626425890d15962b6c3a783a2819f01bc03d837b011a212c0c4884903be033c5cd885306921054210879311a6069c1438bc319ca095a0d3c37b10d218dc3658571199631620c4cacb18b1033e1ef83e710ba033c623408d831201bc0d380530cfe2164261807b0312069c029867f10b206b41ef808d0fc906b603784f50cba0d3c06d8ab917821f3c36189b2834f0624037834f00f61a7c09984bf10b60fb44f88869034e21242b081f306fa1a6408d88fa834f0fb455e806e831301bc0d38189098621920c4c1a7031219f4434865f074a01bc1a7807b0d3e04cc25f81ad10ba074c2b08cb9039e07f421083130f261e5c3c3872d0eb2079c429896b058a17d402181db1391079e0fe828d06f6211c2cd859509362afc1d08adb0b6e0b4c11841d380de01ec0d381ad162a21720d6c34f0359069e0c4867d10d20dec03d806f097e10541ef83e710ba1a640d386d70dc625320c4c18900a601bc1a7807b0d3e04cc25f81d303ce21242b081f39972073c21087970e5a1d644e488bf15d1079e0e9885d137a01ba0edcc170e96281a0e9c18900a60d3c03d806f035b1a640e988490ac206b435c41d383be0b020d6cae70af6124a0c4c3e710ba06241ef805300de01ec0d3c69906f604cc25f85af029e046c49583a1097612e40878ae70f6906261f3885d07be014c1bd807b188e057403d869900de0d3c43486370be2053c42481df0312036c35c852703b506261a786110ca6204c44088c4829f1a642b08cc519f61224236414593722a9203dc001003e2154000867f10b6000433e841506f621a403d884b050e27641dd8c8516c2051420783311199051614387ed0bee0ae203dc0010cfa21a4435865b0cbe01bc25f834f1122212403d885d07ce178c20d88530f261e543c3888f079225ac67686a502ba0afc30885270b5e097c68e85cf13de112203dc00100de196c4358891109201ec2f1885308f203ec55f8a2681f704b44b6407b80de0004435867d003e09ea037c06f003e2154037867f10b62104037867d003e0dec434814f07c60dbc4e184ff06920f7c432853903ce2342037c25100f601bc07d81450f261e543c388d310f22104424884b09920fac42a414581f601bc03d814500a6160c1288188831b06a40f9418990b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5041a381a6835b0fbc1f88039007e2bb4376819110621dec6138c00832325d4532852b0359061612c822d136904e643580331096061442e83e7029e075c42981391092064442a806f159d04e643583e70066010c4eb87930f2a1e5c03788d3111e1cb43d6885500c300cc0ef84b310d6283c4ba8a6510ca184429384fb17b203bc26d843700c203242f681390226237c274844b0ae2115c32486ca83af061442e83e703a7178c435419186f633620c2c033109621ac34283830322053c0c28855003e021c4328b490f261e544698879111e1b1c0e9820912e906161c18033010e21940c28b4910a61e5c685872d019231720c2c0330706021c43284f914261e5c3968c5d030a032442480fb0f46229a0c2c03303be21ac50987970eb21cb43ca888f0ece0d040218037134a050c0548184835b187c30b87be83230e0c019884b00860e9443583df07e20fbc0a7822310aa075c4188a650a4e06441de8865022607b427c81ad1446074c1a6422387de0fc41ef83830066010c1d2822310a60d040f1886503da13e45758a230f2e1e6c39687590fce317406480a90966330c57f84a112ba149c3e98a2c83c70e0c043c4b30322021c34d8802832313ec2598bd90322078a111cd0b021603dc539800d08a21dd4541418592ea29946128c0f0c3e06143df86eb046a0a7c11182f283fb14bc2568a00803723840fe8571022613bc00d844e845b042c1cf422b86f6236462c420d870629cc662846c841317f460641fd81b21cac5f2406f83ce01ba0f9c69d0cf507a634e8bc683cf077c06c8af480df0db41f3801f0d0a1e4c3ca878711a621e444783c91472226c4ba89250362143c066806e83c7051c259898110062eea0edc67f08fd075e440877b16ca2bb40e9cc0114d2033454b408d87da02345a441cb83be03641d740bd817a136a0d6c4f903da010c3bc887d13521e5c62e814116ca069e0668cc2831b1ee45fd87ff0dc200fc0668a208303234c44587e281df2fac63540e5869e2adc44488ba81af156c47480bd97d603d4006408f816a2542043c54b133101ee078864e8067210403d8855003e1054019814f0a02021c2ac81570b6602f4425808f10ba069c1f3869106da216c06b822d0c5221a418a8b23109220fc440877b0f1e10741e481811105035e03d814f10aa021c05e884b1082007c20a80330a0215640ab85b3011e069c42d885d07ce214c43783490f261ca4445878711a603ba047c0bd109621040a7807b10aa007c20a80330a02021c2ac81570b66023c119851d0712214c1a482510396216c4468267172608c416f864301ae21a42fb8c8a81af25ec3c9888b173e1e643e088d3003e18dc2f782450b0a1b2c32b85d50cc606d424c84a315ad02f6420814f00f6215400f841500661404043855902ae0874047823b10a618a428e831510ba21241f3869106da2d1c3c9878711a625ac1e48b2b0d8e180c167816114d21d8a043c14f011e08cc03d8855003e1054420803310d6035c05e885d07ce021c293854b0aae299423688250b62234c591818c810f02f442e83e701ae0a5403d885510d6053c420801f082a00cc280858302ae16cc0d3885b035a21a42fb80871a1e234c4ba8be31656039432a41ad80f6215443580d7017a21040a7801f082a00cc28081570b66069c42d84bf18c2032463384da834f023c119841504fe1bea05ec0d710d61a1403d8855029e023c119801f082a210401980bd034e149c2a5855714ca11b441285b111a616140c6c8690bee1724621818c834f035c05e886b0d0a01ec42a808f0466210400f84150066053c28081570b660e240d3885b0bc6214c51f82d910d208c42c28267107e1e1419541a79082053c03d8855003e1054019850102ae035c05e886b104606362f18852817b01ec42a886b082a023c1198841003e00cc0a7850107be0fb442d838313d621a40f488531046055c2a58557188611b426785b10d360b740f7860f07ba003432280bd1291055e08088ad0019035e20a86d500f621544358841003e00cc0a785011096055c06b885d07ce2d1c0d687931092234c1048acd1471035e420814f00f6215400f8415006614044258157115a0404006808f0476214c43587f1109206b41f680d710b5055e03d885510d6053c00f8415108200cc293855b14ca0ee442440d780f621540a78841003e10540ab8032811f063403d885501ae216c1b583ed1082053c00f84150066023c2ac8501034e214c11686290a3a21a418a885d16462124348883f11021dec3c7841d196e0e620d3c07b10aa035c42d83491619063606b841500f6212c42d814f10aa007c42080330a020fb41a785f5159e1e4c3ca8797111621e43ac8b9f073232d415440d783a601ec42a884b01ae21040a7807b10aa007c20a8033011e15640abc501034d0406223810081af213c42e408f80f621540a7801f082a21040198583031a09440eb884901ae216c5058879011d035e42a801f0066156c28080fd128a035c10481570a52056c09083b70092012c00687ed04921bea0ebc25110d61a1403d8855003e075c42d836b141607643b8887d0a66151c44588d30f2e20ac1958b9f14721b1c20e8975064206d42fe81e311d9075e0c681d380f62154420801f082a00cc0a781cb8a0230dc094844f050e28aa080c10109c10636435807b10aa) (q (ReplayFast.packedGroup 6 0x31fc43442cb859621a204fc09f10d110863c88868883b1304434441b8bca21a220cc93510d110464bf8868881f172c434440b932221a2142c28510d10fc62f0886885030a04434428b851621a21f7c5df10d10fb6320886887d716dc4344287850e21a21f4c5dd10d10f9e2fb886887c7174438b42918ba20a421eec5eb10d10f162f388688773174432243af8b6a21a21d5c5af10d10ea62e885f8874f14bc08f439b80862a421bcc28d085e0d8c48e43758d1634621b7c4f7145d0d5e34c88210e7a34fa1a9c39101571a44055434f8cee20040178426869b10046944337894a0d4432c405d969e01744d783368693313444143478492247a0a4cd3f0292246a1a0c17319d5075629c81d4867f18d45bf853517e50cf621a842f06c224720fec68903f90cee30d8c04866f1c2c55b422d845a0e42190c04918e50c7e25984fd09b5018627c804300c102ce1fe80b286331a4447741d18232074409e4317868a27244ea8ae8828b0e8c1cd8677028907560ea858a862b14e44fd43138d3e1aba182c435085e102448740e587f6039217cc3c911621a8a168c489088e0b364c2846c8583078403040cd819a0b32150c5af13810a7e28f89f2851f08ec1a283970ed20bea146c435085a084448e42218d220f244b5815f02c22aca10fcc5118a502ae0f6801912d60f243638603044202ac56340a983da00641fb892f19d225ac36380a9043e2b2213ec139072109ee14c88ae84eb01041a882a684e70fdc0c0426d8d222da212bc23b054109462a286a1105e036c3e684cc848b2a9c12140df81be2ab2121c5f308bd08b643e822c816f02dc1eb41e98d3607a211ac351067a23b2116c82b17c908ae3e3888f1539088e11d836b04e2296c1c8420d87f60f240d886c884130b8c1ea41ed87f20f1c18f86c683cf03dc38341e386d629120dac1b50819077e24c84a3176902be05788a883af19dc1c389830019074e3118866839709540d241ad8ee6220a0d3c0d911050646492818d913a226a0c2c48d0c5d053e0d08099033904e61b5836d10ad00e601f80390065047e25684c6821b310c42940fb8a82347a077c6891129035e1bc89c6819709f411840638d36018a043c69b196501be24587b680a72f2c2e4403784820e62019c3a9075609dc13a8a08802b2f9406c8a76800300cc00a8855003e01bc42e83e70d220db4000886503da13e45a487930f2a1e5c3cd878711a621e439687e7079225ac59686c70d92316c0298603063e15cc24b8591006e08844bc40378dbe1b8429e87b8800300040a7855909f600dc4298549166d00de000814f11ca032427d8559002a2154037885d07ce12cc00f886d09c60d243c9884b0e5206042a4803710d101be0198133000200540a7806f0d321054585855115ce34c2037c6990966156427d88e50d722fac573857b100a124c0864053819a02c409e40379976216a00ac0010066105400a886503da13e401b8053096608ac42d83ed0cfe01bc12c808710ba1a441b98b090f261e6c445878711a606043f38ce9078e0f2436486c7063a05742b88603092e1f0c2c88ae70a4e23f426a8956810f1a641be8b0b0742326c26b81a480a700dc00a841510c6014c33e867f010e21a442d837d050e276462c4037802a219401981ed00021054425814f019621741f3806f13ae1e5c01b872d10a62d9c622406f897e1a7c4248d2f00dd032e1be88d90f460e6a01bcb3d0f261e1c46980e50f2e1cb4445879b0d2213e40f680430682311401b8aa11446032c56080d681cb1a440af857512d20f2206bccc3023e0b0c38c83c706f21b7200ac001006604cc00a886318ce156427d80ef09b212242a485b3178e2e942bd87c3011b231c27440878cfa19fc434885b050e2f0c12b406f8212295a00bc6bf002d018e30483da80c303644fb4017919e000e1c5800c800300cc435800310b60fb40378295010e000442a836b03960054424886318ce005c43281ed1466023436680cd01ba087c121401786d619fc27d88e90f3a03245e240018006216c1f6886b0d0a19fc019806f010e00044318c6701ae1e4c46986c714721e5c3d6872d0f2a223c445879b052a25d453285fd08f6141c36d87b90f3e18ec1ba85850c96306c32386490dfa1e9428c803f0e0a11340308457002e018a06bc0e5006501be001885b07da212c06b886318ce03ec42a836b00de1e4c56740fb8006216c425808710a6035c4318c6700660fb4647885d06e601bc3c980e59692275c432884909f6306206bc67f0001021e001885b07da074a037c00310b60fb443586850cfe234c3638631111600cc4c983a90f3a21a413384fb14da219422580e4800721ac01981390006061442a819110a6095400a886318ce0634424808710ba01bc1b68b4910ca13ec06b88e904fe0e142d980c904620e4c15f8ca50ee1021e019886b00060644429801510c6063442483830fe2021c653886501f62d240068795088e223c5fe8a2c832321ac00185e2831b21ac0c288550066000c0f38a0f10ba078c4324185883204e200dc10b18d1000e09c83a510d600cc1ef83e710ba0e0c00a886318ce021c43281ed09f2061442a801b1092000c42987f1041a329c58d400389f207b41f783f1035a069c418897514ca30940c8847b0a561c8419b8aa31446000c0c641a783da220437c8aeb0286) (ReplayFast.packedGroup 6 0x1334135815f08762a62114c9c3081211c20bdc2290521047608e8a1c82570a1c4ec411d8062025403086990d0601e4425825b04920954006885d10a621541b6811d0bda0f9c156849f0c6e276442d83f704da20fc41d878f0f820f1c5f782ef0cad04760188855003e1a6442e806104aa214c1b6803910c6096c124800d014e025403c846f04661a0c338866f0b8e122c24384810256216c1fb817b1082079c1cb811d0ee1079e06480e703cd04761fb888b0f0e234c1e483c7165a0c6413685850a1e0b1c318844d0f7e099c390811d076105ee42a886302662b4c281871b0ee104ae0bd8841122a0534095884904162a1a03cc5770b4500c603c80310bda018412f824f04b208cc34c885d0f4628744258853120a11bc42080430546216c572890510821a6442e83f706e619cc1ce875d13521d543c3875709ee032437f81dd0dce0882151c84b120a210402184f7014e17b4341867312a2032405a86ff077a0efc1ef8a5104ce02141a282a30eaa1d5c3af87870f8e1b9c06b82210cd2144443f82c70c6a185438940798072218a018c06104be093c12c8095046600e434b86950d3219cc337869f0b8e00c42368905090e00740e7839d0192218c4258853062e2102030c4a50d2e19bc57385c907521a6442e807907ee216c1ef8a1d0cde1a5c57385cf088a27842e484a5007201841b24549877a04842104061943a121c000885f0d762874243884b10c61a6434a86730a92214c11d80610ce610841de842b0242073c57c884080c31a5434c86730d3e10a44f6801d00c20ef22a4c311061e1dbc4d68c848a471ebc3c64079943a19bc34b8ae70b9e17242f68487086e2784237836500721294425800110be218c34c885d0d061aec1d4857700f2032407080e71082079e4e2884880f313cc00f852300f20db458b84cd0a72079c3d487ad0f0e234c405820d165618043c141e786da007c0f388b7107d148e3e287cb11a61ebc0f344a586ca00e434b866f08a62b9c50e85cf0b920a844f08481090e11142f684a50d75053627b80e702991296521869910ba1a5c34186710aee129442d817b0a0626d427384090b01129624f863706da0fdc136883f10761e3c3e0865717de0cd418889cf10a5114e000885e86cb279c42a41e796562cb424f845308ba010438540618ce619bc090800d00c208c20bdc17b03cd0b060d081a31356291a0f3c673094901861d4828a80b702041b240398d2e1a543378bc700b61a5434b8bc70ce20b0450e856309be079c01c88550002018442f42c18d2e1a54338802d08da158c26f40398d2a1a5c5e3866f00722b9c2e340398d2a1a5c5e3866f0072016e02d85ce80730f9c34a825b04920ab412c85230d2a326c11986950d2e2f1c33884df0192152427886990ce6215442e8841001a0db42e180b5077e216c1cc83f70ee2222c01c82c109f501862e180610b6d170e34a8697178e19bc2e588490d2a1a5c5e386711936137c07e85c3019208cc4258841194e1fa442983451609170e42486950d2e2f1c3388c9b09be19bc2e185cb95ce173a2e1c249194d16de42086950a47326c27e854880c3148c030884a8a471a5434b85590aee11b431386ba80c31a5434b8bc70cde078404a85cf0466018228dc34504761c24686450b8a36142a290c5210a4619ea2dac6390672195a2d7c203010506fe12c81be8b47157435d45a18ab21ada01cc681007100ce3408032830319fc0c042f98d160be20f6c69103d90836348820c835306ac0d4439b8be60e6a1a0c467068102ce33f80b2835f19fc0d744c18cfa130213ac5f504e905ee108817a84db19fc13643198cfe0c622cfc5591089160e2c186d28a07160c28142198b0608622b7c5830add15b62c1856c894f160c25345818b0616022cec5a310c9166e2ce88648b33168443245978b3e2192109c21310c9085e10b8864840308044324203840621922bdc57b10c9153e2a788648a9b1534432454b8a9621922cac59910c9085610a886489f713ec43244ff89fe21922bec57d10c9164e2c988648aaf155c432455f8abe21922aec55d10c9156e2ad88648ac31584432458b8b2e2192280c50110c915662ac8864841f083c43245778da221922b5c2550541150e09381cc8a7b0da41b6867b0d3a217229ac4b30e35076e1fb81da8a632a5c53480e90bad0f862258b5086bf0d7c1f045299a7e0a0c4db891a8a3b184412a830881530db4345801f124a06440ec882511161e1c46980a88a330b74311830e8a0f27642038290854f1eec153803d0ddd091e1bf8247073d138e145823089b3084420844cf84760d14574875710f2223c61988a28997039c2a28a30899316cc00644c3875619ea10fc125043d130634285f10c360d1431b8366897b00c4640422181ae0882256c04b02b112965288938822f33a44978279022e2cca250c91d07ad095e1a28256892f109461c890e89270a1404142df867a0a340ff876e81970e2416f80ca82f70d8c526400b80160b643f8817a891b12cc33d447f923a020c49b842a88f72e440948c5088ef15d4597858a88e3274c09484ff15dd04c609884ea88c319943358a0284470d1411142a1854221a200bc01710d1076e0ed88688237046c434445f991621a2056c0ad10d1086e10d8868889f315c4344091812221a2226c8cd10d1109e2e188688847))) (q (ReplayFast.packedGroup 6 0x10041c1869918e204ec215847f069a02640c2894f05cd061620083830d3211a42358a810ada1ae2087c8550506099c08783df07f20fec09d84bf1082290c281818514fa04bc33c84ea830b290c24f85ef09ea1a4431b801f0106021437681850972139c2b889b111e62e2c41d88870f7a17fc2ec41859486160427384ab0ce213d41b680e11462149c112410f821e210209dc577029e16bc219409584aa0254654410f830a2152010c12b08a6043c42a802110c6084c09d83bb10820f7c200885d030b1d04558413b821e008442a821302f6218c4258453055e210433b8369070e0e0c1c28b91097a13dc0c28a510782312c15985cf006a04ec2158203039e28a209dc61102262174435887b10621be4604813a8043043c4258453055e04ac1098841004221ac01b83c1042e0e741c38385172204bc25e82ab0856159c10c8558842f210401b83bb030b0e1c5c88c4b1529053e10b8577086500de42a840110ba1a4452883df10d62c0441f877b0f1e00dc429836d079205740a78c491091053e2b3820b18f100de200885d06da1a44528808507be12fc1e4815d006e2124697820b033e053c04b8347194d00de1b680d9006e0882010c10f10aa212c22982af0256084c0c288530042100442e836d05971a14200885d07be2c0441f88370f1e223c1e386a3057e1472010c18510a6215442083c102260eec33c8b9104a60acc01a8021004a0aac26e84f106661a7c16588490b062182165c0d905950cce2c5859508650ae66468374830b0bb434f89d90966328c625885d0566186c43d882511a62c041e089b5077604bc0108447152a19dc04185cf09be061430486070665043e5ce837b10960abc10982b312160e7c15c8adb0042276408743058b72265c33d42cb83c2317c5f242af8256084c4258453121e1024157812f07810abe48782af059619dc33c8b91076a290c27584ef0afa260c28142cb881229f215cc01b16e504ae095845285572e443f7802d177104ae425821302550a1e1d7860e82570a1c21383e70256294462582b88457185447642138292212a108c16302be23b20acc04b042605620a4c001008e217a092c62909d9024e0248c7c81231a146374047808e08cc0488a43012604a469e891b024a248442e8d3f02b2054427884ff019200b44318911170e2e4400689b510aa21241ce80bb190e0f7c204801f06da14e404284710ae20e5c34885050ee21de43c388d30f9a0f2436784cd02be18f431f8b7c824b011c155804b14a20f02023c047060a122c2944047808e052414181251a7e04a4256839c8293125c159804b14a2049449c4047829213c40488a4309fe08441ef8a5108021094025885d056609fc1db8ce108ea19f442480c905961a4429c804710d608ac50088370bb5011e521849f0c6e011c479800d0ae2321a108c1251385011e0178027008e129c242848312ad04961088125056614a41d9842a859701ec431422b8a8a08aa092c90f03fe0844092815118760abc33b89b9172108460248b9081230a1c04882110566012402582b197221042108c0910422012c1588423082108461438995059608441c383850252161c0a842cb94a204a416540a189c232b4050815a8403084c10080828b4712dc006459f8d32167c35b459d82ee0f4a252ca690ddd122e1ad8d3e8903042c16840b7817202da237c3ab0b910ab616382c311d9080e2bb8305055a080c487842c888b1b943eb440787022f7a06ec23f01ba251a0bac38b094205d4041439d94a2294c64943658ab21aca193c905064e003219fc91d07a90c5e101857d0b3900ce04280328627157435942ef92b2236c55842c1921e10ca156ca51042e0c12151c16102c621fa148c3ab137e173a135c203042e020a12dc3ab04b20f9c4cd40af88ca21fc2d680ae813b0274041421f80fa087a114c51f0b0104e611d83450271079e06c851a82732ba456f8ab6823b0dec33d40b586fa1a6403187db11f5025604b82b280f31e843dc40618b8e00e62438052806304b464380c7038a160200ec453143a007408e8039012a01841198079006202d409c8863108221240f08af8827301e411986990ce62fc418981cf02f6079c0898a4702720e543b8888b10ba286442d41e790ba218c420836d09ea2dc20bdc81d10c502d6018801d023a01841198699016a217442d8a190efe21e44bc40b5803a047414a80610ce604a4034403180622152034c3bf077a101c0bd401d8062215404a8a1d00f2079c08e80390062018411986970d3219c4339866f10ba218c1b684f3052200744248539072e1de44d487cd179a13344208437132a08a462785c6803b218c14a82330d2e1a5434c86730d3e30a45f8825b005a02d42088069003902d634c86730626044405a8a46803b01f4105801d033e03b40be425b90ba0db412d8853068a2c0c135884085231a5433980c901c2039c42088490822081c614885084d71044103885084b715a45f880710581079e50e803110aa025408e803900c208cc34a86990d0619bc09c807910ba218c42d83f704b6212461486c104d603240708841040e079c0ce807102ba214c54488a284d717d4279801f072a1dc43bc888b11a61ec43e68ce904da2cb458b82670c620cfc50d83dc84b70fdc279897901ce14e43b887790b520794445878713521f3467483c9179a) (q (ReplayFast.packedGroup 6 0x254408e80bb0f45146615f830889b31a14168414389f21c9c0a143d987b20e0c26c410b821612dc33b847e81ef0e0407b847e82cb059448387028a130fdc42e44ed84762ef2270c0d911cd12be2dc82db0c1d034e25780d3098d137612f83af0b9d124659c842c84971fbc12584de890b27345c28c4485db1a54248418187ee060212ec48510b9092e12585a304ba0e7a125c67904960e7a027c04f10a500ae01588528127024c4294095812a214a010c2ed0041130e6548852816b0bb405a44bd8cda214a25bc4ed10a5016e176805a895b146442942df85be214a24ec73510a5002e005885286bf0d7c42944978ad6214a20ec41d10a5103e20788528437086c42944919962214a1abc35710a50d3e1a78852867b0cf4429439d873a214a245cad110a5072e0e5885283a7074c4294087810e214a242cc8f10a5120e31288528903342c429447f93c6214a238cd0910a511465468852887f0bb43ed442788a2214a0bcc2ed02f1108e5d788528823263442944099036214a1fcc81f10a50fce3b7885287d7203442943d99042214a1e2ca4110a50f065398852877b259442943bb9266214a033c06710a50b5e16b885286030c0442942ff85fe214a169c2d310a50c0e181885285fb0bf4429435986b2214a16ec2dd10a50b6e16d8852876f0bb431743b58c46214a036c06d10a50b6616c885286bb0d74429426585da099203ac2ed00e90b9e17682e685d30bb417443b39132214a187c30f10a50c2e1858852861b0c34429407180e2214a035c06b10a50c26184885286230c4442943af8c52214a129c25310a5092e125885284bb0974429426184c2214a1b0c36110a500ce1ef803312390eb627f8596873b16e453f438f81aa1d82152c2a510a50e1604081ff1a6d0b5627e8156851b0b544294217842e0a320dac1b703690c1e183885286ef1a345b141b386d606cc11b839083670dac1c88883047e06ca027c04f004a2e3427641d78c2218a41bb86528277223c09d40118022075c07541b383ae06ca1bbc34510a507c624f83d9026a23b43a1858f0a5a07c21b4ca5108590d36308861b0b9e097e12f8852868f228442941f787b21d0c0fb4341880a1672015c2610b9e00ac654433399ca2172197c32712f202a429582e4865715342ae846c864f0dac11642e590fa20ac3b8878711160dac34283f7124a21ec497853b0e6d0b4630d8b80849b093442942cd98820c9a165c7a307450ae65bc8978855f0fac00642ab954e2f22153c77b163d0a9600e8902850714ec5ae427f86e60fdc4b54273960e214a09ec1e101b60c545c2813c84d714dc35042558cfe0ffc5a18c1d1815076e31b85f104e21a0430d83450982194c1fe83ff100e204c445875f19fe0a9a0e2c3df08590706198832f078904e6259813880f301e421f418d89f622d20c2c50d0a1216220b6c573179d04e627d827281fb0fcc19540f5804e0442010c863004200744608cfb0ace21545738109090212d44c288cb1756229a04dc4f91081008642f81850042026c00e88c0813734e42b380f501fa0b44675848903822f1c0b8800d02da0d0425a86ad10a604e40d1807500fe026c0dc8413085504e62b3848901ea03f40e08bc705a212d42e285c1038a1ab41058429009a0af40c6844b109604e4420418d831a231c27741c18ace122416640fd89661fe207ac567026d008607a8107001a061442980210b4a2172010c10701fa03241c78255003a16cc24f88c10c220704425802110b60fdc177828103b5070611d834503820e620edc69107ce11340ed8631100e194212ac5ed0bea17bc425828104922eca114c03710b5089634881da830b061442f4219894619620c2c17f0aee083c0c2859f0ce21a5434b846d0ace1aec4f487f90922166407a829f033d082634d83890411085e24583788427100c1eb420586e60fdc34883c9161e0c62101c4b309f6136a0e2c1c5045107ae2d983890cf5004600880190549075e1bb83ac839f0ddc54d41c98d8a1b1c1ff85788377007426141b9870a2daa0c6c4df05a216f465041858aee168209dcd1b181e26745fa87b8825723ec42e412583d62822087c1c90b01027634386331231026642588d9121a1d3c00d83a2806f212c010825913960086425821302560abc2298021021e218c13f828304ce210409d886b013a00dc21589b50426212c010845302560abc0878863013219dc092409984a60e7404c8ca8813b099c141827f021e04ec43583b910c62104101803718e2043c431827f030a027433a84b7096a00346258ae711ad06161c1869907ae10ac1a681b917421fac00389b4813b215408788630c6e007c13f828310ba0b94348801d08560614308809d0bda16ec521867b093e325464b4185803a1ae42398c9a813b00740eb867b077a16fc0dd809d057904ee34f813b080210ac216858304d504ee42a801f108221741b6813b109203640c686850d460dd45f28bf51a36303c30888530f3e1f54342863710c617bc0c287fd0fee1e3c41c820d0939061652185d90b4e13b4006812d09f6237a09dc6851856290c09d88250d460dd4308885304aa1e9a09dc5ef0d3e218c4698205160215c42198c670b0613ec273410f90aa0a0c420810f10d604ec135842b07be100442e836d05720b2c429413b90d6308442a410f897e09fc141810f10ba) (ReplayFast.packedGroup 6 0x2a7c07b847f001a042c66d854b021904260f0853f0212032424241098266010c084813301362a7c1d580f7001a127c223834d104d04261a2861b0bea169404d849f04660cec23e85b9074101e608483ad10b619fc342824b0bea04cc25f861b068a0bec42e83f706ce18d42d28043093e026c11e833b08fa14ac29d807885f7092c1a281090bea0df41d082330b49092e0848a9f01ee11fc00682fb19b6092c22c439f82660eac42a884b07ce260c12c88cb073e15e45d94147875613ec0a3848c84eb149c13a45d18b060b7a090c04709fa04a4090844f0c551016666881284a7247420282528a470f3c2d484598a4a11b21e6c2e506a50c3622583cd0a461162146c1fb04160fcc48e8083051a174418645eb83f60fca1cac52509bd00f63a58703007a0d44503437186e203541ca428986f629446498289172d0d1e1a386fe8b6f085442583f906ba0f1420185bf040115362a683f2879f068c0ce807100da05bc0b9846d05db002c006425380ce15f42db83cf04a5015e2bb82ed0656015a0e8c1dd0166074447645e983ba2cd447645e790ba21ec09c882480171a6c005421986a208622f1c9730556178a2f2c35d078a144c2f145bd8b7a21aa2f1c1a3033a01b40b7800c8b7b15dc2ac80568a2732ac2de43c585560f1434e869b00e211b2273c513021f043c27345e194f620da2efc083051a0f4a2eeca3b106609b213ccce9165609e20caccd5032a08222edcd3d10b9138e5c98642855f041c6558b91055e138c00645d9824600322ebc2c504fd175631e871088871e7c5a1424b8212158c221824a8ba3064c1e945bd820e00320bac36107e60d640b581750b7a06622e5c35d086916965548840876307ec2d241c782260ec20dec1c7037a05421d8c2670761170e0068569871615a22dfc0f9158916f6036800c8b770c44184806700da0f8c69045b9886e149c3f745b78afa2c740d145af9096079c42a45798502006a2b7c49d10810dbe2a2836e8a9b05ac2b740dd81ba2d62155c38905550ef60b9857d033e247418083d281c313d4070801f100e202446987c70cc205b457184cd01be08e42bc41d58e4a2f32045c08b036a0752163c54d042a0b1a043c087032e0ef22d6c21514a2100404b81990346153c2c58a748b53158c03881a286d312840b5808284e709cc0fd820b07e60da22d2c20b0105168603680f90345167e00f81ed041a2ffa2cec16f0339166626b8c8284230fdc1084341852a00da173c00907190206235808105ce0d02191c46b02e605e425083db04160b9c191819c886b081c21a457d80ce067a2b7c19f05fa0f4a0dbc58d063d02764158bf50d0a18dc4d88585036e08d404e456d8a4a1c7a155c2d9001605cc1ed415582aa160213ac0d903c21212087c10f09d509be24f84f30a6e09c460386370d0a1b0430c861311e604d466e82ab04e9090e27b804316da272204ec5f10486027432b826f094623b22b4c16f010d017627c805c82ff05fc2b6456782fe15ba039c17f00e506660cc8848833f067c424419b833621220d0c1a1109106760ce88488ac31584424455f8abe21222a7c54f109107ee0fd884880cf019c424406d80da2122032c065109103e607c8848820f041c4244105820a2122105c20b1091081e10388488acb159c42440ed81da2122079c0f3109101c603888488ac71594424455d8ad221220b9c1731091065e0cb884882d705ac424416982d221220c9c193109105c60b8884882df05bc42441398cfe04e20e4c67f03910ab61c382ac871f039c1c7431b87fa0c6a04ec61301390486003812080570ebc015413d89ea04f204ac35d012901a6023806886cb00741b2451d849a1472274c68111790c5627a8314835f0ffc0d742878d360a1a169c24d05a5002e1c4800a81bf13dc06f44738d2a11ca17dc5b105f507c62a681f0863b0c7443a44738c4211ca090c0f1024106ce00f81b2897b21e42ae412f825e15f4274429d8ac612f20f8c5770539039629c84f303ce039c1a2823b003e0db451d87710ef21ddc3c388d316621f9c3b587c101ca07b43798b3f057618540f8435391a61e1c1b6801f06a6226a13ccc3104f10a1e16e8286804303640708021109105960f681650791165e0c3885489b712d4280854b09b516566628848893b0d1c488849d1295068e0d188488aab310450243b591961e8c1da450b99d2205c5a544d594de23ea1dac74900190bee1da84b6855b04b425985210a16031c26a849a80bf0bec17a805f0559154e2aa884883e70e0c0f945258aa621221b2cae706c902362bd808d0a49162644d81810ee1161e2ab898688cb032406c83ad8ab6080a167c3c707920b3c0b18464858f15ec1d642c5858a0b1c43f4201840213fc69b4211878e0f2416182108af310e443f435b86b610aa1afc23b09b10c1e33b802314a9094e1af8253060d0426084884882430484657446588ca1d920d4c01f036a06a42c7432986520ad2077c771104a03ba2b5c23b03b102f642485a3017906ce412883111161dec0d9414b803a052a2adc55b1091157644780ee85a70a241698748822b0d1430d81148a63127c19d413b90f204ea15dc34504760aea107c20f109114a62bb83648a3b2d5416c838903d20cfc1b0830885c30dfc5b540fb8dda1f72077c2e101de03ec5fa85310f7104761d5801d1396)))) (q (q (ReplayFast.packedGroup 6 0x149c46989a90dea20ac0a085130405026e33d83a5045217d4081840103d210242ab84df18f6144c1e1813b04ce29e2026c84100220e941148043075612dc5c8886b00f2114c00a85f5003e00c442e804d01b204ec44d87250eae20dc43e882b028101361d585cf086e12dc2ad8203019232ac44d804d07c21de200ac3a5045217d400f83ab002a1844086810310ba21ec4128831105a234c3bd87c116562cb44bc80cd066e129200ac3a5045217d43428453075612dc5c884f90086127c04d8233049a168c33d80150a2602bc26f84b1086e217422e89f912f102be29385170ac60ae4236869b10b9026e24f83a5045217d400f83ab0b9e10dc22e87a90f661eac3bd888f050600c442e836d12f2226c5fa8c11047e08dc05740318756173c25b8b910211006e1c384b3003600c2046c447020e28b2026c3ab001a0b4c1458182803700342928cab055a28b2009c3af096e013426e40118006007422980110ab214a40468ae68023000c00e83ab0022004c421848c802700741d584b3091a0b84465801b088e32744c28ae68023000c420800110b6026c00e80110756215401080a107ce004c1198c4b07321dc4246822507162172050c8551082007425f884b0b5e17d411d83451a5e287c2d240138002008427c849f003a0eac14a83e7015a0a844c1843715ce154425a83ab091a200442e83f70d22089420d87710f52112c1cc8455002608e401f80a104fe0814161883f0f0a045a050c67f0f161e243c08837169e09e2046c4b509f6023204dc011019e028412f809a81430eac1d784b7019e00442e7804d0137215422988410b7a212c0a580430a4e15940f080d9028501361d7801d01ee1ae400684d70775004634f800388a621ac026885b00220854280807906d6007c1d580030c360d7c26c8975109608cc412883107ce0a84445877b0b9a220c22080c9076e20a4303844c800714041b580a1000608cc12681d90a4e055a001c36b0d0a037442586c10006032403d8883043a1dc443e8787105625d45fa8d1b0c22147442e83f7059d000e28083ab09b6043404d84b70b9e2f1c0758527015221740058003021103ae1d58157175a25cc16d823107de12ba06ec3ab07ce0d7404d82b509b60a0403d401190b6013403c836b002208cc19384d9065e1634103824d04c221742e185228023160c03c836b02660eac25f80110c360d7c26c8975109608e4120883107ce260c150877b0b9a220c22080c9076e11ac303845f001a029c0758567063d0046008853f01520b7c42e40118b960042027c1750611004642585f5093e0dac3428133003e12fc027897513fe2094418888b0ef61d7c1c88883046e0a5c008404f8b1a081c06e884b0b52127c1d584bf0c2212dc2e78437027213c42b68c6708da043c512804f189e02a40068b9310b904e62fa836b0266007c25f81f9104a20c4415888b0ef61d7c3d683911106117411b8299002103761d5846f03a6026c30885230a0a25d442e882507ee0f3204dc5cd03a62f1a03ec785038d01de51281d8809f03c427e812314b215b40a9858100fa013a026c04d10d5018e11d8bb6809b013403c80630466216c1b584d880c7013403c885b1082018c0d3887d105631da031c079009a216c1b588410d0a007c1d584bf0c360d7c1688975109608e41208825106220bc1f3898305421dec3f385cd019a11041db85fb0c0e2a1422f88a9001a01dc09c885d02de0e2c03140778136127c0c28076815705cc0cf404d90d601e4342885b10820dac026823319be212c05581a7045a04ec0ec887d0eae20dc2a3853310562fd44ba879f15d21f5432581c88157093413085a30a2603742e280aa81bb0934289823310b601e41d68583065e086c42e40ab89be1494086404d80f2216c42083ab009a069c3b8887d10562f9453289750272149c308885d096e1474006838b028d013642d8079009a05a442585f5015618440868505096a14940b880dd086e137c06481c110ba0b9444d41c18d3a07aa0b8c10d0a4a184410783bd0bcd0376420804306d6007c2c1809b093e117423e87a90f660cd41a8888b0ef6071406e40ab82d2212c2fa807910820eac2e7851d086e217405581390ee2119444d416980120f9c1ae81d303e5013642d85130382013408685c1096a0e52026c04d109617d42898079075612dc2e7800d086e05a4055c84100860dac00f85830136127c10d845d10ba1ea43d983f7065e1e1c469877b0156220a026c3ab07ce260c026800c82d3156c107819d034605c40b48067178e0fcc04182d70611086e146833c83830eac0e9846f0b9a2f1c223800d0a4a05c4655819d0342083c0fd820b0606160c04181c1085907ce1f3845f183e086a026ccab083a0f9c0e98bc706ba0eac4c1852502e206740fd820b009a020c14282b680f3114c03c885506f610441d584b303e6093c1458231060a0a2447d807f05d107ce00d895083070e7432183dc82832cac532887b181e151c30985e90f3e060c01e8af10281040e25a81f280f3215403c88410206091e48282ca847b040c1d583e7130606fc123800c82130eac25b851d03d2168c33d40a1842a14042c6855b033a22b42f1829f0142166a03cc86b073e215403c8109047a310400d423d847a0d141258ae904660e84465844709f62852125c757111e1aac2938202847b) (q (ReplayFast.packedGroup 6 0x212c11d83450bea003c29c80e714ba19840f28a310eae1f8441b8663055211dc01d400f88a6020442585f5068a215411d849f0006218c00e8207004e23e435c8d3b0aba129c01a85bf010e003c00e86b90aa600e410385f5093e00940d2802900460664053816b0cf20f442c084730c620fa41f6865709de020c403881302260214445877b081a0dc412a4025801e007435c85530072081c2fa849f000601bc012819902d616040528371014e19e41e884730c620fa41f6865709de020c4038113010a222c12a840c814f081c0dd815b09ca0542052c4f30cfe1dc43bc888b11a61ec43e687e70352040a043c44904ca069201ac01d05c60e241048cd508e60cfc21281970c62029432b80350809009e3138ae70aa6009a01cc01d00721ae2040c01d00060eac1f38217010e1ae4573817918962a945ed83210102243a043c6b100710146015800310aa0374229885b10c621040a68051109608ec21e405187ce014469d86210071014600e80030d722b9c0bc801702e6312c40080ad005e01bc0d04027803a122435c846d0c2205cc055819d00a2009c0648801128e0f6c3bb82bf0ed60bda015c00310aa0374229885b10c60ebc067814b1096149c27985f5093e00e4015885d010e03f4119824d04c2043c00685710aea029c25d812309de112c05c80e70a16198401d87ab08b502e61268261001a12ec0dd80b9029634ec10380c2821f30f44788318810f1a441b586c110c613cc420817b008610f42428aab047e08dc092402b80060374067884b08a6218c01589df10820ebc07e824d04c20484006403980060eac01c84188057000c06e80cf1096114c0a583af003a0eac69d855d05560a34143805307d2021c2df81750056170a043c14b0aa634ec42a885b10c62104281843d021e08cc33c808681bb037422940ff8006218c29b85ed0a61037607f80dd10d6216c42581390d0a000c4318537022a186c46e41398006218c1d5849d0ade140c09c89df0d2504e624f85f5008613d43428537027209ac1a6843708ba2c943d484ab030104e629b8825105620bc44587c90fce24bc67480df127a2aba098c479090103fe06e884b10b621541b5800310c621ac29b80eb0ad6216c435800310c614dc05485d110b903ae42a886b0006218c610884081bb000c431886b0a6e0eac14a83e701ba107c12c80eb0312173442e80ff0c2210dc34588410d5213d406d882b0f923342093c19d0346057402889ba81bb21ac342885507ce000c431853710b60eac0f18c2114ca21044128207044a037442e412189760e2c0dd4117875e007435c83ab09ba121c2cc8b7482130f9c4f2890d11ee0e04149800c8187108c25d81230185040e00e86b90aba166408140c3837613bc06183e90332041e17f8472820717ec00e86b90a4e000c1d5843700de13140cc84ab0cc605ac0dd83d10c1e18c41f686c70d8a020c1fe8929010a1c2a07ec01d0d6a1ae400183ab0b9e01bc24384490b32130c012842901fa0fca07fc00304b606fc14282811a7e003407f83210092243c07ec12702a103ae12c82a081bb160c1bc40158006337c1ae8015081d034634e84b9053607fc093857f02ee073205fc173077a010610581fb123a177a00bc32302e6084a004c0030756173c235846700de1124188830f00120d64175401580de0c42008c00705cd001627580bf0261000e0018005003a0342002c0110006005400284530aee0b1c1b24015859a0042002c85b0082005c42580050006215400884fd0966005442e81810ee2293a00bc00308a62b9c15080171895010642a80030aa211ac229885b000a004427e8015063e010442e80c910961a441fb8d0d0a6a1dc2068c011075613f4259848d03de2e4204bc0c3017e066c0a8809700e903362b281b680830f9c008823d003a0eac2468017071a09240204017802203c427e80168083117c1408328802f29641c28154802b004427e84b303de005a002c00307560ebc25b8005172200540dd40198aca052a002c45300060ebc067801d002212fc0a5852900621544066885b1096326c1b585f5093e17ec06e885d0d221b0463384fd021e060422587710f520dac1d5827d133a0e4c1198019046e03442e78005158e10dc3a8827f08ae1e2c3c0804081bb000c1d783ab096e14742d180178756005a066c3ab00262152057cb910a91010600f89af008209ec07e400388a6000c09080108137160c5f2827280f317d45544015896a168c213828b049a0e74236401180220e9400a884104520004229811d10aa0134010851a809b1a7c1d7814b0b7a09d4018c01d0aca1ae200ac01100f221ac4208015074a08a430d84ce802b00441d282290bea01e4420886b07560054308810d096a040c29e885d10f62094418882d0f0e234c3bd87c112f2086411f82370b3d0056435807908a600444208015074a08a42fa8685003e12fc1d584b71722010c02684f118ce1194246803104660934006809b093621742b8889b0fa21dc43bb88d30dea345c362403188a60e9411485f5003e0eac2e7803110ba0db444d81910ee21ddc43e85270f0e234c37a882b12e62cac106887b17ea00f430c879f0a0a303c5e3860d055d01364208011074a08a402183ab096e2e44435807908a600542fa801f009a08cc12685a3001a026c42e897905721dc43bc877710fa) (ReplayFast.packedGroup 6 0x26a43e683c70792090c09f83a7016201b42a284cb01be330c164897680db1cbc0fa403d9082000c43184f710aa21ac326886b0006218c42084f710aa000401b817b00ba007c1d2801510ba0db458f87710ef21ddc43e878711a626a43e686f51056090c1d38b7b03da21ec2a086130bea1e7c01e4015841e00241e0810d08da157c038819f0a9a00541e7405d88a621ac42a80eb00020f6442e868b06da000c43184f30a6e007c532882510561e1c46987c903da2cb4571805d07be294436385d312d60214301816501ce2dfa02ec0eb00020f6442e886b10aa007c00188630a6e299441288d3165a0db43c381ed105e1f9c41687c110561f24094809f09e600dc2c185f5093e09cc219852d01ce2cfc19a86f30c262dfa028c0031842218a01dc149000604a427f844f18a2021a01cc3af01f900d60a5855d0aa60ebc01c82a50006001c1c3846d089206ec0d280c1018a02ec1df8a4703320fbc083402d860e054200ac311005a05bc0884009870610042ca40018002114c004800b8aee00740f88ae70d69002642d867f0006218c435800b002a212c00484d5093a21741b983f7006a15142fa861b068a0dd417c8b8913fa20940af81630c76234c0ef40359212091a004c0151096002c001886310d6216c1d588410076002402e825f021a00d42e78545086e014202ec86b10ba0fdc1b9861b0126250c28782f8806b002c2298001041e005442580090bea000c431884109ee010c01d885d10d61a1442d83ab04be043414885cf061e10dc15f822f006a157c2cc846d0332182c0ae830d07b900d6107834700d9002601d80151096216c420800b0006218c435845300021414049805d0012184401a405d90b6000c43180151096210401d8505012613dc021885d0016114c000820f0a9e002404b806d01922aac08980010a9e01b437f837f020a01741d5857b09721484277819f07e20c041da406d88fe068c03688ca812f097c0018144812717d4435885d07ee0dcc342861b068a0dd45bb82f91712209424c84a3035e18d44698b288013097c004403b90820054425800b10d61a14001886310b600041d584f70076151406d8051086e0d3401a86a112ce047a028c5f501b613dc02184cd0f8a1f3c3e580b30df21ebc12181dd164100ee00a884b1082114c005886b0d0a000410788fb02620d1430d82330f462ba402888a50ead00d62fa84f701b61514342867f0d42094461f882508721c944048837016600d40e8402782e610fc47d40158212002e43586850006218c42d885506d60054425800b10ba0fdc1af80ef148a02a4445878706a614bc049400b804e215442d884b06d61a14229800310c600041af8a45021a083c04b80a50abe11b416e869b001616fc0ba803b061102961e7802b0b7e0b641268308812f0004229885510b6212c001886306d61a14522820f004e0d7c086884102f613dc04b85270691025e19e802b0856247403383eb0af9009e42a885b10960dac342800310c61414013885d07ee0d7c0778a450152222c3c3835301271504497887d0e6e2a2a013c85510b6212c1b5868508a6000c43180010d3a0d7c5228023041e153c0558173033a019c1a784a0802b2154435845310b6000c43183e70126005442e80a7004e249c44e80ac804f0fdc14a836b0d0a19fc013861b06ea250c17c88251062143c0d8888b0f0e234c3bd827f01ae0ddc1c7839704821b7c05881cf082e1c343a9831c802b21543428453012e005430d86a310621dec05280ad87ce216c1b5800310c600041d580e7072e08cc27f80ad070a0a4c55240ad87ce243c15e840b0096124a052c00108a608541f38025014a03b42df8c4b0502138c22f40a5842a00941004015821a005204bc85b10aa000c4318841012e186c351889d16ad025e0868496812721ac1f386850006114c1d5846708d60294049885d014e025c0138452814f216c42a800310c60eac4208b57044a1dc2052c85510b6000c431800103c6153a049c46b08ce0f9c001886b0756024c04bc3b700a5024e42a885b0006218c00a81e3017d022600e8627062502062bb801d0ac21ada02ec38101e611fa028c0f30b3900ee2b48422806b1a1423186130c6a0ddc10c81c907fe03ea015c361123a1532013c3e700060eac1ae8cdf01262a92012c40306b5008e2a780be802314540bf400f993234ea000c0dd003a216c0018863075600041668109022e210442584f5068a140c24f85f50086277c007885d080e1e8c008861115ce196425c8181100d004600e86b90b9e157421b859908ba02240c087a8801f114c08b800f15ce05cc05a400f9a5a15741be801d0756101c08d892b011213442e7400190b619fc000800310c621541b5802b001e21741fb8691004604cc008884b134217d43b880e511161e1c469871d125d0046007885d10b6000c43184f310aa0dac06e83ab07ce009429c80e7021e15d401a8ae7004e00445528233072e17743bc863b0c6a1f343f38b3f16fd00d61f382a1083208cc21b83e5072d0096229802307ce003c01580dd040e00e43138ae70aa60094013c4b9037500961f38003075600445528249189616fc04b4023801e217442a885b0cfe000c43183ab108205ec5ab87710ef2222c4d487b1044a01741f3884a801f000c43184f30056216c42a836b01ba114c33f80510102))) (q (q (ReplayFast.packedGroup 6 0x2e4400d812d190e000c28f80c680430d0400cc863000200b401088550032290c2f7885b1096088c633814b09fa139a00cc0010c6e218c42d85ef093e00641b58c67019a00cc42e83f70d2200ac177883f1076187430a878f0f8208441a58656806700cc078807b189600f40ca8c9a807b13f400e86b9091201445ec83630096170449f4033800213f452184e7063d0066000801d075e006414e835d19be130c64e830900e60f8c04a4031800219f431b816d093e2fbc32b85b50c3a18541a5844317ad0086016802110aa2104431884b006213b4026403190c61a7c0508018804300b401088551082218c42d81e118ce00c400085ef093e18dc1b581e101b213e433e8883035a28843b887790eee046401f88d30fce1f040b6887112b216d4115403182960d7466f85271936273424181cb0fbe2174269818080430004016801d0d3e1054420885510c6216c69785ef093e0064018836b011a00843088ae712b2201c409888b11a61dec015839910ba09044008173006500b60008041007a04cc016886b10aa216c021884a805b00f4020820710d62154431885b1096163402a802d18ce217427e85230ada07bc2b482ec80ab0dac11d8076807b010402a886b108200f442a40558002160c435884110aa216c425868507ea00d4530885d038a17ac19e404190c6000402086370b0621ac3428be5093e17bc412804f11a60d74248405189fa0b545ec85b301962f1c0688082808301042c185cb040e163421a842f121e0d8c0de81c3009206740cc856300e9010642a80510002160c31b886b10b61a1424f85ef0082013e30d8b82808300041b585ef093e1a1431b804110ba02a41fb802b1706013c29d883f0f0a1e3c39b840c8083337c1ae8041078a10c4289891d0a46019c256404199be0ec40208193091501464358841007b036401e404f800219f42e989411821011600085070db1001e000818907ea21741be8131000e2b9c6968d3b199e0ee423982e30dfe0cca009c3af002603dc08584c88013000401b85f110aa2b9c0eb800910260a9c42e403380660f5a021c27103662f9201ecbe510621dec0c3401180221a7405b403b80021a14107885b005a298442e83df0076157c2a7846d021a102434d820905ba108c2df804e8077029405f810c806b076c000402d87ea0002015cc6d0001005620080148053215442d800104e20dac2f8820f0d0a29841fa83df10ba10ac19a83f3005629740b5855f0a9e08cc1e9846d05fa12b2013c833113500460b980ab01ea0672003c37d08d61a7401340038b6211b2000c001000e0474229800700020dec2aa886b0d0a00a442e800700020dec20880110006218c2a280371082036c27b861b068a17d44ba8c6504a230fc2308b77123207f4412865d087220dc2518bf30f0e0832014c00711f6098c0038001080224ec04784208023272c4a880f30f45001e2298011005a001c0008037052a000c01485af1082218c42a80e7068a08ec00e85771a7a21741b68a3b0ee21ddc3c3876b006a1acc3088ae7051e0d0c282805904420fec02f4035800200dc008802d000e00a414a85af108215dc044821500760caa014c08108a5001e2298855000200dc008823b0006218c1a280351a7a21741b6800701ce14e451d87710ef21ddc27987870f9a1dac2888a0d01a6131c26682bb0cce10ec16282f505e60f2c30a805502be0a8c5bf8269044d001e0008035012e00b442a80030022000401b823b068a00d469e885d040e003c34885f5093e00e42ae85531a761ac414a800714a204a42278151008a021a003c207000234f40088037052a000c1d580af0856001c02d817d033201bc01485ce80730db400e86b90c22196440388130f0e1dec3b68c35024d00d60018863108213d442a8001006e05ec008802d068a08ec00e806300f21d5c30887450cc1003e0078136802300b4008805708a50046229802d075e0004001814b007a0f6401a803917220ac40dd807f06c20044234806b076500e61d7826101f900d60008035084600e201ec001006e000c431884113be000c420885502f600b40a58d3b0006218c27a8527000200dc01a85f5093e010c21181a5086e2fb2016c45310d6215401e8001006e08ec001886300a200b407385450c3633242ed402d90aa21ac01e8001006e08ec00f800310c600b41ef840114a22174042868506da186c2fa834512ea2ddc1b387d11226209424c863b01d21e1c469820d0de100b60168855007a027c028c001006e08ec001886315f62102016c453000200dc42a886b007a000c431853709e608ec00f805110821a14532802d0122209441783df0802294407380d50f0e234c3f385d310ba021423b836d02c900b600080af0006218c2798537006e08ec04880c901ce081c000803701fe04a401689c2807b114c02e886b10aa007c0018001006e218c01e83d910ba0db4345806d01ce151404f83df14a20214532882510621e1c469877b03da08341e48a3b0dde0584534409f800208540578093825213fc628406d800209cc0368a5100ce024c04bc0f90b7e2e441458994812708542d681a30b16056a036c00104e6085401b8295015e10ac2d083f30b16087a01ec001006e2104021800310c613dc42a817b082a017443583a50d0a00f41ef840114a22174042836d163e28843b887790f0e) (ReplayFast.packedGroup 6 0xc425841f10ba0964015883b0f822fbc308890d13ca0e8c33b83810b9e00bc00640058002000c0028009093a135442d85090981002642d8001000a17c431b8003001208cc12f861b068a194c409875f07362102004c001000a000c00483f504b90026000800309820fdc0954005800a000c425841f10ba216c0158837111e249c04c8862800b0624001c003001200140008a43186e000402383a90002085452184ff025211ec0498be700d22a92002c0010006002442a885b0bde00441118003082a002410a885b10aa0014008800f10d615dc044884b042e13fc00a84a90aee085c0448215058e11b418b82c108260cc41968472802b0d8c533814e801f000442a85ef0c6e04cc3428c770c36013c4128b890946126446983390b0a0ffc0fb800f03c6218a007c0010d0a31dc41288d30b0a2d0c1ff801f0c6e1b14418873f10560dac280800f0a4e155c2a5846d0bf62ca4286850f0e8e062c2d580e3185900460008637000a216c099801f00ae21ac342801104e204ec530883707fe1b140d980168023015c435868506d6007c425801510c61514532882509fe234c008802b10b90056000884b19be0d7402b886b0d0a18dc280801110ba0fdc136883f106e1e143c7888f04fe2fd44ba8bfd1a360afc308810102ae0c2c10e8427059e01cc13b80a302b100460008cdf06ba08541fc83df123a16140258159107e01f4159400580020854040886b0d0a18dc2f7800518ee186c4128b8911a60cd4524400580020204435868510b6085401d884b06ba337c1fc85b707be21742c2883f106e1e3c447827f000a25d2004c855000621040088037001221ac02b81e70101002600088551082004401b800300320024431817b06de13dc00a885d1136064425e81fd10fa15043ab8809106e0272004c0010c6e1a1401b801f1486002409d88370d8a15c40c640199a220002004c4fb0966002409783f28023000c008800b801621aa008c85b1082215400180111096006400d803500510066420846502f5004642a885b1082000c00c801110b6210442a8003003600940bd801d0042217410d80230219009600085ef0ab613ec007835d0011004642d884110aa000c00880198036083a008c0010006216c4208855003600640bd801d10ba00841ae8cdf0022094c2dd854f0219008663b88310ef6165a008c0010006290c008855f0a9e164c2c5846d064a1a6c16e83d4803b009c015401199be0d741e283cf002204342388311001a01c420440198036119427d84b30032162442e401b80021a140d3877110fa222c469882b136206d400b4019800217bc2ad800f0bc9005e6078bf51a361112007c0010c6e1a1430d804f12ea1254412859b11a62c62004c001148613ec259855b0b0e2fac05e845108da15ec0c640058c221462001c001082a000c25f801b10aa17bc24f80050012005c02380371a7a0ea411d834510ba1a44072800f040e00e43588d3b0b62018200bc00109e6002400e87c70f1221e439c849f0bde18dc33e885b06d6006400b80e70a720e5c06984cd098e283458b8241047210e433388f30bae1b8443f85750e6618542ea816705e2063a00ec0010bde1f84404883700410066000834504e2195c5538256802f0004099849f0bde18dc20a80170a4e006441e883b0fce1f042c88c3d0cae16d42ba834b14d5006600080170aba129c69d85271096081c2f7801d005600c442e8811004a1f9c1dc8c3d08e615c417185bf00320d8c52680650bb211d200cc207123a0da404183d10a85005e000884b040e18dc00e86b90c222b9c5f784b9100e234c015885d02e60344407890f0ae2227c21540098002127c31b84f3097e19f452183af0296149c004804706ae04a41d4885d00c21a4433a875b11e5002600084bf005a039c0a583af093e17bc31b84f310b6002414a83a900c2169c27487fd0fea1fec3f9877b0f0a1cfc3e387e7100e2c5c5fc83f501150026000814b075e212c1ae8cdf09860c2424783e3012a0acc0248072800b000431b800309e6215400d801d097e21040bd8019029a001401b800900c608ec35c89d10ead0016000800310aa210400d84bf02f600640a685ef0c6e13cc42d80050a4e34ec2fd80e10bc200c2002c00110b6006c0018855108212fc0bd8019029a140c00e8a430d7218445738bef0972201c0c0885d000a005a00cc001093e17bc31b84bf082a052c293802d03c2277c09e83150e02050c3ef803f1116234c11480010cfa046400c402d8002052c1d78d3b0aba16c402983a906ba337c0e5806f09850086000867d0c6e05b424f8bef0cae16d430e861506962f5c47681350356163a00dc001000619f443588550d0a14dc27986370bde127c6038583009e23cc30c86130aea15cc00d8021013600dc416823518e90086000867d10b60dac010826f10950086000868506ba172c0e28c1317c9006e00184f310d614dc42a8a2f1081006618d83548007218c0008019148630dc001801d00320e94420885504520a540268c670b5e06e42b2801a8007218c0008019148630dc0008021075217bc00c83a510aa21ac420822918ce00cc00086370d0a127c02780030c222e0a001c001148600b400d85630a4a000c273401b8a26006a001c00309a6171a019c4e103a900b62d9824d0b91006e00084b314860234516800d0882)) (q (ReplayFast.packedGroup 1 0xa54001824f04c601143d1400180020b34001400190b60014004800b10d6000400182710c6e210400389df10c6004c1a2824517910026002800b0002) (ReplayFast.packedGroup 0 0x22980010006272c00083a50452))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h36 h43 h50 h56 h58 h60 h63 h64 h92 h94 h100 h107 h114 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,Z791,Z1580,(R u37 Z2710 37)⟩,⟨(R u71 Z330 71),Z947,(R u101 Z1932 101),(R u57 Z3014 57)⟩,⟨Z481,Z1112,Z2262,Z3382⟩,⟨Z653,(R u121 Z1271 121),(R (R Z2432 u103 103) u127 127),Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z817 1),(R (R Z1631 u28 28) u64 64),(R u114 Z2784 114)⟩,⟨(R u71 Z367 71),(R Z992 u28 28),(R u36 Z2029 36),(R (R Z3179 u58 58) u64 64)⟩,⟨Z522,(R u7 Z1148 7),(R u101 Z2320 101),Z3430⟩,⟨(R Z703 u94 94),(R (R Z1339 u94 94) u122 122),Z2485,Z3635⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z3957 u60 60) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,Z881,(R u114 Z1755 114),Z2845⟩,⟨(R u65 Z428 65),Z1024,Z2124,(R u63 Z3229 63)⟩,⟨(R Z571 u28 28),Z1193,Z2346,Z3469⟩,⟨(R u71 Z742 71),(R (R Z1392 u92 92) u123 123),(R u114 Z2579 114),Z3674⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4133,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u114 Z909 114),(R u37 Z1876 37),(R u57 Z2923 57)⟩,⟨Z456,Z1064,(R Z2169 u122 122),Z3322⟩,⟨Z605,Z1222,Z2371,Z3519⟩,⟨Z771,Z1554,Z2630,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1585,(R u101 Z2736 101)⟩,⟨(R u7 Z336 7),Z954,(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨Z485,(R Z1124 u94 94),(R u37 Z2281 37),Z3388⟩,⟨Z674,(R u121 Z1279 121),(R Z2456 u64 64),Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1652,(R u114 Z2797 114)⟩,⟨(R u1 Z389 1),(R Z996 u28 28),(R (R (R Z2060 u100 100) u103 103) u120 120),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u107 Z529 107),(R u71 Z1165 71),Z2330,Z3436⟩,⟨(R u7 Z710 7),(R Z1363 u28 28),(R u57 Z2499 57),Z3652⟩⟩,⟨⟨⟨Z181,(R (R Z3977 u60 60) u124 124),Z181,Z181⟩,(R u114 Z894 114),(R (R Z1760 u97 97) u100 100),(R u56 Z2862 56)⟩,⟨Z440,Z1034,(R Z2141 u58 58),(R (R u63 Z3234 63) u64 64)⟩,⟨Z579,(R u56 Z1197 56),Z2351,Z3488⟩,⟨(R u71 Z749 71),(R Z1470 u30 30),(R (R u114 Z2589 114) u122 122),Z3710⟩⟩,⟨⟨⟨Z288,(R (R Z4159 u60 60) u124 124),Z288,Z288⟩,Z918,(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨Z460,(R Z1073 u69 69),(R (R u107 Z2219 107) u123 123),Z3326⟩,⟨Z626,Z1235,Z2375,Z3530⟩,⟨Z775,Z1558,(R Z2644 u123 123),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,Z801,(R Z1604 u127 127),Z2753⟩,⟨(R u7 Z343 7),(R Z966 u67 67),(R u101 Z1941 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z490,(R Z1128 u94 94),Z2299,Z3397⟩,⟨(R Z678 u30 30),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2461 u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,(R Z1656 u94 94),Z2806⟩,⟨(R u1 Z398 1),Z1012,(R (R Z2086 u33 33) u43 43),Z3198⟩,⟨(R Z540 u67 67),(R u71 Z1175 71),Z2336,Z3443⟩,⟨(R u7 Z720 7),Z1367,(R u121 (R u114 Z2519 114) 121),Z3658⟩⟩,⟨⟨⟨Z247,Z4002,Z247,Z247⟩,Z901,(R u36 Z1824 36),(R (R u56 Z2880 56) u64 64)⟩,⟨Z446,(R Z1049 u5 5),Z2152,Z3306⟩,⟨(R Z593 u92 92),(R u56 Z1201 56),Z2361,Z3505⟩,⟨Z759,Z1490,Z2594,Z3733⟩⟩,⟨⟨Z293,Z926,(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨Z470,Z1082,Z2223,Z3332⟩,⟨Z632,(R u57 Z1245 57),Z2382,Z3563⟩,⟨Z779,(R u63 Z1563 63),(R u56 Z2654 56),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,(R (R Z1627 u28 28) u30 30),(R u56 Z2767 56)⟩,⟨(R u71 Z362 71),Z973,(R u56 (R u36 Z2023 36) 56),(R u121 Z3138 121)⟩,⟨Z499,(R u7 Z1137 7),(R u101 Z2311 101),Z3424⟩,⟨(R Z699 u94 94),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2474,Z3617⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3883,(R u36 Z156 36),(R u36 Z156 36)⟩,Z869,(R u36 Z1723 36),(R u56 Z2813 56)⟩,⟨(R u65 Z421 65),(R Z1020 u92 92),(R u121 (R u107 Z2102 107) 121),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z567 u28 28),(R u56 Z1186 56),Z2342,Z3452⟩,⟨(R u71 Z733 71),(R Z1388 u92 92),(R u121 Z2532 121),Z3665⟩⟩,⟨⟨⟨Z264,Z4043,Z264,Z264⟩,(R u114 Z905 114),(R u36 Z1842 36),(R (R u56 Z2885 56) u64 64)⟩,⟨Z452,Z1054,(R Z2164 u122 122),Z3317⟩,⟨(R Z597 u92 92),Z1210,Z2367,Z3510⟩,⟨Z765,(R Z1497 u94 94),Z2616,Z3755⟩⟩,⟨⟨(R u7 Z314 7),(R Z940 u3 3),(R u37 Z1912 37),(R u121 Z2944 121)⟩,⟨Z477,(R Z1100 u30 30),(R u36 Z2241 36),Z3339⟩,⟨Z644,(R u57 Z1253 57),(R (R Z2404 u39 39) u43 43),Z3569⟩,⟨Z785,(R u63 Z1568 63),(R (R (R Z2698 u100 100) u120 120) u124 124),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R u1 Z15 1),(R u1 Z15 1)⟩,Z794,Z1581,(R u37 Z2716 37)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z948,(R u101 Z1933 101),Z3105⟩,⟨Z482,Z1118,(R (R Z2275 u100 100) u124 124),Z3384⟩,⟨Z665,(R u121 Z1274 121),Z2435,Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u114 Z2786 114)⟩,⟨(R u71 Z368 71),Z993,(R u56 (R u36 Z2030 36) 56),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u107 Z523 107),(R u71 Z1158 71),(R u101 Z2322 101),Z3432⟩,⟨(R Z704 u94 94),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2486,Z3644⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3963,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z887 u50 50),Z1756,(R (R (R Z2856 u103 103) u120 120) u127 127)⟩,⟨(R u65 Z430 65),Z1025,Z2135,(R u63 Z3230 63)⟩,⟨(R Z572 u28 28),Z1194,Z2347,Z3472⟩,⟨(R u71 Z745 71),(R Z1393 u123 123),(R u114 Z2583 114),Z3706⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4137 u60 60) u124 124),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u114 Z910 114),(R u37 Z1885 37),(R u57 Z2924 57)⟩,⟨Z457,Z1067,(R u107 Z2198 107),Z3323⟩,⟨Z609,Z1225,Z2372,Z3521⟩,⟨Z772,Z1555,Z2636,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1590,(R u101 Z2742 101)⟩,⟨(R u7 Z338 7),Z958,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨Z486,Z1125,(R u37 Z2285 37),Z3390⟩,⟨(R Z675 u30 30),(R u121 Z1280 121),(R Z2458 u64 64),Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),(R (R Z1653 u92 92) u94 94),(R u114 Z2798 114)⟩,⟨(R u1 Z392 1),Z999,Z2064,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z531,(R u71 Z1167 71),Z2332,Z3437⟩,⟨(R u7 Z713 7),(R Z1364 u28 28),(R u57 Z2503 57),Z3653⟩⟩,⟨⟨⟨Z184,(R (R Z3996 u60 60) u124 124),Z184,Z184⟩,Z895,Z1765,(R u56 Z2863 56)⟩,⟨Z441,Z1038,(R Z2142 u58 58),(R (R u63 Z3235 63) u64 64)⟩,⟨Z585,(R u56 Z1198 56),Z2356,Z3500⟩,⟨(R u71 Z751 71),(R Z1472 u30 30),(R u114 Z2590 114),Z3712⟩⟩,⟨⟨⟨Z289,(R (R Z4165 u60 60) u124 124),Z289,Z289⟩,Z919,(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨Z462,(R Z1075 u69 69),(R (R u107 Z2220 107) u123 123),Z3327⟩,⟨Z628,(R u57 Z1239 57),Z2376,Z3531⟩,⟨Z776,Z1559,(R Z2646 u123 123),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,Z802,(R Z1605 u127 127),(R u56 Z2755 56)⟩,⟨(R u7 Z344 7),(R Z969 u67 67),Z1957,(R u57 Z3124 57)⟩,⟨Z493,Z1129,(R u101 Z2304 101),Z3405⟩,⟨Z680,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2464,Z3614⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z864,(R Z1657 u92 92),(R u56 Z2807 56)⟩,⟨Z410,(R Z1017 u92 92),(R u121 (R u107 Z2093 107) 121),(R Z3205 u122 122)⟩,⟨Z546,Z1177,Z2339,Z3445⟩,⟨(R u7 Z722 7),Z1378,(R u121 (R u114 Z2523 114) 121),Z3660⟩⟩,⟨⟨⟨Z259,(R (R Z4014 u60 60) u124 124),Z259,Z259⟩,Z902,(R u36 Z1839 36),(R (R u56 Z2881 56) u64 64)⟩,⟨Z447,Z1050,Z2154,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨Z594,(R u56 Z1202 56),Z2362,Z3506⟩,⟨Z761,(R Z1494 u94 94),Z2607,Z3749⟩⟩,⟨⟨(R Z295 u69 69),Z928,(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨Z472,(R Z1097 u30 30),(R u36 Z2234 36),Z3333⟩,⟨Z635,(R u57 Z1248 57),(R u63 Z2385 63),Z3564⟩,⟨Z780,Z1564,(R u36 Z2657 36),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,Z808,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2768 56)⟩,⟨(R u71 Z363 71),Z974,(R u56 Z2025 56),(R u121 Z3149 121)⟩,⟨Z505,(R u7 Z1139 7),(R u101 Z2313 101),Z3425⟩,⟨Z700,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2480,Z3618⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3884,(R u36 Z157 36),(R u36 Z157 36)⟩,Z875,(R u36 Z1727 36),(R u63 (R u56 Z2815 56) 63)⟩,⟨(R u65 Z422 65),(R Z1021 u92 92),(R u121 (R u107 Z2106 107) 121),(R (R Z3210 u94 94) u122 122)⟩,⟨Z568,Z1187,Z2343,Z3454⟩,⟨(R u71 Z736 71),(R (R Z1389 u92 92) u123 123),(R u114 Z2568 114),Z3666⟩⟩,⟨⟨⟨Z265,(R (R Z4047 u60 60) u124 124),Z265,Z265⟩,(R u114 Z906 114),(R u36 Z1843 36),(R u57 Z2919 57)⟩,⟨Z453,Z1056,(R Z2166 u122 122),Z3318⟩,⟨(R Z598 u92 92),Z1213,Z2368,Z3512⟩,⟨Z768,(R Z1498 u94 94),Z2620,Z3756⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z943 u3 3),(R u37 Z1913 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z478,(R Z1102 u30 30),(R u107 Z2250 107),Z3341⟩,⟨(R Z647 u69 69),(R u121 Z1265 121),(R u107 Z2409 107),Z3570⟩,⟨Z787,(R u63 Z1569 63),Z2700,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3823,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1582,Z2722⟩,⟨Z334,Z950,(R u101 Z1934 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z483,Z1121,Z2276,Z3385⟩,⟨Z670,(R u121 Z1276 121),Z2439,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z827 1),Z1641,Z2788⟩,⟨Z386,(R Z994 u28 28),(R u56 Z2031 56),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z525,(R u71 Z1161 71),Z2325,Z3433⟩,⟨Z705,Z1341,Z2487,Z3645⟩⟩,⟨⟨⟨Z178,Z3971,Z178,Z178⟩,Z891,(R u114 Z1757 114),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,⟨(R u65 Z431 65),Z1028,(R Z2138 u58 58),(R (R u63 Z3232 63) u64 64)⟩,⟨Z576,(R u56 Z1195 56),Z2348,Z3475⟩,⟨(R u71 Z746 71),Z1447,(R u114 Z2586 114),Z3707⟩⟩,⟨⟨⟨Z284,(R (R Z4150 u60 60) u124 124),Z284,Z284⟩,Z911,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2925 57)⟩,⟨Z458,(R Z1070 u69 69),(R u107 Z2200 107),Z3324⟩,⟨(R Z621 u5 5),(R Z1231 u120 120),Z2373,Z3524⟩,⟨Z773,Z1556,(R Z2641 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3829,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z799,Z1591,(R u101 Z2746 101)⟩,⟨(R u7 Z341 7),Z961,(R u101 Z1939 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z487,(R Z1126 u94 94),(R u37 Z2287 37),Z3392⟩,⟨(R Z676 u30 30),Z1282,(R Z2459 u64 64),Z3594⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z847 65),(R (R Z1654 u92 92) u94 94),Z2799⟩,⟨(R u1 Z395 1),Z1000,(R u57 Z2070 57),Z3186⟩,⟨(R u107 Z535 107),(R u71 Z1169 71),Z2333,Z3439⟩,⟨(R u7 Z714 7),(R Z1365 u28 28),(R (R Z2511 u33 33) u50 50),Z3654⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4000,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u114 Z897 114),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u56 Z2869 56)⟩,⟨Z443,(R Z1044 u5 5),(R Z2143 u58 58),(R (R u63 Z3236 63) u64 64)⟩,⟨Z587,Z1199,Z2358,Z3501⟩,⟨Z754,Z1473,(R (R u114 Z2591 114) u122 122),Z3713⟩⟩,⟨⟨Z290,Z922,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u57 Z2929 57) u58 58)⟩,⟨Z467,Z1076,(R (R u107 Z2221 107) u123 123),Z3328⟩,⟨Z629,(R u57 Z1242 57),Z2377,Z3534⟩,⟨Z777,(R u63 Z1560 63),Z2647,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,Z803,Z1606,(R u56 Z2757 56)⟩,⟨Z360,Z970,Z2011,(R u121 Z3136 121)⟩,⟨Z494,(R u7 Z1132 7),(R u101 Z2307 101),Z3408⟩,⟨Z685,(R (R Z1312 u28 28) u58 58),Z2471,Z3615⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,Z865,(R (R Z1658 u92 92) u94 94),(R u63 (R u56 Z2808 56) 63)⟩,⟨(R u65 Z415 65),(R Z1018 u92 92),(R u121 Z2096 121),(R (R Z3206 u94 94) u122 122)⟩,⟨Z547,Z1182,Z2340,Z3446⟩,⟨(R u7 Z723 7),Z1381,(R u121 Z2525 121),Z3661⟩⟩,⟨⟨⟨Z261,(R (R Z4031 u60 60) u124 124),Z261,Z261⟩,(R u114 Z903 114),(R u36 Z1840 36),(R (R u56 Z2883 56) u64 64)⟩,⟨Z450,Z1051,Z2158,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨(R Z595 u92 92),Z1203,Z2365,Z3508⟩,⟨Z762,(R Z1495 u94 94),Z2610,Z3752⟩⟩,⟨⟨(R Z296 u69 69),Z932,(R u37 Z1909 37),(R u121 Z2942 121)⟩,⟨Z473,(R Z1098 u30 30),Z2236,Z3335⟩,⟨Z637,(R u57 Z1250 57),(R u63 Z2392 63),Z3566⟩,⟨Z782,Z1565,(R u56 (R u36 Z2666 36) 56),Z3786⟩⟩⟩,⟨⟨⟨⟨Z61,Z3854,Z61,Z61⟩,Z811,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2769 56)⟩,⟨(R u71 Z365 71),Z986,(R u56 Z2027 56),(R u121 Z3150 121)⟩,⟨(R (R Z515 u3 3) u43 43),(R u7 Z1141 7),(R u101 Z2316 101),Z3427⟩,⟨(R Z701 u94 94),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2483,Z3619⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,Z876,Z1730,(R u63 Z2817 63)⟩,⟨(R u65 Z424 65),(R Z1022 u92 92),(R u121 Z2109 121),(R u63 Z3225 63)⟩,⟨(R Z569 u28 28),(R u56 Z1189 56),Z2344,Z3456⟩,⟨(R u71 Z739 71),(R (R Z1390 u92 92) u123 123),(R u114 Z2573 114),Z3668⟩⟩,⟨⟨⟨Z266,(R (R Z4062 u60 60) u124 124),Z266,Z266⟩,Z907,(R u36 Z1844 36),(R u57 Z2921 57)⟩,⟨Z454,Z1058,(R Z2167 u122 122),Z3319⟩,⟨Z599,Z1219,Z2369,Z3514⟩,⟨Z769,Z1499,Z2626,Z3757⟩⟩,⟨⟨(R u71 Z320 71),Z944,(R u37 Z1915 37),(R u63 (R u57 Z3010 57) 63)⟩,⟨Z479,Z1105,(R u107 Z2253 107),Z3372⟩,⟨(R Z651 u69 69),(R u121 Z1268 121),(R u107 Z2415 107),Z3572⟩,⟨Z788,(R u63 Z1571 63),(R u37 Z2703 37),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1584,(R u101 Z2729 101)⟩,⟨(R u7 Z335 7),Z952,(R u101 Z1936 101),(R u57 Z3110 57)⟩,⟨Z484,(R Z1123 u94 94),(R u37 Z2278 37),Z3386⟩,⟨(R Z673 u30 30),(R u121 Z1277 121),Z2444,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z833,Z1642,(R u114 Z2796 114)⟩,⟨Z387,(R Z995 u28 28),(R (R (R Z2058 u100 100) u103 103) u120 120),(R (R Z3182 u30 30) u64 64)⟩,⟨(R u107 Z526 107),(R u71 Z1163 71),Z2329,Z3434⟩,⟨(R u7 Z707 7),(R Z1362 u28 28),Z2488,Z3651⟩⟩,⟨⟨⟨Z179,Z3973,Z179,Z179⟩,Z892,(R u114 Z1758 114),(R u56 Z2860 56)⟩,⟨Z436,Z1032,(R Z2140 u58 58),(R (R u63 Z3233 63) u64 64)⟩,⟨Z577,Z1196,Z2349,Z3483⟩,⟨(R u71 Z748 71),(R Z1469 u30 30),(R (R u114 Z2588 114) u122 122),Z3708⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,Z917,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨Z459,(R Z1072 u69 69),(R (R u107 Z2217 107) u123 123),Z3325⟩,⟨(R Z625 u5 5),(R Z1233 u120 120),Z2374,Z3528⟩,⟨Z774,(R u63 Z1557 63),(R Z2642 u123 123),Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,Z800,(R Z1603 u127 127),Z2748⟩,⟨(R u7 Z342 7),(R Z964 u67 67),(R u101 Z1940 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z488,(R Z1127 u94 94),(R u37 Z2291 37),Z3395⟩,⟨(R Z677 u30 30),Z1288,(R Z2460 u64 64),Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z849 65),(R (R Z1655 u92 92) u94 94),(R Z2803 u120 120)⟩,⟨(R u1 Z396 1),Z1003,(R u57 Z2074 57),Z3187⟩,⟨(R u107 Z538 107),(R u71 Z1172 71),Z2335,Z3441⟩,⟨(R u7 Z716 7),(R Z1366 u28 28),(R u121 (R u114 Z2516 114) 121),Z3656⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4001,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R u114 Z899 114),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u56 Z2875 56)⟩,⟨Z444,(R Z1046 u5 5),Z2148,(R u63 Z3237 63)⟩,⟨Z590,(R u56 Z1200 56),Z2359,Z3503⟩,⟨Z758,Z1487,(R (R u114 Z2592 114) u122 122),Z3715⟩⟩,⟨⟨Z291,Z924,Z1905,(R u121 Z2939 121)⟩,⟨Z469,Z1080,(R (R u107 Z2222 107) u123 123),Z3330⟩,⟨Z631,(R u57 Z1244 57),Z2379,Z3545⟩,⟨Z778,(R u63 Z1562 63),(R u56 (R u36 Z2653 36) 56),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,Z804,Z1614,Z2762⟩,⟨(R u71 Z361 71),Z971,(R u36 Z2022 36),(R u121 Z3137 121)⟩,⟨Z496,(R u7 Z1135 7),(R u101 Z2310 101),Z3412⟩,⟨Z687,(R (R Z1313 u30 30) u58 58),Z2473,Z3616⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,Z866,Z1712,(R u63 (R u56 Z2811 56) 63)⟩,⟨(R u65 Z418 65),Z1019,(R u121 Z2100 121),(R (R Z3207 u94 94) u122 122)⟩,⟨Z548,Z1184,Z2341,Z3449⟩,⟨(R u7 Z725 7),Z1384,(R u121 Z2529 121),Z3663⟩⟩,⟨⟨⟨Z263,Z4034,Z263,Z263⟩,Z904,(R u36 Z1841 36),(R (R u56 Z2884 56) u64 64)⟩,⟨Z451,Z1053,Z2161,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨(R Z596 u92 92),Z1209,Z2366,Z3509⟩,⟨Z764,(R Z1496 u94 94),Z2615,Z3754⟩⟩,⟨⟨(R u7 Z304 7),Z935,(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨Z476,Z1099,(R u36 Z2238 36),Z3337⟩,⟨Z641,(R u57 Z1251 57),(R u63 Z2398 63),Z3568⟩,⟨Z783,(R u63 Z1566 63),(R u114 Z2677 114),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z814 1),(R (R Z1630 u30 30) u64 64),Z2773⟩,⟨(R u71 Z366 71),(R Z991 u28 28),(R u56 (R u36 Z2028 36) 56),Z3158⟩,⟨(R (R Z519 u3 3) u43 43),(R u7 Z1145 7),(R u101 Z2317 101),Z3428⟩,⟨(R Z702 u94 94),(R (R Z1338 u92 92) u122 122),Z2484,Z3620⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3886,(R u36 Z159 36),(R u36 Z159 36)⟩,Z878,(R (R Z1737 u33 33) u50 50),(R u63 Z2824 63)⟩,⟨(R u65 Z427 65),Z1023,Z2117,(R u63 Z3228 63)⟩,⟨(R Z570 u28 28),(R u56 Z1191 56),Z2345,Z3458⟩,⟨(R u71 Z740 71),(R (R Z1391 u92 92) u123 123),(R u114 Z2574 114),Z3670⟩⟩,⟨⟨⟨Z267,(R (R Z4076 u60 60) u124 124),Z267,Z267⟩,(R u114 Z908 114),(R u37 Z1875 37),(R u57 Z2922 57)⟩,⟨Z455,Z1060,(R Z2168 u122 122),Z3321⟩,⟨Z602,Z1220,Z2370,Z3515⟩,⟨Z770,Z1553,Z2627,Z3758⟩⟩,⟨⟨(R u71 Z321 71),Z945,Z1931,(R u63 (R u57 Z3012 57) 63)⟩,⟨Z480,Z1108,(R u107 Z2256 107),Z3380⟩,⟨Z652,(R u121 Z1270 121),(R u107 Z2421 107),Z3574⟩,⟨Z790,(R u63 Z1572 63),(R u37 Z2706 37),Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
