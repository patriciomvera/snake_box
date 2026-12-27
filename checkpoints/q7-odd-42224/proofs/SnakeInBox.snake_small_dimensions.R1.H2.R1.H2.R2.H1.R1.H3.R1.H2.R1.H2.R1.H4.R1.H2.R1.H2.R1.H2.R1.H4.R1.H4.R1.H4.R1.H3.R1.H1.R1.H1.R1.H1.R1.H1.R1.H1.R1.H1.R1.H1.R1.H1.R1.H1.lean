import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2487148 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (lf 53328528793625) (lf 7084410014100092207262) (lf 53332690051105)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (lf 12282355879) (lf 114912455614601) (lf 13208364209916567142438)) (node (node (lf 99516339626117) (lf 3359091) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 1744981) (lf 16040911023)) (node (lf 10404369013426501148690) (lf 100617327796375) (lf 1810525) (lf 25636626526))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (lf 123705863954589) (lf 869299194305052832) (lf 8302034753247350751392)) (node (node (lf 14027202705) (lf 3375445) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 1679437) (lf 7315742819)) (node (node (lf 10256777031044749778962) (lf 3359103) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11879686289) (lf 990910679573217476) (lf 811091)) (node (lf 18143888236565) (lf 105016045559963) (lf 68725718491165) (lf 3187075))) (node (node (node (lf 9731907717) (lf 3391797) (lf 9731907717) (lf 9731907717)) (lf 8265006124671624773784) (lf 125908377215173) (lf 15504007331)) (node (node (lf 12013756563) (lf 3277151) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 15906611405) (lf 68726792429645)) (node (node (lf 1253401) (lf 1409068) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 103914386137229) (lf 139100906021037) (lf 121510330736797) (lf 3522821))) (node (node (node (lf 95117487743109) (lf 3375425) (lf 95117487743109) (lf 95117487743109)) (lf 55528357404707) (lf 15436677319) (lf 13134568224772871192612)) (node (node (lf 46731190509573) (lf 3359079) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 14027399313) (lf 15906480301)) (node (node (lf 88520954912905) (lf 138552693194836) (lf 88520954912905) (lf 88520954912905)) (lf 169328347742228) (lf 977398781112287384) (lf 208915598770268)) (node (lf 6375596055) (lf 106115691405495) (lf 12913288357932669026334) (lf 3490065)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (lf 53328528777241) (lf 1581121) (lf 1585320401457250336)) (node (node (lf 3288473609) (lf 3342667) (lf 3288473609) (lf 3288473609)) (lf 1035927981531652258) (lf 972891882211819716) (lf 135805726941383)) (node (node (lf 6641530511650192507012) (lf 3539315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1369129474381430828) (lf 51132995510293) (lf 140203773452463)) (node (lf 102814874558611) (lf 855784546461073558) (lf 68725718605909) (lf 140204578824383))) (node (node (node (lf 10000375941) (lf 3309863) (lf 10000375941) (lf 10000375941)) (lf 88521223381137) (lf 46734412161093) (lf 1013430876934635680)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (lf 96218878664867) (lf 6241755205) (lf 13355938164705535475754)) (node (node (lf 118207768879251) (lf 3473791) (lf 118207768879251) (lf 118207768879251)) (lf 12953460881) (lf 990910679573102740) (lf 2056439)) (node (lf 10477894764999764770828) (lf 9224227824150620029082) (lf 139103322218715) (lf 3252619))) (node (node (node (lf 10268844169) (lf 3522869) (lf 10268844169) (lf 10268844169)) (lf 2617548835) (lf 117111747289221) (lf 57731139264581)) (node (node (lf 29138736029715) (lf 3408225) (lf 29138736029715) (lf 29138736029715)) (lf 24741897609229) (lf 1712209) (lf 13429720636300764741676)) (node (node (lf 10330320810210796666888) (lf 1490998) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388643) (lf 123709622509781) (lf 16577650871)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 8265136760400524181660) (lf 3211529))) (node (node (node (lf 95118293049477) (lf 3506497) (lf 95118293049477) (lf 95118293049477)) (lf 55528357404677) (lf 40136939708425) (lf 15839568098)) (node (node (lf 86321931657363) (lf 3506535) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 5839167571) (lf 139104127393965)) (node (node (lf 7969714099905612644488) (lf 1867876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241173652) (lf 6376104027) (lf 208915598770268)) (node (lf 12819112095) (lf 106115691372719) (lf 123710025195679) (lf 3211543)))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (lf 35736342700049) (lf 175926222913568) (lf 123710025212065)) (node (node (lf 82209907429036952849055752) (lf 3178833) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11812520072) (lf 972891882211803272) (lf 1108016365720846502)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 12953460911) (lf 12544200348022960848916) (lf 16040730801)) (node (lf 120407194820755) (lf 1107989974220062870) (lf 68725987057749) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3440941) (lf 1122313) (lf 1122313)) (lf 123705863938193) (lf 55530236715013) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3424599) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 129205167038635) (lf 7315496973) (lf 15906726059)) (node (node (lf 100615985488019) (lf 105563317338136) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 1540282755446358038) (lf 2056419)) (node (lf 10478164982626875768844) (lf 106115557187765) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 900803498022609028) (lf 3473719) (lf 900803498022609028) (lf 900803498022609028)) (lf 6644097059) (lf 1026932878649892996) (lf 55531981545509)) (node (node (lf 46732801122323) (lf 3539297) (lf 46732801122323) (lf 46732801122323)) (lf 11068532859376786243596) (lf 1513254010118275088) (lf 139104127639781)) (node (node (lf 1261025489527685128) (lf 109964048269376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 6863008549520194945170) (lf 123709622509721) (lf 16980598971)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 53332690034775) (lf 3244301))) (node (node (node (lf 918828892453707908) (lf 3227975) (lf 918828892453707908) (lf 918828892453707908)) (lf 30239724199971) (lf 57729259970569) (lf 1892455)) (node (node (lf 117108525670547) (lf 3506539) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 5839151123) (lf 69826438324271)) (node (lf 972865490711117960) (lf 1499191) (lf 6107586587) (lf 139105000063196)) (node (lf 14966579355) (lf 140200686117023) (lf 140202699612375) (lf 3375385)))) (node (node (node (node (lf 2483134469) (lf 3359011) (lf 2483134469) (lf 2483134469)) (lf 87046200935750735069642768) (lf 106115691421857) (lf 123709890961569)) (node (node (lf 11879456905) (lf 3195219) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 1794253) (lf 9076870067985174806694)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 121510599237829) (lf 130857723101360)) (node (lf 981871590655615122) (lf 172627285327898) (lf 68725987057693) (lf 1148555359906676926))) (node (node (node (lf 40133852274697) (lf 3211569) (lf 40133852274697) (lf 40133852274697)) (lf 123708011454617) (lf 11953940561512800755716) (lf 15504023779)) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (lf 837765199746654370) (lf 15906513101) (lf 1941613)) (node (node (lf 819742003801809042) (lf 123155772080156) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691405331) (lf 122610110881943) (lf 1859763)) (node (lf 103914386186381) (lf 103916399665325) (lf 139103322218701) (lf 3449251))) (node (node (node (lf 24740957888517) (lf 3391803) (lf 24740957888517) (lf 24740957888517)) (lf 15235080355) (lf 179226167279687) (lf 59930162274341)) (node (node (lf 29138736029701) (lf 3424613) (lf 29138736029701) (lf 29138736029701)) (lf 1062946280693907596) (lf 15101206733) (lf 15906676941)) (node (node (lf 119307280507029) (lf 126457259802696) (lf 119307280507029) (lf 119307280507029)) (lf 169328347856932) (lf 119311307448473) (lf 16846250171)) (node (lf 2214846487) (lf 7084401006900703232156) (lf 69825498701855) (lf 3260687))) (node (node (node (lf 1302673) (lf 3424585) (lf 1302673) (lf 1302673)) (lf 1324114368627269666) (lf 114912455614661) (lf 61029808136231)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 14295916691) (lf 16040943847)) (node (lf 50031738724379) (lf 170427993604118) (lf 16846135515) (lf 139104060407996)) (node (lf 1318945) (lf 140200551866543) (lf 1008928926708973726) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (lf 53330676293663) (lf 9371810785588751483038) (lf 1585320401457348688)) (node (node (lf 1140957193) (lf 3244363) (lf 1140957193) (lf 1140957193)) (lf 15503581351) (lf 119310502125705) (lf 13208364209366475784230)) (node (node (lf 117108525670533) (lf 3391859) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 51132995625029) (lf 17114718383)) (node (lf 87421711769747) (lf 105015642742935) (lf 53332555817045) (lf 210015244632158))) (node (node (node (lf 78582687194285503361908741) (lf 3211559) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677910169) (lf 106115624206496) (lf 1013431976714764448)) (node (node (lf 7674638256168252833928) (lf 3391829) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831894059) (lf 5436448837) (lf 7315742763)) (node (node (lf 10256777044239291965458) (lf 3383707) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12953460881) (lf 990910679573217428) (lf 811059)) (node (lf 15944730714125) (lf 105015911276699) (lf 105180088500219139439820828) (lf 3195139))) (node (node (node (lf 10268778629) (lf 3424565) (lf 10268778629) (lf 10268778629)) (lf 8265006124671624773776) (lf 117111478853765) (lf 15772442787)) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055131685) (lf 14832738445) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 109963242962996) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 9076770979996205891734) (lf 17114783927)) (node (lf 121506572181645) (lf 139100906021021) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 112709673787525) (lf 3408193) (lf 112709673787525) (lf 112709673787525)) (lf 55528894275619) (lf 15436792007) (lf 13134568226422339960868)) (node (node (lf 46732801187861) (lf 3408231) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 15101206673) (lf 139104127590605)) (node (node (lf 119307280490633) (lf 1753174) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 1008925627905540248) (lf 25502392428)) (node (lf 10551960966121102983190) (lf 106115691405487) (lf 12913288357382577635358) (lf 3358995)))) (node (node (node (node (lf 1335443) (lf 3473693) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 175926222913568) (lf 1585320401323032608)) (node (node (lf 5435957257) (lf 3440973) (lf 5435957257) (lf 5435957257)) (lf 11879637129) (lf 936859236700815496) (lf 135805726941351)) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1369121227842879504) (lf 1531274456545771588) (lf 1144045712696983726)) (node (lf 120407060603027) (lf 1107989974220161190) (lf 51133398294557) (lf 140204578693311))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (lf 106113677893785) (lf 55530505183301) (lf 1859683)) (node (node (lf 5570207763) (lf 3539285) (lf 5570207763) (lf 5570207763)) (lf 102816082665643) (lf 7315497029) (lf 16040960235)) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 1761367) (lf 2023651)) (node (lf 85837127537679366701088780) (lf 9224227824150619963546) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 110511187435657) (lf 3359031) (lf 110511187435657) (lf 110511187435657)) (lf 2885984291) (lf 125908377182341) (lf 57731139264549)) (node (node (lf 46730922074131) (lf 3440993) (lf 46730922074131) (lf 46730922074131)) (lf 59926403964965) (lf 53331750395977) (lf 15906726117)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 119311441764553) (lf 17114833147)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 9298167940976811278492) (lf 3326217))) (node (node (node (lf 112711552966797) (lf 3522881) (lf 112711552966797) (lf 112711552966797)) (lf 55528894275589) (lf 44535120453641) (lf 15369781444)) (node (node (lf 99516071190675) (lf 3539303) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 972865490711134356) (lf 1884262) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148162708) (lf 6241869907) (lf 139105067180221)) (node (lf 14966595743) (lf 106115691372703) (lf 140202833862871) (lf 3227927)))) (node (node (node (node (lf 1409359877) (lf 3522847) (lf 1409359877) (lf 1409359877)) (lf 53328528744465) (lf 175926222913568) (lf 123710025179345)) (node (node (lf 9731940489) (lf 3211601) (lf 9731940489) (lf 9731940489)) (lf 1360008) (lf 876621) (lf 1071983720075411622)) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (lf 1450159) (lf 1531274456545656852) (lf 15906513073)) (node (lf 120409073901723) (lf 1531963) (lf 53332555767837) (lf 1148555360443678942))) (node (node (node (lf 13745036271621) (lf 3457325) (lf 13745036271621) (lf 13745036271621)) (lf 123708011454621) (lf 55531042086981) (lf 7181492323)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (lf 102816082649251) (lf 100344827939109294114897932) (lf 16040943843)) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 1540278906820018198) (lf 2056403)) (node (lf 88521223397517) (lf 106115557187757) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 1155085) (lf 3506487) (lf 1155085) (lf 1155085)) (lf 87650737709102135901454371) (lf 1026937276964839556) (lf 59930430971973)) (node (node (lf 15944596496389) (lf 3342691) (lf 15944596496389) (lf 15944596496389)) (lf 130304812916909) (lf 1513262256791060496) (lf 130307900350637)) (node (node (lf 1261025489527668744) (lf 1572928) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482805) (lf 119311441666201) (lf 17114816747)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 69825498701915) (lf 3162383))) (node (node (node (lf 253969) (lf 3260743) (lf 253969) (lf 253969)) (lf 56628540137507) (lf 12101532530700077023300) (lf 61029942616103)) (node (node (lf 117110136283283) (lf 3539307) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 12470404365078758055954) (lf 69826438291503)) (node (lf 1269787) (lf 170427993702438) (lf 12765570287955625000986) (lf 139105000063164)) (node (lf 12819095703) (lf 105015911309487) (lf 122610245099679) (lf 3408153)))) (node (node (node (node (lf 4630618117) (lf 3391779) (lf 4630618117) (lf 4630618117)) (lf 87046201075363972919820304) (lf 869299194305052832) (lf 123709890896033)) (node (node (lf 14026940553) (lf 3227987) (lf 14026940553) (lf 14026940553)) (lf 32438747504683) (lf 1925325) (lf 57731273498697)) (node (node (lf 47832446984211) (lf 3473789) (lf 47832446984211) (lf 47832446984211)) (lf 1450157) (lf 121510599237781) (lf 130857723101360)) (node (lf 981886983952629915) (lf 1414162721943142426) (lf 68725718556749) (lf 1148553160883421374))) (node (node (node (lf 1188963496839159812) (lf 3244337) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 123708011454609) (lf 117111747322053) (lf 15772459235)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 14832738501) (lf 68726792478821)) (node (node (lf 963857191877664914) (lf 1277980) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959840803) (lf 119311441649815) (lf 1728691)) (node (lf 121506572230797) (lf 103916399665309) (lf 123709890863261) (lf 3457285))) (node (node (node (lf 42334217805837) (lf 3440955) (lf 42334217805837) (lf 42334217805837)) (lf 15235113123) (lf 179227241136199) (lf 13134568226422340206660)) (node (node (lf 46730922074117) (lf 3457381) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 14027432081) (lf 15906676909)) (node (node (lf 88520954929289) (lf 1638472) (lf 88520954929289) (lf 88520954929289)) (lf 169328347856916) (lf 123709622395033) (lf 16846119099)) (node (lf 6375612447) (lf 9298023808194401697964) (lf 69825364451415) (lf 3293455))) (node (node (node (lf 1433745) (lf 3457353) (lf 1433745) (lf 1433745)) (lf 11745419427) (lf 119310502125765) (lf 13208364209916567371846)) (node (node (lf 99516071190661) (lf 3309935) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 14698602707) (lf 17114718443)) (node (lf 50031738707987) (lf 1396146124410372118) (lf 14832853147) (lf 2089087)) (node (lf 18144022470681) (lf 140200551866527) (lf 1144037465621479582) (lf 3522841))))) (node (node (node (node (node (lf 141839281831940) (lf 3326235) (lf 141839281831940) (lf 141839281831940)) (lf 18143888220177) (lf 9371810785588483047582) (lf 12986944728738600452128)) (node (node (lf 3288473613) (lf 3260747) (lf 3288473613) (lf 3288473613)) (lf 15503646887) (lf 114912455598217) (lf 131407143526599)) (node (node (lf 117110136348821) (lf 3424627) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622125) (lf 51132995624981) (lf 140203773485287)) (node (lf 102815008792731) (lf 135802505322663) (lf 68725987057755) (lf 210015244632158))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (lf 123705863954585) (lf 106115489988768) (lf 1013431976714698912)) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 6241787981) (lf 7449960547)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 1581233) (lf 972894631594852500) (lf 679987)) (node (lf 51129237069845) (lf 7010609527555859234970) (lf 105181121531399715726917660) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 3473717) (lf 110511187370117) (lf 110511187370117)) (lf 8265006124671490523280) (lf 125907571875973) (lf 1053968771944571042)) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (lf 26941055131661) (lf 15906480269) (lf 59930162339885)) (node (node (lf 13745439023113) (lf 116560312827956) (lf 13745439023113) (lf 13745439023113)) (lf 12148170899) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 121508719730837) (lf 106115557138605) (lf 139103053652125) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (lf 29140078338053) (lf 1646665) (lf 130307497681093)) (node (node (lf 46732801122309) (lf 3424615) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 1008921229187940496) (lf 139104127590573)) (node (node (lf 119307817394313) (lf 138552827412566) (lf 119307817394313) (lf 119307817394313)) (lf 103366241173652) (lf 1008925627771322520) (lf 25502392412)) (node (lf 10805829787) (lf 106115691405471) (lf 123710025195735) (lf 3178773)))) (node (node (node (node (lf 10872832132) (lf 3490077) (lf 10872832132) (lf 10872832132)) (lf 53328528777233) (lf 21475369008) (lf 123710025212121)) (node (node (lf 3288604689) (lf 3457357) (lf 3288604689) (lf 3288604689)) (lf 11812520072) (lf 972888033719779464) (lf 131407143297191)) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702701) (lf 1531274456545771540) (lf 16040960209)) (node (lf 120409073885339) (lf 1107989974220161174) (lf 68725718605853) (lf 140204310388927))) (node (node (node (lf 13221666949) (lf 3244331) (lf 13221666949) (lf 13221666949)) (lf 123705863938201) (lf 55531042054213) (lf 6913040483)) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (lf 102815948431523) (lf 5167947789) (lf 15906726115)) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 52232641470487) (lf 2023635)) (node (lf 10478164982626875818004) (lf 9224218816401005428890) (lf 139103053766869) (lf 3285391))) (node (node (node (lf 13490069641) (lf 3408183) (lf 13490069641) (lf 13490069641)) (lf 6644080675) (lf 1026937276964864197) (lf 59930162520133)) (node (node (lf 29139004465171) (lf 3490145) (lf 29139004465171) (lf 29139004465171)) (lf 59926672416805) (lf 53331750395921) (lf 16980484331)) (node (node (lf 1261025489527685140) (lf 123157785346106) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824099) (lf 119311441764505) (lf 16980599019)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 918820095555379332) (lf 3547567) (lf 918820095555379332) (lf 918820095555379332)) (lf 10773348923200854310916) (lf 57729259986953) (lf 129757741859012)) (node (node (lf 117108257235091) (lf 3359083) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 5704933395) (lf 1957999)) (node (node (lf 972861642219094152) (lf 2064508) (lf 972861642219094152) (lf 972861642219094152)) (lf 103366241173652) (lf 6241869851) (lf 139105067049149)) (node (lf 10671579287) (lf 140200686117047) (lf 123710025162911) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3178785) (lf 2483101701) (lf 2483101701)) (lf 53330676293657) (lf 175926222913568) (lf 123710025179297)) (node (node (lf 10805715085) (lf 3244369) (lf 10805715085) (lf 10805715085)) (lf 11812520072) (lf 876635) (lf 1108012517094375590)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 12953460911) (lf 121510599237843) (lf 15973843152)) (node (lf 120409073868947) (lf 172627285393450) (lf 68725987057741) (lf 1148555360443678910))) (node (node (node (lf 40133315338245) (lf 3522861) (lf 40133315338245) (lf 40133315338245)) (lf 106113677861009) (lf 46734412128261) (lf 6913024035)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (lf 129205167055019) (lf 14027432133) (lf 16040943787)) (node (node (lf 118209782145171) (lf 1245208) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 1540282755446259734) (lf 2056371)) (node (lf 103914654638235) (lf 106115557187741) (lf 139103322218709) (lf 3416479))) (node (node (node (lf 24740152582149) (lf 3522871) (lf 24740152582149) (lf 24740152582149)) (lf 11476983971) (lf 1630279) (lf 59930430971941)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (lf 846773498580123788) (lf 123709085556937) (lf 139104127639725)) (node (node (lf 88520954929301) (lf 116561655005256) (lf 88520954929301) (lf 88520954929301)) (lf 29140480991253) (lf 123709622493385) (lf 17114816731)) (node (lf 1302559) (lf 139100905971869) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 385055) (lf 3375433) (lf 385055) (lf 385055)) (lf 56628540203047) (lf 12101424440460528091144) (lf 57731273252903)) (node (node (lf 86321931657349) (lf 3309933) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 14430150867) (lf 1648378493627318318)) (node (lf 32437673631771) (lf 170427993702422) (lf 14967087323) (lf 139104999932092)) (node (lf 14966579351) (lf 105015911309471) (lf 140202699612319) (lf 3424537)))) (node (node (node (node (lf 2483200005) (lf 3457315) (lf 2483200005) (lf 2483200005)) (lf 88521357631641) (lf 106115624304816) (lf 123709622460577)) (node (node (lf 11879587985) (lf 3277139) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 1925339) (lf 1925227)) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 119311307415701) (lf 15973613744)) (node (lf 981886983952621714) (lf 105016045559987) (lf 51132995575837) (lf 9408965512754617893054))) (node (node (node (lf 1188989885118226436) (lf 3309873) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 7084274890716363292816) (lf 125907840344261) (lf 15369789603)) (node (node (lf 12013723795) (lf 3162463) (lf 12013723795) (lf 12013723795)) (lf 1053944579064430763) (lf 15906480325) (lf 59930565189677)) (node (node (lf 963870386419859607) (lf 105564659515436) (lf 963870386419859607) (lf 963870386419859607)) (lf 3959840787) (lf 9076798002144061571270) (lf 1126035161941164210)) (node (lf 103914654638229) (lf 139100906021045) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 9887797121270329483268) (lf 3522875) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1017911383730471075) (lf 127008023060679) (lf 13134568226422340206628)) (node (node (lf 46732801155093) (lf 3506533) (lf 46732801155093) (lf 46732801155093)) (lf 1062952877763674252) (lf 15101206729) (lf 16980484301)) (node (node (lf 119307817394327) (lf 138551887888456) (lf 119307817394327) (lf 119307817394327)) (lf 1387137825643986964) (lf 1008925627905638600) (lf 9372081034554964132026)) (node (lf 2080595991) (lf 9298023808194401632412) (lf 69825364418591) (lf 3326223))) (node (node (node (lf 1433759) (lf 3490121) (lf 1433759) (lf 1433759)) (lf 12282290339) (lf 110514274869385) (lf 13208364209916567371814)) (node (node (lf 117108257235077) (lf 3342703) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 14430134419) (lf 16040943791)) (node (lf 10404368998033204142098) (lf 105015642841255) (lf 14967070875) (lf 210015244632158)) (node (lf 35736342749213) (lf 140200551833775) (lf 1144036915530088606) (lf 3162395))))) (node (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (lf 35736342732825) (lf 9371806279240076607646) (lf 1585320401457348640)) (node (node (lf 2214731785) (lf 3293515) (lf 2214731785) (lf 2214731785)) (lf 127005875298467) (lf 119311039013001) (lf 131407143526567)) (node (node (lf 117110136283269) (lf 3506547) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605713) (lf 46734814781461) (lf 140203773485231)) (node (lf 120407194837147) (lf 135802505322647) (lf 53332555816989) (lf 140204578824415))) (node (node (node (lf 13221568645) (lf 3260711) (lf 13221568645) (lf 13221568645)) (lf 123708011454623) (lf 1613893) (lf 1013431976446263456)) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 5436448781) (lf 7449960491)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 1450129) (lf 990909030104334484) (lf 203416228479026)) (node (lf 51129505521685) (lf 9224227824150620029098) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 13490004101) (lf 3506485) (lf 13490004101) (lf 13490004101)) (lf 1335331) (lf 125908377247941) (lf 1876069)) (node (node (lf 15944596496403) (lf 3375457) (lf 15944596496403) (lf 15944596496403)) (lf 59926672416811) (lf 8707854109071898083468) (lf 68726792233005)) (node (node (lf 18143619768329) (lf 1474612) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 9076798001593970114710) (lf 16577781943)) (node (lf 121508719730829) (lf 106115557138589) (lf 9298167940976811344076) (lf 3178761))) (node (node (node (lf 112710479126669) (lf 3473729) (lf 112710479126669) (lf 112710479126669)) (lf 55528894341157) (lf 57729259987013) (lf 129757741859012)) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 1728595) (lf 130307497500845)) (node (node (lf 720660063086346376) (lf 1835104) (lf 720660063086346376) (lf 720660063086346376)) (lf 12617949362) (lf 1794139) (lf 208915598770268)) (node (lf 10805829783) (lf 140200686117051) (lf 140202833862875) (lf 3227925)))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (lf 53330676293661) (lf 21475368992) (lf 123710025212113)) (node (node (lf 5436219409) (lf 3490125) (lf 5436219409) (lf 5436219409)) (lf 1441958) (lf 972891882211819656) (lf 1108016365720846534)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 1531270608053633044) (lf 16040960177)) (node (lf 102815008776339) (lf 1107986125593821334) (lf 53332555767885) (lf 140204310257855))) (node (node (node (lf 882786900221427845) (lf 3309867) (lf 882786900221427845) (lf 882786900221427845)) (lf 106113677893777) (lf 46734143692805) (lf 7181475939)) (node (node (lf 5570224147) (lf 3408215) (lf 5570224147) (lf 5570224147)) (lf 129204227498147) (lf 7315628109) (lf 16846266603)) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 1540282755446358086) (lf 2023603)) (node (lf 10478164980977407000588) (lf 9224227823600260169882) (lf 121510733455517) (lf 3293443))) (node (node (node (lf 13490135177) (lf 3424567) (lf 13490135177) (lf 13490135177)) (lf 2886000675) (lf 954875284611965060) (lf 59930162520101)) (node (node (lf 46731190509587) (lf 3514795) (lf 46731190509587) (lf 46731190509587)) (lf 59926672416781) (lf 53331750363153) (lf 15906726061)) (node (node (lf 1261021641035644936) (lf 1523770) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824083) (lf 123709622509769) (lf 16980599003)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 1826911) (lf 3195149))) (node (node (node (lf 918828891648401540) (lf 3178821) (lf 918828891648401540) (lf 918828891648401540)) (lf 1368103) (lf 44535120437257) (lf 15839568068)) (node (node (lf 99516339626131) (lf 3457387) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 6107619411) (lf 69826438324327)) (node (node (lf 972865490711134344) (lf 2080894) (lf 972865490711134344) (lf 972865490711134344)) (lf 12617949332) (lf 6376087579) (lf 139104127525053)) (node (lf 12819095707) (lf 140200686117039) (lf 140202833862815) (lf 3326231)))) (node (node (node (node (lf 4630585349) (lf 3244321) (lf 4630585349) (lf 4630585349)) (lf 53330676293649) (lf 106115691421873) (lf 123709890961617)) (node (node (lf 10805715081) (lf 3342673) (lf 10805715081) (lf 10805715081)) (lf 1441928) (lf 181426532859980) (lf 1108016365720617126)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 12953460909) (lf 119311307530437) (lf 15973843120)) (node (lf 837756402579759250) (lf 172627285393434) (lf 53332555702301) (lf 1148555360443547838))) (node (node (node (lf 40133852209157) (lf 3178801) (lf 40133852209157) (lf 40133852209157)) (lf 123705863905425) (lf 55531042021381) (lf 13060772241828668530722)) (node (node (lf 12013707411) (lf 3539287) (lf 12013707411) (lf 12013707411)) (lf 129205167022243) (lf 14832771277) (lf 9224444023324234498218)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 122610110881991) (lf 1859795)) (node (lf 121506840682651) (lf 139101174472891) (lf 123709890928797) (lf 3424517))) (node (node (node (lf 24740957921293) (lf 3359035) (lf 24740957921293) (lf 24740957921293)) (lf 12013854883) (lf 56630687899719) (lf 57731139018789)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (lf 1062952877965025450) (lf 14027432137) (lf 16980484325)) (node (node (lf 84122774184073) (lf 125357748158536) (lf 84122774184073) (lf 84122774184073)) (lf 1387137825643986964) (lf 123709622493337) (lf 17114816699)) (node (lf 2214846491) (lf 139100905906333) (lf 53332690001951) (lf 3244303))) (node (node (node (lf 148437157003280) (lf 3408201) (lf 148437157003280) (lf 148437157003280)) (lf 1324087980348203042) (lf 12101532526851584983048) (lf 61029808365607)) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 14698586323) (lf 1648386740300103726)) (node (lf 32437539397651) (lf 1396146124410372118) (lf 14832853203) (lf 1139548160517701820)) (node (lf 14966841503) (lf 140200551866551) (lf 140202699579551) (lf 3473689)))) (node (node (node (node (lf 4630683653) (lf 3522851) (lf 4630683653) (lf 4630683653)) (lf 106113677910173) (lf 106115624304800) (lf 1013431976714764496)) (node (node (lf 14027071633) (lf 3342675) (lf 14027071633) (lf 14027071633)) (lf 58826892337187) (lf 15705260236) (lf 7449976939)) (node (node (lf 10256632915856673923090) (lf 3539325) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12953460909) (lf 121510330671253) (lf 15839396016)) (node (lf 1286173) (lf 105016045559979) (lf 68725718556701) (lf 3162371))) (node (node (node (lf 1188989885655097348) (lf 3375413) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 8264866511433774596240) (lf 112713432342661) (lf 15772475619)) (node (node (lf 14161207443) (lf 3211615) (lf 14161207443) (lf 14161207443)) (lf 1053944579064422562) (lf 13758931085) (lf 68726792478765)) (node (node (lf 963870386419851410) (lf 109962706092076) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282405043) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 121508719763613) (lf 103916399599773) (lf 139103053717709) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 3350935) (lf 86321394720901) (lf 86321394720901)) (lf 29140078338083) (lf 14362935495) (lf 13134550210374361710628)) (node (node (lf 29139004465157) (lf 3539301) (lf 29139004465157) (lf 29139004465157)) (lf 1062952877965025420) (lf 123709085524113) (lf 16980484269)) (node (node (lf 119307280507017) (lf 1736788) (lf 119307280507017) (lf 119307280507017)) (lf 1387137825643986964) (lf 1008925627905638552) (lf 2072701)) (node (lf 6375596059) (lf 9298010295745849426076) (lf 12913153249393756520478) (lf 3457297))) (node (node (node (lf 11678236816) (lf 3162443) (lf 11678236816) (lf 11678236816)) (lf 15503515811) (lf 119311039013063) (lf 13208337187768711561254)) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 14698569875) (lf 17114718439)) (node (lf 10404369013426501156891) (lf 105015642841239) (lf 9224371956933029675162) (lf 25636626542)) (node (lf 35736342749209) (lf 140200551833759) (lf 1843297) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2487148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc0b3816d045a256c52e896714420d9c41883d5114625b43da859115252bde26a862895eb1d34579c74f093d1ffe2e183cf0ee91e9626e855b0c5100063de803300e6004c00b8001150e04843f487a50ffe05f42b8856d0a212bae3de810f006a00cc00a8013002e00c40078adb15d52bc63c08aef944e244a576c3ef07e201fa575c93515d3256c49d8953128e08ac0b7816714ba03a4418800d11521efc423835d065a0cbc4a4894f07c22a92573c28100fd2b964ff850e95c70ab416b4ae186260a5256dc089010e00540098ada95bf27fc1af4add85f201fa56dca67128d201e48b880695b329c41b04ad78d721c6256ac6390cd52b4e36b866895a30c6c36f871e847b187c31481eb04792b3e3a183ff07192b3625e84bb0ee11ef63de803312692b2e1428292952b0f4c1b347bd952a1ef40448087002a004c5334ac98dfe1e52563c74b0ee1299e1b08a67108121ce47c8872958b03ac1b54a8b8eae0eba542c45d0e8a150a533c7b5145929463618762906726cc33f4831950e293a3dec0310f7a202e18d82968f7b00d44ad800f0062004400b8013010e043c0b98089006601cc00a800105261ef43238941128e29945428a2114a225b41b5836701d60ef4006894f04fe05e44b5862d10621b1435e849711021e943f481210a5613a42318a8d0ab6299a3dec94112d2251c5328a8b0cd21ae436b82d112da20cc2cf87bd101606c2561c72b0cd12b0639483a8957f0f141b34abd91fe246a55dc325052d2ae621281e908392ade220866a956b09ec1484a5784fa0d241c74973865a0d721b2c31714da0f145108a5706ca09544b94ab387da1d0c3ca4ab186ba2abe4d1865e955b0cfc1b34a5785aa0b5c262806c92af295c4ab896695570f9403f4aa991b623fc4534aa7862e0a5a54ec281153a0fa41c8c72f07212a9613e834907112a8e467891c92870d4c4a14aa185e62a7e0f4807e953b0fa41c4495d82de2566111807e92af164c0d888090f72210c452835f0e4a1442407c7c3101d255647f8832928728844a189fb12ba0a4c4ab8a850d86255441880ff0c5a059c4ac8223050601fa4fdc3c906cd255e4ab89fb06d52a6e52d866a927b24f414b4a99862201fa54ac0311529235e48b88d6952f0cd41b94a858d86167c54282d094cf143c5338966952b0a5c1928952952723243054a918dbe1dca547c4f70a452a36247848d096a114a545c7370e7218f400680eb01852a262cc81b094b71cdc31e8a5b0a492a1e274850e950b06c441988ff10152a0e2f58a818e82150253fc59f0ecd29f63f48a7b92221ffa53cc7210a1d29de1e4836894eb28841b5493d86360c9449e4a678b26299a539c6e50ee50d5e205835714e325fc4314a6f8ab203b40b64a6d862e0a32535c5e90afd29a639a87769387102c4e1880694cf22943dc8809036129964a38a5112bd298e1a0836694c313742474a5f89ba18a252ec55912bd296e076800c94b313e4061483185a2198441888d9921a236252bc55b047205ba52ac7b9114a144a529c3250e2d19ce339877e94a303fc2ac816c949f154c4b14a4d864a1c7233bc6770efd209e13b87ed11f2209a525ca27118d292639c866a948f190c39e4a4586ea290e0a6884b12461fc2520c077092e1f5451fc911110128f61c5838f03e604ea28bc7370a2e19aa51dc40f135e0dd251cc5b70a4528de2e18774946b26f420a49b193621032519c607146321a4466c8cf119928be3038915922a245c4644a2d90c61052515c4f50a852846508892090ab1f0c42a4a298b26083c3034a2792462482472c8e5121a249a512c7510e79288e31c869094430d1450fc343001928760f680bb0271286e2ea8606943313d42a04a17924e213e486884e942b249c458c90d1161284e0f7857e9423248c4304a0f8f862122506c4f50a79282e386862494132104503c9170fe5281635c876294071c9c3b289011403248c48949ff9396211a4fec0ed09f2148a4fdc0ff01f603ac4fcc00d0c7a27d633589f50cd127de2cf876493eb12f422749f3846e01fa4f8c7c509ce27be480872693db13a42cf850c93d70c94111842293d301dc01e87d3121e1f1a4f3c10506d9279603282de8fbb01dc3d987dc93c7166430349e184ce0d624efc25505112776137829093b70c9414749d9872a1d8c163840c93af01fc024829693ab1b6c33449d3864e012414a49d189d21c9a4e7c32f0ece0d6c4e6c9871231272e3df88a893930cbc1ad49c7842a27024e2c9bd081d270e48b88629383103c4dfc765137b218c4ddc917122926e62718624936f13fc39e49b584de0a3a4d9c8d511c3248c47049b186e626be43089ad9246212a4d5c327052e026c38f49a9921a21924d3c1b1035a01640bb8175134b001403b87a312221f523e8c1b1035a01740bb87d10f5300143d3c7a90f4d268e42289a191fe236a4cfc32f06b12676196835893370cb41ad486b8f8621aa4ccc10f06e9265e1f683f707b1265648b88a2932716a42dc849e932301e403d8400931f001424b87a71216220a4c6c5b50ee1262e1e48772931321941968359130f1ee4421498589c60c9c38e4983800a1ecc3d8498181360a424bfc917108125f618d8716906f01dc18587d3121e20da4bdc349071925e6118822100fd25de142829492eb1c8c1b9497381d600324b8c4410a41) (ReplayFast.packedGroup 6 0x243c40a4c298e8a288a598c6db0cdd15160718c288a7f14fc39685448fb323e43ec43ab8dfe2cc460443a587561cd41d24c598dc21c6a62bc6ff0e3931560fc84208b9b067c2e64c5381c62fea628c04d0145313e37d86cf0e35255e3a085eb0a9e255c3cb484990da21244cd45078e42141c32f4c4d82521502625c4e90a193126013866a988f0e341c5812b15cd3116140838a98871c7438f84c10d56127a620c10f02cd30fe376877e987b15dc2ba853c987712ec25b84889873013c0b84c3787d60fa403f4c3597aa1ee41ac4c3387fa0ffc03f479b8092028a3ccc79b0e521e62610cc210cc130c63658aa38c7619a2454c8a915461da2617c4e90a6530b614187090d2130ae023829298532c3c1ad4c27821e1502612c6391811308e19284229843109c2484c1f821e173c2a04c1d8c7218ec3854c1b8d6a0aea60cc2ad05a9305e156825c982b0c9c609c04d0529304627785d10a5d303e032822903a53036487879f0009053e08c814e9817013c14a4c098e7e1bfc3474c078e52301636e87709807150c2a284fb0bf5300618b841c97ff025c012816100a12ff607184e917f70d6c4ff850c97f3149c29484f50ac5281e2cc87649113222424b484181ba16440a98a0710812fde06e8bf58ff2054a5f7c14b0ff32fbc3fc4bf3865a2fc606e835a97df233c423835a97db0cb41bb4beb865e2ef25f4c72d0a412f9e2e1852297cb152c2914be38b5a15fa5f0c5b70aaa14a254fc38f071a0bf454f4bdf8a82120c2a348a391462f2a5eec73b06d92f6e19f836a97b30dac39d852497af1ca41c54bd58e461d9c5e9c7fb0cb92f461dd8366979f013c2464bcd8c6618d44c74bcb8b2214325e4c335081626bc5de4bc7822a04444d249d1885a27425e2c4e917871434451c8a9119e24743b248419082228c5e0c35d177f1c942864b118ece2c442864bbd82320dd25ddc4570cfd2ee613e8a3c861f0c74187807e957b082430548db8ec21fee55e88da8feb24343fa47c38f861fea3eac7d500ed212e50481528f8b212c3e28861081d2ede25a871e976b149c2138476976702d40ce4bb18e6618a425a8520948b081c06b8a44975f215c1ca4bad8dd22df25d5c4b9096e1de2441c883092d2ea6103840e974f281c4514ba589d2142a4e8c62d0cb5240631684e90a1e2744450892312012e8e0978542974318040a64b9f81ba08540a64b7981762de25cec0e3172d29e653c865e9737173c3024b99885a2a1a5cbc593172b10b42894b938e9625ba5c8c215081d2e3e3988668971b04d41c74b8b81ba143a5c4c12f07192e1e192871e970b056c1464b838dd21de25c0c27d07152dfe223866c910b22ec3d6c4970f5a22125bec06b05bd2dee17b8255057d2de60f6819c96ef233c3fc4b758e6218ec4c9877093531114335484393521fd23dcc8430f7224643b34b7387820ac416e4b718c7219a25b7cb4916d52db619f838e96d70a4c334866b097a009c22749f3844a27ca5b4c12f071d2d9e31c874508ba1a525b2caf10ec52d8e19689b096c32bcc3b984bb15e92d7e10a8a350ec52d3e2d68b4e96bb03741b048ad924622b25adc34707c20ea25acc2350646108a5abc3b114c52d560f58b53813a01fa3f2c00501ce1e7c48787e496a3111c2904b4f89ee149a5a6c3c90ee92d2e31c8ab69693112c3354b478bca187a5a2c6fb0d9a1c525a1c6f90c7e1a3a5a0c5e509f614f259fc12b00fd2cf60fc840e9403280442b4b3b89ee1482490c921124620fa59cc31300fd2cde365863b0ccd2cd607e852496670114221848c96631cc43ca4ac98e962b22597c32915312cb6270807e90ff027417a807e8f431e8443f849696570dd41b9811b04ea2ca613989a4964f24443d14b25939a1d8a591c1ef032d2bce3bc87750d9a1b74579424588ba2a1439b86948483090403c8244810f0224043841296431a7c352865a963f07c42be85fa963b13a42984b1b88ee022c2394b1981ba0d6c392850e962f268c1ac4b158e060c4c38e4b13946a1d92588c919114b24344524b0f90861ee448c8764901b203403f8b0d830a0fd41d4480d85562032585c2fd05292c262208666960f13ac2c48510960b1cc43bb4b0388ba151a580c18914b12bfe31e8668800300cc000893495f3220424b4aeb866a0e5a406c3f3074d1efe3df880c95bb0cfc1b447b58f6a228c2874aab8e860e32549c32f06bd29961fc83fb00fd25762f587410f2d255e399854092a30ab41d6494381f21fbe2e184f50a451ece3f784970f66222249fc3e3155524c62ea878086cb0ea41d681ab83d22b72009c30d00fd0006000810f011602240438035010200540098017002200c400789571526043c49d8931035625441b28943127d06ae49d835314ca254c51089fb12da167c0d588090f720a5c452831115d62572498c93112752bae2ad85130b26259a574c3c30ee92b6e1fb838c92af00d44ab895a93870a041f9838892af043c0438035010200540098017002200c40078adb15d2043c4a389570ab205bc4a9822300fe0c4414b4957821e257c4ab89529263270c0d4492f8ab203e40b447bd8e6e148a000c03315f2003c0438aeb0f7a24bc510808915f624cc00088a30f6a218c57e83c7082224c257eca2106cd2bee082836a95f3003c0188017002600d4043808b021e1ef4575893b1527)) (q (ReplayFast.packedGroup 6 0x352e52a876083f705d40fd81ac9a9330dc20f4d478b22271a6a2c4ff068a1cf22b9c1790ae5295652a89189a872464452850a9a8318e44ea4d3f89da143a69ec1d903c2181a0ebc1d7081d23de47b86f48c630cec318888a9a770cf4276888a83af075c1cb4d3985ce220269bc62f0cb534d619a811506e934ce37d87530f2534c644186310f5123d603481d2910b1a7c52046c98d92125c47a46f18de21dfa2d1c8850b4534be1f68aaa9a5b07741cb4d2b89f61cf2694c03902a52c0e3a28b029a4f05f41cb4d2584221eea691c33b0f6134862f589b918661e6268fc4a91111347635382a69a3701ac263486d90de21b42f14d198b9e1e0268bc6d70ee1345626c86249a2713743124d1191f2220a687c20f081d3436173877e9a17160c3034d09894a128c28948c391121e844c1886f0676230c21c48bb913a12a628684a90a1d16963d688bb0b49341e3d188229a0b33f42ef4d0389d61ec2680c1ff081d33fe0ff81e1029933f627585690a1933ee06e89c88ae713ac2c185d30ae533e60f0878099ef076c3c04cf598b6086a679c5d90f012c16582866c99e31bb43484cef911a249a676c0dd19b9337e1e68cde821b00240864ceb89d6160c2864ce9887a199a673c1730b9e15fa672c74d0da21dda671c3d50ee93386163839499bf109420f83eb061d2ece0e98bb3039d337643889c899b729c4206487194e2103a22cc87111f211641ae867b19b322644224cd789a21e844484cd591ae21da669c8df0cbd3346059813a927308541038938999f22b43f84ccd81ae164c28640bf817e1cf2665c42d0cbd332626784cb19812e8608c84e9107e211c4568b7713962e82663c62d0cfd2e8664d8ba10a1933160f781f70afd330e1e68cac9983174c2ec8a408fc30a7431a87e0816313b408880b0997f1b7424f4cbd89da143265dca170efd03be08080ef001932e6353807710f723ec37a47f790f61fda65bc54109f6127a65ac6a71967001441782a6996305f453e8120995f1cdc29e4cad8eea1de43a6874f0dd2127a655c29b134932a6421815297c7015c26787d295f307b405d813e95831ccc2914a8b89c618a2535c4e30e3d27961df89e492471f744624917868e0ab413e825d0e560e3c1c5812b07e601fc024891186320a32487c317083524361568c85093d242e19688b506b624264bf884c920f1d6c2bf49058a7e15043a28460920718ec39e48ff868e0fdc5454821869e208247cc33106661ea2479c4c1097a149a44fc75b113e0ea2478c041014523be27b875b0326169c53548ed8c5e1ec2473c72f1581233e2e985d511121eb440c8983118718c43d8418f869e13e4092818f018522f61a683ac917305c40b3854d027d22d619683748d2f0cb41b946938d261cac34b489f832a0032410c34d001909b660687a91042220c360826c901b0efc406485f8e9e2f8a415c85f1055201642f88048f97217c3e544979186125a03bc8c300ed001646180048f5723e43d544f3921613ca412c90b10491fae48587ea8fcf242c3f34871921621c2409c911102522764888af88f4724443d147cf92221f3a3e0c90f0f811ff648787fc90db243c45e425390da094a0f1c86d03c5008e4368022906b21b441a488d921a22323dbc90d0f6d21e648688789117245c44547db922e1f6a42cc91710b11f8e46787e28faf233c3eb47d3919e1f4a44dc8cf116921f6467887c903b23fc40e481191fe20423efc8ff0fbd024647f80908f5f23fc3d7489991fe239a43dc8ff10f5221e49188868ae7248c2b947e192461f82058c92301611c9e4838726911f2424393488d920a1c9a445c9030e4d1aa647886a8910f23b4354481f91e61aa240ec8ef0d5115ce45c857289e7226c279481b913e13ca40cc89d09e5204e44c84f28967222c2594811911a12ca3f1c88f0965125e443849684a7207c12947e19032094a3efc81d04a51f6e40d825283c7204c0f147d79022078a058c7e3016102463ef80908fa71f8404840778fb601da3e0c7d300ed1eee3eb807680471f0401147b78f6e008a3d7c7bb004500163d780048f571eac002480d868e2032418c83114b92ec62d98bb0848b1d141224c2d8e7e30b25f1c4f717c52cce2ac8b3296e71b545b949c3868e270a653c33506e93296027829299470d0c54a49df85ee277a60dc2fb1835328626f807e993f0fb42114c9d8e8a11743474c9b89d204642984bcf88ba2f3a64cc7ed0fb31f6403b4b278242001459387e88a8b167c2a24a3f8bbe125c51f88be8f471e8c0024c979242272264ac0410519324e1cb885d90da2172648c397107e215e4918856954302745504c8f8c7a0972646c7310d21322e09a838c8f3f0014136879f121e2082644c5eb13df13742a7861e91a716443b047b1924627ba009c321002518de00286370f62217c4694c87855a0e9a642c759074d320e09284ff0185320607287a782fa00143d388009103125c37a8881122223da63fc5410e6e1a4263ec04302dd31ee024879b02e2130c014807098f31d2409b838c98ef1cd43cb4c758af215d43cb4c73977e0d6a638c76518df27341b04c6d8e061c6a635c12f0a7d319e1a383bf18cd31a61a38c678eb20ac41d34c658df61e52631c4b709821c6a630c25904af095c39e4c5f8092059a5d7c92305322eba62ec5dd0bb6290262dc0770fa6) (ReplayFast.packedGroup 6 0x40c39b85269dc3115c2394edf808e11142454ec3850a0e3a748cec3178502ee05d8e909dbb093c13b4edb8de61dfa76cc047052d36fe10785931b7d3b5676a8afc9daf0d0c1b34ed582020dba769c3bb06d13b4606b859f16213b3e06b8ecd8b3e2f0a765c75106820ef41d44ec98b021dd2763cc1b11fd3b1637686929d433a844924ec38e4a2c3c1af4ec1924a3afe4dd87609d7b148c079800c9d7724645284eb985f20aea75bc3e108393ad627480d70b3e1b0c5884eb38baa3a8a758c59111b53abe67987d49b7f36fc3034ead932a312a755c1191bc23a7a74ec34b186e3a72754c3d106dd3a7674e807e9d4f01fc576842303d61e5a752c6ab0e153a8e2cc8209145d3a864dd8a509d3f0cd41bd4e9d82620e3274dcd570ec53a6602682969d2f085c1ca824b05c6269274ac7d91006349a749c7430e9225bc2ea89629d2307b409d4e8f81b200dc0a942a391060a8c3dd4e8d8bce1d543cb4e8b850e0e3a744ca270bb61e02743c02708a502661478099052524ce07180d512653a161078b8d8b3228ba1c8c34b17190e261c883889d0713d42a485b51af91b8e36886e3093d3a060f28b529cff1b7473ec6cd093d39ee3ad849e9cf30be417e825c9a571d543a08d2a89ff13fc05a857e94bf155452f4e7787a2279a73ac6bb0ec539ce28787210cb539c62c385d30c0d34c63178d309cdf04bc3a48e6d8a9a28aa735cbd314a139a62c687649bf30d841ac80cd01be0cc43b287a90ec616342d08df89ccf04ac0b74e6582e2079c0b64e63850a0a540b8816d03ce2ce2730c5eb0e8214f272fc2e705ca19f272ec2850e8e0e2a72dc42d0a1d3966027829695931cfc5644e57809e123a72ac3590e46197a729c7a31071394613187a89c9f099c1854e4d8b8a1b743bb4e49845e392264ec6f90c7e3272725c6f90c7e1a425bec31b16f9392610f807e965b315c7208b2c9c8f08ac2124e4587da1d0c20f841d18ee21fa721c5eb0f25390637f873f0f2607dc3ca4e3f830e15fa71ec4c90e39051e026848a828b05140a3887106b538ee18182949c73097c6fe4e378d7e1d8a20ac215082938d62c88dfa9c6726ec718c5910ec938be1968119177a242c426884f01aa26ec49387630eca1e043bf8569095e1a7c2d14e2d80f60142508c78114222e42715c5dd0f0138a60fa81389c0b0d6c70287649c47046422b8e230a661c943908e2786ee38966bf867e9c4722dc459885511320ddc391867e9c430ddc70fc7250a65292e3c08a4b0c0d38763bf8a1706f1386e08c8457185d38660828a389c2f032c06d87a297bb0f440828bdd147132ee34a868f04de1bb465d86969c2b03e42944cd58cb633542394e0b9822382c3b24e138c7218f41444e118b0a1d92707c7650ec612bc2c288829c1b07d409f4e0b937622ba2e8c5d70ba22902704c899114d35962e78d649c0f0354103884b90960d82702c0c50b02148a701c36106b2380606c88f89bff16dc3114dfd8faa1eec3d188f901920d6a63bc1e703d631da6fdc0dd0eca247c48c8a0f114a31ca6fcc6bb1105228e2748591114528be51787649bef00941494df5804e0a4a15fc06905be0b5435882be9be70c04201475d8932126c320875d0e7936fe6df88c8922b24543b4468191ca1a026f8c0a7023d37be4bf8360938b27143b14ded81fe2f6263bcc770719369e6d385349bd72e3c3bb4de98c7a19ac33486e3089d379e06285249487290c45a4de58a8614f40fa80b3027137066e08b909bc712ec2294de1909e377e4938930980714fc2a18c030e7607dc63c4ddd82e202cc09f4ddb89d214ba6ecc43111f1375e27a85209bab1c8433d4dd381fa1494013816c9ba316b42914dcf88862cd26e6c119177a1c942984dcb8e42198217ac71f0e2a0bd43854dc99722371e4308dc5944e24c26e1c7f9029926be4d788b49b8329c41ad4dbf932a14326a4c9ff17292a666df8d49186e087c54c841c9b7f08bc6dec323084936ee1e48adc9b731d343b94db79136211a6dac0dd121536ce32d8aa99552142a6d8c26706c12e9e103850d174e05326d7c7b1107d333e2988ccf029936b61a18bb89b5708240a64b618dae1dcc5b087310ccd36a625d866e9b4f226c4744d659aca1e4a6cec36b17b20d141a18d9c9b4b18e434a4da3821e173c4824da18e76148a6cfcb931a2d3676225800c9b37223448c4d998406103a6cbc32d01ba2f2c6cac9ff06b532a610a8bf694cf0bf417f8794802b03645338415002a32a26c6c2f71b19364e135835c990f0d346434d91869e06241d44d51977a354464d4d8f81c6242a6c6c25505752ce61938b389b1700dc4d24d8986820ee41b34b1992fe265458c4d8783ce04e26c2c4dd0921360e2ab873b1b0316dc07c85229aff22644284d7d8a4235ee2918d79805a11426bbc5b309b218a26bac0bd027d328631186290bde32826b9c4ef09e2263a15bc2b704b935c61a4834b001935be19b83390f45316619084db18b135b62208d670cd535ae2f58a0c9ad31d641fb874318c9359e39b8524946b28d43b44d658dda19ea6b1c9a112361d8a6b0c9cd06b1295606b859f14aa27da6afc31f078a10926aec65b0e42142a6adc63d13a935661cb80ad1aaf0e541cb86a302fa20144444d5589d616246a9cd430ec9354644d8852957f292455f4d4f826a13f45424d4d8b22))) (q (q (ReplayFast.packedGroup 6 0x3916381807e956739145594ca192f2328280acb93146d404e37f869094e70f5c53950118d461b22807c21502a111c6238865c9c5338a429e45e38c1615a42f1500d8e6e1ae43344e3984ca38e27fcc4f51ff1402e48c8a04a0131ae45b84449820611242945007884e14a2802c26304d9400e36085a29cf718e42238e7b0e793fce142854f1a9e11745a086950c7e190424f8ff3001940064ff8f329f4b0f0c7d24fff8a4200b42914ffd8b5a16fc24f4d798a42148c5668d789ff72c3c1ac4f738c7e1d647b94ff98a9625c27fbc5ab09f63dc27fac74d1e9d3fce21f84d509113fc635c8fc3129d3fbe222800c96cf25ac4b1895b16ce25a27f6c4410a513fae4af893b0b8625b2252c607094a18227f4c7eb02453f9e4b689410ea21b7c3bb49fb867e27ea7f2c3b70ee53f561ea8fd497131d241a38b889fc703544cd4fe189d2038c2864fdf819203644c14fdd823236d27edc15705193f6622b852e9faf2c6449241d180d207427cecf9d06c13f5607b8adc9fa71d443bb4fd18b021d927e7c4f9001922a6454850a9f9b1bbc3644fcb8e66151a7e4c127071d3f1e3a48b889f8b1cac12e4fc38b7a0f0c3bc4caf877a0da234cccaf0d313f062a68a0c9f7f043c2a348338c5a115c41989d09f7b236c4e84fbb860e29027dcc89d060a0c1c3ea4fb7840e2f227dac3bd06cd26f620689bd0ec53ece42c884c9f6317147d7c5b1093d2c5e1338b16936309bc4d84fad9e163ca403f4fab881a26f45284fa994e2266a66dccdb06c1142628487649f4f0a1c1c54c1f924a1dfa5e0c0dd0b2228263b0891f1232283c4528bc0917b28240a642dd877e22f460c83bf055a22f416e834d1f4e06141d283ad154239ec26081ce981b26b451388b5183e1e024a8cc0d0f8d243606e893485bb0efc15682dd117b00244a883bf00d622f44864c1784fe305a7d3c01318313e963a88a368c4316dc3104b7f8dce2dfa7d1c32d177922f6156800912a20efc1a6806b00ca127c49f8a650c8622f43ac81ef101a39e42024fa18886040c2924f9f8ee613043ba4a6994d20db27cec0df11f13e6e504836092a30efc0c6875b104225427ccc0dd0a193e5e0658cbc9f2b0f8c1d244b98e3a12e438b4f9388c2151a7c8cf6f0a4d3e3e17c82d49f1b099447c4ebb930e3aea7c5c6cb0df61c6a7c4c5910a253e1e19284209f0b1b343bc4f8380d20b7a632c75318c93e064ca8bc09eff1b0c1338f7e917b1d6445e4f7f8f722a4a73ec75b031a0ea2642c6b1190939363b98e4d0b6239f27bec6cd0ee5313627e8c4c9ef709ac1364f798fb21fb40914e0192fe26ec1b083591c023c3a5e2c59f17893dde785838b04ba0be42014f758db21b2c24f4c5b98b6086260bc34d0c82305a678c26f19e13dce15886cf0df21ada5fec59317f93dc60c689069edf1cdc3334f6d961211042ac8d669ed72e4c7b4c5ad0ee12e9e06b8ba698ef1d0c63b40b1819602c215bc643056d3ac62c887651b8a244a6f4c69b1d6136b60048de8857f002415f4c2b801636b25f1c20d17c524361a6890c96df30ac5b7439b86760e6a63bc3ff18ed2df63708b7c87571cfc1d547e186761f82058c339016106563ad8194992b0c6464a4f318e5e3cc24e8c69b13a13ba63a18ee89c871d047214ba38e922e8a15bc34d056d33a636c8ce89b03155c6c043918e920e4278bc7491e2d063e076818e9cf71d6473d439b853a0e6a7b3c7290e563d9617c83010d6d18de35086369ec7156c6c24f6187922d825d3c59f174d382631684e908ae10b433f8e090a1d237622b84e90c5a1a6c216865f11aa2374456887d139614cc23b850f021e00c4062816c9ebf0a5c17882889ebb1ec446a4f5b81f60daa7acc8d50cbd1fde3fb81509eaf0cb441f835a9eab0ac41d64f5387763b527a8c4410a491fe63fc8daa9e9f1b543b94dab823236aa7a6c5990ed13d2e3e286969e9301e4024813f02dd3d1e2d385b3093d3d16218826b0cbd36063968d809d73257c27a8962913f18b434d865c832b06541a7800b000e127444f8eb90759375645688e11baa14ca7a1c0f112753d064b58da5850a1d1c6d24f3f8e923cf474e8f2d001a1ce44d44f3d86463a6279dc92d1e7321741ca4f378206003279ac85707293cce06e8e5a9e631cec1c085469e5f283c4684f2d986e31e403f4f2b813201441494f29868e0a041f9838a9e4f0f3c2e287789e4b1cec29e4f23879e2a62600c3cd18013b961918ee49e43035c5cb4f1f8c8209fc3484f1d860a3a52663c69b198d2ee60058bb8910f0a844434f1b8b9e292a78ccd190a8d3c5e27e81350a8d332e34d862d19953c5626782170c153c4e26786089e230efc0c481d097771a6c3168bba9e1f39d47074a49804a009c524836a9e1b10ac218898e9e170e3c0f9838a9e1310b422b869b0c5a3352783cb1f0a8d3c1617f828e9e0710b46ae47db866a18b4139829d04c219fc3ed88e29e0314cc393c89b0e4d3bfe2748ed09dfb226c46e4efb88ae04646d3867a9abb1d9c48c88a511b2357277cc26706bd3bde2d5857e80bf017c0e44ef58e760daa779c3830a8d3bc64dd87649dc72d242258ee30c763bbe2e085af093d3bb62928523084e160446d865a9dd7149429184bb08a13ba614083fd07153ac675889d097730d245dc4ee786323b96020829697030d245c04ee39692) (ReplayFast.packedGroup 6 0xdaa5b6cea112612c0619f874914ae2b7685b836a94fb2b7476b90b6841b08344a949c3808603d46ac4831843a01fa106cb6d1062251c4b5895f14ba15344ad896308ae1754106810f0a6a1f1e45889270f01129622b85d50a6a22c46ef420d92be15344b185d516da25ac52e895b08ae08344b68e85127624c44968925125621744dd889b0ec61d9429a8c110a5e12bc39284a51a5a253a252c0f921a2270c58090cd07ea01fa106c95f0a9a258c5b6896b14ba256c22b8371028229f449d81d50006253a0eac20f0baa115c498832f149624b449589290b2e161c435885d1136233444c8411072e14d4297820d02ea02b439087c68007083c2ea8457068e270c498892d125624a44358a0f10fa226c46688990a6a3044297820d0c0e182425287250e4213c42c084c90822115c1b8814106061f1c03a81d500fe01245da86ed0dde000a5dac457107b277434147c7823e1fa43f6889d0fb21bbc3d0c2e50d05000e24b87a1107a20a43e3830b176a19fc0018277018a097c1af4bb58d361c6436b896880070dc433f826f04ee0e3c001872d00762ed253ec5d506e205040cf8fa5129e24c4197892d1256217444d83970a6a304405681dd02fa29f408f50dd8dde1eca866d0d1154a2b9c10e90cca1a3012411481669ab3059c10e907c9063356441890cf825641ce027905396720a5a418cd59009e14045b69073128e25ac5278e9309d2428449d905302ce031407480f5001a433c4a7832f126242d44968925141e21744ca888b06be0e5c4188ceb095202b40108bcca19f2a9413e89c307ea42b660a807ea0a7013c114821d15ce0e1482950739ab2013c2808b6d12d6293c2ea84e9214224ec839832b06960d241a38d71129e003c07a8931216a434449689250b1e160c42e888b072e02b45e65073871e42b413e907295cf2b9c1c44d598a022db48678d5902c603142ae812f0e92118449d820f0b2643542e7854709ce1434455886b21b7104486cc303052d3c662738f189ab32db486785010aba04bc3a484611ab21cec1a583490a8e173c8688593127535665b690cf0a021574097874908c20e3c6ac827d128e25ac006893b0086083c2c980e302ce2a7c04090d50b9e151c273850d114222ac4528a27101e232c0d8860b094e435e3bf8edb0dde330286ac593041e292a867c5010aba04bc86780e901ea35c43a4838f21a709f400650cf8a021574097874908c2433c39d834b0692151c2e7800d0086059c83a878103f20874496807f10d60a0471d8410a1a30034021816703f2292a867c12f0e920e3c8568d5904fa43360b390cb80860032554c62d085a2aa432f4c1f8c661bbc4458c1ea163167c85850c99b5e267a83cc75120f131ce4bf899518e5303e607807ea18f1fb408f50c58e521dd217bc3f307120bdc1d350c38b62073280ac3010d213f862c98fe09e270f5c80a420d841a3c4a860c1fd04161eea85fc5d51bb53f4e3748fd2a17b0ccc08f4f9d9f3a0d6285dce97081942e610186069d171b5c5b84b6d8e8e3a2c19f828516da05660ac836aa16f03ac07d800ca16b17544988a1516393a2e4a98e8b0a9a156484dc45f050a1d1c34a8739071e3c2c0af89769d1725bc4b38e8b1276426c52785d52141426e142874721361572745c2850e8e3a2c84dc12f21353a2e2ae804f12ee04ac10e8e8b02cd42ce538899ea15b05748564dc79b8e343a850c94712be13a48504b01868e049c5804e8b8e8e03a407a8d711d160032858c0e30a8a1c945e150af83a600bc2e2844ca15b08a454f4d5989fa04d40618b1f1e2d34b66968d58a1570a1419f86411eed419632090648fdf04143f750a981e6041c00650a78312030a852c477163600ea851c12f0a9a374c0064b6f8e720a145b78d70a143038c6df509f805a19aa84ec2852137415c6b8838e966b112c59a509989c2315a84bc12b159d425625c849ea127038c49d50918086013c7754bd397a61d8a847c04302e13e9e6b88fa700194236142838892b308d44ac508b8a4a42260138eeaa10f250437086cf093d42163aa85f10f25028605084e4a1073ec449d5081887e127a373c42d19a91b4e37386d3093d41fe0b58171025a012403f507d845201fa83dc5af206141e61e08772a0ef001447d5075845241ce0b3907181ea03a40064977967225da837c38f071241b682a8d70a0d7110c2924e158b863852523ca47093d41a638a906781421c5a832c2870d29418e03f8c3318f141866198c46a0bf09f4149505d80f6090a82dc9032061416602590589d2f080c74b5059845205c282bc043050a0e248208df71542059a82ac04318fa414e550828ca0a316042cc8523209f03e449d4ec584de1154762504d9cea34e2825cd7119160032824ce8d093d323637f8c8ca08f1bfc3494c8d991a390a79bc0f11e6d2ace3a58ab2a08b1b4433650438db2127a820c285051d40fe2c2826ca07b12bc364447b8a4611ec293503b8c722d246b8873ca073268c33050378eaa40d6818866aa06715248188dd695ef16cc2aa8af68c0713443015031888e127a817c63d0e7940b622386e70cdd40ae2df85ad20531bec24f44498b821122813c7751f3e16b424f50258dfe390a56dc34715b5408e5928358a04316a424f501f8dfe1c5280ec3c3129d406e3ab83470e79406627b849ea02f30cc3cb87950bee)) (q (ReplayFast.packedGroup 6 0x261c4d688650d2e10341378e3a8b0f0f0c2c3507d80062522839c0eb09fa04a40b6804f120918063008780a0bb23e412f8358841b092408d820ca0b312fc0374199874e06641d650518dea220447e84cd0fb940564d68a2706ea368e6d187809fdf083c7d7c59913811a66542845d0d310286050871698ff213449288b50d2e1dfc087826f0dda31fa7d4cde111693b164d688ad144e3b127acc4e909da048265ec0d1197906660f781989eab04b429f4f25952e285c3c049b7869e26da762c697217e3b143c14b0d8ea20f0c074834f031236441d682b105562c340e481cd00d63eba783c34f03123d5424f4ed381ee0d047694ea189da2fea742c08f106d399e4af894701c637ce7d4840e9ba70c1c2094c278e5e0cac39d8c2706e91a66087874506f209bc3c0877f0b9e1bb434c41d181ea07426dfc08b0c15369e3978f249ab306942854cef81c6266a672c77519ca1ccc3a78cafa062149a642c7510ee9300e015845097cf0d046574159869e0562586c1e90809161e0c690c2870f1bb41378692854b01a485741d589fa3c1c061415989fa429a001c96f12a6000c19f8bb5000605640ea874912ce161c4b141d583aa0124001833f02b20a940758127153e05aa152c1d50006010c19f800d14ae055c1b541d580060cfc5da81d5067e1d1c1428f0b12ed07560ac8003067e07541c3874908c63d6c15245878baa0cfc4af8d5912760dac27480c51b7d0a96152848d17ce2a320eac15900060e1c4b3872b067e161c368896b03aa25a2537c69b12b507564ad85d503aa2c0406288a11732257a368c36b01f627d22c3c74912c50e1e0ac83870005129613e8b810c7a11f67bb839f04b90e1e19f8295052d0a96075812702d90a5659c832702562a7c73341d59cca05b459c810f13ba369a001c96712a6000c0ac896d03aa1d1c14282a520de258c0958eb11262257c49289bb0eca281c2c0893b01f214a43de86910d2a117c23e829510fe05c20eac96d12d607544b185d5070e3a1449d438792da0e1c095810f0baa24c4495889b0a6a115c839895a870f3ac44af82f712621cb449290511de107563a4812f18060754230893b009e083c503816f1226247c513886b0f021dfc20885cf0dda0c0c2a0871d0e76441a17bc0f902da05ac86880431ae22a7a001c95305ee056400182a512c624ec2ea820f2142258c2ea8747050a41bc0938dc5118e181c2c0838707163e9c39d8ffe870f181c2c08747050a41bc09589770092055c03f87bd20290bde0ac80030e8e0a94142875f033e41bc4b1810f025642d44af8feb01f2161c7d287bd0e761a446f9838a854b0a143a3812f0722423452b90550019075687480e921f5000e0ac82a50e5a1d2423182f7128e25ac4b1893b1d264284001895b219e013c5378dd302de003455281e921e2090a001c371028207542528003129d0bde15287490e5a05642c38b0d0da2251c4b5896312be18b42748cef009e1ca439783c305ee0e1c1e187750ee632147d84b0d854a1d242318159161a013c87c8969091a2f9e82f8fee961b0564152872d0b0e1b463a490de8b0f03e45f342f78e521cbc586816f05ee41f2152c94702b21b447ac804f20b24174750846312d6258c49d90fd0256083c2ea862d21fe253c1978931149624b4492892b0b2e161c4358a0f10ba222c4668411072e0e54278860902ea0694171808f14820d7c3ea82a504d61e8a87fcf2921e201fa87ec04f21ab295c0b68a6f214703f4006505da0b204bc0ac8f59009e05bc52b90a312be24ec881905d071a1cec2a085cf21a941667ac804f0da2056487c90fb21fa03e42e1905902e2148c39d9101188d43f64a3896b12c6257c31684e921fa33be4a7832f19de24c287ec3470ea20f0c58690729eb305641b8814108c2300c4a38f591d4243f44b14f598da205642308c03128e437c0ac8e15084e43bc4b5895b12c62504316869b0baa099c5808f588da3056436890ff220a118c4b4804f20be123c2468445001a35c4093816f220f027c54f510582b24412851c12f09ea29bc8515105809e04bc0b7910522064172882c04f025e05bc1c683890e7635c4140854116aa3b62881c04f025e05bc5c4910195420a5a87fc15908c2300c4b189471d420dc40a090fda1fa25ac4ad894f03aa24ea87ec96b12b624ec2528003821e000a750c9630baa4282368c1591d421b4287dc12f21d2295c07a800c9d43013c87c905f001a03d47328ea0a1f3049c074816c8da325a40ac84611806437c07c85c31c2a148c56084f70ee21b4481850df92d6258c4ad90df12bd432619790c8a1ef13dc6be4da79776115c6d350f5881e2c0443050f39de22492878c4e1091d300e0978c02a1df03e41eb85c315821dd26acc33f01ee35648738962a1db1bb43c150e98e9204bc60190e702da43a423050eb88821222874c0451ae1439e3a4812f02da05ac04b8a9ea143428449d4d0b8ba6342a872c88d10b542ce859840e82b305644b750e389e2029c29950e180260a3218cc31900fd41760f4905d0805437e49884571256226c85f415982b2259a866c40f081a02341828c5a9d432ce476c4831a1a220c26efc7a3104609da580ca270f01083600e87e482b3254c106833f02b208345808a5d149e17546ac893b145237144634d599faa3ac44b64b01867e2c042ae8bb581fe) (q (ReplayFast.packedGroup 6 0x2504498815d04ca097c49687e5109115ce83e80050a0215344b18fa902361754196875f12763fac07c8ce512d220c43a887771cfe248487a420d84be1e8a002c00512bd007e498892d141e21544cd835906e6083445a4005800a000c4a9896d12923ac400f444d82e2399404e824280e70c3448c401f828216443b2891d119a0a9448c88a51226289c3bf891f10d626b42068d3f05ce01cc3ea87251ade2f2c00f850a861b23644528dcb0a150916196854483a328c44a3409181ee24ea047c93b16e6251a002c95f12a641f4002814114620f541de83d31276253c4a0820f066a371c687886110ce26b442b8a270ae6329c1cb839519e605dc14d829d054204843f487ed113a1e8c3ec805b099a00041838090800b251c002907d0282023c1eb86e51275023e0e88593128224ec1e1894f011e289c498841283a30cb46d681d11f5204743c1894083a31b944a08b671276099c1e1899d129e104c41f4005800a251a039c37316c60dd2002d07d000a000c19686e5127601cc4b185d509d23ea408d811d021e1e0c4a0830d12d2116c6e2883f10c22284463844d0b02163c2c181d1048a253a226c50d0a16181c062842d03f2256c027816888270cb44d68857144e22d41cb8cf30f0202b42b78cb0811f20fc430899b1b3203444d24073a0fa1b9449d832d000a000c0a0860112820c344b480730b02163c2c1808f107e21845d681d1129e272428280d1048b34c4872824483a30c340e882dd161a003402180f500d200bc7e9844c811f43141868969065a000c4d68857116a023c209845b1a62021a22dc0e5086e2b945d64413861a25a4056841303a20e5c4a7441381a2256c21681651156283c4e48c85129d023e2738c0c810f0cb44f88c0c80e725a44a0852b0dca24ec1968c9900e620fc43088751142231c65e82a5010e2134047885903a209144a74087916a021c34b42a58bb242e2122c40f2176267a047c84f124e213442c8cbd065a25a464c89410dca24ec4ad842d172a3c5428580c509ce1e043bf85cf120a04a404781f9048a003412382dd0f46253c757839505c61032122c0430549023e209860b05ce3a12039c32d12d232644a0852b0dca24ec4d688b50d2e01cc46888c9119621ac507899510f232f404385d90406292a043c14102421fa43f687eb0f4621cc138824904e61eec4cf845b042e021c4a7841303a2023c4ad842d08e901ce4d68697116a289c19689691932050412280729933039421b8bad13fe144a122c32d1b5901ce69e826f021e14ac0398d8f04e63c544b5824512b518062958e6712d2099c4ce883f108e261c4d68a271396219445a840f1932180465e4e678a56191c5b385810eea1d3c371877896cf0cb46d68b6710c236644d24b67865a36b44d68a27116a1a5c64c886310d231cc46680e516cd32662068d99060e0c1464c812096cf09bc69e80731b1e09cc78a8b669b5b03447504d8f80e604841388c989a7f085c209808f0c152eb60728d92800b257c0028952964f0a846644a319dae42dc1b74005800a2c9c2ae8a4f128e17545d6893b1a1e28c45144b27a0fa00140a0855312b6251c5d6893b0b26343c430886310d226b45138995119a28a478a85d91a7e25a4216850b0e4a0dcc59383749a7f2b4c6d6873915b92eb61ea8b7381ee0dba5b1cb630a1a2c9e5938f5896c7029c0908b278fda1f64539c2ed0efd0016002895e924307e42c34005800a254a0b2c0d11a7d01ce3d587a30fda048403a80731d5d00160b2907d065a0d4c00180050aba293c3728fa9023624ec186896903a220c64a7893102ba24b4135886b10ba103474b840e83a30f5c02782dd161a00340348b731f6207440c680f5210200ba0aec99f124224c2002d07d02ca0d4c0a0852b0aa60574372893b061a25a4131826b1062001434b884d135a25fc430899b1b320344593400592b625a40a08005133620fc4238987144e272c4328b950c02103a002c32d01a200143d588290fda048403a85d91b32080c13c8a4b10ca18b4282888c906325a41358263116a26b44278861124e242c6cc840d081e034410b87a91a1a1eea372c20f1ccd0c3637283d70ef23ec43a68a7282bb154c295907d02ca000c0a090a102ba0c347628696861b256c4b4842d028226744238987139621946cc840d081e0b9410b8b6282bb0cb46c788b5127621341eb897f06ba267c062894f05ba2c34006804300d20a94017815d106211341868baca1431b948508ec50d2e26744238987139621946878d99081a103c49d82e5042e0f5c3dd87790fd6160465e8120a14322d4762c84d12fe26720b2c16512bd37ae12f82650fc9059683e894112a605942ae8a4f1f52047408d87838f06269641f88611336267420680e504be0c1c18289a48f0717544d688ad144e3b1434b90bf0f0619e44b541658aa6256c295814102ca25a4133842d133a20fc4238987135a272c43288b50d2e3664206830705ca2d8e3ec87ed02423d64068850e82cb1b5c0b28b1f96e225aa0b2c6d70aa619c423090a11336267406280e301ca034449d8ad30c763ec46f583c3129e2d8c137829302ca057c58f4b63865a1a5c5b18f4b109a216474b50a18aa619c423086d7130e4284432816302ca057c687893b163f2b0c334866f1b5a1cdc39c863b0a8e07547d88b1f001a00ac0e550a1907e) (ReplayFast.packedGroup 6 0x4c40c180c2a0972ce474cce9900fd0216042883697031d245c0904a9bef37dc79542cb885a18b442c88d705960e5284dce7f093e25de2dc8770871f154484d4157850a1d1c6fb8d71071e3c2c0ab8976a16b156c0278a6102da04bc23150af8aa237c2855c2f30e39429e02c805b131d36e657985b90b52127c73f8db8a14327cc0b8816b0092049403f5081845a03dc0b84d598cb639cc39187211ab20e5a7afcf5f1be941f6027855b14c241ce2319059809e156c149829705e22ce44f99045825a05ba165c9d10596197a7faca510d86246446c89d0904f41bc0b7828113e511f6316845709d20dc44708a270f6211f46638edb0662209a7e9c96b0d363e9e5ba89689be31d240978ba320de295c27e800d050227cc63e47b58bba176c274889d18ba1fa458d8df10f6a21da3d9c59b0f652c062cd8c5c88fb13a41b888ad16021ec461785dd21790a1e5ed80eb01f61d1c19f8367216e3e9c143864108f93eee3208f5b00193ee623784090ef63ea419f896b0e8e3ee44b68bdb1d0a42ac85b4fb992c60dac06280f7178a24ea7dac59f1a8627da6e9c20b1ba53ea619f85510e9204bc8738a57216d3e364b4836b018a42dc5cc8e09048e228413b8a271db53e061e98ca3216e0da214ac33f12b6156c02784dd091e118c14b874905291b461b590b70c7a1b42047c3d1011d3b9e2a88c6a9d8b1d8c48c88d913a225a2760c4e91fb12dd636b8b7515a53aee1c58f0b167201fc180871c9d5316243b24e098d36382205ac0b5075d3a866238049046e05c270ec025005a3612658c30519610d9642c89bb06c911be23789669a1308443ea4cf1935a289c54b8cf10efd225e43089ad10ae34b4653446f8ef6102428087cb128e387444b896d1a120dbc70e889712da3424237893b1dae03ba74bc335129d11be23788969d0b0d047da4e678056113a71cc0ef127538766a388969b2b25046ca893a912f10243bd88969c2b0b941738e1c9ba31c7438f86ed0d72371e760877e9b8b1b6c38f4dbf8d1a1c626d6c4fd026a150256bc86110c6289c4dd877f0ec21bb456b4d9585ba03ba6c7c8070fe501ce21680730ec135ee26182de9247248c2ef4d3f9e162ce41464d0987aa24ec237c59301ae08546878d3f10d2233410a8d0908dd34fe43288690fea23346df81529a131764525446f8c16342c430886310ca289c4ca87f502a611bc2894a95867e2a52237cd0908dd34f617388369a232ea449d46f1952a2502237c46f0de134366568ff51f61338668688368de313444498891113a1bc43e04897800624d2420c0dd0b222b1446482131b7e2102301c7dd1982225c30147cb942e254a045c5130c16054c0458d0908de134401e87cb112d32c671b8fba995f098c135826d11f203246e04b63937638dc5b149e590c2218c51389bb1de21dfc3b185890b361bbc364826b16c520362cf89c08643203419089e4981b09bc5e5c03105212dce27687b096cf435c3c04b6392fe3bc41ad85891a212cae5f88f8d16b91b5636a82b105ad2c36172883695d310cc2894ae585120a42562c97f1f01285e4af8a170006259c49a8e3512d92abe27487b0942f000c49a896712be285c2c0859312ce0854676894f1276296e3a88ae8946f1c9419883331e661e8c3e4803c942f000c49a896712be03746398863172127c61998dac936338e470149a58d3e220a4a1c5d30f0124be34f877e918f3664463492181ee3aa2463cfb9081921ce4f088678d861ee2424c7330eb61d64657483181fa296a40dc0d11b2a05923c1caaf1339000e001896e8dcb1b0c4e24677935a289c2e588b50a5a1e0221ac43501c21442339cd6f165518061968545183e172c41f8861122626744cd81d90ec61d9400e80d10b12166c1368bcd0492223c42a86968b970cb44d68a270f6219dc34b4583935a289c339869683b3103c86681d919ee285c45a44bb868a2b12209c043052e0a4c18189b0836f18ec82240038006259a0aecebb13c1007e27b8dd08007000c4a940059306206a001c0050006057400f81b708262522226cef50a45104e4b68fef12c628c449d89311da60f444968925129e2504435885d13760cd44ec436599c21d8a0dbc0ff0a9a13d429285230dca12ec1b781bf0b9615d48398bb50e5e0d041a1854107ba00340968ee70485007e0ae8005000606dc00f8946836f251c00284f50a56000c0ae844d02822524196896d1fde24ec07c8583135a104c80a8c0d116a253c027872f0e52043c291892f045206fc0db83648b070cb441f89131c0911364a3854d003f14040a08949065a25b44b18fef003d05760ae80050c0211342c1893b0eef371c4b1444d81fe13d44a185230b5a1b943bb8bb50e5e15040ad844d052d1dde0f585fa8dcb03fc0b8816b00862ed40948a1e8c0300142a689631b8e24ec002815d0b070f542c1415d82ba251a2c1c5c301f228dc3bc87330e9e1d342b9c8f3093d0a966bd8dd682bb057483e832d000a0a944b18fa9021e371c3af850112763fac07c8e1521de2b043ba83c3129e24c4496886b10ba103c1cb81f902e605a40e5804300924162152c1410a5613d44a1893b041e3d2c6878861135a22d443488cd10c625fc4ce899b0492007406280cd0f46148c3f48581054a04820aec141000a140483e854d12c6371c49d8fa9023615cc1e183d7129e))))) (q (q (q (ReplayFast.packedGroup 6 0x18b4165869b085a218c4268925081e10346538edb19ee43043f58f590f6223544e882cd0cbd023e339894f0096252419a8935128e11bc2ff8501052a10d449d808f20e2104c51086d112d21b0c7d58a51138a0c1c18283651226316c431885703ad10d619a880d13ee07f41058913123e26b442b8a2710d62a5c1ca877f081a0b9465c42958ce6253c0258949066a24d44a3846f052a24ec0479071086a104c51044358a0210d214ac935101a27dc14a81f912260d0c51089ad216e010c6208ca68ce7012c4a48673128d1ed62d5849e8ce70e4c49a86730ce229f423785ff101a167c4fb81fd0416244c48f8919144e21ac40788a50efe1e0420682e70fb201dc3ea88c1100623ec37a84950d4a177c2748a03067235bc0c080e10a22006c0d74673868224d44b58a7d052b24d42378501101a167c4fb81fd0416244c48f8919135a289c43588a50efe1e0476d840d0dde0a544b1883720b210d6769895a852b1f542748673086a3172025c935128e11bc19f804b129e3b9c7668fd51f023ea44b58935067e0dc42378963052a2dd47e987b50f02285476047b592d210b422b84e9126a3e34430886310ae22b4513899511ae35646178edb0a1612bc35e87b49f1b10342078305218220947c64ee78ce23ee2766c935128e11bc7668fa912c53b364b5896d126a251c19f846f0a023b3449d80f7052a023c85a8ed39fea441a766c935067e3ed2578c6c10cb5012e4a3846f009625b4143c3bd1b71012e49a89470ef610241438935128e012c53eced31275012e49a8a7d07e60fd403f846f13e6012c766896280970cfc237812f0aa205bc873804b01ee118449d8ee713ee173c5784a7d867e11bc72e833f1f8e258c53e8ecd867e3b3253ec93b077629f27dac46f1d9b13a414a85011d9a3ed406290b5085a441e368896889ff266c4a44405869e06246c883ad05f20ac44bc8405039e40440fb806b09fe127a761c1dd015a3de23a3c7471d85096e12d8644a20b289c3bf51038a9e11820acd09f13e904d609a8158a17b0cd485e8a96a1ff289c0ef878083a3074449a4fd592763f544a3408f811e25020edc40f081a02340ed4cd381a6334a554c69b155142763a3909c9f5b0d1c7d650618e86418263fc74518fd38be7ee8e2e85971a6c1654cd38862334a252c34909493dde1a48f769c171614705438f8ab60e3a81dc7472075405e3a190169fe71d1c7f948338d3620ca808c3bf202134361eb8d0c90370ccc40d4c8d8e8232325e7c553179d3aee1df8eba82630d2c09846d587821b526e7c5591b9d43c602690f095c70ee457150fd8e961dd280dc7432035317e11a8c5e96ff18f45bf4dad8e9236b2842c74121092b6e3a18adaa0cb1d1c83250fb878a0dba7f2c7511fc9300e25f8c029f0325047c08946a1f31d1c4b550f581a243be199835aa1d304dc03f5081840e035c0a650718ab64202607c7650b0227dc49d8917077e43a483883f307ea303a874c34713ee1d9449d8581045a0efc6338e7d21d2127a67eccff19fa29026cac93b077636541b7408f9276023c4a35081809e4202874c06b20e2074a5b4c06900191d862cd86c10ec1140e3a48b68828b0cb406e8dfb133636d441f8847028a26b451385cb0b0621f434b877f0a0619e423b50df8b9e3b027ebc77f084e3f5a83cc6df20f127fe4cd89ff1731435e01c8bf4a19f1ab432250cd9c6e22744418b2b107e261c51388651db6224c20750bf96c610bc58c4c6f94a2099c6374d099a12218443189ad144e26ec77883790efe39d42cd90be9a1310342078e151c352c063618b0103fe271240ac17d0ffa2052449c1ff1a1109de412827689a7224c2694b838b722e0a862c5bd07ae1de2861c913123e22b4513886b1d823b6c3bf840f0dde084462e4f7b91562294507891917e22d743b18a511cea0cc41998f7a9c37084441b4d1d9ff61d94391891911b2197a580c1191f56294470a830712261eec4d68825177a0de419b82789163386c45b88af116221ac4dd8927081a103c3b187650f021dfc76d808d0d3e2c02416c7a90f4e20b41cc82eb1a3941364458a03111a218c492859b12321034826877ea17f0bb444041db83b6316a692c1ff1a4942f61ca90a7849e09e2808c1891d760732638c0dd0b1231c406e85890eca247c48c8a0f114a2fc4583802111f13c1e4cd85050ec93aee2d585bb1e0e1d6424f46b3872a40443b140b9840e2032052c0a50e8e0a1460a8eba814b0cfc1b58b7512d225ac3168db907aa24ec06b83bd129e140426e8a9512820cfc0a0877b030601f4359810b014a02cc05c87290e92258c23184e9217242ec245828b071207dc0f48d130b0216e42d4876f1896127c38a88a111561a743768a270f62203c3c2833b0362176c85350bb959a114a85cc71d0e3e1b3438546b3805a42e205cc07909ba02cc05c838d153e07dc68985b90b521db43b7849f0e7a1acc38a50b989ba011c70e848b0a9e118a669c05904d200dc0118cd29de7060c19f836b018a0d9c20484a501de24ec4fb859f1232229462589630a9e17b470e8dad00192f1619f836b018a0d9c0a0840908ca37dc13e828501de118449d820713ee167c5e28ecf123e24644b184e7101e22943a481ad0a2605cc213866f0cd62cc436c86cb0e6236341ee849f075e179477941839672412c140828e8263) (ReplayFast.packedGroup 6 0x206c6aa82f5115a289c6178ec11db61dfc0ed85dd0dde218c08f87b31de10bd64af804b128e355440d877b081224d4001855112c613a441f88a112260d841ac850b181e0394198859b12821ea40adce371105021e22b84e9085e021c45687b1185e3b0419883330bba1eac8634087907e244c284836080771dec2048935000600ec4b5808702b6156c26e82f50e2a1c7473f8b390b5208943d2415b8096251c3bd8409126a000c4af8087007625ac4b4895b02ae25240ad826712821b7c568897d09c6136437c870100fe127c4f985a90bd21de431183d70aa224ec4b180e313fd056e49a804b128e1dec204800312be00ec0ab894912d2256c216808712d6161c41f8847135a289c4e5869704de0e3c0ad862b0e4211f43a28e4b0d221bb438082f50f0a27cc26c85cf093e16a4311447d88be1a4c34a850b05ea1ca42c0870d0ee1056e1c7804b128e24d43bd84090006257c0438587107e26b401d8157129222d4087869704de289c196896b02b6258c3a28e4b0f62139c48285cf0bca17b43c2849f16721bb425c415b926a012c4a3877b0812000c4af803b02ae25244b4895b085a13a44ff815b21250e3e025894712be24d43bd8409000600ec0ab8949010e161c41f89ad0d2e09bc42389cb144e25a44ad842d12d615444b1845f09d227fc349850b01c61bb43808581127627cc0ad862b0d2a1e1439485cf14161dc20adc04b128e24d43bd84090006257c0438587108a26844b4866121923fc20abc96b21f2055c1c782851cc611f4837408792be00ec4b589690096251c3bd8409126a000c4b6815b12920cb4269826712820c6c12886b90caa193c043865912b6160c02784dd14c236fc1484251865a1d8c4de89c51226246404689ad144e1a5c45a8cf705ca0942043c95f12d200ec4b6877b126a012c4a384090006056c4a4832d09a610b42c1826304d6099c4b5864b12c61d14043883f11aa244c87a865b1cea20a2325c42d09d2355482645838096251c135877b081224d40018551103635544b184e9209a193c3258d310b3635720adc96b02ae0e3c731804f02b5134e196899d1ff620fc4c385890b3626b4513886512321a5c3bf840d1cea0b94440415b92d643e40ab828509a6398c0ad906e89a725ac0ab838f1cc605ac23ec043025e049c22f906500190bd637c870113e6264c3144075a0421de201dc9690096251c3bd8409126a000c338862d09a625b401d89490b0601d402784dd1b0a2b44213894104ce267441f8845135a268445a8661021e1ae438a82f509361bf422989f31c3a05a203ac77b0096251c49a895f0ce218b42c184090006256c2308fd3085a11f43c1807512c508661e0877880eb012c4a3826304d61dec20489350006257c2ff882b107e21844cd90f5081a103c07187a9011a205c41d8e4f00ea0862415c04b128e26b451388b5021e346429f45838812000c4af855b0aa2256c4b18fd308fb10b43c189ff04ce038c4a0893b0dbe431201dc77b081224d400184d312da25a4338803b111e00ec49a86710096257c4a3877b0812000c4ad84611fa610b46f8896311ba115c23e826b04c621d445090a502ca254201dc9350c5a19c4025895f128e1dec20480030ab615444ad89631fa610b422b847d10ea228446a8477163605947a2865f0076098c4a844d392d2257c02589470ef6102449a80030bfe134c4a4860109d2258c2a8882b009e29846c28455084e28542c1883f1226267432a8762942b18b43c1826712820c6c148826f1c4a1a5a415c04b128e1dec2048935000617fc30084e912c6154427684eb09ce0cb44b4862d12b6405434d842d1d8a3fd441f87830d762eb480244d38ce2257c3bd8409126a000c269882b111f013c53084630e9204bc413482b926a012c4a3867112d21dec204800312b611842168ec51fea37c435d896311ba09ac131881b1053355413644d3926a25a4025894712be1dec20480030bfe156c2a8895b12c61a6c2168ec508fa115c6aa86c10d7621d42398b1b113a134a2c3c99f06c2253c06280e3127608b47e185871cfd208e39987590eb6203681885208d031a043bf427784ee220a3dbcc0303951b4636887650b021d8c3608e7514a20cbc3168e69110620943db88d51e8a2034131826d1ae605dc649888e901b235441f8a930cbe031480347b790ae2384513839517763b6c76e46d1865e18b4489891910ae238451387b111b20e545dd8edb09e23d141278dde8d4b0cb441f89131c0a40343b1444d803e16d473f8ac11319012e1a9804b0ef6102449a895f01fe000c2ab86a512da16d422646a5926a0d4c025895f0ef61024001855701fe36743bd84090006155c07f8ef50a46160484881710eca07e430d891f10d610441818dd08ce739fc3b84295895e355a128c7d900ee1fb44148f5904f209444464001866a0e5414e829b10c221944d68ca7217a208c41487a300ee038402c8269086e00043db408f8e92118a025c94700962524047896d052a11bc6dc83bd129e0cd41e9894107aa24ec2ff841310c2374c207840d03fa0c143ee8077118a23f44148435125a215442e90bc886b1dfc3c086f5092a1a9c35285df072a13a48724413866a26b442b8a27152e0e543bf82ed0d4e42f437a882b11f90a562378db9077a253c19a83d312820f5449d89350ce22dd483e896912b6)) (q (ReplayFast.packedGroup 6 0x251c04789350ef61024001803b0aae14042ff8969056e253c0ab8949023e26b45138413194e1e0433b810f0b9e258c75c8904823f0cbc131826b107e218448989c9081e1d8c3b2864f034e047c3f2824d8156222a0abc2b7129e25a44ad896d126a012c4a3877b0812000c01d855706e20e3c126815712c624ec34d86d0856f012c4a3808f12d2099c4a0831b00761dec204893500060bb415b896b1ee63d1c49a803b182e082c0258949128e1dec20480030aae1ef4291872d09ea117c65d42b7809624d44a3877b0812000c01d808f12d2099c4a0831b05da25244b685ff0c5a0bd427382f700120ab4198847d0b023d1c3b282b71226141613789ad0d2d11f649a877b0812000c01d85570a410cc66018451097a0b6217bc04b128e1dec2048935000617fc4b6803b011e25a4133894106360bb44a4862d05ea139c4ad869b0aae082c4b485230a4a3bb42d385b318061ae424f82b105b10bd619685cb1406222c41f8861023e266c0d3840e85db155c48b820b05da0a04794828d0e5a4242176c9f32142432c0b8420b81da428a0ecc441156e20c46b640f9841627f4006408f926a1dec20480030076023c2da81d901f2013c52f822520a5076649a877b0812000c5ba808e81f3012c4a381d912920cb449a803b0ef61024001808f0b6a155c2268db903fa03e44ce87330ea21dac41f8521129e0f6442b8c0306360e5414c82d884a3345c3a8825083b324d401d877b0812000c2ab81d9126a1dec2048003011e2dd4047803b126a1dec20480030b6a155c4fe844d03fa03f439887290ea2003413e8f7684a316d42ab89fd041600342268db91a2e03e41ec874d0e9e2dfc24f420b88960cc20fec5b51af226340adc4f71cfd023e02589470ef6102449a80030bfe25b40478949065a26747fd883f130e25fc4d68a2710ca246408f86970efe103c3b1820b03fa39a42d082ed1109023e04789350ef610241288002811f012c4a3803b0ef6102449a80030bfe023c49d824d1292056c4ce424d800616dc2ab80f90f7a360c1168d8105ee3a840b881270706010c024800d1f5a3dda047c96d0096251c0478949065a26747fd883f130e16342d089ad144e219448c8697116a1e043bf840f0ec60bb40f0869f0499023e01d808f0c8e25b40258947126a1dec20480030aae0e3c4b1845f1b4a25ac28287650b020bd4284894f133e11f441f45098812000c2ab83f507e627cc03f804902de05c41c180c51c76336a17ac4090006155c4fe82f5018a03f466d800d060609f47ed8aa48a0b244c48f8a2710d6283c76d840f1f3a430217acda105e911f63b285a11cd20cbc42b8a27072e0e543c0877f1db6069435386b318ba2a4c5388dd2811f25b4025894712d2023c4a4832d133a3fec41f89870b1a16844d68a2710ca246434b88b50f021dfc2078e7505da0784126c20b1481023e4b4895b12da012c4a389350ef61024001803b0aae0e3c4b181570d36115c047858d0b42093473a8df9107e261c51388650f023b6c206840f011a31721c7ce6f0e9204bc230828520dd0cc607e852885eb155c750872d0a45093634d862d1226247c48c88e1141e236433d8f9d134a227a047c7651a3a3fec489842b08622f5447c86bb1d12220a043ce7b08c100ee043896d00761dec204893516ea000a043c03b0c8e257c02589470ef6102449a80030bfe021c047825112920cb42a2811f12fe26ec4cd90f50ec61d9428280e5111618041268636823f218c4268925023d09462ad81d9809e29845659072811f24d402589470ef61024001895f0076021c022855b0bfe0bd44a4804f14c2417c0068127213a023c4134045808a11147b140878096251c01d895f0ef6102449a80030bfe076439082510096251c4af81d90e461514043824d12b600ec3bd8409126a000c2ff894902ae19c43198461071e191c19887630eca1ae425785890cde1b24441842704ca206c3d441d98096251c4af877b081224d400185ff03b22524196847d0aa21424300888b12d624942c1cd1918fd142619684e7202a20fc4898f0688fb00ec4af804b128e1dec2048935000617fc0ec894912c613a4128c60112d6402412841d98ef6102449a800302ae19c423081d9071f42bc4b141d9926a012c4a3877b0812000c4af808702ae256c01d86470bfe13a485881d90b12166c198876306aa25043648c0f183e0cbc4a7435584ca38dc1668883081a23e444588628663244c48f88ad144e21ac19841d994060d545e1408792b6012c4a3895f0ef6102449a80030bfe076417a8949010e1c8c2a28359107e261c4568a2710ca055c3388edb08c237c44b181db1d810bd6196899d0a8a056e41f8987135a289c432811f8d2e1e043bf82ed03b5021e0ec895b0096251c4af877b081224d4001894902ae19c42308df112c613a422b80872192206c6aa8d53129e166c0ad88ad144e3b04617877f0bba437408f415b8096251c4af877b081224d4001883f12260d841ac8c0f01ca23e40ad894083b3256c02589470076257c3bd8409126a000c2ff90b105ea25ac0ab8949133a261c6a0886503b2250217ac95f0096251c3bd8409126a000c2a88963216217fc17a872306b220fc4c388ad144e2194198cec11db6076a17ac9350096251c3bd8409000617fc4af855112c613a4300894908ae42c4864894f010e) (ReplayFast.packedGroup 6 0x430c3b190cd12821b2434f8fd7166120a62c28632902f0d1c5e846d1916e247c3b281570da11ece06e90be8ebb2f144b646d18ec61d9471b84af0b451a0616e83bf03a640445b446338d8e1afc444408789ea021c7a386318eb2240a043c54909ea375c0438632855316242758bc2828725b401d89690286259c10a82a912921b947f7846f0806251c6ca894f0c62174c5084403842a0cb42078601138a28446e0886104d61b0435d80c9119d0aa60a1896712da25a401d82a9129e11244af84031fde251c49d864b820a2f6a224cd4700750aa601d814312ce08544b6896912b60aa47f7893b0892257c32589470b0e103c50888630ba626ec7008f0f1cea32bc3b14449807638d43ae89468553050c4b3803b04ef37244b14145820e0daa078c82705ba1704035844901e1050e4b4896d007617fc0a1894f04ee257c20189470552252419a82b7177a258c75c854908fa051215bc84d135a213c42c89bb10c2249c1cb8e750ec61d945d487810ade400a154c03b12da25a40a1894f0806251c2ff827712be05043bd8409056e25b40a1894f12d200ec154894708070a54197858705cf103c680840d042220dc17382e31e761dfa154c9690bfe050c4a7827712be00ec0a08409067e0aa41b38afb07b90ade19f83670e9213d42a48bdb1c32041c07983dd1702003413e8f0b080638b487042a98ef60c6c19f836b020e03cc0068bb904fa1cac146825d00a20aa403c840319a22a9213bc96d12b600ec2168a551aaa0adc4a482770c6207fc1088681137a103436086bb10c229045138edb08251a063408413122629443b08e75106e1eb417288c10bbe3c92318c335138a103c360889684ef10b46aa8a55023222c413b8b011a02342215bc95b085a25b401d82b7128e0a542c38ced163234042068211124a338215bc2b70a5625b44ad803b085a295449d8d550c623404207840d04220c0c26986818c5a1a6c7fa88371db6239472f4631807621844318865144e26ec3fa878114a21d8473a89410f5a0f44460836f0bbe031467f42b792da256c01d842d14aa35544b182771a02103c206821106060adc269d04112d50ade34d8ff508ae20dc37982e50d0109de274886110c6215c5138995137618c43c0877f150e29442ee80cb01b620b20a2ce1910c234420a1c5ff12da25a44ad803b04ee252415b89471c5e0cb44b1814512be3ae42a49015107e21844ce899b081e10341358263028607fc1088e151bf90516717842d028a36d406e84d31632206c6aa811504d6098c49287a31ef61e0445f8d04856f00ec4a485ff12da25a41a082b712820ee437e895f0da20db408380f3138a003435c831b15c51bf601d86fd12d90ade1a0803b14a21b947d58913040e07fc1088305144e24ec03b87d90f021dfc1dd88fb11820adc58086f5092a177a15bcff513ce257a13bc96912da256c01d877b04ee251c3d98749066624ec414896b102e257c2a48587056e25022c3ca5104ce3eac48f83050b0e21ac6804817807625b4199893b01ba205c6378940905300ec199893b0a5618b434d804b12820b7440b895f1d7215241984817885a37ec58c858110c62cf43de47b3807609dc4a3896d12b6258c22f87b312be0ccc49d85b7102e25ac4148941050a1ef4349870112f120a652882671f56244c1828587144e38aa40bc03b12c61ecc4af8333127616dc316869b009625041df87bd12f20fcc5be88268f7b0b741df831b102e209c1fa83f300fe138c03288f10f7a073a413c3bf068e319c73e849e902f0efc5be47bd83120032199c3330a11012e133804a81e300340788f108f6710b42748b8b1aaa3dea13bc34712da256c01d814104ee1d744af87a586d6041c079800d04fa37da3aec7491e520d1c01d809912d63fd437ec0b91b2902663a38285013243a213bc37112da256c4b1845f1b1225043618a51122624644708a2711b21e043bf85db0dda09dc4b582850d2509de316869b1db62eec44f86ef0cb609842158276880b3aec20246d19282081c359ce77127518ce41186328cef1b6433342958c6e0a52325c34705e918de10380d519b90a56197886110c6215c513897f13760e5c3c089c90ec61d940ef856f01920a52319c4f51682240c8194387823226b445683868c0326245c845cb81aa242a2c6c20701aa37ca17bc2f70a45161e5288307123e1eec5078e028b071b8438f433384c609ac133820701aa103c431897f13760d6c3b18e751cd20ccc1364509840e035456c840e88fb289c4d68da3194d0e3e6018528870f387c5de43799ffe3af2198c5b714720bde7ff80f100190bd61dd89e685db0eec4a742b789ea16dc51c8dd71ffe03c400684511ae20b743ae41578ad213bc29740f9907e25fc5138582811f13643708d1a80971b0c7354045823226b4882838706f100ee3bd84090096251c49a80030076023c022815712d203e413384dd04a32b444a041578b6a094207cc557089a082c07e85b5128e25a40fe82670e661d343a789410a42127c18d8bb106620aa44f94045926a1dec20480030076155c07c81570882011454d415781f2012c4a3808f126a25a4133811f9282013c40540f992da24d43bd8409000600ec2ab811f18623d1c07c863d0cd21ae43b18913135a055c14787131672089431441578096251c137827d0d2e252208fc96d0096))) (q (q (ReplayFast.packedGroup 6 0x1bb461484610a8e1cac569469f9ef2048c14d87e9072a0cec3d146798c6e11bc4af4001808a0f5449d83bd129e00ec4ad863712ce085403a89690002343c430886510d21fd443c88cd1ce2180420989488c031d245ed80c5020e03cc0a6800d021e295a209ca270efe1e044d68413152e329c34d8edb0cf21bbc13981110c01000602283d512760f4c4a083bd0002253a31bc0451b7218dc5ba80448c6f01141ea893b07a625041de894f00ea00ec0a084091752218451380010b6a13d42a48e830a4212d425e8d77047a187c04e85cf21da1c6a000c03b175221943fa8863132a2184513885712d2081c03a852b12b6257c21680d72102054c28780390e4a13b41ca8397059633e4000829b1d8501d6022803b12c6372403a89668c630414672447190d6343a03acb7512c601d4318428786361b547fe4075808a36e4022803b12b6258c4b48287128e01d44a7847112be16d431b86df131a1d343a7849f09b22b4231bc95b12c625a44a3894f08e2257c197845f081225041ec8267133e20fc4d68857177a0e541cb894905420a740b9863712d643e414290650d261a5479b87010e6e149c4bc87b68c6f099c4cf8845134218b434d889f21923d143628d7280ef0cbc01d895b008a18dc49d83d71282099c859899f03fe084441f8845130e215c51389a110ca0e543bf840d05420a6c1638077113e21ea238c4e9200233ea03ac969050e251c4b1804500ea257c6dc80450ea200ec4ad83c10786250449d8267040e03547038361108e21145bb89a1029a04644a48347131a1ae473f889f09ee43e4512862b08e2198203ac03b12b601142748f331156283c5ae826712820c6c36f83c117061b5403a428792c60a1c318c9671b9200ea1aacde10f8e3732143c04512b600ec4b18141050e253c31885b51b720d541ea89411276081c3d28949066a04645e48bbd060a0c1c427885310b62ddc1ca839702a2053414e81750152362a318c04512d2256c01d896312be36e41ea893b01ae2e64455886b17510a1e14380448c03332478684728bbf081c296c0d5148512be399874d0e9e20321aac3d31959050e06a884a810f0d3c0064045807625b40a18087129201142958355128212bc4a3832d0b1a14b449d895f1d72177c4b38215172228442e98dc10c0227147a58861019203641248a27125e09b22efc32d0a9228e480a80c51ead12be4b68143008a0d544a085a312be14ac75c815710c2289c3bf878110c626ec32387630eca1a7c25785690d91168e4b6803b017224ec6ad89d507a203bc39c836c86ab01142958087129200ec4b6814306aa257c75c85a3128e0cb42ef854912ce085450885d31b8218044e280c901b2097c4c186328bbf0cb480a86a48b47021c4a4896d028600ec022852b06aa257c75c815710c2289c3c085cf10c626ec0a087630eca1ae42c0866916e219bc5618c310e62118481884a58a8e28742bf415780762e442078967040e055a1aac03b12da0bb44a3832d1bf62fc42c4898710ca1122176c03b017224ec6a38c3106aa11244308863135a289c4dd87810ec638dc35c86c70f5a19a457f88c10e7203bc2ef836d1a6a0bb2224cd47081e10340ff8211060a1f643ee88c10c66177c5b243558ace355424f842706631b6433741579276152470c4045810e252401d896d0286256c4b1845f1b92259c717894702ae257c1988941008a218420781f9040e24ec2db81051cee0f4447a8a208663257c01d8dc9186201144308913081e1d8c3b28e37040e1ae436385a30cde159c81842f586820bd2022c387008a115c4b54157807625b4458896b008a2dc44898a04810f25b40a1803b02ae14ac1aa894708922504296895f1d72129449d8087129e0a541978b9112ce15241988a3904fa0d2431e80c504ba0d6c14c8f35107d021e01d896d02860d544a38449128214b44af84a51276055c3a48141068e0b740438f3712ce04d45c8800d10c6112c4dd8fd117f114b659884271632218c492840f081a1dfc0ff82111a7911264b68355128e050c0ab852b12b611244af84a5127618c4296894e8c6300ec2958295065e34045c8840f081a259c108830506ca16dc3ec892511821e042ef8c310ace40ca296c14312b625b40ab852b06aa251c224895f0076129449d8ee31ae23ae43a481410c62021c4b382151722284443188650b9e174c4dd87f50ec61d9471b8e8f095e160444188f91ee2370481880c517f112964b68355128e00ec0a181570e9218dc7f7894f12ce0d1c0434449807611246fd85890b361ecc4318925081e10343c081ff04220c14491435592da050c0ab874900761dec204833f06ce0dac25280ef127602e4854895e82af258c4ad814308be36944b584570076191c4b6875d1056251c6e483550a5a1b44207840d03fe08444168925125624a44dd889b11321d8c3b284af02ae168c350869f0f4220da416cedb106d1b464308863144e26ec3c0877f0ec61d942ed86ef207914b6103840f10c2218c51389bb1de21dfc3b18e690b423f321aacdc906aa1b444358a0f081e10340ff8211060a26c43dd4355840e0354284840f10c2218c4328a2712fe26ec77887f50f020d6c3b18e690b420534296872306a920ae0a1895b12c6117c6d2896b0eba257c01d81410f4b0cfc3d2475d8076191c4b6846f0eba251c6fd85890b36) (ReplayFast.packedGroup 6 0x110c202800c81f300ec4b4896d01de251c2c38941000200842aa8333127603e44a78295065e0b9a07cc5b701e20b741f98f3712f21a02077c96d12d200040108555007603bc4a08bdd1276081c4e2840f0d72218426e831b144e30fc38c40ef92da00040108555007629444898a270dca1e040fc82070b9e24ec26e8620811f0cfc1b5828f020e03cc869402192be11bc4b6808f0002257c323803b06422524077894701ba00847ee899b12c620fc4c3854f144e246407c877f0eca1d8c4b586ef0b12166c36440ef92be023c07785a3128103be047896d12be00ec1908949017203bc4a7833503aa218443189ad10ae26ec65383970eca1d8c2b6859b1a590756190894901de253c19a803b081a0d944268bbd05d903be01d80b9127600041a083bb06da0314077863d15fe075433586b90ace109c3b1891f123221ac4528a8708910c8601d8321129e0cf44a380dd00420cda19ec03b017224ec19f833d1282356c1e880ef06d90cf619f8321007602e449d80010ef60b04779818306d630c4395807d01de0af413e825c864300ec05c893b067a251c01089410db62e3c190402180760084431897f13763bc45958e370b12166c441402180760084207840d089207fc108830518e21eea010c0dd055237ec2cd835510c625fc4ca8b6316ba00845434355881e10340ff8211060a32c43dd891f141e2caa19ec03b00021dec40b8ef312761d2456189630d723bfa0eac63d19d2032e618849e811f257c237896912be25b4000803b0196251c06e8c6f011e258c2a781d51292242c4cd8115107e261c07c8a2710ca25ac76d840d1c36103a0eac08f12c600ec06e8c6f00023fcc4b580b912760cf4207840d03aa07fc108894f192e20b219ec03b01ba218c4f28dee83ab250401d840f081a07e40ff82110f7a20b42c090f2811f00ec06e8c6f128217fc2748e2f216237ec1548949127616047bd8b8b084e023c0ea894f066f33b414a89c9065e07fc108840d107e20dc42b828785c60e520eac8270f7a0fcc4bc40cb92be000426e896912da00ec065852b0a9e07544a480b912760a1c4a086fd07a2253c5be833712d61d1422e8c9d1682127a19bc33512820c6c01d80b90c5a0cdc430886315ae26b442b89bb1a7616242cd8d351d350cde19a803b081a103c6808211105a20dc49682e31e710a1e01d86e514a23eac18281ff0422224c489891f12321f74513886b114a23f43bf8449092a162427586f50c5a280c19b8d6f1c2e0a1a0eac0010a9e14ac4af84dd12d200ec0fe896b0c5a02e449d8f53129e07544a0831b07a20a3c1b7827d01dd075601d8a511f560c1448f886b081e1124449858909d60752143c437160d07f622e8d4f20ca1224247800d087e3a1a065c96d12c613a401d85ff1d9e24ec76a83bb07a2253c4a08a511f560c14489891f12320c1c42b8a2710d61f0c4528781081e34042ed88930fba29ec46288fd03fa05f419e8f97019610d460f859b19f907f6274839907360a8470b8d1e83ab2f0c501833b1c2d06de2ea835482af148403bc43b093d01d639b864106f1011626e90f10479000601d895b0002251c0ab894f065e01144b3821517222184431886510d2215c513897f0fea23341cb839519e61dfc3c08e8f00ee1a9c17585d31992182c03a824b133d01d63d387a90b2e220a022c04500ea36e20abc04500ea055c0db89410ea20a1c3ba41b7808a01d40ab8751036e1dd42d686e30ee506de0008947007601140ab896904ce14247d2893a82af01d40008947008a1dec2048db90f9501d601d8001128e256c0228409036e253c197807512ce08545c8886110ca215c51387f5072e0e54679877f0f023a3c35382eb0ba601dc0ab894119660f5c12585091275055e160829d07b2067c3d34077819202b40a64075808a01dc0ab85b500ea15242578d1680ef00044a381b7129e01dc4b441b7808a055c01d8001128e01d43bd83c31276081c06a81b703fa259c5c888650fea053408786d715a62b0c3378b710e7218f42258461001a28ac28e81d483fb06dc022875102ae16d468b41b78002251c01d8045078624ec06a83c112821d440ab807512d2099c1b0898710ca06dc5c88966836f15240fe4157807600044a3895b008a1dec204895f0f9603740ab894f065e33ec41f8847108a261c42b89cb134221941cb8395036e25041eb893b040e05d45fa840b00720b8c41b41b7929e17fc4a3895f12b61d7c16082a107b2067c7d380dd04ce10b479985130e4213ac33086c50b49055e0228001128e1dec20487cb12be256c01d83c10786250449d8fa7040e0374133842d1c0e0d8458c80370072211c42287f3124a272c4d08f330a2628dc53c872109d6167434d86610d7a0d5c1828d3919fa1e12000c07512b6011401d863712ce0854000867909ea2ab44a4815712d218040db894f066a2ea44308869135a215c513847d119a2a5c1ca83970f021dfc17481730b9e1a9c664885f0c161b8c2c08a690a3a2c120dbc75106821dd41b68ffd0a3e06da0abc631129e000433c8aad129201d427a863712ce256c01d815710c2219451388790f02174c20946318002298a300c5010ebe24ec7f58630800300ec31b8967042a011403a83bd07aa253c49d80010cf213d4687886110ca26b451387f50c02252454b8ca70f021dfc137810f0b9e)) (q (ReplayFast.packedGroup 6 0x3e4a020cc79093e2e0459c84db00c601041b580a3020209021cdc7970f2a17bc722439980ce072a1bcc0d711450d5e3cb87951d1a17bc1ab436d80ce18a42b08365967231421b1c30318a10d5e38186fb12f201fc24f85bb00ce2eca19ec59b06410cde4ae8962866701fc198c18512750c86363876885db0eec49d42e78eae25ba15bcd310cbd09ee19d829d0729097613d825c84ef12fc73341fd865e36bc4e441bd8b023bc2052c08f01ca09941b0408fa0ba1ea201dc43d0661008619f8fc6800300840478277037a16fc57a8ffd00023d3c4a04001811e000401d80a51292008413b85b512ce06dc4b1854b0a023ae42e189390ebe3fac2c081bd1a1e218c40381fd036203142928443056e03544a342b794420db20fec001011e14040528949007600842da8967036e258c2a5875f1fd6343c43089ad144e07f44b5805700b62d9a14ac37306ea09d41398bc684ef000404780a5129200ec13b8967036e258c2a58021037a375c21d8af50ee909de0de8db9004107f64b18eb90d3106f60528949011e1404010875f007607f44a381bd0b1a3faa0dec0a5129207f44a3832d0076023c2808001037a259c6e48dc112c63ae40628be4837b07f44a380a5129200ec0de858d127507f605289490076023c280802100020ef44a7833503fa3ff42da876d0ede259c6e48b9112c63ae4430854b135a215c5138ca7072a1dfc3c0810f05321bb42e782950d6d07f6052894900420ef44a783350076023c280800104ee259c6e48b9112c63ae4430854b0a460de44d68857144e0d8c6538a97072a1e04087826f0532173c0fe42958e56150213bc001011e1554052894900420ef44a7833507aa24ec01d8501175221844d68857144e329c54b8bbd072a1e04087826f12c63ae414c85cf06f2309c0fecfc50a8102960008021011e029422086d70cdd029601080a5127607f4686894083fb07f44b3803b042a008404780a5127625a413b894704ce42cc7d2894e84ef029449d81fd12ce00840478001007637244b1854b0fdd07f6010808f0ebe14040528feb127606f46dc41d58e4619820dec001011e1554010844d037a297a078c3d51559029604780210ebe00ec10380a501e2251c06a8cdd129e07f40ea89411fce3ff463483f500261b520eac969014a03c44a381d5007507f64b480a501e2251c01d820701aa33744a78021078225040eac2670a1103c64b3803b040e067c0788aad067e259c010808f0a02000401d83bd081e21846e48a2712c63ae43a487810b9e36b42a08137032e217c0ea8ffd0eda1cf4321800d215241aa0eacdd706f210ec57a8a4681e3023c000854b0eed03be15086ef10390296010808f000216d42aa84dd14be187c0f581830001023e4af846f011e2dd4010408f92be0084000803b011e252423784dd014a24ec2de80f1128e03bc7ee899d12c6261c2a788650c52187c0fc85e5081639fc10c40f187aa36e2052c001129211bc26e80210076067c10380d701e2251c077832d133a0d5c052883f135a0dcc13784dd0282102410c8e7f182a16a411e40f18076081c000846f09ba00846dc83bd07a6253c4a08335014a07546a8896301e208642058861144e1e14376871481e339fc3b78b46814b153c522811912c5023e4af8021000200ec3bd8409011e02944a38a1709ba03bc5ae883f130e289c43280f1127616f4314861f03f2173c205830321da1c72078c03b12be02944a384090ef6008450b800109ba03bc5ae898710ca21144d0884716ee03740478969040e102c07889630e9207f44b582770292043c26e82191cfe1b7436685e5196d09de316803104321ae461040a592be11bc052895e83ab137410385cf03aa187c431876f04a3102c10cc3030e3d07564ca88070bfe035c2e7861f0b0216e42d48c4b03f606b40d8849f02f2016c34e8a3e81e313a401d8b5d108e272c5c584371f32160406e84a9130e21945bb8021000211941038e072102162c2058113022e34c4864894f01e2250436f821881e3022418289e8814b000426e802100760cfc6dc83d51276081c052408f92be0084000803b0ef610240478947142e1374077850916ba24ec41f89870b7a289c432840f0f0207e42e78d1281df251c4b4826704a1023e4b4895f004203bc49d83d5011d03be01080010076081c06b840f10c2218c43287f5029a11bc0878995144e035c19f84650a9e36e44b1877f077a13a46258a870226253c254858b086e230c377874712d5023e6dc846e8043000401d896d004203bc4b3808f1b92258c7fc8581138d023e01d80ef12ce0854010850112da25a404789470806161c4a4894103aa37242078fef1422258c75c82951276173c749894f05ba36b42a080f107e600341c18c9521d1023e4b6803b01de259c10a80210a0200040ea808f12921b947f781b7128224ec75c8fa1144239da047c08f12820cfc4b680ef12ce00847f786b2811f25b401d80ef12ce08540108a51123e21ac2088303011d075607789670042000401d854b04ed03be000802101de03e60ea855509ba43ac58480f90d963d1a0eac5550e6e18ec7a3897081f33fe45a5846281df17fc010850112da000401d877b081225a407789470b0e250407c8949065a163449d81d5129e0a5415b840f081a340434b8211161907562db855505ba0efc79b8be11582) (q (ReplayFast.packedGroup 6 0x17ac6998755093e13642cf83030432318c2c78c8912b5018e3ab894f0eaa1d0c2f58d330a56167c1b880d7040e018c3cc810f026e1c0c5d3908100fe1c9427587f10fe602042c18857100e26ec205839503f61d9c17186a30891094605c901709c625741fb90250e8617ac699896d038e094424f84fb050e1c945d3810f06aa151a143c96d129e0204295859f06e2081c2c1840b04321ae43b38913123e215c14386308b07167c06b820710c6160c40389bb0b3706c42588766898f13ec81285eb191215fc2308f17032d094605c895d07ee253c80b80810a56071c4b6859f06e2035c10384a104a21c9419d850d115621ac3e1880f0c62102c0a981b1060a00443e84251894225b405c895d07ee253c80b84e3010214ac0e38371040e131c26082510b07167c06b886110c6219442b88070fea0e540fd9081132a14347cb84eb1fd20a8a263c96d12ba0fdc4a7901709c640944b585eb0a56167c1b880d7033e102464489b912b62a8404a858f098e160c21383dd0a2622845d782d88b1f1ae436c8fbd12d1160e06b8207098e0b7c21389410a2622ac4358631060a102a284c0011726035c4a4874712c604645229081066a1fcc4a78995077a3b2462544bf8dba25da1aad1030a8102e62ff81c7000205044a480b91726176c1aa874712c60ef408c894f066a29121aac7410bd64094699909b0b523224230833685e735fc34140b992da02e40e3421189b21bfc25c87990e2a2a8435941df8d7229aa0e3c93b03be00045c9821101ba0bcc25f83550b0231cc43187f31192071c68685a50b0640720e3c5810e86259c2d28fb1202e08540df81c71a66054c20585cf00620c0c30284c901450d5625f82110002077c5c9877514b60f5c1aa85090b0733ec41f8847139603745bb898710ca215c197894112ce258c10a8ca9173e33ac20580890226045c78e4509897e08440ef8a5b06aa33ec423898710ca2ddc563800117261dd4179874300022e4c4b38e7f202e08545cf908509f617c4205810f0dfe1c342bf854708c206d40dc836286ab253410a8354897f24ec0ef82f30b7a2b1c36685a30e86127c25f8c330bce08c44dc444d8b1e2ba2179c21106a600040ef8b931276168c22685b10a120f0c3b7874708121d0424f86fb1a661e542fb840105e61c5a284c00117261692226c35300022e4c204874706db1d0452d8ac70b461b3424f908509f617c42bf87030f2e061c200435599da253a108c211128d0cde27d85f109490846108893a85c307a4200421183be000428441df92da077c22681df066e08444a386ff05c21d0c2808141127637ec2c0835503f208c46768c33129e1d5c1cd43559a42158437a42118422251c170c2e110c625fc7788cfb0b02253c3ab83f706d90b866fd85810b12166c20781f91a26179c26e840d06060d544a08c4f0b06127a108c75d128e08443a18861115a0b844b590df12b51d764a385010282084429585611bf6103c2c081f90deb188c3148a8b0bce1364371c743093e30cc3a9839a8423258c3a185eb05c2103c0ff821085c3218c4bf893b19f61bd44a74211881e08440fc840d0bd611843a18dfb0b0216242cd89b90c4a0d5426c883705c243a42a3873309f61b8a19bc1df066d1c6672084008deb1d5c35244038f22261219bc44d066e24ec204894712921c646da8963021e1d042f5854f12ae15044f787330b761bd420146a1928e2fcc4a443378e8e24ec2f583370dfe409484287310ea6127c61689790d411d1e4b18719928e3f744a4433788c2102429587410bd61b540fc86a10dea251c4a48db5066e043c7e584028deb17ac3ab8ff70dc740a472146d5928e25244ad896b01ba2fcc196883f17ea26b401c803705291a963c987970e0629944bc86a488ef1fdc23b42cb87ee0e2a0efc6fd03be0b2c4b646d18cc210dc3d343bb8db21c52165cd4712ce0cfc3a181411dd20b2c2958c2b1c720daa165c93b0e86258c2f586f520c5077e4b68001127625241dd83d1129e250419a8d47059613a46a88bbd109a21644ca8395072e0a8414e856f03be1b8a165c94f1a8e259c4a48335127610244b187410bd60cdc20187330eaa1d4c3c4849f0b761a8436a89ef12f21b644ad82fd12d232344b584610596151c4268998880717ac36843379a8e259c20183368d4b1a942d589b88dfb3b5449d441389b21b8420946f592f226e408085ab093e1d4c35246e38bc222fc70b88ba8dab1a8426c8aa10e351b4672186fb060210044bc81ef0d42127c27d8ef68d67130431246a58f261bec24f86a18b76345234cc96d1c66259a33cc32f17f518de10380d7035918c606b87c302a6035c10387c3101e42040d681b101063b0a310c4e901ba0cac5fd8581197e1dc2300c95d12cd176e6dc89668b4b393457945a38dba1714563459d811227a22c5c21501ae42046c784948b0f0cfc555450997260f5472690fc897f3a3424f86dd0b722b1a257c4eb0a19010619f8040892b164c0d6447d802227a2201c7530eaa258c49d8403093d0db63a187950df61c0c3cb85ef12ba3a342808141093e24ec1cd897909b20db2237cea9131d11364a38e3512cd112624f84a1148110f608c88bc886b037464d8db71335104e2f78787080b004c38d44038bd60fce26c85bb0f3218943818978820325e42dd89b880c717ac394873312ae) (ReplayFast.packedGroup 6 0xa1c4a783350022071c1ba884d135a21644dd886113b10a1e4a48399050d100e2a48d6a87330e644a0439b933a09946fe43998022257c4b382f5128e071c1cd839912d10e6e19689e1107e26b41ba439992ce00444af85b703f2297c4ad82f5128e071c1bf87410e7e258c4b5845712160e1c06480d9107e2184047840d060a34921bfc7570d4a0c642018a6486e31cc439987550ae619a21aac62d0677109c33043198f2a3a341cd86fb064e0c368218a6a859f268c44f4287850e253c008895f1292259c19a81c70b6e103c1208861128e26b40828bbd12c63ae42a48522858b10f44cd42bf962a3282143c9490022259c0e3895f05ea251c120c9af081d071e4af810f0232258c75c8549150506161358e50824717d471f41178246045c3ca412380d23e3c15f411780d20afc17d82d482030b746c883a707520034155818506323e0a008c001002225ba05cc9630282043c05d8cd1199e07e410383991275018e4bc81010f6a26e202ec843081d010606b89ec8037138438f401180221d0c00081c700c602e45c98967040e006c56486ff1c820ff43c985cf16721bfc2c98b2d12b63a2c4b48f21114a232c71e86048037071c03189670b26035c103801b12c60a1c00d846312c6018c28081410abe25ac0088743038e02e44b3859301ae010402e86b90dae39fc4b48c75189630cc45390f1134227444ad405d92d6006c4b1804100221d0c00081c700c602e45c9819f00ba1e5c4d58c3280bb258c3a185010aea17e42e483ff03ea126c2c389470c420e32020c1c700c602e44b3859301ae081c0008ac71b3e1ae436f89691282312c18283071156229c3e1880f134242040a981b113a2045c23e401b80220dc400081c700c602e45c989670b26035c103852b202e0204020840b10c2218c4328857100e265463987f5092a06c42898947210205cc0ee80ad095a006c09187e90f9e017434f894f07ee3b2a020c001038e067c03180b91726004410c90170a5625ac3a1837112ce164c06b8207060601043c986ed04821b7c36b870d128225a4182862d0c6222ac47585131e42109c4ad804d0916115441e424180221d0c00081c700c602e45c9879707ee253c3c986ed1a660c0c0cf8219202e02044b589670b2610240a0824101ae081c2808773059e127c2b384fb061a043c1bf90810b1634ac3f98b7702ea18ac403899518e606c42898947095a0f4c162430d9502151c2b2847f0e3d0b3e18180810b26035c10384a1096e130c051803102a61fcc5bb8807132a31cc24a81b103f6144c4a3817902ee006c1e98bcd058b250418282cf058a1aa45204041860600040e3806301722e4c008901712ce164c204819f0282090406b82070a0217c42e4849b096e130c63180a30f2200c40a987f318e601044a342198e861dd45638d9f0d9a39fc27d85f10afe1e5c1d08b2300160d2c3228d2a8023071c03180b90a1200045c9819f0a02102409b80110dfe390484285c91672318a008c949038e018c4b3859301ae081c4b58219081621844318865135a201c4ca87f50362054c0088083052a1c946664219838e018c05c85090e8225ac1aa8d330676127c27d800117261e4c38186ed0f2e25244b3859301ae081c20483030432253c20081f30a8e150422a846108fe1c7c35c86df0dae25044b48305060e18b4186884d10a2201c44c89a704e61a0a186c33501ae0dcc14a827304d210dc4d3830d1011086618181c700c602e4284874106aa34cc19d849f09f600045c987930e061e5c204819f026e05041208a6507f6086436f876f0e1a065409c85470a821184241836300e200245724219838e018c05c85090e8200045c983550f2e29941038773077a1b542708218867725ac4a48409038e067c03180b900022e4c284813712ce164c06b82071f3e1b7425b8219081621844318865135a201c4bf87f503621a840a9801101060ef419d4355838e018c2e789670b26081c5198ba88677253c171c335052904de3a08775158e39fc84284fb0be21c0c2bf879707422c8c0c884008173259c34c88631a1d02263a18c330735018e05c81c7033e00040318b93026e071c0cf80b900022e4c0448963097e035c1038e7f21361b8c3b886fb09c6160438d8303050f102c7568862826f02243a18501028216a42f38e8d158e1e4c1ff870d0c3e060c2b04089897e09443a185eb12ba34cc1ff909b0b52131a031c1c701ae081c4b6859f00c6258c2748c4b174e2284455811710ae21ac3e1880f0816054c0d88089002204dc3ab8b11129e0b3c25887d100ba0cec3e6839505c61f0209bc1c7040e25b42cf80d700c6258c62588ab10d6102c18184e901721d0c09b86ff0f2a30cc271871b0d722c4209bc1c7040e25b42cf80d700c6258c62588ab101e06c43e18153002221ac20580890c6e13a45d38113114202e44b5813704a2253c0bc8b11059e12c43e88bcd1a4509463a18d6907ee412209bc96b00c6071c103896d0b3e035c4b18c4b1156203c0d887c302a60044435840b011218dc2748ba7022622842508137129e05e45888bcd059e1ec419d87d0826f018c0e3896d12c613a45d3810f15b602e2031c25101721d0c2f58d330eaa127c10880b90eae253c29581c712da167c1b880d7040e018c6198081026e102c4318583132a2efa09bc1c70172018c3c4896b0e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc41bf8a2c826f24ec06a8963028204dc273873309ee022419384e303be06d430f85cf041a25a4133821903ae256a10cc361108a268441f88ad109614bc234846d0cc5083627183271f160c320ebd0f12132118a09bc1370eaa1d4c7a3849f0a4213645d884bd047a2c5430f8b5514d504de044832709c606d430f8521026e179c21d9029130906d62c08f471ad23e2c4a78f7f12d104de04484e30e86187c2908fff0bce35c482d8451097a29aa05dc743155a30ac1ee875707ee2b6c3ca80bb1d8d026600a80a1026e00444af874b0e861dec0dc8099132e2b243ca902b043102663a59017064e01ec0dc877b067e026410c8ffd0ede1bec38b415b8eca27344e4413792da24ec1038011026b03e47d7896681f314ac4af80f903ae083423040cb81aa0cb43fc40a1819600544a0893b040e2524008895f081202844a3832d01aa04dc4b181191b8502863a5801112be06e449d81350bfe25242048141077a04dc0da894f12c60284232815a83733df4813415b8232081c7db8335060a0dd44298b771b560544069859d0bae05d43eb40a18e96056c2df85ad1ffa39fc5a286fb0141056e3b8815b037106d61b88c311ff904de3a58741026e16b47fe8e7f0df634cc38b85f7167104d610380111292259c2ed81c7026a253c1de852d128d04d61038335147503c608c852c819700540088941129224ec10380cb12d203c44a380d5089204d4423896716ee071c0a640f192da032c4b489410d86005449d80f1129200444af84090282259c0da896b0dfe2614106821108be13742aa8b15047a01fc7a387531c81084637f873f075630243498a650e62299c38c420d8dfe1cfc2f590851a66084424f41b59276259c008895f0812050433881b512b613742aa81d708c6011453084890a3e011c53a41d78e8217ac6448d331e8d06d6338801112ce071c103846508c203e434d8e2304de115c1c387f110c2054420580311c7503e64af89631d72152473040cb802a24ec4a480cb128e03e409ac0d50247266c4c3810590ca343a07cc0d5133620fc4d6832d0022259c0e38374819700444af89411276081c4b680f90d721afc36380cb1862166433790310ace26fc46340f9840e032c078c5990ed211c448f40cb8022257c61880cb00c6259a065c731206d018e008895f01f2256c6188f471292071c078896b00c61cac3968741158619ac4b1903108ae179c2bf81730196253c19a83971f662ef2065c5e711de032c4c28a650f31032e59c86ed0e061c3403f8625012e0a4413780cb0a661c9439082f306ed032e45b88b310aa22641bb87230d05018e008895f01f203c44b58c3100c6032a078cc25204a117a065c95b002225240e3895f0ce21184201896308ae0e1c3f8886102a2102c01883030522299c144406386862bfc31e86d920321cf200ac1050022257c4a080150b86018c35c8ac680c700444af80f1128e0e644b4806312ce085413385c30e961d0c0a080cb129e267c4228987134221943b88e7f09ee048c59c813507fa30cc0eb81b50815075e3a587711cfe13dc4b481b9165a0134270896b08c618b419d848a8373158c6bc41b58e96170c3b88e7f0b4a42142f886ff0e1a217c4b581b9036a227c1b1895a826b39fc3a587950f2e2b24381870d0be225ac231807f0c5a227c330895b084e051a065c01112be170c1e190fc80c700444af874b131a1d2c0448e7f0d9a01ec2f38062802b2504082896d05ea251c00a89690d86099c06587570269032e082894112da00544b480cb042a1b92065c94112da0bd44a382670d86032c09ac94f164a267a065c96d12820bd44a382670d8600444af80cb12c60fdc1a389670e861e5437686ff0e0609444b5897915ee256c1c6869b113e115c0878dd511a9032e1fb8600802b04144b682f5128e00444af80cb002a1cc439987570eaa1d4c4a790310a4e03144e48987201619b2065c01112be17042d780ca802b04144a0896d05ea251c008895f06ae085409a894f041a1ae435f83db12c6005436386bf065e0c1c18282cd0ba2267c517883f130e161442b886503ae29021edcee31ae21d0c27a8ff920761cf448184610c7a003479b8f171f2217c481841358022257c4b682f5128e3b8c10a813512c60db435f837f002b105400a886312fe26ec707828791f20a1a1bfc6c70d7e08541838305059a174443882151c06220c2c28a2e86db08544e2413589ea406c31e800d1e6e04d2106c32f0ec62d7c489891f060e0c1442b886b141e075c4e4899f0faa0364064820c86af259c17a840906da0f6c3a1808906ae08c44c2879113710db64b3874306fd0bd6008864b12bd0416082894112920bd44a3836d08920e644b4444984ce26721b6c9470022257c0cf875f1fd625243a58409107e26b47d2836d129e2fac4b14399833e00443af8feb06e31d2c68b42f58022067c3af8feb0e96338a143c35b0192023a082c287042a25044a4896d020a251c19682f5060e0c143e28375081e0454431897f07310bd620a886312fe26ec4ce899b1c6e097c13280c90f52383a082c01112be085417a894f081e218c4dd810514a225a2082c335042a103c43089ad177a258c3a08857072e05cc0088eb912be04146188ee306e2288439e863d001a266452c443d8d860e6e133889e8733267412f839a850f25244b3896d1282) (ReplayFast.packedGroup 6 0x11744b545d78e0225aa2e8c70912d51696382896a8b471be44b5459d8d0a25aa2c7c64112d50a16142896a8b1b1cfc4b5458b8e8a25aa2c4c67113bd0a2633882888b0f1a4c4b545838d2225aa2b9c69512d515be347896a8a6f1bfc4b5452d8d1625aa284c68912d5131e343896a897f18fc4b544bd8c7225aa231c67108c512c6338870a88c319c423044af865a314a256c6cb0e29069e2c484ae82a3069c0a843378e820cda241c0d91b250ca61858329083d11f6024816888ef0c0438544718a32147c0b8446f879a3d3a236cb0f133511a63dc8cee88770614441431d884a107c18e893e87330ed420a822f1c9224fc1cc4415883e1094194c329127d104e197815c8807138403d871d1d4a006a1f9c3b71d6d0f6e021829687a309f4147411789ea153429140b98172045a1d5c0350f5d05661b783670e7205621ccc31508390e360ba839686ff164c55e4377884a107c1f58b2e86e31ae4213866286db0e5c500876286c71d944148762828708240a14361819243ba1abd0f508dd0cf6027854d0e9204bc86a433b9c6e0cf47548882800713ec29e8b410be2000a18cc32f0f610c3627e81290a8506e657981b90e9a3ff2185c425083a08d449f42f9872e0e540ba817719550bd611a842485e7235c4458f4505990b3e49889251376281a166c4f109de35cc7868af085972eec4d9889e849706d400e8395072e1dfc353824b015232ca15fc1b5003a329c54b83950efe029c1248cb482ab05540598d86857304642e54015802a25ba143d0230e462f4a136c0390426054212dc0d51b55094629b845e8483099c49e423d8b9e376a10acd9b0ecd0846270871c841b1d0c16540738d8601ca0ffc32f13c107861a1836a83bf035c6d541d7873e0be415c41c788a22fa20dac39505d61dfa0cec73f2025052624c849d0dd504d63998520822f38dc7074101804e3d7a07cc7fb0cc502ee0f088b481730a1c1328e02816b0c1420640998db21c7a044c52520f6148a031c34f016901761a58c8a808b092c3cf4015802a01143a1805d152a251c008895f0e96018c1e0894f0ef63c4c49d80d5040e1b7c18d8ac7131a16047fe8967189e34cc26485cf0c0a3cbc4e4405d92da004400a804500ba251c04c820701aa04d416081011382253c2cc875707ee259c1a387430f2a1e5c2e786fb00ba251c008895f1e8e02242f78251071a043c05c87251b85026600a804500ba251c008895f0582050449d8099129e02ec07c8967042a040207cc31b01f21d543a9849f0dc2104c26c871b0f120fca07cc5b7063603e4044823109c626e462787910bce316424f4101865e103c430886310ae25fc4dd8395072e27244cf87650ec6092c35180a90ada036413640f98e8602643cb80f90bde3cdc668897a81f31d0c3ca87030f2e02242db89791d1a17bc03281cb16f20674060838c81770054022805d128e02644a7832f0582004407c8967042a103c430886310ae25fc4dd8395072e27244cf87650ec6092c35180a901b240fa04cc3f70eae0d1c1df88270dc2040202ec7430022257c556833f07a20dac49d80c5020e03cc103800d04fa295c785810f21c200c402e8148808b005402289490022257c3a580630ef63c4c49d83d30b1a251a031cf4f204d01164a480bb008a251c00a831b12c6026403140a1907e26b45de4099865a0464008895f051e0a5c137803106ee2134429897f16ee266c06a893b0132403c4b3409989ba15542db82be80c70cb418d8963023200444af814100c625a47d1890b109a214c06280d9019225fc42c8b7711360d6413187a910020a5c018815103f207fc10a89670bbe24ec2db8681129e0e5c0be85710ade14c2031c6db101626ac337844b00a1011600a89490176258c4b6801112be10240a0806312d20264397873f1cee25ac231893b0142256c08b831b09ba15540228c4f1e8d02861038119002a0b0422b869b1c4609d413980a1040e04641c387f110c205340a8840b018e00e4729830a814310c401b8476813325b400a806312d200444af831b0176026405081179fde259a050c0150022257c18d8099033e10240a080a109ba15546278c571e8e118c02240a1802a00444af831b0132081c4b189490812256c22f80a112d61bfc4c282108143046422b869b070e388c3f8826f17960542031c01112be0c6c36d80a1022e2b0c0318207013102ee4a480150176251c00a81b512ce0c6c10a828f04de3d2a0dac01112be071c2a485eb048216340fc8dff1275045e39887550ea61b4c818866c817725b4008895f0e820c6c07c89671fde0262050c31b1a821b6c3378717205a2bfc38f84410e060a244c084e481330b0449d8d9507a239dc39a8117144100560508015013202ec008895f081206d43a587430ef606e44cb83d90f2e1e5456486fb1ffa2b1c6cf8e7f09ee15f480d825b11fd06d6008895f02820cfc3a18c2b026f42a41b540bb92da02644b18015127625040508409028202ec4a381d712ce24ec06a82070022257c20481370aaa256c22f823d12d60b3c04481b5064e13dc0ef820d05990b3e39887570eaa1d4c4a7849f139221144d08219087a25a210cd0310ced06d6044832709c6077c0da8219059b25a413382cf06c108f61429046843302243a1820d0632179c2bf83f702e6253c1978c911391075e103859906da)) (q (ReplayFast.packedGroup 6 0xcea4e0c7410aa218043c9880d1382188a1ecc2c107b127163c98797138330cc532830105c1137e11b84df0c4d0dc61b88770937f0c1c18287ba937b189431184dd0ac126e62aa89b389ba18a24d8c7d90c4926be2ad8c389357064c1d249a589e2046c29849a3862a0a0c147499987620d9a014c1cd0052073a4cbc27f0019264e1928e5892cf00744b3498d809e15640b849898472108a4c2c2870d7625fc46b89bb06b239546ec8e0e9303136422746a584761f6411384dd00fe175c14185870d4a117a4bdc8210e31150e39d83450a8524562cc891513c523c647888dc92f31d2461b8c451e5925de361876892e31374248496b85062b824b3c6c50d7a259a283c99511ae142c28984eb09da0384283896784c2263a098c00900860f6c3a2829306260a22093c12701d24344098807e814b43d4052416983ea05a24aec5b50ee1255e24784b50919254659c871a929b1bec69985ef080908c6118807e85e312f43358027005a0f6c44b81711cca0bc45a9493d8cce12d438a492b8dae24aa49cc93f074d24be334871705fe3072495c82d077a1dca494c5e70bbd248e59c89d6922f16a4486c5b9093d240611385ed0c4d23fe193840291fb0cfc84b48fb864a310a47cc081052923d631184b70c4d23c661b823b06ed23be42b82f891cb05dc0bc898e91bb107420f8227165d230622f856e8a7b17ac29e48bf8a6e25f245ec2df05ae02540d548bb97fe109245bc54f0c3d22ce113823b00fd22c62f2861e914720b468b4897897a32945b5489389ba123a447c4e30c4d22164d1843c91031c7438f86ab096121ee59c871c90f316647fd431d87660c7420e823b127d20c687c883090e303fc0b8908917b121a62be85fa8fb308ec11387d890ab30c481a484b89ee169c4b8484382ee031c0d644ad8b4612b22efc58d0bbd1b562c584f50da920de19780a106b520b6416883712a520f6486895e90771364314483795ea1b5c3988325176e199a418c2850d1120b60008b928213067c084482b8e8217ac2a8853c90530f24192841c904f089c03f481d89be08ec31342a589ea0a9240bc4e315d91b5622e86d4901b188c04f861e90131d042f58d3282af055c2ff86cd0ee1201e2dc87788ff316d430f84dd0dae1c346bc872d0f251fde26e871e8ae7163c13f85728feb123c24684b5093d1fc62f587928fdf16d43ba47e98c3e18a40f5823b0fb301fc59785d70e391f462ad82390c51086624c821882af15540ab436580f20d923a3c5530e8d0b7611a82dc8777135c1dd45ff8aaa1f422aec5ff0ab915962ff85648abf17fc2af423f8bfe08fa121c5ff048517262ff85c88b8f17fc2e345638bfe158a272c5ff09c917ee2ff85fa8bf317fc2fc46278c4e259a312c62512cd188e31189668c3f187c4b346298c52259a11bc23712cd08ee11d8966844308844b34225844a259a113c22712cd17962f289668b5716ac4b345a98b52259a2d3c5a712cd186630c8966847308e44b346158c2a259a2a4c54912cd15462a889668a9f153c4b3455b8ab6259a309c61312cd186e30d89668c2f185c4b3461d8c3a259a271c4e312cd137e26f896689bb13744b346118c22259a307c60f12cd17b62f689668bdf17bc4b345e98bd2259a2f3c5e712cd17ae2f5896689b313644b345b38b66259a2ddc5bb12cd16e62dc896689ab13544b345b78b6e259a116c22d12cd08c611889668b7b16f44b3460d8c1a259a2abc55712cd16d62da8966846708cc4b345558aaa259a3ebc4c11b511f46399874d0e9e055a2b9c58b08ba15ca3e7cb2f08451b261928c0a887710ec36447cd92b20a045c28a9c862f0c5c1e2841c86170ecc18542bf8b1611746f2415b865e1d940ad8ffb122626b442b8a27057d1f2e83b86f68f8f049c56d47c5809241823dec34b1f9106a602981a88f6f09fc4ed47b58b1e09fc0ce47b3866a1ec23d2c04313b91e863168f5d113d134e19284d2856b0ad403f47898c7a00323c3c4411ada145c29347778b1a14dc3ca476f897a1cf23b6c42d1201147628e836a8ebb088c597474788ba0c323a2c33f1eb5177e29b879287e7152c2ef43118ea20edc1f983e116b6107c1888e8082af3ff40ab473f8e9a12fc2d186b68e470c9436685a30e2d0be613d82f883b315640ec4279952e329c13c81111a0d0cf619e84611cdd04e609c81f303ce108238cc93f07511c2e61b84228e13043c45a470582560e22380cb3f13851bfe141807e82cb05940728d308df3115c6178efd13a10c2e18e830b04460c3a12ec34d0566097216ec3230f35066600582ad05ba066237ac4f50b161cf2372ca730d2d1b8e13f85868c0f176467b86068dab152c29e46d3877a32120a3c4e1028d150e71485428d8f0f2421246bf8e060fbc3cc46b38b3e038c50446a98e4a2c42338c3b1129d11de3388476880719c4201419d833a25aa080c67102011a96614896a8d4733c44b5407580ea25aa350cb4312d51a7e33890b88d333c7c4b546958ce2433a349cfbb12d51a4672e896a8d1f2b544b5468d9d1625aa345cacb12d51a26511896a8d0f2dbc4b54685a11a25aa340d01f12d519de5e7896a8c97415c4b54645a13a25aa320cb0312d518fe6a0896a8c7332744b546379c9625aa318cc5712d518865a5896a8bbf2a144b54283850625aa2edc68d12d509fe13f896a88bb) (ReplayFast.packedGroup 6 0x52c235860a859f25bc478862d083a3adc54c8385070630dc4a7893b059e23fc1978a070b32258c23089131406289c78c45418a9228aa188c2810622129e64f8c7708fe01fa188c31112da24d44a380dd0502129c2c8854108463924778893b11920dfc26488808a8325bc2c88385070630dc47f84611d622f0c77889cd12c5129e4598423070230da1c4c4a712810c464a38281126a15a44a0831107ea0fb41c4431185020c443a18c9f0e963a9c23fc097052d0c4606e8311129e15a44a08f2312760a041c4869f0846027c03f81e703d611fc4b486d7125d11fe2c9832f0c5a099c5498253107e211c4b1831913961d242738b950a8e150423f895a87130c444a78f23127630dc04088ff12b60e244b486d720d230743344569879a300436f88bd19bd0fd61fa88270845012e34d804a8a17016c47245039d9e24ea253c3cb127511de1338ab087ff1aec360843a87eb08ec211438981aa0cbc31682670d360d7c66988ef107d0e06271871d0e3e1aac23b43498b5e24ea095c12b12690cf60f6857e857b0c940e142858bd21892106d0a917b5070e4a9801d02db005449a412b802a254a093c847108a272c4d08e7281d70a14051c01d126a028c00ac0010029028e4ed8952803b007414280a2803b070c4a0841712a608344a7800112de003c0b68969003a049c4ad80a3050204ac4a38267065e412c03c83ff20c203ac6b887011276094c6e7895e84a73f840718ade8257049c4ad841712a600044b788fd0305049e0e1801d041a003c0b689691282105c4a9894f000225bc22b80a304de0a0413e8bbb11c623a446b889b182204ac4a388fd167201fc129804912be049c4198ccb21c6259a129c20b17b504ae5dd88e91136238c46b88eb141e1a6c22b862d04ce0cbc1cd8f4506be1b1435e90e31112260c14e825281c32d3c0a4401d801e14ac231816d082e254c000896f0e8601744ad801d01c241840248d3e81c30a4c6b840a3882e254c000896f13a630cc1c4828f02562ce200ec26f12d2003c4a0841712a600044b784571776238c474899511ae226c0709061064e138c051855712be13a4419842d1732332c76086c50d7a142c871801d04c215a44c740e184de003c5dd88e311ae0cfc6b88381128e010c07082671996257a0b6c2bd05020d240b68225067a1ce46b883810086427c0b34349857a0a0420b8953000225bc1a49061072301e482543498e7226a46b842bd857a105c4a9800112de1d0c3de800d0527010c149416d867a003c29587391ae20e045a480430aba19ac016816c867b105c4a9800112de41840248327052d083620b8953000225bc1a3820d20c20c9c1ed420d9ae2105c4a9800112de1f1c869820c85df00b40b841c38386105c4a9800112de0bbc1a590610092202a0e1c41712a600044b783490f8a070a177c00d0086202a0e1c34904fa2444830419b8bce16a4312412793ba3822051c2370092028c0b887cd038618a2075c73b0e5a311a070c55701fa05b202ec04f0ab6224a022c7a901c2269a010c17902ea290200ccd431c61003e4b1812f0e92066c2a9800f08c20a1452b83910c960032007c33d12c6066c2a6855300ba00841fa8749025e151c2e7800f06960e441778281024e0314075800112b6257c4b7893b128e2b6c1078593129e28a446888c9141e203c4ca8a9303620064022400f92c604bc3a48a57001a258c0978749067a151c021800f0042173c4b1819b0a9a154c02e83f50e9204bc52b800112b6257c4b78adb1866253c83a893b041e28a4464899511a21d14022c95f128e2e74071832f0b26283c42e880f152606c424a8177072a0b24022433d92c60fd43a4812f14ae1cec27e800d008600044b78acf20a5066e4b1833d0336439c0b0910100410cf60108963025e0df4836419b8042258c097816f18fa013c0248d710a060a04142833d00fd017601089630e9204bc2a8805d1ae2140c140828503362a7c03f8705067b07dc2308c6a8337012411b816e80bb258c2a880210e9204bc63e9055046e0df454f402192c61d240978fc70e7600842a88d710a8231f42f6823715cd00864b18b89129e00840978685067a19b41fa800107120a047e3873b0e92017452b8947001a257c4b7800f138624ec10784a7033615042fb8182894f164c071862d04de0cac2a9868708c210b434d8b9d1e622ac445088ab114e22942e7826311c2203c4d088cb0cfa12540d886051642129c472466d92c604bc342838905023f1c39c874900ba0fd452b800113ae154c006896912de11840218f310be227640b3868b1eea19b24ecc04316aa0a5a4ebcfc70e7235c40cd89a912d10fd620b8952833704bc7e386850e7611845d14127a1ce154409784fd024e030c78b81ef0afa21a456d819a87a303b452c42ef8696140c27e8281024d092e4cf824b13910af61a4827d191e0f441778b39063604ac1c483f518620af23e6cc7b0c511c2e21586c519a91a1e527895a882f1f3434383771846105c14b46878d0e1f34024828b0e151c16027855b02dd1a1e3e683770d0e2cbc20b87048f9b1d743e649cd924a3c624e3c5750bf120c6105895e8d23167c778468b805a35c2343c28d0f9a012438546459e821a2c41886450d0e1a4422f8049060243a229ec54909ea1d0429e433b88963e42112c237044a01fa052c9bb014a))) (q (q (ReplayFast.packedGroup 6 0xab44a043d787ae2502037c2c100dd0aee16082ba85b30b644a042db85b62502035c06b12810b5e16b894085bf0b7c4a043dd85820f721efc2c107bd1b3e36789408dc31b844a046df8dbe25021e0c3c112810ee61dc894086370c6c4a043cb879625021dfc3bf12810f161e289408fe31d043f848d18b3e37ea458cae31281224e47c893e90e33bd443848818aa2188a349c7390d2512ae2cf851311562294507891909562a4a43cc0d1190112ae255864f14fd12ae45289191142098c135832f14fe1ec435d86c1095521a603e822320fd0aae155894090bb098c1358cb285ab0b544a047278b161d1c22e857316660032374c16f016605c2304c2390bc7357c4a045b5844a20ea21fc5e30c110f3621f90ba82af16d427a8156863f1ba41e6831f1af6330a297c7270a5d0f4e1e9894090971794311483389ba1f62414c6d91279209e2f58798903f328c4a046db8db62502332c4dd0cc91f862f589c08fa316fc56343e587ca26aa1d9c31f076610823e6c7c70aea189a3bec77d133e056c2c287488f8f13743e847c5866a329c7d983968f7b1d347be477d865a21e23b7c3b30eb608cc2d5818d039e00a4032897a8e93261c48c883f10ae26b419687650ec6329c2ca8d2c8c6f18dc2d1858b0e8b117c2c3473b9ea23fb427b84c1093d1c06587899e8d7f13742ad85e70e3a127c55084c10c511a7e4ea89408d2b096c06a8f9a8d170cbc5fe46858e3a12e433fc4e50137026c14b466d89ba187a332c2250c4d0c862ca83208c970cd41ca415789ba22c40ab44798b6a375c3a085eb141a11e430f460b96622502300c9ad11c225d433f45d988ae22b44708d651d81174e18f89408b5f30cc3cb45718b7e30122b6c3b3128115ae367894c87d316641f442ef891e2a34246809f05dd0fa61078a3486ef0f344a042cb95660c941bb841d07d20b2c61b45698f5204743dd45298a922832285c7330c01140e35e86c5113913e62e9877c89e7080c10b87d4895713b4253c4eb131d03ae075894884630e5c13d88e484430884118449389ba260223bd06709c90f8e29383e30a5111ae141828c8887012c4a443e389ea158a100c3e30751078e10081e288270cd41cb8ce70f01100e2cc8abc87d7110c083852483e315f40f885f887c31c84166438589ea152429143838aaa212a0f1c11521fe17640f1438181fe26321bec049127d0de650e8904867309bc1b9432b86722dca188c82d0edd0be635f88b30c490b3e2a48dd684b30cfc3a1873d0b6a257412c90a90d2a19942934259867e002c12c8a3c857b18f455b427d9156283c5f942418b5a1d3c27b8d78842b16b459d40af815e0464279420d80b2015c19a82f883073b5c854836e81df03bc1cb856d0ae20852077c85b10ae2234489856b0ecd028e37782a11e72207a025c1c301460a0415e81bd009609f4075801d126a09044a788f113f625b419f82cf12c625e403c808112de08344af83c5078e250449d80d70b3e27dc489891f1232246c42b8a27101e23640fd818312d23cfc4ad8ecf14aa0aa43928721085206d43ee8a410c6603ba0c1c6c313a2060c4ad42cf93f625b4106895f09d223c41e38502857b06f44b7804b014609f40e182bd12c627ec4b6820d1d62257a15ec04b03860af44fd896c857b06f44b7804b038603ac051827d067e25e403c820d12be16443b28913144e3b9400687810b9e060c2308f168483012c19f8999038506f60de81c300960fb4414896d057a028c14083f5067e34bc13e801d126a01fc83181e712c6106c10683c712be0de449d41bd83860af423f8c9e8097028c0e182bd00960a0425340899526253a025c01d01d60af40e180a30622257c13e8281126a25bc0258241037a0fd4167832b12da0df44b18eb3011224ec27c8ee300190df65c089790e722d22195c8a30d3e16fc27242cf87ea25bc772800d170213e404484230597027c34f408992da24d44b185631d6624ec79b8c31011106f649a831100960904230895f04fa0fac1c2837d070630dc1c08ee5001a13e4165896d037a158c2a385cf10d23a8c7a180c2837b28ac0de8962859720b445189031ff906f64b785d512da3acc3c0893b124a06f417b42418622257c2208241186e013427081470922152c231424184fa3b64006831112be11041408b8108c6051c74e872b156d012e4af8947050209bc4b482cf009625b41e783cd076e24ec4a0894f01aa099c549883f108e1f843df824112b6104c201869f07ea108c03f84d7041207ac0f28af510be39fc24f87710d3a1604151c1b1035a0164285424181aa099c5498845134220fc42b832f0c5a1a6c1cd8cd308ee1af4255814b91ca0e5a025c62d12de257c140826f0482256c23082a30296012c1c442a384de22cc2118385070630dc1f0808109c6253c165893b01aa0a8c2a0896285470cbc34d862d177623ac4718a0f10ba222c5498397072a13bc2788263030a05d4151849305e50b2e1e585b7128218a436182670a920b2c4b1424188260fd4209832b048224ea209c8ff186d09064b788ff04810cae1da83cb129e104c4a04241881203547598a0712c6247c5c08979141e011c195824106bd0b3e4a3896912be06e4167896c86cb13841b2414b92b6118406a8eb30b3208245c68a0712c63ae42e78e931226247c48e854711c21f0c466810f198e) (ReplayFast.packedGroup 6 0x228c24c854902ae0a9212cc09d1429079e3a7877082ab02744b78259140104f60f38155070a04f21cec5570b690c5634c86e30b16117a12cc2591cfe0c9419b871f12b6136424f87230d360be44b4425984b20e7418a893a874308e4212439d8b7a0f3c7c2431584b20c544a786cd1fc90cde19287f6862b0964366874d1316251c197895d12be038c3b8846f05f225a4133863912b6137447d42f98c762b4a12cce7f093e16e44038f27114623fc1db83c9127625a44a7894704ce0cbc12c82390f8e20ec4ad855712be038c31c42598b72228c4b488070792251c1db894f065e23fc1338f271276128449a80d506be20fc423884510ae272c4d0822104b2257c3b7823084b3201c1db894f1e4e24ec1e485b911fe12844ae85ff12b6251c49a80d5065e096410290d684b3228c4b4894704ce0cbc06a835f108a2684110883f10ae0082110c62f0d7a1972010c395072e0a6c01041e5854208c20cdc3cf13d102760cd809d0bce39fa04ec1e5013a0be440b833683cb066c2d48e7e833711cc12c809d044208e4239819b121a02740f2822105f217bc597807f0e361e445ac4221813a1d2c4ae831503ca22cc1ce82f9044217bc59787f6873b0c5404e81e51166066c239890c862b11cc12cc4d9158e16a424f422185f218a42f5856083cb0c54636409d813a07942dc8ac683cb11cc24f809d0b522b1a04ec09d0e9639fc2f385a90ff219b430f8623101a0cdc4af895b09920e744e2409d88e602742f38cbf013a1834563409d8e96027426484e309ba185c11081e50aae256c19b895f073a09643c9439d8e96345c2ef878d158e0e7435c845712d218b434d86e6866f1e6412cc70d158d08863a185ae83cb1d2c2ef809d09ba118430b84d908e6127c19b809d09b211cc24f874b0c2e138c30e89bd12ba217c38687130f3207bc03f82fd051d0276239874b04421e5c3cc872d0e06027403f82590c320794603857f093d096623983a0813b11cc12c809d08fd08864a9850708e608840088935046e0e86312819b121908862838473044208dc12cc9170c49088623982210c02257a110c50700f61d2c2ef84730dba1b7c24f819b044209644af87ef0742217a12cc74b1322257c3f7847909ee09641ec450788e6245c3a58625138a2a843c6871c88e71b3456384730c2e2d12239c6fb0fe21e6423988dd15d911ce37d874b0fe21e4c3a189490e961fc42ef86fb0d9a25743cc87730f261cac35b839f12be0e747b3874305c2189c26e895b08ae13a42648ac70b7a24ec2c0869d095e251c1e98aa312d210b4316869b0e1611cc283887692a300444a947f18d9a1bec56386cd0bde183c4a8439d8e961fc44b140a592fe02921a3c0dd09d21aa45fd405f869e0d340068347141a03d44a983b500be107a1a3c409068e283407a839d142b28044b7439d8e6a1cbc1ce8796868f283407a834f068e285202fc3b500be24fa50ac043142305c40b385391c190e8e39c8c48873b29941ce805f8746017a505c5d71415283610e8b3907b5282e397873914130a0c2c14a018002254a4fec93f0749266627a854b1ea10f36244848f079a3a1a3fac85b12320e541cb8767053605e40ba899881ef031407b8b97127518c626e86308c9324a44b7450f8e4219242874639885a0d7c55888470e42272c72d40038aa6013c31c858b08ba000c3fa4147828e01fa359c6c304ce1aca039c59100e520be0718db0892f125c41749fb845a24ea496cc9312591ba602486e91e9127ce57c83ad074a07cc6ba49ef8ba627b61bb842485ef24ec7e782f693d33f8c49d49e78b52212a4f2c2ff0521277e677893a8b6f16dc49d49b38aaa20cc4d949dd846624ea46ec23b111d105620a88dc8a7b0d0c81744798a7a152423c846093b3061478749d789c610121f9c4f507e527562e98e588e8f15cc3a3800c93a703ec84747df8ba60c72080c00902011bc6196815c87a71b7c1e987730e6a1bc2138c2710fbd273631486250bca15824e1c5a314a527062eb82830d11026626c8098935715242d382a4934f0cb44a4427d81ba167c13e851293331f74319416582ca0c6228ec51d0cd52656361842d01ba099c0ea8f330e4a1c8481c8ef883ab099c36188ab114e283c4d081d51df120de06e8836882b24fc11d8414931b07fc4a7411d823a0dd2321c42d0c851f46282883e8f970dac07b83dc8c031dec7b587d1093d10c622b832d0c5a1dec13384490f0620fc21889ad11c218041ba867b04e609d408d87ca8c87038c25540ab81562062157c643055e1ada016c51f005a378a067c4ed019e14324a0c5d308491dbe21b80db14f10c7e18f894087670ecc4a042c18ede2502070c2c101c1101620289408ad715ac4a0431d863a25024c0d079128122fe45f8940917b22f44a0430b861625024becd5b128106660cc89408027004c4a04317862e2502237c46f128125ee4be894083af0b040eb4149858205224bacdc512812486490894092cf2a444a0463f8c7e25024a6d0fb128124f66438940832b0b040ca492f98022502488c2c11b19243e55f89409207243c4a0430f861e250247fccc3128123f660c894091e30b0460d480b90162502477caa71281235e536894080cb01944a0406180c22502038c2c100e10ac61588940855f0abc4a042d385a62502375c2c10dd501a60348940855b)) (q (ReplayFast.packedGroup 6 0x10c639a8bd6882b06d474a43cb89fe251a1dcc3c50ba60b521cec72503620e5402b829d05362f1a177c9630ae611742c590b7009e293c33b8e6505de1d1c37f8df486f311dc38a41af89ee155c2d38522803b0de44b4839d103e25b4490893b082a031407f895f003a254c30481af023e256a0d7c59f172a229448c8a06803b0e7440f896d124224ec20a80ff12be167c062834306f225a400e8949081200044b7811f06361ed44ad8461035e253c19a83cb0eda258c2a885eb105614fc39b812d0a1639e420041af86860ee41568757116223f41d686b900a605cc4e881af101e237a20ac1e1073b0e7456e43cb8d3618b4216859f041e38c46f48d551626244c48e86bb0d82215c47088cd11122bac72f8f1502ea1f721ceca2107330c6c1ed437992fa42dc1b587390d3d074e0e9893a86b7253c52e84e906b600744a4435b866a2232179c5d705fa161a166c58112ed0abe2c9859112760abc4b642c18d7a221a157c2af079e1ef2157c3cf1f622bca153ca97121233ba12cc93b0796073211ec54f0bca189a119ceef127508b607f85571b3908565028b1e83ab16c449d41c7876210520e1c8d70ba62dec16a41bd8bca0de42bf419d8b662d420b2c5a312f504be15588b31205044e1ca8397054e05e424b40dd940225bc06e812b022620242a885eb093e1364313861f044a1304381871b1542209a089ca0112de044c0de8948822704ac0978463022601744ad4113825e0374089849f09b2258c0958a0112de00a44b684570d36055c370819d11d6283c0b2807d0e0610120cec69b08ae18b433d86ed06361c6a0b2c2250dc218b426c831b0e361bb433d88e9113605941ce8625047a257a0b2c5b30b76277c4af415784ce22144ce412f81ba044c24f84d9025628044b78537025e20fc4d6869704de067439885df0eee055c35f868082af1a5c1378744825f112437088be822728044b786fb022634cc2f78b39025e12fc31888c0825f28044b7811318ca34cc2f785cf005225b409589630386252419687530df61a74316846300ba256c34d84310ad61b3c15784e30c1e184c03f8f650e6e04bc13982f3115e3b044af88310a4504be5dd8d7f0d2d044e014896d140204ac4b181c3129225bc3a986fb0e561634231805d12b6044c1318273133a33645dd41138d3618b4196869d022620fc42289a11e8a0b343d84113865a1a741ac844904d61b3c35b82990562253c1ca885b11b20b3444640dd940225bc4a985e701ba044c49a801112be169c2aa866c82271374500896f0bce156c58a866481bb28044b785e70eaa1264323805f12be169c09585570c46203404e89c501fa071a04ec5a7151d017e4ad842d0a02027441f88750226031441e80e3127608b42d5812f12c6055c31284c909c6017c500896f01ba1a6c770405f82ca253c3ad805f031a0ed438c416583fe0f2c2e983a082af16ac2f3857d12de073450083cb076a2632097c5e51101044e450883f12b610b4014896d13922e644a78963022624d44ca801112a6144c160859f1275044e27d85e50aa2241409784fe813b256c216802912da027449a81130b0216ac49d80e302ae05944b78a01061612ac4a7416592b6044c2d5893b01c6027449a85770af20374230869b0c5a20ac4b185d913fe1d0c4a4415781c61b0c133882f03aa211428889a11b95044e04e8935115a044c4a78157047205941cc893a82cb00a44b680e302ca173c2f289631d8227fc07541658c4a138c49f86b30765055e3ad802912da28044b785e701ba1f8434d862d12c613a42ec872d0e863dc44a4893b02ab167c2574113813a24d41978113140225bc3aa80dd0fc218b4557896282270cbc04e8935022607fc1ad85d301c624ec1e58e468227027449a8239130e246442389cb005225b421685670ec2055431185e50225055621685510227258c2748165173103763aa8928813b215c4d6842d0ace00a44b68995002203744a9804b12920cb413e893b04660b042d583cb129e272469a83970d2e0e5440d884502e605f412781cf10021ea40298185006e1eba014c09d12de05543a785a91146096447f8b4d02ae00a449a8969128e257c1338215129e33ec41f8847108a215c51389cb1342044c4ad8f331996139c20980ea822700a449a815712be05543a785a904b22d344a38215129e33ec42389cb107e20f445189690ace137408988330c5a0c64274839b12c5044e23288ad065e18a4312854f0b9e258c2748a87163a044c254845b11da230a093c127108e21144e589a10a1e19821cdc5e5116d0a1606b80d5128900a612c823900520f3c142408992d2258c784895a805300a42a881550b5209643e3874f169a055c47f88a3127625a44a3896312b6257c13380e3173222ac10a8a0f01110d562f48a12850b09640aa85a90ef2109459787130509085612c83b7082900a60aa85a91146096447f874f169a055c11c87c713ce188c2f48b2f093218a4271857d005224ec4b4894712c6256c4af826701c62e644558425141e0edc0444029879e073c014806e82af09640aa85a91146055c3e385570481055e0ab825902aa1d3c3f783b70ffe24ec4ae86b90b522d3447f88a3126a25a44a3894f12c6099c06a8a93108a26841cd895b0aaa26e410a835510650e6e06a8267152621144d0839b057203aa0abc1550b52) (q (ReplayFast.packedGroup 6 0x24d41338694828f134c2d1849f0a12176c2ce84f70d9211ec39e80b7021200241a84139800e0f241e783b7026a00a409c845d063d04e609a8b870e1e001c3b586dd0bae168c14288a30052051c1c88e59093e01fc2af858b09f617cc09c84a4850b0a142d685bf0e46127a142c68d000e0f242c083cf06ee0edc09a80290576162c22e82c70aa624d44b4895f129e251c104828519f60cbc133867917ea2b1442384e700621fcc46489cb029a144c08784270c82122c2e784aa858f30f461d85c88577001c1e483cf076e0c7c0144257893a01f415d83e4800f0b1c3a78773000e04d41928425083a07a41e6871d090225ac12b43cd8bae176c856425789c21c4c55c807e828f1224743848e827343a432041338b1e095a003c007026a0a0c82583251571001e163874f0eea15d42bb8773093206e409a8b610052161c2eb870f0e1a0f3426986c90abe190409c80070266114c0a3431f92be258c4a7868b128d0b1e09a87bd093e135c36e8b86826b0c7c09a8240856f1b142cb805b08562042120c947079206e209ac68d063e00a44b4895b03720edc1bb83cf129e099c19780eb064a1c8c7fe8135056e090424c874f0ee21ae4163835f018a2d3c22883ab804e0a5a163c567107e211442b8a2712aa192c1cb820d04f60a8414d817302ee05d41688f0d10be173c3c28d3920a2165c40842418e463ff40dc83b7129e0c94197837704ce0f3c0148e7f093e2e1c38b84a1096a1bb429380c506be20fc4228857144e192c1cb820d04f61e14150829b02ee05e44728cc11e1a0eaa09ac7231ffa1a341208e7f093e2e1c3b884b502690ade39984f70a2a19ca01ac83f108e211442b89a10c960e5c13d8221053605dc0ba81791e1a198c36282c7056e140c01a8be28e17215c51381b50c9609ec3bf82a10f4623da1b8c5ad06e22d3a2e2c3250e0d0c7e18f895b0e161712086c49d031a065438c83ad045e0aec08681cc8e171264346802912d2257c0758325065a049c5c3870b09ca1c5404f89ec824f0cb4192802912be10b436f8715079e049c383883c824f1b7c13386b9024e25ca38ac26701c62b7c5cb45c5928e012c1e483250b8a1b1c5ff841d03d225ac742840683a3251c1e481d08e170f3c0ea87788e0f08ac21245c5864a0f246dd8be70d8e29dc20e8a0b03d2101a18fc723063e127c1e486dd17562e1a18fc95b128e257c3468969093e0c7c01486dd0b8a2e744558a0f105d17161e785c50ef11c0e2c08593079e1de2281c7d51482140c69b46d38a6e161a26dc4f50a9217a423985df12090f0e1fc83fb00fe0fdc173894916721bfc4ad83c320d239fc36b86df12d21a6c2c6869f0aea17c4369845f128e161c3e884488787256c1fb894900520fe41fd807f0c3214dc300861d08c21a6c4b488a316c224ac36b8ffd0786251c38f895f065a136c0718bfd093e242c4b185771f7d1bfe1fd8b3907f23a6237dc55308c51b9e2ab904f0b6e148a1bccb0906f1045e82781168dc709d467a46d586922a3a2fdc3f70ced0ab61c182ad033206341d643f3935a22b471042bf89ea0fcc36a82bf03ea007c2fd46e18bde01fa35fc62f0ced0f6630e871a833f067c1ec43dd833e0f7211fc19f047d090e0cf82428b93067c2e443df833e0f7a085c19f021501c60cf807080db067c0364197833e065a0e4c1c91275073e0e7893a8397072c49d41cd839a24ea1ebc3d7127516ee2dd893a8b5716ac49d421d843a24ea10fc21f12750196032893a837f06fc49d406980d224ea07ac0f51275040e081893a8383070449d41c5838a24ea117c22f127508a6114893a845708ac49d45c38b8624ea1e1c3c312750ed61da893a87ab0f5449d43cf879e24ea1e3c3c7127503a6074893a80cf019c49d406b80d624ea2e0c5c1127517162e2893a831b063449d41bb837624ea0c3c187127506ce0d9893a8317062c49d4189831224ea203c77b080d17ee3bd85fa89631dec25845fd8ef617f2359c79d12dd1a7e3c9896e8d031e5c4b746778f2a25ba336c79912dd17be2f7896e8b4b16944b745f58bea25ba332c70712dd0fe61fc896e87f70fec4b743f187e225ba1f7c3ef12dd0ff61fe896e8be317c44b745f78bee25ba2e8c5d112dd0f9e1f3896e87db0fb44b746398f1e25ba318c78b12dd18be381896e8c3b1bec4b745378a6e25ba30cc78d12dd18063c8896e87ef0fdc4b7458d8b1a25ba2ffc75512dd17ae3a9896e8bd31d044b745e78e8625ba2efc54b1431176607188788b7b099c42e44778b2611da2dcc55b0cc9150e39785428b6b1d6c4db4327864e08420ccc34d033116c625e89a889bf156c26f45af954222f22d4c31b12e9006e193801a8b371b6c56145738d9a1cfa2b5c2e9214d1446396860f0c2635f209fd0a911e502fe09f8d75017d143e2c085a7139e038c4af42eb85d632d2285c5a10b35141e2f3896e8957132430244a9835a06c402c88e489370a5c1b580271441079619a891910b60f141e389770c9624ec2d081e4892f25642a6820b20fd11e613388671339092e5138857065e092a23bc0d7041206c2111c55b09ba08e43e6421989360862030c52b08ca013c3438e59165e088c822401380f2004c03082de85cb0dcc17284f2877f162416c4383877e24ea0cec3830aaa110459b849f04321cdc0ce44738bd625ba237c3250741) (ReplayFast.packedGroup 6 0xd2c0fa84730275143e02f861e8a1317bc2dc4479864a11e2281c9dd07ce0ed420f42ad869a0ab2270c22f0e31131e1068476898b1d3c7b442f5965e0bd2260c32507c912ae1e3822b083e0ff421244a58c0218920f8c2e70cda19dc2f481f08933170403581d286670ccc38c44798a6e1c7425c84e3067911a6117807e80db13140364453847636f21fec32307210fde1fe838a871f0dbc4e981bf1b410cc617383fb0661084617383f904210cc61c1833107510d1e032807e867b16341c8814704790c7e39c89a914410c762a885ef1ea90ade26582b685f711cc34042dd8be2158a15fc56f018e117a11ec5370ced084615583a6840f0d0c14441558b6e15244ee838f03a5051602f871681d70f7c038893f09c60b72063c4730bd21a7a056c4730bd214a202fc4c10052017c843849f1eea1a7435786ab0d5a1ac44b480eb028a251c0aa8953015a0d041088949047a256c17d869f0b9e1844306847312c60c742db873d09ce0afc5da869b0c5a24d41038cd30232388c77d8ccf04e609d437b80c720ed0c764af85cd09320bb404889f302d50bee11e895b0982017c24f86af0d5603ac0568211129205144a38341005225b47ba89690d7216042c685e90d3618b44b182fb12be10b42748db285f7160422b8bb5126a0e1c4898766847b130402f849f0d5603ac05684dd05f608f433642fb87f621ea11ec5ef10f508462f385fa815b253c05684dd0d721604014896d00be3dd44b4815512a61d9c48f886b122626b407584c1093e1aac357804b057e21ec4a4871d0c5a01f42f78335152e0c0c3d985b901de0dd413a840b126a12640578d24815b1ae42c0802912da017c7ba8969210e1d9c48c88d91226215c4d680eb0982127c35586af0d3a256c02582bf12921a6c316889f066a2bac32d826104d203bc1ba80ad0856263a0aac22305f60516075802912da017c7ba89690982127c35586af210e1ae42c080dd04ce088c61a895b0d360afa075c02912da017c7ba8969210e16045008223004e251c23c833d01d5017e02f8a01044608f40138969028a251a02fc5ab0af215d4014896d0d72017c4a482110bce1204340894707ee143c4a7405f805225b42d3895f0b5615e42ba86b90b02017c4b185e90d3e1204234894680bf15e42ba81550cda017c34f41558b4e257c27485ab005225b42408155128d017e2d3895f0af215d430c831d0db625a418f822308a6017c3048946863f037424c801d128d0c762d3895f09d216ac2c0831d095e251a18ec579093a00a426086eb047a280432485a712be12642ba84810cda1a7c395831d09ba42ac2dc431d826227d211ec223005225b435c85811eea169c2d5895f047a0bee0138946847b038c3dc822d9336110a111c02912da1ae42c084dd020e251c1168f75033a15d42bc857b0446257c41e8935139e0d1c4a789630a9e08f440e8901116624fc597871d05f60ebc39c89a9104108b6014896d020e251c35c8581045a169c0a48223107a174c4e7831d129d08b6260849f0d560b1a0a2c5a700be257a013c0270c121304014832507ca05142e6831f0d9612220a2c029045a0522013c02709821ae42c0814512be169c1a28f75126a25a44ad849f0096421c0c1862d0d361a744a483b10ece253c4898919066a26b442b88d906ea09ec077865b02223c321a2c02912d905162408145064a0a5c5248240828b009c0a28a6f12d1051635c8581005225b44b48f0312b5041e24082c6804f041c24084c100520c9416383e50e3a173430d849d0bc61bac11682970d1e009c1204107820e0d14079836a820f041c39787b7028a0032083c4a50d5a1abc36584810956160c163845f0a9213d4099800d020e422c55d44ab8d42129626084898b4e127a240c6ab0052130424486eb093e169c4af848109321c3c11644818096252426086ab093e169c4af85ab0aee15e42ba802909121bac3878581090208b449a44818d7200a44b681c7129e1d9c48989ad066a1aac24f870d1dfe258c240862f0a6e17a4459823d06ea11847df44898e1e1aac260801d051e0bfc244849f0b4e257c24cc951126908b614b8e590976010c11689f8891322cc2f144818d56127c3878029051e0bfc14b870d096228043ec87b70a5a131c2f186eb0d1e3514013800c88f70c04258845d852e01241c844538cda1a7c1f783910bd222cc27185610c4d0f964ee83c708490c7e014846f04720f1c18f85570b990e461f883ef00fd0cf64b6895b12d2251c4bb87fb08790c7e1e385cd01fe21c2163c4dd149900b62ad804f135e00b44b842bf8b1a1a7c33b860f03ee21ea15dc1470c92127a142c1470d3d090638e829709c60142108c5e70d3d07d62f383ed0d0107b64b689631dfe24d20f3c94f12c63aac49a41478bfe04d62f5849e800f001c2c68b930a6e19dc1f88b2f07de01fc04d871c800f001c09a8e7f14a504d60038135028e2cbc108871d00fe0a0c2c3848112d5051e3a7828503ce07d40f6814710be09020f3c1e709ee090627d82ba83cf1d3c1428135198a079c15d89eb0481079e2f98640828f07d419e4007826a0a142d1800709ae1c340f3849e8273127c0c88c82800f04e40038b870ed61b7414283c9079e0edc09a81470482156472b4241826a134c01482410a960afa120c2851146001c1e78377005209044b4896301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9aa11bc0c3128e110c196876905c23582063c12112be030c4a38443065a24d412c86bb0d8209344ad8559046e16042cc8585018e22744a7828712fe21644ce899b15d602a421d4237824208da126c2590d821aec061894708860cb411b858504d61b0435d832d12fe26144cd864f049a10ea135c89d050d08de061894708861d94489891f135a21ac507899d133609ac1318236850f218c426828484b3030c4a38443050e09ac1318259014f030c4a3826304d6110c2cc87631226247c4d68a0f014e266a170c0c3128e098c135844304b31da4489891f135a21ac507899b046f343c053c0c3128e110c3f280a711690486061894708860cb42c88237024219547fd41218b22110c19687691226247c48c89ad10d6283c4528d99133a43d45d682630cae1eac5d287ed024222d211bc0c3128e110c1968935063608dc4ad804f04b21aec36082e1122626b419c829085c3110c19683571c2220fc4c3889d135a2194142c40d05ca103a12cc5910ed2244c2828290847709bc34b42378b220cb42168c9913e235546ae86bb0d8210ec6988782818f0e0c8278da1018d07fe5c98ffd138e187434f40dd87aa2e4c21880dd0ee507562c6823c82af0f5c078c7730eea03760ea8e7e818f0d1c1148210801f00a400740bf929e258c4a38949106e257a007c00f12d9019e2f482fa8043174c170400f80ce0084007866d1846089c459887f1e09028606b859f085a352a03ac2b912c500864b4800f00ce110c1f383f10722253c5978081066a01d4010896308a6028405f83c5177a213442788590fea0e542d0828481430e241f289471f4624240ff4021828202044a7804b0886114c05080bf078a00844af8549015a207423080c680431b0c19a80d70b3e1fd43b388a51226215c1ca82a115d2008205fc94f066a251c1ef85cb1fc604d441f898712be26b442b891906e60e5453f8761017d02861f280a1128d02fe12782e90d76044a050c08101ba256c05085490b6e2032050c141066a257c41e842d19f636d458c881b107e211c08a884d10ae272c1b98395034e0ba474a4075801e0f9c4a7839104760fc4597896900ce012c49a83a109be256c03a89630dd2155c4af84e9085a0284198859f128e22a436183c4814325a44ad84e90886003c1f3894f066a0fc4597838907ca1b0c4a382670f4211e203ac00f00ce0e442a8823680cf02fc2f7800f165e019c21181c11165019e4b4800f00ce02fc2e784730bde2cbc12c80a112c6055c75a895f0726110c19a895b01e2108c45986110c2a01d4316869b1c46115c137852f051a139c5ff908a80eb163403a85d1141103c64a383df18aa03c20abc969001e11cc2f78b2f00ce0284221896313ba10841e38947106e257c2db89b912d2110c007895b02ae11e2050c9630886253c5ab8947065a02844f0431d93ba0ed4210425988e6003c03380bf12c6110c2f78b2f062e0b8415c8946838318bc16340bf801e0f9c4a780bf12d21b0c1c8808100ce17bc59781c10886053c19a884d12fe21644dd81ff072a1d9c4a382a107ca168401041c188e6258a05fc00f072208ec1f3894f00ce11cc2e7896912c6110c0a78119066a21344298d511136257c4d2853109de02fc4a3813b878a060a05fc97f04b20ffc4cf40678bde003c03387cf047224d2033c00f08e617bc09d8391063a18c431c8507126a08ec4b486c3165e0e842bb86e90aae184c4af844312c6256c3cd84e9085a22a42cf83c700ce07044a3849f18be055c25f80be82770fb409d87ce863b0c7400743318aee1ba42ab895f0c86256a18ec5ef165e141c843893513120e4430089d684b325fc42c89bb13920e5c3b380c502e606942c0825885c327741c48420850b0a8401041518b6620ea0a7c3e71d2e2ef209ac10f0232136c4b140c78a9204d42d985a7093e17ac2d280c6827b04640a8814e826b11cc26d813d0c45037623985e913ba153c40e86270c460e4426a85ab026a1a02061c01d1269003e014812b001e25a42ab852d01ba251c07f8a311dea148c29286e72122145423883dd07ee0892007c029001d022639b873901861a4a007c95312be0cc44af855301121544239852b001e25a406e8947050a0c744ad823706960b8218ec52b001e154423985e908ca08dc0638681069618bc29b831d08010a1639a82e70f9628c2044c04b12da25a44a480dd128e02242cf8285079a256a142c58f12c502264b184e912d21b0c4fd8091135e256c2bc85610b1e160431284c909b202242c685370509163e21684e90d8622a22b0c5cf0bde184c59c8561129e0cd42c3862d08ae14ba2c3c5370e3915e64e9816b021e1be42c685370d3212ec0064577809e156c6ee87048ac30bb41b7455392d2154c4a9431d88c20c7211bc237111d143e26e850f0fed154e296833112bd0d5e1ab899c8663004449a421187060cc4108807e8a5b007406e89468503179c14043f78c220fe4332866c879b137402e846300fa0f3443d434b88e617a417380c706961a02170c5e908e6031c340830105c210040f9870485030a041fb45298a6e25ea1abc26304d639d41ab45158b661222284c5eb0c3a031a03ec07d0a1110c61ea8774868f0cc4108834703a50e2e17e807e86970c041fd807e83eb0b9c1fc86be805b00b43e3413b87da105c2f3822711660a0454e838b0862) (ReplayFast.packedGroup 6 0x2aa2005c969128e0114001800f12b6110c00f800b12da1b0c21e859911b5002e4b48947001e0cb40018325003e1c544af841704ce01145c981b90ae2022444f86b901ba13143b88079046a2d64024849f0c3a027c295805303fe146c39588b90d6e002c0eb409f809201ec4af8eb912c617a424b8c61051902264b4832d162d007e00f896d0d86358c21e405b87e20bd41c84053882e08d437440459326000a017c3c71461007e11583cf083e0ff438340038006254a00dc05b099612ca001c00300a6029c00789690036007c4b686c31e9a247c435802f175224d2017c96d0886256c017895f01fe28c41ee834106d500be3618f4d123a233448c88d9123e203c48988570b32083c4e8802f13c6163429b894f0b9e0b9c35983fb07f2248a00fc16d014e014c007801b12da25a43618f4d123e013c435801e805f2c4c19a839515d60e341828307053a05dc02289be803f083c86d401b82da000c00d802f12be03fc0708313003e02240258b9309760dac397868116aa2842017c01b12b6003c0018b93009628c41de809f129e014c053820f12d203dc07a84bb06d61cbc51086770d02010c3178a1116aa14040078b93009628c41de809f00a6040408e855d0bd219dc340862f0c3a17c429c807f093e059c04a8acd09760dac0178a1e823b012c0b8824300f60dac103828c820339942ae85e90bee1a0207ac0f5003f2ce400f80898516022207bc593018a42dc07b82471156229c40789a1056e274435e84a881eb28c41de80f5008629d207ac04b003e2c2c200401f83e607a40b3401b8006014c007804f01ea257c52e80ff0702007c7328e7f0036090a07ac04f001e000c5c9804b14620ef404f894f00a6140407a8e5906262ce46528289001242ec08084d70e221c4c33687710bea1722080c4910df6122a07ac053001e164c4b4804f08860cd402580a7041e0a5c1898b39154207cc0b78ca502ce293c14480c509d2091c28688a1115623b440782a281c303fc0078b93009628c41de809f01c21b7473f8b4f02021142070cb930ee2131406e8ffd00f2264430e815681bb2e4c3b885bf1ffa13941ec409f8b1a14dc0ea869f132207dc59c807f0b0e12e41418c0b09c902261b582931441000e00a893500a6029c0078969000625b410e84428007251c133800312be110c4ce884513422e4c0dc819f0112163429b81d50d320f0c1cf83fb041615cc59c8371212902260dc82670886267442289a1107e238445689ad172618b4044895b08c21a6c44f8f45056e088435c87711ffa187404f872b0bd21adc4b1839f177619b413985cf1ae63f6204fc6770d3e0fec45a89c7021e39b2044c62d1726013c2ac80890dfe118c2468957084e198435c84c50ee2127c28f861d0e2e19b41898b3916aa05a2001c947013e110c196871517fa256c0018962813f110c4a380e30b26099c107899d065a20fc42389870e2a2ff44d687bf10ca256c4b184950362016402b8089129e102c54b817502ee0c1459440898bd22e4c37f81f5037e1a02029c05301ba254c00a893512d2029c4a3826700a62e4c0078443089220fc42289ad13421a5c13780890a02170c8278771022e1ae473f80e1151e109c52e866108be18b4369408992a6110c224883f135a22d40878697108a268445682671726257c0448465013e09d4139811d12c61a1c2f480f50c5e187484181bf180a32da0dfc5f10bee39fc00d807e823b112441f89ad116a261c432832d09d2047408d845b0f521e8c0bdc9bf09e6102a07ac62d172619dc34f85cf03ee2ce438b86b91cfe19742f886751bb6258a04fc95f0b1a14dc0ea80030d3e0c9c4b185cf03ee01fc6ed845505e50226221895b1996163429b81d50d321a7c07a81f7116a1a5c59c810f04de161c25c86d309ca027c128847c80a7254c0b68969001e029c4a9896d08860874048822914623bd402983810ab206fc2914053814e254c2218969001e087451882ed129e0cd436187631226215c1ca891911b226b41b6817301223bd44ad80530586227c2c6853702f6117c369856f04de0224087837a82f702442a68bb5071e3baa029c443043a28c4176894f066a1b0c3b1891310ae0e5414e82a10536246446c891f106a21ac1b68173123a024420881f9042e080c3dd805304d20b243d4817b14821654265842b0fc5014e44f82d10b1a014c0e585c10692127c350863708be0a0c2a6907e8453254c4b68443043a02444af859112ee244c48c89ad10ae08a4176894f066a0e5414d823712b6013c12690d9162509364a7833503f2085c101817102ce1eec343835b021e2094316856b06f508de2c889771226215c19a8395053a1b0c1b68919114a10b45ca80731aaa02a413482c30f4e080c589422992da110c518821d928e1124196898710e6219448c85950b0a39d4463412187f60eba053c00f014e254c09086df0a520c6c1e98b930886251c4b383c1129e02144af87711ffa187438b4085841e164c67780e3107e211c4c389ad0f7e219454b84950362102c13a8175010903d607a80e90019055e33b866d0bd217e2090cb9302ad031e114821d00fd029e4a9801512da254c00789690186110c4a3832d0242031c05386bb0d8219541ac883f130e26b443289191c22227414240a78186251c221832d046e16542c280a706b2261c4bf89191cea)) (q (ReplayFast.packedGroup 6 0x1dc11382cf0bf900d60e3832509ba20cc163833709a6108c24085d70c4a07dc20340338aae03fc0b880ff1dea4242017c01f0689006e19a864b00361dfa011c7ad131e200c0bf80b0803f25a4001802f0046294448f880f1226289c42b801f126a3acc2cc82090002254c0098443006a257c0c183b1129e210c4a1820d04f606c406980330f5618b405587b2806b000c4b4802f0046294448e88cd1232229448f880f1226289c48d8599003e24d410486c301ae3b44050847706fe342c7cb86070d521134390805900ae134466b889511221ea43e08261053e09c2019c94f066a1c2a011c013000600044a983c7005e25a4361801f126a060c4af82af11a6244c48f8919123a215c51388a511b223343038f9700461edc03c4023878e060c4af844312d21b0c31689d112b6008c1a083c7014e0dbc4ed8f3d1c72095449c4023800625a4361894f066a0db4077827b082a1e9c134843701b600cc02a8022805f007c001801312da00044a983c9005e012c19286c7083a3a140f4840700f608fa017caf301e21d34841401f8886007c017896d000616643b28913144e00044a98013006a1edc85b807312be3bd406e893112c501ce00980030002254c017896d003e25a42cc8765122600d43db90b71232229436185011d620bbc4ad8073085a22a406782690e4a0dbc3858670806b0c9400189690d8600d44af80ff1dea2db44b1854d00c3126c292403592d237a472c895a805f0504001800112a6004c1a981d0803f004c0018001005e254a00dc6a70461004e0098969128e1bc42214013928e25b4001800112a6007c01e83b7129e0cbc4b480070c5a257c01480130886006c49a80d503360824485883f108e215c18c87bf0c9608341cb82a1036205e42cb80af1105006e00184430002254c1928947065e25a4003862d0052004c1338e5912b61a6c01a8973018a037c00d86c50d7a08c442d88d9111a197c27384270a4a15344b184570fb635ca00dc00312d218b4051889f11aa236442b839704620694215801a803f25b44b48029128e004c001800112a6001c00f895b0b26038c1338443065a25cc129883f108e258c4d687bf00c224d423b8c9900ae0a5201ec1b912bd004e4a3801312da110c196815d12d1004e4a38443000600044a9832512d2099c01483cf000e1c1c0dc862d126a257c41e8053107e211c42289cb134211346758013079e1d44078401390ae26b44a3832d12d2099c4a78ca7072e34b4195827b1a6a1b42007c3490afa0732005c5e90bfe17c434040038016003c04a8002801f251c08f80f70016000c0078969013e012c06a82090b3225241e5883f108e261c5bb87bf1232096c0d6896302e617a401e894f05ce0f9c2b6893d076607d41d4868103d60d3c2f8807f001a421c009403d81aa08245448599035a0cb442189cf02f2142c35c86bb0a5222743d6862d0f921ecc40c864317ee3264041803c828706cc1d2413f8206003208fc9350006002c00785d3027e08d44ac862f0e3a12e408f84e4827f174c22e8422823b18bc38b409f8016027c00140958ba60f1418b842507ce0e442d78095012e0ee435881c2820330345f640f792da002c00183771726259a07ac8f9072103861c485d30e0d027e1c485d3013d002e001800b013714dc19284b90e3a026c19e40dd8a9a42444348171165e11ac4ac40a78e6a3b5c71c836880f338e41b740458ebe3fac3ba400b800601140058b57129d002e0228969001e002c49a807912da110c0018325014e18b42cc86c30ece244c104891d119a246446c885712360cd406e869d0c3a03844ad869b19a6227c15b82610295038619283270e3a0e442648b9b0cd903760228969001e002c49a807912da110c0018325014e18b42cc86c30ece244c3d989ad01ba257c104891f101e210c273891911b21f0c48d80e112b61a6c669889f056e196c13084270f5603d407b86ed18c6127c2b385751032053c33640f790ae0cd431682c1029503d627385210a4e158c062852b035a05e440c40e1808a003c0018325014e082403c89690c5a038437584a1097204fc47986ed048e031416084a881c31c7c14b8031090e12146f3815281bb166436187671232229448f880f0f86244c42b820901ae3e240a684370739029e1e3809f883a1094117839080f3000c02283c9064a1b1c20e847f0721016e19283e705ce0ed402d84210e5e239c11783a703e20ccc15988f0808b25a402280788113251c4ce844280f3251c133844312da1b0c592899c80b70b9c1f383b503ea108434081eb08d101160058003001e25a4022805b128e099c316895b126a110c34d8cd3065a27840a1883f007226b414a405b92d2003c001800b008a251c13383cf0596251c0dc895b1292049c029883d12be1c0c6a44053928e110c41e8972808b251c13389350886014c0dc83cf03361a5441f8963135a17a402281bf0e12177a029c32d126a2e4c133862d107a257c4b9883f108e2e844d689cb12c6113467585e9008a06fc34f86810dda0f9c1c8837306ea253c0408275022a0b04520404597260fbc35f400b92d2003c00180450016014c31684ab12b625b42cc869b064a1b0c3b389131232238446c89d10cb6257c2138ded01fe153425d81e112c600343d28bba80a7002c00183c900b610743ae841e803f099c2c987150e4a) (ReplayFast.packedGroup 6 0x4c070406b8a02013600e8005809a00144af406183a6073403580690312063424f806100190136001800112a601344ee801307122502026c04d000600044a980130fbd01364a78969068a167c026894701c627244e7883f0d761b0442b8073088501362cf800312d200044a9801301860f1422185d300ee1d9c050891312b626b442b8a970c9609bc14c88d707720b5c023804d00d901de001800112a6004c35c807680e70cbc00982a70c960ba403940778ba60f1418b85af084901ce127811280671b0401940618eb2066202bc11b0ad1014e54981770b7900c67a1813e805b0ab447e875b0eb201ac24f400580062804009831b068a00142ab823908460544016844312b6014c02b8031091201ca029c96900260384304830b129e0cd40168947063608e4211855702a218b434d846100a6258c22b806111aa244c7a280730b021d9c35d86c100ee2eec71388e3021e222c0b583e1048e082a03bc33504ea09cc0898d7321c901ce2ab80030c4607dc87b85fc80c3115c4b4869b0c5a0cd4009885711c21ec41ca8bbb0cf613c427786a704ea09cc17585bd1e1a037c5584053805a155c11c815100260c6c211830b082e000c27a89ab210e127c02980611f8224147b3812d080d0186009800303ee183c20383010809014e0a882a4805b08e401640318d9e0592002c01306360d14221804b126a04ec4a3832d000a137404f8555066e143c06a805f210e26cc4dc85e503f2258c2318119091e00c45f74005928e24d4009831b12b60014029805712c60ae44ee842480af004c2a480611356421c0b2849e80a7004c02b8073107e258c4d685490d2e018413789ab0c6e127a002c947065a24d4009831b12d21404316869b08c201dc4b1808b00a63f8c06a883f108e21144d688570f621efc4d08f45000a253c4498f87025e07e41d282d502e606a2002cca7152e00141cb408b92d21a6c316832d00260e242b6805701aa253c41f884503fa26b442b89a10b961a5c1cb8f45000b04441398179000901de4b4869b0c5a0cb4001811908ae388c78082731f460e1c428883f11aa2264241867b0dde0f82039c01305720e22029c4f50a92014a030c5b309b21fa202bcfe30711014e2db89dd02aa054431186290a223792011cf3d12f10076001895f003a24d402b8443036e258c2c8800112a6004c2e980610b16008c4a383c5129a1edc4ed88ef1c720a0c0128209021613f405980530aca3c6c4824053a0962f7c0f581f70835008e00e89350886257c02b8969107a008c21680728047015c4af859112d2007449a8443065a3264001801302b6151441e83531a9a3e2435d86c1114222ac50781e300a6098c3278d03004501ce2c88969065a326400180730cb219444698ebf1226247c48c884d0fe62324492832b03c62294045818504261b943dd4073800616444b48bc1158a1aec326884d124a1b9403b40618006007449a8443036e258c025800112a6004c4b4862d00c21194230856500e6251c1e2854306cd01ce4b4895f085a110c02b8591003a004c1a9883d065a2e546a688a111561aec360832b0f62283c275843b00a50186001800112a6004c4ad8061128e0f14477804715f901864b4862d12be007449a80030886015c009883d065a018437986ef00ee35347c486c1114201cc3d8832b09d610ea03bc59112d20cb464c8003086601cc131865911a6244c3d8832b094d01ce2c88841158a23244928cf30c0501864b48003065a018431681b7002601dc6a68f890d761b044508073144e0cac27c843a80ef25a4001832d00c216440db843300e619646e340738b223264316835d1782116442386bb1106272c675406180c235347c4865515bd018632b86531781015e4b68013000600044a9802f86ee174c36f88ff05be130c57a8772803b000c0178013003a251c000895312d2257c2218591065a018402b842d07323ac43b28ef11aaa354c4b18913123221dc464892509ce13b42c58857114a181c5ce8b95071208ac06289030f021dfc2e786ed0d320034094816718be151c018893f08aa253c23a84cf08290186009801d128e110c196859112d218b402b842d1bd21d945018d550d761b0448c84ed11b210ec665405792b6004c4ea8952805f00bc221896d0026000c000895306ee174c00e894712d2049c49789ef046a06ac16b402f8026000c000895313aa256a013c0470919007e1e386fc8027015c009801f00e602544af802f004d00ce2d0842b01f21d9a013c3250f6e42a40198061004e185c5c34061a1523bd424d852680673bd4030402f80ee25a4017805712b618b4019869b19a6000c009809512be01cc361801f0886060c0e3894f066a079405188d9111a227c32d8261084e10ac1f0823112c6215c16789130599025602b895b006600bc4b486c3014201da02bc073012a015c4af409f93ba16dc4dc4095803e137403980330282000c01789690d861d7c03b859f03da1d9c2a7890112262cbc513850f058e173c8764077803e01cc2608012806701cc49a8013003e08e403b803312bd01de00f807912b6004c23783c7005e08e44b486c3085a167c4bb891911b227443db809500ee258a04ad0b70aa205ac4e98129001901e63e38223066d01de27488a880e728040014057803e00a4009800309ba0b1c19b81070aaa052435589b90c3e))) (q (q (ReplayFast.packedGroup 6 0x16340a18537057d000e0dd800712be026c5008953002224d4001858d002602f2001c96d0136001c4af8a011292251c1968003014a213419c80c08007001c4af894712da026c4a989490b2211b407280e3018a27c4500800712be004449a896d0b22004c0638061129e38c43808913000626b41248a9680c30e0c03081030af6072403480651042084204dc00712be25b42c88143013604bc00f80a3016e1ae421389350ece035c48c88a51f11026e07d809a8207052c2e340fb92da251c003895f0b2225240a182451d6238d43b28963126a244c2c5822b0d46253c1da8328818316340a185370b0502f6097800702aa12ec13f800d02fe05d402183db0aba02f47ad814106820f7416940bd8286024406381670e1e14ec2b740138b1a174400940b7800e055425d828304fe256400689d302fe03ec1ed80430aba2cbc0968166814f0c941ed8997051d025e1da810d031a0802049c0ab04ee0b7a003c1bb000d021e06080bd0396059c049806e800f02dc003401385060522003c09700260d4c04380a7000d021e04b8086814f053c2c68007028614dc0d4856f0b06051c22f854d09ea1bd40998351189a17c40ae408785ce163429b81430ade001c0a780a70d32021c22f41018a0e169c3114087810e1bd205bc0b7000d025e0038097016f04fc0d140078096001a022c07702060f8a003c1010a02050c003858d12da05c40958045014e05ac09780b702ee39fc2838821027901160b883cf008902de003858d020225b409f813b06a6050c053816b02ee04bc73f8821016e0d4413f8f2a816f16b406080b710be0b74547416b89ee39fc097413b820225b4003858d0276251a09ec68110be07bc09e413b82e2050c053812f02761b3407b84f71a8a06fa003c097000e2802080c75f0202025c23c812a827b03040cb4101825624d40098097028604fc09780a30d72022c0a3816b027a0404018416b8b1a03542cc89cf129e0f9c11e413d827e04bc0a180a70a6e03c418a81259f9e17fc1a486d5001a158c0c585f10afd040629b8314812f280404b801306a60c940028143014e06a400e815d01460a3c14b89a309ee09fc0248959001a01bc03f80ed024a063c09c819102d61cd428c8cc503960f7c7c34097812e25b2007c4f7076a06340078906812f004c4a48935012e3f8c4c38919140e3f8c4c38919108e2ddc41f89ad025e1ae43b3812f00be050c0ae832502d204044b185491095040608c81010279025e00289490286028c03b815d069213dc09f8325038609fc1488051012e024c0d581c7876a06340e741c38286028c03b815d069213dc00681950357253c0a181ab1226215c51386a30e52104a0cac3b5032906fe0c4800c8003384c00041bb8d1a00020dcc789000106de18f800083670de400041b185f2000201dc03b000106ae10a800083530864000419d833a00020d2c3a30001068e3228000834327040004099813200020cfc51d000106664cc8000831314f400041858b3600020c1c73b000105fe2d8800082f30af40004177862200020bac2f1000105c6416800082df20a4000416d9ec200020b4c6a50001059655b800082bb2154000415b895a0002001c0030f3d056619d800082af1e1c0004155912e00020a9c517000105464d48000829f0764000414d966e00020a5c7d7000105263448000828712f4000414182b2000209fc621000104ee3478000825f2c7c000412990920002093c5a90001047e1dd80008237208c000411395fe0002085cf6d0001041e4fa800081f32cd400040f7a0620002078cf75000103be7b7800081bb3b7c00040db95a60002069cb610001033e48780008167367400040b191460002057cce9000102ae3058000814f2d2400040a38cd60002050c4450001027e0018438812b1b64000408b888e000203bc44b000101ce333800080db19a4000406b8cde0002029c63d0001013631d8000807f1b6c000403d8dae0002019c4410001004e4a38013000203fc25e8b49097600b60f0800c802700043108001097a2d24795827f0025007661880008027288409b40058c7e0002001c6470003012c002801d1292000c500806b002600f40268947065a25a4039862d000600b4035800512da281c489891f1232215c5138a0f11b23f8c49a800112b61a6c7a2806d129e06d4325877f0f020e5c37781770b7a00cc4674001809a251c016896d12d200140018a07123e283c7f189351226289c42b891d065a1664039862d14060004035801308ca01b44a781b50c9624c43bf839712861bbc0bb88131032014c3e488391d5e1eb406f81a1034600fc18484cd0fa501ce4a48003009a251c0398a0100d6004c4b6803d86ee00f2039c32d12d2000c016806b000a004c5038913123e26b442b8a27141e3f8c49a806d129e06d432589310efe1e041cb86a71d72258c2e7817700a61534393890501be043c175824f06f501b60018a0100260c2a026c0031402004c09d402d800628040168005002600742e188fe805b012c4b68949000a000c4b4801300da013409d89470116174c1c4802d006201dc10f822f00e601fc49f9087055606341d240778ba60e2403080770d9e0ac416d8065037627f2045c94f0efa056c2c2874904960d8448989d880ef018424c8349093d01ce1c4821f045e0c3c49f807f0556050c16d406d926a) (ReplayFast.packedGroup 6 0x1e9a007c5b7064a0c7449f890b09c603145c3800f01e1016611c80391845014e0018409072203d41b980810dc63a3a023c00b0a0500e6192839109c62e1c38e805f094900de01f8127030a138c1c8807f0bde1a04398806c8043000c2e9803f004100ce0018077003a01444f284b08063081469440138052004a010c2390e2e0084211402f8b6e045a011c54909ea16dc7ff862305ee1794029815c8043007423d4017824e138c0708021071230dc00b401b8006251c221832d126a006c5fa883f007200dc4d682e2801700cc01180350096000c4a389350022256c011896d08c22524196802f0b3203541048fe3058a290c5fa883f108e258c0878037135a23342f480f5064a002c0788717170e1874264849f0c0a12d42e780ef0a8d00be4b68023005e0044192805b0062253a020c0f101ee01aa018c947126a256c71a895f006201044c389190ec61d9435c85810e2e05641f1861d01ee044c09240418006251c4a4899d0796099412f8fdf118a0d8c489891f123a26b43e188cd1a6a0b8c267821304da046421f403580220c9401a86850c5e256201ac00300220c9421186850c3a11ea017c389002f005c01740238066008c4b68947006a012c00185910eca247c507801112b6010448c88a5197a24744668913144e238442b8949064a011c0718e9105522f0c7c4826504be1c84214828f131e09bc377868308ce19f2023c32d0c0e250c022894f04f60e5c2ec87a704ca0d7a022c22b076a106c1be8296806b008c01a8079004501066fd8934806b105c280800300220c94055803f051e09dc1df402f802200ba011c04b004600ce008803d01620c9438f84b70cfd008e011895e805f174c03040238046251c4a4896d064a281c48989ad04760a3a011c023128e269c4a4832500660ed4017894f022e258c2ea89b51e4900ce192822b209e3e1c14b8049127e253c0178117039a258c0b9892d1261008e4a3802312da24d406a80968047251c4d3801712da2524018802f0066253c1da8022806724d401a87490066006a01ac94315de3842019c0c901b21d2405c808f1226247c400885703c6349a017c5c1069200ba018c0c50062006c0298987201601b2011c011008a0f8c410808b004600be00e849e804704a40c684e1001d005e001832500220e2401f80ab05be01dc16b80650b120144148401193260044014801702da004200bc04b002e004401e80d3005e3f941e78935128e25244af894f033620fc42388570f7e131a00bc033002205c401e857100e6131401a40118082000c0118463002e0cdc02f80108083005c001801d13b60b1c013c2ff0961004600b84dd012600440e0833701ba22cc04a80710c4a0d943704023802e153c239881d0722002c03385eb00d2127a00dc04b0795005e4c980030022010449b8209002e259400d8463036e3cf41b58023018a25842af8593189622ac45287c31196077c4a58a1b0502179c74e8c2b001a028401340418036005c0088b57004624d44af89630886253c02084e9066a22843d88eff0c561ae4036402382f2059439c81368037004400b8935128e110c0658962802f25b400b801b067e008a00dc047002e14ac008846516ae24d44a4895f129e035c104859913ee295451782a90d22244c48f84271192249442b880f019e0dfc23b81fb0946016400d886d013d011e00b854b09ea0fac0cc80f30372059200bc04b000600442cc8465008e251c49989351292257c1048d9707960cb413e8c7317ee13b42758847130e290c42680170f7e246408a84770a1606b404f808310de1ff41718180812f281c48f8a0f09fd011e0cc80c50022251c503891f141e08b2008c011008e1f1c26e85ab11f5011e00f8011126a024c02589dd033a137419b822301e218942f28047017d024e01f83368023264c008408780661564827810b029a060a008c01f002101fe597811d00fd0046008807992da251c71a893480d31cc40574047800606340ca849d076a01a412b800d165e011c148828912223e52034c18d0eb612741da805304ba0d341998323182624441d640118022257a01ac04d093d0046019814d02f200c411981568007012c0014005902a086a001c003000a0042003c5070b56188a002c00300520014500800300690016500800500060c9404c849f01e2270a002c0030286001402f806c800b25245008079128e000c0348325000e257c002872d0e52162c4b1845f1fba24d44c482f306aa101a002ca0100f2253c24e8947000601a40028325013205a40d08093002626241ed80a7080e03a40438138812725244ad800712be000c49a89cd17e63f746da84c9107e211c4b1810f135a215c43e85e509f6151c325827b08aa0a6c13c842f006e11d203cc94712da000c0028949000e257c0a1875b012624d45f98847139601e4397858b00da258c02f8041012d01e6003895f1292251c0018005012624d45f98847139620f403c858100be144c213806a80f325b403c89468127004c1da846e80f301a400181691292001c4af81430b6a029c0518935084e09dc13e81c680d30c940018949000e257c26e87f700f2017c078893513620e6c2e7843512c500d60a180a3000e00d419283ab020d004629b801109ba047c0ad82ba80c300fc0494013864a0264237898907b603aa008c011028614dc0b781468023)) (q (ReplayFast.packedGroup 6 0x251c0328863016a22bc00d895b000e258c02380110011001e002806700be11cc284800711ea127a00bc017003d00364b680091292251c01880c5004e00ac00689630066009400c801d00ca091c43187a30f52366405a817a804b002401989470062009c017832d12b6009400c806510c622bc46480b50a663c5402b8035140500764b18033128e2524018802100320194431884d000a002401d8147005a252400e849f006e0a44181840c806f09bc02a8059152e0bf44a7818d075e1ce40a88820803300bc0558427003100c6017846d128d00364a4803712b600c401f80ab06360034147805505b100de295802d006e010459c805a806300244a3802f08da009c026832d00ca218c42688c91b3202d478a87d50f4600c41b94017807e02ac18d8016802b018403181b901b5000e00a80850005000600083dc80170244005406793f6002a032c0a50029004600881da8033006400a400d801a09da031c00b0262000a030c4bb0015017e2a8800a80bb33bc00a405b9cb2002a02cc289000501562c4800280a712bc00a4051892a0052027c0111eb20052026c9f100290126518800a808f000c7608014808b00340834043a16e002a020ce65001500e6652800a806f293c00540358c6a000a019c4e9002900c61398002805f164400a402d809e002a015c0d10029009e0728014804b115c00140238b3e0052010c0e30029007e00680ab0926049a00dc00b00fa006c59c805f0fed006e005800309ba156c02e861f08e6118a00bc00b0006010c01583bf052100564af800d802a0004005800d140203f407681b90416155c0ae806d0b4e141c080861f044a05843898ab4802b002c00681af0aae00740ae80f71acd0036000800d12da2804058803d1ffa16fc026861d03650036005800d01fe003e001800b097604c4016400d80160034062904f0002254c4a3812308850036004800d001e083c4a38443065a04144c3884f045a0d6406f80cd04be023c00e89830082159c31983e9122a02ec4df400f8016000c0088009001a00142808087128e110c4ad801512c6115c00b8913123e22b4507899d001e266a00bc321002238dc7058e0f118e1f9c4308863115a25fc4ce899b04ca438c07340158006002c04384610bd213d42a680f9061a1b540dc815c801b00247f7800b007e02ac0898077003a01b400680410e721b540c583d102be202a009c0c300230054004400fa1c637aa005c001025500260008952800b2804000c04b000200140058058800b002c01a80018016003c001800b0022276c19286850c5e0a2400080050012041a002c003000a276c0058011064a1a143178289052e007400980410ac617fc27b80b317fe062430c84228027000c27a800b0bd20014008801d13b60c9402086850bfe18bc0c48288801f00140088325052e003c1fa842300f62ffc00b8050801f0c9414b800f083200e2007c005002222ec1b7400b801600140b6896c8017003c0058005002200744ed8325052e004c1208025002f06941b54013804e000a005c00b001f000c00284bb002204c40dc8107001a03fc0598343033d002e007800b0026252449a800304121664002801108c22d5c4ed826f129e079c52585cf002e3a7c087853f0aca054c2a3872b0e5e067a00bc2090b32292c19a884d10a6213c42c88cd124e192c0da8b270805004e0018005078a00fc2e982d70b12276a007c01f0009002e008895a800b003c002800b00b1003e0258947001600a44b689351292003c00988d112bd004e0018947001600140088461015a01d2007c947001625241968935000a00444ad89dd008e253c007895f017e2fcc239883f108e26b45bb8d3500a6019c0a384d90b761892007c003000a011c4a789470016003c4a489350022256c23080ad026a258c22b890b126a04d4014896d128e004c41f89130112097c00e8fdf00821d8c2b386328027000c4d688ad07e634d4299853504e613bc2f08fdf1189003e0058037000b012c0058005001e004c010400f801e08e400880210b8a0c944c483db01320a5c227804900de005c0e281630c460a3c0fb838a802f0c944c48045047201ac147805f01e20bf40e58187080d003e2ab802f209e16dc04e82390c4617f40fb89ea800b012c00583450006251c4a4832d126a00444ad800b000a07e44ee8fe301aa20fc42389ad16ee3a3c0188294800b000c3af894712920cb449a801112b600147f180d5107e211c4d68b770572258c007895f04fa00c42178294801f000c192800b013225240088461001e152400b894f07be329c7c3810f0a8214fc0fb85e5080e03c47b3849e802f002c2a48017127e138c5c3805f0c51005e001800b0a920c9404c801108c2005c02f85a7028a2e1c24f860f0eb21ad46d3853f143a0eba00bc4f50a920e14314811b0c463ffc08484e3037a17b403182b5093d003e1928011007e02ac0938a5309c600ca002c325128e252419689350022256c0058409002e003c4af883d17e620fc4238845135a215c4e58955034e008c4a78ca7003634d41cb827b022205f400287a7100a015404682650c660b42011c00317e6211c5bb883f135a0cb4204831d127e224c6da869701023a3c08a86e2801f000c00b801112b6008c4b184570232003c4a787c5194e242c054884d10a6036442c889b04f614cc29a84ef0bba) (q (ReplayFast.packedGroup 2 0x2e001800b0013003c00140078026000e02580090006001c05885810052251c4a4800d004201741078847130e1efc432805100a6242c20581dd009e1fac4df400d816206c484140038012001c0b8803d0ee600a44a4894707ae2604001894e800f00344a4801712da251c003805d00462c3a003c009000a) (ReplayFast.packedGroup 1 0x258003000e002c002801500020122002c003000a0b9c1a0800900c2018c02181b9022601140788039005a414c02a81930241)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487148 : (runProg 6 (evenMask 217) (s2487148,get4 s2487148 0) p2487148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h31 h44 h56 h58 h59 h60 h61 h64 h82 h84 h92 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2487148 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,Z765,Z1600,Z2439⟩,⟨⟨Z334,Z3663,Z334,Z334⟩,(R u84 Z948 84),Z1851,(R Z2619 u59 59)⟩,⟨⟨Z483,Z3833,Z483,Z483⟩,(R u71 Z1175 71),Z2117,(R u120 Z2839 120)⟩,⟨(R Z625 u5 5),Z1381,Z2329,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,Z788,(R Z1656 u128 128),Z2483⟩,⟨⟨(R u71 Z370 71),Z3707,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,Z1905,(R u37 Z2706 37)⟩,⟨⟨(R Z515 u3 3),Z3880,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u120 Z1224 120),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨Z653,Z1476,Z2349,Z3318⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3564,(R u84 Z179 84),(R u84 Z179 84)⟩,Z807,Z1752,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z430 65),Z3754,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1076,(R u101 Z1939 101),Z2770⟩,⟨⟨Z546,(R (R Z4014 u60 60) u124 124),Z546,Z546⟩,(R u121 Z1268 121),Z2219,(R u121 Z3037 121)⟩,⟨Z695,Z1535,Z2373,Z3338⟩⟩,⟨⟨⟨Z285,Z3614,Z285,Z285⟩,Z871,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2566 u58 58)⟩,⟨⟨Z458,Z3784,Z458,Z458⟩,Z1129,(R u120 Z2056 120),(R u120 Z2795 120)⟩,⟨⟨Z583,Z4138,Z583,Z583⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2273 u124 124),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z723 7),Z1580,(R Z2406 u39 39),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,Z771,Z1606,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z340 7),Z3670,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z969 u67 67),(R Z1865 u116 116),Z2637⟩,⟨⟨Z487,Z3841,Z487,Z487⟩,(R (R Z1204 u20 20) u56 56),Z2135,Z2850⟩,⟨Z631,(R Z1388 u92 92),Z2335,Z3252⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R u65 Z66 65),(R u65 Z66 65)⟩,Z795,Z1723,(R Z2487 u128 128)⟩,⟨⟨(R u1 Z392 1),Z3713,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1050,(R u37 Z1910 37),(R Z2722 u61 61)⟩,⟨⟨Z523,Z3884,Z523,Z523⟩,(R u120 Z1228 120),(R Z2169 u122 122),(R u121 Z2935 121)⟩,⟨(R Z673 u30 30),Z1496,Z2358,Z3322⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3570,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u1 Z814 1),Z1756,Z2544⟩,⟨⟨Z443,Z3759,Z443,Z443⟩,Z1082,Z2011,(R Z2776 u56 56)⟩,⟨⟨(R Z567 u28 28),(R (R Z4047 u60 60) u124 124),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1276 121),Z2250,(R u121 Z3041 121)⟩,⟨Z699,Z1539,Z2377,Z3352⟩⟩,⟨⟨⟨Z290,Z3618,Z290,Z290⟩,Z883,Z1822,(R (R (R Z2589 u82 82) u116 116) u122 122)⟩,⟨⟨Z467,Z3791,Z467,Z467⟩,(R u7 Z1141 7),(R u57 Z2067 57),Z2799⟩,⟨⟨Z594,(R (R Z4155 u60 60) u124 124),Z594,Z594⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2278 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z739 71),Z1584,Z2412,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,Z775,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2465⟩,⟨⟨Z360,Z3689,Z360,Z360⟩,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R Z1870 u116 116),(R Z2642 u116 116)⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,(R u84 Z1213 84),(R Z2142 u58 58),(R u120 Z2895 120)⟩,⟨Z638,(R Z1392 u92 92),Z2341,Z3257⟩⟩,⟨⟨⟨Z141,Z3530,Z141,Z141⟩,Z799,Z1728,(R u57 Z2497 57)⟩,⟨⟨Z410,Z3719,Z410,Z410⟩,Z1058,(R u37 Z1915 37),(R u101 Z2736 101)⟩,⟨⟨Z531,Z3945,Z531,Z531⟩,(R u57 Z1244 57),(R (R Z2193 u44 44) u59 59),(R u121 Z2939 121)⟩,⟨(R Z678 u30 30),Z1527,Z2365,Z3327⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3577,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u1 Z827 1),(R Z1761 u97 97),Z2551⟩,⟨⟨Z450,Z3764,Z450,Z450⟩,(R Z1102 u30 30),(R (R Z2034 u39 39) u56 56),Z2784⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4067,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1282,Z2256,(R u121 Z3138 121)⟩,⟨Z703,Z1543,Z2383,Z3375⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3645,(R Z298 u69 69),(R Z298 u69 69)⟩,Z928,Z1834,Z2594⟩,⟨⟨Z473,Z3808,Z473,Z473⟩,(R u71 Z1161 71),(R u57 Z2080 57),Z2821⟩,⟨(R Z598 u92 92),Z1341,(R u37 Z2294 37),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u71 Z746 71),Z1589,Z2420,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3477,(R u1 Z41 1),(R u1 Z41 1)⟩,Z780,Z1635,Z2474⟩,⟨⟨(R u71 Z366 71),Z3699,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,(R u101 Z1891 101),Z2646⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,(R u84 Z1220 84),Z2154,(R u120 (R Z2908 u116 116) 120)⟩,⟨(R Z647 u69 69),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2345,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z159,Z3546,Z159,Z159⟩,Z803,(R Z1735 u33 33),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z422 65),Z3733,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1070 u69 69),(R u101 Z1934 101),Z2753⟩,⟨⟨(R Z540 u67 67),Z3973,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1251 57),Z2203,(R u121 Z2943 121)⟩,⟨Z686,Z1531,Z2369,Z3333⟩⟩,⟨⟨⟨Z264,Z3591,Z264,Z264⟩,(R u65 Z853 65),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2560⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,(R Z1125 u82 82),(R u120 Z2051 120),(R u120 Z2791 120)⟩,⟨⟨Z576,Z4109,Z576,Z576⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2264,(R u121 Z3149 121)⟩,⟨(R u7 Z710 7),Z1547,Z2392,Z3386⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3654,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z940 u3 3) u20 20),Z1845,Z2613⟩,⟨⟨Z479,Z3823,Z479,Z479⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u120 Z2833 120)⟩,⟨Z609,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u101 Z2310 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z758,Z1594,(R Z2430 u103 103),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,Z768,Z1603,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z335 7),Z3665,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z950 84),Z1853,(R Z2620 u59 59)⟩,⟨⟨Z484,Z3835,Z484,Z484⟩,Z1182,Z2122,(R u120 Z2841 120)⟩,⟨Z626,Z1384,Z2330,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩⟩,⟨⟨⟨Z61,Z3500,Z61,Z61⟩,Z790,(R (R Z1657 u92 92) u128 128),(R Z2484 u128 128)⟩,⟨⟨Z386,Z3708,Z386,Z386⟩,Z1038,(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨(R Z519 u3 3),Z3881,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u84 Z1225 84),(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨Z657,Z1485,Z2351,Z3319⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3566,(R u84 Z181 84),(R u84 Z181 84)⟩,Z808,Z1753,(R u121 Z2532 121)⟩,⟨⟨Z436,Z3756,Z436,Z436⟩,Z1077,(R u101 Z1940 101),Z2771⟩,⟨⟨Z547,Z4022,Z547,Z547⟩,(R u121 Z1270 121),Z2220,(R u121 Z3038 121)⟩,⟨Z696,Z1536,Z2374,Z3339⟩⟩,⟨⟨⟨Z286,Z3615,Z286,Z286⟩,Z873,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2567 u58 58)⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,(R u7 Z1132 7),(R u120 Z2057 120),Z2796⟩,⟨⟨Z587,(R (R Z4144 u60 60) u124 124),Z587,Z587⟩,Z1320,(R Z2274 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R Z728 u31 31),Z1581,(R Z2408 u39 39),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3455,(R u65 Z31 65),(R u65 Z31 65)⟩,Z772,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z341 7),Z3674,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1002 84),(R Z1867 u116 116),Z2638⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,(R (R Z1205 u20 20) u56 56),(R (R Z2138 u44 44) u58 58),(R Z2858 u103 103)⟩,⟨Z632,(R Z1389 u92 92),Z2336,Z3253⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,Z796,Z1724,Z2488⟩,⟨⟨(R u1 Z396 1),Z3715,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1051,(R u37 Z1911 37),(R u101 Z2729 101)⟩,⟨⟨Z525,Z3885,Z525,Z525⟩,Z1235,Z2170,(R u121 Z2936 121)⟩,⟨Z674,Z1497,Z2359,Z3323⟩⟩,⟨⟨⟨Z185,Z3572,Z185,Z185⟩,(R u1 Z817 1),Z1758,Z2545⟩,⟨⟨Z444,Z3760,Z444,Z444⟩,Z1083,Z2022,(R u120 Z2780 120)⟩,⟨⟨(R Z568 u44 44),Z4048,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u121 Z1277 121),Z2251,(R u121 Z3132 121)⟩,⟨Z700,Z1540,Z2379,Z3359⟩⟩,⟨⟨⟨Z293,Z3619,Z293,Z293⟩,Z884,Z1825,(R (R (R Z2591 u82 82) u116 116) u122 122)⟩,⟨⟨Z469,Z3792,Z469,Z469⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z2804⟩,⟨⟨(R Z595 u92 92),(R (R Z4159 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),(R u37 Z2281 37),Z3193⟩,⟨(R u71 Z740 71),Z1585,Z2414,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3467,(R u1 Z37 1),(R u1 Z37 1)⟩,Z776,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2466⟩,⟨⟨(R u71 Z361 71),Z3690,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R u37 Z1876 37),(R Z2643 u116 116)⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,(R u120 (R u84 Z1215 84) 120),(R (R Z2143 u44 44) u58 58),(R u120 Z2901 120)⟩,⟨Z641,Z1447,Z2342,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z152,Z3531,Z152,Z152⟩,Z800,Z1729,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z415 65),Z3721,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1060,Z1931,(R u101 Z2738 101)⟩,⟨⟨Z532,Z3951,Z532,Z532⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),(R u121 Z2940 121)⟩,⟨Z680,Z1528,Z2366,Z3328⟩⟩,⟨⟨⟨Z247,Z3578,Z247,Z247⟩,Z833,(R Z1763 u97 97),Z2553⟩,⟨⟨Z451,Z3774,Z451,Z451⟩,Z1117,(R (R Z2035 u39 39) u56 56),Z2786⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4076 u60 60) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1288,Z2258,(R u121 Z3142 121)⟩,⟨Z704,Z1544,Z2385,Z3382⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3647,(R u7 Z304 7),(R u7 Z304 7)⟩,Z932,(R Z1839 u44 44),Z2601⟩,⟨⟨Z476,Z3809,Z476,Z476⟩,(R u71 Z1163 71),(R Z2086 u33 33),Z2824⟩,⟨Z599,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2299 u61 61),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u71 Z748 71),Z1590,Z2421,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3479,(R u1 Z42 1),(R u1 Z42 1)⟩,Z782,(R Z1653 u92 92),Z2476⟩,⟨⟨(R u71 Z367 71),Z3701,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1025,(R u101 Z1892 101),Z2650⟩,⟨⟨Z509,Z3877,Z509,Z509⟩,(R u120 (R u84 Z1221 84) 120),Z2156,(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z649 u69 69),(R (R Z1473 u31 31) u61 61),Z2346,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3547,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z804,Z1749,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z424 65),Z3746,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),(R u101 Z1936 101),Z2758⟩,⟨⟨(R Z541 u67 67),(R (R Z3977 u60 60) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1253 57),Z2205,(R u121 Z2944 121)⟩,⟨Z687,Z1532,Z2370,Z3334⟩⟩,⟨⟨⟨Z267,Z3593,Z267,Z267⟩,(R u65 Z856 65),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2562 u58 58)⟩,⟨⟨Z455,Z3780,Z455,Z455⟩,Z1126,(R u120 Z2053 120),(R u120 Z2792 120)⟩,⟨⟨Z577,(R (R Z4111 u60 60) u124 124),Z577,Z577⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2267,(R u121 Z3150 121)⟩,⟨(R u7 Z714 7),Z1548,Z2394,Z3388⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3656,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z944 84),Z1846,(R Z2615 u59 59)⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u120 Z2834 120)⟩,⟨Z618,(R (R Z1367 u31 31) u59 59),(R u101 Z2311 101),Z3211⟩,⟨Z759,Z1595,(R Z2432 u103 103),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3449,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z769,Z1604,(R Z2457 u44 44)⟩,⟨⟨(R u7 Z337 7),Z3666,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z952 84),Z1857,Z2632⟩,⟨⟨Z485,Z3837,Z485,Z485⟩,Z1184,Z2124,Z2843⟩,⟨Z628,Z1385,Z2332,(R (R (R Z3237 u31 31) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,Z791,(R (R Z1658 u92 92) u128 128),(R Z2485 u128 128)⟩,⟨⟨Z387,Z3710,Z387,Z387⟩,Z1041,(R u37 Z1907 37),(R u37 Z2712 37)⟩,⟨⟨Z520,Z3882,Z520,Z520⟩,(R u120 (R u84 Z1226 84) 120),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨Z659,Z1494,Z2353,Z3320⟩⟩,⟨⟨⟨Z182,Z3568,Z182,Z182⟩,Z810,Z1754,(R Z2537 u97 97)⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,Z1079,(R u101 Z1941 101),Z2772⟩,⟨⟨Z548,Z4025,Z548,Z548⟩,(R u121 Z1271 121),Z2221,(R u121 Z3039 121)⟩,⟨Z697,Z1537,Z2375,Z3341⟩⟩,⟨⟨⟨Z287,Z3616,Z287,Z287⟩,Z881,Z1818,Z2573⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R u7 Z1135 7),(R Z2059 u103 103),Z2797⟩,⟨⟨Z590,Z4145,Z590,Z590⟩,(R (R Z1335 u82 82) u92 92),(R Z2275 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R u71 Z733 71),Z1582,Z2409,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3456,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z773,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2462⟩,⟨⟨(R u7 Z342 7),Z3675,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u84 (R Z1017 u82 82) 84) u92 92),(R Z1868 u116 116),Z2639⟩,⟨⟨Z490,Z3861,Z490,Z490⟩,(R u84 Z1209 84),(R (R Z2140 u44 44) u58 58),(R u120 Z2888 120)⟩,⟨Z635,(R Z1390 u92 92),Z2339,Z3255⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R u65 Z70 65),(R u65 Z70 65)⟩,Z797,Z1726,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z398 1),Z3716,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1054,(R u37 Z1912 37),(R u101 Z2732 101)⟩,⟨⟨Z526,Z3886,Z526,Z526⟩,(R u57 Z1239 57),Z2183,(R u121 Z2937 121)⟩,⟨(R Z675 u30 30),Z1498,Z2361,Z3324⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3574,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u1 Z821 1),(R Z1759 u97 97),Z2547⟩,⟨⟨Z446,Z3762,Z446,Z446⟩,Z1089,Z2026,(R u120 Z2781 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4058,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u121 Z1279 121),Z2253,(R u121 Z3136 121)⟩,⟨Z701,Z1541,Z2380,Z3372⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3620,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z887 u20 20),Z1828,(R (R Z2592 u82 82) u122 122)⟩,⟨⟨Z470,Z3801,Z470,Z470⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z2806⟩,⟨⟨(R Z596 u92 92),(R (R Z4165 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1339 u82 82) u122 122),(R u37 Z2285 37),Z3194⟩,⟨(R u71 Z742 71),Z1586,Z2415,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3469,(R u1 Z38 1),(R u1 Z38 1)⟩,Z777,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2468⟩,⟨⟨(R u71 Z362 71),Z3691,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),(R u37 Z1885 37),(R Z2644 u116 116)⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,(R u120 Z1217 120),Z2144,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z644,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2343,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z154,Z3534,Z154,Z154⟩,Z801,Z1730,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z418 65),Z3722,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1064,(R u101 Z1932 101),(R u101 Z2742 101)⟩,⟨⟨Z535,(R (R Z3957 u60 60) u124 124),Z535,Z535⟩,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨Z681,Z1529,Z2367,Z3331⟩⟩,⟨⟨⟨Z259,Z3579,Z259,Z259⟩,(R u65 Z849 65),Z1765,Z2554⟩,⟨⟨Z452,Z3775,Z452,Z452⟩,(R Z1123 u82 82),Z2048,Z2788⟩,⟨⟨Z573,Z4105,Z573,Z573⟩,Z1296,Z2260,(R u121 Z3143 121)⟩,⟨Z705,Z1545,Z2388,Z3384⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3652,(R u7 Z314 7),(R u7 Z314 7)⟩,Z935,(R Z1840 u44 44),Z2604⟩,⟨⟨Z477,Z3816,Z477,Z477⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R (R Z2829 u39 39) u56 56)⟩,⟨Z602,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u101 Z2304 101),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u71 Z749 71),Z1591,Z2424,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3483,(R u1 Z43 1),(R u1 Z43 1)⟩,Z785,(R (R Z1654 u92 92) u128 128),Z2479⟩,⟨⟨(R u71 Z368 71),Z3703,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R u101 Z1901 101),Z2700⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,Z1222,Z2158,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R Z651 u69 69),Z1474,Z2347,Z3263⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3550,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z805,Z1750,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z427 65),Z3750,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1073 u69 69),(R u101 Z1937 101),Z2760⟩,⟨⟨(R Z544 u67 67),Z4002,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u57 Z1254 57),Z2217,(R (R u121 Z2945 121) u122 122)⟩,⟨Z690,Z1533,Z2371,Z3335⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3596,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z859 u82 82),Z1799,(R Z2563 u58 58)⟩,⟨⟨Z456,Z3782,Z456,Z456⟩,(R Z1127 u82 82),(R u120 Z2054 120),(R u120 Z2793 120)⟩,⟨⟨Z579,Z4112,Z579,Z579⟩,(R (R Z1312 u28 28) u58 58),(R Z2270 u124 124),Z3155⟩,⟨(R u7 Z716 7),Z1550,Z2401,Z3390⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3658,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z945 84),Z1848,(R Z2616 u59 59)⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u120 Z2836 120)⟩,⟨(R Z621 u5 5),Z1378,(R u101 Z2317 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z761,Z1597,(R Z2434 u103 103),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,Z770,Z1605,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z339 7),Z3668,(R u7 Z339 7),(R u7 Z339 7)⟩,Z958,Z1862,Z2633⟩,⟨⟨Z486,Z3840,Z486,Z486⟩,Z1196,Z2126,Z2847⟩,⟨Z629,Z1386,Z2333,Z3251⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R u65 Z65 65),(R u65 Z65 65)⟩,Z794,Z1712,(R Z2486 u128 128)⟩,⟨⟨(R u1 Z389 1),Z3712,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u37 Z1909 37),(R u37 Z2716 37)⟩,⟨⟨Z522,Z3883,Z522,Z522⟩,(R u120 (R u84 Z1227 84) 120),(R Z2168 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z665,Z1495,Z2356,Z3321⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3569,(R u84 Z183 84),(R u84 Z183 84)⟩,Z811,Z1755,Z2541⟩,⟨⟨Z441,Z3758,Z441,Z441⟩,Z1080,Z1957,Z2773⟩,⟨⟨Z551,(R (R Z4031 u60 60) u124 124),Z551,Z551⟩,(R u121 Z1274 121),Z2222,(R u121 Z3040 121)⟩,⟨Z698,Z1538,Z2376,Z3351⟩⟩,⟨⟨⟨Z288,Z3617,Z288,Z288⟩,Z882,Z1821,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z462,Z3789,Z462,Z462⟩,(R u7 Z1139 7),Z2064,Z2798⟩,⟨⟨(R Z593 u92 92),(R (R Z4150 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1336 u82 82) u92 92) u122 122),Z2276,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨(R u71 Z736 71),Z1583,Z2411,Z3415⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z35,Z35⟩,Z774,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2463⟩,⟨⟨(R u7 Z344 7),Z3677,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u84 (R Z1018 u82 82) 84) u92 92) u116 116),(R Z1869 u116 116),(R Z2641 u116 116)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,Z1210,(R (R Z2141 u44 44) u58 58),(R u120 Z2889 120)⟩,⟨Z637,(R Z1391 u92 92),Z2340,Z3256⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3524,(R Z87 u82 82),(R Z87 u82 82)⟩,Z798,Z1727,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z402 1),Z3718,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1056,(R u37 Z1913 37),(R u101 Z2734 101)⟩,⟨⟨Z529,Z3939,Z529,Z529⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),(R u121 Z2938 121)⟩,⟨(R Z677 u30 30),Z1499,Z2362,Z3325⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3575,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u1 Z823 1),(R Z1760 u97 97),Z2548⟩,⟨⟨Z447,Z3763,Z447,Z447⟩,Z1092,Z2029,(R u120 Z2783 120)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4062 u60 60) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u121 Z1280 121),Z2254,(R u121 Z3137 121)⟩,⟨Z702,Z1542,Z2382,Z3373⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3632,(R Z296 u69 69),(R Z296 u69 69)⟩,Z917,Z1831,(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨⟨Z472,Z3806,Z472,Z472⟩,(R u71 Z1158 71),(R u57 Z2076 57),Z2817⟩,⟨⟨(R Z597 u92 92),(R (R Z4166 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1340 u82 82) u92 92) u122 122),(R u37 Z2291 37),Z3204⟩,⟨(R u71 Z745 71),Z1588,Z2418,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3471,(R u1 Z39 1),(R u1 Z39 1)⟩,Z778,Z1634,Z2472⟩,⟨⟨(R u71 Z365 71),Z3696,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R u84 (R Z1022 u82 82) 84) u92 92) u116 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2645 u116 116)⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,(R u84 Z1219 84),Z2145,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R Z646 u69 69),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2344,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z156,Z3545,Z156,Z156⟩,Z802,Z1732,(R Z2511 u33 33)⟩,⟨⟨(R u65 Z421 65),Z3724,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1067,(R u101 Z1933 101),Z2748⟩,⟨⟨Z538,Z3958,Z538,Z538⟩,(R u57 Z1250 57),Z2201,(R u121 Z2942 121)⟩,⟨Z682,Z1530,Z2368,Z3332⟩⟩,⟨⟨⟨Z261,Z3589,Z261,Z261⟩,(R u65 Z851 65),Z1773,Z2557⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,(R Z1124 u82 82),(R u120 Z2049 120),(R u120 Z2790 120)⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,(R (R Z1309 u28 28) u30 30),Z2262,(R u121 Z3144 121)⟩,⟨(R u7 Z707 7),Z1546,Z2389,Z3385⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3653,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z938 u3 3) u20 20),(R Z1842 u44 44),Z2607⟩,⟨⟨Z478,Z3820,Z478,Z478⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R (R Z2830 u39 39) u56 56)⟩,⟨Z605,(R (R Z1365 u28 28) u59 59),(R u101 Z2307 101),(R Z3209 u122 122)⟩,⟨(R u71 Z751 71),Z1592,Z2427,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3486,(R u1 Z44 1),(R u1 Z44 1)⟩,Z787,(R (R Z1655 u92 92) u128 128),(R Z2482 u128 128)⟩,⟨⟨(R u71 Z369 71),Z3706,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1030,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2703 37)⟩,⟨⟨(R Z514 u3 3),Z3879,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u120 Z1223 120),Z2161,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z652,Z1475,Z2348,Z3317⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3563,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,Z806,Z1751,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z428 65),Z3752,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1075 u69 69),(R u101 Z1938 101),Z2762⟩,⟨⟨(R Z545 u67 67),Z4005,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z1265 121),Z2218,(R u121 Z3036 121)⟩,⟨Z694,Z1534,Z2372,Z3337⟩⟩,⟨⟨⟨Z284,Z3613,Z284,Z284⟩,Z869,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2565 u58 58)⟩,⟨⟨Z457,Z3783,Z457,Z457⟩,(R Z1128 u82 82),Z2055,(R u120 Z2794 120)⟩,⟨⟨Z581,(R (R Z4137 u60 60) u124 124),Z581,Z581⟩,(R (R Z1313 u30 30) u58 58),(R Z2272 u124 124),Z3158⟩,⟨(R u7 Z720 7),Z1551,(R Z2404 u39 39),Z3395⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3661,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z947 84),Z1849,(R Z2618 u59 59)⟩,⟨⟨Z482,Z3830,Z482,Z482⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R u120 Z2837 120)⟩,⟨(R Z623 u5 5),Z1379,Z2325,(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨Z764,Z1598,Z2435,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487148 ok2487148)
