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
private def s2487148 : Store4 := (node (node (node (node (node (lf 286725) (lf 11879637129) (lf 188022797295686) (lf 3260687)) (node (lf 10134659219) (lf 12550824083) (lf 139103053652125) (lf 3490135)) (node (lf 1261025489527685128) (lf 106115691372703) (lf 61029808136231) (lf 1261025489527685128)) (node (lf 14966579355) (lf 119311039013063) (lf 130857723101360) (lf 14966579355))) (node (node (lf 882786900221427845) (lf 1417261) (lf 123709622509769) (lf 3490079)) (node (lf 46732801155093) (lf 20804198422) (lf 140202833862815) (lf 3359079)) (node (lf 1269787) (lf 175926222913568) (lf 16040960235) (lf 1269787)) (node (lf 106113677910173) (lf 6241755205) (lf 16577650871) (lf 106113677910173))) (node (node (lf 42334217805837) (lf 11745452199) (lf 14832853147) (lf 3473719)) (node (lf 117110136316053) (lf 855787295844155546) (lf 123709890961617) (lf 3391869)) (node (lf 981886983952629915) (lf 55531042086981) (lf 15906726061) (lf 981886983952629915)) (node (lf 8264866511433774596240) (lf 123709085556937) (lf 139104060407996) (lf 8264866511433774596240))) (node (node (lf 3288473613) (lf 1450157) (lf 105181121531399715726917660) (lf 3244363)) (node (lf 10256777044239291965458) (lf 106115557073053) (lf 59930430971973) (lf 1490998)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 1648386740300103726) (lf 8117288054694580748428)) (node (lf 55528894341157) (lf 186923151433796) (lf 3252619) (lf 55528894341157)))) (node (node (node (lf 1335443) (lf 1360008) (lf 122610110881991) (lf 3211543)) (node (lf 12013723795) (lf 20669964324) (lf 9298154428528259072156) (lf 3375457)) (node (lf 88520954929289) (lf 105015911309487) (lf 1612349146650951718) (lf 88520954929289)) (node (lf 1318945) (lf 936859236700815496) (lf 2023651) (lf 1318945))) (node (node (lf 1188963496839159812) (lf 1062952877965025450) (lf 123709622493337) (lf 3309863)) (node (lf 83418980732527781374738436) (lf 135802505322663) (lf 1008928926708973726) (lf 3539303)) (node (lf 50031738724379) (lf 175926222913568) (lf 1071986469458690218) (lf 50031738724379)) (node (lf 123708011454623) (lf 15906513101) (lf 1024059) (lf 123708011454623))) (node (node (lf 112710479126669) (lf 16040452263) (lf 53332555817045) (lf 3408193)) (node (lf 117110136283269) (lf 106115557187757) (lf 1013431976714764448) (lf 3539325)) (node (lf 10478164982626875818004) (lf 112713432342661) (lf 15906676941) (lf 10478164982626875818004)) (node (lf 1335331) (lf 15101206729) (lf 140204310388927) (lf 1335331))) (node (node (lf 9731940489) (lf 12953460881) (lf 139103053766869) (lf 3457357)) (node (lf 118208171548823) (lf 139100905971885) (lf 1603340847951945764) (lf 1572928)) (node (lf 8117414157133615890572) (lf 1646665) (lf 17114718439) (lf 8117414157133615890572)) (node (lf 30239724199971) (lf 1531274456545656852) (lf 3326211) (lf 30239724199971)))) (node (node (node (lf 2483101701) (lf 102816082665643) (lf 8191327264458147414166) (lf 3408153)) (node (lf 15944596496403) (lf 169328347742228) (lf 69825498701911) (lf 3514795)) (node (lf 119307280490633) (lf 140200551866527) (lf 1108016365720846534) (lf 119307280490633)) (node (lf 53328528777241) (lf 181426532859980) (lf 1859763) (lf 53328528777241))) (node (node (lf 13490004101) (lf 1433647) (lf 1008925627905638552) (lf 3391797)) (node (lf 99516339626131) (lf 1107989974220161174) (lf 1585320401457348688) (lf 3309935)) (node (lf 102814874558611) (lf 106115624304800) (lf 68726792478765) (lf 102814874558611)) (node (lf 106113677893777) (lf 15906611405) (lf 876603) (lf 106113677893777))) (node (node (lf 918828892453707908) (lf 35737416605713) (lf 53332555767885) (lf 3547567)) (node (lf 30238247673875) (lf 103916399665309) (lf 15504023779) (lf 3506559)) (node (lf 121506840682651) (lf 125908377247941) (lf 15906480301) (lf 121506840682651)) (node (lf 12013854883) (lf 1008921229187940496) (lf 140204243271870) (lf 12013854883))) (node (node (lf 14026940553) (lf 12282405043) (lf 139103322218709) (lf 3424597)) (node (lf 118209782145171) (lf 9298023808194401697964) (lf 130307497681093) (lf 1753174)) (node (lf 6375596055) (lf 57729259986953) (lf 140203773452463) (lf 6375596055)) (node (lf 11745419427) (lf 119311307415701) (lf 3514795) (lf 11745419427)))) (node (node (node (lf 13221568645) (lf 837765199746654370) (lf 9076798001593970114710) (lf 3391773)) (node (lf 15944596496389) (lf 103366241173652) (lf 140202833862875) (lf 3424613)) (node (lf 972865490711134356) (lf 9371810785588751483038) (lf 1108016365720617126) (lf 972865490711134356)) (node (lf 53330676293657) (lf 15705260236) (lf 17114783959) (lf 53330676293657))) (node (node (lf 900803498022609028) (lf 11879702699) (lf 1794139) (lf 3522869)) (node (lf 99516339658901) (lf 105016045559963) (lf 1585320401323032608) (lf 3449251)) (node (lf 120409073901723) (lf 1613893) (lf 68726792233005) (lf 120409073901723)) (node (lf 123705863905425) (lf 53331750395977) (lf 16980476124) (lf 123705863905425))) (node (node (lf 1433759) (lf 1450159) (lf 53332555702301) (lf 3457353)) (node (lf 47832447000599) (lf 139100906021021) (lf 15504007331) (lf 1277980)) (node (lf 121508719763613) (lf 1026932878649892996) (lf 9298226494919463764140) (lf 121508719763613)) (node (lf 29140078338083) (lf 14698602707) (lf 3162371) (lf 29140078338083))) (node (node (lf 7674638256168252833928) (lf 12550856883) (lf 139103322218653) (lf 3359063)) (node (lf 963870386419851410) (lf 106115691405487) (lf 129757741859012) (lf 1884262)) (node (lf 12819112095) (lf 12101532530700077023300) (lf 16040730801) (lf 12819112095)) (node (lf 15503581351) (lf 972894631594852500) (lf 3178761) (lf 15503581351))))) (node (node (node (node (lf 141839281831940) (lf 11812520072) (lf 188022797295638) (lf 3326223)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 9298167940976811344076) (lf 3539287)) (node (lf 1261025489527668744) (lf 140200686117047) (lf 1612349146718330950) (lf 1261025489527668744)) (node (lf 12819095703) (lf 114912455614601) (lf 130857723101360) (lf 12819095703))) (node (node (lf 1122313) (lf 59926672416805) (lf 123709622509721) (lf 3522847)) (node (lf 29139004465157) (lf 170427993604118) (lf 140202699612375) (lf 3408231)) (node (lf 17044376608787) (lf 21475369008) (lf 15906726115) (lf 17044376608787)) (node (lf 123705863954589) (lf 100344827939109294114897932) (lf 1040509) (lf 123705863954589))) (node (node (lf 95117487743109) (lf 12819226795) (lf 14967070875) (lf 3506487)) (node (lf 99516339626117) (lf 846779546229620890) (lf 123709890961569) (lf 3416479)) (node (lf 981886983952621714) (lf 55531042021381) (lf 139104127639781) (lf 981886983952621714)) (node (lf 8265006124671624773784) (lf 14027432137) (lf 2089087) (lf 8265006124671624773784))) (node (node (lf 3288473609) (lf 106114751766673) (lf 123709890978005) (lf 3260747)) (node (lf 100615582834835) (lf 139101174472877) (lf 59930430971941) (lf 138550679928886)) (node (lf 8117414157133615939732) (lf 14362935495) (lf 16040943847) (lf 8117414157133615939732)) (node (lf 55528357404677) (lf 186923151433748) (lf 3260675) (lf 55528357404677)))) (node (node (node (lf 10872832132) (lf 11812520072) (lf 122610110881943) (lf 3227927)) (node (lf 12013756563) (lf 20669964308) (lf 1826911) (lf 3408225)) (node (lf 119307817394327) (lf 105015911309471) (lf 131407143526599) (lf 119307817394327)) (node (lf 35736342749209) (lf 972888033719779464) (lf 2023635) (lf 35736342749209))) (node (node (lf 1188989885118226436) (lf 1062946280693907596) (lf 119311307448473) (lf 3178801)) (node (lf 86321931657363) (lf 135802505322647) (lf 1144037465621479582) (lf 3309933)) (node (lf 87421711769747) (lf 106115691421873) (lf 1941613) (lf 87421711769747)) (node (lf 88521223381137) (lf 14832738501) (lf 1040491) (lf 88521223381137))) (node (node (lf 95118293049477) (lf 16040583343) (lf 68725987057755) (lf 3440961)) (node (lf 6641530511650192507012) (lf 106115557187741) (lf 1013431976714698912) (lf 3359103)) (node (lf 10478164980977407000588) (lf 125908377215173) (lf 15906676909) (lf 10478164980977407000588)) (node (lf 2617548835) (lf 123709085524113) (lf 140204310257855) (lf 2617548835))) (node (node (lf 10805715085) (lf 1581233) (lf 121510733455517) (lf 3211601)) (node (lf 118209782161559) (lf 139100905971869) (lf 1603338648727093284) (lf 1638472)) (node (lf 2214846487) (lf 40136939708425) (lf 16040911023) (lf 2214846487)) (node (lf 56628540137507) (lf 119311307530437) (lf 3350935) (lf 56628540137507)))) (node (node (node (lf 2483200005) (lf 102815948431523) (lf 9076798002144061571222) (lf 3424537)) (node (lf 29138736029715) (lf 12617949362) (lf 53332690001951) (lf 3539297)) (node (lf 119307817394313) (lf 140200551833775) (lf 1108016365720846502) (lf 119307817394313)) (node (lf 53328528777233) (lf 1794253) (lf 1728691) (lf 53328528777233))) (node (node (lf 10268844169) (lf 3288719399) (lf 977398781112287384) (lf 3424565)) (node (lf 117108525670547) (lf 1107986125593821334) (lf 12986944728738600452128) (lf 3342703)) (node (lf 120407060603027) (lf 869299194305052832) (lf 68726792429645) (lf 120407060603027)) (node (lf 123705863938193) (lf 14832738445) (lf 2072701) (lf 123705863938193))) (node (node (lf 148437157003280) (lf 1369121227842879504) (lf 68725987057749) (lf 3227973)) (node (lf 47830433718291) (lf 139100906021045) (lf 15772459235) (lf 1245208)) (node (lf 121506572230805) (lf 125908377182341) (lf 139104127590605) (lf 121506572230805)) (node (lf 15235080355) (lf 14430150867) (lf 140204243140798) (lf 15235080355))) (node (node (lf 11879587985) (lf 12550840499) (lf 123709890928797) (lf 3473749)) (node (lf 118209782210711) (lf 9298023808194401632412) (lf 129757741859012) (lf 138552827412566)) (node (lf 10551960966121102983190) (lf 44535120437257) (lf 1144045712696983726) (lf 10551960966121102983190)) (node (lf 12282290339) (lf 121510330671253) (lf 3522821) (lf 12282290339)))) (node (node (node (lf 10000375941) (lf 1053937981860438178) (lf 123709622509781) (lf 3440925)) (node (lf 29139004497941) (lf 12617949332) (lf 123710025195679) (lf 3457381)) (node (lf 972861642219094152) (lf 9371810785588483047582) (lf 57731273498697) (lf 972861642219094152)) (node (lf 53330676293649) (lf 5436448837) (lf 17114783927) (lf 53330676293649))) (node (node (lf 1155085) (lf 11879702695) (lf 6376104027) (lf 3359031)) (node (lf 117108525703317) (lf 102816351084699) (lf 123710025212121) (lf 3187075)) (node (lf 120409073868947) (lf 55530505183301) (lf 13429720636300764741676) (lf 120409073868947)) (node (lf 123708011454617) (lf 53331750395921) (lf 16980476092) (lf 123708011454617))) (node (node (lf 11678236816) (lf 12953460911) (lf 68725987057693) (lf 3490121)) (node (lf 47832446984211) (lf 106115557138605) (lf 15772442787) (lf 1409068)) (node (lf 121506572181645) (lf 1026937276964839556) (lf 1957999) (lf 121506572181645)) (node (lf 55528357404707) (lf 14430134419) (lf 3187075) (lf 55528357404707))) (node (node (lf 1204243) (lf 12282388643) (lf 139103053717709) (lf 3408215)) (node (lf 1253401) (lf 106115691405471) (lf 15839568068) (lf 2064508)) (node (lf 14966595743) (lf 12101532526851584983048) (lf 15906513073) (lf 14966595743)) (node (lf 15503646887) (lf 990909030104334484) (lf 3162383) (lf 15503646887))))) (node (node (node (node (lf 1204357) (lf 1441958) (lf 188022327394326) (lf 3178773)) (node (lf 12013707411) (lf 1482805) (lf 8265136760400524181660) (lf 3277149)) (node (lf 84122774184073) (lf 140200686117039) (lf 1612349146718330918) (lf 84122774184073)) (node (lf 14966579351) (lf 119310502125705) (lf 15973613744) (lf 14966579351))) (node (node (lf 40133852209157) (lf 130304812916909) (lf 119311441666201) (lf 3178785)) (node (lf 46732801187861) (lf 105015642841255) (lf 140202699612319) (lf 3457383)) (node (lf 32437673631771) (lf 21475368992) (lf 15906726059) (lf 32437673631771)) (node (lf 106113677910169) (lf 14027432133) (lf 1024107) (lf 106113677910169))) (node (node (lf 112709673787525) (lf 16040452267) (lf 999920078253867162) (lf 3522871)) (node (lf 117108525670533) (lf 855786745484361882) (lf 123709622460577) (lf 3441021)) (node (lf 1286173) (lf 11953868503918762827780) (lf 139104127639725) (lf 1286173)) (node (lf 8265006124671624773776) (lf 15101206733) (lf 8523735135) (lf 8265006124671624773776))) (node (node (lf 5435957257) (lf 12953460909) (lf 139103322218715) (lf 3293515)) (node (lf 118207768879251) (lf 139101174472861) (lf 57731139018789) (lf 123157785346106)) (node (lf 8117414157133615939724) (lf 15436677319) (lf 17114718443) (lf 8117414157133615939724)) (node (lf 55528894275589) (lf 186922681532436) (lf 3285391) (lf 55528894275589)))) (node (node (node (lf 1089541) (lf 1441928) (lf 119311441649815) (lf 3277079)) (node (lf 7748434236364146507923) (lf 169328347742228) (lf 53332690034775) (lf 3440993)) (node (lf 119307280507017) (lf 140200551866551) (lf 135805726941383) (lf 119307280507017)) (node (lf 53330676293663) (lf 972891882211819656) (lf 2023603) (lf 53330676293663))) (node (node (lf 9731907717) (lf 1062952877763674252) (lf 123709622395033) (lf 3309873)) (node (lf 99516071190675) (lf 855784546461073558) (lf 1843297) (lf 3211631)) (node (lf 102815008792731) (lf 106115691421857) (lf 68726792478821) (lf 102815008792731)) (node (lf 106113677893785) (lf 15906480325) (lf 1040475) (lf 106113677893785))) (node (node (lf 112711552966797) (lf 1450033) (lf 53332555816989) (lf 3506497)) (node (lf 7822230218758660702340) (lf 139101174472891) (lf 1013431976446263456) (lf 3383707)) (node (lf 10478164982626875768844) (lf 117111478853765) (lf 16980484301) (lf 10478164982626875768844)) (node (lf 1306066984232058915) (lf 14027399313) (lf 140203773386943) (lf 1306066984232058915))) (node (node (lf 10805715081) (lf 1450129) (lf 139103053766813) (lf 3375445)) (node (lf 100615985488019) (lf 139100905906333) (lf 1603340847750348836) (lf 1736788)) (node (lf 6375612447) (lf 57729796874311) (lf 17114718383) (lf 6375612447)) (node (lf 56628540203047) (lf 121510599237829) (lf 3449251) (lf 56628540203047)))) (node (node (node (lf 78582687194285503361908741) (lf 129205167038635) (lf 9076770979996205891734) (lf 3490073)) (node (lf 29139004465171) (lf 103366241173652) (lf 69825498701855) (lf 3375461)) (node (lf 720660063086346376) (lf 140200551833759) (lf 1071983720075411622) (lf 720660063086346376)) (node (lf 53330676293661) (lf 1925325) (lf 135255098540210) (lf 53330676293661))) (node (node (lf 13490069641) (lf 7449485359) (lf 1008925627905540248) (lf 3473717)) (node (lf 117110136283283) (lf 1107989974220062870) (lf 1585320401457348640) (lf 3482023)) (node (lf 120409073885339) (lf 106115624206496) (lf 68726792429613) (lf 120409073885339)) (node (lf 123708011454621) (lf 15906480269) (lf 208915598770268) (lf 123708011454621))) (node (node (lf 1302673) (lf 11879702701) (lf 53332555767837) (lf 3375433)) (node (lf 30238650343447) (lf 103916399599773) (lf 15369789603) (lf 138548666662936)) (node (lf 103914386186381) (lf 1026937276964864197) (lf 139104127590573) (lf 103914386186381)) (node (lf 15235113123) (lf 14698586323) (lf 140203706269886) (lf 15235113123))) (node (node (lf 14027071633) (lf 12148170915) (lf 139103322218701) (lf 3490133)) (node (lf 819742003801809042) (lf 9298010295745849426076) (lf 15839568098) (lf 1835104)) (node (lf 10805829787) (lf 57729259970569) (lf 16040960209) (lf 10805829787)) (node (lf 15503515811) (lf 990910679573217476) (lf 3547567) (lf 15503515811)))) (node (node (node (lf 13221601413) (lf 1053944579064430763) (lf 119311441764553) (lf 3490077)) (node (lf 46731190542357) (lf 1499191) (lf 140202833862871) (lf 3506533)) (node (lf 972865490711134344) (lf 9371806279240076607646) (lf 1925227) (lf 972865490711134344)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 16577781975) (lf 87046200935750735069642768))) (node (node (lf 24740957921293) (lf 12819243183) (lf 14967087323) (lf 3408183)) (node (lf 99516071190661) (lf 855787295844221098) (lf 123710025212113) (lf 3219847)) (node (lf 837756402579759250) (lf 55531042054213) (lf 15906726117) (lf 837756402579759250)) (node (lf 123708011454609) (lf 53331750363153) (lf 16980345020) (lf 123708011454609))) (node (node (lf 1187857) (lf 12953460909) (lf 68725718556749) (lf 3162443)) (node (lf 47832447049751) (lf 106115557138589) (lf 1053968771944571042) (lf 116560312827956)) (node (lf 121508719730829) (lf 1630279) (lf 69826438291503) (lf 121508719730829)) (node (lf 55528894275619) (lf 14698569875) (lf 3195139) (lf 55528894275619))) (node (node (lf 1543675923) (lf 12282388627) (lf 121510330736797) (lf 3424599)) (node (lf 10330320810210796666888) (lf 140200686117051) (lf 1892455) (lf 2080894)) (node (lf 10671579287) (lf 114912455614661) (lf 15973843152) (lf 10671579287)) (node (lf 127005875298467) (lf 990910679573102740) (lf 3211535) (lf 127005875298467))))) (node (node (node (node (lf 1335429) (lf 11812520072) (lf 1540282755446259734) (lf 3227925)) (node (lf 10403111059) (lf 169328347742228) (lf 9298167940976811278492) (lf 3318163)) (node (lf 119307280507029) (lf 140200686117023) (lf 1612345848116068390) (lf 119307280507029)) (node (lf 14966841503) (lf 972891882211819716) (lf 15839396016) (lf 14966841503))) (node (node (lf 40133852274697) (lf 846773498580123788) (lf 123709622493385) (lf 3522851)) (node (lf 46732801122309) (lf 100617327796375) (lf 140202699579551) (lf 3506535)) (node (lf 32437539397651) (lf 175926222913568) (lf 16040943787) (lf 32437539397651)) (node (lf 123705863954585) (lf 14832771277) (lf 1024091) (lf 123705863954585))) (node (node (lf 95118293082253) (lf 12819226791) (lf 1810525) (lf 3375425)) (node (lf 117110136348821) (lf 106115557187765) (lf 1013431976714764496) (lf 3506557)) (node (lf 51129237069845) (lf 117111747322053) (lf 16980484325) (lf 51129237069845)) (node (lf 8265006124671490523280) (lf 14027432081) (lf 210015244632158) (lf 8265006124671490523280))) (node (node (lf 3288604689) (lf 11879686289) (lf 123709890977949) (lf 3342667)) (node (lf 100615985504407) (lf 103915996946589) (lf 1603340847951945796) (lf 1523770)) (node (lf 8117414155484147122316) (lf 15436792007) (lf 16040943791) (lf 8117414155484147122316)) (node (lf 1368103) (lf 1531274456545656852) (lf 3293443) (lf 1368103)))) (node (node (node (lf 872488965) (lf 32438613270563) (lf 9076798002144061571270) (lf 3375385)) (node (lf 1220629) (lf 169328347742228) (lf 69825498701915) (lf 3490145)) (node (lf 88520954912905) (lf 140200551866543) (lf 131407143297191) (lf 88520954912905)) (node (lf 35736342732825) (lf 972891882211803272) (lf 1859795) (lf 35736342732825))) (node (node (lf 10268778629) (lf 1062952877965025420) (lf 1008925627905638600) (lf 3375413)) (node (lf 117108257235091) (lf 1107989974220161190) (lf 53332690051105) (lf 3285391)) (node (lf 120407194837147) (lf 106115624304816) (lf 59930565189677) (lf 120407194837147)) (node (lf 123705863938201) (lf 13758931085) (lf 1040443) (lf 123705863938201))) (node (node (lf 918820095555379332) (lf 35737416622125) (lf 68725718605909) (lf 3522881)) (node (lf 1237015) (lf 103916399665325) (lf 1013430876934635680) (lf 3441023)) (node (lf 103914654638235) (lf 125907571875973) (lf 16980484269) (lf 103914654638235)) (node (lf 11476983971) (lf 15101206673) (lf 140204243271902) (lf 11476983971))) (node (node (lf 11879456905) (lf 12953460881) (lf 123709890928845) (lf 3391829)) (node (lf 118208171532435) (lf 7084401006900703232156) (lf 13134568226422339960868) (lf 138552693194836)) (node (lf 2080595991) (lf 44535120453641) (lf 140203773485231) (lf 2080595991)) (node (lf 1324087980348203042) (lf 121510599237781) (lf 3482023) (lf 1324087980348203042)))) (node (node (node (lf 10000343173) (lf 102816082649251) (lf 9076798002144061472918) (lf 3522841)) (node (lf 46732801122323) (lf 12148162708) (lf 123710025195735) (lf 3391845)) (node (lf 7969714099905612644488) (lf 7084410014100092207262) (lf 1108012517094375590) (lf 7969714099905612644488)) (node (lf 35736342700049) (lf 1925339) (lf 17114783975) (lf 35736342700049))) (node (node (lf 13490135177) (lf 7449468967) (lf 1008925627771322520) (lf 3506485)) (node (lf 86321931657349) (lf 105016045559979) (lf 1585320401457250336) (lf 3252619)) (node (lf 120407194820755) (lf 106115489988768) (lf 59930162339885) (lf 120407194820755)) (node (lf 106113677861009) (lf 1712209) (lf 139104127525053) (lf 106113677861009))) (node (node (lf 1433745) (lf 12953460911) (lf 68725987057741) (lf 3408201)) (node (lf 47830836387863) (lf 139100906021037) (lf 15772475619) (lf 123155772080156)) (node (lf 103914654638229) (lf 954875284611965060) (lf 139104127393965) (lf 103914654638229)) (node (lf 1017911383730471075) (lf 14295916691) (lf 1148553160883421374) (lf 1017911383730471075))) (node (node (lf 14027202705) (lf 12148170899) (lf 123709890863261) (lf 3539285)) (node (lf 963857191877664914) (lf 106115691405495) (lf 15369781444) (lf 1867876)) (node (lf 10805829783) (lf 57729796874249) (lf 16040960177) (lf 10805829783)) (node (lf 12282355879) (lf 990910679573217428) (lf 3383707) (lf 12282355879)))) (node (node (node (lf 13221666949) (lf 1053944579064422562) (lf 119311441764505) (lf 3522845)) (node (lf 29138736029701) (lf 20804198438) (lf 123710025162911) (lf 3539301)) (node (lf 972865490711117960) (lf 1581121) (lf 7449976939) (lf 972865490711117960)) (node (lf 88521357631641) (lf 5436448781) (lf 16577781943) (lf 88521357631641))) (node (node (lf 24740957888517) (lf 16040468655) (lf 14832853203) (lf 3424567)) (node (lf 117108257235077) (lf 855787295844221082) (lf 123710025212065) (lf 3375485)) (node (lf 981871590655615122) (lf 55530236715013) (lf 16980484331) (lf 981871590655615122)) (node (lf 7084274890716363292816) (lf 1513254010118275088) (lf 139104060407996) (lf 7084274890716363292816))) (node (node (lf 1140957193) (lf 11879686289) (lf 68725718556701) (lf 3195211)) (node (lf 10256777031044749778962) (lf 139101174472885) (lf 1876069) (lf 1474612)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 1648378493627318318) (lf 6936696433977169445004)) (node (lf 29140078338053) (lf 1744981) (lf 3227907) (lf 29140078338053))) (node (node (lf 1812127763) (lf 12550824099) (lf 139103053717661) (lf 3473751)) (node (lf 1261025489527685140) (lf 106115691372719) (lf 57731273252903) (lf 1261025489527685140)) (node (lf 12819095707) (lf 119310502125765) (lf 15973843120) (lf 12819095707)) (node (lf 1035927981531652258) (lf 1761367) (lf 3244303) (lf 1035927981531652258))))))
set_option maxRecDepth 524288 in
private def p2487148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x227607284129137006427b489985620abc07387d8912f16142c383b10a420e6217fc30105fe016a2f7c5ef05112256189831500b5224e0198078912314f4447c4d309e92236018820891071344441488b84d60cd2293c527043522261098226910f09b401a820a891b123420045d98d76176400146538d6e194a442c0370415220e2cb85690a2122062a685b890ff105420b83d9095521f60368017021e00e243dc0a510f30a2c43bc75507c5199e333839090eb09cc167829890e70284438c1030c2b18543488637051521be2c583f490db11fc1fb486b883a0fda434c46908891ea615982b1048e1ea2433c271052d219614b859307f1218e22983e28e4f0c84393885c81a3035406885e090c30cf4273485f8d32139a42ec0d905411ae61af85068c2f07cc3b946138d72184a2fac5f50c2d17f62fe80528c7717b408145f78c7617dc323832482870fec19c837a8107020c0a1485b831e02743bb485987520e9c2e046618cc20e42337c18f06491396272866e90af03ac20a4855895e03fa429c0a1033203fa428c0a51099213e19e83e4909b1154425c33d07d121260cc8324908f03c4159484581d60ac2421c26b0b0d042608482029083155c2e0466383e60aba2f2c3910bca198a0e7c241039e087a41fc6910c2920f626987150b711c861a784f68d371c8430945ef8c6a17bc34d84e8845b0b5c10a822c9077134427a4839903a20d241bc271056520d610484f509ee0eb400c83568e9f069c3a7483381d60aca418c4d10b3a0d8428b482188d22082366c0a1052119e63668678905f09e417b82be905b020c220813e905706dc134833490530b1c3c4482782f62096039805a8c0b000c05485d90d761812411c35107e920861ea83fa903f13443da481d86a613da40dc5650a7e15f240cc56309ae144240bc49707b2103a40ac0e700b5204e12c805a902314f426984f2901f02fc1fc47a384de1e8a406c3cd00b51976039823f00b5176e2ed865d0721202e0bf813c838f0d843de858f0a2d070e0e18055038d147e28f84e69013060422184aa900f0dec0328378900b0284145480389d619d638e82888ce315b412c85848be31ae433843e78c6e17c433a83e68feb1fd402d8801825a0c2c15f47f584221fd23ffc24704151ff61a584f28ff70d8420c47f989aa13d23fbc65f07211fd618482bc8c3b17c430e47f384e20a523f8c59b05611fbe187831100b51fb624e85990ba51fae10982c28fd302ec23f83d307ed0bee17c82fa8d8705e4361425584aa016a3f3c2d90b791f9618682b08fc707dc18482ac8fc3163c1fb47df8ebe0a4a1e0c3c1099d1f761e4842d099d1f6e182830700b51f660fb805a8faf1d541f247d5842608a23e9c25904151f463aa828e8d87090c02d46198d8618623e7c4d109ed1f362a384f48f9709842a78586837f131c267817b037d1f262cd831505611f1e1d683ab0b711f160fd82088f870ba414947c18ad217423dfc0ad052d1ef61b0859d08291ca639485068f77098410647b98b1213d23dbc33702f20cba3dac34b09ed07c60f882068f6707cc13d82b28f630a3438e84ea876b09c4149404f844e08a41da804e85f70bec02d47af8d361ad433947a783ee1e9c17f82b58b1a0ad23d6c1f304f60ab23d5c23d0f5305e402d47a785fe0ab23d2c1a500b5187e2fa861e8f47095c02d46978d861a5a3d0c54f0b751e7e1ea83f68f3b0e341c583a506b51e062c784d50f020fe23cdc49d0f331664209479785be0a523b4c7690cdd1e563af82968f2715542dd479186420a1e143878f8e1219223c6c42b015e046a3c5c25d0405126e24d84448f1309cc149478787920e323c2c3c9099d1e0e21586ec8f0302bc005477f87ae023234cc6b90d311df6135857e8ef71094378477984d616123bbc2a101fe18ec366860e8eeb014c1c885fd0d7a197a3b9c2af0566060c07b43eb8b1e0fac27b4771864a1c9c150476f88fe16f2398c73106511db625a876b8c9a1a3e348868e8d831b043b4c6c30d151d9e32483288ecb0f4c20a46458bea19123b1c455032a12d2365c6cd0d951d8626885128ebf09dc3aec27500151d6e0be808701e91d6624884b48eaf0f4c209463f8d7218fa33ec4030d9e18e635c867c8c6717d431c463187a6103a2f6c63109cb1b0c30844e189c21b142f686330ce20a2427283e089c316d427184e105120f843aac7330c6d1d4e00584d50ea313dc27a83ad06ad1d3e0dc805a8e9b117c1f1474b84d6069419a474980a600ac2fd86bb0bf11d1e06382988c07011c11745eb80a617ac301474588b612d23a1c1e105111d060e781fe8e7f079c103473d84d6081239dc05b0066083239cc54b09e91cde136803304151cd638686c48e6717c433a47318c921cbe36186c08e5b0f3c265472b87ba1652394c6950d431b3435047278c8e1c96366863a8e4709b410680710b0d1c8635c864a8e3f05340a4803f024e04942f0c00300a6177435e85fc8bbf000c2f085de8e3b18d438dc6b50d35193e2fa864e8e330c0c18682ee8e2f1b0c337471588ca11d41cc471380aa015c18b471180060e442ef86b70cc11c3e23885b88e1b17b4319470b879e09b42c245e9800617ac2f447098d8618c2383c2610afd18ae02982530bf61aec31547058366068c02d470383f6082a380c44d091a12d237fc34b07e9) (ReplayFast.packedGroup 6 0x1a4a4e2c06f007208224e1c27903ee0c2415749c189b2002a4dfc09d109926f626c81f50a2526ee127898893730f6c078841891a3146c46843bd877a066c25c49b7877a12da35cc51b0d7126d619d833f0e2126ce248840093630acc0c182ae935f202420c49ad849208124d5c35f01b2244c28149a988ce11124d3c593052d268e40e83531346134c4d2c47d08d60e621d5c3f907ee0eac1ac466384f6198a4d1c81d018a163c1fd49a186be0de24cfc031069e0e2207bc1fb0565021e04380f6933700c41064941832a11544a047df93361f7a4cec2750525266e061829a9333149c35249978ab614524cac2430435264e17b832e932315b42e84941928212d24c6c27d05fe26324c7c2e7053526364c6805a9293016c3ed89490669263607682b0931700d410649898b621dd20bec59b0b421bf424886f081ef05f407b49878932174a495c1fd0565211e00c835a80df081403782088aa7124449544b184fa211a15ac76909610ab615a82ac8a87150c2a98398930b05d441249838a9a260629f839883af090c12381d691d316644744785884e1e124bfc2e70e8d1136226848f096925f607585a112f7107c3b2497981ce04724bbc11f02ee046a4bac49d0b32103a4b9c1fb0b3e0aba4b8c03704191f062cb87c092df00dc1c6496d83ba177a4b5c4810a9a16fa4b4c1b112d123062b184d7118125a60d0805a901b228c4b2880c92cf12742e749658ad2165c2e781870ba1258e097844492c30edc2c2495f806a0e22105c24d04150ca60cc832892bb1c5c431495b8cf2101a4acc0d906be191620286830c8a0a8a4abc0bb07f9235e27388d706f1255626884d503fd254e0c280f892a317fc33948f7891623da4a7c09b031e18ee31d8290929b11cc264494b8bfa1774049828a929305ec2e94947814221dc4024945802e08224a1c0190411087e025822f044e149410f4941924a1a2a360c6c10b69244e4898406927f135427b84f50aa60d5a49ec415081e061449dc08101e924e649388488807190c311840290ff104420a887f0b26061c458467d8566033c33e85c68ed31da41f049358b5624d249bc3d307e924d62d68774926702fc1fc8019023524c623483f6925f0d34407492d81b224aa11fc5870afa08fc2b9492b9092191c494c6790805249e3c7828a924b1c5c1f149238eaa212a490c2df0fe5247e3118636923b028435a47af89ce1ebc1f0491b83c20a42272c18f07c6139407f48d38806234c07f461784ea185a48cc19101fd245e2a385ba922b0eac27d49138c461a9a47bc8f70b9d243e14b886504ee09d4487491189a2145a487c353001524360c68324918b02844318755051521ce0cc88728f23091c12485d08023027c3c8832900222312485c1e505191ab613f86ac92130a0409882be91df217447788be902709b440949078e122012482c3c9071d240e00f83588113022407c490184f609f400548ff81ae034c2f048fd869623e427b48fb893a18c2453c30d0b36229a47cc58f07f11cc639885b491ef156c28148f58e6a0a22479c26505b60cda478c4d50e7123be311864287bb0f7413b859491db17c41f048eb89a21ce20b5c16b02e212d2355c5650b9d14ee29d83910d5523a61ec85948ff716743fd48e7832e014a472c49d0e5a22542ea48e38a8e16e2470c3c509951a161e484ca8bcb0654192446187421182224c44909690e6e1ce839b07d10e861f183a107c911862f2868508c1033600380cc91bf11241f148dd85d616f2041c1690106059246dc28b11b31e3c19248d78d2e195a46ac69f09d51b5e0cc818f0dad234e33c860e91a30cf427548cf88921144333485581b218bc31b8679107e1ccc45f885507c523360bf81870889232e17185bc919315341cc40b1818602c400548c788260f641cc48c58d36040a3fbc17d010e03e23fac3cf099d1af61e785868c070b5430146b784be080a35ac2a105161c2431e46af89a61652352c279061a0b1232cc2810cb11a461d883ad07f51a1e32d82be89370f5409c846309351a062c682be8cd30a043bf466584fe0b0a28cc11f022a107c07c45158a2a162428c465b8276002a32cc27f0015194616a87f487231a1c1c840038d0e000a2f1c6af0bc5182e35b860a8c0f1adc30346278d7a1fda2eec6bd0bb9073632881cc82e719440b940158ca200522f3c6910bcd188e34886808c431a4432d43a38d6a0e8a2ffc6b50d4917ce35a8658874719a41d143918cca0e420e6c627039905ce31181728bcf18840b940538bfe014a00ac5f30029000e2f380028bc7178c00147f584f21fd20e3c59d038d21a61ea8868845b151411647e384f21f8a461c037041120b613a87c28e8309043a04527848a149a0a9c15310590c0e1818334918316741b08510917f036420148bd8c1a180630080528bbb177400147ab80e61eaa45dc4d503ad22e607882b0916f1274133c3c90842131a12ac26704a91ab610982bc8cbf0e442af865f0d7a1ab245ac02f023922ce0198893023e0ecc00d80509163168407982b0915f10f42e948ad8ada160a455c0eb082122a613c82d5042a0af2453c5650ba11aee1d383b10b0518960e981d183a216522fdc0530bf61aec31248a58b3a1d8220bc54b09f51046208858b082d18063578600914715a42c24489828a1222450c03500f1227e2b285410b05)) (q (ReplayFast.packedGroup 6 0x1bac3788147019e16bc37381230db20c240b9412386be124420386390d9e048a0a3c14702e7168c37d41478dda107c37881070df21e0c3758a9d0db216bc373800189220d7c00086d10c4610020a1c73f0a11000613c80fb032a12441af829d0b8e26cc2d585ad0ab61574341867f0cf2193c31985f30bfe1a241938193096a12dc1ce824d088e0edc1c885db0c5a18a42fc82530286141c00081ef011e076414741438a3616042a386f680030a7428381e703de0acc000858b0052050a091c19509220d7c20386830cf21a242268193096a0e74319864f0b8e0c9c2d5855d07221dd4330862d02e6048c1298147051e07640ef85de953b28cc3b74a6d806606ac08a436d822a067c358410b86da042c52dc0e70fc700dc154c8130419042e1b6803707be042c0be8a9b0db20aa408a80ab016e002c3b787ad03e61f8c1858887910e016a154c0370356067c3ec82a914b5042e1b6803707be1dec2488a9b0db22a74159810b03e629b23ecc7d905592a5e193824d04190db654e8107152e0f7c21780eb0b420acc0f386df0df21bac36c819508aa029454683e30cda17c4350868d09721714550836d0a112a862e28504952f0f7c21780eb152e02ac05b89010b420acc54fc1f300152a5e1ef842f06ca2a5c54ec2790edd2a5e07585a10566042c54b81f3022a00bc005476f8b5e1b9a184c2d90ede10ba120c309055a090415e4a998496144a543c455143d26de176876e8327064c4db4837831a12d228bc5471075041e2cf851704e207ec41b8107052d24ae05680bd0015145e374892b083e10ac1b181fb0b3e145c2c882b313620434381492b8dfa1bd449586d9150e1dec2488a9a950f07ec2cf8a87085d24ae0fd859f12562a1e0758a86925710bc01b870301ce067c49581148f1f1e3c144410b82162a6254dc6df151a1bb2495c59f015602dc480892b00152a660d587a8952f0f6c078808d101226e254ac0b50192002a549c13101192a461bd880700512a3e075841f1266002a41cc59103f620e44804a8d814a2502545c01f09ed2a260fd8a87928a2404159480f86a6203a542c3cd11452a0e07387c895030ea41cc4a7f805e00dc1d541fd920207f40054a7d83f60ab23d2c1b70f4929ee00c83aa94f31b6c2a88541073129de25185ce80ef01dc1e84a7594161b62539c34907310ad619e82b491af0cf446b4a718232047c074803300b51ac60d5805a8007000c3584a6f835629b608a80b70156002a381c8130e0529ae15982ad14d32974480495788fe255a533c57d14cb01dc2bf4a63912a2262530c1f30411297e02b81c48d5f1abc1a84945805e07ec1568a51128a1eac08a4a5d805e22d452dc7ab0405296605d86d8932f079c1ae899694af240445c800a94ab261c1cc49cd8ad21452059c0b31399294e2a4839894a307ec102437f87ee0dfc1fd4a4f86a213da1e0c46f084e0f021a8c3510731293626a8594949711ec2348a498aca0e62504c5bd141211a41cc4a478ad2259a3f2c2790fc929162328398948715a42be4a4185b21b9a51fc2790b2928f61ea8398947722542e985d1094e28e62b6805a946f15a4289479385da1e4a1bac37509d128b61e98a2c946b1d544e54a3385b21dba518c3f5003e0fda517c46908f60e62481c3f507ee1f1c4814a2d883a1bfa515c46707b227d2509c52b14261b9a514c34f001520c637c86f10dd620c437b43fd86960ff2513c6ed0db211fc37d439d896a0e7425b4a258df61b6c2a785be880712442014a23859a16ea50cc2eb143121162d082791089288604d828a943f02941f1491d81b2247250ec35f0801286e0258166943302e43f94a1781c60aca50ac5a11089284e23c82d90b810a5616982948e530d7c3948860942309443ba4a0f8c4e093c12885fc8e4f063c3934a0d85a60a4a505c4810fd711b41cc467583c219d22f6c9b11386016a0fec1fd055d136e2f680fe83af0b5410981d704fe136c09682c28ccb17642fc465181421b4a0ebc2d503ae1ab226dc2551111075e10980070fd60b5413f804d008e0e6417d87ef09b619940bf865103ae0c6a504c5bb076216f2503c709051528162f682908fd70b5409a86590fd50ea62c283a90afd280e1218226940314f42b2858293ff012c11749fd826a0afa4c0c525057925ae2dd896b08da26024fdc53f0b7522761ed889c81c3180430680e093f314cc22b85b48bf7152429e8398833b17ec0ce49f788aa21ea4fac135088927ce2c784f293e31ff41a5842b11f1254623485b8927f02744a8488d800e24fa10fc007043d185e00486169073223441c49c98b1a2722430c51b10c1259e2cc896690af168442b44b18b4212c24dcc5a1137127be2c48243049614a24f6c2df122d254622f84e48d3b0d7c19e850712a20f92310c35f0a360cf427586950d3a19e43108733080a0dec1f280cf0046023c08d49eb841a08ec0ff49e9817a0a5a4f3c69509d5279610a82c293c70d2c1fc46158c2a24624f0c5450b75246606c891893bf116c2da49dd8bee0a7a39ac7350b6903e602a803301f204724edc46308de0e624ecc33f03ca13aa4ebc6ed07a61bc24cac51b09d11a1e09d8281001200141cb8687132a0b0a4eac6790809274e05986d893a31be4488c1fb0b3e24424e7c26913152736062800a9397028442749c98b260a9c20c49c78c66) (ReplayFast.packedGroup 6 0xc8c486860d04a2093c04b83a1126917861ff84df0c06178c3058647121a1782305c5e30e4a0a8414f860d0c921934503868f014e182a306c323121a094412788bd01bd182e0f3816b046a07a40f583bd1061178e04b887883d308d406f81e911791556053890a82231bb408886e8895f2674495829a822304442aa842f0ef61b7c24884af0db217943b587628aab044421286eb0dbe12bc36c84550bca192438b85550dee16fe19e83e08aab1f34446859104a512be17580b90535044637681110dd108d62f485e30c1a037c257816a822304441428001046a10bc0fe86d9045b1dbc0bec2ed006e075c026800b009608b4505817d026a02dc5398020846b17cc088828507fe10942aa81fd0db21e4c37b81dd03ca08d437586f7067a03ec2df87d7051516fe04b85e90bc6183406f8495031a0c24257c5ab119d08d637b81e503ba1bac19e82a10c7a1c9431f87170c8e1b3c35a890d06460c9404b819b0bbe014c11a84af0b8d07f60ca81fc8aab10941ff85f3022203ec2aa865f0b7e18b414f45bf8dd61bdc19e80fb051218dc38687330c96243419183250466066c2df45558aaa197c316829f051218dc38687330c9617944868323064a1b64119819b05da014c2e0860b088e0c6c06f465f854218b62ed863c82230444376460183b2077c30241118be61b6c3748111085e1dec20880dd01b6041608285e18c5e191c14582890646029c0ec8251049e1782082c4910e4a19e43658105053e26cc2e385010df1044621286eb07fe03ec08886f703c20cf4144862f0c6e1c3439287330c960a8414f890d0646094411985bf8c02183406f83e5812e0f92088c5470222058641d86f88223151c088828b014a1b643e684d3141616fc089c2d90edd044621284fd06ca151c386862d0c960444089810d0bca058436c44af895e0f820b0c7b909ea13ec446858f0b22134c20c80bd14162024005801d02c118b6317870d0e4a192c314c29f0646079c10545f380021b822f6c1d905110aae15e82ab0585157e11b85010777157c32f86b3077617aa2aec1ef0f7901de03b857e8823100c15041058e4a19e436581048637025c1f143098ed212d2155c17f027d03a60748410852b0a043954105853e26cc4cb85c6809b0b640558281026224241618215042204140af8163009a1faa120c281026227941cc41fd8dda1b7c05288da83df033c150417d816e286a032c0650971048e052828a820f09cc14a40bb850202ea082c179063502f61ed89af011902ee1ed8a9280031bf4374800104e20acc00080bb0b421bd40be86f0817702ec019800104e2041c05e80ad01c61ea408c40bd81760004017827100161ecc08282968177000413882b3017609c42cf81fb13621c0a05dc107000209c405d81230b420d9c4f480bc82fb124413886ed06121b6414b808f128102f60be838b0aba1e7205dc1070002048c37a858904e207bc05e86f90dee1bac248835f0176051c047866d109e1bb205ec297017a1d420f7c5a10de1048e083800104e2048c106417d815a038c08d4123902609b407387a912f102ee4bb811b1026033c39f85f280031bd40b986e90246041c00080bb0de21b64248819508921bc4248859f03f629ac07180cf02fa1a2425a844703de0abc0fe8593146107be25a84470b3e07ec53580e70e0600cc082805b0fc22a620bec4911251048e08380010b3e02ec0fd8a6b0de2038c24881fb0b3e16bc37382790bda19f401981ab0ab6047c28980b7138102ee0fd859f01d612c453e87b314ba002a000c10703de162c2d0836701761b7c37c86f10db205f422480010dd6296c01b878d1266047400587ad02f216040e240018b5e048c00086e6817707bc2c58107017618a4316876f006e163416c824105560b642de85bb1302282a316c5a10df21bac37886ed02fa0d7c3b7833d028e0b6433683e10c07111c2de455d94c228a205dc0bb10d909062c68801023a090435841ef820e157401b860303de18b41b386d101ce1dbc4e1858100b51b4601b867f8f66046c3c68639817e002a0f7c6df0c0603ac083855d006e04743d9878f0dda1b6436881ef0562164c209848b1519180e2ae876f04f20b6440087e28abb041c1b2855d0dbe180c31686390de1180e33f810706ca157436f8603020e255c19c89b70df21bac37886db0a360d7c24881e1028e279a301c6df0df21bac37886ed0ede188413c89c305b2078440088130db6016c2a786028cff041c314867f0eea0d9c37b803714c20e341c5834f00162404071811d00ea1ea23bac1070ee91e3e07583d30f1a2a3a3bac03701d604743ba86d103dd1dd601b80eb023a0ac41568593120207dc209882713351b4601b80eb023a2114341c7ab041919fe08383650aba1bc436f862d0c731dbc37c86eb0db2048c000c0cf000118b63788491089118a637b876f05b2245a2f9c6b906be244a2edc709051116061e6838c8abb03ac43f439d873a1c043ba448f86960e1a226c5a101d6046c08c806d0f51112654d86d88723123c224436d8f1e0c92083c1070df90c9e03e840486330954101425f84be016a0f7c17914be0c62083c6f5020e16bc37381ef02e50c2650c81728567030414b425392560a5a0f7c2d30fe626744954107820e1ba20a3c6790801042e01780b706d9041e083810b0dbe1be43768783083e))) (q (q (ReplayFast.packedGroup 6 0x15442c34287831e026c14383248aa703642a9462185a21d1a2f9c7cb0db5171e23888e28acf1b6c01b87ba8abf079c392829e839702bc31c419d86961ed40e588fc802f1b4c2e1831f0002005c0b984710abe067401b8785034e0aa22afc6d30b860c7c00083e5877605ca0cec173002e1b4c2e1831f000210a40a3c47112061c3c06fc3d51305005e2d186fb002e170c18f86d30776000200bc5c3063e1b4c00080170df205cc06f842d0792051c2be85851306204c23281a70fb9037e06f86df0b860c7c36980010dda05cc00b86f90dee1bac0ce81e10db6153c3e58707078a158c1cc84650b820bb41bdc6d9047f029433e419d81be1b7c37686f70dd60cf433e80a50db2037c36f86d30b860c7c0008173051218d438d86f709da16bc50941478ac615ac3a78715099d00a652285c0802f1bdc06f86df0b860c7c369800109fa168c37d80290dc206740a38037079224143e583390db60784144862f0c6a1c9438d82a109da033c295857d047e0e542b3835b0e9e005c08b41478b86037c36f86d30dda13f418f81470001067618f80010dda10b40a3c6eb0be60cf4401867d03c2029436d86d90a9e0672014c5c3063e1b4c00085a30df61bdc27e80290abe00a436984fd01be1bb436f85c3063e000437583650be60cf42e386f10c420d7c0a381e503ba19543368a9107ca1992014c6d309fa037c37686df0b860c7c000842d08461bac37885f3067a0d7c0a386550cda1a541bd880707ca2764275802903ba19920a3c35f028d157e01b878706ce1684075855e82df04144c1870e81bf0a140b785c3063e1b4c37680c1000210a42d186fb08e2037a2e2c6190299167e233839882df1dbc36f80b101c3168c2e286fa80ff05bc03f80e081ef167c07b417d83aa1372078ca8b0ea102ee07880ba82db05f43694067864a0c8c033816c802b026400a47558b3e2a2239ac59b14c511862d18460802b0cfc00a472b8b3628ea394c51b0e51090616a824088230bb420840ed84fa03b218dc2d706351c0e215892e8b0300d42c04701859e1f52368c59b147d1b3e2cc8a768d97166c3f245ad8b3e1be204bc097051503ce079805a8b57063c04e80fe89731b6416884b9053511862d585ad08c11ac6025800a8d3b168441946898916287233ec28b0eaa213a291c52309b919ae23a8840833b11e417685c082db05b40ce46638316239a120c13102c6119c23b824083c71f1c1ad4015807e078c012801511a904ae409865f03ee0812076c0ed0256023232fc8130c9b262c02d406180c218aa316c5a10cc6295a306c9830732182e23a85b88c1308f42c2460393d6250a2afca6b023a07dc3a741478d42157c0a345f38df2146c2f0c3bb0ded171e2d080eb10ae29ac3d983db001607dc3a788b48b8b0b4c2dfc5bd0b7611944c1455f8b8a140a1ddc547107a1f321c8c51b0d39005e00b801f12090d56127835481631bd4032c5c3063e0f7c1ce86df0b460eec37d83910536168c1dd86fb0722019436c899d0161019603283ba8aab09cc5064545803a0d5a25cc6db09721b621ddc31f0b860eea280c54b0b0d12e60eb80b0892b0ecc117446188c20f8a1cdc9b11026080a1c8c2eb0db2019622a809d03321794032864d0d1e06641c840658c961934309868f00ca040a1c8c4b90722192432587170c26040c1cd83e8877f09c43e1439b87360dcc1df44118b7a278450543bf877e19ac2d5862687770004369439d84ee1ba21aac5a514210d0601182068637151410a822886130d041f442b583fe081a13bc0010da61bd43768237814224e2116c90d045908d605c898e845b283c19141fd8e8614d439a41e9921a0374249895b0c8d072e05f87808003000437e411384ee1efa000c0010de904161ea89308003000437440df934e0fda000c1730002041436f400183fa17cc00080df0de2124420880dd022606542f289dd0c8e193433c86cb0d1e26cc2e38701096e16ac2af41138b660f7c36c8a27022616f206fc0fb07fe0f4c3f486d9032a27742f286470e4a0a84326868f0c921c24144828b0396004c04780950bba0fdc304844703d2037a0fec0010be6107c378842b0dd6044436c811303f9044620880dd092204420fec00107be064e2d98a270b790006000817282fb12bc36f416b81721b62088c1950bca2774323864d0d961a3c2e381930b5608dc1ce40018dda1ba40008105895e0136169876e800300040fe81130db1000636f85f3022200040fe86d902d61bc4248841101b6037406781050db61e4c37b804d0cda1a2411683e307c212d4047833d03121bac01b8116809b1e4c37b84910be6000439286790d960a7c4d985c70b5e14042d585ad046e1b9c1dd817d009a1bac22382b482d717cc0fe86d90222000407d85e10db61e4c0b5822d888e1dbc026c79302fa075c026800b005e02dc025802110820d520e3c0a706861f5c2aa416b8db607f436c816b0cda08b40e341e9892a20da0e3c6f70b7e1baa0b5c6f7038e1b6c1ff81fd0db21c94150829f02d61a4c34586330e2e0c6c0f48495031a16bc18486e7067a05f437541e981f6037c30485dd03960a220b5c725053e0a8437b81c701f6178c0b541c7814e0d0c1f3855482d705ac0f380cf07fe08d40f481eb077a1be40e386ea8bc30ffc2f086f703c20a2431786370e1a1c94399864b0542) (ReplayFast.packedGroup 6 0xfc618d81970316201431b870d0c9620fc2dc85bd047a166c37a89830e56066442986cf07b2128c19080cf0ad215d4222841906ca053c0aa8082846f08dc372431b8db2062c11e84790b7214fc2ae859b073212d444a849903661cb2184c451061108f60cb828503161b642ae831b08da136c16c85b70f0a0c7c2cc83990aca1aac2e884a7062e08f42bf431b850a0c7c3c2812f8b321f9c2dc855d0a7e0e6436783d9094611142b685d3025e0c5a0cbc1970dbd099e1ec84a30eb5065e0cb86d8846305e418b41978a86062e37d866b07e219ac133818b0dbe15a4118859b07be03ec36c8947088e0c6c0d981968637239421987488317062c36f82318142249c4a38447089e117419281890d0a12641e48323049a0c6c36d889f0c720e620c5c18b04621b7a0c5c6df07be03ec0c583ff0866251c192844703121d263fa862b8b36065e44a83ae83171bc411883250316065a118c9070c91065e192819703120c8c24e83650b36251c223844f08ba1cb4265831b078a18ac11880f308320f643a442678cd6099a2f9c965062d17862e6870a84cf0fc42f086d9063e1e04378849d0fda099c23b87650be517863c286d9148e17823c2c6f10f031b7c48e86e08bc3127436b81890bc218b43b2c49d14561d2652489668daf1b7c37086eb0df20284402862f10e21c94013802501a117b62e785d30ada1fbc38285ec8d9b0c34157466b8cd6182a349c5490af919ae37d82d18db20b44316c5a90dcd17ce24e85f28bdb17b4233872c8c171f7c36c45f392ce159412583170e0a05fc2f0839907b226a22f6c5cf0aca0e642f0c47711c1171e37d895d0de901fe04e85f5020602740c785f50c3e16ac0a4814d00be01fa2dfc0a110f2111c46485b88b5f1fb437a455d8a9a12042dc455380c61d222a2c2710fe1150e17584db92d616f225ac9870c1912462a6860a805b09c4016448f88aa0522230c00f0e91100e2d3871087e31b7c46286f487cb036426d43c7814222fc48f828a818709542c140458e0a11dc396402d91620e643168813078e0114016829700f2030c0e143af8ba617442508a388093174c2e88987094201221cec8131141020e12688a0809315b42b2870500b60e6423b804901050d3622e80e082df016c0abc12d0db1038629c85b481630b4436c4065875e1512026c03d014e077c148403d8bda177a014c2711429005e0b9806502de0134517801713c21b6a00bc0650052005c05886e102e605bc23886f501c21bc420e83df13ae11fc36b85b3144e111c02685e50c92186401e814d011e0fe41a6815701361b7a0abc75f053100f6014806507be02c4370801702e611c437a80e10de210742d98a270bca191c39281570df200f401f80d1853e0a840f681eb01a105be0b9804d0b79055e37889d70ab9013603283df02e616cc00b804d0dbe055c33e8a2682af02c4370804d0dbe005c03283df0052055c37a855312721bc44eb808f10d5055e02686df002e055c33e86d8816302c436c8173153a01920abc02900ca109c0b9816f02ae1e121b9c2eb076902c605886df0cfa005a058c1730b5e0dcc37340658dda02c41f28064850f216c06c86f084ef09342c340658dda05cc01480170b860c7c03286df04ee028425683c9073a0a1c36686370e6611821cec6df0dee07842f94355873a109c1e4848f0ffa0d5429e89da873b109c2c784d313b61bfa1aaca2d103e0d9a18dc3250646062c1aa41bf8c6620120a3c8910731038606c8402817b0f242c081be80531dbc0b98029017a038436d831b0b7903860b98029017a03842de84690a8616ea070c0e10dbe005c0b980bd0dee07841438a330db102f601480e10dbe05cc2e1831f0b7e0e72014c76f02e6124400b80e10dbe00a42e182d90db2063c04d8147096a1bd4424864b0c2603fc06785470f9a1ee427d883b0b2213541a9836500161d941f880bc896b051c0b985c70921051e07086df002e05cc16c86d901360b5c36d849100521bdc0f082910e1a192c0a388490de9051e20d814689231dbc0b980e10dbe170c18f839d0dda1bac00b82d70db617841ddc0a103c228d414840e18ede01343c4406581c202c4376404d809a05ca014c76f002e1bc40b985b307761bd40328199092200a42de8447144e12d434981118c9e1792014c3bb0dea00a437586f106c605cc16c86d902221b8448886f906be1e042f243bb82e60eec014437385a60ed2014c76f0de200a437a80170332170c18f878d0dbe0e7437b86eb02e616cc1b983750db6289418dc261063628ba1bac1e106d90dce16b82d90db61b640f0837280531dbc37b878d0dbe05cc01486ed0b7e05cc00b86eb05ae0b6436d86d903c2026c4a782910c6a1c6c387852b06ea13b2014c0170dd605cc4e586770c661b340f086db04c2153c16b866b063600a23c6c6f102e6038437a804d0922005c1da892d0dc1100e201885c81c303843b747818c8e19e44d9476b831e026c3bb44eb813618ea1bbc28100150dce248809b0c760a4431b86350d1e1c6c25b837706e613aa3adc4190eb61112310c2730c411ac63b5862c8483075c16a816904821ac23bac5390a62199a063c0c710cd1dae06482968ed3294437c40f785aa09e445489fd073101be07b81fb00de03ca3a7c54909e51d1e392885c8e2b026c35a467d831e199604d88da8c73)) (q (ReplayFast.packedGroup 6 0x1bb4387862b130614fc02b84990089004609786db018e1b7c00886f7009206641ba40498df618b437d86db018e1b7c0f08535001e1bb402486f1061a09e437a859b0ba215a42b6831b0df21c141e086eb056226541af80cf13aa1a52024c30d0b5d0046008800f0dda11f42358146802304bc36d86fb009218b400786ed0df6031c36f89a3033202cc378802b0a6214e404983290022192438482b5013f169c33040938332088c1b6402b833200ac1d0832880570664128824f11b20a2c144809f0126076447f894b0bb2124c2fc83950d7e1b2436386790bea1a3c2038101096e0dbc01540b387a61b4426a800b016602ea024c6f5018e0c7c0e182f10b3618ac02481b30e16173439641c38dea166c14e40c7801e031c376412f83861b6c1d786df025e1d0c1d986f6825f003c0a285b3144e1b8418f862f0e4a04bc42e86f08767051400785b3144e238a1d7c00f028a16cc51388dc872b169c2d285b508ae0e521d0c6490e6200443848457089616941cac661056b0a2c049803c8387070c0cc86db0dc21bec1ca86df0742094412785f705420c9406a86490e120ad21d0c199065219243848289051616940ec81df012617a42d387750e22115c3984395801e1bb4310862c870b14d41a1c1e113290ad614481d90685070e37d862d0dc20ad40e14381883623ea15ac2b50db50d0e14481df12950ad600786ed0dea188436f818b06860ad437b43438e8618bc39282a0856b1bd400786ed0c421b7c0c5829d0b321bc435a87470126027c3178647007a0c8c1278662853b17b413b85e10fdd0a1e19c84ec84ef17444c383af0aca09b412fca530d79091638e8994843f0f9414541c38dc2003c37a877103171bb406780d90de2275c20d879a82bb07944b64143894a258a096c143025a17420a1c04b1406087a096c04b043e0914113410383ae242415e82bf00160844096825f13fd003e00b800f0df9035e02d87ef1321011638280450b3e1cb203fc69b0649018e04e874c805b0f342c3400f801e166c031815d050e1bd40c7802d0f8215a44b283130b9e122c409856908aa203437585170dee26fc2f8868d12c212ca016c06302ba1bd422a809d031e0e8401683670de205741ef80fb08621be4007859b00c60a1c37a8455013a01fc06b852b0a8e260c37b88af07c6225433985810e36218437540d78df200b4378807f001e166c031815d050e051406b85d30e46225206bc3df087a12a42428315030a0e542a285bf0dbd01fe031815d050e1bd422a809d031e16e4471852b0a9e1bdc36d83e3049e094433b86730bea187c38d85ab0206053443080d708c100b6031815d0dea115404e818f0742018c0a2815d050e003c02f872b07fe1be42cd829d0dea115404e818f049a00b42e7855b0316153c2a385750db61bdc127807f0cee1aa41f489bf06721bac01a838906ba050a0c5c00f0b36018c0ae82870d5609340a2805f0e561bd422a831f01f6070c04e83df03160e641ec8277019e139213bc799083210dc1c085868317093422a809d031e0e9c1d980790046040c4928610805b0934031815d001e1cac18f814501f6070c04e818f07be128c2428395074e0ecc35d80790b9a008c0818611140e00b436f405f8b3616f42dc88e30a7e260c1ec84a3088a174c15c880b001209f426e88e8801f018c0ae8287031605141ef831f026e003c2b489650d9e121440986ba801f1b84031815d0dea115404e818f0df2003c031815d050e062c2cc86f907e21aac02f839907b2173c2b6855b0ba61b8437a8455013a063c18f824d04ee1b9c18b81830832104c1ae83650702161c2a785470db61bdc1278251056a18f432086190bfe1c7c0f58508856b027414f80d103d60d0c38f88ed0c3509de126806302ba0a1c0c5859907e21aac02f839907b2173c2b685d3063e051409b80fb03861fbc18882770a9e16dc2ba868701ea10642098365070a020c0288007056909de031815d050e062c2cc83f10ba61fbc0c785bb05a61b5c1e6827680bf1be4370831f00c605140ae8287031604dc37a8455013a063c2a683a704ee003e19086470c92192c39286190c260534081800f00be03421f8c06302ba122c37a8455031e1db433741378b3216f42dc89830d9e0f64251856d088a174c15c880b026e0c5a143c6f5013a171c11bc6490bc905760ae8063028a0a1c11b806302ba02740c789830c1a18ac2dc8565079e111c2c1824d07430c844928648846f08dc2cd83df01f6119424c89870b72173c18a8575098e04ac219423789220c6c2cd849d0fda1aac18a860d08ca08da18dc59b114e0c3452a42878df618b403186fb127e033c365815c847b18b437d423787b2291c24e88b7088a0d944dc813c832f0c34316418b850e1b820aec06301f61b840ae82870b32127452386ab0c1a119445b836504cd057637d862d0dc2018c0ae86f101b224fa0aec45f013a063c3f68a470fde1be402e83e30cda19dc39285f50c3e040c0a6800f01a1056629586bc80c71b640c58197014208f418d8237140e1924308868b02b2104426d806314810566223859b0dea136c505872b033205640ae86ab02060c842458023049a12cc1db8078846f0c6c0cb818b0b7a1f9c176823707e2018e40286370e66028441f870d0c961b6c37a86f1033221cc42988df0642018c06b83a11375) (ReplayFast.packedGroup 6 0xfcc08f419982ba19820cbc3370662098c17d41558596062c0d8896905f605520c5c331066e09bc17d417d859a264a0b8c02f041905660f9820481e30a6c149859101e1055612d832e829f0cdc19883010f45051e295833909dd050e0c884ea826f025c201412f806e107c2d080eb0cfd04b62d2834d013d00061ec840f102e128c00040e587b6039420a4111866e0cbc0db82fa820706dc19b410181b21c52008c0110df903f604d891881ef10241b140c989161002063c3cd0b0902f62cd86cc816b09d414b4093813a2462043c2b70486086203fc35910dd01a62cb8a3680bf0e4c1cb8558809f0064301404582e20a8201ac24f064500ae2a48586804709f445c4011802200ac2cd8023077e1b7c00786ed136e1b6404d818f0a9e09842dc870f088e28bc37a889f0d560edc24584b3138e0a2a011c6fb002200ac01186df0cfa004401586d90c5a0c3413c82d501ee154408140238b36003c37683b504e20b9c14b86d9011e032405a818f001607cc3d989b1019e0c64011807f01f900ae008802b001e1bb401a89b70db20ba433e86de806b2784504402b8dc200d437d802b0dbe004413086f101b2003c376885d0d6a190c047883f041a008c080818903321bd43b586d908e60904316402b80221b8401a86f101b2003c376802b0b1a25fc02286d880571bec008800f0dda098437080350de20364015818f009e1bd422d85a90dce0b3c43a808f152a03fc444861100761712027c011001e1bb4130802b028a0c7c07d804f0792109c44f88a313b60d9c05e404f8022003c37682610056063c37886e1063e1bac1b1804f0df215a43858110809f03643a389590c1e079c1a08100806b1b8400880350dbe004402786f504c2066410281e713b9013e00786ed0316106c24e87710cfa06244a686d8806b1bec00786ed07a61664130802b028a16a437382cf04e621d42ca80c9152a074c0ea804f111201a4103402b84421b6425c82e712fe04b43af4011806a004402f802b001e1bb418f80870b3602cc38c82ef0ba617443e08565145e16e4471898307aa110c368817d0d49021e00786ed01f609c42cd861700df2a5414b402b8df6017c37880110db21b6c01a831f01f601bc36f802b0dea1b6404d818f001e1bb404384270dd60d8c06380930df1037e1a8874e812718ac136815901261bdc0f082450521031e0fd89cc8127166c0cb82768057026c0c7802b140e024c3b340878db2026c378808707aa18ac13683cf02b2031c263848b025e1bdc0f0813701be1baa09bc2910c6a1c6c31786790c7610041b5837109dd04be1e7826d1402097a06fc581150a0d9a043c62b04da0f3c06384c707ea021c24c834714921c2a063c9db114e18b2043c62b079e166c26383f51462126448086af06b20eb435e406f8b360ed430b82f3061a1b2c2e880871331017e0088035018e003c376859b016601bc38c87c10ba2292c02f406f8e5609b402b80b304e201bc02f8a2f0b6e15942bf40c78db2063c00786ed063e031c1da827105e60c3435840c78cca1b7a04cc3a7112d012604d8614806b00d400886db0db2063c370800f0dda0c7c02486df0136031c03bc21f0de1012600786ed01661b6402484ad0dc20c7c07d82d3018e04bc37386f100ee0da404c40b393f6282204cc0d9031e1c9c12782a10c8620fc48c81010132154c24981250bcd01de059847b08d228bc4c1881b0aca01da059c5b901be02ca097c8e3112228ba063c599026e11a451789830aca1aac2bf84a71025012600786e10dea062c022c18f0ee100d6008800f0db61b8436c818f006a1bdc02286df01361d0c06386370dea20fc0c580fe808b1bec01a86f70db614d400886d9008a1b8418f86f500921be42b4870b148e04441b183c90ce2259402d41118ad2165c3e085150fde1e442f940498db21bd400786ed063e03ec27e80490dd60f24213811106ce02f43c3838707e600c43ca41118b32127445b86ab13b5012627e800f0dea062c0c7836906ca01244ac81e70e8e183c32381010642008c10540498dda1bc44eb841b12e900d600886d90dc200d436f8049018f026c05dc28b0e1a020e32585e48093026c145862f0e4a003c37a818b054100d600786ed0db61b640c786fb0dc20c7c024852b0a6214e401a8891107613ec3fc84f50df20d4c1a8800b0b2210e403d80b50cc208b414c86470c960bcc39286130cb61dfc06780ff054602640f585de8093063c01a804588b616d408886c8806b1bd400786ed06aa1bac44889db0dc2062c02486f9006a16242cc87b909ee1bc41a8835f0c5a126424d80450e161fbc2ea4045902615b42ba805b099601b410381e70c8900d600786ed06aa012437c8891006a0112024c883148e0d8a022c00f0dc2062c37684fd06ca0e0437887470c1e191c080832100460934103879103fd00d613a87f909aa152451e8594802304bc00786ed0db6004423f80350a5616e201ac00f0dda0dcc36f83b30dee011437a819903c211fc2cd80fb051218d4386871b0c9616e44c183d50286204c0248313112a00d40418320806b16e44c183d50dee02cc4068035079a0d9c1438388816710d4481408388fe16e44c184db0d9e128c2b4857510d21be40aa814f132a020c3754049930617442e987c10ada15d425186f906ce016c4ca84ed0dd60ce44af4045801e)))) (q (q (q (ReplayFast.packedGroup 6 0x472011c6f1084600342d080eb116a29740dc82a50f51003637885a101d628542c9800d0846240420988b5093a06e43ec400d8de22114373802901d60d94097830b0282005c15681f7142a164c2d080230f661b7c00586ed0dfa003408586d9032a0cac04b8413094e04aa195c455014a079c212814f04460cf428d885113921ec433686770ce617c424581dd0d42187c38d868d0a0a123c0a684b30a3e0e7c093430b8de203ac1b282ad03ee28542c885a1004605043d980170616109400586f70dfa088c01789c909460cac08a83670bf613e2195c02f104e0832185ca150b22240404b87210ded050608486e8812f03ac50a83650b26088c42b408d889a108c07583db012e02344dc817f0886142c3658140847302bc3bf421d84fa1a741ed81f7012d056613d81f31176056411c881304c2039c156830b1122087217fc8b30975053e3bd86ea8213042417f814f11160cac10642ff869a0424019820105fd0dce01b842d02390d36084814f069a1e8c19583e482130694084436d887a12a21b3c01f12010d36101810900660bfa079c9d106da13941a6836706e60d8c019824b01e5069e20d83d30b32103a096c1b9034e016a026c72f009a04b2128c599084616bc2e784d904a212fa177c22105dd17fe2e785d304a322543f7824b0461051e0a385b8849f094412780528bf3130425f83c9086517de26384c08037058c00d81648be707d400545ed84d625c2076c01301d9179e01b842b023d17860dd833486af0f141ab43a1837a131c0d483c900b60b9c0fc827707420d8a2ecc65907d9171e22d86c10e8917160fc87d281db14dc29780ec8b7f1c5c1f040ed83b61c42071c007005e05c418c820904b207fa04bc0e3015629b4076805a809b025c0264117830a045a2dbc4710b7116b61c683a5071516ae40985828b3f1594355849b018506ce0d9805a8477091427b8019003e05c428b811f12ee08ec412459d8a8e0b4c2dd459789320bda2c0c8130e7515ce232857188ea0e622b5c271150515a613588968ac701740684129897e0e9c2614127824e04a4388455d865e0cc40d487a28aa70d8c133440f8926103a2a2c2630e0d150e117822900d61b0a29dc87d066d14c621084bc8a4706a40de805a8a2f091446188348a2b0f241c64513879e130a288c71d0709143e4098584832f0b240cb832f037a0bea272c5ad09c91436060811f14f62192285c4430955131e0de81a9098d13f64488a4e89df0f5423186fe84330ac410c42f785320bda1dfc29307a60efa1a2c3450ca61982275c6510dd913960fd836a8197051406544dd8352016a1e5c3cb037a130a26dc3cf0fb50efe17883be89b312fc03a84bc89af166424986aa89a311c425e83c90a8e15d4481858b0b9d133e1e48586899b0e341c583a50731132e24985ce899311c42de44c780b61e8c1738584898b10b40dd84ba81bf0e4c06f439d80aa0e72155c1b7055512b61e18692885f12b42174431895a10c20e0c4ad0381071625681c4890f12b42434485895a1212241c4ad090510d6256843487a312b41e844ab895a12aa254c4ad0951130e26686f48983132c37a44bf89921bd225ec4c70de912ee26786f4837306e437a41bd837a1bd20d1c1a30de9069e0d386f4835306a437a4497892e1bd2233c4670de9119623286f488c7118c37a44b989861bd20ddc1bb0de9106e20d86f48847108c37a442188421bd2216c42d0de912de26086f4896b131437a43cf879e1bd21e5c3cb0de90f261e486f4894312fc37a449f897a1bd224ec49f0de9126e25086f48933126437a4493893a1bd21e2c3c50de911be23786f488ef11dc37a447588ea1bd2239c4730de906be0d786f4836706cc37a449189761bd2214c4290de911c623886f4836b06d437a4427884e1bd223ec3b1122911e63d1833488c309ac4424199833214ea084c7a503ee04243d3425d84ba0b6c197445d85260bc449e445180061582227c0e30d9510de0198734882b09f450b441183ea1cf2034c29d03ea01a2088c26b022110261358768880f135400543eb869623f41f583fa88070a6413185d087eb09142ca41a5834a1e8a18cc27113d10bde13185ce84af107418c417d859a05f417b882f0662095c4c243f1849a0ac4294419d84d614fc158857e82ef10ac0ce412f825e088c4be40f581ea060c0bb833287db0bec15f42ff85fe0cd21f2c0e705590f6640a810a855709a444941d78012084c0eb82aa87830f4c1498594877f107420743b585a616f21d9c3cd12bd0ebe16f8336875b15b418285d480d301a437c404f89fa013a1d0c8a50df10e5640c86f8870326f437c437589fa148a1b9c9730df10dc63e786f886df145c37c436d8f8a1be21b5c7610df10d9e41c86f886cb29f437c436194861be21aac9450df10d363aa86f8868f1fec37c434191d61be2194c8c10df10c7e45186f88637207c37c43198f7a1be20fcc1f90df10c0628786f883eb07d437c42f186c21be2173c56b0df10ad62b886f88563158c37c42a38a161be214ec4d90df107ee0fd86f88533165c37c42938b3a1be2148c4fd0e8107fe27e81fe84ef145437c426f8a261be2133c5110df1098e2b486f884bf143437c424d89ae1be2122c4d10df1090e27e8366848313f42b9422389fa0d9210cc53d0af9082e2cc826683ab00cc08b41c387da) (ReplayFast.packedGroup 6 0x1b620dac1b50db106f60de85128317062c2ae42e984ea29320d3c1a708360c2c111425787a6095a027c007009d03fe1fe82e90b75034e158877c817b034c04880fe80570f1401540a18142117c05e83e883170bec0de818a83a727e40e9413b850219a409d86ae82230b1c08840dd81ba0a821c8c55f0c5d0cfe4a8839107310bfe1af85c303c21d0c401862f067e1c9435082ff0542140c0f581ed01b61142164c3db0dcd099613286da84430b2436d401b80361b6a03cc22100f1030e06186da84fb09f436d4197832e1b6a258c5450db512762a186da892b23c436d41d783ae1b6a12ac2550db5097612e86da891b1c1c36d40878442021a02fc22100bd11c628086da846b08d436d446b8f421b6a1a0c3410db5113e35686da889b0884343444991121b6a21dc2210a4d10de3dd86da882f1e2c36d4047808e1b6a021c0430db501461108050842b085436d4225844a1b6a20ac2210ab1012e02586da8427084c36d42ed85da1b6a10dc221043508ae11586da845308a436d422f845e1b6a179c22105e50bd611082f48827150436d440f8aa21b6a1fec54f0db50b5e16b86da859f0b3c36d426184c21b6a170c2e10db50b5616a86da85b70b6c36d43e58b32132a1f0c45f128d0f6e38086da87b3269c2864227884612fa108c2110db5047611386da81030474040811e875b06ec1a4c8f30db50b8e1a481e284cb155c1718265092a232a174c2e90db50eae1e484c6873f124c2ea439d905a1b6a1cdc54b0db50c561e4831484a3124c128439188f616e2164c26505920cca1bec375087a130a1bac3c90989006e16481b508ce04d40b2801b008e17621b3c36304ed0d964f183fd07aa0ec41cc4357879210b424c858507321eac1d884ba86ab1ce436d434d81fa026c50243438b0a0ea4195c3d100e301c41064319879212f218ac12d0985038622b80e0861711c449b8599092618c41be84bc8607105c36d42ff8d42141a17cc35f0cf21a8447b8a1c855b099436d42a7912a174a152c47b11010a3e16486da84fb15042cf427b88b6065439841b385c61b6a029c5df01ba014a0cdc41b0c6106360c6819b0bf900a601486e08347068c0d9427987920d5a138ca6507a1087600f86e0841f0be415f41818886060425442098b4e26d20fdc42709dd07ce06085e683b7079c14f41d38b4a027a0e6c3ad0a4613020dfc2710b36165423885b7037e2a541ba84f107f506fe138800903a61dca0a0c4d50f6902f60df8676803f02f40098141003d05f6166876e825f05340a4803f025d056e1e6839c828307dc0ad81410df6168c37e412b82561b6a0a0c1f70282056e2cd830312920566036820c82831bf40be876e81db03b426e8334825f0104093412b85c21b62085c005075503b60de833481d711ac36c408d811a1b4a05ec26b00271ba4009809780221b4a046c0110dd100a60fd801f80261b4c00f8011802e004200fc73d0dd1004e00981fb0051004e07586db02121ba400b86fd003e1bdc00980970dd600a40fb80bd0dbe078432f8055062a1cd4046890107b21b6407387030dd9039e54380a50fa102f604b86eb02121ba400b86fd0ad604aa04bc0eb002602f4006801f0dee1b6c08486e90dce005c37e835f0052079c0fb81f30d721a8c35386970c46123407386df0ad6204c02d810b00661bb404b872911a20c9c076410b8396219a073c6b90d4e188c35186970d5218cc28d835f03c20d0c4ec828f0a6e14bc19386670bd2083c0e640799042017a009c00d07fe090c00f81090dd2005c37e859b00461bac00980790e6a00cc1cd407982362402014c1090dd2005c37e8737112a0ab410280e71025004e0f386f7001a1b6c08486e9002e1bf41af86b90d461a9c38b86970c4600a439a826d079e01e421486ed0e520cf442788d1143a14dc29783e1064e004c0ed843b0e2100a60f3800d0d721a8c34b827112020a9c36f802f0052078446886ec803f04bc0fb8141003e04b4085859112020a9c0178a8b0229050609781f702121ba400b86fd02821cd402a865e828316443908900825f056408486e9002e1bf42cd84150016046e0178208803f042c00683ff0b222404153881d005e10bc27b801f0235042e08486e9002e1bf439a803304da083205ec1090dd2005c37e8279017a1cd41368170817b240408486e9002e1bf42278a9f017903ae07581090dd2005c37e810b04fa1cd401987ba81d7042437480170dfa09ec21b80ea8217002c01787ba81d709ec0f986b70e6902b624c84650981025e39f839080f306e40198079023e0bfc0ad84ba811b164c2c58898805310a405f811a804700dc2168514801b1bc407585a100521094006822303f61ecc25883550015003604b86f10052107c011800d0282168407584190916042c13e84b1043a07dc04680ad0891042e37880eb0b421ecc00586f101d6168404b8419005e003424586f10052107c01181410b4203ac3d980170dda1bf444a8a6f0db21d8c345871706321bb422a8a1f0dbd025e37881410b4203ac3d9859307b6002c01780170dfa1f2415440298de2025c014844d021e1a0c0064097801a1bc407582a514d100a600686f101d6047445a80370066240434e81f703f6025c02d4023801a1bc42d080eb0846008c480869d03ee07ec01487a900b60dcc04bc187044622aa014c0330372)) (q (ReplayFast.packedGroup 6 0xb9436c42dd85ba1b62055c0ab0db10e7624086d8826b04d436c415182a21b62099c1330db104c609886d8863b170c18e437d8b8612aa120c5c304810dee2eb86fc86f3173c37e43678ba61bf21b0c5d10df90d5e2ea86fc86ab126c37e433f894a1bf218cc56f0df90c3e18786fc86230c4437e4307860e1bf2182c3050df90c4e18986fc862b128c37e430d894e1bf215ac2b50df90bf617e86fc85ff172c37e42f98ada1bf217bc5650df9098e13186fc85e3172437e42e18b9a1bf216ac30d0df90a6614c86fc859f166437e42c98b361bf2163c41d0ead04ee1eb813a857310b418a426d84da031a0ebc27f03ad0a9e122872084fb1eac24e427184c211c2016c26d005909561cd87b884a714fc1f8425189321bf2126c0a3012a1c42093c149029a00fc09342478f4a107c0e58a70847f10b41e481bb06f9010e02a8255008608ba119c29f046606320fdc2910455037e16a86d880ff07ec213834b10220e6406f858f00fd08d624986fc837b09ac0de422785161b7a10ac2db055a04720a5c2710af901a61ea842908c60fda01dc2150dee089c1ce86fb046a1b6411f808f01821bb401d86e908220ab403485670dd501a622f884b0ce61c6c43085a90a560b2201dc227073a1bec11a86d9047e0304376845f011e085437b80170dfa159c13080690dd618b413a82cf04260f6c22482c30a5600ec09088610296187c34f423f816a089e129875f04c205c210ac49512560a5c2c8835482d305a436c41cf85ce091c13b41af934a1b620c5c0c10852243a06bc46d0db10326163818a8187105c15681cf023901fe237882280270ca437e807f011a004c26b842309260e641e284c3097a04b41d8856d0b061eac1cf4013843a023406b82430026008c375401381ae01fc0098399078a1bc404683290dfa01cc37d835f0a36055420781af0d5218cc06480590ada030a0d7c51b06be140c2ad82610b050326096840f078a09842c1855b0a061a9c31181af019213020d7c46f08ee106c376415583c2144414440d780fe004c1cc83c5011a0ca437e826301ae18bc39282f7080605541ab836082ab0a7c0f3836681af1d0c20784b080270ca437e856502aa1aac24d881300260934178855280270ca437e81550d56126c03986fb011a1bc400986e10a3a090c01186eb0a360bfc13e83cf01ae18b20aac0730df60ca404686fd0aca162414c824300461bac0d786350e360e140aa41af8e8605562098529042a18b203fc3290dfa1ba424c807f02aa1b4c00786ed08c6109c18c415587920ca437e8499085a19c418a407f86521bf424c839309be006c3768463011a10a425f84d902aa17fc05f807e82ab118c3cf401b8dd60cf41ef801b0c5e19540aa808f09d6029436c81af08ce089c378823f09820edc12883290dfa165c28d89a084a31d0c17082ad037908fe233849908861bf40b183290e860b82113c497044d0556317828a80371bac00d846706f5006e00d86d304161b9c128823f02aa1b62128c0730df60ca437e84990b2e094428d86f105f2162c4fa86d904b7117c43d420b80e606fe2d486fa80370cf403986fb0776003c37480a10db2006c316407380e61bf40df876e839b125c298409d813a026c36e41bf837e0b340c541bf80e6131a0dec1bb066d068e13584ce82eb134c3e640ad85ca1142039c0ad00e612644c1407382ea01cc0e684db037d05d60568465130502b60de820b00e6068c0dd81bd015a15c403981750346073424d87a300b6160c2e6882a834701cc2db825b02ea148c15381cd0346126c3d184ce854f096c03981750a4602b40de857084b706f4105c3c50b7211941cc41a3839a12ec249843282eb096c456407380e605d423a85b882eb06f41cc807308ca16e2039c0731306126423284d1063212f425f84d9037e1bb437583b7041617fa039c1bd00e612644648073092216e2039c073076e0f3c1e484b7034605d421486eb037e1bb410581a70b9d082e47182f70b9216e41f2852b06be1bdc28d88d6837f17540d3c5750b71068e2cd82a682eb0bdc03983c9044612dc1e281bd0732082c03983c5037a0e6425b83cf096a17e42db88690aea15ec2ea817f00b6091c1024073837a068c2e985d50b1615b4039805b034e12e40ba8881088a0e620d3c1bd037d01ce0de81a700e605620d1c6e906f206f40d1800f0da606e40dfc4c1015a15c20d1c379037a068c0dc81a78ae613020d1c1bd03460cfc37641a386f2015c17b81bd0a9a0ff41cc80ad0346069c37684c9057221a20d3c7130dda13240d383d5037e0bba1bcc1bd0ae613042ff87ab0b9216120dec53f0b7206f425b881a837b159426585d506f206f43ed437989960bdc2b2853f0b6e17542dd85cf0b1214a415b86ed07ca27bc2cd823109860f24375835f076e16e4223888f0dee0cf428d83790b7e195a266c00f0dd1132e29f85650b7214fc24d849f0b550f961f286f0809b1c2402644c786521bf2262c11f022a102c4a9438d8b22226a1c3c2e70b1a16440fc826e8653005c374431f87a610744f142e3870e0e3417188468173023c05c884d0db10bc61e4831e8527165c37e4001884a00dc194829305e2000426643b38766016a160c0a5123503e60d786d8810300cc04080f881131fdc16182c103060222239c1b3066d114651086d88837048c36c430b88e6) (ReplayFast.packedGroup 6 0x169409b425b88de0a8a09fc535027d082617b808880b30164104411d8532047212bc2eb0b7908fe06f86e682cf055c063816702d1084e125831100b5084618783da84130d5415c419d836a0bf41658330833709fc10941038f46040a0cbc2e1098106061ab8361059e06020b7c16f07d9063e0d8805a831709a4083418586260aba0abc31102ad031e18780c682af037c0ab82be82cf011c02d41538b221c843af40e988460d54074411d84c60de208cc3b904c9042e18a843481d7012c062859304c208bc08e869108260aec1cc80eb02cd03d6133808906c503661318360818f084415e40bd84ea07fa048c2f500a20bec1e782aa811308d41678378803708d4167819a80070ec4039801b14f20e642fd851d0a42149437b82c301ea1b7c0c586e9030a09cc0cb86e1033a1bac05e83790916128424882350de2022418580c70566146c369818f002a03644ac89ab11a607ac0f685610122000a044c6ed091209dc058816b0112046205ec19d0dd60ec400d83990a420b0c0c281970dc203d436f827300e61bec0c586e90bf61bdc292851d0a56111c14c82cf0a361bc40858311061e0bfc02d83cf017a1bb409fc33d0f5d02f628d830b027e10a4369818f017904fe28d84c30566062436980bd92b21d1c0f5860f0d2a02f410484e68217162c1398357058a0af4248835502a602c4244810b027d06761d8801b073214841618185079208fc0ce8356847f0c44287419d86aa143a0cbc2c904ad062e07a829d0dbd061610586e681eb0b0c00d85fb0dee0ec41cc852114f214ac00981e100be17bc375851b018d006e161843d01ea0d5c00d837881eb118c37683bb00e61bec12f825b0dbd006e23186ed087a0bc407a839b0dee061402f819d00360eb436f4185802609dc01d86de81eb118c37683bb088e03d443d86de81eb0e5c03983b1082a03d4194829308c61bb413b843d04be0d5c1bc8589030a0f2430482b8830b038c3a840f580be111c2fd843d08c60eec376887b0dbe097c16180f50339017e22382b10dbe017c2fd807f047e1bb44a386d280bf01cc37d818500be0ab42d481970dcd06161d883990a42032a07ac3ad076201cc13581850316122407a853d0545062e039818b00bd0b3603986fa858701cc0b942b184be032a151c4630731097e29080730762097c20a839908c61bb414e82770aee062a14ec0730df60324316425f8aee14841d8803b040a092412f839908c61bb413bc4cd0da5062e1068971022600bc0c5875284bf148c1a4421b849609040d3c20d0066041a0cec35706f20c1408382cf0a460f3c21984c2830b06d416e833681eb01cc0de81bb05ba03d42148488820f0c1c182805a81eb0b7424480c107b1032e1e48778818f0a641bc8361093e061c287407185260e62002c00500530a641318361060e1e8c182805b00e21612002c0050052260c3be4029800a041c01487a3018e161402d81f904ee0e0c2e2402980520f5407a4029833a233407a874b005100160ce81a701ea0014421854d033a0b7c17282cd020e032c014842b12dd00a6083840900e600a420e818480530674471800505ca06cc039821b0dee1bc401486d303c20d32065c40905620e6412f830105460f54230837f0b2a021406580070505067607a846908f606741cc409d8dbe027443c40f5800a0b7c172840f00e500162dd8005020e09ac19b832f02f207442c283830b8a03d20e8c2e70602221a07ac3cd0af61edc02d40ef853a0742002c005020e07e432f826b0f6d001616185bd087a10fc2dd83930166041c48b807304ee0b9c2bb857505c610242308431068e03d400280ef06b60eca19dc9f70dbd0b0e08389fb07320f0c2a6884284cb14dc22c804106760e8a10dc6df05be02ca083c21b020d006600c820c843705f4059414788d2051c410410784ca1bac1ce8106819b0e5c09a844d07da0b0c0d8821b019a058a1cec39306de01cc37b86ed04d60ed4421839d07a20b0403a8472876b09ac03986ed067a0ff416082e5076a0e1c27543b587fa07843eb828c820f1b7c00f82df04d6041c1d7887d065e05e42e28555063905b636f82df02d90e7617280d70b810e1e0d68336820f09ac16f8921020e0ebc3cb832f070e05e418e4265833a09941cc82df0a9a216442142658dd61b7c376836f0dee0e6413280730a9a0e74160c8510cee18cc160439d85ca0e742e04391888e115417285c085b3098c13b42d5861e0c4402d82d50dc2100c37582d914ce260c2a383fd0dee146c14c8379087a0c541da83630dbe09dc1c8874285b31bac039826305ee146c37b88e3122e167451782d9081f1b7c4fb86ec88070c44409830f0c990fc62128242877f10a452c830b07ed052e3fe814a86fb03ac3cf425785aa0d82109c0df0426075c09a82c2830b0f4c12b83bf08ba0614082837c87cb0d5402d43db85f20d82177c2f70b0505160a282ee85e7051417941c1828a07020e2c14503890f5e0a28484878b051424342f5828a0bd2028c14500a104fe0a2813e827b051409e415f82be1b620b2c1650db1059e0b386d882c7058c36c42ed85da1b621ddc4670db1067e0cf86d88343068436c4047808e1b62025c04b0db102de05b86d8818b031436c41b183621b620d5c1ab0db106b60d686d8873f11fc36c42d985b21b62165c2cb0db10bae17586d885cb))) (q (q (ReplayFast.packedGroup 6 0xb94198818b070d000637480750002018400686f7004200b437d853513be1b24327804f0cde1b4a027c6fb0dd6013c37680c1095e0bcc1398296809f14d44ef86c70d1e1b1434c819510c216a43a2829904c61b9c245837b06220c3c2c0402d812e0184000800d00421bec37b853513be1b2401b864f032a2a5a010c09700ea00b401086ed0182013c12c80d700f2007c08982970b1a0d9c41384c4804300b4375800d00ea007c25782d301561b9c0008061032a1bdc05c80dd02260a5c2c6875f06c20d9c01782f9098a209c1ef800d003e12bc16980ab000203a405e842f059e0d841b382f905ee0c54205805b0732045403587c702260a5c010875c817b007c08f81c500ae0a5c05e820281d325dc21782cf061a0d9a06ec0dd01af204c06b8079840201e205cc455011e24ac05c81c90cee19cc30f871b02322184297812681bb12bc16980dd005e1e5206ec01f01ae1ffc18b40d7830605e408a402d80ea0004006803701ae1bb43c180c103e604144bb8983005a071206bc037001a01d400f84af05a602ac373800107be035c4b882591026230c0ff800703c603741e185790af60d5c2dc833f07ad03761c783f10711035e000800d08aa00dc00f8061032a083412c88130f56060c461811503fe023c0e483e30cee16c430f812e809f0304006801f095e0b4c05580d70a9a260c410804f06b1035e2dc8951016e28bc02a871305ee03a205bc5b908f628bc1e882ee81570a64131816706f21c4c0c3881300b609dc1d481f9110a0f4203cc29702361d7a03ac0110da60004030800d0dee01d405b86fa80eb1b7c0f0833b0dda0a2431a871b0166051403a829904c6059c1c082d5056e0c440e582531026051c54040758166078410e82890c6a1c6c31786790e4a01d43758223132a14ac2dc8a2f05ee01e42c482cf0a521bc415b868906ad01e61b0837906220a841b680cf12f501d601b842b00ea100c121838b0b5a0ce4276852b12a216e41cc83f305ee15fc1ab82591026209c08b4075859e100c10880f706cd000607580d70dd2004436986f700c21b7c0f080eb001a1d0c31a871b00020e7c52c85b90a56260c143807880031ba410e87430c5e1c9415080cf053e18d438d867903c21bb403a8369000207b40f580dd0de2053c16780ab05f20bdc53a80f71102231a07bc315061a260c016805a81bb1d0c317872505421c3432580dd01b6071c2ef85dd049e063419040ab86c20de42458187102615fc295898309d20c5427f84010de1000614c826302ce00041bc826d0de2122c0c3805b08020d740e74075843a1bac468829904c6059c1c083790156061c150829f1026033c0f3827707520b641e8807501ee0752075c6e9012e1bdc00680610dd21bec05b82d10df612bc05bc6df0e861c340fe864b08ae112c2d2822c80f70c441624061801a01ec374815707fa099413080ff043a1b7c23582d70dce018437685b9145e0bdc2bf4061832a115409180a50c5e18dc38687250c3a192c14f848f029a0c840f6812500c102ae05b80ab001503a61b08357059e12a203ec1ab033e016a03dc6e900221bec374800d0dee004c10e86df026e1bb403d807d0a5a14cc271815c80fb004c36f821d01d6115c225807d05121c242d280e881d7004c36f85b5038623d203dc13700f61bb2074c62701d501ee07480130dbe0984299852d0b4e01ec11b8a070bb60774126407b8b521b9c2d385330a5a14ac10e819b01be05740cc822f00f6012c005415d8b4e189c2ed80eb8c9218f40e840e980261b7c2f781e503ba06e403ec0130dbe07740f286d308b603a435f86c90e4a18cc03e828a81d3116c52c84470b52074c373815d0336037c03d800b01d603a20e1c0130dbe07740f281b98b6a1afc36487250c9e18cc14585e500fb0874302807d054104de00986df08a6138400986df043a1b4c13081b90dd600dc0e1852d0a66087409b85a70c5e1c3431387250c96074619182330649070e22985b50d7e157c10341b988a60cf42f185a7037214b42998199100506e62da885f0d8906a6517836d05ee0de206bc2eb04ae035c2dd4167853203620abc2ed027f16ec2de80d781ae260a074c1670356031a006c073001902c637886df0dc22474376400d8df603a4058800d06ae222c0d485230cba26b2080c1010de1047617c80ca81d303a411a848b0de223bc10e40e986aa0034058847903761b4a058c00d05fa18b2044c5a70b4a0d1201dc235059e10841e5810706cd004e01d86d2801b01cc046800d0dee10a412580130dbe030425789a707ee0fe41df8a7f04b6070c17982310259003603986e90dda055c37682750162108c11a83ff001a022437581b9042607da044c3ff001a108c11a82cf06d206e4044836704260be413180e9062d02c637d86f700261b7c058845f023a0744375411d86d204fc08e83630a360d54128829904c60e544098a80816305ac058411d827e146c08e40b1816218b213bc2630b0902c6058829a84eb1bdc13a86e881d3088c07441b98372144a13ac24b02ae1bb209bc1370511055e00786d2818f037c0ab80c700b5092e01d80130dbd0616164818484631284187831906ad07461e48023048601640e8850e842708d4167808904260d9a0fbc2cf046a02241b3824b04620c5c0c18372830b07dc0c2426584c6123209bc1dd03ca) (ReplayFast.packedGroup 6 0x14376802906521ba400786d300660a6402780cc80671bec01480050dda0ca437086df0066013431e81db01cd00ce00286ed0dbe1bec01486e908a621e4052808f06520014376800f0da61bec027807d0c5a037c01980e90882057c02580470cb2031a075c8290c5900a60b9802881d303f424140e7853203dc131826e819b039c0028105022607d4005812f024200bc0b8842f019a27a4078827305e60892066c0f702d601f408a8577081a099a027c299056a013a04bc26b02e217cc102408b8596033409a820e810b02ac032822e800b05340428004809f07e407d400582e6013c142808b012e0012045c1730115025e0818299000a03dc131826704de0d8c20f83d3078203bc141889d062a045a045c29904c603dc13380050206025c1c0808b06c503661288463097d022e1bb83c0810b001407580f2800b007c06c83df01ee001414c86fb011a022c04b814f01ce0214092898304a2196409e408b85ca064a042c0050532036437d80eb01d20a1407b8097029e049407389830cb2021414181f513890216234808b010a21a4085879e829f0f544c180e681d3036437d8005053203a436f413d86ce21a40bf813c81d303dc04b80e701d214fc06283d507ba053a002c173000a0ca206cc5b301b104f6045813c81b302340b982990b521b9c17e80d882a30b2c09a8164829f04fc005400192aa00020a6c36f0001052e20380008293054c0004147829600020a2c175000101fe03f800082870e3400040f381e6000209dc13b000100ae015800082830c7c000413f85d2000209bc255000104c61b28000825f0a9c000412782820002092c3f50001048611d8000823f27b4000411b8742000208cc7b50001045e27e800082230864000410987d60002082c5170001040e0bb800081ff204400040fd88fa000207dc36b000103de122800081e303c400040eb86360002074c3710001039e0b0800081bb09c400040db895a000206bc7f9000103564f8800081a31d4400040c9901e0002062c3510001030e5168000817b17ec00040b993e6000205bc99f000102d63e680008167243c00040ad91c60002055c3030001025e40e8000811313dc0004087869e0002040c549000101e61a9800080ef13cc000407589ea0002036c4fb000101ae269800080c30e6c000405d8a8e000202dc34b0001013e36f804f00020304122881d0226015605a800a809f000418d8001048a20744e281f5009d014e4488000809f1d7c037404386820002019c16902c6012c098813503ae002a00bc0db00a500364e98054800300042d186fb001a000400b80330dd100c6018838a804f0b74305400d804e0032020c37500be068a01fc0c904d60f241d580cb0346102419a825f05ce13040c3831c801b0b3400085a3007e000400686fb002e1ba416f813f003e09ac1d7832f0aaa05e418e8057038100fe01f80fb0002005c374800d050a05b2006c0010b461bec00080170dd200340be8040801b1bec37b80730dbe00340f080e6808302cc376400d801a00fe37d80278b460002006c001002e1ba4172813e80130b3c18a83668003002400680410001003636f804f007e0024000800d004e007c04d819108b61b841138637107e187407e81490de2048416785a90dce0bf4147844f0442084415f836702f60a0418a805b001629e40214055818a002a027c6d30002002400682ad009e06dc3d282f90b0a0ea42b383d0809f0ab40d38334804f0024013800080830ab416d825d066e0bf4083827d00d601b410a8525018500fe37d8009000200ce0d9846a805b158c083402782560ab4013400980020024014402185ca009c13487a3020e068403040098002002401088290dcd008601081be804f0cbc19b81b1020d0086000800905be09ac1d7832f02b2041a00ac26b05fa0b2c01383330b1a1a040d882bd030205bc10b843a80131bdc0048001001a005401686df03c21bec36980330a6a055422d8191013618dc31a861d0e661c6c0a6802109da00fc02083df011100ce14486de805b1b7c0f0826b0da6087437d8535051218dc31a87330e3613b419c8021005a023c2d486e705fa0b2c01383330b161a040a883fa805b16a437382fd0596009c19982cf031201da013c2fd05960844199836702f6063a010c4eb10c61bb200ac0090002003437b8021005a1b7c0f086eb0da6087428d80150e86050c31780270e4a0342016c6f7001a000400480210dbe078417286df01661bac1da802d09d61bb41c88922805b1b7c275828c80431b7c0f086d3043a00b405982e5015a0d3431786f10e4a0b3c01080f703de0b1a016c6d303c213ac376828d0c5e18dc42a87250e661bc418488df059e008407b836705fa041c14f82a10dce01740f680d51311008618283da801300040048021022208f2010c00900020b7c03a832f034a0cc2004c6f70dbe00b400086eb00121bec1c286950cf216a437382fd0e9620ac02d82f904220d5c167848b143a1bc2004c6f70dbe0034000826b00420b04376810903c200b405982a500f2265429580b712a216e402a81b7105600cc1cc82f701020ffc02781a907de162428c85290012021a040c03300ae1bb44eb86f1059e091c312820280f319d437b402180420e1c37d82cb0c5901d61838103020d01861728330809f04240db8080805b17b40004021835a)) (q (ReplayFast.packedGroup 6 0x6437880410022002200cc007009a015411a8209003204a41cc401780360072005c6fb0dc200dc04780310de200e400480070dbe00dc0108029005a1bac01281e90016005432486a30cf61a2c01a8405077a005c2f5802f0d66009c2d285608017098400580df0c5900e636f8037004200e400a86490c7a002401586290dc100e6015806104c2080c02785a9047e08a201bc009005a1b7c503828b0c921c3401b86c50672169c2da80ab0b4a14e411640318dc200c4375804500c202ac1308059040a013c115403187fe00ac018803910260142022c0090dbe00b40238029008a0054324863d0d16243401a83bd0bfa1774017829e8037018405582610035012e02b8005029602d2005c00b0095000600082f2801b05ac006404d81f2003200ac04d00290046008806680b3002c0324005801a038c00240578226003202ac4230019014e091801480a325c4006404f85220012024c87b0029011e43c8014808b178c00a4043895e0032020ca1d000900fe00580d0807b24ac006403b90ee005201cc977001900de1f380148067230c00640318ef60032017c1eb000900b62298014805700dc0064029814e0052013c509000900961af80048047117c00a4021814a005200ec00b015609e406e4003801a016400e88130006133a00ec00d000a0f242168023097a08d4121401b801a0014017801d03f6081a00ac6ed00170054000800d00160ca405f80af0296072c214811700ea118c12880d9097a04b4087857b03e10056006800b00d210a40298117018a23e2005c00100161bec19480ad00ba28bc23d806b05ee051a005c00d00160304007c005001a044c071805480170034005808f14b2000437480bb0dbd002e004800b001e065436f821d01061c3431f828b0512028c04a81d9007a014c2f4803108721dd413d85c7008a093a007c00d000a0044004800b000e0f7c01486df0dd60054378835f00361afc36486790c660a24007828a8037038400885a50b4e027c11686070c8e192433c870905120a2c0ef832701510056002800d0052088c16783d3083e0324072837d0296045a005c00900c200540ca821d026e02ac2d480d700f21b9c005813b019e1dc200ac00d00c202ac06b807900a601d400580310b220df40998239021a10da009c01300230044004400f864e1802006c0010119002600086e8800f0ca4000c01f0002001c00d8024800f006c01080018036003c002801b001a1cf4135834305f207fc0008009000e0342004c00500121cf400d800d04d60d0c17c81ff041a014c00a8031086a0f54059887d027e0bc419a4015800a0f4c00d82cf0012003439e826b06860be409f81fe801f0024006826b041a003c076833500ae21f400a8038801f09ac1068027065a003a013c009001a14ec14d401b8b46002408f86fa802b050c14b4009802a009c0048024802b007c36f800900e61bec36986e1002a006c1f086ec8037001436f8009004e0034111801b0201005601380150dce0024105402780120b0a012c1bb001e222a00ac0090339003e1358107079e210c2c28003032d0026013802b0042007c00286df0da60034375802b0df6088c370800f08b6026c0c88a21043e1ddc438862f0c6e1bc406780250e4a1a3c167802d04d6002405e857f10860bdc1db839909660e9424580b90831003e37d802b001e00543164031817a03140364021801a09ac010834305f21e92010c005001a09ac19a834305ee086a007c12b001e0034010402b82e6009e006805d015a09ac2c383a706550086156804a801f0014135800d02560184055822f00f208a402382910072081a006c5ed001a01cc007811f0019003e00680270042003c3768455013a1b4a013c00d00ba288c3b7400f80b6003402e82a500ee2544007400d805600140188243004e068c001800c8057009c00280530e7a032c1248240801b009c1e4802b001a04740d180b70a46020402884c102b60f92018c03b004f17b4002800d00821b540c880270de600cc1218149139e0a5c01f808f0dde10c422a83e30cee17c42fa868d01261b8c3ac81850592263430b800b010e00c2020c0eb006500fe09381190b2201ba019c00d004e1b4c36f821d00921bc2013c6fb01d6007c01386df0da6231437640278282030c006826b0b460b3c0138009062a0c1c49d82c6804f02641e2400d801a009c1ba83c9077615a2013c027001a1b4c00f81b500fe0f240d1805f017a130424b80b0805701840d1400d8bda0032014c05b0856296406a80ff02610036013800d0df61b7c46286d2801b0034376400f80d60e62006c05b01fe049c00681af0211001600f800f000a00a200cc251077612fa002c00f00e60014194800f003100161948005001e09ac0158399017a034a002c3290ede1b7c37d800f0086001437680f700661b4c40286370e6600fc2c680750006018c045403f800a1bb436f800f008600cc36988050c6e1ccc275803f088e000c1f4833900d900fe37d803f0dbd00ce01982cb037900fe01f800f0236001437680f7052a025c04486d3067201940508150807f09ac00786e1000a1bb41e484cf0082000c05e86d30bee073424583c70de1006607b8089000a00fc135801901a100a613180290792036c088807080970184042403384d600ac0de85e102e20242014c29901ee098c07a400f829a) (ReplayFast.packedGroup 2 0x7c0018009001a0014025800100850016001800704e6002c02b8005007a052c06b803f017a00cc01582a9009e04e403d400d80060034005c00f000500260098003803e000c05684470dbe0124056814514e9000e00580170df61b7c001802100a6008c01d40038012001c36f80150c9200d433d80030dd6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2487148 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z1002 84),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3386⟩,⟨(R u65 Z415 65),(R u121 Z1280 121),Z2375,Z3722⟩,⟨(R (R Z571 u28 28) u44 44),Z1585,Z2613,(R (R Z571 u28 28) u44 44)⟩,⟨(R u71 Z746 71),Z1849,(R u120 (R Z2908 u116 116) 120),(R u71 Z746 71)⟩⟩,⟨⟨(R Z87 u82 82),Z1076,Z2254,Z3465⟩,⟨Z456,(R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59),Z2418,Z3784⟩,⟨Z599,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u101 Z2729 101),Z599⟩,⟨Z787,(R u37 Z1910 37),(R u121 Z3041 121),Z787⟩⟩,⟨⟨Z267,(R u71 Z1167 71),(R u101 Z2311 101),Z3577⟩,⟨Z482,(R Z1497 u125 125),Z2472,Z3874⟩,⟨(R Z649 u69 69),Z1729,(R u120 Z2783 120),(R Z649 u69 69)⟩,⟨Z806,Z2048,(R (R Z3210 u122 122) u128 128),Z806⟩⟩,⟨⟨(R u7 Z337 7),(R u120 (R u84 Z1221 84) 120),Z2353,Z3665⟩,⟨(R Z519 u3 3),Z1540,Z2553,(R (R Z4047 u60 60) u124 124)⟩,⟨Z700,Z1799,(R (R Z2830 u39 39) u56 56),Z700⟩,⟨Z882,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3322,Z882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z2201,Z3424⟩,⟨(R u65 Z427 65),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2380,Z3758⟩,⟨Z577,Z1590,(R (R Z2620 u49 49) u59 59),Z577⟩,⟨Z758,(R Z1867 u116 116),(R u121 Z2936 121),Z758⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R Z1124 u82 82),Z2262,Z3505⟩,⟨Z462,Z1385,(R Z2430 u103 103),Z3792⟩,⟨Z609,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2748 u125 125),Z609⟩,⟨Z794,(R u101 Z1934 101),(R u61 (R u57 Z3112 57) 61),Z794⟩⟩,⟨⟨Z288,(R u71 Z1174 71),Z2330,Z3615⟩,⟨Z486,Z1528,(R Z2484 u128 128),Z3879⟩,⟨(R Z675 u30 30),Z1751,(R u120 Z2791 120),(R Z675 u30 30)⟩,⟨Z811,(R u120 Z2054 120),Z3255,Z811⟩⟩,⟨⟨(R u71 Z361 71),(R u84 Z1225 84),Z2361,Z3675⟩,⟨Z526,Z1544,(R (R Z2563 u49 49) u58 58),(R (R Z4076 u60 60) u124 124)⟩,⟨Z704,Z1818,(R u120 Z2837 120),Z704⟩,⟨Z928,(R (R Z2143 u44 44) u58 58),Z3327,Z928⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1051,Z2218,Z3433⟩,⟨Z441,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2388,Z3763⟩,⟨Z587,Z1595,(R Z2641 u116 116),Z587⟩,⟨Z771,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2943 121),Z771⟩⟩,⟨⟨(R u84 Z183 84),Z1129,(R Z2272 u124 124),Z3564⟩,⟨Z472,(R Z1390 u92 92),(R (R Z2456 u44 44) u64 64),Z3824⟩,⟨Z631,(R (R Z1655 u92 92) u128 128),Z2762,Z631⟩,⟨Z798,(R u101 Z1939 101),(R u61 (R u57 Z3123 57) 61),Z798⟩⟩,⟨⟨(R Z298 u69 69),Z1196,Z2340,Z3620⟩,⟨Z496,Z1532,(R u121 Z2516 121),Z3885⟩,⟨Z682,Z1755,(R u120 Z2795 120),Z682⟩,⟨(R u65 Z851 65),(R Z2059 u103 103),(R (R Z3259 u125 125) u128 128),(R u65 Z851 65)⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1265 121),Z2367,Z3710⟩,⟨Z535,Z1548,Z2573,(R (R Z4144 u60 60) u124 124)⟩,⟨(R u7 Z723 7),Z1828,Z2850,(R u7 Z723 7)⟩,⟨(R u84 Z944 84),Z2158,Z3337,(R u84 Z944 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1070 u69 69),Z2222,Z3452⟩,⟨Z451,(R (R Z1339 u82 82) u122 122),Z2411,Z3778⟩,⟨(R Z595 u92 92),Z1603,(R Z2645 u116 116),(R Z595 u92 92)⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3037 121),Z777⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1158 71),Z2276,Z3570⟩,⟨Z478,Z1476,(R (R Z2461 u44 44) u64 64),Z3861⟩,⟨Z641,Z1712,Z2773,Z641⟩,⟨Z802,Z2022,(R (R (R Z3205 u122 122) u125 125) u128 128),Z802⟩⟩,⟨⟨(R u71 Z330 71),(R u120 (R u84 Z1215 84) 120),Z2344,Z3656⟩,⟨Z503,Z1536,(R u121 Z2529 121),(R (R Z3977 u60 60) u124 124)⟩,⟨Z694,(R Z1761 u97 97),Z2804,Z694⟩,⟨Z869,(R u121 Z2102 121),Z3317,Z869⟩⟩,⟨⟨Z386,(R u121 Z1274 121),Z2371,Z3716⟩,⟨(R Z545 u67 67),Z1581,(R (R Z2592 u82 82) u122 122),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u71 Z739 71),(R Z1839 u44 44),(R u120 Z2895 120),(R u71 Z739 71)⟩,⟨(R u84 Z950 84),(R Z2167 u122 122),Z3351,(R u84 Z950 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R u84 (R Z1017 u82 82) 84) u92 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3390⟩,⟨(R u65 Z418 65),Z1282,Z2376,Z3724⟩,⟨(R (R Z572 u28 28) u44 44),Z1586,(R (R Z2615 u49 49) u59 59),(R (R Z572 u28 28) u44 44)⟩,⟨(R u71 Z748 71),Z1851,(R (R u120 Z2909 120) u128 128),(R u71 Z748 71)⟩⟩,⟨⟨Z141,Z1089,Z2256,Z3467⟩,⟨Z457,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2420,Z3786⟩,⟨Z600,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u101 Z2732 101),Z600⟩,⟨Z788,Z1931,(R u61 (R u57 Z3106 57) 61),Z788⟩⟩,⟨⟨Z285,(R u71 Z1169 71),(R u101 Z2317 101),Z3578⟩,⟨Z483,(R Z1498 u125 125),Z2474,Z3875⟩,⟨(R Z651 u69 69),Z1732,Z2784,(R Z651 u69 69)⟩,⟨Z807,(R u120 Z2049 120),Z3211,Z807⟩⟩,⟨⟨(R u7 Z340 7),Z1222,Z2356,Z3666⟩,⟨Z522,Z1541,Z2554,Z4048⟩,⟨Z701,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2833 120),Z701⟩,⟨Z883,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3323,Z883⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R u84 Z1021 84) u92 92) u116 116),Z2203,Z3425⟩,⟨(R u65 Z430 65),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2382,Z3759⟩,⟨Z579,Z1591,Z2632,Z579⟩,⟨Z764,(R Z1868 u116 116),(R u121 Z2937 121),Z764⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1125 u82 82),Z2264,Z3545⟩,⟨Z467,Z1386,(R Z2432 u103 103),Z3816⟩,⟨Z626,Z1634,Z2753,Z626⟩,⟨Z795,(R u101 Z1936 101),(R u61 (R u57 Z3116 57) 61),Z795⟩⟩,⟨⟨Z290,(R u71 Z1175 71),Z2332,Z3616⟩,⟨Z487,Z1529,(R Z2485 u128 128),Z3880⟩,⟨(R Z677 u30 30),Z1752,(R u120 Z2792 120),(R Z677 u30 30)⟩,⟨(R u1 Z814 1),Z2055,Z3256,(R u1 Z814 1)⟩⟩,⟨⟨(R u71 Z362 71),(R u120 (R u84 Z1226 84) 120),Z2362,Z3690⟩,⟨Z529,Z1545,(R (R Z2565 u49 49) u58 58),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u7 Z710 7),Z1822,(R u120 Z2839 120),(R u7 Z710 7)⟩,⟨Z932,Z2145,Z3328,Z932⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1054,Z2219,Z3434⟩,⟨Z443,(R (R (R Z1336 u82 82) u92 92) u122 122),Z2389,Z3764⟩,⟨Z590,Z1597,(R Z2642 u116 116),Z590⟩,⟨Z773,(R u101 Z1891 101),(R u121 Z2944 121),Z773⟩⟩,⟨⟨(R u84 Z184 84),(R u7 Z1135 7),(R Z2273 u124 124),Z3566⟩,⟨Z473,(R Z1391 u92 92),(R Z2457 u44 44),Z3825⟩,⟨Z632,(R Z1656 u128 128),Z2770,Z632⟩,⟨Z799,(R u101 Z1940 101),Z3158,Z799⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1205 u20 20) u56 56),Z2341,Z3635⟩,⟨Z497,Z1533,(R u121 Z2519 121),(R (R Z3957 u60 60) u124 124)⟩,⟨Z685,Z1758,Z2796,Z685⟩,⟨(R u65 Z853 65),(R u121 Z2093 121),(R (R Z3260 u125 125) u128 128),(R u65 Z853 65)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1268 121),Z2368,Z3712⟩,⟨Z538,Z1550,(R (R Z2588 u116 116) u122 122),Z4145⟩,⟨(R Z728 u31 31),Z1831,(R Z2858 u103 103),(R Z728 u31 31)⟩,⟨(R u84 Z945 84),Z2161,Z3338,(R u84 Z945 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1072 u69 69),Z2250,Z3454⟩,⟨Z452,(R (R (R Z1340 u82 82) u92 92) u122 122),Z2412,Z3780⟩,⟨(R Z596 u92 92),Z1604,Z2650,(R Z596 u92 92)⟩,⟨Z778,(R u37 Z1906 37),(R u121 Z3038 121),Z778⟩⟩,⟨⟨Z247,(R u71 Z1161 71),(R u37 Z2278 37),Z3572⟩,⟨Z479,Z1490,Z2462,Z3866⟩,⟨Z644,Z1724,(R Z2776 u56 56),Z644⟩,⟨Z803,Z2026,(R (R (R Z3206 u122 122) u125 125) u128 128),Z803⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u120 Z1217 120),Z2345,Z3658⟩,⟨Z509,Z1537,(R u121 Z2532 121),(R (R Z4014 u60 60) u124 124)⟩,⟨Z696,(R Z1763 u97 97),Z2806,Z696⟩,⟨Z871,(R u121 Z2106 121),Z3318,Z871⟩⟩,⟨⟨Z387,(R u121 Z1276 121),Z2372,Z3718⟩,⟨Z546,Z1582,(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u71 Z740 71),(R Z1842 u44 44),(R u120 Z2901 120),(R u71 Z740 71)⟩,⟨(R u84 Z952 84),(R Z2168 u122 122),Z3382,(R u84 Z952 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u84 (R Z1018 u82 82) 84) u92 92) u116 116),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3412⟩,⟨(R u65 Z421 65),Z1288,Z2377,Z3746⟩,⟨Z574,Z1588,(R (R Z2616 u49 49) u59 59),Z574⟩,⟨(R u71 Z749 71),Z1853,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u71 Z749 71)⟩⟩,⟨⟨Z156,Z1117,Z2258,Z3469⟩,⟨Z459,Z1378,Z2424,Z3789⟩,⟨Z602,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u101 Z2736 101),Z602⟩,⟨Z790,(R u101 Z1932 101),(R u61 (R u57 Z3110 57) 61),Z790⟩⟩,⟨⟨Z286,(R u71 Z1171 71),(R Z2325 u125 125),Z3579⟩,⟨Z484,(R Z1499 u125 125),Z2479,Z3876⟩,⟨Z652,(R Z1734 u33 33),Z2788,Z652⟩,⟨Z808,(R u120 Z2051 120),(R u61 Z3225 61),Z808⟩⟩,⟨⟨(R u7 Z341 7),(R u120 Z1223 120),Z2358,Z3668⟩,⟨Z523,Z1542,Z2557,Z4058⟩,⟨Z702,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2834 120),Z702⟩,⟨Z884,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3324,Z884⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u84 (R Z1022 u82 82) 84) u92 92) u116 116),Z2205,Z3427⟩,⟨Z436,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2383,Z3760⟩,⟨Z581,Z1592,Z2637,Z581⟩,⟨Z768,(R Z1869 u116 116),(R u121 Z2938 121),Z768⟩⟩,⟨⟨(R u84 Z179 84),(R Z1127 u82 82),Z2267,Z3550⟩,⟨Z469,(R Z1388 u92 92),Z2435,Z3820⟩,⟨Z628,Z1635,Z2758,Z628⟩,⟨Z796,(R u101 Z1937 101),(R u61 (R u57 Z3117 57) 61),Z796⟩⟩,⟨⟨Z293,Z1182,Z2333,Z3618⟩,⟨Z490,Z1530,(R Z2486 u128 128),Z3881⟩,⟨(R Z678 u30 30),Z1753,(R u120 Z2793 120),(R Z678 u30 30)⟩,⟨(R (R Z833 u25 25) u49 49),(R u120 Z2056 120),Z3257,(R (R Z833 u25 25) u49 49)⟩⟩,⟨⟨(R u71 Z365 71),(R u120 (R u84 Z1227 84) 120),Z2365,Z3707⟩,⟨Z531,Z1546,(R (R Z2566 u49 49) u58 58),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u7 Z714 7),Z1824,(R u120 Z2841 120),(R u7 Z714 7)⟩,⟨Z935,Z2154,Z3333,Z935⟩⟩⟩,⟨⟨⟨Z61,Z1058,Z2220,Z3437⟩,⟨Z446,(R (R Z1337 u92 92) u122 122),Z2392,Z3775⟩,⟨(R Z593 u92 92),Z1598,(R Z2643 u116 116),(R Z593 u92 92)⟩,⟨Z774,(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u125 125),Z774⟩⟩,⟨⟨(R u84 Z186 84),(R u7 Z1139 7),(R Z2274 u124 124),Z3568⟩,⟨Z476,(R Z1392 u92 92),(R (R Z2458 u44 44) u64 64),Z3830⟩,⟨Z635,(R (R Z1657 u92 92) u128 128),Z2771,Z635⟩,⟨Z800,(R u101 Z1941 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z800⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1209 84),Z2342,Z3652⟩,⟨Z499,Z1534,(R u121 Z2523 121),Z3958⟩,⟨Z686,(R Z1759 u97 97),Z2797,Z686⟩,⟨(R u65 Z856 65),(R u121 Z2096 121),(R (R Z3261 u125 125) u128 128),(R u65 Z856 65)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1270 121),Z2369,Z3713⟩,⟨(R Z540 u67 67),Z1551,(R (R (R Z2589 u82 82) u116 116) u122 122),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u71 Z733 71),Z1834,(R u120 Z2888 120),(R u71 Z733 71)⟩,⟨(R u84 Z947 84),(R Z2164 u122 122),Z3339,(R u84 Z947 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1073 u69 69),Z2251,Z3456⟩,⟨Z453,Z1341,Z2414,Z3782⟩,⟨(R Z597 u92 92),Z1605,Z2700,(R Z597 u92 92)⟩,⟨Z780,(R u37 Z1907 37),(R u121 Z3039 121),Z780⟩⟩,⟨⟨Z261,(R u71 Z1163 71),(R u101 Z2304 101),Z3574⟩,⟨Z480,(R Z1495 u125 125),Z2463,Z3868⟩,⟨(R Z646 u69 69),Z1726,(R u120 Z2780 120),(R Z646 u69 69)⟩,⟨Z804,Z2029,(R (R (R Z3207 u122 122) u125 125) u128 128),Z804⟩⟩,⟨⟨Z334,(R u84 Z1219 84),Z2346,Z3661⟩,⟨Z512,Z1538,(R Z2537 u97 97),Z4025⟩,⟨Z698,Z1765,Z2824,Z698⟩,⟨Z873,(R u121 Z2109 121),Z3319,Z873⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z1277 121),Z2373,Z3719⟩,⟨(R Z567 u28 28),Z1583,Z2594,(R (R Z4166 u60 60) u124 124)⟩,⟨(R u71 Z742 71),Z1845,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u71 Z742 71)⟩,⟨Z958,(R Z2169 u122 122),Z3384,Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R Z2195 u44 44) u59 59),Z3415⟩,⟨(R u65 Z424 65),(R (R (R Z1309 u25 25) u28 28) u30 30),Z2379,Z3756⟩,⟨Z576,Z1589,(R (R Z2618 u49 49) u59 59),Z576⟩,⟨(R u71 Z751 71),(R Z1865 u116 116),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u71 Z751 71)⟩⟩,⟨⟨Z159,(R Z1123 u82 82),Z2260,Z3486⟩,⟨Z460,Z1381,Z2427,Z3791⟩,⟨Z605,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u101 Z2742 101),Z605⟩,⟨Z791,(R u101 Z1933 101),(R u61 (R u57 Z3111 57) 61),Z791⟩⟩,⟨⟨Z287,(R u71 Z1172 71),Z2329,Z3614⟩,⟨Z485,Z1527,(R Z2482 u128 128),Z3878⟩,⟨Z659,Z1749,(R u120 Z2790 120),Z659⟩,⟨Z810,(R u120 Z2053 120),(R (R (R Z3236 u31 31) u59 59) u64 64),Z810⟩⟩,⟨⟨(R u7 Z342 7),(R u120 Z1224 120),Z2359,Z3670⟩,⟨Z525,Z1543,(R (R Z2562 u49 49) u58 58),(R (R Z4062 u60 60) u124 124)⟩,⟨Z703,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2836 120),Z703⟩,⟨Z917,(R (R Z2142 u41 41) u58 58),Z3325,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1028,Z2217,Z3432⟩,⟨Z440,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2385,Z3762⟩,⟨Z583,Z1594,Z2639,Z583⟩,⟨Z770,(R Z1870 u116 116),(R u121 Z2942 121),Z770⟩⟩,⟨⟨(R u84 Z181 84),(R Z1128 u82 82),(R Z2270 u124 124),Z3563⟩,⟨Z470,(R Z1389 u92 92),Z2439,Z3823⟩,⟨Z629,(R (R Z1654 u92 92) u128 128),Z2760,Z629⟩,⟨Z797,(R u101 Z1938 101),(R u61 (R u57 Z3118 57) 61),Z797⟩⟩,⟨⟨(R Z295 u69 69),Z1184,Z2335,Z3619⟩,⟨Z493,Z1531,(R Z2487 u128 128),Z3883⟩,⟨Z681,Z1754,(R u120 Z2794 120),Z681⟩,⟨(R u65 Z849 65),(R u120 Z2057 120),(R (R Z3258 u125 125) u128 128),(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z366 71),(R u120 Z1228 120),Z2366,Z3708⟩,⟨Z532,Z1547,(R Z2567 u58 58),Z4138⟩,⟨(R u7 Z716 7),Z1825,Z2847,(R u7 Z716 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z2156,Z3335,(R (R Z938 u3 3) u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1060,Z2221,Z3439⟩,⟨Z450,(R (R (R Z1338 u82 82) u92 92) u122 122),Z2409,Z3776⟩,⟨Z594,Z1600,(R Z2644 u116 116),Z594⟩,⟨Z775,(R u101 Z1901 101),(R u121 Z3036 121),Z775⟩⟩,⟨⟨(R u84 Z187 84),(R u7 Z1148 7),(R Z2275 u124 124),Z3569⟩,⟨Z477,Z1475,(R (R Z2460 u44 44) u64 64),Z3854⟩,⟨Z638,(R (R Z1658 u92 92) u128 128),Z2772,Z638⟩,⟨Z801,Z2011,Z3204,Z801⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1213 84),Z2343,Z3653⟩,⟨Z500,Z1535,(R u121 Z2525 121),Z3973⟩,⟨Z690,(R Z1760 u97 97),Z2799,Z690⟩,⟨(R Z859 u82 82),(R u121 Z2100 121),(R Z3263 u125 125),(R Z859 u82 82)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1271 121),Z2370,Z3715⟩,⟨(R Z541 u67 67),Z1580,(R (R (R Z2591 u82 82) u116 116) u122 122),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u71 Z736 71),Z1837,(R u120 Z2889 120),(R u71 Z736 71)⟩,⟨(R u84 Z948 84),(R Z2166 u122 122),Z3341,(R u84 Z948 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1075 u69 69),Z2253,Z3458⟩,⟨Z454,(R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59),Z2415,Z3783⟩,⟨(R Z598 u92 92),Z1606,(R u37 Z2703 37),(R Z598 u92 92)⟩,⟨Z785,(R u37 Z1909 37),(R u121 Z3040 121),Z785⟩⟩,⟨⟨Z264,(R u71 Z1165 71),(R u101 Z2307 101),Z3575⟩,⟨Z481,(R Z1496 u125 125),Z2465,Z3873⟩,⟨(R Z647 u69 69),Z1728,(R u120 Z2781 120),(R Z647 u69 69)⟩,⟨Z805,(R (R Z2034 u39 39) u56 56),(R (R Z3209 u122 122) u125 125),Z805⟩⟩,⟨⟨(R u7 Z335 7),(R u84 Z1220 84),Z2348,Z3663⟩,⟨(R Z515 u3 3),Z1539,Z2541,(R (R Z4031 u60 60) u124 124)⟩,⟨Z699,Z1773,(R (R Z2829 u39 39) u56 56),Z699⟩,⟨Z881,Z2117,Z3321,Z881⟩⟩,⟨⟨(R u1 Z398 1),(R u121 Z1279 121),Z2374,Z3721⟩,⟨(R (R Z569 u28 28) u44 44),Z1584,Z2604,(R (R Z569 u28 28) u44 44)⟩,⟨(R u71 Z745 71),Z1846,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u71 Z745 71)⟩,⟨(R Z969 u67 67),Z2170,Z3385,(R Z969 u67 67)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487148 ok2487148)
