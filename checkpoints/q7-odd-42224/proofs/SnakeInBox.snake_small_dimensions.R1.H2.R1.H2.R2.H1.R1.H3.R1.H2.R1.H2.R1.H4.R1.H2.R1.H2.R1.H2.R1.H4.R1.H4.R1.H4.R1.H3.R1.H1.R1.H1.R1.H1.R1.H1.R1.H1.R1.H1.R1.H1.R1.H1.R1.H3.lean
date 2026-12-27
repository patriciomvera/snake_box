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
private def s2486836 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391773) (lf 155653) (lf 155653)) (lf 53328528744465) (lf 106115624304800) (lf 123710025212113)) (node (node (lf 5435957261) (lf 3260747) (lf 5435957261) (lf 5435957261)) (lf 127005875298467) (lf 1925339) (lf 7315742819)) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766673) (lf 121510599237781) (lf 1007715)) (node (node (lf 120409073868947) (lf 126457259802696) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 53332555767837) (lf 1720444884832075870))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 117111747322053) (lf 6778806307)) (node (node (lf 7674638256168252833928) (lf 3473749) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102815948431523) (lf 14832738501) (lf 68726792429645)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 119311441649815) (lf 1728691)) (node (node (lf 121506840682651) (lf 2080894) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021037) (lf 139103053766813) (lf 3219847))) (node (node (node (lf 10268778629) (lf 3522869) (lf 10268778629) (lf 10268778629)) (lf 1466531) (lf 14362935495) (lf 1603340847951945796)) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (lf 12684992653) (lf 14027432081) (lf 16980484269)) (node (node (lf 18143619768329) (lf 1277980) (lf 18143619768329) (lf 18143619768329)) (lf 169328347856916) (lf 119311307448473) (lf 8255266875)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 69825498701915) (lf 3547567))) (node (node (node (lf 95118293049477) (lf 3506497) (lf 95118293049477) (lf 95118293049477)) (lf 1876101) (lf 110514274869385) (lf 13208364209366475784230)) (node (node (lf 83417800140907063963435012) (lf 3457383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 14698602707) (lf 16040911023)) (node (node (lf 972861642219094152) (lf 138550545711156) (lf 972861642219094152) (lf 972861642219094152)) (lf 105015642742935) (lf 16846135515) (lf 1711436586065690716)) (node (lf 12819095703) (lf 140200551833759) (lf 122610245099679) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (lf 87046201075363972919820304) (lf 1613893) (lf 123709890961569)) (node (node (lf 3288604689) (lf 3457357) (lf 3288604689) (lf 3288604689)) (lf 1368201) (lf 6241787981) (lf 109412288176133265261609002)) (node (node (lf 7822230220957885309060) (lf 3449251) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1581233) (lf 972894631594852500) (lf 811059)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029098) (lf 68725718556749) (lf 140204310388927))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (lf 123708011454609) (lf 117111478853765) (lf 15772459235)) (node (node (lf 5570207763) (lf 3408215) (lf 5570207763) (lf 5570207763)) (lf 837765199746654370) (lf 14832738445) (lf 13429788191944845590604)) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 9076798002144061571222) (lf 17114783927)) (node (lf 121506572230797) (lf 139101174472885) (lf 139103322218701) (lf 3285391))) (node (node (node (lf 13490069641) (lf 3473719) (lf 13490069641) (lf 13490069641)) (lf 15235080355) (lf 40136939708425) (lf 15906676933)) (node (node (lf 29139004465171) (lf 3490145) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 15101206673) (lf 139104127393965)) (node (node (lf 1261025489527685128) (lf 109962706092076) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685058197) (lf 977398781112287384) (lf 16980599003)) (node (lf 6375612447) (lf 140200686117051) (lf 69825364451415) (lf 3326217))) (node (node (node (lf 918828892453707908) (lf 3195205) (lf 918828892453707908) (lf 918828892453707908)) (lf 1026919682631024772) (lf 114912455598217) (lf 131407143297191)) (node (node (lf 99516339626131) (lf 3359083) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 32437673631771) (lf 125356808634426) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161190) (lf 14698569883) (lf 139104127525053)) (node (lf 18144022470681) (lf 9371806279240076607646) (lf 1144037465621479582) (lf 3277079)))) (node (node (node (node (lf 872488965) (lf 3359011) (lf 872488965) (lf 872488965)) (lf 106113677910169) (lf 46734143692805) (lf 8302034753247350751392)) (node (node (lf 10805715085) (lf 3342673) (lf 10805715085) (lf 10805715085)) (lf 32438747504683) (lf 7315497029) (lf 15906726059)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 52232641470487) (lf 2023651)) (node (node (lf 51129237069845) (lf 138552827412566) (lf 51129237069845) (lf 51129237069845)) (lf 9224227823600260169882) (lf 105181121531399715726983244) (lf 1148555360443678910))) (node (node (node (lf 13745036271621) (lf 3457325) (lf 13745036271621) (lf 13745036271621)) (lf 8265006124671624773776) (lf 125908377182341) (lf 15772442787)) (node (node (lf 10403094675) (lf 3539287) (lf 10403094675) (lf 10403094675)) (lf 26941055131661) (lf 53331750395977) (lf 16980484331)) (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 123709622509781) (lf 2056315)) (node (lf 103914386137229) (lf 103915996946589) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 24740152582149) (lf 3391803) (lf 24740152582149) (lf 24740152582149)) (lf 1876131) (lf 57729796874309) (lf 57731273252903)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 6107603027) (lf 69826438324271)) (node (node (lf 119307280507029) (lf 1409068) (lf 119307280507029) (lf 119307280507029)) (lf 170427993702438) (lf 6376104027) (lf 17114816699)) (node (lf 10551960966121102983190) (lf 140200686117039) (lf 12913288357382577635358) (lf 3162383))) (node (node (node (lf 148437157003280) (lf 3375433) (lf 148437157003280) (lf 148437157003280)) (lf 56628540203047) (lf 936859236700815496) (lf 1071983720075411622)) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (lf 1369121227842879504) (lf 1531274456545771540) (lf 16040730801)) (node (node (lf 10404369013426501148690) (lf 117660629778496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653868811560468630) (lf 53332555817045) (lf 1139548160517701820)) (node (lf 53330676293663) (lf 21475368992) (lf 53332690051105) (lf 3424537)))) (node (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (lf 106113677893785) (lf 55530505150469) (lf 1013430876934635680)) (node (node (lf 14026940553) (lf 3342675) (lf 14026940553) (lf 14026940553)) (lf 58827831894059) (lf 100344827939109294114897932) (lf 1941613)) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 1540278906820018198) (lf 2056403)) (node (node (lf 10478164980977407000588) (lf 1867876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139101174472891) (lf 139103322218715) (lf 9408965512754617893054))) (node (node (node (lf 1188963496839159812) (lf 3391797) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 2886000675) (lf 1630279) (lf 13134568226422340206660)) (node (node (lf 12013723795) (lf 3211615) (lf 12013723795) (lf 12013723795)) (lf 1351139265060642858) (lf 1513262256791060496) (lf 16980484325)) (node (node (lf 963870386419859607) (lf 125354526933016) (lf 963870386419859607) (lf 963870386419859607)) (lf 169328347856916) (lf 123709622509721) (lf 8389615675)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3457285))) (node (node (node (lf 9887797121270329483268) (lf 3375425) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417349) (lf 12101424440460528091144) (lf 13208364209916567371846)) (node (node (lf 29139004465157) (lf 3539301) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 12470404365078758055954) (lf 16040943847)) (node (node (lf 88520954912905) (lf 117659824472116) (lf 88520954912905) (lf 88520954912905)) (lf 1396146124410372118) (lf 6107586587) (lf 68727732019293)) (node (lf 14966595743) (lf 140200551866551) (lf 140202833862871) (lf 3293455))) (node (node (node (lf 11678236816) (lf 3490121) (lf 11678236816) (lf 11678236816)) (lf 15503515811) (lf 876635) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (lf 1450159) (lf 121510599237843) (lf 130857723101360)) (node (node (lf 102814874558611) (lf 138551351017536) (lf 102814874558611) (lf 102814874558611)) (lf 1414197357163462682) (lf 51133398294557) (lf 1720444884832075870)) (node (lf 35736342732817) (lf 106115691421873) (lf 1585320401457348640) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 286725) (lf 286725)) (lf 53330676293657) (lf 869299194305052832) (lf 123710025212065)) (node (node (lf 2214731785) (lf 3293515) (lf 2214731785) (lf 2214731785)) (lf 127005875364007) (lf 15705260236) (lf 7315742763)) (node (node (lf 7822230220957885309074) (lf 3424627) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460909) (lf 121510330671253) (lf 1007699)) (node (node (lf 837756402579759250) (lf 1638472) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 68725987057741) (lf 140204578824415))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (lf 106113677861009) (lf 125907840344261) (lf 7181492323)) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (lf 129205167038635) (lf 15906480325) (lf 68726792429613)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 122609976533143) (lf 1126035161941164210)) (node (lf 103914386186389) (lf 139100906021021) (lf 123709890928845) (lf 3227907))) (node (node (node (lf 110511187370117) (lf 3359031) (lf 110511187370117) (lf 110511187370117)) (lf 1859747) (lf 15436677319) (lf 130307497681093)) (node (node (lf 15944596496403) (lf 3375457) (lf 15944596496403) (lf 15944596496403)) (lf 15906349229) (lf 15101206729) (lf 15906480301)) (node (node (lf 10330320810210796666888) (lf 98967589650476) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 20669964308) (lf 123709622395033) (lf 8255135803)) (node (lf 1302559) (lf 106115691405495) (lf 69825498701911) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 3522881) (lf 112711552966797) (lf 112711552966797)) (lf 12148121733) (lf 119311039013063) (lf 131407143526599)) (node (node (lf 86321931657363) (lf 3506535) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 14430134419) (lf 17114718383)) (node (node (lf 972865490711134344) (lf 1490998) (lf 972865490711134344) (lf 972865490711134344)) (lf 135802505322663) (lf 14832853147) (lf 208915598770268)) (node (lf 14966579351) (lf 7084410014100092207262) (lf 140202699612319) (lf 3162391)))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 46734412161093) (lf 123709890896033)) (node (node (lf 5436219409) (lf 3178833) (lf 5436219409) (lf 5436219409)) (lf 1450121) (lf 7315529805) (lf 16040960235)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 1450129) (lf 990909030104334484) (lf 679987)) (node (node (lf 1286173) (lf 1736788) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 51132995575837) (lf 140204310257855))) (node (node (node (lf 13221666949) (lf 3375405) (lf 13221666949) (lf 13221666949)) (lf 7084274890716363292816) (lf 125907571875973) (lf 15369789603)) (node (node (lf 1812127763) (lf 3424599) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 15906480269) (lf 13429720636300764741676)) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 9076770979996205891734) (lf 16577781975)) (node (lf 121508719730843) (lf 106115557073053) (lf 123709890863261) (lf 3293443))) (node (node (node (lf 13490135177) (lf 3506487) (lf 13490135177) (lf 13490135177)) (lf 15235113123) (lf 57729796874311) (lf 129757741859012)) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 1008921229187940496) (lf 9298226494919463764140)) (node (node (lf 1261025489527668744) (lf 116559775957036) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103366241173652) (lf 1008925627905540248) (lf 16980598971)) (node (lf 2080595991) (lf 106115691372719) (lf 69825364418591) (lf 3178765))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (lf 1368103) (lf 119310502109321) (lf 135805189808295)) (node (node (lf 117108525670547) (lf 3506539) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622125) (lf 46734814781461) (lf 1144045712696983726)) (node (node (lf 32437539397651) (lf 1523770) (lf 32437539397651) (lf 32437539397651)) (lf 1107989974220161174) (lf 16846119067) (lf 139105000063196)) (node (lf 35736342749213) (lf 1581121) (lf 1144037465621446814) (lf 3326231)))) (node (node (node (node (lf 1409359877) (lf 3391779) (lf 1409359877) (lf 1409359877)) (lf 123705863954585) (lf 55530236715013) (lf 1013431976714764448)) (node (node (lf 11879456909) (lf 3195219) (lf 11879456909) (lf 11879456909)) (lf 32438613270563) (lf 5167947789) (lf 16040943843)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 47834326425623) (lf 2023635)) (node (node (lf 10477894764999764770828) (lf 125359358771296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 106115557187765) (lf 105180088500219139439820828) (lf 1148555360443547838))) (node (node (node (lf 40133315338245) (lf 3178801) (lf 40133315338245) (lf 40133315338245)) (lf 8265006124671624741008) (lf 954875284611965060) (lf 1053968771944571042)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (lf 59926672416811) (lf 53331750395921) (lf 15906726061)) (node (node (lf 118209782210711) (lf 109961363914776) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 119311441764553) (lf 8523849851)) (node (lf 121506572181645) (lf 139100905971885) (lf 139103053717661) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 3440955) (lf 24740957921293) (lf 24740957921293)) (lf 12148121763) (lf 44535120437257) (lf 61029808365607)) (node (node (lf 29138736029701) (lf 3424613) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 5704933395) (lf 69826438291503)) (node (node (lf 88520954929289) (lf 105565196386356) (lf 88520954929289) (lf 88520954929289)) (lf 170427993702422) (lf 6241869907) (lf 16846250171)) (node (lf 10805829787) (lf 140200686117023) (lf 123710025195735) (lf 3211535))) (node (node (node (lf 1302673) (lf 3408201) (lf 1302673) (lf 1302673)) (lf 1324087980348203042) (lf 972888033719779464) (lf 1108012517094375590)) (node (node (lf 117108525703317) (lf 3211631) (lf 117108525703317) (lf 117108525703317)) (lf 11879702701) (lf 1531270608053633044) (lf 15906513073)) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 68725987057755) (lf 139104060407996)) (node (lf 18143888220177) (lf 175926222913568) (lf 53332689952801) (lf 3490073)))) (node (node (node (node (lf 9592613174099549683717) (lf 3227943) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 123705863938201) (lf 55531042021381) (lf 1859683)) (node (node (lf 11879587985) (lf 3375445) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 14027432133) (lf 68726792478821)) (node (node (lf 10256632915856673923090) (lf 3539325) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691405347) (lf 1540282755446259734) (lf 2056371)) (node (node (lf 10478164982626875768844) (lf 139653278580836) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103916399665309) (lf 123709890977949) (lf 3162371))) (node (node (node (lf 1188989885118226436) (lf 3424565) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 10699552943005631823907) (lf 56630687899719) (lf 1603340847951945826)) (node (node (lf 14161207443) (lf 3244383) (lf 14161207443) (lf 14161207443)) (lf 1351139264859291660) (lf 123709085556937) (lf 15906676941)) (node (node (lf 963870386419851410) (lf 1245208) (lf 963870386419851410) (lf 963870386419851410)) (lf 20669964338) (lf 119311441666201) (lf 8523833451)) (node (lf 8117414157133615939732) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 3482023))) (node (node (node (lf 86321394720901) (lf 3408193) (lf 86321394720901) (lf 86321394720901)) (lf 1876141) (lf 12101532526851584983048) (lf 13208364209916567371814)) (node (node (lf 46731190509573) (lf 3359079) (lf 46731190509573) (lf 46731190509573)) (lf 16040468655) (lf 14430150867) (lf 17114718443)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642841255) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (lf 10671579287) (lf 140200551866543) (lf 123710025162911) (lf 3326223))) (node (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (lf 12282355879) (lf 181426532859980) (lf 197919140249672)) (node (node (lf 117108525670533) (lf 3342703) (lf 117108525670533) (lf 117108525670533)) (lf 12953460911) (lf 119311307530437) (lf 130857723101360)) (node (node (lf 120407060603027) (lf 116561655005256) (lf 120407060603027) (lf 120407060603027)) (lf 1414197357163397146) (lf 68725718605853) (lf 210015244730478)) (node (lf 53328528777233) (lf 106115691421857) (lf 1585320401457250336) (lf 3244315))))) (node (node (node (node (node (lf 141839281831940) (lf 3473693) (lf 141839281831940) (lf 141839281831940)) (lf 53330676293649) (lf 106115624206496) (lf 123710025179345)) (node (node (lf 3288473609) (lf 3342667) (lf 3288473609) (lf 3288473609)) (lf 1035927981531652258) (lf 1679437) (lf 7449960547)) (node (node (lf 7822230218758660702340) (lf 3506547) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686289) (lf 990910679573217476) (lf 1007667)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 53332555702301) (lf 140204578824383))) (node (node (node (lf 1155205) (lf 3195179) (lf 1155205) (lf 1155205)) (lf 123705863905425) (lf 112713432342661) (lf 6913024035)) (node (node (lf 1543675923) (lf 3539285) (lf 1543675923) (lf 1543675923)) (lf 102816082649251) (lf 13758931085) (lf 59930162339885)) (node (node (lf 118207768879251) (lf 3473791) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 9076798002144061571270) (lf 17114783975)) (node (lf 121506572230805) (lf 106115557138605) (lf 139103322218709) (lf 3252619))) (node (node (node (lf 10268844169) (lf 3408183) (lf 10268844169) (lf 10268844169)) (lf 11476983971) (lf 15436792007) (lf 15906676963)) (node (node (lf 29138736029715) (lf 3408225) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486540) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 10330320810210796666888) (lf 102266124582956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685058227) (lf 1008925627905638600) (lf 17114833147)) (node (lf 2214846491) (lf 106115691405487) (lf 53332690001951) (lf 3178761))) (node (node (node (lf 918820095555379332) (lf 3547567) (lf 918820095555379332) (lf 918820095555379332)) (lf 15369347205) (lf 114912455614601) (lf 127008828350631)) (node (node (lf 99516071190675) (lf 3539303) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 14698569875) (lf 140203773485287)) (node (node (lf 972865490711117960) (lf 138550679928886) (lf 972865490711117960) (lf 972865490711117960)) (lf 135802505322647) (lf 16846151899) (lf 139105067180221)) (node (lf 14966841503) (lf 9371810785588751483038) (lf 140202699579551) (lf 3211543)))) (node (node (node (node (lf 10872832132) (lf 3522847) (lf 10872832132) (lf 10872832132)) (lf 106113677910173) (lf 55530505183301) (lf 123709622460577)) (node (node (lf 82209907429036952849055752) (lf 3211601) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11812520072) (lf 5436448781) (lf 15906726115)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 12953460881) (lf 990910679573102740) (lf 1666398938913718322)) (node (node (lf 18143888236565) (lf 138552693194836) (lf 18143888236565) (lf 18143888236565)) (lf 9224227824150619963546) (lf 68725718556701) (lf 140203773386943))) (node (node (node (lf 1613957) (lf 3391789) (lf 1613957) (lf 1613957)) (lf 8264866511433774596240) (lf 125908377247941) (lf 15772475619)) (node (node (lf 5570224147) (lf 3473751) (lf 5570224147) (lf 5570224147)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 13429788191944845393964)) (node (node (lf 100615985488019) (lf 94568200896536) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 9076798002144061472918) (lf 16577781943)) (node (lf 103914654638229) (lf 139101174472877) (lf 139103322218653) (lf 3318163))) (node (node (node (lf 900803498022609028) (lf 3522871) (lf 900803498022609028) (lf 900803498022609028)) (lf 1417379) (lf 44535120453641) (lf 1892455)) (node (node (lf 15944596496389) (lf 3539297) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 1728595) (lf 1957999)) (node (node (lf 88520954929301) (lf 123156845821996) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 1008925627771322520) (lf 17114816747)) (node (lf 6375596059) (lf 106115691372703) (lf 12913153249393756520478) (lf 3195149))) (node (node (node (lf 385041) (lf 3211591) (lf 385041) (lf 385041)) (lf 30239724199971) (lf 119311039013001) (lf 1108016365720846534)) (node (node (lf 117110136283283) (lf 3539307) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 51132995510293) (lf 16040960209)) (node (node (lf 50031738724379) (lf 109964048269376) (lf 50031738724379) (lf 50031738724379)) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 139105000063164)) (node (lf 35736342749209) (lf 175926222913568) (lf 1144036915530088606) (lf 3375385)))) (node (node (node (node (lf 4630585349) (lf 3457315) (lf 4630585349) (lf 4630585349)) (lf 123708011454623) (lf 55531042086981) (lf 1013431976714698912)) (node (node (lf 14026940557) (lf 3227987) (lf 14026940557) (lf 14026940557)) (lf 58826892337187) (lf 7315628109) (lf 16040943787)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 1540282755446358086) (lf 2023603)) (node (node (lf 10478164982626875818004) (lf 1835104) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557187757) (lf 105181121531399715726917660) (lf 1148555359906676926))) (node (node (node (lf 40133852209157) (lf 3211569) (lf 40133852209157) (lf 40133852209157)) (lf 8265006124671490523280) (lf 1026932878649892996) (lf 1876069)) (node (node (lf 14161191059) (lf 3178845) (lf 14161191059) (lf 14161191059)) (lf 59926672416781) (lf 53331750363153) (lf 139104127639781)) (node (node (lf 819742003801809042) (lf 116558433779736) (lf 819742003801809042) (lf 819742003801809042)) (lf 6863008549520194945170) (lf 119311441764505) (lf 8389615723)) (node (lf 121508719730829) (lf 139100905971869) (lf 139103053652125) (lf 3424517))) (node (node (node (lf 24740957888517) (lf 3522875) (lf 24740957888517) (lf 24740957888517)) (lf 15369412771) (lf 57729259970569) (lf 56631493189671)) (node (node (lf 46730922074117) (lf 3457381) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 6107619411) (lf 1648378493627318318)) (node (node (lf 119307817394327) (lf 109963242962996) (lf 119307817394327) (lf 119307817394327)) (lf 1396146124410372118) (lf 6241869851) (lf 16846119099)) (node (lf 10805829783) (lf 105015911309487) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 1433745) (lf 3424585) (lf 1433745) (lf 1433745)) (lf 1324114368627269666) (lf 972891882211819656) (lf 1108016365720617126)) (node (node (lf 99516071190661) (lf 3244399) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783085) (lf 12544200348022960848916) (lf 15973843152)) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (lf 67623924883483) (lf 53332555816989) (lf 2089087)) (node (lf 35736342732825) (lf 175926222913568) (lf 1585320401457348688) (lf 3522841)))) (node (node (node (node (lf 10000343173) (lf 3260711) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 11953868503918762827780) (lf 6913040483)) (node (node (lf 14027071633) (lf 3391829) (lf 14027071633) (lf 14027071633)) (lf 10994736881380318601250) (lf 14832771277) (lf 59930565189677)) (node (node (lf 10256777031044749778962) (lf 3359103) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405331) (lf 122610110881991) (lf 1859795)) (node (node (lf 88521223397517) (lf 1884262) (lf 88521223397517) (lf 88521223397517)) (lf 139100906021045) (lf 139103053766869) (lf 3187075))) (node (node (node (lf 1188989885655097348) (lf 3473717) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 1368227) (lf 179226167279687) (lf 1603338648727339076)) (node (node (lf 12013756563) (lf 3277151) (lf 12013756563) (lf 12013756563)) (lf 1351139265060642828) (lf 14027432137) (lf 15906676909)) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (lf 169328347856916) (lf 123709622493385) (lf 8523833435)) (node (lf 8117414157133615939724) (lf 9298023808194401697948) (lf 1826911) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (lf 1482885) (lf 114912455614661) (lf 13208337187768711561254)) (node (node (lf 46732801187861) (lf 3408231) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 14698586323) (lf 16040943791)) (node (node (lf 7969714099905612644488) (lf 125356405981236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841239) (lf 14967087323) (lf 208915598884972)) (node (lf 12819095707) (lf 140200551866527) (lf 140202833862815) (lf 3457297))) (node (node (node (lf 1140957193) (lf 3195211) (lf 1140957193) (lf 1140957193)) (lf 15503581351) (lf 1794253) (lf 1925227)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (lf 12953460909) (lf 121510330785989) (lf 15973613744)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 11585104749883086422042) (lf 53332555767885) (lf 210015244730462)) (node (lf 53330676293661) (lf 869299194305052832) (lf 1585320401323032608) (lf 3277083))))) (node (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (lf 87046200935750735069642768) (lf 106115489988768) (lf 123709890961617)) (node (node (lf 5435957257) (lf 3440973) (lf 5435957257) (lf 5435957257)) (lf 1450151) (lf 5436448837) (lf 7449960491)) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460881) (lf 990910679573217428) (lf 811091)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 7010609527555859234970) (lf 68725987057693) (lf 140204578693311))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 125908377215173) (lf 15504023779)) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (lf 129205167055019) (lf 15906611405) (lf 68726792233005)) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (lf 12148170915) (lf 8191327264458147414166) (lf 17114783959)) (node (lf 103914386186381) (lf 106115557138589) (lf 123709890928797) (lf 3260675))) (node (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (lf 12013854883) (lf 1646665) (lf 15369789637)) (node (node (lf 46730922074131) (lf 3440993) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 14027399313) (lf 139104127590573)) (node (node (lf 1261025489527685140) (lf 105564659515436) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148170901) (lf 1008925627905638552) (lf 16980599019)) (node (lf 2214846487) (lf 106115691405471) (lf 69825498701855) (lf 3211529))) (node (node (node (lf 918828891648401540) (lf 3178821) (lf 918828891648401540) (lf 918828891648401540)) (lf 15369412741) (lf 119311039013061) (lf 135805726941383)) (node (node (lf 117108257235091) (lf 3178857) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 1744981) (lf 140203773485231)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 14967070875) (lf 139105067049149)) (node (lf 1318945) (lf 9371810785588483047582) (lf 1008928926708973726) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (lf 123705863954589) (lf 55531042054213) (lf 1013431976714764496)) (node (node (lf 9731940489) (lf 3244369) (lf 9731940489) (lf 9731940489)) (lf 1400875) (lf 6241755205) (lf 16846266603)) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 1761367) (lf 2056439)) (node (node (lf 15944730714125) (lf 1753174) (lf 15944730714125) (lf 15944730714125)) (lf 9224218816401005428890) (lf 68725718491165) (lf 1148555360443678942))) (node (node (node (lf 1122313) (lf 3440941) (lf 1122313) (lf 1122313)) (lf 8265006124671624773784) (lf 117111747289221) (lf 15504007331)) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 1712209) (lf 15906726117)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 9076798001593970114710) (lf 16577650871)) (node (lf 121508719763613) (lf 139101174472861) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (lf 1482915) (lf 57729259986953) (lf 61029942616103)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 5839167571) (lf 69826438324327)) (node (node (lf 84122774184073) (lf 125355869110316) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 1794139) (lf 17114816731)) (node (lf 6375596055) (lf 140200686117047) (lf 12913288357932669026334) (lf 3244301))) (node (node (node (lf 385055) (lf 3260743) (lf 385055) (lf 385055)) (lf 56628540137507) (lf 972891882211819716) (lf 1108016365720846502)) (node (node (lf 86321931657349) (lf 3178861) (lf 86321931657349) (lf 86321931657349)) (lf 1369129474381430828) (lf 1531274456545771588) (lf 16040960177)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107989974220062870) (lf 1810525) (lf 139104999932092)) (node (lf 53328528793625) (lf 21475369008) (lf 1843297) (lf 3408153)))) (node (node (node (node (lf 4630618117) (lf 3522851) (lf 4630618117) (lf 4630618117)) (lf 88521223381137) (lf 46734412128261) (lf 1013431976446263456)) (node (node (lf 10805715081) (lf 3277139) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 7315496973) (lf 9224444023324234498218)) (node (node (lf 47832446984211) (lf 3473789) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 1540282755446358038) (lf 2056419)) (node (node (lf 10478164982626875817996) (lf 138553498501216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115557187741) (lf 123709890978005) (lf 1148553160883421374))) (node (node (node (lf 40133852274697) (lf 3375413) (lf 40133852274697) (lf 40133852274697)) (lf 1335331) (lf 1026937276964839556) (lf 57731139264581)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 1351106279510458380) (lf 1513254010118275088) (lf 139104127639725)) (node (node (lf 963857191877664914) (lf 123155503644696) (lf 963857191877664914) (lf 963857191877664914)) (lf 1482805) (lf 123709622509769) (lf 8389615707)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 8265136760400524181660) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (lf 1482925) (lf 12101532530700077023300) (lf 61029808136231)) (node (node (lf 46732801155093) (lf 3506533) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 5839151123) (lf 1648386740300103726)) (node (node (lf 119307280507017) (lf 116560312827956) (lf 119307280507017) (lf 119307280507017)) (lf 170427993604118) (lf 6376087579) (lf 2072701)) (node (lf 12819112095) (lf 105015911309471) (lf 123710025195679) (lf 3260687))) (node (node (node (lf 1433759) (lf 3457353) (lf 1433759) (lf 1433759)) (lf 12282290339) (lf 972891882211803272) (lf 9076870067985174806694)) (node (node (lf 117108257235077) (lf 3285391) (lf 117108257235077) (lf 117108257235077)) (lf 12953460911) (lf 1531274456545656852) (lf 15973843120)) (node (node (lf 120407194837147) (lf 1572928) (lf 120407194837147) (lf 120407194837147)) (lf 1414197357163462698) (lf 68725718605909) (lf 69827243663455)) (node (lf 53328528777241) (lf 175926222913568) (lf 12986944728738600452128) (lf 3162395)))) (node (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (lf 123705863938193) (lf 11953940561512800755716) (lf 7181475939)) (node (node (lf 14027202705) (lf 3424597) (lf 14027202705) (lf 14027202705)) (lf 102816082665643) (lf 15906513101) (lf 68726792478765)) (node (node (lf 10256777044239291965458) (lf 3383707) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959840803) (lf 122610110881943) (lf 1859763)) (node (node (lf 103914654638235) (lf 2064508) (lf 103914654638235) (lf 103914654638235)) (lf 103916399599773) (lf 121510733455517) (lf 3195139))) (node (node (node (lf 9731907717) (lf 3506485) (lf 9731907717) (lf 9731907717)) (lf 1400995) (lf 127008023060679) (lf 1603340847750594628)) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686315) (lf 15101206733) (lf 16980484301)) (node (node (lf 13745439023113) (lf 123155772080156) (lf 13745439023113) (lf 13745439023113)) (lf 169328347856916) (lf 123709622493337) (lf 8523833403)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 53332690034775) (lf 3522821))) (node (node (node (lf 112710479126669) (lf 3473729) (lf 112710479126669) (lf 112710479126669)) (lf 1876149) (lf 119310502125765) (lf 13208364209916567142438)) (node (node (lf 46732801122309) (lf 3424615) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 14295916691) (lf 17114718439)) (node (node (lf 972865490711134356) (lf 1474612) (lf 972865490711134356) (lf 972865490711134356)) (lf 100617327796375) (lf 14832853203) (lf 208915598884956)) (node (lf 14966579355) (lf 140200551833775) (lf 140202699612375) (lf 3490065))) (node (node (node (lf 3288473613) (lf 3244363) (lf 3288473613) (lf 3288473613)) (lf 15503646887) (lf 1925325) (lf 7449976939)) (node (node (lf 117110136283269) (lf 3359091) (lf 117110136283269) (lf 117110136283269)) (lf 1450157) (lf 121510599237829) (lf 15839396016)) (node (node (lf 120407194820755) (lf 125357748158536) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559987) (lf 68725987057749) (lf 210015244632158)) (node (lf 35736342700049) (lf 106115624304816) (lf 123710025212121) (lf 3326235))))))
set_option maxRecDepth 524288 in
private def p2486836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec30e86a3141224ec4c189c702c21aa41dc877312c11aa612789aa8cf7261c4cb864d0a1e1aa42c38591138e19ec541895a8f5b130c23a459194c22552288c10b04d601ac036803114fa0d3c0008513023a1f8c0438085010600cc0098011005e003c0018959067229fc41b8839107621ec43e888111061f0c3d987b70f3a1e843d487ad11fe2314401882f116a23bc40c87fd1052066c15e8275053a1a0c0b8837511b61874351870d099e14442fd859091b71934287826b0216261c46d8933126a24e4213844508e614f449b85870d51236e354858711b5264e261861891b7264c46d896c9327271c4c94a838986111423a499390de0a341288992938f15044c5499382c20c244b780e70019261e2c686a892b3042c135803102ce00cc0178959117623d647388f512f603e44da832912fb137c05f495980da000c085826b00d600c453e834f0002144c08e87e3005e004400a80130066020c042882b0aaa2a043d0881904ea160426789590c3a25d4341847b11021ea43fe817106ea1c3447f87c3113613ca4bac2bd0c7e20bc469c90911a525664cb895912aa254c40e895a92b3298412f886f932621bc2a181629057066c40188050f6e1eec44f8831057a1a644ac882b0d4622ec47388f512da25ec4c283a914921c6c3b648f58ca6236c4b7486f92ea089c4c947e3810a020c019803100260054008802f001e23d43d9885b07da1f8c19c883b0f6e200c417886e91eb2004416886f8336125415e47e3890a1f8c15e88310f7620140cd856f0b0a162c415863510de22ee46d893090df239c437897d12f610d429f80f90a1921be329898712de20762a1822702c51f8e35284951056066c40187a58f6e227c27b451380d601b40188a7d069e021404180130022000c00087e30fca1f9c3f4879d0f421e943d487f9104a21f444988bb11ea2074437827514fe0a740b88a8106ea0a5c018826b02160214041803300260054008802f0a26066c4008803100a1ecc3db87bb10b6227c41883ed057a1a9427b882a93370c2437b464f8c9e1dea415c9971056239a4acc4cf09e9239e4a988db86120a32415ca610cf7194c12f89888ca703e42a081608a2701ac036803114fa0d3c04280830066005400880010ade12542c2858b0b1e0af4415882d105e1f0c3d987b7114e236c47f891d10b6234c1f685130ca61c1c26c863f0a221df433d86d70cb119ee473867a8ca7193454185cd0e1a1874329878112b125e629d898e92b3265c4ac8978932f24e412f892e92b3265c4ac825f12a9256612f8958932f25d44cd86e3138d25664ab895909b62a124bcc99712f224f44988a871271265e4b68985150e25fa4bcca89132e25e42618a8b86121bf2544ca89150a1c6426d876f12e20ea44ac4a89931225bc543c3090d721bda542c5410a0e141407c842712b92a0e28a85cf0e1a1956329877a8a2701ac036803114fa0d3c0198655087a144c386429d88f205b414e4a8190fa1fe4035800102e20a5c23d4a7f867220ec3db8803105e066c15e84950aaa1a0c23d4a7d8006000408d8a7b84e61fa447b881c94f3292c4614a778c621c8a53ac1df030929ce1a98a71828e210c48f87ec94df01c423d87d314db243443e4a6b86d20db40f0813694d30fc44f6835294cf169c2834a658b661dba531c5a50a0d298612f897e94bf27e41fb4a5d8bf2296e43088c99196232252cc5f91222295e48988c494ab216c1fb4a5389b614aa528c32901da0d2a527c77b146328c448e48df9212237a426c7c1109929362c081fd0bf1292e48f891c94930d2c523c0ed1369291646f89091245290e3a587229483189c3374a3f86520c9c0064a3d83b602dc09a4a3b89b614a251cc923108f24244234a378a2e28d649188ab921222aa519c1dd0ad928c648f885890831f044204a2f89b61492516c6ed0c2928ae41c8a2992261fba513c70d0ebe23fc512c91f121d288e501883e9443039c26f8506943f16343af4a13844a01e24e3c309138e285c5098404938f0f3c4e34a1d8f86133450dc8ff0e192866267858d09e1285e184821108092856038803b0fa2242c3e247db80e21ec43ed4a13844601e2508c5870bf109161228284941f0ddc3ae82b307dd271e1e9830900f201144e34a0d881213ca505c30b008a0a32504c4cf0e19281e1898761067a28164e0891494071ef44514a0186260cf2156c2c5047e0ab24fdc20313f527fe4fc83f093fb244c42d49fb87e21d7c4fcc85b13ef244c48849f5899218524f9c4e50e4527c646789ef923e236a4f6c85913d7247c42149e9848618ca4f3c19b032a01540b5816913cb0014038879f121a1f4a3e7c19b032a01640b587cf13c700143d1c7a50f45278641e89df91fa23524eec3130675276e188833a93b30c4419e48638f82218a4ebc10b06a527561e783d90771274e489889c93a316642d48482939f01cc03a83e2939b001423d87a3120e21fa4e5c5a50ed527261d4876c938f0a3411e8284938b217418889c3867627063db883a937f132418586fc8f5f00143d887ae937b1ce43ae49bb922620e2419c2ff0ded0bc603882f10fa2242c41949b9865a0daa4dbc21f041e01e24dac24f1367097400649b184fe0a324d7c40f09dd26b638483509357039400649a98aea16fc2fc49a7884e14124d2c34b1347039407a824f0019) (ReplayFast.packedGroup 6 0x9ec03c4aa3944613ca550c2f905192a6e042808300262a6a54fca2306812a7616f807895372a1c4af4a998c4e192a400c91310012a5e4c38342952b15bc3b54a9385fe1b0437f4a918c1e18640ec822a951f1ca41f0836a8d53128c250876a853b0a74018893a853b0a7435480850106004c5434a8d8dbe1e42544c7450ed52a1e1a18a7f94fe20e2542c75107212a0621f872b0a5529fe3d98a5494fb1ccc530c6a30eb9295e26f8508941316344fec7390ebd26ae1ba8978930b1c0c3af46a98066260c007802f0022005400980830216059c4af8513147e1aa214ec031053a24ea4c0c36b12ff1c3c1c5497b91fa245a4bac9b5069225f24b9c40703ae0ffa14ec29d12ed25c613b832d06d90a76019829d130525be1e787290f21257619f895593c218f214ec02f053a020c00980150022003c4aa810b049a1d6440ec95d13151d6640e87591329256e1e3807892ab253c14e495391aa23f4450494f84ae257a418c27b10620f2c4a6c71506dd252e13b832d06cd251e46589188b230cdc2c8494385b223460eb807890630f2c1b34825842201e2404c2f704f60a323acc5810336200c3db883b113e0d0438584f48cf71f04404451191fa20c214ec10b010a020c019807b00260054008802f001e14444b68949053a25542c8ca3f12aa194c4c2867b0b220d3c351897b12ea03e430e815b1302084413e80788ca70ea44d245118216021c041803300260054017800f0a22251c3298947103a253441286350eb2253a412c825126d20be17b80788ca720744a683370eb2194a288c10b0106004c00a8011005e003c288829d12bd0ce648988d0853b0ce40428083006201ac009801100020d0c41b883b0f861edc4218803105e066c15e82b70aaa1254341847b053a22043d087a90fca1ff408d893302e124de146823d04d114460b3851092670c641a8434f8d4616341a782bc8a2328fc28886a9936a03940b080bf0a86133427986a9132924be3d988b5918a17f2415c6c10ed9208e26e8506900b11d4239849b086d1d66499858111691ab62c3819a86eb133c279434f833620c447e880486730dd4035806d006229f41a7826b02ce042c0428083006601ec0098015002200bc19c86ad132e20ac0098083010a01ac036803114fa0d3c4cb826b021600cc008802f10461d62496c5d911df1c9c2944823851a0bfc41186528d5b00bc0088015002601ec018803301060214085816704d601ac0368a7d069e0dd419c86ad125a27f4498486f8b1a1d82356c02f00220054009807b006200cc041810b02ce09ac035806d14fa003c042834f06ea0ce4356886f067e20ec41f87b70f7a200c45188ef12da27f44a448ef866e0a344778947049a0bcc0068079125e25644b7492f925e150c27b858112e524be0b1821312e616040cd48ef85fa0bdc49b8079129608442a0816290df00bc0088015002601ec01880330106042c0b3826b00d601b453e800f010a0d3c1ba83390d5a0cfc41f87bd1146256c007802f00f600cc085897f0026005443748db8fca22ee48687f88d5b1ab4415c8db12591ab64a986ac86730ce441583ed056e216c416c91310590ce619c82b711de20ea415c82b117523fe076897c91cf1c1c279482b9056239a47ac3a9069520ae47a828d061226d417c832901ca01e405f815b0426138c4b989710b0220aa477c909105d22d62fe8a57113919ee14689b505ee039403c821102b50dd6036837500d600c453e834f010a020c009867b125a22d4498899711b7095c49748b5806224b4135802f13f919ee036837500d600c453e834f021602140418033002600bc007867b116a265c35646538ca6252245ac26b005e0a34412c2ff0612251a356c7590ca6095c126895d12ad194e4a18653129519ee03683750cf601ac0188a7d069e09ac0b3810b010a020c0198013002a004401786ad067e254c14682ff1292208e4a189b501ca05842a1894d0b0222d23acc95504ae2522356c06d11b601ac0188a7d069e004c00a8003000220dc41e883f0f861eec3de88ff11aa228c31f86830536208c412879d0f4223bc3f2811d099e282427a87590b161ab246dc0030c3a187c13a829b11b6206249bc4e70c6a062c4a382690016041c0ad8227126d254e4d5825712a627f617e828c9357251c4a189b5065203940ad80bf044e13344a684f30d53160435449398d8e1db233dc03106ea19ec496825b127119ee1ba810b006600bc007867b12fd265e1f689898672261e4dd885a92ff256c4a7c94f04b609444ae894a92b315044ac494f929e2624126895d8a8200344acc0e702c119ee33d837500d601b40188a7d069e09ac04280830066004c19f8839107e1ecc3de885b11460fb44ac895b92fe096c4a44959821601ec0098015005e21be437825b128e0a3417b80790422058c2a1893789ee16044a6486f90de24ce2c084f691b7243441248b583361f8e1f689fd10011aa644f87b71006066a33dc3750cf6257412d89428cf7097c12b894e8a27257c288c65313150a760368003104a0a745404375821609ac035806d006229f41a780010a2604743f182af03160214041803300260044017800f000614441f583ed10b2216c3e187b311fe2004416883903360af419c856f0aaa1a643418a8108f61e8443d888110321e743d4827511de1ff40b8837306ea)) (q (ReplayFast.packedGroup 6 0x2fbe36d8bed8d661bea3f1c7270bb214dc3f1879297d71ccc3af4be98e061d6a5f3c70709d618f25f2c1250a512f8e14b837697c3133c2784bdf86d60da40938aa497bb09ec1b4483b8e6620ea5edc6fd0dfe129c345848297b300a40834bd78abe15742924bd5894212742374bd3809605925e8c3cd079601e23dbcb7f0f6e0cea5e7c3df07c201e25e6c12b02c51e5e02280a08f2b1e5c387879497832f0431f494786560e5c1c548a39146251c3b14bcb8ebe2f2638184ee978f133c28c46e984fa1ba43374bc590760cf25e1c6df0f1d2b661848404907720ec56c875e9783102423b4bbf821616f42944bbd8c4e18a43754bbb8d2a0aaa5dcc30b176f01241464bb586c20a325d9c4d50b7e14525d8c7330ef92ebe02e821703811e6e485879b000921ae483886a975b012c1464bab8e4a1b7c3364ba98e1e2e9e35f876a925f14ac29684e10bd124464978910974b0bf41ff4159812e00740ac804c974703742678ba1867a2e7e51184f0973b142c28684db0a952e6e39c8a298b0e1d7a442c88508f520e606b857f029628a441c4b9981ae2e5e3f9814a972305143f9cb910fe52e561888b9381ae0cf25c8c8cb107e0cf25c7c31316c92e363898504971716cc2834b898a66141a5c3c59d0ad92e162d3853d0a1923461b6836b05c623425c1c28906cd22762bf84cf0e7222745bb4b818e1e0da25bfc7050e121d845bec8d50c752dee025847296f3188c31289cc96ef15fc2784b7586320fb44f68b6496e71c0c2784b71822204344f24b47881e2d1a5b7c4f1113b228c46589190ebd20e641c889d16db0cfc5b5c70b09e12da63b08b67958613c25b2c11506a52d8e21d865c96c309dc53542f586020bd403c4b5f83ee17f25aec6cd0df525ee3ad88d592f623523fac9470fe51fc648487f08f831f043fa47d38fa601c2421ca2b02951f0e42187c310b20fc25adc49b0dfd2d6607e834a96af142c204845a96ab02c40c44b538e32186424d850494e707d40688a7296a30a4c4e64b4f893e12743b9487f90fe11ea5a6c1f507e12d2e514889c9693133c2774b478c3a18e25a2c12b0a552d0e2f881469683035c59fc203028d2c8e05b8b22967b037459b48e791ce18f259dc5bd0bed2ce62078374966f160459ac40f09ed2cce3a289a09663080c1f84b2f8c96102427b4b2d82620db2595c0d709e52ca6095836a964f0c2437f4b2584ee0da2440c8b70f5311ec3d488809647076c0c44b2191961fca3ddc7170c5227443b547b7907620f43db87bb122a23543b087010c752c7e191836c9427084c5094b1d82560db258dcab30eb92c66380875c962f2ad43b684a1156d2c1e2ce8b06962b035c1a148a7923e229a589c32b07860e2a588c0b10ac60612587c223060e1012586c1d91617026c03c4b09885a1412583c4dd0a152c161d4876e9607174c3074b018db62bfe35886f495fb1b64316866c95f7174c270852495f3049c03c4af783ce0fc2512ca25109d2bd626e8504923b247448f883695e70be403c4af18d5e2bbe314864a95db03dc2844aeb808610a42394ae98e2e1e42546c74515192b9e210850495cb0c344174ae3898e01e243dc09b05b601e23cec79d10f611ea570c35306a2045c1388adf84de279256ec7330eb92b6e1898341140a1d7256cc90912292b5e0ee8182956b1dcc3b786b10d7e2ad211ac43f15021c74339422f845e01cc11a4ad583be159c2f44ad3899e145a568c45b010e115a567c0d7067a1c2c2794acd8e7e0dda565c7050ef92b264f0833a958f1b8c17c86fc958b0b9416d828c94bf1ce452f875e9587245444fc909113d2b06382875e957f05d41eb838a957b0b8c1464abb884e192a555c4d10aee13d2553c72f06d52a7621f852e806305e44be40018062000449d4a9b90fa11ea403c31906f11ef63de880693570c8c1a547b38f662274279496d8e520daa4adc3db07ba01e24a4c313153d22d62ec87270f251f8e38c85288f6303cc3acc5b309b6141a329c7eb08f61ec44424591878a256a289c5c30ef90d3e0e982f387160e3c041c1d71539004e1798078800300040858087010a020c019807b00260054008802f001e1d6445a810b12821f8c1a7896d04ae16444a4434f92820cdc2898977147e095c3298951133e0d3c4d2c25f13311f8e3f1894092eb0e8c3b7493187b20daa3acc0330eb2260a40ec27b07aa0d9a3acc10b010600cc03d8013002a0044017800f15362a9c085895f0eb2139c2a0816312ee2074108807905ee2ab23acc10b13161d644bb47e38fc6064a495c54101e6057214ec71d0a0d000601889a5001e020c085816715560a744958a3f010a25d449a8001113a1ecc42d89ab074e0fcc49849ab947e26d4074c0e9069525d64ba8a48934b003c0178015002600cc041808702160a745558941116b03c40ad81610436260c4e38995147e26944d583b5113a267c3d9857f11692ae625d8618956f1d1c55ac74909051fe62d983af0edd1e8626185430c31000614e803100d6004c00a800106ea04743f287a10ff205bc2ac855509e92aae14e810b006600c40098015005e003c54d8aaa95671df4558ca4b121d2abe1e883d300f12ab611e828c95572a9c49d4aa987860daa553c983128225dc4af821902c6056c4e380e31356003445187bd107e0cfc188831312c625ac1e1894a954b) (ReplayFast.packedGroup 6 0x1b9c3c84cff8d9a196267ec9df122e1d7267dc5c30ef11e96068858d0f4a282267cc303074a101a67bc3a7069533d631c870709dd33ce1bc80ab19e30ddc1bc868302de1ffc4424cef89a215dc672875e99db224c4254ceb8262138c5404ce98f4a1d6a0f4c16903d20652673cbd1080127ee2bf89fa8ab705b42ad47a58f4a2452672c915113e13ba671c4d309e533862de8bb099bf071c0e785f899b7336c1f848f391e61b52310c31f0c42220a66ec32109a6220a66dc1c506f13366166887c99af187c31c4cd58d9e1962669c31902220d4a668c6db0e9a1e3a667c87f0c42278a478c72d0c5e0a0433748818cfe29ba355c6ab08f623c2368c6d10ef5164e4408592999b0f3c4b64ccb83960de2664c4e10e45331e01b814a953b1cac54e4cc582de0de2661c1ff0f71330618f8a1a997f17644fa8bcf0f2932f6247888499771a1c14d4cb980c612b265bc0c7139932d63948323079e0da2659c5bd0ef932c635c876a995f12fc30a4cad89861852655c8fd10fd32a60fe83f0994f123c2ca4ca5859a1dea651c5710bf1121e244848709ed2386442879d0f5e219c18f88e1083d22de434848f89e2123c27945958f5222dc2ca4ca18f3e206264fc1ed07e132760f681cf028d326e268855109e1326606b8a008ab713442b885c10ab5325e39f81cf0ef932560e4877c99272f141044c918e7e323e2e3877c991b1b343374c8b910e248a644c0d718f5321e1d68c7c820b00240824c8589a215c427844238846192a641c1670b7a15b2640c3b50edd31fe1598acc98fb101c20083cd05e92d560e08b55037931ee5008c79930e0fc263bc889107931d625b879d111531ce19c887298e3236431e4c6f86d20db40f08c6d815e04da49fc20303ea24fa635c8a70fd931a6068858109e1319e05d872298cb1cfc2894c638ef228d428a4c61881e18f262fc5710afa221262ec4b5096231425a1c115099e20dc41f88a71642280c5a14c5b8c3a19725a1cc33168613c262cc2430e45315e01281c098ab07740f2856c98a70eb43644c518b82171c53747df852618943ef4c4f8d7e120a626c4d309e1312e012800c98931a1c0388c4791f21b52074c32901d1311629484e10905310e343800510520a6a620c16f11b6047261fc71d0a491b263b787730e8e1d243648482987b16f43c94c3b852227925c3c053096a1f4256dc1db016e04ea54dc7190a0d2a16264861892ff132437f491f8fb62302489c2fd07f9243618888af067a242e4dd884492131d542b649078a4e14a43958442920b18a4391490386560f6454248978666225a480c047098e028247ec315062e278a47bc4a70946142a44cc75511320e2a01fc03f014123b630f8a1a91d71c544bf48e98b82170c44287a910221ebc470c6211435232e38c8508917f05940ad8535027522ce390850a915f0c441a9467586220d42338c6710e2219d244cc1810019225e198800c912b1ce456d48578e922e1a410c85710411ffe42b87fe8fd7215c3f547c990ae1f2223dc8bf08f501c645f8070800b22fc00247a791ee1e9a26cc90709b1206e483881a8fcf241c3f3480d921a2032434c90d15351e7e486879e90cb243443447e1921a1f823e6c90d0f991efe48587be8fef242c3fb423b90ca08ea0e8c86503a1006e432801a910f242444347b592121ed243ac90910e9220e48988828fb3244c3ec4851922621423eac8cb0fa91f4646587d09127232c4574879919621e2405c8fd10151f7647e87dc811b23f404647ab91fa1eaa444c8fd11c121de47e8876902f247c40b455b923e156a3efc91f0fbd1c36482870c910f240c386488392021c32344c8eb0d11205e4748688902b23b4344455b9166156a26cc89509b1204e44c84d89023225c26c480d9126136224cc8870931202e444849888f7220c23d423b902e08ea3efc81104751f7640a823a8fb3204c11d41d1901a07423eac80b03a102363ee808c8fa31f7c04640718fb201c23dfc7d100e11ee63ea807080371efc00d47b58f6a006a3d5c7b9003500163d580048f4f1e9c0024b538b462d4a11ac72b046926061958980928f0f0c4a346e98e4a1ba25c3c4dd170d2bae2a08aea903b0cac40e4bbb86320d4a122c2dd04892c461708bba834b06945884c39879e101261bcb730ebd30d6395843f0cd930ce26781150a2d2dee21f8b7a98631fa43ebc7d700e114b62c6852c94db173423d8a6d11711e7e3cf8004985f24745004c2d86f22156432885498570de441b884f923e213a4a1c09b128530a638b866e984f04c41b54c258bb2308e26185370c1d2fa62bf8be916ed286e48f8a1a80270c1400942a185420e22610c7530711307e09084e5017d307606f87a382de00143d187fa90fb11ec36a887d121a23ca60dc5290e3a19ba60cc04102c5305e022879702ca12a40118068982b1cbc099836a98271c6c3c94c118ac215743c94c0f894e12a41624c0d940a0d0a605c6e30df530260958526980f0cac1cf875305460e22602c6db0f21300e24e84a70df5091e1238722980301140ad4bff8b9617245374bfd84d60a325e2c0710fa2242c4074ae98e562902296c0dd1789149e29387130a591f5e47b87d6871b1b7c5748baa870f0e3438d838697f7170c5d84bf98d861bea5fbc6df0df92fd60f384028b77062c2dd4bf381ba2e825f8c0490141))) (q (q (ReplayFast.packedGroup 6 0x385a722c31301ae15fc7224e5d8da61dea72dc4a30dfd33ee0fe858119f5396607489b49caf0e6c1a548a381a2163445184f09cab03442c68b6e9ca71d2c192839d071539462b7876e9c9f2454469863e9c9b2c444814e4b894610da724c6cd0ce1388671089209bef280c48a8df69c8f0e5c6e983fc9c8b382c1a04d8b8b86362c6a38ad29c8724844fb875a9c83141c076800c9c7f245453e4e3d85be0aaa71dc8c3114e2b4a71cc3c307fd38de26780d10b1a38d63518b689c671ccc2e18e229c630f4437187909b0315fc6c04e2f991e1f4a275c75b122a234c31f84eb144d33ee67d85f89c5b1a6437f4e2b93a62f82714c58114f138761978bd11c3a01e2713c079155e10140ec87928feb1fd40a24e258d161baa711c58703ee2962710c9f714f9387e18c83589c3b04b41b54e1b8fae1ff4537816f0e820de270cc7290e5e26842e1898e9c2f076c09b4e1581a600d40a5429990fe0a643dc4a638a62298a709c5d50e9e1e4a708c28106d9383e52585c91761383601084369c1720fc4e08a03122a30da49ac0dd019e24d2704c1fd1c0f1ccc2c38a5894531ccc5144d598b863562596c32f16593816130894d84a200321b3c94d06cd318e381877891bf10ec2e188df0e021c1c6314e0389b614c42d28d129c031ad436284829bff074c5854dfd8d7e37ee35884829bf31d542414cc98e9e1c9c66444e589ca02c42b649938a7a264a6fbcb730eb537d639a869b0eb937ce27987070c7137c62ba85c10bf1333e30f8cce86df0c1c17b8bd100f2049c1b74def824625626f6c12b0e5e369629a8a5296fb2df453e4d8d8af63692064c3430676032406c8705062a2b044f1875d0af6163c6c64deb8d460cec382875c85071cb4141479b8f36219c20e4de9824e058a6f3c16503aa05826f2c27f051a05940b081d515e5378e2ec87270a49378616682cb0cb5377e13f872d06d1377620784f2951b1c945464ddb809611d26ecc5b50d7e1dc26e9c21d1ba5375e36c862d1869375636c862d0cdd374e106807895c72fdc6e68ae29ba30f3c394840107fe304c43d4dcf8bb21e3a6e6c6df0e4a1e3c0f287909b9705dc2b64dc9895e1bf2488c04908e105064888762827f04fc0a08c790679371e174828c9b8b1cd434f875c87ef080c1fb4dc3803e01324b4c57f173d25164a286a312d126164fb89d30afe26145bb4dc186221ccc08a8b65121a211442380cf13ee248c56e875f17621dec2a884950cfe164a6dfcbb11b7b28c45984dbb8b962ec26dcc8a70a35366619e8d990ebd099618186bd0c961bfc132849b0865345608a843b1b721464385870706ab0d5468a865c9b7322c4456884d11120d54384865c9b6f0d546dac70b0a3129e63be8a790bf136ce3bd8a3906ad36c608a843b178d36be07e8a669b5b031c06a879e9b5703cc2864c738c7231cc22b4d9f8e6e2ecc6cf875e9b531c4c2844da78ae6369639b875e9b471d7c3ae84950ae621fa6d0c1e30275367e4fb88a88b7f17142df8a6e9b3b22244504cff8b7a33fa6cdc0cf03ea210e42183429b3303042b785069b2f0d0c19d8d9581a623f26c9c5a70c25304e0ea81d9182535f610e820d17a235f26c8c7010eb52e7e06b8b9f1b1f246c48a8841113e2db25cfc0d715821d7c5c98703173d363634d887e99ef0c8c67b4d8b899e035c5bb4a5994b21d7a508c1f71421362617383e49b0f216c4fb876299f733ec462465f948a197a6c2c0a50235360e294836d05c607941f24d8191aa1d8a6bfc9ff15b9304e609836a9a7734ec28d4d7d85ea0ffa6bdc0c10a1129c653888ae9af314ac29281e31aef02bc09a498993122cc26bac4a1086d355642588471126248c6aa492f8a4e14ac497872103ca305251bc36d021628dc3bf4d7382ca02bc09d45218a4219ca6b6c73b1ad935c626785149adf136c2824d6d8e7a29ba6b5c7070cb135a631687229acf03dc284802102c135962ce85069ac710a45764d61822a2d9438585169abf04546ac4d5d8e0e18fa6adc6ff0dea0b6c3754d59966221646abc8a71496355628b87030a25354e3548d51805a10ca6a7c7f3028d27b64f688ae99f7274c2784ce78b8617d246fc65911c6237c44989230a2a1c0c67d410994462cd2081c103000e0422417cd4f19ce2f44106882f07fd353e10e8d4d860e101a6a5c3a9135535263a3876c9a8f274c4544d45912620fa6a1c0d71219350631c895392a613ba5a5c1f509e22d2c0a34d3f943620da635c51718d6051a193c32716c134f60fb8146962f1ae43b68b170e2e192a69dc89311c533fe67f878e9a73189c3394d37821616f44834d358e42141a699cb33196134c62a085089a5f0e441c48397030934b644389149a5707c41f84d298622035c54f8b7696cf080c5cc4a0981a216345b38a089a4f0b8c1728790950f034c54342a186620a82692c33302f20e2a676cb6519da30ca691c0dd12192bce1858af29a4300d44f24acf9376274c5674d1f86460da2554c32b155134760ea81349a37130c23b4d198a7e1c8468bc5a701e6141a68ac8891091344e2828d118a0e343e01584349a1b168c25f86189a1702e409d48cb9196128454d428397a20da41b5828315f1342626a84d71399341e196832f0019341618d831d0f3d2fe63858514860b0c142608bf8980b1d4c1ec87291809340e38e85089a03) (ReplayFast.packedGroup 6 0x9ac21c8e489f6f33945f54fb59a0e309c0064fb39c26120a614c6df18513ec636f8670985330a46e74eb181d63ac2677c74519dd3ebe35d84829f5b09fc7d5ce651a0d3ea63a689048d571254355445f8a0e117c2854fa78c4e098468387229f4b278431f4fa38e9a1b6c3cc4fa1837606fc0ea809104653c2e26d85331e153e7e27187229f3b14c47cc8d6e9573168c29e8ab89f3712dc2fa4f99885a120a7cbc56f13f93e562d7859d1f271b6c241442f8b6210ba7c8c76f1e1216742414f8f8dbe373a498c32b12613e3605781009f171b7c37a4f89874625aa7c3c4290a193e163a8832b0e453e0e5e787930f2217946e8c6e300f133be6e8896e98fb33bc63e4f81966629927bfc6df0cdd3df61db89389ef71a0c355445588aa18ea7b5c4db1ed510be07d842f0a193de635085929bf3189c2168df90e453d8e13f853719d610fc57d86730c5a18bc2418f6300193dde5118eae9eeb0e8c7874f738a0a00ac2834f718b3a16bc2414d0f8a0a141c3548d0e9edf277c31c4f6d8132027c146483b90760cea7b5c533134d3da62cd8f6789c23b8a290c52106d93d963a386b69ec7109425d846e9ec31a64799896a9ebf10ac0064f5d884e14327adc98b128216cc4cf44898bf212242fd4f598fce047a7abc32b06d935562e18d549eab102c2774f5387321db27a0c3b51e812ca6397832b16513d4639f83789e9f033c4ec4f4d899e03742784f4b818a034c3d74f4993ee2faa7a3c1151a853d1621d8514847f08fc1c54eab86d23aac1b34f4384320ff2782cf0506853d0607889aa9e7f137c0064ac389de2b0c3ad4f3d8d9e1aaa79dc7190a5d3ce614581649e6f048c1b64f358e5e2ca2799c5ad07461dca61fc39d069519de61f86769e6314d45174cf781fa33da797c10b0a5d25ee4bd8b469e5b0bb45374f2b90d20bac17687d29e5307d45ba4f2790822772792c3ef13f22b72791c85110893c862da8f1f8b42120a78ece7b1d3a01e278dc3ef13f229f278cc98713b113b6276875e9e2f0a041b44f1592421dea6c7c0d70afe363c3ad4a2b9456051a5dfc9eb149622bc5df877c9e27035c49d4f11858a1a6431d4f0f8e962992308c5a70c213c361888b649e1710842d885049e131db4253876e9e0f26ec4fb8ac106793c1606c88fc9e07035c2784f01818e3132718c71b1c61127e37e849f0ded3bfe221852e9dfb3b842854e3f938238fa77dc6af0db61bea77cc57f09ed3bde17386fa9deb0c242014ef38d621dca778c6db0f293bbe03888f89ddb1d4c1e282a7071133d63518cf496db274c5b64eeb8d46281e39c8a069dd31d540be838a98431a446104dfb8eda37642d08dfa9dcf1ac43b64be589c62f92740c7d70fd2047a6cac9bb13ee0d0c19d8d951d01293e52783f0978b1aec3578482840f2f141034c8d84d632325d1c58117453b963a9869107213b8e0be89089dc31c743254d039a06192a76fcabb084e15046814edd96663b6e2ce876a969703445a54c138e52304a531c4db14c536062bf87330ebe243c52585129afb19e46c04cef875635f2193c00b064d2e1e0fd8b8686fb0c7c1be4c1387c2304a1c6c72507191d0e39b8cee8ab71d0c2ad47df863e1f7a0c0c75503012d1e33c8b469ccf1ca47334dcf8e4e373a5a2c72f1689108e35d8422869f01cc1a74d178a7e345a596c72f16593a263978e889db31ae454c4df98ea637e21bec73905260df276bc70f0e220b7c17386969dab150c68d4b2f8e1e1c4465886b90ade2cba769c3a9162d2d2e2c68b4a9b3b1874267843b081e19746ce84f291af10ec267861d0cf2103c31e88cf11ae229c43c8a030a32116c279810b005e03040b04ed19436233a767c8cf0c793b366f3813a9d970a8c1c74ec987363962763c4270a111fce3f98d3c8d6f1adc3b64d3d822a34f2762c5870ec51f0e3e186749d8728143b14ec180e6011409d81629d7f165c2d184829d7b104c31e4d178e26345a71ec98b09b6263a44cc61d0cf218ea11fc3c5071e08fc155418183020ccc00580070902226471e838e9ad7229c4f78d6b0a313aee07589409d73267475bc27f0e5a34e275ac9291d6721545664eb181f60032757c0d71bb93ab61e1832b06d13aae3978e169d533994753c24d00193a962138aee9d43202400f8ea09d4721044664ea180ea01344044e9f97a2305403c4e9d865609ec1ea83689d3718bc0064e99875e16d43b94e978e42149274ac3af105d2e961d68ba49d27034459b4e918c5e09e43374e8f85d6386a62dc67918b52d860058b60902f0a5c40b4e8d886a142a745c1dd07c932ce659852e9d13138c098852e98c319e430e8c609d0f12d410285fc9d0b12d42fd4e83873e05e40df4b638cf218745b14e819bea368a73fc40d0826273273ec5c30a261c0c28a4e7b86da07841b44dc3881e10ec33c861d18e52b166e18ac499eb103c67a47d98632187413782930cba1f6446e4e798a321c36449870c9cef133c2c680d116d139d644988d69ce710ec08a8d3b0cb133d63b08915113e234c67a4cfd8e7233f2738c59b0ad9016e02d81b69cdf137c4da41418b0e07f40a04bcb93a627dc5e54e6d8b6239ae2cf84829cd3142428384a10869399e13d83df06d136066c08b469ccb007c1464b61865a2d82592c32d1649398e26f80af0a15398621d84569cbf09fc1b64e17816e)) (q (ReplayFast.packedGroup 6 0x10ec2e181c30216146c455892318ca25ac10589411e1e2ec44cf420b8876170c28d88ab12463c520e1c98b0a6a263c2e18b1f133a271c4c1843b0386267c3998e0912822fec4948921124e21544fb889315ba2fac28d8bb30a2a12543858031199625aa018c0f318ae2074018820b07ae01e20e1c98b0a6a263c58f899d138e260c21d834d027a236c4a08039000625aa01cc1fd0b8610ec39f8c65062629e44948927124a16142ba886310aa224c464888907e60de428d851503f605a405587070f39000e0fe85c308760cac40e80391252249c4928863108221e444988c91112146c5d9851503f617e42fd84890e161c1c26b856f095e0fcc21d834d027a0ba43ce806f038601e402287c50d9a1b3c00147c588762ff4330479d82361f943f488690fae1b3c139c2cb0cc100e6195813d03fa170c21d877d15961dfc73e87010e761cf436686d3116222b44538863108221dc44488c307e607ec2fc85fb09120ba42b784af000711ec3ce881f0f8a00e400180c1068100e633c86f90d722662001c34d0cba09ac139836d00061c4c01c8b569e2b07f42e1843b0a3622c445388c31be207ec2fc848910821df4565877f0e761b4c53781d11b8f06441a048db8b860d3409e818b1eea25ac39f8c65062624a4493885511260de428d8bb30156072c0b788db023533ce36786528417315c4a58aa504163c5262bc045042e056a0a8cb1f02a226744cf87330afe36045f5898f12f2243c48a89190e5e04ac22189831496227c4648e87176232cc7aa90409897056c56ac20b1fc5112e1978ad482a3139c2258cf30216048c093815102aa25e42e1901b15a62504455892318ca25ac195874b0746240403c83d507120a94153800d1e42315a480c04b15e624045568c4a99e7112c02584e719e6257c4bc8e19203625046e3815b0182038c077800d203e25ac1898c65125221041a0501f929609dc40e83d71fbb2ee403c4dc78096085c1058aa506c6250c1464cf38896012c2738b1f133a25e42e184cf20362504679830f065e0cb41958d0712d6003c077873f18ca407c81e8929124215f42b8885511060de40558b7899e70db467982771fb92a9655283668897139c2a2812b0e5e2c7c2218dc708961c8429785bd12be33ec4a0444b89ce2c7c6e3844b0a8a04ac397844306da09dc4af894119f616f4744903f80520032659c4cd0e0632ca225cb1f1b8e139c2a2812b0e5e110c2258721065e0cb4195852f0b7a40f42c0894088972c7c6e384e70a8a04ac397844306da2b54135827712be26744c1800d128201040fe858101ba056c468807b19f616f429784cd09e2226c452889f13de292c33d88c7033617f424690410e021ddc81f844b0cc141063bd8e5d0d9e314281fc7010eee196a67dc58103fa29e43818cfa9b8f139c2a2812b1b8e038c0778d070e5e0db481dc2770019371e273854502561cbc221903b0e420cbc196832b0a5e16f4006896b00821cfc0ad8fdf0efa079c105892900f2218c13d8dc707e540f6006896b00821cfc0ad81e714f140ee095872f06da33cc56a82771e2b056c020800c92a7187420789530c79188e31186cf11063c5281cc58d203140de69f89dc8beb1ccc2e18beb14b2367c48c81f1040a232453784b10be93f863a58fe096db26ec5b64f0f87463c3c2a24baf975e01e281ac7e9023540ce387876ea0630f541b382dd071140be2d081ba9f030b9c3374f4d8b023d32742c3b71f0107ee0fd8e84a05b07ac0fc87b8a05717e4244857110d140a62e18d70a04f0c5c08d4f059e0a0cea6a8c4a11aa140962f4852e9c2307c42fc4d519aa23b6258fc72d1c2209fc58f9023824626d2810c0e501ea003280fc5c318ca28d45694e1192ee384429a85411fff110413f872d0ce61c7c1b68e7b02ae3f62708c9a1132a38444a08fff12f2170c80d4fff84fe1cb47ff85449c2309fc3968e111fff04ac7ff4e118a8a012c7ec8127041638440ad501d930e2772679c15519e528c66548a3118c9406e4af898b099e33ea018c32b024600c2708c72d01c603bc6838e110019406606e87330a5a1c2c5b750178e32138480acdfd0ee133ce10b88d095ab138c09880bf15aa3a22665cccb19e5404e12e8e68a0231d1c6b442818c5e0a02807c01f005a11c23acc0fd0eb1403607680ff0019402e0bc80bea01304ac29a8d670019401e1308d0699f7037467d5005875a24e2801c74d0e9e120a800c27f1fff3f04683836c95db10c45764ffd898e2fda7fdc127151d0dbe13f836e9ff3127c2414ff781ba25027fac27f06de0a327f9c041009639a27f8c04102c93c5e6838f1700193fbe13f8366904b088c4124093812606e2554c12b15513fb64a886c30d66120a7f5c74f0bbe1e3a04fc09f09953fa679089409fcf04940b04c73881e31ca7f2c15f02ca04a402280789fc7085c03c4fe187421db2002c00511f13f7e10b8fdd82b63f6e07780e30019393e2048e4f0eb93f6657989b09faf0db47eacfbf1a0d279614989e49fa709647534fd1885214226d5c5b31b5529de53b84829f9f1bd47e6c09f0ded3f2e3a78f9885030a043394c1580f22f3c60a4fc9979e2f7a7e3c07504613f164828f989f87011c10b81649f83010413f836706da3eb4014894302b53efe020802902c13ef63a387491f313eee2b785870a0e3ee607989409c93) (q (ReplayFast.packedGroup 6 0x6ec0318f1e9d370ccc0bc8ecb0905395e07883251cad3a5e2698ba09c13262c4af80dd1b8f3c641f84d8985da0fd26b3c805005a11ca133c25504ce003233bc10b0e560d5c1a9826b0e0a2b2c3bd85bd0d9a19da6abc0870bf9322e38a8e96987f06442774c2181ba27625e4c9ff17d52d5e5e4877a957f3e642854a378e961dba013c0270869268e1928c3e925f0ccc14e48c383ae0f9a230c17d205d0d9645087011edd0a76271900a841739a401685088007000c4d041518096010407c824f04be3cfc734400384160114001832302a20a7438989b501ca048c05f815f0696074c0cf8230853b082c02280030646054414e80e5024623440af429d936a000a105c151000600e64da80e502460582018caf30616049c4688de8800726544bb800302a2267c39980310e5a09fc1b28fd7131e049c6c08513131624844fb8beb145215bc4a080f30a1a0a74337867308821184146887b02c900c64cf899d007211144c785c3006238244a04031933e00c40858d81131603cc2e1873304161c4c7dd8beb14b2243c0f388a702ca146c025843b1305082e4cf8031021636044c580f30b86082c0b2804b130610ec28d8a3517f5082e4cf8031024e048c0858d811316170c10b80791d3a25ac63289271126146c21d820b130500c66c0898b0f8a2fec0188713124225ac7dd89f713f900e6399872f025624bc01c84431282012c0fe8a2902c6243c48d8a4b10c62ec43bd83f30b7a1b3417485290dfa1c8480447c581e605840af8c570082341c468400392ee1f140a8800306ca263c4a085c303fa268c4c785c30e5a09fc7eb8123021628dc46185f90ade2afc1b48f170e423dca55fc5f90ade1cb413f8fd7024e3f64022814f00f20a747c04a378b86355a3e2c15100061cb41b2827f0eae062c7eb898f0216048c09387c513163d6c0798abf1eea0a74390866f1b120da23e2c5c304fe1cb426785171156248c632896b06563c7451b8045042e1b340b2866f01de3a6a1b2c27f0e5a04ac59689711f7e003201ccb5701c6410a001c1510f8a1c4c397844506ca257c4ce898f128238644d18003130600e409181270417012c6104039809625646b38163001a252c0eb8e210461000e1a6813d0072082c001896a98432bcc5758bfc9203012c2fac42708e50d963e2872f0e26054455f8dc70bea257c4ce898f131618742678c8b00961c3c38a83a312020d941d1876f0eda308479045f58e5e26744c1898f1316386421d85f5081e133c22583a3113613bc2b790329b8f1f14397844502a2371c025901f133211cc1288f5e9b8f05443e28713157e1cbc4ce8999131e3f1c2fa4b8b84c210cc3254abf81e62e2a480c70f0e2a2afc0b190311fc51f164af8151208a012c3e28901207a11144c78941208e049c0fe85c3209225ac39f831318ca29e4494884110aa371c1bc50499d3a388403c5047809640fe4b8816112b233ee07b800c97fb2ab4006490192be1f140a8904516ae2504025812b12e22ff44c58cfb0b7a14a4271903e8f8b411402587c50c6a054480f9043120203cc2d98dab1b063f0c0b2850708521c845ef8943126d24064af804b203e26744c7898b0c3a133c4808c8b92d61cfc1898c8b18c924061958e9d0e960e8c55f8079042e2402822c151069a04f4221892f12be411c81e9045131d411e3e28151088624bc82381511b5610244ce8983131e187433c843b0b86112c7675047933a260c4c7901b91ae262a3e2c1512036411c3e284451332012c128847508e610ac0068d070246058c804c09d11a11f160a88b570f8a26625fec12b09b6256480447c5809604ac0b1904b0f8a4124130895917f9412e095900706d54126025812b02c60cac3a588d1013a098423b81070c8e02d4391504782a2110c497898f12be40f41a6813d208b41144ce898312d600e44a05045933a260c4a0820b0007042c001503d931e170c4d1501b82a2406c81e8998a08704ac5ab897101de003281ec04b203e381281bc2610019407e09180e302c1406e4cc8151088624bc80d80f30b6636ac2838a9b09ba1dac35a8f98a0373f1c4ce898f0beb260c4c585f512d53f1e3a583a30d721db27abc313206d3d5626e8d129a772d8c21d8d3a9e2b0fc442c885b149626ec565833a9e1f3c1c4904e21898e11d2497c12b125d360e07983b70b662a6c3b74ca38d9a1dfa244c489135229ba5abc72f025624bc58f816116ae110a625c72f0256136c6838d8306d52ff6195872f0256136c7ab800d0492290a5fcc23705352d5e0218d06963f1cbc095816102be025c46849a3a036250246fc5c11945236e4438852915b40741f8415182a2268243bc4d7014a14623e2c1d71f8e0f922facc650876249c449902882a305444ca457587e20fbc04482eb040d112e525857482a325dc0a8902302a22c7c22589c712f2170c43b8941149a230c5258c6512d61f142fa48779e8217d66c0899e8897267419184431306112c4c785450b8610ec07c834b04be26d44cc897d0cf2059c46f86cf0da621dc4a085f5133e0e744b58c650e7e24a4493885511262fe41bc45f58b0e17d243bc25f1332095c4a88f41133e20767108bfa88971cbc4b89021089626d23e2c39d0f3b268c4d5415182a225da2bac8a70a2a1c0c3be41c3808203bc6254151963e05444af899d1316271c29a8983131e) (ReplayFast.packedGroup 6 0x21624d4c0cb153e01ba4aac95513b5000e00189a092571a8c6bf4417882e036c27a491d9a0a2b8232ac733205215d618889eb1496286c32a867487eb27ac525864f0ce90bce1f88575038e325451c88ae8007000c4ca41519c7e0cea035c4dd1ac9000e001897680331ebc40940038032000c1fa806b02a20bcc4b1485f9cde141a179c99f1ebe263c52d894117f6395c1d88929124225ac4a8886310aa27dc18c83ef18fe2b720a8c0f90a6a136c284850702a2128407081af0b72157446140e194a226d2035c3f500060384035895e81c3257c00c84db0a1e000c1fa885f027a258c188899f0e663d7c4a080f3123a27ac0708f6f177e22bc4b5804b0e2a1c3c08585071256085c0d781a105e524763998311106e243c6cc485f92be14d4035c9630622267c035898e8f8703e43d8c9b509be1fa21fac7c3003203e44d183f510be1ec44a0898f146225aa42fc0f909b6141c2ce815110be230e6b689b490bf07642f447e984be404a0a8c0f902a205921fac3f5003214d44c787e912be28c478f8a5a8fd3250400c87c30f630ed43d847c387ea257a3d8c5b301e629943b987190e921d1c47b84828eff34446b743f587ea402418880190f62263c2e18f170232042c3f481fd19521f0c42c8861114e292c46485131cfa1dfc4d485fb0e763eea3f4c75709ce25047ad80f31b56360c54d876f074625ac39f8c651252218c42a83f106f2079c0b3815d037201040228fc68f631ec44a086c7938a32a21fac019201214d44c78541130602344a083f507462472046cf170232170c04643f58032139c29a898f0b861d5c4a08f5b01e624743a587711bfa348c78a40198032262a035cbfb1252210419d401980d6000c00c8976823b05840858e1e803304744cf89631ebe360400c411d823a258a052c5f11229006609e857f17d624644648235122a227c399890f14961dec48d886313d60fbc1fa82cd014a1f4c3858d0516ee006427745f191a6227c6ae84ee8ab704944da4489862214b20fdca5b12bd06de0788940823b0c444cf857f107502360fe8ca90f8621644308a4b1192144c3bf81fb0e760b4c244406b931625dc804806b027a296c1da839d076625044b5895103fa1cfc18c8a311952216442f89eb109e292c2ad8bbb06f22b34648816b05220a4c14b811d0fca1fa4434879f0fae015c259800105da0232035c95f00d6402409e88c31c1225041d189db12d6038441b406b80d6257a052c351014a0d4a035d00900d6230c4c740e18e7e0c444f5884f149622bc1bc8c910efa02ac2ab8c4080d74024704894101c2000c09e85f112a21b1c035856f0afa15c466f90330d8e2664188800313d6213c4578ce3036e2a8c6678a1d0e621dba551c0df08362a8c5ab41b7815606dc7a8896a99c713343818bbe943b0c4450e8bbe80d72544704894100d6337e41b9044989b27744b542358b8e3842035c9511c12250403588cd10824112035c9eb0cea22bc5258311133230c409e823500d530c606f841b16ae288c27b423586223a5a035ccdf04d6042c287806b19c609bc743899d046a260a2f8c50f13b620dc41f89c113d6292c501885d115e0fbc1f88d2b18620bb417580cb09a6313424785f098630fbc69582ed05d630c408e4e9781963a5a671c06b023a09b461843f5840a0fd404585fc96af037c19f40e1931603844bb4a5b849e40841a583291369038667180e10a8a25e44af85c30fc225046548a5b149903868048ce3027a14ec4c1895f0fc225042c08ca910b2216c43089eb1496274c4648a4d1d0e171c12f8999081e13bc385870306a203841a947e1876a3962052c0a509e21c0c070cecb0ef61fa416987d6814b029408e87e50fd21f843eb80e105a600645ab4ce399c6262a691c1e708c1338e691897680df032c671406b8f5e1e9c3cf87e9023a01bc0358cdf1c5e1cec62f4d23a016402419b80031a4615144bc8e09128206dc48ec96b13ba24746324e0983fa3822363c6c7076e1dcc79087471ef9348e29d850f2012402c001813d207a348c80f902f0ce9407e4c18999081e04f44ed883f1382280c42e8d2b07de0fc41658205203d348e69188af128221144dd904593ba25ac0dbc24d036e410e12c800ca07b1b1c818902f0cea276c41f89c1140621746548d2b07de0fc44a082cb040a0edc3dc87730fce15bc626811ca06322bc817c8451376276a805c98b201225444bb900b0a8a25e4461c8c3205320dc4ed48c38b8627ac4538a4b118619d4814877f0cae2672805c53b1306143c09e900b1332103c4ed8837107e27044f58a0310ba22bc33a8d2b07de0bb4165901f8fae1fa408e8ecb019613ca805c50f027a0944130800d0146276c41b89c113d6217445786751a560fbc08e82ed059630c2230c3a308c1402600189629adb0394271812502c2012c48345f18be235b43be4fe391fa0cea69bcd370ef93f1e25280669f770b4c32b8f818daa21f447d84b30fb53dbe4f58a4b06a634dc5d84f5f83fa161c5e44677950210fc33b409f813e1bda78fc39d12d53c662ce8f989837211449088af0cea1dec085826b0d9a306a78bcd55115d230e4f588a71496230a4d7c4cd135d3b2e26784d3023931360658c4c9c931cfc4998a390ef927ce19989f2918719d48148e490efd06de3a583a301c60ccc0bc8d25071e0a8c14f88c3036e))))) (q (q (q (ReplayFast.packedGroup 6 0x36c6399883b0ebe1c2448a88d30c7932ee08a87331e3629f43b882ed121e1ee44f5881b16ca0d5c18d827491571ccc6d888b1115222ac43189f712460fbc1f88add17d62ec43bd8e5d011219fc6d9482793c61e8c413837b05a232ea7e3c2d310f907260e48206998707b46614fbb86ee3ed611c82749f3705e40dd8e9b8b3616ac74d875309053dee39983771ef62b72646c1f5179127e64fc8a1e845708ac396827f17723232115cd49076a250406884c304be360c191813d0eea139c4da825d1efa2ee46468b2d0e1e11146388471005e0a2c37e86ff02e61b343b4807705ce2a94115810b195a05142de87ed14961e027bec27b050e05ca7b3c3491a9131c6354843682e71bf437f86b10dd5006e02a8035003631c2096c12d02e602fa7b2cd25136901fe03f82f09ea31cbc5928fb49e5b103c30e83390c793cae6fe84831e3f16a43b54f178a723ffa74bc27f0e5a00a4683836d1cf6053c7ec4e8b8a86012c3d6816102561112018c031126d352655a85a90b32120c6fe8d489c87086c0788164987f18e46f987090e0e30fc1bc4e3f8096130c76a825d1c9610dc23f8d5a9c3f29f4351891511a62d1a708c04502c9354e7eb816304f6284a53dc70f0eef354c6ec42638c3a10ec267834d13de292c50d826318b6397418a8a7a88971c044f78777089538264ce84470cf2266435c8dd904c210cc23f84bf1ab5376635c87bb0c9536e6397812b168a3f5c4b884e3001a09ec5098c189b0b0eec0e047b38b961724267886917fe1f945688d850f6621ca329c5890ca536ce2c48bfe84c7133c1a688a70896286c5e385cb204d094e13182530019367631789b29b330c8c4ce872d04fe408c1b64ce58b1a339450f4d8983f236226c1c7310e7e25ac1ce8ab50eda16646fe4d57864614e4397812b163e25c481047778eee196266ac999081e19e430e84cf087618f44a988cf0b1615e44f78cd510d135461d9825320420d2a01cc9830a86012c01c40318e5e00c266ec539181132de3ae891511a62d1c4cc4ca7899e3d12646c3691cf62bcc03c82e70df9317e2bb875e981f19e46ce4b5181620e4259fcbdf008a08940b2401d803a00ac68d49e585d635424d7c73310a227dc56682b30eb9247e0368994907307fc3e9482d93d6292c4998c8d0ef51fae42c89eb109e332c5dd47c9863225aa036c77507d6139c036477185960b346d946d18e661bf437f86cd0d32390c3bd45fb946a2b2a2b8c6bd0dfd121e27181310a5101b6001806d090d123640087ee890f24ec243899e814b103c052875a890f1ccc4fd4453981e12a460182e1055901b603689948577247c2e64235994e2dca036cd9900da08d441c429d8646097412789b51f6a04c42718b2d017e0b8c7454235876a25042c080d1040632a415d88611192080c11a829c8577217443087f11192355c0a542358b8e08d453c88c513a62dca14ec5fd11be216442d885d1496274c3f8814b053a13da036c06d1282160441c80d104060aec4948921124e1f044e988c902961f2427b42bb80da25042c0883901a2080c15d885b10ba21844e987f1119213dc0a588df046a17f4043829d890e0a7215dc06d10720ae65a68940856f095c4a8429d88a61b42040c6c91eca3c82036c8391b7a3664040856f04ae0a744a8825f133215c42be88390406062c00182b70efa144c3bd85bd0b8e263c598885910b62174430884f105a1fc446485fb00da0bb415d896b057219fc62f887f10fa1fac30e8cdd19e20c6418f811f13c6035459f42b9857a0ae4028807d052e0a4c65b814a856f15bc10184470a9a0a743be85130b7a263c80b8907056e122e42e8b3085771d2c6c19014856f042c2b787f1028e03047d080b713690a76398873f0ee225ac6fe81811369020641c8dbd107236644d78db90406237c11a85f90bfa170c598885b10ba20b44e987f1131e095c4a880810966123424584870182035406389a312d61cfc3bd82bd05760b344f2408184061b44043808b0102052c0a480c101aa031c085829d12d61cfc3bd82bd056e19fc5a8429d864a0a744da49af907236e441c82030316366446f82350bf217f474384b11662216442d885d109e274c4d7896b0e7e097c4cc8f01081e13bc2f8870b19e126be2e1898f0b7a1d2c1928d831bb2120c7049041133a097c3959011135e2662704c70309de329620789a4986b329417845fb930617ec3b785c3131e1c5c398877b20821b3461a899c8bf717ec3be84b70e7640ac44646d1896e223444588690f7e1cec3684db9919a36ae4318b309b3335b44af47c9802a1f226c1c5a11ecd20e6001893a8403035c2bf8b6d118a08046ab883891231f6c62888911f3535b65bb89768f9313dc2fe814b010e121c22984b700761f244484d6591761f4a3fac7f5145135466e28f2c995727dc6e28caa979316345e44d2389a6286a688d041159532ae4dd8f07067a15dc6554ce39962354476c4cdf85960bc263fc41509ed2dde4c58b770006265449d8969133d31062678a1a96ef000c49d899513162ddc2b78581132a080c644896b128225d63a58974977f1c2c18a83171d5e1e7c3e3803a96ef000c49d89951316035c5b6885b16612d5e18b8e9695c319fc43f4abf8e7a17043be4a659a563cac1f74a5186761a8c7614a398e321d543a98abe943b34ac08c85c51b72) (ReplayFast.packedGroup 6 0x346c20489db106e20f44f589df115e18fc08586990dea356c23f86dd086e284c00e815c84c71dd401c895f1276262c326861d07d6098c00144b987421dca225c3eb0006262c2a1826393063824410403180721dd41f5893b00060fd44cf89990c9a098c225804b09863a2c3d68a93003a111468380308897098c49d864d103e262a131c93b0c3a193401c898b12be1dd41f580030a8614e44c1898f1c12103c767843b0896098a1fac999131600e44af877507d624ec00187330972258c32a84cf131e14e442f804b1a36102448e83f52051247630e895490bf00e44af89990c3a260c33c8821881e255225cc64d13161dd41f5893b000612e4410804b0f5a1114397812b1aa5208649d864d1332207e3ba83eb0006260c2218db911ae263a25cc93b13321ccc01c895f13161dd41f580030bde150c29c8983131e19e42078cb704c610ec3a186a10d3621c422b8ad110d212e240cc73f1ead11864ee834312d6030406e894104363ccc2308dfc8ffb1c643a987550f6b3e64282465f8cbe1dea3d9c02703711b4603585a51bfa2a6c4e54039866e00e43ba83eb1276262c07c80030a7e1b444cf85a510bd1b4649d83370072262c12f877507d6000c29f80f91cde141c2b787331fe605943af81e70c16246c43183f305d21b4239ecdfd0ed51a1624a8cf080030c6456682930522216442e89eb17763d0440c881f0f3e01c406d8055083600043da41998e5e1112023c0bf0e26234201cc95f0072258c023899f0332247c6a4839d12d60c641d98951076a25046c185ef040e21646c483f107de07ac17587db00e2230447d881f082e24a442688551e81105e3bd877d0daa11e434386850b9a2b3426788da840f0c644f5884f149624cc566877b05a61a1c7a086d5104223ea0ccc91f1a920e744b58319076a25046c1893b0eea139c326825f1c7e26644c1861d1e5a19e4207885b108a24841f88bbb1cba325481687e71d96286c7674047833225ac01c896306321ccc4af891f0bde011c20b873b04be26643518f1b14fa35fc17682eb135e243c103885b109e336a20bc3190e662f2450f81eb03f2243c48d89eb109e292c4318933159a1dec1f782cb1891011e01c89631276257c48f804712821cec39e8416833300e44b1819912bd1e762cd848283330dcc49d87b30c9a1e74399891f0bde2f242c68a1f03d607e4487891b122a292c431867b113e1dec3be83ef059a1f5c03887d3117a1ff447c86d508f21a142e684cf144e0c74682817101b613d400b81988f6724ec4ce879d008f1ccc49d891f1792163450f81eb03f2243c48a89eb1496227c3bd877d1cba1b3c2de8047131e14e4461441799ca260a023c7d3099e247420b8bfe807324ec4af891f0646011c4b58ab31b32253c6a88d57133a1cfc49d834d123e1dd4273898f0072097c70487b30efa28d465347b39332103c21d84cf0e7e172c66a885910b6213c4538a4b13a60ce461f8bc71cba13bc24a869d0f6533561f78d8905d633543e94d99933a267c49d895f123e00e439d8ce59c3e269266ec6a10c71011e4af891f008e267c652c39d1a91011e49d895f008e2ace3268d98808f24ec4af80470f3b395c4a0404792761e741ea83d700f2247c5098047131e1ccc65240478e660c8c48f812b0a72058c58f804701e2110c4a08cdd143e16f4559479d8e66247c1918f35131e32944a0839b0f3932962678039194a3392272c9d912c50f9e19981791a4a0e3c16f82a3136e0f9c0de8f9b03ca018c27284829cbf072c0558e808e5b1cb472f424b849618ca7ddc537088524be098892e838f081c0e38c950e0a0d4a7a0c3190e7e3eec4994acb949627ac0e681cb15960d4a0fdc1fb1275253e4a08f4112bd1cee4a7895083930fc41f780890391006e066801a8c471cec31149538cf2254a7fac72d1fe93f063968fc09fd71cb48004f1d86563c727e4c7291f912aa63978aa898371cac60d4dc19e8e3702796c6791e5908d639982349efb09fc7be401b8826006a6cfc5731b3d148639785209e2f150c78b4fa78e5a3e9a7c1c7291f053d8e3968f629f370e7c7cd4081876e02024d4c31713510dbe396836e98531c9c6144b7b8a762dea74dc39f1d3504b6197812c9ac715046b14e21809238827c2c7450edd3d4e3948f849803088c60044878e5e121a721c7271fd524c6394893085031cb414044a58e963d4a013c4a5004d35464a88d5112bd3276396899c993704cc03c4baf83ea03440a3473d8a861cf23adcbeb0ade1ccc50f8941049a0e7c3ad8fdb07aa0f5c5d7475b86561ccc50f8beb128215bc10d839f180e3ba43ad8482963b327464d8a6e8e7b012c72142358e761cf438182348eb7018c7ed81c08aeb018400644e98b121a843ad445b8e5e2c7209fc31101ae1ccc5cf89d91a8620dc41f813f13d6292c2ba83f510f219d43bd84e90cae116a80ac5bd194d3f863608fe0944727645118b38a02700dc5cb50118d1a18ca7e3c7331b8a21a458a88371382292c42e8e5d10720fc2655ccab08222b3a65dcc0d14f91dc6399877110b2216c4f58a4b13ee2f2c1ab877b1bea16247e347718e660fbc1f887711b6522363518cbb03da35fa407c16f0fee203a41cc1ed107112e644684b8a017243c48d88a71496218c6538e5d0ef60fc436781ff17fd40264528fff90822c526d9c1ff05e1)) (q (ReplayFast.packedGroup 6 0xe40e3804b001a264c109819882a724ec00e877507d6000c06485a50a7e28840a9419995e62ab20a9c199129900e6064801d127600e43ba83eb0006169429f8a210da235240a980f301ee1d2c006824d0771071e07b8f86833310c417941538b4a343c4e5811b89ba37f2064c03912be1dd41f5893b000617bc4cf87330192258c18889db107620dc4e089bb13d6292c42e891502a619d43bd83f115ba07e40f58d8d0b1e0b4c44040c9819224ec025877507d6000c00e853f09861eb423b802d0236312c2228e971bc9046e49d877507d6000c00e853f05b624ec3ba83eb0236000a064c03912be00743ba83eb1276000c2f780c9128206644b189db1376054a0ccc0030b4e14fc079850d1a32086c68b87c5167e05940918361008201140068f1d04a209340138d848193267c399803912be03244b1831113b620ec41b89c10af6163c4f58a4b10ba245433a88af17621dec1f88add05a6073c33f8198819300740648635133e1ccc01c895f12761dd41f580030a7e0c544c784411d6e267418b875f0ade2884131842b12d627740e3883688570fac001853f07ae0f545098079008a10ac0b2426387d6000c29f8a2104c610ae07b894c862f243c48d8a4b10c6210472e83f11e0a40b216dc3d707aa2bcc5098079008a2ed40b142639a6a0b6a0e3c9fd0b1e36341898733109e292c1bc837717621dec72e81910d0e3dec5ff8a01130e3622064c99f0e6600e44af89990192258c18889db107620dc4e0857b0b1e27ac525885d122a19d44578bb10ef60fc46fa82d3039e06660fc8a6e819326644c1899f0072257c49d877507d6000c00e853f062a263c13187330cf210ec0cc857b0b1e071c6fa80c9106e2704525885d176239741f783f101122ffa18acded0e5e04ac221827f1fad0bce07b850c85b714fc59f87130a0d071e33c861d121e246c48a89ef1082234c32c8f0515c222620cccbeb1b6220ec487840d08262dfc47e869b1c1e21fa021cdf9088500c6016800c803b010c4cf801d131600e44af877507d624ec00186b90f76118441b883f1496280c01885430986192c37f86f508120b6c3668a130f42185c2b785ad0b7a250406e8c6309e900c6021899f003a1dd41f5893b00061ae46ec826114f610cc23f84bf0dfe1bd46ad8287006234e429c844082a7216c422892107de0fc433a80890596071a08dc32b05e5010e49d803912be1dd41f580031316007408d80430a8617bc0a9896300961eb4128800d02463fac0cc8d5285e7150c0258b291bbe2a0a021c04308563b5208dc9830e6600e44af898b0eea0fac49d80030bde0bcc0a9896302361c24296833b106e27044538a4b10ba098c3268e5d088636e44c781c9194d054e399831113b614b441b89c113d6292c42e86750efa1dec16981c882370bcc4c187330072257c4c5877507d624ec001896304c619342218db9131e133c21d8153103226a43a18fb712d6162418a88a71496329c5e3877b0b9633cc08d43158072257c4c5877507d624ec0018837121e0d0c19d875b01be23f418b895085e7260c399803912be00744c5877507d624ec00185ef20720c54131896313b6270412d885d05e6254218ac98b0072257c3ba83eb1276000c29c898f20721ccc2f783150e120cec41b89c1114e292c42e8ca71cba072218ac93b0072257c3ba83eb000617bc4c58539131e133c32a8963087640e4399881912d6054c4d48743062a229c5258bc7194e39743bd81c90b961b3c42d811b0ca62f2a18ac98b0072257c3a189a90eea0fac49d80030a72263c26788371136243c1a1833b09de1d6c06f83150b1225444f183179b8a21fa0a9c43b099e1ccc2088153114e286c5e38ca7062a0c5c2e587a72069054e41b890f09da0d0a00ec77507d624ec001801d133a054c2258543098600c437a86fd1bfa2bcc2cc82130f41112e49d803912be1dd41f580031316007413189631332260c2078153133a118441b883f13d6292c501867504d6207c225861b0e021c1c410872b1baa19bc36686e100621e0450984bf0b7a120c2cc861290431104338867309de00c4387856f0dda1daa225c81f0072257c49d877507d6000c4c5815308c220dc4f5801d04c6258c457810b0cea09ac41e89df107e280c52583111332260c207899d0c7e1a64410898f0e56375442f8a1b08961cc44a080dd152a13d242fc4cd0e06241c2de85d30bb61e042418af30d9a127a410c93b0072257c3ba83eb0006262c00e826312c626644c1840f099e288c2258ff6903f00e44af898b12761dd41f58003003a098c4b1815308c220dc4f5867504d620fc5018a4b1332260c207899d0a72263c22084cf144619c427780dd0d9a1b842b789411426112c30d87010ce61e0438785bd145a1daa225c03912be24ec3ba83eb0006262c0a98461107a277c4cc863f10323d82131c99d193a3a5c78b827f1bca098c7eb4153931600744cc803912be1dd41f5893b0006267c0a983f512c5054e4ce8e971e2e3794025815287eb1ccc18889db107620dc4e085770b1227ac525885d122a19d43bd83ef1bea0b2c43e4153933a327474b827f07ea37940a98fd687eb267474b8f171bca057c131c0410256048c2208281001900c636c86e11426274430c401d933200e44af877507d624ec001864d0c3a0fd44cf803112c6112c131804b0986) (ReplayFast.packedGroup 6 0x2c6a139c9410a6236ba0fcc04312c600744cf813f131e04546ac8dc104be257a021c13f104e267c455895f027e07e4287898304e6262c71e82bb1282112c021896a889700743428b31132a14c4128844a808704fc4c1899f03f2143c455895f04e6262c00e82bb128209846838e3d0e5e04f42178043132a080c5988dbf10b621742de85c113ee1fc456e8beb1b8a385424a856f10fe23f477189891f3203045ce42bb933e22ac4af801d027e07e439788211ebe25ac4ca832b008509ce00e857b173e15dc2c487eb10b624841f883ef176207b40ff82eb057507e64c78983027e110475b899d0876007431a899f0e662234455895f04c6207c47c86ab07e20fbc0f681ff12462484493892513ee224c4448add17d612540fc85930d0219fc13982f09247397417846ab8e66216442d8a4b13ee2ec43bd8add17d6172436786aa91f31ccc0fa80cf07e2216442d8a4b13ee3c1c3bd8add1b1a163c79e481f84c6194c40f886310820fc41f781ed03fe0bac6cb87b89157097c09f488d803a267c399825f12be2e7c2bb858920163f1c413c25b12a1207e458891b17d607e43d247eb81ae32aa3d2cadd17d6371424a85928aeb09341cf81c11f3615d2310c6a70d3e2212021c4db00863afc217c7531209010e29884db1ade010c40f42f38aee13445b7413f933e00744cc813f132a080c179896312561f1439d42f3827e26544cf8999003a1dd41f5842f12d60bcc397857b13161e947af895f128203f414e457b8e6627ec00e442f803a04fc4ca8203133e2664399898305e63d7c4a0842f13160c544af83f11b2a216a217c01d12d2253c4af42f3827e26544cf801d0573098c4c740eb943e09342d88063085e03aa09fc999133e00742f7813f12d60bcc4c587a512be18844b183190cbe2d944c78e3d0a6215ec15c465f8e6621144f5884710a227dc42c892306f237d456e8beb169a2ec42ab8f788c4300744cf8999027e25ac3d2895f0bde0bcc4c5877507d6197c31047a58e661e92310c99f027e25ac4cc8733003a18844af87a58d0a0c4c380877187e2327c1f781ff05e20b341648eb50ef518864c789990bde04fc4b582f31316267c399898307d60c8c12b8a4912a20efc3518a7d1e36169c07e890f122a39bc52588d30a1609745d886210ef5197e1918a490e5e136c298829d1b5e03fc0768ea7077d188620484350c7e22642e484850c3e3362179c99f0e66260c00e840f0f4a1d0c310896305e6197c0f681ff0ee23c941f786a10d3621645378a4b1cba081a3b8c733104e081c4878a7d09d237d417887a9059622f42e68e488cbf0c643998d7f07e21a843f542f3881e1d0c3d2811511560bcc4468c9f0ee118864c1840f133e1ccc00e862112be1a143808c89159e327c1f781ff124230d2310c6210646267c4c1801d0cbe327c1f883ef03fe209c4a6899c904f1ccc30e86791c3e0bc472e8a451bc1197e42d89f714fa0ada310c323133e260c00e840f0f4a25043a1813d131e133c7db856f05e6327c1f883ef03ce07fc1748621133a3274396827f1362385c6378e65009a023c0dc46218e6619e470f843b05e21b4c165865e85e7133c399885910b6213c52589d313ee18845d8877b06ea29f42e580c701aa209a15ccdaf10b20ae209fc5ef133e26644c1801d05e6258c47c895f1b820c444c7813f131638f429883f59ede40a209fc13f07e923e64b185ef133e266415b801d0e6629f44958f1b121e07b40ff82eb149601c43eb8bb10ef623e445e89d1111a1b5423c85cc93a329f44d7c91511a61fa6351889885e726644cf8983003a1fa44af89af0ca625044e8898b0a621c0417989508e0329f478d891b05d61c044318c9e93a300744cf86531282035c4e88cbb12a127462078b9f159e15bc42d8af707ad26be00e87e912be267c4c1898f088222044c586531282169c4d7899d13a2254413f83d70ce21b844db49d194fa3c6c48782eb0e02292c6dd49af803a263c440898b0ca625042d3861d0cf2054c4a883d703ce26ba1ebc24d073e0bfc5098a1f07ae0f5403c84c900ba00fc4e881bc943f0e7c1958c071dd2120a509c24d073e018c0de825913a305e400649af8e660fc478a8a4f10b6172436789bb0672365c44c86a110fd03ae00680eb1d05261e6cb8cc29103103c267900916551fa64cf89831102143c4a7898b1c7a14c452387e8929f0cac4a6899d1c3e0ada4a6c72d123b04c44da4881933e1ccc4c1844104ae25443518a7d121e245452588d30ef61b3444c899d04fe19c21f3ce9b07cd207e3fe881e90fb1aec325468590421a1242fc7551f310c561958314904307d40678c7a8d0b0c4c399885910b6213c52589bb13ee0de45d88a0115ba27f40e68557018a1a1240fc4db15f624147ce44ed822a27ac45384ec8f8b271459847a1819e24323adc1f5019e371a215c42b0a0d1c0653e82ed12361ee44208d968cab1b0c37f465383ea033c54b83f08af7292c4f5873f1a6e2eea296c0270a1913b66da8b6488c33dcc720444b8b4e299c215cf7301d6003218bc1151ab10c561cd8b5885e7136c2d38a671ee603ac75342db86462d62131c5c31b7d07e62a884d50a2907ae39988371376292c6708c1a839f12fc3618cb882a71a8c5be40c984d627ac33a403981ce33ea00ec93b0eea0fac001801d0a7e03242d28a2102a6))) (q (q (ReplayFast.packedGroup 6 0x25ac644868514020c4c0f681ff07de20dc178884f05922b3215dca1f07ae0f544db40c7931626644cf80c70a1e105c4b182b7003a1ccc4958a7d1e360bac0f681ff1072243c48d89150fb6292c431889f11f61dec15d84790aee134436a861d144e0c6c6828dad06f9105e00085370a1e262c2618999003a0c844ce861d191a2504764896b056e1ccc00e8a7d1e360bac48d886307e20aec41c857709a215ea1bec41b15550c8621f8ceb050211bc23a800d084a3832063c99f131e133c00e85ef0e6639544a08e5907360ec44b5895114fa3c6c175890f12362454176884f1496218c3e0889f17620fc464f85c910721f6c45d88c111f60df40b783211e02031c20b86230b122c721bec4cf06f60df414b8dad197915ee5b78a27063e36b2219cdbf166216f442c885b0a5227ac4fb810b15820d4a1fac1150b860fd21f2c50504e71084241408d889625aa021c4c31c422a42000c01d0002257c046896b0086081e4ca901d166101b64dd89dc8087010c0368d48811b00044af801d008602343298f7512810236036800112be010c3ba83eb1a9235b2036c01d0002257c4c1804307d6081c4b5873f062601b44ca82031662216442e884f14961fc41bc8acd19221df470a85c1011a1ecc15782930772062c3d1408d818a02ac0a3406d808609cc04685a500da14c42bd8cb084e700044af820712d61b244cc420780860074000895f01ff0e8c2fd408d803a00044af898300861dd41f5898b1ada035c046896b0e7e0c4c64c8837107e20f44e0884f1406277c42e837906ee03fc4a883b7128207d40b48b9707da00dc16482f081ff25ac2f7895f1316035c4c18757055e0a5c1dc818b01fe26646ec8409005a2cac27b843309a212142ca40ff81ae103c75784f70e0e134431f86a50b290236021800112be1dd41f58d6d1316260c00e874b07420e8c4a88941011a1ddc4cc408d83ea035c2078d9b06862b3c01a8037107e20f43f789211406277c75784f7177e239c381870709a2162c33c863f0d3a265c1758cd9163a1e02000c9a507ca25ac39f800101fe1f5c4b1806d09b602344ca8983003a09cc42c885d149621d43be85c1040d0f9600080ff064a2922000c25f00010a76740811f05221f941bb831f0f3d03fe046891f1315000602183b512820e744b5801d130602344ca820300da1dd41f58999000232a442c885d10c21fc443a88c91be203fc103896281ff1cbc14e80c101fe03b40a3800d021625c2103c73f14961dec3be89eb040e24cc5dd86791cba195c367826f021a19fa000c043076a25041d98951073a00044b5408d8086352412f8043076a25041d98951073a25ac036801d027a0fac5a68859149600042d284db0a62380c282849b09463434548860f013616f465186fa800300745a6885d0fe2216c4e988591496213c4cc81f50e7e01b428789831316103c0688baf029613cc01b870b09a60ddc1bc8f2d192e00041488e5e80db010c00e898f00da25ac22589951a9202344af8043003a0f943d9c951076e17ee329894087cb0234036804307d60abc1dc85ad07ca010c2fd8cb11f7a37622fdc08d12be01b44b583e5003a263c021898b099e326406b883f1bb2280c506408d84be0f92036c01d131e010c3ab874b0bf6265403682030b8602343b7856f1eb617e4466868190c632a2046c5fb132a0f944c1898f0882010c1ce83a312be250404689631d6e267421d8681195117ee021874b07ca376435c86a904c2272c2194455873a1f5a1f2c98f08aa26542e1801d04060f9478a895e88ab010c6a48043003a260c4c7899907ca257c22a896b0bf6262c2d2873f0f661b044e587470e92120c25f8a928f67260c4c7899912be25ac2fd898b062611041f589510772277441b89eb109e2d941bb837912c60a5c14981670f6a267464e827f050219c43398eb10dc21c7428589b70f651ed64ee883d13be187433c88991eae3af43528d088d930c4c39f801d1306010c4108941076e254445689dd03da07fc41b883d1382213c52589df10ba0ddc3bd83ef052e0a4415980711132311a2fdc4cf1eee326222ac99907ca257c4c780430bf6262c6a480430e9600744c183a3128207d40678d9b068620fc41e8b2113be051c08a89630656272c34c8dfd1132137464e8a430c36115431f45fb803a22044c143e5931e010c1f2899500da262c2fd839d076a25ac51889408bf7170c00e87d71abe258a1facd5516ca17ec6b043e58086260c00e898f0eea0fac364896b0e7e1ed42d28d4907ea0ed44a8894103ea0f944b18319022a2dd45b282eb05da211c425885316422b341bc8149028e0a4c0b480a71a410f962d283231ece39bc285825d086a1afc5d484bf1efa0da473d8af31dee0f923ebc32314911ed60218999130600744c7898b1a920ed44a080d1167222944318b4c8d93329402146ab81fa06ec0bc89b48d0321644538a4b1cf919fe62e8e7f08ad17360678a708b271a441c7457b8e321d1c3a487b4889736f463243f587661b220fcc0cf108504fe199800c808704fc41381f90a1e010c4b1801d133e04fc225898b1c7a22ac4af83f50a621f144ca43f586220fd224ac52f147a15b2139c01d16620fc44ca81f504e5112e00e899f04be257c1888b9f172615dc4e0885d05771ccc4fd83f107de07b40ff82eb0fae1f6c45e86210b9a) (ReplayFast.packedGroup 6 0x40d68995062e26244c78e3d01822e220d6c0ff12be02344b1801d035a1d6c4a040ff811a258c00e80eb09ce031c000839d12d61cfc18c80ff1ee216943b38769132a0c5c598898f1c7a216429989eb109e292c5dd8acd0ef61df4085828f0d9a16f4115869681ff02344b1801d01d6139c00080ff132a0c5c4c78e3d0a660d24283422b8e2214a207fc0eb011a258c063839d12d60c641da8941003a2d3442c89eb16ca263c1a48a62811b000406380eb045603fc04682bb8b3a3dc47008ea481ff000406380eb045603fc7b58f710ed23a9207fc31b12be007400080c701d608ac15d8995131e112c07f896a863703ac18d87d6811b007400080c701d608ac15d89951ed61dbc4c7874b01190c6e00080c701d608ac21386b915760d243148f711df90aee21385a50a7a0c6c4d384dd1c02192a115c2bb132a007410180c701d608ac4a0832112be22b47ba896a864308ac4a082bb132a031c0758001003a3dd44b5844b131e14cc3ac42bb818e03ac3ab84e704563d6c4a081ad1a910ae6384863e835b0004075853d018e1b440d68992846b0ed43eb422b845608d44af8653003908d64ca801d03ea062c07582350fae0c8c4ca80c701d6139c000801d073a0fc44b588590e7e112c525898f1c7a1cbc3be85bd090e14a4099818310ae0ae47b887670e4618c4006900d1fa10ae66b7846108422adc53b4235818e03ac0008533131e28c422a896a8457062c4cc80c701d600041f585a50a7a08ac3688d490182272c34c8dfd0d8213742828f730812341c1a4895f07720d0c41e89df0c7e186c30e8c9d148508ae29e85a50e322b9c55b40eb8002262c07580c70456250448f86b90f7616b42118ab7196108ae4c5891f131600740fa800101d6031c35c84c30dfe0ba4115895f14fe2c52115c25f01d7262c0638001003a03ac4b1891f098608ac4a085ad046a257c7a389db131e270429b885d0c32183c0f385d307da37f41664235876a3522115c00112c6247c063801d031607d4068822b12be0c444ed8997028620dc4f5835104d6130c09e83eb059a37f45dc8599152108ae00e81f50002247c26180c71b0635241ce83b312d6254418c8143057633b44c7822b059a0fb442c8a4b0f021b3437a422b9bfa1da458141438a6e29cc08a898e81d7262c0638001003a1dd41f580eb0456257c5bb80d70bde130c58a8837107e27045258a0310ba050c4a085ad0c32183c0f385bd07da0ba437e86cd046a1e020a1c01d131608ac4af83eb0eea031c5bb800109862c544e0885d107a277c41f8b2101ae03ac4cc81f507da0ae44c7872f064226741ea81430216130c1668dfd0d7e1ac42e98c4487ab187401782cd0d322f02115c98b123e08ac4c542bb898607d42de82bb0c1e216c3b4837d87da0b3617486fe8577274c40085ef01a216f4307856f0b5216645f081e9032a066c241816d00ae19f453642b9899e007458a883f14062cac20d8f030ade035c24789c110ba2c840638001088e07d46cd8baf0af20fb40878113199e20644b582b912a21b0425c42b9810a0bac50a422b8002130c063801d07d60c8c6a483b5128207d411540eb9316031c000801d0eea0fac075895f16ee035c2f78653162a250441b883f138216b45258a0310ba08d41f8877d03ce16f465640eb9332262c06382b912820ed407542b9818e000400e81f501a20fc442c885b10ba1fc40a3891f0216274c52580d10646111c29b8d831a92263c3bd839d099e2f841ba810f12d6123c2bc841b11c21b3c131c72d133903ae6a4891e818f000400e899f018e139c07589950572109c1318963062e2cc44c78e3d10b614cc7b589f70ade10cc3b187110d32192a131c99f0572007407589950406031c00082bb12be098c1f88f5f0d0a25044b5832b09ce263c71e872f1ed63c2c2178e6a8577097c15cc01d01d626544cf89990576257c3e2870112c6254415c82631b7e263c2de824d090e410a15cc01d133e031c0758995000214cc15c42bb933e00740758995040624ac15b41eb98ca25aa075c1eb12be000406382bb01d507ae00e899f0e6607ac487891b1496218c420877b07e20fbc166898685770c6c29e8abb05761abc75f431b8a7a1c743148ebf134d0aee4d384df04cd07ae063800101d6109c4cf853d17d62b742b786991dc2269a075c5ef018e139c4cf8001003a1dd41f5899903d6257c380895101d6258c188875b12820aec4b586850cbe0fc41f78c9f0cea07fc66f42bb8b4e14f4126839f1d622e1454d842907ce0032075c01d1332267c0f5895f0e02254400080c70a7a1ccc329894101d625ac34283130ee103ae2d380eb049a0f5475889b70ae907ae4cc82b7133e0004063853d003a29f44878a4b12562ec40f381f50b7a25042618610818f267c063898b04be257c413801d0e66035c1798b9f0b120c6c0e7c3f107de07b44f28fff1235031e4c5891f1332262c4cf873300020074063895f01ae32ec0e7898f0a6e0aec4b1890d13b2044441b89c103d6292c42e899d1cba0fbc6d983f08577073c4c7801d01ae32ec00087331ec62674646894106fa0fc41f782bb03da07fc4b58c2f12450df600e831b81ae2a5a15dc951003a1ccc1f883ef03ce07b40ff83d7124615bc78741cf803a035c65d89510bde133c6e09039173e258c4a0856f20122cac20481cf0576)) (q (ReplayFast.packedGroup 6 0x17dc25780a087cf15f40f68001039e2ccc3b78975076e0f9c3088655993220dc41f8a0301ae2c844e0885d109e0c4c4a88995131e080c5b38b41190a133c1f68085021e044c2478e8e8c2315f40f681cf12ea0f9c64c883f138221745908a8900022ccc3b782d90e52000459989951bfa3e0c1018b411c8613842ef83ed02161b7c376856d0a5e110c0cf81a708650f9e4b3820307cd15f64a081cf05b216b454486b10e5a1ca42418677179e175410f89f4889715f463f42d983da0cdc00081cf16662504396844b0b4218441d1876910c20fac39384830db633443c885e507c60b6437b461180022ccc3b3444b866e000459983eb10c205de393897515121cb435884831c8613842ef856d0dc61e4c0bb83e287cf32244b541ed83da257a179c4e10bbe12520f6c1ed12810b1e0eb83e283db073c000867e839f267c17981cf0c21065e39c8196839f0bcc1f381ed12be1b7c0e7872909ce04f44a08b9f0ade0b1c0f3821f19122f3c4b58751090d0b1e65f85490fc507b60f6895f039f035c0e7885b13763c1c64c856f12d61d441ec844a839f2e7c2b785770b120fc40f38cad0baa130c1f782e9039e25445f78655090507b640c895f03da1ca442c88a7058e267480a89829033257c273813d03da143c2a48b9f07e215bc0f387e38c26186454285d5097e07fe3948483179e1d3424341ed931e1ca42ec82c707e207b40ff42c790b626ec4a08c990fc625aa0ffc3f103fe079c1f785d908861ca45cf856f0aee16244fa8615039e12fc17882c7193614bc38c84e110310f9e17983e68fd737341f147e38ea215ea2c5c78d137d0f9e30883e712820fac4af89631072350c4c7810b0e4e176429b87e30a52308c38c85ab1042162a374c95f172a258a1f3c861128217641f386df1f1e390c38b874d09061ba44db87ea90c3263c41cc95f1e8e258a1f3c44307d6143c39385d90e12079c3f5882112be258c4b58d4307ce042c79d858a904317643a88f6910333e4c6e7470992be258c4c1899d01ae2e541888837172e27ac01b8035062d15ee3c787930dc6256c4db88188aaf0f641b442f39156155c179899e876318fc20d87a286f71aec37a42f392820e6c4b5873913f626541d889510646399c41084cf136a097c05189990d461ce43ae890f123624544278863113e0fc41f78c9f03fe0bac41c88bb05e60ddc1bd870902de15dc2bd482192821ca44c785d9111a30522abc99f000225044b1839b076225ac4a88739063227ec41084cf19da2d94422885113a60ddc1bc82970526155c0e68880904325ac39c89fb132a258c18c894107d6263c39385d907ce162c38c874f0e9a1e1424185ab0fd6218461189b70d76260c1718999185226742218f2d0a5e21144eb458b8bb220821f3c73913f626542c583e6903320642cd89f4915739644a04593897e1b0c2c9488d936e27d42ba859b09061d3440c48818b9e22e46d688b690eb32b42a4861290c31fac25f89430df520866e786db05ce0f8c4db81dd0fd6120c2708e70903f129c30a48198f1e1b6c24187eb8b5632ba3e2c99f130a26523ddc31317411ed60fa80d103291ece06887c1029603440fa87c10cf62ebc0ca819b00fa397a354c6a90d8a2a623bcc4cf01ae0c3c5d0856f189e1daa3bbc8b513291dc66a489948ecf37ec55a47598c661c8a396c6bf0b6a2a22380c0851429123610180d1175e123432946c9876624e2342c32312d919fe59983b51bf63e1233bce1309061afc2d48a888cbf134427846578646247455346538b020652327c0111429162e3a6874f131e25042c584828c473c1c42d444b8e521e4436d86e30f26177445a8e1309ce04f42418941090e26dc25f844a887b198432d844f087918464af8969132917ee241848514dd172608a8a2a8b2b035c6198d4513b1164e2ee87830027004c37d458b8bb215e625f85ab0f2a185437189b68aeb26dc2d589f48973176438787190fc63bfa243c7930f2217746e8447980be06e222ac6930c6510be3c987911c261774217444b80be18642a48af317e110ce1748bf085e71ce414b82931b5a0bca217c6e30db626dc03c84830b56017c5aa44298ace29d21ebc18b07ad105e2c483d487eb2c443c843e7916a263a0bac07902ea25021ebc35706423d944a043d58d4e1d8a1abc39b12810c863a889a085e70bcc2478a6e86371cdc62f42bb999e18f2147c31f05262b32115c2d30ef506b63a98592832f0c4c69f8a0081ff15bc7a440eb8e92166465840c79fc6037c1a1408d96ba1de200ec3231e6900060758001003a266406382bb0455007606380eb045603fc2d78ab71ee2007435b8950803b03ac000801d011a258c063822b0b4a26541fa898f0a66139c71e85b3127e1d5c7ad856f1952216442d89eb1496200419c81ad133a0c6c0cd81970182059c284840908520a3c067895e851f187451f89b5017e042c147863c8637000407584e7011a258c00e80c70b4a26541fa898f0a661d5c7ad8ca910b227ac52581ad133a014c02a8057062e1c14688431786a20d4c138826f16e108ae00080eb011a258c00e822b132a0fd44c78533018e03fc6b78421156e1dba147c35306ae1c14327422b81fe352406341ad931e38f433b40ff811a258c07584e7018e1d5c00e80ff12be06b43ad8f5a835b02344b180ff12be0c4400e80eb09ce) (q (ReplayFast.packedGroup 6 0x26542c083eb027a08bc06881f509ce1db40f484830a9e138415a810b06ba2ebc2468cc90fde2c840b4861b1002274c5b6819b16e613dc4af849307660ac215ac8ef0a5e153423186fe83d30ba403d858101a207d4242849d09520284017814b0fde2c8440089d316da194c0cd81e916e613dc4af816d02d6005c1d98b790563254417582b505621a2453742c985d20004040808502862ccc0088f83132a16041f5818b027a08bc06881f509ce177c2db849d0952300c050878d005e052c3f78b6d0cae257a156c7290ede2a2469986b11bfa13842ef856d0f260e0c56b800b065e18cc6644011810202140a1843d00022ccc0c584e707d607b400886df1b9a390c2db8af3180500464b18081010a26542c080d103ea267415683ed10b2216c42e89eb1002274c3f8819b0296004403e83170e1631a2156c081010a050c21e8727133a0b2466882ad090613840008b330f1e1b8c366879312c626542c080d103ea0fac17482cd12d60f8c0f0852f0a5210e422184630dfe1a6436086b912a2266417582ed0c3a0ef44228849100222244f3826f0cc10ef618c80d106a20c5c137841b13ce17c440142cd810202140a1843d0e4e0b2466882ad090613840008b330f1e1e4c1f5818b03da04f4117895b07ba0b3436087690dda060409a852f08860c7e219802500d10b360408085028610f4393800116660b243c9895b03ea1db41ce8709098e0b32156c99d12c60fac040818b010a050c0008b33087a07b44ca858101a207d478486bf093a0b341f6885910b621744f5880113761fc40cd86e90296004403e839d05590b2604080850b7a26542c081f514ba2d32156c96b03ff0c6418b41ed8e4e1dbc5448dfd1c8613842ef86e30ada1e4c1c18ad702fe0f8a0a1c99501a21f1442d8ca881d71ca45e78486810b050c3948081031600040428b3303da17545e180ea83db02040c5814300022ccc0f6898f05e203440fa8dfd1e5607fc3b586db099215bc37d82e904a70fb4715885a81d707b4222872909ce04f42cc80eb0baa384c54488750f1e2f3c37680970c1e1524238900f18e107b617882990e52176445a8cd107c23cac2cc82ac810b020406881f5133e16340f6898f099e2f845a5889b114a044c42788630f8219ec1f6814b0336021400882530e621d445b4896b056a125c3e78059063e1f2c1bb82c90f7d094e04081f5133e163406881ed131e2f84452886307da0ba426781430e52094c36f879107b22f3c4b584c90e721bec34c8b6884a702040fa899f0b1a03440f6898f17c2229433d819b0f82052c008886307da02143da84cf1696043c44d8143133a094c14c896b0e7205b45b482b5092e1f3c5bc8cc085331ca460283d91f65094e4ce81ed010207d44cf858d01a2263c5f088a50cf6066c3e0814b0022218c1f680850f6a133c5a5810f11361214129896b0e7205b45b48b79056a286c18f87ce84a707b4040899f131e133c5a5810b1262050a0f6c1ed02861ca42ec8cd10e9e120c16c81430ea225ac2878081133e16341a680d103ea094c5e7807b077a0fb442d829913a62daa1dec0810286094c3c2899d0e521764668874f090612fc398858d05d20b3460184ad184a260a129c75112d61d3c39887290bb23344287858d069a03440fa84b90f2a042c09986e316962ebc03c870b09a21fb43f7807b0532213c40089f707da0ddc0f4876105921a0c2fd41ed82863e0c26488b507b23e3c39485d919a2267c0408253090613841de870b1696042c0f6852e877b267c4b5873900f6143c2c6834d03ea0a641f682cd0d321d84487891b109e1ecc164837685331ce42c680d103ea216c14c880113ee0df60cd84970ec10ab62708f8f0bb230942b684431d12060a129c143116a0f644b58f8300f6143c040899f0b1a0d3406881f5090a094c385831f09e2229443187c10cf61ecc1f6814b03360bac00887ce84a712144cf8143116a0f644b58f83099201ec2878081069a07d412984a706fa0a6639c858d01a2216442d885d109e20043f8837703d22ebc4e984f11e0213447ac829884a7267c45a83d912d61ce47c184c91f1e26741ef87290bb23344287858d069a062c1f58c2513ea260c221894301223a2425682ad077e094c1de44ad8d321aec4bd8998855b03440fa84ad055a10244a884f7114a218c3d982eb07d910f60008b3301a2258c430898f022a29cc5d783190fde25ac4e9839d1ca22f82178c6bf1e3d07b67dd8528828717bc0408001027a258c0a18b330ee207b4430898f073a04544b5831914e507b639385d91f1e33447958599184a110c1794143933e02040fa814312d61ce40f642d9897e1b7c24f87950dea250c40f414392c602040a1898f099e04545a541438ea2163406881f50a1e22d46e78f8f07ba256c366899d15e601ec0a18b4b09e2044444d88a513d627bc43187c10cf60fb40a5819b05b20bc40088271062e26b421e8d0510d90b662c680d109e2226c4f5807b07ce2da43828055062d050e2ec8727099a1c2c16c8a730886042c0a188ee87cf1a644bf42d9899a1c2c297810b14e507b64fc83f0839f257c3f08940810302044a041b587c2179a040c1cf00022ccc0f680d705b215f41f3856f16da216c3f788c5036a02043b386551f1106d62b78729132a1d9c7908f83040606bc0da8cd102960fb42de802f05d2) (ReplayFast.packedGroup 6 0x16747b88dfd0db6334437b85e515e505de0fa801112c626543b881e902ee25ac1ce85cd12bd05de0fa831914d102ae08a85cc8087267c0bb899912a21a8c04889410156258c008898b07d604f44ca8043133a1b7c4df820305921104261853d158e2a4403c8ebf0e9a3732164c6df0e4a0e345d5867112b61c5c69387ea84071b7c39285d91c86334416c848280872654008898b07d604f432682031306130c29e8235088a010c3d6859705162f6a11ac7270bb230946688ebe8407193400889950d46111c22181bf087613b44678898837f262c4c78e3d0a62378a0bbc0911282258c12f895f02ee033c4ec89c110ba32a20bbc0cf13b220dc4f58311002226540f483528157161c3b18681123502460488011131605dc2d980ab0d322a22055c011131608d44af8371133202ac4ca82030b661d14394813d062a25ac4ee883d1382277c42e876b1bfa13740df8af3063e0f7c5e782c9069a0fb2164c7450ed637f426e899907662b8c02484c7133a111430e82c908e10ece2a58d0e869b1d142d9876b1bfa1d9c72185df0dbe1bb442b899d034e067c44c843313050c7e6fe87450f221e4c54686e30dda177c4ce844500f2187444c863f1306102448843158022262c2d983a31f0902ae008898b0e8a272c3a280eb1bfa1ac403a85d5015505de4a88091133e05dc4af831513321a8c18f87310ea20d344b5431f812225444cf817712be0c544cc831f040631e410189ff1bd50c7e4a8899f02ee257c351831f076625aa18fc99f12a21a8c008898b063e263c1ec832b132a1ca43c886cd0dbe1b8c14c899d136e2ae44c1836b0cf2226421d810b1ad6233a18fc3d90eed0c5604889510022262c18f83150e321d3c3a68f990a160944758431f8022262c4cf817712be15bc2d38995077625ac18f89fc862b02444a8899f02ee257c008898b062a080c1dd896b0e720ecc34c869f07c6263c21783f7150e216c4dd89f71fc6368a217c6a70d3e0c4c39c82ed05d616fc4ee8a59106e27042b9884f10ba336c53743e384c2341c39484db1ed63e9c3918905088618ac0068eb11d123bf42ef8f98877700444c5899f02ee257c13082030776263c1de869f0d4e0f5c1fb8a8710b626ec4fb8fe310fe1cdc6d143d78d4e1a7c10182ed05d616fc63c82030676365c382887f0ae629621dec203077a31e419d43bd84061c144ff875c8777136c7a9862b001a3ac449743b38e720d363ae831f9e4e246a18ac99512a2267c0bb83eb062a0eec39480eb085e087c4df878d13e90c564ca8729069905de008898b0e520c5419180fd12d639bc39c825f13321a8c18f87170e9e1d3424185b102ee18744ce8ddf04fe1e14337431f8022262c39487230c3605dc2b785a70ec226546d5891a82ef2664727850a812302444b1831f12be276c4af80111316062c3ab8f5b12c61d141f5883713d63dd40bb896b171e263a1b8c18b00221d5c7ad874519610c7e008818b0eae3d6c3a28c8081230244101895112c6267c18f895f138a0fc218fc0111316080c2f7813d063e25ac39c83f110b627dc12f8a6113310c7e07e83eb07360c944da825f02f225f44cc8fa10d460fc42b78d868123258c4ca899f12a202444b58319002207a41a98739108a27ac42889f710b2283a048c9630122079c008898b132a169c18f895f03d240c21a6c7510af60ad42c5895a863f0e6c35542cd8c3a0b26204863e856b1e4470984870db60c2c158cfaf12fd0a764f08898812302444b580111316258c4ca831903d2169c1f8822f10b2257c4f580fd16ca263c71e85310a0d094e2e489d88123258c008899503d2262c048895f045f27b41f841e99316042c08a898f1c7a14c449640918eea26542d3839b01fa0f5c4da895b02f202420dfc5e31b95050e394827b07be0dc2048c1bf012206ea08fc24d1a4a410a008c00100222682089c98f027a042c70b8c6d18d6079c0fa8479128102ae4db85750f3a27d2042c62307e102060688a1880b3131c37f401786461ca4608836b0f26078c32b85e6802300443948001010202140a18b33132a07d400b8a8d0dbe37341ef878f0b7a2bcc36f858109ce2b8c4c18ce313323a4c44f88c71b9217da00bc081010a26542c080d103ea005c4c78253002e11144c7808509ce04f42a3899d00221ca40408143132a1604068805901561a6435c8dfd133230445f08bcf114238844ef8b47130502ae4ce8017131e016426780110e520004040808502862ccc4ca858107d6062c09e822f01a21db40558cd10f261e3c1ec8bcf0d9a25ac3dd81e912be120c191855f0e460c9c12f86328157263c39484e70aba179c2db83e103c611fc342895f0ef20daa02cc081010a050c4ca858101a207d40008a891a661a64360899912a22f8417582ed114a22843e0867b13be2ebc0a5819b168e044c327401780220d340008081010a050c59989950b0203440fa850f1f0601ec15883ed10b2216c42e884f1002274c5b687f10ca6066c5b984f712be2ebc0b381cb0156124c00b811f0fca1f3402c829d12d60f6472942b1800202040c5808502862ccc00882ad1f06143c394834d132a16041f5813d045e07d4164878f05621b0435f86b90dda25444cc82eb0f662294749831f13050ac6008872900020204042814316661e4c1ec896b0f1e1b3466882e903160ab47c1807b133a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c4f58f0c87cf0c4c39f8a1a87c73eb46ef43df89c604942954149956a05243a38f7087af101c1ff82230b210ef639f8379159a05a40b58c3a8777088c20343b397f624844fb8a28873f135c26a8d091cfe33721cdcb6313e222620a6c14d015e34721c6c74d1a010dc608a87a0802f005c4d0434d8e7e1dea1a5c73914350c9e0678d3c863f147422043158b7a35c2178c1f71c0d0b7e3a9885e85b734b43b042d993a627dc61b42ad898e1bf214cc5c30a35092e3948556839b0de40e6877c814b1a8c05242358e520da45dc8bce84670e0416f82a8845f10d45c6420386ee0b443bd41ab8e4a3dfa0d3c47d09021b2a0cfc0070016048413480e502b503f638c8504812737146d140439d9a0582013c0fd0086009c737850a804f1ca419180fd0086009c12a86470062137c0d5402781fa0c8c1a587290086009c21082030062399c0cf8e6f025a141c03c85330a8211ac29e8467012609fc143822f0142069c4be823506c2092a049c36d051a385c049420388421ca419180fd00162c9411e82ad07c22f3c1b684db09f63f0c09b402781fa0c8c016834b0736010c013843508fa126c0cf82028357142c7d48fcb0e45010e73782db035616c42cf85a70e520c8c07e82d905e2002c096848312fa1d3411981310e4608bc3498799008613fc14c42f18e520c8c241874d0e4618c44d942d98b62167c39483231f52120a158c75f0ec61ce44a2429981fa142416d81ab0b62167c2d3872906460ab40168299001a120c4be874d02621c8c11786930f1d0ab68018c5880870c8c07e84df0a16010c098897d035626aa021c5b10b3e120c39484df06461d3439186930b4e0f84021429d83aa04da14cc12d001908ce3a68d68833f03f467b8729064626ac733819f035e2b544db8e6f04ba093c283850b001a25f409681310466152c04d809708420a341b0827f045e08d4125cfa3090508d63a7856c845f179c2b284810eb1081e46a864084071ca419181b916460dac1b68bcf050e0a2405041e99dde1b5a0dac2eb07dd0626394875107ea240a08fc6bb0dfd046e1998b5082270cbc613409193ee2e6a042cf731a0d005e00b80910e52021412b895f0022262c3a281b5074225ac3ba8e851282033c0fa86c105fe2a244e5856f1ee226545f78cd1095e16f42fb80eb9d462802042c99f0022005c048825712be047c0fa80cf023622b4042896b0b0e1d441ec899506561ca43c887930b7a1b6c12b895f0022262c75f80eb0bba0a641b5810b02261c2c6a7411b823626542c38084823f005c048825712be00444c5813d1282047c4b581e9040e0bfc0c4874f0e9a120c3618593097e1bec3c285788313169c17f818901d6087c26489f517de1e342ea830509050626394811f0f2606242ee8eb118da26e20c4c7290f221b8c3c980eb0b4e26dc70985dd00ba06e45918189017a0daa0f4c0170122095c4af811f12d6004408d8206823f0f643a8839f023d06d635b8f908123258c04881b503d2257a0f6c83713d62d920f4c311131e06fe786884513760cea0dac257002d02464b1801704ae257c18889c30122122c4ca40918022262c0f485310bb208bc3ad81e71b262502021c5e70f1d005e0218091037e07b4008898b07d6005c3a287290eea05244ea83b90f261e4454686db1ee22a246998dfd09ba159c7a9824b1205005e008898b027a0c8c3a28729064e403412e825f1cde1c8c10181b50a9608d42ce8016846b2a2422f82c9202106d63a28729064e4034737825f04ba080c283806b002f3dc400b81b519a1080e2d282f10da2142c29e843483db267c0df898f012225044a880111316010c1f5813d03da257c15689951282033c0fa801113160fac101853d13061104164899d05b203ac11a830b09ba0f9c158829c85b31c5c3a8874f0e9a25ac2418a01107a277c15a87e913310ad67cc887c846b03ac18584c907ce08d415a829d93320a741a142c984fe3ec215ac0eb0e520ac415a85d50ada0f640b3896b0e720c4c6158a00855b033c0fa8587077a3c1c1eb8a5484072504067898f027a080c266871909ba03ac18584c907ce08d430785bd0562266416482ad13050b261a1883d13be20dc45388430a2a11242278640856313241858efb05610ab67108ffd0889080e101874f0e9a3afc2418505097e2d4c2518a91158e183c586897e840703ac18584c9046a183c28282030baa10847c989be846b15bc75f8c051df625ac7758998840703ac26487290c1e14147b985d51a0e3f1421a84a312fd07b639487d7064e0efc3a883d912621e4470b8e4c837f024402181bf0022262c3a287290eea05240f689d5151a1e447ca82ac83db1d147c1830b02921dd4191894d055a3dc43b486db0ded06fe4cf894103ea00444c583eb023626542c381bf09b61ca43eb8323077e1d441ec8f53129a1e4412f8b2508a906fe4af80cf010905de24e8bda8237143c4c581bf046a080c221409f819e0c443f94043808602444a8894103ea258c008898b07d6027c4af8311019e07b44c781151a9d027e3a28011131605244a081770bde258c1f5813d073a07b412f896b131e027c223811a82933b9c7c8411b822a07d4794831905d60d4c4258b211a7a052406687010b8a05a43ea409f8e8a046c2d7859d1ee237f458086db013d046e3b5811b076507b63a2872703da) (ReplayFast.packedGroup 6 0x27044ef8915163218fa4a2c58710750c061ca830107fe08a42c8493f8ace17a245bc229042a22da496c4dd0b2e269a3f5c16b01860652074c3a701d115f6333857c8f33197c3f546b5884e1ad45838482883b195426d8798867b1074435887e808711e4510804283db0c4c0f6833c8ad715ac496897692733c4c4c5492f897e1862496cab70d721c5c1848b5b0c9524ae75c827f165a11022b5c001166504060c581008ad315a42b58722924f1c9c2ec85390a4924961d4892386120ffa48fc21500f1247626282290c2d1dfe26d877e9223132455749038b922aea3ccc43f0f312406309809d0c1d23fe39385d919a10f961f285ef0d621daa47ec5a90ee523e62d2860f09861ae43768d0f0e261e3a478c4c30dfd18ce31782790c6523be23a84730936120a463c5d90f1d22f62d2876e9177183c30c81d9045222de03c8ae50cda1bf2456c543044e1862217c739085d080e39f8202839b1cfc0e642b588fa0ad21f2c53d07c906261ec81888fe314ec3f847b384461eca1bdc4bd06f517be29e88ac838f15040e345458bde15122a6c5ef0a99151e2f78546845b17bc11642318bde08c22dcc5ef0b7116de2f785b68a9717bc2a544cb8bde132a2f4c5ef0bd1179e2f785e68bd717bc2f546178c2e265230ac6151329184e30989948c1f183c4ca46198c322652112c225132908a61148994841f083c4ca42138426265210ac2151329174e2e989948b37166c4ca45998b3226522cbc597132918263048994844f089c4ca45318a62265229cc539132914de29b89948a87150c4ca46058c0a2652305c60b1329181e30389948c1b18344ca44c989922652262c4c51329130e26189948c07180c4ca46018c0226522edc5db132917762ee89948baf175c4ca45d58baa26522ecc5d9132912fe25f89948b47168c4ca45ab8b5626522d4c5a9132912ee25d89948b4f169c4ca421b8436265210fc21f132916b62d689948bff17fc4ca453f8a7e26522d2c5a51329088611089948a7b14f44ca46b58d6a2aea45ac39907ad22b638c87470e920f92319c655087e18ca25cc541097117e657284048b7f0c245d6408b8bfa17e404585be911b002c004810085fb0bf41d283fe8f6b0e543da48818caa10fc6bc487d862620ea43ac0050dad21b6091893090c30b94142485f865e3cda0c9c04f0325216664e8eac86970c641a54843844638421ebc30907ad20e629a87c2905b0c8c4188c01104a2f445c1815a904318747688898903f0cac125481984fe0c245dc8bd107c50a9e15380788943128424e84768973109c25c825104c2111400684db01ce1422401c65f0c561e42400c5c90e451fce1088ae48fe310fc1ef47eb8c561e3a337c5330cdd122e3a5839909160f0c589840105ee37fa1f2cf7107c91f963a385cd0cce1a5a3f1c3090d62199c37b43bd851e0ef213ac933177609d40868ca087ef0fdc2218dec826b04d40f081d508051f862c8838a8fab2f44202448d879e12323e7c10b115d1f3657c81c280df01bc06f8cce8f9700a408047c588762f1c73a8b4685af100416b81d516151ed618083d704220bd23d9c3070f2d1eb626d86550e4508ae11586748f3b171c64a85f88f3314cc2924785873a28da3bcc72f168a04ac29c90248ee3131c48847678752101a049c73301251d6e37183d10f291d662c680dd0c9a0d0441f89c11bed1936382870b16d115d632685748927193424943e387c626720d5c1ab13390b26164899c8d531aa44ce472d95d22672395c82d13391c9657e899c82e719340b947099d222672380c64d20211bae6ce899c8dd3377c4ce46e599c626721b7c36f13391b86520899c8dbf3eb44ce46d99fb22672368cfef13391ade7c5899c85030a044ce46ab96f6267234fcfc113391a4e7fa899c8a4314844ce4689953a2672342cd3913391a0e54c899c8d03375c4ce467f9baa267233bced913390a0e141899c8ce723c44ce467197ee2672337ca81133909f613e899c8cd319a44ce427984f2267221fc43f133919b6370899c8cd71b944ce46678db22672331c663133918be317899c84ff09fc4ce46658cd6267232fc72513391956395899c848b193412242858c9a0a12327c6711339191e337899c8c6719cc4ce462d8cda2672315c6df1339189e333899c8c4719944ce46118c9a27a22fdc64d0c651736316899c8b93189c4ce44458c9a11122c9c64d0dd5110e326844286cb0d94277458b86222fca2bec6af0de915de2bb865e85e71c9c179433f81a60cfa2bdc70f10550c361eb830d080115e6022815c8aeb0b9c37544ad809604ac2568831104915963948745079e1e4a2abc4ff0a060592282ce0b13b113ee7618c2082ab20940aa88308973150448044ad8a762f32180c40708020c042c84455872e128c10e8dd30b221152251c401080e0c361868590892f0c4c0a84493898e01d437e8e2500b112361848c390e522c3c4128e311f91122e1cc8e38890f0e5c1e18f4288f3136c29a85068127365c049446b865223fa1e3c73f0ef908fe01987aa835b0c944d183c7034a06b411f445585f60ffa227c16906f111262c08b5e857f0afc16a82aa887b101c20083cd15c910ce34c84090c8110be1bc8a250eb910862bf8a5083f307dc0fc43f7809614d4397812b207d0c6e6e28417063621fa001c4e10a4a2bec2ef800287eb)) (q (ReplayFast.packedGroup 6 0x12c2a1898481e700b43b840db93c6036c4f340eb82da05a453740b58ee2131c57980f2803b263c095872f058214ec00e844304fe25c4596869f001900760e1898f058214d4141801d02aa1cbc095852f0b7a0fdc1978b2d016a09ec09680c101ca00044c589a11282257c498896b01d629321fbc98f02561cbc4b8800d131e04ac39781c30a5e010400e85bd131e0b0429a828302aa1cbc09589710002262c4d08931179e25ac7ef8941149a233412e898b12be03741b741c3931e0a0c0aa872f025625c439084cd09c6116c006827b04ba070c0008e3d12be26844a0893101ba16043dd896a86df210450042c1931e1cbc1fb812b12e200345f282c106de234404e801d1286055400089a10f1a1bf21fbc98f06de00a458f436f931e04ac7ea42c1803a263c09581631832012c0228d0708b609ec13f82c100f10a0e00e898f0e5e04ac29c82831a0e116c13d827f0532234403c8a67058307942218c088533011411281628507263c29c812b1f7d00764c7801d02561b441fb828306ce09ec79a872f022625c44af800d131601040e1894105322f640b0429981ba18741878a69050f103c33c895c8507263c79a8d0702af09844cc4155801e25da096cb1f0a7204ac271812d017e3a240ee8567127e24c40c340f38c921bfa05ac32f08b6138c13d812c807f0c2c11284c9004a00fa00fcc170c31003e007898302aa086400f80f31455007e0aa800f1306262c00f80b51fb5007e0aa82190506007c70289990c3a26d44af800f1306012c1608a31024e2b94243896b06260a1c7a18157075e0eac4cf89510afe1ce435184ea850f2f441b08bb882af0554007898300960b040938ae5090e08640b28a31095a3d0c1d7836e82ab007c4da895f1c0a2664141861d001e260c256898f009625040aa896b02ae262c26780dd140220dc41f83e7140626847a683cf050d055e007898309ce055c05a869282af003c4c1854114ba09ec2df4155803e003c4c18157006200340aa80290a8229746d48e9c82ab007c1e18941136a003c4c1804b17b20b0414c8154858320c4412815a8533003c4c184ad131e262c267801f136a257c08582990b863d346a385168533012c143c2270a8629820abc00f130602d611e85be803f003c4c184ad131e012c005882d1bde0cbc091895f1316333441889a1104a299c0ad8a630182038c058899f12823d344528841140225ac1e183991301003e14184470886003c1fb812b0e5e2aa44188a6d12e225ac412816302b614e40608029131640847ed8d07001a3d444af8941199a284c05a8e89079a0c4c2c089a100f61de42de83410e7e153c41b883f109e292c50183790f0213dc0b486cf0da6102c537400f850e048c0938ae5003e055c5fe800f02ab12344d0400f84b22544007801f05060a1c085898f024638144cc814f131614fc4da895f087605540938ae5053222c4454885506721fa44cf8e95116a10144a0896b17a20c4c03d83bc829f10ec5e38e7518c1007e00f82c11012209200fc2870246111c141801f008a053c5e88d07131e00345ef82510e262664734901a85830a1c0938ae5176a2982143c831104a29b40b185eb05820d9c1438a24858317ac418882514da056c0148d07199a2f441838831104a29b40ad8029142a1f543cb82c1036212a22f5c831104a29b40ad80291a0e33344d0898f088e1514280803901e6039c126825112e2252c4a889990e1e0f341e1881d0bd6060c4cf88570e7929b6144804517a20d9a534c979130512a603484a9146d299e025854302c52986530840494c736043494a619bd22b9252ec82510862be40af4a59924232ca44ec55d0bcd1a4e01c898a86df271c4b5898f113a267a141c36f0d26011436f8282932f14c426d8727132d2926112821300f1031e4fb80c706351dde39385390eee1e3c4808a490c25295615783b8949f1e3c3c98a49979e256c17382c6898b08942628616886710cc3b54a4785da0bac3dc4a458c2a184c2618548948714f4520c4c30c3128de23e84bf0c2a07942f64a35916e1852518c54317a528b64218590804706ec01181bc90c30c242df86f700962ab44304a2b809615040b24a25844e101242cc27f10b112ae05086ff095601a2396c229116e085426180790cda09f4327872d08810ca61948f9e943f225c3f047058afe035c6c78705153e2dca50cc62917151186003800b01da1184285853d086928564db89a694271cbc5e88bdd1d3d283e3518762941b130c23b49ff84fa2a8236cc32304fe39ec36c49fb84fe19fa277c9d3067213bc5f384f6905b0394091882c825b048c0718c57025a01e20aec1e302b927e62d2876a93eb11d424d847293e3048c70249ed95e61bea10fc21f00f127a6325849b0de9279635c856b073a1db24f0c5d50f31275e2cc89d18b52120a4e6c2150bb6185a4e5c30b0925270e1918ffa937f0c245ed49b980f60c5a1a7c613093a185a15fc32507fe1004572834f03a61d4c1c3824f057d26de5e88229087926ce42783bc936305ac0b689cc934f0ffc200821515c92696220862c933b0bfc37f49978bb214924cac5370c1d264e10a822900f11b2659986c89313174c30749878ad632c24c2c4c308e925fe264861692f727843f4496d8dfa1bfc34585928fab132430687d492cf0eac63e494f95e61bf24a6c9db107a) (ReplayFast.packedGroup 6 0x10141ff8221078102c60a18157004e007449d8323196a268412b825f136a093c4a889990c3a02c44c58cf70fae403426f894107260ea44b5899f0e7e1a8c0748761122a246446988c90c7e226420489830a1202d429e83691c322842074c7d70752267c67b894109be15bc2c385070a1611843ea8e5a8163050c4da8b2d131e097c4cc825712a232d44d0801d1276133c0a7870f01d2250406881e9135602c4589896b0e7e285470c81f71c5107a61c983a912d6267c2c6873f1c69053e0a189b5165a263c12f8999004e0c8c68f836d17a2042c0a78bb9130507160fb87f481cb039449d41c383b615b20abc309028505562eb8614828725dc00e8127802e24ea072c01712ed02ee6838029116502d61e68bd115ca2eda050c83f107a280c4ef8df2804f327413f801d1276009c12b82ff12be005c4bb885910323aa436f828d1cca0f8c4b58983009a2cb4495836d079e3db44c78c6f0882266405d89a10c9e1cfc36680910b86152c3c0820b1242262c49c89d31671024617f8a1505861bfa013c27f004e0c8c13189b5015e2cb40488977000226841648235088102464c7827f193a0c8c73d8af304be266437486d912a227ec5e883cf012e3db44d089ab0752267c37f881d0d96129c51b402792a209fc00e893b12be009c00b897710b22064184896b13061b7c1468e6507c60c4c017804d079e01ec4d080a109b62cb40488e05001a266412182810ce6148421c86cd016a0d04060820a816b1cfc41b883f109e292c43c8acd0f020a4414b8c5118ba103422c40a1993a2d842208eb904d102462988090802f000400b4091993a09fc1848a15165a1b7c73283e307f600341b68a1305023db42918616804f257c64e827f1276262c49c801112ee216440c830912d61b7c1468e6507c60c4c1b6802f009a0f3c085834100f6268441b883f0e7e213c5258b2106f20ddc0a281c505220a5c3ed88fb0daa1dea00ec01d003f09fc0a1401d8122003c4bb80e512d600044d0801d0a1e1114050801f016a260c025814304f6009c4af8313024601cc1f08fc90386341c3e689411746358c4c5412395e601e40798936804f02d44c1814304ee09ec04880e5003a143c22280a1001e25dc00089a11386009c579807904ba131c3b88e4b0dfd02d6048801f01ca00742878445014226644a8896b088e10ec05a826b04ee2d8c47188931766049c4af80271316151446b40278646003c4bb80011342270c3948039004e09743eb8e6f001a0efc091897d0e8a061c39184810c21049e5b188e31126237419c88e5108219e421d861d0626226475e83410d4a1a7443b88850f5e0a4c11d40b5888e024400f80e5003a143c22280a113322544007897700022684394885f016a0c8c1968d07008200c4014812706ce3f5c0ad8bcf0a8a085c45983b90ade05244cf87e911aa0ac2093c71b0a1e1ca4085812706ba053c4c588b3113a1e4a05ac00f12ee00044d0872910be007428784450122007c07280a1133225444b58fc906da0da403d810b136a053c4af898b016a1a64351899f151216cc4ea8148816b0c4c33c843b07362264467884f114e35ac28c851b05a61c0c2e28be303d100fe58381a6803f039400e850f088a02844cc800f12ee00044d08729025a260c05a803f1f920db418584c90216007c29f814f131500fe007897700022684394871b1a0e00fc5e783670f22049c6e84143801e25dc00089a114163f245e78d0706ce39940938af2816b09ac4cc801d001e25dc00089a116c6237419c81431f920c2c264801f0a7e02d20a1c26b003a2d8c46e83391a0e0d7c0208155016b31844c540a1853202d40ab9007053209ec5248251001e25dc00089a11f92050c022830b09920d8413086ff01423f7c35d8068816b003c4bb80011342401c7e4807301690a66007897700022684394885f1c09055e128896b001e25dc00089a10e52007428790071f92050c039804506160d8412f8fdf12be38140ab8545007225f40ad8187013a15a432286fe82af3f7c4a0816302c2027406086930dfe160434c86b9140e267a0a1c00f12ee00044d0872913e20daa072c00f12ee00044d0801d0a1e0cac498875104960f640a18fc9021609ac13f844501e6260c0ab800113421ca407241439a0e003c4bb8001134221b481d824a81230a64048904281cb30f469d409181ca0a64007897700022684394801d000e0cbc091886d10be050c7e48a8f12d609ac13f8ad5044a2504160898307ee00e44be818708fa096c4cc843516c62c1c46e8091133d0fde00e850f001e25dc00089a10e52217c13f80e5065e3f2411289831316151446b825b13310b060728123001e25dc00089a1065e050c56a89411f920894022886d12d600744ac898b04ae06ce4af8f4d01ba2522072c299001e25dc00089a1003a410c197812310da3f244b580451fbe056c4a080c101ca1a4c4af81b312923d3214cc00b1fa50a0e2ea85990c29011e03981d3008d06ce1418225042600040d98aa5179e2682141c283000206cc4d087291f922f3c38d8aa50bba1e4a141c28300022684394829904fe217c7e94299800226843948543130614fc4c5824d003a096c12c8999001a048c42f815b04d603046074283853206ce0918fd2803f089402280a102ca007c0d9861883871c843898bde82ab14fc07b8160825b))) (q (q (ReplayFast.packedGroup 6 0x10aa074c0471316109c0748bd10092131c3b884770a661112074c27704c20034023898b084e09ec7a884450ee201e470e871115760a2435c85f5133e14f40818404817726844c5895f04f609ac4cc80bb01d2267c1d783ad073225044a8896b019e1cfc5008837107e1f7c3de81331306054c249817300e2101403c84bd03ee07640e98ab710ae37f4241876b0cfa15bc0a2c19b032a015411d4133819e280441e89df106e213c189861d0cf2226400d895d0d3a12444d8837881d318744d0898b04f609ac0a289830886053c07481330099053e1358993080a0d8c1b08bd1078613244b5814f1282033c0e68091131d07365b1836f11c9053e1d585a712a2186435185310736263a0a2c15300e226840a781451281054e4e58bd0828b26844e58144829f0e5c1d5896b092e25420a2c0cf1c6628a44c7891b142621041878340820724ec6e980b103aa07644a08e33131e1cbc29985288177257c4cc898b029202ec4cf40e99306110c0678e330b0e07dc7038a29131e38f42de8e19121e246c48c852f13de1f04464810b18b6051422685fc8177268450a87330c3a0ffc71c882f06c60d845e8896b12820ecc4e583131452161c4c78443121e289c5258cb281631c8438984df09b60a741b540918a62294a023c047133e257c13d80911872304c6e980791282027471687588123011c4cf893b12be035c13d80910afe02c42028dd305b225044628449095e25b2058c9a10afe1ccc1b1836117a2272c2218d8116de0b6452c898e8123264c202824317a101360488950808f139c4af827b12763a5408180b112a2011c03883cf0099011e245896b1d2a2504189827b008e1ca461c85650e8a389c04e86ff1bfa177c05acba3131d011e06b848b12d602c44a88e951282139c13d89a1009a05cc202809d00f207540ec80b5133238141978046816b1604189861d14022e8c41b883f131e0f9c501872f099a2cd4297852908c6260a026c9a1091625ac74a894117a201ec4e58983009a26644c386b902e63f3c24e8bbd171502c61d68ba5190e33bc5e8809d1ef901c6074891f080900860138157028602c44af80211316007449c80bb016a24ec0a783c312d60c4c5e88071177226644c1861d050d053e4af83c312d60f3c5e8899f1c8a090a099c67902a502d64af893b06ce0da4085872f0e52263c4d084cf029e02d44b5873f0266267c6c58235075628244a04133875a10140f38132829f0da4397898f099e24ec1b3810b12be0734202814f03ce15bc0998f0307322294125c36f12d508ee02b89b0839b0da4397898f099e24ec39489a106ce042c4af899f1b161ccc0e6823587fa088472a8940839b0da439489a1133e1ccc1b3810b12be24ec397898f1b161c3c7558405133e24ec4c7829d0442002c4a083c11cee0e4434c8b110ded053e3978987029d04ce397898f142a386463540bb82ae3eaa048c3ab12810086058814302ae009c00e893b0042267c0488367039a08ec197832d046a04cc01880bb080a16cc11685a4846b0cbc11a836684770d9c509840503aa0a7403c8ea106ce02bc005800706d21c4411d826915761b1435a423b875a15ea0e6c93b0122257c5dc899f01d201cc03d836709ce24ec4c1807113320734756836912d61c841978d07026e0964014802d12a2082c05d851f1eb6159402689a0839b1c4c397854b18da04dc0e2c0071cd103a611484048123267c4af8bd1079e0f0c03d89a112d62ee474a8149130625041d68951009a2664038c6b91eda1bfa026c0cf0626187433c8341003626cc41b40218162257c0a18157004e0074026895100420f345e883cf07960f0c0748071045226dc7b686150c3214c42f684810b260b0c009407192a201c42c3809080e3254412c807b00e103a61e183cf12a22f4412c807b0ade01c42b783cf13421ccc1e1896b17a2168c2cb848313fa243c525877b0d9a13245f6407192d60c4c4d0873313fa243c4278a4b039a0ddc63282030ef61a1c4c78071165a20a45fc800c804301344a8802106d20964683409192ce2502010c04d12a20d9c49d87130e5e1ca44c789a107fe0eac4a08e33038a03a4048850900420a32048c6090809008627f8021047611a4048423b84b639a2074c36701d214f411a800704760a3211ac29d0809071644680af208503a67b98f8d0a0d02d619583951d5a3aac475404d92be24ec15780b5133203a41e1832b1d5a3aac38789471282033c1958eab0e1e0e441b3810b0496268449d8e65051a0944702802f015e08d402684271b52071429e4235962201d47b682ab1dca1be2074c0b5133203a44c7896b046a2f441e789a11772090c128854b17f60ecc70289211282137c4fb8f970855090e26486fd0dfe1a2c2ba423586ce25ac05a899912be24ec732828d1c0a341c1b48711046a08ee0268097080908d655d8423084e1a643578e63112a120c06781e98b3e2502074cb2d1c0902d64af84e71276187435180e9131e1cbc756896b06261ce405a88cf11b2234c4278a1b108224545008761018a154c4098f4b05260dda05ac635055e22644c18e65016a2c9413440e98c6a0abc28780e9029e0f3c40e89a081d30abc3ab81e9079e207c07441e98a1e18d41578757142a053c1e68bd107860fec26483c10b4e185437f81a70bd9053e1b38405053a001c005826881d3) (ReplayFast.packedGroup 6 0x3f844a845598f6a254217ec2fd12a106b615781ac8aab20cc4a84233855e08ca0cfc2af033d069e15781a68aa720ac4a845299e222542150c2a112a1060615781808a472e944a8426584ca2542290c91312a10bd617a89508a3b314c4a84517855e2c4228ac2af126d017602e895080d30abc03442a385462542286c2af0d9501860308950876f0edc4a84067855e019a155c2af05550b16162895080c7018c4a843bf855e0efa1e0c2af078113fe359895089d71b0c4a844e38d822542161c2c312a10e861d0895084b309644a8424d849a254217fc2ff12a10eae1d58950874b0e944a844d98e4e231a256c58d173d12ae4dc8590895314e430944978b1a252427b40cb81963072249c56b20090a7e14f8950892319543f8843f0c662bac00640af82c602bc0b242d5844e33e44a842a9949224ba12ac62916661b6c34b89e50d920954154823305aa1e543008efa884b1094638432d8b4a136c196448d8e1a1452245c5d30c25121e26188b688c71aec4f4445d8bb21e5222dc6bd12a1113638787150e221eb44c7443d8a7a1694746435d89860d72214c5d90eed0e562d78a8886070c0c1ca840288470fdc2ae8616883319dc4c38f190609102e1ea89dd10fa15cc1e143f7898622b21f2c73306322eec791837887c71d1c77343e18e661a8c3b043d5862225121e6c3950eaa08842cd817d037a008c02e8a1e8787270448a8837109e27ac188873313fa26f45dd858319950ef62e48bc515761a0c7cc83b98cfe199c32a83ad8882193a1cdcec71eba1374253848286df130c2a185d50dfa120c4a184a70c310db637e849f06cf132c7b6807501320d86556828486bf130c307435d9492185a1adc58307a90ce618c8acc865b130c4c483e4863b16946b787270bb228bc22e860e860b15ac37242f193d627bc4d6865c85bb10ec45389ef19fe329a16dc30312a10b665e7879285af16bc5d342d3872a2542164cb1105520b7432342c1875a2542099ccef061210f41ff83cb02662f4215fc9e302321ee2158c531145d0a7634e86a510d10a660f882050fa5009e0138962843f1cfc1bc828f1361083e107821e850f3f34265428186623ac445942698a1609a4286427f8042258a13bc73f0e5509a626d854a84c70f141c541ef84fa2eb20e8c1ef03a1096e18c873f06f2320c1e3425787260afa0efc56703be179a124c7371cfd090e383839e8477136c2988506846b14f449641d182222b2c2e381d0839f03e451541cd808a16420c4ca3d120d05ce135835082af0c7469141538ad62002098c2d707fd048e3ad89930c29044e2988d6e82070c8c39487230b4a27e4081900d0e02190c28541038646002c1248a6a81ff22944208b9481d316743a484dd1a1d02ee2ce8af4815b02b408a84d88163015402983190779021604283790aaa156416d408590a6213c443890f0aa61d82023c6cf052e3acc40a402182ae050c010827b008e02144c9825705120974202843d17a20e9c26484aa810b01c44d080470042050c013801d010a263c2e180b1133e1ccc058899f1276263c222826b04ae0a2412f895113321a8c1cd8983017633dc71189408177151c6b340b1888a263c135825f07522664144825d0fae26ac4c58547018220146078982810b01c44d08047066e008413d814302ae009c00e893b010a25ac39f80b1133e073c1d489b503ee1f5c4c585810262138c39789a114f216f42948e890a9a118c0b940b180e22684042896b0e7e011c1918143142601ec013802104d6095c12f89b512a226640518a7d0c3a1a8c487891514961f7c4698c9117621dec31f85c10da61b3c3dc8a6f0832278a042c04702860f0c32b4071808e050c1e78657016202142de80730286011c1918ccd0216055c010827b079e01c4013892504d6263c2f3825704be26640d38d3b00b2260a058c143008e008413d87291c3a26d2042c143008e009c1e78925133e055c010827b00e20c8c666872904d6007449d807318723bc43c98dd305fa1c64398874f1282097c4a884830b0e26643518761121e27bc042898f18da39dc5b1898b130623dc02c408582860f3c32b80478042050c0ab8027003a02ec1e78047131609dc13d8c391246374c0588c1300f2027404b80e9010a01641618269005a048c07f84770a3a1112042c95f008e262c1e7892304f630e46e980b1182601e404e80e91332187449d8941019e01c4394827704d6260c33c80851ea2044c07f85df0852040c4b786cd0cb6239442082590312053e500896a82071d143a687510f06120c18283c081ff09ec61c8dd3079e248c39485650f261d4412c83c0810b260c1e787290a9603fc36d80850f261c6c3a78ccd090631b44654085931e16f444e8d3b0216021466640ff879e25bc3ca874f0bcd03a62b886ff0d7219147a983c081770074013815702860084023898b12be09dc13d893b134202ec07480ff00e2053c0a981cd0206137c81b41cd84c23d420a9c98702e616bc265414f80e22684130800d1ea2137c0818405026702740b94103933e24ec4c7854b1c662504723842b12d615bc43e40ff934224ec02380bb01d2110c4c58277079a0d8c1ad836117a2090c130800d09be040c4cf80ff0a9614bc2de893f05e23aec05f40ff94a603fc4c741038ad6261c4828f7081ff26842e1899f1c662ec44a0892101fe)) (q (ReplayFast.packedGroup 6 0x14fc07440bb85520a0c06a8749117a0e643fc894113f21a642cc8b05130e24ec4cc895f12d6263c0678a01107a277c16c89830a7a290c05d82cd090d0b660678a01107a277c44c8371004d0aa606a8599130e11f4298832d0efd0a0e04d832a83ab1d243b540d58136268406a86d0829b07540a6823b0271068e29f82a881ab03546fe8309041e1bfc4c184bf09062adc3f189f90cf209544cc40d581aa0a0c0d18940858f089c20342838b5a0ebc77942558d6211fc50c41a381aa068c4b586b10949083e18488f08347035435887471392257c18989f9131603743b5856f034626643408983098626fa0d1c31301ba0d0441f8a0309ee102457840d59bfa120c2d488fd1d32261c1cc83a9128226644b5895f0626035411383f7125e260c29f898b01ba1a0206ac5a9130e266447e83a912be0e644b583130a3a3a644a084850136268449d80cf068220dc41f883d109e280c4ef81230346262c06a821e834723f41cc896b1d3225041d485a90a3a12144fc85ef1306257c49d80cf0626068c0f990128347261c4cc895f0626033c1a0883d13be048c41b884f0136268439f80ea8247187c34e863a81d70ddc1bc829101d5040e1d7869e8137040c04d85d51bf9026e0d1809b0246244416341a3820616646fe410384aa083c04d81a3044e095414189d10136040c0d181230bba2b9403c86fb0f1a2c3a0d1c09b0e8a27e416c810313260bcc09181a30bba0bde57288f085e70b6404d810313260a0c12a89d085b30954107c4bf1512166424141a3824618642ec854882070bec605409b8136040c2d48a8882070954241809b0b322a2204dc09b0e8a37f42ea859911f20d7c307861312020b1c4c58983095e0b64527409b84aa026c2ea8c4f013617fc544409b8e8a026c25784c90986181c0d181030a7e260c163898b05b2083c3c742d98e8a32c43cc878915120bdc34c843b1332187433c8c72858f1e54107c6ed1511068e39482d882071d143cc809b0986110c30384bf04aa120c179809b097e095424187450c0e32c4264860d148a22f44fc841310ae137437686f30f2a256c0ee807905c6040c52a81a31cca10f2081c8bd19020b1a04dc2550e8a040c3c987950e261b8c04d8079041e18240e98ba90ada120a107c255061d026e12a820f0e8a040c3c987950dc61ca43cc809b012e0d82163c39d08c2060a081c977058e0954081801112760894187c61505062742081c2c704aa040c112820f93ae1852081c25502060e544c54103858e01d43a2879904aa1afc27184830506083c081898b117a0e0c42b41038e8a273c4c588bd063a13740818a54858f09544eb87450c2a293c4a187890df909563588a8904aa181c58042558db60c3c3ca82550cde2aba12ac6db0e8a0c3c3c7872912c61d1418787990db61ac44fc87950eda1e3c38886970702262c17b8ed70e520b1c30b84c3130610ec26784af151216b44a0856f0eea162c4af82551332103c33c845709de21ca198c01112ed0c3e35886db15121ac42ee860113d90bde3a284d9131d031e4dd80c68503035c267864d1741016e199833100b6003210bc2f707f9016e140821701de25dc1cb805b08010a061f5830f042e03bc140832b8da22682140c71b0e2a0a043c9430f842e03bc199832b061d016e1cb805b0b210c3e020816502b6147c6d0428192b60dfc02dc38500b5085e12c8217043609844cc899f06560c944af830f0d46258c4a6842114a210242b78280871b19b41c64217842e3c844ba438d8e2a1c7c13e8646842f2b5410b87150da626844ad838c8843257c4cf898b08422662369c2190da300044bb46cb8b220e1a364c4db0a663b1a212c46f08ea109470645898e72214c48a837706f21d84148816d02d21622078c0c101e22cdc4a04671898619c231bc9e1134113ce383863709e51a06207834112ba20fc3838a031bb9000e29d804b0d02195421f800311dd1b163b880788d871a8c3ac40a58afe02921a1c0dd068511ee23d88288d83086c4a046bd985a24a235dc045015e3b0235acadb071e0e1c0f08d0a8d670b6c16084068857250479f842a8d3f3d3c4a0448b8b32122a341c4271c0a039c26f8d308cff30844a045a78b4e250233bc53d090e2902339c221128119be114897e8947128c4d34267884e150407c8a5704cd0c764cb8531063a110a32ec4c90025196e26d866e8c6718cc3f8800c81eb03d47f846578e8223b2322c2db0601190e188815084db09b43ee45fd8c3218542e985488beb199c4cd45eb821e030c0a345c78cda09f4370411f897e047a2e2c8970721170629885970efd16966b2816e8b3f0c444b140ff81ae163407f84f68b131f6c310406f80de0f9a2bdc6a3081e035c15c8eaf0e161c1c7d2834085731a8c45288a11082277c15c834083db035c0f644a38b2208a425143d787260f5a2bac6a1082a16246c8863e823304641a94571881e15c2064c0c9106d0e563ba8edd072a120a209c74509c627e2178c43b062218743ba89db12aa20dc20989eb13de0bc41a9865904de09c408b887486c30d84146457181ba125a079c0590ee203cc72540a981522042015c503005635d2249c2db080d035620d80d511cd0f36249895086070c0c4a842c9879a2542157c2af059100fe157803e88a7114c4a8401380262542180c30112a115a64ce89508acb) (q (ReplayFast.packedGroup 6 0x5f60be8940834306844a041a9835225020cec19d128105ee0bd894082f305e44a043e98eea0fa2262c7750bd112a63ba859289471dd42f644978f1e2682247c7931341122e3c889a0890f1e544d0447f8bba268223dc66b134111862f189a088bb1b9c4d043db87b626821eec3dd13410f4e1e989a087a30f444d044578bbe268222ac5e513410f261e489a0879f0f3c4d044538f16268221ec787134110a637189a088471b6c4d044218c562682209c78913410f663c689a0875b0f644d043ab8cbe26821cfc74f13410e563a689a0870b1c9c4d043838e522682185c533147503ce18580f2810b1cdc04240478e82011a0d6c3990359032e06e80ca86ff11fc22942cb8b020b2a0dec74103790d762a1835c86fb137c23043758eaa27ca1b7c30b05590dae2a184c480b30c2c02c435f8d621f921a3c2cf1f690cb638986010c0a344a195d00d11ed04ee09d8d0b18cd0c8e2b78597140e03744c542d185a2310a18ec58f06f90c562ea89a0861f12bc2fb4303832a066c02a89b082630c8c68f813106d50bc625f8e5a85c7209429a80391fc90b764ed8a0507c10b2e06881f7033509062a184c3044e108a095c24109ce1a4c09542b588fe0ad211ac35105960a6206bc2350a7a109c5788483056a1c7406b42c98bb2268215cc309058d0aa638d8b808537080c2d28378850f13944af42838e061c2c0cd837700a60a4c1488b7084b7263c32a86ab005a18ca117c2870de9088626e853f0b2e141a0e0c1c1128100764b58739138e133c110801d12c5088618c8886843719b4171864e837b1a7440b41ab9266242c61041a38a6e174c30b41899cda25020a1c59d130d04ae1208eb101660d1c3e5410f8b42250207bc5d3031215b206bc5a31611026e333855480e30a7c4c9852080df0ddc1bc829b02da11ea02dc6d11342016c072806f11fe14e42ec8483097e185c3078a49094e1b8c37d894308b901be36889a100de01c44b1406f81ca026c222806f025a260a037c09b00b601bc24184bf131e039436889a10046267c21d867901aa13ac07b88e51082035c03b86e3002503de33c843b0c3a196436682ff0df5035e52484eb0c3a12fc17f86fb0d9a1964471889301ae068c30a83151315035e2d185ab0cfe262a06ac97b13b5026e02d806f090612fc07286d1134218ac4ed883713d619d413581ab0e2e1e64401809b06de1ada04dc67504d60eb2037c6d113421b6c0378cd10bba2bcc04d85cd0ce2269204dc6d1134203944c7814312c619f4222812d130619e4178406f8046267c36880e5131e050c4b189a10e9a1b6c388865f088a04b44c1806f04de276c63b8b6280df19e430e83110cfa276c41b883d13be1fa475e839f09fe286c34b8739054625aa02dc6d1134225dc2ea805b00de24ec008898b0b2e14f41af406f89861b444d085d50a862b1c1ae405b8da226842ea874f08fa18d4027898b0b2e039429f86131202016c52780f7045d016e2cb8822809f260c20784e7009e20dc438806f018224e406e89410436166c06a898f01ae185425784c900b61b444d0809b0cf2398202dc9dd12d61d5402d817d072e1f8206bc59b0baa159c4d081bb0da20e5c62640d58ba612a2037c89b106e260c2078023133e280459c896b131e01bc49d857b002225dc27b82c90b1a2502037c4e10ba614e4483812b09c9013e4c1840f0046267c027893b00de15bc2cd894101ba035406b89a10da2156424b896a81af260c037859b12820374027893b0abe158404d84430cf21874493898f05ba288c394896281ab03743518343057220f427a89df1ab901be027893b114e01bc4b580d5044e035c22a894081af008c4cf80dd01ae16f42e9898f194e288c01340d78c2a13242c886c3060503563aa8023133e1b444d085d5013610a433c861d131e133c16e87130e523b8c4b18941017716342c5406f809e24ec011899f0e720c4c03786d113421d3c04d84290c3a31044c7406f93ba013c49d82271382245441e89df107e280c011899f081e153c2ba8c610136268405d86130ba601ba05dc40f0a7201be4c784cf00de2ce204dc74f13c1013e42789eb081e153c011899f0af6004406b89770042258c18880ff12820884164859b075625ac39c8a0119a60de433a8377135220f40b3816f047206f43fd89e3009e00d43d540238136268406a87490b32261c1418b050176008c49d899912be262c154896b193220dc41f883d109e292c50189df021e260c7578c61099a096c013410f81362684011893b0176262c06a87490b320a0c582895f055225ac64c883f140620dc39f8939130e26642a784c3021e121c30e83e7099e0b644c7410f888e229c18986190c2a14dc2de898f099e0dd4569810f091e2a8c32b88e08143028441f883d1406277c279863e85e719b437b42d98ba626520aac0d1019e255a011c283044e008c1d78154849726644c78dc31305008e011853901aa166414183f70e922c1405d8987128226644af898f1306262c06e8b39114a0aa412542cd8bae28ca0aac28301aa16643b9840715ca1bcc0aa42a985060e64251402381aa16644c382830a3a1d2458280bb044e0fdc24586130bae2b9423e86190992159c0118941029f26644af898f1306262c06e8b39114a101c4208399029d008e1d781bd0046019a05dc28301aa16644c380bb07ee) (ReplayFast.packedGroup 6 0x27344c9859115ca1bf4170839104c2225a180c023133e0bec4af86990ade0f8c2cb81a7048224e416d8a07060225aa1f1c4a709061a2c0f143e18b2e013c4c543cb8046267a17dc34303c503b607684a700460c2414e85bb09020bea076c343136a03b418481e30f62181c37e438f8b2e120a1a1c68b094e0d0a198c33112750d0e01182fa861f0b9c2548361008a091a17dc25f0a1a0ada159c487092e0f441238385132613242a48616853b19cc1d38406848f0f4c1e880788427267c4c18999135e0f820f1c4c3151500ae2a1804b146200ac50641db8426182c4a741d58756125c245860103ca253a0e1c0e90c6e120a0bfc0e9092d05661c18496829f2f441e583f9099212a437e40fd87060f3c24740f3933e263c49d87331ced03a61cf8099872a120a016c02d01d210841d58b33092e02642ae876e813303a421083ab1666122c1e98ae507a201e418786bf09821bea016c0e907562ccc210848b07f60ea41d782c107a62b941e88079055a08bc24b86f7093e1bf435880990906115c28a802d00522c1c0a740e981e603a46fe899a81d303cc07480fd15ca0ab437e807904fa193c23289fe81fb1d2415980fd03c6076c0bf885702b103f607e84dd02b313840ac40fd8e920acc0748c550386056450b80fc83871784344417f83c6070a079c0e90566199c07984bd0dda0754241412f890605fc60f40f381e604bc59387650d7e0acc1d483af073203a412380fd0a82376a07ec0e91032008c07e8533083903f609783af004603f44c78027013e24ea123c8190cce120c31386690cc613742df845f0e4602cc0808009066903ce09783a9075e0e64074802301e610fc0d940f381d22c9c377812f0eca1afc33686670566261c1d482c100460a7407982470096403c28a4247890601e42a3865509c21784123849485e70bec17942b3856616742d7830f8fc6120a159c12f075215bc1d7839901d2008c0ac8655087e0acc29d893b131625ac4af81f702aa326418987bb172e2db441f84cd005e1fbc4628a03028e13dc08584090d1211c42de830e85672f5c5ea857482b304bc1d483af073206cc011412f82b21d243b6812f01d20c2420383ff03ae0aec37e846513fe0aca15dc66d0cd23f72159c4c70de625cc03c429d88de383423a424799361a2209ac62f048d04be097814901d22c5c13e813501e601e209ac30912e504be0ac87490ede15742af876d08fa05240748b170046193c33686ef0dda109440c85bf0a8e1a2409a8007025e10dc36241b39316263c0d9896a82b303a41f18483097a1afc59340e982b203a407e423f8d4a161402b840d101503f64af83a9029103a61178159004626644c1814907320b041d7896b0626009c3f18f7101d20a7407e847d0e921dac34c823f06820304583802d086908fe2a7873f106e20f44278a4b0a220ce41bc80b1051e0a5c148816702d605a415e8e7f10ae16f43c08cd91f02161440540fd8fc63dc40a4839912d60c24189873f05820ebc0118dfd09062c9c37b848509361b3428580c1068220dc41e884f14960ce41bc80b1051e1e0414b829102d605b44d88c511cfe08fa074c7e31ee208bc0748dfd09062c9c3b5849b01f90a7638c84dd09f21cf2019c73f106e20fc41e884f13be0ce41bc828f02460a440b5816902da39fc32086a505660aec14e8033170d0c164278a4b04060ce4147834d052e1e7c479422f804615ac20c86b90d52199c11742ab8b3a10cc58341598686260c1828158820b12040be81810fc20e3c10e82ab020a06ea182c305004626644c58027062202841c685b481430c4418480231316103c1c683af0142136449c40a18d3202844ec438d81ba2a7c59b415986861d244af802107520adc58289c906120e343b3815907fe075c4ff81ad07d107ee4af83a903f516d61d7810f0ee5136610c8406871b0c241d48d4b13461d9c47a83ff071a075c1f443438fc60d0c24183a90d7e2d3c59343439306257c4c583051332120c01186bf09b22cf44528841068513661d784d90ee516ce2b78581075e1dca14ec7d314de0a7466b45b18842193a1d1c4db0a620e14164830b120d03261ed83dd00f20eb4190896315e601244c183a31f9e37f435c89990cf20eac24b855d08ae1e14220895f0c9e03244ed43a393060eb44b1802307b60f7403c841308420f6421184430cf226644c38b1713ca1ae47b883a312be1bfc4c58311098203745d18483121a263c2af8f2e80930f7457983db00f20eb4024836f06c210822d6c53b088916ae29f8fb90b4e141a2d4cabb045d16967dc84788b4309c4649459b83d2208a2ccc3ad091513164f588a71b6d107626d865b083a22040f1806b098914ae29581e30989164e214848a8af7108c37d418b831629521dfc18b077d08b60c5822c8463062c1184575831616da28fc18b0b710f060c583c0820f062c0834069831601a2032c18b00c906160c58184830f062c0c341838316060a0dcc1b9128106ee0dd8940876f0edc4a044f58b562502279c59b12810836106894080bb01744a041af835e2502030c061128103be077894081f703ec4a041b18362250210ec21d1281086610c894089df16cc4a043a3874625021cbc39712810ed61da8940875f0ebc4a043a7874e2502071c0e31281017e02f894080c7018c4a044eb8b62250226cc5b51281))))) (q (q (q (ReplayFast.packedGroup 6 0x61c13f813d027202ac23589b48157257c1e08bf501550e8e00882c908fe2b9402f81bf04fe263c3398403074e257c0f6898b0b4e290c4cc827f0022260c06a8300837f263c13f896b04ae257c18881be86cb19cc1cb840283630b24008805f00da263c13f847f15ca0bf41b2837112bd01b600883c912d601b44cc86a30e72091c03d805f08fe2b940d8827f047e0c6442289bb10a227dc4ee83770ec2257c14b829d0b1e03aa0d8c2c9131d01b600883c912d6017c16485bd131e09fc11f8319108a33b44c5806d12be04ee1d280e080bf11fc008805f0bf2089c49d405f80220b2423f83cf048e0f244b58739074610f42298315127608a44cc86a315ca0b1c21f86bb0a7e18144c5827f131e260c3cb84cf081e2b0c2c683a700be06c44af8483180203542e6813a879f0f3c09b85f887470e8c00843d9887e1aec29f898b0ae2260a1d1c47f15ca0c547f6893b144a091c1ec865c867b1cdc39a833c86cb19cc026840285770a5c075424b8b4624ba11fc3c90f922d920a6c10b022a0e8c4c7404f8a6202642d1859709060e5423d804e81330b241d1814d0c25016e16483850ce614dc48e86170c26091c25d84f30132123a008c02301ca00444cc853f07c6016c4af80f914b639bc28385090b563fcc20e8557077e0f6c5244011804600420bfc71d0e3e02fc375401192ee262c008898b086605fc1c2853905922f944cc805b136a257a0bfc021133e26644b1805b12be05fc2c6823f0576260a11fc98f088e0d9411f84410cf211fc18a83ab08421c945798ff882ff263c26789990d461b040db8a311306110422e8437047e15bc30a84af097e092c1d5842102fd08fe20784cf0d460d9456186790e6208fa21bc5bd08fe18142ff8af3086e25ac18c873908be187421d848c88bf108437e445d82ca057c08587c508420a24327443f8096150c6b98a66886f0d5c0dd8179136910ce1f18998844b08944bf4419898610644784011802224ea1edc60307b6117424342bb898604b4222835d0576253a212c4210aa910762d1838e86cb133c351840f06ca33d21c1c3950846013a1aec07706b908fe1d5823e86d311ec34b432f876a1dba156c3dd00f109ee19083db0b250906156849f048100ae01583f6826f0f3c0078383042a264c13d883106d20aa419780fd059204da20cc0050c1d0d7623f835c86030c2418043fb8ce60f241cb840087f308743f043f584de1f7a1f0cd63009614521ddc0b105950eb63a48eda835b1d2c3c281ad09490d0e57283ba86630e9c10c84010562101a191c3d90c29077e190848709160e140ef406389d6018c0e0417582ea1f82180c4210dfa127c264824082630f3c1c1813085bb087403c42b384523532158c307048d0196391848b084617ea012c2c5004a0192140c2270c2d023625785f30119092627e84311a0e3f12120c3ab048e03a40e2423f8842125a109c4b1047d07d6164848e83df115c2a541d58c5a013c22041c58842122a0d2c3cf080906160f7882482b3169c29886730a5a0702061c179037502ee00286f680d30f04034859109921eca042c4cf07ea3c0a027c2c9070a125a013c2c9070a0ac2002c4a70046013c7f68483178a19f4347868b0d1a1a444cc80270176257c0ac8977010a0c9410989630482260c0c284970b7a180c2ff82c9131e06942d38723099a07543e186790c3a24ec0fa801b022a34547398c6b04de09c436b80c3000906964c585bb06620d5c0db86b502bd06161208983094e013c241868f0d16009c042821312c602ec4af8023133e05644bb8bc513321a4433e86990ade0eac1c286790c3a263c0c283dd07b6114c03c84c9034a262c20784cf1a81069621d861d0cf215bc2d381c50a7e24ec0fa81a4838b10ec30e86790c2e1f0c0f3893b034b3454276826f0fda233c48785eb0c7209243b041858e260c942438391071217fc23f81a506ae16ec0e281848483129c02784830d16009c04284c305020904243428187ba253a120c47f129d084e1c18598810b25ac10984c30d3215bc011899f009e2f144cc815912ee1ce43b0891b10c6243c4f58027094e120c345868f004207544a789630dfa187403b847f063224cc174834b06ba02141a9827107da24ec19880ad1985084e34c856f0046267c0278bc513321ce43b0891511a6009c25384830d161a3c4c1889903a9056614080bb804e008c4cf804f178a266425384830d161a3c34c856f00b6068c3db89830cf20752013c023133e013c5e289991fda15bc36881a301da257c16e8213004d013e02786d103460904076899907c2257a027c4f30ac21574011899f0d32013c4b1815907060d0c247895f075a0c8c4b5404f8046267c2cb898b09e615842ae86990ade013c4c78385092e0d0c27d895e809f15842ae80bb090e013c24b40bb8b2e262c26784f30046267c1a180bb12bd013e2cb898b0ac21574209830108b626641f181a30566013c16a895e87c7016c39d43018b2e262c26784f30ade0c042c5895e8603120401184a704be1432120c023133e1a642b78bc50aba15842cb84f313160904140c0ed12bd090606e8a0712d6090441f89c1140624545f08761131e1ccc1e48385091d09064ec827e8347008c4cf86990ade130c17d895f06022f1406b855d0ac2158c120898b127224ec503828112d6263c29b81a3123a) (ReplayFast.packedGroup 6 0x121c3b584610ae9051623b85ad08e100fe01f81211369048e2c0804b00420d841a489b500ea01dc2148231129e121c057815b095e16f44bc810b1c7617da08cc01d002216044cc804b04fe0c640108003021e07f404582f915e6250c0f08163007e056c4bc82850182133c11b84f11136229432b867b0289032607c80110042296c1ce80c90d7e37f4583825d08690326599876b075a02647b88073139e108c0f6409996661dac2d78f71099615ea045cabd06c101261d58421026e125c4e781e515e601e422f849f04fa2eb4265403f821e012c1468af3069226d41a2819f03a607640eb80bf0e26123a001c0171276007408780111332000c4cf81a504fd000e4af8003131609fc4ed883d13be2ccc0a4818b007e0eac21081370e1203241c083dd00720d7c57982ab1ff100fe0a4827f13b620f44ef883713de229c4f58b330c3a00fc4c184430cf2226475e821302461a643b58f710846012438883850d2e263c1c08b63090e09bc2de8d091e890126245849707ba22bc44e810b1b4900fe30e8b330096150401f8049088a11cc4fa84090c7e1a641d6876b0906140c21186f7090e0be45798b0d02b9000e4af808b04fe0c441c68ba31306000c4c7408b84fe257c06e858103fa276c1888837107e27041c68ba313d61ef442e8983131e194c0cd805500a600fc4b583ed126605a40b582eb15bd00fe1c28b33009209ec0f8848e803b007404c8977002e24ec4cc810f12be0074599801104fe276c41b883d13d6277c33a826b0116139c2778fb90ed6169434c8dfd007e208c20489c70c7e110430e85b0811725dc13f89db106e27ac457810b0cea20f44ef88a71666262c045844702fe09c41378119131e29a41c281b70852108c7f481f1174e31120f8c45708aa37f402c80788233276c41b89eb115e270442e8311099e046408b8aa313c61e7c523829907d906de30e8b330916125c2de81e515e61bdc34c8dfd0c76115c3288d71131d05fe4c583ab084204dc001849706de263c2de81e500f235c421c821a811709fc4c18c610756108409b8709092e03bc0f288af0cea2bcc085826b08be127c2d884cb013a0c7c2bc401d92ee049c4cc8011021e25dc4cf827f034a06dc00e8a5b1cde022c0e78541035e141a045c10f12ee09fc4cc8011034a296c1ab896b06321a8c4de890f122a234c4f5842f02ce06dc4c188990756108441c84410b6218b4135817f02160d6200ec977133e09fc0d281b7131615fc507890f122a24644f5884f113e232411a835712d60c6439c837705220a5c14e89830096007452f89b50116263c5348fe681172d2420a808a803b25ac18c81e7040a07c40b2815b0f7229a400e810b103618741a38358853b1ce40524235933e09fc52d81a4844b09ac1ac41a592be276c18889c114a2217448a85830ae637d4532410f802206944bb810f09c6109417f82b7166609fc4af8553074225ac03f898b0ed63dc421186f680ff07f42c08c2101ba20dc41f89c113d61ef442e89330ca6066c1f6827102d201fa0fac385131d03be07780e3001907b62458487070a179a087cb33021d06964cf89770022266415b827f12be0c440f6869b0d420cec41b89c113d6217448a8da710d206920f6c2b712be09fc18881ed0b0615cc19d89c1137624546fa81f483db0adc0f6895e83eb21a442d8845034907b613f8763037f246c42089da834b0fbc11a83f0830f09ac33a413996663dc444e8423092d02661da8b33065e02643b6413787560712087c3b701d71db43b78099821e37f2042c6110e4501b630d861d07561c8a008c0230021017e4b5898f12be258c0f6898a80b7263c4af8963010a262a008c011133d013e1c281f4802300444cc805f009e121c02d8137027202644c780eb05fa0e4c4b587391c6e262c0c3853d00d9061e008813d090e2b644c98229158903ae243813912be03ac0c34099826e016c09e804f1332004402f8021070a123c398839f072a120c0d282fd0d4602644c581b1130614dc03640998a62168c04c41b181a216342078ce8834b004402f804f070a123c1908487027204dc0c3c3c105b610142148992827310041ff821510f504de02780110ce62b62075c27f0642123c1c280ab86e2263a036c3090831016e02780111276089c56c404f9332004402f827f07920f4c123896b15ca01ec18c806d009e263c159805b01560e945b28739108a211c428858906ee163c15d405b853a257c786890b13b9013e09e807b12d6008413f82b300b602ac1d280eb131614c4013891d0886013a075c6a306321ce4068858d0b121d8444f890f109e0ddc14b8c7f01d502ae4b583190e72257c1e087a11e9e053441b89c1131627ac427891506a20ddc43784e90155016e14e805b12bd02ae11c82cf0d3601ba02dc07b00b6260c05585310b4e2402055c13d06321ce44c58939081e32646a18acf135220dc41f89c1022221144278a03122a0d441bb857709d20b3c70d406d80220f244b58739048e08a41e98ae51332017c010893b058e0dac4c1806d131e1aec29f898b099e103c05583d90b1a257c56186a3074902ae4cc8983099e09fc00883c912d60c6439c804d0d462084180406d8022017c12385390449017e008847f15ca017c09b81a480bf2664008805f00da0b2423f8ae5036206fc39c898f074638dc4c5831506e6)) (q (ReplayFast.packedGroup 6 0x1dc00140d5933e001c00180c985822ccc2a940bf9372091a043c04d05b6136203bc04d05b601da005c719073e0e54241827309d6142a003c00b010e000c00383ab049e108418482410dee127c28680e90e4a1734220825d0652003205bc535041502d610682dc812f1084184824080e71d5c039408792be002c04389990022267c04b827e8133012c4e38a2b1bce2b940c240978b0e0c445284087801626640018011133e1a8c04289c1122a26f400d896a80cb0ebc03b830715ca091c106806480e73d6c3b7400b800600b4003c0030016001c4b583c904ad001e00589990022001c49d8073133e000c18480870b0e1a8c39c876103ee2464464891511a6025c21180b506120dbc37e8247095e2cec2434097801626640088007127601cc4cf827f00060c24043861d0b0e1a8c39c8761121e0d2c04b898b123619ec266891511a61f040108099016b22644c14099801600440018309010e07dc03989990c3a02642868485093e0cac47b86cd046e03040de830281331bdc37f842906c200bc23684691af6052a04bc5870d461ce43b08915113e246c33d87c1121e213c0fb80d11df2051c20d8282810f0e9c03bc3ff080e087412340738006002c1d4813106121d9c1ff8247012e022a00dc30907920c841cb807308061c54475821d0712077c0ba82a50a2d002e4cc800700060044005807712be187413f899f1276021435180d50b0e07dc067883f107a27043de8a0313be24540cd801b0c7e1d8402a805709ce0cf203bc07712be09fc4c180d5133d01de2238076810b257c4ed827e80ef257c30e8309127609fc4cf86a313b620dc41f883d1382280c4ef89150c7e102400d84e700ee030406280d3010a25ac1e4839700e6100c38988eb0342142a042c7390ec2160c1fa879a80ef26f44b583c9072e01cc201838503ce094c4c7407386420f241cb827b0806123c0ec82dc803724e45f4898a8017001c00180111332002c039895f0c3a260c49d827f0cf2006c188833b03f220dc01b89eb062d01ce4cc80110006001c00583af026601b64af81491306258c050806b1272262c2d9810880d7257c13f893913b1002e4af893b04fe01ac0a483af0206027c41b898f13d60e1400581f10f9e0c2a035c31112762ccc30e89391316276441b883f168627ac501898f089632141c2800b03e2125c24786cd0792091c1a8835312d601ec1388111037a29ba005cb3307a2164a003c9990022000c003800b00d60cc41eb8983133e161c4b586a30e721d8448a88d3113101ae00580030752012603583ff0fe61002020c581071a1c2c4a9400b9332001c0018011130609fc18480410016267c35187e90b0e233c46988a7122a1d84381873912d60f2450b8b0f00f210a413d8487070a16f47a2898e801726644af80110622000c1848041071a262c00780071666052416b806d11321a6404c83ad0ed601cc1118b0f008a120c21180770a1e012409c85010e2222fc34b800b046501de03a898b1c7a263c1c282e30a6a18c4421812b0e4501b61888ac88083010426c899f072e1a8c3f48cfd12d501ae1e98343048d01961d7840080b3042c1124049801e088c35d400780060124025800f061216fc01f808b06c22ab4122821108521bdc38080030852121c184849f0dee0ffc0088007075226d40d3850d0bce0e541c28328800f000c00789630852121c18486f707fe012c008895f0a2a0c4400380590782069c190827b0e2a34ba02cc7691bfa071c22b80b513150126025800f043200fa021c3a714b5010610c83af08020ac426c403f8612022c2024003800625da00ec05709621262004c7c7117200ec2e880870bed000e001801d021e00444cc8009007e267c3518ec51236218c0208b4d127501064cf86a31d8a245446989830082262c52d8e6f077e0c84192806d028218ec228863e80831a8c76289150b0e103c2f8403f824e012c0018009003a043c0088021007e262c4e380f914b6073c0218de71cde0efc11884a115e606646b183211772388428f8041001a188c332837480830c94010804b051a0d8404589b5048a01d403b8391046202dc0ad403f8006043c00e801103fa09fc004899f1332161c3518ec5121e213c48d867b009225ac0258041007e296a020c321084204dc4ff836f055900fe001810f003a00440fe827f0012267c4cc85870d463b14487884f123619ec024896b064a0c8402588630082008403282f915e600fc02c8de7048a14ec1c88adb1bfe056a032c0210096022c09140498e72297c18c8377100e113c17582ed052605ac06d8a46808307f48108aad05d20fca004c12700060024020898b01f239bc0648af30516296c08789b5068a067c09081d3017d010600489830022000c599802114b60e74024896b003a043c0fe89990b0201ac020899912a6133426781f51666093c1a280648083260c0208af305160162035c581018240840788237114a228433d89df04262d1c34e830280830074008858109ce2ccc0108a5b073a01244cc806b008228fc4a9836d099a108c209808480d700844e780590462056c0b2855b0a8901660f081d702b50026001801d0022012c004898b138e03e40e7806b1bce37f402c82308013012c00880031666008452d839d009225ac00e81fd09ce046409182f915e600fc142800918e2051425e86f10de6) (ReplayFast.packedGroup 6 0x147f686771486174c0f3898f088a045423a802f172100664af893b003a0bfc4c18019007601044c783710ce6101a020c01d0a62014c2e08fed0136120a01dc01d008201ac41b898f13d614c433a805304d617041dc84828033257c188893b0006007417f87331332139c30e8679088601b44c7808300763d3c0678837107e20f44f5884f14361ef44ef8ebd003225ac2558ef500e2079c1c3852902ce064a00ccbbb126600641bc4083933219e430e831100061ccc00e804d05a60104067896b106e20f40cb89eb109e277c3d0867506f23af400cc10d04de05b400c406d933219e430e831100061ccc08a843b1a2a39e41378f0d09da212441b88cf11120cfc32c86cf048501ae00e8371009900ee26d85310075014e2d184bf117501067a7804c8077169c33981590496184c30c832d1af100c65eb852b0a49009600e873b004a24ec13f898b0062266449c8041081e00ea020c0311316009449c833700823be201dc0030afe1ccc4cc870516da1a6c4228921045600ea020c8a5108201aa01dc999000610542bf873304022db44628921191e2242018c99f003a000c0008977058200940108999056e01b4001800112ee007427182c10ad212f455b876c804b000c0128733003a0adc4af800112ee26644c5827f0afe0c4401d8031081e09646c08beb17961d0c7db898f121e245443988c5124213342698655109e227c3ce8b3d166a013410c80c10a422ec43bd85bd0d9a1c24006812502b63004297802f0b2210e44b58459096a0a6a01dc57f000626640188beb122a234c63040319306012c00e82b712be09fc188857f12ee000c2df823d1b022fac12c800d14d2246c057884100620862012c03b04fe267c00e8003000225dc16082db056e257c4cc80a10a3a22d41bf80870a461acc1118083004900ee00e8003000225dc4cf898300420b6c160802d0096022c1ff403181ba0d0200ec099003a00ec05280410062262a023c58f081a081c3b040318612093c8068047006203b43038b2680634034737850b05e20df401840479cde082a020c0991306014c00180410e66266435181b1008d026605280a90132262a058c6730b4e290a054c03b09860294029813d0006010439989990d461d5c023858d01e61d8429b89cd121e2b94525841903c616f4366878080a7029449d801d0076089c0548053131502a601d80ad1306007415c83a70082089c001873313321a8c207858d049e02c4054898e8163408429c815f01ea049400640ad87ee068c10740a9899e2b0a052c6d10005026601d8023003a000c26181e3041e0bec29e81a70d16290c3078273042a044c25140538a7e03e40b280f91cde3fca020c3cb007726640018041008e29f448d867b121e292c427803b127638cc2c381f7000225dc00e827f00a6262c070839312d61fac55f80b1051e066c06680750f4e1874054834a80a7000c4cc8041008e29f448c88c9122a227c48d867b121e292c48b8587007624ec0fb87330d46034445181b10596112446f8f010f3a1934225870700aa014c25b8c75111e222c4f187bf052a09b203ac96b06320c12023c01d000600044bb8043874e22aa020c03b000600744cf800112ee0ea4020802106121d9c1ff81ad03ae0fa403a822c80832ad407587471fd100ee01d8041133e000c2c387330ebe243c525800112ee0074021824f2042011c4c580e1013239bc1c980b703d6263a023c01d000600044bb8041133e00ec4cc85870e661d7c4878a4b0086360412d80a51305010e184800313321a8c021898b01c20e4c4b5881d078e263c2de85351185010e00189991b0235f44c78a691306012c55689b520423f9a020c13d000600044bb801d066e07ea01dc01d000600040218976806726442ca8964803b000c00e899912be190c13f401d92be267c001800112ee010403b839912d60c4c39f8999005a18744c58023007609fc00e893b019e040c0fb890d106e20fc42783e70f7a0ce40588379052e066c0b68585015a21fa00ec00304fe00044bb830912be0c4c39f8999005a1874011803b01aa260c33c803313b2030406c801d0d4a1a7410f885311a6221c31e84cd0812142429a898f08761f64684401d80061cfc4cc861d008e226446788d3109e0de410f8191081a007206ac3e10096136c28a844515d501064cf89990046257c01d8003000225dc01680411306160406e827f062227645d18837107e27ac3de80d512760b2c6188053062d035618488b514d2012c2df896b0a2a09ac014811c80ef05244c5403b92be00ec4cf800304fe0c440a889988077257c13f8003000225dc184899900460ebc01684d90292187449d898b127201ac41b883f107a280c4ef844b190a00ec1d7874b01d500ee42789eb12be0c444cc800312d61cfc5dd83791996055c1478cd3076100460f485670375001e1c2839f08ae123a001c007056e257c06d80d5000e000c008899900ee008406781f70b0e258c1438837107e270459087bd122a0c9c0ca8167007625ac19083c905a60a841c5833304b2003201dc0cf03ee1ab42c3819506221ce43f58a0702da0c7434c869b084a21a43d4861d0f8e0d2c4088571173230c403e803a821306741c340f181f6003206dc93b0006001c01082db0092036c412842905861bda06dc04905b61014123804501160b0c2124077800e))) (q (q (ReplayFast.packedGroup 6 0x17609c83ab001603cc21081410c5a191c07484410a6a136c3d68135055e0cd40738be50a12115c241805d0d2d01ce19083ab084203cc316800b027201b43848441027e1eb200fc01f00150076005801f0039016609c800b8042002a029c05301f609a2005c00b09ce02341d5899f023a0394039806d01b2025405181231bfa0c5444b805880e704741d78072814702341d5800b133e028c07280d9024602546fe80a50b3a02f4059885703de208a04ac11d01e204c41d580f300c61294157809481b301b40318f3e814700ec0908dfd09ba2c1c095812280b3123c42b81dd00b1025608e80f31dba0da4241408d803a00b601686d080171d5c005801d0602039202cc0bd0305002e4b180e5007200741d580f3001600a409580631e7e1c8c0a080e8801724ec1d580f30016027c4c7814108420164074807588ae125a005c93b001601b4031802500b303cc0a0842101360512005c9db106e27ac1d581370016263c11f81c4804b3cfc1cf81e90b3600342a5817b08ae15b200ec6d1133e038401c833701e605044b18311004a004c18480a50146039c26f801d1452243c48d891914962104464834101b201d402c851f06ea0ecc22640598b0e1ccc23c850b011a263a00ec0f3043200740f4809b024e044c026401d803a263c2e18219014a137c07383090272004c079806d12c60504285805d00b2049c24182890cce056c37c8adb099602540dc40598432039c008817b12d606e41e3806712523004505884d00b1009600980250a7e0c2405282b9144a039c51683c0811b01742e18ce7011a381a089c2890aad0386070899e802313741cb817d00222422070c0130072258c49d80e107aa052c02e8005022602aa0a5c2f3132603cc026899b164e199c26480b100f2165c2eb86130a6202aa070c96313b6270448a883714960c4407984e710762b7434c804d01c21e942a88bb081c3014c4e08915106e292c39980f31b4e0f0c3be896b0b8603844c788970f5905261cb8180800309240004147845e00020a2c5a90001050e12a800082830ad4000413d8286000206bc0d7000104ee2e3800082731a0c000411f823e000209bc6c9000104ce133800082630f34000412987360002093c3bd0001048e0a980008243240c000411d8ad6000208cc4630001045e7698000821f1cb400041098afa000207cc4b9000103d6578800081e7172400040f18d520002076ca390001038616f800081b70dec00040d597160002068c7fd0001033676f8000816f2bb400040b19f320002054cf6b00010296702800081432cbc000409b978a000204ccd030001021e770800081072bbc000407784ca0002038cb17000101be4c3800080db0984000406b8d5e0002031c2510001000e001841e80c310b4000405d8c920002029c431000101363258000808f18a4000404188b6000201ec6b9000100ee21380008073257c017c25f00010096000868304c216ac00e87131e7e110413c8684803b000429a8fb90432057c0928e048027209c00040038c6a00060108013004a258c00186d100820074029803b12be0c444cc804d0c3a000c01c80410026267c3998a29121e246c48a884f149621044698f4f127600044c186791d7a011c4b5834d078e0de4367816b005e23a2000c03b12be00e44cf89990026000c514891b10823d3c49d890f1496213c48c83110b0e1ccc026861d144e0004020801d088e011c4b5820318ca0d341bc8abf0d9e05ac406881114021f1c41a8e2f0f5203640c6818f007a0bbc25987d0809b258c001803b12be01343688041003a267c029c2c100ed0136188800300720104009801d0e6628a4487891b13d6213c52588411e9e24ec023896b067231941a683c706f238f44c785bd02d6280429a8491120e036408582d104720d62023c0030da200742ac403b80061b4400e813a8073000c36880390026007401284ef0a3900e6010899f12c6004c001801d007204ec4af8061009a093400c803b041a087402380790b223fb414f817d070d00ee16d804d0076014c27f82a3058a01740d486ca80c3102c4b540538076018c0f48482808f0134106821d05ea164403c829f02120b12020c4e700730094009c0390026262a01dc1c1037601840bc824d001900e6001800112ee00e4339801d009a124a01cc039000600044bb801d0c8900e64b589990796163401d895f01ba280450388370d361a84427803904fd00ee00e82b680730c4c001873f003a06ac19c82cf047201ba017c6a1008d00ae08b82be80333aec078401380061b4400e82ff0796006429f8227080a092c015827f1306004c020802f071e014a009c999003a021c16a855912d60c64015895f05fe089c20280030a7e092c399861d0cf2110c009898f087600ec467890f1d7a014c2b787610d361a840358b6306aa2374085888302be090c11b803880d70c64138826f00de342446d40538a7e000c30981e51eaa128a01dc43b133219e430e831900061ccc00e884f13de286c5668b630cb2135c26a868704de0b4473f80d912b9004e015853f044e092c00e82ff080a1564007800309b617047f684830076004c79889071dae04a41f44013803a000c0f2860107d20b9c009403b84961dfa015c227005500be27f809a8033007417f83cb04fe008449d813b12be0c4400c84c3016214f41078419019e) (ReplayFast.packedGroup 6 0x2e5c41b8037006a27ac0ff4001800e002408e806f001e03f42ae806f007a01640008b27093a15d2007c02d000f0024003800f0051001e010800b12be24ec00189830012267c2218963062200642c380cf03ee3d3c1298a71172e20dc41f898f021600d44f588c9070a02fc184800701361bdc5938423095e120c2fb849b0b7a021c2974019933e002400980030612006c4b5873912be24ec4b4898b003200c44e089150eba1d7c34c856f0dee01b413484230162018c012403192be276c4b140298016000c184802906da10a441240298016000c184840506da108c18740098012000c014803d00de01642d984a50076002c4af896b0626037427384430a9a24ec5c981b30f7620fc2668a03014200c201dc00f005900a6004899f12be004c010857f17d6246c4208029123223244878a4b109e1ccc4b1830920320c443ce8abf006625ac147837901960d02019c00b04320e5c02e83fd039a0d82014cb9f12750026010800880030474001803d00de0c2409e82d700521bfc00084cb013a3db41b1840480130024016c00b000600f403783090dfe12741b34009931600244af896307aa267a004c00912be167c4cf8963005a0e5c4b5803b07860cea016c00b0e660c2410c8fb91dea022c022859112d600b42d281bb131e059c35e85128013257c004899f1276033c021400992be167c009899f12c60064016803312d60e5c0044033927600ec1e18033002900ee55f8ab11b4d00ce06280d30e660f0c0498fe3121e246c3fd884f03a23312016c56f1075006603180188013000c0298269112e018400484831dda029405a80c2801303b40be83f90021000e001800f0006002c004803d10c1000e00480230006045c0044003801200cc032802d1276262c2c0803b001200cc032802d0192111c28780211316160449d895f03ee05544b1828716da0c44538883f118a2e845cc81110f7a280c001403b8042016a019c021005a002401e8071026212941d7893b12be258c4c5896b020620dc41f884f0f7a0eea016c03b001200a608e803d05ae01341d68072801300a402a80088053002401f8028801300bc024800b12c200b40048041098624f40678033041e078c0f38215132608a4002809b05c20b9417382d9088a2644807825312ca285455282a90782385c2e240498092015c02ac00b0266015202bc0490052002c07c8048805300241138543005a012c518802900ed015602a84450012150c01683f709862f54140855d0b750156004854307ee130c02a4039882e00e418d4049805e012202ac9cd000a0bda024c03f005a24ec4c5858d13162e7c4af403f8012035a00ac021050d0026004802d002a263c017895f04fe04e41888ba3131500564cf802f005a002409c898b12be0374025801304fe0c441a089c1122a28a41c2800b001e012418483c104f60d82004c02f005a002449d895f04fe027c4c74009802a267a001c4d1059613dc02a8057001221940014015805e0084005802d0b0e111c01f895f126a24ec4b1898b03ee34a4143831101fe2db45cc870309a6134441f89c114e2211400a87bd122a0444165831d032a000c03e88670fee07fc0b840439452246c42084e4807f04dc06080a9005a0c244af803f070a010c003845707a635dc185404382ee147a01fcc0d145100b6016803f07ee130c27989be807f010c016893b0082008433980d70986083c0d1809b0c2a174c03a805e8067035c261820f131a001404d8615062a174c2de803f00650106020820e807f002c1078a15061201ac0a78404805b00b401082190016012c01f4081807615047dc80cd01ea04a2016c043005a267c4af8969127501d60a480a4805b00b44c54073808e120a016c03b01ea018c00c818900760364285400b8042002a00fc80f0411002e016800b00e5007618a84f30c25002e0168023005e1b44005802d0612047c241809b0be9002e4af802d0da20234184811f001603cc00e800501a900764b186d1003e257c016808d0612002c4c5801d0e261c3c32a898f08823d1c49d8a2504360b341f4401d8da2007c4b5848112be00b404680750612047c087813b010201a4512806d014a0fa4071801d025d02064b189830016262c016893b0bfa2e547a38d43095e20dc41f898f021627ac42788790ba613842978339051e10e41488275082200d422c401f92be267c016808d00ea0c2408f89630016262c0798755012a24ec5ca883f1406023c38a865501aa263c0028081003d025603483970571023e079837501490236184802d12c6002c4c584c311e202b4002809b127628d416c85bd0b2a263a03bc0af020d01ce21080730986036c08481c280eb002c079807680d30c2408f82b9144a01b4034407380e603cc210811901d101ce1d580f30842075202ec3c5042d00b6017895f005a258c4ed883713d601d2016c02d005e267c039800b13161b444b1895f0622004c063884502e6017203ac18700b901ce0178073075603cc2108309012e1bdc04d862d073e01d42204073933e1ccc4af800b131615fc4b180f3091236044b48beb131e24ec4878655043209dc4b58397061901761d580f30842191a02cc11d075e03aa01cc86b0005007e1cb810502fa098a005c00b00b2051a00ec0bd017206e40ad808f00cd002e00f8013003a00e419b807300ba002a039c01d00e5)) (q (ReplayFast.packedGroup 5 0x3200dc16100110066330800a802f10ec00540158b1a0032008c0dd00190016004835d00222bcc00288f08023002400584c30a8604b430782c9088900364c580018002002407380a480030004004800d0442026c368853f013202940588a21084602ec0ed8f38801b0004006899f0da201bc01e8f710b5e011c2118144801b00bc003800d12be1b1c13f400d8012002c0038013000602044af827f130600344c7843b037e0d6c6e28d9f138a2992006c00b00120204221838509b614d405b83df00c60032007c017000d002600080e4800f00044bb40038da200060178003000e000400c40038042257c0008023133e24ec4b18009000612b44c540038016257c00080070006110c01380aa8013257c0008963062224ec0038003130619cc00d896b0012262c02f8b95059220dc41f89eb1642334c012804f01d212fc27a86148013002c003801b12d6257c00089631276000c4c18443004e05344c7843b121a24ec0a6895f001220dc0424009801627ac45384c519a6146428d826f09aa173c7a588c0800f008400080070012003c00940098016004c1848a2500da047c045804500ce002403180ee8013002c1848a250116011408f8033044e029400481b9000a13cc05d8b2709061b7430383e903c2057a004c1dd02f601e404d82e71335001e01080010796002c4af8963062224ec00189830002001c0f386731e9e033c41b883f13d62c8470a8015062d001e005875712be258c188893b0006260c0038f4f019e20dc41f89eb16420dc44c78009131603fc00a8411062d002600583090002047c4b180030886004c298800912d60f045dd8ef50216024429381e50ba60fa404d8ed7090500260008531001216442648b27000a1862004c00b000214c4184811f0006110c00480050b2e02ec59384830c021d4c34a8c8b0a4e28f41c8400989b614c411d861901a2184c7b98101099203dc2ed811b054e120a003c3090e66257c4b183111276000c4c1800107d6004c004898b12722e5441b883f107a27ac4278a030a2215dc008896b1776001c6698379051e04340b7801f0f461ffc02880890c420af2008c00b172a20fc590883713d60c441f583650b2212ac6a1867500f6385408885a08013002c0098003130600244c7843b022a00444b583e51776243405388451096034c4288893051e146428d84d50b961e8a008c5a706120d942c8890d09920304593801101350066113801915b1009600583eb048e02fc1a8807b0b42385200dc00107f50066184824709922c9c37e8005064500560f98cc6801f008c03440098a62136c2d38f7300c610aa003c00b12be09fc188893b002a) (q (ReplayFast.packedGroup 4 0x1240fe883f13821ef442e8043008e24341f681cb00821f9c52340018006047401e876d00de3fa40d780010846020c0128aff014a119c0264009800e001408e803d0eda008c4b1895f076e1594005896a800b00344b18013133e257c00280110092005401b4005800e000c4af804f10b606d44548005130600244c7803b001e001a004c0030012012c1648383003a0d3c241400d933e258c01480c10036263c0068007000600c44af8029003e009c1888983002e2874009804f10b6237445488c5036a1464743802b0fb600cc01688fb144e006439a86d6801b263c4af89630052007c01384470026276c41f89c11406245400680508053001c013895f1e0e276442d89c1122a369c3af876300261cd43538a648037258c00d89830072004a00dc50f004a00d400d8029014900e6003895f004e011400f803f0622013c42d8845118a34ac0da8e870fa61e7c0168350801b00e4006400b801a01fc005405196920032000c001028500263608008809f031c006404d815e0022007c00f0391012e29c80088093308400640478b160032022c5050019010e329800c8083003c765800c807f2d5c006403b8016329c00640379c16003201ac979001100ce312800a8063133c006402d84de002a014c1250011009e2bf800c804b012c004401f81be) (ReplayFast.packedGroup 0 0xbc010800700120014037856f0046257c4b180010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486836 : (runProg 6 (evenMask 217) (s2486836,get4 s2486836 0) p2486836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h31 h44 h56 h58 h59 h60 h64 h82 h84 h92 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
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
  have good : Claims4 f s2486836 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R u1 Z5 1),(R u1 Z5 1)⟩,Z776,(R (R Z1655 u92 92) u128 128),Z2463⟩,⟨⟨(R u7 Z338 7),Z3666,(R u7 Z338 7),(R u7 Z338 7)⟩,Z958,(R u101 Z1901 101),(R u37 Z2706 37)⟩,⟨⟨Z487,Z3835,Z487,Z487⟩,Z1222,Z2156,(R u57 Z2923 57)⟩,⟨⟨Z644,Z4109,Z644,Z644⟩,Z1475,Z2342,(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,Z800,Z1749,(R u57 Z2497 57)⟩,⟨⟨Z386,Z3712,Z386,Z386⟩,Z1054,(R u101 Z1936 101),Z2770⟩,⟨⟨Z520,Z3882,Z520,Z520⟩,(R u57 Z1254 57),Z2205,(R u121 Z2944 121)⟩,⟨⟨Z682,(R (R Z4166 u60 60) u124 124),Z682,Z682⟩,Z1535,Z2365,Z3320⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3570,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u82 (R u65 Z845 65) 82),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2567 u18 18) u58 58)⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,(R u82 Z1119 82),(R u120 Z2053 120),(R u120 Z2794 120)⟩,⟨⟨Z551,(R (R Z3977 u60 60) u124 124),Z551,Z551⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2264,(R u57 Z3123 57)⟩,⟨Z704,Z1551,Z2385,Z3339⟩⟩,⟨⟨⟨Z290,Z3618,Z290,Z290⟩,(R u84 (R u82 Z906 82) 84),Z1848,(R Z2620 u59 59)⟩,⟨⟨Z461,Z3789,Z461,Z461⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u120 Z2839 120)⟩,⟨⟨(R Z596 u92 92),Z4032,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1384,(R u101 Z2310 101),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u71 Z748 71),Z1598,Z2421,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,Z782,Z1712,Z2474⟩,⟨⟨(R u7 Z342 7),Z3675,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 (R u82 Z999 82) 84),(R u37 Z1907 37),Z2722⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,(R u120 (R u84 Z1226 84) 120),(R Z2167 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z651 u69 69),Z4134,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1495,Z2346,Z3255⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3524,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z804,Z1753,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z396 1),Z3718,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1070 u69 69),(R u101 Z1940 101),(R Z2774 u56 56)⟩,⟨⟨Z526,Z3886,Z526,Z526⟩,(R u121 Z1271 121),Z2219,(R u121 Z3038 121)⟩,⟨Z687,Z1539,Z2369,Z3324⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3577,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u65 Z853 65),Z1822,(R u82 Z2586 82)⟩,⟨⟨Z446,Z3762,Z446,Z446⟩,(R u7 Z1132 7),(R u120 Z2057 120),Z2799⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4005,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u82 Z1331 82),(R Z2273 u124 124),(R u121 Z3137 121)⟩,⟨(R u7 Z714 7),Z1583,Z2394,Z3359⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3633,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u82 Z915 82),Z1857,Z2639⟩,⟨⟨Z472,Z3801,Z472,Z472⟩,Z1182,Z2122,Z2850⟩,⟨⟨Z602,Z4059,Z602,Z602⟩,(R Z1389 u92 92),(R u101 Z2320 101),Z3204⟩,⟨Z759,Z1605,(R Z2432 u103 103),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3477,(R u1 Z36 1),(R u1 Z36 1)⟩,Z790,Z1727,Z2483⟩,⟨⟨(R u71 Z362 71),Z3696,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1025,(R u37 Z1911 37),(R u101 Z2736 101)⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,(R u57 Z1239 57),Z2183,(R u121 Z2936 121)⟩,⟨⟨Z659,Z4145,Z659,Z659⟩,Z1499,Z2350,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z152,Z3531,Z152,Z152⟩,Z808,Z1758,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z418 65),Z3724,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1079,Z2022,(R u120 Z2781 120)⟩,⟨⟨Z535,Z3945,Z535,Z535⟩,(R u121 Z1279 121),Z2250,Z3105⟩,⟨Z695,Z1543,Z2373,Z3328⟩⟩,⟨⟨⟨Z259,Z3591,Z259,Z259⟩,(R u84 (R u82 Z894 82) 84),Z1830,Z2604⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z2821⟩,⟨⟨Z576,(R (R Z4014 u60 60) u124 124),Z576,Z576⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨(R Z728 u31 31),Z1588,(R Z2408 u39 39),Z3382⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3652,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z935,(R Z1867 u116 116),(R Z2643 u116 116)⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,(R (R Z1205 u20 20) u56 56),(R (R Z2140 u44 44) u58 58),(R u120 Z2895 120)⟩,⟨⟨(R Z625 u5 5),Z4071,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1393,Z2330,(R Z3209 u122 122)⟩,⟨Z768,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2439,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,Z796,Z1731,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z367 71),Z3706,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1038,Z1931,Z2753⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,(R u57 Z1248 57),(R (R Z2194 u44 44) u59 59),(R u121 Z2940 121)⟩,⟨⟨(R Z677 u30 30),(R (R Z4155 u60 60) u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,Z1530,Z2358,Z3263⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3564,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u1 Z823 1),Z1765,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z427 65),Z3752,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1098 u18 18) u30 30),(R (R Z2035 u39 39) u56 56),(R u120 Z2790 120)⟩,⟨⟨(R Z544 u67 67),Z3954,(R Z544 u67 67),(R Z544 u67 67)⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),Z2256,(R u57 Z3112 57)⟩,⟨Z700,Z1547,Z2379,Z3334⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3614,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 (R u82 Z902 82) 84),(R Z1840 u44 44),(R Z2615 u59 59)⟩,⟨⟨Z457,Z3783,Z457,Z457⟩,(R u71 Z1163 71),(R Z2086 u33 33),(R u120 Z2833 120)⟩,⟨⟨Z583,Z4026,Z583,Z583⟩,(R (R Z1367 u31 31) u59 59),(R u37 Z2294 37),Z3166⟩,⟨(R u71 Z740 71),Z1592,Z2414,Z3388⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3658,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z947 84),(R u37 Z1885 37),Z2650⟩,⟨⟨Z482,Z3824,Z482,Z482⟩,(R u120 (R u84 Z1215 84) 120),Z2144,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z631,Z4077,Z631,Z631⟩,(R (R Z1470 u30 30) u31 31),Z2336,(R (R Z3232 u59 59) u64 64)⟩,⟨Z772,Z1634,(R (R Z2458 u44 44) u64 64),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R u1 Z6 1),(R u1 Z6 1)⟩,Z777,(R Z1656 u128 128),Z2465⟩,⟨⟨(R u7 Z339 7),Z3668,(R u7 Z339 7),(R u7 Z339 7)⟩,Z961,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2710 37)⟩,⟨⟨Z489,Z3837,Z489,Z489⟩,(R u120 Z1223 120),Z2161,(R u57 Z2924 57)⟩,⟨⟨(R Z646 u69 69),(R (R Z4111 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1476,Z2343,Z3251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,Z801,Z1750,(R u57 Z2499 57)⟩,⟨⟨Z387,Z3713,Z387,Z387⟩,Z1058,(R u101 Z1937 101),Z2771⟩,⟨⟨Z522,Z3883,Z522,Z522⟩,(R u121 Z1265 121),Z2214,(R (R u121 Z2945 121) u122 122)⟩,⟨Z684,Z1536,Z2366,Z3321⟩⟩,⟨⟨⟨Z182,Z3572,Z182,Z182⟩,(R u82 (R u65 Z847 65) 82),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2573⟩,⟨⟨Z441,Z3758,Z441,Z441⟩,(R u82 Z1120 82),(R u120 Z2054 120),(R u120 Z2795 120)⟩,⟨⟨(R Z567 u28 28),Z3999,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z2267,(R u57 Z3124 57)⟩,⟨Z705,Z1580,Z2388,Z3341⟩⟩,⟨⟨⟨Z293,Z3619,Z293,Z293⟩,(R u82 Z907 82),Z1849,Z2632⟩,⟨⟨Z467,Z3791,Z467,Z467⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u120 Z2841 120)⟩,⟨⟨(R Z597 u92 92),(R (R Z4047 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1385,(R u101 Z2311 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z749 71),Z1600,Z2424,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,Z785,Z1723,Z2476⟩,⟨⟨(R u7 Z344 7),Z3689,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 (R u82 Z1008 82) 84),(R u37 Z1908 37),(R u101 Z2729 101)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u120 (R u84 Z1227 84) 120),(R Z2168 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z652,(R (R Z4137 u60 60) u124 124),Z652,Z652⟩,Z1496,Z2347,Z3256⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R u65 Z70 65),(R u65 Z70 65)⟩,Z805,Z1754,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z398 1),Z3719,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),(R u101 Z1941 101),(R Z2776 u56 56)⟩,⟨⟨Z529,Z3939,Z529,Z529⟩,(R u121 Z1274 121),Z2220,(R u121 Z3039 121)⟩,⟨Z688,Z1540,Z2370,Z3325⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3578,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u65 Z856 65),Z1824,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z450,Z3763,Z450,Z450⟩,(R u7 Z1135 7),(R Z2059 u103 103),Z2804⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4008,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1337 u92 92) u122 122),(R Z2274 u124 124),(R u121 Z3138 121)⟩,⟨(R u7 Z716 7),Z1584,Z2401,Z3372⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3635,(R u7 Z304 7),(R u7 Z304 7)⟩,Z917,Z1859,Z2640⟩,⟨⟨Z473,Z3808,Z473,Z473⟩,Z1184,Z2126,(R Z2858 u103 103)⟩,⟨⟨Z605,(R (R Z4062 u60 60) u124 124),Z605,Z605⟩,(R Z1390 u92 92),(R u101 Z2322 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z761,Z1606,(R Z2433 u103 103),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3479,(R u1 Z37 1),(R u1 Z37 1)⟩,Z791,Z1728,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z363 71),Z3699,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1028,(R u37 Z1912 37),(R u101 Z2738 101)⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,(R u57 Z1242 57),Z2185,(R u121 Z2937 121)⟩,⟨⟨(R Z673 u30 30),Z4147,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1527,Z2351,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z154,Z3545,Z154,Z154⟩,Z809,(R Z1760 u97 97),(R Z2537 u97 97)⟩,⟨⟨(R u65 Z421 65),Z3733,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1080,Z2026,(R u120 Z2783 120)⟩,⟨⟨Z538,Z3948,Z538,Z538⟩,(R u121 Z1280 121),Z2251,(R u57 Z3106 57)⟩,⟨Z696,Z1544,Z2374,Z3331⟩⟩,⟨⟨⟨Z261,Z3593,Z261,Z261⟩,(R u82 Z895 82),Z1831,Z2607⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z2824⟩,⟨⟨Z577,Z4019,Z577,Z577⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨(R u71 Z733 71),Z1589,Z2409,Z3384⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3653,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z938 u3 3) u20 20),(R Z1868 u116 116),(R Z2644 u116 116)⟩,⟨⟨Z479,Z3820,Z479,Z479⟩,(R u84 Z1209 84),(R (R Z2141 u44 44) u58 58),(R u120 Z2901 120)⟩,⟨⟨Z626,Z4072,Z626,Z626⟩,Z1447,Z2332,(R (R Z3210 u122 122) u128 128)⟩,⟨Z769,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2444,Z3437⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3501,(R Z61 u18 18),(R Z61 u18 18)⟩,Z797,Z1732,Z2488⟩,⟨⟨(R u71 Z368 71),Z3707,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R u101 Z1932 101),Z2758⟩,⟨⟨(R Z514 u3 3),Z3879,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 Z1250 57),(R (R Z2195 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R Z678 u30 30),Z4157,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1532,Z2359,Z3317⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3566,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z833 u18 18),Z1773,(R (R Z2563 u18 18) u58 58)⟩,⟨⟨(R u65 Z428 65),Z3753,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1101 u18 18) u30 30),Z2048,(R u120 Z2791 120)⟩,⟨⟨(R Z545 u67 67),(R (R Z3957 u60 60) u124 124),(R Z545 u67 67),(R Z545 u67 67)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2258,(R u57 Z3116 57)⟩,⟨Z701,Z1548,Z2380,Z3335⟩⟩,⟨⟨⟨Z284,Z3615,Z284,Z284⟩,(R u84 (R u82 Z903 82) 84),(R Z1842 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z458,Z3784,Z458,Z458⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u120 Z2834 120)⟩,⟨⟨(R Z593 u92 92),Z4027,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1378,Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z742 71),Z1594,Z2415,Z3390⟩⟩,⟨⟨⟨Z334,Z3661,Z334,Z334⟩,(R u84 Z948 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z2673 u20 20) u56 56) u60 60)⟩,⟨⟨Z484,Z3825,Z484,Z484⟩,(R u120 Z1217 120),Z2145,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z632,Z4105,Z632,Z632⟩,(R (R Z1471 u30 30) u31 31),Z2339,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨Z773,Z1635,(R (R Z2460 u44 44) u64 64),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3455,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z778,(R (R Z1657 u92 92) u128 128),Z2466⟩,⟨⟨(R u7 Z340 7),Z3670,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z969 u67 67),Z1905,(R u37 Z2712 37)⟩,⟨⟨Z490,Z3840,Z490,Z490⟩,(R u120 Z1224 120),(R Z2164 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R Z647 u69 69),Z4112,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1485,Z2344,Z3252⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3519,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z802,Z1751,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z389 1),Z3715,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1060,(R u101 Z1938 101),Z2772⟩,⟨⟨Z523,Z3884,Z523,Z523⟩,(R u121 Z1268 121),Z2217,(R u121 Z3036 121)⟩,⟨Z685,Z1537,Z2367,Z3322⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3574,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u65 Z849 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u82 Z2574 82)⟩,⟨⟨Z443,Z3759,Z443,Z443⟩,Z1126,Z2055,Z2796⟩,⟨⟨(R Z568 u44 44),Z4001,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u82 Z1319 82),(R Z2270 u124 124),(R u121 Z3132 121)⟩,⟨(R u7 Z707 7),Z1581,Z2389,Z3351⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3620,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u82 Z909 82),Z1851,Z2636⟩,⟨⟨Z469,Z3792,Z469,Z469⟩,(R u71 Z1174 71),(R u121 Z2109 121),Z2843⟩,⟨⟨(R Z598 u92 92),Z4048,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1386,(R u101 Z2316 101),Z3193⟩,⟨(R u71 Z751 71),Z1603,Z2427,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3467,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z787,Z1724,Z2479⟩,⟨⟨Z360,Z3690,Z360,Z360⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),(R u37 Z1909 37),(R u101 Z2732 101)⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,(R u120 Z1228 120),(R Z2169 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z653,Z4138,Z653,Z653⟩,Z1497,Z2348,Z3257⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3528,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z806,Z1755,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z402 1),Z3721,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1075 u69 69),Z1957,(R Z2777 u56 56)⟩,⟨⟨Z531,Z3941,Z531,Z531⟩,(R u121 Z1276 121),Z2221,(R u121 Z3040 121)⟩,⟨Z690,Z1541,Z2371,Z3326⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3579,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 (R u82 Z891 82) 84),Z1825,Z2594⟩,⟨⟨Z451,Z3764,Z451,Z451⟩,(R u7 Z1139 7),Z2064,Z2806⟩,⟨⟨Z573,Z4010,Z573,Z573⟩,Z1341,(R Z2275 u124 124),(R u121 Z3142 121)⟩,⟨(R u7 Z720 7),Z1585,(R Z2404 u39 39),Z3373⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3644,(R u7 Z305 7),(R u7 Z305 7)⟩,Z928,Z1862,(R Z2641 u116 116)⟩,⟨⟨Z476,Z3809,Z476,Z476⟩,Z1196,Z2135,(R u120 Z2888 120)⟩,⟨⟨Z609,Z4067,Z609,Z609⟩,(R Z1391 u92 92),Z2325,(R (R Z3206 u122 122) u128 128)⟩,⟨Z764,(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z2434 u103 103),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3483,(R u1 Z39 1),(R u1 Z39 1)⟩,Z794,Z1729,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z364 71),Z3701,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1030,(R u37 Z1913 37),(R u101 Z2742 101)⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,(R u57 Z1244 57),(R (R Z2191 u44 44) u59 59),(R u121 Z2938 121)⟩,⟨⟨(R Z675 u30 30),(R (R Z4150 u60 60) u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1528,Z2353,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z156,Z3546,Z156,Z156⟩,Z810,(R Z1761 u97 97),Z2541⟩,⟨⟨(R u65 Z422 65),Z3742,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1092,Z2029,Z2784⟩,⟨⟨(R Z540 u67 67),Z3951,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1282,Z2253,(R u57 Z3110 57)⟩,⟨Z698,Z1545,Z2375,Z3332⟩⟩,⟨⟨⟨Z264,Z3596,Z264,Z264⟩,(R u82 Z899 82),Z1834,Z2610⟩,⟨⟨Z455,Z3780,Z455,Z455⟩,(R u71 Z1158 71),(R u57 Z2076 57),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨(R u71 Z736 71),Z1590,Z2411,Z3385⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3654,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z940 u3 3) u20 20),(R Z1869 u116 116),(R Z2645 u116 116)⟩,⟨⟨Z480,Z3821,Z480,Z480⟩,Z1210,(R Z2142 u58 58),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z628,Z4073,Z628,Z628⟩,Z1467,Z2333,Z3211⟩,⟨Z770,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2456 u44 44) u64 64),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3503,(R u65 Z63 65),(R u65 Z63 65)⟩,Z798,(R Z1734 u33 33),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z369 71),Z3708,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1049 u5 5),(R u101 Z1933 101),Z2760⟩,⟨⟨(R Z515 u3 3),Z3880,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1251 57),Z2201,(R u121 Z2942 121)⟩,⟨⟨Z680,(R (R Z4159 u60 60) u124 124),Z680,Z680⟩,Z1533,Z2361,Z3318⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3568,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R u82 (R u65 Z840 65) 82),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2565 u18 18) u58 58)⟩,⟨⟨(R u65 Z430 65),Z3754,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1102 u18 18) u30 30),(R u120 Z2049 120),(R u120 Z2792 120)⟩,⟨⟨Z546,Z3958,Z546,Z546⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2260,(R u57 Z3117 57)⟩,⟨Z702,Z1549,Z2382,Z3337⟩⟩,⟨⟨⟨Z287,Z3616,Z287,Z287⟩,(R u84 (R u82 Z904 82) 84),Z1845,(R Z2618 u59 59)⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u120 Z2836 120)⟩,⟨⟨Z594,Z4028,Z594,Z594⟩,Z1379,(R u101 Z2304 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z745 71),Z1595,Z2418,Z3395⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3663,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z950 84),(R u101 Z1891 101),Z2700⟩,⟨⟨Z485,Z3830,Z485,Z485⟩,(R u84 Z1219 84),Z2148,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z635,Z4107,Z635,Z635⟩,(R Z1473 u31 31),Z2340,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨Z774,(R Z1653 u92 92),(R (R Z2461 u44 44) u64 64),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,Z780,(R (R Z1658 u92 92) u128 128),Z2472⟩,⟨⟨(R u7 Z341 7),Z3674,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 (R u82 Z997 82) 84),(R u37 Z1906 37),(R u37 Z2716 37)⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,(R u84 Z1225 84),(R Z2166 u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z649 u69 69),Z4133,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1494,Z2345,Z3253⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,Z803,Z1752,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z392 1),Z3716,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1064,(R u101 Z1939 101),Z2773⟩,⟨⟨Z525,Z3885,Z525,Z525⟩,(R u121 Z1270 121),Z2218,(R u121 Z3037 121)⟩,⟨Z686,Z1538,Z2368,Z3323⟩⟩,⟨⟨⟨Z185,Z3575,Z185,Z185⟩,(R u65 Z851 65),Z1818,(R u82 Z2577 82)⟩,⟨⟨Z444,Z3760,Z444,Z444⟩,Z1129,(R u120 Z2056 120),Z2797⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4002,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u82 Z1322 82),(R Z2272 u124 124),(R u121 Z3136 121)⟩,⟨(R u7 Z710 7),Z1582,Z2392,Z3352⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3632,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u82 Z910 82),Z1855,Z2637⟩,⟨⟨Z470,Z3793,Z470,Z470⟩,(R u71 Z1175 71),Z2117,Z2847⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3194⟩,⟨Z758,Z1604,(R Z2430 u103 103),Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z35,Z35⟩,Z788,Z1726,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z361 71),Z3691,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1023,(R u37 Z1910 37),(R u101 Z2734 101)⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,Z1235,Z2170,(R u121 Z2935 121)⟩,⟨⟨Z657,(R (R Z4144 u60 60) u124 124),Z657,Z657⟩,Z1498,Z2349,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z141,Z3530,Z141,Z141⟩,Z807,Z1756,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z415 65),Z3722,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,Z2011,(R u120 Z2780 120)⟩,⟨⟨Z532,Z3942,Z532,Z532⟩,(R u121 Z1277 121),Z2222,(R u121 Z3041 121)⟩,⟨Z694,Z1542,Z2372,Z3327⟩⟩,⟨⟨⟨Z247,Z3589,Z247,Z247⟩,(R u84 (R u82 Z892 82) 84),Z1828,Z2601⟩,⟨⟨Z452,Z3775,Z452,Z452⟩,(R u7 Z1141 7),(R u57 Z2067 57),Z2817⟩,⟨⟨Z574,Z4011,Z574,Z574⟩,Z1355,Z2276,(R u121 Z3143 121)⟩,⟨(R u7 Z723 7),Z1586,(R Z2406 u39 39),Z3375⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3647,(R u7 Z314 7),(R u7 Z314 7)⟩,Z932,(R Z1865 u116 116),(R Z2642 u116 116)⟩,⟨⟨Z477,Z3810,Z477,Z477⟩,(R (R Z1204 u20 20) u56 56),(R (R Z2138 u44 44) u58 58),(R u120 Z2889 120)⟩,⟨⟨(R Z621 u5 5),Z4070,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1392 u92 92),Z2329,(R (R Z3207 u122 122) u128 128)⟩,⟨Z765,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2435,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3486,(R u1 Z42 1),(R u1 Z42 1)⟩,Z795,Z1730,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3703,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,(R u37 Z1915 37),Z2748⟩,⟨⟨Z509,Z3877,Z509,Z509⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),(R u121 Z2939 121)⟩,⟨⟨(R Z676 u30 30),Z4151,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1529,Z2356,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z159,Z3563,Z159,Z159⟩,Z811,(R Z1763 u97 97),Z2544⟩,⟨⟨(R u65 Z424 65),Z3746,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1097 u18 18) u30 30),(R (R Z2034 u39 39) u56 56),Z2788⟩,⟨⟨(R Z541 u67 67),Z3953,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1288,Z2254,(R u57 Z3111 57)⟩,⟨Z699,Z1546,Z2377,Z3333⟩⟩,⟨⟨⟨Z267,Z3613,Z267,Z267⟩,(R u84 (R u82 Z901 82) 84),(R Z1839 u44 44),Z2613⟩,⟨⟨Z456,Z3782,Z456,Z456⟩,(R u71 Z1161 71),(R u57 Z2080 57),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z581,Z4025,Z581,Z581⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u37 Z2291 37),Z3158⟩,⟨(R u71 Z739 71),Z1591,Z2412,Z3386⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3656,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z945 84),(R Z1870 u116 116),Z2646⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R u84 Z1213 84),(R (R Z2143 u44 44) u58 58),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z629,(R (R Z4076 u60 60) u124 124),Z629,Z629⟩,(R (R Z1469 u30 30) u31 31),Z2335,Z3225⟩,⟨Z771,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2457 u44 44),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3505,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z799,(R Z1735 u33 33),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z370 71),Z3710,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1051,(R u101 Z1934 101),Z2762⟩,⟨⟨(R Z519 u3 3),Z3881,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1253 57),Z2203,(R u121 Z2943 121)⟩,⟨⟨Z681,(R (R Z4165 u60 60) u124 124),Z681,Z681⟩,Z1534,Z2362,Z3319⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3569,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u82 (R u65 Z843 65) 82),Z1799,(R (R Z2566 u18 18) u58 58)⟩,⟨⟨Z436,Z3756,Z436,Z436⟩,(R u82 Z1103 82),(R u120 Z2051 120),(R u120 Z2793 120)⟩,⟨⟨Z548,Z3973,Z548,Z548⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),Z2262,(R u57 Z3118 57)⟩,⟨Z703,Z1550,Z2383,Z3338⟩⟩,⟨⟨⟨Z288,Z3617,Z288,Z288⟩,(R u84 (R u82 Z905 82) 84),Z1846,(R Z2619 u59 59)⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u120 Z2837 120)⟩,⟨⟨(R Z595 u92 92),(R (R Z4031 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1381,(R u101 Z2307 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z746 71),Z1597,Z2420,Z3397⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3665,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z952 84),(R u101 Z1892 101),(R u37 Z2703 37)⟩,⟨⟨Z486,Z3833,Z486,Z486⟩,(R u120 (R u84 Z1221 84) 120),Z2154,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z638,Z4108,Z638,Z638⟩,Z1474,Z2341,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨Z775,(R (R Z1654 u92 92) u128 128),Z2462,Z3449⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486836 ok2486836)
