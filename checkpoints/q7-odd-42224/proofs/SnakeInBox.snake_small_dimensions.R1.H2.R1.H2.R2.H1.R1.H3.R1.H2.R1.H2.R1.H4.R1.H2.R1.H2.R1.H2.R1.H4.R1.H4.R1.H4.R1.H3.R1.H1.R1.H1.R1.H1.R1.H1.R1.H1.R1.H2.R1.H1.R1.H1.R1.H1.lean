import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1651213 : Store4 := (node (node (node (node (node (lf 286725) (lf 179227241021511) (lf 139650191573046) (lf 286725)) (node (lf 1253401) (lf 1826911) (lf 1253401) (lf 1253401)) (node (lf 12148056227) (lf 139104127393965) (lf 12148056227) (lf 12148056227)) (node (lf 3557064724) (lf 3211535) (lf 3557064724) (lf 3557064724))) (node (node (lf 9731907717) (lf 15906480325) (lf 2064508) (lf 9731907717)) (node (lf 12684894363) (lf 53332622835744) (lf 12684894363) (lf 12684894363)) (node (lf 127005875364007) (lf 2056419) (lf 127005875364007) (lf 127005875364007)) (node (lf 67074370453546) (lf 3326247) (lf 67074370453546) (lf 67074370453546))) (node (node (lf 14026940557) (lf 6174687252) (lf 14026940557) (lf 14026940557)) (node (lf 14966841503) (lf 1062977070778040484) (lf 14966841503) (lf 14966841503)) (node (lf 3288719403) (lf 1007707) (lf 3288719403) (lf 3288719403)) (node (lf 35738356211743) (lf 3277151) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 99516071190675) (lf 6376104027) (lf 99516071190675) (lf 99516071190675)) (node (lf 123708011454617) (lf 15638257865) (lf 123708011454617) (lf 123708011454617)) (node (lf 3691421747) (lf 69827176415294) (lf 3691421747) (lf 3691421747)) (node (lf 4362584112) (lf 138548666662936) (lf 4362584112) (lf 4362584112)))) (node (node (node (lf 1089541) (lf 15436792007) (lf 125357211287616) (lf 1089541)) (node (lf 84122774184073) (lf 69825498701855) (lf 84122774184073) (lf 84122774184073)) (node (lf 11611185285) (lf 139654017663206) (lf 11611185285) (lf 11611185285)) (node (lf 103366241058964) (lf 3326223) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 10268844169) (lf 53331750363153) (lf 10268844169) (lf 10268844169)) (node (lf 990895282853200020) (lf 1859683) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11879620745) (lf 17114783959) (lf 11879620745) (lf 11879620745)) (node (lf 12953559221) (lf 3178801) (lf 12953559221) (lf 12953559221))) (node (node (lf 1543675923) (lf 51682885648454) (lf 1543675923) (lf 1543675923)) (node (lf 35736342700049) (lf 61029808136231) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819243183) (lf 2072701) (lf 12819243183) (lf 12819243183)) (node (lf 8523341855) (lf 3211631) (lf 8523341855) (lf 8523341855))) (node (node (lf 12147925125) (lf 1810525) (lf 12147925125) (lf 12147925125)) (node (lf 6644080675) (lf 7315742763) (lf 6644080675) (lf 6644080675)) (node (lf 450611) (lf 1148553160883421374) (lf 450611) (lf 450611)) (node (lf 106115691421873) (lf 139649520484396) (lf 106115691421873) (lf 106115691421873)))) (node (node (node (lf 10000343173) (lf 7969930299079227113608) (lf 139650862661696) (lf 10000343173)) (node (lf 720660063086346376) (lf 140202833862875) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517413499013) (lf 811091) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015642742935) (lf 3195163) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 385055) (lf 745555) (lf 385055) (lf 385055)) (node (lf 4228128799) (lf 15504023779) (lf 4228128799) (lf 4228128799)) (node (lf 127554490237064) (lf 8523849851) (lf 127554490237064) (lf 127554490237064)) (node (lf 16980091061) (lf 3195211) (lf 16980091061) (lf 16980091061))) (node (node (lf 1220629) (lf 9076798002144061571222) (lf 1220629) (lf 1220629)) (node (lf 10625756950164884619280) (lf 8781695141208057757862) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1450033) (lf 8389492828) (lf 1450033) (lf 1450033)) (node (lf 106115691372703) (lf 3342703) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 47832447000599) (lf 6510321741) (lf 47832447000599) (lf 47832447000599)) (node (lf 8338730055520019054755) (lf 68726792478765) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12148170915) (lf 3227907) (lf 12148170915) (lf 12148170915)) (node (lf 106115624206496) (lf 123157382692916) (lf 106115624206496) (lf 106115624206496)))) (node (node (node (lf 11074183301) (lf 5436448837) (lf 138553498501216) (lf 11074183301)) (node (lf 972865490711134344) (lf 1843297) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12282290339) (lf 2056439) (lf 12282290339) (lf 12282290339)) (node (lf 1107986125593821334) (lf 3178785) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 5435957257) (lf 6241804309) (lf 5435957257) (lf 5435957257)) (node (lf 12819112095) (lf 486445941139456068) (lf 12819112095) (lf 12819112095)) (node (lf 128654538801323) (lf 8523833451) (lf 128654538801323) (lf 128654538801323)) (node (lf 4362592303) (lf 3342667) (lf 4362592303) (lf 4362592303))) (node (node (lf 3556974613) (lf 123709622509721) (lf 3556974613) (lf 3556974613)) (node (lf 12953329817) (lf 1908841) (lf 12953329817) (lf 12953329817)) (node (lf 12953460911) (lf 139104060407996) (lf 12953460911) (lf 12953460911)) (node (lf 140200551833775) (lf 98966247473176) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 100615985504407) (lf 12839492374438441861196) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140078338053) (lf 139104127639781) (lf 29140078338053) (lf 29140078338053)) (node (lf 3557179428) (lf 3326211) (lf 3557179428) (lf 3557179428)) (node (lf 112163609419908) (lf 105565330604086) (lf 112163609419908) (lf 112163609419908))))) (node (node (node (node (lf 141839281831940) (lf 179227241136199) (lf 109964048269376) (lf 141839281831940)) (node (lf 18143619768341) (lf 69825498701915) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369281699) (lf 1957999) (lf 15369281699) (lf 15369281699)) (node (lf 103366241173668) (lf 3244303) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 10268778629) (lf 14832738445) (lf 2080894) (lf 10268778629)) (node (lf 14832607381) (lf 53332488618016) (lf 14832607381) (lf 14832607381)) (node (lf 11879637157) (lf 2056403) (lf 11879637157) (lf 11879637157)) (node (lf 67074370453530) (lf 3244331) (lf 67074370453530) (lf 67074370453530))) (node (node (lf 10805715081) (lf 5503483924) (lf 10805715081) (lf 10805715081)) (node (lf 1318945) (lf 1044961022799544484) (lf 1318945) (lf 1318945)) (node (lf 3288719399) (lf 17114833147) (lf 3288719399) (lf 3288719399)) (node (lf 69823350956087) (lf 3318163) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 12147925139) (lf 6241869851) (lf 12147925139) (lf 12147925139)) (node (lf 1335331) (lf 15638241481) (lf 1335331) (lf 1335331)) (node (lf 434227) (lf 69826371108926) (lf 434227) (lf 434227)) (node (lf 4362584096) (lf 105564659515436) (lf 4362584096) (lf 4362584096)))) (node (node (node (lf 2483200005) (lf 360328107062231048) (lf 126456722931776) (lf 2483200005)) (node (lf 119307280507029) (lf 69825364418591) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148056197) (lf 1007715) (lf 12148056197) (lf 12148056197)) (node (lf 34088551858214) (lf 3195157) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 13490135177) (lf 123709085524113) (lf 13490135177) (lf 13490135177)) (node (lf 990895282853150860) (lf 7181475939) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15637815433) (lf 17114783927) (lf 15637815433) (lf 15637815433)) (node (lf 12953559213) (lf 3350935) (lf 12953559213) (lf 12953559213))) (node (node (lf 1812111379) (lf 51682885648406) (lf 1812111379) (lf 1812111379)) (node (lf 53330676293657) (lf 468430992672604198) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226791) (lf 8389607532) (lf 12819226791) (lf 12819226791)) (node (lf 69823216672815) (lf 3244399) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1237015) (lf 6510321755) (lf 1237015) (lf 1237015)) (node (lf 2886000675) (lf 7449960491) (lf 2886000675) (lf 2886000675)) (node (lf 3691405347) (lf 9408965512754617893054) (lf 3691405347) (lf 3691405347)) (node (lf 869299194305052832) (lf 100067638165556) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 11074084997) (lf 181426532859980) (lf 1638472) (lf 11074084997)) (node (lf 7969714099905612644488) (lf 140202833862871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1368103) (lf 811059) (lf 1368103) (lf 1368103)) (node (lf 855784546461073558) (lf 3244315) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 148437157003280) (lf 679955) (lf 148437157003280) (lf 148437157003280)) (node (lf 6375612447) (lf 15369789603) (lf 6375612447) (lf 6375612447)) (node (lf 127555161342088) (lf 8389615723) (lf 127555161342088) (lf 127555161342088)) (node (lf 16980091053) (lf 3244363) (lf 16980091053) (lf 16980091053))) (node (node (lf 1677893651) (lf 9076770979996205891734) (lf 1677893651) (lf 1677893651)) (node (lf 10805829785) (lf 9076843046387410583718) (lf 10805829785) (lf 10805829785)) (node (lf 35737416622125) (lf 139105000063196) (lf 35737416622125) (lf 35737416622125)) (node (lf 140200686117047) (lf 3252619) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 47832447049751) (lf 8389402717) (lf 47832447049751) (lf 47832447049751)) (node (lf 1351717) (lf 68726792429613) (lf 1351717) (lf 1351717)) (node (lf 12148170899) (lf 3252619) (lf 12148170899) (lf 12148170899)) (node (lf 106115489988768) (lf 1474612) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 1122313) (lf 6241755205) (lf 139653010145376) (lf 1122313)) (node (lf 972865490711117960) (lf 53332690051105) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12282355879) (lf 2023651) (lf 12282355879) (lf 12282355879)) (node (lf 1107989974220062870) (lf 3178789) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 3288604689) (lf 5570600981) (lf 3288604689) (lf 3288604689)) (node (lf 10671579287) (lf 486445941139456036) (lf 10671579287) (lf 10671579287)) (node (lf 26941055131685) (lf 8523833435) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362592287) (lf 3178845) (lf 4362592287) (lf 4362592287))) (node (node (lf 3556941829) (lf 119311441666201) (lf 3556941829) (lf 3556941829)) (node (lf 15100813465) (lf 7047274569) (lf 15100813465) (lf 15100813465)) (node (lf 12953460909) (lf 2089087) (lf 12953460909) (lf 12953460909)) (node (lf 140200551833759) (lf 105563317338136) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 118209782161559) (lf 16980353243) (lf 118209782161559) (lf 118209782161559)) (node (lf 55528894341157) (lf 139104127639725) (lf 55528894341157) (lf 55528894341157)) (node (lf 3557179412) (lf 3350935) (lf 3557179412) (lf 3557179412)) (node (lf 125358017388676) (lf 123157516910646) (lf 125358017388676) (lf 125358017388676))))) (node (node (node (node (lf 1335429) (lf 14362935495) (lf 117660629778496) (lf 1335429)) (node (lf 17593863946260) (lf 69825498701911) (lf 17593863946260) (lf 17593863946260)) (node (lf 125906229436579) (lf 69826438324271) (lf 125906229436579) (lf 125906229436579)) (node (lf 103366241173652) (lf 3260687) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 110511187370117) (lf 53331750395977) (lf 139654889193596) (lf 110511187370117)) (node (lf 846764701211852940) (lf 1013431976714698912) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11208532105) (lf 1859763) (lf 11208532105) (lf 11208532105)) (node (lf 67073565081626) (lf 3260715) (lf 67073565081626) (lf 67073565081626))) (node (node (lf 11879587985) (lf 6174572564) (lf 11879587985) (lf 11879587985)) (node (lf 35736342749209) (lf 1062975421309026468) (lf 35736342749209) (lf 35736342749209)) (node (lf 7449485359) (lf 16980599019) (lf 7449485359) (lf 7449485359)) (node (lf 4228309023) (lf 3342687) (lf 4228309023) (lf 4228309023))) (node (node (lf 10268876933) (lf 6376087579) (lf 10268876933) (lf 10268876933)) (node (lf 2617548835) (lf 128108541542600) (lf 2617548835) (lf 2617548835)) (node (lf 3557187619) (lf 1148555360443547838) (lf 3557187619) (lf 3557187619)) (node (lf 35738289045536) (lf 123156845821996) (lf 35738289045536) (lf 35738289045536)))) (node (node (node (lf 4630683653) (lf 468418346611146760) (lf 1572928) (lf 4630683653)) (node (lf 88520954929289) (lf 12913153249393756520478) (lf 88520954929289) (lf 88520954929289)) (node (lf 15369412773) (lf 1007699) (lf 15369412773) (lf 15369412773)) (node (lf 34088551858198) (lf 3211543) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 918828891648401540) (lf 123159329734800) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2214846491) (lf 6778806307) (lf 2214846491) (lf 2214846491)) (node (lf 96768164659336) (lf 16577781943) (lf 96768164659336) (lf 96768164659336)) (node (lf 16980123837) (lf 3211591) (lf 16980123837) (lf 16980123837))) (node (node (lf 1812127763) (lf 51682885550102) (lf 1812127763) (lf 1812127763)) (node (lf 53330676293649) (lf 131407143297191) (lf 53330676293649) (lf 53330676293649)) (node (lf 16040583343) (lf 8389607516) (lf 16040583343) (lf 16040583343)) (node (lf 69823216672799) (lf 3285391) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 30238247673875) (lf 68725987057755) (lf 30238247673875) (lf 30238247673875)) (node (lf 11476967587) (lf 16040960235) (lf 11476967587) (lf 11476967587)) (node (lf 417827) (lf 3162371) (lf 417827) (lf 417827)) (node (lf 106115624304816) (lf 105565196386356) (lf 106115624304816) (lf 106115624304816)))) (node (node (node (lf 13221568645) (lf 1925325) (lf 1753174) (lf 13221568645)) (node (lf 972865490711134356) (lf 140202833862815) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 30239724199971) (lf 679987) (lf 30239724199971) (lf 30239724199971)) (node (lf 1107989974220161190) (lf 3277083) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 11678236816) (lf 14698602707) (lf 11678236816) (lf 11678236816)) (node (lf 6375596055) (lf 1876069) (lf 6375596055) (lf 6375596055)) (node (lf 3020251171) (lf 8389615707) (lf 3020251171) (lf 3020251171)) (node (lf 1564735) (lf 3260747) (lf 1564735) (lf 1564735))) (node (node (lf 3556941843) (lf 9076798002144061472918) (lf 3556941843) (lf 3556941843)) (node (lf 106113677910169) (lf 9076870068535266164902) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737416605713) (lf 139105000063164) (lf 35737416605713) (lf 35737416605713)) (node (lf 140200686117039) (lf 3187075) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10256777031044749778962) (lf 68725987057741) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 29140078338083) (lf 68726792233005) (lf 29140078338083) (lf 29140078338083)) (node (lf 12282388643) (lf 3260675) (lf 12282388643) (lf 12282388643)) (node (lf 5167980613) (lf 138550545711156) (lf 5167980613) (lf 5167980613)))) (node (node (node (lf 1188963496839159812) (lf 7315497029) (lf 1867876) (lf 1188963496839159812)) (node (lf 1269787) (lf 53332622934096) (lf 1269787) (lf 1269787)) (node (lf 15503646887) (lf 2023635) (lf 15503646887) (lf 15503646887)) (node (lf 9076653868811560468630) (lf 3227943) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 5436088337) (lf 6241689621) (lf 5436088337) (lf 5436088337)) (node (lf 12819095707) (lf 468429893160960036) (lf 12819095707) (lf 12819095707)) (node (lf 59926672416811) (lf 1040507) (lf 59926672416811) (lf 59926672416811)) (node (lf 8523358271) (lf 3277149) (lf 8523358271) (lf 8523358271))) (node (node (lf 10182836929063844724740) (lf 123709622395033) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15101075617) (lf 7047258185) (lf 15101075617) (lf 15101075617)) (node (lf 12953460881) (lf 69827176546398) (lf 12953460881) (lf 12953460881)) (node (lf 1581121) (lf 123155503644696) (lf 1581121) (lf 1581121))) (node (node (lf 118209782145171) (lf 16980386013) (lf 118209782145171) (lf 118209782145171)) (node (lf 55528894275589) (lf 139104127590605) (lf 55528894275589) (lf 55528894275589)) (node (lf 29140413874196) (lf 3178761) (lf 29140413874196) (lf 29140413874196)) (node (lf 1630279) (lf 1490998) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 10872832132) (lf 15436677319) (lf 123158187999296) (lf 10872832132)) (node (lf 88520954929301) (lf 53332690001951) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148121765) (lf 1648378493627318318) (lf 12148121765) (lf 12148121765)) (node (lf 99517749035156) (lf 3293455) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 13490004101) (lf 53331750395921) (lf 13490004101) (lf 13490004101)) (node (lf 990879889287708812) (lf 1013430876934635680) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11879637129) (lf 1728691) (lf 11879637129) (lf 11879637129)) (node (lf 549473242755448858) (lf 3309867) (lf 549473242755448858) (lf 549473242755448858))) (node (node (lf 7674638256168252833928) (lf 1761367) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 53330676293663) (lf 1892455) (lf 53330676293663) (lf 53330676293663)) (node (lf 7449468967) (lf 16980599003) (lf 7449468967) (lf 7449468967)) (node (lf 8523341879) (lf 3309933) (lf 8523341879) (lf 8523341879))) (node (node (lf 12147957909) (lf 14967070875) (lf 12147957909) (lf 12147957909)) (node (lf 2885984291) (lf 7315742819) (lf 2885984291) (lf 2885984291)) (node (lf 3557187603) (lf 1148555359906676926) (lf 3557187603) (lf 3557187603)) (node (lf 4362469408) (lf 1409068) (lf 4362469408) (lf 4362469408)))) (node (node (node (lf 4630814725) (lf 128107668971721) (lf 138551351017536) (lf 4630814725)) (node (lf 119307817394327) (lf 12913288357932669026334) (lf 119307817394327) (lf 119307817394327)) (node (lf 15369281669) (lf 1007667) (lf 15369281669) (lf 15369281669)) (node (lf 34088551759894) (lf 3277079) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 253969) (lf 712787) (lf 253969) (lf 253969)) (node (lf 2214846487) (lf 7181459491) (lf 2214846487) (lf 2214846487)) (node (lf 127555161342116) (lf 16577650871) (lf 127555161342116) (lf 127555161342116)) (node (lf 12685058221) (lf 3227975) (lf 12685058221) (lf 12685058221))) (node (node (lf 7748434236364146507923) (lf 8191327264458147414166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 10625612834976808763408) (lf 9076870068535266394278) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8781505959783715651750) (lf 68727664902236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 106115691372719) (lf 3309935) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 30238650343447) (lf 8389369947) (lf 30238650343447) (lf 30238650343447)) (node (lf 12013838499) (lf 1941613) (lf 12013838499) (lf 12013838499)) (node (lf 12282405043) (lf 3195139) (lf 12282405043) (lf 12282405043)) (node (lf 106115624304800) (lf 117659824472116) (lf 106115624304800) (lf 106115624304800)))) (node (node (node (lf 11074117765) (lf 15705260236) (lf 1835104) (lf 11074117765)) (node (lf 972861642219094152) (lf 1144037465621479582) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1324114368627269666) (lf 67076786634802) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1107989974220161174) (lf 3326235) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 2214731785) (lf 14430134419) (lf 2214731785) (lf 2214731785)) (node (lf 6375858207) (lf 59930162274341) (lf 6375858207) (lf 6375858207)) (node (lf 10994736874783114616866) (lf 1024123) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 4362592311) (lf 3293515) (lf 4362592311) (lf 4362592311))) (node (node (lf 1677893637) (lf 9076798001593970114710) (lf 1677893637) (lf 1677893637)) (node (lf 10805780625) (lf 9076870067985174806694) (lf 10805780625) (lf 10805780625)) (node (lf 1369121227842879504) (lf 139104999932092) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 140200686117023) (lf 3219847) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 100615582834835) (lf 8389369933) (lf 100615582834835) (lf 100615582834835)) (node (lf 55528894275619) (lf 13429720636300764741676) (lf 55528894275619) (lf 55528894275619)) (node (lf 12282388627) (lf 3285391) (lf 12282388627) (lf 12282388627)) (node (lf 6778593349) (lf 139650057355316) (lf 6778593349) (lf 6778593349)))) (node (node (node (lf 84122371432581) (lf 7315628109) (lf 1884262) (lf 84122371432581)) (node (lf 1270064574955216914) (lf 53332622934048) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 127005875298467) (lf 2023603) (lf 127005875298467) (lf 127005875298467)) (node (lf 34088216248346) (lf 3309863) (lf 34088216248346) (lf 34088216248346))) (node (node (lf 5436219409) (lf 6174687300) (lf 5436219409) (lf 5436219409)) (node (lf 14966579355) (lf 486445941139210276) (lf 14966579355) (lf 14966579355)) (node (lf 59926403964965) (lf 1007723) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356211759) (lf 3211615) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 10268876947) (lf 123159866687688) (lf 10268876947) (lf 10268876947)) (node (lf 106113677861009) (lf 15638257893) (lf 106113677861009) (lf 106113677861009)) (node (lf 1466419) (lf 69827176546366) (lf 1466419) (lf 1466419)) (node (lf 35738356162593) (lf 1245208) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 118209782210711) (lf 16980353229) (lf 118209782210711) (lf 118209782210711)) (node (lf 10773348923200854310916) (lf 139104127590573) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 29140413874196) (lf 3162383) (lf 29140413874196) (lf 29140413874196)) (node (lf 56630687899719) (lf 138550679928886) (lf 56630687899719) (lf 56630687899719))))))
set_option maxRecDepth 524288 in
private def p1651213 : Prog := (q (q (ReplayFast.packedGroup 6 0x1202126c06b0499039e0b181c9086a10ec0de833d0346002c0f081e30096039a25bc15508810f1e0db81e0867f05840e1818a834b09f41a18356827f058c0d28179027e0d2a190c171067d09ee190836484ab09ec1ab40d184aa0342013c273094900560138014866b0cd41e3412f865604ba0e6c1cd07cd0f0619783c085f70cbc25b41cd85f6073225dc1e103ce06e40668374897306a41bb42b1823a0cb4158402785c6009a158c2df056112de11b807d04ad07661428467061a0922097c11b03b20652009c12f002604ca1dac175076912d60c281018202042c19f445182e21142259c1b106ef0edc2318171000e0ddc0858188895f09a417e428986060b420e5c1cb07020a241b041df835e0622073c0cd03be06840738141086d047e0ba811f033112460ba8006878305dc248431f821e040c0034193863e064a0cdc2ab078105760ae815906d200d403c819a877f03ec1798179061e0d2a090c32d02410d3e03c809884470e6c1ba40f7823a0cb40ca40a581ee0dca016c0a9014a088c016403981b207ca01bc039006e0a8215cc0e502f10a3e19982f10695094e1df828e849f09b419a834c846b07840f381c1037e03342204131846a0ae2008c011003204c211ac30b069d03061278253046a0c9c06084ae88e30ce4238449b845e092223cc47b031511c619d844085a7019c0c2407180e2126c18a824a85630ac416941c18382119606381e282fb03f40be444f82c2070c0c6444d87160eca090c369032a065c090848287b705d40bb800687af070c1b043c784de0d3210bc273069902d605780b5053d02b60dd81e3015a068a037c16900de085a1e0c3b3055a0dca1dec1c706bd0bde17b8213078d0eee06481e6868306bc1f3433f82e6001a180c30d067e0d0412183b8842f07140c641cd8602085a0e5c1cd03960e02130c261048209e6121827880c7018c1bbc069000d090e120821b048509e61bb83bd04f10a36130837f06de0eec1e0828d045e113c120821b04f10f5606281bb03c509861188261048102c605880b306c1072619e828903910f4e0de8360879f06d40f541c983920d8217ec1b106ad0be617e82f9042d0f2619e8466845309ac13883b8844b08a411283c8879b0dd41c5820087930a0c1448440878b08cc1204395813e0e5409b43c380660f3c18343b782e611921d7c04d013e113403a42c385020a7a160c28106c9088616182c1044207e21d5c331052e078c0f0834d01660984146803b06f60f120adc15b03d5011e0b2816706e500860108046874305840c642d582c2062a168c2d106360b521cec3ab07410e5e1d5839684270f0c1094033878600ca001c3cd00050e6e1e9839c87170f4c1d7438787ae11c20a4c3d702910e0e1eb838a86ff0f541bf4213876e084a019c38700650dfe1bf803286eb0e0c019400386ea000a1c2c16908f10dbe1c2803282930dbc0014045808a05221b6c3db059b016421d40ff800603fc1b683d5073503a61b5827704de058c0bd805b00aa08e4074419d859a0672074c33702c60c5c1a5817901d20b9c217439384e60daa1b8c09f00060dc41c943b184260c1c1d883d7079112c60118098895f0cbc03f8196895b01ec12743998052024211dc23b047d095612a8032819f00cc067825586fe0f541cc424f849e0c7412a4385879a0e1211dc31104760af2255c197032a01e423044538056026a1b4c1d1039e00d21b3c15d08a5076e0ec81db00690c661b4831906cd12a61a684a7861a08fa242c2f30839009e0138484894b0cc41a6429786620d8211ac25304aa08d414b44a3836e10021dcc3b90425052e02c817a817306640cb814b017112860c98125030d127e0b78186893b0c341204183835e060a24dc07103190e061c08032893301ac0da819687670ecc1094497845e08fa225c44b057909160fb8244892b06d40ca449381f610d2248c07d03310d0e1a18422891f023409643b5823206521bbc21306ee0ed200ac10f002912360b78198802b04c416082c3044200540fc448b80f6066215dc2bb06160d2a244c0590301121e06f815d03e112160878130890701e401a426784120b8410240bf817e099c14b4481845e092a23fc17b062a090a23ec33d034111ee187836088f3071c0c64477861e0d3223ac32f032d11ce15982c088e30ec4109446f85c2102a236c16f030911ae0b1817e88d30a4c194836488cf0a141b0446580c60612231c1850306018c2154461823600d222fc11d02610d4e1a1835288bb01840c3445b86620bcc1a5436b866e0d32166c2cd06d5116608c81750331115608d8455039e0c7e18f819a88af04640ba81928293052405cc0b9006911560e7819288a7056401a44518202060a227c22f048511361c6839187ae0e42225c311048511260b980610309111e1f3815b0819111617f8354874b04340c44395872a0f341d24443838e0d82220c03304260e041eb83b0887f070c0f0438985620b7c167437b80660dec1c4443d81f605e221dc16302f510e606581e2886f000c019836f07ae0e021b9c00306e30dcc1b8443582c605e2219c16102f110c60b0817a885f000c109837107a60eca1bcc00306f60de2216c33706950ea601d81578066055c1bf83d5075110ae080810b000d0c4e189818a885309ec13fc27f042d0a1e03982870382109e12583150319) (q (ReplayFast.packedGroup 6 0xfec0e1802f01920314029800d06be0d841468147060a062c18a8260801b0c3c186805d0316090c006836280a7015c0298083031a063c187816b06be051c21b402f805e0fea060c16f08c502fe13c849c8173082c10682db040502d604483f10163028406584c28143000c04483d90162000c1ec81b107b212d405040b18362114403140a183120f62044c00301120db204bc28f096d022e1188233013d009e01383e08113000c07382cd07b90176186833904c1012619d828306c1010e03381de8007000c20d841101121094021840101160fdc04b827504da01740d783e900920f1a04bc00301120dac212404982a600fe0e0828f096e08d2005c00b0742012401f40898006022c04483f68117000c208841b008610040b0817b038210cc02d8055036e00fe0f081e305aa00ec0a184be8007000c01f840700860fec20c8331038602041af843f00eb078c01d81450162034201fc003007e02241f8404b82e6117201fc003080e010c1fd81c301020e8419f81e103c6050c01d80af01a100360a384708007000c021824501ce0204013800c807b012c04f400d87fe070c006402f8386078a001c02f017200bc0a881c701020b541d08003050a0864233807306c6065c05f82c90672051c20182d9081600f416f822908120e7405080e5022d000e1d082d5010200fc03a83e302c2093420480d30116000a03ac161057100fe0c28404805f05440e18081005e00360f18075018e033419e816907ae0a6c006402f82a2020401f81c3005d00fe03a816102f6016c01f407583860a1403a8478801b062c006818c811701540bd407583860a1408f8097050e08641b180cd03fe051c045403f83860cfc22780c1016a01d4001838f022a0dbc06681e5007e0a8a069c05b02f902e604483ec812f070c142809704320d8c23d82c9031502260d8805d80ce00c61698101031100be0f1829b011100360068241061a034c1af838f028e0dba006c04900ea0e341c7838306de01740a3800d0171000e1bc800302920e3c03a8031005e02d40e583390451065e14282d506c602fc164846e817f0a1416a8363017e0b24205418582c20e84123808102f605e402d805501ea000c1c781c900e90546021815109660faa0a8c0e707f1011e02380f502f1044603183b70222062208fc28503860f5c187830d06720cec0c5828704920d8c15081470592035e18383b107a2089c1bd40d3845e08cc03a40c180aa0f1205fc2d504320a241b140b9894e0d7a01ec29f007a0a72050c1f7057e08ec15e821f04d60c2c15582ad06260ecc1af81470736045a04bc21908ce080419c833b03b20eb4138838681170f5c1b183390785022619e83d68087010c211404f80ee001a021c04302de022c044831d017e018403b804f012a02840c24089812e00a4021816f01160224030807701720252044c0970112010a05fc067023d0226011816f000e116404480be812f022c021816f00ce025c05f4043882e022c060804304ae0542021c08b0816010c2028285064a0a140cb84030056026406b80d3046e06d41e4404381160cbc02140cf85be0c7c22f40c1811603040678257823a0cb403d83c105ae116416780068087010c02f82568183030419780ce81830304015808b012e033c12bc07b00861164258409780ee017c04b419785b607fc0cb424d85fe06cc12640c18116081c06080ce849b11141ac8345068e09fa0cbc24d032d030603d80c080870cbc03d80c10086025c103802507b5010e197807b012e025402180b8848b009c207408b8846022c20b419580be001a08fc16f017f10ac0c3408b8116047c0ca8281050a1014197807b04b61164103825705f60c9c05f8006832b047c0ca806b00f61204202419784920c341888361098a0b2a0cac11f032a101412f802b079206d422b819302360f4c003805f048906561978459032a06d40c98197023605dc1f7c00707a7008c032824486bb00a406b8090864b01ac2404245812201160698044817f019405f40cf819e0a1407383ee823f06f408f825b032a0a1420a423788c2064a0cac33d06c1047e045825f00f6047c02f806509220cbc0cc8119000d047e12f807b065e081c05f832704ae0a04067c33d07a502fe03d832f033208dc05f8119048900f601e80ce81170cb408f811d091a01dc215832d023a1234045849e82230444003411f823e10320a8c405067a065208fc3f302a2047c12f4195850a0474196846706ba06d41818195064a099a0a8c11d065a00ac170845f026603cc0a8817903c2057c24a411f823a0cb403d83c105ae066408f81b502be078c0bd80c300a209160488023000d0866142849a83b30a1423381d9092e0a7419c833b04020864226411f865a047a11dc1f70476091211bc08f046d132602f84b180ca001a11bc0d7017102fe11b807d009e02fc17d4015864a047400a83da803f019400f80d70125004608e801107b606620aec11d02b912ae08e815d02650b5e08e819281ab037c06a8034808b035c01a401383b612aa008c023023a064c0cc801300220114048401585be0052167c0230962025c022801902590a2608981fd0511099e16b8267059d004e08e801307b5131e20e82dd082502160288084898b044c0da8192898706f40f143bd867a0ef20adc0d902b513060ff8248897f039421b44bd850a) (ReplayFast.packedGroup 6 0x57403a802f00820394059843500ba03d41b98071097501061f381b3008207341aa404187ce06cc12a402f8846035c09c8041027e00bc0d9849307cd00be0178352808304e406b842300820d94195800b07f901060da81e303c2030c0a8800b07fa076c0208163087610d402881b3014e0f9c04e813b033d035e09c835680e7050c0a5407182aa054c1ba406d80d60e8201bc14508a500ce0ac80d48003071c000401d884206c41f9400180e20a14213846706c611ec039830d06760ce4181818b0492044c0a381fd059203c406b82d9053a00dc1bf803300da11c41be839f0436083400e8001022d00de142846706760d8c19c842700e611ec0c58147061a092416480d7053a044c18181fd01e20b640b28037041a086c1d84165850a119c1b1830d06720924100838b02c902d607081f080c3019c0b4404780c201dc05a402781660cd41a684a906a211dc199821d02f2011c01340cf802201dc067400b836e002a0b4c0db0135059e0eb836680bb06ec232403b82d206dc1e381e30076017208ac0fd022905961e58306822b040408a415d80ea0d0a025c10d0095055e14c822c82a30a9420b414b854e105a070c0e1082d052612c8416828b097420b41438456105a0a0c295082d04fe1488416827b0a4c20b40db81b6105a09cc27d082d037606e841681ff10d42168027804e0bda06fc0d50236123c22a400b82c210cc0bd800b0319010e06f8042816b05bc22a80b501aa0da4250809081a303fc01580d0826b058c023409981aa0262090c36903e102be03c8192801702bc005411f8892001a069c33706960dac066826301a503de07b841e823b0ac420f40cf819e107a05fc0bf083d04561c4841e802b005420f40c7818e107a068c0d1083d0046008841e8223099c20f410b8242107a080c11d083d03fe170841e81fb0cb420f40f185a2107a065c2c7061103261638208818b0b1c17240c1858e081a057c0af03c502e60fa80b8808f05ec02d8055008d023e06c802b04b6026a037c0d5011e1152023c04700dd009e01383b2807306b401c40ad867a110a052c31b04f5027e0ac81ec811707cc0f781d106cd01d60018074810b05bc0c380670856020e03b817706ba004a02bc337036e05a41e381e30316068405681430076088c02b407d8876058c1a6821f00fa08e4173831680fb02cc088406f851e041c19a83b280db092c1248073079901a60fb82dd0896015402d800f0475018e17982ba80bb0cdc1a581a1015a07840a0813d02ad014e0df815303c1009e07e80a4801f09c4135823d0201000e001800f022a000c0078027084a0214085841a804f003c0018115001e000c02980c1035e0fa40138063018a0172007c2cd001d016621883fc801f0fcc00780270872105a017c2f90839003e001810b005e003c16683f4801f00bc01383f300b2052c0f0830f02ca059c0f180c50192122423f834b00fa003c15b80fe80c7009c0f1402f80da014c21081af06820cdc0b7812f06960bbc242810d030e01a40318119005e0acc17182c501e207e410a813880a7014c1fe406d8182032c1ff805382d2009c0c6818b00de078c0f0806d0106050c064805306f60e4418081a3013e022c131824081970ff40b48337004e01bc0c6818b034606840f08335069601b40a180eb05d204f41ca4085804e10e203ec335020e0a3c0a9844080bb0784083833500b9009e03e8003022a01f40018027084a06c406084a280fb0b3403e811f07e6032c195800306860212065c1b5027e06dc001834307f6032c257829f050204d418c413f8006042a09ac1b105fa0d541768428821706c40d24085836a02141608480810b05bc24c407d882a047c1f981b500060d0c03e80cb010901f60da81b700fa04d2042c469082d01f60b7832908ea0ed4035807d000e042c0428186826b000c1a1846906520fec0658365095e0b0a08fc0270841045616683f6804f0b3401383f282230cd42174027800604440dc81bb036e10040b78003066e0cd41a68277023e009c1f44111836a04540dc81bb066e04d4064832b06f60cd41a580d3022104d60f3833706560d3413b833500ba04461f38341076a044208fc28f00ba0eec2204115836e0ff2083c277020b0bd41a840038006025a080c19b0579000e00180b1859a0fca001c1bd03c2000c0f180c5053202c2073c16d026a11f2058c03b06920cf40d8835f028a02c4028808308da0e141fe40b181620a341b040e580b603e40c04047808e0dca03ac1bd00060a640f0833d00ea0d7a038c28500e1034e17a82f1077102260f181e100760222068c32d0955033619b813e80230cb400840138656004a058c3310161031e195819c80230b7c00840bf865a057205ac0df073102ce02a816702f501fe03f8034812f10840de833106be000c14c809703c205141d54097894a09bc13b8331052e0d7c0f081e30516051404b83a881630ce419d830d017d0286197848a80a7031402940898166034202bc0eb022d010e014809a801b041c0214003801a015c1ad81dd01120fc400181b10831000e00681dd06b6000c1ee808907e2015c0de81af07ca129413b826f03c20f5402ec153012d015e006835b03ba02241bb83f080a703241c0402f820a11ca013c107030500361ad81dd000600340de8439004d003605a81b10162028405a83490182))) (q (ReplayFast.packedGroup 5 0x6a420680750076108c1fe83210025009e0d5815a80330ad400c8095013601ac011802b098e104c0fb802f07fa0014206800b004d00be0fb80270016103403480fb07ce111c1d081ab079d009e1f9800d07ce009413982f3026100961f9801d0043114408f401981b20114206800b00ea0fcc211800d07ce00641fe8017003f0074018401982de04ba00bc24f00a600fc13a8104802b005406a81d5013d00560f7816703e5004619e8161070a068c0738361039205e4026826501f20dc2007c06d012100261c38252800b0014013801102520234007400580220084002807b065e0f040198459002900160088017006a01dc0028009002b00640034009802e036404d4005803e005c00480c9004201541b38011000a03b40778103004a00bc00a8043039e04bc0a780cb042a07ec0ab8210805f008402a8367003e005c01a806b010e07c40e98423097a1052012c02100aa0d9c099801102060314004401f804201541b38133002200240128103018a005c070809b003e022c1b480a300e50096008801701c2026c00c804f0069005e012801700ee00cc028804700810096008810300de008402a836702660024062814503e206d40e9802f0829005e037802100aa0d9c09980090022001c090810f002e083c06240218022048c08d80d5004a06440f84017802e0082012c025006501560e880ae80830044079846b07e500d622a80988067115406a8090804f0044092802906d2064a012c119099100460128011004e00cc048811902360f4c0ca4033802200940148127024100be1e48422804f004408d802680230094045801106ce07a4057402780f206442438034804b00cc06f401f83e20d3c1b3401581aa010c2418094801303440044011825a037c007c0290241002607e8101017e005420a800901ee042c0cc81b503a600a403b8423025a0cf4215835f07e60c0c0b18111055208bc18b40098826004400a8205023a107420a80bf0202057c0b7817702ea0fcc0038009004604b40798019002e04241f3806302fe108411781f700aa08fc134800f035a037405540158202028403d83c102ea11541f74011898e0b6c08e80cf022a004400a80f7040a00a40a6807e801700bc2108135005e025c211800b07fa0cac210800307be0e4c0138415029204f403d82510646000c1ef800b07fa009c20a807b005e025c211832b08420e4c0a4813d04a20c9c256805d01b6016c00380650126007c01281db0182031a013c02f08420cdc0b1822f02f6009c020805504ee09bc18b82af01fd017601780970846000c1ef805f0105016e017842101c6010619b816302f6016c03e842c805f) (q (ReplayFast.packedGroup 4 0x1c20680d9001a10840d68001027200e40f780a9017a0d9a000c00d0842001c20681ad002a108c00283fd001200040e380108003001c206800507fa00340048421035a00542118001082a023c209816101b202041f3815b036a003c1d082d50092006c19e83bd039202b40a383af034e03ac1758225026e0e8c1d3838b0172084a006c00d01d20fca006c007081a00340d483e7074a1214216400780160fcc00683e70012001c009801707f9004e005800907e600341f38013021a10ac20e808308b6108a009c00b093e0fca003c00b00120d241f98007012e0ff404284228013007c1f94007800e052420a822f01b600dc209800b07e600341f380810692025c0298335020e0a3c00484c100ad002604480b70011001e009841d00320fcc025810d030e06240b8801d066e001c10b802300c10066009841d0016103406c8043012a026c005840d004601ac00c81ad035610841f3802b0016103400283fd00460e841c281b5038a108c01080b506ce04ac0948141014a0882010c059049e034c066839700790066005840d000a0ff403580d9074206d401381eb005a02ec1b340138032036c04a806b0026002c206800507fa0584010843d07ce0e840da815a8043002c20681ad035610841df83e68027006406d809b0052008c1f980250042) (ReplayFast.packedGroup 1 0x107be02c400083df000612e420640018002019c1f980510016103400280588003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1651213 : (runProg 5 (evenMask 217) (s1651213,get4 s1651213 0) p1651213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h106 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u29 := (R (R (R Z4061 u56 56) u93 93) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1651213 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z4049,(R u1 Z6 1)⟩,⟨Z546,Z2382,Z546,Z546⟩,⟨(R u84 Z892 84),Z2799,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3384,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u84 Z179 84),(R u101 Z1937 101),(R (R Z4163 u56 56) u120 120),(R u84 Z179 84)⟩,⟨(R u78 Z681 78),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z961,(R u121 Z2939 121),Z961,Z961⟩,⟨(R (R (R u29 Z1469 29) u30 30) u157 157),Z3506,(R (R (R u29 Z1469 29) u30 30) u157 157),(R (R (R u29 Z1469 29) u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z751 71),(R Z2589 u122 122),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1132 7),(R u57 (R u29 Z3124 29) 57),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1559,Z3754,Z1559,Z1559⟩⟩,⟨⟨Z469,(R u37 Z2278 37),Z469,Z469⟩,⟨Z803,(R u84 Z2683 84),Z803,Z803⟩,⟨(R u57 Z1239 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3958,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1817 u67 67) u97 97) u103 103),Z4073,Z35⟩,⟨Z574,Z2392,Z574,Z574⟩,⟨(R u84 Z902 84),(R (R Z2853 u103 103) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3390,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u84 Z184 84),Z2029,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u78 Z701 78),Z2488,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u84 Z1008 84),(R u121 Z3037 121),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u78 Z1538 78),Z3545,(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z775,Z2613,Z775,Z775⟩,⟨(R u71 Z1163 71),Z3158,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u29 Z1569 29),Z3820,(R u29 Z1569 29),(R u29 Z1569 29)⟩⟩,⟨⟨(R u78 Z483 78),Z2329,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u1 Z821 1),(R u37 Z2710 37),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z3262 u128 128),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z1634,Z4016,Z1634,Z1634⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1866,Z4078,(R u65 Z63 65)⟩,⟨(R Z593 u92 92),Z2411,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z907,(R u57 Z2926 57),Z907,Z907⟩,⟨Z1384,Z3443,Z1384,Z1384⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u42 Z2070 42) 57),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z713 7),(R u121 Z2516 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u57 Z3106 57),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u78 Z1545 78),Z3663,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨Z440,Z2219,Z440,Z440⟩,⟨(R Z780 u14 14),Z2643,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1182,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1182,Z1182⟩,⟨Z1585,Z3825,Z1585,Z1585⟩⟩,⟨⟨Z503,(R u42 Z2340 42),Z503,Z503⟩,⟨Z859,Z2762,Z859,Z859⟩,⟨(R u121 Z1270 121),Z3321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1657 u92 92) u128 128),Z4027,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1906 37),Z4151,(R u65 Z69 65)⟩,⟨(R Z597 u92 92),Z2435,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u84 Z945 84),(R u121 Z2935 121),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1391 u92 92),Z3469,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R u42 Z2124 42),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z739 71),(R (R Z2562 u58 58) u178 178),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1073 u69 69) u93 93),(R u57 Z3116 57),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u29 Z1555 29),Z3670,(R u29 Z1555 29),(R u29 Z1555 29)⟩⟩,⟨⟨(R u42 Z456 42),Z2256,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u78 Z796 78),Z2647,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u84 Z1213 84),(R (R Z3210 u122 122) u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1597,Z3942,Z1597,Z1597⟩⟩,⟨⟨Z525,(R Z2353 u14 14),Z525,Z525⟩,⟨Z881,Z2784,Z881,Z881⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3327,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z1760 u97 97) u106 106),Z4035,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z1791 u3 3) u33 33) u39 39),Z4067,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z547,Z2385,Z547,Z547⟩,⟨(R u84 Z894 84),Z2806,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3385,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u84 Z181 84),(R u101 Z1940 101),(R (R Z4164 u56 56) u120 120),(R u84 Z181 84)⟩,⟨(R u78 Z697 78),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u84 Z997 84),(R u121 Z2940 121),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u157 157),Z3521,(R (R (R u29 Z1470 29) u30 30) u157 157),(R (R (R u29 Z1470 29) u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z758,(R Z2591 u122 122),Z758,Z758⟩,⟨(R u7 Z1135 7),(R u121 Z3132 121),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1560,Z3756,Z1560,Z1560⟩⟩,⟨⟨(R u78 Z472 78),(R u37 Z2285 37),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z811,(R u84 Z2689 84),Z811,Z811⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z4002,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1840 u44 44) u164 164),Z4074,(R u1 Z43 1)⟩,⟨Z576,Z2401,Z576,Z576⟩,⟨(R u84 Z904 84),(R u57 Z2923 57),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3413,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z187 84),Z2055,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u78 Z704 78),(R u57 Z2493 57),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u84 Z1015 84),(R u121 Z3038 121),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u78 Z1540 78),Z3613,(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z777,(R (R Z2618 u59 59) u179 179),Z777,Z777⟩,⟨(R u71 Z1172 71),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1571,Z3821,Z1571,Z1571⟩⟩,⟨⟨Z493,(R u42 Z2330 42),Z493,Z493⟩,⟨(R u1 Z823 1),(R u37 Z2716 37),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z1250 57),Z3263,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z1653 u92 92),Z4017,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z4110 u56 56) u120 120),(R u65 Z64 65)⟩,⟨Z594,Z2414,Z594,Z594⟩,⟨Z917,(R u57 Z2927 57),Z917,Z917⟩,⟨(R Z1388 u92 92),Z3445,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 (R u42 Z2074 42) 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z714 7),(R u121 Z2523 121),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u57 Z3110 57),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u78 Z1546 78),Z3665,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u42 Z444 42),Z2220,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u78 Z785 78),Z2644,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1184,(R (R Z3205 u122 122) u128 128),Z1184,Z1184⟩,⟨Z1586,Z3854,Z1586,Z1586⟩⟩,⟨⟨Z512,(R u42 Z2341 42),Z512,Z512⟩,⟨Z864,Z2771,Z864,Z864⟩,⟨(R u121 Z1271 121),Z3322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1658 u92 92) u128 128),(R (R Z4030 u56 56) u120 120),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1910 37),Z4152,Z141⟩,⟨(R Z598 u92 92),Z2439,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u84 Z948 84),(R u121 Z2936 121),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1392 u92 92),Z3488,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u7 Z342 7),(R u42 Z2126 42),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z742 71),(R (R Z2563 u58 58) u178 178),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1077,(R u57 Z3117 57),Z1077,Z1077⟩,⟨(R u29 Z1556 29),Z3742,(R u29 Z1556 29),(R u29 Z1556 29)⟩⟩,⟨⟨(R u42 Z460 42),Z2258,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u78 Z797 78),(R u60 Z2655 60),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u84 Z1219 84),Z3211,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1598,Z3945,Z1598,Z1598⟩⟩,⟨⟨Z529,(R u78 Z2365 78),Z529,Z529⟩,⟨Z882,Z2788,Z882,Z882⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3328,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z1763 u97 97) u106 106),Z4043,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z4071,(R u65 Z22 65)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2388,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z899,Z2821,Z899,Z899⟩,⟨(R (R Z1337 u92 92) u122 122),Z3386,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z182,Z2022,Z4167,Z182⟩,⟨(R u78 Z699 78),(R Z2485 u128 128),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u84 Z999 84),(R u121 Z2943 121),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u157 157),Z3522,(R (R (R u29 Z1472 29) u30 30) u157 157),(R (R (R u29 Z1472 29) u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z764,(R Z2592 u122 122),Z764,Z764⟩,⟨(R u7 Z1139 7),(R u121 Z3136 121),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u29 Z1565 29),Z3757,(R u29 Z1565 29),(R u29 Z1565 29)⟩⟩,⟨⟨(R u78 Z477 78),(R u37 Z2291 37),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z814 1),(R (R Z2694 u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z1244 57),(R Z3260 u128 128),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z4010,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1844 u44 44) u164 164),(R (R Z4075 u56 56) u120 120),(R u1 Z44 1)⟩,⟨Z577,(R Z2404 u39 39),Z577,Z577⟩,⟨(R u84 Z905 84),(R u57 Z2924 57),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3424,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z2061 u103 103) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z707 7),(R u57 Z2497 57),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 Z3040 121),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u78 Z1542 78),Z3644,(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z778,Z2639,Z778,Z778⟩,⟨(R u71 Z1175 71),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1572,Z3823,Z1572,Z1572⟩⟩,⟨⟨Z496,Z2332,Z496,Z496⟩,⟨(R u65 Z843 65),(R u101 Z2729 101),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z3317,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R (R Z1654 u92 92) u128 128),Z4019,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1892 101),(R (R Z4143 u56 56) u120 120),(R u65 Z65 65)⟩,⟨(R Z595 u92 92),Z2418,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z928,(R u57 Z2928 57),Z928,Z928⟩,⟨(R Z1389 u92 92),Z3446,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z2102 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z723 7),Z2541,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u29 Z1028 29),(R u57 Z3111 57),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1553,Z3666,Z1553,Z1553⟩⟩,⟨⟨(R u42 Z450 42),Z2221,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z790,Z2645,Z790,Z790⟩,⟨Z1196,(R (R Z3206 u122 122) u128 128),Z1196,Z1196⟩,⟨Z1588,Z3866,Z1588,Z1588⟩⟩,⟨⟨(R Z515 u3 3),Z2343,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z869,Z2773,Z869,Z869⟩,⟨(R u121 Z1276 121),Z3323,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z1723 42),Z4032,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R u37 Z1911 37),(R (R Z4154 u56 56) u120 120),(R (R Z162 u3 3) u20 20)⟩,⟨Z599,(R (R (R Z2456 u44 44) u64 64) u176 176),Z599,Z599⟩,⟨(R u84 Z952 84),(R u121 Z2937 121),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1393,Z3501,Z1393,Z1393⟩⟩,⟨⟨(R u7 Z343 7),(R u42 Z2135 42),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z745 71),(R (R Z2565 u58 58) u178 178),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1080,(R u57 (R u29 Z3118 29) 57),Z1080,Z1080⟩,⟨(R u29 Z1557 29),Z3746,(R u29 Z1557 29),(R u29 Z1557 29)⟩⟩,⟨⟨(R Z461 u14 14),Z2267,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u78 Z800 78),(R u60 Z2661 60),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u84 Z1225 84),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1606,Z3953,Z1606,Z1606⟩⟩,⟨⟨Z535,(R u78 Z2371 78),Z535,Z535⟩,⟨Z884,Z2796,Z884,Z884⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3351,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1765,(R (R Z4046 u56 56) u120 120),Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1814 u67 67) u97 97) u103 103),Z4072,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z573,Z2389,Z573,Z573⟩,⟨(R u84 Z901 84),(R (R Z2829 u39 39) u56 56),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1338 u92 92) u122 122),Z3388,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u84 Z183 84),Z2026,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u78 Z700 78),(R Z2487 u128 128),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u84 Z1002 84),(R u121 Z2944 121),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u29 Z1473 29) u157 157),Z3524,(R (R u29 Z1473 29) u157 157),(R (R u29 Z1473 29) u157 157)⟩⟩,⟨⟨Z386,Z2170,Z386,Z386⟩,⟨Z768,Z2594,Z768,Z768⟩,⟨(R u7 Z1148 7),(R u121 Z3137 121),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u29 Z1566 29),Z3816,(R u29 Z1566 29),(R u29 Z1566 29)⟩⟩,⟨⟨(R u78 Z478 78),(R u101 Z2317 101),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u1 Z817 1),(R u37 Z2706 37),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z1245 57),(R Z3261 u128 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z4013 u56 56) u120 120),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1861,Z4077,(R u1 Z45 1)⟩,⟨Z579,(R Z2406 u39 39),Z579,Z579⟩,⟨(R u84 Z906 84),(R u57 Z2925 57),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3427,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u42 Z2067 42) 57),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z710 7),(R u57 Z2506 57),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z3041 121),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u78 Z1543 78),Z3645,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨Z436,Z2218,Z436,Z436⟩,⟨(R Z779 u14 14),Z2642,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1177,(R (R (R Z3183 u30 30) u58 58) u190 190),Z1177,Z1177⟩,⟨Z1584,Z3824,Z1584,Z1584⟩⟩,⟨⟨Z499,(R u42 Z2335 42),Z499,Z499⟩,⟨(R u65 Z845 65),Z2753,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z1265 121),Z3319,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z1655 u92 92) u128 128),Z4026,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z4149 u56 56) u120 120),(R u65 Z67 65)⟩,⟨(R Z596 u92 92),(R Z2432 u103 103),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1390 u92 92),Z3449,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z2106 121),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z725 7),Z2560,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1046 u5 5),(R u57 (R u29 Z3112 29) 57),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u29 Z1554 29),Z3668,(R u29 Z1554 29),(R u29 Z1554 29)⟩⟩,⟨⟨(R u42 Z455 42),Z2222,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u78 Z795 78),Z2646,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z3207 u122 122) u128 128),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1589,Z3868,Z1589,Z1589⟩⟩,⟨⟨Z522,(R u42 Z2346 42),Z522,Z522⟩,⟨Z873,(R Z2776 u56 56),Z873,Z873⟩,⟨(R u121 Z1277 121),Z3324,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z1726 42),Z4033,(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩⟩,⟨⟨⟨Z178,(R u37 Z1913 37),(R (R Z4158 u56 56) u120 120),Z178⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z958,(R u121 Z2938 121),Z958,Z958⟩,⟨(R (R (R u29 Z1468 29) u30 30) u157 157),Z3505,(R (R (R u29 Z1468 29) u30 30) u157 157),(R (R (R u29 Z1468 29) u30 30) u157 157)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z746 71),(R (R Z2567 u58 58) u178 178),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1083,(R u57 (R u29 Z3123 29) 57),Z1083,Z1083⟩,⟨Z1558,Z3752,Z1558,Z1558⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z2270 u106 106) u124 124),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z801,(R u84 Z2677 84),Z801,Z801⟩,⟨Z1235,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1235,Z1235⟩,⟨Z1614,(R (R Z3956 u56 56) u120 120),Z1614,Z1614⟩⟩,⟨⟨Z538,(R u78 Z2375 78),Z538,Z538⟩,⟨(R Z887 u20 20),Z2797,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z3382,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z1773,Z4048,Z1773,Z1773⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1651213 ok1651213)
