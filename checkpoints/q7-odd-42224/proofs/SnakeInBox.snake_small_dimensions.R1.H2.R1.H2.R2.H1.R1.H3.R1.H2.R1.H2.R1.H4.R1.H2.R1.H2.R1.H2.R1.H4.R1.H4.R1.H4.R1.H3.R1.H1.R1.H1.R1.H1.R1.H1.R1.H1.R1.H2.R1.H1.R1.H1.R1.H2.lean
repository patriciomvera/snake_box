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
private def s2480437 : Store4 := (node (node (node (node (node (lf 286725) (lf 12282388643) (lf 15638257865) (lf 286725)) (node (lf 7748434236364146507923) (lf 106115691421873) (lf 67076786634802) (lf 7748434236364146507923)) (node (lf 35736342749209) (lf 745555) (lf 3350935) (lf 35736342749209)) (node (lf 11879637129) (lf 140202833862875) (lf 105565196386356) (lf 11879637129))) (node (node (lf 13221601413) (lf 30239992635415) (lf 1941613) (lf 13221601413)) (node (lf 47832447000599) (lf 125358017388676) (lf 16577650871) (lf 47832447000599)) (node (lf 15100813465) (lf 51682885648406) (lf 3178789) (lf 15100813465)) (node (lf 486415151055273996) (lf 123709890961617) (lf 1638472) (lf 486415151055273996))) (node (node (lf 1207006482650996740) (lf 139101174472885) (lf 16980484269) (lf 1207006482650996740)) (node (lf 17593863946260) (lf 7969930299079227113608) (lf 68727664902236) (lf 17593863946260)) (node (lf 29140078338083) (lf 1794139) (lf 3342667) (lf 29140078338083)) (node (lf 16040468655) (lf 15772475619) (lf 126458199326806) (lf 16040468655))) (node (node (lf 3288473609) (lf 11732696719070564040734) (lf 140203773452463) (lf 3288473609)) (node (lf 14832279693) (lf 15906480325) (lf 140204578693311) (lf 14832279693)) (node (lf 15369281669) (lf 15101305051) (lf 3187075) (lf 15369281669)) (node (lf 106114751766673) (lf 468430992672604198) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 3557179428) (lf 1908965) (lf 1335443)) (node (lf 3556941843) (lf 106115624206496) (lf 2023603) (lf 3556941843)) (node (lf 53328528744465) (lf 6107586579) (lf 3162383) (lf 53328528744465)) (node (lf 1044931881714614408) (lf 140202699612375) (lf 125356405981236) (lf 1044931881714614408))) (node (node (lf 1122313) (lf 34088551759894) (lf 68726792429645) (lf 1122313)) (node (lf 10256777044239291965458) (lf 179227241021511) (lf 8389615707) (lf 10256777044239291965458)) (node (lf 106113677861009) (lf 9076798002144061571270) (lf 3260721) (lf 106113677861009)) (node (lf 8707709976289488437388) (lf 1013431976714764448) (lf 1884262) (lf 8707709976289488437388))) (node (node (lf 11610988677) (lf 12685058221) (lf 9298226494919463764140) (lf 11610988677)) (node (lf 88520954929289) (lf 876635) (lf 139104999932092) (lf 88520954929289)) (node (lf 55528894341157) (lf 16846151899) (lf 3277149) (lf 55528894341157)) (node (lf 1450033) (lf 486445941139456068) (lf 138553766936676) (lf 1450033))) (node (node (lf 5436219409) (lf 140200686117039) (lf 130857723298000) (lf 5436219409)) (node (lf 4228128799) (lf 1712209) (lf 1148555360443678910) (lf 4228128799)) (node (lf 30239724199971) (lf 16980386013) (lf 100065759117336) (lf 30239724199971)) (node (lf 1581233) (lf 8781695141208057757862) (lf 1581233) (lf 1581233)))) (node (node (node (lf 4630585349) (lf 3557064724) (lf 7315742763) (lf 4630585349)) (node (lf 10268876947) (lf 6778593349) (lf 1859763) (lf 10268876947)) (node (lf 10805829785) (lf 5570600981) (lf 3293455) (lf 10805829785)) (node (lf 1342130966160039970) (lf 1843297) (lf 105565330604086) (lf 1342130966160039970))) (node (node (lf 10268778629) (lf 135802505322647) (lf 13429720636300764741676) (lf 10268778629)) (node (lf 118208171548823) (lf 15436792007) (lf 16980599019) (lf 118208171548823)) (node (lf 1335331) (lf 9076798002144061472918) (lf 3342661) (lf 1335331)) (node (lf 7449485359) (lf 1859683) (lf 117660629778496) (lf 7449485359))) (node (node (lf 148437157003280) (lf 1564735) (lf 69826438291503) (lf 148437157003280)) (node (lf 972865490711134356) (lf 5436448837) (lf 69827243663455) (lf 972865490711134356)) (node (lf 11611185315) (lf 6510321755) (lf 3342687) (lf 11611185315)) (node (lf 11879702701) (lf 1062977070778040516) (lf 11879702701) (lf 11879702701))) (node (node (lf 11879587985) (lf 864796144030826654) (lf 130857454665904) (lf 11879587985)) (node (lf 6375858207) (lf 14027432137) (lf 3162371) (lf 6375858207)) (node (lf 12282290339) (lf 69825498701911) (lf 1409068) (lf 12282290339)) (node (lf 3691421747) (lf 1908841) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 10000343173) (lf 846776247694688404) (lf 16846266603) (lf 10000343173)) (node (lf 12147957909) (lf 6778560517) (lf 17114783959) (lf 12147957909)) (node (lf 123705863954585) (lf 5503483924) (lf 3277079) (lf 123705863954585)) (node (lf 1417261) (lf 53332622835744) (lf 125356540198966) (lf 1417261))) (node (node (lf 110511187435657) (lf 1107986125593821334) (lf 16980484325) (lf 110511187435657)) (node (lf 118209782210711) (lf 468418346611163204) (lf 2072701) (lf 118209782210711)) (node (lf 15235063971) (lf 119311441666201) (lf 3195211) (lf 15235063971)) (node (lf 7449600047) (lf 7181492323) (lf 125357748158536) (lf 7449600047))) (node (node (lf 11678236816) (lf 69823350956079) (lf 17114718443) (lf 11678236816)) (node (lf 10671579283) (lf 7315496973) (lf 69827176415294) (lf 10671579283)) (node (lf 11611185285) (lf 8389402717) (lf 3285391) (lf 11611185285)) (node (lf 1450159) (lf 1892455) (lf 1450159) (lf 1450159))) (node (node (lf 1543675923) (lf 4362584112) (lf 1007667) (lf 1543675923)) (node (lf 14966579355) (lf 14027399313) (lf 3252619) (lf 14966579355)) (node (lf 15503646887) (lf 69825364418591) (lf 125355869110316) (lf 15503646887)) (node (lf 3691405331) (lf 7047258185) (lf 3691405331) (lf 3691405331))))) (node (node (node (node (lf 141839281831940) (lf 12282388627) (lf 1908967) (lf 141839281831940)) (node (lf 1220629) (lf 869299194305052832) (lf 2056439) (lf 1220629)) (node (lf 53328528793625) (lf 679955) (lf 3178761) (lf 53328528793625)) (node (lf 11879620745) (lf 140202833862871) (lf 109963242962996) (lf 11879620745))) (node (node (lf 11074183301) (lf 34088551858214) (lf 68726792478821) (lf 11074183301)) (node (lf 47832447049751) (lf 1630279) (lf 2056315) (lf 47832447049751)) (node (lf 12953329809) (lf 47834259308566) (lf 3309863) (lf 12953329809)) (node (lf 6936768500368374268044) (lf 123709622460577) (lf 1753174) (lf 6936768500368374268044))) (node (node (lf 11611021453) (lf 12953559213) (lf 15906480301) (lf 11611021453)) (node (lf 17593863929864) (lf 8560262138234951729288) (lf 8389492828) (lf 17593863929864)) (node (lf 55528357404707) (lf 6376104027) (lf 3178833) (lf 55528357404707)) (node (lf 11745452199) (lf 15504007331) (lf 138552827412566) (lf 11745452199))) (node (node (lf 5435957257) (lf 106115691372719) (lf 1144045712696983726) (lf 5435957257)) (node (lf 14832607381) (lf 13758931085) (lf 140204310257855) (lf 14832607381)) (node (lf 125906229502117) (lf 16980353243) (lf 3219847) (lf 125906229502117)) (node (lf 12953460909) (lf 131407143297191) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 10872832132) (lf 3557179412) (lf 15638241481) (lf 10872832132)) (node (lf 1677893637) (lf 106115489988768) (lf 2056419) (lf 1677893637)) (node (lf 53330676293657) (lf 14698602707) (lf 3211535) (lf 53330676293657)) (node (lf 127554490237064) (lf 1008928926708973726) (lf 126455917625396) (lf 127554490237064))) (node (node (lf 1188963496839159812) (lf 105015642841255) (lf 68726792429613) (lf 1188963496839159812)) (node (lf 100615582834835) (lf 127008023060679) (lf 8523833451) (lf 100615582834835)) (node (lf 123705863905425) (lf 8191327264458147414166) (lf 3277119) (lf 123705863905425)) (node (lf 1433647) (lf 1013431976714698912) (lf 2064508) (lf 1433647))) (node (node (lf 13758734477) (lf 139100905971885) (lf 1957999) (lf 13758734477)) (node (lf 119307817394327) (lf 181426532859980) (lf 1139548160517701820) (lf 119307817394327)) (node (lf 55528357404677) (lf 14967070875) (lf 3244383) (lf 55528357404677)) (node (lf 35737416622125) (lf 486445941139456036) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 10805715081) (lf 140200686117023) (lf 130857723297968) (lf 10805715081)) (node (lf 6375612447) (lf 53331750395921) (lf 1148555360443547838) (lf 6375612447)) (node (lf 56628540137507) (lf 16980353229) (lf 1245208) (lf 56628540137507)) (node (lf 1450129) (lf 9076843046387410583718) (lf 1450129) (lf 1450129)))) (node (node (node (lf 2483200005) (lf 103366241173668) (lf 7449960547) (lf 2483200005)) (node (lf 99516071190675) (lf 4899512325) (lf 1728691) (lf 99516071190675)) (node (lf 12953329823) (lf 6241689621) (lf 3326223) (lf 12953329823)) (node (lf 95669055742114) (lf 53332690051105) (lf 109963377180726) (lf 95669055742114))) (node (node (lf 110511187370117) (lf 855784546461073558) (lf 15906726117) (lf 110511187370117)) (node (lf 118209782161559) (lf 1646665) (lf 16980599003) (lf 118209782161559)) (node (lf 3422855203) (lf 9076798001593970114710) (lf 3211591) (lf 3422855203)) (node (lf 4228243499) (lf 6913040483) (lf 125357211287616) (lf 4228243499))) (node (node (lf 1302673) (lf 35738356211759) (lf 1648378493627318318) (lf 1302673)) (node (lf 972861642219094152) (lf 6241755205) (lf 69826438225983) (lf 972861642219094152)) (node (lf 12148056227) (lf 68725987057755) (lf 3309933) (lf 12148056227)) (node (lf 106114751783085) (lf 1062977070778040484) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 14027202705) (lf 1144019871287591070) (lf 129757943038128) (lf 14027202705)) (node (lf 10805829783) (lf 15101206733) (lf 3187075) (lf 10805829783)) (node (lf 15503515811) (lf 53332690001951) (lf 105564659515436) (lf 15503515811)) (node (lf 3557187619) (lf 7047274597) (lf 3557187619) (lf 3557187619)))) (node (node (node (lf 11074084997) (lf 103366241058964) (lf 15906726059) (lf 11074084997)) (node (lf 99516071190661) (lf 11953940561512800755716) (lf 17114783927) (lf 99516071190661)) (node (lf 123708011454623) (lf 6174572564) (lf 3326231) (lf 123708011454623)) (node (lf 59926672416805) (lf 53332488618016) (lf 126456051843126) (lf 59926672416805))) (node (node (lf 13490069641) (lf 1107989974220062870) (lf 15906676941) (lf 13490069641)) (node (lf 963870386419851410) (lf 468414498119122952) (lf 68727664902236) (lf 963870386419851410)) (node (lf 11476983971) (lf 123709622395033) (lf 3244363) (lf 11476983971)) (node (lf 11879702699) (lf 15504023779) (lf 126457259802696) (lf 11879702699))) (node (node (lf 1187857) (lf 69823350956063) (lf 17114718439) (lf 1187857)) (node (lf 12684894363) (lf 14027432133) (lf 69826371108926) (lf 12684894363)) (node (lf 15369347237) (lf 8389369933) (lf 3309935) (lf 15369347237)) (node (lf 12953460909) (lf 61029808136231) (lf 12953460909) (lf 12953460909))) (node (node (lf 3422740499) (lf 4362584096) (lf 811091) (lf 3422740499)) (node (lf 12819095703) (lf 15101206673) (lf 3260675) (lf 12819095703)) (node (lf 1035927981531652258) (lf 12913153249393756520478) (lf 126455380754476) (lf 1035927981531652258)) (node (lf 12282405043) (lf 15638257893) (lf 12282405043) (lf 12282405043))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 15638257865) (lf 1204357)) (node (lf 29138736029715) (lf 106115624304816) (lf 2023651) (lf 29138736029715)) (node (lf 53330676293663) (lf 6107619411) (lf 3211529) (lf 53330676293663)) (node (lf 96768164659336) (lf 123710025162911) (lf 117659824472116) (lf 96768164659336))) (node (node (lf 13221666949) (lf 34088551858198) (lf 59930565189677) (lf 13221666949)) (node (lf 10256632915856673923090) (lf 56630687899719) (lf 8523849851) (lf 10256632915856673923090)) (node (lf 15100813457) (lf 51682885550102) (lf 3326251) (lf 15100813457)) (node (lf 8707709976289488486564) (lf 1013431976714764496) (lf 1835104) (lf 8707709976289488486564))) (node (node (lf 13758505101) (lf 139101174472877) (lf 139104127590573) (lf 13758505101)) (node (lf 84122774184073) (lf 8560262142083443769480) (lf 139105000063196) (lf 84122774184073)) (node (lf 55528894275619) (lf 14967087323) (lf 3342673) (lf 55528894275619)) (node (lf 12819226791) (lf 1876069) (lf 138553498501216) (lf 12819226791))) (node (node (lf 3288604689) (lf 106115691372703) (lf 16040960209) (lf 3288604689)) (node (lf 14832607373) (lf 15906611405) (lf 140203773386943) (lf 14832607373)) (node (lf 125906229436549) (lf 139103322218701) (lf 94568200896536) (lf 125906229436549)) (node (lf 11879686289) (lf 9076870068535266394310) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 1089541) (lf 29140413874196) (lf 1908937) (lf 1089541)) (node (lf 3556974613) (lf 1613893) (lf 2056403) (lf 3556974613)) (node (lf 53330676293649) (lf 14430134419) (lf 3244303) (lf 53330676293649)) (node (lf 127555161342088) (lf 1144037465621479582) (lf 138550545711156) (lf 127555161342088))) (node (node (lf 1188989885118226436) (lf 105015642742935) (lf 59930162339885) (lf 1188989885118226436)) (node (lf 118207768879251) (lf 14362935495) (lf 8523833435) (lf 118207768879251)) (node (lf 123708011454617) (lf 9076798002144061571222) (lf 3350935) (lf 123708011454617)) (node (lf 3288719399) (lf 1013431976446263456) (lf 2080894) (lf 3288719399))) (node (node (lf 253969) (lf 16980091061) (lf 69826438324327) (lf 253969)) (node (lf 119307280507017) (lf 1925325) (lf 139104060407996) (lf 119307280507017)) (node (lf 55528894275589) (lf 9224371956933029675162) (lf 3277151) (lf 55528894275589)) (node (lf 35737416605713) (lf 468429893160960036) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 11879456905) (lf 140200551833775) (lf 1071986469257216176) (lf 11879456905)) (node (lf 4228112407) (lf 1513254010118275088) (lf 1148555359906676926) (lf 4228112407)) (node (lf 56628540203047) (lf 1826911) (lf 138548666662936) (lf 56628540203047)) (node (lf 12953460881) (lf 9076870068535266164902) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 4630683653) (lf 103366241173652) (lf 16040960235) (lf 4630683653)) (node (lf 12147925139) (lf 55530236715013) (lf 1126035161941164210) (lf 12147925139)) (node (lf 15100813471) (lf 6174687300) (lf 3211543) (lf 15100813471)) (node (lf 128654538801323) (lf 53332622934096) (lf 117659958689846) (lf 128654538801323))) (node (node (lf 13490004101) (lf 1107989974220161190) (lf 16980484331) (lf 13490004101)) (node (lf 100615985488019) (lf 40136939708425) (lf 17114816747) (lf 100615985488019)) (node (lf 11208532131) (lf 123709622509769) (lf 3227975) (lf 11208532131)) (node (lf 4228243495) (lf 7181475939) (lf 138551351017536) (lf 4228243495))) (node (node (lf 1433745) (lf 35738356211743) (lf 1648386740300103726) (lf 1433745)) (node (lf 972865490711134344) (lf 7315497029) (lf 69827176546398) (lf 972865490711134344)) (node (lf 15369281699) (lf 8389369947) (lf 3211631) (lf 15369281699)) (node (lf 11879702701) (lf 1044961022799544484) (lf 11879702701) (lf 11879702701))) (node (node (lf 7674638256168252833928) (lf 1144019320927797406) (lf 1007715) (lf 7674638256168252833928)) (node (lf 12819112095) (lf 15101206729) (lf 3195139) (lf 12819112095)) (node (lf 12282355879) (lf 69825498701855) (lf 109962706092076) (lf 12282355879)) (node (lf 3557187603) (lf 57731273498697) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 13221568645) (lf 1499191) (lf 16040943787) (lf 13221568645)) (node (lf 12147925125) (lf 125907571875973) (lf 16577781975) (lf 12147925125)) (node (lf 10805780625) (lf 1761367) (lf 3178785) (lf 10805780625)) (node (lf 216197523944275980) (lf 123710025212121) (lf 138550679928886) (lf 216197523944275980))) (node (node (lf 13490135177) (lf 106115557138605) (lf 15906676909) (lf 13490135177)) (node (lf 1253401) (lf 468418346611146760) (lf 8389607532) (lf 1253401)) (node (lf 8338730055520019054755) (lf 123159866687688) (lf 3260747) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 15772459235) (lf 138551887888456) (lf 11879702695))) (node (node (lf 2214731789) (lf 69823216672815) (lf 16040911023) (lf 2214731789)) (node (lf 14832607393) (lf 15906513101) (lf 140204578824415) (lf 14832607393)) (node (lf 12148056197) (lf 12839492374438441861196) (lf 3342703) (lf 12148056197)) (node (lf 11879686289) (lf 495453140528414790) (lf 11879686289) (lf 11879686289))) (node (node (lf 12013723795) (lf 35738289045536) (lf 811059) (lf 12013723795)) (node (lf 14966841503) (lf 1008921229187940496) (lf 3285391) (lf 14966841503)) (node (lf 11879637157) (lf 12913288357932669026334) (lf 100067638165556) (lf 11879637157)) (node (lf 12148170915) (lf 128108608659657) (lf 12148170915) (lf 12148170915))))) (node (node (node (node (lf 1335429) (lf 29140480991253) (lf 15638241481) (lf 1335429)) (node (lf 1677893651) (lf 106115624304800) (lf 2023635) (lf 1677893651)) (node (lf 35736342700049) (lf 5839151123) (lf 3244301) (lf 35736342700049)) (node (lf 127555161342116) (lf 140202833862815) (lf 123157382692916) (lf 127555161342116))) (node (node (lf 13221798021) (lf 30239925518358) (lf 68726792478765) (lf 13221798021)) (node (lf 10256777031044749778962) (lf 179226167279687) (lf 8389615723) (lf 10256777031044749778962)) (node (lf 15101075617) (lf 119311441649815) (lf 3178801) (lf 15101075617)) (node (lf 8707655931444491223180) (lf 8302034753247350751392) (lf 1867876) (lf 8707655931444491223180))) (node (node (lf 112711552868493) (lf 16980123837) (lf 139104127393965) (lf 112711552868493)) (node (lf 119307280507029) (lf 8560262142083443753096) (lf 139105000063164) (lf 119307280507029)) (node (lf 29140078338053) (lf 14967070931) (lf 3178845) (lf 29140078338053)) (node (lf 16040583343) (lf 59930162274341) (lf 126459138850916) (lf 16040583343))) (node (node (lf 5436088337) (lf 140200686117047) (lf 16040960177) (lf 5436088337)) (node (lf 2214846487) (lf 8707854109071898083468) (lf 1148555360443678942) (lf 2214846487)) (node (lf 1368103) (lf 15101305037) (lf 98966247473176) (lf 1368103)) (node (lf 12953460881) (lf 9076870068535266394278) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 1409359877) (lf 29140413874196) (lf 7449976939) (lf 1409359877)) (node (lf 3556941829) (lf 5167980613) (lf 2056371) (lf 3556941829)) (node (lf 10625756950164884619280) (lf 6241804309) (lf 3260687) (lf 10625756950164884619280)) (node (lf 127555161325704) (lf 1144036915530088606) (lf 1490998) (lf 127555161325704))) (node (node (lf 9731907717) (lf 135802505322663) (lf 68726792233005) (lf 9731907717)) (node (lf 100615985504407) (lf 15436677319) (lf 17114833147) (lf 100615985504407)) (node (lf 123708011454609) (lf 9076770979996205891734) (lf 3178821) (lf 123708011454609)) (node (lf 4228259887) (lf 1013430876934635680) (lf 109964048269376) (lf 4228259887))) (node (node (lf 385055) (lf 16980091053) (lf 69826438324271) (lf 385055)) (node (lf 720660063086346376) (lf 15705260236) (lf 2089087) (lf 720660063086346376)) (node (lf 10773132750418740527108) (lf 1810525) (lf 3318163) (lf 10773132750418740527108)) (node (lf 1369121227842879504) (lf 486445941139210276) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 14026940553) (lf 140200551833759) (lf 130857723101360) (lf 14026940553)) (node (lf 6375596055) (lf 1513262256791060496) (lf 1148553160883421374) (lf 6375596055)) (node (lf 1324114368627269666) (lf 69825498701915) (lf 100067101294636) (lf 1324114368627269666)) (node (lf 1466419) (lf 9076870067985174806694) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4630814725) (lf 99517749035156) (lf 15906726115) (lf 4630814725)) (node (lf 10268876933) (lf 6778626117) (lf 17114783975) (lf 10268876933)) (node (lf 106113677910169) (lf 6174687252) (lf 3227927) (lf 106113677910169)) (node (lf 128654538793122) (lf 53332622934048) (lf 123157516910646) (lf 128654538793122))) (node (node (lf 10268844169) (lf 1107989974220161174) (lf 15906726061) (lf 10268844169)) (node (lf 118209782145171) (lf 44535120437257) (lf 17114816731) (lf 118209782145171)) (node (lf 12013838499) (lf 123709622509721) (lf 3162443) (lf 12013838499)) (node (lf 7449468967) (lf 6778806307) (lf 117661166649416) (lf 7449468967))) (node (node (lf 1433759) (lf 69823350956087) (lf 16040943847) (lf 1433759)) (node (lf 972865490711117960) (lf 7315628109) (lf 69827176546366) (lf 972865490711117960)) (node (lf 12148121765) (lf 6510321741) (lf 3244399) (lf 12148121765)) (node (lf 12953460911) (lf 1062977070777794724) (lf 12953460911) (lf 12953460911))) (node (node (lf 1204243) (lf 1581121) (lf 1007699) (lf 1204243)) (node (lf 12819095707) (lf 123709085524113) (lf 3227907) (lf 12819095707)) (node (lf 15503581351) (lf 69825364451415) (lf 117659287601196) (lf 15503581351)) (node (lf 3691405347) (lf 7047274569) (lf 3691405347) (lf 3691405347)))) (node (node (node (lf 11074117765) (lf 34638307680279) (lf 9224444023324234498218) (lf 11074117765)) (node (lf 1237015) (lf 112163609419908) (lf 16577781943) (lf 1237015)) (node (lf 12953329817) (lf 51682885648454) (lf 3277089) (lf 12953329817)) (node (lf 486415151055323172) (lf 123710025212113) (lf 1572928) (lf 486415151055323172))) (node (node (lf 900803498022609028) (lf 12953559221) (lf 16980484301) (lf 900803498022609028)) (node (lf 18143619768341) (lf 128107668971721) (lf 8389607516) (lf 18143619768341)) (node (lf 1351717) (lf 119311374549144) (lf 3293515) (lf 1351717)) (node (lf 12819243183) (lf 15369789603) (lf 125358687682646) (lf 12819243183))) (node (node (lf 2214731785) (lf 69823216672799) (lf 17114718383) (lf 2214731785)) (node (lf 12684796045) (lf 14832738501) (lf 140204578824383) (lf 12684796045)) (node (lf 15369412773) (lf 139103322218715) (lf 3252619) (lf 15369412773)) (node (lf 1450157) (lf 495453140528414758) (lf 1450157) (lf 1450157))) (node (node (lf 14161207443) (lf 4362469408) (lf 679987) (lf 14161207443)) (node (lf 1318945) (lf 712787) (lf 3326211) (lf 1318945)) (node (lf 11208532105) (lf 123710025195735) (lf 1474612) (lf 11208532105)) (node (lf 12148170899) (lf 15638257893) (lf 12148170899) (lf 12148170899))))))
set_option maxRecDepth 524288 in
private def p2480437 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbcc1d5425f85ea0eaa12ec25f04ba142a060c0ed01811536392831706bb151c1ae4095812a152604e800a8a8f0c5c169831886bb13f42a4835c86f71c94284850f0a8e15341bd82ff0c260c5c169835c8e4b0c041a1831681530dc4054472381d203ac26c472184ca14da38fc24d09911c76145828704ca074a38dc37501511c6612c825b09f501fe03f84948e2f0a441e6471586a20d5c2a0471389f6144415446c9848a197622084cc8cab0dbc1ba86048bfb10fc167456386060c5a2b0c0510ab6114a2afc1fd001515660ff86548aa315341bd454f87aa17f41e9453f894a1b1413d8279097e03ac1a1837b00ca14d628985508507076c141407583e607d427b402f805e01d2296c1f104490fb60f8822287d30fa424283ec8a4b14b429242cb8a9e0b2a028c54f00a1000e2ac80028a2f157c28b45118abe14d2286c5630cb913d62b184f48a13158428442cb8a7e0b2a028c51100a11426284805089f71434028400389f6000a338c40d0d9118fe1f986708c13102431f45f5807a18222e9c3f90ba5070e0e185f48e2316a41fb85a08e1f099c144470d893a0aac1f2470b85fe0284190450f8a1e014227ac4f500051c26204846a8def1294310c3590975155637b859e80e301c4310413d877e04f229cc47d0795079605b823683ab07940ea80588a530b2c22985390ac615521d3c33b05ea0e9a28fc5290ab2147a383c03101a91c1625080b9046d18f601e80b30c791c0e25284c08e0310f41eb46ff806e033a37ec40908e51bee08f828a8df30de41bb860486230c4418a46f58dea014237bc24305151bd628485610a391bce24e8602870b10f40ad83d6866302c41c2832b8656121c19846cd811a1b32287c5590a1d1bc62d285ad0ddf0dc42d146ed82b2063a375c40108b611c2374c03b00e9140622c843708dd0cd624c8383066a1404275431188f60c441e6432d815a0cb2361c1670d851b9e11b8235015e1902372c0b301a11b8e1728415059d1b8601e80d68dbf099413180588dbb09b413780588db70bfc152832289df00dc03a44ed89de120c27646d988121b5e21983bd07a51b5625f86d388ee0c5233bc2ff064500d601a86768da3129425f46bd87761af2367c1e905111b36330820a8d9705841e946c983d61b1e01d818c8d8b129426c44f18ac213c400146c384a2088a360c1ad04451afe01e818c8d7b125c22d83e48d77120c21f84c4871b0cbc198830b07191ae60ed82848d571aac10545418a820b2a35bc1f10c3f023410541c5847208dc0e2861e8d6b08fc10d46b3811a030a358c29106311abe1ac83168d5b11dc18b469f85221a7a106c20d0d5711fc18b46a9814208920f0c2a507c1074e0f081d300b1142e28580508d4f0b6c23946a587660f722ebc1670445092e12585d68d470bfc18b416382c6086229dc53b05951a8617f83148d3f0ecc1e4469d811a042c060469b8522184a18dc29106351a6612882348d2f12bc2d6469588160f4a349c3ff07a51a4605b82388d1f023418c453d8192061227ec2cb09fa14f2346c1c30276065a2f2c48b077a1794262468b853a0f52344c1610d091a1e0fd82388d0b062c1e983d505c2007414f4683816608e2340c4a5034119fe32584c705be193233ec08d042119ee09481e7051119e602882610a1e1564295467782c2062a33ac07100b10dfe1bf830b065119ce0ec80588c331034239453783da1862279c4f30a6e0b2a338c3b3079519be1588405055919b625284bc8c9713342648413886a10fc325434b881e104c1e440f981f20d2c1c6466b85fe0c82334c2bb00c60ae2333c08d0ccb082c23f83188cc711e426c466188f212fa32fc1c50319197629c82ca8cb709343294659849a195e0fd82148a370e0c24c84ea8a03123419644118a360b2c280854083430dc426c4191833a068420881908cab025410a4653842a1946109864f812a1742326c4b10c9712cc1674649848e1322323c3690242191617a833b075d190e134826b00b104d60c68135031d19060ba8058801f003c108463f83be056c0c7463d8676048406a463b82aa062a31cc3bb07a1111622283d28c6f10e41e9463582f2062a319c4af098918c604982168c5f129421584bc8c5b11dc25f462b890a0f4a314c1db02ae063a313c171040208e2312c3b307e60f3230ec1750c3a098c244c4890475188e0b88201046518860df861f81ea016230ec2630465186e0eb8175031918660eb80588c2f054c10946158882131a150c2c505860b6c150461385fe0c62308c241042915ce0ef81e90ae5183e0ed81570309183617a82c48c1707a423546098816057c0c5460783d211c2302c0510596142c2b185388c070eec1ff83e68c030d9c1b082ce8bff026410b45fd85c20a7a2fdc1e9022e0a22289c0510a02144a2fcc13f041117de0a482088beb04ec0bd45f383d2061a2f8c28d063117be085827a8bdb057c10b45eb85f60eaa27cc00300a213d42b1850a89ef000c27c84f68bd307c410445e783e2082a2f2c35f06ca0b3a2f1c05300aa09c22f0c003059613dc2af853a8bbf072413c44ff8006140427f45dd83be11aa2edc0650bb301440e785090ac2149a2ebc15704251756092811500b1174e1f981790b7517460a9815d0015173e2018179031917361b1836b059d0dce051837304aa172e190847f0449) (q (ReplayFast.packedGroup 6 0x15fc2d186f105fe0c8428b8571049e1c641a78317072e020c3af47fb8f221fec115c201040600f411587af019d08ae01e811d02221904206822a8c831904119422b84561ff613981bf03191fee01e87f9847205c43fc87ed8fee033a3c8c0cd067a02cc3f68091012e1e44250823902e2002a3f6c33d01660abc05b82030402002c01880cf01fe0474088805902ea1fb411940b78166128411c87f9016e05c43d6c0cf0062002a3a3c2a506351d06286851500f51c6624184c88d2b19ac28bc70500f6146428b87190e0a136c13d8451021a143a202c4390d29033624f840503f605e406686868d33024c04d800a880b167c2bf84050e820cf21f3c37102f2127c0d084d504a2112c11a849107cd10160bc849f007a101431a818d027e0724104827903de1a623a0c179093e02cc3f9823904a209e40e484030f4d1c1612d874680f71c14052807b04150c6e1b8875c85a30dc40d087ad0d420e5425584ad05520b443a042df85be1fea188c29106220c6a3fdc63908720a7c0138692819b03ec06687e88ff3032c07c47f781221ebe04b800a81f304740e240b7861a02dc04080f90f5d1fd615d8669005500d62488179006a1cf2236c28d08da0ba415c419782f2065c39e8238847705e411d47f382f208ca3f8c129022e01622eec4030bb91fbe25b838909cd1fb6128827a888b056c22240b181a2035c058803700b11fae08e80588fd319cc2e747e788c20f9a039c07308d51c1e36e86e68c7705c431d466f807201620cbc03102f208cc11c87a7032e01c4067403587fe00d21f7c0310e0e034c038802303090f9e1f7866f07cd1e9e0bc87a70e791f96185834c85db0bb41ca47e388b6018a3f0c4350bf91f7e22f80588fbb17541d447db82ce0944119406d87fe0eec244803500d91256037807303190d261a484948fb30a740054657849a195a0edc1db0aa91f5e152831e8fab0dc433547678ece0dea32bc0990cad1f4e04f83248fa3057c31b47cf815608e238cc7190ec307343b047cd82ae086a3e5c1cd0c091f260f8825704451efe1a787be8f8f07c435447bf811a0c5a3cbc48f0f2d1ad63df81130a6e0a120aec6b502a605742ac800a85bb11c416e846a8f8b0abc199431987f20a4418c47c3886a13323e0c4d9037213522adc0510ab51efe0f4828a83fb07f410a432d861a0cb23dec2570b1d1eee21d8433059d1bd637a810e8e6312d425b82ce8d130d643684159800e056201ac0350d111a7e254873087eb0fd434f47a989361ea2031c49900c51a4e1dd86928d23128434847af89421eba1e0c401078118e621c86388a9308fc2a447b98136057410b47558eaa0c8a30dc179093e186a3a5c1e700751ac604686b08e870dc41b78742806b102c01a461b87fe1d2a0ebc34f0635006e30d817503ae1ee400d81868f73015401f861a80db01b401f818a8f6f091c3dac36b09991ae612286b88f67001c00c8197004a063c1ea81bd077605ea3d8c4a509ad1ebe18680b706651c5e1fa83b30e2d07861fa83b303c11eb61b881a108ee0c7a07dc23901f608d23d5c4a509a91ea60ba826d04691e9e0c3801b03191e960a084f68f47096422884d68f4305840c7479f884219b23cec2150f37054c0ae85f08c2f07f430b4799849a15262ac865303fa002c2a4815d04351e5e134845f09d1097612e850b06ea13623cac249043500ee01d818e8f270e0425b84ea8f230804005406d830e01b40c5469184061a42244c16102aa002a119c48904651e3e253842309790c6618c847b07911e360f885f68aa70ed42a9423b83ce075c36f8059015e08ea3c5c1490856082423c84bc8f130d3c266478780c219e23c2c0af01a903ce06b80f301a51e0e0d881ad07bd1e060bc849f04691dfe14886648efb082423e83cc8ef7051427b463987f618e23bcc1230ef10f0622b83c10e191de608980588d7b0fec35e45398a7212f2031c38309cd017e031805f07311dde23784ed05f60e1c02c4775881a11c23b9c4a7084e12f2327c10b04fd10c632784308d5f0d64366462d86b218b43574771854a0c923b7c1fd0be11db61ac83968ed711fc191476981421b6a3b3c087011613d23b2c2d10c091d8e12484308ec3043413f475f81fe033a29cc4750791021628584fb09ea01d4042820a883714e4104438d871a0f220d1c25904b618120cbc0190046062a0acc159009206a40d1841b032d1c1603c80a48983027c33b44938a2e02921c6c47509810cae195832f071a124c07e87048eb312ac3ac475d85fe0c7a3adc66304451d6625686048eaf026410a475588f60f723a9c3b30b4d1d4605086a908fe0c820e0c47308d207042314531853613fc298474f86e20e523a6c1e7051519fe21c84c70cfe122c1e8474b87760faa31bc4090c6d1d2612a8747820a09ea339c1eb0ce51d160f8825704491d0e15387418a2214ea39fc2f5058d01f603e80ba860b0c1418385e08e7b080439dc20300151ce60fb81f909e91cde12b84d88e6b0dc426a4733879211ec18a473186aa12fa397c359097d1cb618183188e57039c07783968e530c0c2404727876a0f22390c459096a139a2a9c53b076e13da218c213043607fc0fe8548859710c416585528be307fc00542d9810617c20cfc28b0e420a1a0cec10709f501060cf819d05b20102173c04b05cd131621c84c48e4b) (ReplayFast.packedGroup 6 0x1f32287c0370309141604481f5041502e605c805889f31ce4112439386760e4a268c4d3081e1d0433540a9894a135c0088391015209e40d8853e81531b441aa835b094a1b1426b827904f60de40d880a90bb5068e13f810703450e4e01e83928913169c0af876285bf12ac256847705bd12162508682819b0404066444f86d2093c266444581d61bd20cec1010339036600b8074816b027c05986db0b8500ee2068673007605d40c34081816a0364040403b881a19cc01d805886d70cec01e836b01a602cc15843938242026406b432b88ea0e4c1954431881210e42f283d08823004403585bb05620cec01e836a87cf0f0c1ccc7b900150d762e3862f06ba15ea035c1fb066e1284059806b0c4e1a621c9c4d107b90dce2dc862f06ba15d21b5c40d0c190c462df82910c4a18bc09f83110aed0d760ab831086a70bfc3eb431b8872179431b42ed89a61d5215ac019004a1cfa008c0110b490a6e0e580a8819b041c285407b80420a7a008c4cf04ee0042016c43d08e500460538011049a0ad414d801109720adc2cb8257019a041c08082ed005a135c26c837b036e113c111847f0a9900b623c8477005a088c2a3807a85db022c04380bf044a08a423c81f709ae06dc27c40cd819a165a16fc35d0d590ad6008824d056a00443de82b783f6194a15ac5ef05350046008857e8537000c008856705360934218429b8006159c12685670f3a086c2b342998a2619542a282ec802300442cf41b5836a0f7a054c7730f95013626282df0c71004600885a4805b11dc255854c802301341ab80a902161acc2f7861f0d3a095c01680108153000c2b5404d80061aac046856a802311fc0f981f50d1e004427a84f10a2a14bc14d82b7056a0e6418d871a805b11fc0f981f50d621a3c14c84f50a0a1454016804d0152017a188c0990f29000e00185ac8473050411c42d18e461bd2001c0030b4909f60ff8630842b131421c836b0e2105a61fc834a8007000c05340cd84ae09ea053c6890b55000e001859e81270fcc352403387f20c42001c2d10afe00cc05e800306ae095c13d8105021a0e4c39b87c900f7136c0db8758800701ec0f8820b011e000a03dc25706e21d6c12b8371042a024c1b9831b09b6043415281b700f5000e12b87c90e8a033439580a7000614640b4850f021a09f4034839a860f0b442c042eb8ab2174410d409384ae0dc4049831b09b6198c1ed822285a3093404c87570f36086a12ec0890e59000e27f800309ea1464053804f009a1cac12e84ab0e290a860ad862a806700cc2c742738f3215f211cc4f50ec2142a117c0750282082210ac37104ae1cdc23c8477095612b41118373063e136c1cc81b707b603e622985290aba0bac28940d1853a0f5a066c0890ac50316127865c804f0a8401382c2816f04fc1e640938636068415484ab095a0b4429983570a1901ee39b84db09561582019c5ad006607ec05b807b090e033404980ab0102034406d821480f701ec01b803303f602dc06280930156071406840c580f6031401940cd813203e2062c03103f6002c31380c50199044608882c3090a0a8203dc0b700f600ca088c0930156034a03dc1fb01321c1406640338b4a0c1c1398307016e00cc20887eb00f6027c1f3407b82f2127c11c4033860e00cc10e80bd0fd60dc4088803d00f5044618380330fd6044404f87d4822300cc05b821d017a111406a81710c460444038822f031a10341a944458fee034a183c3070b3d00ce05b84a100650f9e1b8832108ee0f9a1f7c3ff091218d2183c0b7060e10440bc849f0b460dc41f384770642027c11cc7f30c4e08e41f7873a882305e424f80b30d221fcc31383ef001500ce01980910ebd0c1e18384110afe16a431d803d016e087405e844506e21a54335824f0e32027c1a780d301061a8a31dc5a907e611141b8832b0a2f0a942d044458942168a208c30709420ac405b8411007a1c1431d84450a2e1622222c4a1088a168a31dc5c70a2f102c16184858c761f62222c371090a087405e85a70cd6102c28b84450ae11c46365829f07a1104618385a90942168c3a385a0860f0c1c01e80b70e0a1d7c01e87050b460dc4335809f0c4e1ebc0694307816e0abc18385a306e216a42d0871108211d7e05980330c4e1eba382c0ab0122034a34ac3710d2a15c2378c37108f70fdc208c2a506550d4e2bf85a90b460dc42b885170de10cae3e98352860f02cc1954033894202cc195806b01a60abc019873c80d7128405980d301a201ac0e242738d1216d203cc30700f20c8a05bc0b70b5908be0b88151030a0744139422b82ea061205bc0b70b49031e13d827900ca072c37a40b7845602dc05580c701f307ec066c5d1042d02de11580b7007a10340fd8099023a033c08880f90c8208bc3fe40b784560cf40668339055e07ec04c80b686a70c7c23b847b09b21f6c1f0422b8456167a18bc00b012f00c404b875e80f70c5c2d4857f0b561c1433686d10f5601ec16b8353089a1042378c6f1062f16a42d087710b45047601b811d019d08ae18b879106721fac1b8822b013e19aa3f5c6890b8508ae115803d0ff21fac0678111023a19041178071081a06323f5c03d0fee05c43118251081a177c0c6475f819e1bbe08887ea862f1e4418b8339013e1bbc33585a2862f1fec3c8803d0672033410e80bd0b52))) (q (ReplayFast.packedGroup 6 0x14d2038c2cf097a108408782f300e211ba0a2c05301ee1cc42f785a30b4a0e0c13d80ff021d03de02982770b4604cc2d2827b01fe018c0a2851b038e03dc2f18058828b12641c184e708b2043c30087e5059d04ce02985ee821f0d9c39240eb80ca1a7c14d4069802216b2029c053021e0814034810b01d61692034c133021e0234008827f035e01a43c386b282671adc087c0530afe03a600880d98d2e093438f80c3898e10d42e6405380a616aa060c3670b89022e35785a480d303a406040618d6e15fa02dc57d0d5e165a029c0110b5a016c02984a30e5e169202dc06900a6094402d848f094602f43d484bf097a0d3c210808b00c20bd419f87dc81170e1c26e86730eed016e1c184ed08be116c02d80b905f6128c030834f097d01a6029825100d1021e25a84b7010e0b3a034c58f0e62021c2d1870b06da01a2043c38300d30bcc1b3806189da0eac22f85d480b70e0c241848d066a1f12029c0110b5a01a410e80530b4a042c32781af00b603c43b6405b86b20044030405380d20944061805b035e126c045851b09d613a43c9805305f6168c1b6845b08b21d742d482cf04fe0a9402280ff010e1682061c25101da03c4335851b0b45016e034849b04a2004410e867900b6022e27584e9070e1f7a034c08b0b1e1694129825502160d641cd864f0d3e12fc36a8069094e1d92045c08b04a2163c2d1870b06da13ac276849708be11642d486010ed216842ea825e8117094428d40878ce61ba2032c35b085e130a030c2610a561a7c25f84c30daa129c16a84fc8023018413c827b00ca040404380110b55021e25286d10cda135c1aa835b0362103c3024061802209642d586d106aa0d6c04580870afe023430f866500c2030c0ce408b84b61dcc14d81a2810f00442d586d106b60d5412c825b0ae2021c03081070c0a1e3c2444087802216ac12487bd03f61b441ad8355094a0944041808701160c4c18781630b4e1e3c2a98541090213fc09987810c4a16a2061c0d90cf901ee2a983cc80c309fc061806106210046008807b01d715fc05ac0b50cfa15c409f81490636169a03dc55904f2004413d806502020e4407581cb0972033403d80bf0116020c27c86590b1d03ae05a857080f70b7c1bd84d880bb0b8c03d40298052013c008805d01d609e40e4804f002210e41b484c50946135c225870881d7133c12887bd0872179421884090d96085414f848f09620bcc3c081c080bb00a42b58647002100a62d5805d005200441c884a5074d01762d5802900220e44252827904f607340e582d08053013c2b5825104ae16ac014858f0ae210f4304805d00621cf202ec40902b6182431580370dcd00a612b856b0b1e00a42bf825904b60172073c09b0153023c0a3821080bb1b441aa835b05361414336877304fe0bbc302853b0a4a017404d8001028e064204dc22f09ed013e04d80110722039c0278599015217241b480c5021e15e2027c04f013600441c8814504f209ec03280eb0a9a11e436086f4828b013c04d80110722043e13d854d018d02a61c880a881d7019426b872303620cc2054c4a50d8a135c2138278809f026c07380eb002202a43238593009e09ca054c0a90b3903ae0088569040e0da4062856501d61e342b340eb849a1c7c20984cc81cf026c0088391082215ac087812106d203142bc80c704f603ac07387230cd60b7c2a385be821f15ac208809b002205140278445021e073a222c279072205240e58209088a198a027c3f9052209741c8804e839f02d42ba41458cae15fa087c2f5067609e413d81c901fe19141d6835f06da136c22587e108dd013e13c827b0efa01940a2814d029213c428e8527021e013c0e744118822172404d80a88823026c0088391082216aa213c1b108891046252862f074f135c13c827b036201943918331839e147c0874207815215b204dc7bd013600442b586570b4e15fc1b480c50c8e15c42d0814907f20a443be40b7816e085a04dc011040e0d3c36885aa805316ac12881fb00521e0404d42078b4e0cc4103856b0f7a16ac12d82570afe04841d3836d094a12f421484d50da20d54268863d0b450cc6103856b05661ef412881fb00521e0420842078b4e1ef4213825904b609442b585a10b5615fc1fc8291094a1b4412e869f097a0d6c2118605040e016c33485a3054602cc1988640840f0bfc148869b011e154c24082070799109e3de81fb04a200a41c9c7810b510dce1ad82ca86d709ec13c810105350d761b887508623096c12c85d885df10bc213854085cf14242a182ee856b02843b586a882230bcc22182e6816b1104227409b83f602642f6835c80d7026c0b28216805307ec008856b022201ac04c81210726170c2de82a507ee02d4067802905760a442f685c8822315ac0fd811102be17fa088c011056a0f6403582b102220c44195c3f707e616e2188c01107221e8c1b9831106a60a9422284d30ea60f7215ac3d9094a01ac15885c3022216f41fb82a5065504461b5833b081a0ad408845598f7a07ec32d454d81ce1c8c23c82248a8f020c19b86e4888b09ec13c8065088908e60a38238822300f40884197893e065a1ffc49b0e0d0b7e25282de832f0ffc0cb454582c21eca11dc49f0475020610180808a7f12bc264412982521bfa198c337066114be24c87ee8a33090430b423d847a) (q (ReplayFast.packedGroup 6 0x130c33084a705aa082404d81a287df094c13c42e3832e02ac17143eb815e033a1e8c12500b106f61b1871e804b07740d8815f07aa0074012816307b2035c07981bd0ce90b6e1e882db08d10fa61c0836a8443057c3cf829a8237067c110811a852b052c14a83cc82370a14143811b0a6d0f9e0ef861887cb075423743e3823604bc02c43e1872213121ecc1dd02be06c42fa8684878f103423542c585ea0b121e1c2fb07590e8e17d83a30661096e206825a878319cc23842f7842a0bda1dfc55708a50eee1af827786ca0b3a026c3910099097e097811b04ed06be12f81ae86d709641b5421b8482086a1c8c3b90722167a1dcc0290d2d0e463268439091610240f486a707a10d2617681790d220ab217bc17905bd088609786de811711f4110808a85830bdc1604347868e0d2213ec15f04f90bc617d864284b70bd423941f784b605cc0fb42c3858a0b0c16d82ce84ef016429b827108e1076e13b81da8597103416540ad867202b207bc2f101ed0e162048384867b0e4419e42fd87220bf21c5c39107150eb61d685a487570eac2d243a9875216921d2c3a50b490ebe1d785a4825704ac2d2412f825e169208ac1150b49046608c85a48237046c2d2436186c216921afc35f0b4904b609685a4866f0cdc2d2433b867616921d0c3a10b490e8e1d185a485f70bec2d242f785ee169217ac2f50b490e7e1cf85a4870f0e1c2d24381870216921c1c3830b490bce17985a486cf0d9c2d2436586ca1692090c1210b49049609285a486d30da42d2439d873a1692093c1270b4907de117827303ed0b2e0f486be8347068c16543a78fe205d429e861c86670ccc0e0437f8d1a069a1bdc2030f9d054e0a98173045217ca1bac40b0d15043e0bc81e90ce21b7c0874373877e002a08bc1170a6d02b613980ac80d707ec035436b83ca139a1aac22904090d3611481e9086a097c23543358fe20352199c10f006e1b7a198c6df0511063e133818e865f02bc1194329812e0c6e05780588627061c0bb8058811f0974047855286230dd43918396861f08a410a817903ed0c2e22f826909d903ae07585a8821f043c2d442f98de616a2177c3e70b510bb630d85a8809b01342d442e387de16a211dc23b0b510b7e30185a8806b00d42d442d18bba16a2158c7e90b51065e0cb85a880db01b42d442af8e1a16a2155c3c10b510a6e34985a882ef05dc2d4429387c616a20b9c1730b5109ce15585a884e311742d4426188c216a212fc4570b51096e1e185a882f305e42d44259892e16a2117c49d0b5108a620185a8842b127c2d4420b87fa16a2103c4010b51070e1ec81c282f70f640bd420587d216a20fbc3eb0b5107d61f285a883cb116c2d441dd877616a20e7c3d9056107261ec84628383173c2d441b187f616a20d7c43308d106ae0f486fc8137082c04780890135032e3f880cb0c39026e04d80648347018c29d419d848e1bea0c7c1e90e1e126c33d87f10f2e0ffa0b1c0310f4101a60b8806882b31934263414d86b2130a0a2c42b0a7100a60088028826708040b8850f07fd04460558203023a0ffa032c77300ca1a7c29d400386160ca41bf83890005034620580d0821f100c3d38780815b0c34056832e8217129c21184ba820f0be4238410185da0c9207ac321063e028c389402d881200b2075c1770fcd03a621584c2819b12dc1a640bf82be10240c740b581de14b2045c2a507ee0f82043c2d3079102162ad845480f7080c0f2407180aa07740ac406982aa061a031c14d0ef5014e1ab8351062601ea008c069010e004405a805280b707c42c740538afe03a4008401781ea09c2008c5ab019a0044099808b0b0d004600880cd002e014c046861f08f219f433284bd027e0f1c21086930b4d014e029805b05ea177c375405b80a609ec2c180bd01fe016c19f82ad0b0a1af42c482910d420d3c30983a9017e01861b6866a80b7116c1c187e30a5e043c25a82ce802f016c2bf808d05661b341ad861f08f207cc0fa867d0cca12f400b83c70a61016e02d80bd00c20c7419f80530d9a09ec1a780ff07520db43ae85170b51018602980610b8216dc30f827907ee11f40f9827b0cce0404083878305260212030c05304f60404029827b020e03fc13c8383055e126c366834f06aa0d6c2f583ab06d60bcc2ec81ab01720ccc246830b0216018a02dc0530b06162c1fb827b04f20404075805b0f06051202dc69f08ea0ecc1dc84bf06e612f2008c0cd00b60184008405b8266016a030c05305ea09ec13c80ff02020724030857d011a1b3433280eb069e0a342b7825f022214041c082ce80b7161c35b805a80230e44029801100e20ab40d1819d0d7a09ec13c869f0202041c0b1857d0b2616640d6c08d0efd067602980bd067e068c0ce80ff035a06bc2c187c70b2506be17f82a50eba0db415a83a90f7e15f20d6c58b0f8e166a0d1c5850d6e1652038c31d00e10676029827a832303bc1be414580a609ec13c8101020e03ac2ec40cd819a16ac124805304f609e408080eb0ae103de21d840708d1021e09985a480e30e0c04380f7094612dc25a84df00e1021e043851a819b0adc066410b88b20b3a066c1450322167405080530cd61aa4114827b04f207dc0d68101020e042c3b380cc83230514029801104f609e434f8101020e042c2c7816381421c2c114837d035a) (ReplayFast.packedGroup 6 0x94404842498f3e11aa01cc03900b1089e0ef824d098e123c113424583d2102400d809081d7076c12d40a3814603aa121c0110ad904d609a818c831f063c2b8402f805e15c209bc1370ae102be0578570808f011c2b8423d87ca15c211dc3e70ae108ce1688570805b00b42b8407180e215c2118c3850ae103160628570845b08f42b8422b8d7215c2113c24b0ae1089638e857084370a0c2b841d383a615c210ac6c90ae1083e2aa857083ab07542b8420b8c1215c2102c6290ae107e630785708087010c2b8419983321122024c0490ae107de1278570832706640c941a7834e15c2025c04b0ae107be2238570834b06942b841a9835215c20f1c4370ae10786221857083bf11042b8415182a215c20edc1df0ae1055e0ab857083af090c2b841d1849215c20e6c49105dd072e0ed8570816b03c405a41bf806616420ddc35f0702032a0dcc571049e1852040c6df050900d60408034836f0bd4103825e836b0a94049419d8362066e21d82da832f081c157416582ca082c3454195887a15c20c5c2f50315063e20482a082f70d84060415b82b615c2037c47105ba0bf424a805500de04d609a817a81830b3c1b280c0831704641d64185869e0e320c1c7010ae101b61a4817900d906060f1857080cf019c3e0829882fb09142b84169827e086a09bc2450b5503be1d9817d07660fe41e682a507f219a40f082a507f20ecc1ee81b7028604dc15283b307f20f741e482b902d210b418280ef05cd05fe014808482fb0fe414a4137852204da09cc105021a142a077c32301de1f5a09bc3b307f20f341e4814b0286066c212842d026e04e428684f5061205761a8831482730434082850b027209e209ec31506060c042f04139837206d209bc3b307f20f241e6819b04fd045608a83d082570bd40c5407380e60bf208bc1d70999042e2b983c681d70954112404f8022013a072c10b097610a42a040d7894e12a429d40d5847e057203dc1f90e5100e617f833b00aa00e403d82d901ad02060bc8207010100d610a8179006a08d2069c30b07c60eaa065c2f5074902ce10381f6812f03f4102409187c60a22040c2650dbe14dc3634053881a014a03dc0590cde04ac16080d505461302034c037007a00cc36e80690466168404f86da80d305e410a8033063a0ffc36e8491046603ac18d4053807a0cec16240338066032c2d140338b4602cc25086270016168c05980970062014c01980bd02ea09b40df818502c2013c2d640538b4602cc1198175094201ec31383168067168c25080b30c4e00cc3d785a3012200ce25080b30c4e00cc065800a8067007c0408581094202cc0068031019e034c19b83390b5e01a402a805702ea071432081ef037e06140c6813f02c20fc42d982910066083c12e805281031284059862703f61a1c0ba8399061a0202023c2cd05c2011c1bf40cb8406121418681750101032604880ce815f074411540698166025a017c0310dd9008e100817102aa04f403481bb03be1b5c0ca401f803e045c05781830192065a00fc0af005e007c05984a10d2206043138022803f02bc00f81cb0156032c07280238046002a072c01f026d032e017823b0a6e0634206802f047614dc05781cd0196007c0728137823e035a072c155027e020c316819d0b921c5c2de40cb803e00bc11d8537025a063c11382f3071e0d1436f82fb075d007e065801f015600bc11982cb067a05fa065c0cb005e08ec29b80af026e04e4165818f067a0bcc1d1817f02361b7c11884ef01ca0eac1a3838e803f032c017823b0a6e0634057800b0662007c15f833d05f500be057817d02ea1fc412b822d0511007e00f802e84af06040b887f6847709941974227825a0bcc1e186de8397187419a41818c3a1fc4067417f8dbe079c30e87f1022e033c08d83a301be13ba08bc0af02fe00dc36f8232815f045c0e58171015e06043f6421f88ea0f7a0c0c1cb022e00dc0c08330815f072c0ba80ae8397045c0cf81cb0a6e0a0419740af815e08b433d8058822f045c1d34205868a0e2a0e6c23b0665072e0c283a7032f00dc19840b985da0b8c17b8197006a0e4c1568037038e02e208cc12b023201620b7c35905a9005e27384eb0dba071c00b40f5839a072c27d405f86761b82000c001014d00ae1a784210e05000600082570b3e0004128825700be03d42b5816f04520814015813f0bd215fa102c1e90bf619ec189416f8d6a167a07cc16106e9019e033839681eb0dc405083250546000407a822702ce017c19084770e6a112c1aa405f80020dc402f80a101ea0c84192822708ee0f6c39a40f588fe087c190405f8002095c028c56b0b3e07a40ce402b8482167a000c35d06e2172c0d084db0cc6028c23b84ad0956112c111831f02ce06dc15183db040a03e41f8839500be142402880f50eb2140c29182d3057a00ac000816e80bf0dc40d084ad09b612ac2e580a30cc6088c0db8477063e0f6c07c839502ce112c151820507e20aa402f82bd05a614a2033c06707290aa61b881a109b611dc255831f055214441df42f3825a0a22163c4fd0aa1062e179829e823b0ef42048710810b0a941d9829106a619dc0f083dd0cd203bc0db834b010901ae20682f5058d001e0af80070062058c035818b03b205ea040c0ab01220474040805881cf019428280e685ab141434f84bf0daa)))) (q (q (ReplayFast.packedGroup 6 0x73c02b824903e5069e0bc8354834305d40d040b18162085c099848f04bd053e0868232828b04cc0a240ed81da044412f405780ae090a0a2c1a70375023e148814480eb0bd41d683af036601d41b38079059e044411e401385220fe418c83cf07921c9c00983b7011e13cc290814e820f081c08382dd03d900ae01583a4848706cc05741ef824e0594367404b83de012a045c08b075d089608283aa83a70eac015846e81030894089812303a6020211ac12f0e99088e12086510c2106860d3823481cb160c00b858d07ee0a943aa80930f6202842c48251017615f2063c57d0ace0284192408781ca1634111858307ee0a9434087b109b2112c226845106f2031c2c483b3010e0a4433440c7817a10240d08581018e08c40ed819508d906863cf860a81cb068400b408786f20ddc37c85130852021c0724223863a073c0d0805280cf0c4403341ed81f606bc07a818483ab044420f41c9854e024a0dec1f504be0ab20c2c10d037905ae00b85aa811701e41d6846f068a07540824079802e022c1b0802b0f7601e402785b480f301e4172836104ba0b3a015c02b011501e60458421069e1c0c210834f002e01e4130408b86c21b8c172808b01ea097a045c361002a0bd4045816b08e206140f68537035e06cc0dd41858832094c00a8421069e073c0298017039105ae206801481170b941674015802a01e61b087ba802b0b9412182e5030a03d42dc8017069e10841308421069e097c2df86a305fe1a8400a828f04a60d4c152836d064601e40dd824f04a21664045822302d613dc06b84ba830b0b940c2832b021a03d41294185830a1682121c4150485061600b834f084209841488421030909862de85c907f20a44399425f822a03440e1425d882a095212cc41505ca090e1b082ce8393167c2618242838f071c0e48135006e06ba12bc127047e0a2a0d7c1b1035e016212ac40d05ea181a129c22901f6070c0de839f01fa0f02117c0f5045e0b3a127c0c50385092e36f826305020bec0e4847081eb03d407682ce849309c4149867100b108e6123823909660d8c2644239869a08e2122c34f048e133211cc2cf0fc21eda083c207020d083612681ad0b01080608683548097012c0d441d1813207441754125824a0d841d541f38ce61dd20dac44b036a04320f2c4cf04e9072626781c883ab133c1c741c389ce16b20dec4e90b5906ee27685ac83670e1c2d641b184d616b20d7c2690b59069e13685ac833b09bc2d6418f871216b20c5c2610b59059613385ac82bb138c2d6413989c216b2099c45f0b59044622c85ac821b07942d6410589ca16b207dc2590b5903d625b85ac81db12d42d640d1893216b2062c49b0b5902ee00f8244816b07740ce40af8676062a054c30102b9001e2048006814b07740b240238812008a044c1b1035d00b60ed802c8037007c00d4083832a063a03fc16101a101f605d807d00fd01d61c085ac80e300442b54069815214143d28208808315fc02080690a0a02a4099858e80d302d40b840418afe05c40578089002215ac020807100ea0d3c1cb820d01fe020c01980fb0cd6027c05280cf02ea01a2052c111062d01d602080c480e305c42bf8089027e010400880af0ad600cc07d80c5069e1a8c0418070808300442b58041020a09ec07681a68083141405480110ad60874020814109ea14540524041841207cc03a84f50a0e03d413f8279021a04e40d9804082671d24099417182e216aa052c0a5034f19ac019408982e202242d541338bd208e409983ee811315fc1b683b9015e022424d872109d609442e683e1018a169c05485f704f609e403a810501e902262bf858f034e0fb41298088834f0ee4057836d06d605b4044c0890bd102d61dc81b8811302d42f383b9011208e40dc40af805216b2038c1f70222002c0188071015d05c60b7857e82a3070c0d341338f4a03d2057c0af065103ee24d8151040205c409980fb03a904760ed8229005d04561c185ac80e701cc23440d38dbe0a0417d847280ab005c2de4051848616d200bc05506be12cc324805506be0f8400b85ad022a034c02780510b01045602a84b30379015602a836907c1015602a80170b5a0474167804f01a604542c0843f07760934266411d802e16b421a84b101a6013c08a8581049a131a08ac01700a301441b480c48163046419b80b080a3014406dc1490cfa15aa069c04f0b65015602a8369048e1f0a066c435059a0472065c1e904b503061da8425079501562fe82470972030426640178496092400b83810bf9005e065801701a60bc402a40cb84960eea00bc24b019609dc00b86328197005c1af8632802f036c065843f0842005c06683f50b41033612581bb059d032e21f8439002e092c167838106be032c06685b881b710fc12584af06d60e041674017802e0e043f08017073a18ca00bc01705ea0e842d080cd895e13141b5863308420fd42d3405589da119431940178496005c02a83bb022a0eaa00bc4af04960eec1d58017090e1aec29f82cf01b60332125c43504930da4319422f87d216b2028c5ad00a20922001c339007a1034155822f04e6000c1614051817a0f14027805084930f14027862f0b6902ce3c585aa815b08bc056406d85da0ab418e803300d900e619d803d0f0a00e2056c0b3015a002a048c22904921294225827109ae) (q (ReplayFast.packedGroup 6 0xdcc00040cd819a000205cc0b9000103e60d5800081ef1b6400040ef8bda000205dc0bb000103ae0ad80008107020c00040b5816a0002052c0a50001008e0118000804b009400040e987220002070c19b0001001e00380008113022400040df84fa000206dc2e3000103661ec800081af03e400040d582c60002068c2f90001030e16f800081830a6c00040bf83ba000203fc07f000102de05f8000805b00b400040b381ee0002058c231000102be2028000815b153c00040a98f76000204ec545000102563e88000812719fc000408f87c20002046c18300010206105800080fb10cc000407b87aa000203ac155000101b60b0800080c70a74000404f87a60002025c3d7000101261de800080870654000403b8812000201ac439000100ae0af80008033102c0004013800200d40364011844200060008011009e167c093803b0395000600086890021000e22587b0800300440278001007615cc00c82b3000600ac024858d002608fc11681570842025404e81a9034a04ec021803f03f1012601d817d03be1ed4326808a800700ec00140198076000c01580490b7a1634206823f045a055c102801900f50126008803b0b4e05f40ef821504720d3c11383b307e6159c2c1810b0476112c174809307be1d3c1cd82a701fe04240818511033e13ec0b6857c805700ec2b985b50b0209340ef81570352012c024864d00c60384265400381520c1c2da40018022013c01d8001000600ac03a803b0b4e16d42b5820d03be023408b402b8b4e0a4401d8013084200ac00f858e805716d40df81f70f121a82001c0010076004402785730056000c03ac1d70102163a001c03b0ae616d42d7856b03be0234085821103ee000a015c03b00ea007c2ce8593047208ac01e840d005501d600885a7007616d42d78591037e077c01e840d06e2042c0e0818d08960fcc0b3821f09a90006008804f0b4e000403a81ad0ad5004e2d383f90076004a03ac03b0152167a000c00103e2009e30f856a800713342e6813f083a0692000c0110002013c01d8027000608e408e85c3015a16f2013c011000200ec0278573004e087401d8573026e168401e840d00560a12013c5a707e60ecc008804f007616d42d785b103be00f420683390216112c04983df0546059c013818880cf07a417a81b704aa032c087828904b209c41d580fd03c900ee058806700fa035401d406780fa019c01d81530129019e2d5803b00fa08fc03a816900ce169a03ac03b0b4e01f411f809d00ea04fc03dc76f042501d611f80678c7e1084057403b8b4e00ec215866d002100ee0478011009e16042c682470b4e005c11c83f300ea02cc09f8143029601ec2c180670afa067c089803a80f7052c0a1829107ea10842128245027901d61ab842d00e9019e008858d002e01ec16484ad06de0d44033407b8022163400b80010b4e013c2c08239076602dc03d84f50bc214cc22681c8816f091c251808a816707a400885a704720fcc00b863f0e2e0304210842d0b060914206847308d60ba422583950e86024a058c0110c5e169a047c5a7011e036a057c7b702b1023e03e801f00b617dc2d3407d8022013c2cf401180fa023c00840a983ae060437d408f83ae06040474097821a16f40f4810680fb01f4008823f012e079c29b81af02260a1a04bc23f011f0a141458123035d01f62d3807d0022091c34b808b8186192a042c1e9081a0a24015c65f026900462cf801101b2010401540118b56169c015801106b203a203ec0b30afd000e00185ae80270a44054873306ae004a008c0110d2e06e203ac2970e6500462cf8011005605c40e8856a80c707f42f882188007000c2d840618b0205bc2da405f821a011404b81c2808b03ec0c24039821a065a015c017005607bc01580450b3a018c01c856d00c2170c08a805e80c30284030805f8376017c36740638b4e00ac02281af046a06c429b859d04ae04dc3c6858c808b011401581e9024e0a22022c045005606bc09781b10a6e0bec0e983ab024a044403a4045805606bc11a81b10a6e04e4082815d022a04bc0b282fb04aa11bc04581d70a6e0cfc277804501be0664094841700f9017e09983e2807304b4367402b802e167c03880630b4e00e4015831d0066034419b8115065a035c2e88099016100ae01c8337022a169c04285a10056076405740398b4e167c04785c300be031405b81fb034203ac01c85bc81d70acc14882ad01de05e41bd81cd061d02de2e1857f029202dc2de803d00a6015c0e782b0816f0acc38b81b5055a069a02fc0d7013202dc2de833b007a017c079811905ea04cc0f940b78b860acc1fc8291055a03bc07d81b5045207d41d88491016d035e2ce878d0afd023e2d381b30b4202161fc808e80c7167c008856b0b4e167c042806280570bd4015825a810b03b419b811502420ea41b0807586ce0b3a031c0110ad6035c019806301d500e608c80390065018e0e8857f00ea0ab403183f30ba60802031c03300c610840a780850b41035e06b85c301d701d42de83f901d501d6090833b00e903ae0da817f01d608ca06bc0d707e6053c075c1e303c208ba06bc1d10afe14143c7869f00c6108421480eb029e068c04280d70b25068e2ca80d7834617a2031c5050836130c25e806306b6035a0d0c0c5034107b617a810d00ae07ca0d9c2f500a6) (ReplayFast.packedGroup 5 0x4c0d782fb01f211c400a82248007006400d801d002e009c001803b03d2007c179859d00b60944104813f0bae061a001c03b03d20bcc128866d0842000c23540278002005c2c681e9094a0bcc1288086803b009c00d80010032005c009803b003a00e42c6856b00aa167405083f7054a07c408086a88073039c00080130b06159c2be82a5056a031c26980e4803b004c05d801d0235006e013801900350076000824b00fa034a00dc1e90076005c2d584a5097e19b43b982d7084211ac22584d509ae0d0c07882c68033006400d801f003600e40008013007607a400e806f02661fc200ec001002600ec0f4828900de04440e3401b803a00e40b28013007607a4144801b0ef1007600e857f00b6039c30f856c80730064053402b81ce16aa00ec013007607a407580b10102061c00e803f008e0a7a013c01303ae0604075803b0071006607482470115004e0098019048e024a009c013003e004c000811f007a0212009c013047e0adc00c804e802716ac00980e70afd004e00881d70032060407581870e9605d436f877904350046013857e800300040098010804b064433b4013817200f406d401180e2167c00980018002005c0008045004a000400880ff005602fc114807b00ce07a4056801d016d00460088024809f08fc04e4045821a08a402282f501660224117403980860172012c0010452009401c8045808a02fc08680e101e901360268590808b03ec05f810d037900e60228038809b07c404d4045800205ac0f48090804b0004012857f03da009e02d8026804b009401cc0290b3d009600080b5019500060128095000100960008045011a03ec114802b00e600e411480c101b2037c0b9800b014a009401880d5067a02fc04c86ef019e119c19381f4807302fc027805080030234026800101d203ec05f808f0072017a026c045008216442c081f1017e16d404d822901d6013a022c045020a0132027c07b009e0a3421083590da61882026c045011a0304210814d012e0acc026409d8ca60bac30b809c808b08e40468073008a16742be80e7020501160468045045203ec05f80d10afe039c04b82b3055a04340fa40d1820601ce07d818b00e501162bf81f1045204340f482dd01ea0344361804482071de40e5408d811a040c04ac0bf0129040e08180410b3d0416120822904461464175809d83fe027400541038472023207fc0290b6902362d5808d08421bda046c08d018300ac06040c3851a012a046c08d016b108433685aa811b15fc02d85f901810176046805d035101ce0bb80c2809b03ec05f810d045202d407a8073038607d4054818f05590006026800081fb))) (q (ReplayFast.packedGroup 4 0x94006400b801e023c00580cd0b99002e01a807f01fa002c03a80ae8023023c00c85cc801f003400780010026010401480330046004417f85a10fae0a941b681450cee046404f87ac801f003400780130076008c005803101aa0764339811907d5003e00180130b6a003401d803300460c74344800b018a00c406a867303d6067407986e7002a0cf2006c01d0afe00bc0208001005200ec006813100ea0044073859d00aa07c41fb85e90072051c2e180690a0a0bfc15280a30fae152c278837d0a060d0400780a9018500460098057005a19cc03c825a801b000401d8029004e039c02a859d00160fdc0f8800d00da17a40a080690a0a152c27885030072170c152800f00220a341a080a9009500e60098121066e0454076817b0751009e013800a805f000c2bf85b50006013400e402d8026000417a833b00a60e9408a81ce804f004c018833b00c601aa00ec01d004b004c01d81db004600bc005401d803a008607481b8803b010c01d81db016205c400e801f825600b200ec013000203ac018802102a20622003c0010026037c003855f01dd003e00d82bb0fea051c007401b817a004a00cc5f901ed005624880d68027000c038859e800715240014011804a1d72001c0190022000c096803b00261b3a008c003003207bc008401383d2) (q (ReplayFast.packedGroup 3 0x34002808f0016002401d800f0002004c00180110066002c055800501d200d400b8041098e023c00486f10b5e00f400980dd0fd900460018005002e01042c0859103e20042007c0e9006a1734024811103aa11ac0ec8192801b0084002c00f001a01040058005003e02c2006c0010006004c2da800b00ee003400c80ab040600cc18e81cf00a616bc00a801b018a068411b8119033a016401b80c88037000c000801b054a08742da847b06f219dc24980648033000c2c0804d0026076c090820e802b004c0ed80830102083c01b81c4801b000c030400b801600340748035011e038c263400d801a003e015857e801b) (ReplayFast.packedGroup 0 0x2001c04c80128003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480437 : (runProg 5 (evenMask 217) (s2480437,get4 s2480437 0) p2480437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h14 h28 h29 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h106 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u78 := (R (R (R Z3964 u14 14) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u42 := (R (R (R Z4056 u29 29) u93 93) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1276 121),(R u120 Z2679 120),(R u1 Z6 1)⟩,⟨Z436,Z1634,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z436⟩,⟨Z764,(R u57 (R u42 Z2070 42) 57),Z3328,Z764⟩,⟨(R u84 Z1002 84),Z2411,Z4019,(R u84 Z1002 84)⟩⟩,⟨⟨(R u65 Z68 65),Z1355,Z2753,(R u65 Z68 65)⟩,⟨Z503,(R (R Z1763 u97 97) u106 106),(R u121 Z3041 121),Z503⟩,⟨(R u78 Z797 78),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488,(R u78 Z797 78)⟩,⟨(R (R Z1102 u30 30) u150 150),Z2472,(R (R Z4053 u29 29) u93 93),(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1539,(R u120 Z2794 120),(R (R Z269 u5 5) u14 14)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1866,(R (R (R Z3183 u30 30) u58 58) u190 190),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z869,Z2276,Z3670,Z869⟩,⟨(R u71 Z1165 71),(R u121 Z2525 121),Z4142,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1579 u29 29),Z2850,(R u7 Z340 7)⟩,⟨(R u78 Z696 78),(R u101 Z1937 101),Z3253,(R u78 Z696 78)⟩,⟨(R u84 Z906 84),(R u78 Z2359 78),Z3866,(R u84 Z906 84)⟩,⟨Z1222,(R (R Z2618 u59 59) u179 179),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u120 (R u84 Z2686 84) 120),(R u65 Z31 65)⟩,⟨(R u42 Z450 42),(R (R Z1657 u92 92) u128 128),(R u121 Z2938 121),(R u42 Z450 42)⟩,⟨Z776,(R u57 Z2083 57),Z3382,Z776⟩,⟨(R u84 Z1019 84),Z2420,Z4028,(R u84 Z1019 84)⟩⟩,⟨⟨Z141,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2770,Z141⟩,⟨(R Z519 u3 3),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z3111 57),(R Z519 u3 3)⟩,⟨Z801,Z2217,Z3548,Z801⟩,⟨Z1128,(R Z2484 u128 128),(R (R Z4060 u29 29) u93 93),Z1128⟩⟩,⟨⟨(R u78 Z290 78),(R u78 Z1543 78),Z2804,(R u78 Z290 78)⟩,⟨Z577,(R u37 Z1885 37),(R (R Z3207 u122 122) u128 128),Z577⟩,⟨Z882,(R u101 Z2316 101),Z3746,Z882⟩,⟨Z1182,(R (R Z2562 u58 58) u178 178),Z4156,Z1182⟩⟩,⟨⟨(R u7 Z344 7),Z1588,(R (R u120 Z2906 120) u128 128),(R u7 Z344 7)⟩,⟨(R u7 Z713 7),Z2011,(R Z3259 u128 128),(R u7 Z713 7)⟩,⟨Z928,(R u78 Z2371 78),Z3943,Z928⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2643,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2710 37),(R u1 Z39 1)⟩,⟨(R u78 Z467 78),(R u42 Z1726 42),(R u121 Z2943 121),(R u78 Z467 78)⟩,⟨(R u78 Z785 78),(R u42 Z2126 42),Z3388,(R u78 Z785 78)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2435,Z4035,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u84 Z181 84),Z1386,(R Z2776 u56 56),(R u84 Z181 84)⟩,⟨Z526,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3136 121),Z526⟩,⟨Z811,Z2221,Z3641,Z811⟩,⟨(R u7 Z1139 7),Z2488,Z4071,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1553,Z2824,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z595 u92 92),(R u37 Z1906 37),Z3225,(R Z595 u92 92)⟩,⟨(R u84 Z891 84),(R u42 Z2330 42),Z3757,(R u84 Z891 84)⟩,⟨(R u84 Z1209 84),(R Z2588 u122 122),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1600 u93 93),(R (R u120 Z2910 120) u128 128),(R u71 Z368 71)⟩,⟨(R u7 Z725 7),(R u120 Z2049 120),Z3317,(R u7 Z725 7)⟩,⟨(R u84 Z945 84),Z2388,(R (R Z4001 u29 29) u93 93),(R u84 Z945 84)⟩,⟨(R u57 Z1239 57),Z2647,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1339 u122 122),(R u101 Z2734 101),(R u65 Z63 65)⟩,⟨(R u78 Z478 78),(R u42 Z1732 42),(R u121 Z3037 121),(R u78 Z478 78)⟩,⟨Z791,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3427,Z791⟩,⟨Z1076,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4044,Z1076⟩⟩,⟨⟨Z185,(R Z1391 u92 92),(R u120 Z2790 120),Z185⟩,⟨Z538,(R (R Z1839 u44 44) u164 164),Z3158,Z538⟩,⟨(R u65 Z847 65),Z2258,Z3663,(R u65 Z847 65)⟩,⟨(R u7 Z1149 7),(R u57 Z2499 57),Z4108,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1562,(R u120 Z2834 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u78 Z626 78),(R u37 Z1915 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z626 78)⟩,⟨(R u84 Z902 84),(R u42 Z2341 42),Z3823,(R u84 Z902 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2594,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2925 57),(R u1 Z389 1)⟩,⟨(R u71 Z746 71),(R u120 Z2056 120),Z3322,(R u71 Z746 71)⟩,⟨(R u84 Z952 84),Z2401,Z4011,(R u84 Z952 84)⟩,⟨(R u57 Z1251 57),(R u60 Z2661 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z1277 121),(R u120 (R u84 Z2680 84) 120),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z440,(R Z1653 u92 92),(R u121 Z2935 121),Z440⟩,⟨Z765,(R u57 (R u42 Z2074 42) 57),Z3351,Z765⟩,⟨(R u84 Z1008 84),Z2414,Z4022,(R u84 Z1008 84)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2758,(R u65 Z69 65)⟩,⟨Z512,Z1765,Z3105,Z512⟩,⟨(R u78 Z798 78),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3505,(R u78 Z798 78)⟩,⟨Z1123,Z2479,(R (R Z4057 u29 29) u93 93),Z1123⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1540 78),(R u120 Z2795 120),(R u78 Z287 78)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1868,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z871,(R u37 Z2278 37),Z3689,Z871⟩,⟨(R u71 Z1167 71),(R u121 Z2529 121),Z4145,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1584,(R Z2858 u103 103),(R u7 Z341 7)⟩,⟨(R u78 Z697 78),(R u101 Z1938 101),Z3256,(R u78 Z697 78)⟩,⟨Z908,(R u78 Z2365 78),Z3868,Z908⟩,⟨(R u120 Z1223 120),Z2639,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u84 Z2689 84),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u42 Z455 42),(R (R Z1658 u92 92) u128 128),(R u121 Z2939 121),(R u42 Z455 42)⟩,⟨Z777,(R u121 Z2102 121),Z3384,Z777⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2430 u103 103),Z4029,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1378,Z2771,(R (R Z162 u3 3) u20 20)⟩,⟨Z522,Z1799,(R u57 Z3116 57),Z522⟩,⟨Z802,Z2218,Z3610,Z802⟩,⟨Z1129,(R Z2485 u128 128),(R (R Z4063 u29 29) u93 93),Z1129⟩⟩,⟨⟨(R u78 Z293 78),Z1544,Z2806,(R u78 Z293 78)⟩,⟨Z579,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3209 u122 122),Z579⟩,⟨Z883,(R u101 Z2317 101),Z3753,Z883⟩,⟨Z1184,(R (R Z2563 u58 58) u178 178),Z1184,Z1184⟩⟩,⟨⟨(R u71 Z365 71),Z1589,(R (R u120 Z2907 120) u128 128),(R u71 Z365 71)⟩,⟨(R u7 Z714 7),Z2026,(R Z3260 u128 128),(R u7 Z714 7)⟩,⟨Z932,(R u78 Z2375 78),(R (R Z3944 u29 29) u93 93),Z932⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2644,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1336 u92 92) u122 122),(R u37 Z2712 37),(R u1 Z43 1)⟩,⟨Z469,(R u42 Z1727 42),(R u121 Z2944 121),Z469⟩,⟨(R u78 Z787 78),(R u42 Z2135 42),Z3390,(R u78 Z787 78)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2439,Z4038,(R (R Z1070 u69 69) u93 93)⟩⟩,⟨⟨Z182,(R Z1388 u92 92),(R u120 Z2780 120),Z182⟩,⟨Z529,Z1818,(R u121 Z3137 121),Z529⟩,⟨(R u1 Z819 1),Z2222,Z3644,(R u1 Z819 1)⟩,⟨(R u7 Z1143 7),(R u57 Z2490 57),Z4073,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1558,(R (R Z2829 u39 39) u56 56),(R u71 Z320 71)⟩,⟨(R Z596 u92 92),(R u37 Z1910 37),Z3231,(R Z596 u92 92)⟩,⟨(R u84 Z892 84),Z2332,Z3816,(R u84 Z892 84)⟩,⟨Z1210,(R Z2589 u122 122),Z1210,Z1210⟩⟩,⟨⟨(R u71 Z370 71),(R Z1603 u93 93),(R (R u120 Z2911 120) u128 128),(R u71 Z370 71)⟩,⟨(R u71 Z736 71),(R u120 Z2051 120),Z3318,(R u71 Z736 71)⟩,⟨(R u84 Z947 84),Z2389,Z4002,(R u84 Z947 84)⟩,⟨(R u57 Z1244 57),(R u60 Z2649 60),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1340 u92 92) u122 122),(R u101 Z2736 101),(R u65 Z64 65)⟩,⟨Z480,(R Z1735 u33 33),(R u121 Z3038 121),Z480⟩,⟨Z794,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3430,Z794⟩,⟨Z1089,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4045,Z1089⟩⟩,⟨⟨(R u84 Z186 84),(R Z1392 u92 92),(R u120 Z2791 120),(R u84 Z186 84)⟩,⟨(R Z545 u67 67),(R (R Z1842 u44 44) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z545 u67 67)⟩,⟨(R u65 Z849 65),Z2267,Z3665,(R u65 Z849 65)⟩,⟨(R u71 Z1158 71),(R u121 Z2516 121),Z4109,(R u71 Z1158 71)⟩⟩,⟨⟨Z334,Z1563,(R u120 Z2837 120),Z334⟩,⟨(R u78 Z681 78),(R u101 Z1932 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z681 78)⟩,⟨(R u84 Z903 84),(R u42 Z2346 42),Z3824,(R u84 Z903 84)⟩,⟨(R u84 Z1219 84),Z2613,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2926 57),(R u1 Z401 1)⟩,⟨(R u71 Z748 71),(R u120 Z2057 120),Z3323,(R u71 Z748 71)⟩,⟨(R Z969 u67 67),(R Z2404 u39 39),Z4012,(R Z969 u67 67)⟩,⟨(R u121 Z1265 121),(R u120 Z2674 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,(R u84 Z2683 84),(R u65 Z21 65)⟩,⟨Z443,(R (R Z1654 u92 92) u128 128),(R u121 Z2936 121),Z443⟩,⟨Z768,(R u57 Z2076 57),Z3352,Z768⟩,⟨(R (R u84 Z1017 84) u92 92),Z2415,Z4026,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2760,(R u65 Z70 65)⟩,⟨(R Z514 u3 3),Z1773,(R u57 Z3106 57),(R Z514 u3 3)⟩,⟨(R u78 Z799 78),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3525,(R u78 Z799 78)⟩,⟨Z1124,(R Z2482 u128 128),(R (R Z4058 u29 29) u93 93),Z1124⟩⟩,⟨⟨(R u78 Z288 78),Z1541,Z2797,(R u78 Z288 78)⟩,⟨Z574,Z1869,(R (R Z3205 u122 122) u128 128),Z574⟩,⟨Z873,(R u101 Z2304 101),Z3696,Z873⟩,⟨(R u71 Z1172 71),Z2541,Z4151,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1585,(R u120 Z2888 120),(R u7 Z342 7)⟩,⟨(R u78 Z698 78),(R u101 Z1939 101),Z3257,(R u78 Z698 78)⟩,⟨Z910,Z2369,Z3941,Z910⟩,⟨(R u120 Z1224 120),Z2641,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 (R u84 Z2692 84) 120),Z35⟩,⟨(R u42 Z456 42),Z1712,(R u121 Z2940 121),(R u42 Z456 42)⟩,⟨Z778,(R u121 Z2106 121),Z3385,Z778⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2432 u103 103),Z4032,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1384,Z2772,(R (R Z164 u3 3) u20 20)⟩,⟨Z523,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3117 57),Z523⟩,⟨Z803,Z2219,Z3613,Z803⟩,⟨(R u7 Z1135 7),(R Z2486 u128 128),(R (R Z4064 u29 29) u93 93),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z304 7),(R u78 Z1545 78),Z2817,(R u7 Z304 7)⟩,⟨Z581,(R u101 Z1892 101),(R (R Z3210 u122 122) u128 128),Z581⟩,⟨Z884,Z2325,Z3754,Z884⟩,⟨Z1196,(R (R Z2565 u58 58) u178 178),Z1196,Z1196⟩⟩,⟨⟨(R u71 Z366 71),Z1597,(R u120 Z2908 120),(R u71 Z366 71)⟩,⟨(R u7 Z722 7),(R (R Z2034 u39 39) u56 56),(R Z3261 u128 128),(R u7 Z722 7)⟩,⟨Z935,Z2382,Z3958,Z935⟩,⟨(R u120 Z1228 120),Z2645,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1337 u92 92) u122 122),(R u101 Z2729 101),(R u1 Z44 1)⟩,⟨(R u78 Z472 78),Z1728,(R (R u121 Z2945 121) u122 122),(R u78 Z472 78)⟩,⟨(R u78 Z788 78),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3424,(R u78 Z788 78)⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4042,(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1389 u92 92),(R u120 Z2781 120),(R u84 Z183 84)⟩,⟨Z531,Z1822,(R u121 Z3142 121),Z531⟩,⟨(R u65 Z840 65),Z2254,Z3645,(R u65 Z840 65)⟩,⟨(R u7 Z1146 7),(R u57 Z2493 57),Z4077,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1559,(R (R Z2830 u39 39) u56 56),(R u71 Z321 71)⟩,⟨(R Z597 u92 92),(R u37 Z1911 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z597 u92 92)⟩,⟨(R u84 Z894 84),(R u42 Z2335 42),Z3820,(R u84 Z894 84)⟩,⟨(R u120 Z1212 120),(R Z2591 u122 122),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z386,(R Z1605 u93 93),(R u57 Z2923 57),Z386⟩,⟨(R u71 Z739 71),(R u120 Z2054 120),Z3319,(R u71 Z739 71)⟩,⟨(R u84 Z948 84),Z2392,Z4005,(R u84 Z948 84)⟩,⟨(R u57 Z1245 57),Z2650,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1341,(R u101 Z2742 101),(R u65 Z65 65)⟩,⟨(R u78 Z483 78),Z1754,(R u121 Z3039 121),(R u78 Z483 78)⟩,⟨(R u78 Z795 78),Z2170,Z3469,(R u78 Z795 78)⟩,⟨(R (R Z1097 u30 30) u150 150),Z2462,Z4048,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u84 Z187 84),Z1537,(R u120 Z2792 120),(R u84 Z187 84)⟩,⟨Z546,(R (R Z1844 u44 44) u164 164),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z546⟩,⟨Z859,(R (R Z2270 u106 106) u124 124),Z3666,Z859⟩,⟨(R u71 Z1161 71),(R u121 Z2519 121),Z4112,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1571,(R u120 Z2839 120),(R u7 Z336 7)⟩,⟨(R u78 Z694 78),(R u101 Z1934 101),Z3251,(R u78 Z694 78)⟩,⟨(R u84 Z904 84),(R Z2353 u14 14),Z3825,(R u84 Z904 84)⟩,⟨(R u84 Z1220 84),(R (R Z2615 u59 59) u179 179),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2927 57),(R u65 Z427 65)⟩,⟨(R u71 Z751 71),(R Z2059 u103 103),Z3324,(R u71 Z751 71)⟩,⟨(R u84 Z997 84),(R Z2406 u39 39),Z4017,(R u84 Z997 84)⟩,⟨(R u121 Z1270 121),Z2676,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1296,(R u120 Z2685 120),(R u65 Z22 65)⟩,⟨(R u42 Z444 42),(R (R Z1655 u92 92) u128 128),(R u121 Z2937 121),(R u42 Z444 42)⟩,⟨Z775,(R u57 Z2080 57),Z3375,Z775⟩,⟨(R (R u84 Z1018 84) u92 92),Z2418,Z4027,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2762,(R u65 Z71 65)⟩,⟨(R Z515 u3 3),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3110 57),(R Z515 u3 3)⟩,⟨(R u78 Z800 78),Z2205,Z3545,(R u78 Z800 78)⟩,⟨Z1125,Z2483,(R (R Z4059 u29 29) u93 93),Z1125⟩⟩,⟨⟨Z289,(R u78 Z1542 78),Z2799,Z289⟩,⟨Z576,Z1870,(R (R Z3206 u122 122) u128 128),Z576⟩,⟨Z881,(R u101 Z2313 101),Z3742,Z881⟩,⟨(R u71 Z1175 71),Z2560,Z4153,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1586,(R u120 Z2889 120),(R u7 Z343 7)⟩,⟨(R u7 Z710 7),Z1957,(R Z3258 u128 128),(R u7 Z710 7)⟩,⟨Z917,(R u78 Z2370 78),Z3942,Z917⟩,⟨(R u84 Z1225 84),Z2642,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2703 37),(R u1 Z37 1)⟩,⟨(R u42 Z460 42),(R u42 Z1723 42),(R u121 Z2941 121),(R u42 Z460 42)⟩,⟨(R Z780 u14 14),(R u42 Z2124 42),Z3386,(R Z780 u14 14)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2434 u103 103),(R (R Z4034 u29 29) u93 93),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u84 Z179 84),Z1385,Z2773,(R u84 Z179 84)⟩,⟨Z525,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3132 121),Z525⟩,⟨Z804,Z2220,Z3632,Z804⟩,⟨(R u7 Z1137 7),(R Z2487 u128 128),Z4067,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z314 7),(R u78 Z1546 78),Z2821,(R u7 Z314 7)⟩,⟨(R Z593 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3211,(R Z593 u92 92)⟩,⟨(R Z885 u20 20),Z2329,Z3756,(R Z885 u20 20)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z2567 u58 58) u178 178),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),Z1598,(R (R u120 Z2909 120) u128 128),(R u71 Z367 71)⟩,⟨(R u7 Z723 7),(R (R Z2035 u39 39) u56 56),(R Z3262 u128 128),(R u7 Z723 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2385,Z4000,(R (R Z940 u3 3) u20 20)⟩,⟨Z1235,Z2646,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1338 u92 92) u122 122),(R u101 Z2732 101),(R u1 Z45 1)⟩,⟨(R u78 Z477 78),(R u42 Z1729 42),(R u121 Z3036 121),(R u78 Z477 78)⟩,⟨Z790,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3425,Z790⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4043,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1390 u92 92),(R u120 Z2783 120),(R u84 Z184 84)⟩,⟨Z535,Z1831,(R u121 Z3143 121),Z535⟩,⟨(R u65 Z845 65),Z2256,Z3661,(R u65 Z845 65)⟩,⟨(R u7 Z1148 7),(R u57 Z2497 57),Z4106,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1560,(R u120 Z2833 120),(R u71 Z330 71)⟩,⟨(R Z598 u92 92),(R u37 Z1913 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z598 u92 92)⟩,⟨(R u84 Z901 84),(R u42 Z2340 42),Z3821,(R u84 Z901 84)⟩,⟨(R u84 Z1213 84),(R Z2593 u122 122),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z387,Z1606,(R u57 Z2924 57),Z387⟩,⟨(R u71 Z745 71),Z2055,Z3321,(R u71 Z745 71)⟩,⟨(R u84 Z950 84),Z2394,Z4009,(R u84 Z950 84)⟩,⟨(R u57 Z1250 57),(R u60 Z2655 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1353,Z2748,(R u65 Z67 65)⟩,⟨Z493,(R (R Z1760 u97 97) u106 106),(R u121 Z3040 121),Z493⟩,⟨(R u78 Z796 78),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3472,(R u78 Z796 78)⟩,⟨(R (R Z1098 u30 30) u150 150),Z2463,(R (R Z4050 u29 29) u93 93),(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R Z189 u67 67),(R u78 Z1538 78),(R u120 Z2793 120),(R Z189 u67 67)⟩,⟨Z547,Z1861,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z547⟩,⟨Z864,(R (R Z2273 u106 106) u124 124),Z3668,Z864⟩,⟨(R u71 Z1163 71),(R u121 Z2523 121),Z4141,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1572,(R u120 Z2841 120),(R u7 Z339 7)⟩,⟨(R u78 Z695 78),(R u101 Z1936 101),Z3252,(R u78 Z695 78)⟩,⟨(R u84 Z905 84),Z2358,Z3854,(R u84 Z905 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z2616 u59 59) u179 179),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2928 57),(R u65 Z428 65)⟩,⟨Z758,(R u57 (R u42 Z2067 42) 57),Z3327,Z758⟩,⟨(R u84 Z999 84),Z2409,(R (R Z4018 u29 29) u93 93),(R u84 Z999 84)⟩,⟨(R u121 Z1271 121),(R u84 Z2677 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2480437 ok2480437)
