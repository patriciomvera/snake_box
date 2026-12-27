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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 548871) (lf 155653) (lf 155653)) (lf 11208532131) (lf 125907571875973) (lf 8781695141208057757862)) (node (node (lf 647185) (lf 13892943916) (lf 647185) (lf 647185)) (lf 7181000739) (lf 14832738445) (lf 16040943847)) (node (node (lf 702645114753925252) (lf 16913031292) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557187619) (lf 119311441666201) (lf 8389607516)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 1843297) (lf 3244321))) (node (node (node (lf 2483134469) (lf 15301640199) (lf 2483134469) (lf 2483134469)) (lf 11611185315) (lf 57729796874309) (lf 1908965)) (node (node (lf 2214731789) (lf 117659824472116) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488486564) (lf 12396576851988690042896) (lf 130857723297968)) (node (node (lf 118209782161559) (lf 15033172047) (lf 118209782161559) (lf 118209782161559)) (lf 29140413874196) (lf 16846135515) (lf 69827176415294)) (node (lf 12819112095) (lf 106115691372719) (lf 8302034753247350751392) (lf 3326257))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 30239724199971) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 14027202705) (lf 126456051843126) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 6107619411) (lf 2056419)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841239) (lf 139103322218715) (lf 3219847)) (node (lf 53330676293649) (lf 4362584096) (lf 15504007331) (lf 3293523))) (node (node (node (lf 110511187435657) (lf 1278031) (lf 110511187435657) (lf 110511187435657)) (lf 15637733541) (lf 1925315) (lf 16980484325)) (node (node (lf 29138736029715) (lf 13423370312) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 47834326425623) (lf 8389615707)) (node (lf 1270064574955216914) (lf 67073565081626) (lf 69825364451415) (lf 3260687)) (node (lf 106113677861009) (lf 811075) (lf 1062977070778040484) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 13422362631) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 1630279) (lf 1908841)) (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128654538801323) (lf 663631) (lf 16040911023)) (node (node (lf 30238650343447) (lf 13893173320) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 119311374549144) (lf 139104127525053)) (node (lf 2214846487) (lf 35738356211759) (lf 53332622934096) (lf 3260709))) (node (node (node (lf 10000343173) (lf 16912449543) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 468418346611163144) (lf 7449976939)) (node (node (lf 5435957257) (lf 138550545711156) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 114912724066449) (lf 129757943038128)) (node (node (lf 118209782210711) (lf 15435874383) (lf 118209782210711) (lf 118209782210711)) (lf 103366241173668) (lf 9224371956933029675162) (lf 140204578693311)) (node (lf 14966579355) (lf 140200686117023) (lf 1013430876934635680) (lf 3227975))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 10847144907794593103878) (lf 876623) (lf 59930565189677)) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 14698602707) (lf 1859763)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 135802505322647) (lf 123709890863261) (lf 3285391)) (node (lf 88521357631641) (lf 106115691421873) (lf 59930162520101) (lf 3277149))) (node (node (node (lf 1207006482650996740) (lf 15033663584) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11879620745) (lf 6241787981) (lf 16980484269)) (node (node (lf 46730922074117) (lf 1695939) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 47834259308566) (lf 1040507)) (node (lf 119857371898002) (lf 139101174472885) (lf 105785658223678075989245982) (lf 3195157)) (node (lf 7084274890716363292816) (lf 1859779) (lf 1892455) (lf 10200743943)))) (node (node (node (node (lf 1335443) (lf 1105999) (lf 1335443) (lf 1335443)) (lf 55528357404707) (lf 98531217821735768159698950) (lf 7047258185)) (node (node (lf 1695889) (lf 100067638165556) (lf 1695889) (lf 1695889)) (lf 59926672416811) (lf 1712335) (lf 140203773452463)) (node (node (lf 84022336846697872777953286) (lf 125357748158536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170915) (lf 6241869907) (lf 1139548160517701820)) (node (lf 4228112411) (lf 69823350956063) (lf 123710025212121) (lf 3309863))) (node (node (node (lf 11074117765) (lf 10470227992) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 114912455614601) (lf 8255299691)) (node (node (lf 2951695242168969035784) (lf 13087719478) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228259887) (lf 123709085524113) (lf 811091)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 68725718605909) (lf 1148555360443678942)) (node (lf 8191210140627843104918) (lf 1144019871287656622) (lf 6778806307) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 139648178307096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12282355879) (lf 12175328519692063703106) (lf 59930162339885)) (node (node (lf 5570224147) (lf 12885590080) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 46734814781461) (lf 17114783959)) (node (node (lf 720660063086346376) (lf 139653010145376) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107989974220161174) (lf 1135028616763637916) (lf 3178761)) (node (lf 123705863954585) (lf 106115624304800) (lf 486445941139456068) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 17046929534) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881714614408) (lf 7315628109) (lf 139104127393965)) (node (node (lf 10182981044251920580612) (lf 14362894422) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11879686289) (lf 9076798002144061571270) (lf 16980599019)) (node (lf 121508719763613) (lf 103915996946589) (lf 123710025162911) (lf 3227927)) (node (lf 2617548835) (lf 55531042054213) (lf 495453140528414790) (lf 11543085063)))) (node (node (node (node (lf 1089541) (lf 14362001415) (lf 1089541) (lf 1089541)) (lf 55528357404677) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 486415151055323148) (lf 1712209) (lf 16040960177)) (node (node (lf 100615582834835) (lf 688207) (lf 100615582834835) (lf 100615582834835)) (lf 819754100241744018) (lf 8255168603) (lf 69827243663423)) (node (lf 6375858207) (lf 8523341871) (lf 123709890961617) (lf 3178801))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 7969930299079227113608) (lf 16040960235)) (node (node (lf 11879456905) (lf 12214501430) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 1728595) (lf 2056439)) (node (node (lf 13745371906056) (lf 15301640276) (lf 13745371906056) (lf 13745371906056)) (lf 34088551858198) (lf 68725718556749) (lf 1148553160883421374)) (node (lf 53330676293663) (lf 1581121) (lf 15504023779) (lf 3342667))) (node (node (node (lf 10268778629) (lf 12886179904) (lf 10268778629) (lf 10268778629)) (lf 127005875364007) (lf 1925325) (lf 16980484331)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 1369121227842879504) (lf 46734747664404) (lf 16577650871)) (node (node (lf 972865490711134344) (lf 138553901154406) (lf 972865490711134344) (lf 972865490711134344)) (lf 34088216248346) (lf 53332690034719) (lf 3195149)) (node (lf 123705863938201) (lf 1597507) (lf 486445941139210276) (lf 3211631))) (node (node (node (lf 918820095555379332) (lf 11543273516) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 14832738501) (lf 69826438324271)) (node (node (lf 86321931657349) (lf 15302418532) (lf 86321931657349) (lf 86321931657349)) (lf 12953460881) (lf 9076798002144061472918) (lf 2072701)) (node (lf 121508719730829) (lf 864795044384964764) (lf 140202699579551) (lf 3277083)) (node (lf 3422871587) (lf 55531042021381) (lf 495452590436827174) (lf 12214255623))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597447) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 918844288368394372) (lf 9076843046387410583718)) (node (node (lf 385055) (lf 11543412780) (lf 385055) (lf 385055)) (lf 10994736874783114616866) (lf 15906480269) (lf 17114718443)) (node (node (lf 810733704834072708) (lf 17046683715) (lf 810733704834072708) (lf 810733704834072708)) (lf 3557187603) (lf 123709622395033) (lf 68727664902236)) (node (lf 8117414157133615890572) (lf 4362592303) (lf 53332690051153) (lf 3277089))) (node (node (node (lf 2483200005) (lf 15301927012) (lf 2483200005) (lf 2483200005)) (lf 12148056227) (lf 44535120437257) (lf 15638241481)) (node (node (lf 5435957261) (lf 123157382692916) (lf 5435957261) (lf 5435957261)) (lf 8707655931444491223180) (lf 12396644407632502292496) (lf 1071986469257216176)) (node (node (lf 100615985488019) (lf 15034081376) (lf 100615985488019) (lf 100615985488019)) (lf 29140413874196) (lf 14967070931) (lf 69826371108926)) (node (lf 14966595743) (lf 106115691372703) (lf 1013431976714764448) (lf 3350935))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 647245) (lf 9224444023324234498218)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 5839151123) (lf 2056403)) (node (node (lf 119307280507029) (lf 125358687682646) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 123709890977949) (lf 3227907)) (node (lf 10625612834976808763408) (lf 35738289045536) (lf 8634112179769926238370) (lf 3178845))) (node (node (node (lf 13490069641) (lf 1695900) (lf 13490069641) (lf 13490069641)) (lf 11879637129) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 46730922074131) (lf 647235) (lf 46730922074131) (lf 46730922074131)) (lf 12953460911) (lf 52232641372183) (lf 1024123)) (node (lf 87421711769747) (lf 549473242755448858) (lf 69825364418591) (lf 3293455)) (node (lf 123705863905425) (lf 1614019) (lf 1044961022799544484) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 1597573) (lf 1597573)) (lf 8338730055520019054755) (lf 56630687899719) (lf 7047274597)) (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 128654538793122) (lf 647239) (lf 17114718383)) (node (node (lf 47832447000599) (lf 13422461000) (lf 47832447000599) (lf 47832447000599)) (lf 417827) (lf 123159866572952) (lf 139105000063196)) (node (lf 4228128799) (lf 35738356211743) (lf 53332622934048) (lf 3309861))) (node (node (node (lf 11074084997) (lf 16912539772) (lf 11074084997) (lf 11074084997)) (lf 12148121765) (lf 468418346611146760) (lf 7315742819)) (node (node (lf 3288604689) (lf 139650057355316) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 15101206733) (lf 1007715)) (node (node (lf 6715326495144419672198) (lf 15436734566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241173652) (lf 1810525) (lf 140204310388927)) (node (lf 12819095703) (lf 140200551833775) (lf 1859683) (lf 3260743))) (node (node (node (lf 1368199) (lf 125354526933016) (lf 1368199) (lf 1368199)) (lf 11745419427) (lf 745539) (lf 68726792478765)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 14430134419) (lf 1728691)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (lf 135801968320663) (lf 139103322218653) (lf 3293443)) (node (lf 106113677910173) (lf 106115691421857) (lf 55531981545509) (lf 3211615))) (node (node (node (lf 95117487743109) (lf 15302099044) (lf 95117487743109) (lf 95117487743109)) (lf 15637815461) (lf 7315529805) (lf 15906480301)) (node (node (lf 46732801155093) (lf 688195) (lf 46732801155093) (lf 46732801155093)) (lf 1450157) (lf 51682885550102) (lf 1007723)) (node (lf 103914654638235) (lf 106115557073053) (lf 123710025195735) (lf 3227925)) (node (lf 8264866511433774596240) (lf 1613893) (lf 61029808365639) (lf 10201653272)))) (node (node (node (node (lf 1597587) (lf 1695879) (lf 1597587) (lf 1597587)) (lf 55528894275619) (lf 127008023060679) (lf 15638257893)) (node (node (lf 1302663) (lf 105565196386356) (lf 1302663) (lf 1302663)) (lf 59926403964965) (lf 1695943) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 126457259802696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170899) (lf 8255152219) (lf 139104060407996)) (node (lf 6375596059) (lf 4228309039) (lf 123710025212113) (lf 3326247))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (lf 15369412773) (lf 119311039013061) (lf 7449960491)) (node (node (lf 10805715085) (lf 109963377180726) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 14027399313) (lf 811059)) (node (node (lf 18143619768341) (lf 17047347326) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 53332555767885) (lf 1148555360443678910)) (node (lf 1318945) (lf 1144019871287656606) (lf 7181492323) (lf 3244363))) (node (node (node (lf 9740205138888510980100) (lf 11544002604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15503581351) (lf 1695949) (lf 68726792233005)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 51132995510293) (lf 17114783927)) (node (node (lf 7969714099905612644488) (lf 126459138850916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1107986125593821334) (lf 1826911) (lf 3211529)) (node (lf 123708011454623) (lf 869299194305052832) (lf 486445941139456036) (lf 3342687))) (node (node (node (lf 112711552868493) (lf 98967589650476) (lf 112711552868493) (lf 112711552868493)) (lf 127554490237064) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 12953460881) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 103914386137229) (lf 139100905971885) (lf 140202833862815) (lf 3277079)) (node (lf 2885984291) (lf 46734143692805) (lf 495453140528414758) (lf 11543830572)))) (node (node (node (node (lf 1409359877) (lf 14362402902) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 1646665) (lf 1908967)) (node (node (lf 1695919) (lf 12080242740) (lf 1695919) (lf 1695919)) (lf 103915728511147) (lf 53331750395977) (lf 16040927409)) (node (node (lf 118207768879251) (lf 1695828) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 6376087579) (lf 69826438225983)) (node (lf 3468267126628559306774) (lf 8523341855) (lf 123709890961569) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 8560226109437932765320) (lf 15906726115)) (node (node (lf 14026940553) (lf 117659958689846) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 5839167571) (lf 2023651)) (node (node (lf 17593863946248) (lf 15435874388) (lf 17593863946248) (lf 17593863946248)) (lf 30239925518358) (lf 12839366271999406669900) (lf 3162371)) (node (lf 35736342700049) (lf 35738356162593) (lf 15772459235) (lf 3178833))) (node (node (node (lf 110511187370117) (lf 1278019) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 1794255) (lf 15906726061)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 11215908654132681342992) (lf 50583239688212) (lf 2056315)) (node (node (lf 972865490711117960) (lf 139653412798566) (lf 972865490711117960) (lf 972865490711117960)) (lf 67074370453546) (lf 69825498701911) (lf 3162383)) (node (lf 106113677893777) (lf 565315) (lf 128108474179749) (lf 3244399))) (node (node (node (lf 918828891648401540) (lf 13087637548) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154485291) (lf 15906480325) (lf 69826438291503)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 9076798001593970114710) (lf 68727732019293)) (node (lf 8117288054694580748428) (lf 1135012671898615964) (lf 8265145767599913156766) (lf 3326235)) (node (lf 6644097059) (lf 97926681079912863791333380) (lf 131407143297191) (lf 12214919222))))) (node (node (node (node (node (lf 1106053) (lf 1105987) (lf 1106053) (lf 1106053)) (lf 12013838499) (lf 1026930679425286276) (lf 9076870068535266164902)) (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (lf 96218878664867) (lf 8707854109071898083468) (lf 16040943791)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 450611) (lf 123159866687688) (lf 8389492828)) (node (lf 1302559) (lf 4362592287) (lf 53332690051105) (lf 3178789))) (node (node (node (lf 4630683653) (lf 15435874311) (lf 4630683653) (lf 4630683653)) (lf 15369281699) (lf 468418346611163204) (lf 1908937)) (node (node (lf 2214731785) (lf 125356405981236) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 123709085556937) (lf 130857723101360)) (node (node (lf 118208171532435) (lf 15301640271) (lf 118208171532435) (lf 118208171532435)) (lf 3557064724) (lf 16846151899) (lf 140204578824415)) (node (lf 10671579287) (lf 140200686117047) (lf 1013431976714698912) (lf 3178821))) (node (node (node (lf 581639) (lf 10201235480) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 630851) (lf 1941613)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 6107586579) (lf 2056371)) (node (node (lf 88520954929289) (lf 126458199326806) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 139103053766813) (lf 3252619)) (node (lf 10625756950164884619280) (lf 35738289045536) (lf 1876069) (lf 3195229))) (node (node (node (lf 13490135177) (lf 1278036) (lf 13490135177) (lf 13490135177)) (lf 15637815463) (lf 1679437) (lf 15906676909)) (node (node (lf 46732801122323) (lf 1695811) (lf 46732801122323) (lf 46732801122323)) (lf 1450159) (lf 51682885648454) (lf 8523833451)) (node (lf 86871888846994) (lf 106115557138605) (lf 105784551419033653416149022) (lf 3326223)) (node (lf 123708011454617) (lf 1630403) (lf 1062975421309026468) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 647175) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 98530627489893313900199942) (lf 57731273498697)) (node (node (lf 1302673) (lf 138550008840236) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 778319) (lf 140203773485287)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 417811) (lf 1794139) (lf 139105000063164)) (node (lf 6375612447) (lf 69823350956087) (lf 53332622835744) (lf 3211559))) (node (node (node (lf 13221568645) (lf 17046683655) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 114912455614661) (lf 7315742763)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 14027432081) (lf 1007699)) (node (node (lf 7895918115861830975622) (lf 16912449615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 99517749035156) (lf 53332555817045) (lf 140204310257855)) (node (lf 14966579351) (lf 140200551833759) (lf 6913040483) (lf 3342663))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (lf 12282290339) (lf 876611) (lf 68726792429645)) (node (node (lf 1812127763) (lf 12885549120) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 51132995625029) (lf 1126035161941164210)) (node (node (lf 119307280490633) (lf 126458870415456) (lf 119307280490633) (lf 119307280490633)) (lf 855784546461073558) (lf 139103053652125) (lf 3326211)) (node (lf 123705863954589) (lf 869299194305052832) (lf 59930430971973) (lf 3244383))) (node (node (node (lf 112709673787525) (lf 15436316774) (lf 112709673787525) (lf 112709673787525)) (lf 96768164659336) (lf 6241755205) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 1597524) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 122610110881943) (lf 1007707)) (node (lf 121508719730843) (lf 139101174472877) (lf 140202833862875) (lf 3277077)) (node (lf 8265006124671624773776) (lf 46734412161093) (lf 61029808365607) (lf 1277959)))) (node (node (node (node (lf 1597603) (lf 688135) (lf 1597603) (lf 1597603)) (lf 29140078338053) (lf 7896134315035445444742) (lf 128108608659657)) (node (node (lf 1433735) (lf 12080144436) (lf 1433735) (lf 1433735)) (lf 59926672416805) (lf 1827023) (lf 16040960233)) (node (node (lf 84023517546408279781031942) (lf 138551887888456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388643) (lf 6241869851) (lf 2089087)) (node (lf 4228112407) (lf 4228309023) (lf 123710025212065) (lf 3260715))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 128107668971721) (lf 7181459499)) (node (node (lf 14026940557) (lf 12214460470) (lf 14026940557) (lf 14026940557)) (lf 3154468903) (lf 15101206673) (lf 679987)) (node (node (lf 18143619751945) (lf 14362001492) (lf 18143619751945) (lf 18143619751945)) (lf 30239992635415) (lf 68725987057749) (lf 1148555360443547838)) (node (lf 35736342749209) (lf 1144019871287591070) (lf 6913024035) (lf 3260747))) (node (node (node (lf 9731907717) (lf 12080873524) (lf 9731907717) (lf 9731907717)) (lf 15503646887) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 50583239802948) (lf 16577781975)) (node (node (lf 972865490711134356) (lf 138553766936676) (lf 972865490711134356) (lf 972865490711134356)) (lf 1107989974220062870) (lf 53332690034775) (lf 3326217)) (node (lf 88521223381137) (lf 106115624206496) (lf 468429893160960036) (lf 3195235))) (node (node (node (lf 95118293049477) (lf 100067101294636) (lf 95118293049477) (lf 95118293049477)) (lf 127555161342088) (lf 14832771277) (lf 1957999)) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (lf 1581233) (lf 9076798002144061571222) (lf 17114816747)) (node (lf 121506572181645) (lf 139100905971869) (lf 140202699612375) (lf 3195163)) (node (lf 6644080675) (lf 55530236715013) (lf 468430992672604198) (lf 12080021511)))) (node (node (node (node (lf 2483101701) (lf 15033171975) (lf 2483101701) (lf 2483101701)) (lf 10773132750418740527108) (lf 44535120453701) (lf 15638257865)) (node (node (lf 927837191354318982) (lf 13893009460) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915460010125) (lf 53331750395921) (lf 15906513073)) (node (node (lf 100615985504407) (lf 14362001487) (lf 100615985504407) (lf 100615985504407)) (lf 3557179428) (lf 14967087323) (lf 69827176546398)) (node (lf 10805829787) (lf 69823216672815) (lf 123709622460577) (lf 3260721))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 8412526040113556504708) (lf 8560262138234951729288) (lf 16846266603)) (node (node (lf 11879587985) (lf 123157516910646) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 6107603027) (lf 2023635)) (node (node (lf 17593863929864) (lf 16912449620) (lf 17593863929864) (lf 17593863929864)) (lf 34088551759894) (lf 12839492374438441861196) (lf 3187075)) (node (lf 53328528744465) (lf 35738289045536) (lf 15369789603) (lf 3342673))) (node (node (node (lf 13490004101) (lf 1597596) (lf 13490004101) (lf 13490004101)) (lf 11879637157) (lf 1925327) (lf 139104127639781)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702701) (lf 1761367) (lf 8523849851)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 67074370453530) (lf 53332690001951) (lf 3211535)) (node (lf 123705863938193) (lf 581699) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 918828892453707908) (lf 109962706092076) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020251171) (lf 13758931085) (lf 13503516619794991923246)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 123709622509769) (lf 68727664902236)) (node (lf 8117414157133615939732) (lf 1135011022027194524) (lf 9371954918371161129118) (lf 3178785)) (node (lf 6644129827) (lf 125907840344261) (lf 9076870068535266394310) (lf 12885426183))))) (node (node (node (node (node (lf 1204357) (lf 1597575) (lf 1204357) (lf 1204357)) (lf 15235063971) (lf 1026932878448541828) (lf 9076870067985174806694)) (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 95669055742114) (lf 1695823) (lf 17114718439)) (node (node (lf 30238247673875) (lf 13422420040) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 123159866687640) (lf 139105067180221)) (node (lf 2214846491) (lf 8523358271) (lf 53332555735073) (lf 3227941))) (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (lf 99517413499043) (lf 468414498119122952) (lf 1925227)) (node (node (lf 3288473609) (lf 126455917625396) (lf 3288473609) (lf 3288473609)) (lf 8707709974640019669132) (lf 14027432137) (lf 130857454665904)) (node (node (lf 118209782145171) (lf 15302516836) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 14967070875) (lf 140204578824383)) (node (lf 12819095707) (lf 140200686117039) (lf 1013431976446263456) (lf 3211591))) (node (node (node (lf 1122439) (lf 117657945423896) (lf 1122439) (lf 1122439)) (lf 10846928735012479320070) (lf 745551) (lf 68726792478821)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 102157552558725185994768402) (lf 1859795)) (node (node (lf 119307817394327) (lf 138552827412566) (lf 119307817394327) (lf 119307817394327)) (lf 135802505322663) (lf 139103322218701) (lf 3260675)) (node (lf 10625756967207516225552) (lf 4362469408) (lf 59930162520133) (lf 3244381))) (node (node (node (lf 7379382255801213173892) (lf 14362574934) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637733513) (lf 5436448837) (lf 16980484301)) (node (node (lf 29138736029701) (lf 1597519) (lf 29138736029701) (lf 29138736029701)) (lf 12953460909) (lf 51682885648406) (lf 8523833435)) (node (lf 119857371906203) (lf 106115557138589) (lf 105785658228184424664121374) (lf 3178773)) (node (lf 123708011454609) (lf 1728707) (lf 1062977070777794724) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 1695751) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 98531217785703672605851654) (lf 7047274569)) (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (lf 26941055131685) (lf 909391) (lf 140203773485231)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 6376104027) (lf 139104999932092)) (node (lf 2080595991) (lf 69823350956079) (lf 53332488618016) (lf 3227943))) (node (node (node (lf 10000375941) (lf 17046757502) (lf 10000375941) (lf 10000375941)) (lf 15369347237) (lf 119310502125765) (lf 7449960547)) (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 15101206729) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 16913129596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846776247694688404) (lf 68725987057755) (lf 140203773386943)) (node (lf 14966841503) (lf 864796144030826654) (lf 7181475939) (lf 3162443))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 15503515811) (lf 876635) (lf 68726792429613)) (node (node (lf 3422740499) (lf 13893107776) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 51132995624981) (lf 17114783975)) (node (node (lf 119307817394313) (lf 138553498501216) (lf 119307817394313) (lf 119307817394313)) (lf 1107989974220161190) (lf 1008927827197264028) (lf 3350935)) (node (lf 106113677910169) (lf 106115624304816) (lf 59930162274341) (lf 3277151))) (node (node (node (lf 95118293082253) (lf 16912711804) (lf 95118293082253) (lf 95118293082253)) (lf 127555161342116) (lf 7315497029) (lf 139104127590573)) (node (node (lf 10182836929063844724740) (lf 14362001475) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12953460909) (lf 119311441649815) (lf 17114833147)) (node (lf 121506840682645) (lf 139101174472861) (lf 140202833862871) (lf 3211543)) (node (lf 1335331) (lf 55530505183301) (lf 61029808136231) (lf 1278087)))) (node (node (node (node (lf 873787397950718084) (lf 1106004) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 8486430125394151096454) (lf 15638257893)) (node (node (lf 1433759) (lf 13087703092) (lf 1433759) (lf 1433759)) (lf 486415151055323172) (lf 1958095) (lf 16040960209)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 6376087635) (lf 69827243663455)) (node (lf 6375596055) (lf 8523341879) (lf 123710025179297) (lf 3309867))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 8560262142083443769540) (lf 4501501009324950700074)) (node (node (lf 10805715081) (lf 13893025846) (lf 10805715081) (lf 10805715081)) (lf 7449468971) (lf 8265082710607389065360) (lf 67076786634802)) (node (node (lf 17593863946260) (lf 15033172052) (lf 17593863946260) (lf 17593863946260)) (lf 34088551858214) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 53328528793625) (lf 1144019320927797406) (lf 106993846205060452603936802) (lf 3293515))) (node (node (node (lf 110510650499205) (lf 12215091254) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298467) (lf 1794253) (lf 15906726117)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 50583239802900) (lf 16577781943)) (node (node (lf 972861642219094152) (lf 139653278580836) (lf 972861642219094152) (lf 972861642219094152)) (lf 9076653868811560468630) (lf 69825498701915) (lf 3178765)) (node (lf 106113677893785) (lf 106115489988768) (lf 486444291670442020) (lf 3309933))) (node (node (node (lf 112711552966797) (lf 105564659515436) (lf 112711552966797) (lf 112711552966797)) (lf 127555161325704) (lf 15906513101) (lf 69826438324327)) (node (node (lf 99516339626131) (lf 15301640259) (lf 99516339626131) (lf 99516339626131)) (lf 1450129) (lf 9076770979996205891734) (lf 17114816731)) (node (lf 121508719730837) (lf 139100905906333) (lf 140202699612319) (lf 3244315)) (node (lf 2886000675) (lf 55531042086981) (lf 495453140528185382) (lf 12080701492)))) (node (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (lf 10773348923200854310916) (lf 40136939708425) (lf 15638241481)) (node (node (lf 1187857) (lf 12080283700) (lf 1187857) (lf 1187857)) (lf 6936768500368374268044) (lf 53331750363153) (lf 130857723298000)) (node (node (lf 118208171548823) (lf 14362992726) (lf 118208171548823) (lf 118208171548823)) (lf 3557179412) (lf 14832853203) (lf 69827176546366)) (node (lf 10805829783) (lf 69823216672799) (lf 1013431976714764496) (lf 3309873))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 1368103) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 14027071633) (lf 125356540198966) (lf 14027071633) (lf 14027071633)) (lf 11879702699) (lf 5704933395) (lf 2023603)) (node (node (lf 88520954929301) (lf 17046683732) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 12839492372788973043788) (lf 3195139)) (node (lf 53330676293657) (lf 4362584112) (lf 15772475619) (lf 3227987))) (node (node (node (lf 10268844169) (lf 13423050824) (lf 10268844169) (lf 10268844169)) (lf 11208532105) (lf 1794243) (lf 139104127639725)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 52232641470487) (lf 8389615723)) (node (lf 6107127827) (lf 67074370387994) (lf 69825498701855) (lf 3244303)) (node (lf 123708011454621) (lf 680003) (lf 1062977070778040516) (lf 3309935))) (node (node (node (lf 253969) (lf 11543371820) (lf 253969) (lf 253969)) (lf 7181017131) (lf 15906611405) (lf 13503584176538449985582)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 434227) (lf 123709622509721) (lf 8389607532)) (node (lf 8117414157133615939724) (lf 1564735) (lf 9371950412022486253726) (lf 3211553)) (node (lf 3615787041520735256611) (lf 112713432342661) (lf 9076870068535266394278) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p2480437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c4dc49db921a276608589d787020ce24eac0e91215274e2f986b3067526e6489880b131208fc12d85f3044616b44e8827693030f5405b81e1131220fc11f810b060a0cea3b2c6871226202c48488e1082e1a2c48388df10120dfc395876511960ea404e809f05f21b8c1828339066e041411f824504860d6c1ae8279019a063c044875d0e821cfc00180191312017c05b883f07ae042c1b2890d10fa13ec4c086c70d96132c10580169313244c136822b130221f23b2c68712260dfc3b28305066e08fc4838809077e1384169826f1303083411989110b5a26e24bec6450f5b14ac38247658cea1a1c4898621122216b42f885f3048a0c141bf890711be202419c897d13120f041df840d031202ac3d6874f81121d3c3b2497d86fe241c40484e186720f040c4897c830b265448a89710d0e244c2ed868b0cea22644c084e111660bf418e837f11660bf44058909030a0c7c1d48023013a027c48388df10120ce419b80c7048a090c001873f0c421d04488875d0f4e16b404485f1021e1032270c97113021a6c2ed88b311320bf44ca89150d0e244c3458675120e202439a86d10dc60c7427088cb07021bfc19c835b07820624149897c89c30bf418e831f004624341ea84e113a3188448849cf83c20272270c6e305fa202c484890711be20242d682130be217cc35b82450986138400183390e7e0e543a0875d0112027c04e81cb10bd2736106831c9397085c18e4981930222624e3c20904b52706175826e9303176c45982fd132a24544b8868712261b8c4e086bb138e232c1c0833906b60d7418e86ff031e0a4c4c049c78cea271c18e49c983a6079c04e49c7841a1bfc32285e1122216b42f989c5847e270e17a826e9383265448a85db12e21a1c489868b0e6a0614484880b11660bf44c9883f063e03ac485418586fe1b8c45982fd120e202446583af030a25f41ad86ff137f0a441df499387520bd404e805f132526f61f584d89377199411c85e08bb7265448a89710d161b4c2ed87349373193c2e949b785fe0c7a4dac2a9054a080c14549af837e0f022edc3a511961b8c484880b075a02741bf85db122226d444c82ff06b60c7437f83bf04f20a3c10689ae936b1bfc32289aa936708cc19649b1896a16922edc6e30dfe1c04322864f10fa176c48549af8c8a0b4c43e885f00de0a8a4cdc369079d26564cd89710d0e19d44ca870b0c8a1a5434c86611222244c2d689ad8be6174c11f820d04dd265647089090d0626524d5c2330c420bdc13b80bb0d51170e10385c29353000c044873f0fce1d724d3c0030e8b1d143a149a585fe0c724d1c2fd0639268626484fa933f0bf418f499b92e21a1c489860b1222238448489710d061984385899592c6217a4c6c2fd064125d62a0854708c525c647087310d761b3c489898d122a25c4304860b122219842f085df0d3e08d4239840292e3263448a897510fa1cc436789130da622cc39b837f0da21afc35e899512e2266c465837f12121c2c1df82d30d4a11d425b899d811a023c1d7499b921a242447086450cc21964333891108c616b42e9820d042e226448584bb133614ac38484d701be0cba4cdc50d120e237c404852902ba266a4b8c7310da622cc4c6891512ea21f436789130da2243439b837f0d7a2424470890711be20244b886450cc21964333891108c614342a0852902ba242c4cdc3050b5a0cdc19c835d0ba61744121810d0dd608641fb8999800611443a187e30f6525c6398898d122a26544ba86d1121a1cdc35f890911c21c34385852b0a9615042a3890b08c612ec4b882c906f20a1c10184d701be0cb24cac98d122a1cc436988b30da2243439b837f101624241d483a7013a0be41828994932f0da4386499586720414085883f03c2017c0a883d701be0da418f8898931b1cc436988b30e6e0dfc35e880b121223844c688cb07520e9c04e82f9060a1b8c1ad835d0dfe1c0413c815d0c8a14ac35289710a5212b4231499384ea09dc100825a93230b4c1df498f896a0bdc353498d9012237c48387310e6e0dfc368890d0da622cc367891312ea21f44c48911077e0b4c310898b930a1a824c4c64f0b5a182c2e985d10dfe1c1410c82110d5e1b7c370846d0672114408687b9130f000c3a7874c92eb25d43348915130b19144c1c6e30dfd25d639886d311660a3436789130da2243439b837f120e20244ba83a711960c144be810f067125d639886cf12261b4c459828d0e6e0dfc368880b12120c144ba809d030a0ea44658981920e20244be497f85d61a824bec337077e0f04122897b815625e604482d90eb61f943cc4975921a023417886a112f22454371897492f31c341b683ae92eb188448885ad0d6e12ec485497384560ca24b8c6830c861aec39845db8a6a243c42f852b12e21b4c405890911c225d44bb89730ade15cc2b6809d096a16a4178806f0da6242447080c30d521a943418463090a00b420285db0a120a8c0a4828b062a0d424b9c5a512e61cd24bbc1dd039a02724bac2e10d161ccc35289738dea1bdc255846292e3202c48483ab075a027417887010a5614d442f890f03ba12d42d2872f0d4925be3058255122525b61118231002d25ae30d825504e925a61f884d488c3118400b49678d660cda4b2c10b09d1258e2a2854d08c52586087855d0716257e27386b50671) (ReplayFast.packedGroup 6 0xfc44fc4ae587e2136a532c37f069d279611785e092c704141a841818dde22ac482893314ca1b0457a818112c623741b78af7134a083457289e512ad2b96106821715c92bde37782ff120a24cc57f8a6492c71bbc482893314ca199c4b14af3842e26924b1c1810dde2bd445586ef120a1bc4499896305fe29944d2831f041a037c579888f06ee01dc154818305a62bc2579c20d0d82085c4ab8a638c4617820c0c6ef120a1bc44998af512c622ac17f8a650db6245c531895b0c1e2bdc4d2831f041a037c0c08af3111d2bde3778905126629943368af70b5a255a531c6ef15ea298c4554aff8cda19c44ab89cb111d298e37789050de224cc4b182ff14ca1b6c36089a5063e083406f8a630302223c10b895715fb185c2f0418186ee060257dc12706a52be607584d895ef1bbc482893314ca1914336895707e2174257ac6ef10e10a9e0908350830301dc0c082a702ba09e41b04af38d820c74106821712ae18842f04a638dde24144998a6295e306cc1e3448386de075c389848303052bbe17a86a895db05141364aeb8ce21c4a574c24d069d2b9e17f80df063d2b96447807705ce0aa23dac7c90e9311443a487b495c701dc1544ae1858e082414549758d8216ec4ba870a95bf10042f14add8e061aac2e94ad9846a2b6256dc30f06a52b6613985e10bc611ec01684028ecb07443b24ad782420d4a56ac5b90daa104c30a860295a70104021833a95a31b745344acf8ba61aac37f4aa195421c3423c8a64959b03ac1924acb83c20bcc1ea4ac9846a09ca3b3c1a3017a0272078c00301e21cec3f28766958f0da44ca4ac586d21c3a561c11f09e92b0637785b90d1a19742ff86430bc2093c129822f050d2afe34186590d3d2af62b584c909e12aee0d983c095730b9404e4ab78d0e09542ff4ab58d821cca519c6ef14652ace31286a895630be45024aaf896602723d7c0bd058a027239ec73d0f5e1142556c121082613da555c5ad0ba52aa619c8337021a091412189a8954f1f9c39f4aa58832187420a4aa38dba1bfa550c7130e1e298e32c866714c52a7e05380a507892a76314862f0ba106a60d485270af92a6e25d84e69533109c0548424952f03ac54ac31f0d6a1362549c5ad0be52a46374835a951f1abc3904a8d8d160b943534a8b83ae076446a4a89859e0b1413a4a6d85ce29b2543c39706712a16357870095070b3413a4a818db20d4253fc41309f529f62de85e094f71ec4228496d86ea25b253cc61d11b129de1ba8a75861e0caa539c6d306a129c617f832294df15bc368873494db08841364a6b8d8613d2534c55b0e41299e07b832a92db0cac19480f712d929963788a638de6118a530c36f0e1d297e2a581d914bb12bc28185a894b7189452b4a59874e0ea404e4a5784ea080413b4a5584a2027200dc01b0649294e172827494a30bac1178276949f08941394a4d8b72177a525c66f0bc129261138a34948f16e42f14a458cc21782521c6450a561c2a520c2eb0cd21aa251fc22b147b0bac13b4a3b8da60eb41a84a3988f611e43854a3784aa09ca51ac373065128ce343873294631bbc38547ab8fba1eaa517c0f5065928b620986d509ed28ae36e8a298c9e1bfa513c6e30e012896356870094471aec2f04a2185ce08ac13b4a1f87ae06841e74a1d849a0c541a94a1b874a1b4c3994a198b5a182c2ea4a17802e28561f183e50879284e18783289413094450483a114231afc1aa4a0f849a0c541a64a0d8586282e0d0809c94130e841a64a0785c6094413a4a0585c60272501c27704ea080411e4a0184460ca24ffc311065127f6334870c93f710fc21e8473080d27e625d84d893ef12bc35449f58da213d24f9c76f0eeb1f9c3ba49f18d6213624f7c369065527b618980f5065527ae17582f510ed27a6173822b04d9279e337870c93cb0ff42f249e384562222476c8ed002d2786257843e93bf205c48d809c93bb2384405896c8f2b08cc19847798ef21f743ca49db85ea1a824ebc623046609ca4eac2f50d4d274e35f832a939f0e5c39049bf811211443ae87e70f6126e61a78353035604b24cac6ef0e19264e1c683be93030c3c1a841a58b72185c2ff40d7834a035c09549718ab6139a3a0c55b0b15138632286fe830b06144b886871226182c4888995122a1a2c3a088cb0c12260439a84e1113208cc4c982fb065a03ec42f499386fe1b8c1ae87010dfe0d6c1df83c102ba14ac14881b310be21f407d837102f913861bf880b1212241c46f880909c20efc45982d3075a027417f805f063a083413b49818d0e244c470890711be202436988b3130222641c084e093031afc35d8233065a178c2f080fd08f6100a3b2c1e30139138617e84e106720cdc18e831f077e0f040638189048a090c01182d713511d06304880b12120bd42ed8989139e0f522edc3a5132506160c28995122a25c434385db11661a2c33a87650e6a1b4448988b3121a202c484890710121d0404e8981107e262446586e3060a0e041ad86ff137e13824c4c2f5039e0f524c0c9130216274c11f898111960bd41ea89890366013c09d4981860a275a3a0c9131166243417b8981119626e441f810b13a62434085809f120e237c40482450486276c35a830909ce1d044ea8139003e1364485474180061cec39f873d0e821d443ae80530112063409d49b985ee)) (q (ReplayFast.packedGroup 6 0x1efe47380168f47200c00b445f88be005a1f2c3e5002d0f661ec801687cf0f9c00b445588aa005a1f1c3e3002d0fa61f480168f431e8c3d047938f461e4a3bdc7a30ef51d563d18754898f1f4426344518fa21142044c7d10111000e3e880028e8f1f743a347898fba1e223afc7e30ebd1e3e3f1878e8f0f1f8c3c347718fc61dc23b5c7e30ed51ea63f187a88b6f1f9c2db47b78fce29ea39fc7e70e7d1da63f387c48ec71f9c3b447598fce1d623adc7e50eb516de3ea85b6898f1f04263475f8f7e131a228c7b708a102263b180888eb71d6c044474b8ebe0222001c74b00051d1e3a3800296672e145ca4ad980162b62560c6cf15811e76247879c95430f845994a1587c62a824fdca1513f525d61f48974890715342414b698c4a2da25bdc6cf16f52db63058aaa954b0f945524a87860a2a1a528c62114a1275e03289d692df18444b742478086091a088c041022109260218248898f0f7c26345b787c216da33fc48f0cfd128624484a087f70f6c1fd467d891e19f22b4c48d0ad1159624685648acf12342b34053807e014a028c03f00a110460228410881f0114207440d808a1032251c489094504560208114822701040894a49892e2db23d7c4970f5d1d9e24a8766938f0c44524440387c6100a033c04700cd12de24884b6825b0124096412f809204ba095c04902551ee616389c684b7012c12d457d892a15f2202c3e30809170e1f485c28aff12542bf457b892a15ea20cc3e5083110561f284148d27125c349441787ca105a0a5c047029506a624a81a881af012406b46358f722f2431a474d8962027231ac7ed10b6218431a874d10ae21c4604c3a507a9301e36a84130bf9301625d810b09cd2cd62098b348ec31d840444aa780062a9c3b74a478c2e291a601c6bb0bc91cfe39f8002980318843504bff80aa09b25fec64517f12fee36e8bf894db017c5364bf98a6a1bf25e4cbc90f712cae29a8b2a941b02f45064bf78b7a082a3a6c74d16ed2fd641c8bf381d626da5f8c6c10bfd2fbe35985d297db049c1a8473b8006087c39d87e50f091ee651388cd118e1ff43a6c5390a620bfc18f80ed01ca133c37182ff0d6e1bfc18e81f50c5626623a2c56f095e13f42cf47438a6a2eb459846358dc60bf418f8a27099e18d435b42e185e20b8404e4635936e039407682fd063a07d400187430fc61ddc3a687a30f721b8c29885390e8a11441ca863502c20d823d8c535144d1d1637182fd06720d6c1ae89b7063a07cc066818f01da0ece0b080030e8a1dda1d8c3b3012e0ec23cec4510cfa1ec43f387d88f071e743ee878297d701640ac4be980be1ce40ad8481005e01f25f3c6d902520d425f2c6c50e691486290851d0e692f8e23f848105492f86024804b105e1b4c1ab4bdf824213ca5eec1df07ad2f6e36e870297b311d423f86a497af19942f34bd580be05425e9c6e30e052f4631086a8979f158c2b089be979b134426a4bcb8d0e1a825e2cbc501112f261b583d6978f206c2a984f2838702240e18bc58eb61f943be4bc38daa06925e0c665045e179a5dfc08f011a0eda5dec68d0e6513e624a84910b4d13ce27986bd09f12eee36a841309f12ee60758b6e8ec31f743b04bb789c617d255ac687156a2d5a5dac23f173b08341384b95972a2e725d9c22d04ed101e1f184069763186434386a6975f018c06149c98d06196c35245958b2a079c4e48a590d161cda535c6d10ade13f45358734975b1ab437e44d18d6213442ea4bab823613d25afc23f16bd2ea61178a46974f00b42f14a5586a20d3c08e8a54974b08345d1c6210bcd2e860908154973f04640a84b9d8d4e1aa423f863908c5040e01a81029737147c28e84f0973301940ad4b9787460e8404e4b9587c60f9421b4b9387560eb404e4b918962169a5c7c12102b12e3625d840b09d11ce602f80c28e6f1ce435c8736971718845c4c6570b7617825c3c049008e05425c2c49709221a9a5c1c52b144d2e063808b7f8d5a13525bec4bb09d12dee12986910bfd2de630f85de959301745644b778dba1c025bac5b916ad2dce17a83d496e31aec36985e1117d2dbe542831e96db16e42dd869296d708d42f04b6985ee2d9e031827496cb13042aa84e496c71b743904b618fca1cec0014b5f86fe0cda5aec2af066d2d6e032827496b304142744b578d9e1a1c2fe4b558d72199c3854b5389ee13e4264857c96a30b9c1e7414b816e00a40a5806680f3120403c4b4f870223125a6c28d06f12ca6594831e96971ee422849d9860a27625a4c2fd168f03ac18f4b4585fa0cea5a1c49f0851282e1a98351059a282a5a0c34d04be0cb259fc30f06592cf61b38330967703ac09e4b398d720d3a59bc3f109b12cd6032843c966716cc2da8998966314d426b4b2f8d5a135a582c3f116092cb61b8832896570c84594c6b509ad2c9e0858338964b102c2fa49b9849a26e216fc2ed05be0272591c6ef030224fa590c9b711551d763ae8088963f11cc3544b1d8b5a17c258dc12102ad2c661828b1787020cda58ac23f066d2c4e15f828896230dd44384b0f86e625ca586c47708ea1c4a585c4bb09ad2c26119832892db04141bf8350830306043778905105e1b144b688708f671ecc2284b0789761352582c5ad0ba12c0e09084f69603161409b4aff81d606fc09b4af787e227c64f885d495eb) (ReplayFast.packedGroup 6 0x1dc40884d578d561c0a6aac6310d6d2f965f283509aa70b7c1e74d5189ee13c40d680d30255353e23c840696a713cc27b8b530d9606bc5f347578eb61d5c0344d498dca35226a6c4bb09c9352e54783369a931b9c4df4d47809e10a26a2c0fb0655350e08284f29a831ac42f842c58d521a7c16286929a7f102c2f84d3d8ab61622675c6c30e19281669d8ceb172e072c50283ce9a77076c69cc2f307ad34de1b48a749a6b1bc43864d33842e0c92698c369161126e618889b8942b19843868a150d82177a697c4790bcd341668287309a5b16e43014d2b9646326a694c6211489349e37188c29a4b0e2c691c1b90781348616682cf0e65347e10d832095730bdc55c4d1d85fa0e3419c4d1b806a040268cc30f069d345e2068d158f521eca689c19f02553446257844081b30364097474d8b4616a42b9874c9a1f1abc38f4d0d8982130c4cc4d0b862a0c5c1f14d09860e0c2439f468f8d1e1cca683c38d0e41341633a85f09a070bbc1b283d69a030d9c1954cff84722f5a67ec5d10d62135267dc35d019a1dee1ad835d0c5a05843bd8b4a99f314c43804cf790aa0dac4394cf590a6299c3e84ce390da03fc6714cf390ae03fc42e4cf1824e132c5164cef8c5e1ada676c397187133ae5cb83d0872b0e541c9874a99d310b434f4ce78a6a1c02672c6750e39338e43680f70fc9338625f84d899bf06240cb858a830f0e140c383c099bb03fc07b87ee99b70c3466cc4bf0d6d061e0c3835c99af0acc3ce4cd58b5e1742651c3050212328a669c6b10be9334634186f50e61333e3d985b1134d33363f6885b137d332e1858360996315bc6584cc9862620f23ebc3970e3d195632a84510fad331e25e84d4998b06ec1e347b590d20dc4443453b8f6a14ea539c3a514e5330e1b3836510a533060c7835c997f21a407b80ff002d32f6244848d0b1132ee189885c99730f7c1ed84d4996f2b4c3fc4cb5989631bc4df49bd81be26f2659c92511ee20844df4cb189fa168a657c4c90d9929fe36a8a7e98ab0f5c62a83d0995b06ec3a54cab8b7a1792654c61f0805329e35686eb0dda31cc5a54ca580ee1212651c3950671328649780150016004c43d4c9f8aa61c82464c91b1191304e37986f11086002c6094c9d87d6179264dc6610e15326637886f3184130a63308c28992f199c6104c9589561692614c9270cce00540058c28992719844524c91895e1692647c66110d5323637886f31845322e1cf839d0eb9322647a87b29827210c37886f31825321e63584d70f8731cc3e14c8581ee03fc41e4c8385661c7a640cc5f060a22ba01fc041007e04ea63fc36906ea216263ec46908ce136a63dc37306ea214a63cc3e707d21b32474cb4b0e7a261c3d2830b11d20fea63bc489091a163263ac46f09b531ce26b846d09b11f0e3a487c90a791596635875b0ec21f0c3e78565097627e426b846d0a7931c639f878c98df0f7c1ed84d898db06d41c283c098d712f428784d698d3156c08a4c67954e0452631c51b18c531960c5818d0e41071e5e281c698c703341d94c61891e123438e4c5f87be0f8435b4c518dd2157c6284c5d8cea17fa62dc237066131661c3872098af0db46264c5587462ac2629c4bd0a5a135a628c39b0e412de61fe8b789193002c4644c4f86ea1c3a626c3d707a20e8c16f4c21919e3082608c00b1821312e020803f027131262af8114988f0e3c1c8874a988b1ba41c38a68984722746114c43869e0d4c0d58c4181a604b261fc1bf10d130f645b80150016004c42e4c3b81b61b3261cc6e914d130de1f885d4986b14b42998b4a8937127c24d8c2c986716b42fa4c3186da30be3348712985b155c2af89be985722043338c1580163052614c0130fb9309e25f84d6984b2274389870f0cb2199c3798c23802a004c005880298430054009800b102d307e28d81608ef305843bc8282983b02243ef867c98370c44113832898330c4443d4a678626299a60bc63302ff000c3cb828282d3060c0bf80f702d1305600980150fa1304e00a80131079304600a80130fc5232600a88c8981f154c2c54c0d8f9e1592605cb27180a0dfc5e4c5530e692e563bb81609583178c2f0847b08052a96367868d0bf929ee4798921103a26a2482c4b50b51240625a86a891fb1b745b183c1077e1c040c6850f0aca02ac47cc74f0fa50f3617383cc91eb0c0418189a691e3015406148ed8b5e1ada474c5b10d6d239e17e833891c30bf419b46018c021aec30248c980261fba458cb61134e1e143d9864d043d176e1d385da912f185c5604017903e005a43dc82b112d20f63f5883c90bb1fec43d48178ffe2172401c7f710051fbe40b88ec8fcf206c3f347e5904e1f923f1c7ef0fc51f7641187dc8fab20bc3ea47d18fe61f423e2c80b0f89204e01b8402900f124c55244639026118a3dfc8110f7d1e8e01e87a287cb01341f243d9900a0f623dcc04b0f7110662498418882b124c20a44178926105a3e0c8130f8110462458410881f122c207440d89161032208c3dd0821103e1ee840e881b0f742064463900e118a00ac01508c5002e00584628027004c231401791ea005a44bc901002d20f641e801690f722c400b485d9192005a401c897002d1f9e47880168fcb23f400b47e390ba005a3eec8f9002d1f5648280168fa321ec00b47c591c2005a3e0c8e9002d))) (q (q (ReplayFast.packedGroup 6 0xc441954bab89962eaa74ac6db0e013a4e32685370e093a46721834f04160b241da4e8f8cc6195c6504bc5978a0712690c6f50e650d5e690835698bb08fc62e4e8d8cd6196c6504e8b8c8a19a42e98e47842e223a643cc6f190d345e1ee8d169373003c4dc4aad8db22ab25f2c6d317c9124e24984970c01382629a8b7691d30f6c4744565891a1592643c48d190d37f63698e089b9731dc6e54dcd8c3637326b6c3db1c8d126e246849a9aa70dac6a94bcf891a35b23a6c48d179d13e627c874c985b12346164d17891a345a686c00d1bf9279630989e4853f002414f49b9802226e2666c3df1a192b664308ccc941738e45054ac995922b62556c5011559284630b8a1097cb0eb45f24ae38cd62b8a55ac6cf156933e63708cf897ff0ba45ff4e638d7e398a582c60d160938be3118e2e9c53188c7144e358da638d26d1c6d11b452c0e36c8b0295fb16e457e4b798cc62de2615c66918552bee36c8afa9c9f1b647274db18c3236c26dac6611b6933de6618cf6990b03ec6424aa58b7e2a9260ac8811829201e02688068833013420c4417809a105a744c6b90d760b2416886429d0f0efc1e3838303821d2a73bc933001639da739c3671ce53a161b48a149d07037c0ab4e8184ee0b0412d4e7f81fa39f6118832c9cf7197c3864e7987ea086c2ea4e779266005400987d49ceb0dfc4d74e7394ce280470f87d49ce316b430685d29cdf0ddc32f87129a8335042744e6d84aa1b5c6964e6b85e637ea734c0eb166d2ffe1168bfe9a2f156c2ab8d169593188c5644d2d8c2e34b2733c65d0e1939962958ae49cc71b2c1a184fa9cc3281c12882e31cc200ac1374415809a1052730c08f00ce281a72fcb9717ce027272ecc1100ce09ca72dc36f0a9a1c4a72cc6cb09e12d461b68b509caf0bcc02a82769cab0f3c1e882e31b59394e00480291ac200dc13b85e3058216e412d4c338c1a30ca64fcc9f09f5394636e871e9c9f132c09384fa986f18342d68c369c9b127c0e0858e9c971834592c5ad164939266f38d769c8f0fbc1fa89989c8b156c53486ad09c9390e1a981ab069d39060d784fa9c7f19143504e1d90d603fc70e4e3d8a8614a271dc22304620f9a71cc04900960d4a71bc31301ee0cb271ac25107560d3a719c26f005609d2718c2e900aa2eca574c31515d1334e66984e89c5f0174200843a9c5b09541a94e2b841e269a1c7c38f0cf61c7a714c05d1c4f08d413b4e258c8a2a8a664c32b044608c46644e23844608c43ea4e2194ce387c00b8a018622280270fc0ff1c3138763ee80f710d5386e42b837519e7299c70b831110ba33cc70cc2310661385e42b8a6706520cac1118cf2948b08cc5224e158a56313c42b4e138876384623d84069c1f19d43004e0d8f422d2a705c413087938261d2834f07aa09446d64e07874e1a2c3994c8b99161d742af87209bfb0c5c5cb8dfc9c0b0c4c40b4e0386e20cc26fecdfd0139380624b84950e6137fe31c86929bfb048c1a84dfb80c609da6fcc1c107760d6c0f982ad135137de2b686f70e6937d618a825706a537ce01684069be30c541f24c1184de02e41394afb862e2bea508c5b9046a08941f2860290c7218c608434d94220d32302c6d50c3a104c3024def8132026c1db4caf8dee1b446574ded845227fa6f5c45f0fce0f9402486d113410c6600a80130016118c18c8c789bd30e941e74de78dbe191c37f4de58c9e378e10b8bee9bc3136435885d09bbf0bf44e54ddd841209b2667c5af199d0d5617982e3172e027408e83549ba71b3c6e94ddb842e193c18e8dd98d5e1bfa6ebc52b0e2537563418a1a94671bbc6d086cf14662ac41d38aae9ba71a441d387329ba304740ac4dcf82b6067c0ab4dcd84aa09d40ad8157033e2ae26e5c2b10b1e162c05781990e9537263c7874a9b8f0acc15785f29b8b095436b834e9b870fc454a4dc18c362d5a6dfc06504ed36f63678a329b770c7435985d49b73084c4d34db7842e0b626dac613149936ce2a686670e2136b60ed8dac9b631a042df8c069b5f1a042df85fe95c70bac5714dad839602726d5c4af0d4d27962dc866513c92abe5d88da1155d36a60eb83d69b4f0e9436983d1079e2f943d74da5836604da5bac61316e935a66b486fe9b4715bc3984da18d0e1b3c39881af0e65367e05480a50b1936763528737096a15cc04e4d9b8c4a1a9a6ccc06308752eb65d684d49b2f0b4c13a4d9583e20c726c8c38907161d3c3ad87991b2214bc29b8b4b05b2364e36f864b0dfd36463ad87990e021c1436f86e1137e194c16c4d8f884617426c6c1bf078d2ee629a8bb8944b14d45128b309b17084c18e4d898f96159a6c3c52f0a6e1eda6c2c56f09e213cc36184cb025606ac39a4d838d6a13a26c0c10b171935fe07180e90e7d35f623389be9af716e42de825a9af314bc37087009aef1c0437f84710a5e1eca6bac3bf078e34941c481c1137d35ce1f884249ae306b40974d6f836605426b6c55d0aaa26fa6b5c10506a534162a98d049ad31aac2e84d67864a0c7407388f49acb1d743a5873f11ea038418f4bef97de0c725f2c19f03462f926a9c1db03962e5c6a94d639aae1742680c30f1a010e461c78391137d3586014803504e518fe016803904e50a7e116807505520a7c31f828a9abf08cc2f045f7847e17da6aec0c70221356e0828b7c9ab3) (ReplayFast.packedGroup 6 0x2d4a52cc0911b9929560488d9c946702446d64a15812228ca506c0911899282e0488a1493e7024455c49a9812231524bbc09118ad002e048800a8027024400942df81220b7a00ac091002925d60488b9692670244506492f81222e4a495c09114b116560488594924f024452a42e181220b82491c0911415247e0488ab0923702444ba476581221d922edc0910bb50276048809c895302444bb405d80ba0ffc705405780ae0ffc25484409163084c45849098c2e16e45088ac91cb9239605d80c104e9149629286cc822b03340b089f30229233e2c584690b1922de1c383c08faf1ba43eb449186ea1242145c009051522761f5843a9103075c1e648438462121a407c2e70c691f06001878b04391c1e20584e48b4307c44d444978ab62a6a24acd7f0ac9124607d8a74890f03f4198445d81f62cf222dc10509d50a9e1198d2884cb35fc3ae409982320d4a048c0910132124424b869e81371b641534091919e024449784910132125c35282d304ca026c77042658922026424b86a505a622dc13283be88a70bfc62889a5136e0e1c374835d00460efc1e080c91bf1026e3698e008123024444e809b1102376c771409b919e024444e8a270136114c22d832501da246a22dc21b1dc5114e4db8ee912662a8c238852b051a2394407848708b61174248849508a6246c07280eb0a62218c42181d90b4213fc48f8eeb0f66195447a8d8b134d026e3718609012222744918a270c42186c3128927125624242d68e791bca3b72048c8cf0122026c45b4265892a125c1bf838d0e0d026e472880f090e3ba449986dd071a264c390871f15462ddc1e08629056611c42878c65015626fa048c8cf061e1be41dc809908b6117422986210c4a249c04d89331daa28ac440822b065a218c115809101f603dc07f837100ce1f046ee82a081370c3c04c809b08ba124424b86d30d4a3b4c13582eb04ca1b041448353065a0ca410580d31d960dea775c6090c5618a432389270c3e184c4848d3f12553ba604c8491092a125c35287371d9f0b4c7674ee783821d3a772c3f117013b8e31089269dab18841758ed5124d233e04c8491092e233c17a86a49dbf08341984ea5845a3a9276ec8e5101e121c72488f5063d3b5651588809bcb14bc2d688e5101e121c6f28e791c92379c37f88f5063a1adc10980cb11613b3611583309a370da45098d1b14e93afe07d8d009bdf0fc42ec4d85820a13ea5c2c6d11b09266e1068b6c8133026422d8669130a3a32249c2d7137d026624988810c8a11742488453092e026446782f51d9a1a9c49386730c12186c130892b1daa0da419486c51d7d0266249864508b6117404c892718523a3c310899a81330ee4440864508ba114c2e28673013237bc5c2889c8133026c04c8495092e24cc59187371da60eba5c2c21716da24ac30d8255170a22dc16989929bdf3b7c1dc864508b61174229861b04c224ac6f788b7061e3b7276fcb8505a63b7c7008ee192660e1c1df4edf84ba116c22e84530d7e3b76194837510c53b6e1c083be9db30bf41c6833689272204249845d08a619cc4978ecd119e1884322899b93362e1276bc6210466270a6b6c7b705aa0b5c3ae499b85a6125424b83bf15460dfc383c7371265124e249892b0c8a116c22e8c2913361c1c6f788b68e0f1c1c249892b0c8a35b476b8ed49c031bbc7004ed7861e0cac500832906a600d476b4d6d8d7e2db4106821706522272383c99b092624ac322809b01321c1c768889d0c1637bc45b830f1da624cc1da8d6d069e0d3448486d90c4a3b641068aaa9db309cc196806518813b4e3698e009adb182c2d6880f090e026c04c8715076a0d3c1a686d9020a247c2058d4109d230cc33b8b6d0ba2130426181f11ad937be467809b0132125424b8333060a0e041d7873712661ba41ad83bf051e2db24cdc493125616b43228491092e275417a860913360da46f7499b8b5a3afc36286b90dde266c6f7ced31139266e500899b06520cac6f7823106a63b5e06987c09d7f16b476b889d13363afc35f830f1c0237ba76bc5ad1da53afe75f83289dab3b4444e4ed3842e174a768c21716d93b3e1bf83be9d9b188417a8b849d9703fc3e044938c36124a75cc3051d713b2606f899e9d8f24e4075884a9d8b1e040e24ec38ade10524b2c4bb12c93b065b08750954f03b40728aa71ab93afe10685d29d7b15843904ebb8e1a11fc3874eb9872e0cda75bc0eb09ad3ad60718c269c2f152c0c0870e9a6b12e426b42799c2e22dc74e81db0ff63ad452c88c503be22f40eb81cb156236b469a889105fe09e44618c310e26198443a89cb117d381e3628e069d6b3a7445b87fb03962ac41e74e179c2e2cf4111823114ce217213cc6e9106e22d43fc88af05fe0c7c5bb80e701c214bc628831d154608343228279054221d46c9820f134e35da13cc20d05fe1fe44578279058e0d840b08777134e084c1378621117d11de35384770d413ace20b84fa9d630bfc1b0831d05261bfa757c6570d061a92756c6111d570fc46f04ea98a6a136a753c6590e253a9603a82a899770c4465d4ea38e420af438e4ea181121f7a74fc3d707a20be452c4d35970634d44614ca98bca178423c8ca89c2f03fc07b885d0622385a74ec2f507ad34d62a2854d1d3a34d461e4e9d88fe151474dc65918793a6632c870c9d2f)) (q (ReplayFast.packedGroup 6 0x2a6c4694ddd9ea23e3442c46b189ca1ab435887211bba17d27c6cf511f4a234c282806518720dfc507834d04a21ffc7d1881701e63e327d2c6d9143a3d4c1bf8e85069a0d441288317102e21647d1c05901f23e327cfc1c901393d4e37487209ea33d4c7a881211f3d3d467a98f510a023e7e62289349ea33d4c4328f510ab612342a98f55082e3d4c7cf88a11f4320644778452955b008c17f83870dd20d7445b8aad077d3e7e36c84fb143a1b2c7a58e409f3b2a3c18f4f9b80be07540a84f99820a2a6a7cbce0911513e5631282749f1b0544795c1c91e553e1607c8e4099f70c5c67d4f539f1a14047c28f651ea212342ad88a10dd20e1c17f8f529df33a1477c834c9f1f0ed416182749f1b141409086d91eaa3e347c780df070e105c64f84d710aa0c7c1e08585151d327e25c86ad193d3e3e7aa8f8d0a0a04847c78317062a1f8c7c9c0591f230e1c55d4f8f8a0a048436c835106a609341bf8f55082e33ec7c687e300b22aee55d81509f1b14140908f8d1ebf037c07980f91f1e0c547af4f8f8db20d4c1268f5e9f1b141409086d9082e390436584fb0aa63d427c5c00500b205440d981d5039202741288f3106993d463748c589c83048436c8e3906a20d4c7a88cfb049a0b340a8805900be0f9c720809c9f1316141e04f878a8a3bca0e1c0ad03853e161ee83df11de156c2724f53936e22dc4d28f53077d3e0e24b88849cef153473b4f818816217a7bfc6b90e1d3df616b83c69e1f011c7874f578cce308a531c66114c53d5636b8f57061e38e412a8f5515b53dee36b825515b60464090830f1c860d3c71c832d044608c41da8f7987d2201e16888069ee703d407e88169ee308dc00b4f6d81ea03f43f14f579eae235446e8f6d1edf234c3748f6e9edb095436b812115f637d47b888169eaf3db44348f6d1146207c5328f73082a3d5a7b9c25502422bec79c8df506fe005c1e080f900b235ba7b6cf6d11563dcc7bbcc4511413dd607c88029ee7095436b812115f637d44018f71800a186c6b04f6d94ca3db42824f6f8ab6095436b8a690e3a0dfc33a834f0d92201a532c2550dae019430e8a3704ea0834169831d077e0bec5324f6d84aa1b5c0908f3906a60dfc1df82d30c363bfa7b5c3bf01562f12467c58b119e14b43db4f699aba0444067831e9ecf156c6a64e4587ba39144774f65808201145be88189ec7156c5348e45160e162437286e7081e119c68a4f59988a219a23cc4791eb13d8662289469ebf26dc4014df58dae37d25e6c3f1179a2b927aec3f309a93d6e0dc858a9eb336d4330840300722bf27abc2550dae186c30186c906a63d5672181491e4d3d4e07280ed1bf13d460a38f489e9f03cc07c887a9e9b03cc07c87e69e9703cc07c87ee9e9307544914cfb8996049c06e81a91c9d33066608cfa9e8f095418785c104463a4279dc02b007210ea5c8c56f024213fc27a86c309e601347828a6f05a22e444974f2f86ee1c326cecd9d11152b0e27f856f0d0e186c775868d131e1cdc36182cd15860272784c4271532014277dcf3b0e6933c610b888697771b2412a8f091df5015e2808056955b03246fc4259911a0dac43742578016005479740578242104c5568cf10c2a2b545dd8aa50992012c12c82570af20f9c04e805700151a8e1f586a309321092799c6611e653d1612a8d611a5a37c41a94f4389662ec27a0c11d14753cfe12a83549e7b185420983fd08792ef637a8bbc9e7715e404e4f3984aa0d3279bc1e1039e02724bfc61b12fd3cd637b85750e613cce2dc86131b6a301c34f86a11472030425b4f3186fe0f02525c22f14953cbe009883c9e5b05540ad811f00be0272795c1d501393ca60058013002a1f72793c9f312d53c96348880697231d945c84f238d3e3c8606086a09e3f2dd43308db5082a10b47714f1d8cde179278dc09d125e2f9a78cce39125e249a527c24d149d3c5e04781ec9e2b0dfc33a8f138aa61cda788ce39125e0d3c1a88259023a0272786c0611e1937e60dc8df89e1f018404e4f0d83aa056a785c5451ced358602c8255069a0d4c77f8d6112660542784c61715913c1e02c8beb02ae24cc01a826c99af18a466b4e0f847e10247074dab8c4a36aa782c6ef0e611a36343868c9e070b4c137468d8c361a32403c607100e17fa5f8c61b0d0e1802346cbf11b4516fe34685bf0c0d3c062a2854d187928161b78a04822b063c08a465d8cba179277fc6c904aa180c7198df09dfb11b42124efb84aa37c46964ef984a202726f8c3171be13bde27e85a69ddb151c7764ef58016004c00a87e69de7004c0058015002d3bc625085889ddf004c00a800b0fc93bb63368a309dd71a1c6d14ee9895e3b8e34386190d3d3b8630c8b569dbb00543e24c978cb2325a76ac049009a13da769c92f0e6a1ccc2bc8ecb8d1602726d3cda714353a7e25485a29d0b0124025834c9cbf252c582894c9cbb24dc2a588649cab25442a588709c171c3c32f8545119138060ca813a9bfb037c09b4de5856235926eec23f06fe0d326e6c6870bfd36b649e888310ca1bbc6cec37713cd362e37a8ca09aa706fc09d4d0d8fa615a262bc58f0a1e15a2048c0911d0931560488e9e86ab02441aa4c4d8122395218cc09106312e5e0488d0c9727024472f4a05812228125a9c0911bf92ae60488d52955f02445574ab18122) (q (ReplayFast.packedGroup 6 0x99c592830f188a3d4c678832c84cf1aec032830f1d21050622d805f100e0c3c1a5814101ea0464491815482830d2c22d8065082e2ac4027880704ce0504592c94d126e243c4a0894b0c16102c1f884268283017c0238141061e3f34493414180b20c3c3f38a1d02823d82133c06500b2011c1878233065a05045928adb07d2099c560445b900e116c7e5830f0dae09547218f2699e303ec433445b8696201c187845b19e21b6420c8e7f0c4a37c6741843d13f6275c527840100960f8a678c45b0696201c7418fcb1be210647e8830f0c4a33c44fd823104ed37c60908df1156228747da445b8696201c741830f08b61b646fa894d126e243c4a08fab0976102c19680fb01fa005c12684e9020a39f26facc451be93a461198621065a03f45604df58db237d222dc4170696201c7418ab108b6253449b890f1282102c5be810502ae28747b5445b8696105c5588fcb08b6201a592c24d0b7a3a4222dce83061e2c94678827714ae08c41198f530fca1f7422d87c49d0703d408c815699e327cc17b811d12463742592c621164a254c4a2893b1226156c1f88a9b13f204147414b258c4218246788df51d8a217c7b480f5164a047472589f31e912c9656d823f16493da66e7815713e604647258f49847e09b41068c371f093b1607d8fc902ae04147c64df590ce0c3c07d8fc91ec133c67e38942900f0d2c7bb88a319e2207c7de88071be939f673e81589beb207c7e7811d1e4d201e12a86d7103e016402f8df50232047400b809d100e2ba26fac6d71bea0d4c18b801699e33ddc434834b1f623ddc4a0894d1146207c7628cf11f22252a678c0651f9e047440f8f4901be3e4c192824d1e2e33c27a4c8d500ca3d240ad4ec586963ddc46a88a3126e3f4c2b184bb066604c4487860f081613a40828fa71f9e013c21483c11ed202b43b88ec49fa73f0c54d890f020a01947e7cae702ad3ec636c8fb09eef0d2c7bb87ff1f7e3ef47b74fbf869623647df88d310b2156c4688f990ab63f0c465806502b207540e48ef91f9b0dfc61c4fbf91b20d2c36c8ab11f62105c36c8121069601940ac8e7d047e2ac42048fcf1fa6235a508c2550dae185c5088a36900f17044034f7786963ddc7e58fbf1f7b095436b812115622bec79c8a1d1e0e0f927d8cdf101e63f327bbcfb10db23ef47bb4fd781be2c2a7eac04702ad2dae5b584030bbd3ef636c8fbc9f832a6c275840b12153ec67e08fb09f7718947dd4fd38b5a182c2fa4e7d9cfa0d327e0cfc100ca0d2c7e48fcd1f7d116e305840b0ab6116a7e8c0650c46293c21f843d0802285c685811902b202fc4914fcf80ca04840ac8fcb1cfa0194090815906a20d343658f5104a213d43b38e289f9b04846f88ab1143a03e41f24f9180ca3f243118a4f142e03e46e78f909f97024c04a8e85876a3a127e4c11901e6055a7e3c9111f8b156c7e1c60f0816116a7e0c34b082e2ac47dfcf771f7b31147d0c91d1f411ac6005840288b7116c3584fbb896610fa558c12115613ee618786d702423ebc5588df51f6f03d47dac0fd07c93ece0ca84e69f63215442d87ed10c2114a6f8c6d902422ac47d78157082e016c6f84faf8db204847d6c15702aa02dc4914f5f815e16327aace0911b53d463658df116052ab641088f7124a2ab44db4ebd81f621c2474ce2306590d2e474834b1156254449f887109221ec44ae4cfb8fb219fa52dc4c3018e13a21a5c8e911ba3d5467d84190a0a21c4573806511ba390408e8a5b06963af278bc22105c209b275ec82f0c4a27cc13a4a5b91ba019472081191d7a1f54574837f077e0b4c52d4ebd905e189408e806513e609d413b834506863cec25989269c833e6c0a881b303923af267dc501082e33ec720887099f704844388f5f0db2048450e882f19f63e6c3ea80591f46054404b81b31d7b3cc477c4e7d83423c5c1da4ddd84a209b2474cddd1ea20c3c474811902863eac19648e99ea237747aa8e7d00ca23a407a80fd1f56005c126862504e523a66ee8f5511aa3d4473e8501128224dc25d841b103a24844a68b3f041a08ac1198fab110e252c0628b6d143211bc32483f90dd20e1c75e88e89f57088c11880169cfb105c28286d9143a39f407a8f6b81fa005a73ec30f19f639f400b4f519bba23547aa894d11463d440828121128224dc54d856311aa207449081310dd20e1c45b838f1ed53ea61e083bf01560b545e24f9193e638a27a8cf5115ce3e427c9c0f91f253e4628280651f213e7e7cd8f9e9f4f0dfc38d85f706993e9639f878d048d3d46280841715ce3d427c9c0f3002d3d4636c8a1d19f63e4c00b4f49836622da6eecddd061e3d447a4811902860cb47c7c2230462205a7a4cf511bba3e3c282885900ca18947a44f8f9eaa140420b8e4110b13d466ee8f51020a048408c81431f1b0c3c7b08497065a3e1611182310fdd3d861968f53844608c43f34f519bba3d4c0328f511ec2156c3128f4910cd3d860328f609e930c3c07d8f9b02a207247a48ef9068e3e3a7b0cf5901f612447cd81511ec207245b1837f1df13d4e6ee85051ea30c3c7aa86d90a02287471c8351082e3d442a984fb1c9e38ec1f380fd06593d461bf8f529c830c3c07d8e409bbb3d547a887ff1bba154c2ad88d30db204842808a1d082e13ec72786cb07ce3e1442c4ddd9ea23774082812111a2) (ReplayFast.packedGroup 6 0x352a3c4c3370f120ce2592c55f1eb52966072831e893b0e343d08df50ab6127459289611ece1c8c0e0840b05762962120c38d0f423b6468e8df51972309c66f81130f161dcc120876119c307041e280af0b1d087e0768d1e8003087c000889f173b2a7c556c37510c92a7e50089ed0fde3e142434001843e00044e3c89311d331fc24dca0113da210c40b4001973a3da410f80010a0a106c59288a1191608ac1b989c7155900065ce8141000208ac1b9833102862ac2000c21f10aa140410f8899112a13747b4838d0f422e740988ce1114a0fc4474861107e20e343d08df50dd23ae46288d070e3e07c415d8a9d0002126c61a842b153e1d3a670c3770cde1c4c2a68c8d13cd2e767b4821f173a141420d8b251142219c645c37501f6299c7a98330964b0e342ad8b251ece1c8c54785ef066d2e767b4821f0a0221fa558c329066203f45584b4385f639fc500832b01ea1f8a569c37501f63514198823115612ab67b6833090ff13741c68131150e21fc554c3c10b0a160a43fc38d0f4237d465c8cdf10fe1e2419b86b5060e0c2426a84d7004a1e2a43fc1c11c9a0f1416b887c8f131e843c484d70d5a3b0438f877305761d823c4c7a1018e044c3b787730ec61d8407782bb004a390210fc21f11a2205447585d79232114a10fc5d71ed2087c3c4850511a63d9c1cb8a788f131ff446388cd05fa04c426e850111960c743c488d707e2084c10d87ab0f162a1a3d5c0e519c11e2e4c387470e7e1dcc089808300fe337c64586e518691e2642c841186ee19bc38985450a9a308437889e6843f087c282806508363da41c682fd15a639143d087890f562634208878a8f570e343d08e4508360bf456980ed0f173e8424e8b2512c2070455447898c462e7210fc50109ba3da41c685d7026237d43c487a11346104410f88df08a5087e76c8d1d071a0a34098878b043e039425f84d907e22ab23c5c3dd07b623dc65c86110782161c212441184362ab210fc1f1071a1e846fa8411000618443c5821e8f43123c246872288230e346fa8411010601fc2af81b919be341c1e286e505b21e8461a441182261dbc3b987710e7e1eac120824308221d2c54f8b428f133b6468e828d05fa17144d181f1063e349407680e50226087c3c487728baf3da417e81310bae234440a88eb11060c7c68e89a3018e083c10a80f08baf3da417e813110fe3c0c46688c70ffa3ddc28288d30836156c7b38a9b021e04347bc88d7042e0c840768a79073a070c299852d09a6333c50c85d7081e192468a4a798ab623843918e0f0bde29e27bccf670c460e5c707c55b11c21c8c70785ef11b13dde1cb8f7185fa239c26e87fd118e04c418f831d01da039410787470ee631440894f039e061414032862517393c0e26e81311e060e3417e83c1063e06e407680e51bea34744d18113041e085c3b788f70e7d3c0e310838d1346083476c83bf047e3c0a5cec38d1db20efc4d1823f05a62e7243fc87710fe1fc443c845291d318444744f6f845e288a7b4c1411ed23dae70d88909ed322b445a88af0ff2114a7b1c8f5041e0c727b0c869197e299c7b883309ebf23fc36e8c5e893b156c1c68d070d5e1ab437286e7066e258427287230b1a0aec2f7867d0f3a1f8424e874e9ebb1b741c68b771f12341a7a4c4010bcd3b0625d84bf0225309e0728c2680a33b040284c2f86ee30ba62dc0fd18b53b9e08f84f29d8b19644644e9186ea0ddc4394e0f91c23d9c70787229857196461540019bea3934000875d0672342435a8f5c9d1708a411d87e49cb31afc72c4e7d83723b9a720cb7f0e3d37d60208043067923a650c8cf08387162c0e185888003393466f875d0e9623a43b880010225361e1fb8b0708e217626aec20d0ba934b60558f5e99e30fc42ec8bcd0baa11c429686ab0b5e16c44b387b30e3e0aec3c78248983b19d411f8600964b13747228f6714d2122c20786e50dce3d8c3d385330f6d2ac618883130d961afc65d83e50dd213ec2a98d0694b3341c54787230dca32dc2478c1c91d332e439f8d09097e0ce406384d6900f22241f8887c8b071ba4683445b9b261c046c3875c84cf0c0418180f082830504133893e869730dc4ab4267828225441a5845b10e222ac1878333026203ec2488faf12ba252429a858300b2019448b880712b61b5c12a8adb1e8e099a403c4bb081613a427284d709aa065c06380251aba03bc3b1876e8b0703ec1878e8311d1116e0a08951105e24c4481882d0696116c36b82551f7a25242c18065122e105469689570c220fc457a8b0701ca03b429585330a6a14b4667895d1d160604385458382820d2c417845b1f7a252446e88711f9228444ab858301be2bd453289168b070d2c0a0882f14b1116e0a0895110e220bc498882d06960ccc098895b1f62252425d845b009e019448b860f081613945be84290aba04142c1849f09ae037c6ae81550ee63e7c155876088b705041a588dd10e23ec44a484bb12b62b9c4178e4102b6373c08281b303aa13a404e840b04a2245c312827505a60f1a133c1190fa905060a088d5100e0d2c1338fb91edd099e0a08fbf11a90506403830f0696116c023805900be050436b8fb904aa249c56d8e43023202747a38f788283116c02f8807061e0d2c0a086bd04ce03d408c80dd02aa0cac0ce816b03d9099e36c8065009e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc4379886295d7151c5754f6986e619a44fe87130a8e304a7b3c54b06ee1c4a7aec54110c51e7615d879c9eb703fc3f34f59831a2f12656c1b5195919e643780f70cf13d561ad8f0d83ee0922781c3db07c2174276cc25104ba3b62778ca39080d3b6635386a90cb21a4a0b1c62513e637ec128826e8247048c0b180dc9bf718944f98dfb01393a0620c843a9cd309341374e458466361a4f0c50300ca27840ab8121083118fe740863e9c8303cc7ba4e218d82170473f8c789c1f19145b64e03844621ea38bc30f09fe1b640908faf0e2e28747db4c878d76190a38bc30f09fe1b640908faf16063f2c50e80fd01ea0f9a1c7c60f061e0ccc7b28e0f1f86102c1c786ab0e2e17c21c7c5630ac2102c25d84e90f42108c2c0871f071e19dc20584bb1cfe380c19680df190d380e307820d044630dc47b87dd018a380c0884e0f928e12444334e038ede1dcc3db876107da2a624f0c62513c1250611589409b2f0f741f085f09aeb12ec38343b58dae0c3c12a8e43069e3f2c30d8f2713e638cc1da808f00ce12bc6ba4d878cc2246c6944d759f960d3c72189f3013a0b443534d6d913a17426a5c71b1a81352611887e29a3b00a401b8d109a2b0c3c62ec32917c727b424ec22b044608c43e844238846317438a83b9003e228c5f1849d129d2f8e21183b90e2a0004424801f114631741c38be3110e23cc40e892116ee14e429883bf18da322616a849298bb108c38a83b9003e228c710886897eb06ec3ae4be386e221a2596ceb918ba1c7a53ec22914f919e633c886e95a700cc2014a7b84562cb2211c7150772108a3c5c6650d51175e265812709e9108e0008423070e175a33cc0ff10f5175e4d78ad285972f8c2408bd9059626d2211cbf51912108c24ec37510d1108e5fa8423103a23cc4908c890df2341c45e838d0f1606ec0da8a7b093a1c7c3908565057619e419b86b5190d127635786ad0bae0cdc639849d0e4529ee07480e302660ce419e86af060e1c7c15d8a7a8f171e2c45e4d07861e280465f832a8f871f0c5974cf19c8627cc1364cc994020cc4195823104560c4c3e84c8b856625e2641cc8312f1322600f88a317eb108c0df88b68847000400f8835084631f45fa88308847000441a842318fb0dd44184423906a33242114c2d86ea2fd65008c8488470cc441a42b98e9e30b43de8ef0803f000400f8bf511a102a615c85f280a7136c2c7813d015231f421184a100a61d543de4c698a9a151461044939b26124a624cd9316de0c7c2988c8888f3326c23c8db4968712f425f8160963b1b342958d34962336cc387870d0a8a2bfe32c825695f31534338871095a73824427401f8002007c52cc8490f4b2fcc49b45d78d5a1b94643401f800229641ef87a50bae14cc57c81bf167626bc5a38aff071a2b4c00f4af98002210422947a580020f7c52c8cbd08a50fee47a831c803f1ad4180830315f2007c39f8b610ede1e941fd8423083e16347b38c4895a71ad418083031cd22be41fc873f0ea61dbc029807f18d2367a558c6e70aae1c821efc3df07b623ac57c883a94b3010440a8aff0fd105066928140928303ec70141419ada35d2000c00112a2237452c895d028223144a088ab15a614dc29788711262240c416848706e2223c5588eda95a7000452c8a2712b92ac616a8aa99a4a364c2498d748b43008c47380c70b4129e607e823b066129660008941115629165888487940227b471184870fa916de2db8b7c9283000449f800111ba25440a088c505fa24c4481882d063e34944d180ed01ca0e042d0c3bf0782238405582af0b4116de3d3840e800300042db88d50282250445e499384661784364832c9283253c36e838d103a2484098871f132621fe1e080ab056631945e245b7800224dc46a8141117a0e3443f88a30b6e18940328eb9077e18be11f8d968bdb3eac19845b7917a0c14374838d103a23cc49089411d722a1c683871f09ba12ec086823f0ac219d415d84150d6e17b40fd862f129a0924300878d0c121edc39f85b718e6008c6c34a2f802e271e1898a2e8cbb16ec32e4941928222f4543810515a621a243fc00111aa050445e838d103a248409888e71db20efc1e082af015606245e245838c222a7224ec2bb1a91070e30d849c8003050400081c3117223447ae893c838700040a08f55038604c470485828f1303ec7868dcf0139160e461838d0782160c18285850f111e2e1c683c08387382447f8829125a114a000c00111a22e7448c88eb102a114c44f40018002070c4e3449d8b7229120e1c0011ed20e5c0e144118c162c72120c6111799070e3fe88c7119a04c447088e70482156c7b38a69021e1c8c53c8e0f0bde1b9415d88cb0c1223640e18617186a235c3c98cf103e20922120c8e711c204c4120849d10ee0bf43fe88c7119a216420888d7043e29643c5449d85fa3652120cf7111a500060008f690482050424e837306ea0c6c1c683c1150e06cc08281591eb2019443f449d871a2aa419c810515621374722849c956327b45008b430fc6219c1188ab096872b4c6454789871a37d468a8b2519c21e22554c2fb1a8a2d0a120cf69071a050409882410fea22541e0849d0372070437483051a0e16143c442419ed205040988241071a2aa2120c2411a2b12741ed8b0684830bf418f80ed048112761c6855b093a) (ReplayFast.packedGroup 6 0x20a447f86e90e3e1c841598c83195a2fd407180e9134e1dd41858c1f06b914f61c383c1036a0efc055826508961b745bb8aa30e3e14c429c8645056618a465a80df0a7a28ac6598621132514f64bc82d910023832225cc610dba24b2222cccf0ba9099621185810df211141c386e917e631b43d083bf07821c7c3fa88950efa02ac15987c31a3a0992222c387088a37d462587ed0ff2037c53b4445870e0efc21183c1015606d42c08aeb05aa1e8437c8bf50ed2320c6c38445089614f26c3cd7f1a3b0c2c13e8a9099071e8463787c295d71e8463d8aeb0fe21ba46414aeb93fa3d9c57547c38f8615943904c8b8cc21c32600c311178b08ac1974ad38cb2218a3bfc47d15a512467f1858109220e1c3748fe8892312441c383bf05aa0b4c38b8fe30b0219847d1854b19361b6c38f8675180112461c384910efe24b441483bf078202ac374871f18ca322a3bfc491070e3f8c2c086dd1fd112461c38fe30b021dfc496882909211dfe1c386dd18c23f8c2c086dd16ee14c429c83bf0782364c16b82d518ca07145e2877f10021eda663c6f30a82326a5d0cfb90e2e3f8c6c3820d1c8a269441a4b5d94be2a3e0768a65842a0c9252fcf63134d29761fe8fd88e2f0e3c4328fe30e2e152c52e8c2f110529761c7884510ca1c5c4f0889f1272205448c83871fc616046d549e186ea2a7a38bc38f127a1b741c38fe30b023fa41c7871690ff18947f04717927a124e5158938871f0e1c7f18581071e124c45f886b0e2e25542a58c2f10fe22223bec8551ece21ca249c493070e3f8c2c089e11bea1e841df83c101561df47aa86af16ba2f124f0c493070e3f8c2c0887f9bea1e841e08f551f511e0e2a08b328e2f160438b477d81561c7c63282b30f051c5e36e8df50f422d8c38f8fed077d124e1c3838f0e2e3f8c42b849314be22cc3be8f6a8927230c45787f9116a124a3ccc5d108e21352391c531198d1c5e7f188371fce20c42a58c2f10661c5c6ef88348e2f0dd462783b59f961c4a1c7c3871fc6160443f83b5071e208447b892510d607642a58c2f11123ea41e0818d0312319454d87c31742250a1c7c3b510fe0e1c7f1838f0efa1e6439187168f330efc3d08581042e0b54192831d01be2a3c7ac880914ca27823bec61107e21eac2c087991ece216c3f6877c8f3336ec10b87f110f21df238bc85f1ece21f21c7c581071e21542a58c2f10e61fd43d0849187823ea43748c64871f1be438a83b909221c5c3cc886d08320e3c68e885e8f333d1c7bd4723895e140c1df83c105a606cc52e85a70a82154c391867518561a923bec3bf078236ec05582130436085c5b0877d0f32071404182d8876b21fc1c38fe30b021fa4420884b076a20d4418854b185e20cc6d5c2171f520f0418e86af18c90ed638a83b91ed220cc374871f077e19d416983b5109a3edc6d5883e9f6f2c1414a8c3690ff21fc4aa892511ee20847db487f870e3f8c2c087a1077e3fac41486e910fe1c7a7f6c2b31eb13fae36e8a2b1fd31c7c1df83c1056602ac632878385b21e0c0e24fe78fd220ec4208493109d3f960068005107935766ae832c9fc71c541dc8001084621127f0c065147d3f7e515893c9fbb0c3c04d4fdb8a72195270fce1f14ce28043f740d789f6035c2944fd98cc6179a66bcaa316ee11c42878cd69b072a8c5bb8d9308e214ea3ddc6530c962d2a3adc531097a135a251c75b0f76128a272c10b1b062c9a260c50f09821392652c4ab0cd6329260ec10b1a1e307419e4a3d80ca189451e4fd38c4a27cc52b4fcf83a237427e6c03907c53d9e3348f669d37199c74d4fcb8cce304a7e3c6cb06553d1e07d80f501fa3d1c3f14fbf81fa08ec1964df18c1e182c4884d1d93c2140c3128d1d1be1380e1188e029f7b011402185f49f73213c41d88410fd23ede1c3849294970c1475c8a910e3e0aec3198a4b0cfa1e4c3f04fb58dd23202716c6d71c59343e6878b269f6313f420b4fa78016005463c4d459a8a03ec189849d066114f629e8cb89eab062463286af0671292e18286e91eaa3ae20c7c193031e2a3c19c46178c2e292a5d0c0df09fe2e827d1c7a10fda1ba47d14be381f21f9251ac30f06e62f8c51a4fa38e423d661e083bf01563d6276cc2611db137c60328df09f4318446f74eb18dc63ac26b0c6d71ac13d1636b8f449e331b4c78c4b358c3a2cd215cccbd05711f0e36e87c29db3095476c48cf98ee233a710c6bb1c4133c671c8cf0999f0f846674f478dae3d1a783c0051e0d3b4e3698ed295871b445614d61800a35827a2c6171e89394e11a8e529f3f00147d14f17801e3c5a79fc6d71e7d3c4636b8f1097231b4c5c84eff8d7e3bfa346c6d10d192cd62808b3480bb187402e4123862e048a57cc37715f13e4e377870e97771afc5dd4ba98c2e2ea2679c36719e52f560f08bd49c8303ec72045d78db2175a79ac6d11e692ef63678bbc8b7f1b3c2df4f9186d22802766c3651d993a363348e8c9d1f19847474cbb861e32ea525c5b914953e3602f826c9f1303947bcc303063d25ee0248129013923f6684833889271b7438f84230b02124c1df82b311f9124e5bb85310a721b745b1871f077e0f042b182b3092625ea3e1c6e50dce1ab43e14ad78db22b5a7bbc23314253dd61828b269ee319145824bf5836a2fd276ec01300163b72575caeb1edb)) (q (ReplayFast.packedGroup 6 0x25744388375169e2f961878a7501ee388c1944a39890a21c24dac68316de3bca1bcc54b06f1233e51c866d14991ef6245848d1a99159621d891480db2fcc0364281933e230a036c26500da0a042b283810f7a228c0df83c710aa0ac44da88910da622543fa889b03020dfc39a87330aa619d4696858b0eba14ac46786eb0e1e1c2c748864504fe324c2d786368f7b01b4140856507022244369826503020dfc6fb87330d061ef46114b6f8cce153451845658aca1b4c132818116dd15961bf8be5070209940c088bd037e38542c588570aa6159439b4be584ca12141c08856979314ac58549e788c62f92480c37313cd15961ba8c4f0e1a18e4780448586ea385a140c06d015e0a0445441fd8eba1d3c2b28d7f0fa60c2c2b386ed0a361adc0fe836088cb0c3c4dc82330cf20cb2140c0af10de2f2437a80af0dee3284232838507061b6c24286d311fe24b4414837f1302253c0df83c712022a6c09b813b0aaa038c05389bf0eba1dd414049818dea1bdc65086d31056332c2a98f9913012f2624286d316df0dfc4808a7797922a6a4b6c40b12292406187896c89431b4c41584dd198a02340ee84b50e6637dc3418ca10a922402242c0af0702230a036c38106fe01b424288a111760c3c1328be10da6060425088668f7b199c2a38a3089430dd4601448580da12141bf8265030229bc45181bf070222443fa889b0fee1b441c283831b7a3b4c39a8733114e027c2a985750d061d3c61187bd08ca0f1c2c6858b10aa12842958c2f1a5621cc7db88a4890b0dfc132818114de29dc0df8c3f06ea121253bc37f07022dbc53b4c039b663e4c39985210d062f960098fa6890b29bc368848496df0c3c1328be103021b445408ae9020a049c63c82311bfa0cb253bc265030229bc36888bd037e1cd470a8c0e80db02bc454894714ee02bc1c088c30dee1bd4650838507060dfc0364aeb90de15244a7406d861e1b444158a8115d238d45758129024e21ec4bd81b313e601b402a84ad018529de05788a907060e141c08a77037e02bc461894706fe2bae18786d1125a20ac4148a811b8a2ba471a8129024e25ec4ac887b13e6380c04f805502c60f1c13b891512f218847db895494ef02bc4a3837f14de253a242c7350e663aec2ba86831de502be1328485015e29565f988aa92c731041a840af97e6121405787b1114502be5f980ae920b12346c3490180e22bac48240af890a02bc1bf890110aa1bdc37a8c230d8a1fdc3698eb3199622842a98962936b06540cc8a9a920312143fb80af0da60dfc6628df714de1cd4399808d096a22842a986870d06353454d88a7184606542058465113224041e381b314ee2152480ccf9013e22543fa889b05a60ac464487af10e6199430f89008b9f33e44cc40af890a173c4da838907162d2444d87f5112a02bc45145cf890a0dfc1c08891116a22bc3fc80eb063e2dbc3578301060614ac298853910ae2b3454a86ff041a009c1f585cf0c8a31244cc88bf10ea189c6018ca51bee30f24dac891177222f20fdcd0903f61ada14bc91d052d1ebe44d87f5112a1f0c452448584ca26d4242837f183e0e0c1c28daa890b320c242837f1b4a07a6362826517c21bd437b86db077204c471a87010dfe14ac3228a5503d212ac25788630a123a7a0f4c7371c1a16942cf8be503d21ebc2848625120129562b9872513e629526d2c6c504ca2f84535c56f0e6e1a2c3438a6b12f612d409381290dea1bdc36d86b915d227cc6d288631c1a14ac3804da5896a15bc39b868714d604143628eb308aa3524036832d11e2037c6d24c83890a1bd437b86db06fe0e0c1c28381187a22d43fd88af0ff21194255885719f21bfc6658c830c8a15cc392887505c21a92765c6f50dee30f442b8eb38ade1cdc6658687009229aa665c4ab0a923832140cd7f02c20a046654e0d8e6e169434584a894f712a42a489b094d715bc35c86c314d63aca242c265090a26d61c183850702231418782650dc6240c498882d19f21c044388539190629ec447448586fe26d41c18385090a36ae37186d319f21c0429a8539124223cc40e8c83110e1ed45748f60890b1b8c369830f04ca2f840988cc514de1cd43998df70aa61a1c3418f650e021bfc29586451b0e12141e381b3120a14246d5896310cd36ae0d984b5061e09945f08963011a3bd453bc07114ed361e2458d7d9a9a2472242c4b505a61aa404f8d7d03ba02cc42d886710da218c3e18d75090a21ac1fe885e9afb2414312850892c7258c54d43578da61cd42a98573153602740828356998b1cd439985731d9526d64da8c1f87021ec445e40af837e14d42c78d8d19f21c045c080af0dbe35f24dac37f183e3d943718383070a0e0467c8701190222d442b8539190621d41b889b50d7e32b653d8856936b1cd43998df70ae626d2641cd93191233144df4c1f86fe29ba5d7c231167d26d63fd868b0d060b8404e8c3d00de19ac4da4aeb8a1229de4f98bae932706fc63b429791de20644df40698a72264a010c299052e008403449938ca61c120fdc1fb067520066d187330da622ea3e1ccf91bce26fc3bec53907ee2e0229ec87110d221b4775886684cb09942258387077e0f0405581b50efa1b745bb8aa30a7a1c7c29885390c520acc65a80eb0fea22544df477d870e0f040da83bf0156099422584230b02) (ReplayFast.packedGroup 6 0x3cd459388a089531a2c34b84a90b49018e0318577187e0c322bbc063015e0dd41328181189e151413281811d761c3403689af0cb23bca29ec6591851036e0d083ae80c715dc13280af090a060403180df01b6217c3698779095e0c3c7228625065a21ac55f820d04623bc429e8ee90d521064134843a8a7b19143338b6d10c621b42b686871e09036e3698265090a060406d84bb061e3914196886b041a0fc47d08a4309a9036e2c0818110ce14f42b78cd10e4e21ac58286450eea1c2a031c30f0da6099424281810d9a036c031885e8ef315bc3a28cd10eeb151c7ae4063895e0c3c369862518922afc3ba8867161627e429583eb1462199c4318df7075a24bc4f98f4300c63a023bac625095e2a3478d84fd0e8a0bdc3c146cd991e21ac385891b163915de13280af090a215c43087ed10b616040c0806d026215dc433853d0da215bc6d18cd10cea1c9c43585ad0c161b342f885f301c603a4204824504862e146bf84fd17ea217c1de8c371f6e1f02393ceed198e218a366c0db0b5a182c42f85f109fa10245c2457780da3dd206dc61107e23aac52184da815f036c057828197e622a2099c0eb050102be06d80af026505a62bb87348267307c5f988a2815f036c0578bf300da215409984af13222ec2099c06d0782226409881b302d2142420a88a116ea22941f88b070a5627e42d181330aa62a6a0b4c6870ade3bac79a8c030dea308a057c169095e2fcc036889b0fea225445383c1077e06d40dd82d3015e128437186ff0c8a1aa4304861f1b8e1eba2b2c4af0ade3bda0b4cbf300da226c3fa88951132229c30783c1077e06d405784a11b8e05a2250ccf90d5616b42d987011fb61bfa232c7cf0acd0d5e0758dc2861b01b41e041fd832e159a0f4cf71128505a603683c1077e06d40dd80af12f1036e0b48357061e036c369813100da21bc1b8888d03d213744dc8679065a11944aa84bb11fe24b4415882904ca0f041df8c6d037606fc16a894f03fa128454d8d4d125e04140998409096a0d4c26c8af504c2097c1f5856483d320ac71a89471e361b4c620882b095215bc4d88c0312c6150c6c540db861e01b406d885b0fda21841e083bf19f206d40dd80af10a61b8c4bc822b055a0cb41ad835f01be1ad4186830b09b20ecc1f583f307f2217c435862519fd036e1b886d300da04c406d84dd1eca0f041df8cf9036a06ec37187010a7224140f4887913721b344bc82ad06b60d7c186830b07651b3600c80e90fa227e471b83f9046622220f4c4dd120a06ec0da8cf91eca364c16a8c89196a0f740998b7c81b7307c18786e301b61ed460f86e30dfe1914327894b046618841968a7d197d036e3698c4901b60eb4648892f0e5e12d44f984e10d49036e18786d3066604c439381e91b8a200439a83510d0615cc09680db1c6e1b3411985c28e4f1b4c6248a6b14dd1256331861f0d3d0d5e5a1835703ee215a1abcc1f00da09941b8835709ba3d941e083bf19f206d40dd8779115e22d4057887486af1c9c1ab84948e4f307c0fb88bc86af15bc1ab87750db61bdc37a872703ee1fec652477586ae15bc1dc8da303ee1a0c34587fb075e12a40d38c03192a30f224ac819123a23bc3ba88ba86af29bc0fb8eca82d31254187816906ae21ba4b1cc0f0a8626c2250c98109410d5e5338e03065105a624a8c1f17c2341c03683c1036a0efc26e8f6502d2216c4308c9282d31b4c624806d077e0b4c1e081b5036613747b2830f06ae0eb4648892f02d2154c2b687290e5e12d44f38a9b1a9a361c4e48eaf02660f7405789f91906201a1abc4dd026207a426e86d318920c3c1ab808d12c52f8660f8d0700da2f8442d87ed10c20f041df81b5192702bc4298973861e25ca624c30f1c7105a622b816897c304c45f08c4919230c3c3698e3907561b4c49784a9136214ac2a18e95181d3126369856f14ea26e45338f5a97c30c3c369826517c237dc624873719961cd43418a6b1de931263698df7061e09945f0856f0ae607a43998cc50d0607740b48ef492c70c3c4b18a7482d315240388168934316f464e449593423124414892d11fe230c085806d15362c9c19e83c1077e0c1c15781b5037606fc24a8bf4990718944c74c499342137403682651eca0f041df8cf9036a06ec0df82d30ef222bc45a8857015e21d469386ff0c8a3a9465d8cac91f3324428485a28ef313747b2810b09ca301419e848b0ace0abc47c41f78dc601b41828c811bea0ce419b8ca306ba0d6c3ba83bf19f21bfc08382b503ee11243bc49a193422d0e414892d11fe230c3bac30500da0ce419b8ca307820efc0838133055e06ec5fa874f0eea329c1ae81611686145426b49a180da1b8c4d789a1117a23cc4908c4893431b8c4d086f70dea320c393872919261fec42b8ca5987a1bfc3228c03095624cc3524c8393421bd437b8c9311761fec42b8c3d0ade332a4d0c6e30772320c64988bb0ff6215c368856f0e620b441d784a903561c042958cb11dd61a0c6018417134230f264ac4c91c79324e18286e300da328c19c833706ba0d6c1df8cf90dfe041c15781f70c5a1de6148877899071b8c0368a6f123a23bc45d8c49860a0ce467c86ff0e0211c46604c41935e253a60fc06d135d303e398868313ce300e2a48c94969f0efc057c06919f23222036c06d04ca29540368265015e))) (q (q (ReplayFast.packedGroup 6 0x1bcc3788eef0a9a21b23cec10712b21c3432c810712b23aec777854510d9134656287130de61bc43338eee820f24ec371886d020e0bd45ee894d0a6a2fe46d1864f01be3b34445410790da36441bd88c11ad2134429a894d03be041c26784cd1bc2193c681888a820f14c429c86e306fe24a447d8825060a1adc19c85b10b5e041c4cc83f901d21362268c37b118236444368d6906fe1e7406f8331041a13446d28dab860a0cda6d2c4d50f3a03a4371837f11f620946d2895b17b61c7c62085c7057619f435b8d090fb136964138da48f3b1b8c1bf88fb104e135c26d86b5097a0fdc19b879d12b6369669d892a8f3b1c7c620879c9b472fe42e684da9b2321344f68a0110861f92171c2e3079d35a617a83ce99ff254c4368cff14ce3a2a671c3f9134d2f2608c80f500ca282479b815086f70dec5e48d0110d92f266718bc906f60044004810106ce28025e4c37b1d7e21b24a2c64f1ad10dee46c893b00c621346e68dab129a0dec4a2812109fe15bc2798b91082d251646c893b00c621346e68dab129a0c3c4138e351e321d9402f8945173f03d45cf4945904e36ac4a688d91276018c426830f1b9a38d43b28e7f1e3225143698da30fca0cb46c58a1d01be050c0608bc90b510dee46c893b00c621346e6830f06f603ec6d2437b9b2237d41bd4d9191b2364449d4df591b224ec031884d1b9a0c3c78c8e7f0456023402f89c7163a1f926ecc491127537364ad8dc991b224ec6dcc063092136ae46c8dab0b02108c49d4dab92b623646d58db3909a018c49d4dab90da03ec1878da59b4a0cb26c8c0631b2221326d2c0fb1b0e088c11887e49b4739fc11187e49b230c3c194832b13da00d450087e4853f362c3f2829f00b237726c5c315049a3e3478c4d8782320c5c7cd8f189acb0e0469285a09a9724a44128d138dc60e041828edb07820cdc1ad8187055e02ac6e48f0c9a0f0c140c389a30b420c7a67fc33106520c44671406d80da12422e7c9b705fe1c0423885cf099e335a67ac6570cc6002a648c60f0816324266bc62b0d6d332e0708f788b9f3e242e7461d80ca18741394cc785fe2d1c662c6e305fe289c6f386ff08e214ec2e48cb58a221ada658cd9300d233e43d94abd899213c455e8575000132b63118f4888fb00cc23e840699530bfc37486b6873308d472b433b8c363bfc6e2411b8996046c27b411386760cdc0ca811282ff0e640118a9106ba1c7c31981f3019205fa653c39900460e5c5438eb915221c7c06381f1182d32960048229195104fe09f80d31a251a3e37a868e993b008c6b24c958dc61ada649c61f141531a642c865918d1324608584e51a823c542754c83803e2372624c8591426299c7c74c418dbe191c37e4c3f99ba219260fc4b30d4d2fd61c38bf498070a241054bf58dba2d8c38f8cd7077d2e865d0884487370e6c1ae81930e412fc66c98bed8e0a14dc3d94be586220cb25f0c30f13651ebe17f86e30f6226944db86ff0436084c07885c90f5d2f36369834f16d224ba5c2cb230dde007a5a7c2c9050d0e661cc835b056e1c7a5a1c6cf1b9908f66a584ea822f001c0088117047a03d40a84b1d849a3c5a3c5c6210f152ade369861b156d2be61f8861113e203940768265179918fe016863e95eb01247ea4a7b84a63c92537cde71b262222535c64f0e0929563278982855b1bdc29442918dc61bfc1ad8187077e0ab41488978948708cc51cc62104ed27d61008205069d279e0f18f3700012726205860f0be926e60c58e00936311b42e848bd891e3a8433f41bb83763df23d7c0cb0d6d1e0e3c182151acd0e261c4868d85aa0efa22dc063127a220c47588151232116c44f868d0f5e24da346c063110623ac48c85811b261b8c7588a270dfe1454329853a88b7018c49e868d0da6312422d88bd126d116e031888311d6205448c89af1b1a0ac416b86e318da116a4c0c6630d5122f618786d300c624f444183b9026226044dc886519ba1b8c37f89b3117926061878e350da615bc78d8cd113020dec4d88f85065126c618781270bae393c7168fb09303077453d898113611a36031893d110623ac40a8919117227240318937117204c41828381164e0cdc49a823f0da215bc3468cd1078221940d98c030aca232420b86f70a86035a4e4c1bf078e0b5c6c889ae93230ddc57c8e0b0e1926062a188c892c70c5c5f6491b84aa2fc23e0c22504dd1ebe3d787c11b1923d657487d0917b24f4327893890031ecc3708d768f0723d43c147c18ca6192c14a831d1ace1abc3d9852f0e011ebe6ec831f01ce1ebc37f47b58dde326a3d7c6e11b261bfc38286af0a6e1ecc3c1c31f01c2297a3bcc6e10a6e26623bac1f10e751c9e10b8e70885f086c6dc430d81fe33d2132c5330a5a134c22241f78a92150c23141b593ea10bc27d4055899215d427a403b80aa08b401d406384ca018c52a826500c601b44ae8c1f14722542036c06304ca2954031826510e207dc5f28371111e09940318903126220b4036830d036a2d3a0fbc06304ca07dc46246cd855e0efa2bbc6870c3627cc47286a6895312cc55941659c9e0592057c625157d018e5f98063015e307c45140d7899215d406b40af80c6215405785770da6152c51887f716de1964611856d09523c122bbc063015e21540368891060a152c51887f716de1964611856d0952) (ReplayFast.packedGroup 6 0x153423147f3801e001400687d50fc603ac3fb80630ffe0d9c2418a8506720dfc4e9873489a7003c002800d090630142ad87d50fc62c2c07587f700c61ffc1b38ac510562a144e98c0a88cf003c0f68fe5000a003400b84671036134c241800f000a00343f78535180a20ac2ad818089a7003c002800d002e07b47f284671036134c29587ef01d614d43f187f7189e20aa233c52b001e001400680170fde018c29a87ff0fc620ac1b784671efe3b523f2c6d1139e20ba2aac9cf0905134e24180950126022c21089de88cf1b0c3874421980a042c58041ed808e01240f6881f02a507b6241800f001a00143f781ed0fee0bf400b804d008e2014408803d009206cc2698c270fca162c2c780ed0aa612643f184f303ae206c40b800109762c1c2aa83eb08ce10e440583f108421074411862116ea2f0408387f3154217c46aa814089a707b43fb800f001a00143f780170a5614cc29a852d0fc620ac0eb8001104a134c3da800f001a00143f780ed01ca01340238811007a208c426844515f218244fd880a909b003c002800d042e30bc3e84825890607b42f5481f890607b43fdcec90fed07b6007800d000a011c02481ed104a05623f2c04d00922c2c5e3858a83db0c6c007800d000a011c02481ed02a639043f141ed801e0c6c049808b03da390457a45eb933e1fda241c7fb012a120c36980931d0a1fec24186d3105e1ba436c881b0dae041c0258805102201243f2884d10560d341bf8b630e3e29a42b0881f06d60d9c37f8b770fe61fdc2388d8305fe12ec66086b70bd62df240fc7fb09061b4c41786e90092012c1a6837f0fca1b6440d8a69103e0bd45ee484d8fca0dbc24186b90e1a1c3c75d84638a8a196423147e5800a003400787e289231ae44fe44838092124424187f705fe003c0068005008e1f943f5831f01be0544412c1d70fc51f9624187f705fe003c0068005168e1fba248c00f001a001440b804b0ff6012456d87f7008e2694106826d1d9e0d32241c7fb000a32ec71c4379801e001400681959b721fba083c107109a06544a6837911b2229c248895905fe0c7c06f886d0a96120a248c107114e21340ca894d1276009c1bc88d903ca24a447d88250922203c44544919f1229921bcc3790922254c6c88a5111150de61bc89591a96230442688fb0fca2fd44ad44919b22222c1bc8959020e229c4268131032a253449488fb104a24ec248895b10da352c46085cf1226140c0ca894d109a07643f28fc91f9e056c58e8be28b9f1b8c17f8dc30dfe03b418e82130b9d364608388a705fe0de44ac892911f6209449d8d65863e03b40728a64890b27345c44379890a213409883791bb22c8a1bccd65051a041c1dc884d026206544a683791bb2256a242c107114e3594330848486f328c41bc870c9acb06544a6888b1ece21b2653c2d10d2530261c3817e909b24ec426810717e6229a3aac06502421d545048f36971f1b4c37783a50e692dbe3748ca682ff1ba40bf44d186da39ea241c48306de134438747e580be1f9418b8f18957308bc78e4a959e6e051c50447e58da6209c02c805f0fca24bc574402781da2a54013832494cb297c6584779885e1eca3aac501171d1d163338e5a84371b444958efa832b086c4ac8ab91182041c45382fd032a236417a87550ef221343a2836d14c91d1641383cf07ae0784495895b0dd21d123cec36f1b511de608388a7063e03ac49d421b9572230408388a705fa1d5449488fb104a1e74426831d063e086c10980e1134e39246f38779144d1e76436819511b20bd43aa8da906d61b8c3ce4ab9832a236417a8755020e229c55c83d705fe0c74436821706d6222a55cc19511b21d544368107114e209c55c8a6595e6222a525c4b3011e18943538dff095125a617a8c090da62b2c79b8e071e311f8602c8e268f8309343e0475592a621b449d819511b21d543d889588eab198472d836f09a21c3232ec2ff06c10e3e0738a64853f12ec4b44195820e229c49488fb104a114c4ad8db310da24a44128195078e06e4743893b020e229c4db89a5004623ec4128f890f6210bc4d3895912a6083c3778d9c832b041c45389b7134a008c10682ff10da06541c788c1125223ec41282d30eaa24ec7c487b11bf2256436d86ad0cba254c4e5888b1b0e0ddc14f465d99362dbc295854509aa3bbc1f5865c8eab041c45389a5071e2304369892911f620941e0837f05620e1449d8f890f62256437787350aa6162c696852b0e96326c2178952832b041c57388a6827b0c7c1808325037e04dc09e83c1078e0654053801d1bc912165798952871f041c45382fd125223ec412831f1aca268a1bdc7550fc1041e08388d906f623046a589591b22253449d806314960e3c242886c949736444a6810711b20dec4608d4b12b2368c4ad8b231dda36942a08a4b1dde0dcc38485bb0d0632943218b4f050e1cdc15f85931d5d369608388d906f623046a589591b461ed44ad4da3820e37226c8c10711b216041bd88c11a96256443683751276108c0c0895b1b2215142a68e991ddd364608388d906f623046a5895906ea3e4a67fc6e10a5e1bf24e7c6e9139d292e2a3854109a2399c7774107820e0d9c436479d9452222a3a2c397149516562b285950e89041e0838cfe89a31bcc3788eee820f1e7408384d112b11e7608389590f3a)) (q (ReplayFast.packedGroup 6 0x6ac0cf83d297a3182430586868f4b1e944a78bd110912fd64d483cf07422d0a5f1c33b00be24ca5eec93307a92f4617a879d10d125a61d28968979b3e1c3874bcb823a0d325e4c2550c392f1e7cf8bc3823a02725dec7ab01da333a5ddc3d10582067c5d8c0bd013928161798738800b00145024755800a1d5254ac0051529086e002821a92d300144b44595800a16525d4c0051791279e00289e6972700147954b87800a2f325bdc0051f9915de002857696eb00147e94b57800a37ea0b1c00502c525fe002897e8f1300143c44b53800a3f4249dc00512752d0e0028f36966b001479648a7800a229a596c0051b4d2bf60028ed290570014415481b800a206a57ac00518a90d56002835495ab00146264ac3800a38ea55bc00517252ad60028b528ff700143fd4a33800a28ca348c0050d212abe0028d0a941b001450644f9800a13e24f9c00513e5285e0028c78935300144d44977800a25da16fc00505bd0f8e00283e287d300141f4445f800a117a4bac005142d1186002846087cf00141f34455800a1152499c00512e924be0028932925700144974927800a24aa48fc005124d0b8600282e08ecf00143b34765800a1d922e1c0050b850276002809c8f77001448f468d9ea204845f541bb83761a3228ac6e30dfe289c75885150f751a3617f831d041e0c7c6368c9d07061a32552c04118cd09e6456827910ad29fe2af8c650b1522c6002885d19761b4c63c481f9bce332c6ed8a850e021c1418e881f0dc222c253dc0630fdd299631284b31b3129362dc85a104aa07da525c36907ad291e34583a70e6d17a62f48ca6946f17a452541079b82041a516ca7b020d187630e810686770cec0834a15956e041a508cb43020d18fe2f4863e8aef15dc083491b9236041a467c8cf020d27965e1810693bf2cb408349d3983a041a4bfce21020d25ae716810692b7371408349599cda041a30bc617020d254e523810688f311e408341c38386041a4a6ca11020d24ee79f810692533c44083405780ae041a489cf3d020d06960d2810692132eec08348fb9e66041a47cc5e91cbd23667a18106918325fc08348a79e4e041a44bcf39020d222e5de810690db3b8c08345bf8b7e041a426cee1020d20be78f810690572b0c08348279752041a412cb35020d208e6b0810690373d14083405d80ba041a408c909020d202e53f81068c0b181408348059ba6041a162c5e905891ffe4f281068ff72abc08347f7980e041a3f9cab5020d1fae52681068fcb36c408347b99b5e041a36bcafd020d1b566de81068d9f36d408346b9946e041a349cda1020d1a4650a81068d132dd408346879796041a340caa5020d186e5bd81068c332ec4083461596ae041a309cad5020d181e44b81068c0728b4083425384a6041a2fdc5fb020d093e12781068827104c08346018d12041a2ffc691020d17f634081068b831704083425584aa041a2f5c6cf020d176e36a81068b8717a42ed45b98c36041a2d0c6d7020d155630a81068907186408344678bd21ee212dc5e904b510663038106882f180408343798bfe041a0fbc603020d07b62fe810683531a1c08340958bd2170a049c5b9020d022e2f48418809b17a4349404b8bd2105a023c96b020d00f63098106801f195c34f400d85ea2f42002c00f000a003401e87ff008e1f8a01ec48300961fdc4028811007a0e04024c9a5136e168447381890781011e02681a903be003c00680050fde120c02587f7008e01245a481510fd5013624187fb0097022c04a809313be06a402680490096206c0f680630fd613fc279856f06f220ba0f6c1a900961ffc0078005001a1f8c0ef836703da1c542418333012a024c23341ed83be206c026800f000a012400687d50ade1b446f584fb0d961b0c607404b801e0034002804b102e018c3f581a9008e01243f18c8503b20542025c1a9000a003400787e3063607b402581df0906003c7f28c050aa6137447c81a8809706a418d800f000a00343f181ed1fca14ac0fb8b0707d6012c2aa8625101515562418d8107e21fcc413404b8906013402585eb101636042aa88268bd7013402384af08751556340860088cf0edc1e841a9800a003400787e30352119c7208ec90905119e2418555001e001400688170bd606cc23345eb970e06a22aac005001a003c3f181a9090607b40eb804700923b240a841ed83ae011c00780491c8205420d4c00f000a00347f287ef0352142c03181ec89a70e344d7446787020f02231c6d101ad07b63ff804b008e0bd47ca41a9801e0014006801708ce07b40d486db08c62c8c380882a88c7013436180490d7213dc40d8ced090507b623381ed009a012423184d3103613cc2a985eb0da2155441745eb81be120c199804d001e00140068d511a6a1fba269c0df001e00140068b0b19ba1f8a231c0df0bd6120a0d4c4670906003c0f68fe5009a0124231881b09e6154c0d487f70fca013400780050092003427b87ef09723ada0d4c005001a003c00b81ed1fca119c026804909e6154c2c587e3037e1ffc0d9809309a606a43688fc709ed06a60d4857d0a3a05f2231c08b012a024c23189de903f039c68f47f38c26208a269c00f000a00341b387e288c7003c0f68fe50906042c2338005001a005c0318b0b01d630143f187ff0fee154c2ad83670faa134c3f9882b132a) (q (ReplayFast.packedGroup 6 0x12d625a8016896312c400b44af895e005a2c8c593002d15c62b880168ae715cc00b456d8ada005a2b7c56f002d12ae25580168a93152400b45478a8e005a252c4a5002d07660ec801683bb077400b454b8a96005a27cc591002d077e0ef801680af11fc697401f8d2217e448388cd09f2005c4c9884100ca007c37780010bd61ae4241848d09160c6c48c8d4d123a104c02b850112262af4340831889f313e430dc783126113e635c80010fe6024c2fc89070906186c48c806310821d9427c854b10c1200600a801300161efa3f9c5f9120e123424588008d731fcc00b80010bf2241c24186b9116a1a444668993108201941c08edb05a623845da89a48d2317e448380010d221f3c49846b9800217e4483833b0fe6005c46680010bf2241c24189a51326083442080650d711fce3e787f2900313f448e8d4d123107de2ed841303ed1fce48c848d09161fcc6be85f9120e246446680631082019428189310dde00042f584830636104c4128b91157a1a044fd83ff06311fce2fc8907126200043484615845e1b5a2fcc5f9002e106c00085b90f9e24c40d4898f0fe6249c4668801082a185420b86c104a61a4c04e4801905611ae23588408fe706a43f98ec30e6d17e62fc87cf8dd231822fcc5f90c221f3c49245f98bf20fac245848908491f3e49880010b0220bc028c051125917e648c848b091217e449287a18c2235ca2fcc0010b2a1b3c49645958a6a32f22b2c52b19790b6624584890c1a35ca028c48d09121e842c440018002005c246848912320b6449685350b11000648c80010b5a249402886b3168e15944204051800216d435988e3010220342458489120e183c48c831d063e2d1c7c484290046014216cc0010b5a249435985ab139a34a2000c001124a182c09e40018c42123c245813d0bf2183c11f89070b2a1c5422582d90aca1e7c00042d990820b6423588cc85b30b64505459592621f3c2b288411232018c482859511991f3e00b8cbd0a5634ac49687a18a6a24623cfc2f516b51596310850300ca12bc688843f011615944988783119a0bd44fb85dd1b7d1e0e6dc89188acb12bc54687650ac9138e1c687a088d7018c48c42d986de218209ec48b091e17c201fc1bf18ee00fc1e389af027a1c14380858f1b96207c370846b0f06195209ec1bf007e31dc09e80e719960f1c4d782b10a6e14bc400874908a2266455087831ace1f3c3cf87df03e20b6433f807f014e34b42fc813b09c615a2451c52f0a6e06fc63b803f1996189c440c6e305fe26944c18c5f0ef121a66f38bec90930e5c4ef401f99062124031801f127d212600b800110761fa4420845310a11de63bc8654903b129c43642db82762a94041807f13720f0416d4095812a32ba211cb4304a22bb450442e797c6011a125c4a91c1e23620bec2e706ca0f3a0b4c6f702d1005e4348017049623541b5817d11463b3460d8cbe82fb296400b824b11aa0dac54589411102228c57382ff08461b8c1bf801706d6289c295817d02ba0d72125c4230dc6303c42486ff0c8a092c00b892111e6207417588691282228c47c890f0b9e252c528862100b22f5c137840308b201dc44345cf8b9e33144d248f98c4a36fa443cae10545026618b80988497005c115820d134a228a00bca291092005c60788d4802f005c68f8c791146343c65f4017849634d463c88a305ea347c5218b090052005a125c8870846252c327824b1336252c21188870c9e24dc4e1862511f2243a125cc791146108c443864f1a6a347c4348cbf1a16092c4a88a3315e934d663c88a306ce21a268fcc79114621a41b38b3d14ce3eaa687c223049e16e44e14d0b9546108a64ec31104460cb2633c675083128be127861c945331e44518c9d110e108c514894b0c9e319a514cc79114628bc5148233065a1b243628311002e016431085e304ee18fc34989f29977188c56f4c95860a3252653cf3508291fee3dd87fa945f31e4451800110d20d9c22e89ed1f5501a636e8305072e2a1c5518cf900d23302514cca7000231e445186d3061e28a41a9834f1256046402f8fab19e128a665d8c791146108c443824d145e28a44a54a2f8bde08cc5174cdd9726054265dc6e30845329e63c88a31d7e21a25a0c30f14122f545a189331682054264ec0fb10d1321648d88a700ca105263cc88708462484479881d126e0bfc6b24c679306108a19dc25505ea2da4499833a98ab0af433f4c4d8b7a0fa2508c03d01262842603c5eb03521cca00bc3110626005a5facbf5039f073c3dd4091807a02424a7c413023520be377882e8bdf0c3c7df45ed83521cc2211cc07026221a44a7842311460dd46168a670bd90cf6085838d09ca343c19e84090cea08fc2f78c278b72105a60ec5bd054d301e60388d51092303e0318936980f253c21188a31f2232fc6034c0b83520eda603c4231146253c1b4832b06620c4c7d54169924e05a404e4b858b720bd432c85fd0d411e965a181588cbf19d40f881f50be5108e3d2894f170a21a432f8f2f084526d60d485b911f5108e443893710d223542118951170a2bcc4a58a310a9a151477985bb0c4234a44da86a1044a190c1728286979b182430585eb11f5197e43487a5129e2e14330894b15e6221c32f83770ce22f3247dc7330e621a8479181af058624ac1d7482f835223ec417419f8256) (ReplayFast.packedGroup 6 0x331a148c0010521128600084a084cb0004132484d800226623e1c0010f8521060008d82894700042514445800211121c8c001072120060008f588f9f000464447bf800225e20a0c00102811ef60008aa88f6f00047d447b38002333a3d0c0011cf9114e00084528f1300047434783800239223bdc00118691d860008d768eaf00043ab475d800233023a7c00119991d2e000877a872b00041ca41c78002071a3a4c001188d1cf600089be8cab000432a453b800214ea228c00108a1186e000873c8bf300043a445f780021eda2ebc00116951656000874e8aa300043b0452580021d72044c001011112c600087b2894b00043a5448f80022a82246c3fd091708344d2448989561672223c4470cc21b0431082f5163e177a225c95904aa2bec20a444984aa0692223c66107fa1bcc37886c1002600545bd86210bbd110e07583228873079c499442d86d2284a214c865168e20c21fec6c11a5106566108013002a002c0ca439997ea26a219ac6b3066a272216cc4b1087104f634c8296810f148c292408581f6021c04080f701fe021440b408781f6020407d806301fe03dc41e808586e2306a040c83300c621da02ec233124e0e9c1d283991822096c2de8ac080a308cc4f1404f809e33cc42b404f861e0bd46f48ab506d21ec4437400180a2000200fc1d301390006245848d123235f400f80010ade186a000c13d120e013c46684490102021c2218447010a246402e82d91966183c000889b091e122c2fb8ed6809f0174000889b089202040438443088e021448c813d120e0b64659860f0096122c2448063108213fc5ef84f31cb210a4225804f087a2c242d1815b02ee218209ec449088e110c0438085010204f41fe8cb2827b04f402e43fd894a23343c1893100ba000444d891900c6210403285d70b2a13f400f82330c46275c13b82c104b61e2418885bd195e178c1fe842d0aa2167a252c4fd003e186425289270c35129627e86190bf21f3c49886d10e6a1cdc25286c309ea0494340c68b013917e627e806503ca05641ea811f0f7512962eb84fd0f9e24c439a86c30dea1bdc27a8801025612940e980168baf13f402e80011136246418786d90bae17e44208063119a186455b893304a2346230cc4b103ce005a2fcc05d0002226c36c830f02423ebc50e87be8b2b13f42ca844b80ba000444d801f089624c436884f109962b0a2cac59509fa3964279805d0002226c21e84af002d165627e805d0002226c48c85d717be21040318a13119a0d9c59f8101006e00a42578438887b04fc196405d80ba249448c848b091210f43d08906887b10f448c801f125a1654257443d803e10f4483861b003e24b430c886d13e6191434986db0dfd10f602e843c852f15cc39b405d80ba241c2fc889b012600f41198ac10bc21f3c49881a90d12329c67a405d8aaa11242238443010e021404087bd052e176c2098613049e014427e87cf12621a042b784f10992132c1f3805d10011ef63de8918908708cc4e347bf81fa1efa028c01f00a120be1198b88827b182c2d6813c8d9f12d4493461b889624c20c1c5a3017e167a00fc82f119a060c367801f10861e0c498846b8da215bc668401f830620bc46686cf003e15bc30d401f830611ac2cf84af120e007c41788cd0892111c2218087010a020448c82d919661e0c695446b905e23340c186cf09fe11aa421c1830a8e23522b2c5470e25060e0c188d91081060e00f80011136060c4668f9106d227b442187be8307007c000889b0aca31dc4c981b3108221841ba80fb14ce060c500833100621efa367c9051231138e25786a8887b24943088919091612246b9401f889202040438443088e021400f8907123210f465987cf12621bbc23c443d891612243d0401f887a007c44d443d89c6120c21e44e3905e23342f585a11262138c45a443d887a246441788cd0892111c2218087010a020403187170f7a21040498a630d9e0a5c114869116f510f641788cd1232018c420884d087a1404482484d905e233448c8063108203d407e87bf120a07de2e0824f03ed10f641788cd1232018c42089310892111c2218087010a020442688e306260c443df805b0f7a0a5c20984f10d0210f42ba83ff100123ce21f843d08e6002a471c449088e110c043808501020cac1ba8ad8909b11242238443010e021404086c70f7a0a5c209884c91b320bc4c988cc905f12344178489003e226c1b488d90e1e14ac2c448d9891a122437886f31002162429588e2905f007c44d8369105e236437988010a8e238e333871291b31c3c75d88d58a822002417c01f11360da4415c6f11d31207e2b78730901f167c2ce81a303ce203604e87bb0c021a9a1cdc6e907351fce2fc8af88f3f0ee4407476580863e922bbc08d0aed1ae6312879e8d2314044a741e183c2281224ac4a7092916a61468a348b4f023c4f345818c422f02282c5810a09142e2c0850a8a0f160428341eb8b0207aa2a7c5810a9d12de2c084b68afb16042be457b8b0215ea00bc5a7002d16962d280168b47168c00b459f8b3e005a2cec5a9002d078e0f1801683cf079c00b41cd839a005a0e8c1d1002d074e0e980168ad715ac00b45438a86005a2a0c541002d166e2cd801683cb079400b45978b2e005a27fc4ff002d13f627e80168a07140c00b45998b32005a2c9c59d002d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e06a890b049612cc08b830f087a3c6449f411781aa242c49c817d0c4a019421e893f0b2e27cc172811704e6219412d80fb17c9165e032862511f2295c13a820d04b62db43458e3e887b04c449c817d11061c5c4f188d0849704c406a890b049624fc38b88d10c4a019417a86b91b7e295c3538f8515122ea412d424b8496025c06a890b1272182c2d6817d0c4a019421e811704e608fc2b2825b001217cc2fa86750812384c34f4565861e3d0208bc2f511a20b4c0328f8515e2045a21ec0650c4a025c47c8a5704ea3e1412d8313023228ea125c0d5121624e4312806513e610f413b809d041a092a21ec6251519064e16182bf190e1a3a09fc503095e07942ce80170a3a189417a8b3282770f5c1988d51027e165c27d4129901a1bc437989b90aca232206bc93902fa295444140d5927205f44418a5501aa234449e83691c3e219206ac095032624d420d804b1272182c2d6817d087a211406a893d01ae2ab4094852b0276203438681bf0c8a363c2c7443d832624d40988717127e1b4449c80951172106c025817d11061ab44c984ff0ade046c72c84f30b463e1421e49938c1616b440a88eb173a24f4327838919fe17441f787bc8d5b2a7c295886506ea289c49e413b908a1c3440689b90a1606fc28e8d43027504a61dc8b230de20e1c4d7890681af24f44eb893f16461b4451880d71371035644186f91456116c49f4095927205f44418a55032624d4187893d01aa24fc5918aad06521c344dc86590129035649e80d511a20c3c0c989350836012c49c871713ae04c45568329041a2db4322870d0de204a4285890682531b645cd87150d861bc427b84f1120e04a42be40d5832624d436c841b00961ab449f8a35127a0da42168a750732264c2858f8501a6035427b4a35927205f451588828d5b0c3c53981290f7637a419ec36710c9064e19e8a35061e24e40be8883127e1b4c205841b0c1616b440a8e4b047e0d4c1a7810506fe24ac2f88fc109d2027c15d86b50d5a0d741ad819304fe22f251ac33d127205f44418a3511a228ac49e89d71f8a397251ac33d127205f44418fc51456264e49e8369087326a421c8372926f0da47ef433d927205f444188b9126e24fc19e88d1132621144f1ca2b1335264e205841b0c16042c2728d410e363f0219ec33d0e2d24de45c89e3047e32444228937132623424f3c21907ea17524c9c8150a5e2e7449e4937927205f444182f51336193c7388937041a3e344c949e39c9624e24e0c93303ce26a21b9c3cf07a2074c3dd417d82fa24f41b989e30c8a279a40ec1a90906207447d86f70dea23224b9c22b04aa16e44e0417d946a05f21c2c3851a4505f64b9817c946b0dc4432436585d62aca0bec8b902fa0d94519c8d1102a14ba0bec17d117128a62f286c9161105f640a817d0a5e23420bec17d05de08ac4f186450166340a4cac3731329278e4f18983127928160d488c081670aa415080b30593068416449f79e3221124f1c37313c6279e38687130de21bcc46482eb0595278e4c186691279277e0a583d6920313f42cf486185c21a9216dc1d303ce0272159cb231201029e28683b9014e0e1c1598865127a15144eb40a78a1a24fc37b80e7014e24e408a856d110624e433282ff11d631b466589a51b5a08343718701130611c43a5837f070218845b88734822b220c0df8dad078226944c183810229039e37b848d180e39d42b640a791060bfc40a88eb0c1616b443081bf063e0c741e380e101ce084c6e3842f18da0f043df879b0702029c696876502762edc16d486190c2150c432486185fe23ac18e8865185e218449e49d7927a205447589bf0e2e277c4f186691106219462789d693c7277c385893c93bf24f44df8717102a23ac37989b90e2621941bb83751106275e0dd889e937f0ff464d49b98cce3b12159c6dd11a22a8c38084710dba205447583c1077e02ac38f8c650c520acc39e484196ee2d8c1e0858510812036386870f1d761964406499b927a0da454f4999812608cc01e89d715922b024c9c927145624fa4c7c6250d4125e63278b6c92a312bc21f4685895612d404e88c90d0a1964350494f896a005a4a5c36907fa322a49bc3d503ae2192498c4b50b262f723d7ccd1119118b6335865b119114be18283811db60f04055829085930b2404e44e38c4a138a26fc6d10ade1cd208ac8b90e2a0bac146820d102a23ac3d782ff0dc624b442281bf135e1c0418f83c707060e14297853701c21efc3bc8d2d014e04ec316862b0cba1adc26f8114925b1b4c6c5827700b2017c3f7892b062e247a3d7c81511d618842dc89390c8e00fc3d749258ae61cbc490c9f30d4d247632b86631191246621785c906061adc065831e88931684224490f851a20541c3890e8cfb1f6c33e49138c521952487c6dd077e0f0405582b318ca1efa483c5410a8e065223cc3fd08f120362a088c88bfb027434286a08bdb079c0e9880c801f17f4007448d8bd617b20e3c3690661029605281c6888f177c1f584da87fb123422383fd041a08cc4d28892891b2c8c1fe848d120b08cc440cdb9113d0006000888090d30004434477980021de2024c0010091173e00085ce80d3000403448e38002359246cc001177923560008d12919b00046834515800214520ddc001037522d60008bf09137000465848618002) (ReplayFast.packedGroup 6 0x23ac08a89390c1616b418f89a515e6008c1098883014e242c09a803f181224fa01fc055113e045449c860b15e6220c4d282ff063e2054475871501c2173c6f3803e81c3015444f8c6d01c2008c2d68865127a05f43778c2f1cba39340df81b5078104d64328055113e0bfc40a88eb01e2032c35b86db0dc6264449e40a780aa227c49c8af311060bac31280a7108a1c5c19e893e814f189402a889f15e6220c17589a505fe0c7c053862d0d52138c24c84a7037e163c46488a302f904564328055113e205447581c3026a0e6c21e88830cca138c08a845388a624fa21ec055113e205447581ba873704d443281c30c42015444f881511d62114032839b127e0e1c374843d119a22e221eca4f0fc209d43f78f4b04a2046466e439b908a0194310886507360e0445c892d149e08d43f78f4b1b0d0e6e02a889f134a2114032862100aa227c1068271125a08fc47088b8867b205447589a5041a0e6a09ac8650386188402a889f05fe2054475890b0c1e0c7c4d2820d026a211419e893f073724b445c83838702012219ec2ff070e0e6c22987b702fd04d602a889f05fe0c7c4858621102a23ac0dd8883014e19942c0878b0d420fac24c84730856232409a86830879070e3108055113e205447582d305d60bdc17289f311060cf476d83bf134a22e41bf8387041a24fc36981c3123e04743648f9f15810cf6175888313e60b4c02a889f05fe205447581bb063e0f1c42280df0366019476d88b9058b04740a841c3837621120dac81511d60dfc1c0838311721494369873f0cbe1cca0bec055113e085c441852b127a0bfc40a88eb10ca0ddc73787130c8a19c42e888c908da143429f87c70f9210bc2fc80cb0dd61ada06bc1dd013903562a28c4e80af024c01e82330bc600b401b87e11332056c6e782c11761015606a80550cc2261449e405581aa188406a81c3127e05f449e87b5058a035c02a88b90da623ec34182331356015c4958521119105f606a82c511a2015445c81c3127e0c3c0be86f908b626ac4fb40d7838624fc06a86c10dee247406b8d5e822f177c239869e81af188406a405580aa165c49e4055838624fc19e89350da20ccc16280d701aa19841fe87b50e1a0dd408b82330c4234a430c85e700ae23ec363854f0d16147429083af035601540da850a822f1b442a0856f022d0cf619980d701aa0cf44228597127a186633082330c4230744e385e70c7e1fba2cbc2c514650cf616289d911a1007e27e801e858b035406b81c3127e0b1402ec2330c420bd41ea83a700ba0ea45ab42c581aa070c49f82c5124e0cf46b442c585f202dc52141c381aa070c4a5893d0e2a08cc3108ed705ea389414bc5e10d420b3c52441c391a20e1c0e180d5052e187c53e80d70e2a0c6c4828cad17121fbc16284af135e271c422429791a2035c06a81c30e2a05f444188eb046618842f38b890bc20b1436484730806232401b850d17c20cbc45c838d155a210449e41c3852e035206bc0d50386211406b8093046632ec30e89c7049e1fba06bc0d70b2e24fa14bc6450cc22a8c49e40d781ae035434485eb03520a5c20a8f351239035e0e1884501aa024c01e861905ea035c3f08ac08d0b15b424640d781aa186436b8645129624f406b8aa3127d186611980d48387035411986d7123a070c0be8597127e1a240d4845b1e6a234406b84148b2f03540e1893d078b08cc71286d6852f06a406a8093007a20743f5869f08e62daa06bc0d501262de406b865711921bdc125c693100a1fea06bc1a90d1200f467487ea81ab035c06a41298f760f2414b40d58252211406a893f0e2e266c46840d5927a035455683c4825324f41258129155a24f2269c5b90dde1b5424686930ada24944f98684849724f45568131049623440df893d01aa0f1421ec8b7127d0f163778f93091a1c3428e89b8849703542dc893d05ea0da449b8a4b079e023c04680b7017e229c60586a6822f151c3d7401f895e15bc30c8a47003e005a06ac11711a20f1406a890b0c4a24e430585ad04961aa435386450cea2db42f9820d1389092e08b88d1078a092c06a890b0966249c19e83ce822f092c38a8117108a05f422d8b23087a06fc1e0837f09a612642c7858d0a56154c38586970e6d134e49c860b078a035448586250b5a1aa435386450cea26b221ec24b0e2a045c422817d08b62c8c1e280d51216189449c860b0b5a12bc271880d0d4e26e438486750ada167c27e893513b217cc45c823f061e2e1a1e2c24b022e211406a890b02fa0b4c4f982f511a2116c1e381b3037e12bc2b98e5d0b49092e08b884501aa242c49f868f049622e426982d305ea23441c6843d037e0f12269c117108a0354485868f049622e449f85971326134c4684993822e165c06a890b0d1e24fc49c817d110628ac49bc93d06d2292c70f83cf0d5b06840f5459781aa242c49f8625127205f444184af087a138c35388d10c7217a42cb468f85ee28da125c93f127205f4441824b087a23444998597926e0dca21ec93902fa220c1dc8a2b127a275c55689070de22032125c93f04960c3c08b8845127205f4441843d11a206fc515893d13ae2ab4194852b1f0a3b643a08afb126910f649c817d087a220a125c117108a0354485893902fa220c24c84af0496234421ec2f5126624dc1e7424b837e28ac2c7852b13ad)) (q (ReplayFast.packedGroup 6 0x1f0415f82eb17120a22004c00904c6073c1348145103500260e782e703c209ac004875502421b6456b8afb00960c841a3834d143a1b2c27d803509fe0e9422f857c8013070c0e78009068e041408c803100fa021c01a87e7092e25a43ea408780fa00241a38119039e056c0eb8087046a1f8a043c00902b6075c0e18031068e04140f082e7039e083435c8969010d01f60f0826b0f7609d431281e104d61eec0e7822505ce25a40e1803100120d1c08c8105041a01f40ad81d7010f219c0438fc50695021e24b891680fb088c112820d01be040c512879d12aa30dc48a40318012078413587bb03ca25a421181390afe147449984b50b3900260048031062e046453981e1069a1ae4282829c80132a540f0826b0f76073c00482050442081c35c89690a0a04e4498829d087224cc1a48739090201f40bc85a5010e15fa018ca9503c209ac3dd8275039e1e945ee8031086a141425a47a58fce078413587bb04ea070c17387a5020a2df420586250f891e963f3834d06fe0e943ea8c39053907860e7825d04a22d0c0f0834507a900c601888f083c309445a189a9039e0c841268327125a390442a41c383c21e9440687ef0386046444f892d8642037c0e7820d14e120360f08a07039e00d4190811d0f76027413a834515951e960e7820114ae1eec135c3a31795078631281cf04c209ac173890b0f4a078401a8031064225a4090893f126a3f140f2813902b624cc498873883c3073c130826b05ce1fbc1028221044a2b5c4418939126a25a449f8fc51456079409c893d1266001425a880d03c11e96173831702322bec504834d14e624d45a1893f02b23f1414e442383ca04e44a7893286ab2fa42ce434794121e92190ca091686054214ec93305e6073c5048b4304c6054401a843912621ce414e81731019098e0e7825f00be24cc1a641cf9276073c496826302a2037c0ac835505ea09dc310834712920cf4455895709fe0bfc49f8a2512ba0c844bb8e46868f0b9c0e789a9126e0934496826302b2054417a88f907aa09dc310834706fe037c4c9899112162894211885e9327073c49b824d125a098c0ac8151127613fc7a688669323012c06f8505132224e4512842310d526462d68c9f166e0154654889e927726440e782e7126e24b449d894d047e264c725885e9327098c0e789a916e60f2413b862110d626460e789a9125a098c0a8815912762dcc1e4893302e624c40f0480d80fa1206240880c92f71884452495b8d5617ca131c937039e017c1318bdc929b0194281815892770b9c0e789a906aa24ec5b98933079228da49dc4dd125a073c49d893300be14140ac493b925a24dc0e78acb07aa3be413185051ba124b649b8251125924de0e789a9126e1eec1e48bca925b04741a28acb0139108e1b78f4e839f073c211435586aa3c641d28aca8af714742bd435586aa0bd41368423067e0f521aac6bf125a098c1aa42e792760b9a49bc26d125b108c40dc05f17b911264ac81150892206c484895b082a017c168897a904b17d4412492583c6074404e491d8a6a06d2487c4a10d6d0606031818107fa1c5a3c4c9a5070a083c4d388b70f112416615870c919b1b4427f84df0e62060c46685a291cf1cc439a88cd92560b4406d48b785ae0b5425248a3820a239a420c5a50b4612bc284481d895e1672406c457095616940d7857e8ff70da44f68f910fc6352407e81c68fd7140c5cc4297852e09ba3e3c4af0d3d1ebe295864517b51b5611a8cba815b02b42c546898a7e162a30ec6610e21028e05080a30b1902b60568588827307941ea41378f760f3a052c137014a04e22efc5f91819165e2558402890b1874591870d06ee223c2cb88ab0c3a121420d8b230e1615342ef8af312ae197e2dd863f8c422daa30ec59711561984334895715e6223a2cbcb23189e0dd474c85de890b245c2cb865916460cf4455870d05fe0ddc447859715e6255c30f84848c3312bc0ec85030b39165e2ef8b23189e22ac695859712ad177e2a28e768b2f2bcc4d2888f041a0ddc6178ae31e1515de075898c8a9f22ac19ec54f067a2144031893e8a9f2374739887089a73b5c31082968927102c2d683f11aea2df472585f11532065c15d8a9d1179121e31284af088111b61298a5288a70c3c12a8e43114d0cf619e8a4512b90cf6243833d12ae21c41b88a55111d10f62fb8cfa867b188419e884304660e6c3ea83111d7a0cb21cdc233001201643f085ef04e60b9412d433d846600f4049884313320cf456087e105a609544628edb05ea237219ec093049e32ec3ea41c381ea04645a04123823203cc7cd81230139039e44d8f8916b90006481882d01ce257467c8f89004e06d429c89b7099e000452f889a800320b417f86e31306335c00041bb81f203cc3ea41b59f1233e43808b810e0a2a1436f846f063a238c3bc40e79caa34aa01fc03f01cd045640d81191299039e02a889f102a23ac08a845300aa227c40a88eb036a22e40be884501ce06ec441862d140906d602a889f102a23ac1c1413595e624e208ac815022a24f409a893f11aa22e42f583b9142a05f43608845136a039c316845a82fb285412a86c90aee24a209ac115127a1b8c40a838711aa22e438f8675121e11242498882822b1be4269893f1cba275a070c9f30d49029e3078d3e807f015444f82ff102a) (ReplayFast.packedGroup 6 0x13fc04d86d902422fac78381e3067e248a04dc03b0db2048404d86cb02ae13fc7a884f517d615c40f18ef882af00ec090834d04a21b644b18fdd143a055c4018f9f10a9055e0ab803b0242225c30585ad069a08fc09185c50be6026c36585f508122c0c280810302ce0fc454e8c371cc6154c1ee8fbd02621c5c36c8963037639e43d582131b8615e44c380df1df21dec02f8d6f0b15059e01d8121069a094436c8963143a059a0abc123007604847ee834d04a2026c36486d912c628740ab81678fde3e7c432415782ae3e7c1ec87a310060f8c230845f08aa1f743d88f89004e32843c48ab90fa1055e3f1886b0f6208d4694886e824700ec36c8121143a00240918157102e03e442c4157801200ec09180f310b1048e36c8121143a00240918817062e2bec4b18faf04a20954280804b01b9048e004812311261ff436c8121003201640a8815709fe140446588d102ce023c04b825112463be417d82c304da09d410682350c12235c1f8824106461eac1324167801204847cf885882471b640908a1d00120c3c4b58adb15023dcc1288faf0a02012c06e8e7f102d037609084cb0246037472781a70a4e059a0bcc8551c823e6a01dc2890da600ec0088315049a05e41a48cf0807700ec14486d3038602640bc8b7b044309cc13686d305ee33c434d892b0d8a1cca0e1c1c305ba250c1a1803b04420f8c00c8255038609741338e7f1141099e16e8267128509761448f19011a00ec1108b7b02c5088601d82dd0512001c18b8119147608840b18404844300ec16e822108e611ec130825d0d51070e01d82dd05121b4c44281c3062e026478c82e9044201cc106822b06410886003840680e7116423d8073110d070e01d8b7b07c622141448179007600cc1f582dd12860a24175804711f209b403e85ad047e17cc2e886750c8a219c17582a304da070c3698f9f068a3484570403b85121b4c16085b90c4a0b9c44282210076098411680990fcd00ee1448221007622844a0886680770a2438a800911a600040bc87e710ce070c7a6807500762f1a110c22103c10b9e1608625121a16e416e8943068e0d2c49a8c37041a0b9a1a5c2890da602640f08349841a3d4c1904267842e099a1a3c90d049a098449a82e785120ccc5828c370c9e085c4a388a10dde271c59f834b11610b0614487150012234c16083471e32023402f834908462c741748e3104ee1f9c11582e688470d241448f1905ba22142198435000e108a21ac2891e3202344f9805f0fce280c08c8e8301ea054428281e288670a2478c805f05ee295a211c05f011a00644f98277041a3d4c450826785ba250c48688ef103204c4699831d186e099a1a5c0df01fa34cc450434985123c640468c84868f0c5c18a87e7068e221417581ce868f0b744a18343861e228417d89ca85830a241608f19170e299404582548583019414486c905f60c3c18b8315142a22843f3808b14ca0c74106886704ee09cc1608bc685bb0a2416e80650c460454527808b0686299478c86c9062e1b543f3434385121b4c032811501162d4c3118401155e10cc78c8e35011a0bdc5ab85dd0d510c864d288a085bb0a2436982dd00220c54126822502f233c216ec41512b20a2438a800911a60b743f3884305cf000445042dd85ba0a2478c88670c421b243f08ac905820d0c7cf42dd846a016417b8a38818338a40608e2e85132524004828911a50a7602f809c851336e449a417980b2017c0bc87e684c7334c6a084e905761d9435a8d94837721c4131894902421b6450e87d503763e2a131c903105a04c4199840b04c626dc4d28a5b0046083c39f80f10ede35d45be81970221098e098840b120620b44db89a514b6008c1444001820601f409880c5062e098c78c882d120600044db89a5004621c41358949051309a40f8873b092603c2135c31715ae132c128812284d3272472585b50e75000618b82631e32240c41680c515e626dc4d2895700461e24000893e84c7017c08c82630b4e0544079887084c7017c573820582320c5c369826306a1040e0a2820510fa09a4081889884c70dfc55d41038012232c0988263122e1c5c2e289d102062942134c22b138d08160a28009119609a40988717122e2444579889901ea0812134c90b0012232c42188991b72245c131c2ff063e037c102cd8710bd070e16e8ddc82f30c5478c41458012232c09881790c4208140a287c50386078618a8d8b05ee3c620a2c2050012232c0f0889902f227443108131028a070a0bfc9a502fe26da0a2c05915e621f4175826d04a201f4131890d047e16b42f98675121609440a28105068a3c4c54d426382420512102c1e1091622620f0c9dd02f218840f0830f0012232c0988b3f01fa1c5c3e2833d049a1b4c67841e1861e0024465813100be07820bcc009119604c40bc8899061e081402f810303c1081610287c5040f03f45d74205849a088c13941e19e32070e38b891682f305e448881c315e621f40e787c5049a088413741cf80b22eca0e1c2eb15e621f20bcc03102f101f6304860f0c162444018807d02f31f143f089f305ca04740a2cf9f10bd01f6307860b1222182408180091196210c18b8119113201f448b8a3b13e6122c13b410380be016401887c5062e3c6448b800900fa232a043c251013901f66dc890a80630c54126822517ee))) (q (q (ReplayFast.packedGroup 6 0xd7c439849d024e3e0a027c04f10fa0d0c10688830fe2050c1878317062a21cc3e887f3046a22220a1c0c102861c54027835106a60e8c100888500120954285804b05110806027887d1f8a09520a1c04f10fa168436c8fc51109013e06082dd06920d0c060804f069a08041a2830c809f220c1aa88850976050c1a1820d01820ccc082835f10e6013c1ac435f959a220a1acc971111d0d561a483430db2258c4fa87d1006a00ac1ac835510650d662808b1a86ab0d2436c896306860834441849d159a21ca1a4c0c104c603041d2868f1265050e1a48833068608340a18347887203020a1c883159a33dc06040618976140c0478061028626f40ad434386860d1a1a5cbbb079d0d2600480c0868f21cc1a2c2ff0182220c18f80eb05b90d0e1a18a1286830c3c199804f06810d0e66180c0868338d4160426384aa120c131433f8b420954484834e8647291c16d85a484e71b0450a42698dea37520e2c23f152609520b3c5f10bea0aec12340c190ee059c43c87f105fe220c6dc808100c6223c00084dd097603042e2826910fa201c30884d90f560c7406f842f09260834429878104aa021c035826d013e07547cd82d302b604141e38505153606340e24269810200040b382ff0976087c43c87f100ca0c8c18e820d04262f247c485ad130e1adc37686eb0bae0fdc3cc40c19106020400084dd10ee059c6dc888f05fe222413480650c460454527808b134a0c7c429820d01be361c13987d104a203045e342699112220c040800109ba059c17f88790fe221f420a8959063a26dc7c480ed04d10c8e305808705ee011a134c77504d1059e0b38882840f12bc2cf41f7890607da0b3c87310ee02041918db9111e159419f83ab12563c3c1a08345049a081c3e880f5138e3a0c5f08151041a140444480bf04aa0984045816708750d0643b8db9111e1b4c04080990aca12740b1433f90ee36e444786d301020c3c1a881191cfe23d2191c87301020c3c43b800109ba36e44478e351e3239fc02f8c5d0646271c0f087d0864712741938e8302321414492815086432efc356430d90e6214c67b830d1a010b9e0d7857a85bb002441942d981a2042c3af42c185b60f52144c4f709e6148c2be426b8c8e19343bc426587aa0f3c0ef837c84c70e8c49987bb16cd097631289f316ae027412e8a0282f318940bc425d89663cea0e8c5c10b7e300a0e1c56d0a8216920ddcc7b10dd059e1f58a18828b10240458b7d0b4235aa0a1c09d1e1e078c16c81590812356a061c30f1f5901ae02f806500021c54369892b010e02641a6807d020604142058b7d00d5021e12a85a10002137478c892b0d920d345168bc280d7000419988eb127e3c644958315069a1fbc08289b70032296c131403b807605140a1808700d6059a043c145028600ec0f1805f010e000444f84bb114a140c44c806b02a2037c59b406b80be023458e82e103c60464401806b096a030a0a1c03b028a078c02f808d010e04c438b88ab0da6000444f84bb114a137464289f3096a022c061847d14ca226420581bb02862d640a841438002050c0178e4b143a200c11f80988377078c02f80c302b60d540ba859c828b021c098871711561b4c01d8f1912561b1439987350ae61a0209ecc7318d6026e2fb8d88810f021c11a8059000e171401d897b0136051408e81d102a200dc13385e7075a04f2043c881010d05e6032850312a1021e4558087049a200c18b811902f23c62043c8ab0da602644018a1d010e227a0a2c9f3013700c43f088028077227c01d8131010e1c5c04d83450289026e01d8001020a06ec08c8ae91006026c04781310076227c00080870e2e22ac452811d0fea1374642808b0c16124c44c803994ca00e45ab4145915600ec0008087114a047408c87f509ba0d045c38c85028a1834249409b826200ec44f80870e2e22ac08e809d1256026a043c11d0232041400084dd038601943118115149e022c40182350182021c13941c389ba105444c8b8d12b106ee44f86d3092e22aa04dc001113e00ec08281310e2e22ac3698e350d8a29da01dc03b141e0d3412888551726390404d41238c162a4a04dc00109ba05540a880650a0900ee01d824d013605e449540dd86b21abc1af403b8076037440180990da6099a06eca1d0da6026e0008c45115500ee000826712563c1c26e8b690a09000601d81210db2070c28080010096095450e8afb07ca16e441140018076070c0dd809b062e2bec12880dd01ea037c12a81210db2097427d85530a020dfc091826504ce3e740004267913e36e44554265837600ec04d831715f6094406e80f504aa09ac0e1850102461c5400088548377026c01d81210db2097427d81af02ae28740dd845f0afa1f8c4958f9b01be26dc72041bb8076048402c81bb1f3e09940d9815101be03f44db8854837700ec09086d900b2070c280809b024604c412883ab05860b4456b8adb04ea09b43648609046a106438b8103037622aa132c1231e62026a12ec03b0d96132c36c8121143a1b0c50b8e7f15ae09447cf805901360dfc09183c10366054457388548387026c0e181b31e62048a0e1c09b007604840ac8beb00ca017c7a88ad704a209540e1809c82af026c01d86d9024213fc0ab8f5115ae094412a8167124602744a681c3835e012c5ef416780be078c0ac41578076) (ReplayFast.packedGroup 6 0x1564058858b0b1a144c288841d0d6e07e461943558fb61d2433f42959c9a127c0cdc50f0b1902c60cc838b0b1a10740b340a38372070429240218c2206fc1ed83ef06aa0fc42d68fbd052a192430885ad1f7a06fc1ed83f107de0d5414a86330cee02241fa8b6d0422028c3ac87690a7e393401080b103720d7c2c540b19c9a3ef41ed873f0cee165425287d30f1e15a42c58589077610740b38d0911fa03440cd40a39f7a1e343e583910ad2149405182d70382127c6cf80b0872306e46928167083a16341afc19907810a562fb85f9052a1f643e482d70cfe14fc592873c86ab0a342e2864f145633fc537843c811306fc1f783db0b5a18447de840b1c9617c45b282bb0112193c3de8b6d10d208443c781668113184472585ad081617c415d8b65037e0fd41f783f107b63ef41aa82d7011207c45b686490bf2175c5e787c90f421a22044c40b0be20aec5b28fbd011225840a085250e7e3424261819a8113102c2f882bb1f7a059c3b28791098602241acc4e9032e1c1a1aac6111c9616b420585f105762d940df83f507de0fc41ed8fbd052a19243198b6d053208441aa87650986066c06784e886ab25841e381c10ead0a562fb85f90bae1f643e487a10cfe14fc1e18e4d072106fe2d686111f7a17542e882170432084414a864f0c9219441aa8359037e0d7c2fb873f098a0df41ae840b16c90df629684d486bb0d74422837d1db6215a1bec93d13c2227a1afc1c103723ef429280a981520efa1aec00110890af626a84bf097a2132054c2bd01510d662d686110ba2175414a83c686ab193c32286110b5a0f741ed88ff0baa109410b8295112a0d54295858714620f0c1c3833c86ab32e447543538d2617ac0d486a10f7623ea1a6c6930bd606a42dc89b50f761a821a4c8b50dfe297c35782150639035e0e680d6868f12bc2cb43459e4212da09ac93519da22e2060c8d106de0d140608005117103061b7881511d62b5469d837f124e24fc066854b018204d2066c6e905fa2a1c1ae8d1d0e42314418e80cd0a3608541d943459c3e227a0c8c2ff089e09fc375865d06b606441d9434395e6235a183c2170bb102063748848809f3994389401f9106007c0408877060e21cc027887513d6220c5a488530f3a20ca183c883060e007e00f888c821306dc1cf810886831d74543430790a6020443b8369060e15142a68c150de22412183c08110ee0da43898ac50de630aa16ec9eb131d0abe36e8aa30c8e193418e8b771232172465a84b0833718c4677418f87160ce2084c109031e157c0cd40818102223402788750fe214ba040c04f10ea0c1c42982dd07020c141dc88790fe2220c0408337055e0d0c444834107020c147c4831d1a4a0f0421780ab09490d0e1dc8081009e21d418288790fe217141a0831d03e2009c7c4873a868321cc7488d44861b018c6708cdf094a1dac3b88ec109aa135c01280c7134e03bc0f889a4860f0c1c2a58852860f0c1c44789bf11060c260318716860f1bbc3da8889146230ac2b68883091a182c38a83b90fe2020446688850116124c0bc887c85bb013c76d88748513228c0a8420198821bf432685d680a3133c35b401f80a221cc43c87f1036a007c267805110e60394027887505fa0c74298853910f21fc437189830d6e18ac3bc413b8dbe1b8425840e381c61112028c01f00a221dc027887510f21fc418286e311aa1c04267890e80a3007c06f885319862cf4533849c803f260c00f8647111204ec4198645009e21d402882dd0c4229f41cd88430fa1050e2e182f51596262434086a080a3007c323805082270c2466c401f803e04ec02788750eb621e40a186550b8a1c5c43b87f1096208043b888330c8a27ac14484e30d7233b4598823f097e044a144c01f02761d6c43c81430caa171438b8877106627ac3f8887d100e184459b89f11d5212fc0f2877919ee0f5a00fc01f0a6a223c09d883310f21fc43ad81431d522cc458584b10caa0fac1f883f90b9a171c25f88850f5221f44d3840d104a013c43a823f048606a4302401f803e1bec597401f90f2223c3ad81430962007c32a42018d6a0c1c1848ce309b1007e2e2813b1066191443c87f1003e21f44038201166e18444f88873097e10ba00fc04f10ea0c143f884af10da16b42978877003e1adc25d88848403171402788750fe221f4403861113e214bc106887708ba214a09dc2010eb604ea100c6270c5208041f5830d111e3aa4098808113f2136c442852b05110c3602787d710e904ee0a181310102018c32288790caa27ac09d84e310fa0d5c4298cf703be0f5a09dce090276223a028c04f10ea2224322805105bb267c439405180a21b5a09dc14310f212c409880810c8a0bd432a813b0b721a1a09dc04f10ea04c404082f517a2171416e862510fa201c0258357192230dc59b8ea910e6221410684b90da233dc09d42dd8b5a013c43a813101020bd43c387a90d421aa433a84990be617c412182dd07e20d5c61b842b003a087216ec04f10ea21f420684af08422c2a100c64711121914100887300a22e8a144c6d10ade0c8c52384b5095605a460a42018c8e2224322804f10ea2e944c641438a7231d2060c3fd0e1d013e060804f068d0306060834519ed013e060834510e6013c44783a51106049e17a8340809f013c0828343041a220c06080091066)) (q (ReplayFast.packedGroup 6 0xba6174801e85d70bac00f422b8456007a176c2ed003d0dae1b5801e86e30dc400f42938526260a265c6d1103d131e272840913a513163298a5f0275130e27f85a2897f3f5c19640bf817e22742ea40538d9225fa00ec0eb165614d459d801d00a503361cb80cc813720040cc809a8963238c251c79f003d127e1878e34893b0004456415982b2034c0ad449783ca122e681801e89032e0c42c861911950afe2a0856d040d0ace2dd8b230d06190c1598ca5050e2d3c15f87370b223aba1ffc055113d0db662b858c86430ffc77842f185e2007c1b6847d13f90bc60028837060a0bc44e5883485e311f41788715000a0da411082f514960c841e7447d90621d14609445b9d721c7c11f8c6688972e8441c42f186de2c42002c2f11072001441843b58d1e0cea178c2f106a720d417f8ba110a21bbc11087e91076211418f883101ca03b43c4833f803e0ddc4fe42f190620dd46168a7484e724cc1e7426384c60cfa134c4af090617b2110c09510a22e8441c8273044220d4618801f137e2bcc4254221958a0da41da40958fd21c5437782f1012a151c11088450cb211ac55f8353108e12bc2c8883f19a21aec5b5860f0926212a04ac6ef0e1e28c4333865904ae15b4225859f03861bbc2468c9b10960bc413488370da6025439a883f12560eb427e80b7011610ec7088f3b02c5112e333865904ae15b437786970e621b4c22542f184e60bc432c8a3085e309cc17886d314623e4c225c269106d0bc6377827305e21cc434a8a3085e309cc2b682570cce28c214ac4ab01c109ce2a5883084d319844258669003e377c63e88348443150422d409585e20884427809504e609a441c8021003e19a437786d30e6619d4208840b108e0a5457e42f18442213c04a827304d220e4010801f0cd224ac14ac2f110620ddc03782a9108a083461b4221812a1ec44224095812a213c4c286d304e6088423e86f50dee095c25586db012a213c38086ff0c9e007c14a852b0b4a1cdc34580d71061088604a884f04e6183c37186ff0c8a112c41a892b096a0eb438086ff0a56193c00f88610cea1cbc11581c50b4a02dc110447d8e66137c33a8473108d112e04a884f0fd220ec2e7409584e616b430786d30e2a0ccc3f4883b0dde09a441c8095108a0fc4249844b108e20d42b784df0f56175473c873106fe084c33a85f30d9a1d9204ac26910721bbc13986d30cd21964333801f04ae15b42a087310cea1a5c2d281b3012a11ce205841088972654518801f0a82151c044825708d6211a134c6ef04e61b4c1d28b8f04d2286c33a844b04ae15d429088470f6a102c208884a8897199c72d883084e709cc225445d807a045e33181168897112c42786e309c20d32225c41b0896105448d445b8a8e095a225c1a91e6a116c32c844a88b71bbc1a6444b8cce095a222c4830fed08e611c801e887b08ec2aa8ade886b0cdc186833885233b6c18282d7052110ce332801e88570e4c47082b501b90e36257838c884718847b7422f8c4608bc6df4341868214dc5bb4341872e0c1437189831af20d02210c10b1afe16da20fc543073d0bbe177836d0cd202cc1e7441d802a002c00983e48833018c42544059376007a1fdc5c107d10fd6423806312690fbe117801e87871a9c23b83bb896e239404780bb0767295c12d439f873e151c575439f9942152c431418d8aba3eca0c4c18d0312257a1c5c3c1078e0e2c3e743918fea14bc449438d924a005a1c3c8a50c2222621afc52b1ac50d76182839715210d665eb801e86ab25dc00f43038896095440842e3881634146ba42bb80c620d215cc2ef003d0a562b9872510c10a3e4958734848f19647ab41f985861cca056c0ad1d460ae20dfcaf516860e9c171419b915a234c67688dc81a30db400f40cf81be032e10681c6811316b404485ad0c22175420586111532392c20586110b5a17c415d82110042102c2d686111f7a17c42e884250b0619443a78359094502c62d68fbd1b72124a04ac0951f6e0f1a04ac0210b5a184420d8fbd078e0f04065893506fe0084146809508b61bbc26f409585ae033c49f85ad011217143a488b911d60254058889e8197012c065884506fe03440cd83811175066e27f86d10ade13c436184de81a3033c1c388c4819f377c1c6854e8197055c42240b1842e0fea054c6490ca217da044c61113cd0086308802105aa16b40544021837e0fbc1f883db0b5a18447de80210be217cc20e80890f1a028c2c7819b016214fc3e485f90c922db4108824701460f1c69282d70a4902c63278acf0f7a084412340898c2206fc2d680210be2107c20e85f301120fd41f783f107b63ef405882950f221e3c3c980cb0d6e07e439f8303019e03442eb819b03720704252419b8336163a068c5ad0c920a3c31b40cb8b5a0d5426385f70196034432486371a660a3e5b6828f1b26354c1ae42958c2216b47de81bf07b60fc41f78089004217c420e80b10be60fd414a86b706aa17dc32486370e4e2db41478d931b1a0d72058c769016217dc36f86e50a7e163c2c481b90f4234321aac5170a22162214ac1f91a12091a058c5190a261622010c6110b5a3ef4010844f016206e40e088bd0aae1b9c62c40b1837e0f043088295089e16b47de83550f1e02c445e871b0e320e342c5858d0a22107435b8c3303f2059a058c6110b5a) (q (ReplayFast.packedGroup 6 0x18c418805d10aa0c3c6dc88710da6014443780010b1a137478c808b00be01fc1068233044621ac6a4860b0b5a008407a81190132217c0a88261017d01fe017885900c620c442b805d10aa0c3c6dc887100a221bc73f8181138e0784458407d8ec600bc42c885500c6216c1068233044621ac6a48b6d1432031405483f901de314a02ec02f10b236e443888570da60144437818100c620c442d87ed1f12009c03e800101661d1c39f877300ba01fc04f8111125629da059c06503de0c0418f831d01be08341078213040a21ac3f184cf19590176017885900c620c442b87ed1f12017403e800109ba022c25d80650ede02cc0d981b9014604441558a9b0b0a2ca458380df07d6054408e812794ca0272059c7ed078e0f04158818d0a4901f642b802f10b2018c418800110be183c02e802f10b236e443888570da60144437818100c6216c3f684bb1f021c1c1718b7d0aba1acc2da8aa7063d017601788591b72215c031883100021374045817900b90186030809c80bb00bc42c80631062215c00084bb00a221bc43886d30302216c3f6885f1f0201f438382e316fa065c2da85b3154e04f2028c983144e00bc42c864500c620c442d87ed00a2193c43580e710aa210c310839b14fa1f8a028c85b094200bc42c87ed0df600dc42a85310a721914031883119b6014417d86b506160c1442b805d0166136406f8023143221ac11c832c816700641f583f910d608e42f289c719560fa202ec855106214c429c864510b61fb442687470c8e1db443580ef047217bc26c89c713421f8a028c02f10b2018c418885b030e1adc3a584bb06fe0e044338fdd10ad00de298853905fe0c7c07280ed091e0142017c02f016621bc551805c805f01741168855016621bc42d802f1986193c4358037024e01a442b8b3f045208ec3f14127806e08b442a80b310de00bc661864f10d60c4c4d94037845a2154059886f005e330c327886b0c8a017438a832705ea134a017c645045a2154093802f10d637b401b8331065608ec18987e2806f08b442a803702020c4c5844037806a00dc514402f824e1914059886f045a21543278583045a215411582b910aa0aa4017810106260ca2093c645016621bc1168855024e21ac32785dd05720a3407a87e3044e0a841428b4309150a36116858310a9049e6f689ed14f21f8a02ec0b310de21c43d8822d10aa02cc4378127124e0e940f388570dc6122c182805d051a21aa093c22d10aa0a940938856854b0bd409c82c11062291c2a9856f180a219a14bca9b10cd049e1d28126851b182c2d6864f0ba21adc2668702845b02cc43786e305fe10a467381e5094621bc42d87ed01cd050e17f8009085102ce116885501660bfc2e28429063a0834647862105ea050c14b422d929602ce43583b905ea01e441880b3054a0a3442a8c7f045a2b1c38983cf0de217a47b6428d85fe110c1068217051a0d52152c86b00f220c433384d51eda08b442a82ff042e110a116c0b305ea21ac1dc8c7f085a2b1459683cf041a14ac4998241076a217a059c86b077202cc2ac8af310aa31fc56287130cce3db2059c86b05ea02cc32284d50e122db45828af3041a217c42a89ff0c4a270c1e782cd04b502ce42b886b00f220c40598ac70cd102ce43580791062215c17a86f907722d2442a8c7f14960f3c3868bbf03421bcc37881eb073d01e617a80090ff6215457984d50ab203442b481bf07ae2efc16480b3054a08b403c4669969221520fac1f50f661cea2b2c4d518f61c3436285648a9f16742d2856b0a111316334854e86930d246c98a5f098a1d82334cbf3127d199630082530349197625589808cb70bd43108e610581195617584e2831f1e0c749813a821f043c0c745e98bd22f6231bc84f00c624f2254c83f00c6242a1d9c3b304e900e604684a914ca00e470846358fd21fe400487fc8157182c2d683bf0782371c0558db68c0b00543024633806e353a318c66d0a8e28c2316c541184118ae30585ec8c532ff42f2461785720f5a30ac8ad1172018c41b45bf8b7e27b42ee87dc8833106449c460d87f203a44f846058026002c268ca7b1079108e2d682e28833106446b42ef8de21342042c08510b1007e211801e845f08bc00f428d85de007a0e7c1cf003d0976146825c84cb0a3413241d1851a07422fcca3d003d01ce039801e85970b2c00f45f590c2007a2f8c62d003d0d961b2801e8bdb25cc00f40b38166007a2eecc5b003d175e30a801e8b9b209c00f45c99836007a268c4d1003d1246248801e8b8f230400f45c38f16007a2dfcc01003d16de5e2801e8b5327f400f45818b02007a2d3cc2f003d165e43f801e8b1b16a400f458b8c2e007a2c3c7ff003d160e766801e8af73a3400f457997fe007a2b4cb51003d1596587801e8abf283400f43cd879a007a16fc2df003d1566618801e8aab18d400f453f94da007a170c2e1003d149e1468b128a47294400f45219482007a28dca21003d146651f801e8a2f27a400f4513851a280a037c06f003d0a16142801e85370a6c00f4511851a19ca03ac075003d0dde1bb801e80f70a3403d4287851a0a1a151c2a3003d0a96152801e80ef01dc00f44f38ce2007a150c2a1003d0aa6154801e89c3196c00f44db8cd6007a26ac669003d133e337801e845b08b400f4227844e007a11bc237003d) (ReplayFast.packedGroup 6 0x78c49780d70dde12340708095025202344ce8a31192e05ac27e84c900960594156416b811e022c01c850882d3036c377848d012a063403182210a0613fc0f181850b4a070c2a38187002a002c009860f07d2267436984231e5214f431f40db831a025437c80db029f15041cf40db8dde12340b480630442140c0c2892b06fe025438a8c9b0b4a06cc473892f01b6053c3958b550d4a0aac16680af09aa12ec136820d186e22fc41083050e0e043c1de82d71e521544286846482d31bbc04a81290b4a239c35e8b551f263084156816b005d04a62a085471841038604a86ef193618c431640958dde1a0c32c80e10e1a28c404a85990d4a04a40b4818c813f12a446540958d06038439b8095013e249a0a9c3f10111025637780e1091a1a0c32c87370e6206340578e890da6036c00b84af012a06142058499075e06ac518852b0c1e2c2c06f8d4702a5025634186ef01c21cc40c680af0da6123404a861500c63244465418d807e2342070c6590d0603820b4c6ef0cb21a940c980af0e621c3435d86bf0252190c518829b050e14ac2a58203097e2d32057c6ef099602bc4868197031902be25780af095e1bbc265818702d20c8c10388d30a060fd20b4c4af0dde132c2b9856d1dea199c0b486a50a061eec0cdc3f511a5065e2b685730dde132c0cb8ef50cce0a520cbc65901c328c432c85730b2203820c6c6ef099612340c6818f8a9600ba0c6c6ef193607a451841878a82151c77a41698cce151c352848916aa07e43b341618fd220ec073884e82bf224c46387fd01ce23420abcb8311b505160ad815109da35c2015c6c900562e9a0a1c891072222a209ec3810521048621b843f064237ca08ec7bb027103ee07d802e81df1a1401b40bf8b8a00dc18480bf01de232c08e85ad09061aac2d580370092234c0cd855b0b4209546728378823b00dc6ef811c8093140403286250fca176c2098049157a23ca08ec5c50612127425d8ca8817f00bc2e28309017e04c42a5861911960fc430887fd118e085c3d58c3713e2175407685ab0b621cfc3a98ddf1e1222b42048a4c81df0fc430885c506121ff446382170f5630dc18389f10baa192432880ed11b21aac2d882bd0a1e269c38e8ea30cf902fe2e283091456236a059c36b005d00de05980ef01520cf445580bf12ba00dc17e8903105a24fc08e84b111b9047619e88ab006e240c416838282231404024c5db009103be07780bf12b903be19e88ab120620b40774037867a22ac481882d006e02fc4ae80ef923a24fa069c959082a13740008302806f00dc05fc485005d018628180651ba2018201bc037016713144284037806e0cf4590403781be00dc3f580a983b200ba01bc95d118a02a44ab86e3067a22ac0ab84dd105a10544ac8701006e24fa054c33d1156240c416802f0b9e07643f589168147077c017409f83ce253a048c2ff055d021e4d286e30dfe24640c74083934a289c28a8eb1042a083c29d815f130d01fe665838f069101b6260853b08d23bf2017c02f10c901ae15c822e8093120c03281f70d2225d2017c06b10b2018c418802f009221bc3f6806d10e205f446a885680d700bc2dc804910de0bd403f887103521a1c23b86a70c8a01ac371892717f212d203fc04910de382403f401d803a06cc2aa407f809221bc17a802f00fb16e403e86dd0cea180438f837f058101f671286a080d7301c44586f710c5014625585f480930124028885518fe36e44388063106206041b4802f00d6215c1c08305066e08fc6038693075e00bc60382c3142221ac2dc834d08da09bc3228065041a3e8442f406b8092014442a8c7f1b7221c403188310df206ec017830f1252023c4b58255000239fc09081190fc6051411181d080a30124017831b00d621ac0288b4d0b150146035886b07fa0bfc18d8049005e216c3f680d10286215c03f831d08520c7c7c48a8f10e2083c06f85eb100a181c01e89a700a2233c082831917aa05a2035c04900d62bcc068406b8b8a0bfc18d802f10b61fb442c8b4d00c60c244188871043e26947c4820d042610bc00187770f2201e442b825500d6021a03cc2ff07020cdc124808308560ad40b086ed06b501ae03582e904d9017637588ec80a300bc40287ed06720dfc1ca8735013e154c10d8296809300bc0288859009221c403e805d10ae01fc42a8eb9047e024443580790b720bd4719827514960f3c05b8067034207ac134407f872e00bc42d87ed1d720d7468e8a8f1f1209ec6388f0c80bb014442c805d0286215203ec55905de0ae426a82cb1eda1c3202ec05110b20e64017830f14ea346c069896a809300bc377804880a300bc0c08db910e201262468f930e1a3aec28e8ad2805f0124017885907020172024c02f10b2017442d87ed07820efc0248dab005e2164031883105a601440e0805d1a4a1fb411f824501461efc03e826f11f2188442f8fb710d5014603f8645005e21646dc887100a221bc03188310cb2199c6478863160a15042b6885f0a06081a03fc05110de01fc42a802f10b236e4438818100c620c438585410a8e218c159846b0d0621ac433808b179a02c40bc885e80ff00bc42c805d10b61fb41c1405d805e21646dc887100ba215403f805110de215c017885900c620c418781811cfe127c78c892500be2e7c458822303c101fe42b802f10b2))))) (q (q (q (ReplayFast.packedGroup 6 0xaf62a6802e82db05b401742b78e2a0eda15ac7150af9013638a804c85671c541d842b18e2a15fa01bc731006d0ab639a803685571ccc01b42a58e6e00da14dc573006d0a5e1d48036852b0e9c01b4293875600da148c3ad006d0a3e2ba8036851b17fc01b4285874a00da141c72d006d09fe394803684fb1a2c01b427b8d0600da0d4c1a9006d09b6397803684cf17ac01b42618dee00da12cc6f5006d092e368803684931b4c01b4191889a064211dccb90579029662580a480730bdc01c423985260a0a0fac3e103e9062e004865a8313062c0c4422f81261172116c503071908a625e837c844f18841cd403d812610f2018c6210061003e01e800e8437188441742078b7211b2102c2eb0b85080e0048e6083f3187c52e41f781a2124200fc433003d07c611a8cac83d7034412c41e99b7200fa097c09511b5036609780d91875078615b8c16830315b401b417f80c600fa0bec03f00c60d4a055c30f1a320d2c1a8407985fe05fa021ca8f1f1238ac18e40418082010c5a287f880bb0cfc017404583c2017401f8db9006e26dc06f80271f120e144d282ff005e018c022884f105223fc3c482eb00f2255439d862103de07c458b88c31b0e1f8443d407991fe20a41068063042610bc00187770f361e440be88c3070202ac03c417d91fe20a4427833300022a9c0be85f9097625b42744045804e3e2417f802f00c6060419f89cb03d21ed42958cb90f12010402241e9904223dc3c4405d83c200fc454818100ba00bc74885a880bb00fc1c2826703c222a403188350fea22540f4852b0a5a14cc3da88a50076224476d83050702050445b833900ba1dc476041e980c620d401d87f5112a224476d830507020b5421a41e18f6200fa022c0450fd232dc5be800083bf119c15141d985d616e40e741d18dc60bfc62f41cd8ade00da094c2f5025106fe0df8036838f1b1459c40c181d6030401741c386ce00ba0e0cec7063d06ee1a2869e83731b14197419d8c020b3420b419792660f2425a86a8832b251c67688c2832715140174187883e00ba0c2c095122905ae35e86c70dd2116a06ac63711b502fe2b584c2815f15ac4804095805e02bc2a086f314c202bc2a089bf012a00dc06a80db02ca224c05f88d082d32fcc4684165861200fa0aec84101af035c01740d5815e1bcc06a802e82a709f413f884c829f073401740af815e063c4df40af815e06340578095006e054c0ca830901b6053c4498667012a00dc4838c7f0e25054e04a80370cb21bc406d818d0612053c4498c7f0e19053e04a80bf817e00bc2a585a6821b249427f8b34817f02fc10b8acd0441036e46b8309127102be057810d170a053c3338c2913720054005801307f60f9426a86110f8a29340bc8e9b0442054c06d880282a7085c2bb414f821a2e1417a80af0c120404354847909563ca43088edc821b0bd405786090c1e182c29e81010d52244425581071db902be057810d005d04a60f283d6821b152c1b78ea6820f196422c865e82030bd427140dd8b5e19242e940b79cb600ba057c0af016e02f61b7802e816f1be41cf8712815f199c26a8c29001602bc05b80bd1d36036c6ef824681b716e417a8a4b04d20b6c0f3806708d902f6333800b002a004c1f283e9149902de333800b002602bc61484d50c8a2aac106821718460bd40e38a4b03be0402057c1e50cce02bc61183691d3902be33389b9002a002c00983e307ca30a426a8645042e3e845558edd095e120c2818436812b1bbc04a80af016e191426a80bd158a03742b68c29048e036c6f140dd817a02bc19186cf02c9036e33386ef18521844305824b1db902f604a8541017902de04a86f9029e28c2057c095016e02bc05ec6f9073d02be0578a30816f02bc2a08a30815f02dc04a86ef0cce02f40948c210ada081c2cf85a3030623444658499015e059205ec0bd01b613543338645016e025406e8217020e043400a800b00263b7458287ee821b1bbc2b683ff00c62c140c28220820f025415f80e1802a002c009860507ca05e206ec0bd0c8a2db406dc6670cc202dc04a86ef1e5215b42a082070b3e168c0c181651272244424c80af81b602bc47340bd8cce0254377848d0ada0054005801307d20f9408340b7812a1bbc05b856f0ada13e464d80bd0cce135464b80150016004c77a860507d20f942818edd1372054c08340bd816e13e451840b78dde02dc24c84ab096a12bc2cc80db017a06140b2818d015e038439840af86fe1bbc64d848d012a1af43958a31015e191426a8b05117e208447b88d7060a183c20581530a1a0ab40ae8339066e0374212810d048609fc1f983ed1099054e0a98f2882cb1cdc070c6971461036e369828e817b1bbc05b85990b2602f433a84cb108102f637780b70b32326c24684af009612ac04a80bd11ae308446585ad014e118c46940bd8dde123405b84af0096166425580950c0a118c05b85990b26210205bc0950dde036c26f87350e6e1af434580e1016e027405e859b124a06745aa85290c0902f604a86f9017902de04a86f9016e02f62d281c3073d02de37780db0e6a1cdc34586d3091a166c05e80b714621a541d940e18d1619d435e86ef091a022c04a80e10252235c46985a516aa28c42d6860b1842191434a82ad033a029c04e88cb016e35b206dc09501b6023c0b481290b4a) (ReplayFast.packedGroup 6 0x25546ef81c3115106ae0f282f507aa04a40aac1ab02ee0552063c09500160b0c0a48e8f018e059446d40c7818e025423f82c3029209dc65041498f5e002a063c00b0c8a14ac5ed86450a560254063836e817305fc5d0400b8586002a009c4bb1d6d002e005863908fe02545c18ca0801711fc00582b30d86098412c812a80170b0c01284af0016004c35380b905f21eec14a829b054902e631e835d004a1914295808b02f202540a440138c4a0092005c0950172009423f85110c4a0054009800b07c6107425786a7086e0ae4281831881730094257847f0cae187c67a841d002a004c35383e3086e10ec27c850301720a9414a83188257004c20e81cd049613c427d84ff054a06ac18c828502550096012897d018f0b0c747402588fe031c012863905863ca2012c47f018e0b5c49c8911012a14ac322836f11ee2084322852b0566250c58584bb160e00941f6835d1aea102c2a984e914b60a94103837f117e0cd419b8243134e04ec37e40c788fe031c3048df1035204941ae40c7812a11fc1be84e10c4e0d7c1b8837705662434295890b160e2c2c322836f15ba0fdc01282b3121a12ec40488df0b9608441bc855309ce031c42686e10e050de6103837886fb02541af847f06e20ddc159890d121614ac25d864506de3b7428e80ef040e16b41bccc9511650dde1af847f0c720b0c76e437184c2096476e435f812a14ac322836f0c8a0d7c1f883ff06e2174c10b82c30be10dc6322852b1aad0d7e322835e86df24544aa893d0c220fc467e42b3839a092c01b42778c720d9a0b6c2f506d5048e31c847f02461a64161836b0631048e23f8639012a048c28886990c721a5404a836f04ed048e091816d198610e20b6c16d08660acc04a864500aa059413e81a90f5a25542bd851d045a2c1448a416d8c8a14ac04a816c85670254322852b029305240b6cbd311b505263828636824710cc34c86390d2a11fc322852b012a05240b6823f059e0ddc02a86150832048c31b8063035b1fa429741238cea236c5ed81230351052634c86390d2a11fc04a8149059e05b20a4c6990c721a5423f8095029205b61b7826e829308fc4928497086618e434a847f012a0dbc28c859700be027407d8331029213e40d6815482931a5c33a8017029205b41bf82b3035237c42f985ad12ce22fa13bc27711f2271c02c837086ef0b6c245437585a201341d9805f05290dc66268ac086df08cc288822a86d7028c0e183d6852b0a5c14a809c86cf189425789d486c7140c03287eb0c66121a1aec5b904ce00dc1558591035e2482090c12501de099c090434d8d4e09dc25a80668633181461042d784c209647944207849200da0d8c39903ca0a1449983a3096a005c28e82b10d1a05dc7d7416d82da06c20d1c93307420f2425a804d0d4d068612482850559067e2578483088105164aa88f700d1049613386c104c20964090c41d03d900d601a80b50352099c5918037024214743874121816a06a41338b2305560a5c3dd8295013a04845c2800b083a004c1fd82d6806b16e401a41218cce12b43524035816a099c59181a905560f2c1b480d1052e1eec14a809d069611e4142837f006e1a8423b86a70c8a196405d8319051e105420b823f0a2609dc003820d006a051409088e107fe226445283871bdd04864598891117222fc1ab8836816b02f40d186f30e1a048405a82f507ae0f3c0d08483024e1a9c21882070249049e30085fb16d20272092c4b30d3a287c04e4121824202d46498253024a00e404e412585ea287a090c1a30de61c3c28e851f0e1a115c05a8c930906025420b86010d321a5c090833b0d72141c405819f000e0494203812683470d740d180b510560d34009435d816a20ac1a68014834702d40d1882b00160d3625386670699068e05a83e708c20fec1f283e308aa0d742ed84450c02293453282f5022202740cf84fb035e068c1e9435d812a3bd46768a4d18790d6e17a80ce837302f40c98712816b02f405a86f303261c3a067c1d707ad02d65c28479016a01541ad8f291dba0fc430881b90c8a378406785d883730da44cb835304822b9410680df03710d6e1b48667161a0d362dc8aee816b02d41ad8edc816b0d3405a88c9137202da05ac479016a14f405b8f28816b02541ad80150026002c3d180bd0b720bd43f9820d042e135429082a9016a12da1adc667016d0d4e29580bd0e250d366118247016d0af615e87128697120c60f43458dd20d8c6318720867f31ec1ab8892867b06a461343278aa6041440543238d5216940a782e08617120c3e3430195e60b2a15ac4f7035a0ad20adc2bd061503e6192831d01da0c04426405b80b603e40ad4321977220e203bc07705510c6e07f80f7102d0c2e0c98c2086131024209896511a50c1e2a981cd1aea234a181c0f901e6205a177c0fb059a33220c1c5a303060ba60a7809c83bb077416185a485c727cc6cd42d78b7207b20bdc67508e606a2017c17b005d0b361b8802e85970ddc01741dd83ba00ba164c549005d0b0e2a1802e8393072401741cb839600ba037c06f005d05d60ba802e82e305c4017407580ea00ba07cc0f9005d03fe07f802e82e705cc017417782ee00ba0b7c16f005d076e0ed802e83ab075401741d783ae00ba15fc375005d03ce079802e81ef03dc017407180e200ba03bc077005d)) (q (ReplayFast.packedGroup 6 0x1fa441d8835036a14c429c8f89004e379c07c8213109903be0c6806304421fa42978836816306340778001027602c2030c92500c2000209dc2ef00763d9400b84150276182c4b7833c8277000409d864504d6124c08140ef81de251c058c0b100170bac28184af0016138a058c9150c2202c200bc0a90a06005a058c17b0162171c0e0857a81df02a419a860b0c2209ac0a484e109b608b41b880ef1db90cd617783350fea14bc448433580823e246f38cf902761914326865504d60d0424988b311be0cd21a0c8bb11de0cd63bc89a282773e247818bef0e0a1bfc2178539027504ae04a812a86170a445f34251849209420a7c14f05362102095c03f02560be652a88da85db12bc0d4809705c5049e25781790116025c09382e285d30954613412b825604ba128c25106690b7e086832d04fa1b14159427384aa0cf2135c1a90b8d04ae01f812b02af02140c6412b93d6063437c889302ae04ac41c83571196189425786550d4e138426d827d184206040ee82e90b4904ae46387fd090218441f887ab0e4636ec13583f10e46071c29c8bac810b0b340428cc880a3039427f81cd04960acc361826109ea15ec095811f00a1002e005857b0302167a0cfc2670352120c0cf87b9061611ec28841f584fa07d2072c25904f60aca04bc09701c908b6281881c84430884427421d81fe13420fac2930549074e15f870e81c30fc44a24017895e005c2ce829b03020b2406380e104f617d20e3c3f10c223ab42ec85d119aa008c2d888d90c361e1410e41c184c203ba09bc483069611dc1be412d850a002412481d305b60944504834f038e0c5c0d081cd025903b614d85a481cb0a6c116403f807e24e206dc0a3050a2dca055c10b164e102c62a8d408107260c329864b010500fe05588a501b6255401f88f71042039a01fc0ab01ca011401f40e581ca235c05980ab114a23dc41082ff063a0c7c5b7827281cb235c07281db039602cc14a82df079d039646b80b3079a235c0598136807f02ac45281c101b6255401f82ff0dc60bb445f80ab114a05fc42580db12aa208400084bb0d6e0c7c38080ed01ca14c429c81f506390bb606d895506660d720e0c8d7014624e446b80db12aa02ac25188a4837f02cc0518137852e0b7c1eb40db81b6235c0558045012901de279807681b702f406d88bf1352076c0e58933026d036e0df80db012a02ac45288f7104203320dfc0ab114a0bf405e82b9019e070206dc939015622940618bf31095004e085801316023012061c0bd037d02ae06188d70156036c4aa42b1856216720f0c1c3037d051613685a481eb07841a240ab8156030c0e188d6815702ac07a88f70682051406188d7117e24cc0ed89a8828b030c6b488d68157051407a80c311ae02ac45f8d6911ee0dfc3718305130635e419c86530eb9051606188d7028a0be414a82ed03b60f5a17cc0c311ae0f3c1e881cb05bd02ae14282490155051606188d7028a09ce45f825f8abe072c0ed82df04e505160a280f48447076c04e414591ee0e5c3eb8ab104560cc406f89390e863aa4237891281eb030c46b80f50c2e030c05188d681eb030c46b837301ea22fc37c80c311ae03f414a8145127103f60f38d3881eb030c46b83730186270446b40db86d2036c18983111c3a38643ee40db8186235c1b489ef065203dc11140c3877210641dc838701fa0be406d80f5018622fa111c23104461f72061c32d1cfe088c3ee81190132030c12f8147828e2e7a17cc955057e0caa07ac0f5104204f206dc0fd07720e1c07a882106560afc4aa80db04920be219ac293069d03f61dc838706220c4c3ee823106620afc4aa80f5061e0cd207ac2cd0772106468a835d0772255463d838d083203f407a85c90fb90e361c6817f10950e364aa8c7b0b7d0e1e07d84188707226404a88a90c1e102c6a084111ca2042c452837f03162242132c2a503020a6c3dd82650d4e11dc2578c23113209641c1426584ca189444c4265854a0a6c3dd8181012a0e0c12c8c2309561a9413284da87070a940e688a105361eec2a982ab0706099c2058139070b224441a810b09d508061c388a90fea22541c288990c1e102c5688e510e4219d433b867b0ac60e3445285ad04022a641f8889e871b04c43fa8621071a224c3db858105d610cc351438d9c4a276a1c3ca69012908062b185610e9a165432689b104010e1626e808b14d205e2056ca7f01590e0e142824905550df613381a9052a049413b42d389fe0a6c7734147828e0754491402180422cfc461402196323b6c11f82d304de23e43108915004225521bcc31318310dde14d87ba86df0734156435f84f6190a1aec8210a5e22fa19ac82105f304f445f42d7881a1042168c06303190a7e0f682b3082909de0d482aa83630a141ea41ab81e621ea0aac2231cd104760f280c705ea04a400483d5023a003431084b50b32276c14a82d102aa0ada08ec09512aa031c08089150a56047427f893d053e251a08ec11d035606c208ec1ab012a255400488c303ca0bd41ea80c7020204742c884b5013a0a5416886a1060a1ba42dc85ad00961adc25c84f11d12061a08ec11d0f76079406380170d4a073416882b6836307943dd83d5012a0ac413b81b111850ac606380170d4a1474158826c84ef1eec06381e507aa12d404e82d10d4202541eb862103d6) (ReplayFast.packedGroup 6 0x16e4071820d02d60cbc364808082d7002c67688d30bb60c6c2e0808081c7053c005803f19da234c3fe816b1196184412083f1010e183457b852d01c505ae1848163872e273c543816b064d053e005803f02121ff446385ad0c16021c0a7821104320e5c5588148829f00fc005860b010e16b43fe88c701ba183400bc6e9072e336c75c8ab1002d05263748305072e336c54381530689051e056814703860524427847d158a3aec4cb819315fd0526056814703860d6a0a3c00b02ca02b446d88e9089505064a38c05118502b601f80ad0227193c551800a815b05040058165112622a405e803f012a00d4305889f010e1fd40a3820d042208640898899015a22444d481cb02c5044e10c821107e22c14322864906a608ea043c5330ca2021a056c00b1152025444f88950fea044c22786e70aae14b40564113801622a404a8ced007e05944498035113e16b444a87f50292044c39f884d0f4e19dc16b4149817a1b6c07e414785ea002c01f80350c1602545b68c3701ba1914328889906a6189435486a1093219d42c48d170821050617f89cb007d04f646180bd04f104ee1258261051e0ab2061c58301ee03fc2e487ee818309f4350400b8182030c005413783ae22a40598009079a230c1bf829511c2017c11f82890a7e15e40d540cf81660ae406740c381660ae4061412b8396088a086c1a9021a2452093c1a9021b0bd409b40c18182002c0e1810d05e61eec14a81cb07a104360e180c3879e0f5c0ed8294818300fc0608af302190306005803f0186030405e8b2301fb30943868193048d03061dc821701fa030419240fd817a0ee40028ddf04f1030e00581e1001600fc06180fd021b295445440fd8012377c52a88c28187030c00540f985ea189400e83d480a70c441f14021848607fa00eca830765002e010800b003a00e4449401d80160d0c00e400b801600840298085857e2c8c0e98ebb0e1a064c32c83188017008400588e9031a00fc00e800b1126085c6ef88ad093a137404288cb082a30dc1394085849200840058b23003a0194042830301f2022c07e82ab04fa0384162825c81fb0074148829304b903e604c8291114d021612683151c862dd2005c021164600740058053057e03ec53a8e9706560cc44f68e1b05f608c422f87a307b2115423083811192074c58c83391db614ac16a830c80a701140054021803a002c01f80f90042043431b4021810a00fc005801d01f203f407d818d024e230c1248001061e1374029891500ca18942298021011608c4701814713f5049e093891500ca189476d862f1631049e47f882907e208a409386510c920502093c3f10452184467e8cd50a660502086c18d0a6a29aa07ecaf3007503e600e82f9007d012602488ca807700ec0a140ef87e208a467e8533038d007600e8b2300b903860ea81c90139036663d849a810f0fdc67e401d803a0b44042884f003a002c1778044810b002c3d8818c803b002c01f88db010e002c0c689eb003a021444940b19d2e3814197408790720bbc043889280930124469408791b6231c3fe80868143224c46d88c70ffa247204dc1a901320b9c01b409984ce09da044c0f7043901460d48444807331fc59181d318d21c32005c0950015009e0d083770361002e00580db001601444618089004e213c04c8947039a00e204cc10b013200e6152803916e502662a98a9b1279022601f800b00a20a5407e82970f76230c1b581eb1bbe22a2031c24b06dd0146028800b05ea028c1ea405180a2002c14a81e7007e018c25a85a50a5629aa038c4ff021a05dc0c14063837e002a028c00b052a03f414b87bb04fe09b414181cd03ce0a1425a83670d4a0ac405987bb0a121ce403881730a222f5431d80d8807309f416d402783ca2dca005c0950015005e121884c801704ac0c68063007e002c00b8221004e12a401c81cd09fa018c110864f095e1eb42cf40398256005c01f818d0016018c1108161004e12a4327883507ea01441878251095e02240458705007214ac0a7809c8113092412a81a91c860b8a028c0630442009c32787e9107620dc3be83891136379c67c838b08a21ea404d81890f2e35343e787c3081e02844bc8299042208e200bc00b031a00fc00b806109ba000412584ff039a2eac0288e0301f60b7a030ca55007d005e01f812b002e251c058824901c20c3c128805300c22452029c41b07e2105404482550132014c52640e1928e00ec10b80e1122a01940bc80970116229a070c41b186e05ec20a82e88163014407d80b1122a140c03287eb1b9e2494257827d05c502c64a3841b0c220fc420a808904ce05ec2dc81ed0b561b246ae40519186377c0a14017825600fc0288027002e00ec1878251124a02c41b1822c816310540818272802f00fc0958051004e193c768801704aa140c032819e80a3049c01388b3101204f2013c61101c1005e40488df01cd002e095818d00c600fc05881cd00160884077802704560c3c185825116ae027425484b51dca14ac06b85a4801700fc09580b1002e13fc0e6800b00a203e413e81a9013a012c1694017816206340e684ff0152005c2d1852b1dc903e60f1894e802f137400080171166202429740b1831a018c05882210fd20fd4077824905d6009c115830f0c5617b424984a902c618942578e430d4e19d40e2402780c6))) (q (q (ReplayFast.packedGroup 6 0xf8c0d94195806a047a09ac1e911b5047e08f81eb026a065429a8bdb0c8a06e20f5c1eb043e230a0f5c985023e06e604881b8823f047c11441e787d6034208fc227023e07ac32284db09c2079c5fd88c8823f047c322822b044e0872115c0b5023d087609a8bfb0329047e10e811f045304d47048194844f089c0bd80cd905223fc06688c282f738244758815019a22e208fc4c9023e115c04985b902f5047e049850109061fdc20981b70c060b3c08f8f0f1f760272113c891043f176c04985b90101087610e8645043e2a8c112c93d04472fcc427421f913e2fec454421d83d63ed410d82ff139a06e210dc89f115201a4448412382461dfc15441a584a606920f3c4db09c232820ddc267012606a42dc81e7024a06ec01b81ed02ca0a3c20a407f9af201fa069c5a101a5002e6bd800a843311e40054217989a002a083c107001507e60fc800a805700ac00542138892002a006c00d001508465c5800a841326cc00542058cca002a0ffc629001507de32e800a8317062c00541f187de002a035c06b0015007e00f800a83d7175c00541e7845e002a0f1c5cd0015034e069800a807b00f400540318062002a02bc057001507861fe800a822f045c00541db9296002a0ecc2270015075630e800a801f003c00541d38436002a00ac0150e75072e421800a8393111c0054115822a002a0e3c9990015071636a800a83831f8400541bf93ca002a0d2c1a5001506e636b800a8127024c00541b78c26002a0dac7c1001506ce4a9800a836333d400541ab83e2002a0d0cbe10015067e521800a832708140054189892a002a0c1c581001505ee5b5800a82eb3ddc005417394fa002a0b7ca63001505b6560800a82d73b5c00541659d1e002a0b1ca230015055e729800a82a70a9c005414f9416002a0a4c7950015051e698800a827b26fc005412386b2002a089cb0900150446291800a8213195c00540fd8bc6002a07ac225001503be11a800a81c7100400540dd8cc6002a06cc5e1001503462f3800a819716f400540c38b76002a05bc405001502d6219800a8163188400540ad8cc2002a048c2330015021e311800a80ef002c2d0826301a501d613082591845013e1e2800a808f161c00540158b8a002e027818d009e23ac00a86f9008e002a00ac075002901be16c8b94802b0054059804f00de030c44f406f809e24f440a806f117101d600a80b304bd013e027800a807f08dc07f832e8017002c043807502ca01dc44987fd118e024401f408780ee002c0b2812e80ef028c00a80b30c2d01d6005816502da00540ab406f801600fc17e82ae809f011c704800a809319d4728404780160054023893d031a034426a855903ee02d429580cf0092012c2858ceb009e24d46768741117206cc1aa404f97360ad42784049831a00542ac852b09aa0344005816505ba0d9433a84990b1e1f5c0d989a91171011e0058165008e00544f58075083601240278077105222a406e8cc30b0608ac322867901fe0aa4150820900de019c28b4077802a034426a8565057a323407e4049802a012203ac0150092013c03a89151152189466185830456146c0148379065101d60058015007e034426a8559016a14ac2b285ad0c161fd441a889905ba0d9433a8499082217cc69e858f081a06cc0de81b70f5226a425282451121013e00a89eb11b6224c63d84d504560aa403b8075193202c40ba87108093033c46d80d91125011e0058165002a01240238087015a0054005803f11b6112c19f84d501d6013a043c03f07e20054098863501ba191404380090279021e46d849d0596375c583404780920054005816513d6011c04380ad8166097c09e4087802a27ac00588db1196112c26a80eb05ba0c941658086808f005400580470012230c45980b50ad20194312801c808f002c01f801511b6232c456849d09aa0194312855b05ba011c13a86750c1608fc4ad871c8093002c0b2803f0666010402480dd0c8a02b40658357016d037601f8611002a3c0c07740cb802a033c056c03f0666002c02087f305fa005446d88c706021c4c2958b6f15c90126005801502ca27ac02482fd015a2d1c05bc00b007e0bc442740ad8016005401f88db1196112c18084d5159a0b74043c71302b6083432082a08093002c6768165002a021c024803503b2251c0888914810f0bf401f800b043e0ccc02080150b5a1ba475c87d7072e320466d8a8718a2090c07a40618076224a00ac03f02260054056800b02ca05b4097402185ea12bc134836702020cec1ea81230c0216940d782b6802f104c0b1401580c202b402a801701c60054056800b016a070c70c83790655005e00580e3002a02d40568d0f0cf1005605680e30386008476f8021002a00fc305800b0b5a051c7de8087015a038c0e181650c1a037400b8a750279005e47f80168043005407180ad0cf2070c5004015815a038c0a3800b02ca005469b813d019600fc305800b0b5a3ef4043860d01ba28641ed8016802b02b401f860b001616b40a38fbd010e038c0b280df18de314c00a820d04220864216813d0212052200ac0df18a631bc07f80f70c1616b40e18b6d0c1a0374322870d03721c4c05b83530de205bc75a84d7002a26a442686b502a6008442e40e3815a002c0b288db057e051c0718c4904f1038e0c6800b19da234c15f814f0bb6) (ReplayFast.packedGroup 6 0x12605882f502720dfc551864500921a82026c005012a22a417a86dd02720dfc100403580aa00740028015012a004c05882f500ae00d44548221030a230c085860f08160bf411e8b26806b025436e803500822a8c5bb8d930c8a194c35086750e3a158402688af01ce14ea026caa30ca6364c5bb82fd1ebe238c29d4035800a004c44c88351122102c27283850e360e0a00ec015012a015401a805b01620bd4004804d000a079417a83d50162002400e805f03ee13fc04a811d017e168c0b28ca10ae217f2026cfb50099016e477894701620bd402640578026062c02d8438806b015400a80570069016e00281a30212065a02bc2f5016202541ef8225009b1b743808aa31b2611c432286a10cea1c7438f850f0332177a01ac01501620154051889f012a22a40098035112226a40c58aa30c8a065a01ac095115222540344015806a00540048015009a001400980b105ea015c1e1827d1685015e002801301620bd41ea83c304f60dd200ac015009a00b6142801301620bd41ea820302550056016805705fe016c00a8b47109d016e02b802d127a010417f831d063e08546bc81d1069203247584057805a01344548891000a004c44c860f106a1fd444a8983060a328c6bc8d930c8a194c2fb800d0f961f6424c80ab06da06f439e8393048a0cda026c03500ae013402d80091f2e3824066405b819e015e0268057005a0054111402d802602c417a81f103060444137802d00ce01cc20140579f2e013601a80570026002417a893d102a23ac44f884500fe02cc026405780ae001400980b1015a04f417a86a908ea0eea02bc93d113e05ec02ac01301660ae4026c1f10162016a01ac1e1017a02b438640138026021c05e814e804f04b4013402f859e0132010c5ab0c8a0362009c013027e0084009802f109e028c2578101127a031c0b285a5030215ac2a98055028100be0098035005e01ac17f805680d7028c08084af0c8a031c08480dd0b4a23245518180806b004c051803501b601560028087020210e417a810903460f5201ac013005e22540518101095e031c08480dd0b4a308c10d8180805f021c01740138026002401a8012807f08fc75c4035800a075c03280f88027008400940238f76030404e4021838605d40e18087012200d408986c901f9005e01086c9019600fc1f4401597721fa409b401380261ec4140884e8027015449e8845102a23ac44f807f0166004c4d28983041a191404382b90356058c0da82a11cd609bc3f782c7172d004e002893d108a227c40a88eb00fe22e417e89a50dc626dc5138ca31af2332c0118537002a123c12181f3192a2d140378360801f0c4c07b832a800b004c002806b00ed0016009806b002e003c0be88930026003c0b48004801f004c035800f002601de18785a104aa034c0d081b71885003e009806b001d01c60fe8b7c80d7084c0328114801f01ac0078017031a00f406a8045064101ae05c8017031a224c5f9844a802f01dc009c013012a005a028c1e1031e02f4387404f81120c6a010c31301ee16da00bc013001e005c009804f026a024404985b901fa008417a816d005a067a027c04f002d00d60e18034801f024c0d485b900a212bc0c4800f0241016e05a8122805f12bc15c80b50d51005e00985b9002e00bc028c051012606a408b8124808f22b446387fd008d0146133809303520a7a01ec2bb112500be017803c808f0bf4471402f802e004c023805b00d6028c2dc812905ea04741ea81f70382014420a819d056e02340d781a700f6168c01780f3029a295c43d406b8b72024c15c81f1039e05b202dc2f500f901462ed8205056e06bc03840478b72004c02d8047127a04cc110404785fe011c02b805080b7024c4488835072e131c04085db1141005e009801700b601ac17682ff0c2a03540c68b47035a20e2035c89311221fd446a88a880b7005c0934057968e20ec3f488e280a323ac40a8082802f005c01ec14303d222b446387fd11b60e5c0af8078802f004c028801705fe00f445c8b47106d005e00b889080a3028c2dc850300ca056402d897501ea28ba01ec2fd0b7212bc0808645018e203c27e8aa3128e08841cb8b26802f22a444a83b90b72005c10d806a802f1b743fa8895113e106c41a803d002e228201ec4bb021630142638b7d0ac60e7420780a50f4e03a40fd84208027004c0a9805080270144009811f04ce16e404881a5013216e4049809101fa06e40e381cb049e0f8c01e805700b20704282809301f603840a8869909de07b204cc18d0126043406a4051823e026410c81e104ce024c09e8051013502660098045115a224c17e87fd118e063404988db11c616e40f8810c8027004c0a38098821b03f406c83eb0c8a14d45bf8bf88133004c08f81b90c8a260c086841b037500d6089814914020c4c0ab83e2802700d408f81a5002622e43fc88c3112204dc0d94013823e065404c85b904ce024c7b2801303d604dc086841b082a06a40f641378a6a32e40734013834a06fc0d98947026e213c0758012834b099c14681a4837f22a44508535160e0fac0f1409983d60bf42dc81a905ea11dc09281bf16be02620f5c7b1115106ce09584a2832b24f408f85b903520bd44c5411f823e06540a9c09302a506560ca8045115a33b410f88d2828f0da42dc81471f220524048831302ae)) (q (ReplayFast.packedGroup 6 0xc5c00b81e9001609244db80df04a20d440548291053a0542003c003001a011400980070286001400e81e9018a02c4013804b005e010400f88ff118606144a382fd0c1e102c18e820d041e08545b0873f0ea21f2c007800907d614340b280d0800f00340228013000e006200fc00b09fe092c08d4019804a060a006c0050006002c46d88930026031400c802902320c5c00084dd011605e4465801f001a09241288351124a0a4404e805f01e60542006c003000a0074006840b0666236c4638fc30ac62df46ac889a8053000c00e8893008e007400582eb01521552010c30302a1007e00e800b05d6007c088855500be248a00cc01d00060282009c01300320784056813d02ee1c3200cc01301be26dc00b4013802602540228003027a0064083815a8033000c05681ab042e205c07a816e802b000c09e801502b5004e01080190026000c002801d001601140f4803b000200c401384bb02061c1c205855303ea2df4492810502a20164016887a802700640098003001602c4018881700b2070417289f3124a0b12009c01d0006002c46d80190162000401884dd1c12205c1248059038227cc17b82911b9e247c00985048033000c01081430056011400e800503d202c400c81ef01ea009c020802f11fe230c0c282fd0c1e268c0198215128e010c7c484bb0816043c38387cd16c2159c3a8850d001e05940f340278016025c01489f3018e138a00cc005003a02c40f48027008200bc0c288ff118621ec30782fd003203bc4d1820f00863e243e68b610ea200cc4a3840b001e00241f5850d03620342019c00b015213fc0e680e5030e168a017c005008207a401783dd07b6113446f88af0c1e365c1c4800f06f619fa017c0e7003900b600e87a307b2039a013c00b0a06019401389748057000c0a188db003a000c02380208053002c00284af0a0605e42cf81cd0115009e00580590a06038c24340218042002c05882eb030600c40e783e280430084011c1e100b9008605a80b105d6060c0108023004b0d1c0c94023801600140f880590066077c1384021803a000c02280a0803b000c0c6401b800a002c0e581d9012202c410b820900a603f200bc00300c2002a007c00d084e3c2410a801a801b04c4005c0030016003c06a8085002d002e0018017001605fc3f480b1001a14bc30a40178006002c0be804502fe063401e8161001e005c05a81f103060bac05881930efe1a841a382a304f609f41454017801e02d4257801d010e1a7c16182c904f6095a00ac9cd0421004e36481c4801b000c048830f03a6068400980148017000c002800f0016063441c80b1002e074c048800d013e012c183802101ba0c641308023040e0acc4568d810335008e007802504fa1a5c06b854e804300140018091001e03640b181730b561b0436382ad009e00dc1bf81a10cea22b40538305067236140cd400d800600340fc82c30631005e001818d10722fcc449400d8006003c25780210d5207dc3538109063209f40c080af02b9002e001800f1072005c0c680030162002c01c87b111b5002e0018893001a002c075813d015a14ac0ad80c30391008617289f301ae03b200ec0b5010e12bc271832305360b8200bc003107206340588183002a0fac54b88928027013c065824d02aa149c105400f8006003c05880150172004c09788c7031a2a8c03486450c2a05cc02781a0802b02dc16680168027000c00980d50172003c0e9800303c20afc0ad81d48027000c704818c801f000c225818d17e600f2006c003118e1ff403f88928017000c0bf88da8007002c01680150006002c0098091042205ac17a80b1033e068400e80290d4e02ec033400b802a003c0068005001e000c0098091016205ac17a83c304fa002c12d80d901fa327406e8812801b000c009809101620bd40cf800d05820f54047814b00ce00ac196400d85ea000c0cf802107960032010c0030026277c0a4400f801e008400181db11850086001803f02d5003e00a800f0006004c04880b1042205ac17a819f003a0d34014802b041100760178004802b001400181cb0122004c05881d9042e05b2007c6dd0006070c0078a0101220cc419480ff0d9230fc1f181fe801301c46a64003802a000c00481e5016200345b940038012005406d8005002a007411080510026245430788a900120bfc46188ff1052028c02a80b105ea2fcc00681f7134a332c01a8215041e251c0c880030fbe02aa00ec009002a036c00a8009004600740108026806b039409d88c8804302c40518021001b0bd4009800c8043001417f831d041e0854106804103a2183c17a80b103ee1be40098035009222ec41b8d270816332c5f981910e7e01b43c687030042059a024c005002602c417a81f7063a083401a820f042a0c7c0e880a30c1e01242058a5b14be1f6c0c880ab01e22e0c6ba85531081012601a884717e624d201ac06301ca04ec36086b101f9009e0098027107d003614a84b5001a1a9c0128144804f004c5f9890a8047005400480b50162064c00f81f1096a0a54011829b055a1b0406c401d802a002441a80b105ea07dc0028075004e224400988990c1e0074450840b02163dd46a0837f0cea099200ec075039a018c0728295184612d40ee4009802a007401a8095009a012405882f5001204e446182ff06fe0c741068b1504dd) (q (ReplayFast.packedGroup 2 0x6c07d800a800300240038095008a04f4009801101620034002800b0006003c00080130232001c0f080ad012a0114386813d00223f1446580650006002c0b88020801f000c0038095008a224c45682fd0029003600181e1015a056c061827b06be1a8417282868013008c003c00b0026003402280070232) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480437 : (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) p2480437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h29 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h106 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3911,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),Z1754,Z2643⟩,⟨⟨(R u7 Z306 7),Z4007,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u29 Z1041 29),(R u101 Z1940 101),(R u120 Z2833 120)⟩,⟨⟨(R Z488 u106 106),Z4100,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u57 Z1244 57),Z2258,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z703,(R u29 Z1554 29),Z2435,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3927,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z891 84),Z1830,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u7 Z336 7),Z4026,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1124,(R Z2034 u56 56),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z739 71),Z1584,Z2483,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z928,Z1870,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z4045,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,Z1379,Z2358,Z3320⟩,⟨Z778,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2529 121),Z3704⟩⟩,⟨⟨⟨Z185,(R Z3969 u14 14),Z185,Z185⟩,(R u84 Z1000 84),(R u101 Z1899 101),(R u120 Z2790 120)⟩,⟨⟨Z443,Z4080,Z443,Z443⟩,(R u120 Z1212 120),Z2185,(R u57 Z3111 57)⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R u29 Z1472 29) u30 30) u157 157),Z2394,Z3386⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1765,Z2647⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1073 u69 69) u93 93),(R u37 (R u7 Z1962 7) 37),(R u120 Z2839 120)⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,(R u57 Z1251 57),(R (R Z2273 u106 106) u124 124),Z3204⟩,⟨(R u7 Z710 7),Z1558,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,(R (R Z1843 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),Z4032,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,Z2050,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,(R (R Z1336 u92 92) u122 122),Z2325,Z3253⟩,⟨(R u71 Z746 71),Z1589,(R Z2487 u128 128),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z940 u20 20),(R u37 Z1880 37),Z2760⟩,⟨⟨(R u1 Z392 1),Z4066,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,Z1386,Z2370,Z3324⟩,⟨Z785,Z1634,Z2548,Z3746⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3973 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u84 Z1008 84),(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,(R u84 Z1220 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R (R Z651 u69 69) u93 93),Z1539,Z2408,Z3413⟩,⟨Z805,(R u101 (R u65 Z1704 65) 101),Z2594,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z871,Z1791,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z322 71),Z4017,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1080,(R u101 (R u71 Z1988 71) 101),Z2850⟩,⟨⟨Z514,Z4108,Z514,Z514⟩,(R u121 Z1270 121),(R u37 Z2281 37),(R Z3209 u122 122)⟩,⟨(R u7 Z719 7),Z1563,Z2462,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3939 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z904 84),Z1851,(R u37 Z2714 37)⟩,⟨⟨(R Z360 u136 136),Z4037,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1137 7),Z2055,(R u57 Z2926 57)⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R (R Z1340 u92 92) u122 122),Z2335,(R Z3258 u128 128)⟩,⟨Z754,(R Z1601 u93 93),(R u57 Z2497 57),Z3663⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3959,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z948 84),(R u37 (R Z1888 u5 5) 37),Z2772⟩,⟨⟨(R u1 Z402 1),(R Z4070 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1175 71),Z2126,(R u121 Z3037 121)⟩,⟨⟨(R Z593 u92 92),Z4152,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1390 u92 92),(R Z2380 u106 106),Z3351⟩,⟨Z791,(R (R Z1655 u92 92) u128 128),(R (R Z2562 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z288,(R Z3979 u14 14),Z288,Z288⟩,(R u84 Z1019 84),(R u37 Z1913 37),Z2799⟩,⟨⟨(R Z462 u14 14),Z4088,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u120 Z1224 120),Z2217,(R u121 Z3136 121)⟩,⟨Z694,Z1543,Z2415,Z3425⟩,⟨(R u1 Z814 1),Z1726,(R (R Z2615 u59 59) u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3923,Z35,Z35⟩,Z883,Z1817,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z331 71),Z4022,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1100 u30 30) u150 150),Z2011,(R u120 Z2889 120)⟩,⟨⟨Z522,(R Z4114 u106 106),Z522,Z522⟩,(R Z1282 u93 93),(R u37 Z2290 37),Z3226⟩,⟨(R u7 Z725 7),(R u29 Z1568 29),Z2472,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1866,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),(R Z4041 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),Z2064,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4134 u106 106),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2346,(R Z3262 u128 128)⟩,⟨Z768,Z1606,(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3965 u14 14),(R u84 Z181 84),(R u84 Z181 84)⟩,Z961,(R u101 Z1892 101),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z427 65),Z4074,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨⟨(R Z597 u92 92),Z4160,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R u29 Z1468 29) u30 30) u157 157),Z2386,Z3373⟩,⟨Z797,Z1659,(R (R Z2567 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4003,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R u101 Z1936 101),Z2821⟩,⟨⟨Z477,Z4092,Z477,Z477⟩,(R u120 Z1228 120),Z2221,Z3158⟩,⟨Z698,(R Z1547 u93 93),Z2427,Z3446⟩,⟨(R u1 Z825 1),Z1732,(R (R Z2620 u59 59) u179 179),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),(R Z1760 u106 106),Z2644⟩,⟨⟨(R u7 Z314 7),(R Z4008 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u120 Z2834 120)⟩,⟨⟨(R Z491 u106 106),Z4101,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u57 Z1245 57),Z2267,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z704,(R u29 Z1555 29),Z2437,Z3472⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3928,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z892 84),Z1831,(R u84 Z2689 84)⟩,⟨⟨(R u7 Z338 7),Z4027,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1125,(R Z2035 u56 56),(R u120 Z2908 120)⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2313 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z740 71),Z1585,(R Z2484 u128 128),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,(R u37 Z1873 37),Z2748⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,(R u71 Z1163 71),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z576,Z4141,Z576,Z576⟩,Z1381,Z2359,Z3321⟩,⟨(R Z779 u14 14),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2537,Z3742⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3970 u14 14),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1002 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120)⟩,⟨⟨Z444,Z4081,Z444,Z444⟩,(R u84 Z1213 84),Z2188,(R u57 (R u29 Z3112 29) 57)⟩,⟨Z626,(R (R u29 Z1473 29) u157 157),Z2401,Z3388⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,Z859,Z1773,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1075 u69 69) u93 93),(R u37 (R u7 Z1971 7) 37),(R u120 Z2841 120)⟩,⟨⟨Z503,(R Z4105 u106 106),Z503,Z503⟩,(R u57 (R u29 Z1253 29) 57),(R (R Z2275 u106 106) u124 124),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u7 Z713 7),Z1559,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3936,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z901 84),(R (R Z1844 u44 44) u164 164),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z342 7),Z4033,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨⟨Z540,Z4123,Z540,Z540⟩,(R (R Z1337 u92 92) u122 122),Z2329,Z3255⟩,⟨(R u71 Z748 71),Z1597,Z2488,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3954,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z944 84),(R u37 Z1882 37),Z2762⟩,⟨⟨(R u1 Z396 1),Z4067,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨Z583,Z4147,Z583,Z583⟩,Z1387,Z2371,Z3325⟩,⟨Z787,Z1635,Z2551,Z3752⟩⟩,⟨⟨⟨Z285,(R Z3974 u14 14),Z285,Z285⟩,(R u84 Z1009 84),(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨Z456,(R Z4085 u106 106),Z456,Z456⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z681,Z1540,Z2409,Z3415⟩,⟨Z806,Z1712,Z2606,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z873,Z1799,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z327 71),Z4019,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1083,(R u101 (R u71 Z1997 71) 101),Z2858⟩,⟨⟨Z515,Z4109,Z515,Z515⟩,(R u121 Z1271 121),(R u37 Z2284 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u7 Z720 7),(R u29 Z1564 29),Z2463,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z905 84),Z1855,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z362 71),Z4038,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,Z1341,Z2340,(R Z3259 u128 128)⟩,⟨Z758,(R Z1602 u93 93),(R u57 Z2499 57),Z3665⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3961 u14 14),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z950 84),(R u101 Z1889 101),Z2773⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1182,Z2135,(R u121 Z3038 121)⟩,⟨⟨Z594,Z4153,Z594,Z594⟩,(R Z1391 u92 92),Z2382,Z3352⟩,⟨Z794,(R Z1656 u128 128),(R (R Z2563 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨Z289,Z3999,Z289,Z289⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1932 101),Z2804⟩,⟨⟨Z467,Z4089,Z467,Z467⟩,(R u84 Z1225 84),Z2218,(R u121 Z3137 121)⟩,⟨Z695,Z1544,Z2418,Z3427⟩,⟨(R u1 Z817 1),Z1727,(R (R Z2616 u59 59) u179 179),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,Z1818,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u71 Z332 71),Z4023,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1104,Z2022,(R u120 Z2892 120)⟩,⟨⟨Z523,(R Z4115 u106 106),Z523,Z523⟩,Z1288,(R u37 Z2291 37),Z3231⟩,⟨(R Z728 u143 143),(R u29 Z1569 29),Z2474,Z3547⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,Z910,Z1867,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z367 71),Z4042,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4135 u106 106),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3317⟩,⟨Z775,Z1614,(R u121 Z2519 121),Z3689⟩⟩,⟨⟨⟨Z182,(R Z3966 u14 14),Z182,Z182⟩,Z969,(R u101 Z1895 101),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z428 65),Z4077,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1206 u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨⟨(R Z598 u92 92),Z4161,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R u29 Z1469 29) u30 30) u157 157),Z2388,Z3382⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),Z2583,Z3821⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4004,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u29 Z1025 29),(R u101 Z1937 101),Z2824⟩,⟨⟨Z478,Z4093,Z478,Z478⟩,Z1235,Z2222,Z3166⟩,⟨Z700,(R Z1550 u93 93),Z2430,Z3449⟩,⟨(R u1 Z827 1),Z1735,Z2639,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z845 65),(R Z1762 u106 106),Z2645⟩,⟨⟨(R u7 Z315 7),Z4009,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1050,Z1957,(R u120 Z2836 120)⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,(R u57 (R u29 Z1248 29) 57),(R (R Z2270 u106 106) u124 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z705,(R u29 Z1556 29),Z2439,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3929,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z894 84),(R (R Z1839 u44 44) u164 164),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u7 Z339 7),Z4028,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,Z2048,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z532,Z4120,Z532,Z532⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2316 101),Z3251⟩,⟨(R u71 Z742 71),Z1586,(R Z2485 u128 128),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3951 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,(R u37 Z1874 37),Z2753⟩,⟨⟨Z387,Z4049,Z387,Z387⟩,(R u71 Z1165 71),(R u57 Z2083 57),(R u121 Z2941 121)⟩,⟨⟨Z577,Z4142,Z577,Z577⟩,Z1384,Z2365,Z3322⟩,⟨(R Z780 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3743⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z3971 u14 14) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1003 84),Z1905,(R u120 Z2792 120)⟩,⟨⟨Z450,Z4082,Z450,Z450⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3116 57)⟩,⟨(R (R Z646 u69 69) u93 93),Z1537,Z2404,Z3390⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,Z864,Z1787,Z2650⟩,⟨⟨(R u71 Z320 71),Z4015,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u37 (R u7 Z1973 7) 37),Z2843⟩,⟨⟨Z509,Z4106,Z509,Z509⟩,(R u57 (R u29 Z1254 29) 57),Z2276,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u7 Z714 7),Z1560,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3937,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z902 84),Z1845,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,(R (R Z1338 u92 92) u122 122),Z2330,Z3256⟩,⟨(R u71 Z749 71),Z1598,(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z945 84),(R u37 Z1883 37),Z2770⟩,⟨⟨(R u1 Z398 1),Z4068,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2122,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z587,Z4148,Z587,Z587⟩,(R Z1388 u92 92),Z2375,Z3327⟩,⟨Z788,(R Z1653 u92 92),Z2553,Z3753⟩⟩,⟨⟨⟨Z286,(R Z3975 u14 14),Z286,Z286⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1910 37),Z2796⟩,⟨⟨Z460,(R Z4086 u106 106),Z460,Z460⟩,Z1222,Z2203,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z688,Z1541,Z2411,Z3417⟩,⟨Z808,Z1723,Z2607,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3921 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z881,Z1813,Z2676⟩,⟨⟨(R u71 Z328 71),Z4020,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1089,(R u101 (R u71 Z1999 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,(R u121 Z1276 121),(R u37 Z2285 37),Z3211⟩,⟨(R u7 Z722 7),(R u29 Z1565 29),Z2465,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z906 84),Z1861,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z364 71),Z4039,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1141 7),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨⟨Z557,(R Z4132 u106 106),Z557,Z557⟩,Z1355,Z2341,(R Z3260 u128 128)⟩,⟨Z764,(R Z1603 u93 93),(R u57 Z2503 57),Z3666⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3962 u14 14),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z952 84),(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z422 65),Z4072,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1184,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨⟨(R Z595 u92 92),Z4156,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1392 u92 92),Z2383,Z3359⟩,⟨Z795,(R (R Z1657 u92 92) u128 128),(R (R Z2565 u58 58) u178 178),Z3767⟩⟩,⟨⟨⟨Z290,Z4000,Z290,Z290⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1933 101),Z2806⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,(R u120 (R u84 Z1226 84) 120),Z2219,(R u121 Z3142 121)⟩,⟨Z696,Z1545,Z2420,Z3443⟩,⟨(R u1 Z821 1),Z1728,(R (R Z2618 u59 59) u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3925,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z885 u20 20),Z1819,(R u84 Z2683 84)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4024,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1119,Z2026,(R u120 Z2901 120)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2304 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z733 71),Z1571,Z2479,Z3548⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z915,Z1868,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z368 71),Z4043,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4138 u106 106),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3318⟩,⟨Z776,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2523 121),Z3696⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3967 u14 14),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z997 84),(R u101 Z1896 101),Z2784⟩,⟨⟨Z436,Z4078,Z436,Z436⟩,(R u84 Z1209 84),Z2170,(R u57 Z3106 57)⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,(R (R (R u29 Z1470 29) u30 30) u157 157),Z2389,Z3384⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),Z2586,Z3823⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4005,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u29 Z1028 29),(R u101 Z1938 101),(R Z2829 u56 56)⟩,⟨⟨Z480,Z4094,Z480,Z480⟩,(R u57 Z1239 57),Z2254,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z701,(R Z1551 u93 93),Z2432,Z3469⟩,⟨(R u1 Z830 1),Z1750,Z2641,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z847 65),(R Z1763 u106 106),Z2646⟩,⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1070 u69 69) u93 93),Z1958,(R u120 Z2837 120)⟩,⟨⟨Z496,Z4103,Z496,Z496⟩,(R u57 Z1250 57),(R (R Z2272 u106 106) u124 124),Z3193⟩,⟨(R u7 Z707 7),(R u29 Z1557 29),Z2450,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z895,(R (R Z1842 u44 44) u164 164),Z2700⟩,⟨⟨(R u7 Z340 7),Z4029,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1127,(R u120 Z2049 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z535,Z4121,Z535,Z535⟩,Z1331,(R u101 Z2317 101),Z3252⟩,⟨(R u71 Z745 71),Z1588,(R Z2486 u128 128),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z938 u20 20),(R u37 Z1879 37),Z2758⟩,⟨⟨(R u1 Z389 1),Z4065,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2086,(R u121 Z2942 121)⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,Z1385,Z2369,Z3323⟩,⟨(R Z782 u14 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2547,Z3745⟩⟩,⟨⟨⟨Z189,(R Z3972 u14 14),Z189,Z189⟩,(R u84 Z1006 84),(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨Z454,Z4083,Z454,Z454⟩,(R u84 Z1219 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R Z649 u69 69) u93 93),Z1538,Z2406,Z3412⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,Z1788,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z321 71),Z4016,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1077,(R u37 (R u7 Z1974 7) 37),Z2847⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R u121 Z1265 121),(R u37 Z2278 37),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u7 Z716 7),Z1562,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3938,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z903 84),Z1846,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R u120 Z2054 120),(R u57 Z2925 57)⟩,⟨⟨Z545,Z4129,Z545,Z545⟩,(R Z1339 u122 122),Z2332,Z3257⟩,⟨(R u71 Z751 71),(R Z1600 u93 93),(R u57 Z2493 57),Z3661⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u84 Z947 84),(R u37 Z1885 37),Z2771⟩,⟨⟨(R u1 Z401 1),Z4069,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1174 71),Z2124,(R u121 Z3036 121)⟩,⟨⟨Z590,Z4151,Z590,Z590⟩,(R Z1389 u92 92),(R Z2377 u106 106),Z3328⟩,⟨Z790,(R (R Z1654 u92 92) u128 128),Z2560,Z3754⟩⟩,⟨⟨⟨Z287,(R Z3978 u14 14),Z287,Z287⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1911 37),Z2797⟩,⟨⟨(R Z461 u14 14),Z4087,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u120 Z1223 120),Z2205,(R u121 Z3132 121)⟩,⟨Z691,Z1542,Z2414,Z3424⟩,⟨Z811,Z1724,Z2613,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3922 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z882,Z1814,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z330 71),Z4021,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1098 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),(R u120 Z2888 120)⟩,⟨⟨Z520,Z4113,Z520,Z520⟩,(R u121 Z1277 121),(R u37 Z2287 37),Z3225⟩,⟨(R u7 Z723 7),(R u29 Z1566 29),Z2468,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,Z1865,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z365 71),Z4040,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1145 7),Z2059,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4133 u106 106),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,(R Z3261 u128 128)⟩,⟨Z765,(R Z1605 u93 93),Z2511,Z3668⟩⟩,⟨⟨⟨Z180,(R Z3963 u14 14),Z180,Z180⟩,Z958,(R u101 Z1891 101),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z424 65),Z4073,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨⟨(R Z596 u92 92),Z4157,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1393,Z2385,Z3372⟩,⟨Z796,(R (R Z1658 u92 92) u128 128),(R (R Z2566 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨Z293,Z4002,Z293,Z293⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1934 101),Z2817⟩,⟨⟨Z472,Z4091,Z472,Z472⟩,(R u120 (R u84 Z1227 84) 120),Z2220,(R u121 Z3143 121)⟩,⟨Z697,Z1546,Z2424,Z3445⟩,⟨(R u1 Z823 1),Z1729,(R (R Z2619 u59 59) u179 179),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z887 u20 20),Z1822,(R u120 Z2685 120)⟩,⟨⟨Z334,(R Z4025 u106 106),Z334,Z334⟩,Z1123,Z2029,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z526,Z4117,Z526,Z526⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2307 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z736 71),Z1572,(R Z2482 u128 128),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,Z1869,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z369 71),Z4044,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1158 71),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z573,(R Z4139 u106 106),Z573,Z573⟩,Z1378,(R Z2354 u14 14),Z3319⟩,⟨Z777,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3701⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3968 u14 14),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z999 84),(R u101 Z1898 101),Z2788⟩,⟨⟨Z440,Z4079,Z440,Z440⟩,Z1210,Z2183,(R u57 Z3110 57)⟩,⟨(R u29 Z618 29),(R (R (R u29 Z1471 29) u30 30) u157 157),Z2392,Z3385⟩,⟨Z800,(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122),Z3824⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4006,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u29 Z1032 29),(R u101 Z1939 101),(R Z2830 u56 56)⟩,⟨⟨Z483,Z4099,Z483,Z483⟩,(R u57 (R u29 Z1242 29) 57),Z2256,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z702,Z1553,Z2434,Z3470⟩,⟨(R Z833 u145 145),Z1751,Z2642,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480437 ok2480437)
