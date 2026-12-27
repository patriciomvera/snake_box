import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2480438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 876635) (lf 68726792478765)) (node (node (lf 86321394720901) (lf 126456722931776) (lf 86321394720901) (lf 86321394720901)) (lf 15637733541) (lf 14698569875) (lf 16577781975)) (node (lf 29139004497941) (lf 1450157) (lf 123709890863261) (lf 3244301)) (node (lf 10537361555) (lf 12953452704) (lf 8634112179769926238370) (lf 3162463))) (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 11208532131) (lf 5436448781) (lf 16980484269)) (node (node (lf 647199) (lf 15436636262) (lf 647199) (lf 647199)) (lf 11745452195) (lf 122609976631447) (lf 2089211)) (node (lf 99516339626117) (lf 3557179412) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 121506572230805) (lf 55530236715013) (lf 1062977070777794724) (lf 10200743943))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 11611185315) (lf 663631) (lf 17114718383)) (node (node (lf 2214731785) (lf 15034081376) (lf 2214731785) (lf 2214731785)) (lf 95119232770189) (lf 6376104027) (lf 69827243663455)) (node (lf 118207768879251) (lf 34088551759894) (lf 53332690051105) (lf 3244331)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 13422362631))) (node (node (node (lf 9740205138888510980100) (lf 12214460470) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8412526040113556504708) (lf 15101206733) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702699) (lf 68725718605853) (lf 3162371)) (node (lf 84122774184073) (lf 69823350956079) (lf 1013431976714764448) (lf 3211591)) (node (lf 35736342732817) (lf 468414498119122952) (lf 1925227) (lf 17046683655)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 1794253) (lf 68726792233005)) (node (node (lf 112710479126669) (lf 13423370312) (lf 112710479126669) (lf 112710479126669)) (lf 127555161342116) (lf 6241689621) (lf 8523849851)) (node (lf 3556974613) (lf 1581233) (lf 1008927827197264028) (lf 3244303)) (node (lf 14698111123) (lf 581699) (lf 57731139018789) (lf 3318163))) (node (node (node (lf 2483134469) (lf 11543273516) (lf 2483134469) (lf 2483134469)) (lf 15235113123) (lf 7315496973) (lf 139104127393965)) (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 9076770979996205891734) (lf 68727732019293)) (node (lf 1237015) (lf 1482916) (lf 140202833862875) (lf 3244321)) (node (lf 121506572181645) (lf 125907840344261) (lf 61029808136231) (lf 11543085063))) (node (node (node (lf 1105927) (lf 12080242740) (lf 1105927) (lf 1105927)) (lf 125905692565667) (lf 1712335) (lf 16040960209)) (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 16846135515) (lf 69827176546398)) (node (lf 118208171532435) (lf 16510279830) (lf 53332622934048) (lf 3244337)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 7047274569) (lf 1105999))) (node (node (node (lf 10268778629) (lf 125356540198966) (lf 10268778629) (lf 10268778629)) (lf 56628540203047) (lf 14027399313) (lf 679987)) (node (node (lf 3422740499) (lf 139653278580836) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 68725987057741) (lf 3227907)) (node (lf 119307280507017) (lf 11732696719070564040734) (lf 1859683) (lf 3162443)) (node (lf 53330676293657) (lf 119311039013061) (lf 7449960547) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 7084274890716363292816) (lf 1794243) (lf 16980484331)) (node (node (lf 918820095555379332) (lf 1695939) (lf 918820095555379332) (lf 918820095555379332)) (lf 127555161325704) (lf 50583038361620) (lf 8523833435)) (node (lf 3556941829) (lf 3557187619) (lf 1826911) (lf 3195157)) (node (lf 144131132739452940) (lf 1630403) (lf 468429893160960036) (lf 3244399))) (node (node (node (lf 4630814725) (lf 13892943916) (lf 4630814725) (lf 4630814725)) (lf 55528357404707) (lf 15906513101) (lf 69826438324271)) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 59926672416781) (lf 123709622509721) (lf 68727664902236)) (node (lf 30238650327059) (lf 12148048020) (lf 140202833862815) (lf 3260709)) (node (lf 990878240020267148) (lf 1026932878649893058) (lf 495453140528185382) (lf 12214255623))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (lf 15369347237) (lf 1712209) (lf 15906513073)) (node (node (lf 11879456909) (lf 17047347326) (lf 11879456909) (lf 11879456909)) (lf 1433647) (lf 14967070875) (lf 140204578824415)) (node (lf 7895918115861830975622) (lf 1392794) (lf 123710025212113) (lf 3309875)) (node (lf 1318945) (lf 44535120453641) (lf 15638257893) (lf 15033171975))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 11745419427) (lf 712787) (lf 2023635)) (node (lf 10403111059) (lf 35737416605713) (lf 6241755165) (lf 3293443)) (node (lf 7969714099905612644488) (lf 4362584112) (lf 7181492323) (lf 3293515)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 16040960235) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 6644080675) (lf 1679437) (lf 16980484325)) (node (node (lf 647185) (lf 15033983072) (lf 647185) (lf 647185)) (lf 1342130966160039970) (lf 51682885648454) (lf 16980599003)) (node (lf 99516339626131) (lf 11289650596080848748562) (lf 53332690001951) (lf 3227927)) (node (lf 414348759850450956) (lf 5167980613) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 15906611405) (lf 16040943847)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 486413501586505740) (lf 123159866687640) (lf 16980590812)) (node (lf 84023517438318590189256710) (lf 34638307581975) (lf 8265145767599913156766) (lf 3227943)) (node (lf 4228128799) (lf 1630279) (lf 9076870068535266394278) (lf 548871))) (node (node (node (lf 1630343) (lf 105565330604086) (lf 1630343) (lf 1630343)) (lf 99517413499013) (lf 12396576851988690042896) (lf 130857723101360)) (node (node (lf 14026940553) (lf 138552827412566) (lf 14026940553) (lf 14026940553)) (lf 4228243499) (lf 68725987057755) (lf 140204511772894)) (node (lf 13745371906056) (lf 16778608794) (lf 123709890961569) (lf 3350935)) (node (lf 53330676293663) (lf 57729259970569) (lf 15638241481) (lf 15435874311))) (node (node (node (lf 24740957921293) (lf 13893107776) (lf 24740957921293) (lf 24740957921293)) (lf 15503581351) (lf 5839151123) (lf 137455464104146)) (node (lf 1677893651) (lf 12953460911) (lf 139103322218715) (lf 3211529)) (node (lf 972865490711117960) (lf 12953452704) (lf 15772459235) (lf 3342673)) (node (lf 123705863954585) (lf 647245) (lf 16040943787) (lf 117657945423896))))) (node (node (node (node (node (lf 286725) (lf 139648178307096) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 15637733513) (lf 981902380672499858) (lf 16577781943)) (node (lf 1946361877) (lf 106114751766673) (lf 139103322218653) (lf 3326221)) (node (lf 14698127515) (lf 12953452704) (lf 1876069) (lf 3211615))) (node (node (node (lf 1409359877) (lf 98967589650476) (lf 1409359877) (lf 1409359877)) (lf 11476967587) (lf 6241755205) (lf 15906480301)) (node (node (lf 647215) (lf 16912449603) (lf 647215) (lf 647215)) (lf 15772016811) (lf 9076798002144061571270) (lf 2056427)) (node (lf 702645114753925252) (lf 29140413874196) (lf 105785658228184424664121374) (lf 3277083)) (node (lf 121506572230797) (lf 6778626117) (lf 1892455) (lf 10201653272))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 12148056227) (lf 647239) (lf 140203773485287)) (node (node (lf 3288473609) (lf 15301640271) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 8255168603) (lf 69827243663423)) (node (lf 100615985504407) (lf 135801968320663) (lf 53332555735073) (lf 3309867)) (node (lf 6375858207) (lf 127008023060679) (lf 1908841) (lf 13422878792))) (node (node (node (lf 84122371432581) (lf 13893025846) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 14027432081) (lf 1007667)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 6510321741) (lf 3187075)) (node (lf 119307280507029) (lf 69823350956063) (lf 1013431976714698912) (lf 3227975)) (node (lf 53328528777233) (lf 468418346611163144) (lf 7449976939) (lf 17046757502)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 1925325) (lf 13429720636300764741676)) (node (node (lf 95118293049477) (lf 647235) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881714614408) (lf 6174687300) (lf 8389615723)) (node (lf 29139004465157) (lf 1450129) (lf 1135030266232520860) (lf 3260687)) (node (lf 981871590655615122) (lf 680003) (lf 59930162274341) (lf 3342687))) (node (node (node (lf 4630618117) (lf 13087637548) (lf 4630618117) (lf 4630618117)) (lf 1017906985415508131) (lf 3984911095072614285324) (lf 9298226494919463764140)) (node (node (lf 1433745) (lf 13422420040) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 9076798002144061472918) (lf 68727664902236)) (node (lf 30238247673875) (lf 1482900) (lf 123710025195679) (lf 3277089)) (node (lf 720662262378037388) (lf 112713432342661) (lf 495453140528414790) (lf 11543830572))) (node (node (node (lf 73735) (lf 13893009460) (lf 73735) (lf 73735)) (lf 125906229436579) (lf 1695943) (lf 16040960177)) (node (node (lf 5436219409) (lf 16912449615) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907596) (lf 14832853147) (lf 69827176546366)) (node (lf 118209782145171) (lf 135252212498582) (lf 53332622835744) (lf 3260721)) (node (lf 14966579355) (lf 1646665) (lf 7047258185) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 10846928735012479320070) (lf 15101206673) (lf 67076786634802)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 53332555702301) (lf 3252619)) (node (lf 88520954912905) (lf 1581121) (lf 6913040483) (lf 3195211)) (node (lf 53330676293649) (lf 128107668906181) (lf 8255299691) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 1925315) (lf 15906726061)) (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (lf 1400875) (lf 6174572564) (lf 13946306041455445885018)) (node (lf 83417800140907063963435012) (lf 3557187603) (lf 53332690034775) (lf 3227925)) (node (lf 3394345040695296950284) (lf 1728707) (lf 486444291670442020) (lf 3285391))) (node (node (node (lf 9463472261) (lf 117659287601196) (lf 9463472261) (lf 9463472261)) (lf 55528894275619) (lf 14832738501) (lf 69826438291503)) (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 216197523944275980) (lf 119311441666201) (lf 8389492828)) (node (lf 47832446984211) (lf 1499191) (lf 140202699612375) (lf 3309861)) (node (lf 990879889489035404) (lf 918844288368394372) (lf 495452590436827174) (lf 12214919222))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (lf 12148056197) (lf 53331750395977) (lf 130857723298000)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 9224371956933029675162) (lf 140204310388959)) (node (lf 1253401) (lf 2048170) (lf 123710025212065) (lf 3211583)) (node (lf 18144022470681) (lf 57729259986953) (lf 15638257865) (lf 15033491552))) (node (node (node (lf 13490069641) (lf 13087801408) (lf 13490069641) (lf 13490069641)) (lf 12282290339) (lf 745555) (lf 2056419)) (node (lf 945840594210685075) (lf 1369121227842879504) (lf 8389369885) (lf 3326211)) (node (lf 972865490711134356) (lf 4362584096) (lf 6913024035) (lf 3342667)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 15906726115) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 5436448837) (lf 15906676941)) (node (node (lf 253959) (lf 15301640259) (lf 253959) (lf 253959)) (lf 11745468587) (lf 51682885648406) (lf 2072827)) (node (lf 86321931657349) (lf 1482805) (lf 69825498701855) (lf 3277079)) (node (lf 88521223397525) (lf 55530505183301) (lf 1062977070778040484) (lf 3187075))) (node (node (node (lf 10000375941) (lf 138550008840236) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 14832738445) (lf 17114718443)) (node (node (lf 1140957193) (lf 14362001487) (lf 1140957193) (lf 1140957193)) (lf 486415151055273996) (lf 119311374549144) (lf 139105000063196)) (node (lf 84023517546408279781031942) (lf 34088551858214) (lf 9371954918371161129118) (lf 3260711)) (node (lf 6375612447) (lf 56630687899719) (lf 8781695141208057757862) (lf 1597447))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 125906229502117) (lf 12396644407632502292496) (lf 130857454665904)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 53332555816989) (lf 140204511707358)) (node (lf 17593863946248) (lf 35738356211759) (lf 123709890896033) (lf 3178821)) (node (lf 18143888220177) (lf 57729796874249) (lf 1908965) (lf 15436144742))) (node (node (node (lf 42334217805837) (lf 117660629778496) (lf 42334217805837) (lf 42334217805837)) (lf 15503646887) (lf 6107586579) (lf 17114783975)) (node (lf 29139004465171) (lf 1450159) (lf 123709890977949) (lf 3227913)) (node (lf 1269787) (lf 1581232) (lf 15369789603) (lf 3178845)) (node (lf 123708011454623) (lf 745551) (lf 1941613) (lf 123155503644696))))) (node (node (node (node (node (lf 286727) (lf 94568469331996) (lf 286727) (lf 286727)) (lf 123705863938193) (lf 1695949) (lf 68726792429613)) (node (node (lf 112709673787525) (lf 139650862661696) (lf 112709673787525) (lf 112709673787525)) (lf 11879620745) (lf 6241804309) (lf 16577650871)) (node (lf 29138736029701) (lf 12953460909) (lf 139103053652125) (lf 3162383)) (node (lf 10671579283) (lf 1597507) (lf 59930162520133) (lf 3244383))) (node (node (node (lf 2483101701) (lf 100067101294636) (lf 2483101701) (lf 2483101701)) (lf 15235063971) (lf 7315497029) (lf 139104127590605)) (node (node (lf 9961593105864873607174) (lf 16913031292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15771984035) (lf 8191327264458147414166) (lf 2056411)) (node (lf 810731505810817156) (lf 29140413874196) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 121506840682645) (lf 6778560517) (lf 61029942616135) (lf 10469212167))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 15369281699) (lf 778319) (lf 9372022478413690945710)) (node (node (lf 5435957257) (lf 15302516836) (lf 5435957257) (lf 5435957257)) (lf 792728653582860428) (lf 6107586587) (lf 69827243532351)) (node (lf 118208171548823) (lf 12282282134) (lf 53332622934096) (lf 3326251)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 7047274597) (lf 647175))) (node (node (node (lf 9731907717) (lf 117659958689846) (lf 9731907717) (lf 9731907717)) (lf 30239724199971) (lf 15101206729) (lf 811091)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 8389402717) (lf 3195139)) (node (lf 88520954929289) (lf 69823216672815) (lf 1013431976446263456) (lf 3260743)) (node (lf 53330676293661) (lf 468418346611146760) (lf 7315742819) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 1794255) (lf 13429788191944845393964)) (node (node (lf 112710479093893) (lf 1695811) (lf 112710479093893) (lf 112710479093893)) (lf 127554490237064) (lf 6174687252) (lf 8389615707)) (node (lf 1946329093) (lf 12953460881) (lf 1135028616763637916) (lf 3293455)) (node (lf 1286173) (lf 811075) (lf 486445941139456068) (lf 3309933))) (node (node (node (lf 2483200005) (lf 109962706092076) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 14027432133) (lf 1957999)) (node (node (lf 1695889) (lf 13893173320) (lf 1695889) (lf 1695889)) (lf 26941055082509) (lf 9076798001593970114710) (lf 8389607532)) (node (lf 30238650343447) (lf 12148048020) (lf 140202833862871) (lf 3178789)) (node (lf 990879889489084564) (lf 125907571875973) (lf 495453140528414758) (lf 12080021511))) (node (node (node (lf 188423) (lf 117659824472116) (lf 188423) (lf 188423)) (lf 12148121765) (lf 1827023) (lf 16040927441)) (node (node (lf 9731940489) (lf 16913129596) (lf 9731940489) (lf 9731940489)) (lf 1062944631225090188) (lf 14967070931) (lf 69827176415294)) (node (lf 118209782210711) (lf 135252212498582) (lf 53332488618016) (lf 3309873)) (node (lf 14966579351) (lf 44535120453701) (lf 15638257893) (lf 14362001415))) (node (node (node (lf 13490004101) (lf 138550679928886) (lf 13490004101) (lf 13490004101)) (lf 10847144907794593103878) (lf 8265082710607389065360) (lf 2056439)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 68725987057693) (lf 3260675)) (node (lf 119307280490633) (lf 35738356162593) (lf 7181475939) (lf 3244363)) (node (lf 87045020344130017658339344) (lf 8560262142083443769540) (lf 7449960491) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 1925339) (lf 139104127639781)) (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (lf 58826892337187) (lf 1761367) (lf 17114833147)) (node (lf 86321931657363) (lf 3691405347) (lf 69825498701915) (lf 3277077)) (node (lf 414348759850500116) (lf 1859779) (lf 486445941139210276) (lf 3309935))) (node (node (node (lf 10000343173) (lf 123156845821996) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 486415151055323172) (lf 123709622395033) (lf 139105000063196)) (node (lf 47832447049751) (lf 34638307680279) (lf 140202699612319) (lf 3326245)) (node (lf 1302559) (lf 1026930679425286276) (lf 131407143297191) (lf 12885426183))) (node (node (node (lf 1237127) (lf 138550545711156) (lf 1237127) (lf 1237127)) (lf 15369412773) (lf 53331750395921) (lf 130857723297968)) (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 1810525) (lf 1148555360443678942)) (node (lf 18143619768341) (lf 2048154) (lf 123710025179297) (lf 3244351)) (node (lf 35736342749213) (lf 57729796874309) (lf 1908967) (lf 15301640199))) (node (node (node (lf 13490135177) (lf 109964048269376) (lf 13490135177) (lf 13490135177)) (lf 15503515811) (lf 679955) (lf 2056403)) (node (lf 1220629) (lf 11879702701) (lf 68725718491165) (lf 3350935)) (node (lf 972861642219094152) (lf 35738289045536) (lf 7181459491) (lf 3178833)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 16846266603) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644097059) (lf 6241787981) (lf 15906676909)) (node (node (lf 385031) (lf 15302418532) (lf 385031) (lf 385031)) (lf 11611234467) (lf 47834259308566) (lf 17114816747)) (node (lf 99516339658901) (lf 29140480991253) (lf 69825364451415) (lf 3326231)) (node (lf 88521223397517) (lf 6778593349) (lf 1044961022799544484) (lf 3195259))) (node (node (node (lf 11074117765) (lf 139649520484396) (lf 11074117765) (lf 11074117765)) (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 17114718439)) (node (node (lf 2214731789) (lf 14362992726) (lf 2214731789) (lf 2214731789)) (lf 97318390292645) (lf 123159866572952) (lf 16980476124)) (node (lf 87421443301523) (lf 34088551858198) (lf 1843297) (lf 3309863)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 9076843046387410583718) (lf 1105987))) (node (node (node (lf 40133852274697) (lf 13087719478) (lf 40133852274697) (lf 40133852274697)) (lf 125905692565637) (lf 123709085556937) (lf 129757943038128)) (node (node (lf 14027071633) (lf 125359358771296) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 8389369947) (lf 140204243271902)) (node (lf 17593863929864) (lf 35738356211743) (lf 1013431976714764496) (lf 3227973)) (node (lf 35736342732825) (lf 468418346611163204) (lf 15638241481) (lf 16912449543))) (node (node (node (lf 9887797112474236461060) (lf 123158187999296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8486322024707295297670) (lf 14698602707) (lf 17114783959)) (node (lf 1946329107) (lf 12953460909) (lf 139103053766813) (lf 3326217)) (node (lf 1270064574955216914) (lf 1581216) (lf 15772475619) (lf 3244381)) (node (lf 88521223381137) (lf 876623) (lf 68726792478821) (lf 125354526933016))))) (node (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (lf 123708011454621) (lf 1679555) (lf 59930162339885)) (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 96768164659336) (lf 5570600981) (lf 2056315)) (node (lf 1677893637) (lf 11879686289) (lf 1135030266232520908) (lf 3211535)) (node (lf 14698143899) (lf 565315) (lf 59930430971973) (lf 3277151))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 7315628109) (lf 139104127590573)) (node (node (lf 1187975) (lf 17046683715) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 9076798002144061571222) (lf 2072701)) (node (lf 810733704834072708) (lf 3557064724) (lf 123710025195735) (lf 3211553)) (node (lf 121506840682637) (lf 97926681079912863791333380) (lf 61029808365639) (lf 10470088732))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499043) (lf 909391) (lf 16040960233)) (node (node (lf 3288604689) (lf 15435874383) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907620) (lf 14967087323) (lf 69826438225983)) (node (lf 118209782161559) (lf 16510279846) (lf 436900847076114464) (lf 3178801)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 57731273498697) (lf 1695751))) (node (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 56628540137507) (lf 123709085524113) (lf 811059)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 6510321693) (lf 3219847)) (node (lf 119307817394327) (lf 69823216672799) (lf 1013430876934635680) (lf 3342663)) (node (lf 35736342700049) (lf 114912455614661) (lf 7315742763) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 1925327) (lf 15906726117)) (node (node (lf 112711552966797) (lf 1597519) (lf 112711552966797) (lf 112711552966797)) (lf 127555161342088) (lf 5503483924) (lf 8523833451)) (node (lf 3557007381) (lf 3691421747) (lf 1135030266232406172) (lf 3326223)) (node (lf 51129505521685) (lf 1614019) (lf 486445941139456036) (lf 3211631))) (node (node (node (lf 4630683653) (lf 11543371820) (lf 4630683653) (lf 4630683653)) (lf 29140078338083) (lf 14832771277) (lf 69826438324327)) (node (node (lf 1302663) (lf 117661166649416) (lf 1302663) (lf 1302663)) (lf 59926672416805) (lf 123709622509769) (lf 8389607516)) (node (lf 47832447000599) (lf 12148048020) (lf 123710025162911) (lf 3227941)) (node (lf 990879889489084556) (lf 125907840311429) (lf 468430992672604198) (lf 12080701492))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (lf 11611185285) (lf 1958095) (lf 16040927409)) (node (node (lf 10805715085) (lf 17046683727) (lf 10805715085) (lf 10805715085)) (lf 1062946280693858444) (lf 16846151899) (lf 69826371108926)) (node (lf 6715326495144419672198) (lf 16845725851) (lf 123710025212121) (lf 3326257)) (node (lf 999887088878043286) (lf 40136939708425) (lf 128108608659657) (lf 14362402902))) (node (node (node (lf 10268844169) (lf 139650191573046) (lf 10268844169) (lf 10268844169)) (lf 10847144912193109417990) (lf 1728595) (lf 2023651)) (node (node (lf 14161191059) (lf 139654889193596) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 8389369933) (lf 3285391)) (node (lf 720660063086346376) (lf 35738289045536) (lf 6778806307) (lf 3260747)) (node (lf 87046200935750735069642768) (lf 7969930299079227113608) (lf 4501501009324950700074) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 1053962173398220994) (lf 139104127639725)) (node (node (lf 253969) (lf 15033172035) (lf 253969) (lf 253969)) (lf 1342097980676988962) (lf 47834326425623) (lf 16980599019)) (node (lf 99516071190675) (lf 3691405331) (lf 69825498701911) (lf 3211543)) (node (lf 414348759850500108) (lf 1613893) (lf 130307497435301) (lf 3342703))) (node (node (node (lf 11074084997) (lf 125355869110316) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 13758931085) (lf 13503584176538449985582)) (node (node (lf 927837191354318982) (lf 138551887888456) (lf 927837191354318982) (lf 927837191354318982)) (lf 486415151055323148) (lf 123159866687688) (lf 16980590828)) (node (lf 84022336846697872777953286) (lf 30239992635415) (lf 140202699579551) (lf 3211559)) (node (lf 2214846487) (lf 1026932878448541828) (lf 9076870068535266394310) (lf 12886007872))) (node (node (node (lf 1368199) (lf 139650057355316) (lf 1368199) (lf 1368199)) (lf 15369281669) (lf 53331750363153) (lf 1071986469257216176)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 6510321755) (lf 140204511772910)) (node (lf 17593863946260) (lf 16778608794) (lf 123709890961617) (lf 3277119)) (node (lf 35736342749209) (lf 44535120437257) (lf 15638257865) (lf 15301927012))) (node (node (node (lf 7379382255801213173892) (lf 12885549120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282355879) (lf 6107619411) (lf 1859795)) (node (lf 29138736029715) (lf 106114751783085) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 972865490711134344) (lf 4362469408) (lf 15504023779) (lf 3211601)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 15906726059) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 3615787041520735256611) (lf 7315529805) (lf 16980484301)) (node (node (lf 385055) (lf 15435874371) (lf 385055) (lf 385055)) (lf 15772000427) (lf 51682885550102) (lf 17114816731)) (node (lf 99516071190661) (lf 3557179428) (lf 69825364418591) (lf 3195163)) (node (lf 121506840682651) (lf 4899512325) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 10773348923200854310916) (lf 1695823) (lf 16040911023)) (node (node (lf 3288473613) (lf 15033172047) (lf 3288473613) (lf 3288473613)) (lf 97318390292621) (lf 1794139) (lf 2089087)) (node (lf 100615582834835) (lf 30239925518358) (lf 53332690051153) (lf 3326247)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 9076870068535266164902) (lf 1597575))) (node (node (node (lf 9739988966106397196292) (lf 109963377180726) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229436549) (lf 14027432137) (lf 1007715)) (node (node (lf 14027202705) (lf 126458870415456) (lf 14027202705) (lf 14027202705)) (lf 7449600047) (lf 6241869853) (lf 1148555360443678942)) (node (lf 88520954929301) (lf 69823350956087) (lf 8302034753247350751392) (lf 3342661)) (node (lf 53328528777241) (lf 360328107062231048) (lf 1908937) (lf 16912539772))) (node (node (node (lf 9887797121270329483268) (lf 125357211287616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879637157) (lf 14430134419) (lf 17114783927)) (node (lf 3556941843) (lf 11879686289) (lf 139103322218701) (lf 3178765)) (node (lf 10671595675) (lf 12953452704) (lf 15504007331) (lf 3277149)) (node (lf 106113677893785) (lf 876611) (lf 59930565189677) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2480438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa224e7c04d009e0cfa4e6c9cd0d6e10cc4e74a2982120c9a513c4390bee105a512c0a506d21c2c3c9875684bb095c146424984ba092400e4a2383f60e02510c63b0c22194a50fc52708fa128a50ec2fb016d286e33986d6934b1a544d2430d8bbe197217cc30d05f11da606d82e5016d1b8e3718769080528662b5858e942f0cf419d813304d2099c3754a158f3e1b92509c6890d59273635e86b90c22187c4e64a11818603041ba4a0f8bc617a42c644d18396134429d4a0d88e2126a505c3e1018a0f72504c109140f0c84334848e940b15ac2d64a038cc61b32500c64105f6196a4ffc1ff040221f24fec2f5050d276625a89d893f718bc36449f988de129a4fbc6630d5d27d64f9894f016d27ce14d835293c30a6c4f049f181da0caa4f7c685069127b614d80b693d715ec2cd49e98ed6100a4f3c2c3035d27962eb888093c714b433e86d893c305fc05b49df8cea129a4eec29d06ad276e1af89d706a92766100817093af1a6c35088ee932705fc4c949d58a2e1b324e9c1c506a9179e17a80b685770acc15d85e70531274608c832a939f1a5c4e6c699082d272e28182011393119425a8566938f0a3c1108290938b09dc05b49c380460c9a4e0c621137f1a6c35b49bd85f60a3a4ddc30104a20a424dcc245051926de2bb8598936b091c19449b38c32166a4d8c5fb09aa1ad24d7c3010c4219724d6c24d06020a424d5c67f069126a621a84330d69269e13d828c934b18f436b49a3896a12cc4bb88d293431a5435a47658f261d924cfc117065926761e186810951266e34486050d592666139801c932f198435749958cde166a4c9c349132319b41aa498f931221fa4c6c2730695262e4b58290931315ac2e28590930f00744c2c38f07220fca4c1c27706892606139834485f30be405b497f85220a3c110826092fb090c194497b8c421ada4bcc3f507e610b41db497788e2123a4bac61d060a25ce232865c92e313cc359471f8f3e1c7a4b7c665091d25b608b832a92d70c04184882692d309442ee828a92cf139c249496585fa0a1a4b1c24d106d258623283f492bf08340bb495d8bba0954146495b8612196a39dc7930e75256605284030e0e1e7c3b549558d2a1ada493c35f06e1247e27381e50a91240e0ee8376830f140427d8416806700cc36d863d116a171445985c3030e1b62478c4f30d5d061e31e863b0c82222433f885f11e2211c187818691e319bc12a832d0b3a166c08f84350765061e33787c3115a222418f822d124e16742cd8291051210d40378947082e02dc0c383588dcf082c05b40338066247c45b86db0c7a24d4320862d0db219f442f88af0f8622b444486e7016e240c47887f292a711c4499c4f30919240e45a812f12a6098c481887506120e0449981d100b6056a481c95501ea1f0c444890292af029403087050f361bda481c355065e0614481495582ae0774408894f82fe0d52373c8b510be22bc185837b10ea25544a787f3025e254c457812f017222ac44387c104d2099c4ab8669062e126c373810702b2009c24746e780121b8437286e30dce1bdc3838061014a06ec0ad494f861601bc4a74957817222bc45587c102a604bc19e835d014a1c1438386e30dce1bdc3728957020e055c0f488b108d612ec2b249578f86222444387c100c200240ac80e301ea240c1974955861603544a749538b5a199c19f494f916a1f0c499826304fa16b4121856b129e0a42499c8b5050e0934416822d04aa22cc2b5893292a317ec4a2c4d50d651c3e04382ce8deb1d9c327c0a50dea1c3a019c6db128a191c32789350c7a190431680330db1253e2ed88b2929b13b42a4403390be211c1878033129708b418f4033916a217c423830f0bb622cc2b585ad0066098c1434949810e0382141c237063d00ce2ed88b305060c7c11b882d0cde1f0c4568889129202dc019806912960a7400e818506a9252e1ac822b030a0072019c7c300ee00cc1674949819a0b3a4a2c6d9126a247c45b86db0c7a251445a4947844e09f24a2c85f108e0c3c18f822d0cde18b44a2865f0b5a098c1448927845a19bc180864b105a166c493494590be211c187831f045a18b435685fb0b3622cc2b582370b5a20b4131894386020a224a0c1fb041e02da49fc5fb0d6124f6184828892770e5c24749398c3a096c2cd4937861601bc14749358cfe1b62499c6050b1d24c60f48372925f0954196492d88d6158a48fc6db0c7a22d448f862d0d6e17ec30c88b30c96191c2b585ad0b1e098c1168288925707941b940d98bb60c2c14880d90cb9089611285808dd7002405286e50f3e1c1a374c0090dd61ba2494c10f0641249e11b88b2924b0c3c18f4923861e0c8248fc5c30db618f445a85c51166186435a891f0866248c2cc491f9112186448f89238cde1b62490c30f0645247e2cd859904ae0eca48ec4f909fe105a48dc00908061ba43cc876c923303d41964917882a143248ac2ed06e11bce00486f50de5244e18086549223031c487c0a505e61c143cd8746921b15ac238866a9217093419449098d3a1a7c20b4907840a07d405b49058b8a09ec45a49038486094c00e49018baa09ec14748ff873a122a47ec223054e104e209801c91f7199c19d48f9825e127247bc1350a320d7447ac49b0cd20cf2479c4db0a261522478c3290656045c08f82430039) (ReplayFast.packedGroup 6 0x24fc1674949860a080c4a44b2b845a0a2a4bac07512e92c9e58b8b27165310e42834b27959a142c58b8507087606ac592c9e105952c5e26484cb06a92b36202840d0a0d2526234894892eb135418485df052208b4566490992ea242256ccad915dd2c4e070843b010e14324bacb17060a11942ef865d0c2625d403a8b13021e04243f881870fc92c4e26a8abe92eb0c1458b85df12ea2c4c590c24f05212c4e23285df0cba10e458984af076e2c841f84b2382121f921dbc38f076d2c8632d839100b20f242da828e96272b641db83f69213242457f883c921313545898909151a2012589cb1716260c3c190830501ea043c0848b1f12820e0258fc05500a61e9c4ec87a2963b174c31e865a962711941828b11162e135442e8187151a2022484c46510621eac41584fb030e18ec484883110562c4a58dc1d106fd2c660c6850c962f0c142ef8ada962b01cc0704b138bbe2bba588c63b0c261962587c10f124525062a989411603190436d49df8cfa14b425789df0db12bf62ef885909aa2bf45804b098d46105a57ec55b104e1a8457e8923021e202c2808b08961b022c12782cc9617068c1ab4b0990f221cc087880b09f6105c583c29f06a52bf626a89510ab6209c3538b0310fe09442d08afd072e1fb4084849296070c3c5814b058cc21aaa581c6b315aa162c18f4afd89aa09442d083970866122c283846f0996131c57e44878cca121c2c84afd8d421edc43982510b420e5c1d6848b08e20d5c43d829d096619f400e8141094d156e561855b15fa1354580cac911092bf657e8aff89aa2b2257ec80315f71a9c5768ac4938b0d241a3814313892be61168af78bb6168257ac14702e52bce09f816e95e309dc1a34aef8cb6197421c85f1082d2bb60ff820d0a152ba603a817895b30e3c1c883ec92130be429886da8ab72b64561855b0cfe24243f687a30fee2ba435086d895d3154c29882f9070124264848999841a2b12484c7b710f224242a9820b15d9242643988790f6e266433f84d515d2155c2a78aed06161b7421d89090db12bb633f86db0c8202dc575c1430691266633f806906920d1c09f899895d305e40bb80f5028e2b96533887a944711c41dd849c8ab72b645618ae50612156c10683808dbb01bc070455b8ab60c2435387eb061e2ba43f5830f0fee1e8c3f8830905521b74055820f0db6159431e863b1446197421c8909082e18ac36c84cb0cfa12ec1ac8073054e251c122828a95d31fdc3f884c71446197432d84390c76105a511c5db063e08dc3fe46dd86121b742a983808dbb288c36dc6dd0cda1b6a511c641016e0c24511455b8612156c1c04ae7821e299a572c859061e2b94494880a922f102c48b4ae595b221e4439850109f6105c1878925050608b443f8ae38bb62b8630785790b352b6626a8ad90bb62b3456a822d072e2a742d04adf80aa014c0b74adb889e112432d4ad989aa2b0c56d8adf15b21ff256fc6a70a162b760ff8ac495b721fc56cc23715992b5e1cb8ad58d5e2b4e330848a95a311c424e4acf880e10442834acd93ee0c7a287c5d90b31142e28784090a150976036825c959710bc32e4ac98d121aba563c57715252b16184838095871354560c10914ed2afe4fb8320957b221442c86a112692aee0948511094d2ae62fc82a6956f095c2cd4ab584822ace14e82c495630a741154aaf845a09041278921003a03d4556c18103592aae1858073051d2aa634486cc954f021c0fe81b2954b1e6c37080088ebb1e643ae4aa385a60cea550c075051d2a7e094849c8df71e6437d4a938cf618f42db4a8b8cda2a2630f86b493b712a4255847d0a7506d617e837a82d72a4c45c81c5038e06d40e887e1114e233c54f88e315162214544816b03e2208403489db09da0ddc1b986af0a9a0b54346868b08a6115c4ac49db910a0dcc3f188a913b621bc1a489810ce203cc00e4a8d821e29de53b83209513074402d880315122a32545c1d103e607dc4108a8b10052a7e05881f911a21f8c483882110060744545c05b15122a2c42b4a9380ea2a4a3b9c77308052a4e5448857152620840f8880303a2016c5434a939526074402d8a8a953b17ec3594a9b8bf61aea54cc30f152f04241904a95861e0cfa549c07510052a4622b83e2951f17e432b4a898656074402d8a8910052a365438856951704040ae4a8981ea0572543c10902b92a1608d811500392a0e1ce848e950301d41f94a7f8ae215cc48d4a7d89ca123253dc661091904ae096812b0dd5296e1ce8a5a94f30c8c53bc669091929d6097833c86070eec2d742f786060bdc05b4a7383be1532383c707014929c62b585aa94df08dc4c44a6d811e0b32535c629146929a60f2837694cf11c42464a6584aa0ca2531c25b065d29862e6859a8edb1db42014a5f83ba0dca52ec4710915296e2b5858c94b315040ab4a57821229560f4815694a7043c527496f92de1642528c39d12ed293e2738a4d873a124a525c2510b3529260ab8a4782520d22522c673148717742cd4a4181ea06ca51fc08f036528f6084848e9477051c1a44a3983a20dda51bc6290d791dbe13983468ddf100c377876e946b023c167491d8ce615e448e86b494670eb42ce4a318d62197c2c74a2f853e0b3201cc257051a166c2ce843500720eca373c1f90dcd28b62bb86810786173c2de4a2b8ba2)) (q (ReplayFast.packedGroup 6 0xece1c783b280ef014c03b446d889211b20a8c05502a1053e02a814e928f0b9c4a3427d80ae09f229dc44d0a75120e1c9848287630e3c1d843b5871e0ed2112c395044916061ca85808a73113429c43c987220f221e2c391078919162278644878f0e441e34ab985d22ae2268c44d09a12b0e53d86ae95671a041e185b6955f11c4540c12f093529e61e18a80942b1c6c385c70b014924260048a150e2d1b9633f86a10dbd1b86337859e8bcf1b94004450b8d12066a240c62d0b59067628886de8337139435540cf8706033a092c4e514f1033e18080cf0fda120440581250f6e21e44398aef0336139443e8205120e27d414d86a506a2105c0ce862305950afe333858e8337033c3f6848110162bbc09287b710f221cc567822d057e17ec48482c5053a0b3444286a106aa060c0c0819b082e007421a804701aa27d2092c0cf0fda1edc43c8873030e0c6c240812510150b060a58348824b2bbc2858125011e0b0420b818306a1142e15f89090bcd120608484f3157d04960d981af008206040924249801208fc370879b0e59033e12487b710f21204285880b09e6043c59688790f6e142c40584f310e627141a48347019e035409f815f04e600741278ad7008d142e0fe850a93cf13cc59a448184921edc43c8873030e120440584f3021e2cb44f3887d068e0d244e28273027e11ac00e80830db9279e5968349028e21ec2388a7c849321641248b0f1015092642c824913cd27fe2968465095e15724f3c3010fda04243db887910e6061c18d8921045a0afc2fd8909058a179c14d890710fa27862728b0514f924260478ac28bcf27840d981af058a060c0c085f7024a105c01a843101c10afe1638a35059e0a7414f808b003a105c0c086a506a9092642c88790f6e092415f80db03e2179a15fc8790f6e092443982bf0f1f0c1c2f344818f1e1202124c7b710f221cc4f389ff03fa07c427280b705360d440ce8181058a092448449ed853a0d4a240c48113da2abc04782c115652abe59281ae93db021c55382cb022a046c4f649e78f6e21e4439818713ce2abc4f0808f09022784561c2c315670d441a98183161127860d789e10589279e0438aa701ea045408d8921003a08b4559478f8c46184c20b818313ce0d42240c2cf010e12023b5c6a306a5120616782c7146a022c14d829d053e02dc00e841702fe045409e848101e51d2e20186350ed61e7c3c7472b896a11942af455b8e961e4c39541878ab6061c5618826887701bc36e8179087600ec04a4ac395f62b0c3f34187836a061a59fc685029a0d2259dc05500ae1f8c59cc67f06992cd60878abe965b1a1457241a5803e1ba20c3c187101613545464187834a2cec0c34b13828e1292583caed016d061e0d2887910e6061c577c6a3160d10be31d86d6859b1a2435841a5885e0b340d28aed80aa015c1a24acf821229e20d2c2fd0d4e06941bc4acd8ce6167a4f6c29d0039142e4fa866d138910be28588850d12156c26a86ab0bf627b443a896b0d4e2b345678b170a0e102c217843b15de196416585d305d219124f6c55b12d6135428588850d121aac2fd86a70f6e2b3458b8507087628d41168b2d14f227b408487ec8a171edc353850a944f18742d0450b959a2b3c35089f506a60d5458b8307010e0a74513819f0302141c167801d085e00dc58942cd8ab60b34412830f0a1624a4402450b8ab60b34413850b040e25ac1bf44ab966a0e02166c4d5059a12ac2858aed16762a343f28811021229e42468493045a19841cb839d0d562ce440d4b3d8bb6231259dc20716152bb616684d512ea1fb2166c2cd0d4e2bb4585c30507050b3628584ab09aa21cc43c8875151a202c0c38201053e1a8c5858b2d0c260b32596c7b710e608b453c80f503560604124887f0b960e74581c4870915142e2ad84d50a162cb441a88250fce04242498397124208b4581883714fa19843558b398bf62bda59ac6a1129e0be2596c55b104e0c242ad86a7166a209a0d2c203034a2cb259bc63d0ca92cce59980a495fb15141e684988a172bf417e850a927f1f3c28884a48a1712ac57e86a7159a2cdc25e850b00aa016405787d30f46042453e846f08e21f3c25284a9098e19f429d450b8d4e142c49f8acf165a080c0438b170356141c0c08ab5087228d4127801c966f2bf43538b3595da0de257ec4ab0ab613543db885910ea21f457e87ed0212248453e822d08de198423886ab10f617ec4b586a70a162b34567893f059e0b1c04381a301160a6c14e801d016e052407941ed814a07b4599c7050f361c92593c22d12492bf62ad896b0d4e142c26a893f15fa2c9c330848b072e0e7443f8b318c3a09442d04b278d4e142c3db8acd09aa1aac2fd8b2713db069c0fe81f113da0b2a593c7b7164e2c5c0378507085e2c4a57ec5db12132c0c43f44ab8ab6242457e44a5894a19c42554b2f8d020f0c2554a85825205ca4bac109157d0afe0bf8351053a0afc54281aa8e171e4c385494986721272484c4d5121225d4598894900a601cc1828b2e966320943f38109124208b424684930cc20e5c35585fb0b1620dc2ec85a0929324244ba86a70a16252418284d50bbe2cbc02b87a3051604241168a78943718f450d8a92965f1a9c285893f165b142c5668b27033e07cc05b829b06a124fe26a80f5035229e4246822d0cc2) (ReplayFast.packedGroup 6 0x4040ab4c47877616aa622c3a70de61d7a621c5170a89310611b8326987f077c0ab4c3d8c321adc4c286730b31305660a86d4987715dc2de4c398d362f324d9c5db136530de1ae8c3583b20dca619c2eb0dad30b61738c2c986308ec1914c2f83020d52616c227054d28761858a1c98570c3c1af833c98530e5c1f74c27877a30963a8876c9847071c0a74c2188ca0fda60fc6630d95307623b84791235306e18a83170bcd10be351867f085d30663448c1786be1b3260ac62d0b55304e28b86c898231634332848a981f13743574c0d84be1e22605c80513a21e22604c8090242203a603c119065d30162f4866a980713cc5644c0187ce194a5ffc4e50d5d2f9e45f8be697fb15dc49c4bfb88ea123a5fcc08703652fde0db81c10a912fd62b6858c97e719942d74bf18c761a7436a4bef8eda15bc3744bed8f4a20344ac460b8c161e36201878c97d711cc24546318c621b2a5f4c7e1114e25625f3c7d1112e25625f2c1e706ed2f8e40c8119024200725f0c441088a15125efc38b070e122a5eec9cf0f612f6e5bf8ba112b12f6641787a91052256249dc0f512752f5e461889b0faa25625eac47d0cf1017602e815c97a7079c37844298af60e52159c2b5056610a403e4bd18116011a21ec08f08792f3e466801b002200644154b478d321a5c3fb8011168d2f3630c86b497971a5c34c8b5296b318645ac4bc98c3e2d4a5e3c4610ac52d66462861f003600445ac4bc58c3221425e1c2630b592f062328562977f186440d4bbd86ce0d943834bbb91321db25dcc1bf02ad2d1e3fb86970d322d1a5dbcb99091a1dfe5d3877e976b046409087f09767135c2a44bb1809a012c0ad4baf883a106c2494bad87260e5433c4bab888211142a54ba9884a124a5d3c48d0846123a3bfc6ef0efe13da3bdcb990e0a1c2c3bd87870a4211c44bb848d084613da5d2c0310bce1cda5d1cb990a412e861c58387091d2e7e31386ba973b1e0c2904b9b83ae07040ab4b9988e613042464b978a2e04ea5cac47108ea242409d4b93837206ec3664b91888e11143644b8f87160e343354b8d84b20cc25c5c12902ad2e2623984d709192e1e1d4850e970b016c0ae4b838d2e185435d4b5390f22d4a5a2c01116892e06230865c96ff0134025815896fb146c09d4b7b86c20d8c3784b7988b21b8c3ba4b778c4a18545aac84b16a92dd6075815096e707a40ee881896e3218c00d80110032203a5b7c4e709192db61ce859096d71bcc5b4c4d709c61dca5b3c45708a62d725b2c6f116c71d441df4b618ad616ba5afc6210d792d7628a851b12b12d6e418861f169b00445a64b5980321e625abc47509192d5600d801900221e9a5a9c01b003200443dd4b51814a1e5431a4b4f824206ca5a6c01900361e225a5c22d06512d2633b84a2968f006c00c87f0968b006c00c879a93f314444fc4b438a221b6237ac4430dea0f025a0c59d0b3610d41d94b358cf6190c2db4b2d912e22fc3e886ea964b11ac2b34b0988d6197257dc68915520dcc1b886af0376130429080c715b3193c3c549e9853a0904139822b0cde0d1a4a3c29d0ed6006a454caef0031229635284d2914312942538681078d2276038846901c1226618883130dd12256352818906a922463508352911f01940704889861e0cf2439c30f067516ee2dd866f0b7d06260c4841090bb0a6c14e8771016d024601f8090908b2a94374872d0eda180c11f401d8fa60072415c7df10891fc63d187f0901f1ecc41547bb8f6e203a3d3c7af0f751e7e3e7879e8f3b1f6c3ce479b8f4e1e6a3ccc7d70f311e4e3f187928f131eac3c447818f861e0220bc7cb082d1d8e3e487628eb301243ac439180b20e421c2c7bd07091efe02b89468793112c1e443c588960f121e3c44b078d1dc63e587708783110c1e043bf88860efa1dec44307790f061c483c0877f0e241df43bd87120ef220bc7bf082d006e00d84168023004420b40198032105a00ec89900392116452801c8fe31fc400e482b90ba0072407c87300391eee422801c8f3f225400e479d914200723cdc80f00391e6644e801c8f2722a400e4789905600723c0c88900391dc6448801c8ec7223c00e47598f760072208c41100390e461c8801c870b0e1400e439387260072203c40700390e3e1c7801c872b0e5400e474f8eb21d3a3a2c7590e891cfe3ac873e8e6b1d6439a471d8eb21c72381c7590e051bf63ac86fc88071e2420140a58f120292004c78900111bb63c986ec8e631e4c39847398f321ce2397c7990e5d1c663cc87188e271e6438947518f321d8a349c79f0d251c463cf89e88bcf1e7c2f3470d8f3e1c42382c79b0e091c263cd87808d271e7434944038ee2100a18cc7510631029638680a48e0b1c1405246f18e120292004c6f100111bb6376800894ff2b6c56c412b809a04aa01cc01100711d2e223874a939b0e3453f4985871e27324bcc98512f1255e0258956923b0e5448e4aab8bbe2aaa517c617145d2b5e2e28a189377176c4dd495d80ea2572482c5cb120909ae027826a826f013409b426d809e09b2137c04f04dd18de223863688b3110422c43a7870e0e9a31ac4470c69149622285248a4311142904523888a148a030c04b00c1017e025805e878301441e043bf80a20efa1dec0510779116e220845a8277013409d4139809a04e23b4c44f0ed1))) (q (q (ReplayFast.packedGroup 6 0x2b5c11b8329109536b62ed830915b536ae4668da98bf6368e6d18da7889a113c36d4da59192354e2ea8d529b47284c4684da18a0a13f400d4d9f81ea248a6cec4d51b19366e331833a8e531ca40f74ab58a5a0f124a3c29d128e2ad40bf835095772aec3664d9997be03fc2f349dd954a1bda484c11101fe2424636494793ba023c4a34ab184ea2ac255ac0150f1e2ad26cbc30f14e9365635b84390d71364e00580150f01364608588989b1f189c34c86ba93bb060c35289dc9b1b04242464d8b81f22d5a6c4c69b17061aec3128b709b0f140c6bf4d8588de123260ecc1d0b55360e4e8880e8863196c21886549b030f1c2564d7f8d361ae26bec235113135ee31d86589af3172c670c39d19c135de0c181ae9aeb13942494d738c221af26b8c08b059d35be36682df0d9135b605287949ad719cc36c4d69959221b2567c22d09aa2b3a6b3c29b058935963528d6383060d523b5c5f70ed5358627e86b89abf18445b84d5d8c221ada6adc70b0e3604ea6acc8e906be21a26abc61b0c1e2f3a599cb3303dd091e123825910552ac62bf8241156130ce619834c9aab188c3098bce914b060c4524bb797422eda499c103126530761c48c1c972b0e2c5ca4c798cfe31e244ac0131129354e225844f0b75349e2728ac88ef711143bd4bb7888a2eda613c3871a4d2d9e2228b6696bb11145ae4c1d888a309a525c5cd14952fb61c58c1c972b01345ca4be9919e2fa212ec81317d900e612e803882d703540b54cf18ba233c265bc623196d286e33d8a1a981f1a346074a5b8b8e296a68cc5dd1a3134562ee8d149aa319fc5784caf8cfa32ba530c57714c12e1e30d8b868deb014437a4b5b8c422d6a698c6851a6132ee2e98cba996b186465a4bb5823a2ed259ac57d16692d364188b4c99df1a8c6774091886e02421e4c05907910f1e02c83c69a9f19b461788fd06a535360d981ad011606043c94d3d91a2004469e4d4b896a30826a4c0f502e9351e3378b409a8b047c6824d43853e0d5a0b5c16b042530fe0978c3e9a830e8411d85909a7f193c3c585229a7b234400d80190f2534ee4e8897d1a121e4a44ac017001a2252627cc4f093930ee13d8683187534e60848a829a6f1a140784c278a2e1454613425d8bba097261dc5d1187534d626a8a4c878b01641e24d33967e02da5e1cbc3068d16e62bf82750b712d862e38b609a6311fc0a584ac96db171c2b58b6c9a5f115c0f5854c9a5b115c2a54d2b830206c2694c5c7060715ac1814d2787360e8448d4d258a2e275433084989a471a243644d218d421b5a68fc24304a60e4a68ec05500ae0d2a68dc4ed0d652fce5f9849c9a3301b41d683f082a308bc37440f181e2054210dc56b0d12256437885fd0c5e17bc39c85b3043609aa68bc3610c661b2a68ac06d1a27095c1484435886a1972688c4e70a91343e2fd8a129a1b090c12987929a172744684897d003934260908d049a0f1a6c1aa4d0584a60cc2681c80913a20ca419582431811340626a86b899ff10d41db4cfd8c5a16ea67dc3a512ad33e61e183f28d6313cc30286b099ef190436b4bbd977a1c1c28d86cc959b113c22686d4930b01cc14841c98c32261456686b682a307240a84cf58a5233ce34f86d899e315dc12b8245072216f25a2c6630d61205640a8b448b7f1a042eb83c30b7d33be34d86a5179d33b634f867d17a933ae125832899d3105c00c801b07260e443cf852d0cfa12b425184b1029d339e53d86aa99cb1a2c2fe86ac99c708dc63d4ce1891e19942c64cdf861e0a0a66ec4db0a2a152266dc227050d2fbe2b68bee99b32afc119823b01f62112643c39d09e62b52270c4e1190d31de193831f01f6042c331831113ee1ba435684e109ea31da66bc2370c0a0c7c33186ac99ab135435e4cd389ce2a32668c0c31449333e0a18176999b05e40e3817499970b5c16985ac999309ec3418346998f0e745034a938baa2a4a662c0750521269633d89a4998708cc11d88990bce330607d8320997f0c7c3338590997b08cc3744cb58b9a26da5fec5cd17f92a262828a888407080c65a4cbb8c7215f45594cb98c7215f42dc4cb7860228d265ac1f3016d292e2bb861d149532ce0ff8382996307440ab4ac78b9a2b1a657c52d0da932b631e867b0dad32ae06280c10a9532a632c86db08d614c405b4ca78bbe196a652c5df14fd328e03983f0960b2c142454ca1842e0c7a64fc68b0c021ab264ec1e906ed326e2728974932f13944cb8a7c993308cc18f4c978f06148a64ac52d094619d436c4c9389ca1522648c6690939323e0978a22991b03e408385e69917106c4ac4c8989b2321e34686ae990b1abc356842709b21db2641c37106ee30dc1ad81eb12b132060f5837698ff0e741ee4c158a22305263ec7070de2179c44c80f7064131ee15f831e98f3071c1a44c6798ce163263bc5fd0ed931d613185b298e70d841b1895898e300d4020828c929b077c4a64c6f84c616c2636c0e5026d31ae0948ad098d31c6409b4c678cbe1ac2632c5eb0cd5318e09481d102ed318635d86730b35317e25484a3039a03ac0a74c5d88660eda4edcb3f13b5316e38286ff00f931563478c5498b311c424c4c5794060cea62ac69112b1314e08e832a98a30bb41434c4f8cca16aa626c12f14ea19a424d4c4b872e18642d042e58cba194c17286449893) (ReplayFast.packedGroup 6 0x207471fc3bb102138f60268051093d38ee669881d1c5e201271cc84d19a6205a71bc66d1c1938d634d835506a6060c1528a89003538ce62a870b174e1c6c6364e2f986a03a438d8719080a38ba718c2f106ed38be61a86cf06e618cc0f5870a9c5b0d1417383529b9f014c6e74e2b8c3e2d52521c6191485089e1a6822706a538a63fb88d89c4f0dcc0f28e109c4b045c08f8e2392561e6a710c69b0656045c08f8bac9c3f139c5734d2d82361e9a0f1c1e31a5938760ea81e10de133061898cc0986b0d8c61a40e998da04dc07483209c37145c62c4b6588862d92692c3891a4a224a70cc04d00a22b443e64e178a2e27546928a5d0a8a1a3c34883bf0836309270ac313026d384e347876c9c23349c40f47cb8f960c7a707c4331c09383631086ba9c17141404681b296070e745818a4c9c130e7c2454e0783b21522702ccb50c320ecc0228a609c07349c48f881e9c0335bc3a586c89bff045408d882a9bfb045408d879e9bf706cc0238505076134c623f814b01e613446984037806e01141f84df9830203ca6fbc3e11416017a6fac0430b393786008801b1bc137ce28280109be3046c03181fd02e111b630c846c9bdf11a458e4ded81ea12326f5c6a1185d37a621985069bcf09ec1a24209841207dc05b49138baa244a6f2c69f0a661b52236c5770b9a32d455986530caa26a406f846c97a301a408d8bd09bc70ea42ce4de180321fc26efc7c1110e22ac4598cbd0de137760fe80b69bb7004400c801b0f3132060088c809bb328744804dd7958e186465a83c507ce369a6eacd1d138926e613989b89ba718b428886da9ba301c46e64dcf80e202da6e6c1fd02f133f613183b919f9372e34a86d48c870bb414445c18baa18f42dd457d8c8615f42e04dc989fa14145b842ff85fe18a4387459f8c2a167a6e3c277016d371623f86789b8712bc2b24dbb89fe36ea6e0c0110032006c3cf4dbf8032004400d801c9b7b006400d80110f3936ee31289a09b7318f46574dad88ca369e31e85d30ca5368600d8780979318445e445378db21b5c29b8d918c8202da69bc3c7094534ce483856099f3237452d88de99d3238c281882099b717ec3874ca984c60d1264cc39707c9321e34e8bce91f323e429240ad815a36824a3c0ad128d072605681c8990302b46744c3d815a34ca4edc0ad13b52cf60568ca8840702b41014b07815a30f250ec0ad143900460568010803302b400c48a9815a22a217bc0ad05ed006e056801a928302b44a044ab815a12aa4e2c0ad138928ee0568b068f1f02b43c742f9815a0be248ec0ad12391b9e05686e693eb02b44fa40b7815a02da483c0ad120d28ae03683ab19f123460568b170032004420b8bac919b33c451544cf899e19e2464c47d114910762a4841d0a9523061cb83f0917b098c0948344915b0f3c2d542fd85fa033a446c0090e6608f243cc3bb09311bae10b86ea90c7022c0d8484b89ea1aca418c3471a6e0d123fbc51714191f2e6c883268f8f32343bd47718116046c0d946e58d361aea2afc11f0661113e08e8330889b04a424f444984aa26ca05ac13f069502b605680b50892113c329444b8d0a28ea206c5030d7902b6056840c887f0d7c495440f81962562206c8cd016a26fa202cb7b01670bc464040ad8dca212c056883119ae2cf2056c8790dca212c64388c1015a02cc0888326816708ec59e40ad9b4e234450984270d121dc443184d51b7214f42e180b5111a1f2c3e3844b081a02cc056840f089a10142af8321064e199c1888313113208b400487910e7a10fc20084e1098220546b786c90c6a09ac16382cf0bbe16bc04588ad0776217469888bc887f1e14344888d087e336a2afcda711a2284c21384d5055222343e3843f081a103c224844d080a043c07f810909ba20543fb82010abe12c445e88c90eda182c44c8c990dd1336e3b685e311921b2c36483630a41230664384e51181321e6d38ac911a11b9643c86e50ee2218a5a4cb490b812316371874705e51dc644687c7087e369c468868906be249c36686cb14262b241b985e305ae109c2608b93018e2562372c0b5081a103c20285db0bbe231445686e511a236b44cd8831049a0cb43b88c8710291dc612680ad023a046409080770ee2336c16348c98b8617942f185fd118a17642e688ad188e23226dcc449089a0bb41bb81d10ac536de0f5864e9b6b13946d9c39d15a91b96226844f0dc936b62ed83011b5a231243cc0b50892113c43c83090cb136be11683309ae3093c6b84dad933620c26d4c24d0661368e24b85ae9aa7145c58d8548992b0e742ca4adb825212b2566c67d192927c61168ad6816b02d420686211b52355213fc2f112b102d641880b5081e1124202844f04fe21e41848dad0cb623146d7862a84ff354c05a85fb081a103c13f88c516b2368c6ab427f906217ec20784050b0618ac4f8827f15b6212a4f8c8d1159a19ec4f84adb846e2b5c46485d504f62b6c43182ed124d09fe13f8daf8baa27c64f888c884ff2b6c13f83289b570c3c1af833a9aa720c46a98daa9b4b1c4417782f10e0d354e6a988c9016a103420789f116b12b3634a8acc93e317ec6d8884b0652090c34d856b0b8a369442583570652094c4f887709b4b08dc2c740b5881a02d42078dab0c422d6c5ac82a7185a088c6d78da49b6308dc56b4daf8bf6)) (q (ReplayFast.packedGroup 6 0x4a444e4e7980ea3a542ee89b9130e046c6668e789d2b04fc08a81749d1300f41e389db1d123a4e46a88e51d2322cc747c5171d1b17241dd844c9d1709442ed89bb196e289c03483b29d1300f42ed8af10d3634744a780b7143a01bc0fe89c7052205dc12b813f175932a67208e1a889b11346544e8788d20fd24edc14713b53a160df849a9d07123c246839d09aa2f344284e8188e22bf452e4dcd817227d24fdc44b13ea27ec6e64e4782fe391a73ec0f5023a202c2738a669ceb05d40b98e2d01aa02da4fdc9f5128e018c3cf48f383ca145c1bb8c3506e6152c20e88f313f539863448517159213a426c8d171a4630d4317895903d60ddc686c0cb0a952ece693888296df39842a541978a2a2eca01ec03d0896236c4718e7510ae11c40cb80f5023a2dbc4104197807a39d442b8197027e1086686832c832f00f473a8857199223b422588e3096e01d41e588db119e229c0b781d118a6208427383490ce20cb4116824d04aa343441e88e901e605ec0e282130172065c56b854d11e610842ff8b7888f311e4072849c9ceb00f44718cc908960f2466984b7104239d40b1811b022a26043c94e7580ea397c0a18e75068639f273fc2410f1e0a1a73ec7e31cef177c50e828e9ceb01d472f813f1cea1dbc3c94e758fc6177c0a18075143a0a4401b84691389397e72b816f0abf07c46e341698f2634342af40bf84ee0a1a01ec03d017e05a409f81631a632cb41964169817e00f4664816900ea34c408b811f165a00741398e5e9a630cac05f4b2d8486094c00e4169878e12dc342898d02d2268e08b875f823e00720b4cd311a0a007205fc03d10fa1f4444b88bf1992237c427875f0252051c09f814302d2234c73a8471141a147428f8e771032043c6608321064e268c33183110062345c3748b2d0e4238740be8377017e064273bc2230fa6170c2e288dd137239e400e422390fa1f4c19981531cee0074139876f0cda088c50e82868447088c1a94e7b86e60dc406382ef166539de0c687d30fa2225c00f8e7706c21b1c3628e7911ba15ac33585ad06220c4c71d4e79943a345273bc7d1117e0dcc1b882ed018e345459988dd0ad6332a73ac8d3109e1f4c45885c90776127433486650b5e098c50e894b050d1d7e3e88897117e237c199844b11a639d407a84b70796268c238848d174e260468888191982137c19083270cc6199c18880311a2e1ba437985e70eda1d7c39b862f074e09ac2e285ac9a23046c6884e7591a61f4c3e88897117e12dc03a816f08e207444c1840f1032043c546837713460c841938ba709be0bb40188667113208b41a282910eda098c2e1862f0b59103e72b840e98df1b1c63783449c77179c39b826a9a23045400e403d807a38ec688813f02c60cb4739c24304a61eea688ce3b007a27bc43d84b708e2344407a811d16de202a688c0750a2e05bc0e88c531a22202a71dc03d1c7604a40a3813f02c639c63fb8e6f865a39b612182530f3d38ee01e89ef1c76145c735c32b12fa045c08f879e9c77314c195897d022e047c48f879a807b00f471d8517089621ea71dc03d1c7604a40a38a0d10f538ee01e88411c76202c2258e6a995312643328ca90b5d39ae70f887a9c7700f422584b700ea26041a282770f6e1d343dd81151c751d36034811b1c75103e0f880b6834b224c3e687cb045a0a1c13182730b5a1e7c2b981a483c7103c42987d9113e231c45a88d7103a07946608377093630d41b981e30cd20d845bd80a506420c7c3a6810b02a20bca207ce4d19ba38f424d849f0cc211dc2218e410d9a1b2468b81e506c618bc1bb854b083a103a66ec8af102e07940f18c3506e60d8466e49fb86c2032c62a89fb12b1337620e8bab0f9a205c62a864f19ba1b2431787729caf01bc0fe816e8c67349c475403d807a395c2598e651cce145c3198e6982522832733cd2711b139967088cd31cc7349c42a46338c6601d44c18981034238ee0b78a3b83e23772319cd270fbd06866938dfe807b06840948e57096600f43fb8e38807b395c0d08055027e050c259812902ce227433681630c66145c705803d147518ce3198a0d016e382e1aa835303060a841518dc11c161e7a719c7f711ad227644e851715e200f405b489d8c662bc405b4633941a00f603a85df143a22744e38291007a1e7a0d0c3491cae01d42598cc90666054c0d08e391cb2145c238863306c623140e881eb03ca05bc40387a5102603d45bd83210e320c4c09b849a918b38e428b88c51a22201a462c4710a2e334c3d288130936152471d84d51c6d18ce2388517118a07640f581e5101a1e94409849b0d9a1b3c3198e32918b11c428b85490a96139c4628e6181960dd20d0c3491cae01d41a2866d132630bc6e381fd02de046c336805704e6104c1a98355185a068471b4e5f8bbe0a32717c333130602dc009800b002a01243e4879f0f4e145c238854909aa38dc24d8e2f0f11371e5768dc70689231628b8807101a1e94409849b0d9a1b3c1ba841d1c5e1a3c3488633118939761b9854114052d763658d170c5e2d7272dc65f0d8216b272cc85319a6207272bc44b096d395612f824b0039394e2a083729ca318743c782ce9c9f03240f64e4d87120e2c44985170931392e388871701d1392662a866a9c8f07c40d54df389fa37ca722c0c11665390e2828d3c9c83) (ReplayFast.packedGroup 6 0x179c60d8475067a03942464421906e0e74416434b8cd61b0c2d64343830230bc33a80f2860716a436741a19a4e21b20b5c25f101d059623f8df881d308dc65f403d81d2238c01e81650686208427381a100ea05ac45c83030896236c23883bb091a2b4407a8a84834303a40b288e306862084273844b11b611c46f680e902ca215c01e81a08687314c42b4303999223b20d0c89d0841059666480e911c6334c41087e3119e1f8401e833302a623b422588db08e2059402d8075117217241dd849915a20f8c28c81290a7e115c24680f518da05cc38d840f05a21c2a0b2c0e9007a22144718cd31042112c46d847111da3a540b284d509ca23bc34d81a101ea046c3c989e9107a2f3462088e883431f8c72f8179199a04a40e881fd093a02dc1dd82771172177c14782ed06ed05962388a5d091a03d41cb817502f204a40e8849d0a9a0ee41e6845107de22e2074ccc902ca21f401e888101d201d443a83c71d1e21ec34289da81d3059443e80e9007a22740d086851a8a21ec3dd82431cfa0cb20d0c03d01d20594440887d0f6e112c1e4887b0a2e3a340d0887482cb33240b280e9060625b4342807500d2016c47986331d260d2c1a1897d0f390d2e4578e6d06960cb2479c66f00ea1d7a181ce97007a059403a83c713b6016c0748a65060618ce46f88b111a623742e283bb073a0f82181c07500d223cc181876f0f390c0e28b8e8d0f020c0c319898c91e701a43cf898d02c239ba0b2ccc902c90d2e07a811d149e205a0b2c03d01d205941a58685079235142ef88c5913a0fcc4bc895d13720eb402b838e8697059401e80e91a3a112c1e481a19d32177c394897904a60a420b2c03d01d222740b281a1165a0ca2181c11d0695068633781a10a2e1d7c1a188e5060622d21a1c517123e314c1a1475f84aa176c196811f16810686342889d1cda068419688d5023e176c6a34165878e00f4074889d13b6059446f88b111a60eec568812902ea26343af4165807a0f1c4ed8d1d02ca03a20d0c8d70b8a15ac0d04165913a05943948291138e094c12a8e6d0f3a1e6474d8780913b045c09f81748e532bac50e41658bb6059447288d7116a145c181c39d141a25dc0948d4882cb176c2e181650ad6068428b872906060d2e48f881086070c0c0a1889c86070d2c1318302913b28746948263050e08b45b64729823a3a540ba8633825239c20d0c8af073a164411681a1102e088e48c8a4e8343047474a8e6e82cb3a4446a40e99992059442780e91032237c43e87d1112e22fc1998cc1021e2a34190832709e2137c33186670cd20c4468b848f00622a94379800911321cb43b9873d1c3a18bc135837706e616b45bd85c505e208fa074c03d0896059446988df109e1f4c23886330a3e03a40d08e7911b906862e280750342050c74a822281d300f40b2887d109e18cc28f8471031a0ccc0a988b10b920eec24e812918de068402d83e306e603a406487190e5118ce7468a0d116204a403a81a182ea2604688416582ca2ecc66481a08abf349c41541a182ca39940b2844b007a157c029806f00ea18cc0948983016e07c40b989810341157e0b2844b1cce157c09487f68c67399c28b8e331d1a22722afc1650c6600f42af80151bb918ce0b2844b007a399c28b86331c9a3a3471e889d00ea23140948e29093e110c73048c5931a157a44ecd27116d157e0d0817482cb05946648841007a2204225887b0abe387c405455f8a2e39a428b8e8d10ea01d40bb81fd0abd078e13d86830ba233c44d34165999205920d2c5df051d05960d2868502ca078c03a8e390a2e00f41998153118a318c5064343902239042e4844c83c738e428b8e5903c601346548e4d03ca2eac4794165834a2274342816500ea00f41a18e3302521f6c6ee434382ca01d43368e2d129e01541a18e7682cb1a14336803d02ca235c45a839d1c6625dc094899301ea39d44fdc05302e905964fd8517141a04a40b28e2c93f71a1474e866d007a22bc0b2839d1d2a38b45378055128e37f44fd489d834a1a141e4803d1c1601d474a8ea1007a01d474a86850cda19bc717889c9d4323942ee83f313720eb43ce4e2f8a2e01d47174e9f956e0ecc2cc4e0b834a1a143368e0b11ca235c45a85171d0213545e64e0b9d3e059603780530d0a19b44a780b7130604a409f816102ca1fdc7054e9f8d0a19b4337803d1d2a227428b8e2f941a04a4716c03d02ee07f40e886850cda054c4a78e2e9bbb19b44a781771c5a377244ec8d5179a13f42828dc10c2a176c55b89b90f3d06960d2889d1d3d3a1e2ef8e869d3f38e428b8cdd948e283244ec1a5028e00f41a58263113a276c1dc8e590ad617142d741a5834a227468e803d08960f2403a858315e21a6c4a780b71ba2046c2ef8978834b347401e83c713b6069401e8d1d19b929be46b8a6f10653a764298847109a3a6e2e283bb0a2e113266ecaf10d36253c05b806f03fa3a540bc811b0ede2eb244ecd1d007a227466e844b07923a6447288c30faa226c40d88f311a93a6603a85dd13720fcc1d689871d2f04fc1a44e899036334c4284cdd9a3a00f41e389db034b069428b8a4703c5069642688af11ae22ec3e68893102e172453481e519820bb41b98cdd0d8e27141a480b900de04fc0d28b7a913b347401e8e8900ea3a542258af10d36253c05b81fd02ee)))) (q (q (q (ReplayFast.packedGroup 6 0xcec3348315062e122c246802f15212fee0f58d2f06ea0bc4416470d94221c3424686611c2e1b2c38d82dd0e151c3650880e502721c5c38d870d0e16044c16e802f18dd2f461af8a11092a0d0419e86630cd20c5450186cb0a360b740a9869b179a13545ef8d11091a33c4423440f84aa095c12281650f4d0fae12780690116011c005840f11390c0e1818aa702a60fac43b87b517a212dc43d80750a2e387c70d8a0d1016279409a8365150a13544a38e090f76093c08d808b0f1a011c517818307562d4a5e8c7b510e221dc154830f02a612542598875063e08b450b887f073a294c119823b10162ef40048a910e7a222419f836504da251c7048a5b0f7617ec045896b059d2ef607f8bfa95231bcc37685e70e3604e404f809717ee2ef43478b68942f189c4fe880b021e259c1cb8af693fb189c128832309fa14145a985438af226ca1f5c543096e01d41e58aa706be0c3c4e783031a4a36ac50882630a7e285c4908c2513fa0c6c71c83eb128e37f250bcdab04c60d7c5088d2507960c3c4e780f502220fac4fece2f11e623dc0f58a1687d701d418d8e39128e38243cf824f0116011c1f5828c8a7f177429f440f881e0ec417a8a6a8a8712cc24a8aa70606054c6698c2b1b5604a4131859f124a30942a1881113fa251c704811b0f01150e1168dab18560d7c154831b02a6150c54880e301fe11d42478397073a3a244a38bd10f31150e1c4838711362f7c2e583730a860f72612c31b003e08ec74489471c121e62548c21706be284463187310012172c399823e9423111c22286ce93fb20444a38e091b261e04034824f113a27f4207473186be318c321809f012e146c0ec8bf7182e0dd434782f30e9e2da2321c1390e2e1c6c38c85e70eca099413383c10de22844548459f9b5630ac154830f0b06249410b8321186e044407f8139047e1cc438d43238bb63182181caa7061e054c181864310ee21c43da859f096e21ec1e585171c3e386c5068135026633f443f8237064604444f28365150a138c26b848917de26242c983bf0bfe30924f2c51710e61b3c64c85a913c933f628b8a0d026a387c70d87b510ee177464c836515d62a1264cc51710e61b3c67e85a91101167e3da887110ee12cc43a845710fe08dc2e5839d124232542c88b03022203fc30384d717dd115e736869b06ca0d9c3da887110ee0c3c5958cd306420c7c19f880b022203fc116822f15d600243748bcd0e7a1bc427e850504da115c5a985c90a9a15e42cf80c1193139b64388877061e2224595887f046e38161ce8b50965712543da887102a60c8418f811101fe08bc376871b02722bac5fb46438c8612dc03a85df0a7d190e24a81530c8620be1af830f06e60c840ec811101fe318c6158925027208bc11b87171136179a321c5db06be24941168dab06e2098c321453f86be36ac1b8892504c60bb45954303954e054c413835f1b560c0c259882d104e0d7c6d58303092a334c402882f10521a6c6158cb9106e10845a882331ac214fa65cc82d104e334c402882f0f5220a434d8dab185636dc5e6851b09aa14145ab8d2f02721c6c38582691c0a20e2181c4b710660f2c28b8e1b060623ca29fc49504c620bc3d488270a7e20e43408a890baa32e45a6453f84d2296c4d8853e96a3172c5a84e69849e09044074c3584a22652553c03d154e397a450c11708fe05040ba807511412a9e01e87b319a630d44048825128e3824407824f0236022c5178dc903662a9c0f88e61016d39960b3840f1cc30bd46b34e5f907e25f41958d45022e203a61ac85910c2216c3d88cd3101230d434d8e5906c230bc72f8d59046e0c7c193831106260444059c5e701661c1a72fcbcd1b9215e430a85db13662adc122880e9cb330d41b8837305de0bc437887071cb2138c2a08c550d99396653b81111b32393e44c822f063d38ce3088dbe95772aec4444e2f8a2e0d7c60b86630cc21a3c348833b11ee1264367854b05ba16a422ac6350e961e5c22a864e9c5b0eb42d04e1788e211d409c4b5781fe2d5a4eec9dd00bd382e187866b1b5609a462a4cfd90e6386c67e86ce9c131a6c6174dfb8c222d6a6a1c1811a860062575c4d509ca2baa6fcc51b1bda307e16982d7183e0cea6f6c0cb121d36de1af8c630d9e111c6db460d8ad6171428a8989073a0e8c60e86cb16ba18bc3068de983d637761788374983b1a3c3608c1c9b6f0d7c3668a030d9e1a1c330868f0d220cec5e682dd09aa15142a4848b083632a43b94d4992f201141f94c278cc6199c18a8317057e1b2c2c885e3184d2d261e18b2f02522d22688cc631a5e14fc383833d183619a47044d0d8496097c3ce4b498d020d0419e82630cc6280c36585110c5a2d22431cb2f09a20d523c6c11b10c5183656b898907461e343064165822a0592678c0f5065532a60ec8db684b7096c1944c6f95a61b2a631c04d009e0d020b5c24b02d52d464c488fa95d730e44414a858a92393c2a2416582820592537c6ed0e2a044a29fcd2f17ee1c1c378853f0e32000409c49db81922cca4c9c22d0b2126060638d0c91f70e742ca8b030b22109c26b865f0ada15bc47d876d0d960b7439c826c91e712546928e1b13aa110c1df868f0d22385c3b084e30e2122760458dfa8d87305c50186cf0d1e2f742238b508c67022c0d981ab008e132c6f4453f97be) (ReplayFast.packedGroup 6 0x68421f8b0f0a85059e5d981a102ce0ec425984568abf398c126833101ea045c08e811f0f36207c4088ceb09ca293440d44579c22398c08e83311cc60954116835f1a4e284445188b71c0a239a0b3ce1106ea0ec414b800b00d2046c045824f1cca059a1d8c4b7079623cc73341679c220dd40b3829686eb0d7c69388a30fba232c72c883a852f05944a3855e82cf093c3194133830613f43c6413183a207c41ba80b705da359a000c0010a860004553830f0f6a21c443b815302620d9c1b281670a2e11c470f8a0d1c3604cc54283b109c6135c575882710fe190c11b8bef124219ac244868f131216443b685cb16c5059e0008aa702ce04c41b28367061e1ed4438887702a6115c41383b109ce043c5ab892112ce2e24246822d006219843328a1710fe08cc1d1858b15221bcc37485e7067e1dcc3a08737052e09b431785ee87631a6c4f6880b185e27f43dd83b109aa38321d8c24f00d2202c08d808b008e0e5c517869b0f6a21dc0a98a850916144423783b107562d4c0c184fd09a50ec612780690236022c0238cb70761115e669887b02621a6c18787b510e221dc0a9880b08ae21fc32182371242183407f848909aa138c26b8bef1536164a306c23710f60d941b3830f0f6a21dc54285110d8e1b143618265067e21d4094860c88af0c3c5e6845709fa141418f887516a608b42ee85790c2a166a361cb5710f60c3c3da88710c8608dc13288750d861bcc2f387670e6e0ef42e8826c8d87099c10e88810cd61a041e1846f094518362528b2f077222042e8c5c514e109962e58b0282631ed4438887702a621cc44481310a2e387c70d89d5026a1b3c4f28c990b521a3c16e88750b86220454285d116d221fc39f88fb042e09b2098c88910e61ed4438887702a604c4132860d09ce043c5ab892112ce00c4548460d904e0c3c3da887110ee202c4fe887f0c860c0c5484265861e3282098c87b11120c3c595828310fd00065538001007a0c6c0a982650262139c29fc96d12fa314c3cd832384a60ca2098c35f18c604c444e882f12561c32132cc5318dd04c6207838714b90006553835f02ce1a9c01e815304ca210c207884d02620aa429f84d509ce38dc403832310a23974426884910861eb41af833b067a04a43618b690e3a1cd443181391c2e001c00080e5047a123c1ce88470e9e14443068a6a8e9f1b3c16e874e90c7027c28d874e8d871a3c2b68c1713f219aa29fc2a91092210c3d6835f113a14fc428859f0cc60c5c36588f703ca218a2cfc35f105e227419d870d03ca0dd42cf854c8a7f227415488490f5a0d7c191880703ca0dd4431854d0d96167c6cd440f86be145c3618c5682630d7c4118de91092210c3d6815317a2103c2718a1510a22aec19d833d0a7e039423a8131091e0e5c5a488530bae29e25a4c56b04d2392229fc495104621243d6835f0a7d2aee42187ad06be198c5018b5d0a2229ae5a48852942b0d7c7298db6881f12541af88231bd224ac42187ad02a62274386831711ee103c428470d86761c3419e48f78cd20c54246848b074a29ba207cbd1092a0d7c5fd882310921eb40a985dd0a7e0cf420786691896122a44ec51b1c0d218e1ba854d05ae37b22cfc2d31bd914fe1b88c3705e20bbc50a8138860703fc1904265954e0d7c0b3803d02a6318c6158dab142204a41818d251cb21b0c4198e39128e38242cf853f1bfa1e7c1328069049e022c26a8171145e06c40e8818306ea00441768a6a8d870d7c5088c630a2e38bc47988f71c361b3c0f583bb05ba1b0a3a7ca1116d21d3c654837513020bca181c495154e0d7c0b381530606167c29f826509aa38dc70686750d0e2aea132c35f142236ac6158c6317be2d5c5fb813915221c6c132870b105f07ac1ba87318196153229fc111184a2482181c495154e30ac094835f142236ac631830f02ce054c18183cb00ea14fc417883710521a6c43188390b8a15ac1338643152203fc23a8131174e382c33581eb183a2dba321c11118610c0e1af8a111b5630ac181882f106e1084414882d0b962ef45a8823b0e610c0e18184d506be2844631830f19722f3472c8687171d0c0e1af8a111b5630ac6318bdf16ae2fdc72c882d197220dc2e58a4d0222190a0b3c30302ce150e42083eb92fa25b46a287ba82cf309c553835f0606059c25b83cb11e6213467e824d136a31820b3cc2712162a9c1af8a1118c6309c154830302ce201c0f284e7123e0dd46fc854c82cf12cc181884710862a9c1af8a11184e0c8c428839d16a208b42a18069023622740b383ea8a87251c70487a68647189c128832309fa14142a18b54984f2a9c1818c27096e0f2c1af88f3109a33f4495881699fb04744e88e6e91e70d7c28b88f31c361b3c50185a90675309e553830309662f461af8bd1184e2fec4be832904a60cac08b8e2298df3514334897d065603d408b848d09ce1e6a613c49506be054c6138c531422318c4218823108e21441ce8b51046208e4548847501ca123a613c15318a60d7c1a0833d0cc61b2c16e8a030a36145418a86671422318c4218823108e214461385cb1a220e742c68a0f09c60abc6414c27908e21442e58c2697a30d7c5e88bfb04aa25f4630ce2506612fee495880697a312540a9818d17a2103c5fd84d5179a0c8c34c832916ed2fee1af8a1118c62f7c5fb8bfb0e1a)) (q (ReplayFast.packedGroup 6 0x1a6c1aa8aef05fd00ae0f4810309ce064c4b3802b105d0bfe34d87af030627d417f8b5485870b0c1a849818062124a3b2c765103d23ce5a5840e905f07a43c6477f807e0eca39cc04d1ab5103e35f836b081d15d630e865c897311fc0a584a6881f000420280211cc615d41af84b90552103c69387df10da1ce446c8e290a2e04a4701834913060ca46a7804106551ce634283490ede04a40a58a55105603d468244b98e72349c41d84b9049a139c40f8331128e04643b2c12110551ce640087e7180609343f285938662251c5da45759262103a25cc1e91762295a036c505105d0086010806d1a0e0cac19480ed16590f7e330848e87a325f45f1832a87831dfc53d42958d0a2922010c9f911e607a45d883c1052a138c27384d506c20d8c0f48bab193a0bc438286ff07be057401083d087bf041c03e83d18d360d4c35d82930bf60ae2010c02118b50a561e088f313f207a45d88e3103d2152436385170a9a2eac6c58bdf06c20d8c1af8b7b0e0e1c6439c813b14aa056c0838c8d12ae0f5c5b383d107b6122c14a85750b5619a4137821e878301b44fc8a6b09aa135c27188f303d22ec41b0836306be00045d58a1714e2032c4c080c30a22145c0ae815b01ea041c07c848902761c6c3b283c1097236a4414869b0b250f061ef83e50b920f02538cc9d11e529ae47981e9176227e452bc1e90a9a295c065837694af07a45d5836106c6285e4878376942b0b5c48749fd970a0a2a2c9ce0d0d7620dc2fd8bef0b2527e649888f289732f345c186730cea19b434c84b90bb22e1c49c8b4c897312f441688af17fa34da036c405109e23cc0f4806d100e040c132c4e712ce0574013878c80db101442788f303d2000413288470bbe1a6c617835306aa13444f289f9109a12e428b8e1b1c6a152c1dc87a708a201b41fa49f989aa1a6c46486110d7527963d7869b129e28742ef85490a9a145c228884d1192184454748c98d3623245448b54919313f44644265909e07a442488430f5a27e41af8361107e1a6c13284d5179a2792132c69b10861eb442785490a9a099428b8b6710a221342f08bcd0d0a02b454488d093f324c442749e590a20e742e5859112de15bc2b6810701f22daa47dc50511ef187c35e48f3800210143f488f31a0e0ca407688a091e7000419587e89143090c12987f08e9f25f45da4405800210143f6887d0e9e326c44148638b161094305474f880a21f40008863045a1fb434d8ac109ce202c6178aeb10fe08dc413896b0c4227b43a782ce913b0b6c2d64863880a000451487ec905f189435d478d892615340ae80c5175e0f5c22c80610dfa1de23a7c08b0f751d0628284fd16a509fe64f827e8e6b327c39a473798062062183c9f5060e1c3a39acabf064213745dd470d979a383c65a460d8d72365430646eb8cf213546c246c5952e35f451446c38c2e0a7c163464389fa35da306cb170a1117be1d184928b3f141427e8de08abf141431486ba880b1014000855f0ff622fc44b87d111c2042419089750cd20c4418984dd09de0c9c51e8a130062162c44c8aa50eda1cb464f823e8abf103c64d810911461f742af84e314ed103e6938800880b000420287fb117e225c3e8810906420c9c53b8669174e28f40188899081e2dcc1b9837702ba030c5bd440f8efa135434d87d30fa222fc353818d09ee2f3426088dd140608dc5bd8dcd10691016000840f08ae167c0008cd309c6157c20287e48abf07a45438931152e295c1af86430d85101626a80010d362f343fe8405046e1832202c0010fea0c7c19383110626044437484050abd167e000859f19a62c8c53b459f8002115c2078be114ee2d5c08481110b3e1b142afc7e70abe17ba362c22f0dd210122cfc00114ee0424207845717c2044434d831f113210142cf87e6880b101472c460d8002135434d860c8d8719a41888313147a009c2f38aa50e2e1d6c1d383d7079e152c70d8b7c8c8719a418883131a7228f41d285e70df21c5c0308097172e32aa306ce0d0fcd17be34d8aef06aa060c51b8de08b3f38342afc9470d36141427e8d431bc21fc430b829f1619115e1c58387147a1fba207c04d14ae1e821d8cc371b4a320a181cc37193e09fc641403d805a2224072840e8003000401e886f11c60ec422b888511de139446788a70fc20c3c1818a77124a2ffc56a8c370d660444345868d084a103c3888c8306b60db4398870684bf047c12f8330876300041d8845790ae05a64be896d02d10ec6000888511c600f4437830f119e229c3f0869b19a620841908c37124a044407f822d081e0d6c61780b3107a251c1d88792816708bc059440f86e20dcc43980c705a61baa1d8c08b145e04cc65b8d3c800300041d8840f109d10fe55b83b2881f25f44b68d4500390ec6000887d007a219c1af87d1117e054c18788891b560dc41b9832105a6031c0db810f16650a0e141882686eb172c507429784a620aa0d0c0131141059e38386f119861f2a098c11d1ba2333405b4001800200f45d98167034210fc0d0813106be34942078e66826312540d0835f02a6318c5088375055204c4731824d0abe0cc403a80f5076229f427286690b3d04c61af8e271a4e30ac3ef8297025201a408d808b049e37c4098863286eb0dd422b8e6300ea349c1d8c81f023a0cc40ba824304a60504415416782ce) (ReplayFast.packedGroup 6 0x1c143ba845a964704bc6484a359aca2c8c6128a349923324453a4477898211dc24c443d88c2188c21e4d058bbe28744e34d0383f2333a63ac045071d269e25a807512c2269c53583c8950b12d403a844b19922a12035c5d900d60eb46a546c787762b4447981290d8e31d41a24cfd877623cc36385aa8c5f1884206444d877611343174ab795de35946f04a178c3e2d1a4f4c81d023a24bc50b472188961f3210dc0210e4227a410d881f089604741008a8911b222dc1dd85c9156e05bc02d83e1073a24bc47348c58b921714459421b8e42008446289e90436314c50985fb1307176c12a8d4502f60cb408b879a843700842d18d171722112c1e48e19006a260c2e48c53102e086c47948c58b461a2422583c911b200d445b85c90776113201ac175096a177c01a88c493d3300c194896d13cb094c4f2473980a2013c2d74721900229943fe868900421ab430288f113d106f60de80e70e711b163318b9080f30d8c3e5810303ba1b143908b7b00f206440cc817d89be05f2209c69b06a6341c67e8329065625f4576804101da104a67ec90b185a0d12677c6fb00c12fe64838bf899d7004400d8bac998730bc3ce4cb9865e37d45a04ca19b9e0fba64cc2ff06613256681883e98df06dc5c9866306792bd607a84b115e92d761b98371018e2d72059c2350165231603a88c498c304446cc4c5b8b96325253cc67f1ba9175e2eb8a7887831a241e04bf7870e2fda22ac44708a929263378a4893b711044ed4bef871a2fba29bc67f0a6d315e4a38d4c8e9b002c3a64c4b802a39fa53cc4b314f128ae2eb8a2a96cb01445b24c318d2a1ae2615c4fd1b1d295e08e8a5689731a1425c4c278cfa37922bec67b0af930963108d54983b18646ab474f8e9e0caa60bc06f050d1dc661789ed0ee2203a5fec50309fe13e44028aef10292e7e5bb86ba8f9703fc248c3130641059e08783210cd20d7c34d87b110b621841b183610d7e2dec0b38bf70f96356444c8491046a13545cf882497f701540a680b697ef1f2c586832095f707740818156957730ac1b9892315762492544c4b5151122f639b88bd0b61244636385e31c96283213fc6890d96008429e827f06e20b5c57d427f95921374277868915521b2c1b883730a3e0b5c13f891097c3332444f4bd38fce112c4194ba588e20c84193866706220c4c2d6826b174a123a5e8cb7101162a9a5ddcc53172f242c4024a8980ea2a224f4c5930632201c41182011aca27a45778a57172d164e3f487e50fce09342c943c18d1e1a4433083c0976f207c4a38aef0eca2c8c51fc501147d2e5e5cb8b2a8097012c7224b978a022d52355c4ef0c061aaa5cac4fb114917ce2f98580971f1cd41cf8a08970b22940478b548327075c0c94b7d8c4a2d325b7c0190022368251bc4ff146d2dae3148b7096d31a6c68383530d721adc6ca84cb0bee2dc25b3c6b70d72365430884f91bb52d8e34d86b70d72365430884f91bc12d8627c881480c7018c0704b5d83762cca5a8c1d717a51d9640f81190ec92d261c3838d0b192cbe1a8829b120e06ba595c947036606b404581810f4d2c8e6778d63179d2c36018889895d713ec2808ac19a861a8c00c4abb836e00f255bc129028e288c46c4aa78a0206ca4d4c9a9076d2a6e2ef8a1d130a09dc14449858bbe28744c280b6952309cc1444a8f84aa23220bac4b500ea25840ba814707912a26100811d02f12a161e4896085cb01d425a85df08ca25846a583c914d6094c67f83b708160b92535c5df00ea12d4146829105c62874373814502ed1cee0bb82770dcd18be2b583bb08e20ccc3358a6b16c2345c188871b0e7609aa226c65f0c5e1132538c5db0c3224742cc4a6b88e20ccc226866b15a2147c70a4a57822a34b2524c6730afe35145d64a178d122394478881d1336255c41c49f98bf62b5a4f5c96d12fa1e024f2c243105526d60f08ddc8d83168c1e488b7096a01d44b0451d8b920ccc70c8e6b1d1a0eec28e865f0c5f1b042d5451d8a3e14741dd8471093a2844010853d0d96345c31783bb08e235144f2832d01ea26d45db49e58b9208b41218b6d11361e6407189e5026d26d623880f5022e29445d3879917ae26d40f08ddd106d279638b871b0e221c2c1cc8a0a930722cc408899b12ae20b24b0c5df12c1086e40d880d102e0e7452d83bb0a3a147c3018a0b0435255e126844e929f0e241c685aa91e711c443c48c98c3224744d9482f9182163239bce8d0b920eec3638c4e8b633a342e483bb0d8e16c2262c2530f3500d601a80431841103e262847502f90c66194896d05ff093412182530f1100ae177827e804300ac1b586bf080a213c010802b0d7e0dac202884f1a161cda010c8e116960082173c1e70ef5064e0f3870682f7092c4f5402b8d7e0dac202800111e61fa449888f30d7e0dac20280010fd207a442487af1a4e2154207822d06be0d841b1869b06aa0d4c0bd802b100e253c0c9882305fe055c0ae805b004a20bc26a8bcd10a208c45ca8e83108e255c05c80b705f60b9c2ef828a85ff23cc35f836b080a103c1168d2710aa0d7c00087e90f5a212434d835502f600ac4038193104613440f48197108603e408382ff09aa138c2428bcd10a208c45f786e900120c64709866a85ff1a6c1a9836103d2210c3d685490a9a145c4f2884d108e2d9c2f088c88327))) (q (q (ReplayFast.packedGroup 6 0x1bd20c7c09f01d205d4010818f0a7a06841b9881f0fba228c4658abb10aa31bc73d89571075068629e81a085cb031c3658b9305ae156a0d0c68918c6284455486cb0e6e0dc20c7c1a10b8617142e58373180623ac45b84b500ea25846a583c3072e236452e818f12ed06860d082979422318c1b8837303c2075460f890e8343300c4518a1118c626d455d837106e6215417781d50e16029438387870f2a0a5c0d086ca852f197c62a83a30c0e16320d0c8a30a7a1b3428881a10c6a10042b68a0f0a420e942388c1b0cd5068617687df14da22dc36084b50bbe01d453581a1138e0a5a04fc0e9006a05d401082e510120f7c4e5885f013e32521efc86d10b61ec4430827e85cb300c43686ab1cbd0afe26e8bea84c31ae450b86bc82eb00845b182be82e71354452403581d2008429e844d15fe00d43ea889b118605cc40d82010a062d7c41b8e7b06e606ec0db8b93141a0f0457a88d482e700d407488c311361f540b98851021e051c190837106e6198c0f081d50d960b5c70e8d7d121d05ce35f8021089a2bfc01a80e90fae1a9c225837105da05cc47282e50a3a22ca0b9c32b1bce0584480403595fe11340748021006a098404f81750e4a05ca0bac371142214f411b82ef064e0c7c07a8a0316ba1f046648174813f172c1ce8bbd0a7a0f7c317880d0f4a027a206ca370d861af42068b6087bf32fc11b87a91052027a130c10f028e0c841b883730f96331c11d82370cc607840ea87250d960b5c6ef4173902218bc4164147821e0c9a01ac147006a201c28189cb16be211c411837114da332442940358d4e314c2258cc9103a0f2428e80351021051e37d87af028e211c25a84650bbe01d44d389af1a06352c682804504c1051e1b88373073a1eb4508853d03a207840ea8747109a1bd42588147121e05cc16b80f507be1b2a37dc37106e60bb40e886fb0e42272425a846509f23292390cd4513d51bee508853d0e8e1c8418c86f583aa07841ce85cb14da0bbc70e86f50df60f746fb845b021a2eba5adc61116c11d1e1ce8a51031e2972392c465096a0dc41b982ed03a227242b284f90a221b3c3168dfb0cb112062408654813f0dc41b98cbf018e08cc11d8237154a1c943a381ef013e0bca57fc34f089929b652d82af16d9113622688e71186226c3ea80e904fd1cde16b8b5c889b29b439b80e9004214f457f8b5b089a17146a1444d88962a1466488d9089a22da5adc68913362cbe365837106e60b5c0638b930ab70bcc2ad81ee95ff03a457f885510921eb4421827e95ff29b439b833304360eac6a14a6d8e6e00845368c0311cd29b6536810f198e300c54288b694db264c4f4cc0310a9264e199821b1806350a39bc0e9057f1e843f787f504fe20020c4c01300161fc2074c0e903120afa355c10f198e217c2328327046e177c4d78824857f0d7c5b44189804203a43558189057e2144488881b0e6e2a1445949118a0635942068d7316b11cde08783210cce112c66488d50d8e239215fc02101d21aac0c48a8500421cdc3b88d3900420afc11b8bfd13250afe18f8cbf12220afa4c9cd730d7a18845ad8d65100924461ce85fb081a20423b8c8070a0610346b28d731c551cde34d8737021e331c193823712f620b239bcd39108e112c664884d10a615ac67e471d93260cb20c4caed18a60cac683896d12fa047c0c484130286062a355c0e9069f2d8c01040e9804203a426a835f1ad2008407484d5069e2b24473434f869e0084542834f004203a426a8ac9116e0e7452e8593889623621d5ccc913d10d3e01080e915fe2002074c35f01d20d3c3fe8a8510d10d3e074834f06be2a14436899b104a300c4048201128e1dc435186a516e2023c21e81b30756045440743b580ea26b21a7c80113361f9c60187e5156e251c047843d07561fc4009831d83022cba074c36306be03a43fe88b311ce300c40d831d10a20ed41a78836876b08045778d651bb6023c21e81b302360ed21a7c7cb1592137450988691186226c3fe8d0b0e3a04dc2258cc911aa1cdc472431d90d20c6c10d8cc911c903a62c9835f01d20d3c3f5885f107e21843d8886d104a172c1ce89e70d122b245de8c0f101213bc1008771063a1a8c352886516e205947348cb6869f164c074834f1a721aac45b88550896332446c844d889a23aa355cd3906c20d8c1af868919ca284c56488f117221aac26e8a6d0f962e7424a84711c32244418e88870e221d8438b83bf026e127218ec471073a29440888bef0cd60c742c84911892a386423887cb172215ac67e866b110e0c443b989110de604445d24b9d8d122e4429e8d4d17c22e443888b9d1c01353669c856b0e72353422588ae9a9b15ac5b68d4104662114225889294db208c4038201128e295c595434f8b2603a43d087ef0fea20043f387e90d12279c3568c0f0fca17ec30185fd156e31cc047843d01720ed40058045008627d41a78a6c81d30d7c07485cb1a72217a074c99b116e21541ce80e89a7317142e58cc91169164e69c831b0632200460185929a730d7c69c899b10d934e61af8d391336350e66488ea9a730c6c10d4d378d3634042a44d2f89de182a696c37306e2075c0154c4d8a2e3132692c839128e2b043ce4d1786c60d844874d118c3616821a7c34f03612e3e0848b8e9a171824300877299231374239848c88b7) (ReplayFast.packedGroup 6 0x59e07380ef06e6075c0ee81d106e2031c03c821d0d122b2450986cb09aa137427782d70bc62f6c08482ad0f5a210c01540e780f203bc1b981dd02ce1f740eb81d106e2031c010853d176e20ec1778cf101cd059e077837303ae07740e88371018e01e410e80210d122b2450986cb09aa137427785fb05ae178c5ed825d01ea06b40bf818102ce266c4978bd682cf0bb44878bd905fe01246b883ab058d03be1b1836102ce05d4601836306c2059c077817580f208743ee8855114604245148a97140e0c4401882b118fa2d441bb80c3150d03be0b3836106c601e410e8ac909ba13bc0778c9f02ea079c5ed81090f5a210c6394175959213bc26e8a1300f208741bb8bb1055e00ac514884281df284c2fd8ac909de137426a868902ce0d841b18079043a008429e817503a2079c1568ba116fe2f6c5a8870b0bca178c3c386c9174611c44bb866b0562208c077880685632c3451442ad81ea0424403817d9656208a0baca130bf6059c03c821d00420ddc0be82ed01ea04244038823128e35c415d87a682cf01e40b38175048f0cac4be876482eb05d403c821d06c20d8c5648c9f13361374277824703ce2f6c5eb80f5125d091e64f837705e206f65328bd682eb059c03c836106c600840ba81d103ce06f456484dd09de242c5ec8a6519ca20da0bac16700f208741b0836306ee2ec40ba890f01ea030c0ad81291b5220141a18c98843b2e4434488ca837b2edc41d419197de16420bac37705da059c03c8157025205d40be8689172105f61bb815d01862ec468b4175903e20ec1a18aef048e28d20b3c07903ba040c6018afb06e60ddc5d8815d119604a41af836306c2030c4368b7b0e161d743918167121e33244f7834511d6236413189770b62009c15683a682cf13c45d3840f0329039e5088ba1082501e603c8175081a00840738771145208b411b88c91222206a073c34f104501e6206869b03ba040c57d821d06e60ddc5d8815d02520d7c1b183610186059c6f3819101ce01e44248707037a1c7c0be8a66855b030c5368cfa80f3040c5d081dd17620dcc54b86c500f106460818191032a0ac415684d514522f344288ad710a5059e1af8167107d05d62068021055208741658174843b0774081837306ee2ec40ae836306c2030c179890f0e920874424440d804210341ef441387821dec366440d83ba2bec1b9812906be104c5b443df8d361adc35c8d951b0e2d6a1dac6cb076a1b32115c27104550ed65cd8a14868704641a143ab85362fe442e434f8596361c40242cb8c420c0435e8acf081903be4a387af06021b242888aef1aca2d54280843d196e023c02282cb0f4e0a6c0c0890715d60aec0d780ef17090aee0c08aeb1a560d5404786a5158109fe21b877e84372e0474f401784fe086c00b427f806a005c2ec8b06843700d40108619123a1a6c5e684ff14e2176c21f41ef928e2092035c9470f39005e0748035004207bc00b883b00d6086c12d88548437176c1288a27072e281c0878e8b103d01ae180807500d6027c4b4886d10aa098c6d5401783de005c010853d0d12300c59741ef83de1f7c3ee88a31196005c0748035043621b413f8abb10aa0954196875f1a8a045c214427f83de086c43680e9006a176c03a81ef0fba228c465801715760dc442a82ed04aa0a4210dc1ef0fba232c00b80e900420dc41b982f105de086c70e821d1326215210ec10f17ee281a10dc3730fba232c29e8b3316ba06dc506859283df005c3448b91004214f43448c0315921374277837106e6327c17882ef172607bc599872703171ee4388406b8bb612d4035807512c2340c4dc8059143a261c147813f0e75005e01080e906be087410d8689006a176c35f8b9104fe1ecc412861d04a20c0451380171806202465b82cf01160eca00bc30104a218742ed84b508ca01d4522865712c225a417585b50dce09f432283c90f7e005c4a38415122e0d64395852f031509fe5428cc90b062b2426e84ef142617ec15d827f17a50aee57685db04a226ec4ca806f138909fe414882d1072182c2f286c6843b21b42258a851992236445b88bd11d5086e344835f01d200845c8827f043620fc6298c031011086e3448b9108962a14664836106be300c56484dd1426087410d83aa843b210c426884710a6342c36385b10e7e0874135427f804203a41af827f009e1ec42258a8519921f343e085b10fb109fe074802106c20d8c1af82bb071a216c2258a8517c2224c363888683431a6427c8bcc81d30d3c3fa87ef0f42200413f80e90fca20043fa87ef0f4200d4010836306c206843f38a6505761fa21d7c297063b0444172c235064d0aee56484dd09de00ac3e58a13193e0ddc68589590eda1d1405e8297000608d415d42979c9e1ba20d0c7a3128e2adc280843d011e0ebc18e8406831f0ea468840e99806200204fc5df076900d607480210a7a00d404f8869052e206c0d088e70a062d7c0c78836852f027c0108c0311ce1a6c5b34175900e18bc411409f82ea027c07480210a7a0a5c6318a1106e20dcc06382e518de198c5518b32852f05d404f80e9004214f40c7cc6314220dcc6378e7a82eb027c0748297031e027c0748175004214f41ef851d0bbe119425a844c8a3b1c84587884687bf0dc46318a1107bd11361b8837305da07444e4840189f229fa1efc3730e8e)) (q (ReplayFast.packedGroup 6 0x5ce64d87d1112e1f4c45f810906422afc33184ef09e620645148a070d5a08b401885fb0e6a0c1c41a40b980460024427884902e60ccc17f4009817204240b9833300f2054c1908abf0cc60c4418984ef14520ed45bf8457140e1ab4018858b0bce002455287530e661d6c1b483a701462e3c11f43ab888a0eaa1ecc4951c310f4e0e18e84876b06e45dc426f811209bc59240b98d42008c3d781730cfe0b2c67a89e30db21b5c054846b109a144431e863b18b228344298b55037e0eec20c884701720ddc48181d1076a201a05ccc0f0172210c3d6884905da0b54015814d104618742ec8b08856b303c48d4173804605cc15d835b06ba2a6442487ad10860ad44274173804605cc41f886110b61ec40848321157e198c188831309aa137427784f3101228a450386ad045a00c41cb858b0bf61cd448d8869104a1784370843d19ea2dc20b9c53d004601e41ae8a99181e1ebc42486a113c621340978a0d069e144429188070db21b6c3c384130ce218ec156817316a90f062d985ad07a60ef215dc83f1936219a108c8bb0575053642487ad10860bcc428414b80f22cec34e869f0d0e0dac0a98d51069e1abc35684d50bf6052c0a6846108ca205425d8d32829b1b6c1ec85630aba31e410887690976177c584414b8a621b4450e8b3c810b14b436d86410c7a0f045fd846b0296053434e869f0d0e19b43b78a1d010a20541ec84d50d5d0216235852d0db618f41e081290852101c2628085065a223c07a8cb0885314b436d84130c7a01541e0441388c214041ecc6db0ac6190448343c18a5a19b433a89df1b010ed6044825c8757110c1b0cc5911750bfe0f48c9d05aa0bfc0e18c9285ff139403c82fe85d319fc36c85110a62283405b812918650b2e36c86d70a62364215ac1e909ca153464e8c0f0d5e2b54065868b19150a4e64f802b17ca2562137c4bb04bb287458a422980522eb2011c02302ea089e45f81af83d22eaa0bac079119e110c2228c5901ce22ea06bc94700521e4c1268c06805304845c6402380f2008c0e881dd03d200a40d78353045201e401181d103ba07a401481af06aa054c0ba80d7092a03c411389ab1011089e0d783531aca30bc11389ed053e26ac4338c0917a2203a113c3530596209206bc1d103ba07a403c81af02a60ba40d7835306aa1a9c6b28c2f02fe089c4f6829f04ba2cec4fa808704de2f8c00e81b304b22ca431980d70e1d09be0d78d65185e0d540bf89ed06a60a7c12e8b3b13ea021c137879f1b820484553426f835e278a12ec8671902302451f4227906a20cc412867d0a5a1b7c155883082eb00a401181e903ce075c03c833306b6303c0ba8495155e386469f417580f207440ee81e9035e079c0eb822705d206bc1aa817f185e35941a9829f13da097444b87d117c60bcc0ba425d9902140404781b30242278c3cf422780f203ba014c0790826008c1b681e903ce075c03c825d092a38646078c9f057209bc51282d105b200a20b5ca0d025226aa014c2b9193e303c0f381dd00f200a445382b48053054c24a835501e20d4c15481e903ce075c0ee80790052202433f8227085e0a9a014c355185e054c24a80f106a60aa416582b9193e303c23884950552216c38887730f061c0c2918029141a17ec302815510d2123c0b583970dc201f212ec02306da079c0ee807906a60a4c12e88a7181e327c15c82b58ee61c0c1da802884bb0974011836d03d2079c0ee82b485d32dcc4f18816856b0d4c1aa82a902a60ad443280f1059719fc1138ab90dad0ad61a9829313c6225c6078c9f05721dcc38180290c0a0f0212ec2a9004607a40f381d703ba074403c833306b6303c64f82b917ce09745f482bb1aca0d541a9817f05690aee44987cd12b10ae6277818a856b19f429686df05d217e455c8c81002a106428080b717b6022452041af8d421a8c35288e3107a208469e89470a02023c62b81af01da04843c9422991c620f441089ed053e35946178d3d0f2614040478b4e80fb1a846b28c2f0dae0d4c2418ab9045219e2014c2b7056a00a403e42ab8bf230b2011c34f004509be03c835d155e04bc2918ad10f060e24388418b8c121aca011c36106ee0b2c03c82f10756303c64f82b90d5e1acc32f86090c0a0abc155818b15aa026c0df838702b6055c6c584030eda008c15d873d0f2a1d741d3826f0c6e0f6445642b98826327c60784ef0316026c0df81c3141a0ae2209c6870d421ab41dac60508190ae60ab84ef09ca303c07a80f9020e327c154835306c61db4374821515720ae43568605076a103653288e8876b18141da83c194ca23721daccaf0dae19fc43242b98d520ae21b1c89706c6229a15cc6e30dfe01f41a982931b5e0ae20c5c369144a062c3a943ab86ba2ec46078c9f07562b545ef86b3084a00aa1d5c2f10c9e1e2c03c84e509de2f9c2918be900562abc350836393c6224a165c34f05950d8616a8376869f23c4330893285ff0da4156875685e7303c672816712b10b5e2888aae8597242c4be8c0b1a12201215dcc0f13ee087c48d42ad981e1abc3598ad517be1a2c21286ee82eb03bc53188d511d2039c46e416789de0e8c56a40ef907a20d441980e78d42278a063c821103220746dc881680f301e410e80210a7a03bc1b88373018e07740eb80e702ce1f7442a88a302ea042417783c10769) (ReplayFast.packedGroup 6 0xdc429683c70cfe25d426a84dd09de24b42b18d2d08c2243c1688bfb095a19d423e8caf0c760a5203ec00910921eb4421884710a617241b9837103ae05ac0a58ccb00f9052e607865f0ad615c43578d2f0d59039e011822901ce052a114c2930451039e123800908ca0dcc1b881d103ae0bb4073883f10b61ec4430810912ea281c0b584d5072e20945e0843d162214a45b840e780120dcc0f381d7181e0dc429e807915320bfc073884c8453213c54c82ba829714f4004807901ce0f140a58229158e0dcc1b88c0f03ae079c17f883f10be21a4174c109198d091e4038a99101108a600481530976052c07781d10452091c4238d9710bd091e23883bb18b2144459185611b3a20fa114c8531b2e21aa0a5c84d15322192077c00906e502160e0852280fb00241b9837103ae079c0b5890e8053186c2ec86528047091c014829300fa0f4424a81530296125433f8d1d05d202a4011407d85260f44004807d101a1e94409837306e2075c0b58b9680fb19fc03c8b3b19ea01f436d84130db218ec0428dc080fb01e459d852d00f9008e011832a80fb19fc3508891185e01f414e8228805303bc01487dd1196228c436812f0012283453a834106e60dc418a82d303ae079c0f487c7032500a60778495001201e470c837306e2303c0eb81e703d20bfc42d886102d600a21b1cbc109761582014c8250052202217fc4951c3204bc5918aaf0682110c29182d315b10b9e33e89e319ea10a464340ef8d4203ba158c93111c10a4e00489308053251c0148d8282eb14045e340ef81de002440b837313c62dca077c0ef10da219433e89e30db2219c28881e9192503be617800901de27b4014879f06e607a44f1801c81df002403c837306e2075c0f381e918c603bc03c82ef06c605d417f88e082eb0ae46078c9f17ce05d4149416b8572303c015413b8206299a061cd871041002603c80c3001223bc34d816b1a0e18340c18d9502761ada0b5c07901860024477869b0d72365435b84f902771dac69e40c3818604240048153027611c41ec82e703ba07a41da832114ee115c5038ba705621df427b84c102d50ed617381e90186042409d8321061e0ed2173c13b05ce030a1dac3d30186042443389a510d60ed4241851d09f206844d088690bf618842e28ce310490ed61e9869b0dae33d41ed42e795320f641da82db8886111462c413b87a61a6c06181530276278c54c88650cfe33d436b835306aa17e40788dc1069a28dc616413b87a601e417381e903ce075c0618109112e1f4445f83210cce19a41878311062628f45128a2900620b7c16d86ed0de61c6c3b3813b02b20f044d288de85cf0b9c45d87cd01862a641da42e788320b9c0618bb117560ed220cc41906660f4c34d89e3117e1f4406183b5821201e41da441987a61a6c4f182e710cd0f4e3508009018610641998589103e148423883d303ba002446587dd00f2240c16a855a8b1310640c6852101860424004847107a60ccc45187dd00f20c8453b866706220c4c5148a07174e00c41588aa50eaa1df43ad836905be0b6c16a837703d213dc2608a0d0252379c47585ad11e616241d345218666002446587dd0186042403c852111c207a41dac37705aa0ed42adccd1150d148600489e311b110fe491886c8833002443682e79532030e06182e7087e19fc34d8418887f1a6c24a843f0a421a6c30645218d6e188435c84fd0d6e341c1a9876b02fe02b429c8ab90db510fe34d843f07bf04bc57d83de8a3b2dc430889a109aa299a241c4ff151511366ca8d5f0d6d10fe1a98c311b2a1adc2fb8b1716e10f6e31d83db16e10a5620b829485cf030c00488550d420b9c33f8419948e101e5a18a0c84df19fc3ef8495059602a4102846b0dae33d431d8bcf0a0209ba173c00910da04bc1ae835b0fba101c29e8a0d15f6207c6f589e5065e03d41738156880f0024436812f11c22bec52a881f01ea10fa1edc61f09fe268214ac01919d5089e40f850111c1030e00482ff044e030a0cac4e70329089e00483db0cfe0024350822701ea040c1958855100e359424186d6844f0024350840703d20a52061c00907b619f417f86a10832089c06180f50206113442a88070db21b5c29984838c7623ec5aa444d8cfa002424186d90dae1ae46ca844c8907207c21fcdeb13ca0cba20cc7d103d22ec21edc6a111b230c46ca86b7162e18446e040c380120bfc350800907b62e8406143db8cfa21b436c86d718623654299863b1b921422061c35d06b619f400483db10aa213c06181e90db21b5c5e2885106ee14cc31d85db18720bb45658b5487b70d741ad8009080e1064061c0c309c617ba061c1e900f20ddc0ae8b8901861c2c3828959121e1e1c3ba85ff0a4a152c22c83db19c11066004840703d219f420c843f11ce1b6436b8c31089b14cc31d88d1015a142221fc2550392176c5708009179e0ddc6138ced05da190431e857b04fa27f220cc67d0832365447344198812054c12a85db183a29842cd85a10cee0ea425e83c7171612a2203c67d11c21b6436b8d950a6618ec6df42ff8d42278c46c8d950d6e30c430884f91b81008e5ba8348801301e400480230173215c03c8c9b11c6042445388cf0fc22afc54b84d509ba13bc2798311062620845148a0700620e5c39a891b107a178421e8d651a79002635080090172))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359422581ca8b2720740768cd310a513de27b80ed10a6231c44f87d9083113de27b88ec8b1302cc18f45379072022c0478d651a4913de0768853186e0c3c463889f0fb2334c004881d0ffe0c8407f8925045a00f41ad80b31072251c6f5879d09ee23ac5ff84e5181e1a2c56a88630d6513de0458a2f16be04cc2828dbc81db148444080ed11d610be34d8009002e23b46188d950d6e184458b8dbc82d71bf43cb40ed82d620742908881085e0cc422b816b103a03b446f822d14ca2a244ab88e5116a20e43028c5a88af1484214888082d713cc56186b301ea0cb412a84f681db148444080ed10d6231c44f87d908ae14dc41c8c3702d514de290888104b6239400487ff1b6a027c45a44578a422204076886b118e227c3ec84571072096c47284e517fe1a2c3468ad50746320a22bc53708ae15d6302855b89ca1aca29bc52114d222020e5c1cb0a7104b609681d302ad14d63378d6a85c308a44a089fe804f139c081815d02ae259c5c48a7b0a920b841eb80c5025a009c20d83a70eb61c2438286e30a4a0d94318452186120dea28ec67d0dad115e472881d0652274468642e189ce29ca15ec3a50dd1088615e82e1054d03b6076866d06520cac1a48221008203ac3ce40ed8fb60d541a9845704ee0ca4195890b04a603b447e445786aa0d14418813f08ae0ca227bc24d11ca181441c44ed822e2bca248c009002d120e33f876e83d307a449544579a8a090c3ce443f84e6305c53c443d827e395c53c4437986e00f2217c11d085300243ff406780ce005a20fc60f0c36004220cc35f15750f462e483bb07a103de07b8490856b1f2c15a44138d661814357868b09c23362200cc9f0572303c3b643df88fa128c50f853300010ede2ee8e2c837f00fc21b83b6828311fc0a084a882730cfc19d81bf0271057e0af80eb18450f6e31e8d2087b308b411b898a87a7202c308874087a304bc6278dd3093d0f062028884876b03b41aa436f90160ca44e88e72809706e40254341993e1acc274876c861b19fc1a343078936126409a8b6485ff09cc62542e78bb615d20f4c1e909da2b2464e82d51762138435986af129a15345d5841f0cc21a2c0e180cb12b21c2c51283890f0e23e203cc39d0b9625bc07f811100f22c0a15dc05513f50ac634f84d2852b176c148422184420d1a149c1c111110826105820900010a161dd85c90b5d09be2238d6d0c6d091e1ad82ef06e1087e30d865c83bb077440b41e784f617020eece41093d075e122828881df04bc62440d78ede1e22061c695179902e611d8cbc80f3138c26b8489032101962948b94808f140427d8416804701941278046801301e4011829311c6019c477800914be030a033c02300f202e4011807900ce208445388cf0fc2002407781d706e205ac06b883c8343242c41e417599ee02da0b9c10312a5008e033802282ab11a4186406783ba03ba011c0670212008c083c69b1a0229da033c067020e0a4c427410780ce1dc401140c78c821924483856280cf019c0638b7301dd031e03380230d361ae427e869b1b2a1adc00489311c6501f63088b5880cf01f40118d870d36019c07a80c7102219fc0d08465151e177c196881b144208b412989a9020e36b432e83c9050a0fc2083c5fb0c3e2b5c40a881d0a5218f46e540c78cfe01e46c3869b018e11c4547832d103608b41ce8c5b1362122a063c53d0d36205c063852d17e2055440d8a5b0bf605d435a40678cfe361c34d810700ce05cc40841a18a5a27fc5f8817589fe2d820b9c4650cfe177c68e8a2102e6205c53384d51342187c67a881482e7177c2328a01187a12bc4ff830b0801041e5df881b0d6a2474375407d80f2008c6c3880910261e94406853d0d3600241ef8817018e19f42968caf17e218b40aa881b0ad6171403e85ab0b5a03e408383b904d2099c5668c8d095e064c408836f16da29b444641559b76068440a407d80ce15ac2e288110b5612bc1dc8acc80cf172c1ce8ce11362124a011c0090046019c40f807d056105364e685ad0bda087a03ec07d02a61a8413782e711b101f642a8109087d019e011806700f9039e29a86d880fb0a4c42786a102e5019e073802300ce01f40848009152e0dc43318a29140e1ab4116858b0bf60abc530881b0fae20dc350830680fb0024403807d08ca245458e407d80120dcc423815303a201f425d83c5109a2b1c428839d14ba13544bb856102aa052e2888a0c80fb18f42968db9184e05d434e8b5480cf01f42328067021200241b981d10452052c1c389771125052e004837303a208a408483cb02960f644ba84ef152e198c18883131452281c35680310b1631120a5c00906e20bb4084867f0f9a22ec40b87cf152e2afc33184dd09de34b4350883314521ab4165822d19b5019e00488490f5a210c429837306e207440eb81e705da05ac0a580670d5a17ec32e85c30bb2332c0a6406790461ebc4038687128e27d461787a7010e019c070422988ca14b46e1407d80fa054c1148495097619fc004897506e613540e885610ace14a423086a1085e0a52114c0090452235c3e688bb112622bc54b83710b92199c18883731412075c0f38ccb073e31f2114c009048e0dcc0eb8228848f0e1c50442298a5a00241b9897503a2135449682bb04521f2412342bb8092091e3508536845300241b981e703a2) (ReplayFast.packedGroup 6 0x29c05787af061e002c009804706420c7c07a802d002a06446c387ab0f7a1f24024806b0fbd005606380af0f5e0394187831f045a015c02981d118a20dda009c0e5018e02bc3d787bd0f92012400984190fc5004e06380af0f5e029c02c805500261f3c29684a5153212c43d1401380b2015c2be80170026031c05787af061e0c8407a831f0016063407280a70a7a1ef43e4804915322c7c3e188f3077617240dd803d06b6012c4ed83e28027031c05787af061e0c7c11680e506ee0bb402b8053050d002e06380af0f5e00540058013161e1e6a072c7b7018e02bc3d7830f014e014c00a800b00aa004c19080f5021e1e6c10380e481db06dc1b940e5953205bc3d140af814e016402a80af0f9e039400487a30962129429684910fc503963db80e5014e002c00980150f36081c1be40e5814e02bc3e780e50016004c0c681230655039602980550962257a057c0af0fbe029c34d86b70d72365427c810a815f0054009800b015e1eec00487a3014e014c02a80e50f362ed4100816e81cb029c07287c309e62b541ce817281cb00243d1805900a600540058013096a03943cd84f315aa119461440e58f46014c00a8055176a2762057c0a70016004c00a80af0f360c6c0e580e5040e03b20b9ca650fad03b6063801503122abc288849506c6029a072c0a7063602bc00a800b00261e6c0e5818909aa011c52e839701ca03b42ef87c281db031c647839d039e1f6a072c0c700b2015c07687c3191e03943ed40ed80b2014c23283f081cb18e42dd40af81ca1e8c053820d00a601540b780f508e212344a980ae81cb11c40818173091a02be3ef84d51afd029e07280c7014e2c3c3d740a7802a002c009801d015e039427380a706560ca407a8a670f9e12cc3e18a4f01d9039600a8013001602bc3cd80e50396067c3ef80c7061e1ef43e4804900620c7c035822d034a1e22072c0150016004c00e819f0fbe139406387bd0f9201243dd80e506b60d740d88bff181e1acc3458425190625641b6873083630054005801305760072072c0c7002a002c009801d033e1f7c27280af02a606c4109833d0586039401782ac858700540058013003a067c3ef82bb89ca2b52156cac30fbd03963ef84e515861f7c0a987c901ca044c15687148427031c3de80490cd20c5418b848d091600bc53741b1818e0054009800b0f761ef43e48049061e0c8421b831e833f002c00980150f3602bc0cf8a571b3e031a0cfc0c7042600540058013003a1eec3cd87bd0f92012415d81d1033e1eac1b9835b06ba0cac3d7830f0f9616220cfc0af0576000434a855f033e105c27e81830d760b0c0d8419f8c2e0a7c372819f06a10aee56f80ae8427002c00980150f3602bc06381cb03fe014c02a8d9f02dd072e0ff8053002a015452b816e834b015c0298964832306cc0d6808f0306105a057c0150312029c25e80090f6e015c02983090349029e0578191014e016402a81cb0f9e1294109867d09a22642109c0f5018e0ccc02c8d8518bd072e07a8a66815f064400a80a70312002c009801d015e016402a81cb0f9e1294288854903a2077c3cd832b0f5e0aec33e82128577016402a84a908de3632109c4d10a76131c0d641cf8b9a1f5a0e5c015014e06240c88a6702120cac3d74191802a002c009801d0322139434d87de832300540058013003a135427286b90fbd04f6557812f14b1029e0298055014e073c0b840a7818e0054009800b014e1ebc187801d00b2014c3de87c9009201540e8813d16ae072c2a4854d0222043c28884510f3612940ff87cf0f7600042388a5d0a260e5c20d83ef0f860e741ea83cd0fae176c5638b31002e1eac4e685ab18ca0ec209ec0a70f5e0054009800b003a135427384e309ca135c3cd87df03fe000409e84890186002c08880ff00b2014c3e480490fae084c0c880790b8625e43e14213802a002c009823716be1e2209ec0c7014e04f20e7c0c7014e367c3d740a7802a004c005801d00a601540538177057607440ff80f50f36139c0e5c05900aa299c49f8548814f0c6c00a80130016007402c805300aa1eec053817101ea295c3cd891f09ce144453384a50f9d029e00a831b015e029c1098a57057504f649187ae8217184420b40ed84aa1f5a063caed0f65005e22b81cb11be005c4cc888080d71f2c2c540658642044407f858a802f115c0a980170396237c22b85c104021f6c35080ed11ca176c03582a900ca042c05880a90a6205fc16581cf132a04f41ac825711f901960e588df0d421f6c307861b1b7a019427d85290ce2031c36a410b943a2c246c8865480d7115c3ed88390a6e01ac1288e471ca103b621788eb08ae072c46f80ed10a61a842e0820119ae20e429b806b060206cc2c984d5153a35c200bc01711d903ee67284e11246249408580fb082608cc27a891a8b83207421788eb01da279c429421b8c3224744b9821a8b6308dc5144593928e330a060c0c107c500c60888a0700620c9a2c5c297080113de05c876c80d7045408d806a885305fc68341cb8396148444042e580d2344a0ebc27303ad041608282e4880b18644df41cb81da214c1b5853d03961afc20241cb91da10a427b886b01da214c29e88c7113e1f642c981cb11d62ffc2728c0f0cc61a2c53d8ad50d660c7c01684250b160ad4117860a83971a8433f8d070db2)) (q (ReplayFast.packedGroup 6 0x72236c53100391186295801c88bb14a400e44478a5a007221ec4610039104e280801c87c713fc00e43c388ba0072100c20100390816102801c8757140c00e42878a9e0072103c2070039086e00d801900221d8a057c1a504f602ba07dc25107910006000801d0796002c0cf80fb119e01642098ab50db503ee2228443043621dc07d88611722198424c88bb089600243fa421b8016000400e821d033e110c22083ab0612086a000c53d050e1afc000830916362eaa143c2870b960f0c4614287850e0e5c221844107b90f0e467800b0a7a11b41e0c1af11950a1e2218441050e0eae461829d8b9631fa143c00b035e0f0c4654229888611042e38c7e8187135406141af888a1104114400b801600742228441035e232c114c4e50a89002e005856b11860a1c3338a9704521fd2143c00b0ae6199c44580990f8a110c22088ab0b920c7c1908a970f960f8c01689dc835f002c2b588c30cce15a44a589b28017002c46185c50041002e2238443004216cc2e482631156002c202821c8017233c0d782290fea00241d5800b10ed06be467801d050e1fd40d78877119e1fd400e84450882152c0e881df0956204a143c5db00ea096c43b8aa105da29a4409828d045a091412b8925064e1d8c43080f50879096e1848aa08453176c25a807508ca30841fa804b0452233c2488877061225cc2cb8cc48453119450085bb045103ee1af8a108043110c22385aa800300041e080fb0042200a07dc0090781039e27b860a812305544fc857680d71a7c073401d803a21f40da806a803b00243fd806b0c6200744278957013e206412d88b109e636cc46e401d850e01ac07d861d04a20dac00487fb00020c0400e84190afa042c163401d80d603ec12885db144e187400487fb060226ec035806900de00744a3829d01220b22143c06b01f609442ed894281f703ec46e403d861e2494190803d067903ee1b580090ff6000403583010c6609c445880fb10ce0c34225858904c634a446940fb8c660dac00487fb000218c403588bf112e1f4418780fb1032251c31f8129067e098c6f5828700d2007231fc06b128e37ac00e874d01163982319c36b00121fec000806b045a0904127801d0c6615f609f89aa84e3177c662406b8d861fec035800910f9080e2fd86c480d701ac42782030c7e03d431888350dc229945f186e511b9080e101806b14ca213a101c8350c622374302820313e2237431888350c0a24f42ef857d1161080e035884f0c6220d4302863f01ea1b9440c8be30dbe09c410188e28dcb181436246e1848609d40cf893c8dbf284c31846d182061b162798ce68d8701ac427863f023e045c00e86c311ba15ec72a86c50d9b176c5a046c580d6213c31f811f022e007436188dd0af63954318811d103203d436285d9170e2b8400d8ced12a6234a361c631106a1814035884f0d8618fa365c5dd146518fe035863e8d8f309c1e244f589ea062a362c06b109e1b1440c844f12da2cb2362c63111c61a2435784f30c611b0e08e89711031079e0f3853b00ea0f12035c8350c6222fc44b87d1006201aa101c20309551b0615180b68d5715ec1ca468380a619e20fbc37b03ee0be2340c27b028111b634a846c8cef18641e4464580b21b52318c6770c62213c4be896d0c8a34c233dc19f018d19de290887d00121fea322c6311346213a31fc32b109d039e07380b68c7b067c18486110426195231cc67f1a4118ce49288668c632384290887d137e17ec01088e30c42186441a88dd046e31ec2e283c68a2717140d886d688db016423685128c5f170c2e282ca81db1d340a180b6807b03b401e460d977a04445f7422b854208aa170cb4b15ad002e00582e08413002c10445f7801628ea2f9c00b18e905d6005817484bb002c12e45ef801626122f6c00b1535162e005858a8263002c09845d780161ca22eac00b1d31174e0058e208a77002c29d45cf8016347a2e6c00b1879080e00582028b83002c50e42f780160bda1c7c00b071d0e5600583948823002c20845bf8016261a1c9c00b072512ae00584aa8b7b002c3c745bb80161b9a05bc00b016d0be600582f883df07bc404451b8a362e4c2a445b98016203c33f8bac8b6f00243f843db8bbe11a46514191833e06440e580ae864b13cc0878b450649005e1ed80168b472a4c00b41e783ce005a0eec5a303b916d62dc80168b27168c2f9458b9492005a2c4ccc9002d160661d80168aff1c3400b41e383c6005a236c46d002d15f62d18cf88aef37bc00b455f9226005a29dcdd9002d14de6d380168a27375c00b44d18bae005a25ecde7002d12a6515801688af233400b44379562005a217c5bf002d10665258016882f2acc00b44139436005a1eac9b7002d0f3665d80168793298400b43c7934a005a1e1ccb5002d0db6656801686c72b1c00b42cb966e005a161cb35002d0aee5168016855b267400b427984f2005a13ec5b5002d09d613a801684f70f0c00b42258c7e005a109c639002d073e2bf8016839709ec00b41b18cf6005a0d2c681002d067e2ea801683231a0c00b41898b9e005a0b9c5d3002d042e2d187be81cb168c13e40c78b76005a057c5bd002d029e2db801680b318f400b40578b46089202ac5a30b01014e2bb80168097168c1e440498b460f1a023c901002d00562e680168027183c329400b818e) (ReplayFast.packedGroup 6 0xc13645778a2e27543488c63092a3934367868f11ea04d4501833b05ba198424c85a908aa1514131862d0772031c2e1857719560f94211874a8dd703242a245778a2e275436786610d1e12641df87510aed1b9e10683808dcb1a241b5819b09ca18144b58d52876710f41d946e38c3a157a370c5790bb63a7a284c5510a111b7e2328201096a14aa284cd7f09fa390a206c97119ae229c3f085fd0c06103445387e107f910362708cc10001068613e865683131a2c35685e50bc618ca0b4c1690819009e61f802682d305a40d088ee82d31b7c1ce88b90bbe05a4401869b0dbe0e7445c86b909aa34ec410810314ce236c246846f0d6e17ec6ca839705c2069413d8509095e062427b84a28a1314240ef84c715b6055a0d0c169100634ec410810309e6339c30281a08dbf05a44018d3b1042040c24984d509e635fc477426f877615ac1ce88f315a234a42d58a0b03820b74507826e8d8f177c23283f68d8733c4533427984f226f2351c1cb068d1a0630385ff0d0113c62e5839d0b1a33842ca8bf50cca15bc01680fd09161bcc26f84f1066d1a16245849308e611d408684870d0308c42544659914e1f8432284e50c7d0ebe20087cb075d18fe0048803114e1f8431f88ef0f9600c432284d509e62084100865901ea19d414b84008ceb315c41e46598062002440188a70fc20c8444c8401107a251c62b864f823604543c946458f96303c3578ad50d6627dc3458425063e0194000463f987213545468ce8897b0d6c1b841e3897a04fc0f146358b821962319c5c9188d18c60a1816e8a07081405b442d8b3210b4329400b895e002a1eac45d0ac10d8e12a8d0f0791087602c8363002a30041ea400b88ca111c10e8b01001600720afc3830662317c0af85030959185e11c83a10b2108861bd837d05f2274c0e286a306a20ca44be82208a3b147429c41fb86f60df40fd82f88c1b09340e5819f1285182e257852c8b9f16f432c45cd83f6083c05b45c78bbe19522ddc60515ad0fd623283f48aaf177c2ab45b38cfa111c36c457f80e60a2a2bbc7910c69159627c83e3035d084e34d857e829b083c0fd814c8027084c0094561836219122aac69b170601b400c45538eba086a29bc61716d5039e2cc83970925000600080e6807b000401e406580020192286c0010c19009e0008026856b000415a434180020d02200c0010801133e0008b78800f000400344cd8002342a254c00112350bce00082f288b7000422d41938002064a253c00116b902ce00080b28057000401543b180020ec2181c001060511160008e7a8887000462a444180022fba201c001195107b600081ec87fb000463b43fb800232121fcc00119050fbe0008bec87cf00044ac43c38002182a1e0c00108050ea600086e286c30004388433780021dca171c0010c9d0b6e000870a853b000438340a580020292114c0010e09086e000876c8423000437841f7800221120dec001139904ae000812a835f12445a9414f83ee2b120a4c667066e0a12098c46707dd028e32582108143133426740998fce0024413402184aa258a000c3c10001002e0fd80b68003110c22283610aa60004223856080030004005884907fa026405183f907f6028401088ab045206f2010c3fd07f60fe405180a1013200840988bd6804300840004131829221dc24888cf0002002c42480090fea01d414e81af095e154c12a85dd12ba0a4417180e5026215ec676859d07520f9c286852c829312bc10e821b0aca233c33e86d90db6053c33a84a70292190405b421b895e01d410681770702051417c414f853a12bc2b288cf0db219d434e869f094e086c0a783c303f6007214ec4af0d0a112c3fa800910ee087457885cc843b119c107801c835f12bc0d78001001621242a9821d119e19f4251847f0b9d06be000800b06522122000c0011186110c22081af053a22aa0d7c2db0aa6232c0d7846485b7154c16d88ab0ac2154c46585370bf60db434386ac85b700042aa42c3895e128a108c46d0db5062613d84af07d900060c488ab00022124029801504aa2d042cd8565119e01641b186c7083d06260c483fd07f60fe405180a101320b6c10881a504f60aec13a83c1095e159446782c3088e128c23e847f072612a410d456784aa267a1e0c553078115962a9821c8ac7095457040218b8a15ac0104561843a233a2aec67d088e2fc22acc3e30d79155e232865c8aab230c2e58443088231fa0e7c447162502be0e78275015d0fce1fa83f3085a00422a9c4450aa611042aa86b909aa15122aac44508821a5c34c821b0a8a135447b45538aa2154c34c821b07c623da2a9c6b91b2a13e410d45518d2e35720a6c0b705f2089432d4007800e0532013c1df004d01e6000807885fb0dac17e454f809e38ea12ec0a904b9096e2ef825a88bf12cc340402988be00a2104c0ab041114f62ed8b30896f14f425b45098a7a1422283c53d0a0d14e629e8538803b159400e45318ac60072297c561003914b62ae801c8a57159c00e420b84160072107c20f003907d60fa801c83f307e400e41fb83f60072293c527003913ee27d801c89f313e400e45298ab20072106c20d0039140e2aa801c896312c400e44af895e007225ac4b5003914062ab801c88d711ac00e446788ce0072232c465003913fe2a9801c89ef154400e44ab8a5e))) (q (q (ReplayFast.packedGroup 6 0xdc4bf40e18bbe0a3201bc469006d037e3128615003102fe22e84f90a61028e05b8dcf041604c40bb83b918d500ee06f81e30076028c07080be8147078c01d80df041601bc051802308e2214425a884701c205bc07a8a8281c301bc05482ff0b7a082c09f87a70106061201dc0df03c6082c03780a90146054c01a88570cfe008c2388851092a079c2e0846b009603840df83db108e0eec14a803b153e05ba01dc02302c600ec694898d0f4e098c05a4295841601bc0708179087606a429542498e7e0cda120c99b10a903ce5d38b9901db0d8464b40a38492095c034800d0b06037c22780f30482050c0fc816f008603b405185a084931244124428d80ea12d41fa424990ae0924139857d0f4d0926186885684831704079c1d705ca1e9a06fc0f3004604a4124813f0ede1e9c0f180ab02a603cc01180df006a215c42881430f5a12540f3804b0b8a09bc423804587b601142f741e381e6037c0a18241016d037e0a1813f0252008c24a829500ea17740f189b900961e9c12b80df092e0a3214ac495078a211c5118580849319fc3fb88568483054c01a8d5110ad08262e28a0481e726ac076c49110ad02fe037820b02ed008e225824909060924186802301da0e3c0e580bf01e608246a2884c84130a5424088d4830b11ac07040f3849229e4054802301da17cc2f640ed8afa092205fc2490afa008c2f9838f106609240c2802300860e5c14a88d504920c040238271083615ac2c685fb017e205c104832d109902fe18080bf0e1e03b2011c2490cfe0bd40cf85df08aa20cc12080230502093c05a879e804709241208023109a29e4268811f07d1008e12486bf029e21ec0798209030a1e7c40b80bf1bfa022c01180ec8483090421f445585ea177c0cf829511aa11541868248890308dc2404455915e09cc14082490666296c5b68605046e23644268695133e0cb422a85b887d3020c01142f585ea0fa4124849f14f113462be879e893f01bc05485c1052208b4240c29511aa2db4457445581ea047c620884c87d3092453c80a903cd0bd61248a79061a0f6c02581ca852b092414a807503c6012c17a83db14f10bd6124867f00ea078c02585d50bba0fa453c8d5101520c2c2f785970cb90a56124867f0ede0f142c082490d7e053c43d82950f3e159c079884c852b0a5453c8248852b095c034830b0529037e68a80df1a3109260a7887b0922236a0e7c4b1039d082620d89290cce0c3413185ad0c5a18e20c2c06f14f1051e16e854e81e7058409f820914f2061407988a70fc2038c0a34185841229e417a8209027e03ce0c280f30ce20d22104c13f02c201bc124857d107a08240b782f581ea0454620882111d2334c31f424980de04fc07182a90afa1f84453820902de051e07a81151042051c1908031198e0c441244185830a371a0b0c4d102c102fe17a80be887f10fc1858a7882c3053c43a81610bb6054c2d4867f08960d2435088af02522834288803282c3053c43a841b0902127c0b084550b4e170222ac291138e11520b0c41b029e21d4240849f02c215da240c06f06160a444e3828f045a1e041318257116615ac56b85fb0901127e26c85e9028607e424f816e8bd3170405b8277093e0a3a26cc14f10ea054c26c8a790b5300d445c45a7828615da2d2c069164115de4d58491117113660a7887503ae1e0417282ed0b820bec53481430e9a204220dc14f0b8617242e288751166075c24f84d90f02095c172825f05da170417d884702861d34408841b147205ba20dc41b008612442d08cd31172107c2308cf289b31724268c14f10ea12442be88b8893f01bc53c88b9029e124443a449784ee02da0ebc27303ae17040a18344887710ec295445580821e02227c5db10a1110e32f85ac883719bc20d442387762fca20dcdf51a8d10462d784d086cf082c0fc80b686cb012c0f1434b89ca19121a1cdfb0d6d084617882ef04210cfe298852f08ca12ea19cc4650a550cd625a8ae8818f11943294003860e09b4063800306be349c4418e1f15ba207a183cd27018e145c557880084db145c5578339060e031c62c8a0d04da04a440f880106862794227426d8a2e348c0018335092a3934344833908220d2c24c84e909b20cfc24b866b04da17a41df875104350cfe19f85a9077e1d841b085e30d590d2e28b833506ca0d9c5b284230b4a16a41a543078a2e000c19a8e3d092a39341b2836708e2139c62c8307091612642a2826d0836110c33544118822145c2738e808823031c2088455103e2994372881a88ab10440638517158a0c240ff8d53155e1394400441180060d7c0638bb28673031c731428389aa17ec16640c78a2e000c1af833908aa0cd420885210a86067c0638282860f1264238848b15fa0c1a208c7ed06120dfc0e88d3684eb09d4208449b84ae1b2a24cc6eb0a91115628b812f093e0ee40018335067e098c19c849b0cc2304c316867a866b19a419a849a86970d2c19f44238a2e199413684988697368c1a5433988e2000c1af8517141a386c19a833904da0d2c2e185c50a420a0e583887e84db197c2d38c12818f270414140a58a42210202fc53f0e9e1f92001cc4d0a2e12546318e4d11ea27543678a03026a1984348868f0c5a0cec24c826305ba0ee42d480c708aa170c2a285770452029418384430dee1cf421183e500be) (ReplayFast.packedGroup 6 0xf7622383d188ca14b20c5c841048e210c3d683d11912062a1e8c7ad1082210c1e888570d4216cc42643d186be1a245098aa9124e2b241b98b930c12130401543c38c0a172c356865f073a16321dec36700390c0e644824703170c0c274818a8767135463343a78d5e21521baca2700150d161dd8c1511e503e607c84ef08810d0e00487e8860b0c1400543418c2238aa189c0f51b5d04060808c40859715ac189856b0b9616441dd85cb141634a41dd85cb0ad616ac16e8231055e0eec2b585cb0e7216ac2c683dd06ea181c1f782cb08b50cf62b58739092209ba18bc30d107d0c562ff860706c10c4e2e58616861b00ec3f442af873a0aba183c2df06ee30dc178829c85c31534260854a85bf07640f5829c859712740e08878855f15ac2e587390b22163411c8231055e17fc30382cb05c20b7c1b085e708f60bd626b848a85bf07ac0ec8739053a0dc416f889c85c315ac2e5858d0b220abc1bb42cb8c0a17ec4518cd517bd0af630385ff0b960e745ef868484e7147436d426d88e6137c24541e786821ab414b8663046a0c7a0ccc1f50a0502ee23283b280ff1c5c09c406b860e1fe201cc83f04da2132013cd350d79002e03588270016208c01c882512d62c3c54c880519661f9a005c00b04e6079c01c882510521ea415e88050206009c13981e7057a201408182cb0796139c0ef810312ce0e8c1d2815d033202ec03f8cef0e010b2e2c1842112cd0af614a84fd0a0a2d3434b8342852b1af435c86991bf5079e0f38837052a17ec15e882d18b608b448c8d78857b01ac41381e7106e0a542fd82e102e625ac232814d07050a562ac86bd0d6e13e434b8b4c83cf079c4df427386321f9a135c96b0b8d097620a8dfa8197032c267406b80d6002e005883a845717ac60241e783ce086e27c8d7e84332d5c2f38c611302248204cc35d067901ae04c869b0072209410c806b161e201210cc69b0d6e026466988050d3635846fd409986d6026418c882283c701d40f141ed801200d2035c3ab0d7100862c180210659002e005806b104600e4412830f0436097441e822b090a0c7c10c866b03da1a1c1b6425d843600e4412806b1046002c1878689063e2b2410c825b890a19aa10dc06b104620a43d4821b09de191210dc00b00d6208c07f882902221ea43748039104a0c3c0af821b045701ac41188290f52191210dc48509ba19ac10d85e50d59082e2a983a683db043c40281090fce03fc0888039104a0c3c07a88290f52135424284ef09ca137410081bd035a19ac345815f09520c7c38c8181042a085c09c8789152a0a140348129105a12d40b8415f8d161a3410d406b99e2002e03589e1001620f40358a12801700e4412800b106611c40af81ed0b9a083458087e70a222a020f6cac502bf002c419806b0072209404c8ce709aa13cc4bb880504021b7c210892302bd002e0358447001602642588ce709aa13cc29782011009002e005882d00d600e44128d791246208c010832882bf2014411811d1046201455681ed065d01ae10585fd106e01ac3f385fb007220940af85db02f6097c2b38788841709740358039104a3244414822b0786160c01a88270f52086c10587190fce17ec4b5826b0aae096c0018a7d04c611d409c426b84ba01ac648882904560f0c2c18035104e1f9c4b584211aea1b9a12ec25d09ca20f403587e710521ea4648822b1aea29f4533821b07860e5c1ce83a50b0e161423a88330ea220b437483bd082200e4412826304ce0164217425d84ba1aa453d425d8f5220a401c8825107a3244115821b0786082c35085b306da2434419420b8cd20c5418b82bd091d04f61068ac480d701ac648813c80d7178434585e304160e5c12e883d1aea054c04c8977092620cc26a806a84bb054c04c86c9091e124c6ba851108de13542798805040e2294298843d169904f61158153013200242fd8829078625ac2c1813d0aae108424984f3100a081c1c1413d9a4e04f441e415f9246208a09ec22b1052086c0a980990bf60c241e1813d033e0b2a09ec039104a054c04c83090c5e160c09e85df105a108402482e907a22db45418d75104620cc116846f0cfa057a09ec56b007220940a9809906121cbc3a886550cba18b422885ad0b56099c09e839d05d22db41f28025047904f601c8825105a0ef4232813d14cd082e2fe88370bf60974411802115ed01ae33e844704162c04235843d00d62d3212ec5fd106e17ec01c882515f22482115c4ef175100e6290803881471a6c341407188e212d40558071014624ec0bc420b96021734298414784c628140e540d78b5616bc16e826a8073026406b8837007209cc0a3820b107a15f453c878906160b92105c491104d051e06b85db106d00e606b88370bb6035c41b83470cde00e449b8345028604fc05b8789048a08aa06bc5890b06054c41380d7006a20f206bc023092a012c0a3882d00ea160c06b831b14f235440548036828f035c01185cb066620a4105866706220c4c6a085891a52051c319420b81ae008c199882906420c7c01682330b1215ac69483bb0c6611e40a341ed84963032057c173015d035e4118827092220f433f8099069204fc6a280d6832f145434881971ade126428d81ec83cf18545be41e38bba0a420dfc5cd0701058e234825c826317f43018000806f177c2e085ef016e)) (q (ReplayFast.packedGroup 6 0x202c00487e5101203cc40384911042008440f8d450d36267c21f85b881e7148440584911042202433f8021103e1a6c00487e5101a1e943e580310226008c09c86ed0bce1c6c0798097026e101a09cc21506220c7c116822f046615f440d879b08220eda079c521101600243f288090f4a1f2c079811300461254025847100ea1c5c09c81d103b20b7c09b82d1141a150453b8a5d01ea0e5c0b7814307b602da09cc7a506ee0dcc16a818b0539044e4048521101600243f280231022172407985211016124441088090cfe008440f869b001220343d284711c7e21e41a28ad10a32199c2b98909064103ce290880b0922202400487e50046125402580e101e501c603880b681e7148440580090fca202401184710042207c410867f0d3620343d288111c7e106c43c834515a207042b98571121203ca010c521101600243f280210922156c4108113101219fc578802314f20d9c0e780a900e1044e0898521101600843568663063e1e9440683af0f961acc277815f01721cbc1908111047e085c38c855b00121f9409c849503b9044e08980210ab5044e290880b00121f94089881703bb012c07081cf8a42202c2488021101a204471f88f315a21acc3568c0f038213bc34580ec8227201c290880b00121f94089804903ba20240e7849110410776290880b0042012400487e50962082c252812917761ab460782b9193e1a1c0ee420b8a22111c60c882082271484405802100121f9425884910d66208426a83dc804320343d2825b00421914403402184b6148440580090fca044c56180f50042206c6d9809f1021044e12d86050c12206c18d8521101600243f2880d0d5e2b540af8ac304160e7c38980f50226038c12f824b06590776290880b09222084004880d0f4a0c0c12382c50b66077212dc521101617ec00487e5101a1e9412d860510360ebc4c1880684b7096c40484e509aa14844058491104200243f289ab089604a440b8a0d15a238fc28883d1896a0f4212dc6a909ba13bc290880b00121f943d2825b1776201a12dc031061e1f2c49181bd04b5092e125879a87f708dc26042978d3635fc4df8d950c222c5c40a41e78a5614c429384ba824b079c64f8297024a0fea10fc0090a42221209ac43d043d026609a809888c7118c2834567801220022afc0090fe50396072828e808b02a40aa83db008a33fa2a9c7a1029e1ed228ac01b0a29153e0218c5c8a7b189429cc3e3134114de27c8b528a67171426b451d88ea03f4246451b90b200243f54515803200442db43ef8ad60d12128c25110fd002e1f7800a855316940054037855200da281c6e3001513a629b800a89b3173c00544d78c1a002a07dc0fb001510de21b800a89a3157c00542ff85fe002a173c2e70015133e6d4800a899b25ec00544c19382002a253c53d001512866b8800a85570aa4155409f813e002a099c1330015127e560800a88331064005449d928e002a24ccc250015125e4f6800a836b06d400544859152002a17bc2f70015033e067800a89070aa455c44818b7a002a23dc9f3001511e64d6800a810f021c00540838106002a04ac2a901290a7e14f800a88d70aa4315408b8116002a049c2a901250a9e15482a685930b24005408f811e002a234c62900150b1e163800a859f0b3c005445b8c26002a22ac62300151086310800a8823189c005424f849e002a12cc25900150c06180800a849b093400543538d360d4a17ec1f712e10496304829702bd037606e88c10b210096084812509ca2a1c012878c8433135410c42c5894e070c07642c180ca0bf4005429b9216002a149c29b001505e60e1829282ef0b14005417580462162075c17701d605e206ccb0b001502860c3880b0dbe21d2048c4f908ba0f4202bc2e30ef1015607487ec802f005c29087ec802f03a440180550fd21a5413086d70c76005c3fe8c390b3e334c3f2401781d2200c36b862d0db2005c21085c50ad61fcc2d68263167207342e081750bbe0244116857e80ab03a4401858906921a5413086d70db2073431d805516ea14e4196892f00ae028202ac6950dae35442c483490db2073431d80b70ede14cc16084a11bc2228433c861f01b201520a6c46502e60532130c261082218441f18b470d6d11163088954888309546f1443b87ee12bc025441189f21042210c67f084217242b58d210c5a2f0a217c3bb0ba110b630d842c884319fc00b441187c637821fac61d0015082e60786af0d662b54561868b084a00bc10543bd88ca0ef2186c00906190fbe2ed8c3487d313ec0db43a7898e00721afcc2b00150a1600d801100320e42128c0090ff9089e49c800a843b00243fc41bb84a2002a072c9c701c906de0db83e3044d06de5e783ab1029062e28c8e848183210c3d6884103160c0c12380c106e6064c00480c8832706ec0db88f481930dc41788c9f088a0b8c27084cd10960cda060c7ad108621040c58193108e327c123835f06ba215c350836d0b920eec10e86af0d5a11dc30483e707ca0324060421d8776197c33089490509064e4208c9f0f5a210c0c58303092a1a9c12383e915921acc1d388570bf61814304868d10a20d841f28193043a1fa402580e087d3303c27784d51082091c64f87ad1086062c181836107ca064c3f483e907ce078436f880687d306ec0db8a0c87cb0dcc1bb835d0055) (ReplayFast.packedGroup 6 0x243578c890ab62b54331868b15860e1c212837306e20d840ec8717040231b410380510f422f745688022840f00241a583168403273c19d82d305bd042e08582c883bb054410841cd8d42035a0dbc44701ad06be24084a0831306cc010405780ae11620a6c4af0a4e007209cc8d9000621b2091c4fd0041039609c802081b700cc45b40bf8ace220a048c5270c1500ce10d803280ef08e4340403380ee00cc06b8551035e187c01980d70aca1af203ec1ed10fd01de048807d0c7a02fc30f8b590036004400c83910b961e040708076817f01f431e83090122170c05f865d042610f46ed85cb16dd01f618480910b8617242e2807d017e1974459843d01aa2dba048c55101210356308840b0dc102fe1848556812b15b42ff858e812302442ac8091029e0984184855716de1a9c35e840509aa06dc6ed81031499024630f8011027a024403bc19f06120e0c0a685cd041e01dc13c40918c3e004400c813d16b210842fd8a19045a08dc5aa830906620e0c1038122806707ec0198539006626841e38445012202545a985150032006c008838f072202fc23684f70d2a035467b8ca116de111c6e084710a2221e206ac0bf09ee00cc23686d30c6902fe22280910d2a2d4c2b080bf01b619fc33e8b71031203540e28b6e81ab1a9c0db8b0f16aa0a6c00d801100320e5422480d481b702fc34a8561088a02440198011003600641c88395071e0e4c5a98515012a1b54251864103120ef41b38b6f003a17241f7864d0b32376a05fc0331341024601984f9134100ce04a84450c3e00cc1008b5308ba02fa019c0db01ca187c2fd8095088a02440198a5b16dd00ce34a845d0012296c01982608123111404881c58036004400c851507220382072c61f0c3202542228ddb08ba13e405fc0bf0a59036e30f84450d2a158422e801b002200641ca83910b4502562228695012a111c22e8287179a036c30f84211792006c00880191b8214541ca8391096a2dbc06a85a281b7025414389a0812b025428080be81ab07346ed40bf8db619244d04095888a1a542d986d90db614d4338867f0c5a19040ee8095016e02fc2948367038a2a2c2698514817f1a542b084450d4e14c405f83e3036e06245b88515096a2c3c0198b550c6611242b58dda812b1a542d986d90db6077433f84450d4e035429880bf07560f8c0db801116e21454587830b0dba2d5404a829a81ab1a5436c86db0c8219fc2b0852901b603544d0864701c90776320862d0ce21a542b0804b088a0774100887f10f614c454589a10ad617145a985fb0c8e0ac40e28633016e21d406a882e840313e41f18b5283bb111434a8bcd0a7a14da0e7c55f10e907361ce82ca8317087443d418989f20f8c6e041778f421fbc1d7880082e304245a2832082d3210443887b5075d050e4208187110504e60c683e8826f12041278176818320fc0608854819303241ae837709c213d40154125857a13c2089c0f5023a299c27380208193091c1b98a5f03aa0322082c3d501ad00f625980750bbe0f340d2827b007a0f7c1f940f78c0a08dc19240dd8402008206bc0f702d2215c08988ef020a035c100820d0042221420680dc81af041406b80750bbe12d414684650d8e00742958433098e29fc69e85c10956073402581710026153a06bc16910ae044c477810501ae0c3c45387e1117204941608884824b05a442b863f024a23a206ec0dd11d104960b4885701ae248c07a840d19be008433a84d51b6500f60d2803c822705a442b850900422c3c06b410582260414477411382d2215c45387e10695035e0b48857114e1f8406b8113069623ba089c0d7020b05a442b8cd30225035e07b886f0046041406b816910ae142461c802109aa2b9a082c10511d1044e2848020820b041406b869b10de11ec29088850012200c01183670226294445c8071896a01d46678070822705a442b80f5021e00846748674820b05a442b8c4102d2215c06b810f19d235fa06bc0d701ef087c40140d782d2215c477886f114e1f8406b84b500ea03dc474840d0042080419a8ccf0c9e0ebc17f40f781ae01d425a816910ae21bc47785dd01ee26e433789e70936008474a879281af04140b4885710de008c47788a711720c8455f86630cce0c4435684270b12106c1dd818901ae11dc124410582d2215c47788a70fc203d408288e9081a335c01082010cea13543224105829e221406e88ee81ef008c24a84b500ea0d942ea40dd82d2196442b40af840e0082033c0f7020a049202fc67d0cf100f60b98075015e117c2df40218a42202c0108297103e019c41086a106d9009601281d1019d008601e85211016008440f80dd022630dc004880d0f4a0d6c02f88070f96249405984c0807b148440580dd001220343d2803d00be201a089c1130bf6148440584911042008440f80090fca184430f8bbf102a296c27c845d07a22042089c021103e1484405849110421a6c00487e50d6a13e41f18815080a157431d881b102e012c289833d01c22042079c3010aad0376290880b09222084079880701ba008440f88090a42202c00487e50d3635146a88a7906ce01bc27685b9048610fa06ec8090a42202c00487e501e6201c24888210cfe008c18c849514f2012c0378113045a0954121881b098a17142b582af022e04fc05a881102de0a0406e41138a42)))) (q (q (q (ReplayFast.packedGroup 6 0x3440668b6e84b700cc26a85fb049e0e742fd83b2849f22dc47385cb073a3042125c1b70186035a124c0b302a908fe27f82190b99089626a8a8d034d08262ed824883d708940b6c03302da07ec4a880be82db10e42f8803302da11ac32585f10c8e00cc11f824882db0fd432585f10c8e10e42fd84d5006605b4127826305d6092c10984cb04a208240f681ea841318b444182cd041201620b6c64b0be2191c21c803302da0bac127c23f051105b61b386490be2191c21c8033047e11e4196811d02da0e9c58c4249852209c44cf80690491092e2e680d884931aac5a0423f84aa11ac1264229815e0e0a112c5df08ca256a10fc4b500ea0cd42a786c68437034c0aa4207841604140698206843303ac0a842138a2a2d4a108c0d1019a376a107c0b301ad083605981648417034c33980d1019a081e14280a6840b034c003820180b205520ffc22504fa2aac05b407b8c0e13ac03d839b085507f614e83e7062a2fd20fac0590cf507ce259804a83e3197429881af0901031e0b980c683df13cc57341dd82f21eea0c0c18103b90446193831f02220c44254408f811e0b3a0f5c1cd06a9078e09081190f7507760918b5283b314440db88f310f5045608d81150f75075e6728cd707fa330411982fc837306bc05b41b38356069c29840738bbe119405b85c1036601cc01a843a836717042ef803507b506c62e08ca6835b18b42178058831b03ac05b4127831a049a010c1ad004106be0fa80208357081401041a9882600820d3c4fb0041068e0f88020833b07cc0104087810e00820ccc1a70041064e0d480208117022c010411b82360082090c1210041063e0fe8020830707fc0104115822a008208cc1190041047608e8020811f023c01041818a0a00820bfc183004105f60bf802082f3060401040d78daa035a0b2c6d901ad055636b80d682a31b6c06b413388da035a075c64101ad037e31d80d680b3016406b40d38362035a068c69f01ad033634e80d6818719f406b40b38cfe035a003c69501ad00160028006808b0c2c02240ad8372064a055c4b5077902a623982f4813b176c0eb401584aa078a009c0150025026e2ed8562812f0c04173409386160552046c5d9031d002e1fa800a8113095c1db40838066220a040c5dd088101b60cc802080c7067406b405f88ba035a027c009001e098201ac43d0869005e18e87cb02a20c7a007c00f00a2017c00b803500c608dc0278bdf0186226a027c04d0f960c74041808c809b01340278a950f61018e2608050806b005c007805100be1a6c01a8cd306d6018c492806c80c7334c010831d0f960c7c492831110b61ec46b285e700c61ddc04b81d90a9210742a584d508b2362403c8868802f014401a800900be19fc040801680c70c7c18888990bce1c04108837706e207ac16f82d90565014601a800f00a2002440087dd1146018c18e84910f96035c041808110d9020e61b8082810319fc66e802280c7014400780091002334c0318020806b003c02880350012200466980210102018e248849d1bfe035c4eb8deb08f620ac2fb808b00c606ca040c8a30fba0c7424887cb010221b40bc8083924a02cc0ee84bc8103275c06b8511126900d6288869b00be24d40078051006901b6010851b03de37ac407847b026602242748082806b00d4669809302f20c3c0408bdd10e60d6c03640938d3600846b2844c811b08b40e483fb10d10206027869b00be14442b0817904d201b6492808100da0e3426087cb0165020602f86bf071611cc23884750a4a02cc3c18219052901b618781790cd6130c491805f0d7e1a6c07f84cd01660c1c1ff869280bf124406b403586221a6c18f822f0999003e02888550d361eb44218009001e008427381e5123e1534288806d006a214406b808114d224ac09282f105de070c11487750a6a11641d1805e810702a42408083049e0b3a040c05109822152036c00f0042139c0f2854d08a2014442a858306ee0bb45e2844f0cb9003e02888550d3600243f48081001e01b42fb864316ee1ada036c69b00da0d4c6b282a316a9003e007800900a2215401a80d7011a014442a8009006a035c00783531bd61e9c15280ad0126002401a80d700a2268442a409380a2215400487e90bee02041a9800f006a035c6f587a7054a190c7154089885202da040c00f00a22154044842901010226004869b0156022401a80d7011b0d4c6f582a10f4d02260368093093a0d7c24f87a68103014442a869b016e021c066808101120d5c0c181a3173d0226028885500121fa42fb800f01121e9c1538d6502ca037c2aa8579109a135452e83970a1e12dc075408980a2215415280ad1871020605b8089010235945aa4081801200d406b80b701a603440288855082a0d046bd400f80a221546b2800f011a02045aa8d0706a605fc360400f80a2215434d800f01ae07b430c86b6801f014442a80090fd2046c723809b1aca003c34d8353090609ca02fca5d09162134237805e813700243f4811b0d36022c723847b0bee05f46f9825d035d018e2fb808b1c8e06ac05b84810306118c031405189ca2f7c24886af1912156c56a89f70d16109402883610ea60804103809b013a273c1b4420789ca2f7c1a5420189ca1abc3458bdf1912156c56a8425066e01443d6830d107e30dc1ad83f908061cc4171405189ca) (ReplayFast.packedGroup 6 0x65418080dd010e01bc0c24001809a1f2c6728c0f00fe17ec30180f3036602e4137885f110e000205cc86511260006000892480ff1f2c5a48c7b0d661ab405c84ef02bd01ce06e8113022e120405b808708ce1b7201ac073031a00d403f807d010603dc42080f1036e2cfc0f08875095e17b425c8e7281e3046c07881f880e700cc03940f981662bc2039c883006a1fb403f807d00e606dc07c88750bbe119425782390a5903e63da80f880e7063401a807f10f605242ef8465047206bc2e081b10aae037c075805900e611aa0d7c1af02660cfa0c6c03300fa01fc01a87ed11061814368807d00fe00d43f68859045621d40fb887b0bbe119416b8239067e06bc0d5818d036108e60d381a901fa2d4c06f865284571ed404180f9873a172c30282bf18b635e4608858d047203e2114c46500b2089605881b0842f337c42041ff88ca038402580b103fe06c20fbc1b7018607340b241e189e61ac433088fe8293125403e87b510ea0f142e5826f035a02860e5867a806b020c03f88710f6a01f435380a109e6049443a84b500ea177c23280b10d8e06c42e0803501be11ac2ab40a1829221d40f080a11081052603e860518b608b411b81eb108101fe03f8082826336cc43a410d839607d203fc225108204c4279807d00fe21d423280f3013e052422d84550fda2d4c081805f14ce14b4257887a80ff13cc1ce807f0fda040c249407f8b9613cc1ce8a5d10e21ed40a981750436122c249826d0a3a17f43018669021a121c0fb8361042e01fa112c9e7026106ce02c84d0826301f44b58131044a21d42ef846501e6196c0a481b2844b093443887b5043617ec0dcc2cf010e0652098c96b0d4e21040a181310fda0ba443a85df08ca03cc32d81b388b611540758b5300be06cc0dc8530826321c43da80a10b960e745de82bf197e04c410dc39d057e00b42778b0484230cac0ea81e283c3037408e8334823f08cc11d8ce505690046008849900be14b2063c059153a031a08dc0b3039a078408f8358819b033406f824a816302c408d420d896a0ce20f7c2611001071609085b6803b119400e852b0266017c0d480fd038a037c26c402d873a172c6bc85950b1a2fd4016856f0a1a0ea4396823c83c3073412441d5839a125a0cac117022602da082c0d1020905f60b981d482f305e41c082f902660734106417981662bc42e64137826614c203ec19510a2084447389e700f9046e09980aa81b302cc0fc83470252098c21140af8612067c0f0407d832a214410888e700fa226c3ea83ae80fb02bc0ca800f00f902be10888e700fa21fc0ca8851029e326c3fe407d815e00243fe836b00fa03740e684970236036409b411b876a046c3cc4137804206240bc81ee81b3069c0d48ddb090a0a7c3cc8351011605f409b40af90fe02bc06c887e8423148443f8195001e00ca047c469011d0826184822883df022c3cc41e180b2075621881ee832b0654110887e833b0df40ce82f706f5032618184f30d5e0324123868d0d1607840ea82b907cd06561b58251065225b40ca41f981660d220cac25304861e6208fc2ab068d044e0e68112822f073423d411382fa0d5203bc11311060c2403b41138922044c08b89e5023a047c07a80770b820bec09981f9015622dc0ca88e70d561b320cac8a30fba04941ce84d5091e14bc23884b111b101de08b89e5023a03d445187dd04e2082445b88e7024a0e742e584df12de123c23a80771af1044e0ca886d0226008a0cac7dd01ea04740f284e706e60ddc1ae835b05e20b6c0ca848d0e46103a0f5c11d066101ee229807a83af029c12583c4838311fc24d8392837b2a5c0c3c30f0b1221b20b6c92b006505361218a9082930a0c00840fd802217ec26a82cd002200cc076c49103f6220a00cc00901d10046019802f002203ac00c84c7015603b44a8856681db0044075802f0032131c05581a7006605b42328143047e053426a80ed11b2215440084711b1903b626a8187109a04ec3f44019802205b432585f10c8e00bc232843900662f3c53f8b55096a14540c3401181da00bc26a80110992041400c86c3005e00440d384c9020a00642fd84d500662b9c3598854803300cc46c801910f6061c0f5884c8033012c070821c802300bc23280110032196c07e82f90266054207ec5f5043600bc2fd84d50096038401986b3017d00662ef802e802300cc07e802f087211ac2ef801b003200441c7828508ca196c1f68305096a084a07ec02f08ca10e430785d9083e0a1400d8019071e0fb4143815081db06dc0a8402f83ae183c21c802f006625445e7402f842217ec26a8033097e131c26481a7020a083c12586b30fba228c45b886d11b2299c2388a5d077600bc07e8879073206f456886330382052411580ec8423075c019816d12a23074112885483af10e42fd84d50066093c0eb82110be205b46ed885113ce069a108c43903ae0844459824b11aa086c479851102a1075e21c81d70b8623140f7c0590416086a0ebc03309aa17ec127825b110e1f040f7845b03ae0ebc42341d7806610e412d825d03ae092c45784d514ce17ec1278313146107be019825b087209740eb824b115e135453380f50bf6093c5b781a7020a07bc56b8daf108d075e12d87c1110e00cc26a85fb049e10e42f8816d00b22dbc4238ad7097e069c11d81d684bb)) (q (ReplayFast.packedGroup 6 0x1f2008c02b006e00040f68010806f00dc669800680af18145098000800f001c01bc00103da0292003c007005700044cd807c803b06046bf400780fa001c11b8521000228a402a40118066053c4414007800e053c00081ed003a162442c4007829e00040f68883000200cc43887b500fa054c11b8ad70bf6181c2ff898f16da0e5c43a85df00ea027c228800702ea3354621400780fa00042e280a10ad60c3c49080ff090e12243358545032e004472d400580b20c240be40018a4200ac002887510e21ed401b8087000201f42738124800b01f40158037010e0004002820500dd0016015800100fa00dc043806f005601f404380370796015c3f680010b6221042738103000a2b9407c80b3000e177c0158b3f0b8217b405b814d1ce6024c2c98dc4800b1fb408184e70b8a077c43887b510b204ec4b383a3074a0574096851d091a2e2433480610bce0d8411882670009018637c878300c21494062854680df01c4441405780ae00ac1f54057805600dc420800100ae387c0ba405780fa021c10b802b80ae000401b808703ca01f4015806f015a0abc0cf805900f617ec30386050bfe1f744518a6905da0bbc1788657125611442a582e103860f9a03dc2af01a6172c0f28a6905de0bc403d892b1692346c3ee88010b1221b40e6835d01ae14442a4854b09b60ec40fe8095074202e2056c8b703d21fca037c02b00ae000403e8087040a0abc2af402b80ae000403e80ad006e021c0f2806f016a067c02c802b017a17ec30386050bfe1f74451886d06ee0bb432b83b108a20b8205ec0370002139c03e8087015a015c037855b049d02d615788b700e3181468d406f80de034c0cf80590b6a174a037c2af0e41015e000807d006e021c03780b500fa0004043803700de177c1e581e500ea139c03886070c0a17fc3ee80c901a61a8c436854d06ee0dcc1ae805680e301d42ef81e509ce02f4069805900e1015e17782f100ad01c648f81cd00c501be2ef81e5018e001c0f2800909ce1fbc3d083770a9a0bb4228806f0cba17142fd8070818f01d400385df09ce031c30385ff00de0326273856b0b8a1ce45ef854d0d0a11441cb809e818f01d400385df00de02f62e28c11072e1534228809e817308c41eb812b02b502a60e6806e813f0fdc0f983f0806f00dc05480070d72365435b81230c22084a01bc0b907d601f404380b9108208dc66f885902ea125401b8875078a2db40864037816602a405c8007010e01d43b7811500de012c0aa80eb013e18c401b40b98a7e02b600780008153021c000807d015202b405ac5750acd02b600080a90a7e0142054c087000201f42ba8882807b00f443a403b80760302043c4c1010d00b61ce80a91822138c01640a1874a08ec4c4409f831e068c05b4087810e00240508801010e000403e8051049a07ac04f8223116d0286043800100fa01442ad85fb0bfa180c12683011b6a06e42728bdf03ca29a42a68c890195021e000807d1106021c000834f12d600941088840810f021c3f6403d807a21ea043c88309ca01fc04f813080ff210444188710f6a0d2a038c1e514d20bbc1788125182205b41d1891f0a9a070c02b406f81a60802022c119038900d635b86b9024637ea018c0070d720f4c35b4001806600040bc8001006a21b409e8801008a23640db8030808b04bc0a5803182a200c45624035800205e4000807d061202bc11081b5037e1b9c07581510c0a2b5c11b87e9107e14440db8aaf109900c607585cc803b337c03e400180660002008c2670951000601a800900fa000400881ef0786157c00e81b7095e00240f7860508ca2514296401d806a004403e8001001207bc1e1855f0c0a087400e80f90056012c359804509aa13cc0d780b6805702cc351401d801207bc1e186050f421fbc3f580c902ce091c2008ce5181e0f941e08751058a02b43a18c5900560bcc1df80bd0b760adc1188298802300040fb807d006a004446c801d016600c407c807100de22da038c3cb073a0f1416581cb016a162c0c8403191b200ec11b8031116e01d407080b1009614ea018c3cb16da06b41e280a0803b007403b8031116e12d403a8335199a0d9c23280eb036100c646c83cb0b960e741e282cb01a606b40cf80a70ad21c7200ec86d19be0302008c03500fa00441e180f906ce007410f820c803b0f140b0810c802300440ff83c3001222bc42f87c1110e032408e8167048e303c672840106620b143a8822d18b216ec1df40118c0a030411b8db118b601640088465044900463e08887075d000603e803503ee002400081ef0f42087400880b30602007429984d704de157c2ef8465068e196c3168146803b00243d087ef0fd2191426e84ef0f9600c46728111046612a2008c00903de00442798db30d66157c2fd80f2802300240f787ef0f421fac0b380110fd2093418081950356021c0b182cf0abe17ec10d4011823e2492000c00100460074008406f86ce01c4011401d803a13cc6d98a9d01e605840d9401d977600ec70c801d078a01bc2e2890503e901be011807f0bf606cc13781608003000446c801180de0c0425a84650022155a037c8b70b9601ba00ec0dd096a0072037c1ad067a13440828498800301bc2798001049a2464561400180de13cc6d980010b8a031c4f3884680030c046d980010d66211c2fd855680df) (ReplayFast.packedGroup 6 0x17c048806d067d004e29080190fda001c009834f110600f40818047005200dc038839712cd00a629080190fda001c0098cd31081004e2908047005200c401b8013110500a6290884100ca01740848d7f007a13540c0806101cd009617d85c100da04da003c521000e1fb406583970206259c24984f30105007602b802d08ca155c0f881330901001e29087ed008e032c00383971412210200cc521003200740418c030a420094023809b006e00a4109807d004f0314013832e80531a940144007800e016a00ec5211a4e02fc00c8055004a026c01585210039009629080550032008443887b5004a020c4f383af0a42015c04181050602033c163829300d900960848025020e0172012c02500cb148443887b500ce2102012c301004901762908009110500160028c5880b3076c02e4053819210cc03d4011820a011c00840418082049a01cc5fb00e1004e1978039023204840004007802601bc0038394805305fc1aa4005810a2b42001c589000600cc0024027808a078a009c119099d00160018013000603b401380048027014c02c819f00d611940148013040d004602b8094800b00440028065021e061c19040658022279c0024011802202bc0608064802327a4002c003033e0014008806b80d6014c02c81010415018e42c88710f6a018a035c0d300a601640eb406580b203fa010c3431081004601080110182124442c88710f6a220c031c30f00c900860018208800b000c0108005045201ac28d830f00c62a5c0bb406383aa01cc035851b039a067c54c80630ff101ce0698053036e09ec08b82c280d72104060800900e61fa2002c0050043000c03580790922220c0a1811d01ba05a421b802080f3067c42080c1001203a4082805700ea1194070830103420a2a035c00303f5018e069805300b2029c1dc806318b100e60498079072e17ec2728ad30335000e05480390006014c04f40038a4200e40078859000621ec0d280f7011e022c3dd847f014500e601c806b0922220a035c0b700a2220c43887b510821a241d7811b033500e601c806b027202de2728123059901ae03580f1034a014c05b80ac81e301ac2fd850a816f11f4352867880d7047c01cc03900d6343c05640b5872e01c2035c06b1a4e21546698183158901ae693880110da215408480f1124100e601c806b0bf602dc0d28895061202d205bc50b027101ae01c806b1a4e04e2035c47d00d61024029819f019102d60cf80f904ea02d2035c053096605cc20b827b01e60ab417581451b9e3a1c05b4039807217ec0358a13037a2002035c50b10a900e607d812500d600e4726804d00ce04e2092c6a5034a014c5ea4095812a09fc16740f1845a03c2091c5fb023f00dc078406b80d61faa033cc8900cd047602a800910b2220c5938a130bf603c208dc5fb01f500063558000822f070400040d581aa0002046c08d0001044e571800082231014000410d826a0002082c1bb0001002e005800081f703ec00040818102000204ec09d0001005600a80008147028c0004101885a000207fc5030001004e00980008137026c00040e781ce000207cc2e5000103de33b800080a7014c00040f385760002078c3c90001035e20f8000811302240004097812e0002014c0290001032e253800081933a7c00040c799720002062c17b000102f6521800081732d0400040b588ae0002056cc1d000102964ca800081430724000409f8892000204ac3750001024e2ce8000811f0914000408b84ae0002043c3ad000101f630d800080f7166400040798b360002038c5a1000101be2bd800080c315e4000405b844e000202bc3f50001011e2ed8000807b1864000403784aa0002016c5dd0001009e1b1800080231064000c0270001001e12c8121065d00060008011008e07b401e8841005a001c03e896b019e074406e806d00aa042417488750bbe2a1c0ab805b0252015c13b803708f5015e420851b07b22482010c1150041011e003829a807b00b410440378cda0d32016c1fb000207b40418c03000100860c4802101160772013c0271a4e0002013c00103da009c0168521000e25ac000888310820154210824d059e00ac0478bcb065e064c35d402d8a42150a013c00100fa07b40038037007a294c016819d000e000403e888300aa10840848026805b01f41ce81530aa600b42fd814f110605d466a8a5c807b00dc003800103da25ac023803d00ae00ac0ce403d800e25ac000888310ea01542108109005609ac01e8326808f1484000807d000e220c43a885902ea108403a85df0a2e09ac023828f0c5a171413184430d9100de003800103da25ac03e8333009a00dc5298079045a00b42fd806100de0b3c174800710020a540cc837e805b01f42e58007169200b2037c07d14a601840c1837880c301f4199804d00f208b4529800711061af4163829f030100de01b830f152e015e00384c1100100f635e8181045a17e416340378002000c0f680370a4200f201bc0010006001c0f6896b0a4201f42e2856b000207b4003888310ea21ec21080750bbe12cc135862d0ba216b41dc82631a920a2a003c07d00ae001c008c00103da07ec04140078a42001c008802b8206077c13240078a42001c00081ed06dd004600081ed000e0fac02a4007800201f401b800700660902003c02b0022001c01b81ef0202))) (q (q (ReplayFast.packedGroup 5 0x4543dd84f30082010c63880f9159201c413b85c10ca20d9c09b401f8a42210442c8d9f0033148400c8033001e21046bf802510b21484003803d008e027400f87bb00a603e433785d6804b14846bf801f01aa2c3c0c0401f8a4200f404480010f76023c05e40198032005c00f85210006001c00784910076008c04e802108e2058443c83bb0a2208645688367025205bc03480291055007e00b801f0a42001c023809d0f7601a407c82fb0b820d9c318401f8a42001c4418017008e027469387bb0166175c07c40178a4200640608027001e000c2488047003e08540478021009a00ac451886d01b60c3c2e48b0f124a00b411a88d9002e1f2c23883bb013221e43c28aa50a461bdc25f8011015a02d2010c007016200942e080fd0aad007e001804709220084026802b01b6228c436882b0b922c3c187801f0116249411780170f961e1455286f7005a23641dd8011000a0e5c25f80d700e100b600380dd096206dc06680e50a5d00ae001804d09220ebc1c4838707fe221c42d85c9129e091c008816b0c6d00a63ac8385075d008600384b500ea00842df40278a42006406088830a42018c00c4025800e000c23284b501c214b40db804a8043001c03484b5010e1b1a00cc019000e011c18080cb013a0aa41c740198a42006434d8033001e21046bf84d5151a00d200cc057008e0c0406580130032007605d80968033001c001810500d200fc085828a80271484007807e802300241f08df7046a270a004c153000f14840048007017e00dc0504007801200dc00384f315aa1acc02383970071001e00480370022001c0238013065e031c0378044802700b4004803701360092008c00909ca33c456140098a42001c004804f00a200840f789e70a42001c0278051001200840bb801306020042009c01900ae119400e802d0ca6069c0d480df1bc1001e29080030fda1ed44388019000e004c0418027020613cc01481cf00921724533818b0d8a030c0db80590926324424686090c0211bc3328361095a04a40ac8157079e074c2d585af05ba0a72014c5210fda040c00c8029013600dc046821301a2017c101802d014a0592014c52108ca00b427987ed108200a432e85fb02e100a629080330286210423280190fda1704099852d0a6212bc0e881c7031603bc0fc8858804f1484001801900261fb40238029013600dc01281cf03b2009c03e821301a200ac107824b10b2323c0c5402b803200bc075864900da079a013c521006e009a012c521004a02340d382128053000c290801900661fb44208143021200940e781d912462af2012c52100321194012865d021a196c3b5821301d6) (ReplayFast.packedGroup 3 0x54003400592da001a001c1110012003c00c85210012003c009800b0182000c24880e3008e0084024802b009a005c451886d01b6236418785c907760c7c116822f046a2a942f386f70f0600440028397097e02b4038400b8012003c009800d0015005e00384b101860502005c01d019500260018521000e220c00980e3002e007c09f8023092a012c0708875001607e4290800300120eec199888310e23a3428f8ad118d2100200fc5211082018c0038301019e279c06e400b80160d2200bc52100fd004e0888013001e005c00cc491000e000c0118021083603640b040138a42001c00f80131106050c00c8047013a)) (q (ReplayFast.packedGroup 1 0xc0028037008e044c191832b000203d404f80b90126001c0048081071e265c17d85c100361184005400d8536000a003c077000d002e05580068013) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480438 : (runProg 6 (evenMask 217) (s2480438,get4 s2480438 0) p2480438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h42 h44 h56 h58 h59 h60 h64 h84 h89 h92 h93 h94 h95 h106 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,(R u37 Z1885 37),Z2762⟩,⟨⟨Z284,Z4074,Z284,Z284⟩,(R u84 Z1000 84),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨Z452,(R u120 (R u84 Z1221 84) 120),Z2370,Z3375⟩,⟨(R u93 Z631 93),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2537,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z840 65),(R u37 Z1909 37),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z315 7),Z4094,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1060 93),Z2209,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z483,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2404,Z3445⟩,⟨Z685,Z1728,(R Z2593 u122 122),Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z891 84),(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z339 7),Z4119,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1108,(R u37 Z2278 37),Z3225⟩,⟨Z523,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,Z3521⟩,⟨(R u7 Z723 7),Z1791,Z2646,Z3915⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4039,(R Z164 u20 20),(R Z164 u20 20)⟩,Z915,(R u120 Z2051 120),(R u57 Z2924 57)⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,(R u71 Z1158 71),Z2339,Z3317⟩,⟨Z574,Z1562,(R Z2484 u128 128),Z3644⟩,⟨Z772,(R (R Z1842 u44 44) u164 164),Z2700,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z801,(R u101 Z1891 101),Z2773⟩,⟨⟨Z288,Z4080,Z288,Z288⟩,(R (R u84 Z1018 84) u92 92),(R u42 Z2135 42),(R u57 Z3106 57)⟩,⟨(R u42 Z456 42),(R u120 (R u84 Z1226 84) 120),(R Z2377 u106 106),Z3385⟩,⟨(R u93 Z644 93),(R u37 (R u1 Z1672 1) 37),Z2557,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4003,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z856 65),(R u37 Z1915 37),Z2799⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,Z2220,Z3166⟩,⟨Z493,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2411,Z3471⟩,⟨Z696,Z1750,Z2613,Z3901⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,Z897,(R u101 (R u71 Z1988 71) 101),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z532,(R (R (R Z1390 u89 89) u92 92) u95 95),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3547⟩,⟨(R u71 Z742 71),Z1817,(R u60 Z2655 60),Z3919⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4044,(R u84 Z181 84),(R u84 Z181 84)⟩,Z935,(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z401 1),Z4157,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1171 71),Z2343,Z3321⟩,⟨Z581,(R Z1579 u29 29),Z2488,Z3661⟩,⟨Z777,Z1855,(R u37 Z2712 37),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z805,(R u101 Z1898 101),(R u120 Z2781 120)⟩,⟨⟨(R Z295 u69 69),Z4084,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1022 84) u92 92),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u42 Z460 42),(R u57 Z1244 57),Z2382,Z3413⟩,⟨(R (R Z673 u30 30) u142 142),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,Z871,(R u101 Z1934 101),Z2821⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1092,Z2256,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z505,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2418,Z3493⟩,⟨(R Z703 u94 94),(R Z1759 u106 106),(R (R Z2619 u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4028,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z903 84),Z2011,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z363 71),Z4131,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1129,(R u101 Z2317 101),Z3251⟩,⟨Z541,(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),Z2463,Z3560⟩,⟨Z758,Z1825,(R u84 Z2677 84),Z3925⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,(R u84 Z944 84),(R u57 (R u42 Z2067 42) 57),(R u121 Z2937 121)⟩,⟨(R u65 Z424 65),Z1196,(R u42 Z2347 42),Z3325⟩,⟨Z594,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3668⟩,⟨Z785,Z1867,(R u101 Z2729 101),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z821 1),Z1905,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z306 7),Z4090,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1049 u5 5) u29 29),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z472,(R Z1256 u29 29),Z2389,Z3425⟩,⟨(R (R Z678 u30 30) u142 142),(R u42 Z1723 42),(R Z2588 u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R u101 Z1939 101),(R u120 Z2833 120)⟩,⟨⟨Z334,Z4113,Z334,Z334⟩,(R (R Z1101 u30 30) u150 150),(R (R Z2272 u106 106) u124 124),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z515,Z1358,Z2430,Z3501⟩,⟨(R u7 Z713 7),Z1765,Z2642,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4035,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z907,(R Z2034 u56 56),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4145,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1143 7),Z2332,(R (R Z3260 u95 95) u128 128)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u93 (R Z1499 u89 89) 93) u95 95),Z2474,Z3613⟩,⟨Z768,Z1834,(R u120 Z2685 120),Z3929⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,(R u84 Z950 84),(R u57 Z2080 57),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨(R u42 Z444 42),(R u84 Z1213 84),Z2358,Z3352⟩,⟨(R Z598 u92 92),(R (R (R Z1653 u92 92) u94 94) u95 95),(R u121 Z2519 121),Z3696⟩,⟨Z791,(R u37 Z1873 37),(R u101 Z2742 101),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z285,Z4077,Z285,Z285⟩,(R u84 Z1006 84),(R Z2112 u106 106),(R u121 Z3040 121)⟩,⟨(R u42 Z453 42),Z1222,Z2371,Z3380⟩,⟨(R u93 Z635 93),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2541,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3999,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z843 65),(R u37 Z1910 37),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z316 7),Z4099,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1064 93),Z2217,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z488 u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2406,Z3446⟩,⟨Z687,(R u42 Z1729 42),Z2594,Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z892 84),(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨(R u7 Z340 7),Z4120,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R u37 Z2290 37),Z3226⟩,⟨Z525,Z1387,Z2450,Z3524⟩,⟨(R u7 Z725 7),Z1799,Z2647,Z3916⟩⟩,⟨⟨⟨Z178,Z4040,Z178,Z178⟩,Z917,(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,(R u71 Z1161 71),(R u42 Z2340 42),Z3318⟩,⟨Z576,Z1563,(R Z2485 u128 128),Z3645⟩,⟨Z773,(R (R Z1843 u44 44) u164 164),(R u37 Z2703 37),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z802,(R u101 Z1892 101),(R Z2776 u56 56)⟩,⟨⟨Z290,Z4081,Z290,Z290⟩,(R u84 Z1019 84),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨Z457,(R u120 (R u84 Z1227 84) 120),(R Z2378 u106 106),Z3386⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2560,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4004,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z859 u89 89),(R Z1931 u166 166),Z2804⟩,⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,Z2221,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z496,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2412,Z3472⟩,⟨(R Z699 u94 94),Z1751,(R (R Z2615 u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4024,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z899,(R u101 (R u71 Z1997 71) 101),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z344 7),Z4128,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1126 u94 94),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z535,(R (R Z1391 u89 89) u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3548⟩,⟨(R u71 Z746 71),Z1818,(R u60 Z2661 60),Z3920⟩⟩,⟨⟨⟨Z182,Z4045,Z182,Z182⟩,(R Z938 u20 20),(R u120 Z2057 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z415 65),Z4160,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),Z2344,Z3322⟩,⟨Z583,Z1606,(R u57 Z2490 57),Z3663⟩,⟨Z778,Z1858,(R u37 Z2714 37),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R u101 Z1899 101),(R u120 Z2783 120)⟩,⟨⟨(R Z296 u69 69),Z4087,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1023,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z3129 u29 29)⟩,⟨Z461,(R u57 Z1245 57),Z2383,Z3415⟩,⟨(R Z674 u142 142),(R u101 (R u65 Z1703 65) 101),(R (R Z2566 u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4009,(R u65 Z62 65),(R u65 Z62 65)⟩,Z873,(R u101 Z1936 101),Z2824⟩,⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1097 u30 30) u150 150),Z2258,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z509,Z1341,Z2420,Z3495⟩,⟨(R Z704 u94 94),(R Z1760 u106 106),(R (R Z2620 u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4029,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z904 84),Z2022,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),Z2325,Z3254⟩,⟨Z546,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),Z2465,Z3608⟩,⟨Z759,Z1828,(R u120 Z2679 120),Z3926⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4066,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z945 84),(R u57 (R u42 Z2070 42) 57),(R u121 Z2939 121)⟩,⟨(R Z436 u89 89),(R (R Z1205 u20 20) u56 56),(R u42 Z2348 42),Z3327⟩,⟨(R Z595 u92 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3670⟩,⟨Z787,Z1868,(R u101 Z2732 101),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),(R u37 Z1906 37),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z311 7),Z4091,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u93 Z1051 93),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z477,Z1288,Z2392,Z3427⟩,⟨Z679,Z1724,(R Z2589 u122 122),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4015,(R u65 Z66 65),(R u65 Z66 65)⟩,Z884,(R u101 Z1940 101),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z335 7),Z4116,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1102 u30 30) u150 150),(R (R Z2273 u106 106) u124 124),(R (R Z3209 u94 94) u122 122)⟩,⟨Z519,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2432,Z3503⟩,⟨(R u7 Z714 7),Z1773,Z2643,Z3912⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,Z908,(R Z2035 u56 56),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),Z2333,(R (R Z3261 u95 95) u128 128)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1558,Z2476,Z3632⟩,⟨Z769,Z1837,(R u120 (R u84 Z2686 84) 120),Z3930⟩⟩,⟨⟨⟨Z267,Z4071,Z267,Z267⟩,(R u84 Z952 84),(R u57 Z2083 57),(R u121 Z3036 121)⟩,⟨Z446,(R u120 (R u84 Z1215 84) 120),Z2359,Z3353⟩,⟨Z599,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u121 Z2523 121),Z3742⟩,⟨Z794,(R u37 Z1879 37),Z2753,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3961,(R u1 Z10 1),(R u1 Z10 1)⟩,Z799,(R u101 Z1889 101),Z2771⟩,⟨⟨Z286,Z4078,Z286,Z286⟩,(R u84 Z1008 84),(R u42 Z2124 42),(R u121 Z3041 121)⟩,⟨Z454,(R u120 Z1223 120),Z2375,Z3382⟩,⟨(R u93 Z637 93),Z1659,Z2547,Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z847 65),(R u37 Z1911 37),Z2796⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4100,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u93 Z1067 93),Z2218,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z490 u106 106),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2408,Z3469⟩,⟨Z691,(R u42 Z1732 42),Z2600,Z3897⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z894 84),(R u37 (R u7 Z1973 7) 37),Z2858⟩,⟨⟨(R u7 Z341 7),Z4121,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1123 u94 94),(R u37 Z2294 37),Z3227⟩,⟨Z526,(R (R (R Z1388 u89 89) u92 92) u95 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u71 Z733 71),Z1813,(R u60 Z2649 60),Z3917⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4042,(R u84 Z179 84),(R u84 Z179 84)⟩,Z928,(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z389 1),Z4153,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R u42 Z2341 42),Z3319⟩,⟨Z577,Z1571,(R Z2486 u128 128),Z3647⟩,⟨Z774,(R (R Z1844 u44 44) u164 164),(R u37 Z2706 37),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z803,(R u101 Z1895 101),(R Z2777 u56 56)⟩,⟨⟨Z291,Z4082,Z291,Z291⟩,(R (R u84 Z1020 84) u92 92),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u42 Z458 42),(R u120 Z1228 120),(R Z2380 u106 106),Z3388⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4005,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,(R u101 Z1932 101),Z2806⟩,⟨⟨(R u71 Z322 71),Z4104,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1088,Z2222,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z499,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2414,Z3488⟩,⟨(R Z701 u94 94),Z1754,(R (R Z2616 u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z901 84),(R u101 (R u71 Z1999 71) 101),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z361 71),Z4129,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1127 u94 94),(R u101 Z2313 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z538,(R (R Z1393 u89 89) u95 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3550⟩,⟨(R u71 Z749 71),Z1819,(R u120 Z2674 120),Z3923⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4048,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z940 u20 20),Z2059,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z418 65),Z4161,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,Z2345,Z3323⟩,⟨Z587,Z1614,(R u57 Z2493 57),Z3665⟩,⟨Z779,Z1865,(R u37 Z2716 37),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,(R u101 Z1901 101),Z2784⟩,⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1030,Z2170,(R u121 Z3132 121)⟩,⟨Z467,(R u57 Z1250 57),Z2385,Z3417⟩,⟨(R (R Z675 u30 30) u142 142),(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,(R u101 Z1937 101),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1098 u30 30) u150 150),Z2267,(R (R Z3205 u122 122) u128 128)⟩,⟨Z512,Z1353,Z2424,Z3496⟩,⟨Z705,(R Z1762 u106 106),Z2639,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4032,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z905 84),Z2026,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),Z2329,(R Z3258 u128 128)⟩,⟨Z547,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),Z2468,Z3609⟩,⟨Z761,Z1830,(R u120 (R u84 Z2680 84) 120),Z3927⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4067,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z947 84),(R u57 (R u42 Z2074 42) 57),(R u121 Z2940 121)⟩,⟨Z440,(R u84 Z1209 84),Z2349,Z3328⟩,⟨(R Z596 u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2506 57),Z3689⟩,⟨Z788,Z1869,(R u101 Z2734 101),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z827 1),(R u37 Z1907 37),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z312 7),Z4092,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u93 Z1054 93),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3142 121)⟩,⟨Z478,Z1296,Z2394,Z3430⟩,⟨Z680,(R u42 Z1726 42),(R Z2591 u122 122),Z3867⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z885 u20 20),Z1957,(R u120 Z2837 120)⟩,⟨⟨(R u7 Z336 7),Z4117,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1103,(R (R Z2275 u106 106) u124 124),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z520,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2435,Z3505⟩,⟨(R u7 Z716 7),Z1787,Z2644,Z3913⟩⟩,⟨⟨⟨Z159,Z4037,Z159,Z159⟩,Z909,Z2048,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4147,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),(R u42 Z2335 42),(R (R Z3262 u95 95) u128 128)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1559,(R Z2482 u128 128),Z3635⟩,⟨Z770,(R (R Z1839 u44 44) u164 164),(R u84 Z2689 84),Z3935⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4072,(R Z269 u5 5),(R Z269 u5 5)⟩,Z969,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨(R u42 Z447 42),(R u84 Z1219 84),Z2365,Z3359⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u121 Z2525 121),Z3745⟩,⟨Z795,(R u37 Z1880 37),Z2758,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3962,(R u1 Z15 1),(R u1 Z15 1)⟩,Z800,(R u101 Z1890 101),Z2772⟩,⟨⟨Z287,Z4079,Z287,Z287⟩,(R (R u84 Z1017 84) u92 92),(R u42 Z2126 42),Z3105⟩,⟨(R u42 Z455 42),(R u120 Z1224 120),(R Z2376 u106 106),Z3384⟩,⟨(R u93 Z641 93),(R u37 (R u1 Z1666 1) 37),Z2553,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),(R u37 Z1913 37),Z2797⟩,⟨⟨(R u71 Z319 71),Z4101,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),Z2219,Z3158⟩,⟨(R Z491 u106 106),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2409,Z3470⟩,⟨Z693,Z1735,Z2606,Z3898⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,Z895,(R u37 (R u7 Z1974 7) 37),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z342 7),Z4122,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1124 u94 94),(R u101 Z2304 101),Z3231⟩,⟨Z529,(R (R (R Z1389 u89 89) u92 92) u95 95),(R (R Z2457 u44 44) u176 176),Z3545⟩,⟨(R u71 Z736 71),Z1814,Z2650,Z3918⟩⟩,⟨⟨⟨Z180,Z4043,Z180,Z180⟩,Z932,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),Z4156,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R u42 Z2342 42),Z3320⟩,⟨Z579,Z1572,(R Z2487 u128 128),Z3651⟩,⟨Z775,Z1845,(R u37 Z2710 37),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,(R u101 Z1896 101),(R u120 Z2780 120)⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,(R (R u84 Z1021 84) u92 92),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u42 Z459 42),(R u57 Z1239 57),(R Z2381 u106 106),Z3390⟩,⟨Z665,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z869,(R u101 Z1933 101),Z2817⟩,⟨⟨(R u71 Z327 71),Z4106,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1089,Z2254,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z503,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2415,Z3491⟩,⟨(R Z702 u94 94),Z1757,(R (R Z2618 u59 59) u179 179),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z902 84),(R u101 (R u71 Z2000 71) 101),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z362 71),Z4130,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1128 u94 94),(R u101 Z2316 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z540,(R u93 Z1493 93),Z2462,Z3551⟩,⟨(R Z754 u95 95),Z1822,Z2676,Z3924⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4049,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z942 u20 20),Z2064,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z422 65),Z4167,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1184,(R u42 Z2346 42),Z3324⟩,⟨(R Z593 u92 92),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2497 57),Z3666⟩,⟨Z780,Z1866,(R Z2722 u181 181),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),(R u101 (R Z1904 u69 69) 101),Z2788⟩,⟨⟨(R u7 Z304 7),Z4089,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1044 u5 5) u29 29),Z2185,(R u121 Z3136 121)⟩,⟨Z469,(R u57 Z1251 57),Z2388,Z3424⟩,⟨(R (R Z676 u30 30) u142 142),Z1712,Z2586,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4011,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,(R u101 Z1938 101),(R Z2830 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4112,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2270 u106 106) u124 124),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z514,Z1355,Z2427,Z3500⟩,⟨(R u7 Z710 7),(R Z1763 u106 106),Z2641,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4033,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z906 84),Z2029,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),(R u42 Z2330 42),(R (R Z3259 u95 95) u128 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2472,Z3610⟩,⟨Z764,Z1831,(R u84 Z2683 84),Z3928⟩⟩,⟨⟨⟨Z189,Z4068,Z189,Z189⟩,(R u84 Z948 84),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z443,Z1210,Z2353,Z3351⟩,⟨(R Z597 u92 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3690⟩,⟨Z790,Z1870,(R u101 Z2736 101),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,(R Z833 u145 145),(R u37 Z1908 37),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z314 7),Z4093,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1058 93),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z480,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2401,Z3443⟩,⟨Z682,(R u42 Z1727 42),(R Z2592 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z887 u20 20),Z1958,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z337 7),Z4118,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1105,Z2276,Z3211⟩,⟨Z522,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2437,Z3506⟩,⟨(R u7 Z722 7),Z1788,Z2645,Z3914⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4038,(R Z162 u20 20),(R Z162 u20 20)⟩,Z910,(R u120 Z2049 120),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z370 71),Z4148,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1149 7),(R u42 Z2336 42),(R Z3263 u95 95)⟩,⟨Z573,Z1560,Z2483,Z3641⟩,⟨Z771,(R (R Z1840 u44 44) u164 164),(R u120 (R u84 Z2692 84) 120),Z3936⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4073,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z997 84),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨(R u42 Z450 42),(R u84 Z1220 84),Z2369,Z3372⟩,⟨(R u93 Z628 93),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u121 Z2529 121),Z3746⟩,⟨Z796,(R u37 Z1883 37),Z2760,Z3955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480438 ok2480438)
