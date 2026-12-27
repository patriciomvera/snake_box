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
private def s2480438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033172047) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 1728595) (lf 13946306041455445885018)) (node (lf 918828891648401540) (lf 7449485359) (lf 139103053766813) (lf 3277089)) (node (lf 99516339626117) (lf 17114341559) (lf 486445941139456068) (lf 1597447)) (node (lf 1302559) (lf 114912455614601) (lf 15906726061) (lf 139649520484396))) (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 1761367) (lf 8389492828)) (node (lf 1140957193) (lf 106114751783085) (lf 69825364451415) (lf 3178821)) (node (lf 100615985504407) (lf 4362469408) (lf 495452590436827174) (lf 16912449543)) (node (lf 35736342749209) (lf 1794253) (lf 69826438324271) (lf 13087719478))) (node (node (lf 73735) (lf 8486322024707295297670) (lf 123159866687640) (lf 3187075)) (node (lf 14027071633) (lf 3691405347) (lf 53332690051105) (lf 3178845)) (node (lf 119307817394327) (lf 55530236715013) (lf 15638257865) (lf 125354526933016)) (node (lf 123705863954589) (lf 14832771277) (lf 130857723298000) (lf 123158187999296))) (node (node (lf 110511187370117) (lf 1417261) (lf 53332555816989) (lf 3211535)) (node (lf 29139004497941) (lf 3691397142) (lf 6913040483) (lf 3187075)) (node (lf 981871590655615122) (lf 98531217821735768159698950) (lf 16846266603) (lf 126454307012636)) (node (lf 1335331) (lf 1958095) (lf 2056419) (lf 15302418532)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436734566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148056227) (lf 6107619411) (lf 2072827)) (node (lf 385055) (lf 16040468655) (lf 139103053652125) (lf 3260709)) (node (lf 1237015) (lf 1499295) (lf 125909316706469) (lf 13422878792)) (node (lf 10805829787) (lf 8560226109437932765320) (lf 16980484325) (lf 13087703092))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 47834259308566) (lf 139105000063196)) (node (lf 3288473609) (lf 11879686289) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 118209782145171) (lf 581699) (lf 8781695141208057757862) (lf 85772107743256)) (node (lf 35736342732825) (lf 1794243) (lf 16040943847) (lf 117659958689846))) (node (node (lf 1122439) (lf 96768164659336) (lf 6376104027) (lf 3252619)) (node (lf 1543675923) (lf 3557179412) (lf 53332622934048) (lf 3211615)) (node (lf 720660063086346376) (lf 6778560517) (lf 1908965) (lf 94568469331996)) (node (lf 88521223381137) (lf 13758931085) (lf 130857454665904) (lf 139650862661696))) (node (node (lf 13490069641) (lf 130304007577771) (lf 6510321741) (lf 3326223)) (node (lf 3556974613) (lf 16577388711) (lf 6913024035) (lf 10201653272)) (node (lf 414348759850500108) (lf 8486466157489704943750) (lf 1941613) (lf 100067101294636)) (node (lf 11208532131) (lf 53331750363153) (lf 17114783975) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 17047347326) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 6241804357) (lf 2056427)) (node (lf 1187975) (lf 1433767) (lf 1135028616763637916) (lf 3227943)) (node (lf 30238650327059) (lf 17114259631) (lf 1044961022799544484) (lf 14362001415)) (node (lf 1302683) (lf 647245) (lf 16980484269) (lf 117659824472116))) (node (node (lf 10000375941) (lf 10846928735012479320070) (lf 9076770979996205891734) (lf 69827176546398)) (node (lf 5436219409) (lf 11879686289) (lf 140202833862871) (lf 3195211)) (node (lf 18143619768341) (lf 1630403) (lf 1908841) (lf 105563317338136)) (node (lf 35736342700049) (lf 1679437) (lf 17114718383) (lf 138550679928886))) (node (node (lf 1122313) (lf 127555161342088) (lf 16846135515) (lf 3326211)) (node (lf 14161191059) (lf 1482916) (lf 123710025212113) (lf 3342687)) (node (lf 972865490711134344) (lf 125907571875973) (lf 7449976939) (lf 10469531676)) (node (lf 123705863938193) (lf 1695823) (lf 1007667) (lf 1695811))) (node (node (lf 86321394720901) (lf 792728653582860428) (lf 68725987057693) (lf 3211543)) (node (lf 3556941829) (lf 2056363) (lf 15772475619) (lf 11543830572)) (node (lf 121506572230797) (lf 57729796874309) (lf 68726792429645) (lf 109962706092076)) (node (lf 1017906985415508131) (lf 15101206733) (lf 16577781943) (lf 13893173320)))) (node (node (node (node (lf 1597603) (lf 138552827412566) (lf 1597603) (lf 1597603)) (lf 12148056197) (lf 6174687300) (lf 68727664902236)) (node (lf 1433759) (lf 35737416622125) (lf 69825498701915) (lf 3178801)) (node (lf 84023517438318590189256710) (lf 4362469408) (lf 61029808136231) (lf 15301640199)) (node (lf 1826975) (lf 876635) (lf 139104127393965) (lf 138550545711156))) (node (node (lf 13221666949) (lf 12282355879) (lf 123709622509721) (lf 17114816735)) (node (lf 14026940557) (lf 12953460881) (lf 8265145767599913156766) (lf 3342667)) (node (lf 17593863929864) (lf 5167980613) (lf 7047258185) (lf 10201194520)) (node (lf 87045020344130017658339344) (lf 6241755205) (lf 16040960209) (lf 109964048269376))) (node (node (lf 9740205138888510980100) (lf 11611234467) (lf 9224371956933029675162) (lf 3227913)) (node (lf 1677893651) (lf 12148048020) (lf 1013431976714698912) (lf 3285391)) (node (lf 10671595675) (lf 1630279) (lf 7449960491) (lf 13892812828)) (node (lf 123708011454617) (lf 909391) (lf 67076786634802) (lf 14362894422))) (node (node (lf 95118293049477) (lf 1062944631225090188) (lf 68725718491165) (lf 3244315)) (node (lf 99516339626131) (lf 1581215) (lf 1876069) (lf 12214919222)) (node (lf 990879889489084564) (lf 468414498119122952) (lf 13429720636300764741676) (lf 123156845821996)) (node (lf 55528894275619) (lf 123709085524113) (lf 8389615723) (lf 126457259802696))))) (node (node (node (node (node (lf 286725) (lf 15301640271) (lf 286725) (lf 286725)) (lf 10773132750418740527108) (lf 712787) (lf 17114833147)) (node (lf 918828892453707908) (lf 7449468967) (lf 139103322218701) (lf 3326241)) (node (lf 702645114753925252) (lf 17114341551) (lf 486445941139456036) (lf 1105987)) (node (lf 2214846487) (lf 128107668906181) (lf 139104127639781) (lf 100067638165556))) (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 52232641372183) (lf 139105000063196)) (node (lf 2214731789) (lf 12953460911) (lf 69825364418591) (lf 3227973)) (node (lf 118208171548823) (lf 12953452704) (lf 131407143297191) (lf 16912539772)) (node (lf 53328528793625) (lf 1925325) (lf 69826438291503) (lf 109963377180726))) (node (node (lf 188423) (lf 11879637157) (lf 119311374549144) (lf 3195139)) (node (lf 14027202705) (lf 3691405331) (lf 53332555735073) (lf 3244381)) (node (lf 119307280507017) (lf 6778626117) (lf 1908967) (lf 126454038577176)) (node (lf 106113677910169) (lf 15906513101) (lf 130857723297968) (lf 125357211287616))) (node (node (lf 13490004101) (lf 59926672416805) (lf 8389369947) (lf 3244303)) (node (lf 1946361877) (lf 30239925518358) (lf 7181475939) (lf 3195259)) (node (lf 1286173) (lf 127008023060679) (lf 15906726059) (lf 138548935098396)) (node (lf 2617548835) (lf 1712209) (lf 2056403) (lf 15435874371)))) (node (node (node (node (lf 1106053) (lf 16912449615) (lf 1106053) (lf 1106053)) (lf 15369281699) (lf 5839151123) (lf 17114816747)) (node (lf 647199) (lf 11745452199) (lf 1135030266232520908) (lf 3309861)) (node (lf 30238247673875) (lf 2089143) (lf 130307497435301) (lf 647175)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 15906676941) (lf 109963242962996))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 30239724199971) (lf 9076798002144061571270) (lf 16980476124)) (node (lf 5435957257) (lf 1450157) (lf 123710025195735) (lf 3260743)) (node (lf 6715326495144419672198) (lf 680003) (lf 9076843046387410583718) (lf 94568200896536)) (node (lf 53328528777241) (lf 1925315) (lf 17114718443) (lf 123157516910646))) (node (node (lf 1237127) (lf 127555161342116) (lf 8255168603) (lf 3260675)) (node (lf 3422740499) (lf 29140413874196) (lf 53332622835744) (lf 3244383)) (node (lf 7969714099905612644488) (lf 97926681079912863791333380) (lf 15638241481) (lf 98966515908636)) (node (lf 106113677893785) (lf 15906611405) (lf 129757943038128) (lf 13422362691))) (node (node (lf 13490135177) (lf 95119232770189) (lf 8389402717) (lf 3195157)) (node (lf 29139004465157) (lf 135801968320663) (lf 15504023779) (lf 10469212167)) (node (lf 414348759850450956) (lf 1646665) (lf 68726792478821) (lf 105564659515436)) (node (lf 11476967587) (lf 12396576851988690042896) (lf 17114783959) (lf 17046683715)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 12148121765) (lf 6241804309) (lf 2056411)) (node (lf 1302673) (lf 16040452263) (lf 1135030266232406172) (lf 3309863)) (node (lf 47832446984211) (lf 17114259615) (lf 1062975421309026468) (lf 14362402902)) (node (lf 14966579355) (lf 745551) (lf 15906480301) (lf 123157382692916))) (node (node (lf 11074117765) (lf 10847144907794593103878) (lf 9076798002144061472918) (lf 8523825262)) (node (lf 9731940489) (lf 12953460881) (lf 123710025162911) (lf 3244363)) (node (lf 17593863946260) (lf 1728707) (lf 7047274597) (lf 10201096216)) (node (lf 53328528744465) (lf 5436448837) (lf 140203773485287) (lf 139650191573046))) (node (node (lf 40133852209157) (lf 127555161325704) (lf 14832853147) (lf 3350935)) (node (lf 945840594210685075) (lf 1482900) (lf 123710025179297) (lf 3309933)) (node (lf 972865490711117960) (lf 1026932878649893058) (lf 7315742819) (lf 13087506460)) (node (lf 123708011454621) (lf 663631) (lf 811091) (lf 1597519))) (node (node (lf 95117487743109) (lf 1062946280693907620) (lf 8389369933) (lf 3227927)) (node (lf 83417800140907063963435012) (lf 16778608794) (lf 15504007331) (lf 12080021511)) (node (lf 121506840682637) (lf 44535120437257) (lf 68726792429613) (lf 11543371820)) (node (lf 1351717) (lf 123709085556881) (lf 16577650871) (lf 117661166649416)))) (node (node (node (node (lf 873787397950718084) (lf 139652339056726) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369412773) (lf 6174687252) (lf 8389607532)) (node (lf 1695919) (lf 35737416605713) (lf 69825498701911) (lf 3260721)) (node (lf 84023517546408279781031942) (lf 532528) (lf 495453140528414790) (lf 15301927012)) (node (lf 1318945) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 139650057355316))) (node (node (lf 13221798021) (lf 15503581351) (lf 119311441666201) (lf 17114718431)) (node (lf 10805715081) (lf 3691421747) (lf 9371954918371161129118) (lf 3178833)) (node (lf 88520954929301) (lf 55530505183301) (lf 15638257893) (lf 13892780056)) (node (lf 87046200935750735069642768) (lf 7315497029) (lf 16040960177) (lf 12885549120))) (node (node (lf 84122371432581) (lf 15772000427) (lf 1810525) (lf 3326217)) (node (lf 29139004465171) (lf 1499191) (lf 1013431976446263456) (lf 3309935)) (node (lf 10537361555) (lf 56630687899719) (lf 4501501009324950700074) (lf 117658213859356)) (node (lf 123708011454609) (lf 1712335) (lf 2056439) (lf 15033172035))) (node (node (lf 112710479093893) (lf 1062946280693858444) (lf 105181121531399715726917660) (lf 3178785)) (node (lf 86321931657349) (lf 2089153) (lf 59930162520133) (lf 12885426183)) (node (lf 990879889489084556) (lf 468418346611163144) (lf 13429788191944845393964) (lf 125355869110316)) (node (lf 29140078338053) (lf 14027399313) (lf 8389615707) (lf 138551887888456))))) (node (node (node (node (node (lf 286727) (lf 15302516836) (lf 286727) (lf 286727)) (lf 10773348923200854310916) (lf 745555) (lf 16980599019)) (node (lf 253969) (lf 11879702695) (lf 123709890863261) (lf 3178789)) (node (lf 810731505810817156) (lf 17114341535) (lf 468429893160960036) (lf 1597575)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 130307900350637) (lf 105565196386356))) (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 51682885648454) (lf 16980590828)) (node (lf 3288473613) (lf 1450159) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 118209782161559) (lf 1597507) (lf 9076870068535266394310) (lf 17046683655)) (node (lf 53330676293663) (lf 1794255) (lf 13503516619794991923246) (lf 12214460470))) (node (node (lf 319495) (lf 15637733541) (lf 123159866572952) (lf 3219847)) (node (lf 7674638256168252833928) (lf 1482805) (lf 53332622934096) (lf 3277149)) (node (lf 119307817394325) (lf 5167947781) (lf 15638257865) (lf 138548666662936)) (node (lf 123705863954585) (lf 14832738501) (lf 1071986469257216176) (lf 126456722931776))) (node (node (lf 10268844169) (lf 486415151055323148) (lf 6241869853) (lf 3260687)) (node (lf 29138736029701) (lf 3691298838) (lf 6778806307) (lf 3219847)) (node (lf 51129505521685) (lf 7896134315035445444742) (lf 16040943787) (lf 139648446742556)) (node (lf 2886000675) (lf 53331750395977) (lf 1859795) (lf 15436636262)))) (node (node (node (node (lf 1204357) (lf 16913129596) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 14698602707) (lf 17114816731)) (node (lf 647215) (lf 1433771) (lf 1008927827197264028) (lf 3326245)) (node (lf 30238650343447) (lf 2089135) (lf 1062977070778040516) (lf 1105999)) (node (lf 1319071) (lf 8560262142083443769480) (lf 15906676909) (lf 12080242740))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 8191327264458147414166) (lf 2089087)) (node (lf 3288604689) (lf 106114751766673) (lf 140202833862875) (lf 3342663)) (node (lf 7895918115861830975622) (lf 811075) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 35736342732817) (lf 1925339) (lf 17114718439) (lf 125356540198966))) (node (node (lf 1368199) (lf 1044931881714614408) (lf 14967087323) (lf 3285391)) (node (lf 10134659219) (lf 29140413874196) (lf 53332488618016) (lf 3277151)) (node (lf 972865490711134356) (lf 125907840344261) (lf 1908937) (lf 100066027552796)) (node (lf 123705863938201) (lf 14832738445) (lf 1007715) (lf 13423370312))) (node (node (lf 7379382255801213173892) (lf 130303739125925) (lf 6510321693) (lf 3227925)) (node (lf 1946329093) (lf 135252212498582) (lf 15772459235) (lf 10470088732)) (node (lf 88521223397517) (lf 44535120453701) (lf 59930565189677) (lf 11543273516)) (node (lf 11476983971) (lf 12396644407632502292496) (lf 17114783927) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (lf 11611185285) (lf 5570600981) (lf 2072701)) (node (lf 1433745) (lf 1958063) (lf 1826911) (lf 3326247)) (node (lf 47832447049751) (lf 1144019870683611294) (lf 1062977070777794724) (lf 15033171975)) (node (lf 1302679) (lf 876623) (lf 139104127590605) (lf 125356405981236))) (node (node (lf 13221601413) (lf 12282290339) (lf 9076798001593970114710) (lf 8523825246)) (node (lf 10805715085) (lf 1581233) (lf 140202833862815) (lf 3260747)) (node (lf 13745371906056) (lf 1859779) (lf 57731273498697) (lf 13087473688)) (node (lf 53330676293657) (lf 6241787981) (lf 9372022478413690945710) (lf 12885450816))) (node (node (lf 40133852274697) (lf 1342130966160039970) (lf 14967070931) (lf 3178761)) (node (lf 1220629) (lf 12148048020) (lf 1013431976714764496) (lf 3211631)) (node (lf 1269787) (lf 918844288368394372) (lf 7449960547) (lf 109961632350236)) (node (lf 106113677861009) (lf 647239) (lf 811059) (lf 1695939))) (node (node (lf 95118293082253) (lf 8707655931444491223180) (lf 6241755165) (lf 3277079)) (node (lf 86321931657363) (lf 1581239) (lf 15772442787) (lf 12080701492)) (node (lf 121506572181645) (lf 468418346611163204) (lf 59930162339885) (lf 13892943916)) (node (lf 29140078338083) (lf 14027432081) (lf 2056315) (lf 123158724870216)))) (node (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (lf 15369281669) (lf 5503483924) (lf 8389607516)) (node (lf 927837191354318982) (lf 1369121227842879504) (lf 53332690001951) (lf 3326257)) (node (lf 100615582834835) (lf 532512) (lf 495453140528414758) (lf 15435874311)) (node (lf 18144022470681) (lf 1695949) (lf 1957999) (lf 105565330604086))) (node (node (lf 7231862348606289805445) (lf 15503646887) (lf 123709622395033) (lf 1148555360443678942)) (node (lf 11879456905) (lf 3557187619) (lf 1843297) (lf 3211601)) (node (lf 84122774184073) (lf 6778593349) (lf 128108608659657) (lf 117657945423896)) (node (lf 87046201075363972919820304) (lf 7315628109) (lf 16040927441) (lf 13893107776))) (node (node (lf 9731907717) (lf 15771984035) (lf 6510321755) (lf 3244301)) (node (lf 1946329107) (lf 30239992635415) (lf 1013430876934635680) (lf 3342703)) (node (lf 14698127515) (lf 98530627489893313900199942) (lf 16040960235) (lf 123155772080156)) (node (lf 8264866511433774596240) (lf 1695943) (lf 2023651) (lf 15033983072))) (node (node (lf 112711552966797) (lf 1433647) (lf 139103322218715) (lf 3211553)) (node (lf 99516339658901) (lf 12953510063) (lf 59930430971973) (lf 12886007872)) (node (lf 990878240020267148) (lf 468418346611146760) (lf 15906726117) (lf 126455380754476)) (node (lf 55528894341157) (lf 15101206673) (lf 8523833451) (lf 139651399532616))))) (node (node (node (node (node (lf 286739) (lf 15435874383) (lf 286739) (lf 286739)) (lf 11611185315) (lf 679955) (lf 16980599003)) (node (lf 647185) (lf 1450159) (lf 139103322218653) (lf 3227941)) (node (lf 810733704834072708) (lf 1499311) (lf 486445941139210276) (lf 13422362631)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 139104127639725) (lf 12080144436))) (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 51682885648406) (lf 16980590812)) (node (lf 2214731785) (lf 12953460909) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 118208171532435) (lf 565315) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 18143888220177) (lf 1925327) (lf 13503584176538449985582) (lf 13893025846))) (node (node (lf 581639) (lf 11879620745) (lf 1794139) (lf 3227907)) (node (lf 1204243) (lf 3557179428) (lf 436900847076114464) (lf 3162463)) (node (lf 119307280490633) (lf 55530505150469) (lf 15638241481) (lf 139648178307096)) (node (lf 123708011454623) (lf 15906480325) (lf 130857723101360) (lf 138551351017536))) (node (node (lf 110511187435657) (lf 97318390292621) (lf 68725718605853) (lf 3293455)) (node (lf 1677893637) (lf 12282290327) (lf 7181492323) (lf 10200743943)) (node (lf 144131132739452940) (lf 8486430125394151096454) (lf 9224444023324234498218) (lf 98967589650476)) (node (lf 3615787041520735256611) (lf 53331750395921) (lf 137455464104146) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 17046683727) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 14430134419) (lf 2089211)) (node (lf 9961593105864873607174) (lf 16040452267) (lf 1135030266232520860) (lf 3211559)) (node (lf 47832447000599) (lf 2089119) (lf 1062977070778040484) (lf 1695879)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 16980484301) (lf 13893009460))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 9076798002144061571222) (lf 69827243663455)) (node (lf 5436088337) (lf 12953460909) (lf 123710025195679) (lf 3162443)) (node (lf 1253401) (lf 1614019) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 16040911023) (lf 126456051843126))) (node (node (lf 1630343) (lf 127554490237064) (lf 14832853203) (lf 3293443)) (node (lf 10403094675) (lf 3557064724) (lf 123710025212121) (lf 3318163)) (node (lf 972861642219094152) (lf 112713432342661) (lf 1925227) (lf 105563585773596)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 1007699) (lf 647235))) (node (node (lf 9887797121270329483268) (lf 130303739076749) (lf 68725987057741) (lf 3277077)) (node (lf 3557007381) (lf 1400987) (lf 15369789603) (lf 11543085063)) (node (lf 121506572230805) (lf 40136939708425) (lf 68726792478765) (lf 13087637548)) (node (lf 15235113123) (lf 14027432137) (lf 16577781975) (lf 13422420040)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 15369347237) (lf 6241689621) (lf 68727732019293)) (node (lf 1302663) (lf 1450033) (lf 53332690034775) (lf 3309867)) (node (lf 84022336846697872777953286) (lf 1581121) (lf 1892455) (lf 15033491552)) (node (lf 14966579351) (lf 876611) (lf 139104127590573) (lf 126455917625396))) (node (node (lf 11074183301) (lf 15503515811) (lf 123709622509769) (lf 8523726942)) (node (lf 11879456909) (lf 1450129) (lf 140202699612375) (lf 3293515)) (node (lf 17593863946248) (lf 1613893) (lf 7047274569) (lf 109961363914776)) (node (lf 53330676293649) (lf 5436448781) (lf 16040960233) (lf 13087801408))) (node (node (lf 9739988966106397196292) (lf 11745468587) (lf 14967070875) (lf 3211529)) (node (lf 29138736029715) (lf 12148048020) (lf 1013431976714764448) (lf 3244399)) (node (lf 1270064574955216914) (lf 1026932878448541828) (lf 8255299691) (lf 10469629980)) (node (lf 123705863905425) (lf 778319) (lf 679987) (lf 14362001475))) (node (node (lf 112710479126669) (lf 1062946280693907596) (lf 8389369885) (lf 3326231)) (node (lf 99516071190675) (lf 1581231) (lf 8634112179769926238370) (lf 12214255623)) (node (lf 720662262378037388) (lf 360328107062231048) (lf 68726792233005) (lf 117659287601196)) (node (lf 55528357404707) (lf 15101206729) (lf 8523849851) (lf 125357748158536)))) (node (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 6174572564) (lf 68727664902236)) (node (lf 1187857) (lf 11879702701) (lf 69825498701855) (lf 3350935)) (node (lf 118207768879251) (lf 4362469408) (lf 468430992672604198) (lf 15436144742)) (node (lf 35736342749213) (lf 1679555) (lf 69826438324327) (lf 12214362166))) (node (node (lf 1105927) (lf 127005875298467) (lf 123159866687688) (lf 3162371)) (node (lf 11879587985) (lf 3557187603) (lf 53332690051153) (lf 3342673)) (node (lf 119307280507029) (lf 4899512325) (lf 15638257893) (lf 123155503644696)) (node (lf 88521357631641) (lf 14027432133) (lf 15906513073) (lf 117660629778496))) (node (node (lf 10268778629) (lf 1053937981860438178) (lf 68725987057755) (lf 3162383)) (node (lf 3556941843) (lf 3691397158) (lf 1859683) (lf 3252619)) (node (lf 14698111123) (lf 98531217785703672605851654) (lf 15906726115) (lf 125354795368476)) (node (lf 8265006124671624773776) (lf 1827023) (lf 2023635) (lf 15301640259))) (node (node (lf 918820095555379332) (lf 3288719399) (lf 123709890977949) (lf 3244321)) (node (lf 99516071190661) (lf 12953510047) (lf 59930162274341) (lf 548871)) (node (lf 990879889489035404) (lf 114912455614661) (lf 16980484331) (lf 138550008840236)) (node (lf 55528357404677) (lf 8265082710607389065360) (lf 8523833435) (lf 14362001487))))))
set_option maxRecDepth 524288 in
private def p2480438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24d607489338592175c20e493189c21472497c5d10c6924b62d882a50b9105b60e5816d0ed524ae0e581cd0f8124a614f8248922310f44884927880210ba492c5d10c39248e183891492430a44128491f819e0b4a48ec3630869246e12b809c923313bc28749178d620e6a48ac309013924262a287c482db06fc476809d053e095c0b6485d861a21720b6c15b02da2422489c25905e52426484801a922307340a5490f82ba0eba45dc2f71175243624d863491db0bcc0c688ec92170a7c04e4909840e09c2483c0f905a5241630289038c0e0eba480c487039a23fe1fb843d09b923f61818305013923ee12881e904a523e600f82ce91ef096413948f58b2223ce304862491e30a9412848ef8556085c12948ed851a0272475c20b049d23a6275850c91cf083416848e58b12143a471c56908b6188a470c2ab0b22172a46fc2130556094a46ec3c7078a188a46dc23d049d236622c83ae91af10f421d88ad1025235630186228d571b6435548d381ee0b52468c3630bde10c2467c5f70ae6186a466c5cf0c39232e2ee850e9193063419148c791821f0a462c23505d9230e4508252918313842998504917f006c45ec32f06620e2a45dc2f9013922e614388b7831a0272151c2a3013922d6129825103d2089a459c20905a122c62c88624915f0e341c583bf06ad22b6201841c9157163415788a987ee172a453c4770c4122962e9841c914703dc16948a185560ad43b5489f854e084c124489d842e152c126489b88da107a44cc2130ef5225e1fb838c912b07640a848938a8e1e52448c54b0436093a447c2b50b912126047839b0cc21b9435848358c061892356c46d035e1322324c4eb0a7e149a322c48508fe0eba1a3c645068e16b43fc85330fee20d43fd85b10d5a1ee429886490f16086c42485d105aa03f43aa888d88ee1872424c7090fe20c2c18787a3013a0b7c15b8229049519263f787cb0e0e21243244871858e07cc129485783ae0272424c2bb10920b8416f82c705920c6c18e80c9030608bc116802505362192356c5310e121fc418088568c8b191441a87fb068e0c2c35687a2909f100c426c47708351ab642785b10b5a1fe4356884d05be08a43f787070636212414b824b03e6086c3fb84e110e1222e2b4888388b61882426c7090fe22132356c59d0b5a1fe42d887090fe215243fb84e10a36147411786ad109b1744187884d013921b603a827a909b21b430e46ad8fde1f2c38382e11106213418e831b06ba060c05686698d5a194e04786530cd1220e3f7870710930b8418e8183109119161a385ad0ff20c2c2d8859d0f16220c3d182bb058e1e8c15d87090fe20c3c04e809f059200943f787cb0e0e0b8416f80c9045e08b400486430a9219143fb86610d4e1384047851b022a0d72444c1f3058d221e03a80c4910b07f416348838f160c2c3d183470b620aec38487f1061e0bec04e87b905be0b8416382c9063a08a415b81f3026209340328736910307b4120487f8556092a43ec1c703b6027243dc5690c3d21e615a824a90af0c1415a809d00ca215a43bc337083921d62c682210a1d21ce15b806504a121c62b9850290df06d418e486d88b61c243f8846b08ee1fd43aa883d10d121ae10d82d490d30ff426c4835868e16b43fc88350b3a18942b485890fee16ec2db84e10a3a140c11481f30495219e0d7831c90cb002404786430dca1982324c30b0f45191e00486490c8d218e15d82c690bf0aec16448358a620d1c2d687f90b621c243f885330fee162431188350782172c15b885d861e027241ac7cd0fe20d1c2d585890c46214441a87550b62217442f851503e6086c3c580ef06161e8c430c2bb0595217e3e6850906aa00bc42f82b704a5217e38487f107fe02742e58305052e0c6c3dc485d8a1e143410e835490a311f424183ae868f1f3431e85dd0bd21fe442887fb068e14c429987f70b12143c28685c1043a0efc1aa434790a21fec1a387710c7a17a43fc85eb0c4a1fcc2b485890fee138428181f303fa1e2c201862708b6216420d485b80120e6c32386df0d65216606a82d490a32144427485784a2094c0f4824090ab0a5c18d485387fa0adc2e448518e0e1f2c3f7863d0bd61fcc2f687a30bd21fe41a38771109a1fdc2ef87090fe21f3418d82970a92170c2e485690b1615f41868621075e116c22c819102ba02743aa83fd08e21fd2426c57309c214cc28185010c3618840ff81f70ba217e42fd83b905c20e6c08986b90ca300243298650868f18f41a385910ff617b43d185e90ff217ac3f9884f0ad20984426484f85f61ee2426c7ef0e0e186c2e8884c868f0c341a3484d9092211608a82e0868f18f42f487f90bda1e8c13085eb0e121fc44228347013a060418287b90fde1c1c424484b8556170a424c2df06360c7411780ad108f023c14e865f0dc21a621a3c7a30fe61fbc3e58707013e0ac42e385c307fa14c43fa86250ff6211c2e685f90bf60b7c1708833045e08b4089808f0a9219843fb86450c861ac4004839b0ae20d1c28048478a921fdc27084030bb1211638487f105761e2c187809d0562171c05c8843842609ea420c21305a120fe1778276907b07440e0809c907714cc11e87f89073150c11e825087570eac00d48378baa0b7a41ac48109120eba419c115093a20c621385d705c1118623084970991) (q (ReplayFast.packedGroup 6 0x123c22289f10096013c04b87170dd203a44d4840108061c4c2168431089a17ac25d448f82e627c424786f893e3185451289f11175123e30a848f14960aec50d8a2505f20bdc4f882e1013a0424500417390f621c422d86fd0f3a1ee43e081730e6203a443089a903e610042e784030c321efc2b488a10c2a123c51289f3149609ec139807502e201e412b82590036027409380d28373023c0dc8a558cbe1b8433d4a5183e6218a0b9c87111421854247845b149622ac0b985cf08320cdc19e87c31237163410b851482e7185424786fd144a116c30c856914a205cc0e481bf123609da528c48f144a1bf4528830f061a027403a8a53907e05da528c7c913d718cc2ce85c2915715244fe87c290f721c445589ea855b0ab445d44339346096c20d81f304e6173c43d442d885a177c2194a4f8bde0d8c2194a4782120532520c0e913cd27c630a848f039e0ab403a8a4b02ee114c24583cb107d199636c86649157116c45589f1148e29040248615144a22ec22d89f1148e01a45204a478ed21cac074886103e6106c20f85cf066e18642b484ff0ef6151c28a4a41915627c430a8a25091e29045234a4d83e6268a525c45b01aa05d44d1841b03e6173c524c87b04f5291e157854d1176013437c86e9049a03a40f9886094830abc0e78886947307cc12649f180d627c2512c39d074a122a443c3fb110d27c622d82b50a9a094c0f989f0943b01d40bb48ab9156289250aca15143922ae51c82af07ee15342e58581115601ac52080ef01d21cd432287289483116c4f348ab855e28e42a688ab1482290e10a825294830fdc2a685cb0796290421b835714860e22522c0e90e510d5e197835694871724198804f06d2148c1284a41942a0d5c1c74a2585f628943c04a3f8a8216b42e44a3d857223f251dc163092128e6157854d13fd28de03480c4946b16ac2c085c6946703bc42f4a2d83b623f24f5c54d0f3a116c51489eb10be03a4398806b145928c603c821504f128be0b882f2945b0aec06a80ef0e9e244408482e093d7116c44588710ed618544fe87c3042e14544f583370e6203a420f49fd857627f2515c5cf0c3127f631089f909fe0b1a4f5c45b042e145419b83c50832122c2008453089a27aa20ac5d3082a14124f5c60f0dfa1edc10b8515066e0d4420c840305e61efc12c843b0bd6006c08f842e90e327ac4fe887108b628a64f787c890e321c4512c45b13dd21c6438845b0ffa2894513c2f50f65289615d89f9066e0cf44148621058e15a4511c1f31443152428a4a1f824a0532438c45b124a187431085f70ae61d1c414854700d60ad44384a1d8b92172c1e5855d075d286e0e581d9091d0f061e283c1070928660358152942f0bfc17e809c942b0cbc198838494270c44189809c942326243df4a0f824a0542506c40306b610a2505c065018928260778988940f1524502c57d09da143a4fec45b13fa15244f889f903e60cdc4de85149407012c500c049029127fe1f083db0b9127f622d82fb0f8607f44f849fb866e27e630e89f78b9e10624fac403085127ce1cf83a9091527c649282c68927151c286448f89260e84247422380c6088a4f7c5f70c3927b627589c693d7116c4f4c0e91341279e49282c893cb1f24185879c93c7042424a842e93c313ac27685b493bf159412f49dd843a143a4edc20704b209c24ecc25903e1275e0f98207042a218400d80d513ab056c0bc49d3856e01a412842e785ce09424e8c5f70c69273e03a81c902fd2736370863f00111a8e36f86a2939709fc16f49c980d6094232cc6df0cb1271e2f485ad0a4927162c78622938710c4219840d0975270607789a193420b224dfc4710c391ae635c839a937b15a431049bb857626e607482c885c70aec17149b781c20b224dac3e906f522de1768291116d26ce0748138936304e4165805103e609224d7c33d083926b6035838a9357139c274885a935311ac20d49a78b9e106a4d2c10d021621924bec33d12f9268e16589a18bae106a4cfc6110c260eba4cec10f05c1266e1ad851e85430ab4150809c8847108c1bd4999835613324cbc59d0b8d1986330808e932b138428d499383fa23024c8c59912c5263e11482de931b06bc190498b87860f0431549898806106a4c3c21b05a1261611082d6930714ec28746b38d660e6a4c0c1a9063925fe201841892fb1384280497b824a10c24bcc4c1026525de07481b5026525d60778970914b22942824973867a22b24b8c46d12df0cf420f496d842e143a4b5c54b0a1d25a609482ec92cf03a420e4965856a172a35ac5990c5519361cd864d0d69258e03e827a90a3178427688510c4525861a8851092bf187c2e6850292bb096c13c495b843a093c2878511078e00bc1aa4857838a215a4acc12505d9255e27585ef06c614f429549558a7e092a482c043008a0b8a481c9030c4a0f14482495381d20b3a4a8c0cf08a60582111c21d049d063e0c780bf0139083e111820f0035253e091842e929b16ac2bf85c0929712ac206842a9293066c18e4947854a0272357c54d0b950a8e15c82a28c831904357839a928b1384281411385c20b7c089822f045a21924a1c6e50c8525061b4854506c924fe2fb861a920718ac313857f0b1e240a49ec0a9014e0c7a49dc5510aaa14020c9c19308ae12ea49cc403084d24de1bc80ab06e9) (ReplayFast.packedGroup 6 0xda21b2c3dd06c90d9e1ee83668d8f1c3c363436187aa0d821afc3d506bd0d761ea835c86c30ca41b0435f86520d7a1aec32906b90ebe38283ae803300641d7400f801e0eba00bc017075d006e3ee801a8f431fa400d47358e6a006a3c4c7a100351dbe3db801a8ea71e2400d47018fb2006a372c7e500351b8e3a9801a8dc31f8400d46df8fda006a36cc76f00351b3e3e6801a8d8f1f5400d46b78fa6006a34fc70100350ea61d4801a86630cc400d4325864a006a199c33300350e7e1cf801a865f0cbc00d4335866a006a34ec69f0d391a5634f86948d1b1a7c34646838d3e1a0a33bc69f0ced196e34f865a87371b3c1cd408f8d9e023a004c6cf0011192e36c864a8d131b6434446918dbe1a42343c6df0d0d19ce36f86728cdb1b7c33646a98dbe1aa2300c6e50c0119ae37289168c871b9432146678dca19aa32fc6e10cbd198e37086c68c031b8c300439b8d6e0e6a047c667011d197e32f808e8c9f198c04740098c9e0022325c64b001126ae4ff8a14934b010c4d2495b801e256a34dc3d90d35240e19689aa917b0cbc48148af917a22ba428c33510a1268e2a689d292bb161c4ae49518a6625124a0c331128123be2a488ee912301ac448483b8a7220ea118c0450461045e02181168467011411945a787b2169a1f5c3d307d50d2e193834a8b4b0f642d244a987ae12a2252c3d70949129e1eb84a680b3010402c40578082015a1b0c04706c10d7e023835e86bb011c1ae43ed87a60fb208dc04302350466021811887bf0f844f0418f87be063a1aac32f06a901b6024806c87ff0f6c1ff412d809604b2095c04b0255220614588808483013412044bb87be12ea1a9c32f06a513de19a84f689730f7c25c436986620da21b2c33106c916d61f085b486cf0cc41b3428f851e277a0b7c16f12a1064e1ef8192933f269c30e494393761ca2495c5ef06c6149248ac403021e109a487c3631359242e33a86658cca023a46cc009128619c2321c643001122e62b4863e915717dc31fc46b0c3104161918104884711ac4d140bf817e22e2082c2ab0209099e2f0852682db17542814105820a0634133873108461d3c0b686fd0f7a0c2c18387c9013a20f42fb80b50f8211ac4cb81f3149104161338731084604143a7442381d211dc4f3410584ce05b437e87bd02e60b141838309013a01d4211817f02f600dc0ad810484ef0024102863f0dc21a12133c16d04ce1ef437e82770392248a443c4771229099e0b686fd0f7a1edc0b9826704ef1d3c23b82768d63100c4d44277861628a2133c3070612027403a827702f6164c2c0890e82db1e740b68a330e9d05b63ce816d04cd161625883f7086e1352178c46b145626a2133c6fd0f7a1edc0b982f1050e099a178c73105e2066c07482bb05be08a44d842f18e6203a415d86fd0f7a1eec3da87b70df605cc4ce82df05c2218408681f3084601f403a885d0f9217dc31989d1092a0bc4235858485e3186420d8569080209cc17782f104b623622c2c28303c6118c23984a50d961b2436f86e50d221ac41cd859f04650ac6158890a84ef01d44e7827701ea03ec2c2487180ce221a0b6c16d02e60a1c37e87bd0f6e099e13382a90139099e0c6819102f601f4133899f05e505b60b6879c8d370e6c2d286b10dca1b52211c17b05de09c20b6c42305761bf43de87b704c205cc16f82e102121a6c0f98207042a275c430801b039203540ad80d30bc605b234dc2291156092a340c69b0db21a02211c46b02e624ac3e082bb0dfa1ef43db82df05c2275c114824904960144032806b0a621ee421189d110ba1f22211c49509ae136421c83e308461efa156c05f02a105ce4388173055a0bd43b54a1b80ca282c0a983cd0062020a156c17305ea0ab248ac0ef13cd0ab6156874f08b62702156c17305ea0ab2219c12508590ab6156828705521bf43de891502e50ab621982ad02e519162fb861e855b1ef43db86450dfa116c51482ad142510ce21982f502e5265e07489a290f71784289458584b2006a219c8711142116c21987c90bee18642b481730c2a1bf45128a4b060e0c24319809d0b3a01d42e380c114a510ce1858172841f163428a417390e2083c3b581730eea1bc422d82fb0f0217dc30c8569114222ec31983fd132d0ab61fe8a34841f116c107887b02e6286c15689c10e521d5407489a30836107c0f985cf066e0cf430c8a570ebd0ab622d84330fe21cdc38487cd01d20ab4322825b0c2228bc52682708867116c219873b01d2268c20d841f03e6173c19b833d0c3220142b48515067a15244024433854e116c2c287050dd2191407484328b0b292c0e98a5905f6161250dc20f08b62904398420f9436083a2c2c45b0ad218642e785f708321fb419e86450b0a20a250dc6151436295252cc2af14a601d445d83e107b6171a52ac2af0645083e0b9887b08b61edc3de87b913821d3c32281cd04b61844517820f0b0209e2107c6fd0f6e07cc4d180d502ee056c10787c30a720cf44fec415083105ce438845b02e61da452a87790ed21cac074841f066e21840f989fd0ef626a42e7861914af15a45104a5590e21dac15a887108b618543b589fd0ef60aec3788a251176152416f806504520942500c5ad0b8527ce52a808e891f13141b6842482e705cc153848e93e31c4c24a842c891f21ec0b98615144a))) (q (q (ReplayFast.packedGroup 6 0xb62569c74d120e0b44169820915a52e3e22d8626971b0f1c1ab4b8b8b3a14a25c4c36307152e1e146825e970b198424f8634970715742da48bd80d2094a43dc589117a21ec312423f847e0bb2017c02f06ad2e0612580bd049d26fe2fb89be936313ac10e820b066214aa3acc759136114b62f7854506c614b222cc4010b9e274c22c4b7f8c12184c54c41f1851a0a440f84b7d8c1a17ac5514b7b84220b425bcc3af002e006419983310dda12c42f58435085610e40954b77934e18625bac5f90ad6186a5b9c41d0ba614025b8c2bb11092aee2718aba96df279c0fc820101b61e82597c47101c2279a233c467165d2c8e16782c701b603ac2e882bd124a191c30d846708f22c8a5b6c1fd0ae60b1c2e8861a96d7116c3154b6988da27025b3c12102a1062e0a9818b029d2d9611e825102a6053c0c5894696c70a0413f851c96c30cf44994b5f8a86271a5aec06b04a52d6e06d82c896b30b1c2ea850496af07e432348e98a7623a25aac0ef12e5271624489c496a716a4278892a96a316a4278852692c70aac4b1496d89d616344b64b4f83960c8a4f6c53b13d92d36258863c969716b42f481990c79029e05580a7099526de15d89b6969315342e44b478a9a26aa5a2c069071128ae51584189687078c1634b418bf215bc30d4b3f88d62902466c46b119a26a259ec6c9094d2cee258842b085a103c59cc19502552cde2eb8428966b043c5064b3381b2039c3214b3188be2cbe2fd861c965b187430d83bd08be1aca595c1b706412ca619e837495b7125456d4b278cc2193c32187d901ae0b22592c16d058d187e30f8500964715ac3594b21805600dc1274b1f8192045a58ec10913e92c6e33981168c3f173430f4b198aae176258bc1090336054258ac6290bc2143a589c4310856065c066812a96230f141ab49c3885a06644e14b0b8bfa2c2a587c40308492c3649782de961717fc4244b0981fa0b4a583c5d30a352c1619b85890a290a262e585c1051216d2581c35b0a352c0624d84c495ff073c57ec2b306452bee0fe82ce95f306ac0994af78b12189445e85e10a192b6e56d863c95eb13ac2954af38c122a5a472c54911c92bbe0d2831c85170a2c5774af184020b2a577c1ed04bd251e15b894695db00dc0814aeb866e0e1a574c35d15cf1aa43594ae58452227a571c18b02552b861fb838e95bf17443194add85820b0c3214adb8b3a146a56cc5010ba6106256bc4630c392b5611286d8959b1d840808acc95a71d34080876e95a303e416b45558aaa1762567c47713dd2b363b080f90dc92b2e203841c959301d40bf4ac78306061c2644ac5880e1762561c2810d352b062718500957f174c28f4abd8b56182c31e4abb8d6613943234ab98dd61d444244aa589622a9255bca75021a04ca2bcc5790da70e6c3694ab5880a10622d0c5a10c652ace3ae80f90202006a558c3d307ae1312557c32b064e1062556c9050ded299e5338a7d10912aae3b986ef0eda2122554c0d510ed2a9e40187df0e322122552c43709ad2a8e20685e69543015409c491d8bde247254fc1b10c9d2a762778334953701e401e43cf80fa0f3a54cc80d0032003c00b878893a7125431a473b8c0e181439d800f13a52a5e2c48622952b18143038a14949316245244a938b1e2852548c3f109b12926402858f0032003c5244a8f87ee1362546c5890ebd2a2e30286071449274e39d86050c0e274a544ca7908361936362864c826f03e408087348083010c0208136950f0ed41d9841e950b0ccc19a85e695070f4c1eb84ca95030eec20f46c588360ee420e464d8c9a1b1423d46c194f2197c33286c10d9a129420188ad08360ee423d4a7f94f2129253ec32b064e107253dc1a1030e04ca53cc4050892106a08dc49b023529de32f86610d42190c203841b083a0ee41a54a75830a18d2539c3d907ae18c2538c32b065a1762537c41d0692190a536c21f05b129ae202845d083529a61a6849285ff18142c1862885430c8c17f82a0942b1ef450a49b1801e26c2533c043008204d2532c3eb0c821aea531c5950b0628963c78a24825b0bb40ca80cd025929860da81a90eb9297e3d38019001e005c3b74a5d88da106a52dc33d0a09296622e84690d71295e32786a906bd294e2c8862a949b126424f884894971dd42c789df801e277a524c0170dc128be203841a94531e3c31586270afe163c3038a258032005c0078700942b006400b800f0ea5278604786db0b49277e00b80190db1275e0f982d08bcb179421549d38032005c39a49b18032005c3714927892a249a334c3d50cd20d824d6c5110a1e0f1c1aa45b38bd216cc292494180ea09c248bc7db10021c54432488187fa172a3f6c6530da11fa612c8207046a07c42ee82ed02420c1c04e8065055209223f2c61308b11f86216842f0bde0d9a3eec06707f603123ecc2bd057e191a02ec05d01891f56229861305e51f4e15d82e08f9b0aec16f45298a52177429647b784ae0964363809c8f43273432386850d6615c4102401b8e2e006a3c4c7230f411cd637487348edf1be43c447538dfa1dba380c6f50ea51bb638987008dcb1c7c37246e38dda1b8a370c71b0dc11b7e39386de8db31bc436c46cf8e121b3a387c3dd12810ebe38783ae8d6f1c3435b469f807e1a7a198c04f06610c9638183248e0b0134440436987ba) (ReplayFast.packedGroup 6 0x3a00bc09b002d1fa604d87e88033026c00c4a178136285a05fc09b017d284e04d8a1290bb026c42e48fd813623f2516c09b14590ac604d82b0916f026c45b42a381360a8a428c09b10a1215e04d885690fb026c43e48ed813623b2491c09b124522ee04d88ba813b026c04e483d813620f2031c063069e2e224aac9b112a92efe29f84eb1362088c5df4c2d88fe30ae20687e4876b13241da84ca985304241764c27866e0e22612c0ef08353086153810498230024345820297e70d6c212486583c6219259dc07902f92cae23c862095db126c49c49ff98220b3a48fcb330d8120363048628901303fc16c480581fa0b623f8c21b11c91f4608e82ec8eeb121c31545e585362caa04dc09b0ee90f862f2852e87b717dc18d86350c6624fc4f7831d0aa20a041de844914ea02b4424409b81360f6c1f088550b8d1ef60db86528f4f11ac3c7c33d13f11dd604d83db07c21ef415a85c687bb07cc16c43d1842a2fca1d3c215006209ea1d2c21305b10e761688aed05a50cee19e850684db042421a42698bd62cea04dc09b074a16445f0826904da1e9c2c68805184a202429984e104c215a43e883d112a2186c2e885fb0bf21404310802907721904342833b040608b416f433b882e217a136c569185109a604d83a50b222f842b488410f1e30a411487cd0f4d07ae14d884881371dd404d83a707b60e741f082690f7a0ad413685c9100a07ac2cd426984d2026c19d83dd10090cee3ba8569074e0e7427c859b0fe21e3c0fe89511012150c19d47f18fe207ae2a181eb10111fc64ff824305a109a63ba8269074e0e743f846c78cd60a6414d866084d33094404809b074a0e9c52481eb8ad220443c782d104121824270853303d61e3c17982d10432247c36341eb83fa140a04dc3a501360e9c13485911496292412f828b03d62034613481183fa2542406c56912a207f4168878e84d30e9c1ce82690fe3166c13687bd07bb152419dc3db07c20c6c14b85c884db152415a89fe84d30f7419d8269101a09b428b8569127e2044185870504950cee406858d100a0f742b48c290f4e30843de853109c209843e883d10a9a1fc4280833b0c362dd42e885fb0d721a7416f831d063609fc056829c984315a417d8c2098530c2c61043dd901230a42a1823d07b930a63d3880d101215a42a183dd0452308c30d4c27901230962a183dc984324fc4084c198912120400c4c1781aa217a5f6c45b1819244e5d78307013907c6489801304b207c44ed80bf040e305c13c81591841244e489825903e2006460c8bec9847174416f467f8cfe06ea60dc1f113b6004c12c81f11836305c0ac82f3017e2dfc610c3cb02f5278e4f18634983f2abc06f8642983b273432a4c1b84b207c4103827891b303c406f88d9163d276611b89d89833056460bc0130562276a137c2bb133907c612c8013122601f403a80191176217427a8bed0c220644491831503e20a541378566982b18941e586269827002c00986ce982303ac3ec4c0f8b2e181c314491382ba184c4894c0d81d2106a605c60905fe18a42ca8a5e9813121c5fa4c078802106a57ec6f90f4e2bf40e788ba980b2ae428d4c03920e1dba5fac6090c4d2bf657e8bf4980307ec3ec4bff8b56171a5fec53917f70cf45b94bf982ba05ea5fbc46b083d2fd637c87a711752fce03c827a97e3023c36d4a3d947a0c8a5f7c2b506452fb630882f284e3095c1384beb8902189a5f4c57f14bd2f9e2bf862497cb162c2be8a9893e727cc0dd4be3841a087c3c449d989e6081c4ec4be18b26160454c47e582ba1f925efc5690b22140c0fe8780951329f4544484d81c6213255cc32915711fa600987e897bb0134027852887bb0f741f0852896cb11ac4f74a7794fa29da360c3d70d812a261eb8a8895d3150c5b24341864e0d02526c3d714992ae61eb8ae892db14ec4b6495b8eae2ae245bcba9116d088e111895a979702ec5e549b18a7e26c24b1c59312c52b5e2fd8ad682bf184c0af497d8a6a25f25d1c54b17452e7e2a58b9e969b17ac5a6497b8be625ea4c1c4eb13052f6e2c58a688cd3011c3344a4b8b22292a4b4c5f312d12ede2f98bb696a715045a948e98b1223a209bc0fd026d16ce27885b293bf1dd44ef4b7f8c222dfa387c04f0e1d0da6027836886cf013c1b34bd982fe05e403c815b0dbd2f26408800f17912f5e21e8ae097ab176c312856912f92f4e06a814e97a317744d64bcf81fe2e425e6c25b05e52f2e0c681de95f3043c57c4bc99022006400b86de9727241c4598b930dbd11560cc845509752f1e17b82f303d6097a0afc15f002a0eb45c382f2960f2c1c2144bc5847a17c457a4bc381d226ba574c49b09322ba2111c54b04452bd629f8af49783116c4b74365809e0d925dfcb8100da093a5dec0e312e12eee4e98434977317dc3194bb7881e04a421a4a5b8a6a138452d4bb587d206dc2664bb38a6a266e270899a86830cec1a0885a9763126c48685cf08492ebe0ca82ec975b066421a4bab841208641994ba9809601341764ba788e2188255fcabf08512e961fd83889747018c1a883888ab707d432341e589c217dc424864f0ad6167c2ad86910a4207941184ba18b4618ca5cfc063173b087412943c7878e172a5cdc46d09912e662b4893e972f082410c86de972b241c5c988b300352e4e0808b918432)) (q (ReplayFast.packedGroup 6 0x31fc2f9843b06ce1ee4612874f08da2eec20d841901aa0cf443587c287cb0b2c1f28109024a047409f8ce795da339616a8c498412086437643e585960f94624849b197b0b4c45980f701fe1bb2624cb0905a622cc07b80ff0d5a1b8a1f2cc7f0be610ec4628ba906ce30941f28495086a2edc5d5880906650f961f286350bee07a441543e583d218dc1ec89d10fce1c843fd876308da0f92612c0fd19790b2e63f82cb0f0a1bf4624849509361efc2f98125087623141b38435176e10041998ca5184931261658c490212049449c87be98930b2c3c28ce50e9e31246734cdf99be1092673cc970f7d33961658785189210fc438c06b0dfa18dc4e8859d0f8e0c1c2a68cd30612251c04e8871116a0fec2c485c499a7017c07d8cd299c706fc04e4c4998fe10ec1b385f317763124612c74f08da3092624c5f317520c1c184809d118a32846528c4899c3219c3b04cdf8b9e18d266ec8670eb532b649782c8994301940e4814885970b2c650843b19ae336424d8cad19b7042449c4cd996ca206266bcc8d16d233565b28798995b32b40358307199e329c669c14919a306fc62e4ccf860e330e11a8309199d32b65b28722994f2d9463e4ca581f632f2165cca10596012c08e8121087604240a085a28fbb2bb440b45a38fba126c18385a301391f763ee830701391f7649c85a380d615344a387dd11f6094c01986ec8597328421d8c7f05b604bc1658cab0b46331a5d2ccab09362e945cd874a974b100c24d8b690dd61d5c65684268b47100c24d8ba5034a06dc0d787510dd61d5c21386350c6e168c6534ba58806126c66142e981620c7a165cba50bb6328421d836b18fe0b2c3cb87e3100e205c24d8ae708b632a454b892f0efa221441242cb994201ac652814901f603d406a8ba508760c1c18482e90596126c66886ec85970b2c3808cd18026333e4d1809c859724bc16581f3199b15341274ca5994210ec09781c9037e31de16d8307013a00440058013007e1c3437687010936100c6524ba5994231fc21d836900d604bc5d482ed046a0a4463b8cab198e33340a480d50612027445683370a9a2e92666c49b08060b6c0cd8cc3899211b424d874b0dd61d5c652cca5084d31de5d48c77029203d407d86091509328663f8cc31942035421f81250be60d9c5dd841b08da1d2c1648ccb863a13044974bbb8802173c5dd4a4d8c662e842cf8a4c99931734317851c994310fc09285f305da08d463f8367129e330c6608ca0998f1e5c5b48760998710fc09283671986331607a80fb0be62ea4176823506660ea421a83090975330e21f83671979330602f8cbf9292052265ec1250be62ea41768c77129e08d4148814900be01941998bad013932ee112821100353266260831c83d30b4c168813f05da07a464c41b9815e06e265ccb0b0bb10f965da84c9098a18d431b81a507ca168c5854cb78cea045a65ac1bf02ed32ce2448bc899631d84657c35b0ea932b65b48ca50ec132ae3c88b690eb532a62ed8c88994f2c2c33286c50cea2c7a652caef019619d45778637063a168c0db8664989f01246274a1d8022056c50e809c9947163c512496b8b1225aa650c6e316d21c02297c2950a5d327e18e81af1919327607b80ff1937219c3714c999752182416980f701fe2a1264bc46d141130a63df849b047a17c448685cf1852109a64ac0fb0e0131fe2f8823d05da2ea463f4855847a01ac2a2885504a1324e0cf81ad0c9d2d6e15f8b5a81972c7c08b80cb0591295e1ea8a5699230ca45d887d6991f010c02389f50e212b9e24d890d176225fc26285fd0bfe0d7c1d98ae6991b2d943b149ff93fe0b1a645c3c5190532262c88628847f17c411f49fd867a27f44b74c87867e1062642c1a50991320e474858906aa00ec4c14c81847a17c41768c7f975e050c62c4c77828231da63ec0f501f61e2263dc0f501f61bb263cc17f007a12241a94c77839222da4a7c40f0252034c0c98bb6805b00b401d838884cf10e425885ad0a8630dc13388530bc60a444a7809c98eb056c0694c7386f224dc02b4c7180721442630c00f00323182637c0fb00b607240a540c38b12030a636c3fb147d31ae06a841a98d30f142454c6783aa070c04e484b8a86212a632c60d096e18f2061c4eb0a7623a449585c10b86237406183fe9537017c07d8a9a98c70d342884c61802e1cd262fc7070f961fbc3fb8b570c9d31760e4809c98b7003c00b80190dc12de60078b788c73178c31c842e98b3251c41c4871839221c262bc5c10186170a62ac9ed0b1223a41b2837f1865314e5d48a1291d708d44754c5180ce3132627c067013931360e481529897017c156814f017e00dc1244ac38aa22b0a5c5c22906b22e2a624c0f50ea5311e301863c84cf16b4133470f852e092a133c54304cd14be297870f0a4d099e1338b4c988b12042448a5e8a27160c2894c43881e179a620c43709b530e62418c38987f003c00b80190dd930f600b800f0032006a61dc0170032003c3724c398b2a235261bc5ad169930d61fb8c338b5a15042e04c3180321b3a549c57f152530be2d8809c9837208c2438764983316b4293409b81363062489c09b122507c604d81f0947b026c51e4b898136306a43dc09b10f52de604d8b789387026c4e14ae981362ba2150c09b05412bde04d8af6928f026c4a3400f8136) (ReplayFast.packedGroup 6 0x4bc3fa853706b610a40848b1700a20dec18e80cb015e19cc33f4b178e2e3172576cc2512721fd4084806b029e330c5cd448f8be6123a52ec23d124717c4176487196ca1e22175c2eb19ae248c175887119b229740848aec94bb0bac0528a5d0026317252ecca7029d21c605285f3091e335a175c0a505d61bf443885a3185121c63c287c514ba1efc4388c970e9d21c624d8cdb0936309443887b894bb1f1405285f305d2270c24783670be6049405282ed0452270c1ac8cef11af33cc3e147dd847a17c429f89b111b514be279852e85d70bac2f88ba9047a17c44898baf00ca31622d1c23d0be204944e18969118a312c198448f85d203d466743b78a9a0942175c5a30be60bac1db806b1956126c05282db025e2e9458b893888c332c466f43b7972232aa175c5a3091e17cc1db806b014a0bac3ee81090e3e3172175c3b700d631dc184804b05d6235a1dbc5f3014a0edc40b87f9067a1f7445681090612035423089938092053a1dbc3b7093624e4084892318ed0ede2f98ced0c2a02943f98923067a331463b8993009607c463d83b6891f168c2f98369014a123c0358cc519ee02940358cc50be6176c2ee8cc714b933de412854b071623ac1a886e4998f126c0358cc699c727741aa850c891f168c2f985db19c6209440b87f90936123c22d8a9699c7338c491c0650092248a671c5f30bb617740528cc514ba126c663c939021231de0528151039217cc097830918ed31761848151060e317252ec815152e12042448c3f0b0615244ee88eb0dd9168e0528a5d00d6338c2d18cc696ff15345bf4cc79956126c49c8109129205422d1cce3024a029417682290b46270c1ac8cc719e71384299851e99c7297403585a3175202946628ccf06d201ac27c83070612027462880fb0a9a22ba52ec0a506ce270c67185a3014a0d9c4e18ba914b9264e40b89930eed297652e8ced8f2e1e2c626879094bb0c1c184809d00ca0724662815302a2035407d810914ba2bb43f988170eee14dc19e81fd1149168e5d480a50b4633b4679836919ea219c3af4cf580d6152c475838d07160d4445f811d02a2030445b4cf3814a0ba46778cf18ebe2da43ca4cef9752152c035812502a2182445b80bf01822e7c129838f020e142406885e699db02941b389c319c733745c8cbb110ce32c22d1cba9014a2e440358cc5199e0c1c184809d0392054408485a2999f049417489c3118a03ec1984ccd80d633142a588eb117e03ec0c58ce2998b047407a814e972302941b389c3172232d640a882518ff1fdc626c49b184b0d6c66f4b97842e15244778963041e017c1aa4b91814a1524183860917520c2404e894700ca072447d825302a2087408e8a8496ff0fec1c649c3824a270a52ec60903e22ea4542423f8be2049417489c3047e27ee07b894f81fe0cc2247c403091e25fa1dbc2e912460edc626491782b232d2352c0d501fa1d3c236898888c3053c0a68307017602721dbc9231712016c37642e98be604940a7814d017622da0f4c0b1099506265b287c682ab0ba4265414396fe23b2052c0a518fe1f240a1881b10461a943cd840302aa035407e8a5d0ec9055605286a50f36055408e8169972e0b520aac0a50d4a1e6c63f882d0f92050c411843f00d60dac40d880f0fd605240cd8b090eca11b40f485df05aa07cc109821b172e1e0441480d302aa06240ef809f02d225442668461076e15b453241e9814a208c63f87c902861a943cd843f00d62c243b2846d06d222dc06081e9105e15344fd83888817102c06484288d4b02943e4882318fe050c3938b69087e1d9435280fb01ea333c36f4207840e0ac412448d78a9a251c12846a58f9201ac65f87270a9a0484035894705cd050e41185f3024a10ec4628367028630943b286ad092a2edc165c6df172e20220a1c823024a1e6c5b48765198a17cc09288c5129e330436f413f84720922052c2cb014a050c08e813f0cf30f9416a4143814a0b2c63f814300d619e407b80ff07ca006c11a8ccc8cf30b4c05243e58412086400d414386ce10fc2f988c50286059e07b815781fe006a0a1c94f1722006a052c2cb0f821c543ed880118fe207c3c983e50212049408e81210286204c35289390942128c676875d01de2d6c16482cf11ae174415e80291742191c48b86791926055c19080a502cd33b65b187170a6214cc40e88eb19c6006a5b1c1630f821c54400812f16c6006c3f4877919d70c7418d80ad053227ca5b1c16316c5338e4a38b9e96c71c54400831d06360a5c0568b9f13e620742708b628d4b204c3c987170fea14dc1ad84290bae174c28f8229128e222412443e58e2a1f6c400881f05b60f944098ce301aa10fc1b588d70806106c3628cc317361d745ad846505920b3c2e885d5057a00a45d086470ca2190c35986a50d1e167c1a582310a6614725cdc0fb1735330e18387171985338e21f806b197d32966508ce29777190c347823087cb1c5c38a8801103e17cc21d88c506ce1fd429b83e501aa0c1c184809d013e2eec20d841d0d8a0cfc652875d16b6119418e831b0592240c0cf8b63057a245a652cca5173703d400d43e58be623144a78cc100350b2e16583e51736047409f82d519d3082410c875297370f941658ce90f7e10fc2018b9b01aa03f452e874e973701ac24d814903362c245cd874e99d3)))) (q (q (ReplayFast.packedGroup 6 0x31140bf89cf037e31ac04e4c7582823294635c29f04e131a63c188b305a62f3c07b876e98bb1e743d2879f0dee3122626c6430bca1982624caef06360c7414c829b0c9e1984624846909822c2c31a4c49934203c460f8c3d8fb207d41634c298afe30f23eac673023109ae0bb817900fa09ac3ea848a93c7278c3e9416182c20bca60ec49b0c6a17442e785fd0bfe0b7c41984250c6e132c141851907cf169434d86dd07ce194a602c3510a292f7e2018407023128be06f8a2e97a7307402b4bd1857617643e6822f161505860c8816097171f345d88b8b0c6d0c5630480f502b60bcc12d8257062a05dc0bc807d0902005a525c57f14952f360ad8bcd002d278622d846b13c12f2e24f88f715bf09fc1408adf05bd23de0588846841b083447b4b9195ce18dc1ec8b908af71384299849911820cf41a18b9b0c6629342cf85e50af52e9614d831e973717f43178c04972318d449786370bea173c2fe85ff05be2a5c141845b098a132420c83b30f7a1ae2527c8af00760e2a1a0c5d10baa0b04161816d0c6614142a8834087c30d8c527810907c12d565738bb508c219841708add0bae321a59dc211044a1b921f0c5ef05ca0b8411485d1125e18cc24a859d07c11156527845511a11b4e07d8b3a8af7254446083430da615ea4e1c0f513852c5e06a82d28f7b06943de4af584420b42576c9f70c652b9e021804505c9291e460869093c32bcc3e341b9899206e426249c3823e055a18ac18d062919be325866f01e511865da8ac70cc2193c2308673000204624a7c1f30a0920de2cb88f283d302b40f44691867a141c4fe8505077a11742e684e309ca20dc359863305061a441194923850608ca406c42119222ec448683d506be17f42ff8ae70d4e11a433546a580f231e22d1cadd05bd12fe31a892f0c6e17f455683d913c1123e03c817f02ee00f42298c6888c32abc3218add080e0b84064841a85d71dec19e8770847f146431b416996ca1ec20abc40f18e9032e0fe8b58814b032c3e488230e4e02940ab848f0eca06bc236816900ca01ac5e587fd08c2132424a823f1036100c1ad841b13ea035452341698196055c3cd80a515da208c247876508da0bac40d840318d6032c0ab879b014a05a2175c5f305d5123e584879a88c3248c41643e98cce19c20b4caed02d1055e06588230e4e203c3f58725014a055c2f8823d0b46206c1f4806b0ffa0d9457a88290a720cf44b9897f01be03c422d846908d6117455d882f17be20321f4c0cb014a1c9c0ab85a310361f244118b690eca33143ee882907d203544b988550ff90fa605280cb0e4e2ba20abc0cb10462da43b28727101e1c9405282db025e20b4247881b0806055c028806b0ffa14dc1ad842513ea0dec24e8109097e0fa420d80d5163e053433a8ca504fa19920abc0cb014a1f244118b690eca123c40d8403105a33140ab845b08d620bc304846101aa03ec36f87e90f022a5c57d882888c31c9c65f8153031604240cd81c9085202741ad82390ffa153412882970641055e201897f0836035419b814f02a604240cd8429099a0d641b68156847f17cc09282e9085e0354603415787c60e1c3fe40cb82ae1f0406580a508c208fc614446182ae1f0405287c508c201ac3dc8367189a1efc2f989c288c3055c3e080cb014a2bb423085f3179e1efc3a982090d4a0b52230c0a501962bb40ab87c50f821bf417583690f7e126c612894f0f71055e0ab804900ca1184491c5f1047a244a230c1570196248c45185f300d601445c88b17196a11843f98c4916aa0b525c8c5dd00d614ba491c15700ca032c052892301ee047445b814c924702940ab806b06ce270c02880cb130e248c58bc81f0fea204c40e853306b60cf41bc492380d6019402f80491722248c37282351225248e24d8c250d9e2c5c49188c49723017c37688c5027a33920abc1570be208f45d48baf18b12d5606a80fd12e21d6a0abc0a50196055c5aa85f306d22f3c2a68b6395da0e2c457889111d60d44026832e96ab055c05280cb15da2ea41758369129f33d42a6899b115e086412942eb824a0ba44e188c5129d055e05280cb15da055c17583e505a12c5e07e8b1685d70bac230c49b0d5a2c24230452f8436152416a80ff13590bae2f98aed189214bc16a881501fe15245e8415786ce02940658aed13860bac40f87f510260d6c4fa8109029e23140ab42eb814a0d9c4e18ba905d6032a297c8170a66138429742eb95da0bac4cd825311f6086462486e5189a1b3a576c0f7023a053a4cdc947056e048445b8b6685d715241758825102e1fe424d833d127222b40848bd285d7152429882eb09c214bc24d8aed13362c5e35687549337266c0908b1693370bb4114899a962f251c5d98229049207cc52d4aed81fa33140a789238212339a297c7f3067a14140f9852f0eb619fe42c89708a5f03f46628ce485d731fc40a40cb814a0bac3c980cb0e2e168c2978813047a17c43e0867f0eba21543fa836515ea2d5440e467f8e2e2c5c0908c588a5f08f42f8871700be0194491811d0242006c297809c81970bac3c980cb0eba207c3e087150fb6200407782c9059e17442eb8ba1083a00a43ec8c930639032e052848f05d6204c40f871715da128c065867f199a207233fc53300d633145b140cb814a0bac3e0879315da128c201816305b6) (q (ReplayFast.packedGroup 6 0x18cc33781af097d0c5622a868905be199c0d7831f062a13321a0c68904c21e3437981130e9606bc18f84bf099a18cc18a8c228457126c2308b0c82231d9c2f2878d0f0e1bcc097834106a611a434587950d3a0b7c170822b0192101c088841d066e1a943cb8545121d1a96270822f197108ae21087670f1a1bcc115469d8f0e1bcc2e8892f149a12541f0c3e10f2d1a2e64c8b9086a710843b385e510ce1e1c379812f0d12199c161866f06a61e52333c2df0cce0b82337c5d70582106c20c83490cdd0d4e1a0842115361d9c3c686f3025e152c11582e106a6175c58284188d13127c64244bf863e133414088f6862b09fc47b422b86362bbc14d8299121604620aac0df059105064e780090c2a02940978ae70fa61f3449e81090282324462484610eee32ac5c483150d12055463d86ed0456017c10a807908b6052c4ae817d0336057418f800f052e2642230c93d15ce126c60e880d10662ec431b81b706b60a0c25f41e9927a296434e87bd063e07a414e41418842273c00480a5025e050434481550456116c6548c890bc617d44f1422b927a1f343e98ae7155e28bc5638119125219d4115866508ab06dc18f80b109990556078868b10c1050621089cf0fa6042449e87cd15ce0aec004812f02820dac03584610ee61dec3b684550efa14cc270822d0ce624a406f840702221b145e885d9036e2e6c0aa467381e22bc20a0c93d0f9a1f4c0a087730ef60bac3b687710a7226d452382010d5505060a0845b127a2b9c15d89c5152e31242fa8a70828324f43e687d315ce2abc5178ac718921dc44e2877b0a7225bc0788672801300240a084c38f0a08fe45988a3179e1d4a0a0c4c3139e00240a0843f06d620343c88b550426239c5654141898621044e7893d15ce130c130800902821d2c0d7846d0d5a0c7c5e584cc828310ec004878b0f0e273c49e84c3014a044c3ca833d148e07cc387805f01f61a940a0823e8e1f18545c483150e01044e2cb82170e1e120424481131449130e4e78009098610fc1b5880d0f2233745aac0fd120e3392406c49b101a2ec431b892f0a320b7a261c9cf001210ec1a0c4c306822a6c45982d104320b4c07b8c9a962b2f3c2eb88b305a6035407b841b08da1b8a1a0c421025e0d04584893d15ce1e1c3b3878b0f2a0cf452381f703fe24a420380c908390d0658482e1125e12642ea893d15ce1d9c3c58795068214e419e8aed8a02098c18d43418f161e5429c83408987130c54d821b11662b2e64e82d89537219c3a544c3884204bc0b184c306a62a6c22d8a970e1e181c1688a62953724f45738aaf158e2a6c33382df0bae0b0416184190836009c4944a9b836e2ed418f829b0ee1199e49e86670836173c5ef86330cea0a0c3324667927a032408c86710cea199c33280f30506009c57644c3927a108417282e10ba2175c160892f0c66127c141812f0c122a5c22d8aaf16aa106c58b878a86a7086c10e820b13861c0211fc21500be01e401e800b06a61a92004c23f139e002462e86fb0f6a1eec15d812f084210ec3dc82c703e6130c3e1833d03f208044da89290fa526d606f8aca9253194432586430cea04640448085158e2e142fe8a588987165c1c1874f01de226c19b8a208707165c10b870f0902122450a811389da2392004c009087e01ac1b589cf0576241411f80a519221f3449e822908c2130c430868b02260b1430a8cab07062e2463d44c38f9a08a449e8c9106d60aec48280d501e20e0c089cc1d101a20cc0db8112870701ac162861519562e2418a86ed042a01e401e8383049d11862a5846086a732941a9829f1321002621d8421139e08fc30a80a5025e2da43e987cd021208a434488630d1600243aa892917120c5407d86ce801307cc3e687d304c20b1409784c30012031c06f8407083a0cdc19e8cf117122a6c37044c386520c9c3ef8aaf0a720c7426183748d170b1430a801d040233c45c483150dc100260f1893d15ce1aac00485390d16081249ec3d907ae18da494c6150eaa2e2418a8c130d9e017c10a86a512523292355cae70ce60224042849f034a2b1c31a831f0bfa0a7434e8a588ce7046433886750ce6190c355822b045a0d84327893d13691a263e687d304c20aec27c886303c60b2457780f101be046410286890ce91c3e2a48b14847f273c11f870f188a317621f87bf1762242624d87cd0c6e2e2c28c89089717126c3e68637171614643e24c4588761ee43da87bb05761f4c51c87c303fa2d4619e8a469473108437d87b5025e0b2416380f101be07d4325867502322784563470f8e1e10fc035854d08c11c3e210812f0e1e1dce15d831d0592069407880df15ce1f4c431811903ea07f433887df0c851c3e2a4886303e61f3418d82290e1d11863e6831b10c608a414b8a38847f273c09787cd047e10ec3b887cd047e10845b487490ee61db430487d3138a1dec1758a4703f22fac23049c58ee21dac5b487490ee61bbc3b686090f9a1f4c5c88a97093e116c2448a2f176a046433a8665045e320c3be423f887e1ddc1b5849b176208fc4064461884208a43b986ef0ed611843be85ef138a150c5a889de88c308bc4be88e308c1291e29c8a469197085c46549cf814a273c63447e181ee103c08f814f00d61f824e7c0a50df218545b48c5d0e9a1da45c483150ede085407d807912ba) (ReplayFast.packedGroup 6 0x2e341ab83a3051123de2a6806b087a093c1298285128e215c44bc12302a121c60a8823910ad18be2e6862f19bd21962a4858910a21432419c0f5192920362f084f3179e2a123f0c5f7104a22343b088cf0d561df23dec56912a11dce45188b30d9d1c3e10487888ceb10e42f9812505d219d446289fa8da706b45d246c78a2e0da43fd843d00d61afa33ac4390be60494174897b1752231407f80f70665128629b82db191e32f4612835b09421734317c62f0a35128625184a106b6100c214893d068a12f43198ba10b3e0d6c2018bcf0cea0b5406a86c7151119d629b81f30412296c3ef86e1018e19d408b46c78806035407b89730d8a1b8455388e7035a2e943bd46758ce219d43358665067224da361c7f70eaa233c35587708d7f153444b41e58ebe1d443ad833d12fa0d6c25084a30ae224dc0f246ab84262012352c329065a146a34ec40317e51a462c4885111c91a3610c86e2805700ac01c8ae0893f0b4445183e18426082410c86d883d70a640f5434587c20c5c316811b0f260d141f0862d062e046c3c98b95093d0d1641089d706891a2e0d886608d13084448c43e18c5a0c5c08d800107c221bc39646678052107a2f2c5e50ec50f864eb83e08c9b00d41aa43e18c5a0c5c1f0442f8b1a172a094c40f025210ba1f0c001068a0f822f2c1010f1108162448204868b0d144c085e50c9a199a33bc5cf083919364598ab305a50dde32689a686c30ddc1be853706c119ce14088468cdf11b444d8139004613fa333c11b0f26179643783448af71204615452d90de1e4a22ac58f0c550d16000811b0e5a1cfc2f2834508da144c394434581aa1b9c39987390c2a115420d83450bae173c20187410c6a18cc39e80c90af6167439b87430a5a08a411e82df0e5d179600082d30e590d1606a841b0b9e18d420f83370d121b9c399873909f223a43a18a4d17420ce45438345099a29dc0d781e1026e1ca2289c8b3026d08162ca86288237081400087c10e6203a437d87b5023600044f4873089ff107c266813901562a1c1b983eb00b2196c35f44bf8912120450a411b8592217c49784c113c204cc09c811b0f8507ae5a081ea893f2b3c3ae448f952e322c474447b8bce116c603435389022fe2102c35300020f8439f88010fb61c5441080e9059229042eb82bd057e118c23982cf12ce24fc01484ff0fb227343598685168208121f0c86f16ca1d121a9c00106a61cfc3ed871501d20b2416789a10bae1b144b380290fb20f84230ca6106390f86361861502c611ec224892e86a700041a9838308c200045b4886f0e52116c0008609152e1d041f081fd093d0f86000873910c60b3c39780d518920f8439544618002123c5b48a4513410f861f0861517120c24183894908c1123e00089a101d20d4c1c18ab10c123124247872a893f000422d8609093d046e2eb82bd057e2f0c4b383490c86195c3388059010a046c053449f99121caa247c3e11911118650e817f00f21cd21f0c615171218242448481179a318439a858704b628c21c1c32b064e259c3994353808625dc373434195de1b1c18d422595de2d040f5831a814b03fc11282d880030004052879b059722cc45182ca814b00043e48823014a1ecc15d880f0fd61c941648aef063f218c0f4c0f101be07a2115c1f5189907a618d831d0f9a02b413f8864800300040f4822b0f250c564ee835484e313b4289422b9166228c5e7801a83d300043e080a50f561c54400812f05761f4c3e6831b063a0b2413f80ad030603bc4f9418984321e220b4c0110fc1002607e8c5103160272000c001014a06240f4886702d20024648822b19b100262108169025e2b9c49e831f04c2002466a821307060b6403580d5068226a423585d70629002664f8b650fa61c8c138810900be03ec03c821518de0024247431f863e0d4c66a806b16ca0d063b180fd05b2053c1048219023e1e220f4c1e902d2219c51984c283d306240b481e9068210ec1a9438399aa084c16c80d501ee03f407f86e30ec61d545bd846b12de1d7a1a9cc8d19aa03f416c8cd5043607cc5b2893d0fce1fec5a8882683d3323418f834104e2002c02f80fb00f2085463a81e8868310fc1b5880d19b107a6646831f03d209c218fcb650fce1c844058c490efd09c64e181f110e107a610a848e837f14d45ea41b982ba12043694009833606fc18f809d052e09c2000c0010986000400489ce82ab14cc4ca40c98a7227f2004c6fb0f6a1eec09787cd0fa6002424d8c971762243408a863712122e2c28c85fd05061ee429887c5037214fc52c87c30d2a1a440f1823280131f4c3e686fb0f6a1eec09780090192055423680ef145e218444d8029125105563b582bb0df61ed43dd874f07061f0c33981551251032615d8b4280131efc3e982bb147222143e14001939e000405282c5025e0324004846d0283228c4598b0902271b8c088c21905a1002657380090d121154433866681932c2458a400984560c9c4bf4001939e002430a80a5025e05043c3822b0f220444130834108b611b4654874b02261e5466587910f1a1e1c37982df05c204241a98a590cee1a34230811917be001c00080c90406107419e878b03d212542bd83e083d318dc14181e888c3022424f81e886a717f42718635124e17621a0c2610f1a1e1c379868906821e5418a85d10586))) (q (q (ReplayFast.packedGroup 6 0x67c332808f0cc21b3436d818902d218ca0c4c5cd16160d0c2ba850082d31f9c25e8635092a05a42d2839909c624ec252834908062b742ec4169852e1c8c13187fb0d8e10f42a6806b11ee05a447d8188811300ac0658345044e1d3414489010f46022456942898f621e7c37b87a507b5089e56787b1183a31a20c0c463156904f63138bcb0c55032e1a289fb174900ae1a284bd01960b9c01587190fbe200c09e875f039a121c529877b19d60c740c2818314ea24e41bb8a1f102904f601588030fbe1c6409e879501de0534164831b063a17440d6819f0c660a046498c01108d04f6316834501960b9c015871b0c2a19d418d8297027a209414484a10fed04f61698a5d027a20e2015c2e701960d1401582270112196414e81808cb30c6c49e84bd03fa0a6416782c701aa24bc4e7870710aa242a044c539067a26d425e8659179a1d4437580888cb32d640fe86ef0eda0222113c0ef029a0b2418d831d15122d8410081fd0ba206b40cf829d0c660a0462f41818eaa2f343b8414d81de0b3a015c4bd029a00ac3a584871202294c3c587670dea1bcc49e831b19d6098c0c087970be208f45e18c58805718545848675176a1d841b484a100561d520a6c6590dea05343c5843d07ee153403588db11c22f445eb8bd50076089a0a6c31b063a0cf4379893d097a066c0d6819f0cf61e441f68439024a211c0a6828101aa19dc319465986360c7414b819b0cb219a447f843d07ee11f45a34669979e1dca32cc93d097a19ec5d0849f07db067c0d6833d0a72098c14c8c930cd219641ba8c7307da03b454346998afe27a233dc33d12e605944bf429d87ee10f418d831d052e066c47f84db08fa125431b859d1496171a044c31b063a2d6405681f9040207f44e6867b0d3206ec044829c85cf304c065426392fa098c52d40cb8196209c40187df0e320f6a0f2c281139d032e1738ba5068a12f40f28ae90ec60c6c14b80cb0a6614e441588550ff5032e0e68723058a0c1c184809d07fa0194505807500e21dfc45a854d01952ba62fb88cf0fc318cc18d831d050202b453a8681853a1a040dd41e583ca1e643c686f30f0e0f6a0f2c2e7174a0b6c0f287e10e461d8c41580fd15d10b9e5d2834505ce2b3c41342e7986203bc5b08acf0ff61c8c21e854d05cd30c66118c2b959e1e62611c2db03ca2b3c391882b0a8632041734c1f8022002c39a4c1d81de2d843d183f7059e07f42a688e10ed1253e4a782d4982727ec1a247e1976a1f82607c06b11bd032e46787fb0f320cf406549a585be0b84117822d13492fe649282e097cb126c48a4be18ac60bca5efc58b0a292b0e49f89ef077a11245614bd98aee15bc35c49dd88c6101420d46bb80ea27744a043ed8cbe1aec1f64b37821e2cdc4ce44098892102421243cf87e2164c1e74bd58a9a251c47d4bd1838a2d9a173c309060e251c42b809d00ca0b9c0a848db887a01ac35f88db11ee0da2030c54700c20d445eb464b8c9632da5e6c5910ee92f2e2c7873a976b2ed42f88ba915d317c4640823d15d22f0e0328912976b17c407e80f701fe1b8c2a1823d04122e0448947e18ec203f443587e0974319d438845b588720ba20f2c345174a2ed40f287630cea03f40e6890910321fec1ad85370b6a05240288379067a21ac413462f8a6e14cc3fb41e5974a0d143178bb503ca2c2449f856916c7152410d8bcf0d121b0e16a80f70dc507961a28517174229cc33a8369191e00ac361853716121d6c0f2869c8c5f145c2fb867506d2206401587fb0a6e0d6c317402b921610f42a6802b16c52ed656782d111461c3e10c870e9763011c022851e974b1d1439987390dce0f6a5cdc65900b12b2641e8ac8972b003c00c8a8497230b5c63889ac9717313c1c34ad395a61e0a5c4c18314ea2e162e882e0943f035421c8a1e939f0c7418d80ad139d08ae0fd822a848709141214b6380d62d8a5bdc0f1183d0cee29c833a921f17b462945458a8a243a1bbc5f706ed27fe19389fe848708f412143e787b20f9a406c5dd10192aee1968aba96ab002c62542678bd6099a489cba912252d460f88bd8962b002c66942078026081a31cc5ed0c71243e21d890e80c715140314a57808e295a586c6030c4d2c162408c0e906703f441941298be604a2578c5eb18c92b2e2c88be0956316245f245138a260b4a54fc06504912a6e53186289513037c53bc2bf059127fe4ff8977059129c60d480e3026507a63e9831d10be07a44314909887a242252ccb0910821d22484c06b12110dde2fe85ff0b9e0dda4acc5f312b1293623f87e48abf157c27b4a478ad225f2345c1a10d1529162ca89de9473005c0078c308d6b120c35a4a318b32297a506c6250c4e30542bf847d18b527ee30486250c4e30542bf847d18c127a623e875893c7016c06249e185061a6a4eec2ef02ed273e0c289f2938b068454f45e58ec603e42f249a9864e0cb4280499583e205fc0bc807902b61c024c8c15b12ce05e24bbc0290fb1259e23f848512bb2f34308801683d3060c0f445b5821204945068818848708e412185b491bb23741ab45b58b92172c2bf85b4925315344a388bd0472092a45ec54d128e22f404e492786d20e2248cc23504951a4610d8690921710f403586bf029e04941b44909839a03f40a9428980d610f42a683f70d7e2f5c1b488f70432) (ReplayFast.packedGroup 6 0xc6c56b81a1036201fc3c187a30f5a14be0748b60874f0e9c27bc74b07e726ec3a6426f825e110c1e1831d03360fcc27b878b04de1e8a27bc40306b62c3c24a8b3709ae2fb43c143f38f2e09bc3d743c38f2226ec3d443a789620c740cd886904d712c4210860f185a2d3418788648443061c253420d948e20520dacb3314dd04c62c585470b810106185804102621c8440587e70f62043c49c899d05ca0c7418d82c104fe06840d881b5123e1a2a098c041084202a4647831d06362b5c0d081b1036a01fc3cf87a5109a04c20bdca8f0886135a098c76902f61d3203fc421191e043c59b891505ca0f54253827f0fd90106307807f061a01043918763103204c44378820826317ac41e84b10c7a30b42ae86d307860f2c26c40418ad204c411080410cee21bc3ed871710ba0c7418d8ad70c42186c04f81a108e617442fc89cb109104c6186830f02621be4106885c826315a418e831b15ae188430d819b034206c422d84730ba217e417082df026209fc4ad83db14ce17ac258870d0c7a1364616885d0aba0fcc369407f861a0c3c03f86f910ba0834110c86f0f5508363d485eb0e9a1be4135417b83e214bc601407f861a0c3c573831d0636066c0d0829702f61d8c3ad87510eae29844268749041a17ac258863d186e16ac120869916f22df427b8985044209ec2a483a700fe02cc126469987e213641e6884282f70c740da830d061e05ec3918819104221742f5826b89621a6431e417b86360a5c18e81b50342066c573817b0cee1f6c38b884d10ba1de40f8807510da2acc41f826a82f70c6c14b831d0342066c573886b0ffe1f5c389885d109a1ddc0f8852f00ea1bb441f896702f521ae18e819b0bd612c4616863d0b561b4c434c48515211a6641e886908fe1a64432c5ab16f1215618d884d87a22b5c0f547e181c626223dbcc090ec91dce1ea83d7161d1bfe42f87b08943043c53884a08db730545f486248da70ebc00b8b948d8f1d8c24288208af712dc2bd40418e2a06d4020468187ae1a02360cad710b51afe3c18b3f0f550f6e3ff83da8d3320f424288688d030f5433ecb0f0ffd19ee4a38a368cef200433ac1b5150516d60f8852f0dbe084c568452f820229b21edc7d70e2221221e8c473079315dc3104281930e20a213cc88d0b9e21320d4cad716ea050c4244159892a24520a1c473068627e2056c7650eba1d8461b875a815316d432c8345097a0c6c18e80ad035206840a181590e421e643f380a901d20a641bb83da82b3050c18e81a10352066c18d80ad0b6a19642fb89ef127e18cc22d846308e60a042a88a6701d219d4379878703d5050e2da831d0352056439081a103360c6c0568345097a050c3bf8299162e14ba0a1c763042607c44b185e5028626441d6858104f1056618e81a10352066c18d80ad0b6a19641a285f713de24fc319845b08c611cc2b482810aa2299c4ad80d502f205640ad83c9119e21ac55343c9852e211c55583e1007e0f441e48272815316d432c87210f321f9c0748953137224cc15e80290cee2c9c4e28321015226ca33bc97712a519d606a80e90e9626543b3467391661792334c987154d196653985f71015193655d85048a5f24f453e852e8b6b0d144c084a08a5f0ddc3608634894318243128627182a302434c43db8c660f6c31a43ed8c222f821edca7b0ce5050e0f887230bca2a6423f815d028509e60f88a9917c61e2412d807904f1050e0be817900fa01d40a143c984ae2b243db431587921932030c3db062a01821edc02b00c20e662a38af6862b00ac1a2858910a2182454b848310ca152418a429d83e21da20ddc1f10dc90186065802b068a06ec14e877f00c20e6457a87988733152410b820f066e24cc0778b970ec50186155806b00c2022444e87b10f320b9e11487cc853b06ec1a284bd0bee2b3c3f041bb83761c8c39087e71016032c015829d0f620b9c0f4879904360b542978bcf01ee2a72173c1bb053a1ec4065802b0a9201ac0dd87210fce202c0f4831b0f320a5c10d8252853b06ec390880b01960d1418d831d05360a6414e8c9305ce308c3cc42e781de27fc499429d863a1c843f3880b097a27cc4e7818314ea24e41bb881901aa16d20ddc5f714e60d1425e85f7159e27bc231847306360c745a0829b053229d40dd89f30cfa1bfc33540618a9210f4030806b0d7e2f44475804f128e22fc128811d10e10a26303847d152d07960b481ad81e206260fd82ce82d330f43234165869a2f7a044c54d181d00ae1a284bd005602243d681650ebe05a4413848714a606243bd416581120d1456788270c122832044c16501120d1425e81e515ce24f418d831d015a06b45c485d1139627ca0f2c16501120d1425e818995ce24f418e8b8919d50596044818902ca02240658345097a079414e854d07ee10f4144429d8cd228cc3c541e586362b9c49e81e485130c6c18e8297033623fc113c47d1355079618e867b07d9059604480cb068a059425e8169063a1d8c39087e7101607a43cc8b8919d61aac3bf4169897a05a20d6c0ad0c6629d4140868082d317dc573893d13a218cc0f2831a82cb05a429885330a720c74567882b0ff610f403586bf17ae0d8c19b881912fe0594456416982d2062649e8ae706360c740d6819f15be211a0b4cacf0fce24f457386d303d20c6c18e87990532)) (q (ReplayFast.packedGroup 6 0x18b408d431f905a0c7c18587ae863f039c3cb8aef0576201c3f1871d063e0b22073c0e70f8a0dcc41586090082018441683e1103e2c3460a86250afe30ec2408ce087c3039c3e280410e860dcc415860907c22fd460a862508fa30ec2b188a302c1104632d86dc87c30dcc604882a86e70f843b080e70f8a212416c841107c21d841b9881f03e6261c48486ab104a1fe43be85730675104607388470f890f8623b899f0c42035416a821b10d90dce07387c5100e1f8c38e837307c21df4577884c87c3039c3e28af5104a01043a187a701121fe21b9c0e706361f120eec57302df11ac310416d812a02640ee410d821a0674099410b945a09aa073c0e7113a0dcc43587af0216207c0d588070fc61c7434c80228217039c412889d0e3e042c416816d0b121894315848302dd05b6567882a82170c0c43e8a3c81cf0dcc073882b02161df4421816d036b207c35a816f0c4e189423e8587187505be3038605187505b607181ab08da21ac3d78139083601442eb8ae505bd042e0b680e7021620aa0b6c0e710561824073882b04c218940abc2d305a20be40b783ed178d042e313862b0c0e18142c78c3a81cf1684331876101ce0ad4085881f08d618fc27e857301aa0e943be410b83a60c8a073c6630ec20dcc43587af02ae11ac40f81d301ce104c2088b730ae629543be40e788c611cc2d088070fc61c740b685d905c21394271810b10b60d24073841c82db11ac231816d0b421f8c38e82c1058606d434782fb105a248c319416d8fc61c7417282df021a042c08782c1036a1b2417d84a5125e20b20abc86b0f5e0dcc33187610d42035416c81f3082a13ec17282df0212043c0b688170ae6055c1f044fb88321a8407385a10fc61c74432882d0c8a18cc37f84fb050616942ec8add0da9219638f88648d4316843f1871f0836107c2eb840506860b7c350882d10cb2bfc47e46a18c661bfc4f0466386e6038c23b886b0f5e198c20d841f0bae0cf416f87f90452268a27ec63f09fa107a331c71f117516862fb82fb10590dce3a188a310c9008e23680e3027204cc44d8a6b134e132443883730156043401183b306961a84331865f0c821684254484390861d8244ec8250ec20b444838b3a90e311b44cc486f8692191a435c2f510d5219643282d090db084c41285730ef921ae185882d0f8a21a6020806090cb2f3c10486e490ab08d454f890e90a30474650890e909303f4423c0410e85210e48388e7159a29b437241a18342018241fc57d0b16003a06bc0d714ed1b0654486c0907b18842b9861d0bf2119c5b743d196820f4456b86b2896f1034215894b096e00023ffc54b1809047e207811f0861075619181d5117504ee09d80cd15c51fb616482bb0ed11ede0f981fd118512fe3a7857f097d1c5e3a782d1120e33a237fc5f90ad61862376c3fb0b911b4e30885e68d7f17dc4e8863315860c6a35dcb410c4211bc359469981c62be2348c5430d1717a460c467789da2e1a213c427084a045452b4207846a081a217c549085d0e9e19e8539114a037c07883a713f9188e02589928a1314242f345b5843615241294585830e1f4a2acc1d718ce0002296c35b0a6e147a27bc3d917e2169a250c299063511ee2c585ca82fb08540be40e181c22be2230c20b04950f3e3018a96878708045ab43a788d2117420b864c855312b452641b1890a11fc1d7417d813a20f415486ba815305f405a8178808302a4020886f1046068441789810f6d068602080a913021d94393880f0e4a0e9c3cd89b906360c741e185d105760a5c0d081b10f021ecc42389530c3609f418481f30ad221b404e43c3815201043f5880f0e4a0c740d08854874f010405489810eca1fac4078725063a068418d884d0b6a1e0218cc8410f010a26071884e80832604020426987f61aba131c54d129901fe42f87aa808301fc0748041048f18245c789a080ff01fc296807f008230243a542278b6216e441e84d880ff01fc230807f0082182431384810c123054312886f185102b62bf8a4880ff098c0208c090c1201fc06a80ad0eaa17b41d383f70d22153416a875f129a07cc10c88dd044e30d42e58369048e0e22113c5690b1e25443ac8761095a16b462340ad8bda02a46048609015a100c34882d50ebe07cc19e833b11c61062056c4bd0c121d6c05684b1157a0a243af897d0ad20c64311407f8bda3024304826900fe089c3aa43a78962161455e8319890627a2113c3f70bda15345d482270eb622b419b83131426251c6368069124d089e2a683f7142610dc2c282b7044d09a6546875f0c46214423d426381520104604874d0eae1bac3a884bd0c1204bc250875b015a17ac2588b4d157a1674144875f09c214cc1d3851b0a3a03640738359045e08b41348b33086e1a2c3aa831914b6098c608428998720a243ac43a780fe138429987550a3610dc1ac826880ff14e419e8bfb11c6107a020c04100fe0e9a0f3c9030a3a15640f343a7861609be3cc80e90dfd01fe185807e84d70fdc2588c4080ff0104135807f04dd09ae43783a680ff13dc1fb831d0636066c0d0829700fe1e0c3cf86f70f4a03a45208933109a116c19b8769151e0f3c51a84ad14bd01fe18e81b10342066c56b831b097a02a44dd807f0f2209ac2428aa4874f1e4c4dd86be84df12f405483a706ca0f0c13789ed063a) (ReplayFast.packedGroup 6 0x15163ee80608a87192403040c3818601822a0cc6d00c114fe42580608a7b3164030453b98660182295cc5500c1099e13380608a531514030452794ba0182031c06300c114964aa80608a472efc03044fb923a0182279c9d900c113c64d8806089d725b403044979256018223ccb5300c111164c18060886323a403043b7969601821d9c9ed00c10ebe500806086ef16cc0304371947e01821b4c9c700c10d9e4ab806086c72344030423b847601821b0c52300c108de11b806086830d8c03042a98b5e0182144c5a900c109062798060847b08f403042278bd201820e5c5ef00c106f62a18060837717c403041b58a7a01820d8c54100c105f628b870482f7145c12041378a520182057c52700c1025e29580608123149403040558b5a0182027c4f100c1013627580608097145c1b440498a2e0d9a01fc83900c1004e29d8060802315f42e0400b801606d402686f50e061c3401f81e880171bf40da804d0dea0aec04880490026002c02580110592035407786e303a626ec0a486e8809b0244027804b009a1c4c02a80410dd210e421684b110d21c9a02acb170dfa002c008801300aa0bec36f40558dfa002c0088013026e1b8c0da8091009a1c4c04b8c1f097a1c0c386837718121c8c4e88ab701221c4c027804b092a10b421b8709097a1c343818377036a18cc01f8a7f0d921b34368868300aa06f433281390506014c2d140558d961aa436480910e26013c0258495085a10dc384859d14f21c0c3868055027202bc1b08339067a19ac38d859f044d04de048804d0e26025c005801102c6040c16940978092012c21c8894809b013439180910c1218943138c1508fa06ea026c0130022002c026875300821ba404880490096025c3718137039a052204bc091012e1c2423b89f9067a05f204bc0410dd2013c02480130016004421e80970dc611dc4fc83f715d5025e37480490026012c09b8910809b024400580110026025c37182c5055201340e9817a82fb261c38d417b836a004c60f8915092a10840bd8090809b024416280970026002c00886e30552307c22d81b112fe0cdc026817d0a9a1c220bec1b5166a0cf41d7871e809b06d4027804d03961c2459a817d0e3d072e027804907ee0e220bec5a90a51025e0be86e901220764024804b02920354201841b109e025a0bec40301c60a2420d80978e46116c5fa4091839606d40488a330de90246009800b0022006c04b81cb08da024416982d101aa2624389843b0e1225c40be41cb8016004400986e3012e072c4198c170369072e0e58013001600443a989491406025a0e5c00b0022004c3718097036a0aa40e580490096305c0a442a983960124009804b1066052204bc013183e02442228041012d064e0138378812f1bf40268049056a0eda048c3710682024404b804f009603541d98713085a10c42f58727032612ec20d844d055110c606a81b505b6013c6038b12876703544c443718682004c0488c1f0016004400d8097009e012c1b88713085a1254264819b03561b8c16986f5086217ac1d94431809e012c218840118190ece0c984bb089a05e21d7c53b0e350dc60098091183e0d044c480e905a61bd21a0c0130016004400d834108d6182439143418026002c008801b08b611ac31387228553176c22c41df922a043c4bc40918092012c04883af029502460da80130022002c04886f50576006c02780490e061c3401f804b03360aa451781df0992133407880ef092a0f8c371842d03961c4c3a98001080625fc24b833707660e1c384833d06e20db438d854913da246c03086f11206146c58c83408553024437a80130022002c00d845b08da11a4235845d0dc61c8c0e580010552105c1e7800b01e2037c02780490e1a00fc38d84790c9a0e9c29888af0e1111e6009800b002207f452986d8855306d404882a8875f06d40488c170de9024600980110016006c024804b01220544311819b03960354371846d03bf013c025898913e21322048c2c500260044005801b009e012402587530122052c06a88330dc61ab42368495131210b4389409180260b1404b809103be20cc31142a990be1bd2113c71f0a7e2f720ddc57f075d06d637c830b05ea1c9c0098011001621a43a9417d84361c6a030c56300c21f1438f81d5056622ea08dca8909f5039e16480f101be13ea030c563025e11e408d881f0cb61c7c03088250a9205f418780e682fb046c40f860f0e3e15f42c58c3b055211fc25685df044e18f2073c947110230bc2e14061836a20ac073879716da1df432d811b103e158c0e681bb03e226443728079025e018441689170e3e0c340be447980c220b206dcb7508ce217c43180eb01b620f40fc847910b5196e3b081b51056039c4438796836b196c3be811b0369196e2b1812f00c220b432d87610616198c3d7465b8236207c32d87748cc7039c51987968cb715a42b1811b103e039c3cb8589120220943fc81fd067516860fe89528ac71d0c02087c501ce1e5c4dd82f50f5d13f6078893300520b3a27dc16907a112961e186b288c310ec50741bb81ea03ec0dd411b88c21ebc07387970576046c3e282b5094a1d0c38f81d4894b039c4dc879688c3046c17a87c487c30fec04a854d0b922e0c134437380be2e720c4c23508c103960728188863f1624479411b81ce1e5c18b84bd063e))))) (q (q (q (ReplayFast.packedGroup 6 0x86c46946ab81fe1ada1ecc45507b11a0610d8a0481b714cc27080da8cf71964407467589a6030426845f1890618aa2f7c3f70b951566401853907aa0f4c5944541890e10ca04bc241046e025a1c5c38d07160efc007445587ae15041e984550c4e116c262445587ae0f4c302860706d2131422d84548a8314d42a0860706d2120c22a45418c4e305423e83688a6b18145f34521890e18f2285c09d05460aa42e441e7887a07642674007800e079a011c1ab00450e9e06183a689bb0c5c61044db808a2eea26cc0930cf50a9e2a682a6848710ec121413187de04c226bc0950ab112f62a4891a887f12f421f4441897a1102246c4bd0919122e25e848a87ff12f41ff44bb897a12ea25cc4bd0971000626d800089ab136400044d389ae0002268c4d50001133e26e800083af075c00041db83b600020e0c1c1000107160e28000838f071c00044ab8956000223fc47f000111f623e800083b3076400044b589a6000221cc439000110de21b8000887b10f400043fd87fa00021fcc3f900010fde1fb80008967134400044b189660002257c4b5000112b62578000894b12b40004487896200021f8c3f10001121624280008907120c00041cd839a00020e8c1d1000110c6243800086f7133c00041d383a600021b4c019002e003c35b409783960d0404b4267842e1112061c0c300020dac00581bd127a203c02a88530c461eec133836506d204dc2f0823b076e0272133c26700821ce2061c93d06f614e4061880286f70dec19b83d507a60dd2061c80f001612f406183d9849e202a1bdc3d507a60dec40183cf8a722ca21bdc00b049e10c440542f787aa0f4c29a8b2884d7116c1e7424f87ae0f4c135400b801600041eb83d3049e202c135c46b0989002e00584e110060bdc2ea89b904d61ce217bc00b09d217543e780870e160f541e987ef0a6e0b1c16489b915120dec0128bd2849f002c27088030baa137c44488e48017002c401853301b5002e1ec83d501b6148429b82290fde002c18f86588017203c127826b0e720104340800b0f75093e4078001049e1ce433a87bb05f6203a127c54900d60a9c3dd89c9052e26343ab824f03e6082c10e8863059e1adc3d280d510a10a9e15a89c884d7152421e806b07ee2b841c6804b04d6203c43487bb056a22a42858b5c84d70fdc49685f104d5036e1ea83d90a3502a62528578803709a43de85408003006c00088410f250006054800105ea1f02054c7ab015228cc3ae40a9803600043e082a702c60bda03fc0a90bde05e2000c0410e7e006c03f80010f261aac044875d15ea1fd423b878f10390006378801b01b6163410b831700821cfc00082ab09d60c2c0be82728de3006c06d82170a9221fa06dc81d062e010439f800101b60c2c3d540db862e010439f800100fe20043ed871510be036c06a875d0de204243e946f19942192208dc54d16b9006e00d873f023601043e046d58ad20f8208dc6d50236261c3c946d5903a01fc3bc85730daa0bec41146e9841208dc0de88788dab24fc03f45ad848208dc2d643e581c60f8623b8b768037046c3c986d501fe03dc00d83e1103a13bc65d83e50dcb15244d643e582361e4c36a80ff01ee006c1f0881d09de32ec03f80fd0eba03541f2854717b6281400c8b7d109e204a1f0c07f0ef215cc08d879307c21b5236ec54b12c11b5608d86d48cf32bc41b243e582361e4c33c875d100a228c1f2467980fe208c2fb861d08ee01fa1f0c0fd114e1d7208dc77900fe20043ed871509fa046a1cec23d1346193217cc4ef06690bde3ae85e9039e0be417b81f100ea0e740bb8a1d05de006c10a8940873b1d740f8807f0bd2073c18b8ab3020a1e4a176c04d0bcd090e1a0811e8187180c061416d8b1211120b3c0550c7901fe0b6807f0f2622cc45181670cf106fe0de813682db05b43e080410e7d05b6410807f0f2622cc36e8ab302c6059c15a832302da063404e80bb018216d440e839d019a210416881f30dca0c0429e83e104861fd40df82ec8dcb027415a86e5037a172c2c7815f18511b960bd8a5b13461fd21cec07f0f2622cc36e81671566058c1ce416780fe059c3c946dd80fe1b561698792868b06f415a857f0512170a03fc82100fe1f0430488f30ad20d1441185910b121de440e81fd164a0cec29987f5076e192433285408a5701540de8c570c91030e02a80c30a551b462988533075d01fe36882f501d201fa368c73f03ab0ad40ea46cd936a03c455d4015802a09640f881608d6b15a4085c9d712a1002e005810a8ab3002c2ac46ad801633420eac00b03a919ee005867a8d43002c45e4699801624a22d1c00b0b45002600580088d23002c4cd468f801633d2345c00b18cd14f6005853c84cf002c133468380162eaa150c00b0541199600589468cc7002c542432f80160cba19ac00b06690ea600583a88cb7002c45f43ab80160eaa199c00b06650e7e005839e8c9b002c50b40bf801602fa324c00b10b9188e00588fc8563002c158418f8016063a2f8c00b10ad17be00588ec8bd3002c45d409d80160272151c00b05450a7614e874c8bbf1e7457e874c8bb7002c3b785ed150916ce02087348b5f15341fd8b448a2f06f40dd823d012d0f8628b83e080c32d7c03045ad8d2201822d4c68b00c1157e28b855e8b4720340304563978a0182247c48f00c1) (q (ReplayFast.packedGroup 6 0x1ee4434830b0ff906260c483090cc91b7650d84ce8d3715243ca46938b9a147233ac06b087a054225cc44d097118de0eb81c50139151602585448bfb11ac36b45cf949618922dac4390b4b19d4324451987f2000214cc29b05320bda289c0f50c920c3418781c91439109e26a84d307ee110a212c3fd0bd10f9e1fb84ce822b0454394810f07ce1f4c3a543e7884a21043a483e7119e1d8a212c9870ebd0f9e304862708b61c0a08ac1150e96228c45986e30d1a20221efc2b50b690f5621e8a18822b1bac3a88003022a1d8c1ea81e90e9d0f560ec862d127e0f5426e874887ab15a415d82c703e62dc43af8549056a0f7c1254115825e0754001874f0fa604541f3883707a90f9e37583d70e910f563af8b7111ea1d221dcc3f70b810db61b684c486e3116c2b48644846708dc1d440a7843a1b72047c72d03aa1e1202bc1410a261ca2001cbe5093610845738c911062243431b892f022a173c2ff85fd0b3a0b7c212822905060d6428c813707ce14c426280a706e2023c21383d50caa1a4c1dc837d00ae000c11940a7893624342ff8ae70842324431b85fd1062045449782df0506173c212851907ce1314114859d06b204dc29885a5014e0df41dc869a8b4b126c48686370b9e17f4212835f0d5216921aac3f106a91c6e2c6853e8e2b13b42a48ce28e1b14d4386471387ee073421e84ce8e1b2fd42408cb28e17229c5b687eb0e4a15ac2b8870b0fd61c941e7470b88ce2d6c004448d86c2171218cc0e910c1007e061879b0fd60b6c0dd85f30a6e206c1ad82c70baa0af416786bb0a3e0a0c00f84da8597019429e42818bf2186c2a985510d75030e061828084db2be401140c381860c6441740c38e160cf43fe854d05961d1c304870b067a1ff4313845b17261d9407189891036106c20086250ad2305419b810b03960d041368437018612cc215426d891a06ac226826d02650c66165874717261d94071847716ee15cc18c470b85961d1c5c9876501c6107c22d847717ea20ba27bc35b09c20cf434e89f51766146c49b8187050624ec27b47098a9a0fdc1c7470588c2049426b88b68e072c5c4c446fd847623c2328c5750ada1bf223ac539067a14045fd85071582174c272802501ba1064328846508ea0e4237fc419083e101420380ed082a1bf60fb8454805300a401382ce8deb1fac39286d708d61b320f2c3d115120792366c0410e8e1fac39286cd105e2a2427e86d708b611dc3b281cd0dea035437c816907a11be65a887808deb13f402087470fd61c9416487d907a21e040f88b510de303ec07a86de8daf2a2456b861d13f2188449285f907760b1c07380088d9b2bcc22d89c118351516293811d0a891b0633285c68d7714dc58146b982420522359c1d101390efe28683bf0b81117e237845f0449002e21b800a87bf143c2e1829307bd1abe25281668d57086c5cc8444838f071c258800080170fdc24383690606002c00044b58a9a0ad44d5413b86460b64589813b096a10d2351c3050c460a8c0ed83228d07084c11e81bd10fd196615586ae816b09ec13980b5031a196233ec43709a119ee15885c68cf3071c0ed809c8447013410d80131122088c4d6466b8a9a170a334c57312a119861fb838c8cbf0ff40004659851a02722f7c54d0bdd01a6034824c8c7712bc31d86538cca17220c9c1bb0325169636b85a480ff184c0ae807e8c9f11f424180da891f1824247450b83ae22da22bc45709750a260ed81c70a150046144801082cf089c0b342ff8c120bfc10280168c831a8c1a645878b0e28c2054c50d066e107a004c009015107a600481e881cf0024073457980121b32011c0090045156600486c08a87002435d43d180120f4229dc00914c9001e0048006892300245ec44558012216a0d4c00903510f6e00489a487b300244e7422b801208aa0f5c00903d50896004822487af002467543d580122c2a1e9c00915750f3e0048b22876f002459643b3801215e21cdc00907350e56004864087270024335439180121ae21bfc0090ca50dde0048660811f002404743718012197a1a6c0090d650bde004864e859b00243d042858012240a127c3f1099d06d62b1823d12d20d920c9c23d0a8504a607482cc81b721a450a401f803e064a046c5d505ba14b2045c3f9070d021e39580410ed5018e10d889880130f64004400b838e0272004c3d507ae19f422a8009090e19ea004c06300161e341ca8087011a0e441c9808b00121fbc17b866880130e541c98391011a022c04380db00122a9a06dc0db00c5002612787bb10d2203c031800b0f1a010439c806b025206d421b84550436152c4488253050a05ec00484ef16fa14441a6837f09221342127c43708aa0da4311867a825310dc094824f0e7201043dd864d06d30fe40ed8000849f018c005878d0be6049417488c50d5506d621b81b500c6002c3c684550cb2203c2f5842b081e1a0a0dac06300160b443c6406380c6200c1ea83d3036a0f3c3f741b5836a1154405824f07ed06d622a81b50fde19ec22a880b06e214ec3328569076e17d430d41b580c61562061c341086e0e12031c0630fde030c3c6804d0026086c4d6850f127a203c02a83b30cf220fa031c1b5072a0e4c1c8808d0116021c3b983db03960d041b3823707b210dc49e880f06ee121c215840d081e0ccc03183688d6f) (ReplayFast.packedGroup 6 0xb1c0f187cc8583104c2ec400b818a1d9c3b686ef001611cc36b400b801603143b380df0eda03c4377864709321da415d813b058203143b3876d0dde1b5a160c41308c617641a685530c35077e320834a827717e42fd834c818b2c5c005c13b05e2002c3c0813b127d002e0ef800b060619e2005c00b0eee12643b480c50e56262422d8159084d03160ef82b50c460ff4062843d0581077e0058777027612643b4808716ee116c23b88ad0e92073438982eb10be077a005c13b090e002c043843916ee116c23b84d3039a1d22005c00b05831dc409d84990ed22ff442f876700c60b420efc7490ece03f43b3874913aa10cc16b413b858215ac3bd813b0e5615a424c876903be152434480a50d6e1b62176c2c315890b061be813b09321da44ee876d05da0ecc27c802b0ed61bbc1a682c10e560ebc4c782a6875f0df409d89dd0eda0bb41d984f900561dac39588a105d62fdc0ec832286fb0df430b89a686fb1bbc3b684990ed21e044ee82ed069a0ecc160813b0e560df43b3888d0e920ebc084864901fa32821d7c49905c21da2160c5d705820b0c437841c82770ebc4ee813a875f153c2fc855109ae0cdc1d7878117ee04bc04388ad083e1ddc22d84d8875f04bc0438631083a107c5fb84950802116c23b874903a61f9426a83f113bd04ee176812f010e01042b4876d0766228427c813b0bde0bac20f84770e92074c191413b96ca04ec3c0437d89321fb20efc85f0ecd04ee176876d069a04bc0438569056a0ecc09d81bd075d04ee24c8769025e021c15a86d109f2077c2a6877105d601242978b3514b626bc5fb87670eee07cc20085eb0275077e27084990ed204bc04382b50d0e1aa42e185cb0b3a0f8c28e851b045a077c19e852f14b60df4010820283bf12643b4877106ba0fdc0ef898889af15ac3bd856909ae1d9c0318a2089b3121c25d83fd0c45135e2b5877b0ad212643b48a2310c10bb62398a80811718241764067880610f404a806701162aa40a9449985ea126225dc3030cf2135225cc229126208f2118c51b0a3e0a0c118449989320c2c3c0449990d21daa230c1bb002608f43e8891309e22e0222bc87312250b2e0dd823d12262ebc165443384222b5204bc1b1012d0e1e24c85ff0c69013e02786d286eb160c522436d833212e2184c54b04a50ba61fd84d8857f15ac2b88008805b153433286a1013a00b445a42ad8a9a034a016c3fb00590a5e2ca8583002d09de252847d09a9022e04e8c4f03ae022c0a88359163903160eb8065018a054c36e8175099d064634a8390829b233c3cc41458d8a29e4092c3931679034e035843d0cc100ee2d7803b0d410176299893080630c2c11a401f80ba04940a2843b003e0124293401f80ba05140c880d301ee035409285f3003e10d424a843b00620c2c11a8cad029908d6434879a8323017409285f3003e10d40cc813f118a06441d4830b0975064602e8125027e00c411a8b15032206bc124c86906161d9211ac05d0472256200fc05d028a103c2f98125118a178c3318bcf12b208e458a823d087604fc018871d0e3e0c740d7874b10d20c2c00f4145828a066c0c8c31d0061051602e812502a201ac0328959047208f40a2809c827f01742f981250872256411c823d027e22dc04e8675028b06640248432827f01940eb815080630174092852705ea017409f85f3024a23140c8875301f61d3c13b843908da051411a803100be03540248249086a12544d38635098a1f241f1890f056e0312124c2f5087204fc06a82490e9d09de17a805d0be6049446281910ea608d409f80fb0e9e017c06a815116aa063411c823d013a01240eb897b049311b46034235827e00e401b805f05ea10ec11a87c3173e152c3ff85bf071d08d602f8461027e00e4294843b006e0494270805f16aa02fc0c682290472094c04e853101820e1c1ac851e8323017417a85f3024a25a42078229047a0644035846108761c1445b80bf023e18e4060835911ae152c1298509071d064617a805d027e03d43a78969047a08a42f9840f01aa04943dc804912f610d421c849508da1c7c46687c70c12179c26f851f06da226a09fc5f3024a231417a813f0ea625a4174823d08760124069413f824a017c0a485f3116e0c2c26b40d385d210e4092840f01a62edc0c8830b08ad03ae1fe80c480bb0c2c17a87bf10d2206a014c4390a81007e16d87eb00ba04fc40d835b16b609dc36f801f021210a415685d701d60b2200fc23503c22d6c1ad87eb0e4a04bc16d88c5003e0c7418d81f3033e0a5c124805106f200a432582ac84ef2d6c1ad87eb05b6007402f8949055a04240a480d50592175415e8276855b2afc58384290506136c2eb8b42827f04942f988c516d21b7c21c850b055901763b2805d103604942f988c50dbe1bc4660405d8eca0b6c1ad805d027e1fac06a86f105920b3c0f085d5057e07ec13bc6bb0a5a0a0c26d413f84ee2c74650405d86b61d943c087e90dbe1bc402f821500f200f409f8917066e1ab404e82b106ea0f8c02e414d829a09de18383090139053608e871d00ca0534185878109ae052406a80f515f61d944148b690d990536032811d018e098418587250fd6135c0a480d501ea1d940a682c909fa2d8415e8276853f047465f413f853e04fa393c855056e243a391c05f14851c7e29b871d85ea))) (q (q (ReplayFast.packedGroup 6 0x1ca43a8861d13f204ec4cf81df067e19b406a80f3018e029410882d4858304a43a7856900821ca43a886eb058215cc3af81e516c61d2a160c2c10e9a04a4124874e8583185c231847302521d3c02087290dd60b0452c874a858313f415d8a8910be0a14160412985fa04a43b1893f0845084610886e285fb0fcc3af82fd130e1d2a1f9c1290ec615cc17e874b04260b443a543df80d60f7a17ec1290ec61d4437581e502521d8c26e819b0d7e1ca417e80210cf10bf6094876309ba1afc39482fd07e51afe09481d9191a108e17d876482530c7c3af84230e96075417a87290d6e04a4221c1fd0c69108e304815797ea23cc0ab863484db01043e480c30f3603a413643b7899e1354255844284db217c513416984da2d040b48423076d11ee1f8847a8d6f0c5c15d85de891717a40ed8bee87eb0fd424546b380821d1234dc0410e6d0a6e14d82508077024c13485af00762e3234ac6f705ea1bea333c0190ccd1a1e01c8b108b2b1654341c48311a919ee23e8a148cef14cc32e4675880e037420d466b8f3a01043974667802e003c2d9449189c20f4a1c8c3910f85002e248800a816b02d400542618e46002a016c2610059198e38d800a8b0f161c00546618cf6002a289c5130015196632c800a8cbb1a0c0054015802a002a133c267001513ce279800a82af09840ab453f8a7e002a103c2070015192e1308676885f10bc00543a5874a002a320cc6b001518e6458800a8c6b23d400544bd897a002a044c089001506e60dc800a8c47257400544eb89d6002a0f8c1f10015187e565800a8c0b09845e3415f84c2057a145c26105150a86150800a820b041400545ff93b6002a147c261051d0ac6158800a8bf723bc00545f391c2002a2e7c8df0015173644f800a80eb01d4005407380e6002a041c2610105096e12d800a8b3709842cd407980f2002a12cc25900150206130808084bf098412f427584ea002a03ec07d001516662cc800a84e709cc005427b84f6002a2c0c5810015164e2c9800a8b23164400545978b2e002a10ac2150015087e10f800a85570aac00542138426002a03fc48100fd14862f585208a0b0b3445344238aee05a409d40c18182309c282402181d2108c23589b3004213fa1a5c45b0695171607384dd89ba002a12bc8410015054e12b800a82a3007c3ce40cd82a203340a945b583b216a652a800a8b1b05cc3a787130f71160e23e84a504690d3e1a788dc8aaf14e419e86ff08262b022a0c0cb0e61006e2a6801b03e601a2144c3f703620a2209ec13d0a8215fc241873b0c49154e2a98b0c8aab0fc436045538a8215462bf88348a9f086c631454188fa15022a1c35b02a90efe2c583be8a83120c630453b8362125a296c58d0015077e56b861d0c4227e44cf85f90776009c0ef452387ee14b2248c5491195119e23f818488bf113400042af8572171205ac2af0b2202d20f3c3f703cd1126582800a87af0064007801706610e46020874086ff21d4005424184820cd2161c0410e79085e10b800a853723ec0bd4185830a120c3634185953210c43ac40bf8f0e1bcc3c280bf08de128418e8183008208920c1c185030620c2112c31b05362d041eb837f08ce12445958390817f1e143c386f30f22128416180bf08be02fc22d82248793121c11ac3f709a1089621b83f7046a121c26840bf894218543c386f313de1884291879b0ad215cc2bb85fb112608941fb8437090e000405f85ca85871e1425087870de60b0c59883c885871bcc3c28787058611243cd87910092121c020872d087210b42da810908b62fe2224c5f7127e274418d89ef063a29d42bb844903d50b0e3c582e50f2a1e14161852685cb15cc29c861b0b9a0cf428042c3825e1e1c3c286bf0f36013427c86f306360c7434d85a904520b9416f818305861f5414c452d8c6e0002237cb3109420f26112846f079114a622d861e8a4718743cc420f841e002a0dac1b5047a148a1e9c35b15b61a7206cc0d908e60f4a293c0410e59142e157800a8a1315fc65144f1906605da26dc0d507b913662708bb110d213da26bc0310f05126619e8498864306dc1908aef05360dda0dbc1a5036e0dda24cc4e10a722bb4282445d88ba1062219c419080e101422a44138aea15b429c833d155e1bfa1aac5ed0bd61ea2175c40508ca1062136c5430c3605a42e881fb058d05ae0e086b282170fdc1aa40a180061cf2043c78300061e42037cbc10c55002e043876b00161d9c24c8769114228cc4dd8749169e1caa005c00b0826042c24c87690eda1bbc219874901c609b4209810b08661d2407182eb06d611b40d580e311360d0c1a4813902d602840378b9b0cb90bae27c82eb113510ce1ba84810912277c30285ce86eb18ac31386071495042e1ba877b086615a40858771067607cc42c8bfc8217021c3b583750ef610cc2b4810b036222841fb8289064510ce2f8862b0c4a11f430289de86eb0dd44794413893e1caa1d9c43d03b2054a1d7c8a10cd502c6058853a810f021c005c00b0efd0df62ab855486eb0dd41a6c47d17e90d2e517864316f6199c43040c5958e0b82043c0870c1212643b4834b018a28cc3a4434b8c1218940438b690e9218245f58a4a810f0c5c043849f0ecd0c26035830885e3010401540c58862189a031c4f900c60b52005c0c50ece12643b482bb0016) (ReplayFast.packedGroup 6 0x429b84910b7a143462d416180c22352060c06108fa2352030c0530aa2163c0308191142a12942d2406180c203042c7856900a615440b0816912fa28e20b4c603094a01044be8347027905862a88583027f006400780170cce0cc415640c18b1e1624029855118b6129423e85a480c3163c2a8860302ce129400c800f002e0cd4198806080a715443018053094a0dec54b80c10b1e16445498019001e005c3338335066210f451c810f00c10306029837b11a9014e0608052821f126462d40538aa2192404a8161032213540cd81d702d600a42a9860302ce05a43e1853309c21ed404f80e3061619ac0998139021e04fc3df859d086e14743dc82dd00a60f6a0b0c649012a1544020813d03ae135413b84310906005c00c86030c6a097c0b0419188fa120c50a41698aa2180c54b85950cf5051634d87b8827f180c290813f0fe605a40a2413f87ee098c1fb86030a42052c09f84bb046a1efc21e82c2827f0fdc3018521095e129461f858f027e171c21e82a3031f0b0c3df4169894a12bc301852102d230fc2c7855482d315fc46a857f095e12cc36041458c0614840b3863d06aa05a4218814b00520514519879082d3180c54b820d11a9052e23e8483187d0516301825702ce1484388857f11aa0c7c22d8815082625f209fc58f0906171c1278287031d04a6373873303ca1d12090c7850f6a1bec0f241158f0a05cc3e3411382c6119a05fc783017e1e62057c1bd015d00be1c2838d069e00ba06bc41308e9034e250831d1302067c11240d18d5e029a027c43b00d6153423c81cb0682013c25b838a8187073401440a781ae030c3cd8115105e044c05381cd03b200a43e4870b01a1029e08980a700d6153421e80d307ee1c2400084cf078a11344d58bc90cca12c40cb804b0296004434340a781861e6c08a882f0226029c15d87eb0e4a1ff409085c50f910486061879b0d9a048441440d181a220a2090c0c30f36029c42f80d50e162dc401486f908b61e3a08bc43b009f072c027411581861e6c38680291466029a089c115022620ba08ac0c30f361fac39285fc814f030c3cd87eb0e4a029c08a85fd105d0456053811381861e6c5b4811281cb158c1b28421003e06d2053c0d70f6604fc07280a701861e6c3868af30052116c50440e581ca20a2089c70d0051039607280a70f660c1c17a87c900821d1c09f8637022625cc3fe8067887a01ac5b380668227030c3cd80d501de00a460d86f881cb030c3cd8afb01861e6c05380ef18362fd2053c0a701af09b43a340a781861e6c41787b30fd61c94072843d00d6029c414870b005207341ea8b670de2079410340a781ca01ac21e80c30f361ecc417854b01ae23ac2ee8887014e00a466286de81cb0394061879b0f6604fc41787eb0ffa0b244f385d10baa0af430d83bd022620a4230871f06b60a0411884090321044e0618b610f350396061879b105e1fac39280d501ca20a43858b6d0052073437c845b0dad03963d982f50f92034441740d7827e108421e806b0a8a1a3a068c0c30dea1e6a067c1d30051025e2a686ec80af035c0728168809f06c403580970486196a014c04f0ec600a43a886eb037a04a43a780570e9621a42fe81e50eca0aac02a85c901830ff4324405782521d3c01481bd009e1d8c0d0876500ae183c0b3864907fa18ea02bc1290e9e0104394804f0ec600a40de87510dd616b423782ab04c2084c36140218042066c082404f809e1d3402b804f04921d3202bc2f50e9d013e014804f0082015c3a582bb01821d7c16381f3151a1112060c04f0082015c3a5802909f22dc417887650b2214aa027c74f03aa1d3c014804f12861d2a027c60905a60b4445982570226034406782fb0c0a1d94027811503961d6a014c1290e9e00a402087510dd607a402b874a814b0aac2f740298e9a04a43a780410e5202943a588690eca17b400f849f0842243c0258065005207cc10d82090ebe1a3429984e1093203dc08e87d10eaa052412280c0805304a43a780410e521d34052874b10d21d940148763179e182446987270bb50296094874f0e9a00a43b180410e521d443758a8909fa051408b86430149045e03581e1057a0b2416380d503e607d40fc829f0ebe1b8c2cb87fe814b04a43a780410e521d343758a89014a051400f8421009601ac338831d033606940db811704fa24e426089a112fe035419b81490242077e2d7809c828b1d34094874f00821ca400f87550a6e0294094874f10d21d943a685ed00521d8c30480410ea21bac2018caf17e60f4c4fa849d0baa13a446c82c8814b04a43a788690e9a0104394801f0842012c15680a480cf019c04e40a582521d3c02087290e9a007c20180290ec61d942f686090ea21bac3aa8caf0e3e2fcc1e989f5030e13a427388d90289018e0f182de805300a4031816e805304a43a780410e5200a43ad804b055a04a43a7886900c61d443aa8caf0d3a27d4310861b15ae061c23985f9024900a6094874f00821ca4052804903be1d3401488690ec9077e094874f00c6012402087290872077c2168109170a186a0efc495090e27443b240a582521d3c03180410e5210e443486210eca116c1e440638ea21bac16080630dae1d2a031c2c102521d3c0208729014a267c06a80630ebe1e3c0448754814b0b042b985770ebe0b14094874f0082)) (q (ReplayFast.packedGroup 6 0x16742a1805482c706b404e410782c6041a041c163010500a60bc80288383070401441d183a200a2118c485005108ae23f802880eb01d4014417582ea00a203cc079005103ee07d80288203040401441cf839e00a207ac0f5005103e607c802881fb03f4014407d80fa00a2113c489005105760ae802882b7056c01440a78c7a029a10ac4af014d081618680a683e30c3c05341ef860a029a0e4c303014d070e18880a683730c4c05341b78602029a0d6c5b1014d06962d580a680ab01540534189844e029a0bfc60d014d05de30580a682e317ac053416b8bda029a003c603014d0016002800682cf2abc219403b856e00ea0b2c43d0a450466202845c81e707bc3254097856e025a066c5490311004e10d83088023004c00840c58a921a0205bc1bd0df902ce155842e81370adc13440938a8e0592005c52d0015021610e87fe80ff014c3e3407b8a96153a03bc16b005101ce25280a6808b010400d813c807b0fc41e340338546070c44b402b835a2a242ad82c68037006c023803d010200ac01981fd008a2abc13587de808b010c54481ad00ee01ca021c043008a0b8c37b40338c6a011a015c0810036011c01e803316d20c5c03d8863005501ee5b48029035a2a2416382cf10c60af406a879f0dee01fc321807b0d7a02140d284c9076a132c22d83eb18160e9c3d64081861600f203dc2c70fb20a6418d40478036011c39087e700f606b44348a89014e01dc18587b080ef2bbc03b407b808e006c020874516d2020401440338036011c01980410e8a2da4014807b010321a40f88c7d014e144c18687890d5a01e40bb817e80f71f9c39081ad10d22a2403887b10b0a01de4318231063501c618580a6806700f4185801b008e00ca015c0290cd60a74289876f037219242c3802a806700cc5b4807700e21f3203bc609005201cc16780d500fe1b6a039c1f310f6110c3d64071808a182401e849502ce1614117886300e601c41968635151208aa039c03d0c5a0cac2028403080e12a411586c906960dd2038c2bb0b0a1764225885f007a18b430480df0c7208ac19083970c0100f643480a680670af430482c703ea18e200dc01b10ce00a2015c093056201cc10a827a8037011c3cc860900821cb4019801b005600f4356835314c6189201ec609040a0a3414a8af3090216240388a248057010401580a7061a010402387990e5a006c35683530066182401e8a2500f601dc020802b014e16ac038407b85de09742784077808e15fc3cc403d808e1e64244858f008200ac053804711aa1e6200dc0330082011c3cc860900ee006c049803c80ef01043048095007b0314102808103e2112431187008037011c3cc8609013a01d4059801b007a0bcc0ae8171153500f6023879900821cb43568033007a20cc380825f00fe270c14b82ff09da1e4422d897f066e124c21f80cc807b011c3cc825d01362bca00dc09d016e01dc020872d008e1e64304802b0f2a029c01e8a250af601fc0ae879101aa20cc179897303da006c3c5403d808200ac053809d017202dc023803d0f3101c6179856702b613d419a403d875a14245ff403380821cb4023879901f601fc01e807b006601c401a8a2504e20316015805b8c92029a01ec0470f32182401e80a705e21624312403d80821cb407d803d02fe0724324403d86161e0c023879908b6010439680fb122e01fc00e81630c92016c0db803d066e107c4bf84190bae101c06282e101e60fa408c41b7808e1e640f9821d0f2a03243c585090cca09a20bbc6ad00f2245c0bb809d056205741fa89e2808f11ac020861d166205bc4fc85d10bf2267c19383bb063a0c6c1c981a50ce206dc58f8243008e1b9c55689f5003d090e2fe84d6836f241416f827f036d08d60be82748463156c14c42258c1e029a108c2ab037a0982106c487014d081e0ed8207005226fc0304207856a2d3a0edc2fb014d06162fb83fd03b6274c26a863308b6167432285690309078e0bf802883a710dc2558000839b206400187b0836b0fec15741a1890200a2089c1130051065e02987fa83231acc3e3418587fa0ae42e340db895619f2029c34d00a503060ff865080a7030402980a70a6a036c2c78053014e193c315410f85e21f0a060c0c1030a0d140c8858f149200640078017066214e436782ad021d06460c28345056a0304298814b0b96123c1f88c5b0a7228e20c2c2b5018214c429b8533015a052c2e587f707e205a451c40c18a6a03020b4c57f07461c520a5c2b50bdd040e271856d0a050306060814b0c5617c4218800f002e0ad419182d303b2040a0a5c0c10be2289415a80c1029604f415a85ef14721854315831f08b6061462d816181c625ba0a5c2f5169e297c51980288183163c00780610182043e0de82b506460a2433c81db00da1bf2060c58f001e005c0308a490b2215a44a281f303fa289415a82d90646074c081406183b22fba029c6a300c21a0c03088d500c214ac2a880c100a6285433380170032003c1978331021e12bc259806102962e2c51c8487187e100c24a8bf2829716c414385c6821f15440608603142a059c0b0814b0bda297c087813f1471043e30a81851466289412b8019001e005c19a87f1021d052e0b0860302ce15440608061001e006400b8331066a0cbc1998a150cce014c31e842b0b62052c29186371472) (ReplayFast.packedGroup 6 0x2060c0ff0f8e0ad406040ff90d2061c07b870f01fa03fc06a80c10cca0a9410a81c502ca1fec08d882705f21b9208dc7e70e42035c19e845b083a134c20184391031030607b870f01fa03543f38721023605f43fd882701ae0cf429c8465114a107420380c117f9061e43380fc82e703f416c415786ba05520a7c09104820d92093c1271371051e17a87b110c2035403583b30006206421d814f02120b8c11482a6825701d42f441278576049617a87b081bb082448c40bd86e2003a046c00f0ad2116c322800f00a60176434848b0f8d005e02080ca801f014c013800f035a02342268165002e222c3594017801e06b4013808d089a0594115805300ba0fdc08a801703a6116c05e88190f321d142018c0c817b116c0b987910fc21cb2046c00f00ba16ec2ae85b7004e0fdc1e58053153226ac512843d0cce05ca007c3cb001e09042f1817f02ee0232007c02708b6003c22880d1017a1c0c013800f0456114406880bd0ad2116c0298a090c421e6205ec053103202f43df8173028e1e4205ec04b055a0b0a007c02707ee003c05e85c901ba0ae40f740dd8ac2055c013856908b6012c15680530c42064205ec54d004d005e0e48678801f014c05e80270796166c2a68019002e003c19783d707ee17241c2850b087a04da05ec02707ee0f2c2be8547107e0f5c00c80170b920cbc1c28389087a02f40f78136811b005c1eb820d02e210ac21a8439032a04dc0db812a804f049c2be83cb004e014c4458a98804f08ec2b4845b00a6111c22684510456034405d82410c421c843f387fb0f6220644c4840312fe0d6c01380dd17e60ce414289f50d76061c046837d024908ee093805300ba222c558823b0f31049e1e5856908b6014c125824f024e157402e8c5b0f2a221c11541278796093c09387f700a6116c2b4824b0fbe1c642b4845b048220544c4840312fe009c19c81570d3a0d6c24a8429081602ec3d6808d05be08b4323813b0c31093e1e5824f0a6218bc02a80b702ad093e029845b0ad2092c12987cb0e0e09642c0824f03ca1e2a127c0530796094c144824f04821fcc22d89890ad2092c26d895e84b3014c12983cb0512093c12087f308b6262406a8569049628e411580d104b225441ee878a849f094c38387cb00a6116c2b4824b0796157402e805514721e2c4a8844704560804127428982fe05dc51c425380a6116c2b4824b067a15a4294424b8ff6209c29c833d15b109061068171014d08ee22d89c1045505f62a48240828f077c02ec05300ba122c445819080bb0f2c2ae805300ba166c2dd855d0b6e014c11d824080bb017417a817d0a5a01740a380530ad20bc40d680551106209c30f844d02ca25f43fd417d8ad2116c02986210f8d051e029856908b6051c3e3864500e1051e31086b280bb14b42dd855d0b6e0f2c2b4845b00a6051c11d824b04520a4c143813708a60e4402e86b305e201543c7817d0d3501762ce87c70c8a017402a41478b7615742db83cb00a6051c149824b8476092a0a3c6370b7215742db83cb00a608ec2e782d501fa051c22f8a3a8483094c08d88d300be0902143c6790b51090617c89ac8477086c2cd8212844f033c19141ef83de072404e41df8a9a0fdc447418d887a01ac1ea86870e11055e0de8189014e12cc0cc8652816b02dc0688189016904de3338a14824f05fc0bb8c5a817705ac05340b7831217840bf8177016b0f5c048409583b600be05a86070c4a00bc04a82b5064606340d880c90b920e0405b80ba81930aa41b089a3013902ee1fd85bf11920272017c02f012a0e6411d80bb0076027205dc2b5119100be05a86070c4e11342278625074202541cc81b100a604dc15485b9005e0e74153844109f62ce4006812706ae077a05ac0c9016a025429a80bb002d032604a85350176006205ac095016a14d400780bb87de163c05c40b5812a0ccc1d5824106620cbc1cf80b5039614ec15485170b5e045c04e8b39175902d60298c3f0006145c52f40ad8ad223ca04ac0ad012a014c3038b69044d025605a8053012a02b424780c90f2a25c405d856917f90326056860702ad02d604a80ad091e181c11380d500a611b455782d30de61e5415a80c901ae07cc05a8322817706843154095815a181c04a81570f15025624780ad0fee0ad40de805307420c8c0c6828708da02ec04a829507fe223a05dc3170d16027439b80bb0f6e265a143c607044f068431340ad868a123c056822718b628e419e8539050e15a45b984db0a0d0a1e5b580c909b625ba113c58f131602e60de8964815b123c14380ad1472163c11340ad891e0a1c24780b9015a316c113cb6b1382089a05cc0530512006400b800f0d3e06f415a83a703e607f42c885f304f602e41ff428980a6163c4ba8227844e18aa143c6f30f0e28943c587950a120a061d8862b08b60f3411380c90aae07cc285827a84ff06c4376427d80aa06fa13bc43b009509d62e584d503820ac2138c1b10771096623b8a08802b096400a815d05e509b60ad875284c7089c13140f1859e0b1c07882bd08a909ae59f873080fb01f413d417d844a0bcc146817d03e20274158806884d3040407c875284c7068450a425f842a027212ec495041a1a743df40fb81f603d43a9424f96ea2db41e78b5b03f21412124c1c1013909160e8822b09a9090e3328b4882f3)))) (q (q (ReplayFast.packedGroup 6 0x1f1a027c04f0f7100c601880be802b18d400a4025867a046456c8469004902961a48201118102261a18ad8802b005402080a50e8a005400080f7008e084c0b980890cfe1fea052c015000203dc023816f0ad215ac2b8821305561e9c104846b155e06bc4c684cd166202c200ac00101ee1f1c052800104f2228401080150f0902960528730809f013c3df40a58f8e11ac051808901d9028e3c287c70f6a1bec2fe409f80aa0db4053409181f204fa033c0550a75018e31286270342292a02dc0070c4e12fc312403d94661ec2000c1db000100ee0d681de801f2dc407b400180a60002004c22d08a9000601e804101ee0004004813d05ca1a6c007820d086e010409e857307ee220c268400f807a002407b8001008204f4172869b0ae60b0c00781c307ee016c02586210076116c23b80630139016e0b5823d00aa2ebc121400f808204f417285730dce1ccc39780d3028612841e88b7515ae0c741cd86a907b2060c34b8b0f03d606a41af80a30cd209940fb82548013000400780f7007a002402d816b0122070c04f80670ff5027e1b58365093208f43e885a30a2d024640c803103fa02443fd806b055a0264025853c81230dac52d817906ca06fa02dc05b018202443fd843d00d60f540c5863707ee06b4121409190320dac29c833d06ca12640c48179037a024426f894e80b71ec45b880be801300f407b800905ca070c31b871d031a073a004c00901920b9402087f30e0e1f2c06980fd09420f4416c83d90d5207cc587866906bd00262b980bf03fa204419d805500120fdc10140098e0e1f2c0f24001807a010407b8001041a029409e800900b6084c0dc81c30d42027434d83fd0f1e116c23b807709a90026020813d0dce1ccc3978225038a090404f859d00aa14cc270851d045e002418e819f0351029607b803d0002003e21c820d038a075c32f40018082000409e86e70586003c0b582ab00b6084c33b865d09ee1a6c34c854d07ee2ebc2e4859d0971016e02086e70e661cb436b846308e62a2427e8b7501e207e422a400f808204f400484770f1e188434d856901490026020813d0e661b9c397814300121cb410982ab00b6074403a82e904f61a6c2b481e88013074c43140018012007c000800e80cf18dc033801e8003000423b878f137a029438e400194b200c4647800106ca0344299883b04f9034600f80d90ad2081c27b871c8013002440c800f81a20aac21e83f7001e17ba068c7fb0a720342000c0c3087a0002068c17909b214fc068861e801303ac23b8009042621644cf400981d611dc3c780090a66061c443878a80130aac3c780090c421e2c2b485ee81d7016c15580c300ea0194075400980862a245ba8ad701b215a42b880a5040e04ec27b87a30f96002209dc7a90fae0026004886281b32a244d48b250c42186c1e18473027501c606181f1040a0ac404e807507f2282a01ec0710079018e0e08215084d00f602980f700c600f439887c70ae60f9407b8063007a1cc43ce80d90f7206043df854d07ee05641138427038207440b18242844f08ac118808d142a06942e04181841a10dc0e281d10a31036637d807f067a14e42b9818106762ff456c850103fe036210cc3f700aa080e04c824283b32dc43c240c987ee0ab402580990192090a0e2c225038a09020dfc23d037d00f603f80630f6a1bec07b861503b211dc06b87b9087a01ac2a683f701321c241218665007a06942cd85ee83b3080c3dc81d90b1a1e12101c0f70ae60cec0f981fd02e61e12031c06300fd03b63c787b8817b08f413e406384321e14101847701ee018c3dc83f7014a022405e85810b261cc450a80e300e6262426884370f7d018e23b833d00c61cc4071841e80c714e423b833d12fe1ed437d815103d2106420f82eb0cea15ac2eb80ed082a018c1664219910e080a103c0550a7d080e07b88a1040608643dc854d07ee02942e480bd040d086610987b50df607a42b4820984f601d402d4203914218543c2811504061cc429787b90a9a0fdc05285c9040f16042c981ad142a01cc122824909a9080e3da86fb0b1a14e419e89b503022d6415f81e9867a0604012847314550056169801504d1076606180fd07a9074e0fc820116ea1562007c00f0c3e01cc268418780aa26f4138417782ee069412040998132061a0e7c43d07cd04f609e8744827f04042d9400187ee0004267821500e608c4046813f034a1982012c33d0a722ff42838501158200942728579072a1a141014015844a0052068c17f01a1071614a81f10139065613f81ee823715a40a5410f842a135207bc0f70f2a046c4138887021d061e10a816482fb0ad40de81c4821f03dc3ca811b104e043c3ef871903c9043e0be80f70036043a0bec11b104e043c3e180f70f2a05f459f874082fb046c1038826821f05f418b810f01ee1e543ef871900e207a43d6417d8f86033c2d487c28237046c3e180f70036014a03ec59900f9046e0e781d50e8203dc4dd879481ef06544138053030e05f43e187df0e320b4c16880d5023603dc3a0846d1312008c0e7c2f50f59072615a8226838b01542e483fd03dd06560be87c3032a07142f489bf039e2fba0e2c17d03b61f0a0dbc2a1039e19320cac17d09161f0a0c3c2d305a203e408d40d388de034a0bec31707220b44451811b8432082437040ff83b2) (q (ReplayFast.packedGroup 6 0x209cc4bd0001046e671800082332e4400041178d120002086c96b0001040e4d6800081fb149400040f795620002078c87b000103b65d1800081d71fc400040df95ee000206ec20f000103664c3800081af17ec00040d38afa0002068c511000103261058000817b087400040ad86a20002055c58b0001029e2868000814b143c000408f8a2a0002044c4ef000101f6276800080f30dfc00040758a5a0002037c549000101b62c4800080b3086c00040518a96000201fc6ab000100a62758000801f13e4000c00f0001001e0c285e8800b087c08082d680030004003805905e200fc3c28029000a03dc45081050336030c03b854101d214bc3dc854d1366014418387850cd61edc430402581f6009202cc00504ad00fe01481c8805f0a1c14a81de8053001412b8029007e00bc23b800100b2046c322405988ee03dc443872d02c21e2a017c02f0052014c01f804f824e04f201fc029000a16d2017c0530f3100a600082f100fe2b3c000402583c600a403c826c801f003c5b28000802b16745dc400f80020bc4007800501ee228402c836b007e013c00a87210e8a1e640128bbd05a6084c2b485e5020209ec13981ed00ea01b42e64015800203dc19e8539000a16441ba802f08b6095c2708bb1083e2abc396828101c62a2c00a4059800a00fc027805904ae1e6202cc001000a03dc2c88375005e116c12b84e10a661bcc396878b075e19642ce83e302aa147458084cd06ba06cc0d186a905ea0bdc1178782809f001445080010f8e1e142a08591042609ec04d807d152a0b5c0ba8628807f0754261400f800203dc1788005001e00fc4ba804f011e001400080f70f8e15042c880e900dd013e07b8975067a1a54012856900b21f1c0a88b6b12fd00fe007800500020bc4450803f009e022404d808f836e177a027c005114200043e387b90a821644074809b075e013c167403f800200fc17a87b10f4600bc035854d016100fe00080f7000a1f1c3dc879d02a21644035854d09360ebc01f82510b3a14cc11486930c61003e002800105e2228407b82db0086003c4ba83a703e600942b4808e804b03dc29c800513520092047c08f025609ea047c0f705b6010c1d381f312ea00143e3862b04e6096c131400f801e0aec4dc8089800a18d43a2404f8c56098c0f9856504e5003e000800305e20014007804f012a084440c81170ff5003e0008003000a0bc445081d501ee14cc270800105e200143e387b90f7e1644035854d08760ebc2ce81550a3a0d641148a4f0499001607b8089000a001e00082f1091601fa002c00f0136003c00089bf011e001407b80070e8a182404a86b50c49001e047800f000a03dc5e782b51166228c191869f064a0eac1d4839f0d16001c51c8291054d023e007808f0137038c0d5866e801f003c0538001014a026c01780050dd2179204dc09b014f0b4c002409b813619cc002409b800a03dc4eb809a814b001400082f10e2d023e00082f1000a08fc2a04005800203dc047800500a6053204bc819122a1ec2002c00f011e0004178807f000a0bd4029803c811f000407b88cf01ee025c00082f10f0a1e6404a808f013702b44a8408f81ee025c002808f0e5a07fc0d5846d01c613fa047c097000204bc178808e812f2da4002c0f7000a02262b9893f00010016002800105e21e143cc80f700a6025429980890de6025c0fb81ff014a026c17a8782814b07fc0fb833d12fa15a42b68b6b02cd022623485750111026e000879900a60e1c000879900a6000c07b82f10f0a025427087870de6026c176864308aa1a9c2cf8156813717d400a4097856a000407b80950a66014c4a88a5b020615a42ba878b16d615342e585c307c616742628ab902a90016002800f8002233c07b400984c62fd2002c0f7000a000417881fd0012003c02cc2f50bbd002600089530a81001600082f101ee002402987c705ea0012004c009000203dc0fe8059005e1c8400080f7074e051c3fd405980020bc40de800f0f3a08f40dd84568013002417a86b7110a03da004c00105e21f1c00080530f6a1bec07b81fd12a215a42ba856d118e296c19b87b90a9a01ac05e83e3001205445b58b00801303dc0008533014a138415d886101be105420b85d9098a0e1c0048cc8805b015415a8194802b28a431281a10a1100165b885de8003076c06480050f721ed437d802d002a000407b800788da035a002c0f7019200b400a8001000a034402a8189000e025a002c0c9000203dc016801501a2032407b8015005a0dac0538731000216843c2846d01c6001450881c302d6001c2a680c90372199434c809d01ba33a404d855f1885001639880e308da14cc0d587b50df61e743f0889b06860d2409c810d0cea106c53585d700b2190c1c981f7045a001202cc6570d92016425480ab098d034606887c6814f034c064823e812f025c0538199040a0272069c0c9005a1e1400080d3192e0542069c0f7002a03240ec40d18ae62e9a064c00110ce00b205ec38f04ee0e22058c921053500b601680b1000e189c60a8625034215fc09b402d819208fc07b801501921e140fe8b710f3a0544210802d0f720d9452d80bc805b01ac068804b002a06e40e1802c81a306e429e40c98282006c00040b1802a000407b80b10192077435940c9800202c40a080468163005400080f703ba) (ReplayFast.packedGroup 6 0xfdc2f78275042a0ac2002c0010e6201bc09c8005066e24d43c240098002005c004807f159e0004010806f000a031402c8009007604dc0558029822e00a416b403b84560164309815d05ae0bcc06a80f301a2116443b4005800a01e2004c00116ca064400b85410042031404d8001001100860008541002e00b43da86fb004201fc44381e5000201d403f816105560414139815300ed00860748021048e00ba010c021006f00043da86fb00ae1e12010c2ab004100be00080410f8d000606c8000802b005458740018002076a003c1a7154100060008061000e00bc17a800100a6221c01b402f8002001c15a806f00a600ec3a282f5005d00ee2fb893f0ad227aa003c00100a6001a01bc745136e1ec2000c00103b500ce08d83c5014d00060b3800105ea33545b287b100de03f2000c2f519aa0e0c021800103ca2da43a2802f8d6e26e2000c0010a1600460b0806f013d003e01b81068003059c008800f00021d1401f81df052a19e2008c003005e012c000843d0022079c1fb8051078203fc2268a3a805f000421e81e707ee00ca007c00f000600f40258001029602340174033838e0234019402f80020fdc01780110076052c07686790156020c26a82e904bd00f60008437041a0da40f74033854617ba007c0870003003c000804d006620640088c970f3100ce007804d00660bd43cc803d00210136026800e806710ec035803300250136028806b16ca000c17a82b5040a0a6a007c0d9001e01343a288190f3200440708124809b0044007804d0e5a1cf407786b0809b11c459780e313121e42011c569011d003e06c82f5002210845b487870de61cb4007878280230044011843d03ce0fdc11584b48047036400880230e8a033c01fc3f70296023407b84d50956125417a80968047004401182f5005e1adc0454023802200bc0a580d30156008c512401180220bd4001805100d60ad4058401181b20042012c2d7012a03e4080816c800b009404480050669004617a8011007e07cc02687450f320c643d8404d817a0324011805108d62abc026870102b6015451286050bc217d445c814280ab18441f685e905e60a3c0da403f807e09bc3a2403f88d62abc01f804d8086079201fc02301260144512807d0129008e0af8023019202f41d4402382ba184c1d680510bd20acc034828b05e5004617a812b0006014428581610bfe19040bd80690bd1000e02680030596004400181bb047a039416981410259004600182cb0021005611089f4802300540088023005a064400d826a802b005c01187c7000600540a8402385ea000e0018053004500a60488268804b03e41d2402380060044001805d007e0092008c02300aa06f403883f70262004405a40258052019c0128003110e06f40be80710432064204fc07501b9019e04f80a1017e019a050c00302f9027e6158025800606f4012802900e301c4011805502ae02da027c79d0f6a1bec02740718312008c02a814e80cf01540aa402d8a4e1e12014c02d005202fc434879d0f6a1bec3e3804f8576039a016c00300c2000c016804f127e15a421280b8805b000c003c0070f3100960018025005a086403880670cd501c63c280bf008201c4396402d804a00b2045c9b90e661b9c07340258006022c04f88690f8e04540ba80c3024213cc012409f837a1e1405f80410196058403a806b07ee0ab4155848d0499022e001848a810f2e640a5406785ce021a001c0670116000a043c1890046015405740678006021c0de805900ce06f4011805901a205344518237179e0cba033c023012a0642001c003014205bc304818900462fd4033809e8143021c00d879d0f0a0aec37d87b500461f1c07381bd02c2025606880a5066e15a423589f70c7d021e0ed8003810e000c045c02301d5000e04a80870036000c3ce404d837a037a001c0030f7e072c02680c9017a1d4c207808a812b0254043c087014221a43e340a1824e011c3e387b50df61e142fb81e502e618fa043c08701420734093c46b03021912050c0a1027e072c011812701ed04fe05085691155049e20686130bcd02860bc8087810e02845cc80f682470cdc04740a181422d943d88799037a03f62f487cd045221ca050cb650e8a1ec43cc80e9027e2182043c087014215a409381230396057c15a80fc824f01d4050412391560732050c08701422d940e640a1881a02841d08023037a046a07ec1bd028e08cc07e40a1804610ec0d88497068205041b182930246313c5bf809c810f021c2b480a1127e049c3a240a191561e62043c159030602840438c910086015c0e641838c26072c0118aa281bb037418a827a827f07cc09f41818ad205e602c813e8143028439740579662015a0bac54100821e743e38a51127e15a409f41738ad20562072c1bb01c900061ef800082df123c000416d85f200020b4c1690001024e049800082d7281c0004167863e00020b1c47b0001058610b80008017002c000415984ce000203dc07b000103960728000819b0334000401380260002045c08b0001055e1df800082ab198c000415183260002008c011000103160628000815302a4000414d844600020a3c3730001050e5348000809b05b40004023809a0002007c00f004505061b38000827f1114000413b907e0002042c085000103ce0798000816702cc00041318262))) (q (q (ReplayFast.packedGroup 5 0x2fd4013879d00020014036805300de007c066802508421d4c019843f00be051c2ee8690804f00045fa802502d228cc1314025800201b4042816d0ea603240864017802e007401280010006001400d88690062007c06680230e3a0d6c0e189f50c6e04240a4805f00521e22012c01d004a0004002806f019a1d4c02f8147054a199431b86b8804b000400287c7003a01bc0668b650ea6051c0dc8664803b000400b80bf004e006c001886900de00740f080c90046010c01687e70f62065c15d85371466218c01781fb103200ac544840306b621145f986cb139a129c32a8447001203dc0914023800a02640128665011a17ba00ec00300de21a40118043005a065c3f387b10f1214dc51982bb003a02f443181f500562a2436589cd0caa00bc40c835b0012005419b84470276023a017c005018610e410681770226134a016c003008621a40f28329064e0e5c3e585370d4a128400484110b4d00a634f832503c9008e002843d00d6008c32d40278002005c05f87c70002013c00b4025800a000c1fb843d055a1344106804a8047001402f843d015a1c2200bc017000a01bc1558139019a098419740178002005c304805300361e145fa845b1382018a00bc07500de0aac09c8011002e008608580b2802f0014001816100be00d411a824c8023000400d80a28013001c1bc8c7303f623e2003c12f000b00040038005032201640784005800e0164002847713f21884037833700450016003805900120014037801105ae04640448090802301440038059018a0082004c00708d62c5c4cf4007800200140208045008e00b409e8887000200140228047008200b4094800705560042003c00900ea0fdc00b80510b8208ac11881a518c1001600080030e621bec3da8009000a009403f802701c611dc0148145009214dc4c4818f07c205c41068007083e277420d85770ade10042e98393086a042409a813306de067428d851f05060dda014c0010e62038c00486d50bde07c433240278002000c00480250e6201bc01780c500b200840a2825d005202ac09b817f004e02ec120879d166a063a013c009004e06b42dc8077076d00a60008059005100860008021012608ac09b402f80020024398878501d2217c4f24021800200241fb80210b96058c2e480d3026e06b403980db00ee109a012c00100121cc4002802504f21f1c03680e300de00bc02c808f066e226a017c00100121cc4002802516d21e12012c00100de00bc02d8059004a1f1a017c0010f0a00dc01780e917ea01b422d826300fa02a2010c2a50cca01dc0874005800200143988139066e038c44d841f08ee01fa00bc07500a2) (ReplayFast.packedGroup 3 0x190c32a86c90012005419b844701ee023a005c0070036003c006800a8023001421c8171023d002e0108138800f000c00080050f8e1e1400780c7001a01bc0088017023a007c210804b055a1ee40058007038618dc0dc8665013a058c03283fd1416052404180f4800f0004001800706b60b6c3e387b5184a128c4fa8b1b07a1005e0008785009e00141558105110e030a005c0050556002c06b810500ca22da008c0010145003e0b3800f01020072007c001000a009400887c7022a005c03780cd01f61d4c23b800f00722c840a389ef011e08e433285bf0c6e043a012c0010f0a1e7460b80178002005c029801b0f0a)) (q (ReplayFast.packedGroup 2 0x5ac08882d302da0354075810301a20014003807b065e23341528665003212b4004400b84ae0002002c0c1000900260b28004800f004c002400391460012000c167000e020400080070036003c00580bf000621a4063806f00460124016804300221f9c3d8819710320aec29b835b058e07cc0fa81fb139a) (ReplayFast.packedGroup 0 0x160004001805900de))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4118,(R u1 Z5 1),(R u1 Z5 1)⟩,Z884,Z2064,(R Z3129 u29 29)⟩,⟨(R Z296 u69 69),(R u7 Z1139 7),Z2365,Z3472⟩,⟨Z483,(R u95 Z1586 95),(R (R Z2562 u58 58) u178 178),Z3912⟩,⟨Z705,Z1851,(R u120 Z2783 120),Z4016⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4151,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,Z2170,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z335 7),Z1210,Z2394,Z3632⟩,⟨Z525,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z3935⟩,⟨Z764,(R u101 Z1891 101),Z2821,Z4037⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z969,(R (R Z2272 u106 106) u124 124),Z3318⟩,⟨(R u71 Z369 71),(R u57 Z1250 57),Z2439,Z3742⟩,⟨Z579,Z1728,(R u120 Z2679 120),Z3954⟩,⟨Z788,(R u101 Z1933 101),(R (R u120 Z2906 120) u128 128),Z4072⟩⟩,⟨⟨Z182,Z1076,Z2333,Z3384⟩,⟨Z452,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u57 Z2490 57),Z3866⟩,⟨(R Z647 u69 69),Z1791,(R u101 Z2734 101),Z3975⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z892 84),(R u57 Z2076 57),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z314 7),(R u71 Z1165 71),Z2375,Z3493⟩,⟨Z493,(R u95 (R u93 Z1591 93) 95),Z2577,Z3916⟩,⟨(R u71 Z733 71),Z1867,(R u120 Z2790 120),Z4021⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u7 Z340 7),(R u84 Z1220 84),Z2408,Z3645⟩,⟨Z535,(R u37 (R u1 Z1672 1) 37),Z2643,Z3939⟩,⟨Z770,(R u101 Z1898 101),(R u120 Z2833 120),Z4042⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u84 Z1017 84) u92 92),(R u37 Z2278 37),Z3322⟩,⟨(R u1 Z389 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨(R Z593 u92 92),(R u42 Z1732 42),(R u120 (R u84 Z2686 84) 120),Z3961⟩,⟨Z795,(R u101 Z1938 101),(R (R u120 Z2910 120) u128 128),Z4078⟩⟩,⟨⟨(R u84 Z186 84),Z1106,(R u42 Z2340 42),Z3390⟩,⟨(R u42 Z456 42),(R u95 Z1385 95),(R u57 Z2503 57),Z3896⟩,⟨(R (R Z676 u30 30) u142 142),Z1817,Z2753,Z4000⟩,⟨(R u65 Z840 65),Z2029,(R u121 Z3036 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,(R u42 Z2122 42),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z319 71),(R u95 (R u71 Z1172 71) 95),(R Z2380 u106 106),Z3501⟩,⟨Z505,(R u95 Z1597 95),(R Z2591 u122 122),Z3923⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 Z1873 37),(R u120 Z2794 120),Z4026⟩⟩,⟨⟨(R u65 Z66 65),(R Z938 u20 20),Z2220,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z344 7),(R u120 Z1224 120),Z2414,Z3663⟩,⟨Z547,(R u101 (R u65 Z1698 65) 101),Z2647,Z3945⟩,⟨Z775,Z1905,(R u120 Z2841 120),Z4048⟩⟩,⟨⟨Z141,(R (R u84 Z1021 84) u92 92),(R u101 Z2310 101),Z3327⟩,⟨(R u65 Z422 65),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2463,Z3757⟩,⟨(R Z597 u92 92),Z1754,(R u37 Z2703 37),Z3966⟩,⟨Z799,Z1958,(R u57 Z2925 57),Z4082⟩⟩,⟨⟨Z284,(R Z1123 u94 94),Z2345,Z3424⟩,⟨(R u42 Z460 42),(R u95 (R u93 Z1488 93) 95),(R u121 Z2525 121),Z3902⟩,⟨Z687,Z1830,Z2770,Z4005⟩,⟨(R Z859 u89 89),(R u120 Z2051 120),(R u121 Z3040 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4145,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z904 84),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z330 71),Z1184,Z2385,Z3545⟩,⟨Z515,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2613,Z3927⟩,⟨(R u95 (R u71 Z751 71) 95),(R u37 Z1885 37),Z2799,Z4032⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z948 84),Z2256,(R u95 Z3253 95)⟩,⟨(R u71 Z364 71),(R u120 Z1228 120),Z2430,Z3670⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u42 Z1723 42),(R u60 Z2661 60),Z3949⟩,⟨Z779,(R u37 Z1910 37),(R u120 Z2888 120),Z4067⟩⟩,⟨⟨(R Z164 u20 20),(R u93 Z1054 93),Z2325,Z3353⟩,⟨(R u42 Z444 42),(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2485 u128 128),Z3823⟩,⟨(R u93 Z628 93),Z1765,(R u37 Z2716 37),Z3970⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4088⟩⟩,⟨⟨Z290,(R Z1127 u94 94),Z2349,Z3445⟩,⟨Z472,(R u95 (R u93 Z1582 93) 95),Z2541,Z3906⟩,⟨(R Z701 u94 94),(R (R Z1842 u44 44) u164 164),(R Z2776 u56 56),Z4010⟩,⟨Z873,Z2055,(R u57 Z3110 57),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4120,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z885 u20 20),(R u57 (R u42 Z2067 42) 57),(R u121 Z3132 121)⟩,⟨(R Z298 u69 69),(R u7 Z1148 7),Z2369,Z3475⟩,⟨(R Z488 u106 106),(R u95 Z1588 95),(R (R Z2563 u58 58) u178 178),Z3913⟩,⟨(R u7 Z710 7),Z1858,Z2784,Z4017⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,Z2188,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u7 Z336 7),(R u84 Z1213 84),Z2401,Z3635⟩,⟨Z526,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2639,Z3936⟩,⟨Z765,(R u101 Z1892 101),Z2824,Z4038⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z997 84),(R (R Z2273 u106 106) u124 124),Z3319⟩,⟨(R u71 Z370 71),(R u57 Z1251 57),Z2450,Z3745⟩,⟨Z581,(R u42 Z1729 42),(R u120 (R u84 Z2680 84) 120),Z3955⟩,⟨Z790,(R u101 Z1934 101),(R (R u120 Z2907 120) u128 128),Z4073⟩⟩,⟨⟨(R u84 Z183 84),Z1089,(R u42 Z2335 42),Z3385⟩,⟨(R u42 Z453 42),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2493 57),Z3867⟩,⟨Z652,Z1799,(R u101 Z2736 101),Z3978⟩,⟨(R u1 Z814 1),Z2011,(R u121 Z2940 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z894 84),(R u57 Z2080 57),(R u121 Z3142 121)⟩,⟨(R u7 Z315 7),(R u71 Z1167 71),(R Z2376 u106 106),Z3495⟩,⟨Z496,(R u95 (R u93 Z1592 93) 95),Z2586,Z3917⟩,⟨(R u71 Z736 71),Z1868,(R u120 Z2791 120),Z4022⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,(R u65 Z63 65),(R u65 Z63 65)⟩,Z928,Z2217,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u7 Z341 7),(R u120 (R u84 Z1221 84) 120),Z2409,Z3647⟩,⟨Z540,(R u37 (R u1 Z1677 1) 37),Z2644,Z3941⟩,⟨Z771,(R u101 Z1899 101),(R u120 Z2834 120),Z4043⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u84 Z1018 84) u92 92),(R u37 Z2290 37),Z3323⟩,⟨(R u1 Z401 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨Z594,Z1735,(R u84 Z2689 84),Z3962⟩,⟨Z796,(R u101 Z1939 101),(R (R u120 Z2911 120) u128 128),Z4079⟩⟩,⟨⟨(R u84 Z187 84),Z1108,(R u42 Z2341 42),Z3413⟩,⟨Z457,Z1387,(R u121 Z2516 121),Z3897⟩,⟨(R (R Z678 u30 30) u142 142),Z1818,Z2758,Z4002⟩,⟨(R u65 Z843 65),(R Z2034 u56 56),(R u121 Z3037 121),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z901 84),(R u42 Z2124 42),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z320 71),(R u71 Z1174 71),(R Z2381 u106 106),Z3505⟩,⟨Z509,(R u95 Z1598 95),(R Z2592 u122 122),Z3924⟩,⟨(R u71 Z746 71),(R u37 Z1879 37),(R u120 Z2795 120),Z4027⟩⟩,⟨⟨(R u65 Z67 65),(R Z940 u20 20),Z2221,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R u84 Z1225 84),Z2415,Z3665⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60),Z3946⟩,⟨Z776,(R u37 Z1906 37),Z2843,Z4049⟩⟩,⟨⟨Z156,(R (R u84 Z1022 84) u92 92),(R u101 Z2311 101),Z3328⟩,⟨(R Z436 u89 89),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2468,Z3816⟩,⟨(R Z598 u92 92),(R Z1759 u106 106),(R u37 Z2706 37),Z3967⟩,⟨Z800,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),Z4083⟩⟩,⟨⟨Z285,(R Z1124 u94 94),(R u42 Z2346 42),Z3425⟩,⟨Z461,(R (R u93 (R Z1498 u89 89) 93) u94 94),(R u121 Z2529 121),Z3903⟩,⟨Z693,Z1831,Z2771,Z4006⟩,⟨Z864,Z2052,(R u121 Z3041 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4146,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z905 84),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z332 71),Z1196,Z2388,Z3548⟩,⟨Z519,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3928⟩,⟨Z758,(R u37 (R Z1888 u5 5) 37),Z2804,Z4033⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z950 84),Z2258,(R u95 Z3257 95)⟩,⟨(R u71 Z365 71),(R u57 Z1239 57),Z2432,Z3689⟩,⟨Z573,Z1724,(R u120 Z2674 120),Z3950⟩,⟨Z780,(R u37 Z1911 37),(R u120 Z2889 120),Z4068⟩⟩,⟨⟨Z178,(R u93 Z1058 93),Z2329,Z3359⟩,⟨Z446,Z1341,(R Z2486 u128 128),Z3824⟩,⟨(R u93 Z631 93),Z1773,(R Z2722 u181 181),Z3972⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121),Z4089⟩⟩,⟨⟨Z291,(R Z1128 u94 94),Z2353,Z3469⟩,⟨Z477,(R u95 (R u93 Z1583 93) 95),Z2547,Z3909⟩,⟨(R Z702 u94 94),(R (R Z1843 u44 44) u164 164),(R Z2777 u56 56),Z4011⟩,⟨Z881,(R u120 Z2056 120),(R u57 Z3111 57),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4121,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z887 u20 20),(R u57 (R u42 Z2070 42) 57),(R u121 Z3136 121)⟩,⟨(R u7 Z304 7),(R u71 Z1161 71),Z2370,Z3488⟩,⟨(R Z490 u106 106),(R u95 Z1589 95),(R (R Z2565 u58 58) u178 178),Z3914⟩,⟨(R u7 Z714 7),Z1865,Z2786,Z4019⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4153,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u7 Z337 7),(R u120 (R u84 Z1215 84) 120),Z2404,Z3641⟩,⟨Z529,Z1659,Z2641,Z3937⟩,⟨Z768,(R u101 Z1895 101),(R Z2829 u56 56),Z4039⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1000 84),(R (R Z2275 u106 106) u124 124),Z3320⟩,⟨Z386,Z1288,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z585,(R u42 Z1730 42),(R u84 Z2683 84),Z3958⟩,⟨Z791,(R u101 Z1936 101),(R u120 Z2908 120),Z4074⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1100 u30 30) u150 150),(R u42 Z2336 42),Z3386⟩,⟨Z454,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u57 Z2497 57),Z3868⟩,⟨Z665,Z1813,(R u101 Z2742 101),Z3979⟩,⟨(R u1 Z823 1),Z2022,(R u121 Z2942 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4129,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R u7 Z316 7),(R u95 (R u71 Z1169 71) 95),(R Z2377 u106 106),Z3496⟩,⟨Z499,(R u95 (R u93 Z1594 93) 95),(R Z2588 u122 122),Z3919⟩,⟨(R u95 (R u71 Z739 71) 95),Z1869,(R u120 Z2792 120),Z4023⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z2218,Z3211⟩,⟨(R u7 Z342 7),Z1222,Z2411,Z3651⟩,⟨Z541,(R u37 (R u1 Z1678 1) 37),Z2645,Z3942⟩,⟨Z772,(R u101 Z1901 101),(R u120 Z2837 120),Z4044⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u84 Z1019 84),(R u101 Z2304 101),Z3324⟩,⟨(R u65 Z415 65),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨(R Z595 u92 92),Z1750,(R u120 (R u84 Z2692 84) 120),Z3963⟩,⟨Z797,(R u101 Z1940 101),(R u57 Z2923 57),Z4080⟩⟩,⟨⟨Z189,Z1109,(R u42 Z2342 42),Z3415⟩,⟨(R u42 Z458 42),(R (R Z1391 u89 89) u92 92),(R u121 Z2519 121),Z3898⟩,⟨Z680,Z1819,Z2760,Z4003⟩,⟨(R u65 Z849 65),(R Z2035 u56 56),(R u121 Z3038 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z902 84),(R u42 Z2126 42),Z3158⟩,⟨(R u71 Z321 71),(R u95 (R u71 Z1175 71) 95),Z2382,Z3506⟩,⟨Z512,(R u95 Z1604 95),(R Z2593 u122 122),Z3925⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 Z1880 37),Z2796,Z4028⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z945 84),Z2222,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R u120 (R u84 Z1226 84) 120),Z2418,Z3666⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2650,Z3947⟩,⟨Z777,(R u37 Z1907 37),Z2858,Z4065⟩⟩,⟨⟨Z159,(R (R Z1049 u5 5) u29 29),(R u101 Z2313 101),Z3351⟩,⟨Z440,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2482 u128 128),Z3820⟩,⟨Z599,(R Z1760 u106 106),(R u37 Z2712 37),Z3968⟩,⟨Z801,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),Z4084⟩⟩,⟨⟨Z287,Z1125,(R u42 Z2347 42),Z3427⟩,⟨Z467,(R u95 (R u93 Z1580 93) 95),(R u121 Z2532 121),Z3904⟩,⟨Z696,(R (R Z1839 u44 44) u164 164),Z2772,Z4007⟩,⟨Z869,(R u120 Z2053 120),Z3105,Z4107⟩⟩⟩,⟨⟨⟨⟨Z35,Z4147,Z35,Z35⟩,(R u84 Z906 84),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1205 u20 20) u56 56),Z2389,Z3551⟩,⟨Z522,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3929⟩,⟨Z759,(R u101 Z1889 101),Z2806,Z4035⟩⟩,⟨⟨Z87,(R u84 Z952 84),Z2267,(R Z3258 u128 128)⟩,⟨(R u71 Z366 71),(R u57 Z1244 57),Z2435,Z3690⟩,⟨Z574,(R u42 Z1726 42),Z2676,Z3952⟩,⟨Z782,(R u37 Z1913 37),(R u120 Z2891 120),Z4069⟩⟩,⟨⟨(R u84 Z179 84),(R u93 Z1067 93),(R u42 Z2330 42),Z3375⟩,⟨(R u42 Z447 42),Z1355,(R Z2487 u128 128),Z3825⟩,⟨(R u93 Z635 93),Z1787,(R u101 Z2729 101),Z3973⟩,⟨Z806,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121),Z4090⟩⟩,⟨⟨Z293,Z1129,Z2358,Z3470⟩,⟨Z478,(R u95 Z1584 95),Z2553,Z3910⟩,⟨(R Z703 u94 94),(R (R Z1844 u44 44) u164 164),(R u120 Z2780 120),Z4012⟩,⟨Z882,(R u120 Z2057 120),(R u57 Z3116 57),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z891 84),(R u57 (R u42 Z2074 42) 57),(R u121 Z3137 121)⟩,⟨(R u7 Z306 7),(R u95 (R u71 Z1163 71) 95),Z2371,Z3491⟩,⟨(R Z491 u106 106),(R u95 (R u93 Z1590 93) 95),(R (R Z2567 u58 58) u178 178),Z3915⟩,⟨(R u7 Z723 7),Z1866,Z2788,Z4020⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4156,(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u7 Z339 7),(R u84 Z1219 84),Z2406,Z3644⟩,⟨Z532,(R u37 (R u1 Z1666 1) 37),Z2642,Z3938⟩,⟨Z769,(R u101 Z1896 101),(R Z2830 u56 56),Z4040⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1008 84),Z2276,Z3321⟩,⟨Z387,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2457 u44 44) u176 176),Z3750⟩,⟨Z587,Z1731,(R u120 Z2685 120),Z3959⟩,⟨Z794,(R u101 Z1937 101),(R (R u120 Z2909 120) u128 128),Z4077⟩⟩,⟨⟨Z185,Z1105,Z2339,Z3388⟩,⟨(R u42 Z455 42),(R u95 Z1384 95),(R u57 Z2499 57),Z3895⟩,⟨(R (R Z673 u30 30) u142 142),Z1814,Z2748,Z3999⟩,⟨(R Z833 u145 145),Z2026,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u121 Z2106 121),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1171 71),(R Z2378 u106 106),Z3500⟩,⟨Z503,(R u95 (R u93 Z1595 93) 95),(R Z2589 u122 122),Z3920⟩,⟨(R u71 Z740 71),Z1870,(R u120 Z2793 120),Z4024⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z2219,Z3225⟩,⟨(R u7 Z343 7),(R u120 Z1223 120),Z2412,Z3661⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z2646,Z3943⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120),Z4045⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u84 Z1020 84) u92 92),(R u101 Z2307 101),Z3325⟩,⟨(R u65 Z418 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2462,Z3756⟩,⟨(R Z596 u92 92),Z1751,Z2700,Z3965⟩,⟨Z798,Z1957,(R u57 Z2924 57),Z4081⟩⟩,⟨⟨(R Z270 u5 5),Z1121,Z2343,Z3417⟩,⟨(R u42 Z459 42),(R u95 (R u93 Z1487 93) 95),(R u121 Z2523 121),Z3901⟩,⟨Z685,Z1822,Z2762,Z4004⟩,⟨(R u65 Z856 65),(R u120 Z2049 120),(R u121 Z3039 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z903 84),(R u42 Z2135 42),Z3166⟩,⟨(R u71 Z327 71),Z1182,Z2383,Z3524⟩,⟨Z514,Z1606,Z2594,Z3926⟩,⟨(R u71 Z749 71),(R u37 Z1883 37),Z2797,Z4029⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z947 84),Z2254,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z363 71),(R u120 (R u84 Z1227 84) 120),Z2420,Z3668⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1712,(R u60 Z2655 60),Z3948⟩,⟨Z778,(R u37 Z1909 37),(R u120 Z2886 120),Z4066⟩⟩,⟨⟨(R Z162 u20 20),(R u93 Z1051 93),(R u101 Z2317 101),Z3352⟩,⟨Z443,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2484 u128 128),Z3821⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1763 u106 106),(R u37 Z2714 37),Z3969⟩,⟨Z802,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),Z4087⟩⟩,⟨⟨Z288,(R Z1126 u94 94),(R u42 Z2348 42),Z3430⟩,⟨Z469,(R u95 (R u93 Z1581 93) 95),Z2537,Z3905⟩,⟨(R Z699 u94 94),(R (R Z1840 u44 44) u164 164),Z2773,Z4009⟩,⟨Z871,(R u120 Z2054 120),(R u57 Z3106 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z334,(R u84 Z1209 84),Z2392,Z3613⟩,⟨Z523,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3930⟩,⟨Z761,(R u101 Z1890 101),Z2817,Z4036⟩⟩,⟨⟨Z88,Z958,(R (R Z2270 u106 106) u124 124),Z3317⟩,⟨(R u71 Z368 71),(R u57 Z1245 57),Z2437,Z3696⟩,⟨Z576,(R u42 Z1727 42),(R u84 Z2677 84),Z3953⟩,⟨Z785,(R u101 Z1932 101),(R u120 Z2901 120),Z4071⟩⟩,⟨⟨(R u84 Z181 84),(R Z1072 u69 69),Z2332,Z3382⟩,⟨(R u42 Z450 42),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2488,Z3854⟩,⟨(R u93 Z644 93),Z1788,(R u101 Z2732 101),Z3974⟩,⟨Z808,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121),Z4091⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1135 7),Z2359,Z3471⟩,⟨Z480,(R u95 Z1585 95),Z2560,Z3911⟩,⟨(R Z704 u94 94),Z1845,(R u120 Z2781 120),Z4015⟩,⟨Z883,Z2059,(R u57 Z3117 57),Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480438 ok2480438)
