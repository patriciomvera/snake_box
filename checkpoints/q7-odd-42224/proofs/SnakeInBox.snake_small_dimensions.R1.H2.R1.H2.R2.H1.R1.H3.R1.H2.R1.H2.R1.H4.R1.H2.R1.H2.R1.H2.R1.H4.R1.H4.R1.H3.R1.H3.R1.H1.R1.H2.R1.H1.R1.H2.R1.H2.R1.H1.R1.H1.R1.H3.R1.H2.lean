import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2469437 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3309923) (lf 548869) (lf 548869)) (lf 12013838499) (lf 1728707) (lf 61029942616135)) (node (node (lf 112711552868493) (lf 126455112319016) (lf 112711552868493) (lf 112711552868493)) (lf 128105521160359) (lf 1794243) (lf 7315693645)) (node (node (lf 10256632915856673923090) (lf 15435874383) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 4362477585) (lf 52232641372183) (lf 17114783975)) (node (lf 4228128799) (lf 137451705614490) (lf 105785658223678075989245982) (lf 3211535))) (node (node (node (lf 1409359877) (lf 13422878792) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 125907840311429) (lf 8781695141208057757862)) (node (node (lf 1433735) (lf 13087719478) (lf 1433735) (lf 1433735)) (lf 11745468587) (lf 13758931085) (lf 69826438291503)) (node (lf 1253401) (lf 3691405347) (lf 53332287348809) (lf 2056427)) (node (lf 14966579351) (lf 11732417495893667069982) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 1630343) (lf 10201194520) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 48933703852041) (lf 7047258185)) (node (node (lf 11879456905) (lf 125357211287616) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 5436448785) (lf 1007735)) (node (lf 972878685320454294) (lf 34638307680279) (lf 15101272217) (lf 572024230268092478)) (node (lf 53328528744465) (lf 17114325151) (lf 9445746397715736690848) (lf 3211583))) (node (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707362447494) (lf 8560262138234951729288) (lf 7449976939)) (node (node (lf 945853788618670227) (lf 15436636262) (lf 945853788618670227) (lf 945853788618670227)) (lf 12819243183) (lf 1761491) (lf 2056371)) (node (lf 14698111123) (lf 9076653869361651826838) (lf 6241869853) (lf 17248813248)) (node (lf 123705863938193) (lf 106115288670369) (lf 59930162520101) (lf 3260747)))) (node (node (node (node (lf 1161964990027153412) (lf 3309935) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 8338730055520019054755) (lf 55530236715013) (lf 56631493189671)) (node (node (lf 918820095555379332) (lf 1409091) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289417) (lf 1679437) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 4353854988144777674774) (lf 16577781943)) (node (lf 4228112407) (lf 4362575901) (lf 123710025162911) (lf 3326223))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102818) (lf 56630687899719) (lf 1908841)) (node (node (lf 927837191354318982) (lf 117659958689846) (lf 927837191354318982) (lf 927837191354318982)) (lf 15772000427) (lf 663631) (lf 140203773452463)) (node (lf 18143619751945) (lf 12282388627) (lf 48934106505241) (lf 8255152189)) (node (lf 18144022470681) (lf 12953575599) (lf 436900847076180000) (lf 3195173))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 96218610196643) (lf 3837319124235667931144) (lf 860233)) (node (node (lf 14027202705) (lf 13423370312) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 6510223377) (lf 1007699)) (node (lf 1269787) (lf 531458844581576742) (lf 1794139) (lf 140204578824415)) (node (lf 87046200935750735069642768) (lf 1581121) (lf 7181475939) (lf 3326271))) (node (node (node (lf 110512261243017) (lf 139648446742556) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 745549) (lf 4501501009324950700074)) (node (node (lf 1677893637) (lf 13893173320) (lf 1677893637) (lf 1677893637)) (lf 16040452267) (lf 14430134419) (lf 1126035161941164210)) (node (lf 51131384602653) (lf 101717107875993) (lf 6241755165) (lf 3227907)) (node (lf 123708011454617) (lf 1153027620231119024) (lf 486445941139210276) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 6778298403) (lf 13758963909) (lf 4353900032388126785574)) (node (node (lf 647199) (lf 1695916) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 5436448781) (lf 130307430383788)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 119311441649815) (lf 1040507)) (node (lf 10805829787) (lf 1564735) (lf 140202699612319) (lf 3326229))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 127008023060679) (lf 57731273498665)) (node (node (lf 5435957257) (lf 139650191573046) (lf 5435957257) (lf 5435957257)) (lf 15771984035) (lf 1712335) (lf 7449976881)) (node (lf 396334361072533512) (lf 3422855189) (lf 6510288921) (lf 8188035132)) (node (lf 53328528793625) (lf 106115691372703) (lf 123710025179297) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 11544002588) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 5570207763) (lf 1695939) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 123709085524113) (lf 679987)) (node (lf 87421711769747) (lf 105015777091735) (lf 4501428942933745877018) (lf 9445881521099734106302)) (node (lf 123705863954589) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3227973))) (node (node (node (lf 7379454317793297612932) (lf 11274838056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 468400752277372964) (lf 876611) (lf 16846282987)) (node (node (lf 17044108140563) (lf 126457259802696) (lf 17044108140563) (lf 17044108140563)) (lf 8781505959783715651750) (lf 1769682) (lf 974935)) (node (lf 88521223397517) (lf 101717040758936) (lf 69825498701915) (lf 3326211)) (node (lf 8265006124671624741008) (lf 1153027619828400288) (lf 128108474179749) (lf 3342675)))) (node (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (lf 10773348921001831055364) (lf 13490495621) (lf 131407277777063)) (node (node (lf 1302673) (lf 15436447846) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 14027432133) (lf 8523735143)) (node (node (lf 6715326495144419672198) (lf 139653278580836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466419) (lf 9076770979996205891734) (lf 8523833435)) (node (lf 10671579287) (lf 69823350956079) (lf 9371950412022486253726) (lf 3326231))) (node (node (node (lf 882795696314450053) (lf 105563317338136) (lf 882795696314450053) (lf 882795696314450053)) (lf 56628003282983) (lf 1646665) (lf 7047274569)) (node (node (lf 10805715085) (lf 12885549120) (lf 10805715085) (lf 10805715085)) (lf 130304007577771) (lf 1712209) (lf 60480388137040)) (node (lf 119307280507017) (lf 3355738132) (lf 14564384921) (lf 69826438225983)) (node (lf 35736342732817) (lf 12819292335) (lf 1153045214564909264) (lf 3178801))) (node (node (node (lf 84122371432581) (lf 13087506460) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298467) (lf 128107668906121) (lf 128108541542600)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 1728595) (lf 2023635)) (node (lf 120407060603027) (lf 7010591510958326464662) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 88521223381137) (lf 35738154827808) (lf 15772475619) (lf 3342663))) (node (node (node (lf 86321394720901) (lf 13892911144) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824421) (lf 1794253) (lf 7315742821)) (node (node (lf 47830836387863) (lf 15033172047) (lf 47830836387863) (lf 47830836387863)) (lf 4362477615) (lf 1761367) (lf 8523800631)) (node (lf 10537353356) (lf 12013887643) (lf 69825364451415) (lf 3227913)) (node (lf 6644097059) (lf 680003) (lf 1044961022799544484) (lf 3244383))))) (node (node (node (node (node (lf 286739) (lf 3342691) (lf 286739) (lf 286739)) (lf 15235063971) (lf 1859779) (lf 57731273252903)) (node (node (lf 95118293049477) (lf 139649252048936) (lf 95118293049477) (lf 95118293049477)) (lf 97318121808009) (lf 1925315) (lf 893005)) (node (node (lf 10256777031044749778962) (lf 15436734566) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11215908654132681310224) (lf 4353854988144777773126) (lf 17114783959)) (node (lf 6375612447) (lf 137451705548954) (lf 123710025195735) (lf 3244303))) (node (node (node (lf 2483101701) (lf 1105999) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 15369543813) (lf 9076843046387410583718)) (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 15906480269) (lf 110621361574202983892762670)) (node (lf 18143619768341) (lf 3691405331) (lf 6510288983) (lf 2056411)) (node (lf 14966841503) (lf 11732696719620923834398) (lf 53332689952801) (lf 3244321))) (node (node (node (lf 1122313) (lf 13892780056) (lf 1122313) (lf 1122313)) (lf 10846928735012546469922) (lf 3837319128084159971396) (lf 7047258153)) (node (node (lf 14026940553) (lf 126456722931776) (lf 14026940553) (lf 14026940553)) (lf 792728653582860428) (lf 6510223433) (lf 974947)) (node (lf 972878684850667656) (lf 34638307581975) (lf 14564270233) (lf 572022031244836926)) (node (lf 53330676293657) (lf 140200551833775) (lf 1153045214162190496) (lf 3244351))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 7315742819)) (node (node (lf 1677893651) (lf 17046683715) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 1794259) (lf 1859795)) (node (lf 981871590655615122) (lf 9076653868811560468630) (lf 6510321741) (lf 3162371)) (node (lf 123708011454621) (lf 141300197695665) (lf 486445941139456068) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 11953832472922519257092) (lf 61029808136231)) (node (node (lf 918828891648401540) (lf 1597612) (lf 918828891648401540) (lf 918828891648401540)) (lf 128105521160329) (lf 5436448837) (lf 130307833233612)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 122610110881991) (lf 16577650871)) (node (lf 6375596055) (lf 532541) (lf 140202833862815) (lf 3178773))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 1026913085091496068) (lf 12027664488512367419458) (lf 7047274597)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 11745452195) (lf 647239) (lf 1076488969238724782)) (node (lf 396334361072549908) (lf 1466531) (lf 5973401625) (lf 7315628093)) (node (lf 35736342749213) (lf 12953575583) (lf 436900846807679008) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 3837319128084159971336) (lf 860201)) (node (node (lf 7674638256168252833928) (lf 647235) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 101553310987325458780586000) (lf 1007667)) (node (lf 1270031589472165906) (lf 531458844581576726) (lf 6376104027) (lf 140204578824383)) (node (lf 87046201075363972919820304) (lf 35738356260913) (lf 6778806307) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 11544100904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241189) (lf 745551) (lf 16040960235)) (node (node (lf 1946329093) (lf 117661166649416) (lf 1946329093) (lf 1946329093)) (lf 12819226791) (lf 14698569875) (lf 2023543)) (node (lf 51131384569877) (lf 106115288604825) (lf 12839366271999406604316) (lf 3252619)) (node (lf 123708011454609) (lf 1153027620231119008) (lf 130307497681093) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 125907840344261) (lf 4353927054535982366758)) (node (node (lf 647215) (lf 14362706006) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 6241755205) (lf 1957999)) (node (node (lf 100615985488019) (lf 126458870415456) (lf 100615985488019) (lf 100615985488019)) (lf 797232803100295312) (lf 9076798002144061571270) (lf 1007723)) (node (lf 10805829783) (lf 35738356211759) (lf 140202699579551) (lf 3211543))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 30239321546787) (lf 7896134315035445444742) (lf 860263)) (node (node (lf 3288604689) (lf 12885450816) (lf 3288604689) (lf 3288604689)) (lf 1053937981860438178) (lf 1695943) (lf 7449747505)) (node (lf 88520954929289) (lf 4093943829) (lf 5973286937) (lf 7248511036)) (node (lf 53330676293663) (lf 140200686117047) (lf 141302345490641) (lf 3227943))) (node (node (node (lf 9740061028098951421956) (lf 100066027552796) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005875314855) (lf 114912455598217) (lf 128108608659625)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 1008921229322191048) (lf 549504032302579762)) (node (lf 10671595675) (lf 135802505339063) (lf 14967070931) (lf 9445881521099733975230)) (node (lf 106113677910169) (lf 35738289143856) (lf 15504023779) (lf 3342661))) (node (node (node (lf 7379454317793767399558) (lf 13087604776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 468396903785332744) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 30238247673875) (lf 139651399532616) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 14497235140) (lf 974903)) (node (lf 87971467575436) (lf 105565532782744) (lf 69825498701911) (lf 3350935)) (node (lf 1335331) (lf 1597507) (lf 130307497435301) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 125907571875973) (lf 131407143297191)) (node (node (lf 1433745) (lf 17047060606) (lf 1433745) (lf 1433745)) (lf 163830319898658) (lf 15906513101) (lf 7449927727)) (node (node (lf 7895918115861830975622) (lf 139653412798566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 450611) (lf 9076798002144061472918) (lf 17114816747)) (node (lf 12819095707) (lf 69823350956063) (lf 1843297) (lf 3195163))) (node (node (node (lf 1122439) (lf 10201096216) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 40136939708425) (lf 7047274537)) (node (node (lf 11879456909) (lf 13893107776) (lf 11879456909) (lf 11879456909)) (lf 130303739125925) (lf 53331750395977) (lf 60480388137008)) (node (lf 119309428072601) (lf 4026826772) (lf 123709622509721) (lf 572024230805094494)) (node (lf 53328528777233) (lf 12819292319) (lf 1013431976446263456) (lf 3211569))) (node (node (node (lf 92918464454789) (lf 109961632350236) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 8560262142083443769540) (lf 128108541313192)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 6107619411) (lf 2023603)) (node (lf 14698127515) (lf 9076653869361651925158) (lf 1126021967331868826) (lf 141304358772929)) (node (lf 106113677893785) (lf 141300197744825) (lf 15504007331) (lf 3162443))) (node (node (node (lf 95117487743109) (lf 117659019165736) (lf 95117487743109) (lf 95117487743109)) (lf 92919941079177) (lf 1925325) (lf 893035)) (node (node (lf 47832447000599) (lf 15034081376) (lf 47832447000599) (lf 47832447000599)) (lf 35737416572945) (lf 52232641470535) (lf 7986798679)) (node (lf 10738704524) (lf 16845725851) (lf 69825364418591) (lf 3326217)) (node (lf 3615787041520735256611) (lf 811075) (lf 1062975421309026468) (lf 3277151))))) (node (node (node (node (node (lf 548883) (lf 3211631) (lf 548883) (lf 548883)) (lf 11476983971) (lf 1613893) (lf 61029808365639)) (node (node (lf 112710479093893) (lf 12215222326) (lf 112710479093893) (lf 112710479093893)) (lf 128104984289445) (lf 1925339) (lf 7315693645)) (node (node (lf 10256777044239291965458) (lf 17046683727) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 97318524526761) (lf 4353854988144777773078) (lf 17114783927)) (node (lf 2080595991) (lf 137450900242586) (lf 140202833862875) (lf 3260687))) (node (node (node (lf 4630585349) (lf 1695879) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 8412634141899923931268) (lf 9076870068535266164902)) (node (node (lf 1695903) (lf 12214460470) (lf 1695903) (lf 1695903)) (lf 11611234467) (lf 1062963875027648652) (lf 140203773485287)) (node (lf 13745439023113) (lf 1499315) (lf 53332287348761) (lf 8255283293)) (node (lf 8191210140627843104918) (lf 11732696719070564040734) (lf 53332555735073) (lf 3277089))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 10847144907794660253730) (lf 3246987285079943315464) (lf 7047258185)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 53331750363153) (lf 974899)) (node (lf 7969822190145161576584) (lf 65425170161703) (lf 123709622395033) (lf 141304358887647)) (node (lf 53330676293649) (lf 140200551833759) (lf 1859683) (lf 3277119))) (node (node (node (lf 110511187435657) (lf 125354795368476) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 647245) (lf 7449960547)) (node (node (lf 1946329107) (lf 17047249022) (lf 1946329107) (lf 1946329107)) (lf 11745452199) (lf 1728659) (lf 1859763)) (node (lf 1286173) (lf 106115288719529) (lf 53332555702301) (lf 3187075)) (node (lf 106113677861009) (lf 141300197630113) (lf 486445941139456036) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 11953940559313576148996) (lf 4353927054535982596166)) (node (node (lf 385041) (lf 13423181896) (lf 385041) (lf 385041)) (lf 6789194545579406164104) (lf 6241787981) (lf 130307833233580)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 97318390276241) (lf 135804653084887) (lf 1144050110474928310)) (node (lf 6375858207) (lf 4362575901) (lf 140202699612375) (lf 3195157))) (node (node (node (lf 2508919334607006007301) (lf 15436144742) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1026915284114751620) (lf 12027736546106405347394) (lf 7047274597)) (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (lf 129204361715875) (lf 778319) (lf 1144045712696787118)) (node (lf 396330512580509704) (lf 1466515) (lf 6510288969) (lf 8188166236)) (node (lf 53328528793629) (lf 17114341567) (lf 436899747296051232) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 139648178307096) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774371) (lf 3837319128084159954952) (lf 7047028777)) (node (node (lf 1204243) (lf 1695811) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 123709085556937) (lf 811091)) (node (lf 1270064574955225115) (lf 531454995955236886) (lf 6241869907) (lf 140203773386943)) (node (lf 88521357631641) (lf 35738356260897) (lf 7181492323) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 100066832859176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 876623) (lf 15906726115)) (node (node (lf 10182728842672787832836) (lf 123158724870216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452263) (lf 14564352197) (lf 1040503)) (node (lf 3394471143134332141588) (lf 105565532897448) (lf 1826911) (lf 3260675)) (node (lf 8264866511433774596240) (lf 1153027620231053472) (lf 125909316706469) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 11275395112) (lf 1335431) (lf 1335431)) (lf 6778331173) (lf 112713432342661) (lf 4353927053985891008550)) (node (node (lf 1216014783430770704) (lf 15033794656) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8560118009301034123400) (lf 7315497029) (lf 7449960551)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (lf 864788446912544912) (lf 8191327264458147414166) (lf 1007707)) (node (lf 12819112095) (lf 35738356211743) (lf 8265145767599913156766) (lf 3227927))) (node (node (node (lf 13221601413) (lf 11543969816) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 8486430125394151096454) (lf 7047274569)) (node (node (lf 5436088337) (lf 13087801408) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 1827023) (lf 7315726385)) (node (lf 101715631349911) (lf 4026941476) (lf 15101272279) (lf 2089087)) (node (lf 35736342732825) (lf 140200686117039) (lf 123709622460577) (lf 3326247))) (node (node (node (lf 9740205143287027277828) (lf 105563585773596) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 100617059360931) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 5570224147) (lf 14362894422) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 941365585509941392) (lf 2056439)) (node (lf 120407194837147) (lf 135802102669463) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 123705863954585) (lf 35738289143840) (lf 15772459235) (lf 3211591))) (node (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 468400752277372936) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 47830433718291) (lf 14362001487) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622121) (lf 1720516) (lf 8523800679)) (node (lf 10738704538) (lf 12819194011) (lf 53332690001951) (lf 3178761)) (node (lf 2617548835) (lf 565315) (lf 1062977070778040516) (lf 3293533)))) (node (node (node (node (lf 873787397950718084) (lf 1105987) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 15369609413) (lf 9076870068535266394310)) (node (node (lf 1695889) (lf 105565330604086) (lf 1695889) (lf 1695889)) (lf 163834346455083) (lf 14027432077) (lf 8523735087)) (node (lf 7896026205551489900678) (lf 417827) (lf 9076798001593970114710) (lf 17114816731)) (node (lf 14966579355) (lf 69823216672815) (lf 53332690051161) (lf 3244315))) (node (node (node (lf 1237127) (lf 13087473688) (lf 1237127) (lf 1237127)) (lf 30239724199971) (lf 44535120453641) (lf 57731273269289)) (node (node (lf 14026940557) (lf 117660629778496) (lf 14026940557) (lf 14026940557)) (lf 130303739125901) (lf 5436448841) (lf 60480119504944)) (node (lf 828750302635278472) (lf 1499191) (lf 119311441666201) (lf 572024230805094462)) (node (lf 53330676293661) (lf 17114325175) (lf 1153045214564909216) (lf 3244337))) (node (node (node (lf 92919001325701) (lf 10469629980) (lf 92919001325701) (lf 92919001325701)) (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 128108407095464)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 7449600047) (lf 5839151123) (lf 2056419)) (node (lf 10671579283) (lf 9076653869361651925142) (lf 6510321755) (lf 17249059040)) (node (lf 123705863938201) (lf 141300197744817) (lf 15772442787) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 123156577386536) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824393) (lf 1794255) (lf 7315742821)) (node (node (lf 47832446984211) (lf 15301640271) (lf 47832446984211) (lf 47832446984211)) (lf 4362477609) (lf 52232641470487) (lf 7986798647)) (node (lf 1302559) (lf 104465551409306) (lf 105784551419033653416149022) (lf 3178765)) (node (lf 11208532131) (lf 1614019) (lf 1062977070777794724) (lf 3318163))))) (node (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 12013887651) (lf 55530505183301) (lf 61029808365607)) (node (node (lf 112711552966797) (lf 12886310976) (lf 112711552966797) (lf 112711552966797)) (lf 128105521160357) (lf 1053962173398220994) (lf 130307900350637)) (node (node (lf 87421443301523) (lf 17047347326) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 4353827965996922093590) (lf 16577781975)) (node (lf 6375596059) (lf 1126004372394033306) (lf 140202833862871) (lf 3293455))) (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 1630279) (lf 9076870067985174806694)) (node (node (lf 1695919) (lf 13893025846) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 1695823) (lf 140203773485231)) (node (lf 18143619768329) (lf 12282388643) (lf 5973401673) (lf 8255283261)) (node (lf 1318945) (lf 12953575607) (lf 436900847076180048) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 10847144912193109418018) (lf 3837283095438648967176) (lf 7047258153)) (node (node (lf 14027071633) (lf 13422362691) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 5436416017) (lf 1007715)) (node (lf 972878685320454280) (lf 279253416822489110) (lf 1008925627905540248) (lf 141304358756543)) (node (lf 87045020344130017658339344) (lf 9371810785588483047582) (lf 6913040483) (lf 3309887))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663461) (lf 630851) (lf 8255299691)) (node (node (lf 1946361877) (lf 13422420040) (lf 1946361877) (lf 1946361877)) (lf 12819226795) (lf 14698602707) (lf 1728691)) (node (lf 33537319477275) (lf 106115288719513) (lf 6510321693) (lf 3195139)) (node (lf 123705863905425) (lf 869299194036617376) (lf 468429893160960036) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 11953940561512599404548) (lf 4353927054535982596134)) (node (node (lf 647185) (lf 1409103) (lf 647185) (lf 647185)) (lf 8560118009301034123428) (lf 7315529805) (lf 130307833036972)) (node (node (lf 118208171548823) (lf 139652339056726) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 122610110881943) (lf 2056315)) (node (lf 3468267126628559306774) (lf 499741) (lf 122610245099679) (lf 3227925))) (node (node (node (lf 11074084997) (lf 17046757502) (lf 11074084997) (lf 11074084997)) (lf 1026915284316102788) (lf 12027736550504854511682) (lf 57731273498697)) (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 15772016811) (lf 909391) (lf 7449976913)) (node (lf 396334361072549896) (lf 4094058533) (lf 53332287234073) (lf 8188166204)) (node (lf 35736342749209) (lf 106115691372719) (lf 141302345490649) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 119310502125765) (lf 7047028777)) (node (node (lf 1543675923) (lf 1597519) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 123709085556881) (lf 811059)) (node (lf 1270064574955216914) (lf 531458844581478422) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 106113677910173) (lf 35738356162593) (lf 6913024035) (lf 3195205))) (node (node (node (lf 7379454313395251101828) (lf 105564391079976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786647049) (lf 745539) (lf 15906726059)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 14497235140) (lf 974951)) (node (lf 3394471143134332141580) (lf 105565532897432) (lf 53332690034775) (lf 3285391)) (node (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 130307766132933) (lf 3227987)))) (node (node (node (node (lf 1335443) (lf 1409159) (lf 1335443) (lf 1335443)) (lf 6778298373) (lf 15369576645) (lf 131407277777095)) (node (node (lf 1187975) (lf 15302230116) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 7315628109) (lf 8523735147)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912512144) (lf 9076798002144061571222) (lf 8523833451)) (node (lf 14966595743) (lf 69823350956087) (lf 9371954918371161129118) (lf 3277079))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 8486466157489704943750) (lf 7047274537)) (node (node (lf 5436219409) (lf 109964048269376) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 1958095) (lf 7315529777)) (node (lf 119307817394327) (lf 4026941460) (lf 14564384969) (lf 69827243663423)) (node (lf 53328528777241) (lf 140200686117023) (lf 141302345441441) (lf 3195179))) (node (node (node (lf 9740205152083120300036) (lf 10469531676) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127005338427555) (lf 128106595131529) (lf 128108474212521)) (node (node (lf 3025491222364862709779) (lf 15033172035) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243499) (lf 1008921229322190992) (lf 2023651)) (node (lf 10537361555) (lf 105015642742935) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 123708011454623) (lf 35738289045536) (lf 15369789603) (lf 3227975))) (node (node (node (lf 1207006482650996740) (lf 11274936360) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 468400752277356552) (lf 1679555) (lf 1941613)) (node (node (lf 30238650343447) (lf 14362992726) (lf 30238650343447) (lf 30238650343447)) (lf 3288719401) (lf 1769668) (lf 8523800663)) (node (lf 87971467575436) (lf 16845889691) (lf 69825498701855) (lf 3211529)) (node (lf 6644080675) (lf 581699) (lf 1062977070778040484) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 1597575) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 13758931077) (lf 9076870068535266394278)) (node (node (lf 1302663) (lf 12214362166) (lf 1302663) (lf 1302663)) (lf 96218878664867) (lf 15906480325) (lf 69826438324327)) (node (lf 7896026205551422750854) (lf 417811) (lf 1777753) (lf 2089211)) (node (lf 12819095703) (lf 69823216672799) (lf 53332690051153) (lf 3277083))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 57729259986953) (lf 860261)) (node (node (lf 10805715081) (lf 123158187999296) (lf 10805715081) (lf 10805715081)) (lf 130304007577741) (lf 6510223437) (lf 59380607877168)) (node (lf 972865490711134344) (lf 34638307680295) (lf 15101272265) (lf 572024230804963390)) (node (lf 35736342700049) (lf 17114325167) (lf 1153045214564843680) (lf 3326257))) (node (node (node (lf 110511187370117) (lf 13892812828) (lf 110511187370117) (lf 110511187370117)) (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 12470404365078690807826) (lf 2056403)) (node (lf 14698143899) (lf 9076626847213796245654) (lf 53332555816989) (lf 17249059008)) (node (lf 106113677893777) (lf 141300197744801) (lf 1876069) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 125355600674856) (lf 112710479126669) (lf 112710479126669)) (lf 101716168335497) (lf 1925327) (lf 893029)) (node (node (lf 47832447049751) (lf 15302516836) (lf 47832447049751) (lf 47832447049751)) (lf 3288670225) (lf 47834326425623) (lf 7986667575)) (node (lf 2214846487) (lf 137451705614506) (lf 105785658228184424664121374) (lf 3162383)) (node (lf 11476967587) (lf 1630403) (lf 1892455) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p2469437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c42e045158a2a1b6428d4b0d859a19bc16147a9901e1ea2585c7650f992c2617b82ff160f0e8c51eca3d01291e16403878487070dc41f3437d87061b841be4a718dda29c2582c215112d2c0e18d895096031bc437988a895ff0c6c1a44afd87222b0c41789a895f70eb41f64af9842a287257bc38f06692bd618d894c95e7174c2fb4af1871e0cda577c21506712bb6085851695d7088c2e985f893a30d741ad810d13a12ba6319864911e1298e3768a6295cf03bc2824ae58dce145a1d7c3b1075e02a24afc95f0c9e18e4440495f92be21d2571c8150c9e20824cdc31113352b861e183c501511d5e08881448eab1d5c36a875495bf017c32d4add89861afa56dc2510d52187a56cc5d30c392b5e362833695ab1c443984ad381de2b462b68516959f19cc1594acd84360a941614acb854a0822564c15702e92b1e5028336958b136c2b7850295871c4439f4ac180fa07640bd4abf901a1d8c00447d190161f4255ec2d10d752aee07d889c957308542f24ab7871e1cca55ac4c30d792ace07785068ef3202c3bc4ab18e02176c37449a786ca269a557c5190a36139c2cb4aad86160fa2555c4f509ee13842a34aa98ace1cc2553c38b11891f963f28472954b13842794aa381ce0cda550c31b06992a7e36c84ee953b138429b84f09537131422549a186be0d7417589a095331c841174a978dc6189a54ac20b05192a4e2e685cf12792a4607b80f30ed52a3e10a893e951b130c2264a8b8cee17ea544c23104e92a1e07d86ff06952a160ef89a8950710a43084a81861e0c1c05447b986061ee404a4a7f8a5e29d2534c52f14d11e063c0809494fb171c3064a7b84a60d6a53cc1bd07b129de25085fa94eb130c2d64a73822a0d7a538c6f311611f7e3ef847294df06d41ea4a6d82221462535c39106b529a60db8a6780a204c2532c30b0599298e377891a94c30bcc1f34a5f834e0f6252ec1330519296e125835a8fe710742fd47e18fe61dbe239876f0fc1296604382cc94af08ec3084a558dbe104429b84ee94a70144299812c9447174c3298a2292c307544b04a518c9a293e261844a92a31bf44a84a4d8ca60a3a525c6f714931c444f24a478bca1b1c3974a458c6208ec1384a438332058a520c23b0c7a09ca117c325074e0e02114c229001e08ba51fc095074a28f63c288070f8928ee33f872e947303140544a37801203b43b1880d0f1528d620e84ee9467138c27a4a318ba6105c32885f8945f192442d4a2d844a108c2fc4a2b875a1d42514c10d0151289e0d383d4944b0e5c1e94a23843a17da510c05f083211823edc0c505c602a23b2c7650fb611ca50fc6990ae61d0250ec5c70bc9286e4078766943310dc32a8432942f0e042aa8758942b1c444344a138e221cba508c66b0d5a0bbc174837e941f198433285e2941b06742aa85968e87112405884428e831d0c360874094171b14365873e9413076c0ee88be940f1a7c39d4a058d961cc2501c9f9015228060a983bb070127e615089f893ff105c2fa49fd8d321ae24fdc15713151f763ee847293f30ee41bf49f78e0a0d724fac153034924e61df893893e7161c381875293e3086c14649ef854a0e124f6c4e109e127ae0ee813e93d3056c24349e7864a054c1dd89b893530ea44d449e58ae61cfa4f1c19113970e041c281951395278618280a893bf0ef41ae49dd849e0ee41ac49db8dc613c24ecc4cd0b85275e1da83b70151275614a81fd052d274e1d3835c93a3093c05449cf87160f624e6c3910701272e17380a89393087414949c789c21c0c28c49c587120f624e1c705078a0d724e0c253052526fe38f8386937b139419680e0937710c438385188c37186c3ac49b986ba26de36a8380936b105c2fc49b384960c9c1af49b187661c143a849af8b8e18b42f349ad803a0ff41ff846093570b0c16284a3011126a61d580a8934f093c4cfc99f075e0d8636d8360934b092c193835893470b844d0c1950151267e1d78358933b0c24127829493370c240544999875a0e024cbc4e309e126560f4813e93271c0c28b49918862188a3cdc80f0f35263e111865705211ede40787b6931b1b8c277498b89ca03824c4c8c103d224424c3c543028526160ce816293071a6c34a8981812a11cc3c0897f901e1f724bec4e10a3125ee21184f492f301d4166497789ca1ba24bac5d30ca6187a4b9c19901b204624b8c5730b5125be0da83d892db138428b496b8476183a4b4c52b11d5259e270851292cb19dc397496389ca13c24b0c1e70151257e31d88f092bb010c097495b812a015c3bf880d0ee9256637e860f0d9e0d323c4c7d90ee702543b9878892af159c2d44955840a098a4a9c1d703d602a24a8c23b0691253e105833492671bf4499494d842a0cd24a5c1c307a925260de83d4928f13ac374476b801202543b3880f0f011da6004876b0ed12516273851c92870c6c19b494181de0d2a49fc31b067124f600484730ed2202c3ef493b86d60fc249cc3c101511ee63bf880d0f7124de0f081d1015124d60f183ec8907120c00e49338476183c367834892631bfc07d85250a0d24be120869b0c1d24b607f8575072a24ae28286d1069524a625f85650b59249e2af856f0b51249649285230a5a23aa492c9090a4e23b2491c5230a622112490c41709dd247e45485231155247631f8633122d) (ReplayFast.packedGroup 6 0x445e64bd180360064008880e979f12fc4c04bcd8032006c3fa4bcb85fa0f5a5e4c01b0032201a5e1c23717852f1e3fd857c978b03ec45e4bc384662a425e0c4ab0f1210ba5dfc7010d4a18725dec9110c8e21f25ddc19901b2047a5dcc07d05852ede36f84f0976b235c47c876a97670be433d898084ff08c41a680ef027e09fc0a047ff8e222b0c1ea83d30e62060c2a5857d01661dcc3ff4bb18d4a176433a4baf87e61f2c3b54bad8b861d1c2dd4bab89c616145c84b29861a0c145944ba9864a0a9410d824b04121b5c1af835b021a0ee40548063061a0a325d3c109020e04f44ee806301512e961d3836717460f9c1838a81021a2e7a5d1c30b06d60f9a5d0c423006e1a2c1664b9f864a0d641ae86d50e120dfc152825e973b0a9459c801a96470cb45918018973723ec2988842971b2e3447d4b99907a14ac4064b97915614c441b4b95909a14c448a4b93803a14c441e492392462424295884697231c8c2ad4b8f922a148c4874b8d8a4623da5c5c84d0a6623ca4b4cb8b12d220fa5c5c5270a6621125c4cb87108e14cc4764b878a6214b441f4b858a2a145c38384349707175437449bf864a0ef44df4b81865a0cac2404b7f82b61c8c1174b7d863a0c7c3b44b7b96f20b2425084f496f3127c27a44598e4623641c04073884617f42fd80390dc601cc22c84f296ef0c941de8b758e3e0dfa5b9c05b0195266638f899896e30c1c1878b08936f1b6c4db4b6f8cfe21fa083c32d09ca041c0ae80e0961326a4054815306f92926399872f0ac215a438987de94330cac1c249c38dbe13ca4aac147027a14e408f48e58dce13d2470c84f042a219246ec31b0695188631086d70c4923660b0848091ab0e441d68a49120d2346373832b119f0ff427a48c985420a943f780a8811300d404448b5957e1da43d387df0d0a0862450c8bb0552004445d82a505520064407488b8a5a29d242cc09f13850076414801c907b204441e481390322162407c81b101d2036413880c901720b440548079026201a401c82b1005200641788008ffb20543fe47f5902e1fd23f8c8210fe121ce2598a18890f209424347cb90461f2a1ffc04107fd0fce40e83f2903f00fc4aa4437896610da219c4b3086510d625984348fdf20943f7442f895610ba216c4ab085910ae255842a885f0fdc217442d87ee10b2215c3f70855121e40f84868037006c24340118022121a00cc019090d007646c801c907b20f400e485991420072407c8b50039203646a801c9017238400e480790b20072401c8dd00392006472801c8ffb21cc00e47f5911600723f8c8c900391fbe468801c8f97233c00e4481890200721ffc3ff00390fce1f9801c8803100400e447788ee00721fec3fd0039100e201801c8ee31f2c3b847c98f961f223dfc7cb0f7d1ed63e587b48f5f1f2c3d747998f961e623c8c7cb0f211dee3e5877a88e71ff423940958ffa02523f1c7fd0fe90026403800889bf202c26f47b390161eca3d5c80b0f551e5640587948f1f202c3c747d790161f5a3eec80f0fb91d9e40787668f9f203c3e7478d901e1e323bfc80d0efd174640085d08f0f200c2e844df8fde137a3c1c7f109bd11ce3f18472812b1e1c04a477f8efe02523b6c783012900263b680088ee31dc40044a9385fa2c224e8c36913a1280e1928a02925b1bfc4964a1787f62a4a508c4b71421278e3918a16938702944f143c5878a270a4dcc325137124be37e892e95b71c0456d4a218a86288250ec62d143928661ff8a1893f30c944fc49dd864a27724cec3651339137e1fc84de8ba30fec2e846a3895e1a8a2c0c4ad0b0115f6256857c8aff12b42bf440f87ea103a205c3f5081510361fa840c899712a42654b5f877a2d7a3edc4b70fb501be01d806e80d700ec035406d807601b2039c03b00e5135625884d489af12c426b44d38962134a08dc03d0235047e01e811e823300f408c411d807a04724aac2e512a9098601f826084bf00fc12f46ab896e1aaa12ec03f04b9098e01f82628b2f12d42cb442587fa1092356c4b70d59166625a85988b2b12d42ca443787fe10da219c3ff086510d61ff843480e300ec0384acf85d22b3a506c4b5141925ce01e897293d3209440f83a7164a27a25b6c69916d7171c3074b698a3a23da5b3c3b30eb60fba5b2c75b16c7161c2de4b618e0e10c430e47858f0a025250dc00914361e4a5afc70516bb1c7c3ac4b5b863e0c74109876896b31cf435d82f70e761aec0c682ff147b28f41d04b5781f60d325aac6d70bf50bc612882f092ff15f4239897f0fed1d9e3b3800896a715b45614b51816e1ee25a7c05b05192d3634c873c969708ec1394b4987f61b4a5a3c6b90d7e1a5c17f8980968b060c2d349a3818a268a09ac35b026a0d8a5a1c5d704112d0636785e48ec7002410c8763101a1e9a30dc61b06c52cfe2f286cf06712cf6077823106992cee152837e96731c841bf4b37854e082259ac70b022e0d724e1c7050b16270c599c6e10ea52cc61c78730965f00f401f882f0e0a0d8a596c6e106b52cae1d383e6965302a4593c325007a00fc1ac4b25864a2c8e39082a906fd2c86388872c963f19fc3964b1d8db60dfa58dc3ad0ea92c662bd857913012c465888094962f1a4c3134b158e221b4a589c095038e2c463bf880d0f412c3e35287508b831d6c57d451b896a)) (q (ReplayFast.packedGroup 6 0x128c53b4945890220341ff803d0e0625126c6c215063e038c19c4d8b8e2619f4397455f8abe15c42d44d898986169a635c5c918d5361e34c860e9b0b04244c34d8382221c2c29c897c9b0319fc3994d7f958e084410b80e5116935f62b3838f01ce2b1a6b8c7011ae1348e2b08d229a130e3c19d833501ca03ac365831d140a1da439785610ad234226bdc6cb0e5d35e62af85710b4d28a63848a289aef0c6419a4d75957e1f342054d73871e284a6b8c6a9076a1d424e0c369138135be2188c829adb0da408681449ad7051c0c981429ad30b4c2d685a9016e06343b64d678f661db26b2c2d505a2183a6b1c44d088e149c2174d618d9e25326afc0e5066d357619a86cf0bcd356e10887689aaf077c6ab4d598d9214126abc1cf0151355605780b10d7d24ee0ed893a832f0ecc38283eb07d2065c3ed4d538b8a17ea6a8c025081d344e689872e991b10c46464d4f81fa10a43b481f70c21353605880ad0b55352e63685029a9308ec3094d4786362a8a1e2c10d0789351621485029a870c6c19a4d4183ea0cd25d9c395176615742b18cf497671cc43998715176534fe18d8a869a7b026c0364d3b86022ece3418bb29a7310a42844d378fee15fa69ac1c1025d34ce11b82330ed534be37e80fb0a5210a46974d3186421e02697c34d1a5b1b442834d2b898a2f0a634cc69025d34a6190834c9a4f0e5c37c8afe9a3b0c6c68e83d29a4b1574691c7150e613486398872f092e347e2ae87de9a3b0d2413383349a370f4c1ec8ca7072634660e289809a2f0bec0e283d89a2b15d42b789809a271b1c2f14d1181ce0cea687c33b066a34360748b7c96671e043b6876716fa038c19b4af98cfe2be20cbc193032e2cca685ccdf0bc5342633e87de9a0f031c22e4d05842a17a2681c2fd1a03190c10a827099ff082c19d4cfd882e13da67dc5790dee1a6439d4cf987320e6c4c04cf7880a13d2672c63719c933ce33d8cf299eb0be45d9898119e71c4c3974cf18d3a1a5c4c04b5b86762d6c19b4cef898618d44fe4ced836e255a675c2310c2533a602784c719c1339e31a8ce58d361af2671c0cf0201338631a8429089529f631586f50d3229f25b6c62b16d9337e363872c9483014418d86fd047629041a68213041a2a4266ec029146d2cce599835c99b70c9c384825906c5336626185aa99af0e241ea4cd5969a1b1c3064cd387ae1d044f281b3038a1a7434b871913022f745e784970b4d334628a8519155e1b9c0d18b34999b10a43094c018e2e333233cc6791801333e2048b7c999b1c644c04ccb81de1452664c6cd0c19331e2ec86e8998b1c6439d4cc3883213ca5e7c4c9179d330607d8525150e1b442824a6981ce29a265fc4270a1132f6214860c9977130c32686bc99731b2463e4cb783be0c441f84cb584762d5a659c21f044e120a658c5d30c4532be077856d170932b637384f09957150c2794ca98a8213c2653c395194b06cc1ea4ca3869a0d2400481890f2e040a650c1a7028d327e3b38c9d8faa10aa64bc2e5192d326e10b833896770cac59d4c99865a055c1c04c958df2325264bc2050565325618d83970695274e19289d2992710ac3eb87de8f13183c30682390f1210aa648c6cb0e7928a61b383af06b60d7412d8a28991f136c26e893c991b1c2c088897c99170ac41044c89864e0ca41fe432186420c8c3b34c87882e26342fc4c858e061504641c58712cd32063888c7f872e1be439f4c7d8dee15cc39d4c7b85da097263cc11509d226ea4b7c2fd12dd199633286d293071afc35d84c9097e260a63bc08b02f531d603e817a9897012c625813098e71a8c35e4c718b92178a637c69f0c1931b6366861098d71f7c2e5876898d30d0c13a4c6785fe307214dc29b0cd1319617a839907a5318e041817a98c30b744c04c5f91c6260262ec2fb18b706fc1ec4c59836203dc0974c5780a2112262ac1f70da5314e34b873c98a30f9c59a8a808fc31f842b549f7876627da627c05108953136341872c98970bfc05a86be989304941394c47895212bc35c420f8b96083a622c5d30ca217da621c88f11122602620c8fd11b6260261fc39107a930f61a48bc3069530ee0df876c9873175c2fd4c37810600e261ac1af07a930ce13b81f504e930c60db812a985f091c13a4c2d810e1292615c8050d4530a620285fa984f08c43074c2585e60fb2611c2fd1843070c1ec4c1f85fa221a60ec39f073a1e02107c20f0bc9306e0c4812a9827012c6094c19837616b25eec6bf17ba13243c04c1784e2008c13a4c1580a209ca609c1bf0261304625484af0d79303e20084030dd1303625484ad0b55302e022802b04ed302650d8104980f06040c1873e980b2c440e54c03895e12b439d4b4987f22d225eec6bf0d7612fc5ee4bff90f22ffa600c6810fbd2ffe008801b00321ff25fec39107cd2fee34c86f50e752fe633c85c90bc92fde1c886930ea12fd61f883eb07622a025e8c8bb17a12fce3138902979300445e44bf197c21d425f7c39907361db25f6c66b0d552fae0e181b510c52fa6453801b002200644094be793ca22a25f2c61d0c460bb43564be385c61aaa5f0c6930d752f7e26284bb17ad2f7634b87dc97b7109c22149e58dee27925a6c6f516992f663b687d708592f5e2b8857713012f5602581c102612f4e028864d04ed2a5e54b851c979b) (ReplayFast.packedGroup 6 0x21c3f98153139e278443f88831cfa005400789ef150a2e7404382a506fa054c4f089cf16761b743f982c3041639ba73ecb711cf721bc1c58dbc93c30054566830d13c1273e1528a8516761b7400a800f13de2e743f989ce9cf30b241618677041617924e7c0870dbe05ec5bc84f516f6069c165840508220bcc5b8820b1cd639a44e788c0950b0b045424e738582268c0bd4a85950a05ea5e5cd9311812ee639686c70e22179448c4a85802a003c4f782a5058229dc4d18bb90586082c54281a7072239cc1de8bcb1ce321bc4368e6d8716350a5e5ce71179639b2739c1a7072239ca73bc38b142539ce7378e731ceb364c4624e739cde36fc738cbcb118539be43f8daf110139b657c88c094ef087c1e382ca8fe7087c34487f294330bf443e43c78d0e39b2160c2a5002a003c4f7832b010e01f400d89a91272177450c87210336280c1e38a7705de0b0433a4bb9854a005400789ef0656086c5668bb9010e006c2ee8a1914ee066c0544e6d8d12006a5f3cbe7115539ae321864d11dd39a633f85e89537013c54d4e6782ea05e405c808a9ccb03ac5be49ef82b61c8c5c089ee9cc70bfc17b8bd68d5f1c642b8873b0d5e169a730c64b00a22f4c1398a1d0bd2083c17b84090ece1ec412340f181e2035a5bac3ad16e9397e1d4837c9cbb108c4724e5b806a239272cc0830599395e39f82dd0e750abe1d482af06fd395602888a294331c8450c4e5385420b0a728c7231c9f056c1c04b398cde2ce2726c1df00f205ea576c4e915d9392e10a88b49c9315cc63e85a90b561a5c2ae8bce9c8f1e143cb81049c8b0e2c6874e438d960cd2720c6851c7f158c3994e3d8aba2602686c38b06760cd46868de89c77084c10687689c730d9c1ae4b119622072271bc6890bf52b2e19585db04362b2a71ac31b0dfa08ec1a64e3382b605e2718c15b172138be37185f49c5b105c2a1898c9c5718fc35e4e2986d6018c09e4d4f8dfa353a713c04b1a692e8620f8ba09c3f013470f4ba780262e9a649c3f719252ea600a8ba888b3004c22c4e2589c23682645c5dd1915388e01f80410c411a4625984b70c411a36346847b0d21334e2b98cd296b3300c5ac4cf5860233d25a3cc47168d2ece1e58bb2930730444c14d69981a35a2710c38914f12e8601a8ba09c3f14bc54d4de587ea37925efc4ad17bd378e37b8de299e312bc6784bcf89522f3a68ac4ad1a2924ae37f892a99831bfc6604b19895a2c625d3c369174d2f5e2568bd699931bec664499186ca2642649c4ad192506661b281988227004c0894cb786ca32da57cc63715f135d61fa8d7499f71c6467d4c8f87f2323a62fc90518bd2ea61b48ba8973b0cac5ce49a19baa26826cac6531b29339617b8ce491a30cb446844598e46116259ac30d166936ce32b8db29b83195c6e04dd18e0a3742536c70b14d9322e1958c8a90b3026442c4e1d8a823822539c70b14e537be3858dee97631c6c5d84bbf8bb22efa5e6c89117990226250808890e701044394437808210da21ac0410869386e0bd81750106055c4004e19840a097a698c04b008a34c270bc2a106fd385615483849c27030c0354c3181f614946184e11898618d42214e0f8986110a706c23b1a5d382e20482170bcd382636c84f09c0f009c0764e058cfe341224cc49909a936d60d185530b2d11660b0832d002e003424284591b6a0e12701c6350852332666485069c031b5c2fb4dff84a61c246584da9862236a26fec3a7169f0c941ad4b3584422d3a54cc70b1b4d264632a870904a610c44c8862306220c2459a499184a6195454c8990992715cc2b88c9295331b9436b82530caa2a626fac6570be932de6fa8cb7075d32c63298cb0966b1b9459a4433808210ca59ac3af166a02a26fdc0c100da0a4a6fcc325049e0ee41ad4df79b4e0d72613cc2706b537d61f483eb0612355a6f9c6350d3236426f8c5db049a187a6f7c4e9022a14726f6c4c5038a16b26f5c4c50b552a0e0ab81788c5f18bc2e38a829bd3362c6904de7898a11326f2c407081224f26f1c57313ca1b24281419f86be067c1ad4de1871620e26efc7110e75377638f83bd0ea1376e018828c9bb30ca408d4dd78ea21d3c0d185949b93108c6e44dd5807a00fc1af4dd39b4e26fa18ac28f01820c526e8c24f07860d6a6e7c28f005e0a526e6c30d00b6372e110829694b70c9c52d4dc9945a371e37184f49b8b139427a4db998da141a6d9c0610836117a6d3c0d91b4d2a666d9835b052a019c1d74199864a0e9c1ae835b049e092c6dc830b062202a4584819915320aca6e1c69918f91a8637a83990d421cf26e0c061044a0a5a6dfc711169936f633f8a129b772b3c3ac4db99aae0f9a6dbc43108c136d617382b29b6700ec01f82949b630e9c1f44daf8cfe28726d6c5770e7d2db637a8b6c82270ca41d78113015136ae2e3862b0c1d044e089835c9b53019c14b4da78332046a228c61f08a2189a6d2c54309ed368e07480470261368629a84f09b3f161438e875296631c442b38b309b3b0c9c12c835e9b37003c12f4d99864e0ffa060c28f01820a4a6cbc711155129ce1948a729b2b174c112821d07fe188a5e4c85f1791364e1c5836185fa0f4a1acc36106b1364621486f70ae61834363873a9473064451c46258e0e195421886249b1f0144297813094ef0b9c17582088947))) (q (q (ReplayFast.packedGroup 6 0x3442039c7110e6a224412e8ec30292240c0398b4d07222cea12ec843096612d428f8e790a5625cc58d407384ca19dc33f88ff112201cc12e80a704be1c444818b4d17f6063434c86ed08fa11fc23a854f04da0cdc32d838f0bfa2f240ab84230fdd153e1c888430c96099418c86cf0636183c45382d915320d8c1b980ef079204b40258e8680e7210c23e809d08fe11d40738bc902ae1fbc041807284db10e43888b4d17f6063433f88ff0cf61a0c33b847d08fe11d419c8337041a084c1c78bc902ae1fbc20d8d530d321c44376864b119a129c30686d31926153c647897e84bb19fc47f867704ca2d5470084170cb50526448867f11fe19dc421864b120e1bb413288cd094e05243848b550e0e3af4453840511ee25a447480fb00a204b4097844d01d2038c05a831b1d560e7c699834c829319fc47f85d30bfe19ec341864b120e1c4437688cd096611fc25b862717ca08c432888e90a66014413a82ff05ee1ac435b873d0e76112c0c68b19178103c6421864b1d8632d448387110dda0524259847d08fe11d425b88911cee284c45d838f1792055c12e833d1cf20e9c1928b5916761a6434e86970fde240c00f80830e1209b43138be504622a14078827104e60bcc02182cd007217bc34540f18d9a1b3c32588cd094e083410a83330f0e312c3b880f10ee52a1625984b704da189c1188a85065e1b4c26c86e8950b192c13985e500a223fc32888e884db192c2e285d3157223fa12ec47508fa11fc3258843196a241c509838f1792055c73b88bb164222443768265094e029c453897306e20c6c7558391073e0e7459d825d0fde007c7628903150a23dc29580fb069a08cc13686bb0d7e1a5c39c848d191e1412136c2f304da0f9c0d3812e9d8b1c44376864b119a129c11d869917f6183c35d86b90a96173417f848d130132d625a84b716be229c379831b1d560e443ac87030e0223dc65a89029d872244421864b08ea1c7c48386ed06f60ddc38786e10dba099423e847f1d8a0bcc17e8ec3058a22ec33b872f071e2f240ab817101061fbc1f3820906e20cf412c8b590d32240a762c64b0e3e0dec37086dd013a3b141658ec70cfe23fc2fd80350112055c3f78209046209d4028841711d13b1e32584750e3e241c376870f119a129c23e847f0e5e1aec1c786990d3a2f24481815701063a3c3f7823103e609641388275182e229c197804b15220d32762c64b120e1b5436e84b308fe11d433b868b0d761a644818e8f17ca08c43288e8d04e93b0e17982c311213b0646488909d7f0e344b74a85896612d425b8a849d7b029c6228651043e09743484ebb83d20faa54cc35b15320d6275cc36703b60f9a732ce650675359e6b382469d6f318c3f74eb58d922fea759c4e508013ac62e581fa9d5f12cc05384b70dca0cac12e86269d5b081412e4eab9d122a1c47b4ea981de14225aec4b5096e2d72753c10906bd3a9646483849d471b1c3074ea1847209d24a4c38912913a7e113821f0fdd3a7605b89809d370b1474cc2cd0106232273ac4b3096a14d473a4e979bde23da74ac2151a19278617989e09d2708ec1a34e5984423962748c825014a02743f788c904360b125f9c6d50dba12cc25b823104762fca747c4b3096e1b7436a86269d1b014447444ff89fe1842745ce0b146d3a2625984b5096e25441a4834b120608c40778a849d0f129c51e4e79896612d428f852b1cf13a161b3870b1d0704444e9443b8ae627942828503068610ec1394b8d8a7e16e228dc51f0a562e3442181e90a353a0626c84f49cff12d425b871116be241a73ec38b11760d946d84e7991ee39d638589669ce3033c1a64c038722292a5aec39116b92f2e20b845a97732d7c4534b1b8a2a23da569c4b5096e2c6a54bc32301e60d32542c707152d29de23e847f08ea07a40ed88fb0ace2f2251cc19f1bf202a250dc4c30d7104d651c82df02690d3e10a8916868f0d3c362834693df0bcc1e949cf8d9e1b0c1a4459d95a61cfa160ca1b19c5003e00a800f13de0a941608a77139e2dbc542832b1ce22de42ed8bb90412082c16486770c960e442ff816517961c443768e7716422b0c601873d0d3a1a5c73e854b059219dc45988c11cf23414367849306721f743ef87e100521f543e88a4b17ae1674205842f15352f2e4e78b6f05822a1400a832b054a003c4f78a7716f2176c5dc8209041639c416486770c960e440f981651cfa39d45bb893901562f2c6c988b911662274379831b127e237468280cf005230f451b4e7d935239ce0ef817a9ce300547398b7897732de41c889cf16de0b045428015001e27bc1528a77046207f412c82c305e62dc468088c1115a2e761c586f31a392de61608015001e27bc1528b3b173a1b7c5dc81fd16f20b2a5dcc015001e27bc15282c114ee273c2ed8b9d16761b7c5b78b7b06fa054c5dc817a9cdf0e2c44e4bb98daa1b7c3ed861f176e13d422a865c8583005400789ef010e0b045ce4b6f849a2b2a542c015001e27bc1528a7706562a141958015001e27bc1528a7710fe21dc0f982c9058619dc105863f16de220c73b886f177239e42f48bf90d9e124c19c802902f6078c0ed887d106615740718de51ae92dbe5ba8b771ce12a161798b7110de2dbc1c58a1311061c7c1bf89e187220f4a4e7c2a5002a003c4f78a8516762e741be86dd0e3e) (ReplayFast.packedGroup 6 0x1ac43c82530d21098e036828c829302b422640f181e2241c131839707360e64453890704da240c73b89070d0619ec0a48711119a129c5fd83d90e62152c69d4149920e0f2446684a7034e052447d81c51302157456a426381e2241c388806b10f22d34481826d114e1be45098aff0cfe08c413188fe84db01ac43c84b304a61c246588dbd11fd098e3298690829312c425a875f0b7d03c625b84b516be229c078889105f20c04179831b119a129c1368d431286009c18b839516ba2ecc3c0876d0e021c0c47d890311ee18cc131834d03ea2ccc0a442639206009c453806b10f223340538343019e03ec6a78767108623a40f9821100d2098c4c788fe862f009c46684a707aa237457f80cf02fe0c4e0fa876a84db12dc25a8b5f0de6229a12ec6831c7d03c61e484b5096e0f4c1ec839107260e545ae87550dd61d846a180f10293387442140f19286009c18d88cd094e06fc0918b3300e707d41a6406b814a0994325806b01e2229c03988bb05fa0db41c58d9307b228940d3890702922d7442187010e06240c08f823b062604f2039c0f1114e0c6c379806b00e6209425980a5013a12dc448825d04da0e441d6895106923a2446e8907120623dc07f87110e7e1cf407e857909fa1a5c36985c5062e08c4313801f0db63a9218bc0f1114e08cc32588cd094e1da43b88d330fbe0bfc3c3868509821afa136c0f1114e1bcc039864b04ca12cc25a8381136e1b9c75780df1206241c11d86990e220d3439d861301de14045b4425d81e2229c18d86f300e6192c13284b3014e12d425b86dd0dbe1b543878bf30e3e0d3457f890701de0e4428e837d11ee3ab431389030d322fec280861281e301ac039882508fa029404e847f08ea39fc07886dd04ba22ec1d3826d17920e3c39788910cee19fc47f837d1d3e17ec21188c884db097445d8891104a0274052806b074e01cc1be88c9010605e212ec38b05fa0f240788e7f119a129c25884b50e3e241c3af872f0d0619ec1e983d918ca1cc41cd81a70b7e23ec2ae8d1881e303c445d8073064a27346c940f180e608ba035c0cd00e6192c46684a708fa11fc23a825d071e0e2c5e488bb065a2664483871100d623fc33f82151a0a083c39685e517f2124c36781750672078c01488fb0ed2347a035c32d01e201cc4c580ef00d60424453831b11ba0d341c88bf3070101ae23f847d08ea09741968073071622ec4cc890704da0e3c5e4800d04ca02740358175096612c40d381e311f62e6c44585a911d215cc20b845d0a6e23da136c47f08fa11d412e832d071622ec1c78bc900e605d40d38a7703c6210c5cd84e5131613d407784171d1a04ba12ec26d0d06097445d8073065a266448387110a9e03344668e3b062d153e6798073119a129c23e847f08ea1f7c6908d2311f62f240f18174862f01cc196831707220e0436f80f104ba22ec4cc890715aa09b43418cf3119a12cc25384b5066a0cec368831b114e03846f780ef021223dc421852b01d214145be854b0fbd0c5e078825d117601cc1968999120e2b54388826d0d0633cc066864b119a129c39f873d0a961ac43ef8e3b066a0cec13b802116f9097617e83d307220f640c081a7079209b43418cf3019a01cc25884b5065a0e04387871f0e621d7c2df88fb038a157412e426d80e61cbc509870f120e0cb41c0899907220d8445d42618d0615a4399425d8c96233425387df130238ec16c827081e312cc25a86f3114e1bc474b407381e201ca06fc4b5096e1c7c1d6875880e7029423e816301be033423a847f179201cc46684a7096a12dc1c78cf31a4609744838b5f114e0c6c19a8e3b14921a0c3ef425d95aa159c65488fa81e303c403984b3096e0974453831b04c20e445818aff11ba364c7448903046222ec47b83ad11aa241c47d87110e7e13f436985c51c3a189a130c89102ae098445d826d05fa0e2c1ec8907034e1c7c59d8eb684c3224412e88a7063603c40ab864b094e12d425b82610e6a1c7c3ac8b3b0e021fbc481808315f22c0c11d88ff069a3a7c0c48423152600e4189c04304e90986483807303b612c425a826105e60fb43ae85410b75098603981db04ba229c18d81570c96098435f8eb701e2192c46684b3094e12d40f98b3b0dbe1b545f9834d182e09d41a480ef0162147418b426184ba229c18d80f102ae01cc3258265119a209425984a7014e029404e84b50cee19fc47f8e9f062623243f781f306562cec2eb82090dbe1b545f98261069a305c13a8349188a03bc474851d009e0c5e47b8c1d01fa1d9a189c2650106108c2fe85fb0072174c56f425d82ae12d425b8b5f120e09b41d3825c84db099441280a7014a027445d83171cee19dc33f88ff11223a7c74d425d896e12d45af8907064a39fc19e80f102ae01cc3258265119a129c053809d0792076c1b383eb07ce1d7417983130b362e7c08888f704ba240c34c8b4d17f62d6435e818d0af21a0c33d84730eca1f1c3f383a1011a0b6466684ca84bb1c241ad82591d6d03c625a84b70dda1bcc5dc890680e7192c42188cd094e11f423f847500e603c4448820b0292241c3768b2114260e3c5e481571d3e23fc6c68e691682083c59f849301d21d9c6ba8e6117a6319c75541498e3e32d2039c84302923b0c0398cb5120d0526448867f11fe11f423f847504163a7c0ab8bc9071e)) (q (ReplayFast.packedGroup 6 0x314656b8b71182231424efc32513bd314637888bd0b0e1bbc46186eb0a6a259c2138431116e014432786910891312e4a6890a98231bcc37786c505fa192c608838b1b260f6419b8c5d066a0604094820d04ea0b646b34c4587160cda5fac2311a052b5e36086c515ae21bc43b887110fa0e2c5fa887f18330cdc07480e31a1a356c6f44bf58de221ec27086f310da1bbc4408b710dd62ea62e98bca95af1b0c5d48ad711820854323882495af2ea43628ad712220e2c4a64ad78d821b1429881c317ea0e2c56b80e9183201441ec82fb05ea0f5419a812f181a0854106818911b62cca60cc8ef118e239c74a4bf58de21b0454e88f511a63a544854ba98de61bc43778b710dd62ea45f9c91311562fcc4844ba98de61bc43778b710dd62ea446188bd113a2fce2e98be589c22f2e38f8b9a88b7138420b86510a6e10c4230845b1986384a5d4c1c317512ee600d87f097530e2c53249658d8219442e9896513fd2e9e2e98b9a974b2de400e4b9b864a1ba25bcc42315552dc637688830dda2de45b84b8d8dda2de63788e25121d2dc637688c5120a238c09086c5122a2e540e18b6916e223cc028812f1b462a9c1ec833518ba0f5417a820d03122cca5b8c6ed0de214dc4874b698dda1bc44f6890e96bb00f40208518832f065c4d84b51844622625a0c189025d2ca60c68cd896470b4c5994b1b841629da584c23115fb0e441ac4aef9b4e0e02570c0dd0ab52b7e3608a3a95b323c4294890c95a72c144354ab98846201a557c32d00392a164988580950316b42a5858094ef19dc2fb4a6585fa0f6251ccd6907a928a627084b680d701ac51c413580d604d24c8c06b1321266e035899a940701ac5bc43c780d60f1a007c06b001d06660358198822701ac08949d780d632da4e8c06b19a127360358d56939701ac51449a980d631424d1c06b17e900460358010803301ac00c49a180d62c8a4c7c06b174d25fe0358a8092f301ac594497780d62ea24b0c06b16e1254e0358b08803701ac00d493b80d62e921d7c06b075d24e603589a2926f01ac570490780d624e2481c06b13ad23fe0358afc91f701ac4e848f780d62682474c06b155d23560358960919b01ac4a948c980d6272a45dc06b1405229e03589a8815301ac054489180d624da43ccc8912ed217e1c588c2882b018420a8db690870854412c67f0bc91fbe1c588868f8f1a243e347e7883e13da3e3c227084217f23b5c38f07162152348c40509ed19a66ca8a4c8a9f0884148803109ed146e32985d31b2a28b46fd44c185d21ab225bc537124112d63628aee8967190c2f244b18b5212342d544a7864a0d7a23fc97902dd11f62148e1088eb0c0462d42898d2e19a2136c0b10d7903c60e2830107b1037e2648c18814f076c5d140a58dbe0dfa04ec3651bf901ae136806b120e03c445d847d014a11fc25a8475096e037c38f8b5f075a1b6c64c8b75094e029c1b581db12aa02741f38ba305121a3c70040a7894e01ac483826d01e222ec06f86db16ea1c7c1d68c99014e027607888bb08fa2094052809d08fe11d4345889106163a62053c825014a0274760806b120e1c0c36c80a708fa12cc2588db30846151c27944a780d6241c07888bb01be1c04481820b0ed636bc47f431781c603a43b8426d814e23ec035890701e222ec23e809d096a12dc42f856701be2d7c36c88a7071e350c399820b0cee13d4448808914c9029e035890701e222ec3ad806b120e03c456988ba80d7029c035831711d209b448184c113da23da18bc47d096612c432b8bca80d7029c39a806b0eba14d429f88f711d213043e340a78e6a01ac3ae80f1117611f423f847511fe1a2c33f8a13071e224442f830b03c605ec0418ac91d2101ae38880f1117611f403588cd094e146c47b854f11fe029c1b583651086229c18b851f0a6a14dc47d88e90986192413689030d3227f45fd8b4d0d7a1a0c33d85770ae20e743dc87df009a07043e8844d1b46103a18bc8a70636138437684b3096a145428980ef12e60d2c08cc391136d029e28d88f70a9e23fc38880f1117611f418b80a70e0e240c5a683910d220fa2053c8a70636138437680f1117611f425980a7014a027423f84b512ce147429c853701de25cc08c800d002e01b41a5834d0ed60e44118837d051a0c2c15943178a3623dc2a788ff0e2203c445d84b3096a1c2c73a831712ce23ec29b88e9098609b44818699169a1af41c882f307d11f1e13689028a9f1c4407888bb08fa153c4538a3b1cfa1a4618588908a9f18fc33f851b11ee1384376871101e222ec23e806b094e1cbc1c7889110be0c2c49d854f12061a642e38b4d0d721aec497839f16a1153e18d833d0966029425a87070a3a03bc4b9811911ba0d3406d839104623a3c1c0451b8dda1c4407888bb08fa233428d854f120609b447f8a3b071e224442f830b127639f442188a701f623741c8839f073a0fb449a81a71c9223ea136c6ed0e2211f425984b70ba6194c30e8a2d04da1a4436a88a7046209343f7876b1c0219dc397838f15fe217c1c88c988ed711f411188908a3713e4078851b1175153e26088e90d321c4425884b518fa2e3447d44c18d3218cc376871101e222ec23e85270852380c3098b4d01de08c41a18391114e0d941ac40f1871603c223ec06b10f10c5e25984b70c5218cc56c890284db) (q (ReplayFast.packedGroup 6 0x1b1419a4ba98e3e0aea5cbcdd5126e23ea4e4c24b139101e6112807900712d761c886930ada1d52596c2dd1c792a8e02c8146932301944c84a6380ca02a24c8c1d9028d1b0e17e8cba8a9f01741b4825306b20d7c3618939027910563298a2c86a301740a142bb958222ea04ec6eb057602741a886ef0de6153c3ad841514e222bc2c383b306ca1d4c3aa86e10e36298a20ac6f30dd60aec1a8854f013a1d6c09089910b0e105459686c5096e2a8c4294b2d8eb6161c20a838f110a214c1d6830b126927c61c7885293231d6c37589f11601146e1b2825314e6264428d4a639ba21aaa4f8c25307660d9420a835906b6162c6ec44b78a6a078c5b2441584a60ecc1b28b2d0ea50d4620a86ef096e245c1a88ade896f105404e8a6314e2161c375853509c2259c25b8434882b105404e8e251601253e31388730c3d10561a882bb04a6105437886c11999210e35285d90c4d153e37686f1121e1056712809c86a30d44377885e86a30d443798e6e86a3027415d86ed0dd62a9c38f88430ed61fbc29a84e116ba161c29a896709c210541298b85022a045c2a78759078624dc1a88891061a2cd42dd83ff018627c22a7c6a90c2e02a4448830d0b76153c06183ff04360a42421c6f1071622f2288c94f0519027604e86ef0576144437988af0dd6210c0ccc365033200fc6fe4a718dde1bc4486409d8a221bcc538809d115529c6379851114e20aec6be809d10a6270e40c89c3110a0c2c110808305860a844e6817a96371b04362833516361cba4e1c8850e3e0eb45b78c991025027615d86eb0139143e28784f08d871b9412986231b9e2b5a04ec2530139144653882bb0dd61bbc37886f30a22230c45e889d09c2105445b8ba9118222fc32286f3113a1bac3b0867f09861ae43498ddc8a231bbc28889130a62070c361474b8e362e0a361c6f10dde243448088df07161b0451d891714521b0c478474980861122288c38b0de604843608511172e22ac44f88a5038628ec456896511461b0e44583d90ac6157467a8b2907a9189651d89108a231bac15d8a7119a2094c270838b0d82189451d85111221189637582bb082a13841c582650dda1b140e1862518b60cdc1ec80e901c60f5436184f48c4b0aec12984e10dd6144632985d3196232dc30f86e10e361c743a5845b06c614444e1441584a6138429b8c79086219543128b5d0a26188c5df858d0e921b942ed8c0f082a0042668c38b0de20aec3608b0104a633366668a3b1215113e278844f09e933363758965086632c265bc2530ca6174c6588dc915ae1ba2361c40505a6070c2988c0d0de61bc418086c3031a1e143fd87970b0204142a5812f14ea256a361c6c319b216ac47786b70bc532d6249844299530ef4192836298b7192431f88ee9833094c56b8cb0974f093c05441f182ea05e40c980b903e129c615d86eb14e2298c129809d0dda245437688c507162e9c48c890511c61b043628c18974f1bb453185d30dd60aec53882530ca6187c65886f1121e13845168ad70dd219c45d3836317cb0bbc3564ba78dda1bc448784e10dd6298c2e98a710576094c6588653145a2b5c374861f0ce204546ca85f9171b1c8c22d4ad78652366215dc6ed15ae0aec44186f10de621ec43683b3171a1d6c4ec4b8d8dda0aec56b887d1afa213c44186f310da0ecc435871f19320c941178153001e27e43fe8b2f1c9a02a2544c6eb17c912d6217844285772b5c15d8b8d0eb612d41d983b50de62c0440c8587119a14d42de44b595ae0aec5c68a890eb612d44ecc9f30a6a2eda25ac6f30de21bbc3ad86eb1b3e2c04469890d1216314410a8bbd096a039c071886103c627645d388ea98a31c6c62d4ba78cfe3982544cba70e3e2a225f9c53508b62a92544cad705762e9c54483b318a22c02544c6f10dde1d6c37686eb13e61d4c3a88b01121a2fcc2c586a9083a32a429f85b111d62a2407384f5196a2182544cb01064a2a22654c4ef19521b9c59788cc98a31d6c6284cb58dce2cbc054807f02f532a62e184ef099e1b9c59780a893b314fc4ec4ba7857632a45d34a8980a2193c3758a5301de0fb41b182f3151132a636f86ed19512bc60738af099531bc46d0890e971b2e3415d4c51875a27ca5f9c75b0de21bbc3758b01121a0ecc4d88d9f0d4a2ef60088019003620325cac0190022006c00e4ab187fa17e215dcb950e3e0aea421c9131afa219a15dc2bb156224445de884295630aec3778ab1122e191c4214ab18a620aec5ca86f10c96210c48584e1156231444774ab18de6192c42188ad0de2242c270853718f2330c401832715610aee5ca86f30de21bbc37582bb17e5116e211841d090e006400d83fc857714c437886ef057624342708c51096e23c215dc531172a1bcc09085d30576116c58088a309c2314222dc5310c961bc43758be5024223ac2a3805109861a4422642bb8ba61bc422d8a310ca22c044ff82bb1125319e00c801b0022202a62dc6a513612e5637886ed02421b0c48a8b95121e138462d8919042a191c67b85e698b71bb4378890f09c2298c090845b11e63146028864f098633dc22648438d86210a5d3c6ed0dd629c453186f1121e13845d34c118bae1ba25b8c41d0d1217f215dc2bb16ed2b5e5b88ad70de2389443d4b718de21bbc56b8b710dd6314428f85331822230c45e8d6f116d) (ReplayFast.packedGroup 6 0x20bc1b482530e120c944b2806b11362b2c0a649c38222270c6ec81b3187d32965b289c3194927962b982530e12279439d83910d260d6c372894e994b1c241298a6b086632c41b4851f02420c94253835b02720e4462d83d316360bcc146820b066a0cec36586cf063a0c7c4f288eb1d16242a535c36904a61c24034865513820a5410582f3066a0f4c18c8a6a9387147c1b482530bfe13e4088853d14e637644fd839107a60f540d381c5027a010c02e89c30fe1053659a8800827704ec46288bf029a2da65988854838f06ec6f5414d829a04ec45f88c510de147c45988b90e120cf409081650a72150c21988bd116e15cc0e385ab098a31842828c7903122da44f24c7981a61e5c3c287111cad318636884dd066e0cd4109820d146d2da638888c4838f193c2b988b311722da40e3817f1ab2301a0e3c1c716252da60598b690d2632ea0e3c08d1cae071c36586c90f460cdc19a8505019e38ea0a6c76b027614e40a64b698166013c13b8275042a08c446085d30c4d053645f88c50e122a243f740d7829a035a09dc51f0276245447c88d710fa150c1c58c6516d2312e4318bd917ea30665fb83d907aa300e17d8bee97ef06ac0dc876c97eb38ec56f4bd9863e357a5b4c87d02422da450c83d896d3059448a8c6511da193c47c87111cee301c33b8b1105f6013c05a8277089a082c10a84051222174c2fd413b8a8604ea5b2c39b1949034e671810101a60cda597c4ab17b12c6e1fb8de311a504ee19e813b16352cb62b3838d15a92c6e28f876b1636241444188f310d206f44ab856714f20f540c68ded05ea28fa58dcb1b1b2e213a58dcadb10b6215c42e8a6095bf399419a4adb837a2992538c55d0ac6267e3308bf482771c2409d88830a722a24435413b94e2226c4b2800f1002020c5608e1b02f204ec4cf4a718e120e2c29c8a7115132594192800f15822a2445d86df0e421c8c27a83fd083e0042544c03d001600fc4068c0306c529c64468889111e298656a855d0ac62fda4fdc7091b3927c6042817a9387192426182f91b9d267e0a98709064a375445d80a906ee096c1ad499389c638c24b2c325021227ea362c70904b60ee41b146c182f6186e09d81d911ed146e017803708bd027628d8a71013a1bbc6ab884a8a371bcc28d8b690c3621b44b288ad0d8a1b0433f872f138627c24b2c6f316d2146c04e88370c3621b436288190ca6174c56d8d6f075a2e8c44246c58de6146c4b286c511592596379851b1cde2b7a362c6f30a3639bc30d886d0ba6194c58d451b8d8a2da4376809d0d821bac4cf825312ca0ecc1b28359164e044428d8849132628ea4b2c99f0d8a298408889651bb1298604e86c11bc2298451d884894c32cbc544499f8d8a186c04e8d5710651b165b483bd013a1bc4362884492cb0ef45b444158dca105460c48798a722a9215dc84f057621aa362c6f10c3621ec129836916d21bac6ec8b2714b60424086880d1a1a2cd4449461b90f2186c5b486c50de6027458088370a7607a45b248798c362da41d9809d0de21b143ad887906ce3aea43cc75b0766276442246c5965a1b146ab8b008d8b2cb430d8b6907660d9c59386c502220d644cf82310c9604f40218a6104e91b165b4871f0de21b0462586c50c362da451d890b0ba624241d98b2d06ce2c9c37589650866224c19a87310416159c43c88611cc2076c75c817502aa25fa625cb2d0de2186c5b483b306ce2c9c62586eb1d05312e1c788611126076c49d4b2d965a2cbe38f8b68965b02743768b690c361bcc41b89930d8228ec4248a898ba6027437988370de2211437584e10dd20ca4193897b1079264e1d9838f106220d438f8325001e367c597883d1c9a22ea4a2c0110036354a30dc9450c362cb44a2861b0de60274544899297ef29941b080f10d8633cc0d98c609513174c544894497eb03c44c04b2d8a7202745fa49938a7220da4a2c61b0de2027442285410de222f41c5890911a623d404e88450c361b042a188eb14ca1cbc0d981c50cf61a0c1b08731165a1b0a15dc325165e0aea30dcb690de61bc43758e1317ee251445e861b113925165fb89ed1289186e2c381111326145437386df077a186a4a2c38b0de21b14625838b0de22c045b486eb0ba625942198c790416224c4a2871b0e3a39824a2c5d310f239842c284e31ba21ba419383291289398622d8e37177921e62e988430d0e00fc12c85fb084621e44064bf797ee1bc471f4bf793da2fdc70986f1121608545808b690de21bb436283350712218444983bd064a2cbc5d4405980b239260ec813e97ef1bc45fb8e3f93da22f25fbc9ed17ed38f617e8e2097ef1bac3788b690716242417e876112ca23ac2788d930dbe2fdc65d4bf590920274379883704ca0dcc41c8b690dd60ef41928bf506b5384e04e86f113da2112544ca8916d13806110889a933f0d9c6b7825b133d2da637686f1121e0274426853916d1153e1b482530a9e32c456b835e9bb30da412983589ba3108c2794dcf9782112a587c71b161d36de38e858d0eb136860f281d3026e02a412d83589b3f1c7c64c4d998846089c2fd4d6f83ca074c054406580ca051a6abc53913d9354e00c883c9a9f0e4c17c83d29a3307640544d118022006400d88029a1b094c1b48b9701521b94681c6a9129d33461028674999b1c7422d4c798716))))) (q (q (q (ReplayFast.packedGroup 6 0x2a24585461b8cde2ef212fc13904be1dac56d861b15ca218230dc70b0c7625f4213861a93cf10d4270844e91d310646d2425f8bfe04e4568813b1c122a2209dc00f064a1c2c09d88e906c6097c10248e98e160eec4f3804111d12b465688b0b91262b962b98d9c95a31c2c2708ad11b3929b617d876c840b0c94102425f84be1b7c39180a30b2e145a4f3c3bb077202a45318e488c371a64385860d0c261b1c1188b4d0e760e442b68ae506c504ee088870b086a29b447485150dce028c04c81cd1b6a04fc1b18d9b00dd04e65ef88c5122a04ec30d8539121e246c28f854311e60b0428f891b0a8623cc2148ac50c7220bc1b480ef0212043409c85090a0e33242ba86cd0c2208c44f38e011cf1279e48d88f3085218e448288e3051a0a4c17986590986260c70886950bbe338424a8b0b1aa10b06214863911c60da419e812113ce21a40de838917b20f541c883590462184436786cd0b9e0cdc281850701d615d416049e7905e279a73fc4dd019e141a73ec1f50c2139e6400889b1ceb086c1468305061a02a2732c80112ee226a730c221186d381e1c488609a73093c1464bdf97be22fc09d89130c3634e407781110a86242428f88ed0c7210a434c8cc89a73244c29c85431212147c46b88f906d2099419e88ed0c7210a469c886307122f6458485790af6381c70d83d507a6069c0dc813d0086112c224848b0056285c3088d65176b07d45da4e1b87221ce467583589c270eec4d24e0787122f6419d833501d61b2c367831d0d4218446f5c7670f62090a69cc82913cd2f7e5ef8d390ae614e445e4d3997be04ec461851f1bd603bc08888bd0a8634e445b4deb97be04ec461861b06d2147c29c88bd0a8622dc31c84291613140c36486cd0e7e2c243084c0380ba374409e81cd0151279e1b48dd113ba279c1dd80a897bf04ec28f81210a862f7c07781110abe12b42b885770ae6234c388838b0e5e2b542d08d3b07b1157e2af81651abe300c480885f14e31c4456a8ddf14262d9472b8a709807357c60185050a121b4436484dd09561cec34f838b1a420cd419b878f1c0d300e47a88eb0e220e2c56a8ddf0d422d942b1855d0d3e26040e28dea97bf186c09d851f0a72287c5ef838b15aa16841ea839113cd287e601855f143e2cb44334a1f86d2277419e8121143e1dac5b280d30f2a0da46f18391134a2c9c467805d027a069c60685ab07b202dc5f74c0393ce0e4456149e786d237444f38ba68abf157c4788867037a33622afcd5f0abe141428486c909b612ac601873f0e761a840de838907361a7c1ec85ab09623a722afc8eb10c206f41c481c716ca0f541cc855e940f0e6405b8c01140e26025efc5730ae212b41b4851f0a72243446988eb10c218e40de838917b20f541c883990e720d64118860f0d9e173419b8bdf01d616b42b28a16943f357c009898f020e069c0548c0d015612c450f839b073230045fd455f896230344308c010ee6157c39d869f0fc9287e1ea8389143e21826f1c6990e81233e20088ce9ba3018c0ec813c9a33073468c4d919bf202a2625c97711252e9e5938ba706b130fe2d083d493870c941bf835b12bf0b9470c461b8276186c46288bf16621c4446188b31172147c19e81210a7222f42b98a4b18fa395c360869f0ac615743ee87c10a860e8461f88b68d83395c2d485a7180e02d4589461b8276257c48a891311f2235c43e838b0e221a84625851f071621f4489882911ae04840b28895064a003c30d890918c2150c4768965158210a400e88bb0a0e020c36a80ef0d81186e1928913122a1c4435088f909f21c2c088853d0ffe186c21a839113861b7c28e8a39941a05d24afc13b12be147c3b58d9111c6220c43481bd0ace29e45ec8bf5147136466c88b31109d364629c8a950ae62cc46ce886692bf04ec28f833d0242257c441888110ee21c41c58b650e2214e42a1887b10ea15cc63e84290d3e14246accd210f2a034a4afc51f02ca04ec19e81210a72257c4718905154e246c487863b18c2150c47984290a06141c54d857501a61e5c3c282f504720f4c530c2dd0c25257e09d85390a86257c53084af120223d46c888e694c3048428f813b02ca150c6af8d591b9e23c442f8a609b9f36742b98965001e20345448ac100161b5445d4d9d8e222fea6acc38b113235646afc3f707f2234c2b985029ab3224c446857318c235126a9c797020105ce0e681729a1b15d42844ce39136334e0078e1a98330e245ec8bf518ca3062652c0ad162130fe0c48d38840b08144e14c0390ce2b2e214885a952b23d44698861037a0e245ec8a7907aa2fd46014a638076298a4f2c2fd0c96334a102c363040a0dfa4e1c36306fe0b9412f414d85de253a09dc51f02760da40a688c5117e14e4494c8bd0ae6094c38489e4829b04ec1298709029a23e446b892910c62b9c1b48325094e0d6c09c839107aa0f4c17982f9051a2fdc1058ade9253053409d882906d2094c384832512ca01ac44a8acb166a00720a6c13b029a0da412987090a3e2b9c4e18a6b086632c461f88e310d2243c4798919037a19141ec83d51252336407882f905e60e4468a8dd917f204e454a4c3f8e12094c1b48ca5037a2d3e1ea8391169d2b9e1b482530e120e244288325094e2b2c6ea806b02122cd440349e593ca1b2457384a6829b059409d838b194a) (ReplayFast.packedGroup 6 0x15cc7378bde924b14145b28c7891ef116c27a4425806a10923a4c38b1a39189624b85e88a23056c0ba441b8c4618740fe8c7a85f702d458842c181662b4209dc6d30e6e183a09cc15719321b7c07041358c161d0202fc6990d85016602c805f06d2231448a813b10d206f41c481350e12094c1ec82f307aa0e446ec8a5b06b60424400831900ba144209ac059118a04e402f813b122a0b044f3843700d20da44178143028e35ac08481ef018e117420c889b026a2002160c91b11e610d46c1890f0a5a10a416080ef1b36141a09dc059118a04e402f882f154e04ec384825314e623dc0848a6b086632c448c889b05f601745b7880085f70da40a381d9124a1c3c51d413b82ca24541b4882f1236279c4878b8f027623cc03489911612051c6b580a9034e093c1ec82f3051a226c10d8221100104ee47181210c7210a416080ef0a0e1b4436684dd066e0cd430880d3804e07d451b405f80b2220c462805f0276034c434413b9c7a2452069c059027227b455380d3087233f448c8647042a358419a833b0bce179418e831f00520d52069c13900b22a9c0b288e3024223cc219864f01a6246410a8d61066a0cec705831d063e28da069c82f11361d2427b84f108463aca02fc059118a24544418139123604ec5c7890f01a6010c4fd88f300be106c02c891b1136238c09c812102ca2a9c312882f082e0bea4fdc63b08521124202813909ed034e02c88c5122a034c20dce3d10d1034e06980591236226c471813902420594553841b0c4b246410a89af066a0cec18e831f19b9106e417841708360bee27984e50c4904ee4418915120a226c471870b0222138428b8a0d027621a40de838907b20f5454a82fb05ea0e443b6817d0b2e1c8c192838706c60a8470c413b822204ec44d40d380b2231448a891b0c76241447188f3086a14b46c1890f08522a6c0698869037a0e241ec83d5152a0bd43b6857503121422069c059067a2454482882f11c604e40908165154e318428185070aea03bc069813f0f2e07340ec8785059e02a2492c82f11751d262e98709064e096410f82090c4e0a7c15386ac8837106c359c227186d18960078400829b183c3638bfa826b092c73a405980b204e409a862514e605341298709117e0da43598ae719422d3a359c7090d650536129870910520da402e80630e920424086801d0152053452d47498e1227ec1af832900391ace4148d968c4b04d445f805902721c441c586b313ce10dc4928069191a1892359c8bf00b204e41c5871112260da44f3890909ee101435988ed082e1892359c63908521d2435949299d6a1412359c9d1085218e435980ef19921ce465083d48d67386c5138144826b01641b48139026a24a4461871100b204e44f38a06826b016409c813514e60da4129870907162b545a785a113b6377c2afc693129d04d602c8139026a2c2c2af85231c0e2b6a2afc1211b2215cc3598069143e03bc2af46b39b2215cc3b5836917ea03bc28286c918fa051c0d383d90d6616aa6c8cb3110c12c2e09c8e0900b20da409c8b0b11ee04346cb80631b21365e47b810d06d2051c0ec8d9091ef0da40a181411ba2017447b86e7191213ca09ac13500b124a653988bd0a4624a209ac36902721c2c09a89870869270612987090ca636544e0414d8bb60532539c2530e120da4088813514e626cc1a883fe93cf0da44f34d5980d2323620b865708c12fd61b4814296d300ec0a1498786d201a40888986961700f401f84a6961304240a149d18c7210a44e84a719be61fc24e8cea91611097e26c8502826b04444e84059826a29c412f886f00b22da2544c1890a090166461870902721c4402c8a89110d01664b283250e12206c45c833d022225f42708c8d0d8a109c28b88b70ada14b4327873f1cae2a6c1c88a3d19b605f41ff805901512b5e6a6827494e32c2c438887715ae21ec2b9838b14e12e563cb80d2965b05941c68ada96172cb419e8121161613e42b985231abe2e5442e876b17bd2e56585825f02420cf45fa8b950e1213e45444b95867a04841c58b6509f2148c6af8573111e1c4473b8b951bbd2fd627c85231abe15cc480885f17bf1c4473b8ddf16ca2e5663086611ab21412585c139161627b44304b0b84be2b5c486870917bd2b5e09c89ec86ef35842f3417382a605ca12fc25f026b22fc43e88d711f230644318895064a20a473b8677158222ec36a87210e462e54043817902f60dec1bb813505912a565ec8bf493cf1c2c08889d11c92050c56b843484bf279c09c825f064a392454a887b10e221dc1c58db495b7365c4304a9582720c947248b0b152a148c4308e0715b52a566af8a950ed62b6c42e8db4961704e41928e491b9e2c2a73cc6771a092b5e02f8ad69c931c2c0888143028202fc47b4e018ae6141212fc25f13cf2cc438885ff027221544f38a079b8622f24f3c1110276221a1aac4951ae9097e12f887110ee17fc09c8355109e0e24503887b0222279a503c1bd0ae6148c1ec8b6507aa16ac2588927140d279e38589e712f90d5612f887110ee04e41c58db510f604441aa4db58e2215cc2918ad50ac615743508ddf16ca1a7c4c081c507b22b4605b85aa86ab17fc09d886a84bf048412f80ef02220d54568876b15b6215c43085730a4631842824d9d883200e26cdc4d909e12f7e544889295a3)) (q (ReplayFast.packedGroup 6 0x32464168ac10151060e1ea83d30166060a189c333062529ae37e8a6a8a9f1c242a7406b864a01aa318c6fd0c612e5e3828b9682df0e240b749fb8de227ea0ddc09d0375167637d859c93532c9c4d442fb89520bea0a6c6f502991b0637a86c098d70fec6354c818e1232da63fc3671b41153e329854e80d737540354c038df6380a513c00b180518c63188a2698f7005473a4139865a04e25cbc369172d01e602d807898f302745504a01864a2802636c543198518be37d862e882b1b6c20a4bcb8e0a2f2a575c65315d531860f28e288fe7175c3f948dd813a237257fc09d15fd247e385891e8d8b0c943624c3f8e0636da61dc7051951277e38289de961f1c0458748438e02210a212c4a108490b961728eac986f1b2c19b4c2f863e0cda5fac64b04e92f9e35d86bd091e132a0dcc1b907b12f7e0da8cd6977319dc35d4bb586420d2a536cc9507aa250c5368d42972b0c140544af38ca62bca5c7c7b304852d3e00c801117712d26541808714e5060e0c18b10968f06bc61d4b2d986630ba58dc3f507f6178a56dc723193129ee028827494e729cc390801894db05fc1894a1f80c6051a501c7110e7927ee31384270a0d27961fb83fb0c1913ae3848a7a83e3055c0f88a8301c2021c36f84eb14e5267e2eb87f4923f13a408a8516921319f43964829888a113431c842e8fff1c8c0ad8b8107011fb616c860e8efb1dec3f647499a9a04ba38ccb7d09be1b4a359c7d1081518962ea85f68abf1d9c3bb805689fb02bc0118b3281a71c642b8873e80ef124c312405981a6231402c88b1154e245403b891909fa158c2ae890511c6329c6c58cf51a3513f603b8919122a2414471874906360cdc6538d430e621ccc6c583130e2a1a1427e40778abe220c18d8915120a238c3be833700ee159c4348ca71a860c4c1c8889b0d661e7e36f87230e4223da3bec9150a3e2e3c29684e1124223ca03bc90511c62b1c6538d430e621c3c38a889b06260e441c986b310d206f45ec807707b11ace0078c9910021a8602e84230d650c4e01388dd019e0c4a2afc55f122a048435047498a3e27b45c746a18aba158c2b3831b11c60cdc68b8749194e350c1c9820d0426317c51b871301a21b4c331872e8abf245448288e31a2e1d2465383930e621ccc3c087130e2a1a0c3ee44fd8fba346c1c983cf13ca1e02189c3d307aa2bfc05982d1062505be1ec8a9514d9034e06988bf00b222ac0b3838b02de1a84489831b0e220e5c41488dd158603bc3be890909fa1b4c2e28e090abd1df627089bb143d1a8647c838b0e220e5c3be88dd15861a8427e87fe8abf0e5c693873d0462157a3bec31b072e1b4c69386070e791b0634c8cd48923086c126829082df0c6c1cb85391212237469380fd01fe0cdc1e983d51a86009c16880b31769034e02c80d3113a059c388881b117204843be879f0ae6148c598885514961b041c885630aba2edc27b816f0832221c5018c9907f905be2918a4b073e0e4438885731cae31f4598885509f222dc219816f1186221c5b784908f3f38fc3bec711103622e4090851f0a72150c59888bd116e10cc42a85730d82292c6ef8e570ac615741c8839f02de221c007877d09ea12464618693116622e4202879f118219142488bcf130205260a485aa8f3f108c32985d3101e187436a8c988efb1394276840100ba3982248c645141d05be31c84290a12140c1a18c6c82db1dc43c140d380b2034c090816d07162b6a0b6c91f02d9034e02c89ed0a72147c090816d0716034a0b6c89f114a39bc454871115aa27ec2b1855d07360e6463e899f1425034e1cb831b066e2c6c6938c951292350c06780d280ef16b405b87850efe1e7c3be814f02da05bc075849100ed27ee5b288a90ae622945f3874107a61b2416a82c10a0a1e145ca49e5816e16b2492c3051ca5059e0b388bf10fa01644fd88aa8b3b148431e84291a9510ee2b985211b1106ee2ce88dc82cf249402c889d116622e44f2843b10aa1c442b389ed117a15cc2918ad51642292c63e8e570b52169c1cf86610376059c247898109b6154221dc059124a21bc44e89e513da22f427b8405024222e438885730a460594360843b082e2304323821515ea2c2e39585e89613003c37386df09c61394200837f0fce0aa40084ae78e222d220cdc37f03360e12568c9631025287e1a58caf158524964f2805915a2287c4fd8121114a39bc27888a9123e345c26c857312492b6e388839715aa30fc63f4ad193ca27b20a6c6990299066e0cd8162928f0cb44a34a73865a055c70a801894d708ec31d861312b2109c6654a2784762daa503cc910691279e60b805493cb01644f389e5115621f445f8863072e0e341b049e58a72150c4f3851f13ca215445e88b70ae6159c6c449e580b2279c29c89e50a3e289c5038b2c944f06f4454857312ad279628f8853109e217442b8861072e27924f3c05913ce22ac43e89fb117d279e2a185390a3e01644f3889d10de22f421dc8b70c9e292c09088b90ae6059438886c1073e395c6ef831b144e230457a82150e5617a42f286cd0875289e2ae8563116e193c45988b90bbe130c6788697144e013c3b2872b089a1f3419b8029081d289e2618b4693cf14e402c89e7143f21b4503887a93cf059429c89fb13cd281e2b98c8093f70e5c3a449e78a3e048444f88a51152) (ReplayFast.packedGroup 6 0x7c44b280e100b222740778d9f15770e4446e4ab3801e206c783879f1cf2108c468880f02ae2c02504c4cd1859224645088c11412206c4438bd1034e07844488f091566147c29f8535116e22f43cf805113f22aec0974f09910e206c007879f13f2227418d8335041639e421188d1101e055c4644e7989ea1b8c2718ef30bf5354e0718c2e941320e42cd8a0917a33c1c4434bc59e0e1fba450c887114220e47838887001e206c5e288d1101e055c5418e151d5e2324043872317a12f160d38647042a19fc2f285e90d8e101439684f70a3e0854323801f1b1a22e445980770cfe083c2f28a1d0bd21d9c6ba8c6b080a1ec40288bd30aba13dc139812f05a222fc29a8bc5048d228604e8647110e003c40d8f0703ba346402c83bf05421c7c6cf837d06fe203c0ad86e7001e177c13288e51aa6101420f8e7911413c1e007817b02ea020c0ab880e9e0b01a432a829298eb078463a4e838a9a1b4a450c00f14e62284741880e9aff1ccc39887131a4635fa781c2f705fe1e12780c4e902161462024ca9b13021e0425d87670092112a657c3f107d20794453434989ba136c6478de5195d040e1a683490312040a359c02b0d653bfe6a7826103720e5476e41b999e6348c130898119ea06e277ec98506f93bee1c5881a9ac3345c32b8d59145a08741ff44ef890e006c008801907fa10042774929804e0ccc59946f78dee24a2559c81b0fde1dac27b800f1ac213c4272880f19ae020c0188b0d127205ea1afc6e709b22acc1af4ef98d3608e43094ef7809e3bd617f82749de71a243438bd09a6b013469a4c3181ce30c2749c63d14f534c60568c049a5b08ec7498631069a0b746984b5d81f634b46648b5d0a112e363908b8c9de3099c1a64eef85fe0bdc4c049098e262422776c71f06fe0ba43a84eeb8e221bb439e83d30d62284a759c5d314622484516821d1d653ba62b9850894db0e5c5364ee7953226da74ec7051d393b96007808700fa020c45388cf11a23b8e72889a09dc31aec35f869b05f5117e22f84b90d793b7e39985630fbd368634a8da09dbb348c1e983d5035633d272fc9cd0542397a76dcdc70bf53b6631f8e689a9b14fc0f18d4c9daf0ac41bf4ed58cfe33b2769c4e31241390e3448687003129163588a4499db390c3974c7b8a0a140c07f8b2e8ff71cec3a082d3180116061258c7a891f070c29885a9031a30343c287fb0b5a1604378838b0f0a1f143998731091e1c4c4c083a501f63b12542c1c30a620e342b38ad518420b4c69187330e6233b42d68c0d091e1b24389818d016e26043c28a3f07ee1fec5424ed18e023b425b4c03d16d13b4632e86229a0709446814ecf912e26bc44c4ccd89ea1d2c66686e89d9b202c31688029d97138c7654cc78e36331a765c71d0ab50f361e68b129d93062c46e4eb183ce35bc02c4e8f8de210a431c8610968306045a049d9910a27641c586f3112614ac07d888f0e6a3ac461a859b08ea353c67987850ff615fc39787310d063a3c62149d993b20f24712876093b322144ec838b1d63222444788951d62252a61ac39518693b1e06886d296033abc46449d993b22c041c58889111e2214449831b01f60cdc0748d3f069a350c1c9839503ea11d45994a6185b22982762c3f707f2141a747c4db16c7152c282457f8d921c542bf850493b30e2c5b1839113b12d8e1ea81a716c526fe382871f1d1e26fa761c25309d61b9431141f1865a07c26cec22101063672586c08300722c345d04ec18dce138c60346258d0e1892558c2231b92100c5584ebd8ace29d2577c71f064a0ef457789de850303bc14042c784420b1a5b1c53516c536760308d9c972b03045ca828e9d771b6427a4eb987ee0fd44638e1111bd3ade3ef87151a413ad60fa87629d6330840788bb2990714d46414d5b842e356a1e1c705049e0f0c1b14be18cfe2f82757c179017205d2756ccdf0bc93aae36384b280b7016c11080389d53154c2cc4ea5928622aa6eac4e70b1a3752696c6ff1a593a7e41688bb11313a761de835a96730dfc59c8c969d3718cc307428186ba0d8c14083729d330dcc1ae42e98ce60ba43554c07890e006460342c780f60b1a60dc1811835185659286aa887f1854307843f085526162aa89849d2f005415580a893e722440058041101a161c4f985b70a293a5638a86d29d231c145af89e313093a3e56787509d1b19fc5234e8b8d0a1cca14ec29d1d613a266c588968bcf31ac2f34e878492082270ac7211c293a0e04182ca884310845e44e75801e2212190c3210da53986009800b10790dde10a837692e30d241a58241047e2a42292c52512e133062b98cc09c5322640078a731015386e442800f14e6204a70cc32d07fd380e64b83629bab14744b9855a9b9f152422d4db7892e1f826dac7230dd1365e1c58d969b43173430646358c6a18dc43a4d2d81f634b26cbce451c76038c5ad4d9184622db26b0cb0909e1354e115803709e934b66968a869a9b10940bd4d4b8a96136c2814d2785f22d1a68ec11f027d345e32b8c8699bb108c27b4cd7806e0ff2004c0091aa53356390872308b613ba665c4f709c6116a65bc325164a39444a24caf8d0a178a654c70904a60d8a650c3f507f6236c31f85e6980f004400d8c0e94170bec35f4a0782fe301c365834a830f1a7411b8a06830b061c0c28a0b0695))) (q (q (ReplayFast.packedGroup 6 0x154c3af87471202237c77f88af13f218545af47478722240446f8747077a3bfc45747478792217c425455385020f2442f855307221d1c42545538502029c48985af121a154c278490d98ce26841548efc8503018405389130a820a02466ccad06fd212e775891a85033c2c43383c910be018405389131202237c4168eff115e33cc1308d23064a27e43ef8edd11aa2a541c888810702263c4c285bc80c32434461838b119a0dbc42580a7122601840738867123a245c51d870f050124760538913109601840738867121a230c1c588cd06de2d44140c8991d3e078478a4061921a230c1c588cd06de029c489882d066e1b2c51d891716a222640308bf310cd01860538913119a24341b988c307160cdc3658a3b122e22644258281123632440308ad90e5e240446f8bdf1a46271460d8d3a921b029c4898f19119a24344408365115e212c4a180e7186e219a466c8cd1102243605389131202237c78c8cf311322434461891d10ce348c494c261152a1f7a48ec0a71e2e244a486c89910960bf41b0896f18ba343c1ec48cd9096029c489890111be3c644668917123a3b5433f821704221cbc36387150e26354c2f18733092624f2466c8cd1186029c4898f191096240446f828112363244486847512522bbc4574929813a0c6c61a8d4301f6353c4a1834d03ea24a2030c0a71226324421b8223105a14fc32b8417191a26d42fe8d2700c2175c46c8baa99231c0c6418a2908692cae073867d0d0a354c19b833b063a085c49e8561158d233646680a7122620b444c830b07e20fa40f588a6919b212c05389130eb63c6448d8dbd122e2d4461b886701ce0cdc44c831b115e029c489882d06162cac4fc88cc96570c6c59588ae986f029c4898f1711311d5e03481110eae269c6b74c2b8a463802478c0ad089521661b983710fff0e9c192837e8ff7132417f86be869f19fc2ef8881069e33b2053c8f1123a1fec43389171202237c33f8f231132029c461885f1cee28ec5238cf30e66246c38786c704160d3c10b82110ac6178c440893d080a3c543ff8d5311ca21644928c911095029e4788917185619fc44c8f230ff6219c48088df186e0ccc1a78217042228ec679873311023c842b180a7127a354c4254c3791e2247448b8c2b0cfe226479187fb10ce24047348ead0bca00a42b18c6b1e2a038c0ed884a985723c448e87fb10ce245c33f8c2b122e20b459f889904160d3c78a8881139a397c0b889249857217c5bccc3714752ba61108924956f1db479789808ff723c453a8916838f130c6bc843b0ae615942d581c7035a33c43fd86bc94eb19fc2b38ab691e329d4433838f11e220b43cf8ae909ea108c20e88d115521c44790889912362dd44cc8b3b055234a2574c6e30dce138c272889903360a94154880b18ce116c1138e3694eb23c453a841711ca13d436f8899105a3c540ef89cd114e385a53ac8f10b3629d444c4a839e4633cc50987330ac61f746154a75905a3b945418f15001e076c5bc880a91e320b44618ae90846105c20e88f10a5a29d41c888d11bae219c7288e289baf06f475e4a759186226442f894907aa219c0d38f14879f0be41e78a7519b215740c6898095d3230c42f8b510b361d8404e84f709ea1b8c36c84e309c23cd44788ae91556226426180591bae1a4c36186b9110219dc11185fa9e6b150c42581c3113229944408657044626d2799cd6f026e269a798c5431ab13cbe6ad8bf89e5b33c43fd86ba8eaf14f43ab4f2b87e20fac18788a69e530dac6574f27939a397c150817105913c9662c831b013a389c096834d01d2038c6994719813a1c62591c337063a0cec0e1812b02620f541ec8189015e008c59147ff913220b4041807d010e38a448387fe806711e4719815b0066399a77fc38d1dfd3c8e38a855d0e5934a646c8c66830f0e740c34237885a2cbc3ea82371a513c8638883ad12353c7e4bf88989e3b0fc41f583b113353c6e54289489e330e3c42f889910ce3c5e0f18f15801e318c564880a9e27039c788c38f12853c3e461871f12360e345a88dbd122d3c3672f817696a33c24440870f0dba2e34397867716a217ea785c7230e42319a784c79f122e0d3c36f8cf71db13c1e20b8da49cf31b3c19b49c5918606d44e24d278d121a1c65280111c86202a652c3c7187131d61e9827104ee060416c8ca486ef245c32383c91202237c1a7885f1a8622bc44c8d0906ee219c2028c7509ea1b7c74f4d0f8386244c0d78d5310ce240446f8d0f168e39146ad8917050228fc039c09d0636250c494812300e5343e4168393073222bc48d871f17e731d445d44fd836a039c5ef833707b20e6c1cc831d067613f409842819202237c1408867036a2f7c1cd8ad507b215a42b08cf485033bac140852b0a66243451488f085030e5c4578325072205942cd81210792027448088df15aa39dc33b84971a1e082c67988990fc22c942a4854d0a962fcc22d890d16aa17f414085049a1f0e5c457890111be39145f780ab0f3e3a7a663cd5b1c8930b623a8d5317a2356c6874bd197de0f5469383d296bb19fc32085e296031bbc31c842916b916762088da48093193c378823b085216747478ac50c2615d436785cf0b9a273c1a682dd01fa0122559c701198d228629c84f09123221c44888a1118202740078ab3044e203c196815709ca) (ReplayFast.packedGroup 6 0x2a1c07d834d05b2136c26e86cd002a002c009801d029e200421c850907ae08ec11f84b70a2a2ebc29280e9025914961a78021004624fa28ac81d18362d04010855e896f07043a44451943a00ac2f143d785b210e41a980150016004c00e8041007e2074411882d085a1c043ec87d70f6a0f5c40a8245196207d4415863f0cf217921ebc7d70fb20b641a7881d1046389c119876d0ee201145a043479c46115427a414f88720d3c07d857319823ba4282839d073e1b44364834d18fa182c349882d165e388c7138655102904661a780fb007e1b7436a870f0e3e20bc63e85731dd21a4c28284510da20184305834c820f070c58340d7820e0d4c00a814f1cc2002c009801d008200f406b88270a2a15b42d481a7036e201c08c870314710466020803d12f9035e083834f0de60d4c00a814f1cc2002c009801d103a208c07d80d7038624b4292812b025e16a42d680210ade02c408c8347176a0f5c168878082330d3c1c9848e81af00540a78e61069e03ec08386f306a6002c009801d063634fc1a682d9023212dc030823f1862035c26e86eb031a06c42d446eb903a208c58383a303821f0c095812f00421da206bc34f01f60c6c1a6823b102a08fc69f82d9008200ec4988505085215d42b7882101ae3234415855381d2326a25bc0150016004c00e814f1cc2041c08c834f0de60d4c69f80fb06360d3416c881d104612dc36485050aea15bc3898b07179e07042d644b7802a002c009801d029e398408381191002010401f8843132e121c396867f1056107427b4119869e1bcc1a98d3f01f60c6c1a682d9103a15cc1cf85a70a0a1b2426d8c7d0d2e2f3a083c015029e39840838bb7096e382408c44b7904e11fe69f834e8233265c1a786f3002a053c7308353020e209c07d809f0b2a0e4441380150016004c00e8041007e0054005801313b613dc27886e709b20dfc282859f0ae620043ac82e90d2619cc311845b0c5220ac33f86b8820f010401e85150ada25f43818a0d0232041a209c0f7036204aa0f7ced91055053e00a800b002600741a786f3007600f40a7882f00b22cc440381db027d053e01d8015001600f4009813f029e0e3c40381db1df5053e01d803d027e069c5b4834f06a60c6c6ab8827002a002c009801d013e025c40e8823066a082c209880703de2f64493836b07c2205454a87f50f3a255c2b38a490aea053c33b847e882700ec01e813f034e104c00a800b0026076c40783d5072213c438f86d90ec21d4a209cd57013e265c2ca43ab819e14121a9c0150016004c1a9801d1726148c6ab882686a70054005801306a638945cc437782c6155c27843538a3e0d3c3798041007620744118015001600f40098353101e3bec1d5826514da200409f8c8503ba209c403852706ee20846ac882a87570d4c1a7851f067a0db45b443538a3e00ec01e8994869f20641a7803d007e30ec41780150026002c1928363074e203c1c88efb1dd50d3e40c803d007e30ec41780150016004c384870b104e0d3c1c883a706a6203c1d58a4b00390eae03080150016004c2098807071a0eac00a8a6f1cc1104e0b2859b0e22209c375881d10460e2c56a873f0e7a39dc2bc869f1b6d0eae2a08b68869f206438588270e12018437586d9007a00fc61d882f002a002c0098b27069e0eac25b8365102a104c40380e70c762074411838f15aa2d6c19b8d230ad21b3c27887df0a7e1a7c65e882088270d3c40c84b70e1600f401f8c3b0daa08bc3848061164e0d9440a863b104e0eac29586eb105e005400580130aa620843a38af90fea20ac20989e88e8f206401e803f187620bc38886eb0e1201843858827069e0eac29584b7164e0d9440a863b0aa6208436a822f0792005400580130d322d643fa8677141227a22a9c81d08520144225844909161c445fd8ce91df2368458c44b78e16209c1d58b270e120184375803d007e30ec41780150026002c407852b024220744118373096e201c27ec38909f912de29580150026002c407859b008200ec40e882302ca3bec73b8ad5092e12dc410853f191a30b441544b7903a208c31c84291a961f842e68c6e87573874408434f90321c2c41380150016004c00e803d007e30ec417870915ca0182083c7070e0601846f1882e81af00f401f80150016004c4008c3b103220741d187c30f821da43cd80e301e6035a053c6f3008200f454388270a6a12dc28a8b53105d01861d5884b0e8e029c4898061020e230c0f48553115e202c42f834f09e20f6c2708ea90b79217e053891300c2041c46181e90b81202e3a380a71226018408388c303d205040778bfd11b9154e0538913020e230c03081e9105a24ec44c43ab820e230c1d5834f9132202c053891300c2041c46181e9174622041a78f09122e2cec2a9484b820e230c4168f1e9017029c78c89128e8f01840538541122518561b58caf07d60c444534107820e226217dc6bb0d7e060416e82fa820f041c053891300c2077478a43779b16348c4a18d4301d603946bf82110ad224f2140cd2319e624a2083c89910ce0f2442f8061014e244c4168281020e0e442a0884b120e079c2678bac820f0f2403080a7122620b42a08f0f1676154c3f3880b020e0cb41bf8381054203641bb88d5015204fc03188808aa7018405389130a8233744b1880a8503219c1e48f0b0502)) (q (ReplayFast.packedGroup 6 0x201c11b8e6103c605d40ad817b069e025c27b8bb713da12844138487011634fc1548391119908de2a08236868f00ec01e80e7102215044ca433f82fe0f5211bc03b007a27aa04fc09f00260dda0a7c959067e1824369410784e202bc13940d7829e0d3c379835301ae041c29c88270a86208400a800b0026007419e809f012e010401f803b103a208c11b838f100e1fd40ed895506d62054024882d068e0f5c42187210bb20aa441788ff06fe1c4439d86db162d0f5e0bd8175010e056c2434347808200fc00a800b002615b42b98801108605ec4c98087090d08de0a7834f0de60d4c18d80d7020e14e441385431042048400a800b0026007419e809f007e00ec40e8823066e0cd40138237100e076c4aa836b102a2b8c0248af5041a20b44158a370ba60344067834d0a0a099c2b988010e0227ec3498ab4846f0d3c18d83350416053c06b81070a72209c2a18821002a002c009801d007e159c39886c70fea08dc10681f504222054747882b06d60c2c526882c846f0d3c18d8335066e009c6918bd90ace1cc4389881d1046098449e414f820e0d3c00a80130016203c19e814f102a0db477d803b007a04f40d38a64829f00540058013003a0d4c1a786f301ae041c29c8827101e24b418d85431042048440e882304ca3bec19b83350626009c1c9814f07b238840e287810eda1e343d980ed0006033c73f834d085209120a7c34f103a208c1808bb2823305ec0ba815b090e021c40b4107869e0c6c0a78119002a3984083882701ae14dc41083531b4613840058013003a207441182371aa60cd41a383d70ac615743928cf30fbe24f40fb871887af0d4c0208015001600f400985a915aa15b440087030a3908de0058013002a00747308d7d100e041c41380d70a6e208427083531df61fd411b8677068f010401e8cd90ada1474383870300c233bc4174237802a002c009801d1cc20d3c3798353020e209c06b8537104229fc2b1855d0e521cac1a3823710420bcc1858ae315b90d1e04b853710420d3c020803f103a208c4c9856d0a1a163447f85ab105e39442628ac31bbe395c372839f0d262604313869f00c108de52c82c50552121a0a7c119002a3984083882701ae14dc41083531b46004c00a800b04160d3c1a98e610fea041c41380d70a6e208400e881d10462aac202814f084a088c40a8ae300a23c941398d2b0899053e083882701ae14dc55582370be6053a11bc34f002a3984105893f0016004c07388071c661fd4083882701ae14dc4108aab029e116c11182a9102a0b240f7c2f317a5053e202820b03dd04d60288b4a824f00a42244119869e1bcc1a980151cc20464091893f024e002c009801d0386206c0e081a7020e209c06b8041103a208c01e84e10a6e20840a7851d0e0e1c0c030882f0c7204d41c8839d14820d1c40a413583820d3c40e882315fe25c4015844d0892168c09a414f820e209c06b853710420d3c3798353002a398408c8123127e082c09380f30016004c00e81b7100e070c40d81b10382069c01f803b0a1a053c57f8237102a0f5c148830b102d0f5e1a78aff03ea2074411862907ae20ac64d89710ee21f642178a4e87af18a41a78041007e20744118cb100c225c40158a8c846f0d3c40e882304262f0a0a7c0d7020e209c2868537104213841a78015127e082c40d800b002600741c88343029e0b4c1ce82dd1002163438f87f5046e2dd437283d71056117c40a8ae304e9117e020803f007620741858cb1058a0a4403086770c523c8c4c143d7869e24fc1058041007e00ec2ef8a8f102a0c2c1f682910e8a189c32c4237869e1bcc49f820b0552121c043817706f21ba411b882b0c8a2a3c40a830b1772296211bc5c50ba62dc403086290c1d053e11b8a388233002c0098015003a39840e1881b036207040d3834f0de60d4c1a5834d07220b6408c8821029e205411b8347802a002c00987f506161d741f6423790461cd4583414f869e207441180511e49046608388270a6e035a083c0150016004c1a786f306a6007473080d709f2151c0a780fb068e141408c812f038215d41a780fb0de611fc11b8107069908de18d834e823300541a78e611a7e00540058013003a0d3c37983531cc203ec06b84f90a8e0d1c282856f0aea15b44988119029e200421c881d07220f5c416842d0e021f543eb87590f9e1a4c22f88151c4e011411b445f8872010401f881d1046195465886231056171431f86790a4a178c35c848b08150f5e00a800b002600741a786f306a6398407d80d709f2151c1a385050aea24c440e88230c660f5c4158d2d0a4a2a8421c882305b2182c4ad80af04d90f5e00a8e61069e1bcc1a980fb01ae13e42a3800b002600740a78347126218cc28285750ada046421c80410076208c20b83d705b2182c11d88150a4a195c4ad80af08bd0f5e20b8391002a002c0098801069e25643498ebb0eb10d1e1a786f306a600540058013003a053c400843901f6136436884dd150e0d341eb857509f6145471381c1102a04ac0978021015e02c42d6834700c208fc2af8ecd0dd7105c27a455f8d9a13644118cc909ea101420b882b141e178c24b8c8e868f035c020803f0e020d1c65886931c5620aa28ac2d9069e0d4c40e88230efe1dd4083812b025e00846998056820f208c16c810687af0d3c37983530da2) (q (ReplayFast.packedGroup 6 0x39c46b88f9147224444918ac707b20f546918569031233d2491c1210256248c5148b889473039c1c683370d962cac3974a318c7e1cbc36385e30bca09843598a48943f079450f4a2383ca209a2afc1e50abd283e3708e38941b0c9474e4a09882e3cc4552803e93f708c404f49f38bae100a493c863103a01f473942b790be226415b8153124d27ae2188f0093d314e472449d78a6e1282301c34704a6187c2728602939b018c0a249cb875e208a4e2c5431ac1270e46c814493830e7434e8abd15fd26ee4c3803b1b0526b63828ddc934711643e7499b903a0e024cac7e917cd0f761b583dd11aa264e086835893071a64319842919d61b024bfc32b155d25d61a38dfc92df0da4275470d86d2094c3864961854202a24afca27067f04340544313867e0c4a0b7cb9d072a0e4c1c4816f152a2fda4abc25101510b1e1748707058d03161d38db107d60b7c0c980c50151241e49b890703a62262155c32b05563a1a1edc32b07c60f6c1bf80cb1d2d255600b82a5001e066a4a9c3471b4e380a4a7c34706c524ee27083770dd1002e0058f1c8c2b002c30a475780161d5a49cc00b1e6524de0058f2a925b002c794492980163c9a493c00b1e1924760058eb080c3002c030491b8016397a48bc00b1dc9244e0058d18921b002c66b4907801632ba481c00b156124060058b9491f7002c58448df80162ea246cc00b1add065e00581968c3b002c30e454f8016153a46ac00b1335234600589d6919f002c4e648cd80163222464c00b1965157e005855e9187002c60748bb8016268a457c00b11b1229e0058b809133002c4bf4881801623421fec00b07f9100e00584028903002c2404867801626b2241c00b09051006005840090bf002c4b04477801611da425c00b12a5210e0058b84905f002c49d43af80160eba416c00b127120ae0058936904f002c4814823801623ea3edc00b0fb5208600588c8903f002c45d481d8016229a054c00b01511a360058423006e00c4346897f161917060f185c09037159c3994819849a035a252c41f0949205e73a8852902b14dc28948118a3e13c2405cd8b1aa628143988733066a154c38a82111c951f3e00588ce8d8310a431c8699180603bc57e86c08f6b0ba41bf45ff8bfe2f8a174c5ff05d1018675980608f37340c030478d95e601823a4cab300c11d1e2ff8eec8e333b44030470d9e0a0182384c5ff1d9d1c1e2ff8bec8e0317fc75c46c59d860182355cca900c11aa66f880608d4b27ec03044eb89d60182334cdff00c1124624880608cb717fc4e1465993820182102c5ff0409106e20d80608cab1b14030465392ea018220ac41500c119466ec80608c4f2c3c030462398a20182310c84300c1187e64080608c3b31fc030461995d601822a7c54f00c1185e4a780608c1317fc4af46038cd201822edcb6f00c1176665880608ba7365403045a39ae201822bfcb6100c115be66d80608abf272c03045259762018228acbbf00c10bc617880608a1b288c03044c594620182250c9bb00c1095e12b806084b7096c030425184a20182126c24d00c1096612c8060886310c403044878c32018223fc6a900c1117e3528060886f176c030425384a6018221ac61700c10f5e380806086ef1c1c03043538ca601821a7c65500c10d1e3848060846f194403041bf8bfe207a0a7c5ff0d550466313806081af188403040a18c3e018204fc62300c1022e30e806080e7176403040418ba6018201fc5ff086d00f62ff8658807717fc21a40158bfe196a009c5ff0e19002e04f8041023200540058013069e1bcc411881d0116035c04f838b14da200438f831b066a082c1e4833d014200fc01d803d034e07741ea83d91cc20dbc1c882f313e60a3407d8ef11029010604583c9069e1bcc40e8823008220bc77d8a6c8083035c020803f108601840df80731906209a039c041007e210c0308735013e022c1e4834f0de60d4c18d80d70b36207400a8efb066e0cd4039802709b208dc7308d3f01f6354c61a834d0a0e08fc30586030ece053c3fb857e837f022c1e486d90e06209c77d8073813e022c1a7831b01ae20744118015066a0d1c11b8e611a7e30d40df839300e50d1e1a7831b066a082c04f808b0792035c1ec82f3069e0cf401f803b002a08dc2788e6106de14fc14688211c1a205204fc08b069e1bcc18d80d7007620744118015001600f4009880707120cdc53680e7100220442a0813f034e0f541c8809f0e3e029e65683808117005400580130116029c1c78806814f004c00a800b0116035c40d87f503c60d3c18d8353046e3984053839106ee0f9c185881505e60cf404b875b105e0e741cf81650b3638941a388270a7e03ec410845f06662f4a1bbc34f0636035c40d8015046e3984053833d03c6004c00587f50722025c1b883e306ee0f5c39082a906fe23946a682230d0e0b1222fc823025634c4096437781ae206c1a78013002a002c3fa8237063639840538391068f078c1eb8bb709e20aa4373837e812f0fb41f5830b06e1022e40b834f0de60d4c00a80d706360cdc005801310360d1c40382371cc2354c19a8027103a022c29a882701f60d340fa8abf0f4e1d9c3ea8d3f05b20e4429f882103c6166c41183d70e420aa41bf864911ca10146a685df04323834028812f1682358c05a8c04811700540058013068e) (ReplayFast.packedGroup 6 0x31e2de80c70b71235e27088cb8a6a13c245fcc471e5922e61c68edc84571be411548ab8cfe28c2452c6fd12e121e637a89d08dff1bfc63d485d8a522c021e6c1810799212e0c08a06904f209c47f463d8df6235a09ac63d0269061e37c8186830b1be40c241ed86d607b2420c54314111f8e37d8d4480c30d4c03047cb8c6e3be23dec64d1ded14be2978d348ec30ef44df475d832a26e23adc36b143d14f629e89ea8eaf0d9c3ab400b86ca002a04dc09b1239166e2cd875c8a8f166c2a345bb8b361d8226bc59b09ad134e2cd84d28b2f166c2cb45958b36165200ec5bb003916fe2df801c8b7b16f400e45b98b7200722e1c5c30039079e0f3801c83d707ac00e41d183a200720eac1d50039075e0eb801c8b07160c00e41e983d200722d8c5b1003914d629a801c8b6f16dc00e453b8a7600722a2c545003916d62da801c899f133c00e44d189a200722c4c589003916ce2d9801c8b17162c00e45858b0a00722c3c58700391336266801c83bb077400e41e183c200722d7c5af003915062a0801c8b831d6c00e41e383c6007229fc53f003912be0518099109512b61bb8431013d12a632484a910ee0f146238677111e12ac33f88fc8957088c3c644a9895612a432784af108217042218405013a12b4255887911ea3a0428145c18a3e149c4f688f4895f193c47643c5895a12ac254809d11561b341e2801d095e239c31c88d70a5a23d422184050ad7138427a44af91f6241445585c711fa171425784ab0952027420b86330c261ae433b8df50bf621dc11d888f114a089c10f87cb09ca2f2a1e2c59b1156171c2e786c70d9e0f1445c88bf0716232c2358465066a0cdc01382190f4e1eb455f87e301ca15ac39843c58c6623ec48288ab0d9e12bc254875b078a21042e088a507661af4179893515e221722e0c63309560274257861311f6241445585c70b9e1b3c11d888f10ee0f24049808f095e12a418586bd06061ef43d58911071e170442e491192860cd40138218878b18cc25784ab013a0f14452891106d62452488c3c5114a07a447d89050eb624441db83ea922b352443b491191561b3c488839112a221dc46a83f0922324441f743c583d223ec482875b06ce2d9c1e289119132223a47dc8ab0d8e12b425788f9813a1cea455c09d0c6622aa476c533189d235e2938d44917f18ec25784a905fa1af2455c4ab095e183244acc0d1ad2158c68f487d8a62070c1c583d9079e1ccc35b85ac879f0e2c29880f10aba158c0e18c0d07b2252c5918eb7079e33d4074877900ae2d02431c5ad0b5202dc68a468d9b163b7a25dc8fb09e10b1e25d85630b590a0660d8dac84571cf439d839d163105be4c685fa82cf085468440598cfe3aac396401d82ce22fc02c889502de0e3c431800f058e249c052897f045600744768a5d1591029615b8c63039e233c494868d0542239405284f483e30c6c10a809d1b1a2f4c3b382ff183a30f20b7c167117e016443e88f911ae211c48881f1122a05bc14048478cfe085467641f180b221f447c88d703e20a06140886283e3059c45f81f111290b1e44a89170f3e05ec537822714b907c65098677056e245c4fb416f912a1c7c5378083044e2974163416782de016450c83c910fa225448a86ed02ce211c75f886303e20e2c1ec81a718c505be02c887d02de22ac50c88f911ae2894431838d0501289638f8895103e01f41c58a5f02f50b1e44a871f18c629ba0b7c8f911ae016443e816f10c60e2c50c889506c20f645128391034e24540078d9f058d217e42f82c294bb073c46788991ca527de494817a85730ae442f48ed912a021c4764941926e073c467889907520fa2476c895001e020c03e801d103a3b8a411c30d060a02a20f6c8d9049e29744d341d38cee284a02cc059117e2254476894103a60e9c192836513ee26e40f680a910461b544fc49b9832606444dc49f780b222fc44a8365074e0c942758b2511da218c04d81e50172211c0738aa1122a27dc4cc814f01b23a42550c8ed10c60e3c44a8059117e0c2c509867719fe0b320e9c8ab1282016445f889506162a8449681d311b207941ef82a106fa22541508059117e0c6c4768863071e0c2c19a820b124a26ac044800d02c6155c27a4aa1915623b45508862928323b4431838f00b222fc44a830b12822e8c1f3884706ca039c752494191da218c02c88bf07220e9c40e88ab128222ac550c38f1a8e211a4a0c31b013a016445f894118c123b602c88bf11da225400788cf1236055c0b88ae9003923b644a800f15920b1e631801c80b322541e488ed108e027402c871f058e29bc110805d01062c340b98925061a02a2537c895001e25fc00e815714db3abc410817492f30c941de87050e8d0b1e04e83c911da211c02c889511f2235c43187611dfe22ac1928369077a1c144ef89771d3a37e45268253021a2e5c6ee801d12f20b1a52cc67f1ab633b2527c36914990c4e18d809d1a860cdc189834a949b04244ef492386523a9a0f8c895001e07c400e48ed9246244447c88d711da10e4405c63f0cfe0e2c76a872f042e084436385e31aa6202c520c4931ae923b6491891111f223b41c58ed51aa633cc51d82110d8e1c546f28b5c9247248c52088950446292620b86571b8e17e2520c1210792225400781f1174928e615486870595248e5f58863071a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c2b98a4b072e0e7c1ce86f3063604ec0908b3102922b9c6ef85630aba097c39583910e6a0b7c39a859b07da0bcc48a864b109e0adc435434189ba03f4282425f84be0cd216fc36b0b360faa12fc3371426009c33087e50f2203b406883aa838f15cc2648565141231f20a4cb4b13d616a209dc6f314960e741cf839709f20d0409d84390a8e13dc20285730a4619242618149038d04ee29183410de615cc6ef8711063620fc09d84ff16a61b4c42484d90dd504ee37985230ae60d0441f8a4b06362b9c19e8ddf166204ec1cb8839106202ac12f8391085a03bc09c860505bd097e213825f089d0b7e34980d7096216ac0d3817502a602a416f8251070512c625c8835001e20f428d8c630106297209dc39d073e0e5c2b9813b13d62b142588cf08c0b292c216834306821bcc291839d073e0e5c314834f10662b5c302442d8de6148c2b98ddf06362b9c5258c790a0a142426d860b112204ec2168b4b0fae158c34b87de91231bcc29185730a0a136427c889086831bcc29185731bbe292c27c80fb0682141421c8b60912310e4300c54709e112de4488854868315cc07d84b70a1204ee2b98341073a0e7c59784ff0c02182c09d4b618a8e366a184c30911b12d4e37985230ae6292c1a084ff0c5a04ec1a1860b0a112d2e5a585a8968f08c41a18cbf01ad1bfe02085f68c0b15cc27c8d5f038e2cbc37f8ac51972159634b8cf1179e12c42d3856513d5071e2b984f91abe071c5a343418da20d04282413b82760d3227fc5730d9a1814281413b89fe04ea302c6c70c0a31f25a8c0690a86051a50dc69314352d2e05a85a6968f27ac66c4ad78ae62b5c2b982c096670e5c1894b2b8a8213c2346c12b0d1a04b23b7c76f178d2c9e676867d066a35746678a9292eb0d941298974964702b448b4b19871e2c4e44d80a510d12c2610980e9127d2986196899b02ba02a251cc8dd01de31821d4c38f1a85022615486870baa28e416285fb061e0222052c00f19a6246c467815707520294400467180963bd2301c67f0c05198e1c7872f0d961b1c3898715066e178c39980e5092626e46ba4603871e238c301821111560e3c322872f0d961b1c3898715066e178c07289b88c070e3c6764127813a0994471833d068e1c2c31c890f0a4e10a419a86cf063a0cec580861105b6049c6f543158cae26d2171c2e30dc20c5425484eb0ce22f9218ac2e30e1e1b5437083c9154e027413288e30c66198c39789bb109a252c43e83910b9a198461342e387920b8c3198a6085c70d1c129861f09520d4c3018415033e139417188230ba60c52530c3c9154e2c24331c09d067a243c01f866316320f641e9884d038a06cc79888f3085229842ac4b0987922a9c13288e313762c4c4264663813a0cf413288e3121e00fc2918b19109a3cc447984290cc62c8c3988b091c212c8e214809d0d961b1c19a83371aca3a3c0138e7f03ea37aa331c7130cc61cba58cc265162f238c589ccf310f9198e331866116012c462148b0f9cfe28da584cb070926177c471840f13761f34487803f0eca3cc42a5854d0fc623ca583c02b00520cea32cc67f19be2d722a7c54f02121962580c639197916e62b684b90b712bf60f080a895e720741bf48a58156229243cc5270ae621e2578c43301152b962c3851281730b3416280b9032a2b92575c23b0c7603ec4ac41eb83ae07ac0544ae983c60fb2572c2e701512b8e38185870ea5019e033829095b324dc1f481eb10392af604e8d5b0bc20c7c36980d1066d2ade04e87df16b62df455b44a9868e12a255bc473127a17447634ab5817e02a2536c72302b629b2559c5550b2d20561bb84e110292ac62058aaf8fa21f7a555c429098633842838509008e13742ba87690ed92a86349808a8d1b02b4482408f811e1a32549c08f1d6d059e047816683e3023c0f84313811e0c4a405c08f101522ae04788aa89fb023c27e4a91811e2f420e3c08f038d2a0e0478efe94df023c63a4a5f811e2a0a51fc08f156d012604780488693023c1a44a3d811e359a518c08f1e0519e60478678944b023c77743cd811e0f320dcc08f037122e604788b8927b023c49e45e7811e179a452c08f1149287e0478cf89433023c5a34183811e060a50bc08f1c8d28260478c00940f023c60c49ff811e31aa4fbc08f147927ae0478b1293a3023c5fb49cb811e2c423dcc08f0f7126fe0478de89373023c6f24981811e34224bfc08f19e925c60478d2092b7023c6994935811e2cca494c08f1a35249e0478bb2923b023c6474917811e2c1a3c4c08f0f1124560478bdc920b023c60248ff811e30f247ec08f17dd23ee0478c1c91eb023c4c047e1811e1f82239c08f08e51d9604787648edf023c3b747dd811e1f723f2c08f0fc91dce04787728f0b023c3c24781811e1e0204ac08f01291dfe047877e91cf023c5e147df811e1f7a3b6c08f0ed922d604788b4911f023c69d4877811e2a4a408c08f142d194e0478a908ab3023c51f4557811e256a254c2530ca511b6324887488d71b5437089ca88cb006400d80110f9d049e0108126878b155c2ac86e881271384408409183d20502047c46d08d611940498091011e12a41e288e711ea311c325863f10ee31042628223111d23d625488e7078a11b423584650126024404786770cfe3104476c237008227fa40ac4311029) (ReplayFast.packedGroup 6 0xcf413288e306ae0e244dd890f0852149c5ec81d510020024077850705c61b4407583368013092c0f983890a4e2f6421488e306d2048419e8265134a26cc1c8812707aa0f4c10581ab05e60a340218449160e002417141d58712149c5ec842911c60da419e8265003e01740ea82e301de04f2171c6ef1b72332428382db05c507561c4852717b210a437788e3067a09940d383d907aa0e4416981d501de36e428382e39bd61b446a041d58dde026c1b48359174e08c40ea82e30b510d5e1b4886906ae243c088870b136620046fc8a2687bb0b6c6f543bb93ba0ec61dd80a886af149c214886906d2226c4bb880100ba0884041803904f605cc20289130152208c22184b916e50ba61b4810905d20a12188ce8f0c5e173c3b142858652277414280a901c20eec36c835c85d31bbc031810906d2293c04d813c81771bbc05d836905d2293447942e9865204244c583690e6a263c04d828582ba2774054427b860a34e20f6c2e916bd02ee13d88f3050a07b405d428580ba018c3f88283864e2e5a05dc27b11e60da405d824b0fe20a0c1928b9685070a0c211803900f62232141c03d1b9a223205dc27b11e60da405d87f1064e3a7205dc369052600f4146827b11e61c142118039017601aa13dc6330dde0da439a8699137623ac13d87f100ba0a0c04d828500d61b5c48a828d05260bcc01e86bb08462a2a142c231049e18142004283827a051c077851f0d4e150213dc977111909e608889de83db24e448a87f083cb01746e5413383da0794141836904f604cc1ab41fd8dde1bda0f2c1e503fa07b44ba836913760a1413c822110f203bc08688d5052a08c4449851b111907f60f6836903fa275446a83b1132509e62668541050a261c4ba89bb03da120c4068509062209e42ff846b07ba26c43754509850a0da414a8231130e25d44dd880d0fe2146c0778878899b0a144c389751376267446c8369112235b407788d513aa0a543f8880d0462146a142c975137600fc4c3899d11b20da42a18a211ada219c46a89d483cb25d40f68369050a270c3ab803f11d2150c6c28a1108ba133451c83a703ca142251cc3af09ae11dc54f8a5a899b25d43ab803f0a8611741b48d8509a213341d78a9f14b6120c24084ee91230da44484a1186d236140f6890d119a07fc50881e508d60ebc1bf4a1186d22d424e1c97503da261c4e18a11007a088c3fa4a1183da25d410e803c938725d40f682250079269e0f48541028d261e08488789273086c446491584422232448c9a7138521e61b489a711b204f213dc1ed06d209ec03183af06b11bde31986991d462d3213ec0690a8a05120f6c27d03da002a375ca71100118162b9814c83db0c240f6451b8a4e10a431c86ef1b710d5e03186ea84fb181428d824f11b20da41ab814500c609f4375c3af07cd0d5e28d824f11b20da4086835711aa0f9a28dc36907ba0a3403183af0a351a9e2b986f68c0b24e41b4860511aa0f74086827d0279181649c836907ce0ebc031828d06ae04f22d4c62f10f224622b2c80d0fe221e44004445888a1f3a2a7c6e90eb2138c2ca451b83da0f9a284c36907cd126627b84990132030c0a3813f12c6355c1b3811e89ff306c2ac44b18e6219142b1872f0cfa2c9c55e8970892b14d4270870315c9113e10e8314888b08942118eda885b14fc68b440d83ce10060ea80a884d701a44c38f31007e153a122c4e50801065626880a8818f1c0c2c385bd018e1d3c0ca86a70151071e1c48d4681af10dc12684ac8163071c41880fb0a5610b40978149192a23741cf839d0d1a038c074824504d6213c63c82310722215c27c87350de6103405885570eda111421c876910ca10cc0f9823f06a6176406b86db0daa28441bf84ab159d02c605780b1009a1af442d86930e721a641a78b46888b1db43b481f9104910b60a481c7106203ec2958c9511ba0e7c1ce868d01c603a4122826b109e31e411886f3120a02cc05a840d0d7e1af434987390d322d1c1a984218cfe2192206c63f0c661924432885b082e14fc26284f3153e13942e9426b906231e442b895b009604bc059864b04ed09160e38831029203ec2958c9511ba0e7c1ce868d01d231e442b820b03ea0c5c19987d3126a091457a804b047609ac432812f098a02d442d844d0e220eae3978495081d09160e3883101f631e40fa88dd073e215c1ce81490a56325434680e9066624d4105884f048a04bc026842110b509163798149038e20c407d852b11ba31e41cf839d192a1a34074833310ae07d418b87d301c61d9c3d882450756213c49a820b025202d42068acb084314fc68b8dbd10c9103628484450e72216c664853f0c5218b4643886487570eac28485070e721b346648b010c5a10321d5c40515960e0e29f84f685bf15e428242b58a82258a0e3c8570292071c42782b510aa1dac59942b583d221445d18391147220720e3c149038e0ad215bc7170cc90ad6432864704ca23842a086911cd1097e1cb8eea82bf0c3c44c83070db61b544db8b3b06fe29840af82b50552201c2108b54838f21440a48541176e33744b18997110225543e741498de6148c2b98a4b072e0e7c1ce831b15ce04ec0908b310292158c2ae825f034e071c2d5425f8de6148c2b9831b15ce04ec0908ddf1662292c1cb839f073a05242b1855d04be0adc5e28854856f)) (q (ReplayFast.packedGroup 6 0x1d9c3c9810100821c7c1928bcb127613642838892817f02744448b5b1c7639fc6ab889280d700fc1718886807f00fc41a806b112e02fc44686450fde362c6a98a3b1daa19fc3638715042226e42f1414584622dac129413d8a6a2a9205fc43900d6225c01f8835110e2224405409b85ba0b541e940798c1a01e430840938126224a03cc2db048501ae035803f106a221c43588890fde1c4473b84750cee1a0c54880791c8a0d4c10586fe80f31cbc6df867b07360e640dc8bfb15aa152c1e787e080d700fc435889b013601e411287cf09ca01ac5e5407991361c7c1de8705064a02fc3a5807906fe325c61d80d9070101e6435889b0e3e00fc30f8705064a1d2c04d83bd0fea108c3da8b5f027a0acc1c3819d130a01e4054413d81460f0c287811a8183354c6f5831d1a8102fe435803f1136026c192809d0dc6136427284e1062a1fd4449888d12d210cc21186690bf610a431e856d0a0e2d7c07783c30e0d026e00b85d7043a092c6458bcb062a0aac61d84e10866046c33481a1029e2d7a035c5ed1b8900fe035823110d6002427c813d112e0a5401f809d0c66026c44d8699029a184c2808f31017d026e435806b049608c400484f9027a225c14a803f06d20c945268b9713be1fd40778145017d01ae435813d112e0a540048369064a3a7444d806b0cae223429386c080d704f444b886b06d201ac36b8a2d01360304086810901521fd410e82aa818327741d88358813721ac1b4813d112e01ac36b8a2d064a3a7404e8063013627244c787f480d70da4491806b00c603044e483dd844a1fd214ac369068e0d4c129892300d6174c060413d90d60da4192888707ba223403487ef027a094c1a7896f13c20a5209ec7ef10d60f74446806906d2221c19e862d027a226c6c88b6d0d320d541058211051a0bcc1ec83d31c5602d41cc8b8f11f90d5619a8d5d148e0c7418f8b0706a904f6435800909f200fc1ee888d00d20da41928705149a0ef45cb8a5b027a1fd21eec7ef013a21ac00485270c8a0da4192833d1112118436786d1063a0c7c705876907ba0d1c129845d094e3a7410580ef1136291c28285790cf10f7631783dd1601118604e886b0012149c19e8889066e0cd4013820b042211742e3862f08522c0473f83dc88bb21ac1b48325110e0d1c129896f00d60e4403189ef051911561de820481af0d3c06b44018bae0c521ddc71f07020dfc0a981ff0b2a36ea1c4cd8d0c860d5c25985e9041e35d4367855286af19fc3268d8d041e34145fc8f2313710d4629484291a96141c3f187dd01f234da171c38b108d0ad61b3883481231504048428581aa03ec26f42839ba6277a13cc5c103d60fba0f6c3e707d2166c0f541e7806e376a0f2c0730ce907561e2855a827b150c20c8d07154504de21981188223150415a890d09ed02fe004851b017500e621182250071002600483690e16044425389bb04a5002605f8133117a002444988df1c0d002662580bf06d229344498009017e0da40ea890d07fa04dc1468b35104620ac4c94137912602fc0ea800906d209ec09e8253026e21844898279028e373422a803c826f02fc1298165003f1c7c1de832506fe0e044c281ec8013224c05f870506d200241298923003e1b94193879b101a2cd441580a9021a194200fc0bf06d21c1449181d5172e067c59a85811019002609b813d001200f40348873017e0da42a2845d09a22e5c18c8335041635ac00f4137801204f401e8543001204f401e806910e60da422e813710c216744c884d6826f04f4485843911a622aa004c0bf06d200245cb809900c604dc44985811b9a0ba44064137817e2e5c031836903cd00261b48329064e203409b8329064e20341418433017e1c1409988bd06d220ac362889303ca0c1413c8008850702fc1428283172d0a160348369050a079e12981e705290a16034803f0a861182141c6e706520c9c636880c84f30da44af41e7861a224a004c00910c104f605f8705026622f41b48325077a293c5cb896f14b600fc406813d10c200240a2cdc1019236ca09ec0bf149e1c141b483bd14b620341928b97084601e209bcdcd112502fe09b80bf10c2224c09e8965001e0434406882301061f9c1108e59058638cc30d4137817e218409e8965026e224c0078c63101902fe48780bf1662150205fc133017e22f209ec36913ba04f42a081430282018c200413d826622f40a2813d10c105161b489dd12ca374451380a91c26203209ec36912920e444d28145131e04f402e87ce828b0da44ef890f0dda026c3ae8ba6817f0da40a28109131e050c05f8284828b02741c48369028a0434625880d00ba051c0d3809b07b202a4179824f1bf20a344868a9e828b0da40f389a507220f540d3814500c60eea0f3c351101900261b482790e6a0ba405d863306d20a0c0f3800913bd0a0e17480bb07120cd4105873507120da419e832513be2e5c08680ab050629e429681bd12920b4c594855883cf075446986ef06d20c643678b7d172e3a74118860f0e3e0ef438283690d261d644d681e70d3627420f3c56d05c6079c2d7814685c714b466c428383aa150400f41d580ba018c141880c803f0da40a381e7015209ec449400984ca0cf41c480ef024e00241b4801f101a0c9c1258e9c824f1bbc21485271d8a141c36884dd066e03ac17140098dde) (ReplayFast.packedGroup 6 0xc846a18943018607a40ee888715062142061c027005e1fd40f988930242066c15a84d50132030c68e42b5805e22143798889003a170c2b685c10682221c5418a36833700bc44287f5195a2edc444889b1666221c24c82b1003a0ad40cd4321995a0e3c3f7885103d21264158801d16ea0ad6257859881ff00bc44286f30126192421c8d570866224c44488970cfe0d6c07f854109ee10145ae8ed918e21b3c3638a3b056a1a4c35c84b9097a131c115889b08fe103400e87450b850ad62a089db005e221437984f10db21fbc569811903d209fa07fc02f110a1bcc0498d57112619241ad867f024222240a484c315ba3c8c35c82d501fe19fc3248659056a31c42b1832081ff19fc324802f110a130c35c888915ba0b5452f8f230292101c07f85c90d460c86239880881ff101c204867f0c9200bc44286f30126130c35c8add05aa17941c3832119b2169c160838907a205a407f89ea864300bc44286f3111213ec19080b30b5a1ca41d8c31b0da50c862ba8d150f021c4c19043898986024c01788850de6336428285a7058205a436883cd06950e1e26186b905aa112c6aa826f00a61dd43bf80ff1a190d6e2e3862f08522d7411f8da1080a102427b83490a82141c56280fd13710d66049864919e6355c449888909ee13d42a086e309b2130c1ac85fb0cee1ccc56e86b90ac60b5452f87e319c2355468a4359805e22141058d42864f15044cb43238cee17bc2f58aa10d710c561eb808a856b178c63885c70d450ace07288b48127149c0494293804e0a541598bb703ea07dc5718292856700bc44286f311120a545db8ae3112621745884295805e221429a85411126217441a42939d1e224a13ec271031221da13cc71304971c543ef41978042009c139411b864639c2068c6bb01a21ae2062c65700d209f459e8292810b05ec0ba815b179a128c042899e817f1bcc31d896a80bf23ec47f403f8c9e3052017c02f074e00fa017c05f113600fc04e83c9067a00bc44b863f0cfe2c841928197068e25d44358ad30966341408d80770b8a101434984f7044a166c05f8835056a38e4062835a844b14fc29a81998cba2bc20cbc711007e0f2419e8dbf0d322fec0c6816e805f017c44d809d007e1c441e4833d1112065c192802f068e1c2c6df869917f6224c0c68c7d0af205bc341867b0fca1f743e487e90742023416c82d30c2610a45f3416f96b21aec35c82d301a302dc3dc402f832e027444d80d1005e1a640b782311672184c30785c50dd213844498429111a105c6fa860906fd05be01f80d106b60d8c1b3819909c204540b7897b0fe9066601f8da7045d046e388809d16b100be44d803f00821ba449d84d909ca224c017836506ce21ac41a852b03320d8c0778da702361a9405186ad0ce60e1a0ccc4e5008208c412c8b390fea108c2fd8e2f041608dc1398051111900be020893b11261ba427284d9007e02741ad835d09d608c412c80ef10d61fd42118c2b167217ec717820b005e08dc13989a7111a014441a4197807e192c319886b068e094c1b2841506b505be1938c1081a30344435864b0dbe1e7c27a8897080a3812068c6d50dc200fc04e813306ca20d4275835b0c661a64118819910a20e3c0738e790c1d017e02f871f0e0a00fc1d9836514b604cc41a819913be21446be85c115c6369c3b0405f80be00fc444886b01a22f345bf885102530e3c080c26100d5034638f83250e0a00fc0688b8315a6225c242886b0c960ecc4448af90cfe059c68280590c46117c42884930b821d6450080bf0b2a3a1441a40d1890a0c9438283b309c2034433989b10eb217042ca8099033a266a068c32516e9017e38f8705007e017c0688133033220d46be885081a300fc192805f091211ec23c8705076608bc5bb8c9706b60d8c1b382b51b4e138447b80bf90d6225c56980958cfe0e2202fc48908f61c1401f83b30b821d4c2c5888900be21ac04a806b10a1025619285c113620ecc571822f15d217fc0cb8b7706ce254a035c38f1a462a5467987de80bf1c141d983651bf2235413c403f8fde221c01f8c1f0c96222453283610302025413a827718660b64109805f18ba24d202fc06b112e20d402f8f071119017e01f8887183e192c04a82770426082c1b0827505b230cc532818100d6225c132833d111210e402f87670ed21ec43c089d1048e071405a8ee1002a1af433b860b0bfa1014223405f906a221c01f8361183e192c04a827505b208c46198a6503020cf418f833701ca017c44d8705017e28f44e5852d14a2182c36140bf8872071405a85410d7a355c4ed8693112610cc08c852719c1017e21c823100be071405a85410d7a355c27889db0d261a6421986d90231017e51e805f13950256443809d007e0d845328181183e192c0358889015a02fc5038c6511fa1dfc04a87790f1e2d6c3d08021025207245be80ed00aa000c06886c315ba198434c87370ba21b4a05fc03f110e299405683610302307c325833d1112156416c82dd04e2305c10680bf1aa6308c0288767132902fe443803f183e192c1b08a65015a060419e855905ba1aec33b82d904e2082c0358897106a02fc4468543082e05ba05fc835007e221c04e8c1f0c960d8453280ad03020cf42ac82d904e2083416e86bd182e2224035889b112e1b0c220843d0c2602fc3d181c917b2))) (q (q (ReplayFast.packedGroup 6 0x221c44480c70b82021441a8293080a0d3627b82958ad6151a063c02f110a2234049894306360cd402f889b1112021441a80e710ba224c27080c719ee0a4e37986391286038c18d8335004e0ad4546812500a23ad41a640c7805e2214042883510ba224c049807f052a0a4c38d80c686931b341a4405f805e221418d813b110e1bcc444835b112e284c4a18677066a082c013879f1db610742118417110222340098085106a039c07188511cce0abc0a9815701521fd405581f30ec61d9c02f435b805e221418d86f311121c44509867d0d0a0cd456a8abd0bc23a0c3ef435789c20ddc0dd42b58cfe18fc689413b871600bc442813b11123a241ab835b056a158c2ae8928856b0d6c1ab813b1d120ad40b28897111228ec33f863f0e2a1afc24687e086b704ec6c0889686af0c04017888502763a241ab8393072a225c51d867f0c7e1b1c38a87330bc6124c6214357805e2214444832187160c4a00ec40d00390ad6428802f110a2224541413b8276235c15a835b09ea108c440802f110a20d444980fb06ae223400983210bbe22245998d531a86250c63c889b004e07d43a48e0d0ec50d6e15a8357111a004c19085d5005e221404988351112136436c8b3303350d6629f8cfc86af105c09d8382856b0ad409d854119f904ee01788850276223404288350642252c1cb89d911350c861e487ee8277105c01788851452224c0a4889b1b4a04ea14ec53f1da508b63338664845324bc1208393139d080e18d8c7915fe06243c0876d0f6e1d9c6ad829c831f279c5fa418581ee06142bb818e8403102c0148025026107fe20288e4827b00bc44285410a6a20d469f88928277276441a403385be082c41a80e901c600cc449853709c213cc6618405082e08b43848203040224ea019c02f110a20d469f8391193200bc44288350a5600cc07d8c79046234fc1c884f903fe14fc09d889b027a21ac1148e35082e0f5c47283ba827b082c01788850de60c841a088970cfe3b6409e8ead0bca124c4ff4341843a0f72190c63f0c66225c1eb85d283ff0c8441a896309e213840ff432199fa225c10582df0fde3b520ffc89309ee24340ff8bb7195a00bc442837f072234fa143c26515a600bc442831b0de6222416f883506e22c245e9828705e6078c1f38391103a02ac47f42df85be0c841b5886b0682021427b888d080a105c44b8b050c8e2c2c1aa434186420dac43582df010a13dc4468417112e2c1402c432183b60b7c04284f7111a1064208899118ed0b7e2a182b5810a2232158c19d15650aae0e181b1038219142ef828704ca19fc2618add05171ae416a87b8850f225c4358ad306ad04f638a84db16c61cb203fc085106a004c44b86450cfe01fc7448a3b148e354c3638715042226e45ae407f805e221404288350026225c33f8645012622241c787ef0716214403f889301f634fc63c839105b2030c44d871f0b822ba442e82f307ae2fc2061c0fb071e19fc3798b21073e1a341998bf90bca01dc3f086cd05bd01fe1c788510fde078c0178885010a20d43798013112e19fc18d85530c8a10e444484e10a6a030c5e684890fce04f42e0889b0e222c84158801d0ada16245618bfb0e760e441bb86930d2e1f842a686d30b8a172c0f8886b11aa0f9c0ba81570fea0cac354824d050e0a2c10482ab06f602a403f83da856312742d982b102ed04f60f185bd0b8615b425c84cf0d7e209c1798ae88027004c2b5813c836f175c19586e8827b04f40098085106a13d404986e309b21b640cdc89b0e3e00bc442889301f610e4219889b0de634fc63c85070a0a08c4214856d031a1a942ec819b0d2621ac43b8cba833700bc44280fb111234fc63c839105b208c43a985d90b8221ac44387ef14ca365c50c413d802600bc4428085106a024c379819b027a224c07d879f11ca13d426c850708521b6426c86e3005e221444980fb0e6a34fc63c839104620dfc26086a4833700bc4428013029215ac449416b805e2214105893e8187138c29a8583108625cc5c84013805e021441a809308b6030c44d87110336138c211841d080a10e4347816b00262fec2b68b911c6225cc42888430a6a06dc2b38a7e82d700bc44286db0a920ddc44980fb02d619ec34182b510d614344d142b58c9200bc44286f300a2061c097844d1096131c621416b805e221407d87110e5e2c8422c87f50a1a21ac529816b14da2142158c9731085066e21184e3114e2e3437485d7134503fe45386e88187108c0178085106a265c06180ff07ae0a542e089d9110d03fe38e84e30b0a156c45785d70335030e38e8405005e021404984390a8e1c0c6ea84270c92383a042c093005e22146ab88930c9203fc06185410292130c44d8085080a108c2768443085201041eb819b91023332042c19b1aae224c0178885018615040a4889b01fe23941ac84f50db21394271838f0fde21441d681db077602120cdcd57112600bc44280c30a82052444d84c301fe024c32484390866175438d82b111ca0d6427a86d903361fbc5ba83ad13322b3c3ac819d0a9d0ac620284430852188428a83d706460d4c172852483371fbc1588b74818703fc01788850126192421c8d570866224c66e89db09ee2edc4b184f1132e101420e87f50db2116c06181490986226c221842908be18841918cd0818700bc44287f51112) (ReplayFast.packedGroup 6 0x1e943eb8045032e10ac139853314ce00ac546844d03961adc0b48cde829b08ec31d86f3152e279405f863112b2184c36385cf0b9a03ec07b87310e5e242c0928497144a157446b41259d26305c64f4123824a048c0cb8c6905a6194a080c4d110760ae40a68101029a20ec22ec31b047618ec71a8337019e02fc0cb85cf146d053619e826506e208ec31d8de1071e004c418894103c617045818e35109a0e44077814d07ce15b44fa889885730cf41328371107608ec31d86f3160638d41c880ef017e171436385cf070e004c035883109aa250c6f0813908ba003c41e83e70572366226ac197023628da268c6311091112e4a282a98552004a0cac9e3032a1d62217c5c70d321be453e892f012610ac3ec87d70f7e19e435c86bb09920c0a204c6b90d7a19e43eb8779085e110c2258409015e014a267c183107113361d783e8894b02744c14397829e278a0c1c3c91bc21c440c1883b1a4a1cc45b28a13111e158c37683d307b207142d08a1f0cc2377a0c1c18303570f246f0418380261c445098677098206ac418818307220e5c41b8cb7064a003c5368b49010e20f40bd87e70b6a12920c1c6ed03061cfa260c3991dd506ae41d81ab07aa0e6c0dc41ab907606ac0dc44af8a7e2482251c53f132d127673b8dbf0d0619ec1cc839b037212665fd8ad50a961f8223fc70b02d50b5616a86be88f719fc31f84c307a20b5616a86b888d718dc34c84c3099212fc0498461029a1d0439d82390d8e1b2438b8a090c1a1f741e68c9c88c318dc34c84c3099212fc2b985770f1217345eb8c930f95117600781df119e246c150815702e2217c48688e509ea1b7c579445990ca004c460840103c6111e0078c631692200a220c38b1665105629d89ec8823112c6a884428803078c288421f843e004a00cc01b002200641ff43dd886e100a111c223002509de022827684b7096c05443db9caa21b21e8c64915b90f362ba8a88878702d447843a18fca1f241d043bb8aba1abc79143898e221bb434e873d05a61af21c3c56318990e0e26187dd11ea1f542178743089602bc012830b0439029e27089d712e62edc053437b964a004a11ac5cf046a361a1adc8bb00250d5e38f8a2a868308ec37e896b12b2173c32942418852387c37d8d2f01f608fc1208aaa861719fc56e42eb8e221ae42dc873a85bf1f5c3b642b78dce1b7c27384e906fe2cec46182a90f8e0042157c2ef05d60282155cc1b13ed0a563f281f30ee1019e1a78066850f0dac009830b155a288c1f8422d8616004a10ec3f5155e103a0fcc04d089602d4097416b8a6a259a09ec0091b0621ea09dc22d0fb9021604285ac812715c466240858a9616aa03fc1b3038a1e02030c2dd0fd9017e0e88afc806b23240094033843a1002017c443089212f4092891d0a0d004e030813b110e00bc44286f305be20d418d803500be177c0098391075a20745438aff0696226c05580f301ee1c44561873d0ae20b6c3b987830da60adc30381f90f0d004e02f803500c204ec4438033111a0b7c009808508460a5466e405f8066223401a84c30c92024c017888500be0c6c030813b110e0b7c41a8897050e154c33f82ab15ba3c8c35c80a305aa104c098804d0f7100d60308033111a04ec443807f006a02141c883ad027a226a042c72100c2326404287f4827b1c4401788850636018409d888705be20d409e8b4d150e0d5c44940358e42078c0ba817b1c9a054c01a80a911ca0aba042c72106563b5a030c851071e017a019c061153a224c291802f110a052402f813b110e0c6c1c7885105be20d469f80fb18f20b640428033112e154c33f8f230187028c209812b164604b2051c33301c63ab42f2856313fd00ce0178885153a224c09d888700be0e3c42882df106a03ec030814911361c7c051886b1c6a1314019816a81472a74449802f110a01840a4889b00be0e3c428813b110e0eb46cf83410cae10046e487f4810b2a74449802f110a01840a4889b00be0e3c428813b110e0eb46cf864b0c6618fc435889706821312030c53f010a18fc44b86330c9601844354085953a224c02f813b110e0214295883505be0e3c4284085805e2214042889b0a7e2a74449805f0276221c444838f10a20b7c41a8d3f073a030c67e8896810b14fc02f813b110e00bc2e083ad010a028c1c7885105be078c57483eb11aa0dc2184c92d06121852101cd010236065c17f8202852733c445f859f0d7106160d8839f0309047e27284e1023d066e2aa8195833a1652063c67f0b8e36bc3998f230bc6158c359808e810b07ac2de85c30b16065202fc05f005e221418d83350416031c39986770cfe225c20b84c50bf617f44c686570a6e0212063c02f110a33cc18d8337066a009c105805f087204ec4438889018e225c51d88ab056a084438a8851092624f416f80e31069031e0178885098a33f45148a49010b150c449886b106a03ec71a405f80be226c06383d7111a04ec443802f110a021441a819b0b8201fc38d862708be0e443a78d3f0b0e224a0cdc02f110a22344a18085106a038c679831b066a031c02f8d250526066c44b821113720ad20cdc6c90e1e021441a889b07ae024c020819b127623942118880852700bc4428cf306360cd410580c711121cbc51d89710cee225c71d878d10d5031e446809300be226c01788850276)) (q (ReplayFast.packedGroup 6 0x21d22afc285064a157a04ac215012914ee29d885a8297087c0a5458996262312052c0a51189160e0e582c28b03354c6638575937e390413c4571801222a2173c20b05710a9e2ee82a70ce90b8617382e102e515ae536853c80630f1c2fb40138062004a223c44700250ade15b801284f709ec00940a5814a004a2b0cad900250226044801282bf057c00945519b32004a2a7cd9d002514f65a48012817302e4009453b9282004a292c9070025146e35080128a2b255400945119046004a255c4ab0025143e30c801289231244009450d8bb6004a04bc09700251426631801289f724dc00944ed9de6004a274ce4300250926124801289cf2c34009405b80b6004a26fc92500251376481801289b7240400944d78c4a004a268ce150025132e72c8012897b29cc00944bb96e2004a007c00f0025125e3e38012878f0f1c00944639676004a22ec7f30025115e4d48012887b2684009442b9746004a20ac89900250f765cf8012879725dc00943ab9742004a1a0cb7b00250c3e5668012861b2b04009430793f2004a182c81f00250bbe4d5801280f701ec00942a38546004a15ec2bd00250a7e14f8012857f0afc00942df860e004a16dc30500250a9e1538012859b1a1c00940838106004a152c2a500250b2e165801285930b240094087810e004a040c08100250b16344801285870b1400942b9859a004a10dc21b0025089e113801285670c3400942ad861e004a150c1e9050b20bc009426f916a198a136c391114a207212bc2ef029d09262ee8b3680fb01f400942218bba0924156820883970a84009419785b60b7457f410f831a3b2206bc79101d902f629185310a5a20dc45488a309c231b405e889f0a5a228c29888370a3e035c4368841115a043c429859d195a29b470d410f8ace0e3c4c08909158e1ccc6918211042e0aca06bc0bd0a4622a429688a30a3e2a942028417115a032610a89ae817b148c45484e10a5a228c29888370a3e0ddc250853d021e31b440983dd017a298c12b84ad08ae13da05ec51f0a6220dc29188a90a5a228c06b886d06ee14f440983dd017a18a411b88ad042a0d541c78816817b147c29888370a4622a429688a301ae1384250810f06ee10c4231808b013e106c17282ed015202f406481738586004a06bc3770a7a10c4034834f01ae288443341698442004a09dc89d001221ba09cc69900dd04d638b8c5282372c6455341078976004a080c42307f9021607d811b0b5a02143fc87f70ac60a1409d40fd87ee0fec30840bf906203ec430406f820e040420a8055820e0404090823b0c761bcc09a80bf0c262564367818900de0534518879700aa10a408180cf01f9015609a823b0c761bcc4ac81890272184c0808121020e053417b877f0eea09bc02a8197127d053609c86bb0d7a1a0c21e84cb0efa063a09cc2ff04d903f621e86bd04de24fa037c101020e18ec11d8121026a1bcc4ac8189017e1b3c1c882751462004c3cb806f0206033c4a1838f10c2150425d406f8de618ec11d827505ee04d44ac818905fe1db413989e501fa38ea018c06f006226346cc4107820e147c11d863b0de602fc318861312b21b1c21380ef027229ac2b6873b029a271c48c414d817e1b1c37981070a3e04e4535856d0e7608ec31d89590a5a184c077842712fa1c0c51488f2829732940094139847618ec4ac81070a4602fc36786f302020484296861308561f643cc8103019e04d40c485c50c62242c49f820b027104d631d893282372a042d54107817e1b3c31d8933047625640c486f302020484083820b04e228c43cb811b0206033c49f411b8312052443b41078236041c05f85c50c7624cc11d895903121bcc3098101024204e40a48877026a09c209cc63b04ca04e416982ff0ee61f6421584390986005453b86b8826b02fc2e686c70c7624cc11d895903121bcc30989e50202048409a80fd02720e1c43b8093144904e665d86bd085613243ec877b031d04d610980bf0b9e1b3436386cf0c7624cc11d895903121bcc30989e50202048471d87670f3a1e4c0818387071e1404408814b0aba154208dc0bf0b9a1b1c367823b0c761bcc4f28943066a046c71d8970820f18ec05f86c70de627940808121026a18c40a688c10c7624cc1c8823b12b203bc0808265039605a4055810704160e3c5698865001e04e4401808302e6258442f41cb91820b3c16988d904ea010c09f8543197623ba0b4c14d017e173431d8933047625640c486f30c26279408081210ee61e143ec87c5071e0e8c4f58149012610ac16388f4829b02fc363863b0de627940808121071604d6554845c8247248401d410182022bac09185310c761bcc4f2814c824b30a46f341238246040205bc051016602dc533844d032e1dc43e983330755048e11d863b0de605a44ac89e5017e24cc338812501ee1b1c2e785cd0a6601447498135024604c417b8905068200ac22684bd0d6e23d42b0872c829b18ec080823b0ce205341328125017e256421c80511d2604d42e285cd01ee005417b820b0eda004c1a087d7005620a425e85f90c4a373c47a41258c7608ec33886f3152e279405f861312b2173c092842b01ee0bdc16f416985fa08ec11489e50ce2305c1a0414d820208ec31d86f3029a2a5c4f280bf1266256430986710b9e03ec07b812507960bdc518876d0ca6) (q (ReplayFast.packedGroup 6 0x12ac024871f075a0572024c4c30c7214b401c885710d2166c38889fd07762fec34c8389125a0e1c33d86bd17ae20c43ef81c1015e1f446d1840f0811003600680ad10b6193c13281090072022429688570cee0b145e484c30d721a4c0918cef10d20eb41cb8c3f10a601244304123821200e404482c517921c8c27183cd00821ba44bd88a6801b0424056885b0072003405b812310a60d9c142852511b20f942c141238242193c29688570636048c4038245019a0cb413e828304260834024823b1945048e29688570aa2108c020898d0092174a05bcc39054a0cac5c68af3055a0b0a006c109015a216c418800d0246214c05b80e301e6294a091c83100a2193c091823104ea0bcc16182a5002f005c4034123864a005c40382a51685005e2a884231b8d00364188039021202b442d800d002e033405b8853074e048c118816082470144327852d10ae09d413982131c76083417b8123036233640c5812e82471db471382c10a022a6a05bc0510c9e14b42ef80390792215c5848c59024638ec10687c3024a09d457f8c7905a60e8c3298711016d049611d895b00820492091c85717a600fc17f895a821300e442b8223044e087c4278807048a0334196810907220eb41d3881d0b6621a442980ab15860a0c57f857710622c244ad4109815a216c1058223109e087c113880700720cb43278245024609f442983670212274c1ee86d5060d09f618d8283047638d44a8813904f90a0e1e680410bae1ba2091c0ad10b6082c111884f043e089c4038039019a193c29685df10ae20c45e9803f00a20bcc118812301d205844298371046631641f3831712b6069c3e98de7058e103a0b0c32d048a0dec0b0811501b2151c66a838082c30cb412289bd06c622bc385845b0a8e13ca091c03f04622f4c168852d00720f2449f8a531b1e2f5442982ab01de05fc50b8c3b149621a2056c41709ea013e37184e309ca052c4038551058a0b345e440398072219442a838b02c2360442a838b10ae00e44328581106239046928575009e18b405687250962033e55e8354815b00e443288550716362c091804f0b8e18b442b85e508a2178c3978d5b080a2ac436480cf09ee10e429c80ad10c1058601c886510aa0e2c6c5804f0b8e18b442b81610506178c39984930fc10a0e01c842082c3048c42a838b0072219402785c70c5a1bbc38a87310a9615343698331135e0d54202863d029b13dc29a88608247215401c886507162de205ac6cb147500e63b58038815b1bbc42d8acb0a4e141a01cc85710aa013c01c884f02c2214c31d86ef086e299417d81810e6a02b42708bcb0b8a01842ac80f10a6a048c24a40ad8e6a215c42a804f109e05844298861015a04841b98a0d0c120a0a056ca6503020bf431d86ef015a1564672806105ba0b643e582f50d8e05342d28730815b060467982fd011a03c405a80ad074a29bc77086bd186609d43e187c904261a0c3038b7d123a3a543f2443790aa00e46c9884e872f0dec192871f0e0a0c1c1c08455072e036452141618c761bbc4a18d4304760c4c71a8393041a084c26a8c5d0ca500e642a838b02c2214c111826510aa013c42b82fb19e600e4418887d085a354c67986330dde215c42d803b0a66125421b886101d22b2c0e48731140a1ccc3638715066a1a0c74781f5127900e619283cb149e2e5c031880700f600e221bc3370da21b2c42b8cf3158e1cbc34187e111ae152c31e88608813130c296844c85f72154027885710d233cc73b871109822b546df8683093a2fec2ae818d041303c447a40ed8432000e00180ec82c3215442b838b08820c4c43483910e3e118c0b082c5059a2f2427184f5084616720b0c71f08c6088c0aec44501030cb41bf8381039605840ae80a9087a144404082b88393352c3f0848d1969013e0e4886510aa013c1c58ed48393013c1e6820900821dac19a83190d961cbc3cf86770dd21544122404f8416013c0e48865098a28ba0e4c63f009f013c427820b10aa0724432876b042e084417d43cd868e174217dc09d10ae19fc51d8d8b056a1ccc3648715092624f43f087dd1562354c23d80f100fe14b452f84c3079a10220e4c20900820d4c25584d7145a12ec33b876b17920914509872f10d21c3c1eb80fe809f2154105826511c20bf4262885b0426215c027812100a20dcc5fa81c90666038c1b08a651c760b6450c41c9846214cc42b8a53182603bc4738853068e129a027c8550416099447082fd098a216c0208213041a082417d885510ae1dac1b08cf312860cdc5ad83d90d960c7c3d1897103021d9c0e487b1011a013c59642fb84ca2384109820d10ae0ccc51b80cd100e154433b82fd06c2299456e82fa8413215404e885703e610dc286884f0656192c17e85db054a0824118825917ea09c442988e1098a216c3b580510b51176e105850d109e192c10f88650ed63a322ebc71f10d202c45db85d38a7221822e8c20310a5172e27089d685af0eb438f85c103d61d4c57d858b0829080e1eb837710d202c443041fb842a0c6c2e5823315fe07ec16b82028b9b0e5447a43cd87b20f5416983cd0f010bd617a8ea08b73083418e83348b6b02cc35f45b387220e9c58188528b5f0e7c06845ab80de291450e45a989aa250a280c5011811167e3488d048b3b22bc45383808b33179425985958c82) (ReplayFast.packedGroup 6 0x2fe471880b0c061622012c603004a0032058c8b10072220c1b48541015a38246fc40ad881a051c0a08063067d0176073800c807300e402e800d012b025417e83d9034e338a04ac3c9154d023e12a829f168501d6186830480bb00e42c4404988ae37da022c52108f900e64718128804b0774671401f83c600360128853001a007c470884f10ca18fc01c885715f219fc76c8059041e12cc1d384930d9e167c19c8029008a20c430e8284808b36343b38d750f6200fc5e982f7048d009600688650c7e007c4708bf9109e027401c8857151e16ac1e68045106236345848ed900b207ec24980951aea00940f88868808b0034432863f003e213c02288690162218429c867f0b3d011600f884f001a2194547863f10ae048404e88e117f207ec26a82310b560f3401c83ad0e3e0094022867f1db2016479185a30052124c55888d9184a0c2a022c01f109e003443288e10b5619fc76c84b3080a171427b85410a72150c2cd84330e31007e01c801f106204cc1b58853045a1494016842b03d223642cd81cb0e3e2dd41be84630db60cb44c288070eb201740b482ed051900b61c883ad103a0f7c46e859b01de00b200fc00d10ca18fc00f8553042e1b3c412401f8072215c00f8391075a0e9c022886910a602c418d826d10c20f3427085350e2206ea00fc01f0091011601c800d04ca0274432863f0792215c1c883ad074e20744348853015602c40c2813501a60c6c1368aff11ba218407780f309c2275c42d84c3008a1a0447a823d1279012601c822d06fa26dc0e582a9054a01244298075065a201c04782d7075621a4058814c811f0df41528075065a201c15481cb0dce0484278808f0a8e1064472408f8dce13c429886e1007208b429b885b011e2f24269855b0b1e15b40548cd900f6069c5b9408f883e239203ac039001a0124429837d05520994432863f0792215c4cc838110d21b7c39180b11792218433f848900aa295442d853300ea232c791818501a2022634b838280eb02c4430808911ad01261be81cb045a0c941b2899903d9007e0908039009225d41928365153208b412781ed13be036400f404980720124195832d100e0de411681691cb605ca024c85300921b54101837f039601d4298800d10ca18fc10185c7125e0c6c090803904ca0f2442b867f1e460224434870310c202fc54382410186031a044c00d10ca18fc01c83c910ae02c4677842e80eb00e4006822d10ca18fc2e3892f04ca0f240f580750cfe21a46df86990b5d0126090897310a6012401c800d10ca08b404488690162218427085350a2e25f42aa8985084e10f453e84a109ee1014212849f05ce3b62044c0390b821d1c012404990a60034432863f10ae14c402488690cfe3c8c02a80890826038c0518a59011d022601c800d16ea0aa40e588650e3e19fc79182650c7e0f2442b80d10d2606543ac89e30b2626145e480a9019a12240558a3e80ab065c35d82d105a62bfa024c12112e6214c01c800d04ca219431f83c90e6a02c40c282b110c2138428e8517084e14dc42d84c31c3e19fc022c9c10f721afa016c54106d6273200bc40517b60c8a006c049007200b400683a7002e0e5c50a402d808a003601c822d044600b46798049013a003442b80550cee1a0c16181cb03d601d44348711093101d62e08afa808b214c024809d001a00e4427813910d217040228054805b012404e800d0072015433b8727005a005c0228223045a24b416181cb03d62bec04b8869009f0e446df404590a619dc3198039109e08ec03781390d261ac4434835704e21b5c105804f002a17da00bc02d00aa1a0c33d8677009218cc04e800d007225e415083a7015a21a4418884f1b7e1a645fd82350ada0634022801705720bcc20a86bd03ae12e42df40458ada215c022402d80aa1a0c33d8677009218cc04e800d0072215c2e088691b7e2fec1c8856d031a022442982a1106202b44278235005a01161058227043e201c066810910c215e45128277127900b601c85c110d215b40448853064a18cc00b82b9059610541f1815f0c12067a00bc84f00720a84418856d10ae01d400b80cd021221842bc87e50fbe289449e83171c76302c022802c821314d448f4017807202dc00b40ad844608b41b282c3039607b2044c039067a04e4058884f10c2088c11684e10a6a0b0c0e581eb085610b401d884302d625cc4db4055809218cc04e800d00720f2402a85c110d21c446df869917f61aec0c682d302de04e40684055809218cc04e800d00720f2404488690e2236fc34c8bfb0d760bac0c682d30a6a05bc02a80d081130124319809d001a00e442b871f075a2b8c4bc886110a6013c42d8acb0a4e21746d08831039207a42158cdf14ae213a027c4170a7e013c27940498f3e012437384e309ca013c28a8ab8809301244348041079a027400681b70dd20c941968853100e02c4211814c80930f3404e800d007200962e0871f0b460b5a006c5df007202b442d810901120034427822d02460b145e484e30e46009402483cd0a1e010421180fe804b02b442d81230c9219dc26186b90d260f44084803901120b145e48f23001a213c29685df07920eb461f8861086600941a980410629009626186b905aa1a5423e8ce1004a355410e87b90ac62d14163412380720034427822d021202b442d85df016e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad20d7c32d0ad5050e07580e51279041e2e78e9a81db09746798d25194e0822060c6770dfd026e38f80248073130462e8d97143223f41ea402f85520792003c05d11b6001c295814d1452234a003c007000201741c58475005e00340da80e71d7e2f7c1ec833b18360b4c10c87a90f0100be04d809d08e20fd4003800107ee0e2c01c853f0a6a030446388d3034e1924221802f07b20cdc35b8d7a81832b24007850907e5026e02e88db0716252c54281c30a620e440068a6510e2088c007809b09ae12ec26e8adb08c9026e32b870106a501761c5809b00ba0e2c2c040b5813a2c5202ec38b00ba026e1fa82b480bb02d4622809b00b902d61c580b481370e2c04e8d8b1aa6059419a855301361c5406087330fc2124c15a40c18422085445a409b9b161cc439786850bc23a0c3f04091801e00e438f8d9f0f9e142402f85b70b62072c58e875280af1c54237838b013a349451d80911aa61cbc33b81bb018203a408380ed00ae026c16c84ab1d361b3c2e787630669041e1c58715013a1cc406080e90a9a11d423783d307aa0be40d78a19126a39145be8c54818311bc1c58d250e2a027451d8091028606ec3978d530e62152c2a68475066e0cec4a186cf063a1d8c011802b026204b40d780c107a60be435a86b10d6e286450b844d0f66140c121860f165d030604e838b0e2a28ec048872f066e1b3c33b80ed00ae026c16c8e9b0955015e076846f0716349438a8a3b0122050c0dd872f0cee1cc42a5854d08ea11a402b89431836156424e84aa80af354c04e847501d2041c367831d0636030455f87750f9a103c49a8771035e06245a087d907b2141402b86b50d621adc21f84b4820f0274369833503ee1d8a076c46f0716349438a809d147602440a181bb01da003439883910792041c43d854b0a9a141407d886d01f203bc090837303a211d42ac8325093a048a083c535020d07461cc8d4f004a21b446b8aee83770e2c23a82fd0c960d845328d970fd6286404d82d914f62f9a0a1c14d0a56147c1c58d250e2a1cbc33b8124823f161c01240ed8716348a048c0ed10fe1c542a4838b0e5e19dc6928d23001a003c223853d03a2024440140ed8a920e2c17e83d9034e06d4223800c81231444265402d826622b4076836b079200b40068b31131206ec048402d83b604cc456842b005a1852076c133115a0c6c132812111b6009414385c1023e05944a183351a4a009c679825d08e61d943d6878b01d9047e14385c1001a159c1d6811f11de222c0d3842a823f0a1c09988ad0a8601a418d836b16a21d6c0a18d6b07ca236408f8335039631b410582ee837703bc55d842a82f705ec006417582ea00320dcc2cd0aa1067e08a84e1078a03820cac2e50ce905be5bf800c810f021c006416189c60c946da415f8e2231f20aec38f001a078c200800f0a1212f43f8415b82b600320a6c5310242235c4b44147839607ac04b41418b9e39f2092c9211452031437184e50aa22032091c3470d563a6208ec19311ae047208dc6a910320ddc21941098a2205a40b940e3896e21ba069c16909bd03361c78a3a818b105c14e814a81870274087884b19b102fe0ee800c816321d46f9887a80c301840c680d0812b00e43b540479a9e09840dc8395117100e6007810709e20914041850909ee017c01b82e0804b0094426804700720c6c471811b017e19fc15a872f1daa0cdc01584070e2a1c4c10880e31279011e08d8047004a213401c831b11c60cd44a18d53004e039c00688d7121e03ec63c81f50ec602542c4404780720c6c023811b066d02960e08d550261011e012884d01ce003402380a480eb0834119893f189231e2012c0251106046c01c8af5123201d478388f280eb0094441864f0072046c4a1831b066a0834109820b15ea2464090809d11c604a46798a3709aa0334118826704d201d46928add08121a0c10e40758a82337427b8997195a2004124845a804b04244878025123201d43af836b01a6030c08d80b100720c6c04e8335041603140a0827f11e610cc077852709e2136436c850708521762084c0b111ad0096058802480eb034c03a80390236238c1898a830722041c00640d381621502063c417138a139465540c3816200e447181dd03d2003454188c48163166c023807586122312023c11b007234940788d4f194e33cc12e8c5e8073011c05888c5023600e444188b111c6030c42680090a46031c4798075001a2aa40de8e211292159c38982c705a6218a03ac047116200e444180c3109a002406384f9086601d448c866905d2002427c84330cd20da428d83cb0ac901d6061884d008e22c406388f30236238c258870f00e9031e01c88831162030c426836900d209ac6c289190c0600342a78e64818702c44628047023600e458b40b1808e00e44588883026621342cd8d7d11a20032023c8e3023602c442680c311e6354c679804712323b5415a8a3b1ab6101c1254047818600e444188b1008e19a446b8432808f011c058811b01862e2c67988f30c9222c4006811b013a238c46b890f08520724398870f060a07846714047807202c4426811b013a030c5c58cf31aa623cc44188e301ce348c1308337158e1f7c36586d10f2a2df43978da3008e19dc25581a9025a0d4408240c38072220c058884d087202fc48c86571b9212bc371844f0489) (ReplayFast.packedGroup 6 0xb645680d30336071401b838f0059071646d84411181066e069819b05de07140cd80d300d3001c424836900d236142a2830904f602b2184c21b02d2200a0e2c19b01a60714177c8c1054b09b41b281cd845a15820e2c0d3033607c4192812791de001c424800906d20cf41328037071e236c62d826111720e44275835d01de049a0cdc8ad006e0e3c02388c101a608b44a188c104da034c01b80e710920dac4c4854107de1d6c1234047806e0e3c46d804681a7236c01b812910fd02e600f826d07b900de01b80b901a61c4400388490716236c0cd88ad038a21fc004815f0d2e1cc46928eeb0ac603c450f41c58716236c17e8d931cee0f64341867b038a349450f419b8716236c59940d3806e02e400388490792034c0ec81cd0152099c0e583e306fa1f6c2dd819a81a7026c19583ca806f034c01b82ab0171034e46082a503be073c054841503b620740e583e906fa055c0b882c901a60dc442c837b0dbe0d0434540d381a60c3c40142a591820c2446083ed0796105415282ee87cb077c0e780a907c7026c23181cb07120df4196817111ca24340b943df805a212201bc8c1013608cc23183cb03be073c20a80a903960e241be832d02e2200c472803702e50f761f883eb0497092c20a40b9817211621ebc22d06ca0f9a184c309103902e60038849017e15046568bb701720f2e0ba817b02ae0f2a1e9c54106450c4e1c5800706260f641c9839514150f3e03e81df02f50cc6336866b0afd0cae19580b8857b056c198800d103a0af41be426f845a09ba0cdc09b04ee09f40fa819a879b021c0bd43cb8106200a1e2c99b02a602a21e0c6f316ad0d6e1ad81cf03be105426643bf83be02a212ac09b04aa0ed21c4c09b04ce0e221dec26b005d0ede18480a8876b054c1c043b38cee0ae21d6c00711790eae0288190874b080c13581f7032a04621ccc21304da0fba1cbc08302f50e260e5837e870b055c1c04363864a093c7738df886c30fc41f481df10390d7e0ef83e686af1b3c7054323864613da1aac48b02490d460ab8174868b0c54437416b823e07d40b542f583e20bd2123c24b048e02a219fc1f104260a0a0d0c5cb03422052137c36b03b60fc20f2c4e10a6a07d408f81e51085059e459825501520cfc1c7898102ce3c446918d8b042e0844072826e867f01f40bc433180fa0032191c42502f50c5e104837a804300a40108190862b22cc09484b6861b0a9c24382488617355c45e430980fa05ea182c69301a10c0e214852908910bfe33b82230bed0bee02288bc85eb082413e42e984121ed4174429b8cfe0e1c791862b0d72132431586bb0b8e027402a8dab060608fc3dd87b705361f7205cc2a50172056c1c242ef82a60df2174c09b04120092173c5190343068414f42e582ae203a170c69304ed0b760ab847685af055c26842c782b605d2160c2090cb50ac604d828284af086c0b4880e82ef0a1c12b828282cb0e3c6c5898102ce2f64108826e82c705940b1400d82ee00320bcc179001907860f0800c839b073400641cf839e003203ec07d0019020e041800c83bf077c00641d983b200320edc1db001905560aa800c82a7054c006415182a200320b8c171001905660ac800c82af055c00642ab8e6a166a150c7350ebd0a7e39a8596853b1cd435640258eb20092143c74f00490a0e3a9802484fb1d4401242778eaa0092139c58b004909b62e0802484d7117c01242698b220092133c3bf004909561e0802484970edc0124247876a009211ec58d004908d62c9802484670eb4012421387660092106c74d004908261de802484070f5c01241fb8e3a00920fbc71b004907d6381802483e31c1401241e58a6e25b20f1c6fb06a1063e325818e83bb0c6c48841d18dea11aa0e3c6f508c1070e1a28b468377171c228419f8652067a0dcc6d906bd06d637d8b00835f2f143b541918c92102205bc21f016d02b61b480ac824b0fd45584031843e00c2063c723128d00be390802e811f087c04740b98656145203dc82d0171016e03d805a818317540dc405f9c5a031a02ec0090cd213e42194057866a1ccc10580c0807325fc494400f80be0032003c38b000e003c4a58d2518420b4c23a8cf31846097450f83cf091d003e007805d001a0e2c6a980070072177c02b81bb024a0cdc19a80e9041607b476d84230ec607cc29e83fc824b33cc3658a050e5e040634187e0801f0174006800f0201017602e8007036904061c5800700720594271854919e6049434187e115aa0402092c4e31426040601285851d9613d40ac810081231614012405d8072147c298852b024a053201cc1c7001a00e402e8191001e06bc0488802832300e402e81c7001a0e2c0e1894b07b20e44179800f1b3e0774401819102d2308c43f4191810605cc15c866f1a2227c40bc819103a1077638e800f1b3e393c7198e5b10050246284805f077e024201cc05d004a071c006838b11b607740e183d905e6003c01c8a13035e21fc33b84cb1005077646d8025038e00341c5803910fe003c0d7880301061424069805e838f017446d8d7d03ba06d61c581c7036a039c1ec847509fa2f7c17c84fe824b0a740f6812483bb0534295851f03ba0494295805d03c5077602e814d03ba07940f6c2c5059a11920f2c52b03c7235c48541dd88f2121414e868a83a3020c0b984e70396)) (q (ReplayFast.packedGroup 6 0x248c12b870c805700ac003802b007e0194016807f0b7620ec31f867f071633b415a872f1b0200e410b87150e26158c41b81251436071203fc63f0cfe09941c58d81056a3b54397835d0ac615741fa82170e2609e428f8539024a1de41e884c301e20be435c805314be01fc670857080ff130c33f86bf06020be41c5867f1e4609746c589270fba01fc1ea40678e561c94258405b948e028c59f403d85720b0c03e8083037e098a015c03f0b7600b431f806500b602746be809b007a22dc0158209062e07141928307070a1a4c141814f028a0acc033402b84ca00ac2b188b70cfe3c8c6be81210c7e22cc44e836f063601542a9808b0b8e178c09287130d2a0a6a045c89d0242080c1a78109117a14dc40a8431014e08344ed808a8213026c1328a8707820e44118838504fa136c349817d01a100ae33f8f230c7e14c46858ead121200ac09281e5097e07040d880b385161afa01ec03f1afa06f404d802d024219fc31f806509860b5435c8693038a22741b7831b007a22f40fa827d050e068c13381670152055c1ba807d0212203a02dc5bb14ea19fc1328839065e18fc0cd805b116e0f4426181d90d7202cc349817f038a22720bfc31b00aa27ac0c0817f0695016e0de854309e21b9c12282830832016a0ecc09b0986336435c856d0d26047c36d82868337147c2918e3e828f08240ec411f823e066a032c065000e051a0f2cf230b5a24241aa8d0a82cb14c47918ead0bd217942b185c9155e08020a3c065007e35f40714065828e00fc0b2802d106621c41c5830f00ca026c10482ba83b3056c1c0406590da0db4438806510ea1914258852d0642076438a87130e4a0e4c1ca86851bda23d2032c1bd0a860194373832d18da1ff2032c11f00ca0a0a0ecc3210e661cbc1c983950ac6157436387130bc623d420280ab11ca0a0a01cca3b1b020c8438a87130ac60e5401c41d7879a2ffa09bc6e309c204da0e6c1ff0bd105960a3803f005a035e323838b042a33b433e8685129a0cec6ae8d25063e281401483f50fca159c06b414781c600b445981ae823f0764141410d925e23d2069c63f005900fe069803f054a09ec069803f04da073408f836b013609b40a3809706fe075c36d81f90219047e136822d06250436136809b028e0dfc1be832d02c5034e069810d007e09b4016811f04f60bbc33f863f024207940f5411f8c7e21c4136856d04e6047c20a887b04ee0c4c06686cb0e2a154c0b242778a560e44109827710d90bbe04d833e83d709b404d8561028e2162086c02d0c8e00fc136867f021a084c0f2809b060e07aa0f2c26d03c9043608680d284ef03ec495410d805a048401f82e106e202e2069c0d3007e09dc136886d106607c4109836703d2043213bc0d3007e09b401682ef106e084c13b80430627007c1f642778c8e09b4179841504e62f8413b42ef807e0ac611981e904da0ac2170c215071e3b52158c54107da105413985bc81a7034c021802c81a70cf4069427b846600fa125c23307da105413982b083cb0bcc20a86bb04e60b8208ec535023904361cc841504e60434507833e823b047c0f2811d0b7907ae0f583ec81a700fc00f826d01a60dc404b824b07e1034e01f801f04da15041e984f70b8605d422980d2841f09b41198096807f00fc003802d04f60bbc41b883b035e083a177c02d007e09ec41d838b0cfe18fc15a8a3b1b022a0c189832109261c54389830105f2173213dc27b007d0b8e34980248507095417741f981220a0a01fc02d116600fc0d7c38f05c5010e1c7867f0c7e3b5410882170cc500fe016803f035e20e433f863f041e22741b7831b0aa6010c45b853f012a3b5415a87331aa608445204043841e227402a831b013614cc0fc88bd150e0f0407d839104620e141db8043009a0a3448b817d0a210ede0978b41122e131c2da41f98a6610e4107889d013607d408f816b03ca109c01d80ef03f2237463c8391122e08c41c2802502fa10d426d420f81360c1c192820e807b14cc21c809b005a18fc54383c1072208c41c2803d05e6144435f817d098e245a1c2c32b02d222041c2880e807b0e44132828f051a00f4021820316820c1413e41af805a02fc2a081af06bb13dc20282b4865f1bc4379813a808f027419787290da500fe016804710de00fc438830f871a0b8e17189810422085c6918d8b127a050c61743099a46050a171c5691d15011e1a282e3005900fe01f886f008e001c41942f588660e92177c389015100fe01682e3007d083e12a80a900fa07840bd403f808e20e4016867f0c8e085402c8a1d0406363476c820f0bca01dc2e286cf0b3e154c29a853f1aea10cc32e89fb007d011e023827b805a150427b840507160ad20e2c09b05e906f604d832a833709541c483b681a716f409f811f1775011e43780bf005a08540d78ed4806f00b47358594805b011c01b838f01a600b46be83de808f034c01b802d0ace0e3c4608007037a212402380091036148c2d686b707b1011e4608047115901a60de8567111500b601680d300d2049e1b28133074e0f5c1b181ea80d3049c01680d300d22302093c02d006e0e3c46d88ef01a6049c46081331092039c0a68bd9066e0c7419d83a704ca1d8c1eb81a71b45049e016819b11de034c00388490012149c1928369024e12941a3402d915a00dc0168f131091) (ReplayFast.packedGroup 6 0xfe0028001006e038c030800d0e221bb401684cf0a622c842ae8563064a1434509817d034e034c01f808901460a04095813101de0134091839119e2280a01fc02d001a00dc50985311642158c2ae8165116e084410b833301d204ac07780f50b9622f2002c00d0002001425b80611ced0016030800d000200142678037007e22740a4830a807f39dc00640058002001c024889c800300fc1fa802d000200140648870800b019c099805a800300fc033802d08de119c1fa8005000225d44388647042a179a033c00d0e2200fc44f800d0dda0fec1fc83b0808f00b400680370b8e1bb431687110a6215742b180670e5e28740dd80a30422011c140808511f22b0c72b869f0741019e01b85630aba0034388802d0cfa019c39580cf0fbd02261ab8552810b00dc298800d0ae61684059816c80c319fc016405b86ca0e9c04283d6807f0034388803f006e14c4376802d0c7e19fc51d80f707760e1c02d833305020294149404980c200b400680370636154c0c281490e2214c4376863f0cfe28ec1dd83870112016c1998211006e14c400680e901e604ac46e812d03820122074c02d13fe35d42f140d9839e077c20a881d0152072c07482c8807f00fc1e48061007e2be4016403f807e157c1d3837b02a6073c0ef841501520c1c0e586df0e460d044a2403f81b202740b188371066003401b8149108a00b401f883f0c8a14b40444153879a054c0ba4089801a1c4401b802d0cfe130c1dd8055070e030c04486b8807f00dc006803f0a6e0d3c0e781df13b6255c2564163801a036401b816302ce21b20b1c00d006e05240b1816710f5058e0ed803702c600320b3c2ab04dd050e01684f5080a2d7206cc143001a1bb401680d9106d054e0ad89448287076c0a18037001a054c45481638a7200fc1914153805a003437680d98c8e00b410a867f01b2147c2cf40d9801a1c4401b802d0cfe061c5fc838707761fec5eb80d8828700dc0068149106e076c0ba839702ae010a09ac1db050903de0068711163e00b2066c1e90a82033206cc7dd01b102fe00f817b02ea01f40a98371103a10541f34077929e054412d4059863a050a01bc037005a191c0068711042a1bb413280590cfe0b847348af919422fe403b84b3080a1f842e2854b0b3e1cec3498ebb0449010e40b8812806f003401680bf1cf600dc0f48541005a010c0664037806e14fc0168043003e03365db832b026900de05f803710ea20cc006802d0cfe1c441e4814d0cba28ec59080cd003e0184191853510f603dc43683a7068e059c1bd829d0332171436e85991c16011c3ff821106920a6414440f780c2003418d80f71a7e0f043498739038502fe016867f001a060c05f853f012a284a07bc02d001a19fc31f80550b5e03da09ac17b09ee05d4041815707f903de18d802d0cfe18fc00686ed1636284c1c78b2106962b0c09a8d3f01e603dc2a5857d0fc21fe46ad8076817f058c0c1802d0cfe003473b80be8307058c2a081e908561d6c40e4163801a058c0bfc0070305058e016863f001a19fc3888a3b071e058c26780610a1a05f400781e1059e0b6c12881cb02fe22741b781930a6a22f469f8391073e0c141784193995a13dc5db81e707fa055c410417f812a14d40b3417d82f605d404182e482cf072c32a83b91b4e0df20b1c00d0e2200b451d838f003e0184286814782f605d404181570f9d0186016800d0dda18fc33f87110b8e1a646df806117f502fe01688b3035e02fc1e9412f85ce144a092c0a903960df206cc6f911f62b0a06ac57f066212b4176829c81670354095408586c6066a01fc1a1007e2052024c39d0aad00fe2aa81748057084c0f8822d0136274c1928975045e0f9c0c982e90aaa03640b14029836207042d280b2801b00a40068d7d007d0036014802d005600fc00680d3024a048404281f10426026c192822f0506077c02440858a6219fc58d805b042e08440e6809d07920bcc11684150d7621b40be819706360212006c03f005200b40068125842a016a006c02b001a0f840d140e982e20df2006c02b001a0d9404d8325028e0c5c0eb400d805a00fc014802b00b6082c0908371045a06f4092807d057205cc154868b093600345b982dc80b719fc791863f167e03a402d4125805a00fc01583c9037a08b433f8f230c7e2c6c1418319065a154c02d820b0422049405481cb09be0b0c043808309061a2a092c1bd02fa054c092881301060032092c09d0a620154042c0d1024a07042648d55010a04ba092c6530249047e0b382ad02fe1052050c325014100a6016811f0c8e00fc10a867f1db2016457c8bf91942179479185630d9e1f743ef8339100a1f44014840b07a2130c17b86a30d71047e01f802d14ea047a0ecca750059073611981a307cd047e015802d01a6047c419822d013608cc0de867f03460f340ec832d039a20f41058083001a0de40b941d987020dfc0ad844a834708cc1f2411f8056076c08f817b01062202081c311020502861e7828280e7080c039826b0141066e0e783be82ff091c0e783ea82cf0fa41f881df048d0516119809b03e20d946fc822f064a054c1e288d506bd049648b8bb50f0104260038836814f07d4041816905960ae43398511046a0a1a045c48300ff0cb416b406580ca047c008888080cb056c08f81790106229a01cc36904a6))) (q (q (ReplayFast.packedGroup 6 0x73200bc217002e0822009c0130042082c736893f1072087407380e28043004c1b78001006220e41a28d7d004100c61c58d4f01d900860ce8041038603cc6fd80bf049a0082009c31b0002004c1058335041a087c1c78253004200bc059834c805f087c106821d0406010420d83ff0306028c0a181f704d606540394021848a07ec4cb84810a8e056411e855a8033026c37440138002004c1c7819d0406010400c8037004200c40208203033a00dc0178546804306744cb80210a8d00de06b80bf014a07ec27180fe8033067402081c301e6082403680bf07fa07ec19540138636004c6be85670252015c0e18832802706746928cf304ba1d943d38041002600644cb80bf0063010427b84f10286035427082f4803306742a38019004200be2708203008213d4052814301aa07dc13583a501ee0a9c28587cf004a037403d81748043138402081fb047a24ec27a855b03aa035406e815507fa105410382c28033010406b80bf014a07ec440893a802706740208265038603cc036820903ae07cc1fe40018026000400c8541012a00bc2a08021041a087c5684021808205e40528020805f00bc04c81d303b900be0e1825f068900862a0804116560c9c37386df048a058c05f821106190066000871100260064737889d0e62349477585630736355c454815f01e233c200cc013000205246ab84411179004e00084cf000e227400984cf000e2274789800711ae066445e832b1a7e05f41c8800f03960dfc0ea88808027001c6be81490a62038c1d6821704120ddc01b88b70986192400b40018062004c00c80cd071e04a4000886c8033004c01882ab1662076c00c821f06a2010a00cc19d1146192405e8b3103b602741dd8711079209bc1e6886d005e008400c88a90876057c2b98a4b0e561a7466c81810ff627da00cc539132e0062010c38719e616e44b881e500422d6a017c041058e02fa009c031002600bc04cc20d022100be2a08041019a0e3c0bc80a5128603ac072832715aa348c27881430ad2091432f8294800301040e180011425004e01882ab005e082c1d481db0292083410f83cd0132004c5de807f1019004e10f820d048a087429c8377006e04bc27983ff016a004a017cb3104de067459881db02921c4404e8041079a026405f8629003223ac43d8bbd070e14b40c3865f0776030c1c1401989c214e41bb812f09e610d400c80d5005d02fe06b816d028502660ed82c6802714e41bb810b15da265c09f829f0132004a035c1af002e035a02cc723036d00c6018820b00d60e3c6b986830cf60cd419d8d2300b101ae018806b041a087c12280b509e901ae018821d04c602fa018c257023601ac0a88031016e035451982108063095c08d806b02a20dc402081dd01ae00c433b840502f6205c12d801f0579096e02a82ab029214ec29684c30322030c2218d55178105ee325846c80d70e3c56a856900d620cc789886c82f3074c042415184ae046c1b8817904b6029406a83fd04c6007c0ba817b02b2054403e8143082a02a415182c284c70dc415580d909f5096e12b8dc5069a007c1cb87ce82f301040b681dd01ae050c05283fd02b205d40bc8997003e073c0ef82bf0a8e0aac0548377055e0fa208dc041038603cc10b822d041205b433b811b07fa35cc036411b8386046c2488d3d053901b610481c302da050c116804101e605640ba81cf03be01b405482510521095e0ce8253841a08c610f8230846f0aac1b04231848a018427a422782861194067808480030bfc000422593e60002111ca3500010306060800083db07b4000405d80ba000202bc057000102de05b8000802f005c000405f80be0002062c0c50001023e04780008027004c000421f844e000210ec223000108667698000806b00d400040098012104210bc4ab000108562a8800084230f1c000403180620002106c21f000108262878000836f06dc0004201856e0002019c033000107fe476800083f3002410e41eb895200020f3c0090ec507960048ab683c3292400041dd8dfe00020ecc8410001075e00481dc83ab397400041c386a600020ddc669000106be3c680008083010400041a1846e00020cec4c50001052e0a5800083331e7c000419389da00020c2cb8d0001060e274800082ff30e4000416d89ae00020b2ccdd0001058e66580008287116c0004137892e0002095c45d0001048e4da80008233370400040f797060002079ca2d000103a6166800081af17e400040d58bde0002069c0090431033e16280008193107400040b58be60002059c5f1000102962118000814717d400040898bee0002042c5fb000101de2fe800080cf17540004061882e000202dc657000101360ce829e8093092414e8118808f235c00f817502f6369c041807d075e15bc3e7832900ed00fe00080410bf60e9422d40399e0e000201bc001008223b411b80d4805b07ec04884e303a900361ac80008013177c00040059aae22a2000c03703b200dc006802d00021bb400283f907f622cc01c812101ae02d443883190636227c1b4800913d2148c6af4039801a0004002817f1165001600680611cee018400680010e22001419e8037096e00e401f8dc3027500fe00684cf008e2c8201cc001006e038c25b800d0e22001419e834704a600fc09d803909f215cc45b88f90d26185c09b85c50285) (ReplayFast.packedGroup 6 0xb0c0e588d88027004c02680170026000437a8699006618d44f2871102be377c1c38043016223ac65d8e630cf633ba021c0010dea1a646ef856d055600cc5c38b311b7e0e44388838700761384385851d01de045c20a83ed03360b3c0288cef0cee010a028c0010dea1a646ef8577012618d44f2883f10ea0144713867b11e901365988134808700cc05b805900860914300404380021c2c270803b00b20d343e780c9119a013408a8def00861554070401780260d941558b3106b5004e598806b0026000437a80330c6a005c0ed87110d3236fc5fd82ab0722014c00084c3038e21d2036cbff018201fc3fe406b80262cc41b8823705be066c15584fa80272cc40b3801280bb10a4004401396620aac0008dbf0722025c10e819b002605c426f404780aa0342019c00d007200ca01bc001042607c404d865a8067011c0198d7d107600da019c05b008e00cc03085671afa20dc18d838f066a1ccc105867700ed002e1d3814506ca0d8c0cd82ab0015015e0c4891680a7309435e404b80021bbc31d8b0900ea08ec0378b031c6a2a5c0cb81890ca61d9c3b4804b03821f0413a88950d3e0e8a028c00103a227f2024c001045e369c102404780c2011c106814b003605fa023c0610081010e36e86e500ce301a020c4f50db213d447286e30dbe138c12282150182033c603403386ca00cc02d822d043a046414781231b52100c12786d7022500fe019806103c213d40b48244805f362443a4011826e0042016c21d06321b2c12a82830e5e144403e83b28037056c15e801383be073c40e81248003004c000820300820c940b0809b0dd2006c0608215019e0042009c001005a00fc0178345002615044cb8043019e03a427740438082004c2a08997042a0ef40a180850296082c1228e6d04462fa2017c203005d00fe0008257005a080c017834502f60e2c01f8e3d10da21c40218874807f026c1018013008206f40248215077a09143748319114e0cd40a18050805f01040e180f3043a082428680bf018e0ff2016c203002600b40f4826d049500b6016838f008e004a016c02f0026010404d823308c600b40248433042a386449d402d805a080c0098041013608cc2318049042a00fc122820b1aee1ba2024c677019e03a4399856700c900fe1018041042a00fc0638480808f076c1e6806501d20ef2021c4c3002604846a189431a4a33cc12e80270fba07e43bb88050322014c04680af18e500be00985430342067410c802e805b080c009804106d6070c079821d045a02fc14b828f09c607ec0318251049a1ba412380a911b2120406e80db04d20692000c013000200b41a3804100861504023805d068a39dc33b8215064a006c03540478026017c0ff83450cee39da021c02d00260004376804104ae01741a28e77071619dc341867b042a03c41928d25003613c46ab851f1abe287c775402d8002157c0094001805a000200bc017113d00660fd82268027004c0218019019e03a4021809b00260d1c7608013068e01045cd4019808208541a383250032006e27182450256096410682490035010e023883b0026001c459897510e2010c024802187ea0fdc463814d004101461058084808f004c0218051099e25d44198129008d01460038043013a004c0248051116e0d140f581bb042e1a4c15084330cee192429a82ea80a3014433b8a13071e011a028c347008208541928047071e039c19d820b010a03240c28161074e02dc21e88c28093067406282308087004c02183470082012406780e902c22512024cb31099e0e9c06c837b02a5010e12b8b8700260d1c0038049116e35f4071821d0085013619484e100ae04546f7804d01c101260098257068e010402480cf01d201442a3816109dd014602c8013068e010427080510f9e015c0c14059814a0d32028c34700b20842024cd7d04ae004c1a38041042a0c94028854708660aac02484e500d71ba40c284f280930c944ba806b068e010404283fd011e096402440518082004c10a83251afa25d412b84e105560144035811502ae0382035c20d04161ff43f88bd3074e03646124057833e1202028c041064a24ec0c280848087130c32481c3008201aa010c64f18ad004e02b82030086004c44f883b00a2082c10e802080a30fd41fb8041033a231c0a686490892014443881c30a1a02fc07980c707e5015e009802d805a227a021c013113e20ec1fc83f7008224c4469837709c200b404d86e9036e0cb40ea83f2805b1bcc00bc31b15cd004e00b820b0026000410e837100420424436889d025202e2010c37106360084736806d107100861368af7023d005e0098001005a042444e8017004204a4436402d80260004021836f00ae00b45418344805b06741018041038603cc6fd80bf049a07ec271802d01222b8424040578002004c021836f00ae01b441c8de1106629940d381bd028d01b6003834480af067402081c301e608246fd80bf049a07ec271809107fa05642ad4043802e0e3c010894301ce00de09488328043080c02081c301e602fc453802c802f09b40ce82030082047c08e83710866070c079820900da027c12683fc802700040098837021235f444e8017041a087c4098157065a026c1198380802f067445180bd0212227441b8d7d0406010432484c3002e0dc443683ab080a021433b83d105e6)) (q (ReplayFast.packedGroup 6 0x20e400980e7002218cc459838f12860cdc18e831f067633cc691826103ce1f940068023160e1e640a688b7026204b418181a90209004e0058011001206f4020817d001f029400788810711004600488391afa00240718001001200fc45b84c30b76087413288390a6222cc005801103e2005c009856d19b2169c01481b1038215742b1867b11ea0b3c0a781c4802f07c40fb80e9000200240338325010a03dc20284e105f5004e000800b02ee1b7400c40118012000445b821d107214c431988b300160dbc44e8241075a026c0fa801102ee08f411a81930a2200f2008c1bd013603a4053808a80170024267800700120004267801301ce1a644598d7d071e004419b800d0d9e06d400540138012133c0098009000e038a009c0010012133c1328013001a00ec0a6800b000e002400086f50d3218cc4f2871111f215b45a68017067a11fc1d68cfb085206d46d086130392173c66f82d9005e090a00bc0090002227446b83ad01f6300a009c009099e001c00480010d32057c1d684e10e2218cc47c85770ada0994009889d0e162a7401d800b0a3a130c07786bd0a5e010c3dc401380021c4429883870dea1a6431989e511f215dc1dd8b4d073a011c33d8bcf0fca23d43d781c100561cac2d6400b8012001c45b400980160024158800b0012005c15280010066002c004801f071e33cc130803b02d6006c010801302510086000838f106621c443d80e70041007e00b80090141005e00086330066002c00486ef0076005c1c7826119e605ac00f8037107620dc4228f111a8610a40a08308806f00041c78f1301ce227c4548021866e2b1c36881e2803f20fc78988a2802f002c00f820f0013005c004800b00021a6431d86ef13ca04a40664017801200cc0098129000200cc0048013002e1c445fd85790af61bbc6df813909f225a400583c9003e00841e6815d085233a43e589f680431c443988cf30202284a00bc00100660024009800b027236fc1c8801700420e3c0084021803e235c0b7837b079a2ef200bc8d71151004e010883a8013002c009800903d2000431986990dde00cc388801710ea149c2148b4d1806184c1a1886d06ce1292004c0010066004c27c89690dde0f2434c863313ca002443a8833140610a467d8c03036a368430980fb01f2173c16c824301a200be3d886830fb90026000801300661bbc00586330d3227943888bfb0af200241c78cf304c21f7c3d5802b024e000441b88a301ce39e40da402b80021bbc0eb823f020d0026000803309f225a43888bfb0af615e434c86ef0c66280c1c889e50792007c1eb8009106e228c2148c03036a184c07a85cf05b237ac4fb83c31b4500260008699045a1c4410e863300660f2402386770cf61a0c15c822b0fbe1f8404387d115aa057421484c70011004e0058013019a0e3c0158871002100ae0f480168023000438886990dde280c5fd8d2319e6098400840178002013c21540138016004c000884510f61a643888dbf11f2063400b8f13024e22a200bc001079236fc1c8887b045a08743198699003e0f5c45480470cee0ae41618063010e0aa43918bbc8027002c46b4011831a1dba005c0170026002c01b80108037231c0948874802300040058033170e1c0400881290099004600080330016005400b8013000207c4109803301360c940b78205060e0dec2318049076a0a0c00881150336105403e807108ee134c065400b802e004c1b2802b002e04cc00540178002004c019801b002e0054028852d009600043808633071e159c094825d19e63494554802f01be21b4363810f0219012e0298001098633941e482330136118c02580551152011402bc405008101560fa82011141012e025800080a7076c119809b08c60f34036848500c90146000863300660f2446388a310ea04a4037823b1c6a2c0c34d8189122e21dc05587fb04e20a0c33b820b0dca0222012c0010a5a1bbc38084c30c660e3c2b3825d19e6349455480df0b5a1b1c0d688f51aca339a00bc21d045a014c1c785670e6608cc33b80170855006e000801300660f245c3870100360dc400a8051098601540128a6900990156000883710663394025c23b1c6a2c0c3de8056804b00040198701003601441198001098600cc025886d07b60eac6708405115200040fa86330136015433b80cf01d21ae40128be880ab01dc06c820b03de0f9a025c001098600cc319870107920904025887b03ea026c0e682f3082a1af411a82e280a300cc1e4883f1146012c43a401b8066006c00086330e020e3c2b380511afa09745548cf31a4a037c44588370d8e06b4086401b845a087402c801b00d60ae402a807d048d01ae11680e90346054a02ac09b00c5006e00084c3045a0874132863300660f2400d82470156077c03e82b90cee033c35f82d50052134c3dc80cb0362062c4ae4025847a0b8a00dc0250136018c06780e900362fa2012c0010986099431983c90136018c33b83d100aa1ae434980290ada043c01287b90db602ac14140298002130c3198cd90052169a031c463045a087415c8081010608941fe808480b308cc11680330136016406780e900362d3a02cc463043a0ae404080830fe1014e000822d043a0dac0ed842b048e018c03e828d037e05ca01bc367006d01466be883e809b35f4419404380020b4416981fc802f) (q (ReplayFast.packedGroup 4 0x1bbc6ab8b2b09ee22f437384e502ca050c1fe8527085207cc10d8221015a22744a18d43004e2c3a002c0010c661bbc002800b0716364c0788a65036600441fb89e501fa1f2c34c823b0ab10046000800714ca06cc0788d2504ba33cc17e8a9311ea1de434d82390d86063a005c009062900160008633000a148c2968011001e21d4463838b003208a407640058016000c000838b1a4a09746798633000a004c380876500621f3400d801710e9006e00084c300b900660018001002f02ec45140138072000a002c0010006004401d8701027a00c4002401180062a7402f887a80170024001800110de003c0ec8025001e0004004800b117a37cc02281bd00ad003e0048003000221bc0ec88b68017355c00140078242000e000801300061bbc008800b071a001c41d8633150604a44198d2319e609843ef87b315be003c01d883f02d621142148141061201e43678c44801f128c0f6821d00c2003a009c01100060e342b38f1b00d220fc0308e3d0e66013433b821d001f016c03b40038016000c0de8147001e0102001c0090022002c003883b035609746928cf3000620cc1b982fd1252004a001c25d107633cc54987ab0f1e002c132802d066e0cd4013800301a5001e00380108027042400081f101360b02008c009002622cc09480090002) (ReplayFast.packedGroup 3 0x38003000200141938008800f000431980070002000c0ec8019000a0c9c2a0896302ca235c27b84f1195a1f3c2b884050286136410d85270852110c31e8221097215b400e4007800e39b4105800100060c6c00283270dde15044b1816509ee32b43e781430442103413f8248800f000c0008005064e001c13280098a822cac00681630dc6139400a8035017d001e00480030002002c0028541012a003c43788b30dde33cc1308d230fbe1e543d58adf000e227409d80ad06d2149c214824f037213c2003c001000e1bbc18d894303ae03ac072823f0205002e00180090002001c00283270a820254007886f1166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469437 : (runProg 6 (evenMask 217) (s2469437,get4 s2469437 0) p2469437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h22 h26 h28 h56 h58 h60 h62 h64 h74 h93 h94 h106 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469437 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z845 65),(R u101 (R u65 Z1703 65) 101),Z2600⟩,⟨⟨Z289,Z3994,Z289,Z289⟩,Z1005,(R u101 Z1898 101),(R u56 Z2765 56)⟩,⟨⟨(R Z514 u3 3),Z4122,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u56 Z1202 56),Z2188,(R u121 Z3036 121)⟩,⟨(R u7 Z713 7),(R (R u93 Z1496 93) u94 94),Z2408,Z3384⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,Z1757,Z2643⟩,⟨⟨(R u71 Z328 71),Z4037,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u93 Z1051 93),(R u101 Z1938 101),Z2824⟩,⟨Z546,(R u57 Z1250 57),Z2228,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z749 71),(R Z1574 u29 29),Z2439,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3949,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,Z1836,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z366 71),Z4073,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,(R u56 Z2027 56),(R u57 Z2919 57)⟩,⟨(R Z595 u74 74),Z1353,(R u106 Z2262 106),(R (R Z3235 u64 64) u191 191)⟩,⟨Z776,(R u93 Z1595 93),Z2486,Z3608⟩⟩,⟨⟨⟨Z183,Z3972,Z183,Z183⟩,Z968,Z1868,(R u37 Z2703 37)⟩,⟨⟨(R Z436 u74 74),Z4094,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u71 Z1163 71),(R u121 (R u106 Z2093 106) 121),(R u121 Z2941 121)⟩,⟨(R u93 Z644 93),Z1392,(R u62 Z2339 62),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z799,Z1649,Z2548,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3824,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z859,Z1728,Z2610⟩,⟨⟨(R Z295 u69 69),(R Z4003 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1015,Z1905,Z2798⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1213,(R Z2195 u171 171),(R u121 Z3040 121)⟩,⟨(R u7 Z722 7),(R u26 Z1512 26),Z2415,Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z912 u90 90),Z1773,Z2647⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4042,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u93 Z1058 93),(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨Z557,(R u121 Z1277 121),Z2232,(R u62 Z3168 62)⟩,⟨Z759,(R u93 Z1581 93),(R (R Z2458 u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨Z157,Z3954,Z157,Z157⟩,Z944,(R Z1842 u164 164),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u71 Z370 71),Z4080,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨Z599,(R (R Z1363 u28 28) u155 155),Z2276,Z3251⟩,⟨Z780,Z1606,(R u57 Z2493 57),Z3612⟩⟩,⟨⟨⟨Z187,Z3979,Z187,Z187⟩,Z973,(R u37 Z1875 37),(R Z2722 u181 181)⟩,⟨⟨(R u26 Z454 26),Z4104,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z668,Z1428,(R u62 Z2349 62),Z3321⟩,⟨Z803,(R Z1654 u94 94),(R (R Z2567 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z873 26),(R u106 Z1749 106),(R Z2618 u179 179)⟩,⟨⟨(R u7 Z315 7),(R Z4007 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,(R u37 Z1909 37),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,Z1225,Z2205,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z733 71),Z1553,Z2424,Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1799,Z2651⟩,⟨⟨(R u7 Z341 7),Z4049,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u93 Z1067 93),(R u101 (R u71 Z1988 71) 101),(R u56 Z2863 56)⟩,⟨(R (R Z572 u28 28) u140 140),(R u26 Z1296 26),(R u60 Z2242 60),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z765,Z1585,Z2468,Z3500⟩⟩,⟨⟨⟨Z161,(R Z3961 u22 22),Z161,Z161⟩,Z950,Z1852,Z2676⟩,⟨⟨(R u1 Z396 1),Z4084,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1135 7),Z2055,(R u57 Z2928 57)⟩,⟨Z626,Z1373,(R Z2299 u173 173),Z3259⟩,⟨Z788,Z1620,Z2511,Z3635⟩⟩,⟨⟨⟨Z191,Z3985,Z191,Z191⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1883 37),(R u101 Z2740 101)⟩,⟨⟨Z494,Z4109,Z494,Z494⟩,Z1177,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z680,(R (R Z1444 u90 90) u124 124),Z2385,Z3327⟩,⟨Z809,(R Z1658 u94 94),Z2583,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3906,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u22 22),(R u106 Z1753 106),Z2627⟩,⟨⟨(R u71 Z320 71),(R Z4012 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u101 Z1932 101),(R u56 Z2811 56)⟩,⟨⟨Z540,Z4157,Z540,Z540⟩,Z1235,Z2220,(R u57 Z3117 57)⟩,⟨(R u71 Z742 71),Z1562,Z2434,Z3430⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3945,(R Z87 u74 74),(R Z87 u74 74)⟩,Z924,Z1818,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z362 71),Z4068,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1106,Z2011,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z581,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u106 Z2253 106),Z3231⟩,⟨Z772,(R u93 Z1590 93),(R Z2482 u110 110),Z3545⟩⟩,⟨⟨⟨Z178,Z3967,Z178,Z178⟩,Z958,Z1864,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),Z2064,(R u121 Z2937 121)⟩,⟨Z632,Z1388,(R u101 Z2322 101),Z3263⟩,⟨Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2525 121),Z3651⟩⟩,⟨⟨⟨Z284,Z3989,Z284,Z284⟩,Z997,(R u101 Z1891 101),(R u56 Z2754 56)⟩,⟨⟨Z500,Z4118,Z500,Z500⟩,(R u56 Z1191 56),Z2170,(R u57 Z3012 57)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u93 Z1490 93),Z2394,Z3353⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3774,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z847 65),(R u101 (R u65 Z1704 65) 101),Z2604⟩,⟨⟨Z290,Z3998,Z290,Z290⟩,Z1008,(R u101 Z1899 101),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R Z515 u3 3),Z4123,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1203 u22 22),(R Z2191 u171 171),(R u121 Z3037 121)⟩,⟨(R u7 Z714 7),(R (R u93 Z1497 93) u94 94),Z2409,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3919,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R u106 Z1758 106),Z2644⟩,⟨⟨(R u71 Z330 71),Z4038,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1053,(R u101 Z1941 101),Z2832⟩,⟨Z547,(R u57 Z1251 57),(R u60 Z2229 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z751 71),(R Z1577 u29 29),Z2444,Z3471⟩⟩,⟨⟨⟨Z141,Z3950,Z141,Z141⟩,(R Z938 u3 3),(R Z1839 u164 164),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z367 71),Z4074,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1123 u94 94),(R u56 Z2028 56),(R u57 Z2920 57)⟩,⟨(R Z596 u74 74),Z1358,(R u106 Z2264 106),(R (R Z3236 u64 64) u191 191)⟩,⟨Z777,Z1597,(R Z2487 u110 110),Z3609⟩⟩,⟨⟨⟨Z184,Z3973,Z184,Z184⟩,Z969,Z1869,(R u37 Z2706 37)⟩,⟨⟨(R u26 Z443 26),Z4101,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1165 71),(R u121 (R u106 Z2096 106) 121),(R u121 Z2942 121)⟩,⟨(R Z647 u69 69),Z1393,(R u62 Z2343 62),Z3317⟩,⟨Z800,Z1650,(R (R Z2562 u58 58) u178 178),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,(R Z1734 u42 42),Z2613⟩,⟨⟨(R Z296 u69 69),(R Z4004 u22 22),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1016,(R u37 Z1906 37),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z523,Z4141,Z523,Z523⟩,Z1219,Z2201,(R u121 Z3041 121)⟩,⟨(R u7 Z723 7),(R u62 (R u26 Z1513 26) 62),Z2418,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z914 u90 90),(R Z1787 u3 3),(R u56 Z2648 56)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R u93 Z1060 93),(R u37 (R u7 Z1971 7) 37),(R Z2855 u120 120)⟩,⟨(R (R Z569 u28 28) u140 140),(R u121 (R u93 Z1279 93) 121),(R u60 Z2233 60),(R u62 Z3178 62)⟩,⟨Z761,(R u93 Z1582 93),(R (R Z2460 u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,Z945,(R Z1843 u164 164),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z386,Z4081,Z386,Z386⟩,(R Z1127 u94 94),Z2033,(R u57 Z2925 57)⟩,⟨(R (R Z620 u5 5) u29 29),(R (R Z1364 u28 28) u155 155),(R u37 Z2278 37),Z3252⟩,⟨Z782,Z1608,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨Z188,(R Z3980 u22 22),Z188,Z188⟩,Z974,(R u37 Z1879 37),(R u101 Z2729 101)⟩,⟨⟨(R u26 Z457 26),Z4106,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1172 71),(R u121 Z2109 121),Z2999⟩,⟨Z671,Z1437,(R Z2351 u42 42),Z3322⟩,⟨Z804,(R Z1655 u94 94),Z2573,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z878 26),Z1750,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z316 7),(R Z4009 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,(R u37 Z1910 37),Z2806⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,(R Z1231 u120 120),Z2217,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z736 71),Z1558,Z2427,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z919,Z1813,(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u7 Z342 7),Z4065,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u56 Z2869 56)⟩,⟨Z577,(R u26 Z1305 26),(R u60 Z2243 60),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z768,Z1586,Z2469,Z3501⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3963,(R Z162 u3 3),(R Z162 u3 3)⟩,Z952,Z1857,Z2677⟩,⟨⟨(R u1 Z401 1),Z4087,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1137 7),(R Z2058 u120 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u93 Z628 93),Z1374,(R u101 Z2313 101),Z3260⟩,⟨Z790,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3641⟩⟩,⟨⟨⟨Z192,Z3986,Z192,Z192⟩,(R (R Z994 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨Z496,Z4113,Z496,Z496⟩,Z1182,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1446 u90 90) u124 124),Z2388,Z3328⟩,⟨Z811,Z1659,Z2586,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3910,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1754,Z2639⟩,⟨⟨(R u71 Z321 71),(R Z4016 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u101 Z1934 101),(R u56 Z2813 56)⟩,⟨⟨Z541,Z4161,Z541,Z541⟩,(R u57 (R u26 Z1239 26) 57),Z2221,(R u121 Z3142 121)⟩,⟨(R u71 Z745 71),Z1563,Z2435,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3946,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,Z1822,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z363 71),Z4069,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1109,Z2022,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z591,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2256,(R (R Z3232 u64 64) u191 191)⟩,⟨Z773,(R u93 Z1591 93),(R Z2483 u110 110),Z3546⟩⟩,⟨⟨⟨Z179,Z3968,Z179,Z179⟩,Z961,Z1865,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u65 Z427 65),Z4091,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨(R u93 Z635 93),Z1389,(R Z2325 u110 110),Z3300⟩,⟨Z796,Z1639,(R u121 Z2529 121),Z3661⟩⟩,⟨⟨⟨Z285,Z3991,Z285,Z285⟩,Z999,(R u101 Z1892 101),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,Z1199,Z2181,(R u57 Z3013 57)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u93 Z1493 93),Z2401,Z3359⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3820,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z849 65),Z1712,Z2606⟩,⟨⟨Z291,(R Z4000 u22 22),Z291,Z291⟩,Z1009,(R u101 Z1901 101),(R u62 Z2770 62)⟩,⟨⟨(R Z519 u3 3),Z4130,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1209,(R Z2193 u171 171),(R u121 Z3038 121)⟩,⟨(R u7 Z716 7),(R (R u93 Z1498 93) u94 94),Z2411,Z3386⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1761,Z2645⟩,⟨⟨(R u71 Z331 71),Z4039,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u93 Z1054 93),(R Z1957 u110 110),Z2843⟩,⟨Z548,(R u121 (R u93 Z1274 93) 121),Z2230,(R u62 Z3166 62)⟩,⟨Z754,(R Z1579 u29 29),Z2450,Z3472⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,(R Z940 u3 3),(R Z1840 u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),Z2029,(R u57 Z2922 57)⟩,⟨Z597,Z1359,Z2267,Z3245⟩,⟨Z778,Z1598,Z2488,Z3610⟩⟩,⟨⟨⟨Z185,Z3974,Z185,Z185⟩,Z970,(R u37 Z1873 37),(R u37 Z2712 37)⟩,⟨⟨(R u26 Z446 26),Z4102,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1167 71),(R u121 (R u106 Z2100 106) 121),(R u121 Z2943 121)⟩,⟨Z652,Z1425,Z2344,Z3318⟩,⟨Z801,Z1652,(R (R Z2563 u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z866 26),(R Z1736 u42 42),(R Z2615 u179 179)⟩,⟨⟨(R u7 Z305 7),(R Z4005 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1017,(R u37 Z1907 37),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,Z1220,Z2202,(R Z3050 u124 124)⟩,⟨(R u7 Z725 7),(R u62 Z1516 62),Z2420,Z3413⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3930,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z915 u90 90),(R Z1788 u3 3),(R u60 Z2649 60)⟩,⟨⟨(R u7 Z339 7),Z4044,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1062,(R u37 (R u7 Z1973 7) 37),(R Z2856 u120 120)⟩,⟨(R (R Z570 u28 28) u140 140),(R u121 (R u93 Z1280 93) 121),(R u60 Z2240 60),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z762,(R u93 Z1583 93),(R (R Z2461 u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,Z947,(R Z1844 u164 164),(R u56 Z2666 56)⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,(R Z1128 u94 94),Z2048,(R u57 Z2926 57)⟩,⟨(R (R Z623 u5 5) u29 29),(R (R Z1365 u28 28) u155 155),(R u37 Z2281 37),Z3257⟩,⟨Z785,Z1609,(R u57 Z2499 57),Z3632⟩⟩,⟨⟨⟨Z189,Z3982,Z189,Z189⟩,Z976,(R u37 Z1880 37),(R u101 Z2732 101)⟩,⟨⟨(R Z462 u42 42),Z4107,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1174 71),(R u106 Z2145 106),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z675 u142 142),(R (R Z1442 u90 90) u124 124),Z2382,Z3323⟩,⟨Z806,(R Z1656 u94 94),Z2577,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z879 26),Z1751,(R Z2620 u179 179)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4010 u22 22),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1021,(R u37 Z1911 37),(R u56 Z2807 56)⟩,⟨⟨Z535,Z4152,Z535,Z535⟩,(R Z1232 u120 120),Z2218,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z739 71),Z1559,Z2430,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3941 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,Z1814,(R u56 Z2653 56)⟩,⟨⟨(R u7 Z343 7),Z4066,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,(R u101 (R u71 Z1999 71) 101),(R u56 Z2872 56)⟩,⟨Z578,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u106 Z2250 106),Z3211⟩,⟨Z770,Z1588,Z2479,Z3506⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3965,(R Z163 u3 3),(R Z163 u3 3)⟩,Z954,Z1858,Z2683⟩,⟨⟨(R u1 Z402 1),Z4088,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1139 7),(R Z2060 u120 120),(R u121 Z2935 121)⟩,⟨Z629,Z1377,(R u101 Z2317 101),Z3261⟩,⟨Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3644⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1889 101),Z2748⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,Z1187,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u57 Z3010 57)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u93 Z1487 93),Z2389,Z3351⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u106 Z1755 106),Z2641⟩,⟨⟨(R u71 Z322 71),Z4035,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 Z1935 101),(R u56 Z2815 56)⟩,⟨Z544,(R u57 (R u26 Z1244 26) 57),Z2222,(R u121 Z3143 121)⟩,⟨(R u71 Z746 71),Z1571,Z2436,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z928,Z1825,Z2657⟩,⟨⟨(R u71 Z364 71),Z4071,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1112,(R u56 Z2023 56),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R Z593 u74 74),Z1341,Z2258,(R (R Z3233 u64 64) u191 191)⟩,⟨Z774,(R u93 Z1592 93),(R Z2484 u110 110),Z3547⟩⟩,⟨⟨⟨Z181,Z3969,Z181,Z181⟩,Z964,Z1866,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u65 Z430 65),Z4092,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨(R u93 Z637 93),Z1390,(R u62 Z2332 62),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z797,Z1641,(R u121 Z2532 121),Z3663⟩⟩,⟨⟨⟨Z287,Z3992,Z287,Z287⟩,Z1002,(R u101 Z1895 101),(R u62 Z2758 62)⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,(R u56 Z1200 56),Z2183,(R u57 Z3014 57)⟩,⟨Z705,(R (R u93 Z1494 93) u94 94),Z2404,Z3372⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z854 65),Z1724,Z2607⟩,⟨⟨Z293,(R Z4002 u22 22),Z293,Z293⟩,Z1011,(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨⟨Z520,Z4131,Z520,Z520⟩,Z1210,(R Z2194 u171 171),(R u121 Z3039 121)⟩,⟨(R u7 Z720 7),(R u93 Z1499 93),Z2414,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,Z909,Z1765,Z2646⟩,⟨⟨(R u71 Z332 71),Z4040,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1056,Z1958,Z2847⟩,⟨Z551,(R u121 Z1276 121),(R u60 Z2231 60),(R u62 Z3167 62)⟩,⟨Z758,(R u93 Z1580 93),(R (R Z2456 u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,(R Z943 u3 3),(R Z1841 u164 164),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z369 71),Z4079,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,(R u56 Z2030 56),(R u57 Z2923 57)⟩,⟨(R Z598 u74 74),(R (R Z1362 u28 28) u155 155),(R Z2274 u124 124),Z3247⟩,⟨Z779,Z1604,(R u57 Z2490 57),Z3611⟩⟩,⟨⟨⟨Z186,Z3975,Z186,Z186⟩,Z971,(R u37 Z1874 37),(R u37 Z2714 37)⟩,⟨⟨(R u26 Z452 26),Z4103,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨Z655,Z1426,(R u62 Z2345 62),Z3319⟩,⟨Z802,(R Z1653 u94 94),(R (R Z2565 u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,(R Z1737 u42 42),(R Z2616 u179 179)⟩,⟨⟨(R u7 Z306 7),(R Z4006 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1018,(R u37 Z1908 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z526,Z4146,Z526,Z526⟩,Z1222,Z2203,Z3105⟩,⟨(R Z728 u143 143),(R u62 (R u26 Z1519 26) 62),Z2421,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z916 u90 90),(R Z1791 u3 3),Z2650⟩,⟨⟨(R u7 Z340 7),Z4045,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1064 93),(R u37 (R u7 Z1974 7) 37),(R u56 Z2862 56)⟩,⟨(R (R Z571 u28 28) u140 140),(R u26 Z1293 26),Z2241,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z764,Z1584,Z2467,Z3496⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,Z948,Z1846,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z389 1),Z4083,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z2052,(R u57 Z2927 57)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1366 u28 28) u155 155),(R u37 Z2287 37),Z3258⟩,⟨Z787,Z1614,(R u57 Z2503 57),Z3633⟩⟩,⟨⟨⟨Z190,Z3984,Z190,Z190⟩,Z982,(R u37 Z1882 37),(R u101 Z2736 101)⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,(R u71 Z1175 71),(R (R (R u106 Z2164 106) u110 110) u122 122),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z676 u142 142),(R (R Z1443 u90 90) u124 124),Z2383,Z3324⟩,⟨Z808,Z1657,Z2579,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3902 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z884 26),(R u106 Z1752 106),Z2626⟩,⟨⟨(R u71 Z319 71),(R Z4011 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,(R u37 Z1913 37),(R u56 Z2808 56)⟩,⟨⟨Z538,Z4153,Z538,Z538⟩,(R Z1233 u120 120),Z2219,(R u57 Z3116 57)⟩,⟨(R u71 Z740 71),Z1560,Z2432,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1817,(R u56 Z2654 56)⟩,⟨⟨(R u7 Z344 7),Z4067,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,(R u101 (R u71 Z2000 71) 101),(R u56 Z2875 56)⟩,⟨Z579,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u106 Z2251 106),Z3226⟩,⟨Z771,Z1589,Z2480,Z3519⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3966,(R Z164 u3 3),(R Z164 u3 3)⟩,Z956,Z1860,Z2689⟩,⟨⟨(R Z410 u137 137),Z4089,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1143 7),(R Z2061 u120 120),(R u121 Z2936 121)⟩,⟨(R u93 Z631 93),Z1384,(R u101 Z2320 101),Z3262⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3645⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3988,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1890 101),Z2753⟩,⟨⟨Z499,Z4117,Z499,Z499⟩,(R u56 Z1189 56),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R u57 Z3011 57)⟩,⟨(R (R Z702 u94 94) u110 110),(R u93 Z1489 93),Z2392,Z3352⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3914,Z35,Z35⟩,Z897,(R u106 Z1756 106),Z2642⟩,⟨⟨(R u71 Z327 71),Z4036,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1050,(R u101 Z1937 101),Z2817⟩,⟨Z545,(R u57 (R u26 Z1245 26) 57),Z2223,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z748 71),Z1572,Z2437,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,Z1828,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u71 Z365 71),Z4072,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1118,(R u56 Z2025 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R Z594 u74 74),Z1352,(R u106 Z2260 106),(R (R Z3234 u64 64) u191 191)⟩,⟨Z775,(R u93 Z1594 93),(R Z2485 u110 110),Z3551⟩⟩,⟨⟨⟨Z182,Z3970,Z182,Z182⟩,Z966,Z1867,Z2700⟩,⟨⟨(R u65 Z431 65),Z4093,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1161 71),(R Z2086 u42 42),(R u121 Z2940 121)⟩,⟨(R u93 Z641 93),Z1391,Z2333,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z798,Z1642,Z2541,Z3665⟩⟩,⟨⟨⟨Z288,Z3993,Z288,Z288⟩,Z1004,(R u101 Z1896 101),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R u56 Z1201 56),Z2185,(R u57 Z3015 57)⟩,⟨(R u7 Z710 7),(R (R u93 Z1495 93) u94 94),Z2406,Z3382⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),Z2594,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469437 ok2469437)
