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
private def s2474450 : Store4 := (node (node (node (node (node (lf 155653) (lf 12752076954) (lf 7047274597) (lf 117659287601196)) (node (lf 5436219409) (lf 468418346611146760) (lf 16040960177) (lf 139651399532616)) (node (lf 10805829783) (lf 5839151123) (lf 3195157) (lf 10805829783)) (node (lf 1044931881714614408) (lf 53332690034775) (lf 1105974) (lf 1044931881714614408))) (node (node (lf 13221666949) (lf 17114325151) (lf 7449960547) (lf 15435874356)) (node (lf 1946361877) (lf 1679555) (lf 8523833451) (lf 139653010145376)) (node (lf 53330676293661) (lf 122060287959238) (lf 3309863) (lf 53330676293661)) (node (lf 792728653582860428) (lf 53332690051105) (lf 15033491552) (lf 792728653582860428))) (node (node (lf 84122371432581) (lf 680003) (lf 13429788191944845393964) (lf 109964048269376)) (node (lf 84023517438318590189256710) (lf 14832771277) (lf 69827243663423) (lf 84023517438318590189256710)) (node (lf 106113677893777) (lf 14967087323) (lf 3244363) (lf 106113677893777)) (node (lf 16040583343) (lf 1013430876934635680) (lf 109961363914776) (lf 16040583343))) (node (node (lf 385031) (lf 56630687899719) (lf 69826438324327) (lf 15033172035)) (node (lf 1286173) (lf 1712209) (lf 3252619) (lf 1286173)) (node (lf 55528894275589) (lf 8389369885) (lf 3244399) (lf 55528894275589)) (node (lf 12953460881) (lf 127558718357668) (lf 10469629980) (lf 12953460881)))) (node (node (node (lf 1106053) (lf 69823350956087) (lf 15638257893) (lf 138550008840236)) (node (lf 14026940553) (lf 8560262142083443769540) (lf 130857723297968) (lf 15302516836)) (node (lf 12819095703) (lf 6241689621) (lf 3277079) (lf 12819095703)) (node (lf 1342097980676988962) (lf 69825364418591) (lf 1597447) (lf 1342097980676988962))) (node (node (lf 73735) (lf 4362584096) (lf 15906726059) (lf 548918)) (node (lf 3557007381) (lf 1925327) (lf 68727664902236) (lf 138553901154406)) (node (lf 53330676293649) (lf 999917878962077846) (lf 3178801) (lf 53330676293649)) (node (lf 1062944631225090188) (lf 53332622934048) (lf 15436144742) (lf 1062944631225090188))) (node (node (lf 110511187435657) (lf 1613893) (lf 139104127639781) (lf 123158187999296)) (node (lf 18143619768341) (lf 13758931085) (lf 69827176415294) (lf 18143619768341)) (node (lf 123705863905425) (lf 6510321755) (lf 3178833) (lf 123705863905425)) (node (lf 1369121227842879504) (lf 7181492323) (lf 123155503644696) (lf 1369121227842879504))) (node (node (lf 9961593105864873607174) (lf 127008023060679) (lf 13503584176538449985582) (lf 15435874371)) (node (lf 121506840682637) (lf 12396644407632502292496) (lf 3326211) (lf 121506840682637)) (node (lf 15369347237) (lf 123709890977949) (lf 3252619) (lf 15369347237)) (node (lf 434212) (lf 61029808365639) (lf 125354795368476) (lf 434212)))) (node (node (node (lf 1409359877) (lf 69823216672799) (lf 15638257865) (lf 548916)) (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 129757943038128) (lf 16913129596)) (node (lf 18144022470681) (lf 6174572564) (lf 3277089) (lf 18144022470681)) (node (lf 15772016811) (lf 123710025195735) (lf 13422878792) (lf 15772016811))) (node (node (lf 1122439) (lf 12953567408) (lf 68726792478821) (lf 1695798)) (node (lf 10201768068) (lf 1053962173398220994) (lf 8389492828) (lf 10201768068)) (node (lf 106113677910173) (lf 119311441666201) (lf 3350935) (lf 106113677910173)) (node (lf 4228243495) (lf 123710025212113) (lf 17046757502) (lf 4228243495))) (node (node (lf 86321394720901) (lf 6778626117) (lf 15906676941) (lf 139650862661696)) (node (lf 17593863929864) (lf 663631) (lf 17114579134) (lf 17593863929864)) (node (lf 6644080675) (lf 68725718605853) (lf 3162463) (lf 6644080675)) (node (lf 1450159) (lf 486445941139456068) (lf 139648178307096) (lf 1450159))) (node (node (lf 927837191354318982) (lf 1646665) (lf 17114718439) (lf 17046683715)) (node (lf 990879889489084556) (lf 123709085524113) (lf 3227913) (lf 990879889489084556)) (node (lf 30239724199971) (lf 139103322218653) (lf 10201653272) (lf 30239724199971)) (node (lf 34638307581975) (lf 468430992672604198) (lf 11543150636) (lf 34638307581975)))) (node (node (node (lf 4630814725) (lf 17114341567) (lf 1908937) (lf 1695796)) (node (lf 29139004465171) (lf 876623) (lf 8188084306) (lf 138552827412566)) (node (lf 53330676293663) (lf 51682885648406) (lf 3309861) (lf 53330676293663)) (node (lf 216197523944275980) (lf 140202833862815) (lf 1695879) (lf 216197523944275980))) (node (node (lf 1122313) (lf 12953452704) (lf 68726792429613) (lf 16912449590)) (node (lf 47832447000599) (lf 6241755205) (lf 16980476124) (lf 47832447000599)) (node (lf 123708011454623) (lf 119311374549144) (lf 3260743) (lf 123708011454623)) (node (lf 11745452199) (lf 1013431976714764496) (lf 10200989720) (lf 11745452199))) (node (node (lf 918828892453707908) (lf 1026932878649893058) (lf 15906480301) (lf 1695811)) (node (lf 972865490711117960) (lf 1712335) (lf 3187075) (lf 972865490711117960)) (node (lf 55528894275619) (lf 68725987057741) (lf 3318163) (lf 55528894275619)) (node (lf 1450157) (lf 486445941139210276) (lf 105563585773596) (lf 1450157))) (node (node (lf 3288473609) (lf 57729796874249) (lf 140203773485231) (lf 117661166649416)) (node (lf 4228128799) (lf 712787) (lf 3244303) (lf 4228128799)) (node (lf 15503581351) (lf 1135030266232520860) (lf 11543830572) (lf 15503581351)) (node (lf 34088551759894) (lf 130857454854310) (lf 13087637548) (lf 34088551759894))))) (node (node (node (node (lf 286725) (lf 1564735) (lf 57731273498697) (lf 123156845821996)) (node (lf 10805715085) (lf 114912455614661) (lf 16040927441) (lf 14362001487)) (node (lf 12819112095) (lf 6107586579) (lf 3277077) (lf 12819112095)) (node (lf 127554490237064) (lf 69825498701915) (lf 12885426183) (lf 127554490237064))) (node (node (lf 13221798021) (lf 1581121) (lf 8255299691) (lf 16912449588)) (node (lf 3556974613) (lf 1794253) (lf 8523833435) (lf 126459138850916)) (node (lf 35736342700049) (lf 999917878962077846) (lf 3326247) (lf 35736342700049)) (node (lf 1062946280693907620) (lf 53332555735073) (lf 15301640199) (lf 1062946280693907620))) (node (node (lf 10268778629) (lf 811075) (lf 15906726117) (lf 12885549120)) (node (lf 86871620378758) (lf 15906513101) (lf 69826438225983) (lf 86871620378758)) (node (lf 123705863938193) (lf 14832853147) (lf 3260747) (lf 123705863938193)) (node (lf 1450033) (lf 6913040483) (lf 10201194520) (lf 1450033))) (node (node (lf 385055) (lf 98530627489893313900199942) (lf 69826438324271) (lf 15033983072)) (node (lf 51129505521685) (lf 53331750395921) (lf 3260675) (lf 51129505521685)) (node (lf 10773132750418740527108) (lf 68725718491165) (lf 3285391) (lf 10773132750418740527108)) (node (lf 1581233) (lf 129757741613220) (lf 13892812828) (lf 1581233)))) (node (node (node (lf 1597573) (lf 69823350956079) (lf 15638257893) (lf 139649520484396)) (node (lf 11879587985) (lf 7969930299079227113608) (lf 1071986469257216176) (lf 15435874383)) (node (lf 14966579351) (lf 6174687300) (lf 3326231) (lf 14966579351)) (node (lf 1342130966160039970) (lf 105784551419033653416149022) (lf 1105987) (lf 1342130966160039970))) (node (node (lf 188423) (lf 35738289045536) (lf 16040943787) (lf 1597494)) (node (lf 3556941829) (lf 1794243) (lf 8389607532) (lf 139653412798566)) (node (lf 87045020344130017658339344) (lf 122060220711062) (lf 3260721) (lf 87045020344130017658339344)) (node (lf 1062946280693858444) (lf 53332622835744) (lf 16912449543) (lf 1062946280693858444))) (node (node (lf 13490069641) (lf 5167980613) (lf 130307900350637) (lf 125357211287616)) (node (lf 17593863946260) (lf 15906611405) (lf 69826371108926) (lf 17593863946260)) (node (lf 123708011454617) (lf 68725987057755) (lf 3342673) (lf 123708011454617)) (node (lf 11879702701) (lf 6913024035) (lf 125354526933016) (lf 11879702701))) (node (node (lf 1302673) (lf 7896134315035445444742) (lf 16040943847) (lf 15436636262)) (node (lf 121506572181645) (lf 14027432137) (lf 3350935) (lf 121506572181645)) (node (lf 15369281669) (lf 139103053766813) (lf 3187075) (lf 15369281669)) (node (lf 434196) (lf 61029808136231) (lf 126454307012636) (lf 434196)))) (node (node (node (lf 4630585349) (lf 11732696719070564040734) (lf 15638241481) (lf 1597492)) (node (lf 1543675923) (lf 8560262142083443753096) (lf 1007715) (lf 17046683727)) (node (lf 35736342749213) (lf 1761367) (lf 3178789) (lf 35736342749213)) (node (lf 128654538801323) (lf 140202833862875) (lf 647175) (lf 128654538801323))) (node (node (lf 1237127) (lf 12953567392) (lf 59930565189677) (lf 15033172022)) (node (lf 1237015) (lf 1679437) (lf 16980476124) (lf 1237015)) (node (lf 123705863954589) (lf 123709622395033) (lf 3178821) (lf 123705863954589)) (node (lf 7449468967) (lf 123710025212065) (lf 85772107743256) (lf 7449468967))) (node (node (lf 95118293082253) (lf 97926681079912863791333380) (lf 15906676909) (lf 13422362691)) (node (lf 119307817394327) (lf 647239) (lf 140203706269886) (lf 119307817394327)) (node (lf 1351717) (lf 6510321741) (lf 3211615) (lf 1351717)) (node (lf 12953460911) (lf 486445941139456036) (lf 94568469331996) (lf 12953460911))) (node (node (lf 1187857) (lf 44535120453701) (lf 16040911023) (lf 17047249022)) (node (lf 990878240020267148) (lf 14027399313) (lf 3326217) (lf 990878240020267148)) (node (lf 56628540137507) (lf 139103053652125) (lf 10469212167) (lf 56628540137507)) (node (lf 4161200166) (lf 495452590436827174) (lf 11543167020) (lf 4161200166)))) (node (node (node (lf 10000343173) (lf 140200686117039) (lf 7449976939) (lf 14362001460)) (node (lf 1946329107) (lf 876611) (lf 8523849851) (lf 125359358771296)) (node (lf 35736342732825) (lf 47834259308566) (lf 3326245) (lf 35736342732825)) (node (lf 486415151055273996) (lf 140202699612375) (lf 14362001415) (lf 486415151055273996))) (node (node (lf 40133852209157) (lf 1597507) (lf 59930162339885) (lf 17046683702)) (node (lf 30238650327059) (lf 7315497029) (lf 16980476124) (lf 30238650327059)) (node (lf 88521223381137) (lf 123159866572952) (lf 3342663) (lf 88521223381137)) (node (lf 12819226795) (lf 1013431976714764448) (lf 105563317338136) (lf 12819226795))) (node (node (lf 253969) (lf 918844288368394372) (lf 139104127393965) (lf 1597519)) (node (lf 10671595675) (lf 1695943) (lf 3195139) (lf 10671595675)) (node (lf 29140078338053) (lf 68725987057693) (lf 3342687) (lf 29140078338053)) (node (lf 106114751766673) (lf 130307497435301) (lf 10469531676) (lf 106114751766673))) (node (node (lf 5435957257) (lf 468418346611163204) (lf 9372022478413690945710) (lf 125357748158536)) (node (lf 6375612447) (lf 745555) (lf 3260687) (lf 6375612447)) (node (lf 126455515504774) (lf 1135028616763637916) (lf 425991) (lf 126455515504774)) (node (lf 1564827) (lf 1071984270166769830) (lf 109962706092076) (lf 1564827))))) (node (node (node (node (lf 286739) (lf 35738356211759) (lf 7047274569) (lf 125355869110316)) (node (lf 14026940557) (lf 114912455614601) (lf 15906513073) (lf 15033172047)) (node (lf 14966595743) (lf 6241804309) (lf 3211543) (lf 14966595743)) (node (lf 127555161342088) (lf 69825498701911) (lf 12886007872) (lf 127555161342088))) (node (node (lf 7231862348606289805445) (lf 35738356162593) (lf 4501501009324950700074) (lf 17046683700)) (node (lf 29139004465157) (lf 1925325) (lf 2072701) (lf 138553766936676)) (node (lf 53328528744465) (lf 122060287959190) (lf 3244331) (lf 53328528744465)) (node (lf 8707655931444491223180) (lf 53332622934096) (lf 15301927012) (lf 8707655931444491223180))) (node (node (lf 13490004101) (lf 1614019) (lf 16980484331) (lf 13893107776)) (node (lf 117658348609670) (lf 14832738501) (lf 69827176546398) (lf 117658348609670)) (node (lf 123708011454621) (lf 122060556427418) (lf 3293515) (lf 123708011454621)) (node (lf 35737416622125) (lf 7181475939) (lf 13892780056) (lf 35737416622125))) (node (node (lf 647199) (lf 98531217785703672605851654) (lf 69826438291503) (lf 15301640259)) (node (lf 88521223397517) (lf 53331750363153) (lf 3285391) (lf 88521223397517)) (node (lf 10773348923200854310916) (lf 105181121531399715726917660) (lf 3309935) (lf 10773348923200854310916)) (node (lf 1450129) (lf 1062977070777794724) (lf 117658213859356) (lf 1450129)))) (node (node (node (lf 13020217476) (lf 69823350956063) (lf 15638257865) (lf 442420)) (node (lf 14027071633) (lf 8560226109437932765320) (lf 130857723101360) (lf 15436734566)) (node (lf 14966841503) (lf 6174687252) (lf 3178785) (lf 14966841503)) (node (lf 11745468587) (lf 105785658228184424664121374) (lf 1597575) (lf 11745468587))) (node (node (lf 319495) (lf 4362469408) (lf 130857723322538) (lf 13422362678)) (node (lf 83417800140907063963435012) (lf 1925315) (lf 8389607516) (lf 139654889193596)) (node (lf 87046200935750735069642768) (lf 123709622509769) (lf 3326257) (lf 87046200935750735069642768)) (node (lf 3288719399) (lf 53332488618016) (lf 16912539772) (lf 3288719399))) (node (node (lf 13490135177) (lf 6778593349) (lf 139104127639725) (lf 126456722931776)) (node (lf 13745371906056) (lf 14832738445) (lf 17114710238) (lf 13745371906056)) (node (lf 123708011454609) (lf 8389369947) (lf 3178845) (lf 123708011454609)) (node (lf 106114751783085) (lf 1876069) (lf 126454038577176) (lf 106114751783085))) (node (node (lf 1433745) (lf 8486430125394151096454) (lf 17114718443) (lf 16912449603)) (node (lf 720662262378037388) (lf 15101206733) (lf 3178761) (lf 720662262378037388)) (node (lf 125905692565637) (lf 139103322218701) (lf 3219847) (lf 125905692565637)) (node (lf 3557064724) (lf 495453140528414790) (lf 138548935098396) (lf 3557064724)))) (node (node (node (lf 2483200005) (lf 12953575599) (lf 1908965) (lf 13422362676)) (node (lf 1220629) (lf 647245) (lf 1007699) (lf 17047347326)) (node (lf 35736342749209) (lf 52232641372183) (lf 3227941) (lf 35736342749209)) (node (lf 1417261) (lf 140202833862871) (lf 1695751) (lf 1417261))) (node (node (lf 1368199) (lf 106115624206496) (lf 68726792478765) (lf 15301640246)) (node (lf 30238247673875) (lf 5436448837) (lf 2072812) (lf 30238247673875)) (node (lf 106113677910169) (lf 123159866687688) (lf 3211591) (lf 106113677910169)) (node (lf 7449600047) (lf 123709890961617) (lf 94568200896536) (lf 7449600047))) (node (node (lf 95118293049477) (lf 112713432342661) (lf 16980484301) (lf 13423370312)) (node (lf 720660063086346376) (lf 778319) (lf 140203706269886) (lf 720660063086346376)) (node (lf 29140078338083) (lf 8389402717) (lf 3244383) (lf 29140078338083)) (node (lf 12953460909) (lf 468429893160960036) (lf 10469408796) (lf 12953460909))) (node (node (lf 2214731789) (lf 57729796874309) (lf 17114718383) (lf 13422420040)) (node (lf 990879889489035404) (lf 15101206673) (lf 3162383) (lf 990879889489035404)) (node (lf 56628540203047) (lf 1135030266232520908) (lf 10470088732) (lf 56628540203047)) (node (lf 4161200150) (lf 131407143297191) (lf 105564659515436) (lf 4161200150)))) (node (node (node (lf 13221568645) (lf 140200686117023) (lf 7315742819) (lf 15033172020)) (node (lf 3556941843) (lf 12175328519692063703106) (lf 8389615723) (lf 126458870415456)) (node (lf 53328528777241) (lf 51682885550102) (lf 3211559) (lf 53328528777241)) (node (lf 97318390292621) (lf 8265145767599913156766) (lf 14362402902) (lf 97318390292621))) (node (node (lf 9739988966106397196292) (lf 565315) (lf 68726792233005) (lf 12885450816)) (node (lf 47832446984211) (lf 7315628109) (lf 2089087) (lf 47832446984211)) (node (lf 106113677893785) (lf 1794139) (lf 3162443) (lf 106113677893785)) (node (lf 12819226791) (lf 1013431976714698912) (lf 10201096216) (lf 12819226791))) (node (node (lf 647185) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 14362001475)) (node (lf 14698127515) (lf 1827023) (lf 3219847) (lf 14698127515)) (node (lf 55528894341157) (lf 8389369933) (lf 3309933) (lf 55528894341157)) (node (lf 12953460909) (lf 129757943210180) (lf 13087506460) (lf 12953460909))) (node (node (lf 3288604689) (lf 468414498119122952) (lf 16040960233) (lf 126457259802696)) (node (lf 4228112407) (lf 679955) (lf 3293455) (lf 4228112407)) (node (lf 96768164659336) (lf 1135030266232406172) (lf 1105972) (lf 96768164659336)) (node (lf 12819194011) (lf 130857387475110) (lf 11543371820) (lf 12819194011))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738356211743) (lf 7047258185) (lf 126455380754476)) (node (lf 10805715081) (lf 128107668906181) (lf 130857723298000) (lf 15301640271)) (node (lf 12819095707) (lf 5570600981) (lf 3227927) (lf 12819095707)) (node (lf 127555161325704) (lf 69825498701855) (lf 548871) (lf 127555161325704))) (node (node (lf 1105927) (lf 4362584112) (lf 16040960235) (lf 12885426230)) (node (lf 1946329093) (lf 1794255) (lf 68727732019293) (lf 139653278580836)) (node (lf 53330676293657) (lf 118761685827734) (lf 3326251) (lf 53330676293657)) (node (lf 1062946280693907596) (lf 436900847076114464) (lf 15435874311) (lf 1062946280693907596))) (node (node (lf 10268844169) (lf 1630403) (lf 15906726061) (lf 117660629778496)) (node (lf 1253401) (lf 15906480325) (lf 69827176546366) (lf 1253401)) (node (lf 106113677861009) (lf 1810525) (lf 3342667) (lf 106113677861009)) (node (lf 35737416605713) (lf 6778806307) (lf 117657945423896) (lf 35737416605713))) (node (node (lf 647215) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 15302418532)) (node (lf 121506840682651) (lf 12396576851988690042896) (lf 3293443) (lf 121506840682651)) (node (lf 11611185285) (lf 139103322218715) (lf 3342703) (lf 11611185285)) (node (lf 12953460881) (lf 1892455) (lf 123155772080156) (lf 12953460881)))) (node (node (node (lf 1089541) (lf 69823216672815) (lf 1908967) (lf 12885426228)) (node (lf 14027202705) (lf 8560262138234951729288) (lf 130857454665904) (lf 16912449615)) (node (lf 1318945) (lf 5503483924) (lf 3211553) (lf 1318945)) (node (lf 15772000427) (lf 105785658223678075989245982) (lf 13422362631) (lf 15772000427))) (node (node (lf 581639) (lf 106115624206496) (lf 1941613) (lf 647222)) (node (lf 86321931657349) (lf 1925339) (lf 68727664902236) (lf 86321931657349)) (node (lf 88521357631641) (lf 123709622509721) (lf 3211583) (lf 88521357631641)) (node (lf 7449485359) (lf 123710025212121) (lf 17046683655) (lf 7449485359))) (node (node (lf 7379382255801213173892) (lf 55530236715013) (lf 16980484325) (lf 138551351017536)) (node (lf 17593863946248) (lf 1695823) (lf 17114710206) (lf 17593863946248)) (node (lf 2617548835) (lf 6241869853) (lf 3277149) (lf 2617548835)) (node (lf 12953460911) (lf 59930162274341) (lf 138548666662936) (lf 12953460911))) (node (node (lf 1433759) (lf 8486466157489704943750) (lf 16040943791) (lf 16913031292)) (node (lf 990879889489084564) (lf 15101206729) (lf 3211529) (lf 990879889489084564)) (node (lf 1368103) (lf 123709890863261) (lf 10200743943) (lf 1368103)) (node (lf 3557064724) (lf 495453140528414758) (lf 139648446742556) (lf 3557064724)))) (node (node (node (lf 4630683653) (lf 12953575583) (lf 15638241481) (lf 647220)) (node (lf 1677893651) (lf 745551) (lf 811091) (lf 125358687682646)) (node (lf 53328528793625) (lf 51682885648454) (lf 3260709) (lf 53328528793625)) (node (lf 59926672416805) (lf 123710025162911) (lf 1105999) (lf 59926672416805))) (node (node (lf 1630343) (lf 106115624206496) (lf 68726792429645) (lf 15435874358)) (node (lf 30238650343447) (lf 6241787981) (lf 2072796) (lf 30238650343447)) (node (lf 123705863954585) (lf 123159866687640) (lf 3227975) (lf 123705863954585)) (node (lf 12819243183) (lf 123709890896033) (lf 10200973336) (lf 12819243183))) (node (node (lf 112711552966797) (lf 125907571875973) (lf 16980484269) (lf 647235)) (node (lf 7969714099905612644488) (lf 909391) (lf 3162371) (lf 7969714099905612644488)) (node (lf 55528357404707) (lf 6510321693) (lf 3277151) (lf 55528357404707)) (node (lf 11879686289) (lf 486444291670442020) (lf 10469425180) (lf 11879686289))) (node (node (lf 2214731785) (lf 44535120437257) (lf 140203773485287) (lf 13893173320)) (node (lf 2214846487) (lf 8265082710607389065360) (lf 3211535) (lf 2214846487)) (node (lf 10847144907794593103878) (lf 1008927827197264028) (lf 11543085063) (lf 10847144907794593103878)) (node (lf 3691298838) (lf 130857454854342) (lf 11543273516) (lf 3691298838)))) (node (node (node (lf 13221601413) (lf 17114325167) (lf 7315742763) (lf 15301640244)) (node (lf 29139004497941) (lf 1695949) (lf 8389615707) (lf 138553498501216)) (node (lf 35736342732817) (lf 122610110881943) (lf 3227943) (lf 35736342732817)) (node (lf 130303739125901) (lf 1843297) (lf 15033171975) (lf 130303739125901))) (node (node (lf 9740205138888510980100) (lf 581699) (lf 13429720636300764741676) (lf 13087801408)) (node (lf 47832447049751) (lf 14027432133) (lf 69827243663455) (lf 47832447049751)) (node (lf 123705863938201) (lf 6376104027) (lf 3195211) (lf 123705863938201)) (node (lf 16040452263) (lf 1013431976446263456) (lf 13087473688) (lf 16040452263))) (node (node (lf 253959) (lf 1630279) (lf 1957999) (lf 14362894422)) (node (lf 14698143899) (lf 1958095) (lf 3227907) (lf 14698143899)) (node (lf 55528357404677) (lf 6241755165) (lf 3211631) (lf 55528357404677)) (node (lf 11879686289) (lf 129757943210148) (lf 109961632350236) (lf 11879686289))) (node (node (lf 5436088337) (lf 468418346611163144) (lf 16040960209) (lf 138551887888456)) (node (lf 6375596055) (lf 6107619411) (lf 3326223) (lf 6375596055)) (node (lf 127555161342116) (lf 1826911) (lf 442375) (lf 127555161342116)) (node (lf 1400987) (lf 1908841) (lf 13892943916) (lf 1400987))))))
set_option maxRecDepth 524288 in
private def p2474450 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdf41bc87a90f760b2c1ba47bb853e0df41bc87a906ea0b340768723034d1ea61a187c701d90a7e14f82a706e91b4617986d08db3078c20c86d88de71bcc3d447ab8f561eea1bdc091059a014c1bd46f38f9a077417784190922111c379804d03d602a405185bf09ba16ca379c1dd0f9a106437987c10fab059c0c347c185de106424882cb0f820cb412e87d505190976122825c8fab123c123803704de0fd40c247c18f56097414947a98f521f0430547c9840608d23d4c7c90f521f4e36185d28f931f340f581dd012a02a405186fd0d9a1e9237ec033006215d437e85708f530bbc2ff85790bf20da426e846d0f92079c3d447c98bfe17e43e447d1821e08d23e7c0e106f51f360ee84190f591f2e02580908f9310643dd46cd87660534366871d08ea134a3dec4190f791f1e02a800c8f7b0d1c35c83b70bea1f0c3de864a8f8b125425447c389621e841e781e8860f125c18383d48f7b161431f816907ca095c00643b78e6a0edc3de83470f3219423dec7bd0f830d1c3cc47bd8f7a0d1c34087a10492093435384b103d210bc0a987bf882a0f923dec347095a12c424d84390ba21a9c209804d03c61b623ddc48f09220b2c21382b08f7304f40a583788f670b1416082888f57091412382888f53073c38e839909a50ede3d487350f66078c1db814b0f490ede1db81e30f56086426847ab8b8a16fc1a087ab0922123c165846d05611eae20a87aa876f078c1db87a48f6f02a43b147b38f661ed636185d88f671ea4322863f06de0da415881e90d9e054c325841508860f7a3d4c3470f5210540f487a102a609243c083e48f6300cc3d7c03101a91eb616f82d9091d1ea639a87a30f521eae36785ca8f5312941bc813d0f4f078c3d2c219046d1e8e367864a8f4312b43cfc49506151e7617c831a86fb0a84155837486f30df415183788f370b042484799893612b23cbc1e3046d10ae21581928f2b05ac1ef479382ce00323c8c1e5009606123c7c49b09911e36029813b01e9135e2b584d7000d1e2e0d681f28f1301340c244f18ad213c23c3c47107ed1e1622a84b28f07075411845478a8e0a723c0c42f09611dfe21784b88efb027c0f5477b85ca09fa3bcc0af00191dde026828e87930f241e586be8eeb0d541864773892a0c3205ac0b7016a13823aec24d0eb91dc605c81f48edf09841f8476d83b607340384315862a09fa3b5c11d07591da622f848c89ef13dc034476787860fb222dc45b0e991d960b781f28ec70be4186476188120f7a2a0c54105391d7e17c830a8ebb0f0c1e8475b81521d5a376c6ed07a91d6612686f48eaf0d5c3aac24d06211d4e0b483de8ea3028c187474f83c612422a1c45b0975139614e84e50a851d3602b81aa8e97095c1f04749831e06a236bc1370dad1d1e015802d03ed1d1605181ee8e87078411b416d82da00323a0c391064107460e880708a7b106424841cf83ce073a26cc4d90a7a0a721e9c3c307a51cfe0fa81f3017a05d40b984e08e7b126c255473b80f201dc1154421883610841e8473985f20c6239bc27d00f609ea39ac0a303d51cce23a81d1091d1cc609e813f0c911cbe0e5817c8dfb0ccc37e4723831a1c8a0dec1bd03091cb6134832a8e57063403847298a7e0a72393c4110c991b0610f86c08e4b0e54268472381b601c237ec13f01ad107e10a86fc83370e142644199839601c20c5c1990336107c0c5472186e204fc38fc2ef06660f0238ec21b043a01c2008c01103dd1c6e0e881848e3307640b481868e2f113c1ef4715885e1c4e1a384b28e23076422b84908e1f0b1c16284b28e1b11c426745398ac614e2385c269064d1c2624d843909551c1e11c810304611c1637581868e070f0c20083d48e03003437fc245048e0a3a37ec21700e11bee0db810300e1073e0e780708df3115c25a46f785220a3c15f825c8deb0be418746f388a60774378c2ef09211bbe1b084b08ddb125c18746eb83b2078c2fa46e982d2105c0c046e786ae0c42372c1d502f91b8e17782908dc3104c30f46df83c6123a36ec069053a13dc2b6853e8db7082411346bd86ae04841d444dd86de0da415840c981921334238867d08ea1af432084d10c2a080c33a86530b1e137431646d983d2054c0c346d7829201c226ec4dd03ea07cc0f481eb044e08a404980f702ea05cc00a81c709c11af61ff85910cee078c35e86d90dae08da36cc1e3026a08da35cc42f068e12c227fc53b09d701a427584fe89bb07d411480f70d71032626684710cfa11d422f8615019213440f482030c5a164433b822100e201cc0f580150cea194c2c781f503e6024c0ba8173000e136c20a84dd0cf613dc29a83c300d20fb405f82628daf051c03846d586b60ea2369c15303d11b4602980908d9f05740f440c98c2a18b4266847509a2164433b820304420864038864103e607d40f481eb045205bc0f281530192060402385c08d9b04e40a680708d9710bc25746bd843a078c03880470d791b260f2804703091b1e09382288d8b048411444e1800e01a426d856d09ed137e00384e109bd1b0e05481ea8d83088403846bf800e0a7426f85690a811af60bd818489d3001c27584e88d77076424446b983e6089c11481750d6f01f435ac069039213d42b5852883fb07f40d346b3828604cc03846b1828a08d2156c2ad00191abe05f820703e9) (q (ReplayFast.packedGroup 6 0x1512298c0270a61091e01b82468477162c11d417b806a05ea137c2db04dd09ae16d826a84db0b6c136426785a6099a132c2d304c9098e169826284cf08fc1334265847e0992131c23f04c50ac62c682b08017002c158400d8cc60032309c66f001916fe2df800c8bf318ac00645dd8c7e00322c4c613001915b632f800c8ad719ac00645698bba00322b1c6670019157e339800c8ab317e400645518caa00322a2c65b001914c62c4800c85570aac0064247848e003211dc23b00190a86150800c848b0914006452d8a6214b2293c5310a4d148e29885228a3714c428d450b8a62142a279c53109e50a762ac829c80d3156403440078ab2001a271c56309c5145e2b185168a3f15a428f45158ad21452283c5690a0d14de2b485368a0315b439441df8ada077a27ec56d0a0113d62b584f489f315ac2a8429d8a8a0a72034c4fd00d113d627a806889cf13e4034400789ce001a271c4e3000d06a62af81a88cef1eb43d540b5805602d218ac2d706290f2612183c88b8b1bfc37b455f83ba1e9229fc4190f2114ae22687488a2310041e944fb882a1c620bbc02d02ed11a616b846885cf0b441734253847a094a233c2d708cd0e3e16a838e87170b541c5438d85aa0e3201fc029007d00f6014803c84cf00bc1334265805e0992131c02f04c50ba616882e8818300ac060425b848a096a027c031009d0bde16c82f6818b00cc06240c38066030a0bdc1b902f5137601a817a84b3091412c439d85ba0e72137c24704dd09ae123826a88f70b7c23d426d848e09b226dc7730959135639a85b2889709a41fb442985f202e418c441384d21dda1dbc50906fb13ec03441df89b6001a0ebc49b020d06661bf84d4820f0d54254401b8472006a045c08b0df500e617c877480371ed401c801a81630e54177832d0771006e0ec85bb01461614322863f01d607b40a987bb085e1f1c0d0801b031a1acc32483550f8a1dd200dc1d701ea03c40d080dd085202c4158801b0586024201cc0390c8a161408381df011604bc0cc41df8c8a1614083863f0db205b60ef8198820f1614322863f020e1cc409d812f06aa01c40c6820101ca06840b687bc820f1614322863f01d6041c3c987c703af03c439181a0820f1de43c64039807203ac0db85850c8a18fc08381d700e1041e08181070f8e03c201cc0390c4d0c5614e84670a7e15b42af40398072080c2c2863f03e61e4c0b787db02fd07f629585630a2100e61aa80eb0e62192410185850c8a18fc0f981f50f2605bc0be817f0072011c02683ff0c8207f43c786c10ca107f61bf83bb077a0cbc17083150c8d074e24d84ae834f114c1f240eb876e03ac3e983b701d617d40d385ff028a15e41a381a90c16126c254842f0dd608d4101841f098e0bd43b441a983a61e92075c3470de6104c0d381a901d61b0c2d985df014607b4186831102a61254124824d09520df42f440eb81d619dc2e085910caa028c3ec84dd031e1f1c3e681a081d70d1c07585c5014607b4186831102a61254124824d09521a2421783e5049a105434440eb83aa0d1c075858d0ae2137405186ca81d703ac0a281fd0d620864225472b8e6a16ea379c6f30351112e1a3842f0952125424d830b0ce6093426e844b0d4d1bce25287b9085507f60ee823503fa014c20f82df05b21232215c1dd047106a60d38413068e18fc32285850c821b0c2ec84dd031e1f1c2158447035110ae2c2863f02a607b40b6864b080e093414fc3070615069e1db8347034e17cc14f86030b6a028c188824903da054c3e186050eea1254254837d885e1efa0e9c21903a6073c06d82010856133a14fc3b70bea078c1db8347094a17d43dc87c30c0a15e414f822f0406107c20a81f3008e05bc0c242c18e5601a20d3c1a703aa0b021bcc59d06fe0c8a160c413034e0b0419d8379006600dc2d0857101461dd417c83270b390de6252837901d60df437987dd02821ea41ba82cb0f261d32160c1a705821ebc2c042c1894a0de407587b905811bce252829f0de6107a3d7c4a506f203ac3dc829f045e080c10b82150de607d403880b30f5d069e20983b7068e16143208649034e16ec05181ed0eea054c24a84a9085e1bac252837906fa1eee3e381aa825701a4095872b89ea15ac28641a7876e1bac2528379068e03ac3ed81a7092a0c2c124824d0c960dee229816907c9069e25283790b0a0a7c1a384a9085e0dec074813b025e1cac0d3437b86f21614160c37d0f761ea4023837505820dea0fec1fd01d91f6e20a87bd8f86192a209c3b708261ef23ecc1db039a0514038841f01b608040c7819d09ba03b400580b08d9707b40c7830d02a6068c24a86ca865309a419446f3894a0de40a081db00a603ac076834306ea0b2c0fe46d981b608040ce877901d913ee2b184fa8da307c418d4413868e1bcc36c84130da200c43ec804b03ba1f7a3ecc3470de61b6420986d10062129414f841f068e1b64209804b0da1104e2da80a303da054c1868311092a0924254842f079e181420983e48da31bcc36c84a5053e0de436887db094a0de436881dd08321f643efc4a506f203ac3eec379053e1eec073813100e2063410040eb868e025407581ed061a054c24a86cb03551f6e0ee8419083e1f6601a857103021f5e05187cd82a607b2368c1dd02821b423e0c15303011b6602686d88f77) (ReplayFast.packedGroup 6 0xdc42f7471d84920a0236bc47107f10a9e153881883a30a9c0e8400b854e002a366c2a70ed9073615381cc81170a9c04546c1854e1b02365c2a70e391a5615386cc83530a9c0d4416d854e05b20e7c2a7039d1a4615386d6883f0a9c20f4071854e01c2044c089011e0612346c369108d19660ea801a8c63098418b44e1829e138230cc05501e516561b184b085bf015405780f4859f0dc425d42a7859e0a9a16ec2090d890a9e34882a709690b660e387f8859f186431886590b2a0b3c16c86950936082436d84c9098e1cf43cc8229083606bc15e833f0dee01f436e42d9854e0b6416e82df091a134c0e1886c8d1304a42754645849a1e8230cc2a705b20b7c32281e309190b6e0b38858855309341ec42a785520a9c22b88490d96114c34482db0d1a10041e1842f07a212c430c830903d51b2e15482a708ae212421782df02de0b74318887103e517fe0e386dc855317fc16c82df055219140f1886b091e21bc34442a9885e0a9c15486cb0d121c8c425841510e51b2e2ff842f0d961eb430c46cb8d961a523d6c15d0a221a3420787ad0c62070c36d486f881e21bc3464877841207ca439c8730f5921d628081c5038e13da439c1c305ba0b7c11388718e7a080c269869490df10bc30c815d0a2121b6101822690d710540f187ac85b7103c16d4869812a07aa433c791013a077a432c4d709d9218e25a82cb096d2186004855090bb028c1864215842a08023f5c371096d04c62c086310fd6050420f81308fa71f4c1f642c3891e0b0c24441318fd616043188131039e08c23f5c7eb10b9217e2038829849a20a242ec5810c62107c3cb485b888a12ea42cc05503551596034856490af1e6431c485583c608e2429c18d034121461b584b6909f111425a484d8d4e082431a484b88a2110c3b442c1858204b2424c459088e1da2423c0dd06891f4e11f87d285b70b6c16f83fa8fbb0d543cc438b85aa0e2a32fc2d50cbd1f4e16a87dc8ea710243a947bf84821f4a3a6c4590e991d7624f87be8807100c3ae428d882e0a3227fc02f09fd196e22b865a903b103440e481f889e207a32ac5ff0ca909be01b826e84db00dc136484581ea01542af48438d2a002c2af47e981721fa23eec38507061f72135c03704d51d5e05087568ce7100c1e1867290830b9409483ac8edf100c1e1876e907f0e140cd8495062d014602880ec907b0d6c258428d808a095c146483b82aa137a232c20b08ca131a0c3c16b030d0b1e1638490907310bc39e4837868e12da41ac2c704b920ce22f83fa906311d426746f58dea13dc1c384c88d970b7c16e84cc8097012c0c3401d803a09722f1c5e30d9520be123856d072a0cac190832f018520b63b984a89057127421884aa90530c3c24b83d08abb0f142ae47ff83d605640b080990b410d461a887fe904f103c3c34825809a061a411c09903d520860ac84de903f10241ee478586e61e1240cc14110312076235844a903711ac1fc474d83b21d3240cc13100e11d4e2298752902f04f411c481588121e1a409c3950999204603d80770755203e20c848e901b012c14647c58f8a0c2a405c14f03d1202624e84350955201e093822c900b154c1c64803856a1b72400c34b0fff127c25647fd895a12ac15e834b0a811f4610187d08ff7089c11687e5040a04a436e47f9825208b23fbc24d04f5031608580c48f8f0dfc3e344af895e0f4236ac11d0da912be24984ae8847108c24c47f5858a09723f8c4a10fe11fce17c83168fe3128c36e47ef838605f23f6c38507491fae0f082388fd3047406547e7889e12d23e3c7c709991c5e20a87168fcb081c3f1c119045106e60dc81928fc305840f641d183ca07423efc20903e91f7613187db8a6e15023ecc2ef05251f4e17f83010d7d11e623c84ce8f9b082426447c788be0fb2262c38509891f0e1e8849706151efe1a684ac8f7b0d843cc47bb8506121a3dcc35509591ed617e830e8f5f03dc07f83a88f5706bc18a47a9878a0f423d2c46d099915762a083c709bd10fe21f829d853a15723c9c2fb0615118e23184c68f23090411e830a8ef31d1c2bf4777819a1bfc36e477580aa00923b4c691001616fa3a4c44f09651c8e22787228e631154309472985da0ef2391c68908aa002c2b14719889e187a37dc44f0bd11bd6108820f09ed0d962a68364819f00ac01480ce856f0adc15a83108a9f0b4416a83aa8a9b0c3415c830e86cb13942a7836487171bec27a837d0a9a155c1c582f90dea0c3415c83648dff090411e830e8df70bec19f830c8def03e407d84c88de70b5c16a84c48db30bec1a4830c8c27191430946cb801615a2359c2ed092103360158029019918ae30c862a8d6318c4005858c8ce709341ea466f86920d4c2a3466b89ce199e29b82648cc7115c25d465f87060e1c36e465b8bfe115432ac00b0ab118fe17e830c8c57002c2ba4613801616222fcc0690aca119a192c37f064917761bf84d089ff0b4c27f82668ab70bd424841db89361e3c1148227095a03ec19f838b00fa13ac2ad41cd839a076c20f807101b608022d0c4d709be144c2a0843702c900362d0800c8b7f16b430945998ae216fa2c6c5810bf116262c285dc8aeb15f42c4456d8b3a15b22b5c5a90ad515a62ba85688ac716942b1455f8b62157a2acc5790ab115462c885508563166415845458b2e))) (q (q (ReplayFast.packedGroup 6 0x10bc02a86eb0355138e04e87b480b713a427181df0a120304031805b0f5e1bd4250866e874705a438b428787460cd402682710f2a08243a3817f107e21dc2fe816f0a3219540f6871d0a72226443f82868cab21dc0b782090bfa20fc1388747012a02ac1438539919e14d435781290e7d0a1e02688990ada059c02a8025050e060a28cc4170ca9072e45682590396116a1d1c33106261e540bf80c70d861f7c43b80b302de0f8c0f4871d0746177c29c80af0aa10e8e0a988770fbe08240ca80c70746146404e82fd061e092412688b70eea158a1d1c23f047a19943c8840704520e8c13d471d801e05842b14519829e08242fe802b0a2e001c203851902c917f616b82d5099514e62ef88610aa2010c0b385f90e5e22b228bc2090056099c031805b070e04643d787cd045612840e4852d0cdd099e06085050a12141c0ef853902e205cc13384e70e761dea1f1c8770fbe06541e681e9029e07ac3f280ab013a03040b285170a1105fe3ca80c70bfa05fc321863d0b060f8c19a864704e20e14448888b0e7202fc05e871d0c9605740f680ab0e4e083c095835306920c242ae870307ae099421987da8e4f0e140f984cb08ee0fac393471d870a1ce405f88911116160c321841708ee083c459812a88ef0e140f984cb08ee0fac32643e38b0618f432183310c820b94325815d080e09340f682a907aa0a7c055809d08760d242ae42e59102083c10885830c7a190c3e086c303d607a40fb85d9015602740a981551166001c26f87490a42139c1b5837302ee0b943098405075a0f8c03b871c910318f432181f50f82192c0ae824d10cd1f0618985830c7a031c0f581e9015602740aa84e30a12030445987ae82ff05fc19a804d083219520bfc313018e05fc38ac209045207ac08c80ab013a00ac3ef81e9018205540ae85050cca077a0bfc415041207a40a98877044e05bc0bf4655841221dc11381e902de070c3e045fd8f2a031c2fa820910ee1c5419885fb0bea082443b871506261b0c2e985fd0bee1f7c40d86051186219c0ac88510ca9206e2fd85f50d86174c2fe85770bee21dc3ef83830e920e1c1a383730c7e2104060850906fa05d444086068e2b0cd43008271070a222c46085348cab0c4c0b785fd0aee17d438a86070f0a103c40d86548e2b05d420187151129219e20388c48f2b18342c086c30f2a175c2f9858d02ce02bc02a852b10da03d43c6812f0fc601c2426c0d3115a1f8e0e588528f2b189c31786290afe1b0c2eb83a10f2a1b3c42642d983be0b6427b47958e9221b422484150f2a16321d0c7e3044e08a40e281c709ee219c1a983a10fe21322433c1eb0156219c468c15503d1233e1c282090f9a125425084a303e61abc18b84cb075606cc1f582e388ce0c542b382e309d5233617c82fd018118fe04e863e90cb219401e48cb893221dc0ba87f088ef07cc44584770995196e222865a91670d1c1aa88b291930e1c3c5846581021ad21c1c2090056132c16b88c8853b0f0c20083830e06093412884bf098e1194230829d0fa704a40e3822a897f128425f87d29193082426484cb092a128425181f30e9206cc1a383a507520c2c15a86890a8d231e2e28023051d186619480b303e911060578618853b14443818251053a1102344c1190d1107e63cf84c6805700ac01681f8918b1c0c1e248b38e92193a095c3a902560e9244ac8410f5e13dc27388c50a0e0004060488981ba225243ec07f0581147e03e88b2878b09341ec829f07aa0af41a48493078a0f1c0f98541098e06cc28f81768a6b0c4c41f888b03360b4c13284a10946222429a83530a0117e602a887c86eb1f3426584a10ef20b5c2fc434380aa03d4076802506860dd2462c79103be0bf40fa80930619230e302824d0bf5130624c84c107dd23061f584ca917f1f7431c48bd8fba16fa45dc419030922e63ca825b07b922de2f486c30c3d22d60b4841509f61d340d3804304b5228606d88a0916702041d548b18fba193a32fc65f07550c061808093063522be114822700fa071416048ad915a22ba454c043015e22a2457c12f00e122b6023813b01a922ae3ee862291530354437c12f10dd197e040822a88cb131c23284610cbd229e1d08228825701fc09548a5847e090432e8385062d228e3f88498914304bc076487386d621ca44fc077058122761b98842913709842ef48998c361b0c2f240498062012244bc4550c5522561b580ee912708a4090888691230d5c3db488f815e15d2446c113023e139a3f1c20d0fc5222e1c287f28cd70b4c335483f847e20fc32e4889870a066c41f875f074a12842518265056a1f6a443c7dd0bd922161628880853f093414f8754910704641d44881903e113c12d80230ec121fe057856c90fb03d4012837304b121ee13e8737007921e6005859890e70dcc0054041815e010409d80d6811f113c0474375858a0dd2438c147026a01c235dc40f0d75023e204881f0896121c244870f011e0bda3bac043015e1dd2437c13b00e120ce0058562905f002c41747f9890e023c2444283902a113c40f826b05061fe2024c04900e11eae20d87aa88ef05bc12f883282ff070c0bf43fd88ee0ff2436c36b06e61ac21f1c44907c521ae19683be90b3002c2b64847801615aa40cc47110251fe6238840d090d1cc622287308f5b11d4038476d8d42) (ReplayFast.packedGroup 6 0x16002861d05ba049c11482090c190b7600080050b6d0b661e782bb087d06c60d883ee800b001414ec0010e55096618883ad01a201ec15b827705ce00fc279854a848320242ff42118e92221440f41f9889a063c0d141cb84a20c420c4c3730a850016002800103121cd43ee85ce800b000400281898e6a1722002c0050e6a0d1c00087490b9607a40ae8188800b00040f580a3000a16e20c4c001068e198c2da417f848208f43a885bc82571f9443a87fa81771f9440485ff0ff5016e00a81f5012602ea000c0010c761a8402d86250ca21ab41aa86930ce216bc13381eb03d21ee43d087e5096202ac24e849f057602ec28087fb040a089419a84f680b7000431280010ca21a8431d86930ce216bc36185ef03d61f940f480ab013a054c05d8205017a182c02d855e817b055416c40bb844e08a40f9807d035a138202dc0550a5600643a688428003000430e80010c9218cc104859f0d0a031c0fa8877044e08a40f581ad00fa03dc05482c080831b3c2fa4025880e1082003c8890c55000600088b1004a22fc02d820911261f743ef85ad117a02cc02180af00aa059c02080070685016e02d88aa804b009445f82dd0d86183a012c8b1117e22ac443805b117a002402180af00aa059c426888700b6009445e405b84121f7433685ab0d1e0e84304402582ce0d0a00cc0dd06d61102003c10f025e08ac03881c310a50006000860f00021e542c1863d0c86031c05d8211041e001c1c282f911221ce444580bd025600941a98349116617d4325817f02ba15740f684990612128438183d50a82101c333400780021e5400380bb041e08442c1863d0c86031c0e585f5004a0d5c054863f03da1b9c36c830d0032125424b83a30c96056412883cf00b613a426f81df03ee151c292851d031205dc2308424804b0e8c2c484fd02ce010c2ec80af00aa009429585830c86031c095837f03f2095430980dd06d60d120fcc167008602bc02a80250e9a09620e5c6c30c8e02ec2c1863d0c86031c2ec829d0c9605fc0ae81ed03960274184834706a60d242ae877f07ad072e0ae8647041e08442c1864302560dfc26181f901a607dc32080b303950a763a482e506d60dcc0f486410c26054c20b844907bd07e631f86470b0618f40bf815d01a619040fc84e903be14ec28e826302e205da0fcc1730c9a09a419041cb86460ca412f864d02e310043b340d3880e0a7a05dc5830c7a190c06381f303ea02ec1c288911116066c05f84cb0e4e11dc1f584a1036619041ff864d0256102c337864b0a460f140a78176817707d40f980c70176202c2fa85830c7a190c1d1864b02fe099c02d40bb8c8e07d43e087a2800b00140fc823d0ebd00160f580ab02e100063ca8007094a031c069861103f2186c05d819503960e8c30f861b0c2e18442bd820903e607d405983250cde142c28d83750182233400280010126058c187824d0c2a0e0c1bf829d0a090e0e26581b30a110dd603183870a110c9625083250f99072e0ca86170af6082425f845b03e6072c090822b07c60eb20fcc20906ea07ca05dc2090be21f4c30b86110af6031c0fc846506a60e0c30f81f303ea0edc04982fd01760c3c12485170c4210442094517878605d445143b7862617c430b857b04120eda282c6190c410e0e10488a70705119618982090be21f4c362857b018e116c0e5c1f3039607d222dc38711050f8e0d68464876f089c3f281c7038a0edc0604267813a07aa069c7950412001c063802b0fbe21dc2fe80b301a620fc1d083750c0222641f1826710fe15b40b8804302ce01541a380d70a5603cc08780dd0456002c0e1845a86eb08242fe802b070a233c28286af1116132c094826103660dd2284c5fd0cde14b4344822b0a3e0722069c3130f2a031c06983e304ce05c427ec3470cc505c610485fd10ee1f7c01587910c7e1ebc060805b0a1205c41be84bf825208ac19ac0810759099e055871d03d9034e18987950fbe02cc10485fd10ee00ac00380c701a609c402685190e2a18142fb870b0c0e10041e1817302fe016c04e82fd017615344658499025212fc32f417f81561f82069c2090bfa21dc3ef80d30e2a181446185f70bf6101c271886702c2145a069c287041217f443b87df00561e4431f87af074217ec40d8605080e1d540558266800f001c3078795000e0cd43ca82090bfa00ac27e8195000e034c2ea812106ae1af411588c90759034e19880070c2a18443ca82090bfa13f41d1861f049a219c0a98575008602bc2fc80d302fd13f63ca800709fa0cd619a82710c36141610483850a6a222c26583eb03e513f63ca8007066207e60fc83130412031c3ef85fd005618442f886150c3e0934433815702be016c17e8093061d07e610481f90d8a17520fcc313018e03843ef81f9050f0d1c3a441f9841200ac3d781f9039607ca0fcc129108208ac0e385fa839717f40e5830d092a2334263850903660df20e5c5fd01260304282850909fa0df405681b3002e07e20bfc167008601540128009039617e2003c17f0f2a031c14386430b06001c19a8647009a0e14448888b0e72176439380bf041e04ac1a3858902ce02bc02a8441004a14ac06e82550c25001e2c1863d0c8606540638313066219040f481530746192c126875b02b205842ec84e3000e016c29081f503ee083c0bb84030b12)) (q (ReplayFast.packedGroup 6 0x584410437786a60d2418480cc85cf0e4c346407986de0da4158400780f2001c1b2411b80e21b044184079823601e215bc2f30a79046e08d82e684f31114391420b86fe1ce20e5c2ef072a21aa03cc079056e1cd430e407980f2072c13c87710415072e0e587350ba909e639a861a83970e54173810f04f20e54189868d0e4a204c11081ca85cf01e411442e581fe0e3215bc0790d8d09e61b78728839711b4417412781421d8a03cc00700f20d92067c2d305aa1fca03cc7350c1a01e405c820305c902062f6836f0d3d01e610180810c360e0c06782b700f2028431185d509a2133c1cd846d0f0a18aa067c59f024e033a03cc20301020e0c040820303961bfc03c41cb8c72134426784b710c60e6c236886d06ed01e610382050102080c311861d00f2049c26884cf0e32187c116839b08da10543a481c30f3618aa03cc07906a6072a03cc127000e08b406886d900f20df427a86dd0d6a155c2a48433071e0eac173827910510e0e392869910c612d425b844506ce2162040c00701020d9639a862485bf0b5416f43258eba1afa040c3250416081410387350c2e15ec30880810c390c9610582030e6a1c9430d80b905cb177439c420d8d06083216fc2d30fe61a0a164c4d1099e0e643d64081824e0d541d688070eba12b43d08081093a200a160c1d10f950ade3428251824e153a106c65d0b361b720fec35d03df10f425841af86fe10a208ac75d095a12c43d08791093a0aec272407d86ba09443d0400783fa083411481150236043c113807d000e038c24d87990e7a131c1a3834d06ba06bc20d8777014607bc2bd8611065107f600381f98e6a188a0f7c095014617541c185f081c71bcc24d868e819b090c1ea4007894a00141cf80c701c607bc10685fd044e08a403e810f022a07e40e28007014605fc06681fc800f17f4252839f0af618442ea81fd06e20b3c04a885b08aa001a106c20904171cd430641f983f217c20f7c11b045208241db40e3800a065410581ef01c5082e08d80a1045208b406780d1041a082c03c86b50d86185a0fec2e5071613220fcc1ef0fd6174a0f7c45703b21f5c0fc41bf85920c92096c6b3117101d603187e703b6018c09680750c1206fc31181eb015222d42f641bf83b20134374863902de21da03ac12d00ea00141cf849b0f7a07f2096c12d0c7204b42d5866d0d1e01d4232412d80ea126c3798005073e126c3de8799069a0d7411382291012071c0e286f7025a0b0428785870a0101d600281db041218e403a8063082a17cc229816903b2069c0df87bd0bae1d340d5805504b506fe0ec8453082a0ccc177804d09160d9437481bf07ea137203ac49b04121bcc30682090afe082c10682090c5201d20edc45b0b8616f42b785cf0892076a0e4c113031702ac0ad81ee80eb1e641a6835d0652099c39e8809045a10d436e85410a4e01d4089800302b6062a089c8d109bd018e16f8005073e018c31a81c90bd20e8435283710cc6044c30241c980c600143de83c50d49038e2ea84250be1018e071806305be00141cf802b0bfa089c114807d08261e2c1604113805617f41148413115d038e03182df0226130c03182df056e00141cf80e309c21064177833303911386361861481c7089c01585fd01c5072611382290386043c38f83670ced038e11480e30391130e03182df000a138426183a1873e126c01585fd0f1e131c1d08226822717f401582270452047c089878b0d6913863de84c38cda17f401584658482188a031c2df056e00141db85d708ca1c8431680630c19119631c86290afe18bc0ed43b78d8618321d1c34d0f250ade00283b708c9018e12684e3073e0adc21285db0ae6018a0fcc3cf03f212ec16783a2856f07a40ae85770bee018a0e4c113023e093420384c3038a223427f84f104f621ec17480a7056d038e126875901c61d7a031c227045207a403e815902c2057426b850d0a5204b403181c88987100c0cb8672874306bc1d041fd898e089c11481af00fa1bdc0e481fd025911de3de862288cb15bc2de85c303b6173a230c0090b310b7e16f8209000a183436187eb0bad116e1db800485bf001416f83470412215a224c2090b710b7e1048635041211242dc860d0be61b0c2eb813f05bd112638486cf0c4502d60f981f502ea05cc05a4441906e0ea215ec73d0f320af419f87aa886b10f421a854685d313d42a482e885ff0cfc17f8316884b115c167402f880a100433d402d805e00b41f8404980920a2a209c0f703e90e86114822700fa0e8205ec15b01790aa620382a885cb126c17242e385ae0b8a208c2d110f9090e121855c8817002445443e3805e19aa1c4c45710910dd6227884a85bf0b7c2c642418fbe08a40f5837503d1076e24d84c7000a0e7c1208227035e076a120c799069a0d7424d878f098e089c1148389035e090435b42e58942128c24a82e4805300a444f4123822a048a1ebc00b0aa10f3e1b68542878b12d425b8863088a0d9c41943b7896a12dc431844506ce21e21d1c3670bc50e8607d82c0870f08f412183d0870703d402a857486eb03dc02d425d8e1e0972025c41903a2012c038436588321b8a1a2c23f04860fb21a1c2f90c610ca60e282408247048c27b419f833e0802192c01f04b5001625e822300090c3e229849085cb0d943b942dd86ae1b9c068801304b1) (ReplayFast.packedGroup 6 0x1b3c34d40fd806e045407e410187fe03f626787f90611023e01b808f0505030e0618109020208d2066c1e301f9016e066805a83c3138c0558242801300240f040b1801202c2078c00901e10636004818c86ef002443740fd801203f208dc00902350b0600482c0809700240254363801221c2153c009054d074600481d086770024366424580120912155c00905550c9e0048700855b002415641cd80120732150c0090541022e004808a8613002436042e780121b2a0d4c009035105b6004816c85b7002434842d98012107a038c00900e1073e00481ce8263189c09885d6859f001c2cc42c988320bcc4064019904e006215ac6d7003108461088018811f023c00c42b18d760062141c28300310a2e40c801884ef1cb400c42758ea60062139c44b003109be40e801884db1d8400c42698e1a0062120c81f003108ae40a8018844b1e1c00c417982f200620cfc3f500310626134801882f711cc00c412b88d6006208ac40f003103ce206801881cf0f9c0bd40ad87ce1372049c3fb003101e61fc801880af0fdc00c403788e2006201ac3e704dd00ce1f3847a80630f9c136402988120062013c443090d0026049857d001200a403c81eb03d2025400a803100ae1fac2bc858b0b2e009c13b85ac806315f405681e902a600d4018810f0fde08b2014c0ad0b0215f42c58597004e00a412085b0805315f40498037006600a42ce839506461cd41978570805300dc01a83fd0032039c2c0857d03d602540f4800901c202b4049839f0b16165c01387350dfa16441a18261080a03ec02d82050052104413f40e78afa07a40a980ad045a070c01a803102f900262be80090d8615a2056c5850afa024c0188009006607ac04a80a90ad2051405640cd81ee08a2056c73501aa15c2049c0930d8615f2049c009019a15a4049827301ce16b42c58597004e130c0f4827702a604ac2ac40938012003407385ad06aa16042c58597004e16240498205040e02b43dc875d0962127415d87fb0dba089419a40ad8012045400640938b02002400680e70b5a0d5406680f303ea0624049801701590626004800d01ce16b408ac3550f4102b626d85ac812716b41aa84db0b5a031c2cb8093015a045428140f38b0200242c4858b0b2e009c0f5842503d1039e0048569019a039c434888e81cf160413a8009001a16242b4858b0b2e009c145810f01ce15e41148205040e15f413382d881cf0a2c0878581001200342c480350062165c01381950afa039c0fa81f3045606b40e1817d030a054c0b483ff03da1694055809d06ee12fc3d786b481cf0a2c101818901ce0ac41b580dd0972067c07940e7889a063c25c80e704010a2e3d880cc84eb00242b480cd04e604f4018803310d20352139c13d006200cc44780d4825700d401886e480af03d4077805701ba0ac2066c461019a0cec0038585006a00c40f188ba819b03342ce803700660c9a066c0cd08c204ac3b180a30af904ae004800d068e0d5425b85ac819b00c401980cd05b6035a066c581001215f400680370062162c2cb80270066043c066863f059e0ea41d680ab01520dfc1708569064604f42ce858900020be43af838104920ad41458591049a09d413985a5082a20541bd80190af20f241f68423025503362be8009001a0d1c1a98355069216b416483090e920024055809d006e00c42cb80270b4a0b9c066829f07fe17142c842e780120574331855885b721a42be42cf806e00cc3b1837907510b260f5857c80eb11242c44019879e006434e80750c9a052c2d481e181fa08cc0f0841e84ef099c232420f83d602ac04e846480eb0f3c063807500321a7427885a9041e1a8c20a82cf04ee01ac11082c8859f006434e844308a20b9c423427783a2156c3d68488841f083c35483cf00321a7431084f1027e1b3c303827708b6076407a856b068e1e0416d407580ea1aaa04cc82b06a207ac0f480a501320fc40ac83630d7d083e16786070032083a167c2cf09e313cc2f542cf80321a7427882ce89e71b0c31044f1885e0f3c00c869d0c42113c39086a30cfa0574154412d889e1bc409643cf879e173203bc07704fd13960b387e2898702ac0f54465822607f2231c37d0a81116e057856a8033006432681e3079e17342d480fc879f1cd431041878086061a00cc0190c6d0b6605e81e884ef181c02a856a803318843f2868b0cd2169c36180070bd617340f5809d03d2054c02d8205017a181c2b580190d521ee41aa875d093a1e8416c84b080330154295866300320dcc423425389e6159a088c355096102de05b8111019502c60e586950161083e34e83cf096e12d41b3844d108d004e1ab80a101a2032c37386d90ee60ea422d827700f602dc00982b504a614cc27c84f509b20e3c107846288b70d5c3b54449800e01d2212c7e500b503c60c680f08837110c228800a84830824120432584ce0c921f8c4b1087212b424e83510ffd07f640481fd0eba15021cdc3210e820e6c00040fd847208c40a3841e818307dc0f980fd01810f8e0a9815d0e090af6179848e81f3126c3c784c7057a089a014c0f900510f1640484b106b215020c6c2a7031a08521dbc0a10fd10e8618c8317017e0f8a187c415061d0a7e12684070dda02740558377053d0e36130840507e10e2e16b856508d10e0e10281c5044d027e04f87e886fb)))) (q (q (ReplayFast.packedGroup 6 0x3342dd81e3046a043c22040e582d60cea034c38501720c7412f81f702de01a418c8495098a117c1bc4069870a01a405c8319063a07dc24a83eb098901a617c800304120e1439c888b03e201a42608401017e03343f385ca817f1f9c325406989260fa426240418df2010201ec5b70057033430740038ee20e14189802b114a07d40cd84cb017e125425184a108be07cc18b816f0366097c1f5809305c60ffc1d2826501ca01a41d0839709da148415c8281007a000c0bb4265870a066c251802b0626229426584a103ea02fc0f981b3092a0c5c1f582e3074a05bc22f825f01260ffc132881105020ae418a4265870a066c265849509420c5c1328537075d10260a5823684b7067412d43fd88a60ac21fdc2d904690fe620a88b887eb213c1fa43f784e204fc15382ee87eb12dc1b5889c87e71bbc36786710b5e10c421b81e906a2208c000438b833e122a1afc261078609341a1879d0ede0fb439b80ff036610841c54293883209c4149434f82f21c6a183c407049a0f4441483d90f52125c1e3801501360c2c274834f06be0a5a053c30b06220bec17e80a7060e055c1ce43f18ce216bc1ed835503f90f2e13381c883fb001c2e886710b5e0f2c356826709860f6c1a383610bde04fc0f5809507ce044c0fe43e7908a182a1edc2670eba12b43d084b1093a0aec0f4820f00010f2e3a486c30ed90f261028226878b050c038434b86b20d2c05d422b83960e02014c037045600a43dd83dc827304e40ea800c878310640f18676849f057c12783d485cf087417381cf029a08e21dfc231046604e40e741bb83b214f2041c1ab0346020c08181ba877b04e40a680708777106424443b984e20a421dac28b001906ee0dd8070857f106415f43b383a2123a1d8c42b0462053416c43af8ac2119a1b6c2db03060012095c14d02720db2013c12b004d02660a687428003000404c405b8002016a107c001041d078600081e080270004009432580020c921d5c001078907f600081fc873f000421a439d80021afa174c00105d102d600080b48247000409140bd800202f2194c001065102ee00080ba87330004457439780021fc2121c00104850e560008688872700043fe439180021fea1bdc0010f7d0dc600086dc86df000426c42998002140214bc0010a8d0a5600084ea841b000427b4069800201a2072c00109e9038e0008540819f000427340b180021682033c00107910016224861280030004002861680cb09fc0a6800c80bb0b4c190400180ba19d4000861680bb0a6414b829500ce019402e80cf041a062405882d301c61a4c0d483208163039405840e381ca038a046c2f5011a0bc216ac1a90f490b460c184ba857f09c4248428f85220a3c15f800a81cb0b5407282d1096e0d1c1d240e5909e12dc43182db01c90db603881cf02f6123a1b4c2a702960bba009c11d00250a7e000829e86cf088c32c42c180d60b020bec41902f90cde20a837a86670e7c19b42f7873e0bda197c39f073900361df800c865b0ef400642f587760032178c3b900190bbe1e0800c82930524006414d829a0032099c133001904de09b800c827304e400642ed8722003216fc36900190b6e1b3800c8297052c00642d7865e0032169c32d00190a9e199800c853b0ed4006428b85ea003213fc2f1001909c6177800c84a30ecc0064241876200320eac397001907361cc800c83970e4c00641a9872a00320cec2ed001906361b7800c83070db4006413f827e00320a1c143001905161b8800c825b0ebc0064109828a0032072c00b0a89023e0b4826c800300040068271000a04540478693051609ac112408f811e190c072862e811f0014000800d01c6045416982d10306078c0964001873e023c25e800103c617f43e8854e811f0424203808f0d0d0426084824905a60b4413d408f8d2600141cf808f016302c4347410985a60b4408481838d0e101c3fb4109800a02c4120868e81630b541688108800b001400682d505a202c4347810986aa0e92002c00507861a1c0c187350212170a0c1c0050796195c02e859305a60b4433a840503d207ac39a826704fe005443240b1800a0f0c34386d30e2d0016058868708020012058c2d705a600141f9840502de19d405887e701c502c634981830212170c00382df0162190a0c1c00d0306170c12886430d26170c00682d505a20eac087811d035217820c1c415009a060c0b5854482fb078c3c44109882a0ccc02682ef0fb20a4401a81090d26112432181e30de20f6c412410985de1ccc16d81ca81cb08242fe400585a60b5c1f6400180020a7407280050ba10396003829c8133118c21f400d8c3a003436185e6801b073404c864903aa0384006819d045d00360e682a7031a0394272800c813318740e68099000e17241fa84fa8133026434d405b83d207ac02d81f4813307340ec863307ce001c2e481090d0a19842cf80990bce0fc405981f702de05f41fac04300190fc60e6800d081601543f143e7839a059c00640f9841203e21e7c0a106c220b20e6c1cd0c390cee20b874a828f1e9c118814705cd073630181090d0a19842cf820e833b179c08482d90282088c00d861c81e3073419d819d01b603c209ac135039d0ea6227826c870300dc2664379822a024a084c1090c390a0e08a81e3088a04ac24441098d3e12d422b844f0c06) (q (ReplayFast.packedGroup 6 0x17b42eb80bb0fca176c2b982050baa099c0f480bd05cd03060a385d90bae176c2b9805b0ba902ee060842f028e176422485ef00ce17b400385b3088a115437d85e308060b6c0e580bb0bbd030603385ed028e176422485ef000e16cc25982db0306178c3f382d508da17a42f280350202083419c85de8157076415f40678bae17540a385d900ce12ac0f485730bb6083c13384b106ba0e841be851503d602ac0b2814f0a0e044400385b301820c4c01a8339028e176422480670bb6177c44d83430f3a12c4255875d01fe0d7424e831880cf176c2b9806707b6175205dc2a70175019e253834d06ba15cc2ea84c304ce07ac03380e2828f07bc2ea41358f4e04d40a341ef840e17b42ed8573041e081c2f681ef09aa065c103814b110e051c2f742078fce17a42ea80cd0b661d140e4c15d05cd044e0e488090226081c1c942b785b2053442a4185800e173a035c0ad0309008e03582b70592008c41a402180421fd204dc2fd01360c32167c627000e16e20d9c00b059d02761e181b28107020c04e42e385c60272185c3fd01390c0e1d8809c837706ec04e40f181e20272047c08f01390ac6158809c85ff0c3c04e42e98fc60272173c6f901390b0e19b809c84eb09d404e42b5871202720dcc783013906560ca81b88037006c04e416d82da027213dc78d013909ce388809c80a7014c04e4059832a01620c7c18f013909760ca845c80ab015404e4193832a064a0d2c1a50139068e0d1809c835706ac04e4255888e027210bc4590139082622b809c82cf059c04e41d983b20272058c0b10ddd081e21e8113074107d610781ef86ce02720d0c1a1013907761bf81d5072e13220e3c14b036f10ac04e416981d617641fb864082a30b6c0e580ba828b095412e40a7880e093405383ab0f5104ae0ed85ba82470b9c1df411f84e203cc09540f9896e213c16d80f881f709840b840f9830621e207bc0f304e5037e229809c816709c413d408b842e037a044c2df0061020e0ee8457010608c2040c27106d101fe0b4809c80ef123c16182f7011201b405640318062060c04040318ed205142f140298c2215ec307824f070600a41148413000e089c0e3880907320a541a8839f0b2a0a5a014c57b0c22183c01880290c2a20241c182030412081c3128269080a098405984ad09560bfc21e8371011601fc03b40b384c2124c24a86d1071900a630788090af61844018824f062612941c180b30f3212c40db8625085e10e421e849f0c3e0a640458123005216dc01a833881671d741ae83470c1e0e0c404857b0c2200c412782990116048c2db80b306e2047c1fb85d4816703ec07b8738811708a41168207065100c630786110af6186c1c1803101160d2c0458347016502ee13882f081670b4c138831703520bc2045c383094a18442bd8799096206dc312842f087210f424f86e1017609c416981a909a2003404584908063183c1c186110af600c440081ee806315ec307861101f20544312861b006206a400385b705ae0c8c26880b3040607d20a8c20909361cf43c786db0f3208a437b843d067e0ca207cc61502a203e430f41518872101c2558493049a0f4207cc6110c1e03e431282b50406183c308857b049e054215ac3cd05721d9415a427b826e0032127c801070607be05d835903dd090e1a384ae836f12b431141a7834e02720d9c2610f8e0d0a04bc09706ba090a0d8c0070b6d065e0ee809c8253111444b402d836e133a012c3c3032e0f0c20383d504c2101c39b876f04c2101c1e183ed0366055c09482610786101c01683ed07a209ec012843b06f606c4174420d878600b4224835e832f101c1274129849a065a08cc119025208320d8c31b01fe18c20cbc3c3080e00b41ea83d102be055c0cb843308760ebc1dc81b10532077c18181b586920c2a0d8c129023200b41068227036a06c21dcc3c3080e0f441ea819704590ebe21c842f0cda1c4c3c843ab887610cc203824d0f22029a0e4c1c907550e9609983c484b709c412d43858dd60eea04ec385013a18221cec2db096d0e1625a85f10d86174c428865a860b001c0314225828a12da0fbc889015e0aaa0a8c037022a134c11281a904d502761c285f10be602740a8860b073a07a40a781f303ee080c1344151813a17c41c2849b03d21e640a880e3860a126204ec5f10bee15dc04e835d07b502761c285f1013a17dc055857709be0e84071839d8be217dc2bb83da81c70c141a6849901c6107425541f78152174c05185b5013a02ac2f980950bee15dc182835d06aa0d3409f8067093212741d0839d03d2141c0a780c10ab207dc1c68043016617ec15380d68743127424f80e2872f073c3e4438583d617c2140c10d05010de61de823685830bcc160433b886210dc00043398832012a197c1cb05b60cb218ec7090c450c6614c88048097013415383b880470b24011804a862f112431240918516024218ac415030d0b8e02187d48573105430f428186820cba09bc149026e01c213fc35507b5099613f800c838b071c0e280ce83e30cb417a82710671066e14582d882ef09c417740df81be0802034c271090d000e0cd817700d2000c10487dd0c9e22442f6813d04061e5a0cdc7dd00d20e1421485ce82ef01a445540bf868e10bc0e940698006082403480418c1e010405f4069870a000c101820900d2) (ReplayFast.packedGroup 6 0x1eda0a2c12d00e6184a0a1c11b00e105060578588816320ac36781e910460564058413f83a2203a07dc0f5024103b622f80fb006d038607a807080b3038402c406781da019a099c13300cd04f60a1806682770634033413785be019a029c05300cd03a6074806680ab015403340af815e019a09ac14100cd04be09e8066825b0dcc03340dd81ba019a06dc0db00cd00ce25e803280431334010412389a20082090c4cf0041047e2698020823707340104119843e0082088c2210041043e10e802081ff086c01040fd8432008207ac475004103c62368020806f00dc010402383ca008a059c2a7016503be17d81b481cf04541a740cb83b20bfa064c0050c9d02f60cc8020816b072c0104063800e017c07c4061833a0b1a02fc061001202d405e815d00be1e44143866480bf1de4133818b00be018a05ec2e7001102d60f4806080bf1f9405a400980be018400385cf0d86002403340b583d202f405a83c880c71f9c0e4863480c3001c03080670d7a0dfc064806300421b1410184d081930184033835702420eb4170805f0c460f3411681c30e320ae42484061800e00242db405f86aa1e4422484ad100204443d0849d0576032414c852f0196039c02f80610e8e084a073c3550f2209fa065c355095a12743c8880102221e8415d8297019215ec30687e5040a0e441ca8335052903261aa84ad100204443d0849d047a0aec1148227053203243bc827f0c1903263a381f3035a0462062c0e7034902d641d81c4813b076408a82e2813306a40104095826a008200cc49b0516053404c81dd04060cb4263834708be074c2178018811b03d4033408985a60bb4006407386d6019a024c08900cd00ee002867e805b061432740198516079c2464005873a00b400c8021109e001422a801900420db425d402d805a0124141807308aa1c8c0058247080e154419c803a80e7012414181e3005a0ffc018849104220674419840707ad01260f1802d07fe101420082790062124433d819d00920f5a016c84f0059012622282a507f100c60f182be805b00b4168862b03c600b402480f903c60afc1eb84a509761f9c1a380311066013e05087548093205c0a7402d88aa002c012802d007704540f18239023e0ef40a6804f069d00b622a8723041210bc1e9815d0c5500960a588548033048c00c82d1003212cc00c80fd109e00ec01286130366002c122824700e607341208019005a01241eb81a910b20be41bf8630805b11d4016848c80e701cc1c0884f007600640058247048a184c0d98025099a0c8423a8095016604dc1eb800d080a027424183dd106501ce00c84b28077006416d84b28033009442784550032031430981cb0075006600c807308aa10bc012884f011a02d420183d6816b072c0038403019203e2046c84f02a2002c0d98247067101ce22a844f004a213c41981cb05b600ee178808d00e5006622a884f0702072c005824700310096427803b0352072c0968749016a11541048731001621640d98247054e0f5c0128018816b00ec09684b2807700ec145829d00e70c240394025804a20ca039c4d308fe12ca01dc4d1109e0c2403680ef018a0cb40878149074a019c07c83810c7a01cc10180a1059e032c06880b90c8e0b4c320803b016903be184884f094a001c07c8149065a0cbc0c180310d8618aa062c2db0306184a012c24d0049025616d818310b101d62b785bd041e173a028c60f0c7a160c1074009801202540108075001201440778575027e14c411d820f044603ac062409580a2002404a80ef844a16fa04ac00900a215d409f8531047607ac10783db012a0d1c13d80ef01b6046a062c0f10035014602880090a6208ec2ba82e704fe16fa028c0090aea14c411d82ad0556083c2df84b50d9e1c8a004c0ff0012031402880ff03ee1cc425a41098c1e03ac327408981c20222028c0af01fe042406280d900a208ca06cc63d0b06183c06ac20f0c9d031606280ff015e1124010812f09a1031607f80af0189014602882d8818b010c06c80d5063e0312097c30900a307ec028410980aa02bc07f80ed03fe2284080c16d02ce068207fc377020203fc09f813d0212042c32586350b46199412786a482171b3c0144109825e074418a40ff81fe21cc25b40298c1a00a43114079822a01e207fc377027603fc010830908f1040602a816705d103fe1bb819101fe10b421782af027e04f406384450836018c0eb864e81ff11bc1bb401d85120a440a2801c81af0eac18340bb84560082025c331009a1064137818901760e6c1474027827e019a010c1010c4a04243568147004204fc0a580670ca20fcc07f4021828e07bc0268419054e012c1388293001a0bbc16283410cee210c0e881d5021600d406b8027004107be31281090d5a051c33885af0d0207bc0fa865083df18940fe81ef0d4d03fe07f86a683df18940f5809507e61b3c03383e7068e19120b2c3310175053e3618066828f051c08486ac828f189433885af04fd042631286c307ea019a080c3650ba103fe1f8862481c7042403340c1856e0efa05dc0f3009a0c9a033c0bb0bda019c2ed8573022a051c2ec85d5089209fc10785ef03b209a401b848f05160c2205dc0670baa02ec2f481e902a61bec13640bb8176175403383cd0d9e0c142f7820901f902ee0a385d880cf03040a385d900ce))) (q (q (ReplayFast.packedGroup 6 0x1ec04886cf0c1a16dc08e86110af614440ab815f01420d5c3ab83b701361b6406880b703be00fa048c6cf00e712dc25a80730251022607e80fb046a048c08280ea80f70254034403f89de154c01f838f00f60e9a03ec439107901c60de806a80d3016c03480f300be0002025c04b0c8101a61738068802b093407787c306a60052034c06900120002034c0670001012e025864680cf183c327863d0b0609fa010c03701120a040104061806e03da023c4b5096e01cc32d4001800a0004034863900ce011c2e780710d32026403040718172082c030c11f00c21e5a034c0670002016c0f180ff02020de420480f5023e10e4288815d0b6e18341bf80990852186a033c0fd0001018607a83bc808f052c3cb402f81ea022a00bc6cf00b5000600280010216016a000c06100b6005c02d806100020b5c04c80d702920ed2000c001002f001c07c85bd0ade01f42db80b503d100060008699005e07641538271002e0afa017c67f080e03b410682b101760ad2000c02f06c21914000840100d21382000c1d90c8a00042588615085e0afa017c027008e10042038121005e095410b811101760f5a023c047004e00042ba80fb015e015403880db00cd011e0ec802700a6011c04840018ef2099c415875d012e10bc21b80ab024203841af86530001038632e8001800207a204bc267070e07a425884ab06fa0d741d04061800a016c08c80610b76193c21c83cf00b6046403085bb0c4e025c320810f0c8e106413881af024e07c4099813d01c204fa093c137027600b430980f1090d043e04c82d301ae04f413240978b060324126840708720e8c154885f0f860f440af809680df09c401b806f027d03ce367860e81af0264079810f0245018606481190c7a160c02d84a5024e0d8406b8641054e013420c827100de0a4c09f81d100c203c412e82be824f049c0b4860e824f016c21c82a902ba183a08cc0c90c1e1b0c08c4121806e0ac208cc05b0c1e1cac31e858302d2093427183a303d20cec12683a3002a0d743e240b582b205844158324802f005c15a80b505e101a601b878100d102ce07880f280df01bc0594111854e05da07cc0f90b9d0056126840710be0f641e887a9002a0f1c0f0836f0a26058a087c1c1022201c207dc11901f5039e0a780e6820710bc0184101832e0c0a02dc61f0d86016a059c11b016503fe0f1811501fd016e30f81210d4a016c33285a3041d016e080805f00b50406087864a80b7049c00385cb00b6009c0968101020504b605785628207040c0464101826e04ec419818f0ac6080402a80db0201016e101861f0cca168c02d8634824f192c07181b70c950486087864b00be0012087c0cd0b961cd430f410d81fa048a061c1e30185040e02a856281ff00dc247828b01cd03ae09a8070801b052c00640e78126022205fc099024502c602b80f304d5022601b8120810f01542df408580a60b62017c0bf002d00b600b842f068e074c00b8005089203043274017800a005c01680f5010a0d04059802f0d720612017c02d01ea005c0428341016604dc0028271021200bc0448347010e1a6431185cf05f22172043c34701d6186c09385b6810b00b4240842708fa005c13882cb000a1da433b862b054e06cc075402d81e6005c1388085091e00b40f381cf0126046c08f402d810e005c2178347006a0ce400284b10059021620c8016805f0ef407f8084802f005c00286b906ea039c3114017859600bc00b84271066039c30f4017805e19ec0028347085e040c33285a3085e0d1c07986970ec61d7c00b824b010e0d0c130837f0602047c101863503e605cc26f83a1095100be058802f006e021a058c005068e10bc081810d0ca6163c0588255041e1852058c005021a0b2c05880f30cf20d1c217810307ae04dc0a38614816304342c78653000a0d1c21781030596109c01b83d70c2a144419e813702c202c2086c005068e10bc081824d085e090a081c67f0d4a101c12687c281e70264010408584a202141de40e78d8604da069c3bd036d00ce0e0803300d6011c04940c381c608e2049c10f01fe01c2045c41904e21b7a043c11500420484120810d0765021607a811e80db002c011c03701fa048200ec2af00de064c045400b896a002c03681e3047208c408180f30046123c14280e70039008e0bd819f0a7e01c200ec2f3090a1c1c038400b801601b43f38179003a008c038401d83c61c1a005c00b096e0d0425a806d0fce03cc0028093090211fc00e817d0666030c13b400b80da0214427800b05d61154053408580da0ab412382450542021407b817b0592078c0b2807101860cac086810504690216002885900061ac2041c42f096901b6042806d0d8604b2036c06d010a0844096800506ae1e442bd861f03c6034c06b8153010608e2036c6150422021433d81e3022a001415182390462040c043806d03820bdc36f408784460d8c03885c1010e0f8c3a2412d80e612da042c2830109029e08a874e810b0844053808507ae115409640858422029c108808504f220cc096c6c3025902160028151001614c408a81e3053e054c0ae820904e606ac04282f682a3001422a875b025b04b425d40a78af6184431586150c3e04a415984bb068e0b3409680d3014e054c0cb81aa829f03cc15e414d89220cb4099816c80d303cc034414786c2) (ReplayFast.packedGroup 6 0x34008825b01290046003800100fe010c00f80c503010036001805f00cd0026004827d10f6056c0084009818e001e00180150d86000c00c80630012001c00a8075001a0764009400d801a00f4138801d002e121c09b813b01e221e200ec03d002e09c415f814d023605b200cc0030b761cd4307400d800604ac39a80148017002c3f9400381820214006801d0002000c00d81e3003201dc07a836280330004001801b03c608dc03b80f10065003600c801d004600843bc800d0efa200441181eb0b7a02940894023803a01ea010c6230b6e1b541bf810c803b021400e88ab0fba18e4361812f0036028a00ec8ab02fe1de400c820f018500660018197002701fc00d801280070214001801d0c460064006c77d0b9d000e0008021006a000c1538019010209c400b87b3001a0d043e7402180060a9c04082710041007600e8001004600d40018031005a0092010c139005a0082012c00304e200ac00c802f0062022c1de805500b20cb416081428047000c169809900ca024c05f4021839e0afa00ec0210007000c31186c30031000e0018017009a1f7400081e301f601aa001c003003a173c34c86230032027c31c401d8032000c00e85b70b8e02a401c401d86b61df405087630c35000e00c83130d8618442bd85b70006183200cc019003a0a9c0408271026e0f0200ec019003a173c0718271006200b4046832d05da0dfc01f401d80320074028802a803b0064015803100fa015400e862a803300640978001002e01343cb81e300e10066011801902a600942e787450c45009603483550f2200942ba4019803207e42e740258ef2083a00ec0b9000203741578017003a0aac0e78045030202b40ca82148047008c0438001002e065c03f82e9015a060402285be804701fc00cc01700a5002e172879c80030004002800a802700f4041400b80261b0c00540138026008c0148018802711dc005c001022a002c00980370161006601b80ae802b06c430740138026005401484490c7a160c06a40138002009400080130096038c39e842f0f2e066c05340138002038c30686230b6e1e5c10182d90ee2006430d400b8002002c02b806f00ba018416781150e6a004c2e3405d8132062402e4061815615d202bc00b0111014639a85bd0ade083a005c00100ae0184224864f021202d401380510015018608a860f0052001c0ed807f007a0134138833903b20e2c0c0405780020302010c8390061004e01b801300ae05bc12f81f30fe6080c05e4013806e01e2000c01300da000425b8061004101b6036805f0c1e160c31e864f041e045403f805380e6014c124842f06aa1e7c083406d8046004e036808f00be004c034858880db01b4047c09b0012193c31e85830c1e126c107808f020d026e04d809d1072023204ec09d0fba18e431186c3025e0454051c79704060b640f9816f0d9102763ee85cf0c46028c05b81ec8137026c0f18115013a0aaa04dc09b085e02ec39e80c38e6a173a05dc1d70c45026e04d80b980d20aaa041c083037e06aa05bc153013502d609580070c9e1b4c39e842f0135023e217808e80030844000407f80fe0002047c08f000102be185800081570394000409d830e0002009c3a90001000e0018012813709b400040978836000204ac0cb000102461618000811b0dd4000408b851a0002042c7e70001020e0d3800080fb110c000407387c20002034c16b0001016e12b800080ab1144000405387be0002027c3e5000100f606f8000803710540004017882e000200ac2750001000e1e68001800600040348305007a183c00a80170dd6006c01387350255002e0a0800a807b0054061402b877e034c0e0808a802b005401e802b06c20004027810303a5013e1b0805b0d8616dc0278614805700ac01e804b8e6a03e201ec015002e071a015c0050c450056000830501921ef4000400b811a01542c4400380061f74000400380020c14001800b0056188c02d824d096e0d1c18885b7014201ca005c02b0c1e188c000801700b6082425b800b068e0f0c200857b0b6e18541c281bb08be0b840b883ef0fda0eb41318125022e14dc06781750c19000e000805b060a000c00a875b02610056001801700020c143758015009600f40984015802e000431386390c5a002c0dc804d083201c2001c01700020c14375805b0ef2000c3ad829f02a60054217807d010606ac39a801700a6173c25b80e907f5005602d8407002e0e1c00a408380b61de414f81530eb6005c03e812f045e02140d5407d80b61de414f81530eb6005c32784bb0346063c0a2400380061cd4025c01705ce173a001c00100060c1400b807d009601b404e869902ca19fa03ec0010006005c18286eb019a016c20083c300020c1400b864f0c82191c104804d08320cc41c2845f02e20fbc12f816f118e0602034c001060a0304064403d8142047416e40178002016c01e8017000a0c7201fc699085218e201ec00100b61c2402d801700020c14307862300da00f40418510807b016c00b803f007a16dc0af811d06ae028412c403d802e00040638305007900fe02d803f08721cf4000403f802e01cc3114001800201a40cb80fd0461000604880170002016c01f807d0c45024603d8068811300dc0f180e6807f01a403680690002016c01f86cf0c4601f403dc1e3011100fe041805b0002)) (q (ReplayFast.packedGroup 2 0x135c27680070d320984004800b04920cf404b804e800f001c01382d7013202cc02482f4802b00043bc8449041e08fc11e829b0ca618a420283450706002412984688023001c153804d00220c9a009c00301b20032008c00700860a9c02d8292801b000c006800500be183c3618046801b00f400d81d90122) (ReplayFast.packedGroup 1 0x60004002805f00810006001800d0052004c02f8001003611240088779002a00ec33685bf080a1b0c007806903d205541e582670aaa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474450 : (runProg 6 (evenMask 217) (s2474450,get4 s2474450 0) p2474450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h30 h42 h44 h56 h58 h59 h60 h64 h84 h89 h92 h93 h94 h106 h120 h122 h128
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474450 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u60 Z2649 60),Z4009⟩,⟨(R u7 Z344 7),(R (R Z1844 u44 44) u164 164),(R u120 Z2889 120),Z4113⟩,⟨(R u71 Z736 71),(R u57 Z2080 57),Z3413,(R u71 Z736 71)⟩,⟨(R u84 Z1019 84),Z2383,(R Z3906 u91 91),(R u84 Z1019 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1595 93),(R u37 Z2712 37),(R Z4029 u90 90)⟩,⟨(R u42 Z453 42),(R u101 Z1890 101),(R u57 Z3116 57),Z4152⟩,⟨Z774,(R (R Z2217 u105 105) u123 123),Z3505,Z774⟩,⟨(R Z1123 u94 94),Z2439,Z3926,(R Z1123 u94 94)⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1677 1) 37),(R Z2777 u56 56),Z4067⟩,⟨Z515,(R u101 Z1933 101),Z3226,Z515⟩,⟨Z798,(R u101 Z2304 101),Z3665,Z798⟩,⟨(R u71 Z1175 71),(R Z2487 u128 128),Z3948,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z312 7),Z1773,Z2817,Z4089⟩,⟨Z652,Z2011,Z3322,Z652⟩,⟨Z884,(R u42 Z2348 42),Z3821,Z884⟩,⟨(R u84 Z1225 84),(R (R Z2591 u113 113) u122 122),Z3969,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1560,(R u120 Z2674 120),Z4015⟩,⟨(R u71 Z367 71),Z1865,(R (R u120 Z2907 120) u128 128),Z4121⟩,⟨(R u71 Z748 71),(R u42 Z2135 42),Z3427,(R u71 Z748 71)⟩,⟨(R (R Z1044 u5 5) u29 29),Z2401,Z3912,(R (R Z1044 u5 5) u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2736 101),(R Z4036 u91 91)⟩,⟨(R u42 Z459 42),(R u101 Z1896 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4160⟩,⟨Z778,(R Z2221 u123 123),Z3545,Z778⟩,⟨(R Z1127 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3930,(R Z1127 u94 94)⟩⟩,⟨⟨Z185,Z1712,Z2784,Z4072⟩,⟨Z547,(R u101 Z1938 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z547⟩,⟨Z802,(R u42 Z2330 42),Z3689,Z802⟩,⟨(R (R Z1205 u20 20) u56 56),(R u57 Z2499 57),Z3953,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1799,(R Z2830 u56 56),Z4093⟩,⟨Z693,(R Z2035 u56 56),Z3327,Z693⟩,⟨(R u84 Z903 84),Z2359,Z3854,(R u84 Z903 84)⟩,⟨(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),Z2606,Z3974,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1572,(R u84 Z2683 84),(R Z4020 u90 90)⟩,⟨Z386,Z1869,(R (R u120 Z2911 120) u128 128),Z4129⟩,⟨Z759,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3472,Z759⟩,⟨(R u93 Z1064 93),Z2409,Z3916,(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2758,(R Z4040 u91 91)⟩,⟨(R (R (R Z490 u73 73) u90 90) u106 106),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R Z490 u73 73) u90 90) u106 106)⟩,⟨Z787,Z2258,Z3613,Z787⟩,⟨(R u7 Z1146 7),Z2463,Z3938,(R u7 Z1146 7)⟩⟩,⟨⟨Z284,(R u42 Z1729 42),(R u120 Z2791 120),Z4078⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z821 1),Z2339,Z3750,(R u1 Z821 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z2562 u58 58) u178 178),Z3959,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1818,(R u120 Z2837 120),Z4101⟩,⟨(R Z702 u94 94),Z2055,Z3353,(R Z702 u94 94)⟩,⟨Z928,Z2371,Z3896,Z928⟩,⟨Z1358,(R (R Z2618 u59 59) u179 179),(R Z3999 u90 90),Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u93 Z1583 93),(R u120 (R u84 Z2692 84) 120),(R Z4024 u90 90)⟩,⟨Z446,(R u37 Z1880 37),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4145⟩,⟨Z768,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3495,Z768⟩,⟨(R (R Z1097 u30 30) u150 150),Z2418,Z3920,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨Z141,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2771,(R Z4048 u91 91)⟩,⟨Z503,(R u37 Z1910 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z503⟩,⟨Z794,(R (R Z2273 u106 106) u124 124),Z3647,Z794⟩,⟨(R u71 Z1167 71),(R Z2482 u128 128),(R Z3943 u91 91),(R u71 Z1167 71)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1759 u106 106),(R u120 Z2795 120),Z4082⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1988 71) 101),Z3318,(R Z598 u92 92)⟩,⟨Z873,Z2343,Z3756,Z873⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z2567 u58 58) u178 178),Z3965,(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z1837,Z2847,Z4106⟩,⟨(R u7 Z713 7),(R u57 (R u42 Z2067 42) 57),Z3385,(R u7 Z713 7)⟩,⟨(R u84 Z950 84),(R Z2378 u106 106),Z3902,(R u84 Z950 84)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2642 u113 113) u123 123),Z4004,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1553,Z2650,Z4010⟩,⟨(R u71 Z362 71),Z1845,(R u120 Z2891 120),Z4116⟩,⟨(R u71 Z739 71),(R u57 Z2083 57),Z3417,(R u71 Z739 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2385,Z3909,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1606,(R u37 Z2714 37),(R Z4032 u90 90)⟩,⟨(R u42 Z456 42),(R u101 Z1891 101),(R u57 Z3117 57),Z4153⟩,⟨Z775,(R Z2218 u105 105),Z3506,Z775⟩,⟨(R Z1124 u94 94),Z2450,Z3927,(R Z1124 u94 94)⟩⟩,⟨⟨(R u84 Z181 84),(R u37 (R u1 Z1678 1) 37),(R u120 Z2780 120),Z4068⟩,⟨(R (R Z540 u73 73) u91 91),(R u101 Z1934 101),Z3231,(R (R Z540 u73 73) u91 91)⟩,⟨Z799,(R u101 Z2311 101),Z3666,Z799⟩,⟨Z1182,(R u57 Z2490 57),Z3949,Z1182⟩⟩,⟨⟨(R u7 Z314 7),Z1787,Z2821,Z4090⟩,⟨Z665,Z2026,Z3323,Z665⟩,⟨(R Z885 u20 20),Z2349,Z3823,(R Z885 u20 20)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z2592 u113 113) u122 122),Z3970,(R u120 (R u84 Z1226 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1562,(R u84 Z2677 84),Z4016⟩,⟨(R u71 Z368 71),Z1866,(R u120 Z2908 120),Z4122⟩,⟨(R u71 Z749 71),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3430,(R u71 Z749 71)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2404,Z3913,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2742 101),(R Z4037 u91 91)⟩,⟨(R u42 Z460 42),(R u101 Z1898 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4161⟩,⟨Z779,(R (R Z2222 u105 105) u123 123),Z3548,Z779⟩,⟨(R Z1128 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3935,(R Z1128 u94 94)⟩⟩,⟨⟨(R u84 Z186 84),(R u42 Z1723 42),Z2786,Z4073⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1939 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z803,Z2332,Z3696,Z803⟩,⟨(R u84 Z1209 84),(R u57 Z2503 57),Z3954,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1813,(R u120 Z2833 120),Z4094⟩,⟨Z696,(R u120 Z2049 120),Z3328,Z696⟩,⟨(R u84 Z906 84),Z2365,Z3866,(R u84 Z906 84)⟩,⟨(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),Z2613,Z3975,(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1579 u29 29),(R u120 Z2685 120),(R Z4021 u90 90)⟩,⟨(R u1 Z389 1),Z1870,(R u57 Z2923 57),Z4130⟩,⟨Z761,Z2170,Z3488,Z761⟩,⟨(R (R Z1072 u69 69) u81 81),Z2411,Z3917,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2760,(R Z4043 u91 91)⟩,⟨Z493,Z1905,(R (R (R Z3205 u122 122) u125 125) u128 128),Z493⟩,⟨Z788,Z2267,Z3632,Z788⟩,⟨(R u7 Z1148 7),Z2465,Z3939,(R u7 Z1148 7)⟩⟩,⟨⟨Z287,Z1735,(R u120 Z2792 120),Z4079⟩,⟨Z579,(R u37 (R u7 Z1971 7) 37),(R (R Z3262 u123 123) u128 128),Z579⟩,⟨Z864,(R u42 Z2340 42),Z3752,Z864⟩,⟨(R u120 Z1217 120),(R (R Z2563 u58 58) u178 178),Z3961,(R u120 Z1217 120)⟩⟩,⟨⟨Z334,Z1819,(R u120 Z2839 120),Z4102⟩,⟨(R Z703 u94 94),(R u120 Z2056 120),Z3359,(R Z703 u94 94)⟩,⟨Z932,Z2375,Z3897,Z932⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R Z2620 u59 59) u179 179),(R Z4000 u91 91),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1588,(R u37 Z2703 37),(R Z4026 u90 90)⟩,⟨(R u42 Z447 42),(R u37 Z1883 37),(R u57 Z3106 57),Z4147⟩,⟨Z770,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3496,Z770⟩,⟨(R (R Z1102 u30 30) u150 150),Z2420,Z3923,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨Z156,Z1659,Z2772,(R Z4049 u91 91)⟩,⟨Z505,(R u37 Z1911 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z505⟩,⟨Z795,(R (R Z2275 u106 106) u124 124),Z3651,Z795⟩,⟨(R u71 Z1169 71),(R Z2484 u128 128),Z3945,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1760 u106 106),Z2799,Z4083⟩,⟨(R u93 Z628 93),(R u101 (R u71 Z1997 71) 101),Z3319,(R u93 Z628 93)⟩,⟨Z881,Z2345,Z3757,Z881⟩,⟨Z1222,Z2586,Z3966,Z1222⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1839 u44 44) u164 164),Z2858,Z4108⟩,⟨(R u7 Z714 7),(R u57 (R u42 Z2070 42) 57),Z3386,(R u7 Z714 7)⟩,⟨(R (R Z969 u81 81) u91 91),(R Z2380 u106 106),(R Z3903 u90 90),(R (R Z969 u81 81) u91 91)⟩,⟨(R u93 (R u89 Z1485 89) 93),(R Z2643 u113 113),Z4005,(R u93 (R u89 Z1485 89) 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1558,(R u60 Z2655 60),Z4011⟩,⟨(R u71 Z364 71),Z1851,(R u120 Z2901 120),Z4118⟩,⟨(R u71 Z740 71),(R u42 Z2124 42),Z3424,(R u71 Z740 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2388,Z3910,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨Z87,Z1614,(R Z2722 u181 181),(R Z4033 u90 90)⟩,⟨Z457,(R u101 Z1892 101),Z3158,Z4156⟩,⟨Z776,(R (R Z2219 u105 105) u123 123),Z3521,Z776⟩,⟨Z1125,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3928,Z1125⟩⟩,⟨⟨(R u84 Z183 84),(R u101 (R u65 Z1692 65) 101),(R u120 Z2781 120),Z4069⟩,⟨(R (R Z545 u73 73) u91 91),(R u101 Z1936 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z545 u73 73) u91 91)⟩,⟨Z800,(R (R Z2325 u105 105) u125 125),Z3668,Z800⟩,⟨Z1184,(R u57 Z2493 57),Z3950,Z1184⟩⟩,⟨⟨(R u7 Z315 7),Z1788,Z2824,Z4091⟩,⟨Z680,Z2029,Z3324,Z680⟩,⟨(R Z887 u20 20),Z2353,Z3824,(R Z887 u20 20)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z2593 u122 122),Z3972,(R u120 (R u84 Z1227 84) 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1563,(R u120 Z2679 120),(R (R Z4017 u90 90) u91 91)⟩,⟨(R u71 Z369 71),Z1867,(R (R u120 Z2909 120) u128 128),Z4123⟩,⟨(R u71 Z751 71),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3469,(R u71 Z751 71)⟩,⟨(R u93 Z1051 93),Z2406,Z3914,(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2748 u113 113) u125 125),(R Z4038 u91 91)⟩,⟨Z461,(R u101 Z1899 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4167⟩,⟨Z780,Z2254,Z3551,Z780⟩,⟨(R u7 Z1135 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3936,(R u7 Z1135 7)⟩⟩,⟨⟨(R u84 Z187 84),(R u42 Z1726 42),Z2788,Z4074⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 Z1940 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z804,(R u42 Z2335 42),Z3742,Z804⟩,⟨Z1210,Z2541,Z3955,Z1210⟩⟩,⟨⟨(R u71 Z321 71),Z1814,(R u120 Z2834 120),Z4099⟩,⟨(R Z699 u94 94),(R u120 Z2051 120),Z3351,(R Z699 u94 94)⟩,⟨Z909,Z2369,Z3868,Z909⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),Z3978,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u93 Z1581 93),(R u120 (R u84 Z2686 84) 120),(R Z4022 u90 90)⟩,⟨Z440,(R u37 Z1873 37),(R u57 Z2924 57),Z4131⟩,⟨Z764,Z2188,Z3491,Z764⟩,⟨Z1076,Z2414,Z3918,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1656 u94 94) u128 128),Z2762,(R Z4044 u91 91)⟩,⟨Z496,(R u37 Z1906 37),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z496⟩,⟨Z790,(R (R Z2270 u106 106) u124 124),Z3644,Z790⟩,⟨(R u7 Z1149 7),Z2472,Z3941,(R u7 Z1149 7)⟩⟩,⟨⟨Z290,Z1751,(R u120 Z2793 120),Z4080⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125),(R Z593 u92 92)⟩,⟨Z869,(R u42 Z2341 42),Z3753,Z869⟩,⟨(R u84 Z1219 84),(R (R Z2565 u58 58) u178 178),(R Z3962 u90 90),(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z336 7),Z1830,(R u120 Z2841 120),Z4103⟩,⟨(R Z704 u94 94),(R u120 Z2057 120),Z3382,(R Z704 u94 94)⟩,⟨Z935,(R Z2376 u106 106),Z3898,Z935⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2639,Z4002,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1589,(R u37 Z2706 37),(R Z4027 u90 90)⟩,⟨(R u42 Z450 42),(R u37 (R Z1888 u5 5) 37),(R u57 Z3110 57),Z4148⟩,⟨Z771,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3500,Z771⟩,⟨Z1105,Z2430,Z3924,Z1105⟩⟩,⟨⟨(R Z162 u20 20),(R u37 (R u1 Z1666 1) 37),Z2773,Z4065⟩,⟨Z509,(R u37 Z1913 37),Z3211,Z509⟩,⟨Z796,Z2276,Z3661,Z796⟩,⟨(R u71 Z1172 71),(R Z2485 u128 128),Z3946,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1763 u106 106),Z2804,Z4087⟩,⟨(R u93 Z635 93),(R u101 (R u71 Z1999 71) 101),Z3320,(R u93 Z635 93)⟩,⟨Z882,(R u42 Z2346 42),Z3816,Z882⟩,⟨(R u120 Z1223 120),(R (R Z2588 u113 113) u122 122),Z3967,(R u120 Z1223 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1842 u44 44) u164 164),(R u120 Z2886 120),Z4109⟩,⟨(R u7 Z722 7),(R u57 (R u42 Z2074 42) 57),Z3388,(R u7 Z722 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2381 u106 106),(R Z3904 u90 90),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u93 Z1487 93),(R (R Z2646 u113 113) u123 123),Z4006,(R u93 Z1487 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1559,(R u60 Z2661 60),Z4012⟩,⟨(R u71 Z365 71),Z1858,(R (R u120 Z2906 120) u128 128),Z4120⟩,⟨(R u71 Z745 71),(R u42 Z2126 42),Z3425,(R u71 Z745 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2392,Z3911,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨Z88,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),(R Z4035 u91 91)⟩,⟨(R u42 Z458 42),(R u101 Z1895 101),Z3166,Z4157⟩,⟨Z777,(R (R Z2220 u105 105) u123 123),Z3525,Z777⟩,⟨(R Z1126 u94 94),(R (R Z2457 u44 44) u176 176),Z3929,(R Z1126 u94 94)⟩⟩,⟨⟨(R u84 Z184 84),(R u101 (R u65 Z1698 65) 101),(R u120 Z2783 120),Z4071⟩,⟨Z546,(R u101 Z1937 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z546⟩,⟨Z801,Z2329,Z3670,Z801⟩,⟨Z1196,(R u57 Z2497 57),Z3952,Z1196⟩⟩,⟨⟨(R u7 Z316 7),Z1791,(R Z2829 u56 56),Z4092⟩,⟨Z682,(R Z2034 u56 56),Z3325,Z682⟩,⟨(R u84 Z902 84),Z2358,Z3825,(R u84 Z902 84)⟩,⟨(R u120 Z1228 120),Z2594,Z3973,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨Z35,Z1571,(R u120 (R u84 Z2680 84) 120),(R Z4019 u90 90)⟩,⟨(R u71 Z370 71),Z1868,(R (R u120 Z2910 120) u128 128),Z4128⟩,⟨Z758,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3470,Z758⟩,⟨(R u93 Z1058 93),Z2408,Z3915,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1653 u92 92) u94 94),Z2753,(R Z4039 u91 91)⟩,⟨Z477,(R u101 Z1901 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z477⟩,⟨Z785,Z2256,Z3608,Z785⟩,⟨(R u7 Z1139 7),Z2462,Z3937,(R u7 Z1139 7)⟩⟩,⟨⟨Z189,Z1728,(R u120 Z2790 120),Z4077⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1958,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z814 1),(R u42 Z2336 42),Z3746,(R u1 Z814 1)⟩,⟨(R u84 Z1213 84),Z2560,Z3958,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1817,(R u120 Z2836 120),Z4100⟩,⟨(R Z701 u94 94),(R u120 Z2054 120),Z3352,(R Z701 u94 94)⟩,⟨Z917,Z2370,Z3895,Z917⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),Z3979,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u93 Z1582 93),(R u84 Z2689 84),(R Z4023 u90 90)⟩,⟨(R u42 Z444 42),(R u37 Z1879 37),(R u57 Z2926 57),Z4141⟩,⟨Z765,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3493,Z765⟩,⟨Z1089,Z2415,Z3919,Z1089⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1657 u92 92) u128 128),Z2770,(R Z4045 u91 91)⟩,⟨Z499,(R u37 Z1907 37),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z499⟩,⟨Z791,(R (R Z2272 u106 106) u124 124),Z3645,Z791⟩,⟨(R u71 Z1163 71),Z2476,(R Z3942 u90 90),(R u71 Z1163 71)⟩⟩,⟨⟨Z293,Z1754,(R u120 Z2794 120),Z4081⟩,⟨Z594,(R u37 (R u7 Z1974 7) 37),Z3317,Z594⟩,⟨Z871,(R u42 Z2342 42),Z3754,Z871⟩,⟨(R u84 Z1220 84),(R (R Z2566 u58 58) u178 178),(R Z3963 u91 91),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z339 7),Z1831,Z2843,Z4104⟩,⟨(R u7 Z710 7),Z2059,Z3384,(R u7 Z710 7)⟩,⟨(R Z940 u20 20),(R Z2377 u106 106),Z3901,(R Z940 u20 20)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R Z2641 u113 113) u123 123),Z4003,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u93 Z1594 93),(R u37 Z2710 37),(R Z4028 u90 90)⟩,⟨Z452,(R u101 Z1889 101),(R u57 Z3111 57),Z4151⟩,⟨Z772,Z2203,Z3501,Z772⟩,⟨Z1112,Z2435,Z3925,Z1112⟩⟩,⟨⟨(R Z164 u20 20),(R u37 (R u1 Z1672 1) 37),(R Z2776 u56 56),Z4066⟩,⟨Z512,(R u101 Z1932 101),Z3225,Z512⟩,⟨Z797,(R u37 Z2278 37),Z3663,Z797⟩,⟨(R u71 Z1174 71),(R Z2486 u128 128),Z3947,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z311 7),Z1765,Z2806,Z4088⟩,⟨(R u93 Z641 93),(R u101 (R u71 Z2000 71) 101),Z3321,(R u93 Z641 93)⟩,⟨Z883,(R u42 Z2347 42),Z3820,Z883⟩,⟨(R u120 Z1224 120),(R (R Z2589 u113 113) u122 122),Z3968,(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1843 u44 44) u164 164),(R u120 Z2888 120),Z4112⟩,⟨(R u7 Z723 7),(R u57 Z2076 57),Z3390,(R u7 Z723 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2382,(R Z3905 u91 91),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u93 (R u89 Z1490 89) 93),Z2647,Z4007,(R u93 (R u89 Z1490 89) 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474450 ok2474450)
