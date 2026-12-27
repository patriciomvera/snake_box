import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2261710 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13893107776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751766533) (lf 15906611405) (lf 3285391)) (node (lf 1433745) (lf 11068532859376786243596) (lf 15101272277) (lf 3522875)) (node (lf 7822230220957683957892) (lf 12550840499) (lf 195719646969892) (lf 3539325)) (node (lf 4228128799) (lf 105015911309471) (lf 1007667) (lf 15033663516))) (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 123159329751244) (lf 3358995)) (node (lf 7674638256168252833928) (lf 4228243495) (lf 51133398294557) (lf 3260747)) (node (lf 1253401) (lf 12148162724) (lf 15638249640) (lf 12214255623)) (node (lf 1318945) (lf 140750441922720) (lf 17181769944) (lf 138549740404776))) (node (node (node (lf 188423) (lf 1835222) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 46734814781461) (lf 3522845)) (node (lf 46730922074131) (lf 35737416622121) (lf 139103322218653) (lf 3514795)) (node (lf 972865490711134356) (lf 1531963) (lf 1024109) (lf 15435874311)) (node (lf 123705863938201) (lf 5704818693) (lf 16980598971) (lf 13087703092))) (node (node (lf 92919001391241) (lf 1044931881915957384) (lf 119311441649815) (lf 3522861)) (node (lf 99516339626131) (lf 97318390276241) (lf 141302345474209) (lf 3441009)) (node (lf 10477894764999764770828) (lf 4362592315) (lf 909359) (lf 14362542104)) (node (lf 11476967587) (lf 1695949) (lf 140754468831452) (lf 15033876534)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 3557072901) (lf 1695823) (lf 3416479)) (node (lf 1433759) (lf 130304007577765) (lf 1008925627905638552) (lf 3440961)) (node (lf 10256524826167014998022) (lf 12282388643) (lf 13208400242012121219142) (lf 3441023)) (node (lf 6375596055) (lf 1581121) (lf 13651140118577370775602) (lf 98967321215016))) (node (node (node (lf 10000343173) (lf 1753167) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 6107603027) (lf 3408153)) (node (lf 1812127763) (lf 11879702695) (lf 68725718556701) (lf 3391829)) (node (lf 48930482233365) (lf 12148048020) (lf 109412288176133265261609002) (lf 12885426183)) (node (lf 18143888220177) (lf 581699) (lf 17181769944) (lf 105564659515436))) (node (node (node (lf 1237127) (lf 16913268860) (lf 1237127) (lf 1237127)) (lf 10920688686960707141640) (lf 12544182333624451366932) (lf 3211559)) (node (lf 15944596496389) (lf 3288703017) (lf 139103053652125) (lf 3457381)) (node (lf 1269787) (lf 11585104751532957909018) (lf 8389500973) (lf 85772107743256)) (node (lf 106113677861009) (lf 116561454579844) (lf 2072701) (lf 14362771508))) (node (node (lf 24740957921293) (lf 58827831877675) (lf 999917878962176150) (lf 3424565)) (node (lf 99516339658901) (lf 864788446912544912) (lf 9445746396616225063072) (lf 3359091)) (node (lf 121506840682651) (lf 34638576148527) (lf 7449976913) (lf 92369446043676)) (node (lf 15235080355) (lf 1925327) (lf 1720442135784570942) (lf 12482797626)))) (node (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 909391) (lf 3522821)) (node (lf 2214731785) (lf 1062946280693907596) (lf 8255135771) (lf 3342663)) (node (lf 118208171548823) (lf 1482805) (lf 128108608413863) (lf 10201653272)) (node (lf 12819112095) (lf 175926223028256) (lf 1859795) (lf 11274838056))) (node (node (node (lf 11074117765) (lf 15435874383) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 14698586323) (lf 3522841)) (node (lf 10403094675) (lf 12819226795) (lf 123709890977949) (lf 3539285)) (node (lf 10330573015638421454856) (lf 11437512784544503578646) (lf 16846282987) (lf 1695751)) (node (lf 10625473221738958618640) (lf 1630403) (lf 8389615707) (lf 14362705964))) (node (node (lf 22541666164741) (lf 1333091880732508168) (lf 121510599237781) (lf 3408169)) (node (lf 46730922074117) (lf 4362477609) (lf 6376087583) (lf 3408231)) (node (lf 10404368998033204142098) (lf 855786745484361882) (lf 139104127393965) (lf 100065759117336)) (node (lf 8265006124671624773776) (lf 1035941177349128326) (lf 1711436586065690716) (lf 102266795671606))) (node (node (lf 95118293049477) (lf 102815948431523) (lf 1777753) (lf 3359031)) (node (lf 117110136316053) (lf 3959857203) (lf 811043) (lf 3187075)) (node (lf 8117288054694580748428) (lf 4228341791) (lf 202317522141232) (lf 102265050841116)) (node (lf 2751766563) (lf 1053962173398220994) (lf 17249050849) (lf 116560715481146)))) (node (node (node (node (lf 2483101701) (lf 1835075) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 1958095) (lf 3244303)) (node (lf 10805715081) (lf 3288719399) (lf 14698569883) (lf 3457353)) (node (lf 118209782210711) (lf 1387137825643986964) (lf 1044962122311188646) (lf 11275395112)) (node (lf 14966579355) (lf 141300197744817) (lf 974951) (lf 116559507521576))) (node (node (node (lf 13221798021) (lf 14363033684) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 14698569875) (lf 3277083)) (node (lf 12013756563) (lf 16040583343) (lf 139103322218709) (lf 3277151)) (node (lf 119307280507017) (lf 104465887019158) (lf 1941613) (lf 1753095)) (node (lf 123705863954585) (lf 696389) (lf 1007675) (lf 100067638165556))) (node (node (lf 2751668233) (lf 128104984289445) (lf 972894631594852500) (lf 3195179)) (node (lf 46732801187861) (lf 97318524526761) (lf 1004422578034032798) (lf 3391851)) (node (lf 120409073868947) (lf 1126002723126591642) (lf 909419) (lf 13087473688)) (node (lf 2885984291) (lf 1477229061658427400) (lf 1153060609606910172) (lf 12214460470))) (node (node (lf 253969) (lf 1053937981860438178) (lf 119311441764505) (lf 3522871)) (node (lf 117110136283269) (lf 3691405347) (lf 1053968771877191842) (lf 3416479)) (node (lf 990879889489035404) (lf 106115691405471) (lf 974931) (lf 10469629980)) (node (lf 24741763391493) (lf 15906513101) (lf 141304157438144) (lf 138550948364346))))) (node (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 14832738445) (lf 3293443)) (node (lf 1695889) (lf 97318390292645) (lf 123709622493337) (lf 3350935)) (node (lf 1237015) (lf 12148170915) (lf 1603340847549022244) (lf 3359103)) (node (lf 6375612447) (lf 864796144299262110) (lf 811091) (lf 126454307012636))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 114912791199888) (lf 3211543)) (node (lf 1204243) (lf 7449468967) (lf 68725718605853) (lf 3293515)) (node (lf 18143619768341) (lf 12148162708) (lf 1925227) (lf 12214919222)) (node (lf 18144022470681) (lf 1153027620231053472) (lf 2097384) (lf 98967589650476))) (node (node (node (lf 319495) (lf 15436791910) (lf 319495) (lf 319495)) (lf 8486322024707362447494) (lf 51132995510293) (lf 3178785)) (node (lf 29139004465171) (lf 4362477615) (lf 139103053717709) (lf 3375461)) (node (lf 972861642219094152) (lf 34638576050203) (lf 893005) (lf 15436144742)) (node (lf 106113677893777) (lf 117111747289221) (lf 16846250171) (lf 12080242740))) (node (node (lf 684626317392527492) (lf 1400875) (lf 118211661586583) (lf 3178801)) (node (lf 117108525670547) (lf 106114751766673) (lf 8302034753247350751392) (lf 3457393)) (node (lf 10478164982626875818004) (lf 4362592311) (lf 131407344877774) (lf 15033630744)) (node (lf 12013838499) (lf 1794253) (lf 8255299679) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 88253503491431971867082756) (lf 663631) (lf 3449251)) (node (lf 1695903) (lf 130303739076749) (lf 1794139) (lf 3473729)) (node (lf 100615582834835) (lf 12282388627) (lf 13208400242012121219110) (lf 3473791)) (node (lf 6375858207) (lf 35738356162593) (lf 2056419) (lf 100066832859176))) (node (node (node (lf 11074084997) (lf 1753295) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 5704933395) (lf 3424537)) (node (lf 5570256915) (lf 12819243183) (lf 12839492372788972978204) (lf 3424597)) (node (lf 48930482233353) (lf 1499191) (lf 16040960235) (lf 12886007872)) (node (lf 35736342732825) (lf 680003) (lf 2056315) (lf 13087637548))) (node (node (node (lf 1368199) (lf 138553901154406) (lf 1368199) (lf 1368199)) (lf 1333091880732508196) (lf 12544200348022960848916) (lf 3227943)) (node (lf 29139004497941) (lf 4362477613) (lf 9298167940976811344076) (lf 3506533)) (node (lf 32437673631771) (lf 94905178124557991190806554) (lf 8389501005) (lf 92369177608216)) (node (lf 123705863905425) (lf 1630279) (lf 1711436586065690716) (lf 15033860148))) (node (node (lf 24740957888517) (lf 10994736874783114616866) (lf 972895731106496662) (lf 3473717)) (node (lf 117108525703317) (lf 864788446912512144) (lf 1859683) (lf 3391859)) (node (lf 121506572230805) (lf 34638576148511) (lf 7449747505) (lf 94568469331996)) (node (lf 8338730055520019054755) (lf 1794243) (lf 1720442135784439870) (lf 13087752250)))) (node (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 1712335) (lf 3547567)) (node (lf 3288604689) (lf 1062944631225090188) (lf 14967087323) (lf 3375433)) (node (lf 118209782161559) (lf 1387137825643986964) (lf 127008828350631) (lf 10469212167)) (node (lf 14966595743) (lf 1441187619047604256) (lf 1859763) (lf 13087604776))) (node (node (node (lf 13221601413) (lf 15436734566) (lf 13221601413) (lf 13221601413)) (lf 88859811120685952352403462) (lf 14295916691) (lf 3162395)) (node (lf 14161191059) (lf 16040452267) (lf 139103053766869) (lf 3244381)) (node (lf 10330573015638421438472) (lf 11437512780695877238806) (lf 15772442795) (lf 1695879)) (node (lf 106113677910173) (lf 1728707) (lf 8389615675) (lf 15033794604))) (node (node (lf 1677795333) (lf 1333091880732491784) (lf 121510330671253) (lf 3424553)) (node (lf 46732801155093) (lf 3288670225) (lf 1576312102422429726) (lf 3424615)) (node (lf 102815008792731) (lf 1126004372998078634) (lf 138554371817676) (lf 102264782405656)) (node (lf 8265006124671624741008) (lf 5436399625) (lf 208915598770268) (lf 105565330604086))) (node (node (lf 112711552966797) (lf 129204227498147) (lf 5973385241) (lf 3408183)) (node (lf 99516339626117) (lf 3557187619) (lf 15772475619) (lf 3219847)) (node (lf 990879889489084564) (lf 4228309039) (lf 202317387923504) (lf 105563585773596)) (node (lf 3020202019) (lf 1679437) (lf 17249050817) (lf 14362820666)))) (node (node (node (node (lf 4630585349) (lf 1835203) (lf 4630585349) (lf 4630585349)) (lf 810742502202319010) (lf 1712209) (lf 3260687)) (node (lf 11879456905) (lf 7449485359) (lf 9224371956933029675162) (lf 3490121)) (node (lf 6715326495144419672198) (lf 1387137825643986964) (lf 1071984270166769830) (lf 11543830572)) (node (lf 12819095703) (lf 141300197744801) (lf 974903) (lf 14362673192))) (node (node (node (lf 7231862348606289805445) (lf 15034122324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 8043744303020015894674) (lf 3326235)) (node (lf 7748434236364146507923) (lf 8781505959783715651750) (lf 123709890928797) (lf 3293535)) (node (lf 88520954912905) (lf 100617260679318) (lf 893035) (lf 1753223)) (node (lf 123708011454623) (lf 5704818693) (lf 8255266875) (lf 102266661453876))) (node (node (lf 84122371432581) (lf 792726454291169416) (lf 990909030104334484) (lf 3309867)) (node (lf 46732801122309) (lf 106114751783085) (lf 141302345490653) (lf 3285391)) (node (lf 981871590655615122) (lf 1564735) (lf 7449960495) (lf 10201194520)) (node (lf 2886000675) (lf 1477229061658411016) (lf 140754468946156) (lf 13893025846))) (node (node (lf 385041) (lf 1053944579064422562) (lf 15101272279) (lf 3359035)) (node (lf 6641530511650192507012) (lf 3691405331) (lf 7315431461) (lf 3441021)) (node (lf 1302559) (lf 106115691372719) (lf 974899) (lf 13892812828)) (node (lf 3020234789) (lf 14832738501) (lf 3195139) (lf 12885450816))))) (node (node (node (node (node (lf 1204357) (lf 14362869824) (lf 1204357) (lf 1204357)) (lf 3557138469) (lf 15906480269) (lf 3326211)) (node (lf 1302663) (lf 95119232770189) (lf 14564368537) (lf 3375425)) (node (lf 30238247673875) (lf 12148170899) (lf 195720318058532) (lf 3383707)) (node (lf 2080595991) (lf 864796144030826654) (lf 811059) (lf 138548935098396))) (node (node (node (lf 78582687194285503361908741) (lf 14227767375) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239321546787) (lf 123159329751184) (lf 3227927)) (node (lf 1543675923) (lf 7449600047) (lf 68725718556749) (lf 3342667)) (node (lf 18143619768329) (lf 99517749035156) (lf 7315742763) (lf 12482723847)) (node (lf 35736342749213) (lf 140750441808032) (lf 2097368) (lf 100067101294636))) (node (node (node (lf 581639) (lf 16913186940) (lf 581639) (lf 581639)) (lf 1384489) (lf 12544200349672429731908) (lf 3457315)) (node (lf 46731190509587) (lf 35737416605737) (lf 121510330736797) (lf 3391845)) (node (lf 972865490711134344) (lf 11584834533905444192282) (lf 892973) (lf 16912449543)) (node (lf 123705863938193) (lf 116561924366530) (lf 16846119099) (lf 13893009460))) (node (node (lf 756683911430455428) (lf 32438747504683) (lf 122609976533143) (lf 3375413)) (node (lf 117110136283283) (lf 106114751733905) (lf 9445746397716005191840) (lf 3482023)) (node (lf 10478164982626875768844) (lf 4362592303) (lf 131407344681134) (lf 126454038577176)) (node (lf 15235063971) (lf 1925325) (lf 7986864191) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 1695811) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 647239) (lf 3482023)) (node (lf 927837191354318982) (lf 792728653582860428) (lf 6376104027) (lf 3522881)) (node (lf 118207768879251) (lf 12550824099) (lf 13208400238163494748198) (lf 3539327)) (node (lf 10805829787) (lf 1441187619047604256) (lf 2056403) (lf 102265856147496))) (node (node (node (lf 13221568645) (lf 1835087) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 6107586579) (lf 3473689)) (node (lf 82814444134824463330082835) (lf 16040468655) (lf 123709890978005) (lf 3473749)) (node (lf 10330573015638421454868) (lf 11437260579116744491030) (lf 15906726115) (lf 1597447)) (node (lf 35736342732817) (lf 811075) (lf 1024123) (lf 13892943916))) (node (node (lf 1630343) (lf 10920688686960707141640) (lf 12544200349672429617172) (lf 3309863)) (node (lf 46731190542357) (lf 3288702993) (lf 8265136760400524181660) (lf 3539301)) (node (lf 32437539397651) (lf 105015911211163) (lf 8389500973) (lf 94568200896536)) (node (lf 123708011454617) (lf 12027736546106338197510) (lf 208915598884972) (lf 126455917625396))) (node (node (lf 42334217805837) (lf 10994736881380318609451) (lf 999917878962077846) (lf 3506485)) (node (lf 99516071190661) (lf 1466419) (lf 843875) (lf 3252619)) (node (lf 121506572181645) (lf 4228341815) (lf 202317522370640) (lf 98966515908636)) (node (lf 1351717) (lf 1925315) (lf 1720442135247568958) (lf 12482895930)))) (node (node (node (node (lf 873787397950718084) (lf 1753155) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 1695943) (lf 3162383)) (node (lf 5436219409) (lf 1062946280693858444) (lf 14832853147) (lf 3408201)) (node (lf 100615985488019) (lf 169328347856932) (lf 1071984270166999238) (lf 10470088732)) (node (lf 10671579287) (lf 1441187619047604256) (lf 1728691) (lf 11274936360))) (node (node (node (lf 11074183301) (lf 16912449615) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 14698602707) (lf 3195163)) (node (lf 10403111059) (lf 12819226791) (lf 139103053766813) (lf 3277149)) (node (lf 84122774184073) (lf 11437512784544503480342) (lf 16846250155) (lf 14227767303)) (node (lf 123705863954589) (lf 1859779) (lf 1007723) (lf 126455380754476))) (node (node (lf 22541666230281) (lf 128104447402149) (lf 990910679573217476) (lf 3457321)) (node (lf 29139004465157) (lf 4362477585) (lf 123710025162911) (lf 3457383)) (node (lf 102814874558611) (lf 1126004372998078618) (lf 130307833036972) (lf 105563317338136)) (node (lf 1335331) (lf 5436383241) (lf 141304224768221) (lf 12214362166))) (node (node (lf 918820095555379332) (lf 129205167038635) (lf 123709622509781) (lf 3424567)) (node (lf 117108525670533) (lf 3557187603) (lf 15504007331) (lf 3375485)) (node (lf 990879889489084556) (lf 106115691405495) (lf 1007735) (lf 10469531676)) (node (lf 3557072931) (lf 6241755205) (lf 141304224555201) (lf 15033909306)))) (node (node (node (node (lf 2483134469) (lf 15435874371) (lf 2483134469) (lf 2483134469)) (lf 774711505958748292) (lf 663629) (lf 3293455)) (node (lf 11879587985) (lf 3154468903) (lf 1810525) (lf 3195211)) (node (lf 7895918115861830975622) (lf 169328347742228) (lf 1071983720075411622) (lf 12080021511)) (node (lf 14966579351) (lf 106115624206496) (lf 7986798647) (lf 15033761832))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 1744981) (lf 3391773)) (node (lf 1220629) (lf 1450033) (lf 139103322218701) (lf 3318163)) (node (lf 119307817394325) (lf 104465886920854) (lf 8389501035) (lf 1835015)) (node (lf 88521223381137) (lf 565253) (lf 16980599019) (lf 105565196386356))) (node (node (lf 92918464454789) (lf 1044931881915957412) (lf 990910679573102740) (lf 3326251)) (node (lf 86321931657363) (lf 106114751783081) (lf 141302345490593) (lf 3375473)) (node (lf 981886983952621714) (lf 35738356244535) (lf 909415) (lf 13892780056)) (node (lf 87650737709102135901454371) (lf 745539) (lf 140754468946140) (lf 116560447045686))) (node (node (lf 9961593105864873607174) (lf 1417261) (lf 123709622509721) (lf 3391803)) (node (lf 7822122132367603810436) (lf 3959840787) (lf 195720318304324) (lf 3473789)) (node (lf 2214846491) (lf 106115691372703) (lf 1007715) (lf 116558702215196)) (node (lf 29139809902597) (lf 15906480325) (lf 3227907) (lf 13087801408))))) (node (node (node (node (node (lf 1335429) (lf 15033958464) (lf 1335429) (lf 1335429)) (lf 3020201989) (lf 8707854109071898083468) (lf 3350935)) (node (lf 1433735) (lf 130303739125901) (lf 15101272217) (lf 3408193)) (node (lf 30238650343447) (lf 12550856883) (lf 1892455) (lf 3408255)) (node (lf 6375596059) (lf 860289795624386718) (lf 679987) (lf 94569274638376))) (node (node (node (lf 9463472261) (lf 14228774996) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 1728595) (lf 3375385)) (node (lf 1812111379) (lf 11879702699) (lf 51132995575837) (lf 3375445)) (node (lf 18143619751945) (lf 99517749035156) (lf 7449960491) (lf 12483354682)) (node (lf 35736342749209) (lf 565315) (lf 1900760) (lf 102266124582956))) (node (node (node (lf 1122439) (lf 15436873830) (lf 1122439) (lf 1122439)) (lf 26940786663433) (lf 12544200349672429731860) (lf 3309861)) (node (lf 46732801122323) (lf 26941055115281) (lf 139103053717661) (lf 3424613)) (node (lf 972865490711117960) (lf 11585104751532957909034) (lf 8389501005) (lf 16912539772)) (node (lf 123708011454621) (lf 112163408068740) (lf 1135045110511911098) (lf 116560312827956))) (node (node (lf 1155085) (lf 32438613270563) (lf 999917878962176198) (lf 3391797)) (node (lf 86321931657349) (lf 797232803100295312) (lf 9445746397716005126304) (lf 3539313)) (node (lf 88521223397517) (lf 4362592287) (lf 131407076245678) (lf 138548666662936)) (node (lf 11476983971) (lf 1794255) (lf 1720442135784570974) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 778319) (lf 3514795)) (node (lf 1187857) (lf 1062946280693907620) (lf 6376087579) (lf 3547567)) (node (lf 100615985504407) (lf 12550824083) (lf 128108608643239) (lf 10200743943)) (node (lf 10805829783) (lf 175926223028272) (lf 2056371) (lf 105564391079976))) (node (node (node (lf 10000375941) (lf 1835215) (lf 10000375941) (lf 10000375941)) (lf 88858040197222780681601030) (lf 14430150867) (lf 3490073)) (node (lf 10134659219) (lf 11745452199) (lf 139103322218715) (lf 3490133)) (node (lf 10330573011789929414664) (lf 11437512784544503578662) (lf 15906726059) (lf 1597575)) (node (lf 35736342700049) (lf 1614019) (lf 8389615723) (lf 116559775957036))) (node (node (lf 1122313) (lf 1333088032240467976) (lf 121510330785941) (lf 3375401)) (node (lf 29138736029701) (lf 35737416572945) (lf 1826911) (lf 3359079)) (node (lf 50031738724379) (lf 138001528610971) (lf 139104127639725) (lf 98966247473176)) (node (lf 123708011454609) (lf 963883583311200390) (lf 208915598884956) (lf 138550545711156))) (node (node (lf 95118293082253) (lf 102816082665643) (lf 999917328870719638) (lf 3522869)) (node (lf 117108257235077) (lf 3691421747) (lf 876643) (lf 3449251)) (node (lf 720662262378037388) (lf 4228341807) (lf 202317522370608) (lf 100066027552796)) (node (lf 29139809902627) (lf 1925339) (lf 1720439936224313406) (lf 13893058618)))) (node (node (node (node (lf 1089541) (lf 1753283) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 1827023) (lf 3211535)) (node (lf 10805715085) (lf 1433647) (lf 14967070875) (lf 3424585)) (node (lf 118209782145171) (lf 169328347856916) (lf 1071984270166999206) (lf 11274616839)) (node (lf 12819095707) (lf 175926222913568) (lf 137454121795762) (lf 13892911144))) (node (node (node (lf 13221666949) (lf 16913129596) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 14430134419) (lf 3244315)) (node (lf 14161207443) (lf 16040452263) (lf 123709890928845) (lf 3211615)) (node (lf 119307280507029) (lf 104465887019174) (lf 9224444023324234498218) (lf 14228185172)) (node (lf 106113677910169) (lf 1613893) (lf 1007707) (lf 138550008840236))) (node (node (lf 1677860873) (lf 128104447402121) (lf 990910679573217428) (lf 3522857)) (node (lf 46731190509573) (lf 91880723694654925561987088) (lf 1008928926708908190) (lf 3539303)) (node (lf 120409073885339) (lf 1126004372998013082) (lf 1957999) (lf 10201096216)) (node (lf 2617548835) (lf 1477229060987322376) (lf 141304224653533) (lf 13087719478))) (node (node (lf 918828891648401540) (lf 129205167022243) (lf 14564384981) (lf 3473719)) (node (lf 117110136348821) (lf 3959873587) (lf 15772442787) (lf 3391869)) (node (lf 990878240020267148) (lf 106115691405487) (lf 974947) (lf 13087506460)) (node (lf 29140078370853) (lf 14832771277) (lf 17248821441) (lf 126456320278586)))) (node (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 810740302977712260) (lf 663569) (lf 3326223)) (node (lf 14027202705) (lf 7449468971) (lf 68725718605909) (lf 3244363)) (node (lf 7896026205551422750854) (lf 99517816152213) (lf 15638257833) (lf 12080701492)) (node (lf 14966841503) (lf 140750441922736) (lf 17248887001) (lf 126455112319016))) (node (node (node (lf 73735) (lf 138552693194836) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 51132995624981) (lf 3490077)) (node (lf 29138736029715) (lf 26941189365801) (lf 123709890863261) (lf 3342687)) (node (lf 7969714099905612644488) (lf 855784546461073558) (lf 8389501035) (lf 1835143)) (node (lf 106113677893785) (lf 5704884293) (lf 16980599003) (lf 12080144436))) (node (node (lf 92919001325701) (lf 1044928033423917192) (lf 119311441748167) (lf 3391789)) (node (lf 99516071190675) (lf 106114751766697) (lf 123709890961569) (lf 3408241)) (node (lf 1286173) (lf 35738356244511) (lf 7449927727) (lf 116558433779736)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 139105000063196) (lf 14362787894))) (node (node (lf 1302673) (lf 11068532859376786292772) (lf 14564384921) (lf 3440955)) (node (lf 7822230218758660702340) (lf 12282405043) (lf 195720318304292) (lf 3506557)) (node (lf 2214846487) (lf 105015911309487) (lf 1007699) (lf 14362574876)) (node (lf 3557105701) (lf 13758931085) (lf 3252619) (lf 12885549120))))))
set_option maxRecDepth 524288 in
private def p2261710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c29c828e93bf02f40b949dd87720f5a4edc70106921a0634786808cf71c1433d48c9813a23224ecc58509fd275e2c283188dd31c1437449d584e20d4a31bc5c306a517f60a880010bfa18da32ec4690b22145a303c26b07be181c32e49d38bce27462678466939f046419c49cd93160c5a4e5c40108060a424c4c9890b9d2726089846c938f0c1c4e2c5c304ea0d4a220c3b90882111230ac07d0c2a1bc432149c3810201fc1c346db81b2246a088c11109aa11b230dc5ad0b9d0d5e36d861a86a30d5c2c7835093830bbc49a49bf80de05ba220c583088214024dec419082a146a334c5ad0cd10dee1be837b011926ee025804d0a35230e17288c2937315dc27f49b787de132a48dc3170cd319a448d85ce936b040c267846893670834138828c936309c40f549af8b5a17aa4d6c4f50b2d26ae235846d086a135a4d4c2df073d04ee04c80290276018a4d3c47b08d1269636786f4934721f422346a58d4a0f7a4d0c301064d267e0ff8252933b04c449e8396933713b4497896309fd231e19d8339056a231a4ccc595064d265e192859508b126562c085850ba2264e36484fe93230bbc18a498f820e041442c498d83fe23e24b0c3b912c1262e2c38446918b088432ac8c50ca926264848446930f17dc4c2c47b0b49260e2e688a10ae5260611a88ac85af0b8c16d808c838b0b5c0e2807c92ff1b2427e48db8b961b2646d86c8919712042fb85a48c5f232c31746318a821732315c6ef0c55184e30986308c2f185c03e497d89da14224bdc0f1064525e607b832292ef06640ae497580e60a4a306c60d0ca925ce11d833692e3077c456496f87f20fdc2f0496d8b1e0c8242ec85d04a5194e377865292d7094c1ca885d90ba194a4b4c11706751a7e34f83de92cf06ac1c8462d8caa1b9431649658a0a258e362865092c313b427e495f822611aa4aec3b90a09256e111824a92b3013c1294941816a25024abc47f0b4d255628085830891254e1ad833692a311fc2d2494f88e6253602c81329297121c2d249498be617824a3c1130671251606984488d4308d419b460187be18043504943844e0da41974941832a057249fc12d071a24f642e862a8c1719a4335860b0c1a1bec364893b8ba215f427f493984ea0a4a43cc2ff067506e60dc8878926f044c19d49358b3a08a419743a381020b8c1c383a29267218c1c743338082010c199493189fe15f42e6492f8452092a44dc5810af6226a110c0d30639086e10d8007044124b6058892b892a056a494c09d0119249e1b1838e90ff21fc33d492590da2472381c7030e0a1992298c5310b2d248e1788314924313b427f491f8de617ea48ec5ad0b99246e37786fa856714ac2b282b905660d4a48cc59b06c615742af49178332125c26b45ef81a611cc18b8587089117b62f785750bd924562dc8346922715ec2c085ea922315f42c0890f8a02243642b8314921706fc0e08806856f0adc156826092131bec355c6ef0d55241e2cd836d066124162c085ce8c7f18fc046815307020d5231fc26f0c7d240e214849f08951a7634e83de8c7f0dfc1a9460f8c1e18fa480c2ff064523fe138835891fb131c21784568c0f181c35248cf86ee233a478c18d06aa0d640c888f091f70b6404648f985de0c6a47bc8990de923d62f985a291e721f422448f185620232477c55d0a1523b6108832691d70844190463d8df218f2474c39711cf22f418e45d987fa0fec2ec48e58476097a471c5ad11c315342e648df895223762d985ce91b71b9437e48d9846a0c2419d48d78d921834335831a91ab0c64469c8570a012346146828f080a01d2467c3790119233636486e50d59232e36086fe91930aac463c19101192316306866a8c83184c32048c385ba0232362c6f90d89230610783208c131b143048687072918d637986348cbf1be432f48bf860a037c191486790ce1b1245ec6630d0d22ee31186598de6196245cc3010641204e40980148d8f1bbc36347eb8fd61c9c00a48b78f7a17cc3e7489b91360e3a45ac305064522ce338864e916311dc2d248af80fa0f7c30b86f30d3922b619b833b03360472455c4bb08ad22a62e084c70bb9229e4318396914b12142d348a3885e11aa450c6f70dbd227e44c86dc913b0c140728322913717a4441c8830e0519e6309867891331c14381489781f20ca2369c6d30dde1c2244ac2ff0671224e2e08596912315742b7488f83560e5a446c4cf0bcd222e38486758dde19d2444c2ff04760cdc28c851b09e60ae42b2488788ee169a442c4310b2d220e38286848cdf184c3374881885e119a43fc7050de921f6357866c90f712a42e7487983960232374c6e90b1121de07b832690eb01bc14a46918d22187e03e86070c3d21ce0fb831490e3081418a486f83fe0c52436c84f0df51abe30786ae90d70bc418b486990c60e42433c6f90d0d21962e788638d0e1bde37c86f690c312142d246cf8e0a1b3a338c7050ce1217e002800f04392176377868890b705940b1806b029a052c42cc00100fa17ec37986168bff00042fec5ff0bf9215e33588558dca1b22429c2ef062d1a36309868c8d531be4354485180020f7c2fe86ed0d3d213e30586688ccf16cc2e646638df2199a0e2c6150de2198a0dac1c5036a02321f6c3ed0029157e114850b0b0a0cba116c22d0abe142a426c2cb071d) (ReplayFast.packedGroup 6 0x17aa21ac9c5086a0124026871b0e4e1c7c162835d071e1a24329873b08d6165402c825303da0c8221ac5a50be21fd421a87ca8c6b16e40af8a21091e054431a86b709a510d61ae89ad0d0a19c441d859b06ba0bdc483832f0206088c42085b9086a163423484cf0bd61c3434689ad943e1eca21ac5df0a7226b42c88595086e0ecc21a852f03d607b402c82d112ba258c1294a23858a28841c781490d0e05d432f8067050126b6234846b122e0f440b980e107620c0c4d64435886a10dc1d98013080a05d40a487b314430b141c783490c8a1a1a50fc2c5071d287644c85e885cf0cac17349f188e627c250dc36d0b360bdc48389f5065d283e2f88762940f0d7417b81ab12ce1a1434486710c56281a502ca0504fa283c3a9874905ee0d742cd85b905a2249c34286710cf62264483832f06920d1c2f48227044a05340a5852704d622ee45d8108943317742f085bd0b7e154450bc01300221b8a507ca0f0ff2284c50ac5f10fe9284e2ee85e10b7a16fc2a88a11802600443f54a0f941a1e1450785f10f01283e2ee85e10b7a16fc2a886a3802600443514a0b819a06ac5054a0d819a06ac1ae8a0b92ce2826344862b129d281e0668133025a014402a8819105a27d44094a05907e1bc4501c5f110751bc62ee85e10b7a16fc2a8834580261bc2173c34505ce205e3cd847b0f390b9e1a2881705ce1edc3a687a5127a0e1c3d4493d8ed611c44f842e7868a205c17387e50ea21dbc49e83870fa524f60668471058a06ac49e42e7868a0b9c500c76308f61d82173c81713ee0b9a4fac22713e927fe3f383870ff10b9e17385bb13fb23c440549fb909227e623d884485cf27e423d82e7100d27e6173880493ef11c44f8877f08f61e02348c2f70b3616e448a83490bd6099c2fec48f0bf90d161a2869093eb08944c749f38a721782348c691129b202c2d288f18bee2122348c5a50b7717cc2f88806879b103434883cc868b205c1a287a50f161d443b78473058a06ac1cb86890c5603344a64345868a1244239874a89231244239874c89230b14239876711e21d4a1a2c3450ed61dc43a48769058a0d7402c838f0d12194c40d434593e61e1c3c687950e2e1e443a582f706ba259c06681ab0d0a1a1c344867b0d5218ac096813300a6015c1a2826712290d1608280cd05ee18144c78265068a0d1c248857f0b76111c25386a493e727c44e2876693e303340d589ef93de0d743d382c5127b01641cb893d026527be1c886890c5625324e2c74d0ea60b14478c35d071e1a2c30e87630be213a420d85450ae5205e40b87c6870f17cc173c3a1074a0aac1c3807f05cd208e41c847b1075207e2f985a4903707ec1294817902e003c182821d0641205e07e86eb06060c8a409c59b065d203e3ca879110b11ff6037828c8faf163422b47c183ea1eae40c882d0e7a21623c9c2c30a7a22ba3bbc375073a0b5c08789ea8eb30b7c1ce474384e218dc0094737861e2714008473385de1be418b872f8cc619ca1f5c30f061a0faa396c2f305ea17fa391c15307020d4238cc2db05c6233c046815306a1125624a85c502b3056438ac30d06b11c462c684588e0b07fc3b446f985de0cc2379c2ef065d05662e283eb02b20c3c1ac415982b20faa378c0110dd500ce01980748a9717fc2a5869e8ddf004436a46ed810a23c200ac73f00291b963a386e48dc71c4437146d98e461b6236ac72b0da91b0638f86c08dd71cdc40946bd8e761af235dc7430d751a8e38a86a28d3b1c6434e469b8e361a6a1f8c73307e11a0e01e8682876301341d843cf882a0f3a1e8c41507a11a663998698879b10341d483cc87e31cbc1f8401380260fc2004c00907e1004600883f0802b206c00a46e590460052371c75900291b663eb80148dab1ff400a46c18f82005235ec81700291aee40f80148d471ddc00a469d8f26005234dc7ab00291a6640780148d071cb400a43eb87d600521d8c3b100290ece1d98014875f0ebc00a43b5876a0052302c6830c0918ee341863a87bf1af41ef407d8d7a01f2000c6bd00011a5e35e86ba8c971bb432546258dda1892347c6f30d3917ee37985fa8c671bc431940258d1e009232bc68f0cad198634786608cfb1bbc34b45898df21622294c6f90a51191637c867c8c431b0434d41dd8dca077230ec6e50dc5186637286d48c231b9434c40ad8e0a02b22c4c6eb0b1114a636c852887bf1a8c1ef41dd8c8a0772056c621015901f630e807c8c07186403e40258c220092000c60300011816302800093db14ac2b2498f8082263a1d1c07f074518fe183863e8567106415948f1811623c24f5c307067108b62ce822c9273153c49c48ed860623b2483c2f7120d08ce0218232845f010c1174231808608c2269c40f09a50f3602283cc8213010408449e9860623aa032c04700c9018e02380628847104c211442588261092210c41308410476024811c823f012408f411b8092046a121c04b04850906025824089af105c26b443b876610ea1e2c3af07890f1e1d783c687930ebc1e445638832158a2b2c4190ac9159e20c856689f30ed427c44d9882e13621e7c3b1079d0f461d883d08277011c09d492d82d624b248bc417122d279e2ae891f89da142a1abc35700f9188e0848001123e188a36dc4a90db5279617a82f303fa17fa2fdc5fb0001278e02e825a93c3)) (q (ReplayFast.packedGroup 6 0x155410e8405001e077c07e833b128205d21c3c7b90fa618d41c34435886a1f443dd8a0505fe1c9c03d89710e3e0c8a502c5a510e711ec3fa44358c72281421a88730f911bbe3e286ee90e70b442d2847110e61a24315865300b2283a508c1fb09fd283e17f825304a207b41118325067602f4081812e941b0cdc19d819b140f02bc08e494f819a253a274c1ab0f0110d616885e10bba14e42c78361086a1a543d18a1f0d1618742b987cb083611ec27446958f8a17742df85bd0bc2020c2a88694886b25c42d2832303da11ec01a8435135b1a243298078886b259c4d684350f0128162f085dd0a7216f42df8361140215443d28a1f03f61a1c362895c94031f6c009800900221b6249eca15005e24f42dd49ff8232135c23349f781c21b524f9c0b70b2d27160f68970927b18e44e2893c93e30ad412049ef83f61ec24efc5b900ed27162f889c503da25c43e549c585a20164129860d0d1621ca4b8c2ff064124f62f887e091170b4444548b787721402445c9230cc61a1c439c361071d208e2dc83610ee30e3c44180768c73283c31c87608e3f00d410e800f12e1191636286df112118e62d2847b0ec501de2cc855d0bd100be03b802f09cb27f41a5442d8cfa1b821b4c3b912a90d2e424834393f21692189c0cd0f0900be03b832b005e1f9c2f9807b13fd0b4e0048a10858f16fc2ee40ad80fa0d5c32d863904d605441a5407980b2094a017c07700f213941b6802e80db0dac1b4861f0c060bdc140827f00da01ac1a1826704d21a942ff898f085a02b2017c5bb005e1c6a034c2c700d20a02017c2f70b3616e416986f10f5e07dc01786730e0e241c2f588390206133c2ee858d134e20ea017c8270622198c3228313005e032c3be46f1904e020c37842d381a616e42cd82f7129214e40ff83190cca19ac33888990c1a21542f5840f0a0a0e9c1e08a1b00aa0b4c129471b8b761a4e40285a508f6201a272c36d0d26139419583868ddf004c00880090d81139634988070b7616e42cd87a90592201423d84e909ca27cc20d84cf0ae6227c2f546b78026004400486d48d271a4c3de88b70f8a25242ee80830a9e15442df86958026004436046938b7618d62f085dd0b1e18d41d28289064118d62ee85bf0bc215442a788010106004c37746238b36089c2b0832f111617a203cc32b0eaa17cc03c8386805f17842ee85ab0b7a16fc1a4814902e605d40178405002203fa03cc75d0c4501de03b8079107e1d9c3fc80d306ba18d4435469188f6168203cc2ef00f21fc43a98a1500f61e9c0cc82c50117198c343892680f71fbc349407985de0d7403d86910116066439a8811104a1ebc50f81f70d0a0c4c338867b1132032c06780788d231d3450f86870cc621ca0ccc0d3062d022e1ae863480f701ec04585f110760bbc06983170cca198c3388687033101ee1ae82ef0ebe01ec3a480d9062e18d6331868709230b441c7407b86ba0bbc2dc82d1124e1a14343867b0cc60d2418b814913bd01de03b87f90f9e01ec3db835d143e1a1c3628491107d01e6483810500f112460fd80b98a8a257203cc69100f2286a03dc83f06ba1d9c03d8a0b0f0901ee31a807b01c227a4372407b82e60c8c05c83030dc901de03b807b09221fbc50a86938106284a31ac07101e605e2311c0831431124604585f1092201c40bc80f30f9512462f884358f9627a400a8413860a0384191419985ee0d742cd832f044e241c08383330b7224d440c882d05a20e5402c8473035e048c50d8357079a0eec35c83d70d261a5444c86a90bd6113424684d2811717742f0858b0b1a16ac2de85bf0a7215440cc8083011616920ccc4170826139c417408b8b360d74008801305a2022c1d8859b05ee241c49a832f02061af435d822308f611bc28e84d701121592045c6770cea187438485730bd6106c26784e7002901ee03b807b0fde281450a808280f701dc17b835d00f61d5c387875d140a005c2cd85b905a2249c34286710cf62264483832f069217ac0c480a9044a188a03dc077011617c413e8199140a005c03d8a0d0f0101ee1ae82f70e6a2044412877d12ce166c2dc86850ce219ec44c890714360cbc48a85e9020a01ec11282e78a4e07e6000865b04d506664138a0d0ef5022e03b85a508e2022c0418a048117105c20988270ef6139c50340838bba17842de85bf0aa2002203bc0770106022c0cc87ba8117022c0cc874e8117022c3d1819981e605e4018832881170d7450f8685113219c431a408381061dc43f88753035627dc0cc4083811617c43b185f10105022e0458a011389022e045876b0f5e06ac49e8199819a12444f7408b86ba287c34288990b3616e42f584cf011627dc411408b89ca020e41d89f10f0101de173819907c2020c04583e70f8a01dc0bc817501c205720ccc1f90f7628542ee85e10b7a16fc50883f9080a05e40ba80e102ba066427387f483f310d43a687570e1e283c1ae8a1f0d0a226433d867105ee057c2ee85e10b5614e45108907144602a40c281f90d2110d621a835d0d6e17c44d686850ce222643d9863586ba0bdc2cd85b9120e17ac08281070c691ade1ae85dd0bc216ac2de85bf0b361adc33886750d0a1c2450f85eb099e1c6c1fc84e713591c6e00880130d351ade2cd835d05ee241c08281070d6e1ec423d87b28d6f287c34288990c6a) (q (ReplayFast.packedGroup 6 0x4a637a870111321a343378a6f14f22b840fe81ef02520c5c2bd872d0c0618d40c08390825302fc09485ff15bd2b8618e8315019e04a43968adf8c6a0e4256ec6c90ba52b6e34386f715361fe456cc54112392b5e48e836310d12b562ae88a095a70b5c1cf49cf88d6119c0ce80af023526ae236846b135616540cf89ce95a3084c1904acf87c60f1a566c4610a312b1e2da8ac695970d941618394959310bc22a4ac78b6e22ba562c0e906452b0e2798596958303bc22c802d02852afe39383d0957b160c2814abb83fe248255cc51f0b45022e04587a690df15142b747a785de21ba03dc07b0f4d2a6e54d87f485cb070c17283a4956f034c399495b8c1a256a55ac6cd1567195c03c4a2d81a628b254dc5f115351a462f88690845b08b44c74ab1860626024e9c42f13a5026e0f4825d04be026c031485d90ba0e5a43ec87d062d2abe19087c6955b0b2c2a483931557218c2e64aa9872222f451e49f793ee1ea2551c671065d0abe23b888083cf0abc0f34019819e006409986290cc61aa418c80231289006e10483188033006400d8aa293ab0c344ea462b861e05541aa434b8b36036431541e783ce09e21a1c84906960d0a315c3630e651426177836306610d2e1a587a10772147c42584ed109217dc40585990aba06ac23980cd0a120b2c3db862b0ff2220c3e78aa70d0e1b4431483910a1604b41ad83630446040c19e87e49107084c45c462b92ce220c4fe45098b3215740d58473019a14241cb4571842625c2284c6850d121a2c367862b0c3a142409983d30ae12a9e33186a90bdd0d2e424834b0bee253c4054aa5806a03f24a7c94f0c561a240b14a2d83fe28b42c28583154723cc18c48ef8d9e23ba550c22312a528b60ff8a2c953f115422b87d7806e0f1a388c71107f61f5a17dc30906160eba17cc2f905f617ea54ec5cb0b5e16c435248a7914e174a450c91d114215ba53bc54103fe08843358663109e187434386fb14ed2a6e4c287f294eb1b9c38685710bce106c53a4a658b5a29922c4c2ff064625c410885889533215437e85cc952f1734450856c951315040ff85cd10da0c5231dc0cd09522a2446f4525869202a41a383490a4a054431d86a4952b10a424f8a87950e173a549c847130e210a548c7b1130e1eca547c76b08261a6a542c78301e62a12546c76f01e61b62545c0e1064d223e17f832487b3102c2068a51085a0f620b1c2d1111d052e0a581a302c527de17f8971064600d410889f694cb11cc02c85410772173437d86fd0cfa1aac363861d07ae0f6c0f8850514fe13f45338045075210741008583088a112424f8a6495131bec355844c950f1bec355844494e320b45384a858f06038435d4a8389a617aa43ac2e310e929de1688a770add2a06215844886bf133c4d7417d86be05f41c8458981e6038437542fd85fa10ac2c4417d82fa0d2253fc4ef09f9250e17b894286d70bdc083836a94fb088c19b4a7b8d3e13c42ff4a7985820d941c74a7794de17342e98397071e16bc2d884a5034e0a944574a75899e138a539c6c50d520f041008954846708cc1264a718e7a20644574a6f859e29b60d78396830b06141a44a6b8f020384079801494d312942a385ca94cf102c208856c83e313c40f849f5865e27d41984a37835e180a028c0510402094a40bc25303ae09421b5c36b06611a3e51b88170a861a3a532c0c110a1298e2a1853b09f61a94302842b01821122530c56f0aae14da52fc8370026002400886e494bb133c2f54345904e0d1250bc5bf0b7a1d740048a1694b7040c19c4a5985920b443d44a578e5a1a7a0f8c1f109fd285e3ae85bd0b7e285a300ca4b088e0fd43004a55849600641284a5381c203cc371455b8bf617fc30b855b0d3d294620584110ae11ad61d983b50b2d0fd622383f50891180630086b50955293e2fd864887570eac1d38448949b069c1af8390949710a42468446946716e40c48a32830306040c185ea9493104420785e6948f0eac1d686e8948b16e41b785610bd1205e51b8505077e1a3a017c02f102e1e82511c7971445290e4c2879a948308641944a238012004c008869c93fb0d844ef4817902e17c43ce4817902e16921c3c66f040a0c6a017c02f070e1f943fc8a23107e0d2c52082d113f929063b388f110160d84507c38f0d1218ac329805908e6283a51fc32303be00d407086e494471fe441f87cf14461d9a51ec2f10331288e17880d3144528ee3258232947315742cc85e6946f14ec27784fe946b156429d856e94670dc42f54a25811201fc1754a03913e15ba4a7c1ab129d1c7e15c8564870f00bc1c387f10ebe1f7438f87c705e2280c3e386f10f5e07dc1648a25062928c645e8314945f0d8450f434580120d124b3c36112cd28a616880788e3f280c378871e870f28a41c34a2d8a021b34365866f0d5e0c642c3894494570e941d0837d05ad28a631c8a2181a607fc510831c944f118419d4a258cd6183403c46b790021ada511c1ff03322886336866b0d5e21541b44a198a3a20ca50ac80708f620121b4c47306d1284e069886b0cc61a1c1b083908d4700243514a05808200fc09749ff8cd621544ae49418caa094a49ec9ff08d518d61b283670c0510d63668500870f24f401783870b4a1f2423d87ca870f10d41c386350e3f0bfc2f085dd12e20c8c2de85bf006a) (ReplayFast.packedGroup 6 0x176a5aac4ad096e004a5a9c54112212d461bb835903c209e2174c2e90a392d3e0698449877211225a6c375060e0cda4f1c21513c51bc637887ae89f707d427d4b4b8a32146c2c980b7115b2cb44564b49860e08e41bf8336876b115422b8037015e0ed2233c3370b2a119a5a3c2050a8a24825a2c887085e11dc28f83d116870abc49e83e309262d062f387d708a90b761cf83a105ba29d247bc8f713bd2cfe27a82370a2d1a8600786a0967b0f941e34b3b886e045c23741398272169a59cc15502ed2cde10b80f9111d2cd623b876096670cec0cd833687df0f941f74b318876165a46bc545040a235c490499988662664107821707652b7622c8457076e127456e84fc965f116422b83fb078d2cb6024804b06752a2e1828a8a965707b419249818a822a64588426184ba00ac13046a18612260208ec3090d4102d605a811c8dbb16642ae854115da15bc1ad86dd16530cdc3678b278446247a576c5ad0a822bb2590c413099a0054460c303118113360798b2087df0fbc2664b258a822282591c1ed12411dee2e0877a9643085c1944b1f90120b2c3da4b1d8a821fdc5884b1b86120c2c36a4b198d8a248215dc39d057629d258bc8030be620fa58ac45708aa03941d74b138b762122588c54112412c3e2cc89e6961b0b2c3d84b0b860a1af24bec5990aba1bd4367891e832b15744be891e823b065408e4b09861208f419d4b0780ca05124ddc4dd12d30504014814491cb14441e843cf86120ec21ccc005001e087a023c23b0a3e011c1cc8337067a164c02483cf0a31231606c80cb0ebd0e6628f839904760ae456d85318a32118602683ce873308ec28f89a513760f3a05bc30b066e0ae419d80b715b60ba62988564808f08ec02382b7861625a2023c51f0b4e04e455c823b008e097c13082b704762b6c28c846106760cf4184830707320ec4462821500fe0ba209cc23b0a3e269428b84610b260cea02ec6a90d8a2552023c51f0b4e11ec23f8477027208ec4de804711ca118419d833d06120c1c1ad83b1025201741bd8763100e20ec3e584e915512396023823b0a3e26f44d285190b16164c27a833b066e1ad40cd82b900ba023209cc51f0b4e08ec4de82ff06762c1c09c8461111104e611d82ff0676012428f85a7115a04e41e788e50a32085c107858b0d692c1e28f823b05fe0cec02489bd022e0f3c444477b86020d52351c77b0d452a7e28f85a694bb10bc23a84b9153d24a60c689288937109c2bf8a5d0935297e2e085c514bd2c1615882b503d52c0e0ff82f5017e0c62580c44914c7160c27e44fb89f6298c214844895ff088c12d4a7b89de29ea23cc11308f2228a573c99311c5128e2518ae693af115422b83b7017a275c2804afd828e063c0a1429b85360a642854afb83ea082439685fb1537030c18b4a75838606cc046498b8ce21aa44c5833094cb15fc2e845e7885e11dc22b41298fea1fcc2f381290fe11fe612e82610056018a3c6c5f7038e0e92094c1290f1a2a6c3fc847b14ca169a2f3c7f50fe61204094878d15361fe421785a70a3e29d42f38af98dea247257bc227044a2162094c7f302521f9c4c387f495eb10bc23b82af1146273c0ce84570926135a579c0f71155280e50185e895e3127c457442d8ae610b41ed4aef81ee26644554aed80ee15745014aeb8dee19424abc51f12ad2ba637b8ad895cf16c42e7412982521f4454d87f915a716b42a082d10b9a218c4934abf8c2e180c2fd872d017e0c5a439c1c303660dec569412990e604a24d1c0d313461c0437d866f0d5627324d1c0d3120a173c0cc857f134521ce43987f2825304a42d247f78d8e2b9a2f3c8990fee166454d87f90b5a15742f38abf13a12b9e37d891c922307fc282891115312b960ff824a95c70d943c9c367115d16be1618793115e16bc2e64ae18ac2156445749e5863a279418b4adf913226ba56dc4f30ac929f6014803504bd29d654d85410ff1269628f851a918b0ae41c147ed8a7e2472095c3e307ca13d42e3859682531fcc094812a8fd715044c147e9918a28a2094c7f502521c9623d85a682532a6c3fc85ad02520d6c392878d0a3e1fdc3ddc0770e4f15043f5472585a22b6c1c7412995361fe42d6872702520f4428f85110f1a1c9419b41298b3e2a6c3fc85ad02520cdc176859505fe119c3dd84cf0fd21e3428f87f70aba16642a085e70fd723dc48e47e995362a243fc41298fda1d4c2cf8a9b0ff216b41c485f90fd2045c0818129134a1fc4440842f09ba136c22a8457017a00dc3f58235047a1e343fb805905a215742cc812f0c2629d24d2ca9b0ff226943c68a658a3e1fdc2a0891d13a71b244b049a5953629943fc47e987121fa2392c2ed05fe1c923f6ca9b0ff21fd42fb84870b4e16b43f6497d934a247243cc5990aba25f2094ca9b0ff21fd42d6812b071204a43a984710b4e1fb63f981130fd31fa4235846d0b2a135419c833b056a0e0a3f4ca9b0ff21c9c1e885110a3e0cec43c878d05da1c9654487ba825704ac3f3412995361fe42a0812b02521f9a095c5f70fe904a62388a9b0ff204a43dd82ff0b4e247437a870111321a3432b89d30f1a0b441cb838f02560d6c53e8250825311c454d87f90e4a1fa43f685ad123a1bd409488990f1a169c4e9ca9b0ff216b423887270a3e0f443fb84730b3215743f889d30fe5)))) (q (q (ReplayFast.packedGroup 6 0x5ac009852b0f421f3c40582d113a2212c4ff851d0fca0e14381808101a60194230876712ba11fc361813f14bf19c4081850893ff14742308a21126e1d9a4e8c645157524be1868271027a0a2c174828d042207940ef81ed1366003400383eb055a25d41a7883f0a72003c0bc80bd01fe1c0c49b8b308e071e843e787e509b327fc4c6413d801a001c1f582ad12ea202c138828b05d20a3410887cf13661e840ef834f001e16ac52f89cb07f204f40a9892f02f202f407f84d90e0617e44a9c5a508fe2112381c48709c5136618684cf09b224dc3f283630b36263438185ea925f0a2c1a7800d000e0fac156897504e20ba4146821113661e843e7883f125e28843b3492f8382212209ec007001e05d40bb80ff038204f45b142e9800e00341f5827105160ab44ba8539061a1c6414482e90f4223ec0a9835106b2232452f8425880205d2174c80b057a0ba43e7830d0641108e2c28577065d0ba6138830d03fe0ba4211824b1732088c36381eb0dc213d4448884a884707fc32786510ce21b1455d84ff109613ac2bb81eb044608f437987e485d307fc138830d06b627542c581eb06c6088c3f28ae5047a194458c884a855b0034138828b061a0a4c14881ed03be084410682bd0e322e743e787a110160ba442582ad08461f944a984248acb1b3c44c887914720f2c4e8442584e20a2c14981ed09da0d3c41f84250d8622da212c28b04e20a4c0f68291057a003400383eb04221f3c10687a10e32202c18684230fca15740f2889900ee17b42d584cf06a618fc29b88c9013e004c422884908f612fc271442386c624ba156c2ad0acd0fde2e1856485d32e741458271052608343d0800d05221c6440582110f9e0d3c41f81e503be0c34510876705d2027c211842505d60fdc0e08487055a0aac0bc851d13aa02f4230858d0b5624dc3f2859b06c626343328ba18ce2226428489b5936a17aa174cb9d051609c4149820d0f4208443e7800d000e0fac1a7883f14421d9c1e4829103be0c34174840700261d0c38a819707f624dc42242e9973a0a2c1388293041a1e8410887cf001a001c1f5834f107e28843b382910e3207940ef82e913aa1d0c2e184bf0bf210ec28e8b730b4910ee156856485d32e741458271052608343d082110f9e003400383eb069e20fc510876705221c640f281df061a003c15582eb00fe0fec49b843b08c20ba25cfca210ea92e762e085df04e2003414582910e321704149820d061a0d4c1558359032e08440f281df069e001c1f5800f09820e142cb843b126e2e6e3ce87cb107628843b1492f925e22cc4e04b99849613fc11184eb03d528ee51d8634972f198c37b898d0b9602f424e8178972b124434386c50dee24c2145c00d000e0fac039828b0e85220611b88809727157459248fb801a26cc17088fa97230a44146853903da13fa5c2c5ad00ee1c1c3628b1096ff1f344c687e296f72bb43cf434f84e20c340068b8509020d3c2c8858d06a60d64145819716f608344d982e1160a02325bdc00d000e0fac138830d170a12041a7858d06a60a2c2c884bb16fe2e44186827106a60d640cb800d09b22dec46482ab09c6027c0464b7b84e20c34148828d03be2dea5c8c481170d2e3e2488685171b22645c5c5ad00ed174e2e987010cde265418a4b8985a21e225c3c5210b4d2e165bf884097070b443ce4b818a42168a5bfc42f08ee0d3a5bdc59705662dea5bec4610a392dee28e842f08c10a2e138800d000e0fac186807300de004c46784f70e2a170c0cb863f070a2c1415c828b0a6d2de64228b1d108525d62a8854f002521de108887690af1e8458e879e87f70aac1fd471184e20c340068b05051a0fee38c8384869f1c44138800d000e0fac597834f08aa13140b5871500250d3e138830d001a001c1e383fd07f60ffc4ba829103ca23240ba834f0b2d1c46138800d000e0fac4ea874306a2170438884c500e6054c05e80eb01ee11541db83fd12ea0a440f6820d057a0b5c4b288570f421d9c3e78a290ca2198c36289d690af2de43c48b7710ae0c725bccb7916a61d3a5bccb790ca228a25bcc6c516ef150428249658eaa202c3c7854112ca01e25bac0cb035623a25b9c47f08c12dc61c788bd0f4d2dbe2ed84010bb9204e1b68812936f0f944db49058cc61bdc482831691ff0c0419145c581aa1cb21f5c1570b8a0fac47f44fb81a6006c27d831894e703445394b6d86ee0d425b5c597088f109c2234a8d86520c841818a8c8407080c39642c7858e28025b4c15702e92d9e24385a88e2b170c38a4b6584de0a3231bc52f0c6d2b7e56f868496c717e42d24b6196660cdc0f582b107052d7e0fe81ef0bfd185630a81b096bb156430049cf8826230426686e491030c3427a820d1361046e2178881139e0674597800502352cb633c86cc8a13166c28446018756180204dc00701352ac60068ab08273147c09c45af85aa16ba300c40f0c01156e208855a8137079404d449b8af2126a570c41115c12bde0218af68abf16742af43b58b220ed2558c00f15612a56122802e901f1c5c4074743861a1d0a463cb2d118d1a8600686a08b6316c454a49e385c2278a1e6c04507991bb603f86ec94a703a452942d38fde0b4a472c04b11c9297e2e18a5e80670ffc01943d1809a0f4232ac65506292d6e57e811e96b309d41ac4b578a9e) (ReplayFast.packedGroup 6 0x70c0bc80bd091a0f241f587cd0aba24842ce85ad143a1b0a1f5c98d0cca19ac33888551382108a15dc2710516003438c828d03be0aea1e4c7990f3e1e2c3c485ad0b3213b449082ef0d861b3436386e90cde1bec2e5843f11f1090e010813d001a09c4145824307920fac46483f3041a23ec149815308490fce1e4828b027a090c1f943f9917a214a1f5c9b307e50f26121813d0b9209c4145835102a623ec3c7878b06c60cd41fc828c84870914006827105160c341f58211051a289412181eb0b160f22121c2a904850fae09e800d04e20a2c1f5860d07560b440ff87b906c62bb21f5c271051604f41f582910a72174c168840707f5174e40487d3124213b4114859d11de1b0a1f5c13d069e0af41fd85410ba50cb62a08b948043003400383eb04e20a2c009874309ee170c01082910a6e0aac196856687f71f343dc854113350cb60108271001a001c1f580130e2a054c17483fa80430a2c138800d000e0fac009871502a623ec3a1835b027a0cb4010878f0e321084146879f03da2e12010c28b04e200340108211051a1c641868271001a001c1f5801309ee008410881eb0e860a2c14682bd0e2a054c196813d0e220c3411e86dd101100861458271001a0cb4010860d83da0a3438c81ff0f790086196800d000e0fac3a1835b027a00843de860909b32e144044021801a001c1f58539051609c43a1835b027a0d3c38c842106ea0084467448d970a1f8a010c1c3011e008449084238a0a0ee441e40218d8622640108b8b0f990086366866f0d862e343f18b7f0b5a0082196c00d000e0fac009828b04e21c540a988fb0e8613dc09e832d07e60ba4304878904221c421f9c5c907e60fe60f6885687e70d6c138828d066b0af45bd432d827a003400383eb002614e414582710e2a054c47d874306b613dc186832d066a07ac582824312e22e541eecb8f075707fc3e64335801a001c1f5813d0a721d0c1ad81ed17290cb6006800707d61d0c1ad804085d70cd42bd832c8083108444084f5051609c4186804109b20a2614681eb05520baa020c007001a0fac138828b069e04f430482e908420c34040807f070a27543a185ab07e610041fc8777011e13d4007815f051202740f581790446010454687b886af1aa43628b008303016423982510c5a04ba020c0bd0a820b4402086730cee19c433a86a90dee183430e86850e12172c128856f072a00fc51a859b0ac217ac0c084cf091a29c42718ae108e20eac4084041955e166c211854105a20cbc19a804114061efc48884110ac20e9c1ee835709fa1ae436188991505244602082d1140610442b087bf15c2185c30f849f05f22a745758a548f7f05fc0c48adf0729182630481ff069e04f41748609013e14e42e9c5d312221e343d3831d08861f723c6c66b109e215437d8930813f0a2c138829303be027a3bbc28d09b3077c26c460988422204174813d0f1e1e2c44081d50a820bbc2d683630b362b5c48e86f50e0219c444c868d0cde142419785e903020e3c4298315014a0a8c16a801f101d0ba613882e9061a13d411e81eb05120d3c0f68881027a027c2a0860885d304f41a7828b110209c418684f5047a07ac0f68211052214e417486098f321fdc4ae44d98c121086138800d0e321e34210402185de02f40bc849d051a07b414885390b962e5c37d86730dbe1c1c3638a6716ee2e441d380210aee108c19880a50bd6062457b44218f7e00341a78007001e09c41458719051a08441f5813d0b92236c0bc80ff0eee22040f682910a721362050c4210141136605e879d0f9620ec26c87e091b7272c26547bf801a09c438c888105160a34108834f038e06fc5cd460985160d3c09e81ed03ca0844106809f05120ba429c87bf11b618223dfc71d0f7e1f0c3de87c717121ee42d6859b06c6257450186c30d9a1b1c2b0855911321a3432b86fb135e0e5412985cb14d2060c2468091115d236e20388030fa616b44ae86cd0d8e19bc37d898d0b9602f424e890b02f10ba629c830d169a0ba43048937066e11841bf89ed0a3918262038b9f1005101e1388b9506b627542d585cd15121bec2c286c717210ba63de87c71712257436686c70cae1b84514856f0e9e155c156c93716f9027e1a7800d000e0fac138828b042208340f281ed027a0a4415e8719055a101c2d6860905560bac04f87c70a82001c174895d00261b1c2e186e114c118261868336880f09c40f681e50522150415e820d0b920c34203843b0a3a118449b8609172a0d6c4ea85ab0b9a2a24381c6fb0b0a1b1c27f460990060ee44b244078a82170c4e3853706b6155c2b785ad0dbe280c36289b887f709c41458291001a001c1f583fb0e850f261fd835285d31f1c2a083c9080e257424e88da855b0844138800d05160a4438c820d144a0af41a7800707d607b409e83fb0e8616b42a083f3055a1c743df87bd0f8e1ee41b1859b12ba280c36186cd0d8e226434686570df626bc1ca82530b96060c246809115c10ab654482ef0fba04fe1dc8b52827b003400383eb055a25d4174813d0f1a212209ec30d04e204f409f8353001a001c1f582ad12ea0a2c174828d03da26cc1a7883f0a7206841ad87a110160b44304895c827f0c34138813d06b20d4c0cb800d000e0fac156897505160ba44d9828d042207940ef81ed069e20fc29c892f1396)) (q (ReplayFast.packedGroup 6 0xc1c5a48adb0dbd1956322875d0a3e048411d8489051711dc1458b4a8c8b19142cc8655107a1c441f4884b0a8215ec48e886d03311c462cc88470cab1a8c3228a9f0f3211cc2bc857b0caa2d3a322c5990b361a8c3a187590c8a16643518743085e1c441e882af1162124c26d893c8e23191424e86a30aea15ec54f8777097212ec3d087110ed11dde54f875d8d461e72322c5990b361a8c3a186450eb31f8c3cb878a8c8b166435187430bce02f42bd87590c8a22c42f8875d109519163ac85990d461d0c2f380bd0c8a1dda3cbc51f110d1dde2bd85a70a3e1dda322c42f08aa17c432247778f421d762a08925062d1d662cc86a30e861d643cf83d1114601245a247598d461d6428f879c8eb3166435188870e871e6c398ca9f10851ba62bb857b08aa1ba422b47238af619a633483148e3311dc21785770af6179c22a86e9817a0edc46a46a38c0a1a8c37487190e46232c420472388ee232c58985a48e33201440588070e2b10bc23b85f10972191422a47118196246a374c6e9144220e44c3883a8dd31a8c51088028dbf2b3419d46b98aee151450846a594760942351c2d103fe01643064699944220e232ac6b10cde0662323c9631451191652e83fd0bc118b655084908c1b15ec32a82528c1315ec51883968c0b15d4123c57b151104c612381308ba717042ef45c5898e12cc26186a28b3f21142f3883e8b3b0c1c19d44d98a3e229221fc5f1130910662b682e585ca1b7a055c0ab09b220da20ac30706a510262f985da87d317c42d243e78c9618d21aec2d514d90b4e16a8396837f06fc3ac42bb842e117a151c993123902ae055843f100102ae2d685410b9a1c0434680ab0f5a0b2c16989270fb502ae15183e905a61f6c2a084150832220c3f785b30b9a1bd433883e705a61f6c1f482a311061fbc1ae85b305ee15042e686f50cf60d1c1a486fb0d8e09f418882bb101a1cc42768b110b3a13f4374802303b202ac105c0010c8e082a1f4c2bb0f2d0f9e41989a507c3088c1f942d385a6102441942d385761e5c15183e907ce0f842cf82d311061eb42a482cb15a9109616584248b3f16b42a085cd0dea226420489fd1065159e1618abe8547159c3f787c506c20a8a2b3c56706b60d8c3ed8307081220cc2cc855d0a82247459486f48acf0a8c3e2440985761e5c11d851f13790a8e15187db0a8216b415d8797082a106448e86f5113201dc419823b13490a8e2d686310b3616b437a87010ce22264346866f0de617a4493899110a60a8c16a801f101a1cc420483910df21bcc052817f0ac7075c42c453181e601c40bb451796a20d52246c22913cd0f762e2831c85bb03a448042bb905e0aec3e283dd0fb60bbc16e85f1106e105e2d68a8887bb0aec3e282dd101a1cc420a8409082e20ac15783dd104e1d7441785f10bee20dc53b880087bb105420b847f13910aee21f880105a2091415d84d9106e12341ee87da891b25c42d6848c89b3136416e42bb85ba0aec41b84d98be220ba15dc43f10020aec56987da87bb150413b42bb882a105c4b882bb07b91236480803503da105420c821d1302077c0f28a1888bf03b4194443f85ba17dc41744258a92228216ec2dd105d108e1dc8a86884303a419444078c0a150c35243f786022b121f9c2f710250f9607b890087bb084410c8698866b25c4552890085cb1b144b042dd930a20aa15dcb3b105509de493823790c624720b4c4c9096a004a04dc30d05ca170404d823707c20fa440085f30bb617742aa827105be0d640b483a4846f003411b85c10792201a11bc5f305b9026e17282370b820f24186809b0bbe1324417833509ee09dc29b82bb06a5026e2e083c9105e026a1e4c5f10982177215dc2b90acd026e04d8335061a170427b85970a7201041e4409b80821704460830d16de13242f885df0a720ff41e48597057611542cf848501350f2646083c9085e0aee423855d05760b2c3d942bb8ade1b7c36283dd057625843d743dd92c21f1a1e4c8430aba1f2458682bb0f610cd602085c1002612d42aa85de865b0bbc174cb47040a2432172c2e905ca202a174c237109623043e7883700821edc1c482a910150b9641b800d11e20b7617288cf05b90aee2a2856f0dbe1b145a342a9968e1b1c370854505962242145c88708c10a2623d8460848717e455c423789ea08dc28f85190a2e0c342d38b730486117c2cb85c307ee10ec04087f8848713d411b8530813f0e3c43188e280830c3401088810c12010447587888083008430482e90842027c12187b900821ef2121c30d11d501061b180408043090c19a813d04e2090c145802107ba0cb41ad89d50b560d441868289055210041e48292851309c4003828b04861c8c47d802107ba0d3c1f2856305760cb41ad89d50b160c3400781ed05260a24200809d02f203fc4f58137170d0aa615e83f306b600341548179017a0c741fdc84f0df618c2154c92905520cda1f9c7cd0a820fae322892087bb09c41458243065a0d6c186828d0793077c19b432d851609c4121872311f600841f2813d001a158c15d832d066b08444b8432d8b920cd442b83c90a720a4415e832d15da202219ac1ed051a0cd41ee860c8793172442b8b9509b10aee1ba82ba848700841f2813d069e0034138828b04861c644d98291051a272c29c81ed0422158c15d835b119e) (q (ReplayFast.packedGroup 6 0x13d4186c30d1125106629c84188cbb19cc38386f90de617a408182230aae197236ccae1158e17a2369c5ed0bd616dc5704675832e056a2afc1e10db108a6114855f0b0224d22afc55d00ee08a4369855e8bc7105c42542298cea1c2433b86190452178c03b492f815207e248cc3630aba17b4386870b0cf2186448c430f8b82037418781550c560d6413a826f125e05bc0b98073096a00424b1c30f02aa2d64008493d81be03b434e48c981b20fe61fc839090cf0c042e088c9064502e60fd80b910ce287a434c0d910a5146e434861a8a2b145428d84eb044613f459686f2925f06441c249298602224a417c1550c56163405d459d86c60d843e84087886e20ba042cb2f00721162025c0490096021404387f90b3a0e0a463c4a9118e1c0430d419f9082201c47785a71252067c1e8491185fe25ea36fc5f912a10cf616886dc833f23bc089819f12521b7c4728969067a0cec2ce835b0b2a04a423485b9099e17ac386868d122124a60898758924b0bfc08980990eb22c241d8c0df01da0ec248dc26303d5231e346866f0a3122260fb88e7143d1b7e089875916120ec22e2c43d1112171422b45198dbe146417a8a9a8dbf29e44618391118e0e5a04cc1130286050404c86de8b8b17143be430b8b2a0c2c4af491183420d6c1c8490f841a096c16c82e1011924361078217002923f607388fc8bf717ec324822e91fb037400a48fb841e085c36a48f1841e085c37545e38afa178c28548ef88fe2102292c4a90a4923ae183859d13e20ce246ac6630d522732467c47f107123360058155137e0232465c2190029232606f80ed0d691b0607386c0918f0b3c31a48c3834a06b4301451996be0f761ee831489e717042ed443b8a32146c279843a88f308ec5b9851f08f122f60ff8922916f037407386e48a4b03642d686db0b0e26220c2c1850a4922961928217165d22262de8ac2901b03dc47e419f822e067c15b400f801e2032440c83708260c8c439c0f30d79216607280f90d6920de01387c8905f055405d46e98aa20a52322c3f10c890f3e11d833c827307240db808c804f009c09c83cf0b4a11ec37446058b361f921e7c1390ec216942438840804f009c09c85f70c0a0f3c415882f10651f6e2cc884a8c0b04e401385f70c0a2104374c47f0ec5181601386e90be617dc2d3851f1092181438885f702261d644728937067a0c2c1cd89688c0b04e4302874a8e4700b459746e98be6211454f87228af715043fb45798ed21f6c3c344938af215dc27e88cd089502460488250804f009c419860d0272124c23f8a9f0e2218342cd878b0b3615ec0ff86050fca1ba43ee890d02ed20ce2cc859b0fc51e4e2cd87d28e23166c3f0460d8b361f7a249c59b0ea1009e249802689bb017c4b481430e2200d412d4493892618343c98257890e2a7c08985a70b4a0f444af846d0b2a137449b825702891e4e2438a9f105518362498139079e1d8428f87248c130ee44bf44938272124c41b847f02261d64288c5a709ab147c1e844939056147c11d8761153e2dcc23cc5190a36164c19b82b915b505de2bb88b6804f009c249860d090e05dc2d24247926e14444af4177892615d40bb878f048e202a0bbc0270926183424385750af616643c9811302ee212c3cf8741103a20c41e8847912be11b441e859509aa1b6c304893706721e0c0fb82b504821ed4020838282ef009c249860d090e1e4c38c81130aee05dc41987990a820ee44bf88009067009c249860d0f26044c30281768e33044c419888682ef1e840bb81ff085e1c6426d89a68f272114391c6050f35183609c874b0c0a1d9a304c2d10af61c8c18a86090c1a127c252884f01221a2437d849114f21fb43c94493804e04e40e8c5f1130a0fa42438760833f14443ac41778aee15ec41f81ff0772243a013c139004e0f3c415847f170d009e41b884108fe044c2d387590a2224dc19e859d0b2a0c2c2348917033e0e0c26b8081092625a40e880e70286009c0bb483782721d8a419c42f08f22b04288830b126d20be23f811307a21d62415c59910850f3e2cc876482d310bc0b442618b2608ec28c82610615063e0f68922812f05cc0bb818f012e074a185c30b079d1ba625c842f08ea1ba2413c0090022004c35e44c5802200240098014878713141e148138f1a0c52406c23d11590136024804d08d520062ba86308ff30124025833c8ebb1d7439b47ef92c2211a3edc4b50a9e288a3ebc473169d0a2e25c828a823710bc08d846a8f8b08140ff878682d3131c2ef803708aa15441e340ab815605a2020c0ab0081008605580208f7f02ac46147ad815625d23cbc0ab16a904f6055813c869f02ac1a74777815624a23aec0ab10e51d6605589aa8e8702ac53a4737815628aa004c0ab001100460558010810702ac04142d781560b5a009c0ab00250dee055837a8e2302ac46446df8156231a0dcc0ab037118fe055863e8d4702ac467465581562222046c0ab011906d605581b4878703d41e1845c8c8b02ac4e3873700121ad22ecc02d078d00de22a803708ad0a2e22a84570bb21f5a09cc1390b3619143ef847b0fc104e632285990272210c23d8846827319143518121027211ec144879b0a3e08ec5a54139824219143ae851f04760a2c238883b0caa04e409480d30af221ac33686af169d04e611d81390a3e) (ReplayFast.packedGroup 6 0x135c1a9422783560334504416b8f3a03340d58b83024b28241ca412387da1e040928b21024504961ad836306c21f8409482ff1202170431584ab06a5048e1f68161007614440b58473105a20643ce82c50fc20acc0d781a70246172415c82270ac20fd438686790cae0bac092824887eb17a42f6858107ea0c3a15cc7e10f3a1cf440c882d0c2e01e432786510ce229cc22342b3935a0e520b5c78105fe24044b8841314d607840ef81e506762ccc19b88ad020602f43ce82c50b9205ac1c18a1f01020ae434386a90566074c238802f0b4a02ac2ea85d70a6d0ace2e4893f034200bc24e80ab0b7a2daa0b5c5c106b224a42a2816b08c60fac2ef884705661472288c50b0f65048e06880c1024e048c57b82eb11660922285c9e91335135e48080b1095725c4025803503c21ad224dc0f30d39122e46083290646085c10983050d35111e17c89f480f717742e0807a87eb2a8c35343ed8f96006600c8806878b151c570434b8542142a143c5c10bb9006600c883a83cf2ba434341958f0213a40acc4a90a35006600c803b02b204a42dc83610ec6284c51e81af034e1994427882d10321cf442488990df623745228a69093e1b620acc01902b20d6c1b1836706ca05842fc88490fc20c1c0f38ab9066e211c2a082230329079e39e8819105a1e745c181e703de07f4143891d0e021a343378a6f157d0a1e06985470a7a080c3438a6f157e22bc427849f0df6186a101c663120a0c5c24f8a5683cf16b4069822111d2213c0d786fb0c3629a43f68af082c300ec3b14159803200ec3b185f9109205643ce85ad15721eec42341598e7a20644168a768033006441d415785a207fc5ba401d94421e7200cc03b0ec600641ad836306c21f8409483070b820d541a9814904c6055c26b878109d211cc069873d103220b400e862914b604b200ec0d30c7a198c46a81610332088424e84a1094e00742c0858505e60bd42ef85ff0a7214420abc7b3059611cc1b081290b820d6c1b187e1060e1ecc1a980d30e7a206441681570d0e0e5c0d7863502b219b435781e70b820d4c31b85330ba6165c24e844682b30664101822082af198c1028220803300ec3b1873d105a055c00c87f5147a2aa42dc82f10cca06bc0d3867b11320d2452285eb091e187c35f84d282af1e0427488c907221f8434286871132198c0cc82210b0201dc423804703fe1e7200cc47302be17042e481570f660f140ac86870ce61b443148707003105660af80d30e7a20642e486630d5223540cc82210b0e0bcc17a81ed128a0fd41438023091617fc35984aa82af034c165884d0d0a1a1c44c86630d5206642c3891316ba226a00cc7810b820f1439f834b0fc20bbc2848105020e00640d081af07da12d40ab856302b2177a1f6c5c100821cfc40c882d098a258c29183ed0f3a005c4fa401985de1704069873d103220b4565839517060b54291848b096a055c24d86d907ea00643e086b10cde23e2291c5c100821cfc2628963050e08541f6434b8f0217041e2804101a61cfc39e88190b920c1c31f808f00de14a40d081a70ac613144b182870a460fb40f68017042a1e7451683bf0da6191433686af0c02292c2bf834a8c8b0c64581858105e617a42b087aa850f1704020873f098a258c49c807107d90566038828702b1158e25a8b688a530e540968b8302060cec111823b13ce211a288c69f0ab214a20f3c1e7066d135e2e083c500820c1c4e3835502ae191212ec51f047609721f1c58106350f1626485510bbd0d2e57085e8865b17b4187c57f0b6a180214cc01f0df20294049417d818e21f41e2410d91a62642049c38f07221bcc04982990ac500ee01d86df108100ee01d84cb090a067442040db834a036a01dc4cb00760aec3e5403b833e132c4778a9f108e20ec40387e106c61cf4416812105de00ec3fa81018b7227f4411870d05aa0b0c346866f0d020e4418b817d07c500ee0cf87e1100e20ec18884cb11de0d8c01d87810696232408181a1028225a4080810d108100ee54f88470fc200ec19687b28077172404d873f061e00ec00a445f860a037c19242bb91820aec208c8bf00290f8e06c861487bb17e445841938326135a0cec511085e0abc451819d09ae0f8c2598b4081b7185c3018afb07b900ee10a803a8037036c1e088f301b6006a207c8c1117e1bac478845e878b031c54041bd8822103c2f6410d886e04342d384d508d500ee02f80e700e22bf40a3803b037a023416c86e90789189616c8b648997189426587cb01e2201c3ce819f0fc223bc4c487f510ce1ecc1628a2f03f61a1434486710ca6241c08189590285219e4768329113a232a265c19f0fc21e7426588068c4b23bc3128b6284530d8c11446259076201c3ce819f0fc20d8c39f812112321f2c16880b90f6627a443387f50b720bdc311899b071e1a1434586710cf6226430e832f06620d1c1a48a35044a28cc135814d11750426312810893371e04535841311960ca248cc79d0fc2132e1b18b8316e108a61148918850b05bc0b98073050a12542654993885e20121e1c671113226d437c434f8dea173a13ac34f0b2a1634218843307660d4c1e182750011263628383d0931303c447f467586a619d41ac497f87fa15524bac42f009a03c422c8329113a0c8c01c8303075d25962dc89b5120d24d61b18ba08e13))))) (q (q (q (ReplayFast.packedGroup 6 0xfac3e780d308e601641fa815f070a1edc09e88eb0206060409782230c4e18a419b88990d520d6c196807687eb253c3c243eb824210f405683070f6e0fd44b88901006a084407e80af11d50f9e183833c87c3058c431887a82030bc41b0810087630b4453c8491072e0d9c30a4385858a22240fb835b063a0cdc4ad866a80a7014c19583850f121c5c3ca87a10f3e215c2d68541172607d448e82d505861bd4367889913ce01dc1d5c3e7045d0e160298087070a1d9c3e7884b090e07fc4458129060e0eac04c8b7887570c1c05e81ff063a199442786cf0d1218b44f3438580a60e143e683ab16a6178c2a089950f1a110c18e438585a2208c09483070db9081e1688b9280a7021c17f8b87090e1d2c3b3833d0ec90096035820700a6009421a42f9864a02f4175c5410772173437d86ab0d8e2c02105c4730a820ee412f85cd03da1bec44786ab0d8e02f458040d7895e0022062c541077221ec25486fb04be1aac36384fd0b0613c422580d7018a082c2ff88c315590b9637d86ab0d8e298c22542dd83da097a167c8e30a9a274a160c2850a8a0b92030c061028d0a16165886e84e7121c54f40dd81ba1b02136c5f11295098e17f847d02260264584893c83bb0e240ee84870e61098617f8389090e169c02583e910960984422421785fe021c1c484870096169c290821704c324dc04c8247047a065210bc97103da16b410b890084bf0ee42a08a9916ed085e074820f8efe0ee443d86c916ed077617f847d022602640ee88d90761077617f847d022602644af804b11b2065607680df07650616109842082f70b743bf416d8a0e148205bc23b0a3e2a7c23d8289134a10ec05b8261115904c628f8a9f05121952092c929117223fc05980350765048e05e890281771fe417f8895090e0cdc1f4810b0b4e077c12a86e501da00ac0a381b9047e1482056c1fb0a8a0faa04bc097025102ae0558213041e085c34d40ab8f0e0864108869c812f22fc1808323064200d444a83370226077c35e4087810e1e741c4843d00321f2c01d809702da02ac424812303da1d8c5908971065222e419084e90fc204a418280fd0596208c1c888470d0a147c33883e114f902ae0b680870f3a0e2421e80190f9600ec3b18b210329025e1c4843d00321f2c043879d0f66084c01d87631182220c4b8899b0b3a097a043c08703f60e2421e80190f96021c0f68329071210f400c87cb010e07b445c80bd012e21243d98389087a00643e5808703da05b401d8763048a02b40af8a6b170602ac54a81a1024902b65058780812f1ecc1c4843d00321f2c04381ed12e21f840b6803b0ec61cf439f882d0b5a06540af8a8b012e29ac00a89a100e204a4056861b0b9a127429c853102f20a4c14a82a70eed025e1c4803b0ec605b40ca815f0b5a1ecc21e80190f96021c0f689710fc2206439e882d008202ec0944087871210f40b68123109216b404b8389087a048c4248087025200ec3b1816d032a057c2d680190f96206439e882d026229ac48087e101770bdc05d80ad8dea02b4338822507e504c63d98389087a048c4248087025200ec3b1816d032a057c2d680190f96206439e882d03aa08444b887e105ee02b405dc61b0b9a129424f80bb0d0a19c433d8185120d02ee1228b83071d02b617b85ad0dea1c04338867b11321a34483894306d624541a489af0bd229bc0548527091e02b2043c38902da10f409188490b5a021c04bca1f0d0e1bdc4704087871210f400c87cb060200ec3b1816d024621240ca815f0e7e1ecc0208a6b12020c9c3f08219002a055414281a1010e077404b849d02f604c204bc155012e2ce405d80730b1a10e44b141dd871200ec2398762826304c449f40878206021c4204131825a04c44c5862682f710f439f8389024600ec3b1816d109206543d980190f96057c0208a6b06020c9c10c801502aa0a140d08473071200ec3b180d102da10f40918849032a1ecc02080190f960c040af8a6b064e086448085ad04e60bac3d98041002a055405187e1068221241c4803b0ec6206439e873f105a0af416082cf05f21bdc2e5853f03ba05ec1c280810562074c131817283bb1cf4416861703ba196413642f98ce604c422381070c2d09ce1c4803b0ec605b421e81231092065402080190f960c040af8a6b064e086400a89010fc216b4417810304e60bae432839484e704c435486c5088104c6339862902620baa0eec8190e7a20b430b8af70f56111c17c84f103ba19da0b6c389087a00643e583610fea0c041b187e106b625c444a8901066e00d405781df002902ae0b684b501561eb4139829288c71e145458329118205860b0878487eb0c841918413006a0fb610886e4871b0c0451f83208573220c4608a8e856724044b881df14a5098e24a88da82d710dc08b846882c303cc3724123807605841f68123056605ac12f82cb03560ae43f081ab07221a1c32f8685113219ec338824504c61fd42dc82f707e60dac48a89fd148a0d242f58267029e08c426986970c99098e2e0830111fe0c8448680b106b21514131827e84bf06ac15c87e102be1ecc4418ad10426122c3fa82ed060a16e407e802912ce1a143388899065e01dc11188470a3e097a15cc15f0ae2011c3d9884705960e3434386c512e2151459142b386b60d8c1b087e1049304a417f85c10ef6) (ReplayFast.packedGroup 6 0x774087410b82161e14167876a821f212c13b87e28217157416087b70b5a21ec2a089d280ff1d9c3a6854105960b3c13b876502621d42038c471090e1d9c2d6802f85ba0be2011c02f010e008c2f88a42805f01fc043802300e217c409085c9087a1fa44a781f70e0a1304143807b005e0684509407180fe008c043807101cd02e625e85510bc101c61dc836300b211cc168838f07b21a1c3448a730cfa0f6c1eb83a9017201c2073c10b01ce0b4402c81210be2172421e894f0ede130414383c9005e17842de85bf0342280442e855103f61e92085c5f11712016409085c9087a253c3b684c1050e00bc0d0885d03f61a543d140e7824217c42d182ff0a422614007805b0712012c17f835b06c20cdc094850f024902ee2838b8081471e8c1a085c109e601ec5b7854f014502a62608286814712bc377407f810e0744011405387861992027c07f023d008e01187a1009e2884029405d834e28da02ac473077228a402e865080a7008c3d0804f0f9e014c02d87e505a20e3c34486530d0a226433d867110421d14028822700aa04a42dc82f706d60fcc48383490bd6089408285fc80ab089c3c2868b0c3a0b4451a86890ca6014434288990ce220d44108745060202a42a185450f6e04f405d832703da086412582530dca089402a80a313ea2bdc2ff891309a21a7a05dc78501c2058205cc2d1071e1a2432980510cfa1a14338847300b20ee41ed8569083e226c4fa40a98d12194c16880510d16187441a88210ae601c634386c50d0a19c41dc841f09fa16144fa405b85a2283a029c7cf05a20d6c1b0836302521f941808895066e040c111838d06260602027c0230f42014c3b38071010e016c24886890ca61a1c331848705a207fc4cf831d009e02f406c814703821e1202dc48705a21d1c41a88210e8a0d6c1b0836302521f9418383370672088c11f823d021e042c57281b90dca0234328865300b6198c34481470a32039c3c24071810e008c41a88210e8a1e8402985070f9e01c413087e5017204a417b85b905a20e3c34286870d1619c433d88990d8a187451a83f31286241c1a383490bd217ac1128a33091e02a405d85430a8a181a05dc95d0ae6080420f841d0ab502e618080b90f6e22fc191832101da0fb2038c7cf06b60d8c3f280bb12e1008e0118071022a1e2409687950f221c5c2d68541123a1bd438088990d1a19bc2f48391033208842b081a7035e0bcc1048abe825b0d9c1b28541123a1c04346866f0332088417982f504120d744074115822a05643b485ad0a821734380868d071e0b2c0964123868e076c11841158b5a0d8c105878a80e316b4168817f00e200fa048c3a7075a13f2038c02300a6141c01ec54105a216b42e687010d1a29bc37d86c70cae0d941b181f100b209440218a3a804716b4011879505a205fa011c053010e00f438b874b00e202440118ad9012f16b437a870111321a342f489af071e0e442b0818305aa1852011c5ad01b212a436d887b0a3624142c382f305ea1c0437d81ad034a1a1c33786ab071e0c7422582c30046203a048c08700e216b43c482170a821e2c13b87890f221c5c16582c3025a03143b44071890e1e4438b85ad07120d6c1b0836302521e2c183804b06720cdc087810b047e08f434e808d0372005c047805b0c6a051c07680e70f121da439686da807b00f401f405782aa015c0b9403f85a2079c1c7403d85a216b4029808706b60d841b1812900e200fc021803d0e1e1c84243830706720cdc087810b047e08f4341808d0372016c12881470ca2039c37b887b0e2501c61b182d100e21d44048813f0f7102461b187d506c204a41b385ad06020fdc3b7887b0a822c944c1825f07721bec20f841d03da1aac5708123064901c60298087012e0d84094830706ce0d941ad82d10712012c19c8337047e08f4038810f011a023c04888c703de18542528547114d02461d38b5280e30d6c1b08129060e0cdc111836706ca0b442d68757118e01c4252854714d2229c37b80910c2901c61c4804b0eae231c3a481b506b60d840948307066e088c19c82d103de023c046811502a61b8c04880170eae16b437b820311c6173c05e874d093a01c40b840918d0e1944048839683df231c2d683b10d0e1bdc2e787ed093e2b8a04bc36102520c1c1ad85ad0672025c3a781130f91025e0948307066e088c159809705a21d2443d87010cae2714125417f9492227c5284057896212fc4b185c30021014e02980570f42212c11487e480af014c2d680570f161c5c3c887950f3e0d8c03b870d0e0e1a3433786790dee238c43d8769025a1e244c886f90722214c0bf8298825b104c055832106520c0c24d405780a6081c56987e280a7014c0f787170f221e543d0879f0b5a07f43c480d308e6268c252849f065a1c1c4fe807702520d6c1838339020604b402b432d88e6268c25280d3154e0eec101412d86ce0e2c2d7862f0259015e2ae85ad114214f402b8ae30ee1015e0d78057133907f62ae85ad05fe15042e686f50d9e226403b835b164e0cda0f7c05306560cb43a08831103a212c2d682d107c20e143e680d308e601643f489a303fa07bc25282030d0e194453c849114de1a92101c6f70fda080a1c2c2d105fe25c44808a850422077c3da833706b6027a0acc1ab02b10cb602982d10aba208c094830707ce)) (q (ReplayFast.packedGroup 6 0x24941e840dd85fe03740b080e902fe05c43cd417f88f22a7a0bec0270f121f344ab883682f70fdc0b088330c1a255c3c5416182c2011c3cd82630dbd0586415879f04ae1b7a08ac6090c61012e1c480dd07120bfc0258161022a03a40bd817188fe02620b0c2ff02be058206ec2ff1056251c49b847f056a16941c185f907a203720acc38900960c041fb8159022b1dfc3c1811308fe2c242d38099032a04520acc3f706020b440ac816187120584422847f04c22d8a0b0c389009615d443d87010d1a0e4c0d08161022611fc584814112d2169c06f83b3022905862ba897103da083a0acc301048a20ac089893711d6077c19041318262090a0a9c2dd12e1048e17b85b902460fca064c59b0cb900960648024815b0b240564151804e24d2012c3bd004904fe1848b60827b0dcc311412d88ee0672093c00309b9045623f82468223009c399410f801a243a007c309001d04362008578820f11fc38c41018b321232024c0490769037623e811081af03a406e40d18b821022063c30310ed03062c0831681730bd418b409f85e6049a04bc1af05aa0e52049c2cb013d008e2ae8b2505a2031200dc097003602e404380230182031c049847b0d22135428f81010fc5024e23980d307722a9c3148a050ce61a1c3ef836305de2adc429817d020e19b43358829102a1abc42a89550412024a063c0870be2261404380230be2210c3b0851f16cd03062f8894b016e030205cc507010e006c04b83b907a2031c55386870ce61b4405c80d701a211ec08040d787722a9c38386290da217c44fe81290152035a080c3b9154e19cc06988530a1219b408186af08d6109c3eb40d781a611cc3b7855d10f206ac09984f307a61062068c4ed105220543ef892713ce043428482d50456082411640b9812e0ee4043801b018e2a9c38386d1024217c401189850d42141c4fe89e70252088c27985c1060e0cec45680b913e5031e0e88086812f006c04b80870be2008c55c80c1930a210a04bc01b010e17c44c28096817314b427c40978046021c2f887c90aba0b043d88ad113d202e42c783050bb6177435e854f01ad014e1b1805310a501c623983b9160213f406080d114f5015e2d68541123a1bd444c8a490e021d0440e87e306c6008606d8096803701c400d812906c216e401180870042048408787cf147a199444c89fd109602dc09687e48043008c04380210e8a20d43b387cf090e040454f884a80430d842dc8023048a021c2a080c50b9a1bd4380867b11321a3433789af071e0e440c182d5024a21ac17880c701b20d240d8848f02a218cc321401b80e2008c0438057024204543a28821106a1f3c09e8021109602dc3f2812d0afa15fc2da85b705de034c23983b90fae006c35386b10d5a19c4337885506620c6427e810503ea101a096c0230a3e021c17780d3106a20843a28473077204b42f485eb0aae133c09f89f902a6197442241538cc61aa427d413f8a2a0a2423083570cb9008609e883510421d14011855d05521edc01087e5027e054c09685ec82a715fc28384cf13f621141e887d708da297c353413f906a20843a2812d00ed00862ae850701a61d1c41a88210e8a11cc4fd88450b4e0d0c3c28021025a01dc2f685ab099e0c3c31f816b0d4e1b9436789e30446279a096c3b908e6034c38687070cde1aa436287d7025a2c0209ec83510421d14011835b06c61f941838337044608ec42589e70dae1b4433786a90d8a11cc3eb8961025b161c27d411580ae043e08a85410b5a008c043891d0dea1c0437d88990d1a19bc33e86ab1492043c090836306ca0d9c09680b70f720ee42f7412d8e8220743e68221033208240fa81278e5a2afc02e82d2822b042c01140578046021c08a8745104220d43b387cf090e2a7c42582a90f6e049c02b812d0f09015e01088b70382051c02f80570dc904b606c80db0d621c3403b85810afe16d42db8317109e1a241c7839105aa0b0c0d288af077e129c22540db8d1a19bc1c7839105aa0b0c06d41278046021c1b187e504ae211208ac02302160452092c74f04e61f3208ac5410b5a008c043891d0dea22645248115153e11c4243847b0e721d3c05b85250ea20d8c04b41158b5a150448e86f51132292437d86ab0046021c3b287410f9a045404b83630fc6047e12b8842822b12a436d80d90b0e0ee4225410b848a03162ae85410b5a247458e8b93152e1bd416a82c308161b3c44c89e70bd2010c0eb8363075501c60388023018a008c084810b02520d842dc86310dea1c0437d88990d1a19f4087c5e9071e0e442b5847307720bac09383da821304a42dc855d13fa1c34383870b0d1a1bdc30e8967050a18c43db821308c5031606281090217212c4fd8a9e82130c042d6802f88e600ba062c8830aba042c0af89cf084a133415c40718046021c038812902120d842dc8023062209140438115090e2a7c42588310e8220740ee8541021e247416180c5012d04561b085b900460c4412287670e1e1d5c3ad807f0dea025c44c8a45018904264fe870b0c321c1c2ae85b90046021c276891f05fa010c2dc89fd0e0e1bdc03f870b0c3221e420684ed0d8a1c3433c868d06c20ee44b085010a8207b4422842104ae1e1441183910fca0b0c0d289070212230a03fc6310ecd01c6180888300e201fc1fb8a9f0712042c4258b1f0a82) (q (ReplayFast.packedGroup 6 0x424318827715ae1bd416180d68047006c41f83890262008c41e40538042014c01787c7107e1e642d681fb0a821ebc09f85890efa2aac0b1405380a615dc017883f0f32150432384fe80a7006c41f8799007f15040b08a28807300bc41c402d80720eba010c021005a00fc08a8125004e0e2401d805300ae13641f4884b01161f9401383890076040c21e80eb0976167a081c55d06c61d1441088350f0a036c36b870d10f217b41e584cf055e2112045c027071200ec12b826d1089015e016803f022a04940108027071200ec02b8103011609b43d0408b83fe0e24013803b111604a4168808b0fca17c425c82868207009c1c4803b10c217c40814057805a041c01f4021805a00fc08a8125004e008426c810b00ae045401f84d9004e0e2408f803a8217009c08541078712014c2838b86804300b401f811502a2049401381530f2a1c5c3c885410f3e2474380810702e20082083c1070f35054e07f812482a300b401f8115024a009c01141258712054401d81250f9e0e240a8803b0e2a1f220a8c5990b3620dc3e681070f7104960a88245018a04920a8c78902a22b4c3dc415197122e4c3e681070f91045601f8115004e006c1c4803b04da20fc0a9827302a1054e013801b071200ec136883f107a054c12280c482a7009c00d8389007609b441f81518f3203fe0ff80fe822b00b4073c02f0f8d014e23f8487106e00ea01fc02d00a61d9c0a9803f0e961d3c013801b0ebe0fa408a40458b5a10bc0228151093a0d3a029c03f02a6039a022c5ad004e10bc2f380bd00a500fe3a78153007e1d9c3b1802700361d7c2f884b9008903fe2d68a890a821614151403f81fe00fc3a7835b06c21d4c183833704460b442a08ae502c32bac48e41538e9e009c00d8b350ebd03763d685de808b17742f0858d142e0ff422a402d81ba01141c4815302c200b40bd803b0b3620cc26c878a82f71214078826d0e8e1e844cc817a805b12141c485c9005a2d8a0bdc45702f6051c270894a82f7017c597417186c61e2c06284d90fc5058606e8153090a01141c48245005a132c4ba860c805b12140788861005a0c8a0acc54503f61a1c344868b0d8a194c30e850504a60f542b9402d8b2a115c22c8b2f09c200b40a34153805e03740228153081e1e620a9c3890fba166c01d813f04da20fa09fcad30fb90376022802f0ebe03743a5813f166a0374073c0e70e95037606e80ff95a61d42022c0ff008a00bc1c4815312221e6441f817f04da20f42cc819e82a70bfc01780ff008a25ec3cc817f018a20f207fc045005e1d7c3a580ff027f1d9c0258115825a1d8207fc74b166a039e0628a9f0ec903162cc80c4808b039c01780ff008a09b4488883d107211fc4924045805e011407380ff107e040e4258107108903fe12283890a0e166401d8487170d039e01780450ebe03763b3804b0ec501fe0f28858809712041f440458096011401789110b5a0bfc41e82d1164a15042ab89830b9a25c438086fb03da195c3638b7709fe0f54275824d04460ab2025c045005e1d7c3b2876305a216b42e482ff09022c942a087eb00fe155c2ac85610836107420f86f50e0219ec346804b064a0214217876080971d6c3ab870f05fe0e2407b80f901ca1d24371823d161213d400783370a3a10bc1ad84650b2e0e4c0d081a509c622bc24e87970b861d4c09f814f03da26541a4404585fe0cf201ec04500861432017c02f004e006a017c03d0096048400d85990b361f343dc802f016e1f2a017c03d0f9600f43c4801b0b3600bc073804a814705541a680ff006a1ff2043c5f1014500f6043803c81af0174338867b0c96048a01ec03d005e006c2cd88330c1a1e2c28f86910fc1021e17f803d005e012c090801b0b32021c06b80dd02be2404081879d0a3e08ec54f8a270ca9040e3cf88c11509037642380470f39035e3cd882b001e220402340878be210fc2d1879b0a3e20aa038c38906b60d84124405b86b60d8c2ce877b0602170445c88ff06a600d4058855e807b016c01e8711010d00f60258245062200bc00d859b01cd00be02581210712006c01385990b3600bc3dc87cd007a1e2455c80b70bf101562a0847308461294038403d807a012c168801b0b32009c01787cf0aee11cc02c8541077213f421686cd0d961b1c20f868d0c421b841ca83d70ade069c2b083cc807b006c013802f00961f0c2cc803d0f9d00be00d859b071200bc419860d00aa1e2c28f8ab90e4a17e202ac02f0036166c3f282d100aa16741c786870dee200202ac04b003615d42cd802f0fca0f843b783010646104c54680bd03da0152017c01b0aea012c1c4805b005e04c410587a0805f0bfc00d8575009600bc3ed405b8096016c02582d105fe0d6c19c83370206088c48080bd0301012e00d80270096035c41b843f0f95035e02581530036166c06b860d08fe0fa43f040d782a60584025c1530036166c2cc80270aea0e2402587cf0f721f3441b817d022611fc1688b0901ae16541858b630b4a26ec23440d7928e02641ad80d70eda24cc43d404b8036166c2bb857500961f942a081148097054c00d859b0b320e24025817b01b9012e0a9801b0b320b440b88159009505c616882ff06b617944a38b251089054e3b08153087e1d8a0a9c01b004e1d3c2cd87510ece15d40a9416184da2104089847f0eb2) (ReplayFast.packedGroup 6 0x136026802f08ee014c04987ca809b17040908301005e11dc2178929009a016c03f808480b711dc217804d060217044b8832715ea216438483d0805f00bc41d4051807210fc011404985ee16e409e82d100b2249c34286890d160564338867b0ca6187448389150692014440b8a35125d00e601c8022807f07fc4a088bc8073210402580388033008c01083610252170401f805b0092006423b842f013604b200cc38901ce009c21f801880930d6c1b181210fbe17041838339016a0d5201fc03f00b60d941b1835b00e211dc029807b00ba0122029c42f009a17042638169010d01262e08477085e026c04985c108ee10bc04d878b0f0e0c1c02989d511260d541e88513122e0cfc0b5811912560122049c2d10125026e2f8828a8127016427481ff10b9017623b842f009a170413e805d098e021e04985df15920c3427b897e80bb10bc23b820505962dd43b487130eea1de43b78059015a28a4183809b0f0619442e2805d0cc602f44f2407b818a021c3e540718712039c0138019003617c4054879902ae1df202dc07100b500fe1b080ab018200fc42085f1097201ea01fc837007d0306055883700360302062c7890f9601642f8809b015206ac3b640c184fa20e43cd87c913de0b145ba877f115217c442040ab86c601c43ef409f840a022a04dc1fb0205025e575881a812303e40728014808f009c00c4045905600fe00d88388047008c022803f07120f74422403f808a03243d0803f0046008404d820903ea011c09487a10b720d842408745104220d454f80ab10961c34346866f1046025c5268566808f011401f802301921e8404d82050f6e1204010804701221f943a3809f0f0a12ec0208093085e211204fc1ab01960fe2048c4810e8a208441a80c50f0a06ac06580db07221c3434380ab0cc60302023c09b040a1edc10484810e8a208441a874700420d6c1b1836706ca02443f28785008e0c1c065884b066e088c58786d70d1a19bc04f83168137008404d812906c216e44918665113202ae2408a9f00ee212a04dc4810e8e04243f280d70f0a2114217809b0155035e1b180d6821312041838a9f10960aa43db80c50f0a032c06b831d06b6199419b81078d9e088c58740c9807e011401180c91091024e0498456819307fc0108481108a10bc1688a2916ea19443c286630d8a12ec4eb40c589761d1c064804107020dfc05581b5011a10cc03786e501ea05e2048c35b06c2032409440458046042423b842f009a00fc010804502420e24048805707a203fc3c584d50b4217e43c584d50e421f543ec85ad004e150408b8125123a08240fa86f50e0222643378107018a17a43b78557167e02aa083c36706ca2afa048c023021211dc01f80ff0122014c1e88a9f0f39024601f8117004600fc084809101fe11dc2d6802700421c9c2f584cf055e0f4454f87170f221f140838769037a0312048c0ff004211dc08b81f504120242084c8410212047c01140c583ea08240d580cb07221a1c33186f7062e24743f684a305ea152a048c36506ce16b40138541018a247437a87010df6226433786c7149202440928abf0e822a7c38b412585aa107c3f5411f89021e6c54f80c51085045e2a08115923a1c0c40940c984ea0322071c0e301ea0052084c0ff007d035e0d580cb11ce0e4201fc0230042048401f87cf021211dc06b805707a2045454f87a0822b00840908023021200fc3e780d700ae0f443f283890c0a11dc5b1802100b20d8c23b842f15e61e1416881ab072a1a1434481590ca61edc514825103da088c08581290602268407c80e50dca13d44d8410b913219c44b240d788ee10bc1c482ff07ba2bcc3c2810b0f42035c452410b80b20b440d589c510b9042601f884481af230406b4103858a217206bc89d01f21b92064c041015502de01b8b14815712ec455809388aa00dc07183ae807f008c0108389007e024c055847716c6048402b83d108ee10bc54f87890f161504579810315ad02ae01f8023018a21043cd84810e61024e01f80230042024c1c480c507ba10bc23b85ad0242032405b878901ae0d6c0558af3155a040e0d5876881570bfc19180e5015625c206bc8b108ee169c17f842f112a0cdc08b823d11ca1a7415784db006d032621784770f3e0f443e688a3055e0bfc4588117099e229426d854101f22b2448e86bb076e1bd437d811d11321b1c1ad84fd0aee26ba049c03f0046031442187c905fe1e6c4bc8046807f00840118389019200fc23b8b6308ee10bc0498ad30f722bcc3b7403f9082024c2408ad3007e1ee43b781ed15dd032601082070046032423b809301ae1db43e6810303f61e8c3e58107885e013425d88ab159200dc07183af078e0bec020812a820700fc01040d78042271401f40c9804603243e483e50efd032601080938a8208dc0b1405788ee046a029c477085e2d0a011c02102420e2401180270032006c39a8825102220fc07f8799018a20f428f80530fba0d8c41c847b00ae214c4c880bf019e07d42ff854104ee2b5c161805c80af16b401386650cc622641af80c880a7009c1c480b70031008e02b87cb00a60e2401185990b3600bc41e81310fb9008e011805281171534573405780a6008c2cc803908f62a7c017883c80470914010801b0f8e1cd4412883f0b5a150401187dd06c6024c3d788830252)))) (q (q (ReplayFast.packedGroup 6 0x1e42ee85e10b1e035c29c89790ec620ec164812f956a257203cc849098e20ec26484b5098a17cc00987cb0b7a176c29c815f0a161ecc01f82c902e207b42d2895d0d9a195c420847f00f21d8a092c0130f9603b42084105913a00544868896810704cc09781a9131d0076092801c80ab0fcc4838231020a293a00ec3090b2d006e20f83cc8027009c42480551076004c00d85ba8027015441d802700360154424883b00da1d8c0698807077211cc00e813109da020c24e844d0d5a21540a185010a7207b410280d10f660b7c4d480a9052a0a3c2df85bd08060ac4009408381d604a417885e10bba14e42de8961005e1b341c387b280db2544420405580322c4c02a402f80da020c4a485dd002a15440174055887a01542d240518e7a20b440c805082e30ca4190830314d501462bd805082d71ef44c387ca82d311dc44384d51145039e08080a7036e0542001c00301cd0406001810082c7000c3ae40db8006036a038c00300e102ae00180aa805b000c01640a78006029a05bc003016d04e6001813882c3000c42c415d80061efa0acc0030e85055e00186b482a7000c39b415180060b5a064c00307650236001837a801b000c351400b811a000e001800b001a032400a40238a0e008a026c507009903764b980dc829b097406e414796120372007c00f01b9050e28387ee82830f3c06e413f89b2037209eca9f01b904c655c80dc825b08fc06e412b847a0372092c4f501b9048611d80dc823f147c06e411b8a3a0372064c73b0032261c3954013802609ea058c0b10191007e33d88990cde21ac00f8314823316cc47040dd9526037208bc5b9010d043e43882050a8a2762085c3750829042637f86cb1275040e10a862482030e941d082e30d4503ae2e085f30bb9008618088ff11720de449680210a2d01a632880690d8a1ae2074c283054e09e2073c3a507420df43df40df869221fc2e640dd8032202206dc0ab02e9035e2c78ac481131bdc36281fb011102fe2a084fc817302fc05c40c9892e25da053c3a5073e072435140a5919e169204cc969160d007e03e801f122a0d242f4852703b2029c0fc408780fa007c1b6890707e624542f480a503ae0b9a008c30501ca2292004c3f10026002400883af0766115203dc36d0215019625485cb0dfe0334357844c809f0c8c0228320807700ec0648803090a03c402789850bce10bc25b84e108b2176403d404f8076035c40580990fa60324401848501e21cac56c85410dea1bec36786c71296013c40484ed02022b744cc878e809f121407884d9009e0edc5bb81ed08be0c9404385950e45013e078899708ba1164270843300f60504015804f00c902660648803090a03c417f8099100900ee064880301e200ea06bc0c9100603c4136803a8193035c01d80db0192202a06dc0d70076121c1dc87290ff616b412f854115b207b437a86fb064a223c22f867b11321b1c176830106061e4c3e986d512c213f453f87e706da005c40484f1148a0d1c1a48a9f0f1e07ec21081f9029a1dca01dc03b100a1e4c23f82ff0131035e06f80ed0daa0c0c06b803b0b3220143c98809047a24da06bc0e90ee602f41dc80c9101612a430d854105c903262f889851009031617b86810cf20cbc1a38223123503061b88349030e17aa05ac2b504b502ae3a1826f16d9011e2f8804680470bfc0118a0c80fb0dbc1a3829f0bd101b62f085dd0b7e1eb2022c06b0f7a07b402280bd00da11dc402406d953e2024036880b00e715044c0878d07c501b61f4812d100901163c7806b0f7a00d40f6821b043e0e640f081e503c601b4075804100fa16ac05585bd0b7e1eb426386b70bc201cc2f88291144a0574022817481571f9c1788a89101501f63f382f10b2e221422780dd101616cc544406d8f7a03ec01380bd063a01b440585410f1901b6136803a80d700d405e81ed01e20c7c07280f701561b543b981d5042207840f280c5093a1144227806d00d6130c25986b70b7a165a035c7a90fce1e3c52c85450eaa1ca43ff87fb101616cc06085d1034606a437a87010df619c433086570d8e09fc140892104ca01ac03e8a1b00b21934119406d8daa1cac24a8675016a17043cb8b6280d3193c32886710cbe250c1b580690502185c036806b088d03160f680f1015600d407286d50422077c0f287a90f1e29642a28755156a24842828809076e03142ab856f15661b9a062c51d08c211dc56440c18a9a16cc2e887010c821984034885b04ca0afc13f40b58b8619d2055c0e511f502a62dd85da813b1b3c44c8b0f10f201dc51c822307960d6c267846681370bbc36d4093846a043a044c54d1261021e5ad814280ff07ec3c7407b81e2120c0a34071839604e401d405d88ee221c26a811a80b72374436886a80ab20ec029c477108101462a08473077216c427e857d0b0618c44848054809b0f44237404b840a2572024c2ef05e21f42011c0230481011604e81d280871a643cd403f96421e7201ccabd089500be2df80108043170c010402385fe283404482b5140e225200cc02f0032008c025812d007100be0178019004617c44c28ab9008900862978358803300640118039087e1e7200cc021007200640118051009a04a402182d100b200fc3e54043805e11dc40682d100b213a41ca86890ca60944021896b03da206402489710fc1) (q (ReplayFast.packedGroup 6 0x64411c8071001504de0898947028216544c6895e8243049415b8121086e263423f895e8267044401d41258222048e00c8804822f0bc446b411180f201b42d240c988660322001c04d00060444055815d073d0036036800c821302a4084411581461772074c301073e0e840ae86ed031a170c1a888b9118203a2088c08d015a000a087c39f074202ac0ae410981120d12082c0c31071040e05580ad001503ee00c8802801b04041cf80ad001900ae015885081e300ac0e240ed80561a3a071c02b07bd037e015860281bb02b404640478be6011a06dc16b0f91035e338822307e61fca06ac15f01f5033e07080f3018200644f486d4818300643d4402b805603042d240cb80c21692062c04d018701a42d240c180d220a205fc0830bb902ee1b6812281731504084407d8b7201f2059c5b90181012e2a2804a80e30204038400189ce0002056c1cf000102ae0dd8000815312bc00040a7895a0002051c4df000102860e68000812311d4000408f896e0002044c4bd0001021e25d8000810b130400040838972000203cc487000101b62fb800080d311ec000406189020002029c1c7000101362fa8000808309b400040338b4600be2f88000805700042fb80190ffd004e1b680c480030184000879d01fe004a00fc1ff1639005e4ca802e802b0b8416c800a800b0ee42258583017d00060008781002600143fa85b3009a091413e88190e7a005c3e582f10db620ec01586f50e020054367866f06da0dbc435892301960354061876303ea17ec587813e802b0bc401385b30dea007c380400580c2001400c880706ea0c1c06e8b4d044625f40154005802a00043c087e1000a1d8c0658853109e1bec015cad9002500160098019100e013416f80a7036e04e40e4839b04de16b41a883fb009a09bc00c880705de00043c082df10d2214c18a883b017a07b431288d1006600140ad892b0932116a00ac019100e0134000878105be004c40c873d073a0d6c1ba800d0b5a1f84047809b1076005405e80cb0ec6121402940158b5a009c42981110cca213c44c86fb0bd617a425185cd03120f12000c04d0032201c16f815f00021fd400a802b07390056026804102b202ac0aa816702060052000c0610026000433d86f500da199a000c01300d21d8c40c873d00da199c37a87010ce21b3c44c866f017221ac49180cf03ea000432681f503da0bc4013804d0032201c16f824504fa206439e8a45022e08bc3f08b0f029901b62a0801280d3013400c880702be0b7c009890b030a06fc3e5835b00561fd42d982f100d202f447e886b041a1994427867b0df60d1c4f0866680d30bc400985b306b6013413e88190e7a01a4037808d0fc201b424e81730292065c06f8349001614e433f82b1109e063c147406d85e216cc01388dd00b619a437a86710cf62264043406985e216cc0bc816f093a05244ed88dc809b0134030c0170f95014e0e4806080a315241028114809b1ecc02680130a921fdc087404d840a004c2a4878c807f16b412f402b8f0200340e1837906ee0104037803f009a05bc466834d002a1ff44e5802b0141013601f849d0f020104009800d011e0dd43f0835b0b9229ac07187cb107626dc02688750802154a026c2ef017a004c2d6859b10321cf40f6803506320054332866d109e02bc059867111321abc37d8331135e17a42e581891082133c1e2846908e2292a01fc781001a01bc02081c302f2036c53588fd01c6028a017c60b0635005e0178763007e0c8419480ed002d00fe0178763007e20ec45f801303da013400b8015158a0c8c4f48781017a1ecc254854d0772141436586c70d5e1bec532844a809b07b40178763002603b41918301025216cc0178763007e20ec12f8012807f22fc078848506460ca42ca8303005a1162017c02f10760144009402f807e0134056802e809b1e744608104807f00fc017c7b3009a27a4017404d8606005c0488a40807f014c09e879d0592016400980890ca2206a017c05301220c94042842f1081005e18183050029004e0098019100d004e42485f300da21242f985a5007e1e043b1805310760334238802f093a004c3e588490be60e242d18017023e13b41dc844d0d5a21544b085010a7207b44b680a8802f21242f980130f961d8c029883b08e200bc24e803f0f022064416879d009a01a419088b912e2163c18281290fc2176c07e8539002e016406683b9089a124c35386b10d5a19c43098855128607c404140698ec6014c244879d009a016401f878110760334238802f093a07b401a80fd015e02cc1dc844d0d4e1ab444c861110aa0f6c1eb81770a0225742b483cb0afa2234237404d805e00fc1f780130f9621242f983230652163c18183050bb62dbc00a82190aa900be01f878100261f2c42485f30e7a206441680eb0bba1784094858f0b1a16fc2de88f50a720c8c190802f017a07b43d980790fc202ec3b1804d113a24343ce8059059201a440d404d806a17cc2d280fd10be02bc08f825909120e940c9804c817721242f9806c80f3212400987cb0be617742c785a5064601e415d81370176051c09240799092004c3e585f30bba163c19088f50b7a00bc2d2803f00f2230412a890d020a0adc244407986420c8c01a85f310be087419a81df116222b201fc0130f9621242f9815f007e05c428581ed0f66) (ReplayFast.packedGroup 6 0x4400386d4802b00bc07d80450e36202c01486dd02220af457f4007800e236408e819b002a024c09a80d500c60204037816f0705004650a871b101600bc07d803b00121524023878f027a016459b80110daa2ac42d6891d013a1bd202cc0470f1e00bc07d803b00ba2012023c00902e204dc38d880b15b2016404b402f80d2201401787bd087a01e402380c280f311cc069880b0b5a0baa034c0050ea900be01781ed0132028c09e8069024500be09b80a1013201fc098813d11820c84238807906021f9c1dc863b005e202a03fc13700121e3c0b8807f0105028e09b878f01460022050c329026e00240f680a10f1e028e0b880838a8a04ba03cc08300f21b52038c36d00e10286191830511f50266004854512c2285436386fb0b4a00bc48e880a811f057c07e407582be01d2007c175001d0216042800e811706cc007406f80de003a043c0f5001d020e079800e80f7070c007407981c2003a035c4c9001d0046219801080bf006458b404f82f2003a025c3f30e5e21a2005c347069209ac0a7800a8057099c134802a807f020c084402d807e00b2020c061010602fa01fc01d0f3500b600c878e8017038c32d40058082006403c894d007e01e4027809f009601b42d480e702520014045811e800b01b407381290a82199c37d86c70d5602840168005001e058c005400581b212a4002404b809e027c00c804b0fa6017c032c0ff0f1d012e00c8ad90e0219bc3d3878f0df6150403c802d0d8e258409e403f809600b4027809f040a00fa025c0190096202a027c019026500b60168019009e2c5c052405382aa0e92027c02d0032013c405802f10c1013e0278485103d013e016804b80da254a016c019005a200c00c803b0f7a16b42a08ad90dea1bec37e86cf11321b1c30e80ff003200ec3de80270e521e3c09f855d09da28e403b8b470122062c078402d80da02940368860800302c400040178952036400b402380a6003a00ec06d0185006e42a804a801f0484007400d82aa0032007c0190ee5002e005816b0131002600485a5001201e4007801d0186168c016801b00461d843cd884502da028a016c0d706520c8c0a18b0a804716b40048061020a01e423880d7018615043b083b900ca1dfc2098872801f002406185a500f21f7c00e8009018624040b9800e803b002400c8692803705040878155074a040c09d80b4802716f40bd400f81ae002417f80db004604b4506400980da002409483010032003c0278802801f00bc0368019101616b40048129026e0c0447f8321017a033c0f685410ee612a405c85cb0d5e1bec36383688013006401680bd00da00bc01d880b00261f4c4fb87730012237c25486fb0d561b1c002400985fe16b4036802f01f6002403080e501f2003c0ab8597003a07a40898a0c802700bc036880b0b5a18c4036832b06da166c09b86f50df619c444c867d06d629144ef880500d2004c09e88030f1e0ee400d402d80320ca40a1814500da22d436a401380f61f4a007c595001e004c06481430649004e2ca81450649003e217843308621654016816100d604a42d985410b2a004c2e68a0d0dea041c007406b82b219d2009c60d028a01b42d985cd0e0200642ca859100261f4a016c06100d6021c07b80c70b2a10cc22e802d064d01ae04380f700c2115a004c5ab0b1a163c2c5806d0032200c03080c10a82002424e80a7011e172c35b87010df6170c29a86c7025202dc22c806b01ca03e436a81eb02561f4c3c98012816f163c1db845316561412004c0190b1a115c22a803700d62b3c59e858d08aa02dc00485c707fa0ffc0ac81528183018403680190b56163456c86f50aca201205fc27d017d003600680c082c7058c06040e781ce030200ac0150181008613e802082f72d5c0604101820203020bbc27d10bd024e04980c082e715c406040c7818e03020b8c27d14b105460a880c082df26cc060416b87460302037c06f0181059e16d80c082bb153c060415b84fa15520acc2710181055616f80c082a70a4c060414d852203020a4c5510181051e14780c0828b08440604143843203020a0c213018104b6096810282370a34060408d811a0e7a06bc9e90181028e2f980d70b4a02f423080590146162c2c785bd064207b408d86510d521b141b480611071046e127825304460af408d871f073d028e23880bd0bba2dbc2ed849d08a204141dc80a90146113441383a50d62153c15e865713de094a06bc5f300b2118419188ff0652164c2c78303060a2dbc2ed86bd043203042aa82c9103614ac32780d7023504e63378a3c826f00ec3aa409980f20262093c2f706da245206dc1530181006e02c847313ba006c1ed409f8032036a005c3a1074a270c0cd82ab0015022e2a085b307120914276808b0c621bd437e86cf113218742ae85990bd2291401e837101e1025603680ca811713b42a085b30aba027c038808b1726044454b871d05420db41b881f3012a037e06f822e824b1574078412180da030c3bf407b885e01ea048c2a5069501ee048807a823310a42508444802716e40094033823e00ca06fc64b01bd02fe05f85e10b1a16f44bf845481e315bc078856c822718c42b286f481e3025407840c195220302088c97d15b101c647b811880bf0064092847f0222049408988d902421b5409987bd00be009c0a28137024e))) (q (ReplayFast.packedGroup 5 0x12c0938333053a076c005896100aa08241e080388017150c29d800a801f013406d800f0f15002e17885b900020db40258127053a002a00fc0010032001c51e866b10aa009c17885b90cca291c33d86711292007c29c804b024e0ccc4b0829d03b602ec02a864904120f0432c850309de09aa00ec0010032001c00a8a3d0cd62154336860f019a06840558103015a054400d804d003a1274054808902ca019c0108029023614e402281ed124204c2010c019000e013400082b1005d007600c80070002005400d8297129214e400e801f929205740a4804d006a0b1a00eca3d0cd6215401382f10b721994523867b0ce20db4025812706660d240ed814f12c202ec02a8649041203b200dc343006d002e0ed800a802b002404f400f809a014a001c013001e16fc02280151445000600c8007000207ec00185ad00da032c12f810480070064003806d00020b240fd8545000a16940208061025e0162000c019000e006c01680010b5a01b409884ed0b32013c3678899007a2c3c03b8a3906b602440c580e9025226045c9807103e60b3406f40018032001c03680cb003600b400c800700da04c42768005008200742a280590772258423986c30d96211439c88150cf61abc0008119003e033401280030042112422687df025210ac253802a8037006c028809e8037006c019c019012a001a00dc09f003600cc00c800700da000406280050c72231402b81310085015e00c8007022e04a42e080d100ae14bc08587de8037027c00d8032806f01b44fd85a880670064272401b840a0bbc1748315006619ac00d879880030064003806d0046021401b80eb0bba16f40ad896f0001016602f8104809f151457c4001880a0002015c02b024d01160a48044801f176c08685dc800302140278001001d015e2798b6f02b5005e0ff8541002d011e2a080ff0cce1e6409c8700808b057451140418c721d9a01dc023020100de04285e080431704143802109e500d606d80dd005d00c606d808b00f60544046402f873e0e840b38102803f00242f98041000a043c1d0801f0b1e045440f4029829a051c0188074803f0c841918177006a023a00ac06b0bc10046075871a800f1c6c40580110f7a019450a813d0e36202c00887bd000e007c3c74007931a00bc07d8007000a015c4024007848a1c6c405854109da00443de8027142a00bc07d8729000e165458d8307006e1f9c24e85b30cce2b744c086f50e021bf405e808701de081436786410c3a1d540a5889105360492003ca15005e03ec38d880b0a8213b4003899315b9001e01780fb00221ef438d880b017a01cc1028015000e02bc0b48804800f) (q (ReplayFast.packedGroup 3 0x2c01d800100660064003800b004601b402980310012027c00181290092105c0008009013e011c3a540038082000400c8007002a002c011806d00a6288400187a08017006400380010016003c00d8009001a027c00880170f15006e00785ad0002002404d809e802301b401a400f8082000400a800b144200640038001001e00343d0804501520042007c019000e000400680d10f41002e094800b0036003c00b809e803704a400580410002288400a400b801612a4007809f01b2016a007c0010011002e2dc8019000e000402080cd002a009c1788a3d0cca19b433586710cf6291c3578855003a006c00f849d001e) (ReplayFast.packedGroup 2 0x100660064003800300da001441f86f1002600fa002c00300660004004809f004e0064003806d0e6a15040028799001a1fc417886670dea1bf433d88990c3a01f405980f10aba04c2002c001001203fc04f4003800a0064003806d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261710 : (runProg 6 (evenMask 217) (s2261710,get4 s2261710 0) p2261710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h36 h43 h48 h50 h56 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2261710 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z880 50),(R u101 Z1939 101),Z3324⟩,⟨(R u71 Z321 71),(R Z1102 u30 30),(R u124 Z2261 124),Z3596⟩,⟨Z491,(R u121 Z1268 121),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3879⟩,⟨(R u7 Z713 7),Z1591,(R u57 Z2925 57),(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z916 u114 114),(R (R Z2058 u100 100) u120 120),Z3401⟩,⟨Z386,(R u7 Z1146 7),Z2336,Z3666⟩,⟨Z546,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3905⟩,⟨Z758,(R (R Z1655 u92 92) u94 94),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4140 u43 43) u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,Z2126,Z3458⟩,⟨Z444,Z1187,Z2371,Z3763⟩,⟨(R Z595 u92 92),Z1447,(R u56 (R u50 Z2764 50) 56),Z3929⟩,⟨Z797,(R u50 Z1732 50),(R u121 Z3138 121),Z4021⟩⟩,⟨⟨Z184,(R Z1021 u92 92),Z2205,Z3534⟩,⟨Z472,Z1220,Z2477,Z3828⟩,⟨(R Z673 u30 30),(R u63 Z1557 63),(R u63 (R u56 Z2815 56) 63),(R Z3952 u43 43)⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),(R (R Z3210 u94 94) u122 122),(R Z4043 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z884 50),Z1958,Z3331⟩,⟨(R u71 Z330 71),Z1115,(R Z2271 u100 100),Z3616⟩,⟨(R Z515 u43 43),(R u121 Z1276 121),(R Z2615 u52 52),Z3883⟩,⟨(R u7 Z723 7),Z1606,(R (R u57 Z2929 57) u58 58),Z3981⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4116 u43 43),(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u57 Z2070 57),Z3433⟩,⟨(R u1 Z398 1),(R u71 Z1161 71),Z2348,Z3708⟩,⟨Z559,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2722,Z3909⟩,⟨Z769,(R u37 (R u1 Z1672 1) 37),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4151 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z991 u28 28),(R Z2141 u58 58),Z3500⟩,⟨Z451,(R u56 Z1195 56),Z2375,Z3780⟩,⟨Z599,(R Z1470 u30 30),(R u56 Z2768 56),Z3939⟩,⟨Z801,(R (R Z1762 u100 100) u114 114),Z3158,(R Z4026 u43 43)⟩⟩,⟨⟨Z261,Z1032,(R Z2219 u123 123),Z3566⟩,⟨Z478,(R Z1232 u120 120),Z2487,Z3833⟩,⟨Z682,Z1564,(R u56 Z2862 56),Z3960⟩,⟨(R u65 Z853 65),(R u101 Z1896 101),(R (R u63 Z3233 63) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,(R u37 (R u7 Z1974 7) 37),Z3338⟩,⟨(R u7 Z339 7),(R Z1126 u94 94),(R u37 Z2296 37),Z3651⟩,⟨Z526,Z1288,Z2630,Z3896⟩,⟨(R u71 Z739 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2942 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,(R u121 Z2096 121),Z3439⟩,⟨(R u65 Z418 65),(R u71 Z1169 71),Z2359,Z3715⟩,⟨(R Z571 u28 28),(R Z1364 u28 28),(R u101 Z2740 101),Z3918⟩,⟨(R Z780 u48 48),(R u101 (R u65 Z1698 65) 101),(R u57 Z3111 57),(R Z4009 u43 43)⟩⟩,⟨⟨Z155,(R (R Z995 u28 28) u52 52),Z2156,Z3509⟩,⟨Z455,(R u56 Z1200 56),(R u63 Z2398 63),Z3786⟩,⟨(R Z621 u5 5),(R Z1494 u94 94),Z2799,Z3943⟩,⟨Z808,(R Z1814 u100 100),(R (R Z3183 u30 30) u58 58),Z4034⟩⟩,⟨⟨Z290,Z1054,Z2223,Z3572⟩,⟨Z482,(R u57 Z1242 57),(R u57 (R u50 Z2497 50) 57),Z3866⟩,⟨Z700,(R u63 Z1569 63),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3964⟩,⟨(R u50 Z868 50),(R u101 (R Z1904 u69 69) 101),(R u124 Z3302 124),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4089 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,(R u101 (R u71 Z2000 71) 101),Z3385⟩,⟨(R u71 Z365 71),(R u7 Z1135 7),(R u101 Z2320 101),Z3656⟩,⟨Z538,(R (R Z1312 u28 28) u58 58),(R Z2644 u123 123),Z3900⟩,⟨(R u71 Z746 71),Z1641,(R u63 (R u57 Z3010 57) 63),Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u121 Z2109 121),Z3446⟩,⟨(R u65 Z430 65),(R u71 Z1175 71),Z2367,Z3754⟩,⟨Z581,(R (R Z1390 u92 92) u123 123),Z2753,(R Z3923 u43 43)⟩,⟨Z791,(R u50 (R u36 Z1726 36) 50),(R u63 (R u57 Z3118 57) 63),Z4017⟩⟩,⟨⟨(R u36 Z161 36),Z1009,(R Z2167 u122 122),Z3519⟩,⟨Z459,Z1209,(R Z2434 u127 127),Z3803⟩,⟨Z644,(R Z1498 u94 94),(R u63 (R u56 Z2808 56) 63),Z3947⟩,⟨(R u1 Z817 1),(R (R u36 Z1843 36) u52 52),(R Z3205 u122 122),Z4039⟩⟩,⟨⟨(R u7 Z304 7),(R Z1072 u69 69),Z2253,Z3579⟩,⟨Z486,(R u57 Z1250 57),(R Z2537 u114 114),Z3875⟩,⟨(R Z704 u94 94),Z1582,(R u57 Z2921 57),Z3969⟩,⟨Z876,(R u101 Z1934 101),(R (R Z3314 u120 120) u127 127),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z881,(R u101 Z1940 101),Z3325⟩,⟨(R u71 Z322 71),Z1103,Z2262,Z3613⟩,⟨Z493,(R u121 Z1270 121),(R (R u50 Z2566 50) u58 58),Z3880⟩,⟨(R u7 Z714 7),(R Z1603 u127 127),(R u57 Z2926 57),Z3975⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R (R Z2060 u100 100) u120 120),Z3424⟩,⟨Z387,(R u7 Z1148 7),Z2339,Z3668⟩,⟨Z547,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2700,Z3906⟩,⟨Z759,(R Z1657 u92 92),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4142 u43 43),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z968,Z2135,Z3469⟩,⟨Z446,(R u56 Z1191 56),Z2372,Z3775⟩,⟨(R Z596 u92 92),Z1461,(R u56 (R u50 Z2765 50) 56),Z3930⟩,⟨Z798,Z1756,(R u121 Z3149 121),Z4023⟩⟩,⟨⟨(R Z189 u100 100),Z1023,Z2211,Z3545⟩,⟨Z473,Z1222,Z2483,Z3829⟩,⟨(R Z675 u30 30),(R u63 Z1560 63),(R (R Z2853 u120 120) u127 127),(R Z3953 u48 48)⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),(R u63 Z3225 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,Z885,(R u37 (R u7 Z1962 7) 37),Z3333⟩,⟨(R u71 Z331 71),Z1121,Z2276,Z3617⟩,⟨Z522,(R u121 Z1277 121),(R Z2616 u52 52),Z3884⟩,⟨(R u7 Z725 7),Z1614,(R u121 Z2939 121),Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4117 u43 43),(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u57 Z2074 57),Z3434⟩,⟨(R u1 Z405 1),(R u71 Z1163 71),(R Z2353 u48 48),Z3710⟩,⟨Z564,Z1341,(R u101 Z2729 101),Z3910⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),Z3105,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4160,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z992 u28 28) u52 52),(R Z2142 u58 58),Z3501⟩,⟨Z452,(R u56 Z1197 56),Z2376,Z3782⟩,⟨Z602,Z1473,(R u50 Z2770 50),Z3940⟩,⟨Z802,Z1765,(R (R Z3179 u58 58) u64 64),(R Z4027 u48 48)⟩⟩,⟨⟨Z264,(R Z1046 u5 5),(R Z2220 u123 123),Z3568⟩,⟨Z479,(R Z1233 u120 120),Z2488,Z3835⟩,⟨Z685,Z1565,(R u56 Z2869 56),Z3961⟩,⟨Z859,(R u101 Z1898 101),(R (R u63 Z3234 63) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,(R u101 (R u71 Z1988 71) 101),Z3339⟩,⟨(R u7 Z342 7),(R Z1127 u94 94),(R u101 Z2304 101),Z3652⟩,⟨Z529,(R (R Z1309 u28 28) u30 30),Z2636,Z3897⟩,⟨(R u71 Z740 71),(R (R Z1630 u30 30) u64 64),(R u121 Z2943 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,Z943,(R u121 Z2100 121),Z3441⟩,⟨(R u65 Z422 65),(R u71 Z1171 71),Z2361,Z3745⟩,⟨(R Z572 u28 28),(R Z1365 u28 28),(R u101 Z2745 101),Z3920⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),(R u57 Z3112 57),(R Z4010 u48 48)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z996 u28 28) u52 52),Z2161,Z3510⟩,⟨Z456,(R u56 Z1201 56),(R (R Z2404 u43 43) u48 48),Z3787⟩,⟨Z628,(R Z1495 u94 94),(R (R Z2800 u114 114) u120 120),Z3944⟩,⟨Z809,(R u36 Z1825 36),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4035⟩⟩,⟨⟨Z293,Z1056,(R u36 Z2238 36),Z3574⟩,⟨Z483,(R u57 Z1244 57),(R u121 Z2525 121),Z3868⟩,⟨(R Z701 u94 94),(R u63 Z1571 63),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3965⟩,⟨(R u50 Z871 50),Z1905,(R u124 Z3303 124),(R Z4057 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4090 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z912 u114 114),Z2011,Z3386⟩,⟨(R u71 Z366 71),(R u7 Z1139 7),Z2325,Z3658⟩,⟨Z540,(R (R Z1313 u30 30) u58 58),(R Z2645 u123 123),Z3902⟩,⟨(R u71 Z748 71),Z1642,(R u63 (R u57 Z3012 57) 63),(R Z3991 u43 43)⟩⟩,⟨⟨⟨Z87,(R Z4133 u48 48),Z87,Z87⟩,Z952,Z2112,Z3449⟩,⟨Z436,Z1177,Z2368,Z3755⟩,⟨Z583,(R (R Z1391 u92 92) u123 123),(R u56 (R u50 Z2754 50) 56),(R Z3924 u43 43)⟩,⟨Z794,(R u36 Z1727 36),(R u57 Z3123 57),Z4018⟩⟩,⟨⟨Z178,(R Z1017 u92 92),(R Z2168 u122 122),Z3524⟩,⟨Z460,Z1210,Z2464,Z3823⟩,⟨(R Z647 u69 69),Z1553,(R u56 Z2810 56),Z3949⟩,⟨(R u1 Z823 1),(R (R u36 Z1844 36) u52 52),(R (R Z3206 u94 94) u122 122),Z4040⟩⟩,⟨⟨(R u7 Z305 7),(R Z1075 u69 69),(R u124 Z2255 124),Z3589⟩,⟨Z487,(R u57 Z1251 57),(R u50 Z2560 50),Z3876⟩,⟨Z705,Z1584,(R u57 Z2922 57),Z3970⟩,⟨(R u50 Z877 50),(R u101 Z1936 101),Z3319,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4071 u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z882 50),(R u101 Z1941 101),Z3327⟩,⟨(R u71 Z327 71),Z1108,(R u124 Z2265 124),Z3614⟩,⟨Z496,(R u121 Z1271 121),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3881⟩,⟨(R u7 Z716 7),(R Z1604 u127 127),(R u57 Z2927 57),Z3978⟩⟩,⟨⟨⟨Z61,Z4114,Z61,Z61⟩,Z919,(R (R Z2062 u100 100) u120 120),Z3425⟩,⟨(R u1 Z389 1),(R u7 Z1149 7),Z2346,Z3670⟩,⟨Z551,(R (R Z1338 u92 92) u122 122),(R u37 Z2710 37),Z3907⟩,⟨Z761,(R (R Z1658 u92 92) u94 94),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4145 u43 43),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R Z2138 u58 58),Z3483⟩,⟨Z447,Z1193,Z2373,Z3776⟩,⟨(R Z597 u92 92),(R Z1468 u30 30),(R u56 (R u50 Z2766 50) 56),Z3935⟩,⟨Z799,(R (R Z1759 u100 100) u114 114),(R u121 Z3150 121),Z4024⟩⟩,⟨⟨(R Z190 u100 100),Z1025,Z2214,Z3563⟩,⟨Z476,Z1225,Z2484,Z3830⟩,⟨(R Z678 u30 30),(R u63 Z1562 63),(R (R Z2856 u120 120) u127 127),Z3955⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R u63 Z3229 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,(R u37 (R u7 Z1971 7) 37),Z3335⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1123 u94 94),(R u37 Z2278 37),Z3619⟩,⟨Z523,(R u121 Z1279 121),(R Z2618 u52 52),Z3886⟩,⟨(R u71 Z733 71),(R (R Z1627 u28 28) u30 30),(R u121 Z2940 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4118 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u57 Z2083 57),Z3436⟩,⟨Z410,(R u71 Z1165 71),Z2356,Z3712⟩,⟨(R Z569 u28 28),(R Z1362 u28 28),(R u101 Z2732 101),Z3912⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R u63 (R u57 Z3106 57) 63),Z4007⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z993 u52 52),(R Z2143 u58 58),Z3505⟩,⟨Z453,(R u56 Z1198 56),Z2377,Z3783⟩,⟨Z605,Z1487,(R u50 Z2771 50),Z3941⟩,⟨Z803,(R Z1791 u43 43),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4029⟩⟩,⟨⟨Z267,(R Z1047 u5 5),(R Z2221 u123 123),Z3569⟩,⟨Z480,Z1235,(R u57 (R u50 Z2490 50) 57),Z3854⟩,⟨Z696,(R u63 Z1566 63),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3962⟩,⟨Z864,(R u101 Z1899 101),(R (R u63 Z3235 63) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4087 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R u101 (R u71 Z1997 71) 101),Z3382⟩,⟨(R u7 Z344 7),(R Z1128 u94 94),(R u101 Z2311 101),Z3653⟩,⟨Z531,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2641 u123 123),Z3898⟩,⟨(R u71 Z742 71),(R (R Z1631 u28 28) u64 64),(R u121 Z2944 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u121 Z2102 121),Z3443⟩,⟨(R u65 Z424 65),(R u71 Z1172 71),Z2365,Z3746⟩,⟨Z574,(R Z1366 u28 28),(R u101 Z2746 101),Z3921⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),(R u63 (R u57 Z3116 57) 63),Z4012⟩⟩,⟨⟨Z158,Z1000,(R Z2164 u122 122),Z3512⟩,⟨Z457,(R u56 Z1202 56),Z2415,Z3789⟩,⟨Z631,(R Z1496 u94 94),(R (R Z2802 u114 114) u120 120),Z3945⟩,⟨Z811,(R u36 Z1831 36),Z3187,Z4036⟩⟩,⟨⟨(R Z295 u69 69),Z1058,Z2250,Z3575⟩,⟨Z484,(R u57 Z1245 57),(R u121 Z2529 121),Z3873⟩,⟨(R Z702 u94 94),Z1580,(R u57 Z2919 57),Z3966⟩,⟨(R u50 Z873 50),(R u37 Z1910 37),Z3306,(R Z4058 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4093,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z913 u114 114),(R u56 (R u36 Z2023 36) 56),Z3388⟩,⟨(R u71 Z368 71),(R u7 Z1141 7),Z2329,Z3663⟩,⟨Z541,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2646 u123 123),Z3903⟩,⟨(R u71 Z749 71),(R (R Z1653 u92 92) u94 94),(R u57 Z3014 57),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,Z958,Z2117,Z3452⟩,⟨Z440,Z1182,Z2369,Z3756⟩,⟨Z585,(R (R Z1392 u92 92) u123 123),(R u56 Z2755 56),(R Z3925 u48 48)⟩,⟨Z795,(R u50 (R u36 Z1728 36) 50),(R u121 Z3136 121),Z4019⟩⟩,⟨⟨Z179,(R Z1018 u92 92),(R Z2169 u122 122),Z3525⟩,⟨Z467,Z1213,Z2471,Z3826⟩,⟨(R Z651 u69 69),Z1554,(R u63 (R u56 Z2811 56) 63),Z3950⟩,⟨Z833,(R u37 Z1882 37),(R (R Z3207 u94 94) u122 122),Z4041⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1076,Z2256,Z3591⟩,⟨Z488,(R u57 Z1254 57),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3877⟩,⟨(R u7 Z707 7),Z1585,(R u57 Z2923 57),Z3971⟩,⟨Z878,(R u101 Z1937 101),Z3321,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z883 50),Z1957,Z3328⟩,⟨(R u71 Z328 71),Z1112,(R u124 Z2268 124),Z3615⟩,⟨Z499,(R u121 Z1274 121),Z2594,Z3882⟩,⟨(R u7 Z720 7),(R Z1605 u127 127),(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,Z2064,Z3432⟩,⟨(R u1 Z392 1),(R u71 Z1158 71),Z2347,Z3707⟩,⟨Z557,(R (R Z1339 u94 94) u122 122),(R u37 Z2716 37),Z3908⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4148 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z976,(R Z2140 u58 58),Z3495⟩,⟨Z450,Z1194,Z2374,Z3778⟩,⟨(R Z598 u92 92),(R Z1469 u30 30),(R u56 Z2767 56),Z3936⟩,⟨Z800,(R (R Z1761 u100 100) u114 114),(R Z3155 u127 127),Z4025⟩⟩,⟨⟨Z247,Z1028,(R Z2217 u123 123),Z3564⟩,⟨Z477,(R Z1231 u120 120),Z2485,Z3832⟩,⟨Z680,(R u63 Z1563 63),(R (R Z2857 u120 120) u127 127),Z3958⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),(R (R u63 Z3232 63) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,(R u37 (R u7 Z1973 7) 37),Z3337⟩,⟨Z334,(R Z1124 u94 94),(R u37 Z2291 37),Z3620⟩,⟨Z525,(R u121 Z1280 121),Z2624,Z3895⟩,⟨(R u71 Z736 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2941 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4119 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z938,(R u121 Z2093 121),Z3437⟩,⟨(R u65 Z415 65),(R u71 Z1167 71),Z2358,Z3713⟩,⟨(R Z570 u28 28),(R Z1363 u28 28),(R u101 Z2736 101),Z3914⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u57 Z3110 57),Z4008⟩⟩,⟨⟨Z141,(R (R Z994 u28 28) u52 52),Z2150,Z3508⟩,⟨Z454,Z1199,Z2382,Z3784⟩,⟨Z609,Z1489,Z2788,Z3942⟩,⟨Z804,(R Z1813 u100 100),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨Z287,Z1051,(R Z2222 u123 123),Z3570⟩,⟨Z481,(R u57 Z1239 57),(R u57 (R u50 Z2493 50) 57),Z3861⟩,⟨(R Z699 u94 94),(R u63 Z1568 63),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3963⟩,⟨Z866,(R u101 Z1901 101),(R (R u63 Z3236 63) u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4088 u43 43),Z35,Z35⟩,Z904,(R u101 (R u71 Z1999 71) 101),Z3384⟩,⟨(R u71 Z362 71),Z1129,(R u101 Z2317 101),Z3654⟩,⟨Z535,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2642 u123 123),Z3899⟩,⟨(R u71 Z745 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3989⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u121 Z2106 121),Z3445⟩,⟨(R u65 Z428 65),(R u71 Z1174 71),Z2366,Z3752⟩,⟨Z576,(R (R Z1389 u92 92) u123 123),Z2748,Z3922⟩,⟨Z790,Z1712,(R u63 (R u57 Z3117 57) 63),Z4015⟩⟩,⟨⟨(R u36 Z159 36),Z1006,(R Z2166 u122 122),Z3515⟩,⟨Z458,Z1203,(R Z2432 u127 127),Z3792⟩,⟨Z635,(R Z1497 u94 94),Z2806,Z3946⟩,⟨(R u1 Z814 1),(R (R u36 Z1842 36) u52 52),Z3198,Z4037⟩⟩,⟨⟨(R Z296 u69 69),Z1067,(R u124 Z2252 124),Z3577⟩,⟨Z485,(R u57 Z1248 57),(R u121 Z2532 121),Z3874⟩,⟨(R Z703 u94 94),Z1581,(R u57 Z2920 57),Z3967⟩,⟨Z875,(R u101 Z1933 101),(R u124 Z3309 124),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z914 u114 114),(R u56 (R u36 Z2030 36) 56),Z3390⟩,⟨(R u71 Z370 71),(R u7 Z1145 7),Z2335,Z3665⟩,⟨Z545,Z1322,(R u124 Z2682 124),Z3904⟩,⟨(R u71 Z751 71),(R (R Z1654 u92 92) u94 94),(R u124 Z3095 124),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4138,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,Z2124,Z3456⟩,⟨Z443,Z1183,Z2370,Z3757⟩,⟨Z594,(R Z1393 u123 123),(R u50 Z2758 50),(R Z3926 u48 48)⟩,⟨Z796,(R u50 Z1729 50),(R u121 Z3137 121),Z4020⟩⟩,⟨⟨Z181,(R Z1020 u92 92),Z2198,Z3528⟩,⟨Z469,Z1219,Z2474,Z3827⟩,⟨Z652,Z1556,(R u56 Z2813 56),Z3951⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),(R (R Z3209 u94 94) u122 122),(R Z4042 u43 43)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1098 u30 30),(R u124 Z2259 124),Z3593⟩,⟨Z490,(R u121 Z1265 121),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3878⟩,⟨(R u7 Z710 7),Z1590,(R u57 Z2924 57),(R Z3972 u43 43)⟩,⟨(R u50 Z879 50),(R u101 Z1938 101),Z3322,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261710 ok2261710)
