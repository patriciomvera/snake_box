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
private def s2296214 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 774711505958748292) (lf 12249124504285601103884) (lf 3195163)) (node (lf 9961593105864873607174) (lf 130304007577765) (lf 8389369885) (lf 3375457)) (node (lf 100615985504407) (lf 12282388627) (lf 16040960235) (lf 1105987)) (node (lf 12819095707) (lf 106115691372719) (lf 8389615675) (lf 105565196386356))) (node (node (lf 9463472261) (lf 127005338427555) (lf 14027440332) (lf 3309867)) (node (lf 11879456905) (lf 16040468655) (lf 778271) (lf 3457383)) (node (lf 119307280507029) (lf 99517749035156) (lf 7315497005) (lf 102264782405656)) (node (lf 4362346525) (lf 175926222913568) (lf 141304224768221) (lf 14362787894))) (node (node (lf 1122439) (lf 97318121824393) (lf 990909030104334484) (lf 3359035)) (node (lf 29139004497941) (lf 3288703017) (lf 15772475619) (lf 3219847)) (node (lf 102814874558611) (lf 104465886920854) (lf 24696963180) (lf 13087506460)) (node (lf 1335331) (lf 1613893) (lf 17249042624) (lf 14228652096))) (node (node (lf 756683911430455428) (lf 102816082665643) (lf 119311374647448) (lf 3424585)) (node (lf 99516339626117) (lf 864788446912544912) (lf 128108608643239) (lf 10201653272)) (node (lf 990879889489084564) (lf 35738356244535) (lf 1859795) (lf 14228455464)) (node (lf 3557072931) (lf 180325813092360) (lf 3162383) (lf 15435874383)))) (node (node (node (lf 1597573) (lf 30239321546787) (lf 15906480325) (lf 3211559)) (node (lf 1433735) (lf 1062946280693907596) (lf 139103053766813) (lf 3490145)) (node (lf 118209782210711) (lf 1482805) (lf 16846282987) (lf 1736839)) (node (lf 14966841503) (lf 864796144299327662) (lf 16980599019) (lf 13893009460))) (node (node (lf 10000375941) (lf 8486285992611741450374) (lf 14698586323) (lf 3375413)) (node (lf 1543675923) (lf 12819226791) (lf 122609909481630) (lf 3375473)) (node (lf 720660063086346376) (lf 11437260579116744491030) (lf 139104127639725) (lf 10201194520)) (node (lf 4362346513) (lf 140750441922736) (lf 140754468831452) (lf 12482797626))) (node (node (lf 1122313) (lf 792726454291169416) (lf 119311441649815) (lf 3375425)) (node (lf 86321931657363) (lf 4362477609) (lf 7315677253) (lf 3441021)) (node (lf 981871590655615122) (lf 11585104751532957909018) (lf 24696963120) (lf 14362574876)) (node (lf 11208532131) (lf 116561924366530) (lf 3227907) (lf 1736771))) (node (node (lf 42333143932933) (lf 129205167055019) (lf 14967087323) (lf 3162443)) (node (lf 6641530511650192507012) (lf 3959857203) (lf 127008828350631) (lf 11275395112)) (node (lf 2214846487) (lf 4362592287) (lf 974951) (lf 98967589650476)) (node (lf 3557105701) (lf 1794253) (lf 3293455) (lf 15436775526)))) (node (node (node (lf 1597587) (lf 88858040197222780681601030) (lf 15906480269) (lf 3375401)) (node (lf 927837191354318982) (lf 3288719399) (lf 139103053652125) (lf 3391845)) (node (lf 1253401) (lf 169328347856916) (lf 8389501035) (lf 15436144742)) (node (lf 35736342749213) (lf 860289795624386718) (lf 16846119099) (lf 138550545711156))) (node (node (lf 13221666949) (lf 26940786647049) (lf 14698569875) (lf 3506485)) (node (lf 12013707411) (lf 1450033) (lf 1585318752055656480) (lf 3482023)) (node (lf 972865490711134344) (lf 11437512784544503480342) (lf 909419) (lf 138548666662936)) (node (lf 106113677893785) (lf 565315) (lf 7449862207) (lf 14228602938))) (node (node (lf 1677860873) (lf 1044931881915957384) (lf 999917878962077846) (lf 3506497)) (node (lf 117108525670547) (lf 97318524526761) (lf 195720318304292) (lf 3359103)) (node (lf 10478164982626875818004) (lf 138001528610971) (lf 974899) (lf 98967321215016)) (node (lf 11476983971) (lf 963883583311200390) (lf 3293443) (lf 15435874371))) (node (node (lf 112711552868493) (lf 1053944579064422562) (lf 14967070931) (lf 3293515)) (node (lf 1237015) (lf 3691405347) (lf 1071984270166769830) (lf 12080701492)) (node (lf 4228112407) (lf 4228341807) (lf 17181769944) (lf 11543273516)) (node (lf 95119098552483) (lf 1925315) (lf 3211543) (lf 138553901154406)))) (node (node (node (lf 2483101701) (lf 100616656707747) (lf 1712335) (lf 3506473)) (node (lf 9731940489) (lf 7449600047) (lf 1135028616763637916) (lf 3539301)) (node (lf 10330573015638421454856) (lf 99517816152213) (lf 1024109) (lf 92369177608216)) (node (lf 18143888220177) (lf 175926223028272) (lf 208915598884972) (lf 13087719478))) (node (node (lf 73735) (lf 1333088032240467976) (lf 121510599237781) (lf 3424567)) (node (lf 7748434236364146507923) (lf 3288719401) (lf 1859683) (lf 3424627)) (node (lf 32437539397651) (lf 855784546461073558) (lf 131407344877774) (lf 100066027552796)) (node (lf 864779649745649816) (lf 1614019) (lf 1720442135247568958) (lf 12885450816))) (node (node (lf 92918464454789) (lf 58827831877675) (lf 14564384981) (lf 3227975)) (node (lf 117108525703317) (lf 97318390276241) (lf 13208400242012121219142) (lf 3473791)) (node (lf 121506840682651) (lf 1126004372998013082) (lf 13651140118577370775602) (lf 11274838056)) (node (lf 1351717) (lf 180325813108804) (lf 3482023) (lf 1736783))) (node (node (lf 918828891648401540) (lf 11068532859376786243596) (lf 1810525) (lf 3227987)) (node (lf 10256524826167014998022) (lf 12148170915) (lf 1925227) (lf 12483354682)) (node (lf 10805829783) (lf 96111964126363120197550110) (lf 2056315) (lf 126455380754476)) (node (lf 95119098552453) (lf 6241755205) (lf 3424537) (lf 95119098552453))))) (node (node (node (node (lf 1106053) (lf 810740302977712260) (lf 14027432133) (lf 3277083)) (node (lf 1302673) (lf 130303739076749) (lf 12839492372788972978204) (lf 3408225)) (node (lf 118208171548823) (lf 12550824099) (lf 15906726115) (lf 1597575)) (node (lf 14966579355) (lf 106115691372703) (lf 1007723) (lf 12080144436))) (node (node (lf 10000343173) (lf 127005875298467) (lf 1728595) (lf 3391789)) (node (lf 11879587985) (lf 11745452199) (lf 122610245099679) (lf 3539303)) (node (lf 88520954929289) (lf 12148048020) (lf 8389501005) (lf 105563317338136)) (node (lf 35736342700049) (lf 141300197744817) (lf 140754468946156) (lf 126456051843126))) (node (node (lf 1237127) (lf 128104984289447) (lf 990910679573102740) (lf 3391803)) (node (lf 29138736029701) (lf 4362477613) (lf 15504007331) (lf 3375485)) (node (lf 120409073885339) (lf 855784546461073558) (lf 202317522370608) (lf 10469629980)) (node (lf 2617548835) (lf 630853) (lf 3162371) (lf 14362869824))) (node (node (lf 756688309476966532) (lf 102815948431523) (lf 6376104027) (lf 3457353)) (node (lf 117108525670533) (lf 864788446912512144) (lf 131407277777095) (lf 10469212167)) (node (lf 990879889489084556) (lf 4362592315) (lf 1859763) (lf 14362673192)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 3211535) (lf 16912449615)))) (node (node (node (lf 1204359) (lf 30239724216359) (lf 13758931085) (lf 3227943)) (node (lf 1433759) (lf 1062944631225090188) (lf 139103053717709) (lf 3514795)) (node (lf 6715326495144419672198) (lf 29140480991253) (lf 9224444023324234498218) (lf 1753095)) (node (lf 8191210140627843104918) (lf 864796144299327646) (lf 16980599003) (lf 14228553780))) (node (node (lf 11074117765) (lf 8486322024707362447494) (lf 14295916691) (lf 3391797)) (node (lf 1812127763) (lf 16040452263) (lf 6376104025) (lf 3408241)) (node (lf 7969714099905612644488) (lf 11437512784544503578662) (lf 139104127393965) (lf 14228324376)) (node (lf 106113677910173) (lf 140750441922720) (lf 8255299679) (lf 13087752250))) (node (node (lf 22541666164741) (lf 1044931881915957412) (lf 999917878962176198) (lf 3408193)) (node (lf 99516071190675) (lf 3288670225) (lf 7315677221) (lf 3473789)) (node (lf 981886983952621714) (lf 94905178124557991190806554) (lf 24696946736) (lf 126454307012636)) (node (lf 11476967587) (lf 112163408068740) (lf 3252619) (lf 1736899))) (node (node (lf 9887797112474236461060) (lf 129205167022243) (lf 14832853203) (lf 3195211)) (node (lf 7822122132367603810436) (lf 3557187619) (lf 1071984270166999238) (lf 11543085063)) (node (lf 4228128799) (lf 34638576148527) (lf 974903) (lf 100067101294636)) (node (lf 2751766533) (lf 1925325) (lf 3326223) (lf 16913170556)))) (node (node (node (lf 1597603) (lf 88859811084653856798556166) (lf 647239) (lf 3408169)) (node (lf 1187857) (lf 7449485359) (lf 1135028616763703500) (lf 3424613)) (node (lf 13745439023113) (lf 1387137825643986964) (lf 8389501035) (lf 16912449543)) (node (lf 35736342749209) (lf 1581121) (lf 1135045110511911098) (lf 102266795671606))) (node (node (lf 13221798021) (lf 10920688686960707141640) (lf 8043744303020015894674) (lf 3522869)) (node (lf 10403111059) (lf 26941189365801) (lf 193520355475488) (lf 3506545)) (node (lf 972865490711117960) (lf 105015642841255) (lf 909415) (lf 92369446043676)) (node (lf 106113677893777) (lf 581699) (lf 1720442135784570974) (lf 14362820666))) (node (node (lf 2751602697) (lf 1044931881915941000) (lf 999917328870719638) (lf 3522881)) (node (lf 117110136283283) (lf 106114751783085) (lf 195719646969892) (lf 3383707)) (node (lf 10478164982626875768844) (lf 855786745484361882) (lf 1007715) (lf 100066832859176)) (node (lf 15235080355) (lf 1035941177349128326) (lf 3326211) (lf 15436636262))) (node (node (lf 95118293049477) (lf 1417261) (lf 14967070875) (lf 3342667)) (node (lf 30238247673875) (lf 3691405331) (lf 1071983720075411622) (lf 12214255623)) (node (lf 6375596055) (lf 4228341791) (lf 2097384) (lf 13087637548)) (node (lf 99517145063587) (lf 1925339) (lf 3277079) (lf 99517145063587)))) (node (node (node (lf 2483134469) (lf 127004935774371) (lf 1695943) (lf 3522857)) (node (lf 10805715085) (lf 11879702699) (lf 1135028616360984732) (lf 3359079)) (node (lf 10330573015638421438472) (lf 12148162724) (lf 893005) (lf 94568200896536)) (node (lf 35736342732825) (lf 175926223028256) (lf 208915598884956) (lf 12214460470))) (node (node (lf 188423) (lf 1333091880732508168) (lf 990910679573217476) (lf 3473719)) (node (lf 1220629) (lf 4362477615) (lf 843875) (lf 3252619)) (node (lf 50031738724379) (lf 104465887019174) (lf 131407344681134) (lf 102265050841116)) (node (lf 864779649745649808) (lf 1630403) (lf 1720439936224313406) (lf 13087801408))) (node (node (lf 92919001325701) (lf 10994520702001000833058) (lf 119311441764505) (lf 3342663)) (node (lf 99516071190661) (lf 106114751766673) (lf 13208400242012121219110) (lf 3506559)) (node (lf 121506572230805) (lf 1126002723126591642) (lf 2056419) (lf 13087604776)) (node (lf 29139809902627) (lf 180324605132808) (lf 3547567) (lf 1736911))) (node (node (lf 918828892453707908) (lf 97318390292645) (lf 8389369947) (lf 3277139)) (node (lf 87421443301523) (lf 12148170899) (lf 7315742763) (lf 12885426183)) (node (lf 12819112095) (lf 106115691405495) (lf 1024123) (lf 138550008840236)) (node (lf 99517145063557) (lf 5167947789) (lf 3473689) (lf 99517145063557))))) (node (node (node (node (lf 1204357) (lf 810742502202318980) (lf 15906513101) (lf 3326235)) (node (lf 1433745) (lf 792728653582860428) (lf 139103053766869) (lf 3440993)) (node (lf 118209782161559) (lf 12550824083) (lf 15906726059) (lf 1695879)) (node (lf 12819095703) (lf 105015911309487) (lf 1007707) (lf 13087703092))) (node (node (lf 11074084997) (lf 127005875364007) (lf 1522266157645053970) (lf 3522861)) (node (lf 7674638256168252833928) (lf 12819226795) (lf 122610177982670) (lf 3359083)) (node (lf 119307280507017) (lf 1499191) (lf 8389500973) (lf 10201096216)) (node (lf 2214797329) (lf 141300197744801) (lf 140754468946140) (lf 138550679928886))) (node (node (lf 1368199) (lf 128104447402121) (lf 119311441748167) (lf 3277119)) (node (lf 29139004465157) (lf 3288702993) (lf 15772442787) (lf 3391869)) (node (lf 102815008776339) (lf 1531963) (lf 202317522370608) (lf 13892812828)) (node (lf 2886000675) (lf 565253) (lf 3187075) (lf 126456722931776))) (node (node (lf 24740957921293) (lf 129205167038635) (lf 6241869907) (lf 3490121)) (node (lf 117110136348821) (lf 1466419) (lf 128108608413863) (lf 10470088732)) (node (lf 990878240020267148) (lf 4362592311) (lf 1728691) (lf 126455112319016)) (node (lf 3020234789) (lf 1695949) (lf 3244303) (lf 16913129596)))) (node (node (node (lf 1335431) (lf 56628540153895) (lf 15906611405) (lf 3260711)) (node (lf 1695903) (lf 1062946280693858444) (lf 121510330736797) (lf 3539297)) (node (lf 7895918115861830975622) (lf 1387137825643986964) (lf 1941613) (lf 1753223)) (node (lf 1318945) (lf 864796144299262110) (lf 16980598971) (lf 14362771508))) (node (node (lf 13221601413) (lf 1384489) (lf 14698602707) (lf 3424565)) (node (lf 10134659219) (lf 16040583343) (lf 6376103969) (lf 3441009)) (node (lf 972865490711134356) (lf 11437512784544503578646) (lf 130307833036972) (lf 14362542104)) (node (lf 106113677910169) (lf 140750441808032) (lf 8255168575) (lf 12482895930))) (node (node (lf 1677795333) (lf 8560081976655523119240) (lf 999917878962176150) (lf 3440961)) (node (lf 117108257235091) (lf 4362477585) (lf 7315431461) (lf 3506557)) (node (lf 1286173) (lf 105015911276699) (lf 1007735) (lf 138548935098396)) (node (lf 12013838499) (lf 1630279) (lf 3260675) (lf 1753155))) (node (node (lf 95117487743109) (lf 1053937981860438178) (lf 16846135515) (lf 3244363)) (node (lf 7822230218758660702340) (lf 3557187603) (lf 1071984270166999206) (lf 11543830572)) (node (lf 6375612447) (lf 34638576148511) (lf 7986798647) (lf 102266124582956)) (node (lf 3557138469) (lf 1925327) (lf 3490065) (lf 15436791910)))) (node (node (node (lf 873787397950718084) (lf 88859811120685952352403462) (lf 778319) (lf 3424553)) (node (lf 3288473609) (lf 7449468971) (lf 995415378645057692) (lf 3457381)) (node (lf 10330573015638421454868) (lf 1387137825643986964) (lf 7315742765) (lf 16912539772)) (node (lf 2214846489) (lf 35738356162593) (lf 2072701) (lf 105565330604086))) (node (node (lf 7231862348606289805445) (lf 1333091880732508196) (lf 121510599237843) (lf 3359031)) (node (lf 14161207443) (lf 3288719405) (lf 193520355442720) (lf 3539313)) (node (lf 1269787) (lf 105015642841239) (lf 7449927727) (lf 94568469331996)) (node (lf 106113677861009) (lf 680003) (lf 1720442135784570942) (lf 126456320278586))) (node (node (lf 2751668233) (lf 1400875) (lf 1777753) (lf 3547567)) (node (lf 86321931657349) (lf 106114751783081) (lf 195720318058532) (lf 3408255)) (node (lf 88521223397525) (lf 1126004372998078634) (lf 1007667) (lf 102265856147496)) (node (lf 15235113123) (lf 4765294601) (lf 3350935) (lf 16912449603))) (node (node (lf 112711552966797) (lf 11068262641749675245580) (lf 14698569883) (lf 3457357)) (node (lf 30238650343447) (lf 12282405043) (lf 15638257833) (lf 12214919222)) (node (lf 6375858207) (lf 4228309039) (lf 2097368) (lf 14228488236)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 3375385) (lf 99517413499043)))) (node (node (node (lf 2483200005) (lf 100617059377319) (lf 1827023) (lf 3195179)) (node (lf 11879456909) (lf 11879702695) (lf 1826911) (lf 3408231)) (node (lf 88520954929301) (lf 12148162708) (lf 892973) (lf 98966247473176)) (node (lf 2214830105) (lf 1441187619047604256) (lf 1711436586065690716) (lf 13893025846))) (node (node (lf 319495) (lf 1333091880732491784) (lf 990910679573217428) (lf 3506487)) (node (lf 29138736029715) (lf 35737416605737) (lf 876643) (lf 3449251)) (node (lf 10404368998033204142098) (lf 104465887019158) (lf 131407076245678) (lf 105563585773596)) (node (lf 864779649745617040) (lf 1728707) (lf 14093861976347205419070) (lf 12885549120))) (node (node (lf 92919001391241) (lf 10994736874783114616866) (lf 14564384921) (lf 3375433)) (node (lf 117108257235077) (lf 106114751733905) (lf 13208400238163494748198) (lf 3539327)) (node (lf 720662262378037388) (lf 9224227823600260169882) (lf 2056403) (lf 11274936360)) (node (lf 2751766563) (lf 1477229060987322376) (lf 3383707) (lf 1753167))) (node (node (lf 139271) (lf 97318390292621) (lf 8389369933) (lf 3178845)) (node (lf 100615582834835) (lf 12550856883) (lf 7449960491) (lf 12886007872)) (node (lf 14966595743) (lf 106115691405487) (lf 8389615723) (lf 100067638165556)) (node (lf 99517413499013) (lf 7315628109) (lf 3490073) (lf 99517413499013))))) (node (node (node (node (lf 1335429) (lf 1368103) (lf 14832738501) (lf 3522845)) (node (lf 1302663) (lf 1062946280693907620) (lf 121510733455517) (lf 3473761)) (node (lf 118209782145171) (lf 6863008549520194945170) (lf 16040943843) (lf 1736711)) (node (lf 14966579351) (lf 105015911309471) (lf 1007675) (lf 12080242740))) (node (node (lf 13221568645) (lf 6715398561535624495238) (lf 14430150867) (lf 3178801)) (node (lf 1204243) (lf 16040452267) (lf 122610177917086) (lf 3285391)) (node (lf 119307817394325) (lf 34638307581975) (lf 7315497005) (lf 13087473688)) (node (lf 4362346521) (lf 106115624206496) (lf 139105000063196) (lf 105565599039546))) (node (node (lf 1630343) (lf 128104447385737) (lf 119311441748119) (lf 3350935)) (node (lf 10182728842672787832836) (lf 35737416572945) (lf 1053968771877191842) (lf 3416479)) (node (lf 120409073868947) (lf 11585104751532957909034) (lf 202317522370608) (lf 14228357148)) (node (lf 6644097059) (lf 5167947781) (lf 3195139) (lf 138551351017536))) (node (node (lf 24740957888517) (lf 102816082649251) (lf 6376087579) (lf 3539273)) (node (lf 117110136283269) (lf 3691421747) (lf 131407143526599) (lf 11274616839)) (node (lf 990879889489035404) (lf 4362592303) (lf 137454121795762) (lf 138549740404776)) (node (lf 29139809902597) (lf 1679555) (lf 3260687) (lf 1753300)))) (node (node (node (lf 1335443) (lf 56628540203047) (lf 14832738445) (lf 3309863)) (node (lf 1695919) (lf 1433647) (lf 139103053717661) (lf 3375461)) (node (lf 7896026205551422750854) (lf 169328347856932) (lf 893035) (lf 15435874311)) (node (lf 18144022470681) (lf 864796144030826654) (lf 16846250171) (lf 126455917625396))) (node (node (lf 11074183301) (lf 26940786663461) (lf 14430134419) (lf 3473717)) (node (lf 10403094675) (lf 8781505959783715651750) (lf 193520355475544) (lf 3457393)) (node (lf 972861642219094152) (lf 11437512780695877238806) (lf 1957999) (lf 126454038577176)) (node (lf 88521223381137) (lf 1597507) (lf 7986864191) (lf 13893058618))) (node (node (lf 22541666230281) (lf 1044928033423917192) (lf 972895731106496662) (lf 3473729)) (node (lf 99516339626131) (lf 91880723694654925561987088) (lf 195720318304324) (lf 3539325)) (node (lf 51129237020685) (lf 105015911211163) (lf 974947) (lf 94569274638376)) (node (lf 15235063971) (lf 12027736546106338197510) (lf 3285391) (lf 1753283))) (node (node (lf 95118293082253) (lf 1053944579064430763) (lf 14832853147) (lf 3260747)) (node (lf 7822230220957683957892) (lf 3959873587) (lf 1044962122311188646) (lf 12080021511)) (node (lf 2080595991) (lf 4228341815) (lf 17248887001) (lf 105564659515436)) (node (lf 3557072901) (lf 1794243) (lf 3178773) (lf 16913186940)))) (node (node (node (lf 1089541) (lf 96218610196643) (lf 909391) (lf 3457321)) (node (lf 10035244966473436856328) (lf 7449468967) (lf 1135028616763703452) (lf 3506533)) (node (lf 10330573011789929414664) (lf 169328347742228) (lf 68726792478765) (lf 85772107743256)) (node (lf 4362346527) (lf 1441187619047604256) (lf 1711436586065690716) (lf 12214362166))) (node (node (lf 1105927) (lf 10920688686960707141640) (lf 121510330785941) (lf 3408183)) (node (lf 14161240211) (lf 35737416622121) (lf 193520221224992) (lf 3359091)) (node (lf 32437673631771) (lf 100617327796375) (lf 909359) (lf 98966515908636)) (node (lf 725166411895472272) (lf 811075) (lf 1720442135784439870) (lf 138550948364346))) (node (node (lf 84122371432581) (lf 32438747504683) (lf 729113) (lf 3211591)) (node (lf 99516339658901) (lf 106114751766697) (lf 1892455) (lf 3441023)) (node (lf 88521223397517) (lf 1126004372998078618) (lf 811059) (lf 105564391079976)) (node (lf 8338730055520019054755) (lf 5973254153) (lf 3449251) (lf 16913031292))) (node (node (lf 918820095555379332) (lf 11068532859376786292772) (lf 9224371956933029675162) (lf 3539277)) (node (lf 30238650327059) (lf 12550840499) (lf 15638249640) (lf 12482723847)) (node (lf 10805829787) (lf 4228309023) (lf 1900760) (lf 14362705964)) (node (lf 99517413531813) (lf 1679437) (lf 3408153) (lf 99517413531813)))) (node (node (node (lf 4630683653) (lf 127005875314855) (lf 1958095) (lf 3244331)) (node (lf 10805715081) (lf 12819243183) (lf 778331) (lf 3424615)) (node (lf 84122774184073) (lf 99517749035156) (lf 8389500973) (lf 100065759117336)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 208915598770268) (lf 14228570166))) (node (node (lf 581639) (lf 92919941079177) (lf 972894631594852500) (lf 3522871)) (node (lf 29139004465171) (lf 26941055115281) (lf 811043) (lf 3187075)) (node (lf 102815008792731) (lf 100617260679318) (lf 7449976881) (lf 10469531676)) (node (lf 864779649611399312) (lf 1859779) (lf 17249050817) (lf 13893107776))) (node (node (lf 684626317392527492) (lf 10994736881380318601250) (lf 14564368537) (lf 3408201)) (node (lf 117110136316053) (lf 797232803100295312) (lf 128108608643271) (lf 10200743943)) (node (lf 8117288054694580748428) (lf 1564735) (lf 2056371) (lf 13892911144)) (node (lf 29140078338083) (lf 180325813108744) (lf 3178765) (lf 1753295))) (node (node (lf 385031) (lf 130303739125925) (lf 6241755165) (lf 3318163)) (node (lf 118207768879251) (lf 12282388643) (lf 109412288176133265261609002) (lf 1597447)) (node (lf 10671579287) (lf 106115691405471) (lf 8389615707) (lf 102266661453876)) (node (lf 810742502202319010) (lf 7315496973) (lf 3522841) (lf 810742502202319010))))))
set_option maxRecDepth 524288 in
private def p2296214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ee2ab83128cb71b4c32d497984c60d521c5c58f06a90e261c5808b071125de24e844a92eb042419e440f881a103c14449738b3625c640e83168c5b07e412443398c5a024417e8043008a0ce2316c7af0c5925be17e896d8b1e09941aa496b83d21c624b4c14906ad0e4604280830721259e29987b48bcf15ec2cd43598d4e179a1a9c3590abe0d4a4b2c2e711d5258e18986170469258607f844c92bf107c20d84f091430cf419d81011141257610e833a854f15ec153495b88d611a4225495987060e040484957808a011c278495585ce208a4a9c2dd10ed254605d831089370174052449789360fa424b494f81e21132316c6f901210a9e31682a70b352536078849d0899252e0f882630509252613181d6928f15ec2db4945889e114421684a692870b5c1d44941901e1b0a339c67307c50c8617b8320927f07a411e49058976239448284d08c57046c3158310927b0b9c197493b891e10f249cc48508ed21f619f833d055221f2102c58f040924de2aa85570b3a24d634a84d092670b9c187493181ea03cc2e5487983d222a230bc8790c2d24be2cc892d908e152a495c21910a524a616d82d301211fe616787f90101249e0ce84b6911b165c34ac88d0d29249622b84b691ff115c47f45ff8a3216622fcc6bd0bf1176e2ed85fe8bc7178c04049238ff6197a490c62b0235247e25d84d8923b037c18e491b81ca0c720c1c1830295246603a828a8bb3176430b426f853609ba48bc21f067524560a8823c8c2b1af430a4913847a0e7c0a8c1510c2924460d383e1073e243e0a88660921b041c19f466d8cda0f8a485c19b0735242608d86170d6217ea483c4d5120b1a443094903820a113a47bc0b311ed240622e857491ff067447ec055023523ee2df85a88247048c124466f84320cea2e7c3e30b9e19ba47cc07505190dae105836b065523de0bf814a8bfb1a2c2fe48f5867e0cec078835f022a0e5e1cb88f382a217e22ebc62d0c5e175c2ec86c90d2a23c62ce855309a123be132828a91db041419f48eb8ada083419548a78b020dbc2b588a70b3123a601d803d065d239e26885530b3123961068234907f15542a8883e91c70d541a9859102fe0522470c20d0471213e0d3884f0b31237624288dc840b0bf41bd835683ff07fc003820491bf02bc2f7c46f0291170e0518090818f000406385c30d7e17ba46ec4290881236e080809091b30d941cc46b78d6e190246bc81d119d142628485668cd3028c15080908b8b171433483e291ab0ba418748d389761342468c2cd0a95233e2bd8598919b0ba418a881d0b310a9e35e86c8837f140429d82ad054e0d520dcc1b9010606fa2ddc18308e6129a2dcc5bb0a9a16e2465c587068d23262a885550b6d231e2a9855509a62316403830e91870aac1508250918315ac1b7832c917f15542cd48bd916e024445dc13f070e0d5a45bc261116d22e6299854090cf0504433466b8cd60f8a45bc38506a922d617a831c9167098c1ad48b181b222be24784270879220e1be8882915b05dc44fc35706b605ec44f48ab85a20242454c2e70629229e2db88a5907a1b0a42bc5bf0ae51a6e42b869a91470dec19e48a1843a024244fc2a50121227629984da913707d4190489983ea0c6a44bc3a1112b21b418b4893843e093a186c2e706ca0c32448c5250b31223e2c0859a911b1ac4365424d83e20b4410b824c9117086417f833e911318cc18948878626221640384d291070dfc0484881843a0e041a0487f853e21f60bd809090f70b5410e825090f3176431746078bb6181a43bc2d5012121d62a584d50d561a46363869090e707cc18d487185f20c6a300c429087917c62f886c10c01188e363862290df0bec065831c861b0e5c186886d8ff6192a30ec6c10c3921ae17b831a8f971f2c00a48698e121f6c0484867885602e2349c6bd0d251eae3d586f9002921963c085bf0f211836353860c907f20fc1cc48638b66218641e868090bf0cbc42ec80b0c21216e262856690b311642ba48578da61aa231ac36f0b6d17d608a86350da617d242ac08107c6178c360866a90a70cec19f81850219177631a85dd0c920e6a428c48f0b49213e40b83a0909b1944344c68b0d11212e22f85768d8b1b1436386829093109c2274847902a1aaa422c5b3108720f4354484185f6034c18e483f8da216d2413c39f0da3209c368463f8bb618fa41ec6d30da120ee07383228d3f1a7c35e86d6907316342b348378a66150a41ac19b074120ce24785a690631b5c31cc6bd0c7120be17a821f067613bc27884c1055a14ea416c4590aed20ae21485669053069c1cf48278da61922319c5db0c652096213844a8c5718ac36385f68d6f1b4c361465b8d6e15622f5c65b0bab02042ea85ea9047078c187482183da0c3a40fc1e9061d20763ff86c890370ba41884271851a0a240e5827090330e6c40bc64b102b1b1c362481388be15d2408c68f101f1b4c34d480d8c92202e369863482a70014007820082a31af4326413782a605440338139026e172e00080810b8e1b042f145c98002172c2e4480989a2201e31788058d621a52401c2e70621194e2ed8652900300041f185c90d7619b23ffc5d70c591ff62c085988ff71b1c31547f98bc21afc31343f187e200523fbc20d09b6155c1954535841e14d426d47f588fe12da3f9c2c30731) (ReplayFast.packedGroup 6 0x12d250dc5c70c1105b60b5816d0b6d286620b84150b650ed61da83b70cb509c62c384a104e1285e2c38371142714dc2da475f8ebe284a306c52f09d915662ac86d68c070384233c1fd06450d862c3856b06c20bbc1cd86491016190441e88c10656232c1a48a110b6e16d407980f5052e0714233813d042618343014a15894217aa509c0090026004433a4a1186c62772507c63303da0c524efc9df0a912836338862e941714cc2b485b29413143c25e84d0940f03c408a43738a62143c2a1427186e616da038c07104e12816045808305c5280e4218542940321b418749ff86c62692369c0090da527f616489c493f70eb41d58383125127e610380f1068527de31785d9138927063df89c093eb206c3fd864b13e70d8c1cd4999801226624f1c9e3089d27c6331862e93df078c44b49ed86ce0da42e84909921224fa4f5c6910cbd270e0d383a08f131e244e149e983ca13424f3c33b067e06144f2c0ad02191e763ce80130012004435049e382122786253844a93bf1a2435949dd8b0e273a368c6d10731276e17a831a855713ac27782ab0a75276616489d890eb0b0428e887493b323543fd864b06c60e624ebc58706c60e6436889ce93ab1a44355883693a714dc2e849d187820f341ec49cf8ad214cc2da49cd8cc21ab24e5c63303d20c4a4cec00913390d6604083590c42180c12e813d0695272624f84a110a9271e02781a50235271602a823c8097012c11c42bf857e019413c49938fb626a44c949238626248c1f049c380260044004867e9383004c00880090d1526fe30d86668d7716942c585a90a5614a43df89a900261aea4dec9af023526ee2b5820b0a6e0cac41885b493731fec32588d8933f1ebc4cf49b7934a26d632587fb104526ce164839892230154164891093630e4c2e049af8bda17ea4cfc9a9133d26b617d80cf063926ae338854a89fb13f4000c0010c4209724d4c5a50b5216242c5852b001117c624f80ab027a17c407c49a78a1a152a4d2c2bd0731268e41e85b493430dbc2b582ef11822644195499f8b4a16a42c4858b0a56267600980110f55266e02a83de9333004c0088676932f0f344cac05508ae0f7a4c9c5a50b5216242c5852b0da7004c36949918416082445e498f8582152a4c6c54b0c2a1ab22f5c4130bd60f3a4b6c055074224e6479811a926314742a548cd81060b7a456c5bf0ae91f5e0f2823c8fa715ac19547cf8eba1d642e547cb80de0a123ddc55d08790ce616c82d106711e6617e81f104320cfc19d8101070a024402e82d904911e161bd83a7125204044c5477384c60e2c009475b860a25b400844778b2211da3a0c30506060fba393c2eb05da172238ac705081e0a24384c40b08811c16206840908811c0e09f838706a5051616982db0e0103ee182842b01f6051405c47019106024409f8352828f11bc2c881470dff0c0c1ad46f58aba10fa378c1330252116c08746ed8aca1102374c2e706591b96173832a828f16441f78147060a0d6a0a3c14707dd1b863ed826304ca0024369c0110d5d1b1e1dc84408d8300b403b46bf8b92148c33646bd8f7e099400487bf04c6099435dc0110d151ae62c088cc8d63021c45640158e2a0052352c6e10d491a8637a86a08d171bf4345467f8de219fa357c7090f9519ee386867a8cf31c4433c46778dca19da33ac6e90ce919ae376866a8c8f162c49c43f58e0a0fd201bc0370c8d0eee02383ba875f1c041d746a7855a24c21e8c41b07a10f4e20d83d2879f104c1d983ce87eb1c0c1fa401380260fd2004c00907e9004600883f4802b1f5c00a46a58e4e0052350c79900291a2e3dd80148cff1e1400a467b8f9e005233cc7d3002919de3a080148ceb1d6c00a466b8ee60052323c6ff00290fbe1f7801487770eec00a43af875e00521dec3bd00290f9e1f3801487730ee400a43bf877e00522e9c6470ba51816323860487c719fc1f140818cfe0202000c67f0001173635385cc884b1aec212460b8d76182a32cc6bb0cb11956360866a8b8f1b042e345e18d7e178230dc6550c35189632a86248ab31af42ac46618d7a1982321c6c70c85025e34580968ccb1a2c33245e58d621792338c6b10d5d198e35886a08bdb1ac433144ff8da613fa2acc6b90ab113fe35284fe884b19e421245e98cf61092200c6770801179633a840087c719c41f140978bda025a040c5e9010117862f080808ba3179404040018ba200022e6c5cd0001174e2e980009263140429d48bd807624c220fc2fd117906fe20f81be915b0234456498b85fa0cf229ac56d0a6924e6214893891df14a447748b785fa22da44dc2f91135230617788c0842b00f410a4211807a0842109c03d042510961da8424879f00fc1e740f9807603e2334c41f0cd1108617c889880c30104030405f8082017a20cc41908410436021810c821f010c087410b8086042a115c045045508a60228228844f011411344a7883a129a219c3bd08650f261dc83c887970ee41e54539883e14e229dc41f0a7514f620f853c898f0efc26344a9883a12a2252c41d09490f461dd83d087a70eec1e940638082018a46fc15b11bd16ee20e85ba931314cc4c3c4bb09b50d661ac8080930b0bb417581e70b91171e2e380009307016412449818a82152c29882cb10a925fe29782ae8c831b4c320487f814621fa4bec55709a1)) (q (ReplayFast.packedGroup 6 0x168443088548b4306a416689df09690e5636d86d90d1219c425a83950a91065e55187a70aee0c1c37c86f70f521eb40cb875509ea1ed41e985330ad212ec3d986d1059a0aec4308a6b0db61b6434486630ce2136c2a082070a1e16844e483c1095e1ec423c8aa9884e10ea535c533139e16e42c189c890c312ec28d83c315511b4629985490d5220f42dc849d08c724e43d8419795461e9c164830d0f260c1c37b87a90f5a1b4443085330a6e14c40cb839f0c9a193c32886610ce21a242a584b7096a146c23184a114d623a20cbcaa30f4e0c1c18687930da22184299853705921bdc3d6818d032e069c0d081a90e421cec2e8865907322b043264ac58b0a2152444c66701762222560c66114470f3c1ef80490f62284e06c813291d327242f583c307b1218616485b9093a1ecc2a486b50d5a194c3308829073e1c840c6810508a204c41e6804907bd1b4616486d0861b2a8c3d38577060e0c3426b84f50eaa0b244308ac10db9218616483650ad61bdc3d487ad10c214dc29888e90c76202c33886490a960e7c28d819703522724511885491d314c416483650ad61bdc3d487ad11d216dc250849f14262b0632988d8952f035c18e4a138ad6199c35a854b0a36284c535c66d00a619641e783de91d314c429b82c906ca15ac37b87a90f5a15542d58585065a03c4474868d0d6a12d42a581970352259e28d885491d3194c3198829073e1c840c681a1025a1cec05d80d710f21dfa430c3650ad615242dc85b50d5212743d9855510160cb4078844d084e1ec2186c7b50a662a8c3d38365060e1be41e987b30f620c3449c8721093a069c2dc88610969168636a86db0db21a44332867109a60f842a481d900920ac4124430795461e9c22a85770f662b145358793060e1ed42998ac108ae1c843d8830d8ad6109c424893901e2040c24e84a70b72121436e843d0c7e037c54b43078f26259c55184550aee1e9c27a875508ae0b2439087b1084e0c3421f843d158e00cc2d088e9000a001c1918307159313042b3430d8176037c06c877f0e7607a40d0830c958f10fc21e848b07952b0e06e843f004e04ba535c4550aee1ecc5618abf08ae29ac39087b109ca0414213833f089a0c0417f81890776129c06e848508792b161af83650f262afc561c6f907a629ae22a84570e4229ac3d84ac18df20f4a55fc45508ae1c843d8810514d613941a04abd90b21eca556c0c111fd2a660f488d292cf2a8c3d3896705861db454c87b0933b26743d84a978dd21dfa4b3c96715592a3e27a857292cf2a5c3aa8aa30f4e069c547857309ea259c2a44a8f95462a3c3d34abb873e20343744ab9909a0e7a55bc86d06212ad616489b993722ace173881e94df069c0d087210e76117c5374ab18b1612142d2499f933e1db254bcab10a1a2a5c3d84ab195622ab6556872095632a8c3d381a705922a3c2a54aaf8ca60e82556c575155711743d94aa395461eca26cc8b90d361362554c4cf149b1a4c35688b890ef2a9c5268959035621dc1d44aa783660b741d64aa588b21ec2551c5bf10b21ec2550c53f09a1045e3d487ad10f207a402a84570c6218bc2fe86650bb2045c4e383e104720f144c84a9f8582271254ec6991537186c4e2496d88ae25b254cca97133e14a44744a978b4616a42c488e892db069c164896c952b0be449541d383a62a4e125824f0142017a474c7af090a23a2488c45712212a462f68686951f2a141d04a8d830e129a0a8c1510475245648a83a0933b11643d948e9891626722f9c7930b021e9207cc80b076a23a4197832b0b9a05c42f980f895170c6c3c54a89873a2a1e2a58a858ce2193a541c8170b3124e622c88248033030c44b83a1003224e253ec2a314f92a060f7831292f30c0c4bc4a7f860a05041ab4a7d83a209b253dc2e706ca0cb253cc1f710d529de17a833a91470bf4451489d901e227253ac3130c6229ce2fe8689022a25342584a7182f2042a537c0d9087929b621d843d149700c41e546f58dea101c3dd48db92b20cec19e822511b5145628a8a4a94d704144244a6985fe0c041dc42f185e20bcc2e34a678b662996421854094c7233c530c8470a85297e2fc8684944b0bd44ed831d03ea289252ec2f5063a276c0fa8a4894b72014365859894b31664302c8470a8113ee28c81e90b322074187423385ea046408d80f101760cfc527820703b208ca09ec34901560d1c1a484fb027a18143394a578a3e2956160892e90c7218c2574a538e6a26b43354a518e7203843504a4f85ea0c7a41ac2c9106928562cb86c90d961b3433086710d120f7c2a58541095e0ae41658533142929364ac83aa949712f44f44a4981c2033c357436b85de0daa1b6c2ef01ea0db2523c66d097e1722522c6e30e7e2152509c6551452284c42a42b7856e0d9c1cc4237842a08da1a5c2ef0695290e1b785b486970dbc1a54a418a6216d20b7c16f069128fe20a84ae947b0bec3504a3b882e1502513c4bf144d28e619589910659068e0d185d093f327e408c4a37847a070c11d4a35842a08ea4fcc9f904750db61b6832c94671f94009800900220052518c1a7073528be1b189b28da71f6c3694a2d8b12162c4e046bb8d761dba515c2c105921dba514c37706ea178a513c1dd09a1289606780e10f55288e2c285b6944306841cd4a1f877a0efc2b34a1d882a) (ReplayFast.packedGroup 6 0x13941e9450985fe0eea1e8c005001e080a127c24b0142093a1cec21f09ea0e74284833b0682158c02183d109dd257e060872a8a1313d4284821f055a25044abc4ef121b011c1e84509843e13d43d5895707a102d6180833b055a0cfc05a89410a1214ea1cec21f073a230e180890c873b13d42bb8893151e087c1ce824f04a2230c10f894109de112419f834105fe0bf41d183bb0da207e404182e09127087c27a87ab09da11242b1833e873b13d42bb845d08b2224c10f895f00822b54224833f06820b9417f835f0776009402c824b12b20ac43a387c103420e7432587fb0e561e2c060831095ab010410f84f512be1eac277855b0ac6130c19f833b143e061415680590121224e27a8577043e257c17a833f15aa224c224882e9127087c17a833f008613d42bb8853024a0f4444984ef03f607cc2ad8a1e95ab13d410f82f5067e010c4af810707a220ba4ccc2f706ad1d163a2899895a713d42bb45c382ee170a568c05508ae046a567c58d0b2228ca154c2a50552075a566c1e905da02f418945e98cda17a42c1865a9597081c1244a47897a291a563c2dd05aa25640488ac182020d0255bc10508b62122555c49f095d25ee21d843d078202ec4bd84d2954b04cc0bc812e910b10f421d80bb0782221418b4a1583c207bc39385c7017f02fc18847b783c217223d9c1e909a91dfe0d981ab0121025604a854a8df30ac4128459383860c3a2bec42708b210f228bc57d0a2e166208bc24b04a2009402f401b8f621ecc22c81170eaa006c08885930df215dc27a83d313d51bde33885fa8b97082c10485ca8217061c085419786222adc2cd41178f662a9400d87b300aa2aac2c98793032e1edc37b85190af61ec450a842708f2120421e873b0176039408b877e9557115c00d4a6b9016203c19784dd140703c41e6844e844f0aa411349eb884e11642a3c9391092151c0c3843d08d2129a178c2f1065d21364e78533140503e617386530c6618fc07c8398908b036422147ad902a184a2f2c8a5139d006e390801b0bca1d523d4c4cf13d60f622f2c1970f6e2aac42288cf0d9619c42bb85e509ea1ed22f2c84511710f560d880d9025908c640a861c845f166c2cc83fd08f619b207cc32b045e0c3a07bc56d041a23841ea84dc80371c843d9845d0aee065c3db884d045a164c3c986f70f521eb428c84f714d6167c26b82b105920b2c15c86c30d921b2c36687a7107a198434986710d121504298857b0ad6006c4e48ac08037289c40583c30bca1354267801b046208bc2ab80f907b60cbc07b85ea958b0f6c11884d49583251c259835f157f06341d34847908e22e2426c7b1084e213255ec57b0a320b242cc881711b12486060819b12420c5a55bc0bb08f210f2557c317061e030c3934aa38bc617442e38a998e4e02f41884a858d2225f64be830e94df146454c45938f62164c55e4a6b925a167a512c6930d92233a463c1e909aa231c52d4a2383d208d24efc3c1088126c629b853110a9261618b89850621267641e8946928b18cc1874941898214ea479c39b11e60462422c1970a321eda3d5c4f509e11b46156838c8a27144c46745938b261ec22d6c53314b1164e0cb87b70f6615ec37c84590aee164c27a87b507a614642998569104a22e424e88448b271ecc22c8577032e16b439086d10eaa01543aa87b3084e1edc2bd86f90dee13dc28c8a1508f2120421d843d0e76038c06883cb14d21eac1f483eb0986164c2b348618a3224ba362c6c50b3d1ebe28c88a5119d177e4a088ce8b5b2aac3d786f90aee1ecc08285df0f4e16b40cb87b709ea1d5428c82c910c224ba2efc1050f5e1be426485df09ca0cfc1a0830105fe0e944ac87ab00ae04c248fc5970d8a12ba430c1970af61eda426c479090210f406c873a903315a4299891e8da3065c4d887a708ae1c8422a87b10f66109c08286d1089a2b0c1c184a707d211a41e5843a8edb127441246d188aa1ebc37c8105099215dc55f83d28d671a542cf461d8a32233a2fac4810bcd178646783651031177e22e87af0df216b61e984c88b4317d43744547889e112c0c380ad0215145655b8a308997213425a44c988a2113c4a28565031225d2231c1f7063501ae2f085df00d50e5601883e907950c361cf8a850a8d0c1e2c18ac4832f26740cb421586ce0aec1cf41a995220f620cbc19715461e9c2bb8307072a1ed427a87550592118c10a81a900a612d434686850d0e186c3308671047a0f84266854a842b2a8c3d383070aee065c1ca87b509ea1d5423182c9042a1a0c35584b5095e152c23c850d0b4e1ec42ae8a6e842b2a8c3d386f7032e1eb44f683070aee0e543da84f50eaa0c3423182c906ce1fec34885150a9614743b68215099212d4557868c89932a8c3d38577072a1ed427a8755061a1e4c37b87a903421cec512877f03d2134c18783c50e4d08563058659097e13242658215046a186433283cf07b1145655187a70dee065c3d689ed0cb20c1c2bb83950f6a13d43aa84630d5a1acc3308689096a06340d381a10e42288c39d446385920d9c1b486f70f521eb42d685b10a921aa435a86ab0d5a194c348866108c606a41d044638bc623a430e84bd0a2a143c27f8a2704b50e5655187a7032e0c1c37c84d707a60e5424e84630f650e562b4853306ce0da437b87a90f5a0e542d985830b0a))) (q (q (ReplayFast.packedGroup 6 0xb243a8480788be201c483c4f70aed1f2e0c0887f053e024405081328e2b0a0c131800d12961e641104063801a001c45980630ee625e418189e504c60d4c059855d027e1c542bc89070f861f2c19e898d06ca21843d2498d8732192c40a861d0fdd1f2e4f2806312f2098c1a9855d001a001c4598773027e1c543e180750562252c16487628e2b24a438a8155074d09364c689c480c70a0c13187cb05160724031800d10fe09340c0829f028a2794181800f10a60e3a543c4f70ae51f2e006850d00c6098c0a282b106be27943e587c293cb109c22c815a8f972a1c1cc424d84c6003400388b302c61bfc246801280c70a0c1818263001a001c459824d0f96018c14482850392073c27b8b5f002612342048b61080a021404180a50efe201c181855d02b611041c7845913ca0cfa5b0c883100e0d440b1817b0379201e2b381bf100d2d7e2c785010ace201e279842712190a0e131800d000e22cc181807500de004c44184c50dfe163c0c0841f071e0aa415682830a151f2e131800d000e22cc18181f112961f2c03a8013098a1bfc1548b5e849b098c00680071166201c0f8894b0f9601d402f8013049a1bfc5afc1810121201e4038907801a001c459858d091e169c463c52b0a52004a403c573000e018c131800d0b820e94441806f014a0a2420284188deb1d9c512876484430a7c110440784c60c0c00682a9050a08860a2838e82b70884131800d000e22cc57f8407087612340ad86ff0025101e1318303001a001c1e58409080e102c48c8289039e21fc0b183510acd0886131800d000e22cc4bc877306a6163437a848d00ea04fc05d80d901ca10ec1e0840912320a240ec81f1056224a411088070ece1cc43c889fd0c261fec348897a900f231c3a88701100e0c5a463c907118e1c72483c9070c2627f2483c6910e03146426a42218e461f1c3ab8519120e27120e8c1c903a208843e5870096bb03040cd889696b711744864b5990da2aca5abc5a3081a16925aac05307bd01e60b08165013601e25a9c36f0fa522fe3fd8815117e0c425a8c2f7063928f6242848b0f39031606287269167050c2c88741116517ce16582b9139116ce0a6879f1082039451e831d05ee16cc0fe803303f61dac3768753091e1e942f98a5694a30b7c1d34a3d86460c6c17c8a508b670be451e42998b6e0a642d946ff8b1e1bfa5a7c48d090e1e725a6c26105090e2e282838a92c310bc4b0499d946226743244b4b8b8215d2291c57b0a26233c2cd852308f621525a4cb070676075c152838c968f079c0ed85c8968b07d40fe801494f7232447549498606130c0f8894881ef18dc31d86910bb2198c07b84d293e315ac53d44dd897615b4106887913e21372306c2070c192d0e0a1847683a7001c0e9487583ca21d254ac00d15291e660068798912713d44494981947626020e9c1cf03a52c261d88b089363105c4d845cb807a172a3fbc56d0fed272620a89c8964315845904a95801e2a52522c74314891f3e37387ce8ee70c0c3b9487d8d8a21f2495c00d1255247e16c891e8bd700fc2f546b181061ac2524c0e5149103ee06680fa95ab011456a4acf8b1e2b3a360c40b0d810f4e02383d29683074411446178c2e0c3a59fc65b0d1d2cf606d81fb063d2cee4d78118967309941ad4b378a52168a2eec5dd0dc92cd6041805d021e04c2463c519118d11c60c48471094d2cce1be835b039609b227fc4ff0d1d29961bd82fd0675260e53285b8923f07e44c148e988ae15ec28c8597123e1b2436586cd0942198433886890a8212dc2988537034a23a2598c50d11f527462bd851908fa11ec4d88a66872b1164213839513a210ea1cac459084e15f44f1839508752c964c9877490f721ec10e82d5164a00941254b2f8a3a293458d4b2d8a662cae2bd8b298a322962593c4ef09e2158c05a88538d8a214a592c08500be21ea4bac95912ea02421c2c2fd043a0e1419d4b2385fa006a590c43b087a00c405683be963f14344d54b1d867615942254b1b83da147446948778b7e21da58cc82d084e116427a83d3162f24e44f183e908d2292e2be8a4b08752c561d483ab05aa1dfa452c8a513b92c4e24e88629623130c10d84ec9257003c4954893912615da587c14102c92c36289822e949f07ec0738a4e961711643964b0987860f144004b07867e061419d4b058af616ca581c1a715110b8622b82e0960307cc0fd83bc8d6710fc21e83c108f21acc2674aff887e10f420383ca8d8b010c022833e85c3067424086c5096d093e125824f05c12bf60ec831e94b7146452d8aea95e7092c012825092570bfc495466f85fe19ba086c21f067d02ce059810c8da3087c276833b067e0614368417f85fa0dec19e833b043a086457982d705ba0244380817f040a09b257dc5690a66146457c854306be1aa419d880f040e261a57cc57b0a322132439c2f910e52bde0708af694c7146453149998b1a266257bc1fb06452bd63e082c30ee9289628c8a2515d52bce3bf83a695e30e9c157877e95df1f042df87ea95db10f421d80d307712bae28c88d295d315ac51485e3094216da571c5190af62b8a573c56913112b96161877695c7165c570c5690a661b0c40789868bbf14cc2ef8986821b05fc0864adf8ce222e256ec2ff04460cfa56dc06102612b6606c857c95af04b4011813095ab) (ReplayFast.packedGroup 6 0xa0c00f829f03a20d7c4bc857906a60c0c076840f081a0a3c14540ed84c6001c14181450e0622ac00f829f00c60fac29c815b03a20d7c4bc855b0606003c0ec828b05c61034051816701da262c0908906881f0ac4207835f001a108c0b380bb062e1ffc36485fe8847170c14e833a881f1e3c28c840793aa234a14fc263050605140e8835f06060a14147c1c9067507461418263028a1c0c455801f07d62d9c006853902b60744115c1f513b507462ca828f0dea08ac28682890562074457c87c4851f076414284bd08461c52115c5950dea2d8437b415b86f60a3a0a2c01f07d62d9c031800d04c60a0c115814512960a24142840f0a1a07640fa8539051e0d7c44181b302ce02ec0ad8761053e1e3c29988d30ada15ec4d1868e853f21e4314880b12ca1fa2147c263050600340a2828503922bc2115c01f16ce0034131828304560a3c14f887f080e07c4455828b027e2dc2203c28f05062d9c11584fe87ef21b4401429f929613fa147c22b16ce1654131828306a604fc45587570ea60d9425e85d3050908ae116800d04c60a0c181828f03ea0a14502822b03ae156c5b9422b853a08aa147cb67001a098c141828f0e2a101416481e90efa0d9457c428f84c60a0c5b3829f051214341fb82c916f60a3a1fbc7c50f2a234c25d820d0ada2274347429f96ce018c158828f0a320fda0e8c51916c1007e00680071166098c14180130ee613142c7801f0512142c14f81d10a790cc642e88e4851f1e3c3be85191209074600f8263001a001c45980130dfe04fc1478b74803f0a0c131800d000e22cc00986ff027e22ac3b9835f16ce0cc400f8757028a0744142876503b22baa00fc28304c6003400f81f5050a05141818263001a001c4598013098a007c0fa81d70ee60a0c14282b10dfe04fc1988b67080e0c0c1118afb0f89007e1418263001a0cc400f871583b20a140a281e90f01007e198800d000e22cc3b9835f16ce007c3c082970def2bac3e2401f801a001c459850d0506098c3b9835f16ce018c0a281d106f6007c441415b95d61e8a00fc1b30126007c46987e8803f1a3c41e801f02b61e3a00fc6990c661a3c38a87a313ca15ec00f4331801a001c45980130506098c37f813f11561dcc2628b67066213fc14782970ea207d420344ff8b2a13fc2e9c1d90de913fe1af8263050a12f6158880686632d9c00680071166004c286828304c61bfc09f88ab0ee60d7c262830304b60cc40eb82a90456276c5b084238f9610160f4878e8663003400388b316ce14343b9835f03b22d82194c3310aa20ca2171c28503ae0a74171425b84c60a0c03182970606096c1408a8a852f0a5c0f4806316ce0a3c14b83510a1a0fde1ed8ab30f3d0f6e31787ff100a1b2447343518506098c5bc828a84b7096c142429783a225241478b670eae1d4c4a481c10a320b9c2bd83650ad6178446786c30d9e202c41e86530c6627c419585b502da0e64401830f01520a5c166801d0f9d0a3e131828f0606130c11181d70502018c4a48b790ec10a3e5b380630506252413183030986088c0eb81d903ea0a245bf876084b707445be401f85ce02ec0b38479050a0764144850d0b2e2d8c36486370d561b543498a3b0e022d7c1d8801f0a9e2dbc19680a90b6e05cc2e541d196ce15ec12d800d00c6001c00782630506051414281f511662d9c2ca828f02ce03b43c28163060625240ec82890a1a074426183f7080a0e9c1af88830d4e0d4405283db0ace108c3c5879f141212f4173856b167d0fde12d800d00c6001c00782630506051414281f511662d9c2ca828f02ce03b43c2894903b20a2428681d10986004c3b984f90a020d7c44183db083202921edc04909e60f343b083f70daa197c27f83db07621c1c3cf83c30ad617cc2db44ff8c2608f21fbc78b0ec22d8c3cf428f881e124a12dc00d000e22cc131814512920a0c14281f500c607445b38345038206340d8877f051e0df415789790ee614bc2bc83f70ec20a140ec82890a1a09cc395878b0fb21c1c3e48b8108f61bdc06180bd0ba61724339861f141212f412d84fe8def2b4437b854097031f6438387c909ae23a25bec28300c62d9c0ec81f516f20a042868b7c96ff14345328b7d8f161f045bdc26316c20d7c4bc85790b3213ec36485570d262d7a5bcc063001a098c14181f516ce0a240a2878b03b214643e08b6106be25e42bc859909f62dde36485570d2613425bac26305060a240068007116608843b94b7384420d525b3c063001a001c4598b67118e1faa5b8c40d02c52dbe2ab854f065525de407883d1032282c1e6897696db163c29d4b6b901620f44f88b69929a16da5b3cb6700c61faa150c2a10a752d9e131800d05060a240a280630f8216342d38263001a0a0c14481450b1a0a2c1818355053e0d6c0c0835f0562073c0e48063000e22cc00784910026142c297838f0ace10cc476872b10522d9632786710a912d8e3fd881510f2165c05d847902cd2d864d9864b0d2220544734283801a001c459807505061dca4a4c21b1291298e2998a62915700344a582d911552d7e14482850a1a07642684aeb8af6273c36a869115d527963c788790f45201e57c87648f9726cc3248715907a056e2bd89ce80c70c0c131800d00c6036422f815b0ac215741aa835b0506060438a87cb05120a140e48806931b)) (q (ReplayFast.packedGroup 6 0x4bc0108164809315443f3845f0ec61f0c16481e90f9e185c0c681a10092284c3a44551872a154438c872312d60b24187862f0ffe19c432685490b5e26ca4d1c427156e2b0c272850911d9266e22e898b820a0f4c26449898ad21fb24bac5690e5d074e21381d282ff05fc0228a6492b3158c10f84ef15e614223b9c7150ee5255e0b0816502f2026c0de4509860214224a9c0090022004c33d48078022004c00486788a9f153c403494587b60c3a49ac22310a524a60218047089d24160218045068123962d2852909121b4a46dc2c31385236624589c08997069c265839a8a8f109c2a3410b8216112a0e9c48f0b4e137c21d852b079505160e98144803f074c00f48c783a6254a462c1d3118d08860e982209167074c5b3406383a6018a455c1d3158d21de0e9887682ff074c0bf48a183a625d2264c1d309911dfe0e9877e913f074c46d489d83a627ea004c1d3001100460e980109133074c4d4488983a624a219cc1d306711e660e987988027074c009478583a61e12443c1d312b1220e0e988a090fb074c43e487f83a6227a20fc1d3083d21760e98882905f074c417409183a60242404c809061d207e0ae816708de052a403c1e90a3213423adc1d312de1d6c0048a1e8fcb0f0422146f9822a253425a44df887600c421e4395872a15ac26f87a108b21e7a1cac4df0ad20e543f684590fd10e561ca86f909be044410f84f50a9a1f943f587e7112614bc59446f98222137c1ca84f5043e1f9442b84f5043e11543f387d90e0e1f243e08893034e14bc37c868d0d6a12d42a48541093e128415d82cd0a36143c42a46f98ca61be44f98b228fcb11640ad8b26872b0e5426f876308b21d823c8c7ff0d92187226fc5690f22137c3f447df8b7e1fc23c8c39509be2b4c3b044df8ad215ac1ca87910fbe137c2b483950f22109c3f283d3127211a44f147e595a615a41ca879109be11e421383950ad215443ae87590dce115c4748767091e1ccc060819d14e618c418844df8ad215ac1ca879109be1f7e3d187df0ea502c605883030d411f7e27a882c89bf15a41ca879109be1d941e9884900862c6226fc569072a1e442be8427087600c41e583e913c6011c53483cd078202ec2a787df09ea137c2b3845707b21ea433385190c661d9c2c6881b0ea91f7e2b48395105a1e463b18ad30fd90a9e153830e8c571164213854f0aa215f421d80bb0782221a1cac7cb022215ac40f805508ae0e543ef88070c5627ac3e983cd018223fc4d7899a8c57207c02a8457072a1f7c40384590aa215d42df81e90c561f54213847908ae153c3f2877313c613e41e6899b0cce197c330861b0d221a144e284d3095e0b2c15c83c30f21201e40f85510fde123c3a4862b818218aa3efc5510fbe11642be8aa901760f041f089cb0ccd1f7e2a787ef03d21f7c3178805166213421cac56b100e207c22b85510f2a1f0c3e3842708b207a41ca8479091e1cf4060819d14e90e562a88395111215f241bc5fd11fd18ae0ce862a903f1f243ec88070ad2015422b81e90f961fac577881f0cce1a3434c83df07c2205c50483cf07861dd432b89930caa11e4555481f83d215444a248178a9e14744f44807859207a402a86178aa2185c11e47e587e612143b947df8aa2207a3edc7ed0afa1fa23e9c7a50f3e123c39c47cf8aa228041d047cb8a9a154427d47bf8b1a169a3c8c49f094227245228713091e1c1a3b9c7eb0e9a12342438a328e2b123c242848b0e891c0e3f7857d0fd51be62ed8653067e0cec078835f02320e7c02486f88dff0bf419f46f789ea212a37acb65073d174e2df85a28b870b3415d850f0a362722121c5bf14ca0dec42b8243075114f60fd83e489ff24d446744ed843e1eaa25ecb3306ad11161068988884706c41d340c5818a0c5a20ec0d71169106e05d8878881f10ac1de43ed85ee246a1f2c0db0645074e20d841d03a50d4641f89b507310cbe290825a82a3081c0a842f385ee2a5a171c20d06510a7e1778b52851f039445a428383d208e20e9c1d30fb509ae17383650fa5096e15e81e304ed08ae46c8817119d074e49c87de822f0bcc079832e811f1584229408d8606045c141858d011a023c1f283ed0f7e16fc2d185a50a5a098c16b835b02b20eb2047c00d011e1f144398781003e2cbc3b7408f8b7e096a046c283022e1634181808d0b4e123c24887db051e1314135850b04560d52046c1d3011a123c3ed408d8b1a023c04683ed07ca0e4c2d2829f071e25e4296429f87ca0fb414f841b083a0c0c00382190a5a098c0eb85610fbe112c476856f15250a7e0f8852c84570ab429e41d383a60a3c181858d098a159c00f829e83a7007c2c6887306062d5c24885a708120a7c2b3822b087615bc22f81d2853f21cc14f842704570e4c3f4853315ea1e2c1158774853f1fb414bc5330f1a2b941158776851f007c2c68013091214b42d3428b85ce2c6c0f688c485071f9400f877b022e1fc44398b2f0f21096e5538883162908ae28e85430d5607463488b1a82e32c6c34986ad0a3a0b0c41b415b905a24320a2cb07070a0242090c5c1151d045e261821b09ea13bc27683030aee2d6c09084450ace163c5b682a1010a045a090c4c30436255a00fc303003e252414b812111321d42090c01f04b60d4200fc1450456007a076c1710229007e5b38263028a) (q (ReplayFast.packedGroup 6 0x24294826509820a2428582210a5e0d542dc88310dfd212e425896490cf23bc004484b8a6618e436b85b88c3f01243cf425f8c3e19b412f832e904f08344c343f787ee0e6a404c58700351bfe1728565129e0cb20ddc0c903751b161648ab9096918b61b287a08b5700ec01e83288ac300b41e544f183fa1aba264c36512ca14cc278863a83770c1407f81ba88eb26b418e832305f21abc4d281fd0ee90e3e0bd838e8867050c56c441d901620f453d440f86ca0d8c3c941bb885e266a0a2caff006610fa044c2611681012654580490112051417a831f037604ba18fc05b0082037c18f81f3081e2bfa097c0df025e0c7c59e804303e62c041dc843e8377032c07e812e81130124545808913521f0a044ca8b00922b4c02480451516022402d805d07a6132423a884b048a091c0dd80fd0202047c0488aff070a15842b28b49077906ee4458433067d02260448049008a2a2c0a2898b083a03f408087ed052e16ac29984bb01ba07e409981bb0146026c48f8035040e0f044c3869d0d22133c286828c8b5719ec10c81f0883b04bc44580cd01ba19ea0a2c9a90fcd02260248a8b083a11d402e805b008a212c06c808915fe091412380fd0ac215941de8145169111d65458b2288670c0433d441d95160124022898b0866040420e85ab012206bc23a81328b5708743f6829703e20b44316867a88eb04043f68a33043207c414b4433825e222c519408981b204bc09685ab00b621f42b28a69087d021e06c893a808b010c02280870112241437f838c883b03f4064812e856f15542a9880880932a2c2ba85c11516012420f841d056e26d43e1441f85ea247220eca8b0092107c00d841d086626d43f3443387a613243b183630fda1d2450882c90342209a20fc2f508ea2b1c2c6898b001e276c0e781cb086501260248a8b083e2c643e1441f80921f0215bc98b0f85012602488130b8201245458b190ec62a2c0248b190f1a29d40248a8b16320bf436287dd0e161f340f482c9056e1d2420f81a10d321ad41d08915141215242a5864b00a614dc28d87fb139203144f68b30856f16342ca80d9108a219c1e082b710ea1dda598c39b0c92192c41e87fb11920c3a3ddc0d90f752c662a88b18964f1c9c5864ad585922182481c5c1120101265458b230aee01243f3460994e61e32024ca8b020a0124264890315aa2b5c1a0833f0dfe0d7c2b2801b089a161c24e85b70dba194c3044b2393161f9a264c1050991107e3198653083e1d22561c9fb087a236624288d8936b0bd4082809f09922b7406580db077511d617a8ac70b1a0c6c00780070986072c48184338ace0d6c23a8432833f194c319819e920704142648add0775107e3ee870b0f9a067a163c9fb120610f215bc2fd013e107c59189b4833f067c05fcac305da02fa0cfc2b7033e0e6c16383a09647107c45980570cf5027e082812f025a027c43e47bb891e1eec2d34b19820a0f4c4244b158bea1dea481c7150e8d14262b2850912052c1e567887e8c1306341af839a83e307c412482d105b20242108c5c70c12084257cc1f303f61a2a579c1f303f61aba578c1f303f619ea363c3bd0d8d16ae02e81af0251136e2a985ab09b527d64fa801a95d711743a44a45857a2912151c2fd06aa0cec1518b4095cb11743f34ac983422b2256cc48902c12b2615e83a0958f0bd4362858d116a032c06d8a1e818f02a406342c7858e27b20cfc191033e1742561cb47018b03141874435890a122c21a89fb0ace0fd4004801300220efa555c0730d5d2a9e041817b025200940304a938b1a168a156c21f16b613d41564a8b88ba062253ac01b14e728bc32587fb14c307a446a4a4587321924325883d0ff623244114a338192035433d49ff8192035435749ef88522d0a433c2fd01fa219a436c2bd13dd05be0f188d510da27fa09ec16f0279284e18f81fb15fd27ee2c48ac8918703944574049820e01244614935801e24d24f2c0d301ce287a4d9c0210f19266e0a080b89313122c44649758a560a32446c009002627923e5c0d500ae06bc095475b87ea1d6a2a7c21f1155094610f88ab04a10e560da81ad0121008601083950a9e21642ba845d0e55153e1ca872d10261f9a010c395004225d44c4899b0fa500861ca80210a9e117422c872a8a9f1cb40c4c45f0fcd008601081890b7e15dc27a89fb0f9622342a787ca911b04142648ad511da0d0428483a515ad1f2e1ca87cb0e31153e2b5854d13661d4c28c888d0a9d280608288a293f70e54398856b0f4a15443f541898b7e1fbc569818893cb004435249d5825a04cc081805d012113c633884f0908b123c42249cb80ae04ca4dac1af026518ae530859889e30b242a4402180421f4c30b839509e21174569862b0f9d1f4e2b4856b0f451f3e2b587948c5715ac3a9856b0c2e07a43e582c90f9e1e7c3e9862a8f9f06843e749b388f212043cf8ad90e71185e2b587a089e315ac38f402180420e54278861708ba26a608284c9134715dc4a0c4f507a5185e1ca897509e213d4416872a89e3262427a821f0e5a2b4c5ad82ad89de13c42b1833b055a25022d7c1a113e9154608289a3105906263e58762809313942644021872a00844ba898908ba241a010c5510092117408285770992139447683410dfe1594284844d0b7606241c684a7010a11a456b81bb01aa) (ReplayFast.packedGroup 6 0x23aa043c5250bc101060c88040806b00d4043820f025e1f0a107c0870f8600d4016845b01890756294826511de0a1c16c8076810f00d404385c1102504be2e08858810f00d4016808708be03143c680df025e1594055412f81be0c7c097842b142503fe0be84a6810f00d401680490612117c37b80c50f420d9404381a10bba0d945108649107a04ac32786710c961fec01e87cd0fda083c29985b90a9212841668040810f117c37b87ed0e92021c21482970f7614ac2948952818b268c21389391092061c25383e9090a292a020c5e30ba228540624035806a240c3f340358c3e1f041b2802d03761e2c5728ad30fd214cc01a8a210c92202c41e89f10b7203c424e87e71346114201ac02d15ca06ec3f38747005a2b4c3f4878b0f82187c0248577165e1dd401a82e706ca04441c4801b0b0e07543148649103627cc1cc80bb031a0ac4099812d0082091407889d50dd218dc31c86430dae0d1c2da825512fd00d62bb89410436040c02180ff0b2a22cc01a83bd07de278201ac1f90069086e2c6844f08a215942dd847106ad07562c382e706ca202c320883d13e20d2413885f10b6d06ee439886f0d5e2bcc1f241af95e20c8a095c417082a16e207fc42f01fe15dc4a0844e81ab086c277403580b603540398aa5026600d40d7809105a225d41e440fb85a22d32063c5190b2e1a543d9402d805a031a05fc81d1005018e21387c2805b018c01687c281570514191402d8156018c3ab80490f2a2a2c21383ff0f0204ac1af836f0f4e163401680bb019a0374345830307ae02fc0ea87c506ba13742dd83cd127100b621387570afa10fc242848b138206ec016868b01f6129c4b0402d878200cc01688ef10ea1dba095c0630eae012454580ab07fe1e042138795025602ec06680dd0d16107421380bf0f8a0b8c183412b80c61d5c0248a8b01560ffc3c084270f2a04ac20ec7a70b0e067c3148ab2833f202c41e8b690dd104ae2be84850916270402483ff0f02109c3ca812b0c5206ec1738823033e1dba0ddc4c507ad067e21f81bb0f8a2b0c182819f0d1504ae213843f00921e5440582e30dd21f140788ac3017e113418284a70d1605f4013812a871f1b0c2cd40f98a3e167a031ca8b00c62d2a058c4d707a5018e02480630ea602ac545876311620ffc39984670ea1018e05880ab0092018c07c840f071e1e3406f889b064621040fe867a871f1ddc15e89a50c9e19c449840f98f1a037c5a84063816202ac5458049083a018c00d858706ca03e2031c06306ca0e3c3a4418186aa06041ad406385ce0d9403189b70eed018e422858d091e169c20480870852018c29483f4883b02c402487a0819310242964063810e1eec03180c908520ef42958529001102c60558a8b01620ffe213892901be10fc1918841063a00cc17c83b8816302ac54588b1084e0124058877d0e6e0d940d083ff0c921944405883d05c61a243c7841d0afa137c066867f017e006c23ac58716d2230220ec42708f2121424584b30f12127437f89fa87ff288439b42e3901610744a682e283b70d945b540b180922a2c05580b105ce0d944db84c908ce0ffc0ed446786ca109c0d0839b0c92192c40587fb13e2200c07880bb089a15f421f8469094e020c0be812b004e01821ffc8b1084e1cd43a580bf07fe033406e867687ff109c05f857d087e0b1c38a83050cee067e016803311dd02fe26183d6816322c439c81a10f361e5c3798427033e1a6405f840f03d202c43d182c90742225c32580bb0ff615f41878a3d05ca27ea058c1e90b1a12ec2698885078228f421f80cd01ba02c442d86a0817f1bcc3cd88b10e721e5c0cf86b503420e6c32586510ff602fc1648467093e12842a485310a6e152c33685d107fe014c04b446783d22cc21ebc30310710ed60d083b4837706ec42540ab81561f02183c62910f102ae0558760847b26c418385b481572a2c055823d0c3d0ed61cd864b102a17d211ec365047a127451087e70c92193c4b0880b0ce21bfc1da878b0592152c28e8775084213c418d43b586ca0e3e5ac8a20847b0d940d08a210c92192c3268651107a1a4430a86890b6e154c2c3801b059226e43c582f706360764269823d07ae12d20c0c181029108860e586a0815702ac3a3420b81b6119a0ddc3b50376155447540ab8156031a0ddc533139e0ed434f87f6818f2a2c5a540ab8c3e0d9454580c70036161c1c786dd0b6e16d424e87e7037602ac3c541bb81ae2a5c23a880d0dfd031e30f8a8b018e127424f84a10fce06ec179878b05ce1f643e4870706ca26dc3ba801f13fe1abc0f482c9044218dc31d86910bb219c45048a23047a152c105805312cd0886039800306ca27c437f80f10f961134418842d0256059c012849110cd031e30f8a8b00921f9c1b282f30f16212c3f482c905ce1f243838111037626dc3ba801f13fe1abc00180170442063455d839f0c92192c40587fb0dca21e410480c6876b18e436b863b0cc6083426d89ce83b7006c2c380f981f21b742da80ab8b0e0d9417389b7145e27644dd85310c92076c0f3880b0c820ed42d588c106920d1c0558000906316340c6887f073e05643278b1f0b4d0e3e3298a2e819316340648305028229fc1ad826504c20e3c0ae816100ea1224008450b860a050459c8010844301cc2c6816702ba124424485bb027e))))) (q (q (q (ReplayFast.packedGroup 6 0x241a26dc0dd1395128e1c980350ad215ac4d9878f085a1df220fc78f085a1e320edc06b03b6101e010839300690e3e3b081d583d207520edc02d0f1501ae01684070e6201ac38c85030e55068e2bd84270346076c23c838e880f01ac05c841e834715ec01084270afa02ec0d1406b8e3a02e40358731080e2ad438f4407845a1cac4b5840713b21c8417e84db0916121444684a313f5136e116896b13b21c842c682c90b4e14342a586b50d5618cc54244078e561cbc203848507a6136c3964407845a25ac16489d9080e1c8428687be89b7109c4f141d58af613ec28c855709fd01ae0ea806b0e3a0d7c1b1872105fa0cec10382c90a32288c1ffc7ad119d0c1e06880e30d4902e6585872a815723142d34049817212342438306805b02ac024839309b600b401a856b0fa61bdc3a9402d8156136c22f8049072608b401683ff0c2d136e055804907261e7c2b5803489a72af43cf40ab80921cac05587190a162c2c055841f89ba1c62055c71f06ca075439882c91616107c38b81a1073e193c338854b0a3a1cb438d84270842134c055441f81ca123c21e85650639075655e871e809313c426d8393083e1d840ea87e90ad20122288cb2d0fd113c626d872b0e3213c4285c7310a07114439644f18e322c2c26ecb2d15a61cba26dc4db09ba107c3f487e708ba26d226ec3930ad200d226dc4c90e561cc402282c90e5a116446187170342136c26988b489b7108438d851d1511134e07380d30d4913262bd8ad48947109c3964477905a1cb2207c7ef020a1cc2022c39306be0d8c022422186be0d94207899905ee16344358b5106aa00bc0578220861b0c944fc830d0c16064a156c0090026287a0eac2ad15a505a60b4816d0aaa0cb2014c8ef0052075212dc2c104b511c62b68826847b04ac11e43298ad60ca20cfc021033d076e01081da88cf0dd44dd41d587d60752228c459018911161db8a46886706145534431804216820f8c00d03e110be17f8934885b11742a844258ad2111220ec58d06ad0f960218b208793008437443998b1a174a1c2c40b0ac10bb6176831086a3140c26341a386ca068c4014329901620f419485b5040e14bc3d5433994062062020c6530c660e641cd82cd05760102198c52b0f390cbe26b8a868347067c314408985fa0cec15183530b1e022453e41938326068a186ca3714690c2e1d883b7099d01ae164806b07310c1e285858f002109d602e813284d3135c27b425f87e6163c4b4425b83ca147420342558e6607ec33b424f849e07dc0f981fb0cd5093e3a781fd03ea19d2122c80b107a0a7c30685b4817305044ab8b0f017201d42ae84310a1508c63448a1c845f10bc083844c808b006c17a858d13320d5445a80af13b6011401781cb143d06e64398323063a07ec0fb82fb0cd505be2d2858d133d006600c87c0814b14ac4e040938a6219b2036c727084a196a00cc019006a1cac3f5806d06ca1e7c1b1801b05fa0d7c2bd87d90f921c1c2e08093014a1d8419d8a8f040e14642ef87e8814b0b240f389c3109e192c28887fb102a08bc54c8b4681270d9c1b4857b0fb21f243838093059a27b455787ff0d92148a049c9c3109e192c28887fb102a2abc117406d946201ae118864a80b31afc39380bd0a29006601a80190e8e0164198801a80b31d1c0dc872b068a1634035835f06ca1e7c17e8357012625e445b816f0ec20cf4059810702121abc43481490672016403680a507d210620b7c2c903d22d72049c77515ea07b45ae406b8e8e0304510864b0ff60c5c0f4876100d61d1c510864b0ff6192441e839d060e0c42035c8030f3d006600c806b06be0d941b1879f0712006a035c14d006a1cac0d3806b0036161c4f98649107a28442da87e70fd214bc539876106c2224c3cf406b8fce00d43958a310ca21a2432786710c961fec324883d00321634171806b0562024c2d385290da6050c2168477093a128c4648951028610cc0b2806f0379024e00f858d091209142858aaa80d716340d38457096e11e44d385a6803300d439581a70b2a1dd457a88db0ca21a2400c835f06ca0d8c1b483670f3e006c17e858d11760d5c1aa814300d61d84046838504da0e2c3df8479124901ae12a88db0c96188c0a681a70fb21c1c0f1886d04b60cbc13a80c30a1a01ac3df8093092221a413486d2803300d4395877511b6193430a8649107a2bd40a681a70032006c2c389d70b6a14bc0b7879f049e08b41b0416f8fce1fa4449816f0ec1006601a877500321e7c39588db0c961fec0f68932849f1cac3b081e313f900662c68345006a1cac17e88bb04be1d841c288690126115c3ba88db0c9220f457a81a70032093c47a8515043e0c1e2aa89cf0fd1093e3ba88db0c961fec324883d034e1f643e48707017a093c18588c909420c1a127c83d0eea2bd43ec87c90e0e0c3c0ec81df049e17242e687e90a66273c2a985850bd21484186425f8eea236c32587fb0c462bd43ec87c90e0e078c1a885310a6e26dc5228aaf05d6127c12f42658a52099414343898b1a0b8c00f82fd12de0d5c0a1875a86bb13d410f824a849f13d410f824e8663257c2d7431f8aaa0c52183c2c30fe6192c3fd830f0e4e274c41f42e389220a5e29585a6848b124424486d30dc214a4144421b8b0a127c2db420f87f20ff426a40d589ea130c06a41918662) (ReplayFast.packedGroup 6 0x2f4020419383de1eda0b8c1c7038613420a8c3d308a5053e59d83dc8257028c0de410987ea004415640ed82d603b2049c58f0125025e2c78b38811f05940b0807500de2c1a026c01f0ed5011600f86788083172439381df061d00b62fa80c112e100660268019011e114404b808f00320114026802d0082006c095822d021205340d383610f4104ae2c389b3121a28c4324883d142216d43f6852f09d904263d0878d03361d22020c457121a042409584f50b1a1f743e6870b0f1a1e840d380410e92123c2d3850d029e14040df85630555053e27a87ab09d6081c25c826b0c6e18ec31e880b0d2219c43448649099e150446884b5042a0f0c29889c88257163417e821f15a6245c21a87ab0d4e169a084c1090f42115c2c687dd0f9a1c2c3c687ed051614cc02087770e920b8c24785a70a1a14a44c18953093a27ba084c11112560bf42c684570fba1f34385878d0fda05c402087770e92123c17185a70a520d444158952812f023c00c804d08a200640478045005a025c0fb842110820c8c064c0e70cf5025e3bb851d05862c0a047c2210032011401683930fce025c00d85870e0e1f643e481a708ae03243f481090f3e023c1e6812f0ad604ac3a3412f95ee26b443986ae82570bbc22b85871216192432684cb1016190441e8661093e0a7c46088cb0b6a0f6407981c50a622c22047c1a7045a0d8427a8587121619242658329025e1274078808e821313d417a8893105e139c36840c98a66273c36d86d90d1219c425a88b90b86152204bc39314f21dd457a851d1605024e282835a8033025c016804d008a04241c9812b0ea2008400c845908ae069c3ac86e70eba010439988af019202ec4fa40418042069c060839b0082132c28a81ef0d1a1b7424f85550e4e1fd404985b482570424016804d008a025c3b0845911861ccc22b81a71216132c3268651093a19843448825096e0f3423c81db07b104260168097008a0422090c3cd13d5042608481a705920e7c328868908ae0ed425a83cd0241042602a82c90e0e1f2441481a708ae244432789130d8a1bd41e184cd0ce2128424f88d11361025e022802d0212006c04b86090ec5025e3b1845700aa025c1ff81d90592069c489409780aa069c1648913073e0e5c324864d0ca220f42fc86150d1204ac08d8233047600743e687a11322025c3a4814f096d042608487630f1a069c02a82c903d2244a084c763034e0154164896d122602ec0ec8320808b0134016836300360424022815108a208820a8c35f06ca04443d0858d05fa0cf4059835682130544022836706ca0d7c11084590192109c11881930211032621389290b1a123c0e980c8821306e42c68459084e1d4c3a782fd057625e441c835707a613a42dd8343045e04242f783e483730b2402a81a703d224520c9c459084e24a42c682730326123c064c0870b4e2aa41eb84c50191064e213845903da0b0c5ae87330dc61cfc3a1873900aa096c4fe82fd03721d2c30982c703261fec05d8984846316343be87510f0e1bbc16682fd00aa1da441c8979071225bc2638737131a135c41a864d0bf2185422b830c84430e4c115878a808b0114110415186ca0d7c1188245022205443f38369057a1e821b4c4570ec60da43a442bd87120af21b4c05503d224820a8c58d02221df43a8876905fa01541c483570e6e2634059883502a20d0a166c1a70ea201540dc42bd85fa1634247841d0b4e0d54059838b14fa0d0a122c76300aa069c0dc423186ca01143d041b983ca0af20d1c7ad0fad022617e8089067904be2b582448243127449c408981660222026c121009a0e4c09787ee8337066c06083f6832f081c5734087837210f202cc4590fdd0136090805908b2021c01681a302220e4c02689eb03aa1d4c4a085c10ae10136090805908b2109c2bd8087005a075416682bb07a62b4c3ae86e70eb228c4118864b009a1fec40a8b27032d0b360ea802d08b2140c0f081ef059908c6010840683b70f04554405989be021c01680590a0607bc0f0862d121a15ec3b187a10fba1f343858519165a076c46787ed0b921b0c079832880b3137c043802d0042115c281823106d207840f7857b00421f343858a31133a192c24f8815119e2c34289805886d30d8c00d82fd06d108c62bd8a190db6069c118436986be1d8c48b850a807f00fc01c83de859b0d9c1b4857b0042146459688cf0d861b3c364883d0c661a4c50c830b059a2a8c3878ad30dcd0b3616688608a172cb43f645038a3213fe4678b771289137e0ea80868737066c06088950735021e09084ff010d11d641e880b08e9021e04387ee899321cc2644397872e046215ec2bd1229132642080e70029128e26f8aec876b0b244ca890f105106e621d84df01a20ee2043c121072604bc25184c902421d8c3c6802d076a069c3d08749010e03940dc43b58f420d941da44a38242128c27fc393025d134e3c78ad30ea1128e2648121165a1fb43c682f50ec6246c1ce440788ae069c4ce894d11e50aee22c8427162d04861c981210457008400c41db8a3208ac2f082bb0325048609081da87ff0c8c18d82f9149104863f58393024214420edc02d03b61e2c3f587610af6079428c877509a629743a38a831069076e3f587610a320ffc4fe406b80660ee2016c02d00d6076c20384a289e302ec3f244dd89ae)) (q (ReplayFast.packedGroup 6 0x72e010821914ca00d20c5c779004a1e3c3a587110316231c0d683ab0b7e1fc41a18a0f0d9d062e18183a7072a06b410b826704be14e4157416f88be0df442e839505ba2cd415e83cb08060e1424d4045808a1d2c012878f0042072c0c580e902de1fc42408679017600943c785190b3e1b3c3198317100610141b3416f84e60d141b2816e839700c415e87ec83170dc4022874b015a09cc1a280bb03161fc42df816e831700943c785f50d9e18cc40188a30f45011607180d10089032e065830e82fb0dec2114151884e116c21e406d804201b2012c02506e105262bf847b0b2d035e2c38634815f24043f64025804a2a1c0a487e8804b02bc3bc851d0b7e1fc42bd802503721d2c4d680d714aa1d92057c0af0fd1024e17b8b5110d60dfc46f8093097902be420839708420ed419140258e5e02bc4378151074a00943f441518e5e21bc54388730a7a19e2012c3a10292037c191831d05f219e401284330de102be3f48711108202bc191831d0aca0be4035843f08b21fb2057c1490eca21040a880af0176039c07280df0cf21d2c39782f908420c6c3bc81cb06aa1ed40be83a9014606dc04582de82fb1f7c0e087e10fa21c3c15d4151815e1f843e8870f07561fa40a4876502a2070417c8421063a0c6c48d87790176037c0e5874b0e5e0d540be87b482a32104388867901ce0c8c18e806b0aca110421f84790fc21f4438785bf08be1fc4474872e82932104439867903f620ea06bcaf710e619e2057c3a10f461c442af831b063a00bc0a487b501ae0eac1d381510eca21cc0fb88c70cf21de405780ad0a3a062c24e88a70fbd05460a887b50abe0c6c18e802f01761f843e8870f0fd2210406f83970cf21cbc3bc81c102fb16fc15d87f082a3157c1e840d784f605243da80d70fe2162c2af831d0aba0e8419080ff02a1035e0c6855f06360c7401780bb03b21f843e8870f02fa1cbc43780d7072e19e41cd874b0ef20704159876482fb0e842af831d01460c842ae817d02220f240db417d82fa05460a887ec84f7157c18e81490f6a0c6c01783a904f60e5c33c8779038207cc3b285bf0fe202ec1eb872f01be1fa21ebc7e10fa21c3c15d83d187921d2a0a4c14904f721043f4426d84f60a6c13641498b22157c18d831d005e0e5c33c81f303960d4c0a483c992361fa20a4c1490116020c0bb8a5087070eb41d58383118d0ed607386788577079415d43a18fd20bd418d831d005e02ec0ec87e10fa21c3c48d884101be1d2c1cb86790e5e1de40e0887303921d94429885900321f142df8a650fe20aec3da439f90b21fb21cdcb3d03e619e21cbc1fd03ea19e21c4c3490d6e16621b8c0190f890da62c8858f100d0d9e3b287990f450d962df80348443205434881e504410d8e28c84ce86c3008401a82338a3a08cc4f486990c36078c54f8722846714740f18557046625143e3423385821c8c0f189f70aae1c8c0f183130176073411987c086a31a4440a88f085db02f4176418388e6060a1a1c48101f1070e1d683a9036a21720a1cae50ae902a656b8ada811f050c0b2808f00e61d0200ec14b003a0dbc460829f119616d405481c309f90ca617d80d314250c8608e80ad14e10c7e052876e86330fd4009800900220ee41de843a861b149c13c83fb09a90b8e2ae858b0b1211043828009079508ee165823a859b0dbc23a42c98b0e290a06dc5c101b608aa08cc051034a0462052c52901490b1e3e1845904550afe46b880281b721643e140cb8ffe0afa04fc0cb006a1f0c3e7845d05ea027a065c0cb01b61a2c17c80350ad21f0c3e787c5044623b215fc6c90be90ab65248746852b007c38d426b8b4a12144c4423785d220820d0c1a10741012600f804901c61a2a0e6c0c10f82123c39e414b86e20d1c14a85b4815716a42d2858b1189019e033878103b202ac05d814b033311643e1414b95a61f1409587c7028f146452d83db063d04ae22887c281571d5c0338781005e07fc10183d10396073c0e6814701b2007c0558579033216242c588c5091e270403a8289140a052c095816283331e9c17484fb0f8d02ae3d382e90ace20ac21b80ab0f8e063e2c084fa828f1e040748081804200d2033c02f0176076406f831901a60394135868b0e7a07040fa81cb039e0afc23c8439086e051c033848b090a27042c4856680cf1dbc3d387571456147439186fb0f7a1ee43e38581055a16740c781990d861b3c364880b0c4a186c349827704f2234c12b80670102268402a860f046d051e37e8147030216345a542bf83b2037c135802f01a61a2c0fa81c9039e1dbc3ab8a2b0a3a1c8c54e88d309aa1f141e082bf0a5e150c54d86b4857f13cc48682bd88b22aa215dc19d05671204156c5250b02167436786070c4a0afc09b8257056609da155c58f030109ae0698af884b7203c41e8ae71032273c5058207079a0d7c24e8b1c848b038c068868a846715f43e1404981a201220f8c21903e108c600c85bf0edd08be2c6858b0295088629288e6842b059c0bb814a83bf0dec00c87c682e705cc1e441db85c623942d14049860a01220e3c459038d074e416849d128224e20e3c82d1282151a0dfc0bb13bd06f606088028373146417041a7911e207440d419b88ae1be2020c51f0586236c427864b0aaa15fc3fd88150622030c28b85990b3e155423e866d0622) (q (ReplayFast.packedGroup 6 0xe2207fc5870295036e0b5816881af00f410840a5814a097a05bc457086d027622b8118812f15ac164408f8ad6035a01ac415082e036a015c0350e52025c3ae8413011e00ac3f18519132a273451d4035813a00d43f1409d8042146420a84170af6299a002c8570009025e04b87d904be027204bc0b7012d036e32e883d160902de01080a5882e104c28c84bb09b1027641687dc812f1f8c015808f8fb221643ee4035805624043ee402b8b7e001600c80db004200d4002858d003600ac11b82330c5e1d5c4028b1b058e0d9a015c021006a08ac002858d0036025c2c5802a800b008401a822b000a006c1748587012e123c3e1842708b222bc04380bb062218a4047897704f5025e39e81990e46067406082e9062218c42fe86890f86109c0cd8722811f161c3ca836f0f8600a6213819e800b0014047822b012e1dbc18f852b090a00a2002c0050ede025e115836102561d5a002c22b10660012047c063045500ae010803504561dbc015848f063e20cc2ae8a2d058e01d421e806701a223e448c829b0092025c0b188f70306023a04bc0ff02f2023e22687c2809308bc04880a302c500ae247859500921efc04780a480530b1c536400584561efc245848511b20b1c35e800504ca0a24033802b00520c14181868a8053025c15580b715fd00161158021006a0b1c3df848509161af446c84790e461cf40ce80c10052001431880778d122492002c58d06120c4c45482e50f2a003c1aa82ab116e0e1c00282a70122080c04e88ee80531af42c681d903d223bc3ab809d0d8201dc0148005087e15940c0431583d22892022c04503560fec1f8837d07510b66314880b053d0b4649b8314857f0e5c0ad882d016b214c05a82be854f0b64168809082470e5410e81231101069e4078ae6803b0ba42c08021111e069c15386c31016190441e801c84eb06d413a44af8a3e07b427f44a5820202a218ac5d70629128e43780df08be0c74191856505f201ac21f42218442184a243c05d026111ce2b28395036a0e041ec427b84f611ca23ac29f1182084c0798a1a88e70bfc2b3435787a60d5a22dc3a315821072229c101012107460e8869c88a324945488994886f01441ef443588b220b44a08848803f01140e181ad07e1003e0078263003e06021c1c4270acd000e001838282df000c0b7404580060112047c003011d01ae001806a8387000c0e140878006021a219c003094510be00186c6873b000c1ce439580060e52128c00304a110b600189e4883b000c4634407800622aa202c00310ed100e00188a087f7000c3bf43f7800629a2159c00305650fd6001889c87e3000c44443b980060ee21dfc003077d0fbe00183ee87cf000c1f843bd80060ef21f2c00307cd0f76001878487b7000c44343d98006220a1ebc0030cd10f4e001885c8123000c04843d18a12041456b404d8f26013439c416d894205b4258410b88b2042c22743c98006161c1b782ef077a0efc1dd880b107a0a7c46088eb040e03c410b867b08a614bc24e85bc840b0afc10285070a7500965888024821b043401243b5922e00921aec35d0049035606a802487432b74012439f93f600921cec54f00490e6e2178024872f2564012425184a200921b8c42d00490da637b802486cf2b4c01243179292009205ac0b500490b761ce8024857f1eac01242bb951e0092159c89f0049089611280248547139401242238446009213dc4c30049087e10f802484cf138c012425f89ea0092114c4d70451085e2798024840b13bc01241fb89d60092023c4e10049010e2608024801b0154470400b81862a02001c70d001a002c00186af008e010c22c884882ff0064345416f83860eac16e885c817f160444840af89e20f82020c5870039009601280410fe202fc057872e808305fc05f872f0fd20dc422f8041090e05bc54683d482ff01042ca80bf0e5e125c22f816f07a611a42538187109212920b7c3d302fd02be3c78021015d02fe1b884570fd2010423c80bf02de1fc42f386cd0d12010423c83d3095e12740bfc9390fd902fe3f480bf008211e4012878f0b7e1fc445f81a70bce17dc3da86cf0c66200c3d1837b114603c408a819d0e9612340bf83690545072e165854a83431b3434b88f082df00943c780c10fd2123c3a540cd8d06249205fc39f0fd102ce0d28195136102261b689c706d60222020c0410fb502be1b280ae808301043f44045875a0eac16d885c8083010402284570e5d0106012878f00821ed417480bb008a0c4431486310ffe190441e85fd0cca1b2439787ed004a1e3c17480210b0e052c13880b30eca11442ff87f08167271c044c5eb1329011602087b500321f1405d80250f1e0364409874b0b7e1fc424081a6808305bc3d180250f1e01143bc80cd0fe202fc39787e10fa21c3c02087c5114602b4532837b05fa022433c80e30062238c15e8a7d01660812044c37b0cde022427b882c82df00943c780450ef203343f8851f01760afa066c18b06e102fe0228779017600943c780d9019a03743a581a10f4602fc3f8816f0eca078c18b87ff0c9a062c56487c4831716342df85a4817f02fc1a1416f804a1e3c3d182e70cf20084388803502de062a0d0c0dd019a19e406c874b017600943c781a103961d920d0c0250f1e0b040f183170ffe193436483430fe2204c2df81a10f89) (ReplayFast.packedGroup 6 0x16c001805d005e11cc08e81450fcd017600182470aed00be02d8101083a00bc1ed83a6805f000c099805b03b204e4088802f080a0172017c05b02021074001802f01fa03bc0fb81f307ca01ea077c003005e016c07e81d9027203bc40985bf144a1fba03dc41900f6126a06ec3e707de0f9424c831880bb2894207405b91020e5402381890261011e001823f00ba0f6c1a04003808e000c0748122808f0374092820704320874094805b072a011c09c8a330b7e1d243f7848115c5011e0828487008d04a61ca827508a604b2092c45b049201741ed805b07b1037606e83db0746017409440dd81ba0404092841d025315bc12940dd867a016e02d80dd0492048c19983a6806300c41fb40dd883a06b402d8101025204e40bb80dd0ad20bd43c58407040e0b5c09c8533130e1a743488b1b0ee905de203820705ae0bfc18082f5027219fc33580210a6607444c3405b80b60904203405b82460c0417f805b0cf611741e84139873a0d741ce813900ba091c1cb82b28273097c128412f88560ef2095c7210e2e0a5418341278eaa1ccc1f6876081d30b541ca40df8b661ce2051ca5f0969024e2b780048113087c532407183ce030c454404b83d6012a032c0211279013e027823a808f0f6c4ae8402803f0e440db4017803e00643e080e90fd6011c3b080650f6201c400b831b063a054c05d802f040207240e7857508aa050c39580eb012602243cf839b07420f6c22484470366085c1cf82a10759022600f8775058207944e286110c26186440586910bfa199440b80888127011c197401780e20d7c023876101d21fac00f856305ca157c17d82f505f215d42d18b570f3e1abc29680170a02024c395832f16b6089c10b4093803e1dd416081e50f9206444e286110c26186440586910cca205c117832b016e081c1e6821680e301943d880470ec2007c3ba82c100321f0407487eb0a3a0ea41d5808b031a028c1eb82df053a161c03885630abe0bd42d285a316ae1e7c23c852d06de0fcc4268495042e06c41e684510e5501c600c87c10752007c023808b07560f5c05182df053a063403287b10ec21dd416081e506360c7405d802f0402073c2ba8a7708aa049c3cf872b01be23f410b85fb079a17b44ca406580321f0407487eb003e0bdc1cc858d01262d5c1c5852c808f00643e080e9008e1ec40498070808f00643e080470576007c3ba851d00ca0ac41d4835f01ff22e442189dc80cb161c15d8533003e1dd409787470a3a1c1c3e485450d521ad4355883d0c4a1a4413b8279061a096412b80651392282a023c0e90fd604bc00f81d90636157c2d285a316ae011a074c01f0eea14742bd80e90ec216b415d40e98af6295a04dc57b0a3a29543b04093803e1fac2c68a9301261692038c2f707520eac20e86b102ee163c1a9886b10e609b2023c52d07e6125200fc047003e14643f5401f80321f04210809b14921d1c022872b0176011c286801f0f6216a42d185890b1611e42af86d3063615d40fe819d02561abc3cf80ad07ea01c416d887c808f00643e08421008a1cac02382b105ae1d8404d80bb01d223fc15640e9935617ea04dc421064603a418e404780321f0421080450e56011c00f87b107520eb404d818d03fa07dc357876105f60c7405d80ff0fd616a42d1847908da16242ba86d300e204ac3cf40ff919e1b3c2ed857508aa23f204dc28d050e026c07f407187d60ea41c0807107b503fe0bd82a481d307f4053c2fb0d5d011e05387eb01fe15cc395852b0a521b4c2c585a508d6076c00f842102721abc17d831b08c60c7414080ad00321f041d683a902f606dc0428391067e159c07480468273076c3a3819d0b4a11e400f87b103fa276c191879f017615d4095c45506de2494340868d107a176c4ee88fd02330aec3b040ff88420112053c421014e1abc00b81fd13b60c6c1ff879f05ca1d1c00f87b10b0209cc38387c90c3a0dbc2b586c30d920464320883d0d2604e41a380ff139e025c15d85310ec2289c00040a780321f0400f87b10e0e029c17d89ad06361d1c0ec81f705021d841d4835f0c3a1b24349870109a228245138557058e04ec08c4045841621bc357401f80321f0400f872b008a1d1c13f82f714f221ac18e876103b202ec2408837025509fe17b87eb0712162c549899308de0d6c13f831a87131fac2c687eb0b462d5c29486d2870f120c101867c86fb0b9c010885f05050a96152809086c300643e04359810612920b2c9c5137e265203cc0790e120592198c52906610d564808776805700ac400431380561112164c02b0ff10b1e0158b08855700ac474429b8056274213dc02b15d1099601585ca827b00ac09e422f805628e2115c02b145108a60158854842300ac1f14203805617120d4c02b0b9d06860158654833f00ac339419b805617520c1c02b0cd9060601585d082d300ac1ac414d805622f209bc02b026d03a60e4822881bf0bbc1b78190814b24043c6408b8116233201ac14d01d100ae3ec87dd00561e1c01a845709461ca201ac459084e00ac3c38413006a037c0a8843f08f20f040d48a3e806b11640c081690fc61ca401a875d014a15da01ac18100aa05a43f18413006a0f7a0c0c54d02d21f8c20b8b2882d7109c52541698fba00643de85bf10b21f62020c56b0081052e2b583c8825714640d041198b02)))) (q (q (ReplayFast.packedGroup 6 0x10cc22c867a847f075c0ed812e8467162411941bf8812103421d4077837e01da06ec0dd00ed00961398024811b023403b423d866201da11dc29700ed01160228076801f003c03b4237854e01da11ac31700ed08ce59b807683e307c403b40ab815601da07dc0fb00ed08c64bc8076844f250c03b421d84e628aa10cc89900ed08561f8807684170f7403b4201929601da0ffc96f00ed07f644d807680df01bc03b41f984fa01da0fbc2d300ed07d6294807680e701cc03b41f384c601da0f5c2d700ed079e144807680eb01d403b41e38a5601da0eec1f900ed076e0fa807683af07f403b41c383ee01da0bac26100ed03a607481c282e705d40b941d1850a01da0e7c583148106fe59b826a8173006439180b9115906b61ed83a8834f108403b41978a960a4c2a0413d96a2006a00ec14d11aa007423d813c829b0b9c065413d8ffe1b24314864110160b9c2bd836f111e1ff4460847d027901ee40e87fc809f004c00480110775012e3e6804f009605340ee8055047100363e6820d032e1844027804b00f605340ee800c80f7065c308820d097615b415c8535144608d4351878d03b218fc1b5807a832f08340d341918ada29aa03cc1e5058201e20c4c4bb0ab2282a0bfc9411059054604f8722829721040bf40dd84e611e42108151108203740fe824f168a0f941f383ef0a3215ec24c8597051e0fb45a786c30296006a06ec84106460ffc06e41518842125c4d6860302a10376073843901b905461f283ef0925053e177836f119502ce1fa807680631e2c3c6845900622162057c56b06ee08ac13282f0814b14642a54087864e013c025814c8063065c28c80a50e3a1e0c377878b0af60624155847d08f600c43be856b09a611e43c186ef00aa053c05780b314cd00c60cb80a50e3a1e0c37785190af61e2c0c482ab08f6120439b847d08f20d9c3a88055029e02bc0ca81a5053626c44d98983084e15f4554835f010e00c4111833a815f015422b84b50d1a1a142ed8661015e2b420a7c47908ae12743c684ad084e24e42268aa9079a03c41e0814e814b02942ba81970f1614642bd8189083d029605281970f1614642ca81910b8215ec0c483670ea202a43c6857b0efa15ac3c5851902a2109c2268103035a11e42cb86cb0d9a19c434485410a9616c41588abf096506b6213843d15520c841e0887500ee0fc41d340a9815212a40c3c4a707d211a40b540a9810606b40c380a8832306440528197803221920c8c35f0efa15ac2bd85190f1606241b387510f1a05463c585190af61e0c37781910daa20542cb84790902054406c8736832314642bd85b5128e14dc24e849f094224e41e681910a9626041e1847d0b2e1b243308693158906464a384a1093e15ec2da85370d561ab440a86610b2e11f42558b550479062645c878d03031aa4213897682f316042d6416f8b0214642d6404180821d1c116887302dd05de28685a2808301043a685bf0e9221643a340418e6e14643fe86cb0ce21b3c31986c3107a190440582e90e7e1b8c25788d5062201042a087390a660b720b7c84104aa20ec33b408d8b4a2cdc38a408b8ec61c6455b876080930b142a54025804a01dc04587610f8216545778077058202343c581e302de1ad430d89c5009105be03b81538a3a263a046c5bf002d022e3e0859515de101400b82bb0f3e0a2c3c5404982861caa019c25f000900960128033091e16fc2d4885100921624072852d08120af43c640798a3a0932019c025006616fc024c48f0b520b8c428403386120094247807701a2062c2df801b0b52214428685890066012456f862f046d012624785bf10a216a42c4858b002610442af855b03160aec0ff807904de022c0eb829d009101e61d683a905520fea019c0d101c60f94296402580ee00cc3c08079048a03642ca851d04662cbc3ab825f011a00943d3852f046e28342a0407980661e04247815300c610f403c8a2d0812024c2d44153891e1104221855d00f3024c4284033891e039401986ed123500ce072816f07fe00cc03c883308120f2a03cc033091e15742c68a2d0b1601e42058153042905be48d80e505f62be419140e981d205ba0a4c481124d043e2158427021d051643c81bf0f6504e6028814c8253182c0c0412580822352086c179012103be1da81970675035e17680d705d6164a03dc86b003501de08680770e6a01ec23c877501ca15f43bb407b821a01dc39a807b14a60be448d877480f701ec3bd810d00ee15ec28c85970d86203c39a81290ed603bc3b886eb15ee1d3c21282aa80ef0494077819d00f61dec24080770d99049603d8b14821b04a40778111024a1d3c3ba810d0eee02c44f5410d8eea04341b34131841a29bc4088ae6825301ec3bd877502520a3c3b4857b0a32075443084ff14b21d3c15881d90a660d72094c07b0ef603bc0dc8734824b1da403d81d50ef5048e28c87fb0d2220545668a270f6628240a482c6823b0834032410d88b21dda03dc595021a01ea077c7750e360d5438d810d01de04742518768823b07543a7410d84621dea077c0ef021a250400c876f0a6615a43bb845d115a1dec28c857b0eea1db4533410d8eea20b43bb40ef86d21dd203dc77710b21dd202ecae10c39016e45280be808f0bd4086402f872a0e941574003800604144408047072a117409840038312) (ReplayFast.packedGroup 6 0x1a2c54a857b119e096c3614151818a1d5c1b0809f038e1f0a062c045043a054400287c70c3a01540d140bf83320d82012c0bf0686009409e400586c206640628004812714cc04b86dd0db218fc3318339118100160aa8781012600120a5c427037e05aa07cc45700aa07a4060819d155a24240a585f70bf211fc3488685141217cc25a409382aa1e041b0825f0eae009c391807901f20c7c0f18485085229b404986ba81f3097c3ab8361004e1c8c02a81550f0207a422b80f90f7e1e9c17487c3028711642be8aa901760f0449140f988f2049c07c814282ab0d840aa87c308b2031606284dc82ab05543e140b585ea087c05a415582a201141b0845906ce01e43ab40c586c203143e141538182050e0ce814a82832a34227405b86de016a020c15d008104fe0b1804082770584020413783560102037c06f008101ce039804081c7038c020413382aa0102096c1b30081049e247804081a3034402040cf819e010203ac07500810496246804082471244020410f82b20102086c13f008104160ab80408207050402041018ad2062207ec2e9031d03ee2158328801f0c0c00740f980320732078c00310f503ae17a83b481d3006457740e7891608ea032c03b007a019437940e58252084a06dc039007a08e206cc167008101ee03d881a81a70b6455940cd89120102064c2e7024a206a054c0d3019101861a3834904ba04ec03040a586760cf4112810c814300842b5877c813708dc0ee81d081330644308406b83ba03ea012c0e50081007e3b080450a3a128c38c801f068a049c04c80190eae16fc1708766803f128c022801b01360ac41618757108202841d483ad003e0394073867505f20c6c0e4817b036e21644f38390803f011400d809b05861d5c15880a1075a06341d4817b1082128c38c851d06460c7445a81d90aca0be4035844108f202943b38025003d02961a880cc8143011404d82c30eae210416282b509461c642df87670c3a1b3c30380a106460c742b282f900d610fc22c876281431b9c3ac80bb01ca039c0208675033a12040e081368137011428e809b0ece24b430e409b80321d5c2df809990b21d8a045c2bb0ec50186108862080af00840b980db096900be0ea8756804f022c02b808b1026009c04d808b08be018411680190f8e02a40108111005e006c3f78427089a103c3d28ab3059a18a2017c02701361fbc013809b0116117c030822d00321f1c0548427105a113449c8103140209a4078826705461e9404c82e70042085401783a706be0f4c19684db0c6e2bfc3fd841a8137022c04d8812813302640a9409b80420d9204cca0d12a9022e01380838032020a030c02700320184041caef028502060f583ac80c3015c040806108be22b2030c0270ece117c01387ef086a03bc081818680af128c01840279516009c4098143004f009c28c861d0d9619c445c8366804f16542e0802700ae006c3b080830f921c1c28c861d03d2008436186c90d961b3441e86930ce21a2450487b3014a0f0c15885f3128e0d7c1d3818d0362018425940838062011417980410376120407c87610d960b0433880a480af009c02b8031008a06ec04d405782de0d9c1c780278b2a170407e80270222146407584a3006202641b8890d011607a40418056813316542e080fd094600c428c857b004e165c364869306161b3434486cb0ce21b3c31986c3014206340528a590966128424f85b1013102862ca85c101fa128c018857b004e14642cb86cb0ce21b2434986cf0c661b0c0108519061620f42bd80a514b20ac41d3835f128e086c250809981321d4c014876281332acc3d982cb0de60f0c4d8408381760b42017c39502ea00ba013c47901d2009c030c4810081009e06c81b107aa04cc21e8601004e018404180a10132043c0af817d11ed03f6075836881df05fc49c40eb897614642bd88b90d561a4440a83630b2e0f04074c4790902110c06c804081c3298400d40cb885a2bf2046c0b3072a0e040fb83a880831d1c06580e90e9a010439988130e2e006403c873d04661dcc070808c819703a43a685bf019503a6074803101d61c5c251874681d7010439980e9006201140f282c104422712074c04103aa1cca070c58b11f607d40f187448083032c020873b01c21d342df80e904860aec058874913d61d1a070c0410e761464070873905ba0dec17e80ef0d3622e2070c7470a3215ec070871715d60da43a481811171038619287470222071c3a440cb80321cf202bc51900ae1b2434980ca80af1ff400d82fd14ca228c1598223020203f40da81330416015c07083430ced032e28c800309a212e42a980cb036204b4099835901fa041448680e1066a0cdc10b852f0c560ac421140e183620acc050809902fa207a065c51909a2155c45a803100060754065873281bb07a409140a7846628f2022c0dd002e029c06e81a7008a037439540a781ba029c0e180eb01c21d1c1b0839303722bba0e1c0a70176037417d80cf0e8e06741b0839306362bbc0e1848102961d82075c111014e037407581a71491029e06e81fd06460c740eb80a68297249452f8ad081bb03740d3814b01ce075c19140dd81ba16fc119885903b61214245895283b703742df81a71082216410c867a81bb09140eb81db047e03744208240848b21c406e831b10820c8c2b280e70483)) (q (ReplayFast.packedGroup 6 0x1fbc22c8427005218a432e868f12f6265c02340438006006c0258043026e04b41e9809102ea0d4c08787028097000c02280310f4a044405d80988087000c02c805b010a01043b98acf021a010c10a83a7069a0e0c3f74039800601a400e8039005500ee09b812d042a0f4c048817501ce079a01cc01d0af6000c07e8039009a014404487a08073146406681cb03d215ec173846700ea11ec23e807310f202ec044804b007600e401e837c80972b34038857b05ce119c01080dd0c6e184c11780af064e012a039c57b0c52021c4058064801f000c09d80d9020601cc1c2842f001e110203ac51903d201d41a8861301b500ae00187070f3e1fac003856b0af60114018851903d20b9c0668467039601d423d847d010e03740388879159a18dc30986d5005608bc057820902260a0a043c6290c5e20f4402827b1412068203ac57b05ce119c0f485190ad601d42cb8351017a030c36486370c261a4c11780af144e021a00ec0a9016a007401387310af61cac28c88b90e5a1aa422c825a816b02a400e80b5004e1cc42bd80030a32211c2cb87fd08f204ac2be872c816b1e7c3f58003008a00c40988006803b02a400e80b5004e1cc405f808b0e3102fe28c8003008a00c40f480bf01761ae409540bf80060114018857b016f022439640b5804e1caa00ec01d0153009c05c40258b2a000c0748b250466009200ec01d000e0276013871904be11da00ec01d004e1b7a00ec003008a00c4040807903d20074013857b00060114018872b0e5a04ac044c459084e15f421f84790782031a040c0270e3d014e16581cb00a61ad430d893e80f3009c39840758af625ca011c023042901b6001804480b301d402c402b8056171c0e78373059608aa007c55d0852003a034c045006101860f48a090b0e0084001836f11820a7c0a7836b01e6082400080610a360f1c10780690801019e47d8ab10479017e3c881bc80b703640428059959e019a00ac0d101c60052028c0d101c61a82023c95b006b050422540078ec200d400c8007000607ac02280310a32011c3cf8b2d01120d7400d81d900be1ff2023c003008a009c01a80310e561f2438385190af62cb4155847b08fa011c06180bd06262ca4298818303261344036868e808f1c1c3e482ab08fa11ec22b80470a6e14c40cf81a10cae0f3c024822b0336065407a84308093115c02881a5137a02da023c45705ce008428c857b14ce150425686a90d6a20f431985db0b6a002c454811502360dd40f08138806b1d840018045006200d401987ea806b009c01a87ea803f01440d2801e806b006400380030b7e089c040835f031a1cac5928479124a1a04343883d0ce2273c45c857902ed009609180be803f046c4d783e0802f0a7c50b80e48007005c2bd8a570005005e001802700f202e43984003809200d400f851d0006009c01286cb0d9a19c4344801711720d9c12f845508b2056c05a871f0292037a00bc049006a000c01286cb0ce21b243498027003e147419281c7121a22e42a0825f01aa14bc0fd84b90ab6158c06584d08007012401a801f0032001c00b80590f3e000c02d836704be03ac023821f08c20e8c0838af30495016e2bd851d0b59016602487070f9200d400f851d00b2016c39582ab090211ec23e80cf0af6229c4978a5909420b144d8405b806a007c02c8a8b06cd01660248035003e042402d8343019d012601a801f0032001c0248027013a016415d836704be16fc22c815b016a1e9202cc019000e00d400f80490a3a22e402c86a910b2109c22c85bf12ee03ec404409d804e0c940e3805990e6210405481ae8093045c01ac035095e00c201ac04900620064003803500b21d9c3d28b2f0117097c10f815b01e2081202cc019000e012401885bf10b22cbc0454035809200c401a8767165e015e02c8366806b00640038027006216fc59782bb0eb21b9c01a871880931fac00c80070b7e00c45978118806b2cbc17381ed0ad6147422b830f006a0adc31486310c5e1a1435686d7101617f44028049032e015c26a84d104f60f1425f809d0b8d045e0748016819f006c09e886b019e2bca084c6cb0ce2147445c40fb89922d4207bc3ad075204b41e9409d822e03cc109809d0251039e0828352819b1aa4355880b00ca037204cc73110f218c433287ef02422652006c2e703d212ec10680c5019a0474089800d0506109c22c8098819b12ec07b40c5841a12ec17381e910f2258c314862f101e20145508470817f033436940038ec2000c3cf40b391ba1bb408440ad81ce168c55881f50ebd027e00c8006804704340114085824a01d406c406f816604dc09682150359019e037807307a608c400a830502060d5a031c103002900d63ff803480bf1b3c3648633006b1a4c4be402f8012013c0098011077e085a002c18b0009008e09f81f906a5001e00287c7013e1e0401780bf06ce00143e3809f0f02001c18a8756800f02c41b08007004e27ac3e14007800a1f1c28c800705fa05e43d34007817e0d8400287c70a3212ec00380630d65001e1b0809f0f0200143e380bb028e07b40118007015a10d43e14007813e001c345402386c2019c00287c700462bec02e82b11595001e003888b0cde061411b81f1023e00d402f808500de08041c6409f817e00143e38361013e011428f80c50eae0d9c0a88a4f01f6) (q (ReplayFast.packedGroup 6 0x1caa007c0030016011401881d5000d002e002800b0006027c02280310002009c00785bf002e02e4558823300260024008803701f1003e002802700060114018800b03d2000400780790a3215ec24082d1017602da007c003000a0114018800b03d20004016871301f1002e000800b0a66006400785f50a32181200cc09f000616fc00b8ab1046621644a9400f81621fbc22c8427008e00d41f4816a8017027c013800301161c6400587670b7e005c55882330ebd002e0dc8000800b00143cf800f00161caa007c00100060114018800703d20534041400b800a000400180450062001c38380f8800b01b40188005001e020400587a503aa0062005c09f000616fc053800a803300042fa804d0059003e002806d0062027c0018027001e006400081e9029a1cc406080c4801f027c0138003001e00662df8ab10466005c0098009009e0044097810b0cf5005e04f800303c6122c47d400f8002003c03c85f50a32211a007c0270002017c3b381c70fdd0016036803100020014379808101f2010c3a9400580da00c400082e7001e005c013801d000a038400d86290c5e18cc06980b910161904402803d00c10016001809f0b7e009c00c80010b1a001403b847902a5007601380010e62030404c401780da00c400780170036009c00e807900661c6200ec36f0002161c17380c100960c4401986290ec61164014401780da00c4007804b013e000c2df858d006602b2007c0010bea1b3c3198ab3037a0272000c09f000600043e4800f002b1f5428c80270e4a0edc1d883b308ae1ea2007c1270b7e23ec55880ab043208cc0f1800d80220eba000c003001a00042df806e800300340018025024e0004005c5bf00cd000600680010006009400a8587024e00742b5836f05de119c036803111f614340f181f50016202c320883d00ca0db414f88c10436073c029820901e605a2005c6290d1e21e40a287b3017615741e080b28003003401280030042000411e85bf15610006006802500060054010850d008a00c4005800100661b9a005c36f01fd0006001800d004a00541b7801d008a00840fa81e30a1a00c417480a10b2a0e4c00086290cba1a0434786a90016065c00b86dd0c7e003a00bc5410a62152c0cb8457000609c410d802b05920e1c04a83f907c1000622b836f0b0e000c4058641107a0db414f88c1142e023c04b821b039e081c079849d0a5e00bc3238135069607140008017058e030c00f4021801a009409388fa802b049c1c980050035003e14f817108e9003600e8003001a008c0228031004200ec007876703d200e400a80488073000c00680230fd60114018801d004200ec007876703d21c4c22b8055002a014c12682b1057200e400d858705d21fbc22c842702861dcc02384f9079a11444ca818d032a1974333865f074e190441e86330d220d7c5668a27043605a200ac023003a003400187eb008a00c4010803b001e1d9c02a845703d21c4c286851b0a1e005400d858705d21fbc22c84270286011c1e681650a7e17cc431401583be00540ff8772801f1fac007808b00361fbc299858708ae2c4c077403b800600340118045006200ec020876703d200fc024ca4d11a500fe001800d00461fac0228031007601043b381e908f2007422b8055049a0ac401c801b05d200fa01cc1df05fa00e2020c0210fd6003c00d8587011614cc3f781d314cd00ee23c8003001a008c3f5804500620074088850d07fa143c1c38585093e119401d8767002a006c17481e90fd6115c02a803f82861fba00ac1df002900ee3f5800303d6003c00d82e90202097c10f82be8047000c022803103aa008a01cc3a7025a0292011c003008a00c401080230a3215ec2cb86cd0d121b2c33886c90cc21b0c41e801d0726115c0b6802b800612dc0cb854b034a00fc1644023965a008c2988b2a80470074006845708fa11ec10180230c4e00aa011c7af004500ae28c857b0726000c03e807f059e24ba011c47b08fa060c0018045006200ac05e8193004500ae23e847b0352191400180450a3200c4010857b0056251c14c807b064a0e4c1bc8195014603b2015c1830cb2000c02280310042128425683cf00560124114402b832e285c35a801b0bb6281c45140238006011428c84ff0061005602c803b01b2008c00a81f303cd003600e802b001a00e43d287670096003c00d87ef08b2109c049400f800607ac02c80f7040200540078137025a0e94048817500d6018c1a9400f800607ac100800f074e01043b9837f02060d3c04d83e68097015c3b3403980060074015800d008a00c401c87530a32010c02587930ffa2894026c05d14c61b3c0f782910c66035a025c00303d60d1407b804d00a2012c09b812d074a02440ba8353020a040c03586a0809714642bd800f074e11e41af85e50b2d010e1b384590f4100e6596801d000600ac00680450062146401c801b0ffa1b0c367880b0c8220f43198065019100e60018043026e04b41e9809102ea0d4c0998105021e040c2be8763046a00e2021c0030096038c068804300b61d8c11a867a80b7000c22c82bd070a052c1dc813f03e6043410a81e68087146400e857b0085012e28c801d0af6003c021c4790b2e1b0c4058065055500e6035842e801b0074015800300721e940228031001a000c022803103d21e94021858706de) (ReplayFast.packedGroup 1 0xc04f80010f9200142df8017156208cc00980090019001600a8001800a002c04f8003008a00c400387070002003c074808d01f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296214 : (runProg 6 (evenMask 217) (s2296214,get4 s2296214 0) p2296214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h36 h42 h43 h48 h50 h56 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296214 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z913 u114 114),(R Z1931 u40 40),Z3443⟩,⟨(R u7 (R Z317 u5 5) 7),Z1115,(R u48 Z2345 48),Z3758⟩,⟨Z525,(R u121 Z1277 121),(R u101 Z2729 101),Z3913⟩,⟨(R u71 Z745 71),Z1584,(R u57 Z3112 57),Z4019⟩⟩,⟨⟨(R u65 Z62 65),Z956,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3524⟩,⟨(R u71 Z366 71),(R u71 Z1165 71),(R u63 (R u48 Z2392 48) 63),Z3789⟩,⟨Z576,(R (R Z1339 u94 94) u122 122),(R u56 Z2769 56),Z3944⟩,⟨(R u48 Z774 48),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3187,(R Z4042 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1002,(R Z2168 u122 122),Z3589⟩,⟨Z452,(R u56 Z1195 56),(R u121 Z2525 121),Z3868⟩,⟨Z631,(R (R Z1392 u92 92) u123 123),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3967⟩,⟨Z811,Z1712,(R (R (R Z3314 u112 112) u120 120) u127 127),(R Z4070 u42 42)⟩⟩,⟨⟨(R Z190 u100 100),Z1051,(R (R Z2271 u100 100) u112 112),Z3654⟩,⟨Z483,(R Z1232 u120 120),Z2624,Z3896⟩,⟨(R Z701 u94 94),Z1554,(R u121 Z2942 121),(R Z3990 u42 42)⟩,⟨(R u50 Z873 50),(R (R (R u36 Z1844 36) u40 40) u52 52),Z3382,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z919,(R u101 Z1937 101),Z3500⟩,⟨(R u71 Z328 71),(R Z1126 u94 94),Z2365,Z3762⟩,⟨Z538,Z1288,(R u101 Z2740 101),(R Z3922 u42 42)⟩,⟨(R u71 Z751 71),(R Z1601 u127 127),(R u121 Z3136 121),Z4024⟩⟩,⟨⟨(R u65 Z66 65),Z966,(R u121 Z2096 121),Z3563⟩,⟨(R u1 Z389 1),(R u71 Z1172 71),(R (R Z2433 u112 112) u127 127),Z3826⟩,⟨(R Z593 u92 92),(R Z1362 u28 28),Z2788,Z3949⟩,⟨(R u48 Z778 48),(R (R Z1654 u92 92) u94 94),(R (R Z3210 u94 94) u122 122),Z4051⟩⟩,⟨⟨Z141,(R Z1017 u92 92),Z2205,Z3614⟩,⟨Z467,(R u56 Z1200 56),(R u50 Z2547 50),Z3876⟩,⟨(R Z647 u69 69),(R Z1470 u30 30),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),(R Z3972 u43 43)⟩,⟨(R u65 Z840 65),(R (R Z1759 u100 100) u114 114),Z3321,(R Z4085 u42 42)⟩⟩,⟨⟨Z265,Z1064,(R u101 Z2304 101),Z3661⟩,⟨Z487,(R u57 Z1242 57),Z2636,Z3900⟩,⟨(R u7 Z710 7),(R u63 Z1563 63),(R u63 (R u57 Z3010 57) 63),Z3999⟩,⟨(R u50 Z879 50),(R u101 Z1891 101),Z3388,(R Z4135 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z938,(R u101 Z1941 101),Z3508⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1135 7),Z2375,Z3776⟩,⟨Z546,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u56 Z2755 56),Z3930⟩,⟨Z761,(R Z1605 u127 127),(R u121 Z3150 121),Z4032⟩⟩,⟨⟨(R u65 Z70 65),Z982,(R u121 Z2109 121),Z3569⟩,⟨(R u65 Z421 65),Z1182,(R (R u48 Z2458 48) u64 64),Z3830⟩,⟨(R Z597 u92 92),(R Z1366 u28 28),(R u63 (R u56 Z2808 56) 63),Z3958⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R u63 Z3231 63),(R Z4056 u42 42)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1021 u92 92),(R Z2221 u123 123),Z3618⟩,⟨Z473,Z1209,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3880⟩,⟨(R Z675 u30 30),Z1489,(R u57 Z2922 57),Z3981⟩,⟨(R u65 Z849 65),(R Z1813 u100 100),Z3325,Z4093⟩⟩,⟨⟨Z289,(R Z1075 u69 69),(R u101 Z2313 101),Z3668⟩,⟨Z493,(R u57 Z1250 57),(R Z2645 u123 123),Z3904⟩,⟨(R u7 Z722 7),(R u63 Z1568 63),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4003⟩,⟨Z891,(R u101 Z1899 101),Z3424,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z945,(R u101 (R u71 Z1988 71) 101),Z3514⟩,⟨(R u71 Z361 71),(R u7 Z1149 7),(R Z2379 u112 112),Z3783⟩,⟨(R Z571 u28 28),Z1322,(R u56 (R u50 Z2764 50) 56),Z3940⟩,⟨Z769,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4037⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z994 u28 28) u52 52),Z2156,Z3575⟩,⟨Z436,(R u56 Z1189 56),Z2488,Z3837⟩,⟨Z605,(R Z1388 u92 92),(R (R Z2853 u120 120) u127 127),Z3963⟩,⟨(R Z807 u112 112),(R u101 (R u65 Z1692 65) 101),(R (R u63 Z3235 63) u64 64),Z4065⟩⟩,⟨⟨Z179,Z1032,(R u124 Z2252 124),Z3645⟩,⟨Z479,Z1220,(R Z2615 u52 52),Z3884⟩,⟨Z682,(R Z1497 u94 94),(R (R u57 Z2929 57) u58 58),Z3985⟩,⟨Z864,(R (R (R u36 Z1839 36) u40 40) u52 52),Z3335,(R Z4114 u42 42)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1102 u30 30),Z2329,Z3701⟩,⟨(R Z515 u43 43),(R u121 Z1270 121),Z2700,Z3908⟩,⟨(R u71 Z736 71),Z1574,Z3105,Z4012⟩,⟨Z902,(R u37 Z1910 37),Z3434,Z902⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z914 u114 114),(R u101 Z1932 101),Z3446⟩,⟨(R u71 Z320 71),Z1121,(R Z2354 u42 42),Z3759⟩,⟨Z526,(R u121 Z1279 121),(R u101 Z2732 101),Z3914⟩,⟨(R u71 Z746 71),Z1585,(R u63 (R u57 Z3116 57) 63),Z4020⟩⟩,⟨⟨(R u65 Z63 65),Z958,Z2064,Z3528⟩,⟨(R u71 Z368 71),(R u71 Z1167 71),Z2421,Z3792⟩,⟨Z577,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u50 Z2770 50),Z3945⟩,⟨Z775,Z1641,(R (R Z3206 u94 94) u122 122),Z4045⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1003,(R Z2169 u122 122),Z3591⟩,⟨Z454,(R u56 Z1197 56),(R u121 Z2529 121),Z3873⟩,⟨Z635,(R Z1393 u123 123),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3969⟩,⟨(R u1 Z814 1),(R u50 (R u36 Z1724 36) 50),Z3317,(R Z4071 u43 43)⟩⟩,⟨⟨(R Z191 u100 100),Z1054,(R u37 Z2278 37),Z3656⟩,⟨Z484,(R Z1233 u120 120),Z2626,Z3897⟩,⟨(R Z702 u94 94),(R u63 Z1557 63),(R u121 Z2943 121),(R Z3991 u43 43)⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),Z3384,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z922,(R u101 Z1938 101),Z3501⟩,⟨(R u71 Z330 71),(R Z1127 u94 94),Z2372,Z3763⟩,⟨Z540,Z1296,Z2748,(R Z3923 u43 43)⟩,⟨Z754,(R Z1602 u127 127),(R u121 Z3137 121),(R Z4025 u42 42)⟩⟩,⟨⟨(R u65 Z67 65),Z968,(R u121 Z2100 121),Z3564⟩,⟨(R u1 Z398 1),(R u71 Z1174 71),(R u48 Z2436 48),Z3827⟩,⟨Z594,(R Z1363 u28 28),Z2799,(R Z3951 u42 42)⟩,⟨Z787,(R (R Z1655 u92 92) u94 94),(R u63 Z3225 63),Z4052⟩⟩,⟨⟨Z155,(R Z1018 u92 92),(R Z2217 u123 123),Z3615⟩,⟨Z469,(R u56 Z1201 56),(R u50 Z2548 50),Z3877⟩,⟨(R Z651 u69 69),Z1473,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3975⟩,⟨(R u65 Z843 65),(R (R Z1761 u100 100) u114 114),Z3322,(R Z4086 u42 42)⟩⟩,⟨⟨(R Z269 u5 5),Z1067,(R u101 Z2307 101),Z3663⟩,⟨Z488,(R u57 Z1244 57),(R Z2641 u123 123),Z3901⟩,⟨(R u7 Z713 7),Z1564,(R u63 (R u57 Z3012 57) 63),Z4000⟩,⟨(R u50 Z880 50),(R u101 Z1892 101),Z3390,(R Z4138 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z940,(R u37 (R u7 Z1971 7) 37),Z3509⟩,⟨Z334,(R u7 Z1139 7),(R Z2376 u112 112),Z3778⟩,⟨Z548,(R (R Z1312 u28 28) u58 58),(R u50 Z2758 50),Z3935⟩,⟨Z764,Z1606,(R Z3155 u127 127),Z4034⟩⟩,⟨⟨(R u65 Z71 65),(R Z991 u28 28),Z2112,Z3570⟩,⟨(R u65 Z424 65),Z1183,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3831⟩,⟨(R Z598 u92 92),Z1378,(R u63 (R u56 Z2811 56) 63),Z3960⟩,⟨Z798,(R u37 (R u1 Z1672 1) 37),(R (R u63 Z3232 63) u64 64),(R Z4057 u43 43)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1022 u92 92),(R Z2222 u123 123),Z3619⟩,⟨Z476,Z1210,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3881⟩,⟨(R Z678 u30 30),(R Z1494 u94 94),(R u57 Z2923 57),Z3982⟩,⟨(R u65 Z853 65),(R Z1814 u100 100),Z3327,Z4094⟩⟩,⟨⟨Z290,Z1076,(R u101 Z2317 101),Z3670⟩,⟨Z496,(R u57 Z1251 57),(R Z2646 u123 123),Z3905⟩,⟨(R u7 Z723 7),(R u63 Z1569 63),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4004⟩,⟨Z892,(R u101 Z1901 101),Z3427,Z892⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z947,(R u101 (R u71 Z1997 71) 101),Z3515⟩,⟨(R u71 Z362 71),(R u71 Z1158 71),(R Z2381 u112 112),Z3784⟩,⟨(R Z572 u28 28),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u56 (R u50 Z2765 50) 56),Z3941⟩,⟨Z770,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z995 u28 28) u52 52),(R Z2164 u122 122),Z3577⟩,⟨Z440,(R u56 Z1191 56),(R u57 (R u50 Z2490 50) 57),Z3854⟩,⟨Z609,(R (R Z1389 u92 92) u123 123),(R (R Z2856 u120 120) u127 127),Z3964⟩,⟨(R Z808 u112 112),(R u101 (R u65 Z1698 65) 101),(R (R u63 Z3236 63) u64 64),Z4066⟩⟩,⟨⟨Z181,(R Z1044 u5 5),Z2253,Z3651⟩,⟨Z480,Z1222,(R Z2616 u52 52),Z3885⟩,⟨Z685,(R Z1498 u94 94),(R u121 Z2939 121),Z3986⟩,⟨Z866,(R (R (R u36 Z1841 36) u40 40) u52 52),Z3339,(R Z4115 u42 42)⟩⟩,⟨⟨(R Z298 u69 69),Z1103,(R u48 Z2332 48),Z3703⟩,⟨Z520,(R u121 Z1271 121),(R u37 Z2710 37),Z3909⟩,⟨(R u71 Z739 71),Z1580,(R u63 (R u57 Z3106 57) 63),Z4015⟩,⟨Z904,(R u37 Z1912 37),Z3436,Z904⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z916 u114 114),(R u101 Z1934 101),Z3449⟩,⟨(R u71 Z321 71),(R Z1123 u94 94),Z2361,Z3760⟩,⟨Z529,(R u121 Z1280 121),(R u101 Z2736 101),Z3920⟩,⟨(R u71 Z748 71),Z1590,(R u63 (R u57 Z3117 57) 63),Z4021⟩⟩,⟨⟨(R u65 Z64 65),Z961,(R (R Z2086 u42 42) u43 43),Z3534⟩,⟨Z386,(R u71 Z1169 71),(R (R Z2429 u112 112) u127 127),Z3801⟩,⟨Z581,Z1341,(R u50 Z2771 50),Z3946⟩,⟨(R u48 Z776 48),Z1642,(R (R Z3207 u94 94) u122 122),Z4048⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1006,Z2198,Z3610⟩,⟨Z457,(R u56 Z1198 56),(R u121 Z2532 121),Z3874⟩,⟨Z637,Z1447,(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3970⟩,⟨(R u1 Z823 1),(R u50 (R u36 Z1728 36) 50),Z3318,Z4074⟩⟩,⟨⟨Z261,Z1058,(R u37 Z2281 37),Z3658⟩,⟨Z485,Z1235,Z2630,Z3898⟩,⟨(R Z703 u94 94),(R u63 Z1560 63),(R u121 Z2944 121),Z3994⟩,⟨(R u50 Z877 50),(R u101 Z1889 101),Z3385,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z926,(R u101 Z1939 101),Z3503⟩,⟨(R u71 Z331 71),(R Z1128 u94 94),Z2373,Z3764⟩,⟨Z541,(R (R Z1309 u28 28) u30 30),Z2753,(R Z3924 u43 43)⟩,⟨Z758,(R Z1603 u127 127),(R u121 Z3138 121),(R Z4026 u43 43)⟩⟩,⟨⟨(R u65 Z68 65),Z970,(R u121 Z2102 121),Z3566⟩,⟨(R u65 Z415 65),(R u71 Z1175 71),(R u48 Z2439 48),Z3828⟩,⟨(R Z595 u92 92),(R Z1364 u28 28),(R (R Z2802 u114 114) u120 120),(R Z3952 u43 43)⟩,⟨Z790,(R (R Z1658 u92 92) u94 94),(R u63 Z3227 63),Z4054⟩⟩,⟨⟨(R u36 Z156 36),Z1019,(R Z2219 u123 123),Z3616⟩,⟨Z470,(R u56 Z1202 56),(R u50 Z2560 50),Z3878⟩,⟨Z652,Z1485,(R u57 Z2919 57),Z3978⟩,⟨(R u65 Z845 65),Z1765,Z3323,(R Z4087 u43 43)⟩⟩,⟨⟨Z285,(R Z1072 u69 69),(R u101 Z2310 101),Z3665⟩,⟨Z490,(R u57 Z1245 57),(R Z2642 u123 123),Z3902⟩,⟨(R u7 Z714 7),Z1565,(R u57 Z3014 57),Z4001⟩,⟨(R u50 Z882 50),(R u101 Z1896 101),Z3397,(R Z4142 u43 43)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z943,(R u37 (R u7 Z1973 7) 37),Z3510⟩,⟨(R u7 Z340 7),(R u7 Z1145 7),(R Z2377 u112 112),Z3780⟩,⟨(R Z569 u28 28),(R (R Z1313 u30 30) u58 58),(R u50 Z2760 50),Z3936⟩,⟨(R u48 Z765 48),Z1614,Z3158,Z4035⟩⟩,⟨⟨Z87,(R (R Z992 u28 28) u52 52),Z2144,Z3572⟩,⟨(R u65 Z428 65),(R u56 Z1186 56),(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3832⟩,⟨Z599,Z1379,(R u56 Z2813 56),Z3961⟩,⟨Z801,(R u37 (R u1 Z1677 1) 37),(R (R u63 Z3233 63) u64 64),Z4060⟩⟩,⟨⟨(R u36 Z161 36),Z1023,Z2223,Z3620⟩,⟨Z477,Z1213,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3882⟩,⟨Z679,(R Z1495 u94 94),(R u57 Z2925 57),Z3983⟩,⟨(R u65 Z856 65),(R u36 Z1822 36),Z3328,Z4099⟩⟩,⟨⟨Z293,(R Z1097 u30 30),(R u101 Z2320 101),Z3675⟩,⟨Z499,(R u121 Z1265 121),(R u124 Z2682 124),Z3906⟩,⟨(R u7 Z725 7),(R u63 Z1571 63),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R Z4008 u42 42)⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),Z3432,Z895⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z948,(R u101 (R u71 Z1999 71) 101),Z3519⟩,⟨(R u71 Z363 71),(R u71 Z1161 71),Z2382,Z3786⟩,⟨Z573,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u56 (R u50 Z2766 50) 56),Z3942⟩,⟨(R u48 Z771 48),(R (R Z1630 u30 30) u64 64),(R (R Z3183 u30 30) u58 58),Z4040⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z996 u28 28) u52 52),(R Z2166 u122 122),Z3578⟩,⟨Z443,Z1193,(R u57 (R u50 Z2493 50) 57),Z3861⟩,⟨(R Z621 u5 5),(R (R Z1390 u92 92) u123 123),(R (R Z2857 u120 120) u127 127),Z3965⟩,⟨(R Z809 u112 112),(R u101 (R u65 Z1703 65) 101),(R u63 Z3237 63),Z4068⟩⟩,⟨⟨Z184,(R Z1046 u5 5),(R u124 Z2259 124),Z3652⟩,⟨Z481,Z1225,(R Z2618 u52 52),Z3886⟩,⟨(R Z699 u94 94),Z1499,(R u121 Z2940 121),Z3988⟩,⟨(R u50 Z868 50),(R (R u36 Z1842 36) u52 52),Z3341,(R Z4116 u43 43)⟩⟩,⟨⟨(R u7 Z303 7),Z1105,(R u48 Z2343 48),Z3742⟩,⟨Z522,(R u121 Z1274 121),(R u37 Z2716 37),Z3910⟩,⟨(R u71 Z740 71),Z1581,(R u57 Z3110 57),Z4017⟩,⟨Z907,(R u37 Z1913 37),Z3437,Z907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z917,(R u101 Z1936 101),Z3458⟩,⟨(R u71 Z327 71),(R Z1124 u94 94),Z2362,Z3761⟩,⟨Z535,Z1282,(R u101 Z2738 101),(R Z3921 u42 42)⟩,⟨(R u71 Z749 71),Z1591,(R u63 (R u57 Z3118 57) 63),Z4023⟩⟩,⟨⟨(R u65 Z65 65),Z964,(R u121 Z2093 121),Z3545⟩,⟨Z387,(R u71 Z1171 71),(R (R Z2432 u112 112) u127 127),Z3823⟩,⟨Z585,Z1358,(R u50 Z2772 50),Z3947⟩,⟨(R u48 Z777 48),(R (R Z1653 u92 92) u94 94),(R (R Z3209 u94 94) u122 122),Z4050⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1012,Z2200,Z3613⟩,⟨(R Z462 u42 42),Z1199,(R Z2537 u114 114),Z3875⟩,⟨Z644,(R Z1469 u30 30),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R Z3971 u42 42)⟩,⟨(R u1 Z827 1),(R u50 Z1731 50),Z3319,Z4077⟩⟩,⟨⟨Z264,Z1060,(R u37 Z2291 37),Z3660⟩,⟨Z486,(R u57 Z1239 57),Z2632,Z3899⟩,⟨(R Z704 u94 94),(R u63 Z1562 63),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3997⟩,⟨Z878,(R u101 Z1890 101),Z3386,(R (R Z4132 u42 42) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z935,(R u101 Z1940 101),Z3505⟩,⟨(R u71 Z332 71),Z1129,Z2374,Z3775⟩,⟨Z545,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u56 (R u50 Z2754 50) 56),Z3929⟩,⟨Z759,(R Z1604 u127 127),(R u121 Z3149 121),Z4029⟩⟩,⟨⟨(R u65 Z69 65),Z971,(R u121 Z2106 121),Z3568⟩,⟨(R u65 Z418 65),Z1177,(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3829⟩,⟨(R Z596 u92 92),(R Z1365 u28 28),Z2806,Z3955⟩,⟨Z795,Z1659,(R u63 Z3229 63),Z4055⟩⟩,⟨⟨Z158,(R Z1020 u92 92),(R Z2220 u123 123),Z3617⟩,⟨Z472,Z1203,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3879⟩,⟨Z670,Z1487,(R u57 Z2920 57),Z3980⟩,⟨(R u65 Z847 65),(R Z1791 u43 43),Z3324,(R Z4088 u43 43)⟩⟩,⟨⟨Z287,(R Z1073 u69 69),(R u101 Z2311 101),Z3666⟩,⟨Z491,(R u57 Z1248 57),(R Z2644 u123 123),Z3903⟩,⟨(R u7 Z716 7),(R u63 Z1566 63),(R u124 Z3095 124),Z4002⟩,⟨(R u50 Z884 50),(R u101 Z1898 101),Z3412,(R Z4145 u43 43)⟩⟩⟩,⟨⟨⟨Z35,Z944,(R u37 (R u7 Z1974 7) 37),Z3512⟩,⟨(R Z360 u40 40),(R u7 Z1148 7),(R Z2378 u112 112),Z3782⟩,⟨(R Z570 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2762,Z3939⟩,⟨(R u48 Z768 48),(R (R Z1627 u28 28) u30 30),(R (R Z3179 u58 58) u64 64),Z4036⟩⟩,⟨⟨Z88,(R Z993 u52 52),Z2150,Z3574⟩,⟨(R u65 Z431 65),Z1187,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3833⟩,⟨Z602,Z1381,(R u63 (R u56 Z2815 56) 63),Z3962⟩,⟨(R Z806 u112 112),(R u37 (R u1 Z1678 1) 37),(R (R u63 Z3234 63) u64 64),Z4063⟩⟩,⟨⟨Z178,Z1025,(R u48 (R u36 Z2241 36) 48),Z3644⟩,⟨Z478,Z1219,Z2594,Z3883⟩,⟨Z680,(R Z1496 u94 94),(R u57 Z2927 57),Z3984⟩,⟨Z859,(R u36 Z1833 36),Z3333,Z4100⟩⟩,⟨⟨(R Z295 u69 69),(R Z1098 u30 30),Z2325,Z3679⟩,⟨Z505,(R u121 Z1268 121),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3907⟩,⟨(R u71 Z733 71),(R u63 Z1572 63),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R Z4009 u43 43)⟩,⟨Z901,Z1905,Z3433,Z901⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z952,(R u101 (R u71 Z2000 71) 101),Z3521⟩,⟨(R u71 Z365 71),(R u71 Z1163 71),(R u63 (R u48 Z2385 48) 63),Z3787⟩,⟨Z574,(R (R Z1338 u92 92) u122 122),(R u56 Z2768 56),Z3943⟩,⟨Z772,(R (R Z1631 u28 28) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4041 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z999,(R Z2167 u122 122),Z3579⟩,⟨Z446,Z1194,(R u57 (R u50 Z2497 50) 57),Z3866⟩,⟨Z628,(R (R Z1391 u92 92) u123 123),(R u56 Z2863 56),Z3966⟩,⟨(R Z810 u112 112),(R u101 (R u65 Z1704 65) 101),(R u124 Z3303 124),Z4069⟩⟩,⟨⟨(R Z189 u100 100),(R Z1049 u5 5),(R u124 Z2265 124),Z3653⟩,⟨Z482,(R Z1231 u120 120),Z2623,Z3895⟩,⟨Z700,Z1553,(R u121 Z2941 121),Z3989⟩,⟨Z869,(R (R (R u36 Z1843 36) u40 40) u52 52),Z3372,(R Z4117 u43 43)⟩⟩,⟨⟨(R u7 Z312 7),Z1109,(R u48 Z2344 48),Z3756⟩,⟨Z523,(R u121 Z1276 121),Z2722,Z3912⟩,⟨(R u71 Z742 71),Z1582,(R u57 Z3111 57),Z4018⟩,⟨(R Z912 u114 114),(R u37 Z1915 37),Z3439,(R Z912 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296214 ok2296214)
