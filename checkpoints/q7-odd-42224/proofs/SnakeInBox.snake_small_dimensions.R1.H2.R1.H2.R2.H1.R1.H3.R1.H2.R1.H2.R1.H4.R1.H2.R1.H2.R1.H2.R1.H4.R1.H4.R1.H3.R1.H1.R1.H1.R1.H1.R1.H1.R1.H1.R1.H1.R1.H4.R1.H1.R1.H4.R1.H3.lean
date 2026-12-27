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
private def s2267038 : Store4 := (node (node (node (node (node (lf 286739) (lf 2751766533) (lf 1053962173398220994) (lf 3424553)) (node (lf 1302673) (lf 102816082649251) (lf 1135028616763637916) (lf 3424613)) (node (lf 30238247673875) (lf 3557187603) (lf 138554371817644) (lf 15435874311)) (node (lf 2214846487) (lf 34638576148527) (lf 140754468946140) (lf 105565330604086))) (node (node (lf 2483200005) (lf 56628003282983) (lf 1827023) (lf 3424567)) (node (lf 9731940489) (lf 792728653582860428) (lf 7181492323) (lf 3482023)) (node (lf 1253401) (lf 1482805) (lf 202317522370608) (lf 126454038577176)) (node (lf 1318945) (lf 864796144030826654) (lf 3252619) (lf 12885450816))) (node (node (lf 1368199) (lf 6715398561535624495238) (lf 999917878962176198) (lf 3547567)) (node (lf 14161191059) (lf 12819226791) (lf 1071984270166999206) (lf 3539325)) (node (lf 972861642219094152) (lf 11437512784544503480342) (lf 2056371) (lf 98967321215016)) (node (lf 88521223381137) (lf 1153027620231053472) (lf 3244303) (lf 1753295))) (node (node (lf 24740957921293) (lf 128104447402121) (lf 14698569883) (lf 3391829)) (node (lf 29139004465157) (lf 3288670225) (lf 9224444023324234498218) (lf 12080021511)) (node (lf 981886983952621714) (lf 105015911211163) (lf 1007707) (lf 13087637548)) (node (lf 11476967587) (lf 1035941177349128326) (lf 3490073) (lf 11476967587)))) (node (node (node (lf 1335429) (lf 88253503491431971867082756) (lf 14832738501) (lf 3244331)) (node (lf 1433735) (lf 1417261) (lf 778271) (lf 3359079)) (node (lf 87421443301523) (lf 3959840803) (lf 909419) (lf 85772107743256)) (node (lf 6375596055) (lf 4228309039) (lf 7986864191) (lf 13893025846))) (node (node (lf 11074084997) (lf 56628540203047) (lf 745555) (lf 3359035)) (node (lf 11879587985) (lf 1062946280693858444) (lf 1053968771877191842) (lf 3391859)) (node (lf 1261025489527685128) (lf 1387137825643986964) (lf 974947) (lf 98966515908636)) (node (lf 18143888220177) (lf 1441187619047604256) (lf 3326211) (lf 14362869824))) (node (node (lf 22541666230281) (lf 1384489) (lf 999917328870719638) (lf 3375433)) (node (lf 14161240211) (lf 1450033) (lf 15638257833) (lf 3441023)) (node (lf 32437673631771) (lf 855784546461073558) (lf 137454121795762) (lf 11274838056)) (node (lf 725166411895472272) (lf 581699) (lf 3408145) (lf 16913129596))) (node (node (lf 9887797112474236461060) (lf 1044928033423917192) (lf 8389369947) (lf 3539285)) (node (lf 86321931657363) (lf 106114751783081) (lf 8389501035) (lf 12482723847)) (node (lf 88521223397525) (lf 1126004372998078618) (lf 16980599003) (lf 138550008840236)) (node (lf 1351717) (lf 2686984) (lf 3277083) (lf 1351717)))) (node (node (node (lf 1335443) (lf 99517413531813) (lf 15906480269) (lf 3375413)) (node (lf 927837191354318982) (lf 90673421184014633310388236) (lf 193520355475488) (lf 3539303)) (node (lf 118208171548823) (lf 12148170915) (lf 7449960551) (lf 100065759117336)) (node (lf 12819112095) (lf 106115691405471) (lf 1720442135784570942) (lf 105565599039546))) (node (node (lf 7231862348606289805445) (lf 96218610196643) (lf 981902380672499858) (lf 3522875)) (node (lf 1543675923) (lf 7449468971) (lf 23891558436) (lf 3187075)) (node (lf 88520954929289) (lf 99517749035156) (lf 1007699) (lf 10469531676)) (node (lf 4362346525) (lf 1441187619047604256) (lf 3449251) (lf 1695939))) (node (node (lf 84122371432581) (lf 1333091880732508196) (lf 6376104027) (lf 3490121)) (node (lf 1677893651) (lf 4362477615) (lf 7449960491) (lf 10200743943)) (node (lf 10404369013426501156891) (lf 104465886920854) (lf 17248887001) (lf 14362673192)) (node (lf 2617548835) (lf 1630403) (lf 3211543) (lf 2617548835))) (node (node (lf 95118293049477) (lf 32438747504683) (lf 8389369885) (lf 3408225)) (node (lf 99516339658901) (lf 106114751733905) (lf 8389501005) (lf 1597447)) (node (lf 88521223348365) (lf 35738356244535) (lf 2072701) (lf 12080144436)) (node (lf 29140078338083) (lf 1679555) (lf 3522845) (lf 29140078338083)))) (node (node (node (lf 1089541) (lf 774711505958748292) (lf 778319) (lf 3506485)) (node (lf 2214731785) (lf 130303739125925) (lf 1859683) (lf 3375473)) (node (lf 118209782210711) (lf 12282388627) (lf 131407076245678) (lf 13087473688)) (node (lf 14966579355) (lf 105015911309471) (lf 17249050817) (lf 13893058618))) (node (node (lf 319495) (lf 127005875314855) (lf 22817685524) (lf 3440961)) (node (lf 82814444134824463330082835) (lf 12819243183) (lf 13208400242012121219142) (lf 3416479)) (node (lf 119307817394325) (lf 11437260579116744491030) (lf 679987) (lf 14362574876)) (node (lf 4362346513) (lf 141300197630113) (lf 3383707) (lf 15436636262))) (node (node (lf 684626317392527492) (lf 92919941079177) (lf 14832853203) (lf 3260747)) (node (lf 1946361877) (lf 4362477613) (lf 15906726059) (lf 11274616839)) (node (lf 102814874558611) (lf 11585104751532957909018) (lf 2056315) (lf 100067101294636)) (node (lf 3422871587) (lf 13222035588) (lf 3375385) (lf 3422871587))) (node (node (lf 647185) (lf 10994736881380318601250) (lf 139103053652125) (lf 3514795)) (node (lf 810733705035423890) (lf 1466419) (lf 8389500973) (lf 1105999)) (node (lf 990879889489084556) (lf 35738356211743) (lf 1711436586065690716) (lf 14362771508)) (node (lf 24741763391493) (lf 1925327) (lf 3260711) (lf 24741763391493))))) (node (node (node (node (lf 9518817198302440767492) (lf 29140078338053) (lf 1679437) (lf 3457321)) (node (lf 1433745) (lf 129205167022243) (lf 138553297830044) (lf 3457381)) (node (lf 30238650343447) (lf 3959873587) (lf 130307833036972) (lf 15436144742)) (node (lf 4228128799) (lf 4228341815) (lf 139105000063196) (lf 12214362166))) (node (node (lf 9592469058911473827845) (lf 56628540153895) (lf 1958095) (lf 3473719)) (node (lf 10805715085) (lf 1062946280693907620) (lf 15772475619) (lf 3506545)) (node (lf 18143619768329) (lf 169328347856932) (lf 24696963120) (lf 138548666662936)) (node (lf 35736342749213) (lf 860289795624386718) (lf 3260675) (lf 13087801408))) (node (node (lf 1630343) (lf 8486285992611741450374) (lf 999917878962176150) (lf 3211591)) (node (lf 10403111059) (lf 16040452263) (lf 1044962122311188646) (lf 3359103)) (node (lf 972865490711134344) (lf 105015642841255) (lf 1859795) (lf 100066832859176)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 3260687) (lf 15435874383))) (node (node (lf 42334217707533) (lf 128104447385737) (lf 9224371956933029675162) (lf 3424597)) (node (lf 3557007381) (lf 4362477585) (lf 1941613) (lf 12080701492)) (node (lf 1286173) (lf 138001528610971) (lf 1007675) (lf 13892943916)) (node (lf 15235063971) (lf 2687046) (lf 3522841) (lf 15235063971)))) (node (node (node (lf 1597573) (lf 95119098552483) (lf 15906480325) (lf 3309867)) (node (lf 1433759) (lf 59926403915789) (lf 122610177917086) (lf 3408231)) (node (lf 100615582834835) (lf 3959840787) (lf 909415) (lf 92369177608216)) (node (lf 6375858207) (lf 4228309023) (lf 7986733119) (lf 14362787894))) (node (node (lf 10000375941) (lf 88858040197222780681601030) (lf 679955) (lf 3391803)) (node (lf 14027202705) (lf 1433647) (lf 7315677221) (lf 3473779)) (node (lf 1261025489527668744) (lf 169328347742228) (lf 974931) (lf 100066027552796)) (node (lf 35736342732825) (lf 175926223028272) (lf 3350935) (lf 126456722931776))) (node (node (lf 1677860873) (lf 26940786663461) (lf 14564384921) (lf 3408201)) (node (lf 7748434236364146507923) (lf 35737416622125) (lf 15638249640) (lf 3473791)) (node (lf 32437539397651) (lf 104465887019174) (lf 974951) (lf 13087604776)) (node (lf 864779649745649808) (lf 680003) (lf 3457297) (lf 15436791910))) (node (node (lf 95118293082253) (lf 1044931881915957384) (lf 761933) (lf 3359067)) (node (lf 99516071190675) (lf 106114751766697) (lf 1024109) (lf 12483354682)) (node (lf 121506840682651) (lf 1126004372998013082) (lf 16980598971) (lf 100067638165556)) (node (lf 24741763391523) (lf 876621) (lf 3326235) (lf 24741763391523)))) (node (node (node (lf 1597587) (lf 95119098552453) (lf 8707854109071898083468) (lf 3391797)) (node (lf 1187857) (lf 11068532857727317475340) (lf 193520355475488) (lf 3391851)) (node (lf 118209782161559) (lf 12148170899) (lf 7449927727) (lf 102264782405656)) (node (lf 14966595743) (lf 106115691372719) (lf 1720442135784439870) (lf 12482797626))) (node (node (lf 1105927) (lf 100616656707747) (lf 6241804309) (lf 3350935)) (node (lf 1812111379) (lf 7449468967) (lf 195720318304292) (lf 3219847)) (node (lf 119307817394327) (lf 99517749035156) (lf 1007667) (lf 13087506460)) (node (lf 35736342700049) (lf 175926222913568) (lf 3482023) (lf 1753155))) (node (node (lf 92918464454789) (lf 1333088032240467976) (lf 6376087579) (lf 3539273)) (node (lf 29139004465171) (lf 35737416605737) (lf 109412288176133265261609002) (lf 10201653272)) (node (lf 10404369013426501148690) (lf 855784546461073558) (lf 2097384) (lf 126455112319016)) (node (lf 2885984291) (lf 1728707) (lf 3227927) (lf 2885984291))) (node (node (lf 112711552966797) (lf 32438613270563) (lf 8389369933) (lf 3440993)) (node (lf 99516071190661) (lf 797232803100295312) (lf 8389500973) (lf 1105987)) (node (lf 121506840682637) (lf 35738356244527) (lf 1711436586065690716) (lf 13087703092)) (node (lf 3020202019) (lf 1794253) (lf 3309861) (lf 3020202019)))) (node (node (node (lf 872488965) (lf 1368103) (lf 909391) (lf 3522869)) (node (lf 3288473609) (lf 130303739125901) (lf 843875) (lf 3408241)) (node (lf 6715326495144419672198) (lf 12550824099) (lf 7449976881) (lf 10201194520)) (node (lf 12819095703) (lf 864796144299327662) (lf 17249042624) (lf 14362820666))) (node (node (lf 581639) (lf 127005338427555) (lf 22817767444) (lf 3473729)) (node (lf 10134659219) (lf 16040468655) (lf 13208400242012121219110) (lf 3441021)) (node (lf 720660063086346376) (lf 11437512784544503578662) (lf 13651140118577370775602) (lf 126454307012636)) (node (lf 88521357631641) (lf 106115624206496) (lf 3178765) (lf 16912449603))) (node (node (lf 756683911430455428) (lf 128104447402149) (lf 14832853147) (lf 3342667)) (node (lf 29138736029701) (lf 3288702993) (lf 16040943843) (lf 11275395112)) (node (lf 120409073885339) (lf 11585104751532957843482) (lf 1024123) (lf 102266124582956)) (node (lf 6644097059) (lf 1630279) (lf 3408153) (lf 6644097059))) (node (node (lf 385055) (lf 102816082665643) (lf 138553297944780) (lf 3539297)) (node (lf 810731505810817156) (lf 3691421747) (lf 139104127639725) (lf 1695879)) (node (lf 990878240020267148) (lf 4362592311) (lf 208915598770268) (lf 126455917625396)) (node (lf 3020234789) (lf 1794243) (lf 3309863) (lf 3020234789))))) (node (node (node (node (lf 1106053) (lf 3557138469) (lf 1495254456089550860) (lf 3506473)) (node (lf 1695889) (lf 1053937981860438178) (lf 1826911) (lf 3506533)) (node (lf 10256524826167014998022) (lf 3691405347) (lf 138554371571884) (lf 16912449543)) (node (lf 6375612447) (lf 4228341807) (lf 140754468831452) (lf 13087719478))) (node (node (lf 9463472261) (lf 30239724199971) (lf 14027440332) (lf 3506487)) (node (lf 10805715081) (lf 1062946280693907596) (lf 15504007331) (lf 3539313)) (node (lf 1261025489527685140) (lf 169328347856916) (lf 24696946736) (lf 92369446043676)) (node (lf 2214846489) (lf 1581121) (lf 3285391) (lf 12885549120))) (node (node (lf 1122313) (lf 8486322024707362447494) (lf 972895731106496662) (lf 3227975)) (node (lf 12013723795) (lf 16040583343) (lf 1071984270166769830) (lf 3383707)) (node (lf 972865490711117960) (lf 100617327796375) (lf 1859763) (lf 102265856147496)) (node (lf 106113677893777) (lf 140750441808032) (lf 3293455) (lf 15436734566))) (node (node (lf 24740957888517) (lf 792726454291169416) (lf 1810525) (lf 3473749)) (node (lf 3556941829) (lf 97318524526761) (lf 893035) (lf 12214255623)) (node (lf 10478164982626875818004) (lf 855786745484361882) (lf 8255135803) (lf 14362705964)) (node (lf 11476983971) (lf 22012280840) (lf 3195163) (lf 11476983971)))) (node (node (node (lf 1204359) (lf 99517145063587) (lf 15906611405) (lf 3391789)) (node (lf 1695903) (lf 11068262641749675245580) (lf 6376103969) (lf 3424615)) (node (lf 118207768879251) (lf 12282405043) (lf 7449927727) (lf 94568200896536)) (node (lf 10805829787) (lf 106115691405495) (lf 7449862207) (lf 126456051843126))) (node (node (lf 11074117765) (lf 88859811084653856798556166) (lf 14698602707) (lf 3440955)) (node (lf 7674638256168252833928) (lf 3288719403) (lf 23891640418) (lf 3252619)) (node (lf 88520954929301) (lf 12148162724) (lf 974899) (lf 102265050841116)) (node (lf 2214830105) (lf 175926223028256) (lf 3416479) (lf 138551351017536))) (node (node (lf 2751602697) (lf 26940786663433) (lf 14564376728) (lf 3424585)) (node (lf 1220629) (lf 35737416622121) (lf 1925227) (lf 3506559)) (node (lf 50031738724379) (lf 104465887019158) (lf 974903) (lf 11274936360)) (node (lf 864779649745617040) (lf 811075) (lf 3391763) (lf 16913186940))) (node (node (lf 112710479126669) (lf 1044931881915941000) (lf 1024093) (lf 3318163)) (node (lf 99516339626131) (lf 97318390276241) (lf 893005) (lf 12885426183)) (node (lf 121506572230805) (lf 1126002723126591642) (lf 16846250171) (lf 102266661453876)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 3391773) (lf 29139809902627)))) (node (node (node (lf 1597603) (lf 99517145063557) (lf 1695823) (lf 3424565)) (node (lf 1140957193) (lf 11068532859376786243596) (lf 23623090208) (lf 3457387)) (node (lf 100615985488019) (lf 12550856883) (lf 131407344877774) (lf 105563317338136)) (node (lf 10671579287) (lf 106115691372703) (lf 1720442135247568958) (lf 13087752250))) (node (node (lf 73735) (lf 127004935774371) (lf 22817767506) (lf 3375425)) (node (lf 3422724115) (lf 11879702699) (lf 23891640356) (lf 3375485)) (node (lf 119307280507017) (lf 12148048020) (lf 811091) (lf 10469629980)) (node (lf 2214797329) (lf 141300197744817) (lf 3514795) (lf 1753283))) (node (node (lf 92919001325701) (lf 1333091880732508168) (lf 104576584825608357357961242) (lf 3195211)) (node (lf 3556941843) (lf 3288703017) (lf 16040960235) (lf 10469212167)) (node (lf 87421711769747) (lf 1531963) (lf 2097368) (lf 138549740404776)) (node (lf 6644080675) (lf 1859779) (lf 3277079) (lf 6644080675))) (node (node (lf 139271) (lf 58827831877675) (lf 8389369885) (lf 3473761)) (node (lf 99516339626117) (lf 864788446912544912) (lf 7315497005) (lf 1597575)) (node (lf 720662262378037388) (lf 35738356244511) (lf 208915598884972) (lf 12080242740)) (node (lf 3557072931) (lf 1925325) (lf 3211559) (lf 3557072931)))) (node (node (node (lf 2483101701) (lf 30239321546787) (lf 1712335) (lf 3359031)) (node (lf 3288604689) (lf 130304007577765) (lf 876643) (lf 3441009)) (node (lf 7895918115861830975622) (lf 12550824083) (lf 24696963180) (lf 13892780056)) (node (lf 14966579351) (lf 864796144299327646) (lf 3195139) (lf 126456320278586))) (node (node (lf 1122439) (lf 127005875298467) (lf 119311441748167) (lf 3506497)) (node (lf 10403094675) (lf 11745452199) (lf 128108608413863) (lf 3473789)) (node (lf 7969714099905612644488) (lf 11437512784544503578646) (lf 2056419) (lf 138548935098396)) (node (lf 106113677910173) (lf 140750441922736) (lf 3162383) (lf 16913031292))) (node (node (lf 1155085) (lf 97318121824393) (lf 14967070931) (lf 3440973)) (node (lf 1677893637) (lf 35737416572945) (lf 16846282987) (lf 11543085063)) (node (lf 120409073868947) (lf 94905178124557991190806554) (lf 8389615675) (lf 105564659515436)) (node (lf 6644129827) (lf 12027736546106338197510) (lf 3424537) (lf 6644129827))) (node (node (lf 9961593105864873607174) (lf 102815948431523) (lf 121510666272924) (lf 3375461)) (node (lf 810733705035423876) (lf 3959857203) (lf 139104127393965) (lf 1753095)) (node (lf 990879889489035404) (lf 4362592303) (lf 141304224768221) (lf 138550545711156)) (node (lf 29139809902597) (lf 1925315) (lf 3375401) (lf 29139809902597))))) (node (node (node (node (lf 1204357) (lf 3557072901) (lf 15906513101) (lf 3522857)) (node (lf 1302663) (lf 1053944579064422562) (lf 778331) (lf 3539301)) (node (lf 10256632915856606773254) (lf 3691405331) (lf 1957999) (lf 16912539772)) (node (lf 6375596059) (lf 4228341791) (lf 8255299679) (lf 12214460470))) (node (node (lf 10000343173) (lf 56628540137507) (lf 1728595) (lf 3522871)) (node (lf 11879456905) (lf 1062944631225090188) (lf 15772442787) (lf 3359091)) (node (lf 1261021641035644936) (lf 1387137825643986964) (lf 1007735) (lf 94568469331996)) (node (lf 4362346527) (lf 35738356162593) (lf 3293443) (lf 13893107776))) (node (node (lf 22541666164741) (lf 8486322024707295297670) (lf 999917878962077846) (lf 3342663)) (node (lf 12013756563) (lf 8781505959783715651750) (lf 1071983720075411622) (lf 3408255)) (node (lf 1269787) (lf 105015642742935) (lf 1728691) (lf 105564391079976)) (node (lf 106113677861009) (lf 1597507) (lf 3326223) (lf 16912449615))) (node (node (lf 42334217674757) (lf 1044931881915957412) (lf 761947) (lf 3490133)) (node (lf 83417800140907063963435012) (lf 106114751783085) (lf 7315742765) (lf 12214919222)) (node (lf 10478164982626875768844) (lf 1126004372998078634) (lf 16980599019) (lf 126455380754476)) (node (lf 8338730055520019054755) (lf 22012280840) (lf 3244315) (lf 8338730055520019054755)))) (node (node (node (lf 1335431) (lf 99517413499043) (lf 14832738445) (lf 3457325)) (node (lf 1695919) (lf 11068532859376786292772) (lf 23623090268) (lf 3457383)) (node (lf 100615985504407) (lf 12550840499) (lf 909359) (lf 98966247473176)) (node (lf 10805829783) (lf 106115691405487) (lf 1720442135784570974) (lf 138550679928886))) (node (node (lf 11074183301) (lf 88859811120685952352403462) (lf 14430134419) (lf 3506491)) (node (lf 1204243) (lf 3288719399) (lf 195720318304292) (lf 3449251)) (node (lf 119307280507029) (lf 12148162708) (lf 1007715) (lf 105563585773596)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 3424517) (lf 1695811))) (node (node (lf 2751668233) (lf 26940786647049) (lf 1794139) (lf 3457353)) (node (lf 29138736029715) (lf 3288719401) (lf 7315742763) (lf 3539327)) (node (lf 10404368998033204142098) (lf 100617260679318) (lf 7986798647) (lf 13892911144)) (node (lf 1335331) (lf 1614019) (lf 3277077) (lf 138553901154406))) (node (node (lf 112711552868493) (lf 1400875) (lf 761885) (lf 3375457)) (node (lf 86321931657349) (lf 106114751766673) (lf 892973) (lf 12886007872)) (node (lf 121506572230797) (lf 1564735) (lf 16846119099) (lf 105565196386356)) (node (lf 2751766563) (lf 1695949) (lf 3440925) (lf 2751766563)))) (node (node (node (lf 873787397950718084) (lf 99517413499013) (lf 647239) (lf 3473717)) (node (lf 3288473613) (lf 130304007577771) (lf 23623073824) (lf 3285391)) (node (lf 118209782145171) (lf 12282388643) (lf 131407344681134) (lf 10201096216)) (node (lf 12819095707) (lf 105015911309487) (lf 1720439936224313406) (lf 12482895930))) (node (node (lf 188423) (lf 100617059377319) (lf 186923151409172) (lf 3408193)) (node (lf 1812127763) (lf 11879702695) (lf 1892455) (lf 3391869)) (node (lf 88520954912905) (lf 1499191) (lf 811059) (lf 13892812828)) (node (lf 4362346521) (lf 141300197744801) (lf 3547567) (lf 15435874371))) (node (node (lf 92919001391241) (lf 1333091880732491784) (lf 14967087323) (lf 3244363)) (node (lf 15944596496389) (lf 35737416605713) (lf 15906726115) (lf 10470088732)) (node (lf 102815008792731) (lf 11585104751532957909034) (lf 1900760) (lf 98967589650476)) (node (lf 2886000675) (lf 13691822274) (lf 3326231) (lf 2886000675))) (node (node (lf 253969) (lf 10994736874783114616866) (lf 139103053766813) (lf 3490145)) (node (lf 702645114753925252) (lf 864788446912512144) (lf 8389501005) (lf 1695751)) (node (lf 990879889489084564) (lf 4362592315) (lf 208915598884956) (lf 13893009460)) (node (lf 29140078370853) (lf 1794255) (lf 3227943) (lf 29140078370853)))) (node (node (node (lf 2483134469) (lf 30239724216359) (lf 1695943) (lf 3408183)) (node (lf 10035244966473436856328) (lf 130303739076749) (lf 811043) (lf 3457393)) (node (lf 7896026205551422750854) (lf 6863008549520194945170) (lf 202317522370608) (lf 14362542104)) (node (lf 14966841503) (lf 864796144299262110) (lf 3227907) (lf 138550948364346))) (node (node (lf 1237127) (lf 127005875364007) (lf 119311441649815) (lf 3522881)) (node (lf 12013707411) (lf 12819226795) (lf 1071984270166999238) (lf 3506557)) (node (lf 972865490711134356) (lf 11437512780695877238806) (lf 2056403) (lf 94569274638376)) (node (lf 106113677910169) (lf 140750441922720) (lf 3211535) (lf 1753167))) (node (node (lf 24740152582149) (lf 128104984289447) (lf 14967070875) (lf 3375445)) (node (lf 3556974613) (lf 4362477609) (lf 16040943787) (lf 11543830572)) (node (lf 981871590655615122) (lf 105015911276715) (lf 1007723) (lf 11543273516)) (node (lf 11208532131) (lf 963883583311200390) (lf 3473689) (lf 11208532131))) (node (node (lf 1187975) (lf 129205167038635) (lf 138553297944732) (lf 3391845)) (node (lf 1237015) (lf 3557187619) (lf 138554371817676) (lf 1753223)) (node (lf 1302559) (lf 4362592287) (lf 140754468946156) (lf 102266795671606)) (node (lf 3557105701) (lf 1925339) (lf 3408169) (lf 3557105701))))))
set_option maxRecDepth 524288 in
private def p2267038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f41b3459f8ada0d9a1cec14f0006167c2f3439b873a022c1cd436186c20a824b9c485088100060a7800104ed25c608c834c9237246c192496f881a103c152496d842609924b5c113088d22a63cc88a892d30c544b3c56d04fe0d9a4b2c1ff0e15258e21487d692c3255421a495f810602041d1495d8a161e722e1c55b0aed0dae34b85c286cb0dac2a0836492b7103423d495985f6231a344c6c50d1104260748109027d255e0388213054d255629a84b092a7043422149518846107c2624877869a0d2c0878876929f044c09f494d846e0d2a30ac55b0c29252e0e1847e92930e541c98090928f010402184c4928b0bc442744838a6210d223fc48307e611fa4a1c0ff088522a637580908c2b18544548576928303fc2428442927f082c13e82a0927b09f40f3493b85fa0ca249cc55b0b2524de03581c102f924d62228447085a122a499c2eb077924c6192865b900e10da1f6c65b07d9184e06f8612925f07fc12b48f98936230c47c84ae8c2704ac309832490a30d3c1a682c110a10d261a482590661226e493889b0aed24b62a184c6925719cc24b492981be04aa341c683095d249e2368436924b14c421b492385f60c8a490c10302021f8a48fc1ff11052476193891b8a7210da48cc4850891245e2ba891590461492489c2ef05ce0242488c6830959216e2b9868390b61a0a2f1c4eb0ae9177635785dc8b6f16dc2f145bf8b7e01f2487c7d30c95180e03982a68b6716cc301490d89fa2352485c541065918063578600921320a424b4907836e0fa41d887e78fce1932482c117069d195e32b83ec920706ac1d64901904a10ea47fc1b705be013c12b812b11fb180c35085de91f712d447cc67f0bfd23de24d84ac91b7159c29e84bf11b6130a47ac113088923ce0db812491a7030c46948f18896155a477c0e311db11bc21d48eb896214d421c48e986de0d2a473c44b0aa923960d688e091c70b7c43448e1809e04aa46fc5990b092376089834c91b70b0c28b48d981be10e246bc1c30b0a10440be41318262099232cc233069516961f685a50cb1235603982a891a706540b045e18cf217821d4c3a911a31f9c2ee48cf8a460f8c28383db098d233613f82a691970c341a748c982260d3a463c54f04460cea1e1c08305de0e8c1e148c5895e14bc2ba48c384460942408c5330a5a2042460c36706ca15bc0ca815e917f037c19548bd862a0e341b448bb817a22e622d815e916f02a404848b5821e0242459c37b0755137626e854891630bf419148af893612ba456c6b30b3922ae2ad857491531abc35d48a78a9a0dec285850c88bf026c04c83b08333066422f848a914b037c19285390871165e24d854b097516562cb85270b29228e2b18356914314b42998592913f14bc29984b10fc31f84191489d85860aec135489b8d76198e357866291170bac44548998a9a0e0c19e48978a6615da44ac88f0122224e0ab839906d1223e13d888e9123142c28e46558caa0fb2447c39706cd2236186832e9117082c132488984fa0db21c8c38f072121c61b4836d032221c2443c2e50121221611b83970691220e17d8328910309ac0ef826c90ff11b424b487d8b32154a43dc465092d21e61c6834c90ef08dc0484875900e10e2439c807065121c615f809090df142c25d486d841e0cca435c20f065917b635c85ec90d30ecc433c8410655219611c826890c7156c430c4f90ae9217e23a885d8aba15da42dc6a10d7921661198317069d08c6118826487230e4404848578d061a843324855846e0e4c1a84853857221460c880908be316dc2f8460f8d42183a427c2e90121213629284b50d3619fe35c867e9097083419645ad8cfe16b431b83b09093126c3d548478ba2179635985e48c1b1ae43064825892e19864128660908b0c4c075832e90870bac108826490831f4c31b483f8a82160a41ec67f0b5a1a6c292483b861e0cb2340c6af0d011e563ca86eb002d20e63b785990ef917e634b85f8902320441d54837903a19ba41ac313065d20ce3f585fc90630e0c2c9482f824a187630e86c50bb120b603e83ed0b7e1acc32a482b87fe120208ec34b069e066c08e48298c7a19de33c8676904f124435bc6b7104b1ae433848238fe21a6a410c81d0d312046361859090130ec4361c8090d8518fe31f88110b251a36357868c8c4f16dc313481f88de06c4248481d8d8a1b0a40dc68d0d5e1b2240cc30d0699205e2b585488d131a2425d48158a16147a409c1ab076520462db86ce901f1b24310c6af0c41203618682390696130c26284a3058a145a405c1b70761202636286348c3716dc30d46138c261ae42ed48078b6a1862402c4750aed16e62dc84270d4f1a9c29d45c78c8e16ae03e85ab0b8d200e0fb83229003079412347ff819a0cba3fec1ff0645199e2d886ba8b6b16d433347fb85fa0c923fcc2a9054a078414347f5836e1fd23fbc7f307591fd61d685770fe718dc3f8c6b90d6d1fbe36286888fdb18d43f5c6c50c391fa6003801104311f9e35786388fcb059c0b28065029605243f1c00300fa167435985be8b43000c2cfc5a10b3d1f8630b87df8d421a0a3eec2fb06491f6e2db863e8fb31ae433047d780060fb42cf86ad0cad16c62d886148fab15742ba47d38d72184a1fec3fd002d143611184bb0a6e0cea114c2290a1a12ea3e8c2d90755) (ReplayFast.packedGroup 6 0x25f438480e3064a274e3e9863713a30b7c1d5497d86e20bec2b182df116618d431b86290fa60d64192814712f9273e27784b4818f05dc19780c713930c4400b49038b92177a0f5c1eb120627244e6c9cd0e25266e4d9899a939b0dec4da49c993921c3c4e6807101ea05f24e6c42513961a5a4d2c9b31349272e18980ed065d02ce0a780b3020204924c1c0ff1305269e2e685249207269c39689030e25269e0f5830306e2272438b86d1134e00642a6856305be22cc456c6350fd618a440e880106760d642c98189016e087445649c189a209de001860b04ed26ce2c085850ace15a427e800a83d707ac4d9875b13821c4a4d9c16306060dc44e4870d136626c24e4c3711369271e00980150ca926d64de89b4938b07a419649b38c6a1fac40e854d0ac620042c989b30312270e24380b7029e211c08249c185a606dc1bd89bf876226f631c89bb8c9a26e602783e8936f138c29249b5836e0b7c1d849b385a60eac1ac862b0c6d26c616983aa935f20742c841eb866e07aa3d1c3830a9a0c0c40087a30675269e4d38709135b11bc0d882df121222ca4d5c677092d269e4d3872d0eda0364212879506260cb44d4c1e911fd269e1b8898d0e5210940db82df0cd60ec41898639065e177406688e0934b16042c285670ad213f44d1c01500261a5a481c0d903560dec481499b8b0216142b3856909fa265600a80130f29263e00a80130cd5240e4c7890283d707ac3a287430e4a1d544c889670e8d2646385898d86e223960d589030c7a1f9633b899883d707ac3b4870d0eb21f944b3875c8fcb265439341eb83d61e3c388872b1336259c3c041eb83d61c8c3898709131a259c38a41eb932207aa3d1c21f134507ae1c087e50f4616640f5872e8fcb267c39e47a3933e1ef439743818f22259c3cf41eb835a11bc06c86ed0f421e9402788e50bb2176c2ef87eb0c5217b42d9816700c207ac3f283810f45264616989950e5a1b543988371009e0eac31a86390c5220742ee81b7132204a406880dd02060c0c2a6856304e7228c1ac859304e6114c1ce427184e21f8a4d1c21d124126862718584933f036423781ad11ca26762ee892a84a7013c32483e883d708740f582528b8f105c2e383c893370b4c0d583b30c72177406c88e0933311bc24b499784e6228a4cac0d9035626464c883710eb60b4c4c9c04f07662346468812a93230eb44c7c6390bba23824c6c2d306e2262e1d5863d0cee11bc0d88496931313bc29249678b321ef61df83c505720e8c3dcc08105e51ed62cc85548f63153419d47a38606087c138833b0a4e0d5a3c2c74d0e921f8a061c1950186047a3b9c06b05411d861c683bb1226043c466474b85d60eea399c27d0b3e005238cc31d12ce004a37ac56f08c51bc618e831b07f51b5e14d829900611b1617f83010b411ae60ab839906c91ace17382ef0d630e44048815706c9057622d856f02ba1abe18d836c8d5b0bec19e46ab85f60cea0aec56f07f60574354c31d06d905760ae83fa8d4309ec13e83dd01211a7e0098692802f1c1c00b46978da61a5a34ac6e70d291a4e37786928d1f1b8c34746798dfe19e2336c7030cd919ae36b866a8cbb1b6c32e46558dbe1952200c6fb080118ce019863287a3010c1e843c78de60f1a328c2c51311122e020848a87bf107c1ef43e1883e0f821eec6fb0ca10f2620b83c907b9100637a8400802b0054200400b80161002009c0130801005e3de80168d2f1c6400b46958f0a005a349c7a3002d1a3e3b980168cf31ed400b466d8f72005a335c733002d19763a580168cab1d8400b46518f62005a319c6f1002d0fee1fd801687a30f4400b43c7878e005a1e9c3d3002d0fc61f8801687ab0f5400b45a98c6616a22f5c6330bd5175e31985d680fb19b403e40038cda000a2d1c6970b4517de35685f68ba71ab42e946458d5a1912320c6b30ca91676359859c8b5f1ac42d746078c82181a011c6af00451936357864c8b8b1ae42e245c18d72170205cc6b9017118ae35c862a8c9f19e432844d38d42134a2dec6a10b791736350869e8b971a8434745c98d42193a22ac6c508a914ee355853a8b8b1aa429d44d38d2a134a2e0c69309a511563358454880b197420240b98b9a02e204fc5c9013d16f62e5809e80fb171403e45af8b7a01f22d3c5c100f9008e2d780228007169c00145a38b46000a2d4c5a90005262626a8516924300dc49043c381020f0a44ac3151129235e23c88d6919b0c541a642298a9e08a2084c1bb0211226627d88cc911f0c544474885862a2212436c31110d920061818898845f00e4117422b807208aa116c03904590f7601d83dc820f00dc0834105806e0412212c31110d5016e01e805a80b300f402c441d883a109208fc03f023d046e01f811a89170af4400424580820912121c041048509060208240848f010412344318842122a1ebc3d308610f3e1e783d687b30f3c1ec45158846145228bc4230a2d1466211851889530f5425443df87a20f7a1f0c3d107c122ee0b688ba833310840cc49878a16261624d84ba930711243e04925924a15da4c0c5d506d70dac03e48ad820a174600188ad0ba125fe0a381788b3b1674001497d819a05da4bdc51d0a4a1424170882c92f3141c16346318c8218c24bbc6110c531b1431448538152214a4bac537095d1a9e36286a68bcf)) (q (ReplayFast.packedGroup 6 0xddc21c865f0cd219943ec881d0fb61724338805f075e0f8c24a82e305a212242e349ff89da195a02ec05d0e1526261bb85928c8f002c00a80130cb9017602e86470e8d017e1bb89a080bb166451082fd0b321b6c3a78a090e7e037c4c486a50c36081419440018002017402f464781be27fa02fc78f00be191a510c2c9078913460d6846f09a1287e4f1852293db27b41d5405f8e46017c39189bf009e0fa43258a1d8fb219fc4754a1b865e077c01780ed002d191e3cf877d0c8e1c8a50cc2fd13a9285e31b83aa8c8f0bf43234a1589ca12742574a138852119c21b4a11870e164a037c06f0ff1283e045808105ed2836410851e83d70ddc4d8405d800207ac02e4a0b89621a1c342861b0b6a0c9c29c88d894130f141df8395122507ae0f589fb81be07fc4fd832a8bb31e9c2ec4a0781be28163fd87d30c6e280e1bb83ac931f002c4c74a01806e00d409349ff86ee1fec0db88410759279e4f3844493fb0c9c4fdc6190c2e16d43ef88ea93f3142c4dd49f783ee21a247fc37d06fe169a208c0df03fe23fa1c0c67f0c9502ce33287df0961017602e800107021044059875713eb07ec3d14411870227d404fc09f061a16142c08995065e159c2b4802f0a060864208801103be03dc1a788d302f127d63b5878113e7027c4b3438183d60b7c1c0877f0eda27b416f89f1836e0eca4f7c4ed0a490a2e3bb828a93db18e42ee8601009e0c3412b825503d2086c198834f019a03fc09349eb8cfe12d24dec789002a002c009869480bb00040f5805d0b3226f24f4c2c103be090a4ddc52313761a724dec791036e0b7c4de83b280bb166400081eb07021e0402e883893cf04644f2c43108811346268852293c719dc35149e181da1a4a4e2c0d908de10da02ec9bf009e01724dfc1e91329017618683e90c961f6433f805c87030e040f549a58022002407b49a18ac6008a361c6c307552656186832c87030b7c0db8377137d0b0e25f84c30586145a0f5c713070207aa487c0d501ca1f5a305c2df0c150e061c0897d0e1a1ef60fb87a385aa13bc426469f88ce11ac1f6460b91621f4c31b8377075516f62b1837707561b0c01143818b321c541bb82df075618dc3e98965116107ae388870f03d60e02202c67f0d3620521c0c70f061a0e0420244d193561a8a202c9a1138a21321c0c2d505be027c38641eb8e2207ac38942538a1e169a0fcc64f0b6a0f8c21d88eb08720f24233846b0cfa14ac321881d0b22142432041eb8b321c5416f8377075618dc3ec867f061a2714186805d8ffe23aa011c54b0a161642000c1eb00ba1c8c3cf8023121e1df402f8000818f11ac03140018f3e1eb419b800105121ef2011c90f004501f632686c8804720e4011805f819a036419a873d018e00b40be402386060e0c2b189cd0a9a1f1c3dd8705000201f4400833b02020874129881d0b26164424385090046017c27a806280fb0b543e387bb0e0a188c31286210b9a178436480490b26164428484d100c500061c185630a9a0c0c3e387bb0e0a0004400833b0202087402783e90c92192c2e4881d0fb21a7c2c9848d0875000618183830ac627342a686250fd618842f089a50d9201242c9848900fa0dac30585e9000101760f5833700ba1e442cc899b0701019e005899480c7121c244882c809301240da812a80472004080805f0f4607e4011405f85aa01240da812b0bbe16f4031805f0fad008e40081030f4616ac02383ed08d6019c011840493bf013c12b49a58cde277a496c92d089101760f589a5121e01724efc1ad1331271e00589c693bb185c3ef84b493730b5412b497f885610da487c3030c8f037c02781ff064e048e48783e880bb0e0c02e8123066e259a145c0150026002c347412380ba1d7409185630a9a1e943d086ed06060b544e6828a8bb30054009800b0d250a2e2ec88c710020cec080821d009e191c34f85b30b9a16f412b828b0a491a7e33a85df0d96125c470859108ce11ac06e85090fad176631185c91371048e1818563139a153416a87a50f421bb40d281b50b56176446388010f46171c09181f907ce095c30386528bb30b543d287a10c4618842e686c90b261644243850907da134627a852480bb02cc1c1805c81671dbc41c877711be16044d984fb09fa15a400a80130d1d0176144805d013f16142c08541013e0f1414e832c813f16042b4858509fa13ec3d389b3002a1a7a02ec59909a2267c1818563139a1e943d086ed0e5e02cc463804f0c8e0b842ec88e1019a05dc0be814700ba0d64315809e8bb317642ef86290b7a0d6402e897e8c8f013c40081030f46171c06e89de8167158c2a683030c3e189431089dd0c56178436485e906b2164c0c38453016513461818563139a15343d286ed035a06940da836b00fa16ac2f4860b0c8e000446388010792040409183e70c9218a440e83590b26114c0a740018ac6187c310862b0d920d6445185930b22114c268800093bf04ac48183e693bb189431086770d92164c2c884870a1216944edc46b092d27362a6821f0a1e0cec4078590934b0cdc38a859912fa259a015c5850b0215642b3856906b2051c0bb81790056104400980fa92fb1c744d241eb83d625f44e649d98fa618dc459499b8f32266a4ebc9b113a718dc3e9880292fb0bec4be89d313ab037c19249d386e2274a4bec37105f6) (q (ReplayFast.packedGroup 6 0x1a9434d85310fb61f641d88ab1891a10d222fc79d00ce1e441bd86eb07c21e6c22f850b0a9a1a4434686270d92008c2ca8533090a0cf407f844688bf126c285837b0a9a1ba43c98797045212ec10d82230e8a2abc01185950a6614c42af8485088e03fc19e861f0c461fac3ec85c90c6a10d41f4846b08be018a557c6c70d9a1b2c33f864f0b9a12c41f4852303d201141648264944b128c2a449eb8ac2163a4dcc5350965266e0ff88ae921f119c235890e900f1554403895d93721c4a403c8070e8a019c3c8895d05b21d6c4cd876d0422289408f872c9337019c3c881b712ba0b643ad88a50ce2125c232899a92bb25744f54a9f8992154a4aec8070e8a019c3c881b7153e154c264895d0a452a7e0338a9f0f212ab61bd87ed87621fb43564aab90520ec2554c1b101c60ecc553c8410649276616f89d90ffb0bec3fe4aa593361d6a403c80713d523863ec8436900f2a94271880711c12a9655289eb93d61c4a552c0670f2206dc16f8a9f0a4929a63ed83b293d715544dcc44b0f35019e3cd859900ce239c389490b921615fa4b3c84f11ed019e43e859900ce1d14264879d0936047c396880709c621d6256884f8d021a7444848078f3216142bf847708f22a9207ec807087503e607c800701f91e8e0918a69129206f442783bc8247071417883c480cf019c3bf812301be26e43b64123933e1cb443a876d132a25540f487a30eb5019e19b81230eda019c470c99f0e59019e4dc82490b3228940f480671336259c2c281a109c623844f585da80cf07a42cc879908ca11dc23c80670ace15fc2718a929373013c2cc80cd065e0cd42a08313062207a42bf879509c6085c25a875b0d0e181c4dc412381be048a28dc51b095d048e48f804f02452a962b3806693c711bc0d889e2932706dc16f89929547099c13480a700b127e616f89f893c7125c4f185249543172433a4a9f952a0eca1bcc379153b069c1d64a9b900e0c9254cc1b70c252a5e1d78525152b173431d49e193c21d72549c43b11a3215c25a40db81b621a41d9801d11a12a3615e8a8c9523081c19345e78636179a547c31d02b20da2546c1e505092a2e17d837b06792a260cd811a950f084441d4a4d84222652452c7d30fb2229243cc31510f1282e0fe8a4c90eb07fc50585370a6a21d4193486f8fde21ba542c21b11d1282e0ff8a0a823f11bc0d680d91201035e0c7811a818b031408f4047808e035c09548b58a66164211fc94906960d3411f88b4860b0c14183859c9507163c540c8210a3929b62ad8a6c944f22ac411851e92ab0c344ca832f041e289a27bc7df0d7a15d2274c57510461472234c4eb03fe15d4333832283f311b42bb86bb0d02198c35a8a7f08d210d427b84e90a7214ac215895507da07e410085a894ff12b429a843488d310a42348a6194c215da53ec4f3122f0b5448b4a7b9042148a53cc7271396195252fc73b01ea297a53bc72b01ea1a5253ac46d14ca15ca539c30d066129c62e4866490270b7c4094a6f836a21fa536c4eb009e29b2535c46d0ae61aec331868114d529b6236857307d2193435d49e1861a2654197802f041e2782535c30d132a0cbc0f480cd095e14d44934a6992920efa533c6630d0212d425681e90a6a0cd406684388feb11b43fa480f86060e0c463880f134105360a6845494cb1aec531c6630875298635d86630869297e39d80ed0cd92976215843894b706040c4849094b30c2424f85c494af0c2c21585c494ab12742564a538cae127c2d0402b8c8228ac015882c859b0b341be83aa944b0cb419a831306222892528c67f0fb208044754a4f86261a5a526c5bf03da1672525c3830b2113c61c1835c83670b740d983b2834b0694081812883bb1a9c0ee835c88e711cc278857294930c4c34a4a47879610d2522c41b0a39280650085f91059290e025812a9483285425a84ed0c8128fe27684e507da16a421580d1087128f628f850709c128ee3e480150016004c00b4a39890a164a51bc1b7075928d61bb89d0934715a42b3871d0016268a519c5670ad21762518c5670ad20a2a517c4fb051528b616a82df0eb928ae1c583890b7d28a63628656944f03b4512c0f50f29288e2b0859293471c742b38569134528860d883ac942303b407a869693e70dc418187829323119c248498d806e00d4094497787a60f542a447ff883212523f2c46b091d191e1b780228bf30f2c21c4373859a0dcc1d544558852119c24384548ba310ac2e88106899f060c0c2859288a7106c20c858e86e30f2c1e686a6845b158c2448a1083f307bc24f89550d4d01762b183850057143c2c8400180021d143aa805d00561d0c38581b71322027a0ebc74f0c8d00ae3a2805d0e86075c3a389f30706075c181870b0e8200ac39281ad01be0c943f2861880571c2c3a080df0e9e0c944bb802a83af1c2c2cc8747036e263404f40c7842e0cd204fc5630a9a0dc418183ad0c6a1fac314881d10020cec451835900be164c2c8810102060acc0eb8453029e08b42fc85e880bb1d1402e87410e1607e404f805d0e820c3438581b7018d07e63a285990e8e06dc18680c78ffe1b6451085350a720ddc0db87490db21d340fc805f0d9e1b1c36687db0c621f6433f8677075e228c21d84ad092a0b8c16884cf018d07e629a83770ac61d243a6832d03d212c40fc86849443) (ReplayFast.packedGroup 6 0x1c3a268c4d10e29203601e82390992254450f84c30a7a1514252834f069625dc0cd82c500a6024208ec4c90aae08e44a8830d069e2b6c08e843f1019047611c830d069e00fc2648557023a04d41ef886509860854106853d12ed2b6e2648239061a0d3c01f8951022e0f7c406498f861e0da239bc737131d236e2c285830aa2236a2cbc597091d22de2648556831b063445b4463884e14c451c8462947715ac2b78a3a95b30afc16081e6863f0054009800b08020c7c4bb4ad7887214d42564ad5942628fa529c49d14a52b4e17882e912920244568c10f06a12b3e0a2818f0281034e0698324959b0c8c29b84b0959707d42d04ac9838a06f40484ac78132125248ac46d12292b16133826b00520162015c02b156a1e7a561c1f50645087610f821d0fc51e5618883130f2920de2c98837092128365068590958309544198340957f034406e859c895712ac2924abd8046142c506424b85f61f6c30d862704960eaa478c4c911e12aee256838187020f8a55ac4eb08da2a5654a857b0a6a2442414c7f11051092e19d824b06452ace3ec8434956307fc44f81f88dd70b743754aa785aa2452067c5bf0b4e167436280cf06492a86275899a8e8b07140de89490e89196e236865a922b24542bd4a9589d6225e23684350cca198c3ef86bb095a14bc2b9465b81be196c36086bb0c36198c48d465b81be225c2bb89d50a62196a53dc6810d7622aa538c1ff14d312d444f84f694ab07fc1284a238a1e14244164827904e15da251c4a30a2d287e26484c493ff0b141cf49f9825604a4068810692bb29c41f448e18a1613a2459c8e10ce11ade35b857a90eb13ac47b887f0cee1a12417c7f1115520a627588aa900f11c42e147f791560dec3fb474592260ef2374c82f0d5919d65538a368b7720a424a45af888e111449a8547033e25c2115c211065901a62d785bb00d107661d88a950a41019e21f84c28057201c015855100ce1e440ec822b036e2572330c37d0a1e0b44302ca7b0b2917de23587e50b2f198421a44a18abe2ad2115c4950cde19ec33987eb103a1f6c326822b0a0e142c3ce859709421d1416f83b28b2f131429dc3db07c5128610d82390efe15341bd88a1067508ae24a86750b9a19cc326866f103a1fbc2ca852306f60b2416f877f0e8a08ac02283e8845709ac10d82390b2e1e720ecc7970f261ba4403802b0f36019c3c8844b0e2606dc2a8860510ea121c24488b313f21d140ec85c90fbe17341f48523008a0b24168826d0b7e07a452041d98a9606dc37487930f2e18ec33a86cb120e125c2d385bf08d617dc3208ab70abe12841b7837b0efe29542ef821b04560d440ec80ff0a7610cc09244b987c612e43f7864891671e5c3c986e910ea1224459863b0cea125c23589070b8e018c1f1864d0d3a2556272851c920f0df416883b0916717242e683e30a460b442e348758912142c28785090b8e018c23584970d872a841f1460585c6012c25585230b1a241a255c4ab0d39046627289fe80571b0c03387910aae04643ce84c90e8a21d401581b9009a125433984ab8c9a0fa2015c0670f22155c36181190f3a13243a288751166142416f837d06fe1ba43c98797005619c434d848f0a4a13b4233882c8057019c3c886e90d861e5c47f855702321e742648745005621d416f837d0cfe287c29284ef0eb612ac302849514d219ea302c0670f22155c08c879d09921d14015877f03621cb44aa876d03fe12c2255c5f70c8a127c255822f04a218143278a22943f019c3c886e90d861e5c47f864502322acc34e48b385be1ba43cb8523143e1a7447f864d0c8a288a43ac2df06fa0dfc374858d0a461a9434e87db0c9a22cc375c1b90765046603387910d860df41b7802b0efe1e6437586e90f261e5c25b850b0a960f8455884850f36111c22081130232151c389834b13f2086c3a28237012221d424d809300c6295625d84e50d1619fc52a4ab18a96142c1be837f0dd21e4c3cb8ab10b1e157c2b08a1f10ea20b250fc1b905c6287c24a4ab18d9a1b2c33b85cd092a0e9c29146c380ce1e442ab86e90f261e5c361874509921e74285854b09362ac417182d110ea2adc557c6cb0b9612ec10d8aae956f142c01185950abe018a43ac49b09da21d2558c50b0a461a64352869b103a1f6c3ec80230b2a0ec42988ab08d87019c3c882df00561dfc37487930f2e117c361850b0a1e142455d83b10c7218ec31e864d0b9a19dc2928497092a13b42288489156e22ca55dc0670f2200ac3bf845f0d86142c28782df0dd21e5c0d381b90b4e19141d58ab30c712ad62b0882c95671934511c3c907c522ce2e383e28d870b7c2ca84850f36148c352869d0fb6193440583b10e260684089844702860f6c02283e688bf0b7c361402b80ce1e442ab845f096e13243a282df005622cc367402b85be0dec2a686e90f261e5c559850f0a1200ac31187eb0b9a18d429283b109da069c0dc8063144620b2015c50905be0dec2a686e90f261e5c55a85930912121c01588b38fb622ca55cc0f1065d00ae2a686530d4a1494276802b156f195c026864507920f9a55ac5090a1e0b7c1bd854d0dd21e4c3cb85330b0e158419e80ff156a19ec35284950a4a069c0dc84ed10592ad63ed861b10160ec438981a1036204fc39680cd01e2247c3b64ab386f6153429185950b22)))) (q (q (ReplayFast.packedGroup 6 0x1df418d832c857709f418d81ff057613741288b6f04361a040f3869d094a20543e744dd83fe17f42ff87eb0cfe266c25787cf093214a40f3821b047a1aac3c742bb83fe09f418d836f0bce14f40f3837b04361e3c52a823d0bfe2b9c3e74221801e09f45ad831b054e0a940f481df041e082c16486b315661df43aa87ad09ba1f3c15d88330f1e23a413e8b5b054e07a424d8b2d16b609f415381e9054a0b2400780091112083c3be820b0eaa1acc3d688330f1e152c28587bb0e0a078c3f7881d130a008c2ca82210ab2157c44a84e101260054201806290670dec41942bb857614625bdc56d0a2d2de63f5881d101a25064a0859289bb2acc5ad827d054e082c3aa820f0efa003c4fd8723054a1acc0f181df09ba179c2b6859b16ee131c5aa855496ef0aec28b44dd95662d6c13e82a704161d54107877d001e002444489fb0e460a9435981e303be0c6c00882b905ee02043b988c907ae241426e4b7593f61c52559c56b0b0609f40078b5b054a15ac153831b0592078c004888908ca11e400a84e10a0e1524213852315661a6a5b9c63b0b9a148a5b8ca4701aa1672461c69d0a4520ce461883312b12dbe12884af043612640f348c593a218dc33f87f111892d6e0078009111201cc5ad85c6927b08d449e4887801e24fc176888696db0a9415084e303d212ba5b5c55b00461b1c33f8ae296d31dec48f878c96cf2bcc3a94b6593a218d45b1c81d0ab6008a5b0c2df0e812d7e265855696bb132c2a94b5b84fa003c0048889063601cc03580150722129c357856d032e22541d08ad9058a0a7c2704b5989fa13ec00a4b5780461dea4efc75514f61d4a3b9c2b90ee525ee17d897b118d23ee13e831b001e2b6415087738d660e82358c4eb096908ee47d89de83cb077c0f2823b0ee61ac25aac44b12091ff61d588410ff92d4e2bf840d0b012d461c187b0969f0c3c197482b87ea20aa070c0e10d8922260ad856f0de2222256ac0df15222b541934a5181ba29425a5c0d112fd2cee17082cf00c52bae0b189cb169e0cbc5758743169203d459d8b4a969f058c4e58b49149208543a18b4d842e2d2e4fa875896930cd4196831114ed2d1e14186ae968b056c0bc4b4380e20aa2524c31114912d06225878a967f13e42bc4b3d8fb22472357c56d0d5d2cee076820f0d29167e26c859e967311dc2c04953885e254a59bc36b0baa041a59ac59b0aa92cce0fe81ed0b412a2e4e5884b15e2005a522c20f042e005a49ec31b094a082c49e461d825218741a04a2383fe126c17d854f04460cfc30f867f096125ee3138686901b153454546f582b61bd22e8c05702750f2e1e585d08a0b132440645018a020fd42824851948a25ea231c52b08c51e1620d8a22843b00e410e450d8a9e1432031c41900c5045600681148ba300dc2e847338db21e122e3c31b0e65159657d8850829b15940a644558ac2115201dc03b0b8d28460788a10938f1d8c4e349ff808227fa51dc56d14751e56187879487c3010c1f04b3183ca090a597c0f3042a0cc2596c67d09612cae559864a965309fc1b64b2789f615fa592c20709612c8e2758a70964313ec2c2445d833e117421844dd89ba131a58fc38d062a0d2a540ca810b292b560fa8ad4909f13bc4278b12963b142c2ad84e989d613a24b8c94912e2024258dc315046e0e5c1a54b19862a00aa4aec95d0869269e27189a6962f11e42c24b158a8e1102589c20509de22ba588c5990f452c3e4d08aaf89362aba586c3bd077e0ba45644b0b89d615ca476c0d911d92c26217811708912c1e24d84b0901b20342ab4b058372125a581c15902f52c061238009110301644404aff92ba10ea53fc3d70a9115e62bc86bb0cc61a0453f4afd841a08541e94afb807e01041a746b7835a11c435b849695f3099c014826a80a70bb4029821304d9196618b865895ef152c28584eb15e6147c1b7869906961fbc10d8984904713ac236851f104615ca57ac54b06fa144c2c848b3836211bc4594af38ab613ac55e4a4f866a0cbc1068215149d212e188884a95e303d45764a2789d6289a4c7c56b131d2bbe39589cb15d60c4434a8a7715db085419a4aeb8e56272c196832f041a29da574c7ab05b21d9a53dc4eb14f62b8a573c67f115d2b961dd82c7159124ee30d893a95c713ac4574ae18a9a28ac2df84890b2522ce459849095b713ac2ad8ada95bf152c4c34add85b21d9208ac31902292b6e2b9854b15b504564a4811501212b6e28586b50fde261208ac1150699025e20c85a106ee0d5c1d782ad012e169a1d3c1b9074e0d5c0e982ad0fc52a6618b823d069d287602d8142804f04fc013814293ff12f41f0489d8c3216c42da86bb12490f7e18b83d0823b08e4264811d113a0d2c1a88545007e0f7c261489d8992227411c82c50946251e261890580860f7a44ec2390992287c4a383de90cb11c441344dd89ba145a08ec239023a10fe18c8904823b13242ab880d153e08e408e826904d6227411c84a3098610fc1a78351062e0c541da83d113fe084c04082f4901b08e42648a1f098210fc2a2834e89a3148c50e869a823b13242ab844b023a08e44a88045007a203421f834f06a2151417c8317062a0dbc26083d10056141c014805304ce252416484d10e121cbc54c872889a3158c26881b1075e18d431b881d0fb2164429589c511de) (ReplayFast.packedGroup 6 0xaee0ef834a84432d6c13e80ab0d72221c05683f50272003c28a81e704420a961078994844315c416389df0442138c15282c905762bcc3d543418656039436242c783d20a8427b84d50ca108862b889df118a17fa0f3c38d044102ae05683f50272003c13e8b5b01561acc49f82a5054225bc27181e9041e1454110836f072207140be80cd0bea079c2fe877b0a1622bc2a7855b135e19f2110c27d16b6003c35982a103be2b920f3c7530e861d042ad854b093622bc17d867d0d0e1a04353861b0d7615cc2198882815702b409c800f04fa2d6c05581e70442214c163820b110e0a9c0ab84dc858f079c5ad8139015615d2122c8410fb9088649f857483cf02ac09c857104fa2d6c1b28157110e1d1c3a1837b09ee16b415040ab8492003c13e8b5b063602ac10782a1141e09140f3853d0441091615b8244815704e4007827d16b602ac328841305be07fc3b5837b15e502ae13e8b5b02720d0415284e3071e0b7c05582c6871f1eac3c088af0936088c2a7886f0cf90d0609c82c916460b1a15dc4eb118902b60078009111209f45ad80150b8e129c2b680ad054a138415c82bb0a310b1e3bd876b09d623e215dc0ad04fa003c0048889002a1abc0ab838f057502b65ad827d001e002444480150d5e055c44385c706de04e41a082c70e8e1acc05682a10ea607a45b542c796b609f400782c7041e0a84359831b04fa003c0048889002a129c163820f03ce171c5ad82a105921abc0ab8341027223ec18d823d15ee1eaa163cb5b04fa003c1a082c70ca307a415086b303fe1dba163c341001e002444485c706de04e4163876f07b217fe5b587aa858f003c004888909c62d6c13e85c706de04e435980ad071a0b1c1c845f596d61e32163c1c5096a1a1c30d867d16c62da42ad82c68683003c0048889002a2d6c13e86af02ae221c2e384a702720d042ba838f07b21d0410788fa8aeb15c42ba85ad83d2277a2bac36f04fa0a8427bc2c916cd0d0609c800f0012222400a84e316b609f43578157110e171c1b784a70636101c1a081e715b209144ca88c509ab2d94209c1ff0ef50d060078009111204e427185c706de07a44624339868214b419c4407815a24f42528b5b04fa0c6c209840705ef0a840f382b705ed104e004800f111209f45ad8139071e02b404180810742179c2e38559081a104c054841d02f911463ed880a84ab013c12a88fd024d107606684eb14e90f6609c83d90132138c538409996b609f415381df0131104e150840783be104a1ecc0ad127a0e3c09c87470e8624f40e784eb05f6156c1bd854d0fee22ac35a86c10fd620743ed861b101a0cec2c884cf07561f7419180b105660b8c0108732871f09f418d84a5047a079c0f4813909d60f62163c0cd02fa119415081e9054a138c2b981e58d761a0435840ad83ca003c004827d16b61acc44481390ae20b1c0be82a5083a101c1dd8391071e02b220ec1e5001e002413e8b5b0d66222409c8571058e05f42e38391071e1074056438f819a01142368afe858f25bc23d41e5801e0024444827d0d6624f45ad82a1041e079409c81c315920e3c16385e70b8e141c2ac8403054207a415284e309aa1d04228870a89ab0a840f482a509c629b4368871708da208c2b986b50d7620743408a1516da2cec294858e88a3037c23685730d821aec30d86631239104e09c81e90132138c1ecc55b030b13dc25a40ab84fa23141b785e70ab215d423486bb0a6e1a045b64099801e0024444827d16b6082c0f181e902720a9416486b30132156c1ec82b905ee02ac2758009030a12d400a86810ada1a7451e43d986360d2a15dc27d16b60a94007800911121dcc2e342218ee60d9a0c2c4eb07b2104c25a846510b50266107827d001e2d6c15286b30416283c1648009111207a409c87730b8e156c275840316461b843b8876f0ed60dec2a684b5141a19f43438681103a1f6c30386bb12720ec412b8573030a114404c87848273003c004888904fa2d6c1108b59057624fc150875503d2077c0f1820f0efa04e458f878f09c617d40e183bb06de194426a87cf12f6266a26ac4c707b60e0425a4139863609f409c84d506ce003c004888904422d645ad82bb054207a449f84e303420dbc3aa87ad05be16b425a44d5863609f409c836d06ce065c0078009111208845ac8b5b057624fc150820f03c6077c0f484e3102a25bc0b6801509aa1d543be87ad05be20cc3e7891f098e1e3c1d085ff0106037c02d89050e4612d4225867d027a1fac07f880c923f131c48289fb11921c8a419c4051335205618d827d02722d6c15d82a1041e078c0ef81e9127e003c004888904422d64271801102fa033407d85ff119229fa2ffc7550efa1e3c2fec9dd123d04e60078009111208845ac827d16b60aec150820f002228ec4b7813902fa03ec1b1c59b0aaa094622587cc82732d6c0078009111208845ac827d05760a841078a3b12de04e41b18157028e15b449f87550efa1eb40ef81e909c605a412885f593f61c8a128c1a105be1eec3e381cf001e24dc04882ab058e141c28a851f096e1a64352869b08aa1f6c303867f14820ec412885f506f608ba09cc009002205e40bd80fb02722cd215dc009001e222413e8b5b04422d64271831b0d660a7415d8755110e055c1b2836d10a628ec26ec40d02f10aee3d682c90576)) (q (ReplayFast.packedGroup 6 0x1472042c05909c61c7406487a70f5e1bdc20a878906f606dc18d850b0a3a2a040ec86990d46122417182d1103a19dc2d58ab7092e0fac34f40598f8209f406487a7063612dc2858059094e1f2438e81b705ea0214164852302361a8c3a7867710f6160a17ac1b70482023c1fc876305b2046c1b7874f06ee19643cc8285062a0d9a042c421083e2c24120871d07ee021417a89e70aa20d7c44083dc86bf0904109826d004a0aa217ac1b7094e1f2412083f707de151c29f822b0eee281c3cc858309ee145423e405984821c7406487a7036e023c042878906f601642b9855102360b245808ac482372dcc1d8405981921e24120871d0f4e06dc20f808f011a02142108449088203fc08d8551000e004402c824704d609a416482f504222ab43bb431b8e3a107c21087c101921e9c0db824108461f1435c8a1f09921e2410d84bf06f6150c22480ff0672187431186250fd6012c2e486770c6a0f8c24a8907091200ea13ec24104fa2a7c3e2427d8a1603243d384a70f9209041f78aaf00be1e6451d857e8193129c3e482410b322a7c3e280c90f321f0413e836f070624cc3c487630982213c3bb427d81921e6425387c90b32090454f87c50a162c3a064c0c9094e1f242cc8241153e1ec440583ef14761fdc1fc831b063a0f7428182eb1266084c132835f004a0a82064c4a70f9216641208a9f0f62202c1f78a3b0fee160423283f904fa03241ee850307b20bac109842704ca0a5e022895c819309f412084a70f920fbc51d8599153e001c14b836d01920f661fc84a90a910a5e25387c90b32090454f87b110160fbc51d87f7011e02141fc828505320a5c13283d900b109f625387c904820fbc51d87f707ee02341fc8011015a057c1b6827d0a05202e25383ef147609041fb808f011a091c2458011015a0c6c0af836c8fef16642bf47e189da018a3d8c4a70f9209043b9c599163e0e3443e825f07791d3e25387c90ad60ddc3cc44d38a12134a39bc1b905c60eca260c2411096107c2108b09111a13044ca47338456140a341c1c30e9517ce10a85fe894f090420f84210846129c3bb8b1d0f8a1ae450f84c9097e1e2410d854309d60bec2a688ab0d6a1fac4c1833e894f13ac120841f0846129c0f485f30f8a132425f84990d0622aa2f9c1e914f5129e275824110761e642ae84a7099223843e244a7848220ec3cc841f08460cb42a284a7061a12fc13387890f8a0b241c18af28413000c2f98208848309043a746fb80b2099236bc6cf0fb60eb235cc2410e9e08e426489508d6707443f146b180e205ea357c223130d16b60e183ba81c30384195441181e22232203cb330d8a03541924241880e09043bb84110f1216b43e4859913b21e9a208c2410eee101c20887a70b321f243e085f50cb61c72208c7c10bea1c7412084110eed17f6563882c8beb107c21084d5889625aa209c2df0b7909062fa841f0842104c2fe87a705be1e242a682410f8a088c28589850d1a230a120c5fd0f4e092420f808f0846109412084c70a8a0cb419784d5019a03ac4c9871c8827265420984d48d43156c328c4eb14d517fe07983348bfb101c2cc87c90b5b156c3d786f7082a07e2203c7c107b21c7420385ad0eee107c1fb808d07f210841f7899f0e6e272c08d84490a8e0cb426a85f593ea1d8a203c40707de0fdc1fc82490b5a1ddc2a985f5133e1cda2fac41f0846272c446899501ea0f740ef81e3098e132a2e3c0f1066915ce20f808d084215ca2d6c7c111ce27ec38e44f59022274c1d542f789ea0bda2bac3cf0dad15ce223842f0235156637d808d010a03bc07488bb0d420db229ec30f1571147e56185a08a3306e42d5451584262d0a27bc6fb011a02141ee86a104160a8a270c211066913761818b5089ab083c10b83dc898300bc1ee44a7883e023c2118545061a0c4425f8246887b0bec1bd87b088272c243e044078e3a0f6647387c085ef0b4c0fb828e858f11e423b80148577012c1f440ad863602b415d856b058e0bdc1f783f90f4e16642bf85810a0609f4175836d02d60f1217bc00f05ee1eac425876f0132213c3ae42f78b32048a163c2bb015a15ac425831b07b2160c232847908ee0b1c17b84a7050613842038366858f0e9418d83f9011a023c3bb87c5082626f41d082c70bce1d8a209c2330f82232438e81b701be24021ecc4e307b2259c3e24407858a14621ecc4e30132212c1d2896707b1101634d867f11ed0f663b3877b15d2081442642b78a161de456e82b70ec90bde04c856b002a11dc2818582858f0bec58982050fc10a96277850b05490aee3e480990ed202b43e7884b109e1df2091c12307222c3215bc4ef054b147c34d82358cfe2c4a110c59b153d079e25a86810d3a1472056c4a5046a132426184c10636155c5aa80ad087a15242b68b7b16ee020c56240ad894a08d44a340ab87561fcc4314099863602a449e83d9013221ac3a040998152101c04c40a981560a9409c827d01562d6c05682c704420dbc2f3855906ca0c6c05482b7081a0aec15340a984fa00245ad80ab0d72221c05682c707ea14540f3822106de179c29e831b002207a415382f7081a02a40be80fb119a04bc5af42b7859210141b7800f056e05f4066832b0b621aec2f142b7831a0adc1a544058ef613ac1c7c405115d0b1e13e8b5b015608841b7831b0542) (q (ReplayFast.packedGroup 6 0x1ea43a888db0f9a1d4447e802b0ad60c5457d82c7111e15d41b783990122024c0ff8913113e16442c986fd0f661ce428782df13c614243f045758ad60c5457d8b550bce0d341b383690216043c097813502be22e44bb83f30aea1a62163c2c713ea1c9c0d880e311c5244e36786c70c3619fc56640b58ef21ea405a8750920b142434f40b5816a00ac47eca350c6e1f4c0ff88b091f704cc42d40b591b602d2419c56b062a20ca47cc0e901de005a478c3ab0c6a18dc40e87d31142200a05ac31515f61f342b580b50eca20ce04c84211066235e07480ef0cf120ce03581c1126e05d423b847902b20f5c41987a2816b0c542b588930f661efc37e8afb05120b4c0fb88d706de0e5c1d584f5012218d431b8093103a1f4c401832b016a0bfc45080e50b3a122428785be91af15ac18a8a8f06d20d2c1b3815b11ae2a3246dc6fd0f7e1ecc55848d787ae20ca462c15902e922ee16989f6908307dc42048ab8ab611b42bb86c10c361ad440e8323065602d417f80e50b3a16842df88ff091224e2440c0d5074d2106458884103d521ae0be803108f20f3a42dc1c1094d20ce2b38a24904710940cfc9f50e19045e08b819f087d1f16047874116c226d42c489ba88f7023c3bc441f82b2032a036c4fd05510056036817c8017002c00a88aa881303bc02881c102790fe620083f887cf00ec1f3440584721c721eec2390e3a09aa1c0c40908f505be0e381bf0121023e0b783dd011e0e043e287c887030f741c0855508961014391846d110219943ef8a9f12ca21aa202c3dd07021554225852b153e1c2c4b2886b13ea1a1438685b5086a11944be438187020f7438f8a9f0a5614a43a881ff13ea12c43b286850b6a2204477843908ca1ce40668b210b02235c2b487a2811f0f7404787c91016208c43b43b78a961f3a047c3dd02de166404783810896107c3914381883e1f32047c16f106616642ab84c90702023c20281130ae627fc464835107be0edc013408f87ba023c38544058a9a149c236874309d6216c20243818aae13241ee87550e4615340ff878f022615cc43583db070120ce2cc87cd116e20ca455c0130d2d225609f81450222015c04848898b9a1d8a3bbc7250eee1cfa443c5070ec5072e04181ca874f069c1d3476385be148a0b7c16f10ee21bc1ee82a7089622dc3b148818a5610d23b1c76310e121de2a5854d0f1921c62a687808ec715343a1854d0a5607fc04782df0f1e21ac34386850d021f6c2da869d146a10d42928763005521be2a6878a854f1534388416f82de0f7415387150a961eac47887a8854f0f7443782a7089614b6089857309bf155c156c4c907c10a9e1ee886f0f9221c4033802b06ee0f743e4886f10e2132454f8067005608e42828507023a1b4438b859b055a07a4102826715461c345bb807109f6137c15342ad8a52149c29681e7096213b4272867d0d0a1a04314881d0c9e1a741ab859507d2148c156809b8136018a438c3dd116e1f22437c80b099208e438f88b716aa128e26184c50a8a0d2c16284a290d714a4258485386ee00aa426c1b11409211e46484bd11e920ce04787508f8b239c405419f897a15ca0b7c3dd02de1f24405844b16bd05be419816f0896044c2ab8573097a23241a880850a8e0f7c2218199033e0e7c218808308ae009c0e580ef028200940bd45b38e8e27d43ae416f8a5a1d443d486fd0f7e1ecc0ff87c5064616cc2d88639146a2c640b7483387ba14b4385871512ca0b7c19186170b62173431c85230b122742411c44b102b044c1f085729017152c3e547c98a961c823e2c52d0c76185c4e88737064a0c8c47f80d516651f0623b847913791ec62a2823909862be41ef47af846e02423d3c4e31575063e0bb817b031e028c0e643df86320f7a3d1c00b0026005433c45fb80260054005866c880b14a4202422f8bf608ba3ccc5270bc51e2601f804106a116be2d785588eef11dc27d81d68ec7138c232808c8ec30b644f845bb8b760eb2163c20503fe1cfa02cc059058d048e02c81228133016404c40a980b202a23a7c05912891d1602c8b588273016409c418d80b2063238ec05915a51c6602c8b0c8def0164588431f80b20c7a08ac05902291ae602c89708d33016446d45f580b21e8a2d7c0590e8915ce02c85ae8acb0164564423f80b208fa2acc0591411002e02c800a80270164009454380b226ca28ac0591225005602c801489ef01643b044c180b2252225fc05910a512be02c8876894f01642b2446980b224d2211c05910e1108602c8894872301641c8409180b2024220fc52b0a4e11b4530416182ea05f422d8160882b0b3c01d440583fe13ac25743f980b225a438c800b12ed0fde06f88f280cf08e428284c9062a2c6c251806687df139441643eb8cb61f3a1eec52b0a5a090446c43d9836e125a1afc61506450c6e21686f480cf019c1a742f5816e053c4238106848319a430d89d482df0b7c52a8a8513a103263e989d4811f149c2968468811b15ac2c14085862a0d3a02cc0590a9615343e286b90f11016606487a7094e1f24120841f07ee023c046842107de1f0402c85f508960e842ab844708820f3c264810d0a8e14fc3e2850b155e017c3cc827d09c613bc3b185e706d2160c1ee815f02de15641098055006101663e082410846016404285050f8a142c271827d880a) (ReplayFast.packedGroup 6 0x6c40aa407d803e02a4022805500ae014c00f881502ae045c0878091163600ac3e5805f00fa0fa208bc85911ae04fc25383190cf102a6029801f02ae20540e5810f022e02a404881c103d60512054c2370f960adc05482e512da19e20f5c10f0f96235c11980a9056d072e0a0885911ad06be0b6836c82af00fc020808701121e24042839e822f042c0748140803f014c2aa859b00a6007c0ab8117068a1ea20abc053003e0144015841102ae0d143a887e1111a109440f415787c20e643a883770f961ce402f82df03622022028c30d0682243c2b58815002226540f181e105d9007e00f80530aae01443d44117902a1ea200fc1170ea2045c00f877911b61f3208bc01f016b166c473401f80a6155c00f875100a3044c1cc83db13fe0f8c1a8834f010a19241b785470056207422185631471007e029801f0aae014405a802b11fa1de205ac779016a055c39c866911dd02d618a8afb10661f82028c0530226045c1cc81af13fe009c1a8834f010a0dbc2a3802b0886158c24285930d9e1f6c05a401f902a1f2c0e580510ef20c5457d856b0e721efc37e87b301c611bc00f84208397104c01540518ef215ac210836f00a2033407780e903960d1c3b24051862a2bec2b5889308420e5c04881c100a205140f58765008a18e416981f70c02095a1ccc1130ae5055e30d87db02ae1ce21a3c3150ad6026457d897680a30c542b580991126223c57d842101220704028814483d71d940f5802b0ad610841b789b0868b0c3408982690ae62a6407580f307a10d06186890f0ad60cb40088009094a07840d782ed8a920db423083d681a71f6c30d80d2839707dc43389b0835f044c2b98a9907a1068e1bb81ca82af1efc37e87b301a503860ab891e81a7068c070830101a5068e16681a3075a06bc1d942698226050409f80a5094d007e0d8836f07320e5c1d680910c6a18dc049881d0bda1f4c0b383250656007c29988a10d8a2bd424485a683970bf43ed861b0c6222041d641bb890e2642065c54707be23d205ac1a106de0eb2054c20b04ca0b94176809080a702a405a805308961f2c06580eb01e604bc42c86788197112c53981e9042224d43b2810b0936206446584b104b2096c340813b01961aec0e5886311e21f32029c44b0152014c09788590f520334225877911ae1ce40d8809788de125c289867080a7112c3d480530896128a029c44b016a1f2c04b80a9026a043c085803f089606ec1a086590cf2014c1a2895104d1014e2578053056d0d0601f834704d60ae404882ed056d06ee2a8850b04fa138c27583410f99025e22580970f51032e09d893f10b606ec49e87ae812f02a405a80970896032c251c7790e7206c4225873902ab11bc25140cb86320d341a78237001a112c49f8945012204ec1cc8155008a032c21387cb0056112c25f82fd0ef112fe2b1849b0b8a02ce32583e8812f02a442c844b016a19e402a87cb110a02a442c844b027612fc0e5834d05f219e40d080190896126c01585630ef21bf43d9879b0e721224071846f016623bc0fa865f0cd218a435387db0be210ac04b8166839706440e5839e897f02a409d888510b2112c18a8afb069a129c25f80a30cf2112c47d8031079e102c15482b691f707a4059c44b0ef21ce4477849b0165221622580b50f9602a442c844b110a015433c488581522164442893f089604ec47d81bb0f5e0e7c1a182b904ca19e44a8c213056d221649f8315110a23341cc8afb0121251649f89449293083410a8692926b083410a8678903f03ac07986788f37207c3cd89350cdd251e0668330903f207c39c49458376024249fc057038204ea49ac81d12691ebe3c487af06a124f618a8343073e0ae413549378b222bd428880628b0f14bc2c384ba926b158c4c4491b903227a446540a98152112c186832f065a03ac079812f0cf2077c46548f1861a0cbc196812f1196077c48740a98152231622587a8815302a43b1c44b0ef102a605a80a908961d4422586fd0f7e1ecc3e687cb0ab611b42e186b50d821aec35f881d0fb6198c33b8af5118a2c1445585bf0b4e07b40fe8b3316e210ac49340a98152112c3a840a9816a02a422587390ec606c40718a0500551d8e2b58739036211bc07185130c6e0eb41b784208a271f4c3ec891a89eb112c39c40a9889602d4054445f85a623c2054c0a90056104c3e543418b0a15fc23b84790ace1e8a054c6fd0f960c5457d856b112610841cb809101260dbc054828905a60eac27a86350c6e144c40e87d310062284244834088430c541b3834b057b0af4598424386ee117a054c31515f615ac3b280a9111e1084121806b069e04bc49b846508ee11e43d1889903d2124434d850b0ec5247e0dd8174923b11dc0bb491382c2065c0ba486583622192487c30d15f615ac44688e381d603cc4bb41af85ba23fa0d1c1a3035e169a070cb3301c123161bf8a9c86831ecc3df87650b4e07dc1a0880281c30384191488191621fec1d581fd1101127e33f87d903fe127a2bac3a70755127e258849111d6127424f890e892319fc3ec89608143069c2484051873215ac0488051014223144bb40b58aea02d245ccaab092d227e2b5857e8aeb15d444647e193ea1d922bac44b01d603cc09788cb047a19e205ac2c70169128e41288ee858f08e45aa84c9094502d62258779016a))))) (q (q (q (ReplayFast.packedGroup 6 0x90c326846b1255080617183b1040218e2121c37b0f0a164425082d10235068e05b801f0e86068c0d381b906f61b643a4874d04861b3433b87e5091e119c3c2866107de2a02121c5950b26143c29885f70941068e05b801f0e860dec2dd419788560412069c0d512fd02de05b89ad01a5057e1d686370fe2201a09ec425094e0cb2069c0b703f2007c0698485090e12243c58953166a11bc37381b102c604f43b582df02a6072c45c41538ad60c3c230832d03c607842a4836706da10b40cb815e827b11bc3c186e50362038c50282df155221a41d982ff060207f431b85a30bda17a40a9816481a7007c069878f0ab62192069c0d30ed604f41b781cb0ad60c3c1978367065a03ac07981e10d2904f623781b1106e14c42cb40d388de1e1c3c186e50362034c33d8492816f07e40d180b70486121439c8953027a1ca44fa8727084a19ac125c0f3018d05ae125816b0a66231a09ec7310daa0e5c09e4243816e068c39887350daa0c7205bc0b701cd05ae28580230496206c286413d891210641bd849f0c6e187c3258671101a1aac10f829681cf07e459a40b7834607e412180b7027a039c1cf877881cf00ac181837b0ac6273416f8489090e1064242895301ce188c3f586210b9a18d436483b10b2206840dc850900521b843b889ef105900a60788ab9066a05141888b1500520f42073c48506f604841768801097e03fc55c8485088e0f6c16f877107c6194c32587db01cd04f605b82430912106424281a306f607e4090853d0dc21dc45b0813d0c3e1fac31a80e787621234073413d8a7a1de403e8b610dc61dc4370837b097e04f44fa875701321a3c00c807102d603fc19c833d060e0c1410e8643037201341e483b10fce0f920b5c0ef0242111c20483db02d60f8c0be864b08ca039a125c6210d92188c2e582230b0e008a09ec37b096e231c45385330d1a1b245ab40b78486068c1bd813d0056158c12586cf0b22158c1bd82fb13ae28d430589cd0a1218d40f681fd0fd618a41b882ed10020d641ab80b704ed0a5e1f38372827b122420c82df027a1bf43d98380827b07e41cb82df09121064242837b027a188c3f586210b9218d446183b10a1e06e41a3413d80fa0b7c2b5837b05f6275c176880d097e03fc22384430086109c1cc809912ee03bc038840902d605f409e8465052d05ae2b581a108460ec40b5863b134e160a1ccc75f0701090e0d1839900560dec2b182430b250e660d183990a7a13122b0c4670f0913163ba87710dc20c7616f837b094618140d381b90cc2142c284803b0b561a7c361848e840319341f141598ad603a418e8159151e0db413f827b040205d40bb807308ee004a203c31d02b22ca40094399824215ac1bd82df073200dc01a803915810e661cb837b094606e40d3866100760b7c30285090732101c1eb84650d3e160c1e687a6880f0dec1cc837b0946123c0d381b90cc219bc338836b0fd61f642ea880d0876035408241a3803e1cac0d1801f09890b362ad846d0aee1b043ed82cd0c36169c20388aa898b15843b58489098915860788335065e2d3452444c58f0e1e0c37282df0703127c325869b07d2148c1f1804d0a1e142c01d41a3803e068c0e5869903960e040e5856b05be0df41bf87870f061b940ff84c508ca11ac233858309c61494352869b0d46181c33f8677125e28542fe44c583fe123c252c4910ce1117e2b5827f05321f042c141a38b9e068c3b580f1066a0cbc1878a490056085c2b184c50eb1068e37387870f061b9422f81ff03461d6401580990ad60b7c2b0848f08ca160c27e84fb137a056c25286950de203a4547836d02ee0afc10045618cde19ec338881d0fb619fc2c985950762158428781b91482069c2df469987021e3c236855b06fa0dfc3c387830dca15dc41386bb0372198c47f85bf115607b40fe8b330d8a2dc431fc42b1261173e3c7846d12721b1c296c7f10b85068e2b1859303461b3a28cc223130913d645a833a848b038c12283ac898b18fc4d844bf85f2151c4a1833c894f085c33643e7891a0ec416e824d07cd129607786b080fb03a403e44a385be2aac24a4461861e15ac471832e83f307e44624421861e15ac197832d06ce03ac07981e10d25107e2b188b3005603345a741f983f2007c22584f508260dec3c54413836211bc4848a2087bf038c3ee43d7834e14621d0c4830b210bb601b803906710b4e10b869481570b4c05541f988961d44225801f0f52112c17687cd0ab61ecc37e87bf03f10bb65a08b5508960bb41cfc0f113960cbc18883350cf2085c3f0439988360b7c30242ed86f61de417d89d70eca0bb42b585690ace00ac3d184fd08f2104c34c87ca85db0dec3bc87b30dfa1efc16f83970f960bb42a8849f0afe1a6c4db439786f6256428588890c450e0629e876a80fb0c74086807c86e72c1452d834780760f8a100c1910741039e3ec8491087610d40f782010856168c2e780e6868b056c48e4341861e205a176c7790f161efc37e87b3093e187c34d86ab0436221c26242b780e221aa0f5c07102fa05d4018845b0701072e1bd83770efd01f6217841e80a70dcc505401f80a6007c03e830d116e0f841cc822b0eca1f2c0aac50b09de09f203ec01f00a601f408bc52d0f5101f6029801f116e01f400f80530a5a1de203ec01f00a601f429687390153) (ReplayFast.packedGroup 6 0x1b0430d881d0f0e1e0c372843b160a10d407284270a72056424289390a3e23fa0acc4df088105063408663137210d2088c44b02421e2c1288111026711b417d86fd07ca1efc3d985c30d6a1b0435f87eb103a1f6c30d8677101a10f458283790fba039411241118ef2212c2f988450cf102a63be884b0be6211400b409b819a0cd2036c7db0c3618c416b405f80be00a41cf876f0266017c3d4805f005222dc3d5850b0dda1e84054827d0936213c27284ed0eba01b4397846f01c623bc57f865f0cca198c3f785cd0ce608a4291809b091d01b601488b70f56126c1b982fb0dde1bb43d087a5022201b43c886930ac60e0c0e780230d8e19fc52b83468267231402fc0a906f600a402f884b108a17cc1e881330cd6068c242867908962c542238441065a00fc57e4133908a212c0788af1066a07a410881090ca9017e054837b0052017c0d8846f048a1d8c45b84970cde19c440e87d909062d5a02fc0a90052007c09988b702821dec39487790a161dd43b886e10dc60dcc13e849b09de13942768757022201b4015868f0ac60c0c02f81cf0d8e1b3433f8a570b8a193c258842907d20fb400e85a8828302a409081990e720e5c014801f070215c43b28141015a056401f806d0cf105062b88765015a056446b867900aa05020ccc0a905f60dec014801f0242155c0cc839b0056158c1f386110c6a1fec50183ab019a06841648145027e00f413080ff112a1ab430f86210c561b241ab859104de25e20ccc0290aae0ab426480a906f6066436a87350e621cec285849b04fa138c276808d08ca0adc07f86ad0c46189431085cb0cee1b241148b05156d0ade2228447084e12142cb41998ad6155c15684c905f60dec0cc80ff0d5a1fac31a81110fa21b7415b41118aae0ab40cc8111007e0dcc2b8813900da0f4c1fd89e480db084c03642b78c421b24125861f0fb21fac3b38399004614c415b41998ad611142238547033211741b4413388961de4225812102660e5e015856306f60bec37e87bf0f660f9c30886350cde1fec4588a0306f20eac07280d503720e9c316862b0c421b1c406822508790ade3af86110cbe19f41d0843508ca11ac233858314a6138c256413386f6112c37e87bf0e721ecc1f786ad0fd604cc0f88764826715c409c8159072e235c33c8133026a0ada1f7c44b0f7e0dec09080ff072e1d941028923059718642d885b50c720e6416543978ae204e40ac88d7072e19e20cbc33b032e0cf21f3c56305f60dec3f58629103a20341ac822d1386164a0f8c6110c6a1f741bc80d503e107e6213853103f1039e17d85b901cd028624480a085af158c501857511610ade10982b685970eac1bc82d70596260408243e581aa18fa112c07b020a08944c043a181ca2a421cfc84b108a17cc349436b85b222e20cbc24b073e10dc29881970b221754159836a873f092c05881050baa0dac15983a0872f084c02a8071006200141cb82b68733035452e407b8b52168c2ce85d5020a01ec03b8a5b15c2157c34f4397928a0f3c172890c8497106c20c859483e3184431a87dd12460eac07281f105ae0b2c3f140a98052007c3c080a90ed6092c57781cb13160b643ac822b042217fc52440a9803e1e04054875907030814084c4ef05b220f44e740a9803e1e0408480a90e550dce217810d0aae0ab42224109803e00a45a087810dce15c4084831d00da1a540e780ad0056072c17e85630f0e1e0c372855709921e3428589a1093609f43638a5709ca13b433f83478b8a2c944b1406d80aa03bc0388acf028a00c40e0809105ca01b41e7431d8426082c34a4109803e00a4084878b021a155c156846884970c3c425832f165e03ac34a42438e56272c5a441f98fd620744a086ac82d71eec2ad837082bf288439440e786f62de205bc1b102bd00a607380290f5200a40b5836f003e1e041c1879108421dbc0fc80b7090a1d1c3c086ed0f421e9418e84b707c2111c07f8a22816f00a40b5836f003e1e041c1879108421dbc3a3838907161bb43d087a5016e11942358467011a138c428849f0d3502de3a386ed0f421e9405b848e82d7039c01481f9048605ac3b78347090a1ea44a985b3084a092c349434788de058c3d486ef02a61e442b185930d9a19dc247415382a60044230424380521cbc0b5876f01e20cd44e58ab906221a4c10b85b282d7007c014816b04861d1c3c086ed0f421e9424f861f0c9619c436383e90d5a123c3f28595009a06042b0416b8e8e1e0437687a10f4a05ac18ec489093e0e0432583e305c21052121c0290e8e1bb43d087a5092a02de24f8670805307e400f80b70e860dec01481b1048a1d0459a846f0362058c121848509121d444a9831d0056158c1bd84970cde19ec339881d0fb61934011805d075e0b8c1a3431d861e0cbc0a980f3001e1972121c37b034711bc0d888370a62107a014c0b70e4a007c3a1837b03f2068c242875112a6090c3a080f100520cd419781a10622197410b873f09de0b6454b4243890a1d44121848d063a187c31187d90b9214ec220842708690c763a1880d01fe111c22183db084e0c1e59583e284871d0c1bd84850ea2122424386d90e921d3412186250fd6188433b86350d92125c1d8890708d60b8c14bc78509421642121c74306f61b5c3a1880d01fe111c1ed837b0db21d243a6820107c6)) (q (ReplayFast.packedGroup 6 0x1a7c37481010b51004637785830ad2159c2ec80730c06235415a82870022002407d817d031a05ea099c56b03d211e423b8133040a1d7444c840700e21a4a099c47908ee176206dc00301b504162b5858081b7007c38a80df117e1864308881d0b6a10ec2358a130bc202a43c8801f0e2a037c45f86190b6a10ec23286170fbe023427184b481531bb43d085630b26002c2468a428063164401187a90a0e14143d5400b8b22002c2c940038006007c054802b06ee00c2054c00301520dbc1bd837f06fa041406f859b0cb61eec38287c70f1e0c5406d8755153e0d341a581330f9d036e0db82df13e221a406d86370c7207b43e985dd019f0124067413381fe086c28583f7130a172c2ef41058b36007c38d87170da21c8c388846d062a170c36087db02661c2c39b8105115504ce54f834b0e42086c56d410583fa0b32054c003003e00c6082871b0e2e1b44391855b08da1c7c2e186b50d821fac40e87db0c3616442c9802313a2141c24487210e16141438887dd0062248a02fc4771689000e099837f06f60dbc00181b7140e00ac06f801f02b2229431b85db0ce21cdc02f88f30ffe23fc07f85d302ca11bc054415982660dec1b78003036e281c015856b01be2a3c0b486370bb619c434d89f10ec223cc16482df01fe056404c81410d2a1d0c038831d05521254271858d0a3905a6452800282cb23343954159919a1d620a0c56b0272026418a896906d2056c1fc4133800604160db80df075a19d431b85390fb22362052c4c90472099a036c78500da0a5a03ec50b156e01b616881d8802b241c0b58296801712243c24003803e000c1bd871106ee00ac18a856b06de0da40a3801512d2002c38480e3036211bc0b285ed0ce2125a005c56b0272056c005401586ee00ac2b5837b0e220c541b78369028e1c3400a870901c606c402cc46f02ca17b431b82d907650056386836f06f61c441bb802b062a0b6400a870b069608e41528720802b15ac1bd8711062a0dbc1b4815b151e224c0b1814706ce09bc36887170e360c84036801901ca03ec34b88bb001e0a0c14081a100b2002c00a809080db07dc16c806d0e6e18d431b84550c1a1f4c14782f70646139c514406d83ee0b641be837f11fe1b1440186170c1e0a3417b80688007007c001871300da038c426406d80fa25940fa806d0ff6184440e83e7014a1c42036c6d10e2e1c6c07280d50b4616842ea806d0d9e08b402e80a5020a169c38881b905c61fb2036c2fd00d902962b181790e3d028623c8477001501f62b188b10c161c7c308870b103a0f9c0bc87108007007c001870901c611bc51085130c6d000e00f80a50ad60a2409c800300fa0234088813309c613ec06681a102e205a400583ad0c6e1f4c050832a80071b4438b870b12ca274416f86350c6e18e43fe881d0fa61804195832314aa039406a853305fe20441598003004608ba052c01f0e1a050405281590e2505e601185910e42141c282415990821c2c2b182d90fa216f431a8721103a164438f83e70a0e14143884141836211bc1b540a5803e1c343e886370fa60b6436887170e360294289832506560bfc1808811040616a448240a58e1a081407286d10e2e1c6c05281a703720b643e886370fa60c8c3628253102102962b583550da21c5c1d686350c6e18f440e860d0fa619dc191853305fe1b142c8860910f6160c27182d90a12143c13c828e8143113c0d0820703ea07a438686d10e2e1c6c050846b02820b2417182d1054209bc05286c70d9a19dc0ac816b891212520acc4a1105a1e1424e85c0814b0b4417182c90da21c5c38d8ab70e42132414b817f039a0294136414183420ec4069c6350c6e20743ec8463087102860a0890707620b8c0ac86c70d9a1f6433b80d301421f8a0acc463104a10da0a0c6350c6e20743ec8463086d04e623c84fd0b0504ce2b585710272160c27e84fb0016056c0bc807105361aa434b41118ad6160c27e84fb0016041e0ad834502f601ac14d81cd03220d92073c7d3167902a6083830107c9027634f85d7020d01f62b881390ad611e423b840700161a5c27d827f12ad017e01b83f70da100c601086ad01620eac1d686ab013a0abc3594029829e17ac34f401f805200c400f839f0edd007e01887a900be00c43d6801f100e1aec33188ee803f00c4397802900be007c3c088c50f5a11b405480e700fa1e441c1885d0d6a1aec33181f9086901f603e80990d25039e3d6805501de084c0f581a1116e21d43d540a98f5a1d7410284f910c6050435d40318062007c014805f022202a40ac812100f711b42e186bf0cee028435d866306f61ad440e87eb05da2c140cb8539086900c602f801f005204440ac837b02420bec0cc80310ab611b409985c307ca0d7c35a86bb0d7e1fac40e816b03f2039c331867705da2034125892703aa039403d419983620912018c05f0f9a017c00f80290222056439e87070f8e1c143dd82fb02420664018802b07ce184431a865f12460e84192837914060e640fa80cd034206e42ce8895055616fa018c70700fa04e447c801700aa01c410981eb159e00c40e08091079e0b9420588d483331f1c38287bb06f61da40f882050fd6248c165880c82b3007c014819902b21daa0ccc84b0be6211434a4159803e1e2c3c7801f005211b42e186b50d761afc33b866301a6) (q (ReplayFast.packedGroup 6 0xeb431a86370c7218f4314881d0fb2177433b824b045a06ec0248337061a22344ca80cd024a03fc17a834f06b20d6c0ef8539061609d40af809d086d01260db83ad0c7a19dc0dd86390bba158c31a881d0b2208b412586370fb201744ed850900f205c4024809f15de1d0a03cc1b7075a18f433b86390bba263431a817f092d00e65a780cd00f206dc16c83b10c721774095804b036e033431c85dd024a040c31e867713b606ec31a881d049618dc3ec80390ad601d4232858309c617e40364079969e0334187856b051206dc16c83b10c6e18e430685dd0256049407f807d02d2012404a84650b06138c0ec82910a1609bc1b680bd00f2212c52f8a770472021203cc0790e8501f60db80cd0c72177409280ff0c7a19dc4ed898d0c6a2074125830f0ad601d4232858309c60444425815f15de01f41a7823914bd044607f8079136a1d0a03cc30f132a0d3c01781df043101d631e867707b101a6067801f00ea0dbc1bd8377005615ac187898f06ce01a40b18b4f017a01dc07b8759042e0cb2034c30f0ad60d9c4c78069017a01dc3ac85e714ed01de4ca8157005e07844bb4069861e2234034833280eb004406780db022201d40bc4049836e012416e83a880eb158c03b807900ea06dc17183b10c6a18e440e85dd0b221424521817f8c52119c235846f019a03740688433111a27cc34f86570b4217ac184814f03b905e601584650ad6160c27181b705c62a5a088c011019e036c233846b02f204442b18a370c6a18dc31c881d0fb21774125822d0b2201740b8c5091401057e39880ed01ea0f1a088c02b061e11bc08889b502bd04460db8171076218e42ee898d0c6e19fc31a881d0fd604420b8c02b061e11bc0b882df02bf05fc4258a8702be0cb20bfc7250e7e02640bdc0ed01ea19720bcc011019e036c233846b036e03344468179076218d431b86390fd6207433f85dd131a04442b189f300150446125888d08ce11ac2378465036e00ac2b5830f0b060ccc271817b12ea0cf4081811100d905ee3ac872b10da0a7c10b8b030d2905e60668159111a10cc06e846708d605c42b182d105be1d3436c87430e920c0c00586cf0d8e189c2e288010676076c490417182b211bc232802b0ad60c3c2c1833305be1c9439f8099053e085c581865c82d30b8c45c416582b2212c4ca8a4d02bf00bc53c415990960cd4197821504220c4c32a41518ac620dc24389db148e002a06dc0db07b100e601b803500721872034c75908be1caa00dc01b00d104ce2c0856b154904461e684b281b719ec3ed8a36819f000c00880cf06de0dec1bb876b0056036c07dc11f0e51036e0a081090ead033e0018011019e1ca407d80db0cf503ee23783d8819f000c00881b70eea1dc437080fb08d6119c067866f0cf619c440e87db0cfe0ec448382e3052e002c244852f0a361652067c003002203ec233846b08ca06dc3ba87710dc2125424284890ef204243ab80cf0056158c08886350c72207432682bb001504461d88907002a0b8c41686c70cfe2852067c56b011a033c09c8a2e81f712941ec40db8fb6057a00ac3b105c60052067c477063503264118a108173083410a86968023007c001870f00be00442378709015202e438540a98152293a05cc01f00061c3c02f80110da21c5c38d80b9019a0b7c233846b09a2143c28585090d3e195c1eb86450946018c1e482008173007c001870f00be0044237870908ce11ac23282df04921b4438b857113ea1c3408880010342128c1d8811b091218e43c28601009a095a02fc36f06f61c44186881906960cbc19680bb03be00bc34b40118006007c3878011019a017c38580a90e1206c448040ad8ce21f6421d40a990962842008c003003e1c3c008833480bf0b7c2488a168023017c43682170021017e084870c802320d434b4003803e000c38a80110063196c3d64011802200c400f800300be1e441c1838703fe0bf42b1836f0e2a02a4064846708d6081c0fa87470f02037c37687a10bb61b1c05c8125015a03fc1e5865f06a21a9c11c8848817306d424687850b1d02b62ed820703ea037c09283cb11b102a617e80df048210ea02fc71501be017c3978097835a025a02fc56b06aa0dbc2b8871501be1bb43d087a502c62a3c0ff8747015a04cc34981f5040e0814046875d09f613f40a080710bb21e04227815b00be0bec1c5838906d206842a386f50326073404985bf124217942ce812502a210ac05c85da802300c41b7801f00061c54067846508de1cbc45f86170fbe03ec3a380db0f220e0c3c084b509c60c842c180110a821d74054834a81f7000c00f8b74802319642c180110a8215a4109834d0d26234c05d818e81b715c438a80df015a023427189dd0ad60c9c44182f90f020d9c2cf814116360a12067c003003e1c5406f80fd117d02a611c8b130f5500c600f800301b61c5406f803108d6119c0ff80cf0f2228643088619103a178405440cf8e8e00c4237872f08ca037c2b5858309c607d410382050eba04e427d85d902b603ec2998a9b019d03ee233846b0dda1e843d280fb0d9e1b2c30d89d505f214dc362836d0cae09bc26940cf8a622362018c0df0dda1e843d285130bb61b1c21d86690c3627543ee853305fe22843c08591091200c4287874703fa033a07dc0df0dda1e843d285910062164c2848781091a) (ReplayFast.packedGroup 6 0x2a408e40c985be262c38480c9111903c61868107029e03c40a881470ea1054616388b6829f041c08e80b50ea101e648885e280d30e9408383a5061a055c03c806d01e201a40a3c44b04d101e6186816300f1041e05a880a80db1ce439d811308962a642ab826900da041a03cc3a506c60e940ab8527100a1b043ed83af034201e4089844b153204fc013855701d60f4c08340798a4e26540f4807880bf017c38741418302133c299833c824b20743f5850f043e13d200ac30d002a0cb200dc035003502562a785188037025400d4111879a294a083c44b108d040e206877681f7152c35740db838e1742069c08f0d59033e04786aa818315ac3fb40bd861a292205cc05704c902de06a8301064902b626b84a881570bec4ea4093811a024a03bc73d01da01da04fc2df13d90276203856d0025026e40987f31009024e20e8330802b211400a408d83d201f2042c057028901f6275818480f31ce40f2880480db03cc07583d280d3104439c4049896e132a01bc34110762d3c060802f07a500a639282150cd5005600a8211041a085432a40158e7e085c107865c80231fc4585400b874a007c00180290e1e06dc3ba87710dc200dc3be801100d2002c51b86350c7218f440e85dd0cee06ec4ed84ef009204ac025801480930e9400f800300521c3c06e80d1036e00dc008877d00d2002c51b863d0cee125c31d85cd05b21dd43b886e10a42142434f81f30b5100560b5806c801700a41d28003003e00dc3be870f002201a40db87710dc2005403c802b0ac60124233846b00fa18d431c881d0bba290c005407d8ac606dc3ba87710dc20ec448382e300161b3436586770b9a05ac416878512a901e600a8029074a000c3ab8011003e1c3c01b877d00d201f4394856b0272036c232808d09f60a2c0ad80d3146d005601483a500061d5c008801f0e1e00dc3be806900f201f40db87750ee21b8406680d101ba021401585630126119c23584330412296431b86710d8e0052049c1b702d2024c31a86370c7a20743ec867702a1024e2b181b7106e121c244816901a2241c2df85e5157e053c18481d306ba26ac317408580520e94001801f0e1e00dc3be807d0e5215ac09c808508ca023427d81070515021601b83a5000600a43be8011003e1c3c03481b7121228dc387407d81b211bc024407980520e9400180370efa007c3878011136a01a6387806906f61dac3a083770eda0c541b7834b04721dec285834d0cb22c6c2b5837f06fa1c3c0db87750ee21b8c370836906ce065404880930b5601e414482d9050a148c26686a30d3e26aa03cc757028203ea034c1fb06de0ddc3b6837b0ed61d5c0a0872901b2264a024c0ad07b100a61d2801f00d200a4015807900fa012400881e9132a090c0db809e80fb1c2c05484130e1101e603c8069136901de03b873c80f300a40158069002207a41d2801f00f21c4418187170da2158c196833506260c4450886970e1200644568a2080f326fc008402980520042034c01106ee00a40154037806e0e9400f800300f201a43874037874a000c03c83770eda0dec3b5831506de0d2c008801f0e1e00dc3a082390ef6086c0db849b08da156c2e188270d6a1634344403786f60dfc1be8775036e11b42e186c10d761f6c2db8663036627c45a5824f006e04a203dc09b087501e604e801103d20e9400f807b0e2229cc066846d14ca170a014c1e9107500461d2801100fa007c391800300f202143aa802906260c3c188802b002e0124578873c80530e94008807d010a1d5400f800300f21c8c0db87c70f7602ac015856300920ddc39e80b70ed228dc31a86390c7a1fac314881d0bba19dc3e6822d037602e423580bd060620041ab8359020209d401440bd8b22141c2c981b70f8e1eec382878f0a0a1f3c28889370b4a012c2ea89f881730ddc06d40ab874a004403e80850eaa007c00180790e462a2c39e88e508de01f41d28011000601e400f8723036e0dbc1bd878f069a0d2c07f80ab0e7a03644ce88f2816f0cb419789cb005e083c00b4085874a004403e801f0e46000c03c89b506de0ddc1bd879f0f1e0c3c1a580ab0e7a11bc04240ab861e286c196408586ee1e7c187836f06f61e3c1a680ff036e013c09484910bb500de01b8b3680fb11b42ad83a50006004403c801f00fa0dbc1bb837b00560c3c04e8711069602142bb87090d7e06c44d5409d813a06dc43f409d88da14b4338407d88da156c1d28003002201e400f806900fa15dc38f86b50d762074331807b1272164438884850a0e0c3428283e1161202e44a3843a80fb000c0088079003e1c2c02f807c810b22344ca81df142101f600f80110e46000c03c80b70e1201f403d871080fb0c34196888d1422083c055870c80f31df4236801f00fa0dbc1bd83770ed600ac18a80790696086c11c8adb0ef501e6387837700560dec3b5831506de0d3407f87410efa11b40db85c30d8216dc03c407d8efa156c00f87f50e1d01e6027812880ef03d400b40698ab61fd202cc02b061a15ac4c7807706cd01262378377009100e601c873f0e861c94212817b111900e60b28aee802300440db80cf00d200e41b7837b06ee00ac4c7814700ea036402c4077911a02f403b4075861e15ac1b3898f169e02f403b8a7703c20cb201cc8e50071012603a8a20807306dc01c802b0ac6)))) (q (q (ReplayFast.packedGroup 6 0x3fc0a280470ef61c0c069836f077605f408a80a7004a016a09ec04702a61dea092c0e3113a0f7a05bc46d10b9014e17e87db0c36274405b832306ea014a08ac177077606543a740f98e06044c06d885910aa05bc08a813b00aa19b200dc047019a1dec04787c3024a04f439080f902c6061c3e781050f3a16042c282fd1432158c0c684e30c22186430b840309fa18a440e85e10b6a183c3b3815b02be284c10281930036184c0da8a01093a052a0c9c29505260b6c13a8a00830f04f43908165808e196c3bd414d878a0efc1778390827b01d4092c125008e1dec04781810f9e03342ad846d02ca19c4247848507c2226c3e5842708961102034c0e901de01a209bc4f3154d0496023877b0e42042600587ab0b320faa064c56b0b321602063c0e310e623ba05dc38d0b5902be035807100e60e443368185151d014e3758052808f011c0c340ad8712049203cc563106101d647387ca808f01e45ae80470ece13bc05787cf00f204dc09080750176031c39d80ad065a07a446888ec815b212c2a08555015a1132063c9cb032d02be03c813702121cec4e5819716b901e6023876709de16643e7855b026e042439d89cb032e245c3a94047818e011c3e78109026d011e09b80c702c61094090807501761f0c38081ad0f9623b432f86690cca16dc3ef80ad0a8215ac0c6832d045604f43ce840303d21d4c057814d008e01e2056c5990b0215fc5a9847d015a115c22c854901920c4c544418d8ad2159c2fd41898352059a09bc721108a06243b381a3109617cc336407583321c0c0c681370e4201d41dc8719031f047c39d4075826e1c840cc8703077a01d42b2873b031e1d9c2cc84ef0d6e1f3a0c7c1370e42066438180750aca1cec1de818d0176084427080d70b320cb43e785470ab6064a03ac1a7066a04dc0c682490332063c0b18074834f04dc0c68199042a083433689cb031d04de0c681990e0605bc1748137042a0834422866c826f0cd407980eb026e08c4336418d83461d9c0d387210313211421281890319069e0d18767034e031e063873a834f267c3a941a393ea1d4a0ccc3bf07760b242cc87cf09d624520cbcaf1109619b20c9c1ad08de209c3e584850191063e041808b039104be1e283bf072a1d3a05dc187031e0c34196832f005e154c2aa812f0326058c07b80bb069e096c48d41938aa61c0c39d85f50995063e2cc86a10f9d04be186832d065e2114017812f0cda212c48d418d866a03cc3364189842e083c33640c79396109452f80c70cd9061e00587aa830b15bc2b685fa8303166400f414b8ac609d4269410d885e04342224149878a0ef40e38390825b158c1ac88a30292052c13840b1804e2872010c15b00420e0c40084dd1146164405881d11381035e09680bb01ad05fe22588c90a8e23d20bdc563149504a602581b502510366528867f0fb2124447580d101b105e606e843a82e328cc23c872e82d70b84167882c82d305a400f87a910e2112c186826882d303ac07986930622007c2a587a910e21eac11e88c882cb1f643f8892482bf0e1c1ac81870b25056e1c28357056216420abc5850b0215a43a24153811e007a0a8c3f307fe140a0a7c00b0b321d720a3c1fb0e8d046e1c6800b0f5904460c480d2821313ac35b410790ba199c3fd40f1840e2b2a06cc46b08ce01e2064c3e1089102d610284b4813f11ac21d409b88a6156c3e34079822212c2036c309132d004e2b4801280d302643364067801a001434b405f86c205d202cc4eb14d100e652287688007023c0014015889611ec00f400b802a023c005401580be00e400a800b0a96153423d877b0ed6016411c84c90a0a10fc28381b702360b2416c826715f21d5c105868e80bf214c01c800b011e152c2a6847b0ed61dec02c8067116d016600a800b00721f12028c7930ac627ca01cc03900a20054005852b0a9a1d0c57781ab00d900e619b805100be0054005852b0a9601640348163007226540f4810880eb1d4c4258a5e80d306dc034811d0e4a01b64e2846f104901a60db87530e762934237836b0ecd01661d2836f06ee0162028c015136a017c028800b0a9a01a41d2836f00ea072a034c0150a560b7c06c89c5116619a42c5845080bf0e94005808f0a96017c3bd806904421d02034c01505be002c047805f0efa013c27584aa80bf002c2a683a500be21dc03482210e8501a602f800b0a9a1e3c16f806903960eac31b87f10f3101a600a800b0a4e153402f878f01361cac187832f13962d2406689a880bf002c29383a500a2017c11086510ea9017e186800b0a4e024c1db4051802a027c00a82df061a0dbc1a6834b01fe086c44680cd04a9005600585290a56023c2a5854d00be01a400a876b0ef611ec089844b0aae15cc1ed84bd060e2aec464846509c620fa00ac06900be002c2a6801510ee21bc22588b70e86051c16f81cb13ea262c3ac872b048610944e582d2802b002c02f80690a9601440158377002a0b7c036406980be002c1d28069016a11ea034c00b0a9a14a429380690f1e13ac03c406980be002c1d280f100be002c2a582df00d20b7c186836f0b12237451387cc80bf002c2a6808f0e221f24387810700161534388808f0e1e017c064401580da0b6400a406d874a055c1868411131601b20a3c53d00a221bc373815280a323c402841078e16) (q (ReplayFast.packedGroup 6 0x26c00584250d25026e005875c8023026c3e380110a4e026c3e3841b09d1026e0bd809b0eea106420d800b0f4a16641968995107615043c387970afe15342b1816e82f707a400587a50836105c0f383e309c6237c32584650921017e2a6805e82bf158c0af4141830605020bbc09b093d02b62a680ac816b13bc05a41758a9a05ea03cc54d00f1026e0bb874d013627ec38d409b813605d43e3417782ee026404d87c7000721f4001409b8ae2023c008c46d0ab6026c00886c682ef023c20d8417093612e20bac16511ce1efa0b7c4e3150505962cc80028263049411b813110a9001e00380ef00e2244a0adc55d02b502160e3808481b70c3442a80db024a00cc1a4813a82bb13cc1028a6882b711d459f415380da04b20a6c0570285052e1da8ad1023905260878020827b08d4345412f827a04dc0df8058800b00140974145800a17d200fc005003d04f6002814c827300142d74137800a052201bc005006d04560028114824b00140b74107800a041a091c00502450476002874e81c3001438e40cb800a1c6205cc0050ded024600286b8811300142b24087800a02e2033c0050ab10166002851480a700141ea4047800a0fea021c00507f9010600283d2807f00140ae403d800a0fc2019c0050981009e00284ae804b00141c84021800a0242007c0cb0226009a006c4eb1529001601e8021001e0034002800b0d2600cc0238025066e022404385510a1609f427184eb09de005c32a889f074624ca01ec00f000a00340438043007e11a433c4033801e00140068087008600fc092800f001a001434b80530042010401e826b05d61954023850b059200942a780590de61be4019887d002e156c279889100ce2af4541869b0d4610041c58389090e1fc433b84cd08e629bc4164067801e001400680470a1600942a78043007e19e4541842d1231011e01080890086010404c80e100ce136c28b4021800a003c006865d008e00840438043001e001401f800d023a1a5c092c679089611a208ec00f000a00342cc8a6d002d011e0078005001a011c34b80a58aaa112c33c4047800a003c006865d000a0034007899f0cd627ec347804f0df200cc53683e9002e192c06c81e903f60cb432a8541008d006e052801a822b101400d41098f62006a083c3dd003503fe45b801a81fb047400d40f98586006a070ca1f0035034e54f801a817308fc00d40af919e006a04ec23900350266264801a80ff12dc2454075896e091a034c4c70035019e261801a80b3016403380690e0e13f436f800b0dde166427189f50db62a7c4b3801a80d3002c37784e3008200f42b88a6d112e140436d8531108629d406f86e280cf1b4c03483f3010e010c01f843100fd01660078005001a008437f80590db6003c1fa8089010e010c020803d007e145c2348a1f0896006c033850b00ea16642a8870704d60b2417585230dbe1a6c279882e80eb003c002800d023e09f433584eb162e1c1a02cc00f000a003401083f507e6022428b80750e06021c21880590dfd01fe22386fe80eb00941118adf0d1619fc34886270112021c03f800509ba22a4060870715c62a840f486e30f2a0cb2034c44b0dfd01660218041007e24b2023c1390b022c9c23b8400804b1b9c01286d30082010c0bf86fe804b1b9c01f8041008e1b8c012835106de0d3c2a38563011e010c50c8611103a164c24284490dfd014e007800d000a0082023c6e7000a02f457d40258dce0224043807f0082003c002803f001a22a418a8353071a00860058692803f05241df82f1072100762ae88608037006c23280470ef6023c381801d0e4201643a98021004a1e3405787cf026e1d9c069801e804b007439080470ef6023c00f801d0e42011c3bd82fb004a006c23287cf0c2a0164023877b0ea6200c19183250ece07a40668021003a1c8400d870308fe252c03a817501c2116c28a895b0551008602c875300361194023877b011e1edc380879d05fa02bc3e7885d0aba041c35a86c10fd618a440e861b10060c8c010878d003a1c84023877b015e1f3c3ce80590ea6006c232885d0d82041c06687c30f6e1c0402987ab12961f2c225894e80bf158c0104059808e01643e7801d01321c8202cc01b08ca01643ce84eb0aba15e202cc059003611943b384f30af61aec3408047016a1dea02cc01d0e42011c3bd808f003e011c3bd8571003a1c84034805f03d2016202fc2eb00361c0c154805f0546103c240827b030a116c0b788bd0e96122c05c839080d3007439085710036103404e805f105613fa02fc2eb03861a0c034807500bd027600d840d0e060a64109820b09fe0574336809d105502be00e8721008e02663bd8025811e009200ec01d008e04243bd401d831e05943e7801b08ca011c3bd847708f206342fd80df0afe13ec3b3820501fa0caa00dc01b0e4200740b287ce80eb026438180ae803b011c3bd801b0e42037c00587ab01921e7450c86190b6a284c30b87df0c9e011c3bd80df0f861edc38088eb15ae0fa400e81f5147d006e023877b011e006c3e78025830201d200dc01b0ea600943c6813d08da1c0c1f081370ece034c3ce80b70d7e19dc247848509aa1f2a069cb1f10f20e3418a84f7057a042c0e188c0803700943c6801b027a03e43e54025808e1dec236813d0036049439d88290f96187c0e1844b027e) (ReplayFast.packedGroup 6 0x15a065c20b00ad02de10b80568153084402b40a18ad22ce2045c6870cd2038c475401f80161ea42cc801f026d01ee0c58110801f1e04007874680cf166401fc0490b0200fc05080a9164e067c385403f809201bc01f80670e221c4c1c182a7009215fc27180cb034e034c38581510116060403d408b80ce012459c857f053a02da037c58116a611f201fc83b010a0304064821709fa0a6401f847c8093012402b80670e2215ac389838309de038403789f50e1501be0d380d28093268c27e80490e160bac46f89a309fa15ac2b3857d0142103c4b787f90106022c15f81c9078101262a0804903d207fc196870e8093268c27e856b0e26019c153887d0492012446f84650922192c363817c80cf037438580e101a21ed406d80e70a8215ac4d1844d13ea019c02b84e300de0b9c177809081cf038406880dd01b61c2c05d806781c212d44fa868500ae19dc09c80670e1206844cc40e18b32034206ec00b0e2a16643b980d30a1609f427184ef0176015c4d182eb00dd036e0f48965132a1c3a06cc033077903460058714819711942c040bf884a015a05cc0a10e1102ce0fd82d500c902c60b4871480bf019c02b403d807a017c387403d80161dbc08f8729016200f43a08ab50efa20e406980cb06de069c271857f162e28c201ecab5007902b60b58522807b002c41c804f0162158c08f872900161dbc3b886e113ea0fa402b86490ca6192c09c87eb0c5220742db80d914a21dac0ba803d034a07bc03c8303015a14240808277090e0e7427840b1823e1ca4005876f005602c43a08ab50efa20e4064856b08f211dc1458b2713ea015a058c00b0ede047c3948123156a20e201ec04f0a9a04a409381a501ba03440c78339007a0cfa02fc17f156a017a040c081037e0674058405f801620e2029c4e3113d00f6182818c80430efc1e2895f03360ae4010402380522bc44e5884b00a60f440218023002e00f404c80f8807b157427588e080472bc442589cb007a010c2cc80230b0216142a08732804702e4575859901a6032c2b1836f00461b2c2e58adf044e1734363867f0fb2153c24d89cb10962bc41e38633064209242328a570cf2239c054817911222c1c277820880530d5402f8029156a1cf2014c59901a600a42bf85410a1608ac196805703d213bc0f3402989c6166406980290b021504285832d03d2079a014c40d08fa05442cc824900520bac52680b3126502ee271857e80bf017c39e85630b32034c2858729011e1ce4473884f0e12015c06f827d05d624cc27183c506de237c051859108ca07a407386c680bf1ca427587d50d7a1734360861b0d6a207431487eb05fa1cc436a815d11620c9402f851d0e56142c07e40ab890e27aa04dc4670869025e07f8754810f0b6c29240038132000a032c4ef0475007e0d8801e80af015c04d857100ca021c04b875701561c9c05d873f01a623b433287df160e23dc0f484e3121502ee04380ab133e1c9a05bc3bd01670f144af81aa8157025c3ab8087139602ac39f80b701ea195418880b3065902de04380970eae02ac39f8335016707a405940ab82c6212c5788a78812f02dc2b8806501561d640438145012e1c9a055c57100ca02ac39380b701a6048c065875b06de069c271857f162e159c2b489c6816f1cfc4fd80868157021c47686690c3602aa043c153156a0192042c0c9018210340d14065829e1da202bcab50ed1009e03280610606004200dc6190c2e16d43ef8ad6801f002c007844b000a045a007c00500161ea2002c0050226215401381250896050a002c00f021e0474085800503d2006c49a849b0ef212c434286810b6a1aec4778739017602e401580b70f99003e0078027800a096402b803306a1003e42a8125027621e4015885911ae1ce42b1846f000a00bc0f4801b0cf2036c05f81970ef100160078005036204c2007c087004e086c1198237010a003c09280e10036235c2cc87390f9a11c456d40e1822605340d64085824a02140a4813e804f052c13280570066003c0134087810e00cc1da805701c1021e043810f026a0474070c55104d9021e1a6800f801e021c132813106860eea043c11d037e003c087813b019a006c04380ef0a960c34070825f05d60c54078876d0eae1ca40ad887d0ef903c6070821b05d6006c285831505f2261424d86910d16186c33f8b130dba1d7c3ad856314ae1714194842901e2046447b408781c2086c175831706320c3400d868f0caa023c285813d1309003e007825d01c1003e0988319062e015433c844b001d006e08a801b022a041c02b82630212021a083c099020d00a64228725109619ac01485fe83630ba4092409d813a2c7a0d6c033129a024206dc0eb0216036a0d5c1910391069e44888211341068e28183ff08f9028e15482a301460662037c3f5077a0e4c03780328333064415f8020832f0bf404780e30652184430c87ef103a16d421b85350a1612ec0ba8023043623a43c5418383061c220a9c70d11ce1d92008c01102a50466008811882d700440b5412d802204b206cc01101b1065600887d68327004456a418f802208720c6c0111455061e008882c830b0044320418391ce1ce20c0c65f0cca20742e4817c812f038c04b417f91ce1de20bec05d045a0f8c1f4804d007505ee04587b88167004436e804f01b202ca0b7c0ed01ea))) (q (ReplayFast.packedGroup 6 0x212c08f8018807f02c400087470246051c0324023866a02c400081e9007e1d1c09180648033008c00c8692807f0cbc18989488073058c0e44029837a00a201bc06b005100d60b98028805f01c4014402d82da00a2013c0ef0051008e07a802880430714014401f838600a200ec0e9005100660768028802b01cc014401388f200a2008c4290135003e136826500720262006c4770051001e003800f0056158c0088311065a07a4006807d0ea900362cc801106220cbc066832d03be078c0f4800f0056158c00084ef0db21d2400689cf0cfa1a14340881d0c9e16d434e809f0872284c0f3852b0a1e1424057822d05b6061a008c0050e16004c3aa801103d216640078001026a03e4017802d065e15042c0811f139e11940148685007e19dc0d084968023004c3aa8599065a265419a82f90a820c4c3a180cd0b021974232801901ea00a4007802b00020e0c002870b09de1b643a480150022298c3164015800206a4030816714ce17ba009c00f0056001438580010db21d2400e86b50d8218a42f88013065a265419a82f906261d0c066865d0706006407a806d005211d409680270311004e007802b0ac60232007c001169e20ec01780f910762d3c1878005134a07840078ab50eaa04142b581ae801f166455a8754800f002c3a340058016001400381650b3205a401e4007801e001c01e80d30002239c4fa8750800f003c009801503fe27d4097802b000e00a407180179276022a003c013001e00544fa812f005600d447380d3011e070c08b83bf0042001c0c0805b027603342fc86fd009a1e2a00ac8e701a61d42009c321002a1552007c00b000a003c2b1802b002600f40b28053002e07fc473801f0ea1005e28581e68027048400080b10a7a0212007c00b0242003c01e8001016213bc2cc8845001a07a401185c7066a150418880f3008e01ba007c50b0016003c36386cb0cfe172c589816511ce1ea401a878b012a1d4409380fd00260f12007c165001e239c37e400f8a16152c2c8836f0b1e1224055800b02ca259c27284ed00a613bc01582fd0706003c0ff8b070cfa1a041b8869d0159003e00788e7024e1d42002cab500ae002c3d687bb0e0a018c01e808f006e01a424d850b04a2155c15687cd04fa043427184e509da0014022805507d2005c324864b039e20743ec867f01560e645928194800b03f4002807901a201d4132407981fa001400b80cb022a01d603f80dc80d31f3422580fe806f1d543dd870500c600f40bb868b006e1e3c07d804c806f018c01e87050f761d540bb864b07c60f6c00587ad0f9a112c0898036809b05dc32583e9009a0f8c36386710c3e01a4287803b011e01ec0a0849480d305dc32583e90d8e1a6c30f81ff011e079c29180ab09ca13b4126816b0716033a031cab50002015e27787cd089627d44b38096809f030c1b6836503360312020c0fd078900fe0b08913027e0eea01cc2c100e900d602f81250726043c1de402980521c9401a803d13ea000201ac03500521c944fd8182806b2ad439e8599006900de2228447085a02042184029806a00a43968ab50e7a16642b580d30176259a01ac00b0e5d008e0f48205065a00f2009c8f7160e138c0f4820501450026473878a800301a400480bf000203cc07580a4800300e40008009007e02f2006c8af071e19f4164881d0c8e0ef2000c009024202fc0348001065a1504006846508da16040a1400d8072000441d802b065a15040048121017e01a4066800d0afe160457f811f009e008c081400d801a050a000c121017e01a406681e9016e02a4000843b0922199433886c70fbe12c425a84990a520f3424e801309d6050a009c03700562bfc247805d09da00d402580628003048400480390aaa113405f806908ca11b40a180c9002616040008057139606f4050853f01ae0f4421884488073002c058806902de0422004c041001600e4004807913c20422004c009007300e4070407980161e0201cc1210072166403c4039808201a40758ab50f1e00e44ca404181120104015883b017e02dc00580b10b3202f44228144808302240208079801602c2020c0f7011201a42cc80bf1422024c422801707a20104335885f0d6a19e440e844b12e601e2049c0bf0d2e1c8c189855b012503de044806901e6038607080bd956a1c8a044c00b00d203dc04480f50179042608f872e801301a407b80890012166455a813c81ef002c03480ed017b2ad408f872f0b321cf2044c12100d203dc05f816f0b320512034c111066a0cbc05b8313028a04e41978313066a02dc08883d1008e02f40ac865d0a8215145a7802b0b3201bc2bf8109078a0ef404482c1058a203c0344145956a005a09cc00b02220cd405b813882871c8c09ec11f00ed04762b3813c8027047446f858101ee039c0838012827320d434940858512021202bc13900ad028e0518056827f0a240bd412f825e015a003c00700ad04f65938056826b0a243f4413182ae015a094cb6d00ad049e499805682470a24516411d8a86015a08cc74b00ad016602c8056822f0f0c02b41159116015a088c86d00ad01ae0358056821f0b9c02b410b853e015a084c29d00ad041e27d805682030a24281407180e2015a07ec2eb00ad03e6144821881e30a24179407380e6015a073c4fd00ad0376151805681b70aa402b40d18426) (q (ReplayFast.packedGroup 5 0x401e89fb000e002c00c8009005216640024009956a000c0038001007a27ec004400d956a003c0014009956a000c0038001007a07fc047800b00320014008835500120f340288b2c801300340058019000a16640048710801b001c000803d00160064002801106aa166408e8ab50006203c006804911ce1bf4026400d8b02003401340118b3204740158133025e02e2002cab5000a1c8a007c00713f6000401e4003800a002c00c800700061d543858599023e04740218569003e004c0eb4003800a002c00c800701fa000401e800f0132000c38287bb0e4600fc06f801107d20114016826c8023037c329801b0c95003e0058005001e1c8c08f8007000200f439180df0f761c14285801901fa09f43e684ed09ca00543c78023002200ac08d8b1b062a046401080908023023c17e801d045a01740084023809606d401140158a1609f427180df000e0cdc17d802d005d003e0058019000e1664093804103220dbc2858001007a003c0718039010600541d1805304f90056237803d0ee600ac4d085130d8d003e003859900820684093836f0936000401e80fd00520094010802b0332268436786c70b6e19fc0948035002a237c09885810216003c4d18045125100b60f489fc804704ac48183e8803b037c36786c70037186c3ec867f03262b5a008c0ab030d001e008855b14fa001a008c00700160064008803d000a02cc033872280231ef4003cab50022001c005801902aa034c07f85990f9a112c391811f109600da008c01102ba00f2008c03d002200f400d80b510ae23ba00dc00b0032166400d803d09de213c0698743016a1a0434e8525059200ca00dc03d05f600c401e884f0022000c00d86d900750046427820509de1eec05a801103cd006e0058019066e00f42cc856b0182008c001802d09b2007400d870a807700f4427803b0f76000c3a4403b807a00ac1c1856305f6081404780b50cfa27f4314881d01aa03940af827280231a14340850f0a12193c2da86770d3a0f8c0088087079200ec32184890fca061201bc07715da011c197401b81be006a012c3c5077a00840124033877a0f140108032803b239c027801c805f036c06e8037005e01fc37d401f81ce007a021c57f02061602016c89f16a60402013cb53063d007e08381d6803b007c09b83bf057203c4053813b004e00740168b47008500a602f80290042016406c40478626272201fc2fd05f61e7c04e878e80630814063401380261612011c0c90033008c0188747003227ec3b7401b89de081400d88828063008c00c876f00620594069850b04fa047c271857f02e21612011c0050e2900660588023007e) (ReplayFast.packedGroup 1 0x340038001007a00240718ab5000607fc0028017005500160058019000a16640038001007a0024071846f156a000c0ff80531525002655a8003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267038 : (runProg 6 (evenMask 217) (s2267038,get4 s2267038 0) p2267038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h36 h42 h43 h48 h50 h56 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u106 := (R u42 Z2117 42)
  have u44 := (R u48 (R u42 (R u36 Z2234 36) 42) 48)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267038 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u50 Z880 50),(R u101 (R Z1904 u69 69) 101),Z3510⟩,⟨(R u71 Z320 71),Z1060,(R Z2379 u112 112),Z3778⟩,⟨Z496,(R u57 Z1245 57),(R (R Z2801 u114 114) u120 120),Z3929⟩,⟨(R u7 Z710 7),Z1564,(R (R Z3207 u94 94) u122 122),Z4035⟩⟩,⟨⟨(R u1 Z43 1),Z924,(R u101 (R u71 Z1999 71) 101),Z3575⟩,⟨(R u71 Z361 71),(R Z1123 u94 94),(R u57 Z2499 57),Z3830⟩,⟨Z546,Z1288,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3955⟩,⟨Z758,(R Z1604 u127 127),Z3322,Z4065⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z964,(R Z2217 u123 123),Z3620⟩,⟨(R u65 Z422 65),(R u71 Z1172 71),(R Z2642 u123 123),Z3879⟩,⟨(R Z596 u92 92),(R Z1366 u28 28),(R u121 Z2941 121),Z3981⟩,⟨Z795,(R Z1656 u94 94),Z3385,(R Z4117 u43 43)⟩⟩,⟨⟨Z261,Z1006,(R u101 Z2320 101),Z3708⟩,⟨Z457,(R u56 Z1201 56),Z2748,Z3903⟩,⟨(R Z651 u69 69),Z1487,(R u63 (R u57 Z3117 57) 63),Z4004⟩,⟨(R u65 Z843 65),(R Z1814 u100 100),Z3437,(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z885,(R u101 Z1936 101),Z3521⟩,⟨(R u71 Z328 71),Z1076,(R u63 (R u48 Z2392 48) 63),Z3784⟩,⟨Z520,(R u57 Z1253 57),(R u63 (R u56 Z2808 56) 63),Z3939⟩,⟨(R u7 Z723 7),(R u63 Z1571 63),(R u63 Z3229 63),Z4040⟩⟩,⟨⟨(R u65 Z64 65),Z935,(R u57 (R u42 Z2070 42) 57),Z3589⟩,⟨(R u71 Z368 71),(R Z1128 u94 94),(R Z2537 u114 114),Z3835⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1313 u30 30) u58 58),(R u57 Z2920 57),Z3962⟩,⟨Z769,(R (R Z1627 u28 28) u30 30),Z3327,(R Z4071 u43 43)⟩⟩,⟨⟨Z158,Z970,(R Z2222 u123 123),Z3652⟩,⟨(R u65 Z431 65),Z1182,(R u124 Z2682 124),Z3883⟩,⟨Z602,(R Z1388 u92 92),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3985⟩,⟨(R Z806 u112 112),(R u37 (R u1 Z1672 1) 37),Z3393,Z4129⟩⟩,⟨⟨(R Z269 u5 5),(R Z1020 u92 92),(R u42 Z2335 42),Z3715⟩,⟨Z467,Z1213,(R u50 Z2758 50),Z3907⟩,⟨Z679,(R Z1496 u94 94),(R u121 Z3137 121),Z4015⟩,⟨Z864,(R (R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44) u52 52),Z3446,Z864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z901,(R u101 Z1941 101),Z3563⟩,⟨(R u71 (R Z333 u69 69) 71),Z1099,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3792⟩,⟨Z526,(R u121 Z1270 121),(R u63 Z2817 63),Z3943⟩,⟨(R u71 Z739 71),Z1582,(R (R u63 Z3233 63) u64 64),Z4050⟩⟩,⟨⟨Z87,Z944,(R Z2112 u106 106),Z3596⟩,⟨(R u1 Z389 1),(R u7 Z1145 7),(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),Z3866⟩,⟨Z577,(R (R Z1338 u92 92) u122 122),(R u57 Z2924 57),Z3966⟩,⟨(R u48 Z774 48),(R (R Z1631 u28 28) u64 64),Z3333,Z4084⟩⟩,⟨⟨Z178,(R (R Z992 u28 28) u52 52),(R u37 Z2278 37),Z3658⟩,⟨(R u42 Z444 42),(R u56 Z1191 56),(R u37 Z2716 37),Z3895⟩,⟨(R Z623 u5 5),(R (R Z1392 u92 92) u123 123),(R u124 Z3095 124),(R Z3991 u43 43)⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),Z3424,(R u1 Z814 1)⟩⟩,⟨⟨Z290,Z1025,(R u48 Z2345 48),Z3759⟩,⟨Z478,Z1225,(R u56 Z2767 56),Z3912⟩,⟨Z689,Z1554,Z3158,Z4020⟩,⟨Z869,(R u101 Z1890 101),Z3458,Z869⟩⟩⟩,⟨⟨⟨Z35,(R Z913 u114 114),(R u37 (R u7 Z1973 7) 37),Z3569⟩,⟨(R u7 Z339 7),Z1109,Z2488,Z3826⟩,⟨Z538,(R u121 Z1277 121),(R (R Z2857 u120 120) u127 127),Z3947⟩,⟨(R u71 Z746 71),Z1591,(R u124 Z3303 124),Z4055⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z952,(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3616⟩,⟨Z410,(R u71 Z1163 71),(R Z2615 u52 52),Z3875⟩,⟨Z585,(R Z1362 u28 28),(R u57 Z2928 57),(R Z3972 u43 43)⟩,⟨(R u48 Z778 48),Z1652,Z3341,Z4094⟩⟩,⟨⟨(R Z189 u100 100),Z999,(R u101 Z2307 101),Z3666⟩,⟨(R u42 Z453 42),(R u56 Z1197 56),(R u101 Z2736 101),Z3899⟩,⟨Z631,(R Z1470 u30 30),Z3105,Z4000⟩,⟨(R u1 Z825 1),(R (R (R Z1762 u100 100) u106 106) u114 114),Z3432,(R u1 Z825 1)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1049 u5 5),Z2375,Z3763⟩,⟨(R Z489 u106 106),Z1235,(R u50 Z2771 50),Z3919⟩,⟨(R Z702 u94 94),Z1559,(R (R Z3183 u30 30) u58 58),(R Z4026 u43 43)⟩,⟨Z876,(R u101 Z1896 101),Z3503,Z876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z881,Z1905,Z3512⟩,⟨(R u71 Z321 71),Z1067,(R (R Z2381 u106 106) u112 112),Z3780⟩,⟨Z499,(R u57 Z1248 57),(R (R Z2802 u114 114) u120 120),Z3930⟩,⟨(R u7 Z713 7),(R u63 Z1566 63),(R (R Z3209 u94 94) u122 122),Z4036⟩⟩,⟨⟨(R Z61 u34 34),Z926,(R u101 (R u71 Z2000 71) 101),Z3577⟩,⟨(R u71 Z362 71),(R Z1124 u94 94),(R u121 Z2525 121),Z3831⟩,⟨Z551,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3958⟩,⟨Z761,(R Z1605 u127 127),Z3323,Z4066⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z966,(R Z2219 u123 123),Z3644⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),(R Z2644 u123 123),Z3880⟩,⟨(R Z597 u92 92),Z1378,(R u121 Z2942 121),Z3982⟩,⟨Z796,(R Z1657 u92 92),Z3386,Z4122⟩⟩,⟨⟨Z263,Z1012,Z2325,Z3710⟩,⟨(R u42 Z459 42),(R u56 Z1202 56),Z2753,Z3904⟩,⟨Z652,Z1489,(R u63 (R u57 Z3118 57) 63),Z4007⟩,⟨(R u65 Z847 65),(R (R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44) u52 52),Z3439,(R u65 Z847 65)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z891,(R u101 Z1937 101),Z3524⟩,⟨(R u71 Z330 71),Z1095,(R (R Z2432 u112 112) u127 127),Z3786⟩,⟨Z522,(R u57 Z1254 57),(R u63 (R u56 Z2811 56) 63),Z3940⟩,⟨(R u7 Z725 7),(R u63 Z1572 63),(R u63 Z3230 63),(R Z4042 u43 43)⟩⟩,⟨⟨(R u65 Z66 65),Z938,(R u57 (R u42 Z2074 42) 57),Z3591⟩,⟨(R u71 Z370 71),Z1129,(R u50 Z2548 50),Z3839⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2921 57),Z3963⟩,⟨Z770,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3328,Z4074⟩⟩,⟨⟨(R u36 Z159 36),Z971,(R u124 Z2259 124),Z3653⟩,⟨Z436,Z1184,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3884⟩,⟨Z605,(R (R Z1389 u92 92) u123 123),(R u63 (R u57 Z3010 57) 63),Z3986⟩,⟨(R Z808 u112 112),(R u37 (R u1 Z1677 1) 37),Z3395,(R Z4142 u43 43)⟩⟩,⟨⟨Z287,(R Z1021 u92 92),(R u48 (R u42 Z2340 42) 48),Z3733⟩,⟨Z469,Z1219,(R u56 (R u50 Z2764 50) 56),Z3908⟩,⟨Z682,(R Z1497 u94 94),(R u121 Z3138 121),Z4017⟩,⟨Z865,(R u37 Z1876 37),Z3449,Z865⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z902,Z1957,Z3564⟩,⟨Z334,(R Z1101 u30 30),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3803⟩,⟨Z529,(R u121 Z1271 121),(R u63 Z2824 63),Z3944⟩,⟨(R u71 Z740 71),Z1584,(R (R u63 Z3234 63) u64 64),Z4051⟩⟩,⟨⟨Z88,Z945,(R u42 Z2124 42),Z3613⟩,⟨(R u1 Z392 1),(R u7 Z1148 7),(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3868⟩,⟨Z579,(R (R Z1339 u94 94) u122 122),(R u57 Z2925 57),Z3967⟩,⟨Z775,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3335,(R Z4087 u43 43)⟩⟩,⟨⟨Z179,(R (R Z994 u28 28) u52 52),(R u37 Z2291 37),Z3660⟩,⟨Z446,Z1193,Z2722,Z3896⟩,⟨(R Z625 u5 5),(R Z1393 u123 123),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3994⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),Z3425,(R u1 Z817 1)⟩⟩,⟨⟨Z293,Z1028,(R u42 Z2346 42),Z3760⟩,⟨Z480,(R Z1231 u120 120),(R u56 Z2768 56),Z3913⟩,⟨Z693,Z1555,(R (R Z3179 u58 58) u64 64),Z4021⟩,⟨(R u50 Z871 50),(R u101 Z1891 101),Z3495,(R u50 Z871 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z917,(R u37 (R u7 Z1974 7) 37),Z3570⟩,⟨(R u7 Z340 7),Z1112,(R u57 (R u50 Z2490 50) 57),Z3827⟩,⟨Z540,(R u121 Z1279 121),(R u56 Z2863 56),Z3949⟩,⟨(R u71 Z748 71),(R Z1601 u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127),(R Z4057 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z956,(R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58),Z3617⟩,⟨(R u65 Z415 65),(R u71 Z1165 71),(R Z2616 u52 52),Z3876⟩,⟨(R Z593 u92 92),(R Z1363 u28 28),(R (R u57 Z2929 57) u58 58),Z3975⟩,⟨Z785,(R (R Z1653 u92 92) u94 94),Z3372,Z4099⟩⟩,⟨⟨(R Z190 u100 100),Z1000,(R u101 Z2311 101),Z3670⟩,⟨Z454,(R u56 Z1198 56),(R u101 Z2738 101),Z3900⟩,⟨Z635,(R Z1471 u30 30),(R u63 (R u57 Z3106 57) 63),Z4001⟩,⟨(R u1 Z827 1),Z1765,Z3433,(R u1 Z827 1)⟩⟩,⟨⟨(R u7 Z314 7),Z1051,(R (R Z2376 u106 106) u112 112),Z3764⟩,⟨(R Z490 u106 106),(R u57 Z1239 57),Z2788,Z3920⟩,⟨(R Z703 u94 94),(R u63 Z1560 63),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4029⟩,⟨(R u50 Z877 50),(R u101 Z1898 101),Z3505,(R u50 Z877 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u50 Z882 50),(R (R Z1931 u34 34) u40 40),Z3514⟩,⟨(R u71 Z322 71),(R Z1072 u69 69),Z2382,Z3782⟩,⟨(R Z515 u43 43),(R u57 Z1250 57),(R (R Z2805 u114 114) u120 120),Z3935⟩,⟨(R u7 Z714 7),(R u63 Z1568 63),(R (R Z3210 u94 94) u122 122),Z4037⟩⟩,⟨⟨(R u65 Z62 65),Z928,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3578⟩,⟨(R u71 Z365 71),(R Z1126 u94 94),(R u121 Z2529 121),Z3832⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3960⟩,⟨(R u48 Z765 48),Z1606,Z3324,Z4068⟩⟩,⟨⟨Z141,Z968,(R Z2220 u123 123),Z3645⟩,⟨(R u65 Z427 65),(R u71 Z1175 71),(R Z2645 u123 123),Z3881⟩,⟨(R Z598 u92 92),Z1381,(R u121 Z2943 121),Z3983⟩,⟨Z798,(R (R Z1658 u92 92) u94 94),Z3388,Z4123⟩⟩,⟨⟨Z264,(R Z1017 u92 92),Z2329,Z3712⟩,⟨(R u42 Z460 42),Z1209,(R u56 (R u50 Z2754 50) 56),Z3905⟩,⟨(R Z675 u30 30),(R Z1494 u94 94),(R u57 Z3124 57),(R Z4009 u43 43)⟩,⟨(R u65 Z849 65),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z3443,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z892,(R u101 Z1939 101),Z3528⟩,⟨(R u71 Z331 71),(R Z1097 u30 30),(R u48 Z2439 48),Z3787⟩,⟨Z523,(R u121 Z1265 121),(R u56 Z2813 56),Z3941⟩,⟨(R u71 Z733 71),Z1580,(R u63 Z3231 63),Z4045⟩⟩,⟨⟨(R u65 Z67 65),Z940,(R u121 Z2102 121),Z3593⟩,⟨Z386,(R u7 Z1132 7),(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3854⟩,⟨Z573,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2922 57),Z3964⟩,⟨(R u48 Z771 48),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3331,Z4077⟩⟩,⟨⟨(R u36 Z160 36),Z976,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3654⟩,⟨Z440,Z1187,Z2700,Z3885⟩,⟨Z609,(R (R Z1390 u92 92) u123 123),(R u63 (R u57 Z3012 57) 63),Z3988⟩,⟨(R Z809 u112 112),(R u37 (R u1 Z1678 1) 37),Z3403,(R Z4145 u43 43)⟩⟩,⟨⟨Z288,(R Z1022 u92 92),(R u48 (R u42 Z2341 42) 48),Z3756⟩,⟨Z472,Z1220,(R u56 (R u50 Z2765 50) 56),Z3909⟩,⟨Z685,(R Z1498 u94 94),(R u121 Z3149 121),Z4018⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),Z3452,Z866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z904,Z1958,Z3566⟩,⟨(R u7 Z335 7),(R Z1102 u30 30),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3806⟩,⟨Z531,(R u121 Z1274 121),(R (R Z2853 u120 120) u127 127),Z3945⟩,⟨(R u71 Z742 71),Z1585,(R (R u63 Z3235 63) u64 64),Z4052⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z947,(R (R (R u42 (R Z2138 u34 34) 42) u44 44) u58 58),Z3614⟩,⟨(R u1 Z395 1),(R u71 Z1158 71),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3873⟩,⟨Z581,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2926 57),Z3969⟩,⟨(R u48 Z776 48),Z1641,Z3337,(R Z4088 u43 43)⟩⟩,⟨⟨Z181,(R (R Z995 u28 28) u52 52),Z2299,Z3663⟩,⟨(R u42 Z450 42),(R u56 Z1195 56),(R u101 Z2729 101),Z3897⟩,⟨Z626,Z1447,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3997⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1704 65) 101),Z3427,(R u1 Z821 1)⟩⟩,⟨⟨(R u7 Z303 7),Z1032,(R u42 Z2348 42),Z3761⟩,⟨Z483,(R Z1232 u120 120),(R u56 Z2769 56),Z3914⟩,⟨(R Z699 u94 94),Z1556,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4023⟩,⟨(R u50 Z873 50),(R u101 Z1892 101),Z3500,(R u50 Z873 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z919,(R u101 (R u71 Z1988 71) 101),Z3572⟩,⟨(R u7 Z342 7),Z1115,(R u57 (R u50 Z2493 50) 57),Z3828⟩,⟨Z541,(R u121 Z1280 121),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3950⟩,⟨(R u71 Z749 71),(R Z1602 u127 127),Z3319,Z4060⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z958,Z2198,Z3618⟩,⟨(R u65 Z418 65),(R u71 Z1167 71),Z2630,Z3877⟩,⟨Z594,(R Z1364 u28 28),(R u121 Z2939 121),Z3978⟩,⟨Z787,(R (R Z1654 u92 92) u94 94),Z3382,Z4100⟩⟩,⟨⟨Z247,Z1002,(R u101 Z2313 101),Z3674⟩,⟨(R u42 Z455 42),Z1199,(R u101 Z2740 101),Z3901⟩,⟨Z644,Z1473,(R u57 Z3112 57),Z4002⟩,⟨(R u1 Z830 1),(R Z1791 u43 43),Z3434,(R u1 Z830 1)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1054,(R (R Z2377 u106 106) u112 112),Z3775⟩,⟨(R Z492 u106 106),(R u57 Z1242 57),Z2799,(R Z3923 u43 43)⟩,⟨(R Z704 u94 94),(R u63 Z1562 63),Z3187,Z4032⟩,⟨Z878,(R u101 Z1899 101),Z3508,Z878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u50 Z884 50),(R u101 Z1934 101),Z3515⟩,⟨(R u71 Z327 71),(R Z1075 u69 69),(R u63 (R u48 Z2385 48) 63),Z3783⟩,⟨(R Z519 u43 43),(R u57 Z1251 57),Z2806,Z3936⟩,⟨(R u7 Z720 7),(R u63 Z1569 63),(R u63 Z3225 63),Z4039⟩⟩,⟨⟨(R u65 Z63 65),Z932,Z2064,Z3579⟩,⟨(R u71 Z366 71),(R Z1127 u94 94),(R u121 Z2532 121),Z3833⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1312 u28 28) u58 58),(R u57 Z2919 57),Z3961⟩,⟨(R u48 Z768 48),Z1614,Z3325,Z4069⟩⟩,⟨⟨Z155,Z969,(R Z2221 u123 123),Z3651⟩,⟨(R u65 Z430 65),Z1177,(R Z2646 u123 123),Z3882⟩,⟨Z599,Z1384,(R u121 Z2944 121),Z3984⟩,⟨Z801,Z1659,Z3390,Z4128⟩⟩,⟨⟨Z266,(R Z1018 u92 92),(R u48 (R u42 Z2330 42) 48),Z3713⟩,⟨Z461,Z1210,(R u56 Z2757 56),Z3906⟩,⟨(R Z678 u30 30),(R Z1495 u94 94),(R u121 Z3136 121),Z4012⟩,⟨Z859,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z3445,Z859⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z895,(R u101 Z1940 101),Z3531⟩,⟨(R u71 Z332 71),(R Z1098 u30 30),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3789⟩,⟨Z525,(R u121 Z1268 121),(R u63 (R u56 Z2815 56) 63),Z3942⟩,⟨(R u71 Z736 71),Z1581,(R (R u63 Z3232 63) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z69 65),Z943,(R u121 Z2106 121),Z3595⟩,⟨Z387,(R u7 Z1135 7),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3861⟩,⟨Z576,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2923 57),Z3965⟩,⟨Z772,(R (R Z1630 u30 30) u64 64),Z3332,Z4082⟩⟩,⟨⟨(R u36 Z161 36),Z982,Z2276,Z3656⟩,⟨Z443,(R u56 Z1189 56),(R u37 Z2710 37),Z3886⟩,⟨(R Z621 u5 5),(R (R Z1391 u92 92) u123 123),(R u57 Z3014 57),Z3989⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),Z3417,Z4160⟩⟩,⟨⟨Z289,Z1023,(R u48 (R u42 Z2342 42) 48),Z3758⟩,⟨Z477,Z1222,(R u56 (R u50 Z2766 50) 56),Z3910⟩,⟨Z687,Z1553,(R u121 Z3150 121),Z4019⟩,⟨(R u50 Z868 50),(R u101 Z1889 101),Z3454,(R u50 Z868 50)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z907,(R u37 (R u7 Z1971 7) 37),Z3568⟩,⟨(R u7 Z337 7),Z1106,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3823⟩,⟨Z535,(R u121 Z1276 121),(R (R Z2856 u120 120) u127 127),Z3946⟩,⟨(R u71 Z745 71),Z1590,(R (R u63 Z3236 63) u64 64),Z4054⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z948,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3615⟩,⟨(R u1 Z398 1),(R u71 Z1161 71),Z2594,Z3874⟩,⟨Z583,Z1341,(R u57 Z2927 57),Z3970⟩,⟨(R u48 Z777 48),Z1642,Z3339,Z4093⟩⟩,⟨⟨Z184,(R (R Z996 u28 28) u52 52),(R u101 Z2304 101),Z3665⟩,⟨Z451,Z1196,(R u101 Z2732 101),Z3898⟩,⟨Z628,(R Z1469 u30 30),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3999⟩,⟨(R u1 Z823 1),(R (R (R Z1759 u100 100) u106 106) u114 114),Z3430,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1046 u5 5),Z2365,Z3762⟩,⟨(R Z488 u106 106),(R Z1233 u120 120),(R u50 Z2770 50),Z3918⟩,⟨(R Z701 u94 94),(R u63 Z1557 63),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4024⟩,⟨Z875,(R u101 Z1895 101),Z3501,Z875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z922,(R u101 (R u71 Z1997 71) 101),Z3574⟩,⟨(R Z360 u40 40),Z1121,(R u57 (R u50 Z2497 50) 57),Z3829⟩,⟨Z545,Z1282,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3952 u43 43)⟩,⟨(R u71 Z751 71),(R Z1603 u127 127),Z3321,Z4063⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z961,Z2205,Z3619⟩,⟨(R u65 Z421 65),(R u71 Z1169 71),(R Z2641 u123 123),Z3878⟩,⟨(R Z595 u92 92),(R Z1365 u28 28),(R u121 Z2940 121),Z3980⟩,⟨Z790,(R (R Z1655 u92 92) u94 94),Z3384,(R Z4116 u43 43)⟩⟩,⟨⟨Z259,Z1003,(R u101 Z2317 101),Z3707⟩,⟨(R u42 Z456 42),(R u56 Z1200 56),(R u101 Z2742 101),Z3902⟩,⟨(R Z647 u69 69),Z1484,(R u63 (R u57 Z3116 57) 63),Z4003⟩,⟨(R u65 Z840 65),(R Z1813 u100 100),Z3436,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 Z319 71),Z1058,(R (R Z2378 u106 106) u112 112),Z3776⟩,⟨Z493,(R u57 Z1244 57),(R (R Z2800 u114 114) u120 120),(R Z3924 u43 43)⟩,⟨Z705,(R u63 Z1563 63),(R (R Z3206 u94 94) u122 122),Z4034⟩,⟨(R u50 Z879 50),(R u101 Z1901 101),Z3509,(R u50 Z879 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267038 ok2267038)
