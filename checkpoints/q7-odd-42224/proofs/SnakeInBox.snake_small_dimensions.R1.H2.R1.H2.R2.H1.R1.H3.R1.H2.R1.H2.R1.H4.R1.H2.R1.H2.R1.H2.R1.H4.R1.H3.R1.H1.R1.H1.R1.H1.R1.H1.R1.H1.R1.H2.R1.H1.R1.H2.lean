import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 3539301) (lf 141841429446662) (lf 141841429446662)) (lf 102816082649251) (lf 5167947789) (lf 59930565189677)) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (lf 450611) (lf 12617969311018801217558) (lf 16980582645)) (node (node (lf 4228128799) (lf 13087719478) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 1826911) (lf 16980582625)) (node (node (lf 125905424130181) (lf 126457259802696) (lf 125905424130181) (lf 125905424130181)) (lf 1459221259950268482) (lf 1603340847750348836) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488486540) (lf 778319) (lf 139104127590605)) (node (node (lf 14161207443) (lf 1245251) (lf 14161207443) (lf 14161207443)) (lf 1396149973036711958) (lf 123709622509721) (lf 8389615675)) (node (node (lf 14966841503) (lf 12482895930) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 140202699579551) (lf 3326211)) (node (node (lf 88859811084653856798556166) (lf 16912449615) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217821735768159698950) (lf 56631493189671) (lf 3506497))) (node (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 1008921229322191048) (lf 140203773452463)) (node (node (lf 6715326495144419672198) (lf 105564391079976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719529) (lf 6376104027) (lf 68727732019293)) (node (node (lf 1008911880453079184) (lf 117660629778496) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 140200551866543) (lf 12986944728738600517664) (lf 3277079)) (node (node (lf 26940786663461) (lf 139652339056726) (lf 26940786663461) (lf 26940786663461)) (lf 12101460473106039078920) (lf 1071983720075411622) (lf 3195211))) (node (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (lf 4362477613) (lf 990910679573217476) (lf 1007667)) (node (node (lf 1270064576834289691) (lf 105564659515436) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 11585104751532957843482) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 1351717) (lf 15301640259) (lf 1351717) (lf 1351717)) (lf 12953575585) (lf 106993846205060452603936802) (lf 3195179)) (node (lf 8560118009301034123428) (lf 1695949) (lf 1925227) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 100344827939109294114897932) (lf 7315693613)) (node (node (lf 9731940489) (lf 15436144742) (lf 9731940489) (lf 9731940489)) (lf 3691405347) (lf 999917878962176150) (lf 16980549845)) (node (node (lf 6375596055) (lf 14228570166) (lf 6375596055) (lf 6375596055)) (lf 69823350956091) (lf 69825498701911) (lf 139654890193120)) (node (node (lf 1026913085091496068) (lf 1736783) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 117111478853765) (lf 130307766132933) (lf 3506487))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 3288719399) (lf 1827023) (lf 1135037413930598604)) (node (node (lf 1237015) (lf 1695896) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 123709622493385) (lf 8255266875)) (node (node (lf 6509830175) (lf 123157785346106) (lf 6509830175) (lf 6509830175)) (lf 106115691405495) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 127004935774371) (lf 14363033686) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489704943750) (lf 1612345298024710182) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 14430150867) (lf 1144045712428351662)) (node (node (lf 119307817394327) (lf 11274936360) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297257) (lf 6107586587) (lf 1711436586065690716)) (node (node (lf 6644080675) (lf 16644571200) (lf 6644080675) (lf 6644080675)) (lf 7084410014100092207262) (lf 15101321437) (lf 3359011)) (node (node (lf 10920688686960707141640) (lf 138553498501216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 128107132035269) (lf 136904835915977) (lf 3342667))) (node (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (lf 3288670225) (lf 1098999269854716100) (lf 1666398938913718322)) (node (node (lf 119857371898002) (lf 13892943916) (lf 119857371898002) (lf 119857371898002)) (lf 9224227824150620029098) (lf 6510321741) (lf 1720444884026638398)) (node (node (lf 3020202019) (lf 2031683) (lf 3020202019) (lf 3020202019)) (lf 7121298999747529801888) (lf 15772475619) (lf 3375405)) (node (lf 8560118009301034107016) (lf 1794255) (lf 109412288176133265261609002) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 11068262641749675245580) (lf 15906480325) (lf 68726792429645)) (node (node (lf 11879456905) (lf 16912539772) (lf 11879456905) (lf 11879456905)) (lf 12550824099) (lf 1777753) (lf 16712016089)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 52232909938719) (lf 3162371)) (node (node (lf 30239321546787) (lf 15033172047) (lf 30239321546787) (lf 30239321546787)) (lf 125907840311429) (lf 9003074085041039229124) (lf 3440955))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 6510223437) (lf 8523735147)) (node (node (lf 87421443301523) (lf 15302066276) (lf 87421443301523) (lf 87421443301523)) (lf 100617327796375) (lf 119311307448473) (lf 16980599003)) (node (node (lf 6510092321) (lf 138550948364346) (lf 6510092321) (lf 6510092321)) (lf 106115691372719) (lf 53332690051105) (lf 3162383)) (node (node (lf 100617059360931) (lf 2031828) (lf 100617059360931) (lf 100617059360931)) (lf 40136939708425) (lf 131407277777095) (lf 3342663))) (node (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 14430134419) (lf 7315529777)) (node (node (lf 828750302635278472) (lf 123156577386536) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184537) (lf 16846135515) (lf 16980484317)) (node (node (lf 11208532131) (lf 13423370312) (lf 11208532131) (lf 11208532131)) (lf 175926223028272) (lf 15101206689) (lf 3227943)) (node (node (lf 101716168335525) (lf 138553766936676) (lf 101716168335525) (lf 101716168335525)) (lf 8560262142083443769540) (lf 136904835899561) (lf 3424599))) (node (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 52232775720983) (lf 2007219)) (node (node (lf 221197) (lf 125355869110316) (lf 221197) (lf 221197)) (lf 9224227823600260169882) (lf 139103053766869) (lf 17114587327)) (node (node (lf 6778331173) (lf 17046683715) (lf 6778331173) (lf 6778331173)) (lf 811075) (lf 59930162520133) (lf 3522861)) (node (lf 10994520702001000833058) (lf 1925339) (lf 16846282987) (lf 3514795)))) (node (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 103915460010125) (lf 15906480269) (lf 110016824868412175078228012)) (node (node (lf 14027202705) (lf 11543969836) (lf 14027202705) (lf 14027202705)) (lf 20669939748) (lf 119311441764553) (lf 2056315)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 140202833862871) (lf 3227907)) (node (node (lf 56628540153895) (lf 15435874383) (lf 56628540153895) (lf 56628540153895)) (lf 8412670172895966150788) (lf 9003074083391570215076) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 5436416017) (lf 69826438324327)) (node (node (lf 118208171548823) (lf 17046896766) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530070) (lf 136904298930329) (lf 17114816699)) (node (node (lf 106113677861009) (lf 109964048269376) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117023) (lf 53332555800609) (lf 3293455)) (node (node (lf 8486285992611741450374) (lf 125358687682646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 48933166948361) (lf 1071984270166999238) (lf 3457353))) (node (node (node (lf 5167751181) (lf 11275395112) (lf 5167751181) (lf 5167751181)) (lf 3288719401) (lf 119311307530437) (lf 202317522141232)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 14967070875) (lf 2089087)) (node (node (lf 12013854883) (lf 14362001475) (lf 12013854883) (lf 12013854883)) (lf 175926222913568) (lf 7181475939) (lf 3424553)) (node (node (lf 128105521160359) (lf 139653412798566) (lf 128105521160359) (lf 128105521160359)) (lf 8560262142083443769480) (lf 1117020816129425576) (lf 3342681))) (node (node (node (lf 1187857) (lf 1736839) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 47834326425623) (lf 1859795)) (node (node (lf 1279072873855795212) (lf 139649520484396) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 139101174472877) (lf 1008927827197329612) (lf 17114833089)) (node (node (lf 125905424130211) (lf 14228717640) (lf 125905424130211) (lf 125905424130211)) (lf 1859779) (lf 1603340847750594628) (lf 3424565)) (node (lf 102816082665643) (lf 6241787981) (lf 7315742821) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 129205167055019) (lf 7315628109) (lf 68726792478765)) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (lf 483379) (lf 12617996333166656798742) (lf 16712114405)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 35738356244535) (lf 53332690034775) (lf 16980582593)) (node (node (lf 125905692565637) (lf 16644636744) (lf 125905692565637) (lf 125905692565637)) (lf 117111747322053) (lf 130307766132963) (lf 3408183))) (node (node (node (lf 882795696314450053) (lf 3482023) (lf 882795696314450053) (lf 882795696314450053)) (lf 8707709974640019669132) (lf 909391) (lf 139104127590573)) (node (node (lf 12013756563) (lf 1597592) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 136903762043081) (lf 8523833451)) (node (node (lf 8191210140627843104918) (lf 13893058618) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96111964126363120197550110) (lf 9371954918371161194702) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 16913129596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127008023060679) (lf 61029808136231) (lf 3522881))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (lf 11745452199) (lf 1008921229322190992) (lf 1144045712696983758)) (node (node (lf 7895918115861830975622) (lf 11274838056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719513) (lf 8255152219) (lf 1711436586065690716)) (node (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 12986944728738600452128) (lf 3244315)) (node (node (lf 22542605918217) (lf 125359358771296) (lf 22542605918217) (lf 22542605918217)) (lf 110514274869385) (lf 136904835916005) (lf 3244363))) (node (node (node (lf 9961593105864873607174) (lf 12482723847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288702993) (lf 1098999269854716114) (lf 811091)) (node (node (lf 102815008776339) (lf 11543273516) (lf 102815008776339) (lf 102815008776339)) (lf 11585104749883086422042) (lf 6510321755) (lf 1720444884832075870)) (node (node (lf 24741763391523) (lf 15302418532) (lf 24741763391523) (lf 24741763391523)) (lf 12953559217) (lf 15504023779) (lf 3244331)) (node (lf 8560081976655523119240) (lf 1679555) (lf 7449976939) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 14027432133) (lf 8389501005)) (node (node (lf 10805715085) (lf 2031623) (lf 10805715085) (lf 10805715085)) (lf 12550856883) (lf 972895731106496662) (lf 16443547861)) (node (node (lf 6375858207) (lf 117659958689846) (lf 6375858207) (lf 6375858207)) (lf 35738356211759) (lf 53332690001951) (lf 139654889996480)) (node (node (lf 1026915284114751620) (lf 1736911) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125907571875973) (lf 130307766132901) (lf 3522871))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 4228259887) (lf 1958095) (lf 1135037413930401964)) (node (node (lf 47832447049751) (lf 1736856) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 136904298930389) (lf 8255135803)) (node (node (lf 53330676293663) (lf 125356808634426) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 9371950412022486253726) (lf 3178761)) (node (node (lf 100617059377319) (lf 15034122336) (lf 100617059377319) (lf 100617059377319)) (lf 1646665) (lf 1612349146650951718) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 14698586323) (lf 7449976913)) (node (node (lf 119307280507017) (lf 13892911144) (lf 119307280507017) (lf 119307280507017)) (lf 136901614297241) (lf 104576584825608357357961242) (lf 208915598770268)) (node (node (lf 2886000675) (lf 138551351017536) (lf 2886000675) (lf 2886000675)) (lf 9371810785588751483038) (lf 15101321377) (lf 3178789)) (node (node (lf 1333088032240467976) (lf 139653010145376) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 128107668906181) (lf 136904835915945) (lf 3457357))) (node (node (node (lf 1695889) (lf 1105987) (lf 1695889) (lf 1695889)) (lf 4362477585) (lf 1761367) (lf 2056437)) (node (node (lf 119859250970779) (lf 14228488236) (lf 119859250970779) (lf 119859250970779)) (lf 9224227824150620029082) (lf 8389402717) (lf 17114816751)) (node (node (lf 6778298403) (lf 2031811) (lf 6778298403) (lf 6778298403)) (lf 565315) (lf 15504007331) (lf 3391789)) (node (lf 1400875) (lf 1925327) (lf 16040960235) (lf 3440993)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (lf 11068532859376786292772) (lf 13758931085) (lf 68726792429613)) (node (node (lf 14026940553) (lf 17046683655) (lf 14026940553) (lf 14026940553)) (lf 12550824083) (lf 53332287348809) (lf 16712016057)) (node (node (lf 12819112095) (lf 16644489270) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 69825364418591) (lf 3187075)) (node (node (lf 56627600613411) (lf 15034081376) (lf 56627600613411) (lf 56627600613411)) (lf 125908377182341) (lf 9003074085041039229092) (lf 3522875))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 53331750395921) (lf 8523735143)) (node (node (lf 100615582834835) (lf 15436284006) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 136903762026649) (lf 16980598971)) (node (node (lf 53330676293649) (lf 139650460008506) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372703) (lf 53332690018385) (lf 3211535)) (node (node (lf 127005875298467) (lf 16913170556) (lf 127005875298467) (lf 127005875298467)) (lf 44535120453641) (lf 131407277777063) (lf 3375433))) (node (node (node (lf 7379454313395251101828) (lf 1245191) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416622125) (lf 14698569875) (lf 202317522370640)) (node (node (lf 972865490711134344) (lf 125355600674856) (lf 972865490711134344) (lf 972865490711134344)) (lf 136901614182553) (lf 14832853147) (lf 16980484285)) (node (node (lf 12013838499) (lf 1695811) (lf 12013838499) (lf 12013838499)) (lf 175926223028256) (lf 8302034753247350751392) (lf 3309863)) (node (node (lf 92919941079177) (lf 139653278580836) (lf 92919941079177) (lf 92919941079177)) (lf 7969930299079227113608) (lf 128108474212521) (lf 3473751))) (node (node (node (lf 1695903) (lf 1695751) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 48934106488855) (lf 2056419)) (node (node (lf 761883) (lf 126455380754476) (lf 761883) (lf 761883)) (lf 106115557187757) (lf 123709890928845) (lf 1148555359906676926)) (node (node (lf 6778363941) (lf 17047249022) (lf 6778363941) (lf 6778363941)) (lf 1614019) (lf 59930162520101) (lf 3178801)) (node (lf 10994736874783114616866) (lf 1053962173398220994) (lf 16040943787) (lf 3539297)))) (node (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (lf 6936768500368374268044) (lf 1695823) (lf 139104127639781)) (node (node (lf 7674638256168252833928) (lf 12215058486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 136903762043093) (lf 8523849851)) (node (node (lf 14966579355) (lf 12482797626) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 123710025162911) (lf 3252619)) (node (node (lf 56628540137507) (lf 15436734566) (lf 56628540137507) (lf 56628540137507)) (lf 1630279) (lf 9003074085041038983332) (lf 3408193))) (node (node (node (lf 1188972292932182022) (lf 3416479) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 11879702699) (lf 6510223377) (lf 69826438291503)) (node (node (lf 118209782161559) (lf 94569274638376) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 136903761928345) (lf 16846250171)) (node (node (lf 123705863905425) (lf 12885549120) (lf 123705863905425) (lf 123705863905425)) (lf 105015911309487) (lf 53332555735073) (lf 3326223)) (node (node (lf 8486322024707362447494) (lf 126458199326806) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12101460473106039095364) (lf 1071984270166999206) (lf 3490121))) (node (node (node (lf 95117487743109) (lf 11543085063) (lf 95117487743109) (lf 95117487743109)) (lf 4362477615) (lf 121510330785989) (lf 202317387923504)) (node (node (lf 972878685320454280) (lf 139649252048936) (lf 972878685320454280) (lf 972878685320454280)) (lf 11584834533905444192282) (lf 14698569883) (lf 69827243663455)) (node (node (lf 15235080355) (lf 14362894422) (lf 15235080355) (lf 15235080355)) (lf 12953575613) (lf 6778806307) (lf 3457321)) (node (node (lf 128104447402121) (lf 16913465468) (lf 128104447402121) (lf 128104447402121)) (lf 8560262142083443753096) (lf 1049465172316979368) (lf 3359067))) (node (node (node (lf 5435957261) (lf 14362001415) (lf 5435957261) (lf 5435957261)) (lf 106114751733905) (lf 52232641372183) (lf 1859763)) (node (node (lf 1302559) (lf 102266795671606) (lf 1302559) (lf 1302559)) (lf 105565801365676) (lf 1135030266232520916) (lf 17114800353)) (node (node (lf 125905692565667) (lf 117661166649416) (lf 125905692565667) (lf 125905692565667)) (lf 1613893) (lf 1603340847750594596) (lf 3473717)) (node (lf 102815948431523) (lf 7315529805) (lf 8389501035) (lf 3424613))))) (node (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 6241755149) (lf 8389501029)) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (lf 417827) (lf 12617996332616565440534) (lf 16712114389)) (node (node (lf 6375596059) (lf 12214460470) (lf 6375596059) (lf 6375596059)) (lf 35738356244527) (lf 69825498701915) (lf 16980385985)) (node (node (lf 774711505958748292) (lf 138551887888456) (lf 774711505958748292) (lf 774711505958748292)) (lf 125907840344261) (lf 128108474425541) (lf 3424567))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 1712335) (lf 130307497500845)) (node (node (lf 14161240211) (lf 13423018056) (lf 14161240211) (lf 14161240211)) (lf 1396149973036613654) (lf 119311441666201) (lf 8523833435)) (node (node (lf 1318945) (lf 14228602938) (lf 1318945) (lf 1318945)) (lf 96114251527134608856825886) (lf 8265145767599913156766) (lf 3449251)) (node (node (lf 96218610196643) (lf 17046683727) (lf 96218610196643) (lf 96218610196643)) (lf 7896134315035445444742) (lf 1612349146651181126) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 3359103) (lf 110511187370117) (lf 110511187370117)) (lf 12819226795) (lf 1728595) (lf 1076488969238724782)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184567) (lf 6241869851) (lf 208915598884972)) (node (node (lf 2617548835) (lf 125357211287616) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 12986944728738332016672) (lf 3391773)) (node (node (lf 26940786647049) (lf 126458870415456) (lf 26940786647049) (lf 26940786647049)) (lf 128107668906183) (lf 128108608659657) (lf 3260747))) (node (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (lf 35737416572945) (lf 1098997070630109380) (lf 811059)) (node (node (lf 120409073868947) (lf 13087637548) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 8389369947) (lf 1720444884832075838)) (node (node (lf 2751766563) (lf 15435874371) (lf 2751766563) (lf 2751766563)) (lf 12953559201) (lf 15772459235) (lf 3309867)) (node (lf 8560118005452542083208) (lf 1794253) (lf 7315742763) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 14832771277) (lf 8389500973)) (node (node (lf 11879456909) (lf 2031751) (lf 11879456909) (lf 11879456909)) (lf 12282388643) (lf 999917878962077846) (lf 16712114409)) (node (node (lf 86441664369572614550798358) (lf 123157516910646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 69825498701855) (lf 139654621561024)) (node (node (lf 1026915284316102788) (lf 14362001487) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377247941) (lf 128108474179749) (lf 3359035))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 7449485359) (lf 1712209) (lf 1957999)) (node (node (lf 1252030385236402182) (lf 14362542166) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 105015642841255) (lf 123709622493337) (lf 17114833147)) (node (node (lf 4362346513) (lf 126456320278586) (lf 4362346513) (lf 4362346513)) (lf 106115691405471) (lf 1843297) (lf 3211529)) (node (node (lf 127005338443943) (lf 15302557796) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453701) (lf 13208364209366475784230) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 14295916691) (lf 7449976881)) (node (node (lf 101715631349897) (lf 14228455464) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 14967087323) (lf 16980599021)) (node (node (lf 6644097059) (lf 139650862661696) (lf 6644097059) (lf 6644097059)) (lf 1581121) (lf 15101305041) (lf 3195173)) (node (node (lf 1333091880732508168) (lf 126459138850916) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 119310502109321) (lf 128108608430249) (lf 3359063))) (node (node (node (lf 1302663) (lf 1597575) (lf 1302663) (lf 1302663)) (lf 91880723694654925561987088) (lf 48934106587207) (lf 2007267)) (node (node (lf 270363) (lf 117659287601196) (lf 270363) (lf 270363)) (lf 9224227824150619963546) (lf 8389369933) (lf 17114816703)) (node (node (lf 3020234789) (lf 16912449603) (lf 3020234789) (lf 3020234789)) (lf 581699) (lf 15772442787) (lf 3440941)) (node (lf 32438747504683) (lf 1794243) (lf 16846266603) (lf 3473761)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 11068532859376786243596) (lf 15906611405) (lf 59930162339885)) (node (node (lf 11879587985) (lf 17046757502) (lf 11879587985) (lf 11879587985)) (lf 837769598262853778) (lf 189121973370952) (lf 16711884985)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 105784551419033653416149022) (lf 3195139)) (node (node (lf 30239724216359) (lf 15301640271) (lf 30239724216359) (lf 30239724216359)) (lf 7822338331541218279556) (lf 8707908163813707907236) (lf 3277119))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 6510223433) (lf 7449927727)) (node (node (lf 118207768879251) (lf 2031768) (lf 118207768879251) (lf 118207768879251)) (lf 7010591510958326464662) (lf 136904298930377) (lf 17114816747)) (node (node (lf 106113677910169) (lf 12885450816) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 53332689952801) (lf 3244303)) (node (node (lf 127005875364007) (lf 17047388286) (lf 127005875364007) (lf 127005875364007)) (lf 48933703852101) (lf 128108608413863) (lf 3408201))) (node (node (node (lf 3020038157) (lf 1245319) (lf 3020038157) (lf 3020038157)) (lf 3288719405) (lf 8043744303020015894674) (lf 202317522370608)) (node (node (lf 972878685320454294) (lf 126455112319016) (lf 972878685320454294) (lf 972878685320454294)) (lf 864792845495894168) (lf 14967070931) (lf 16980353213)) (node (node (lf 15235063971) (lf 1736771) (lf 15235063971) (lf 15235063971)) (lf 1441187619047604256) (lf 1859683) (lf 3375401)) (node (node (lf 128104447402149) (lf 16644882534) (lf 128104447402149) (lf 128104447402149)) (lf 8560226109437932765320) (lf 136904835670185) (lf 3490135))) (node (node (node (lf 1695919) (lf 1695879) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 52232641470535) (lf 2056403)) (node (node (lf 761889) (lf 16644407340) (lf 761889) (lf 761889)) (lf 139101174472891) (lf 139103322218709) (lf 17114833145)) (node (node (lf 10773348923201055662114) (lf 13422420040) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1630403) (lf 55531981545509) (lf 3375413)) (node (lf 10994736881380318601250) (lf 1679437) (lf 9224444023324234498218) (lf 3228003)))) (node (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488486564) (lf 663631) (lf 130307900350637)) (node (node (lf 10403111059) (lf 12483493946) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 119311441764505) (lf 8389615723)) (node (node (lf 12819095703) (lf 13087752250) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 140202699612375) (lf 3285391)) (node (node (lf 56628540203047) (lf 2031695) (lf 56628540203047) (lf 56628540203047)) (lf 56630687899719) (lf 1892455) (lf 3440961))) (node (node (node (lf 1188989885118226438) (lf 3441021) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 11879702695) (lf 123709085556881) (lf 110621361574202983892762670)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 9150593986187843240136) (lf 16846119099)) (node (node (lf 123708011454617) (lf 13893107776) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 53332287299617) (lf 3490065)) (node (node (lf 8486322024707295297670) (lf 16644751446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12101424440460528091144) (lf 1044962122311188646) (lf 3539273))) (node (node (node (lf 112711552868493) (lf 11543830572) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 121510599237829) (lf 1007715)) (node (node (lf 3959676955) (lf 100067101294636) (lf 3959676955) (lf 3959676955)) (lf 11585104751532957909034) (lf 9224371956933029675162) (lf 69827243663423)) (node (node (lf 15235113123) (lf 15033172035) (lf 15235113123) (lf 15235113123)) (lf 12953575609) (lf 7181492323) (lf 3506473)) (node (node (lf 128104447385737) (lf 17047683198) (lf 128104447385737) (lf 128104447385737)) (lf 876621) (lf 1117020816129196200) (lf 3490139))) (node (node (node (lf 2214731785) (lf 14362402902) (lf 2214731785) (lf 2214731785)) (lf 864788446912544912) (lf 12617996333166656897094) (lf 1728691)) (node (node (lf 2214846491) (lf 105565330604086) (lf 2214846491) (lf 2214846491)) (lf 138551351550138) (lf 1135030266232520908) (lf 17114800321)) (node (node (lf 95119098552453) (lf 123158724870216) (lf 95119098552453) (lf 95119098552453)) (lf 55530505183301) (lf 1603336999258325028) (lf 3506485)) (node (lf 129204227498147) (lf 6241755205) (lf 7315742765) (lf 3457381))))) (node (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 7315496973) (lf 7315693645)) (node (node (lf 82209907429036952849055752) (lf 15435874311) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959873587) (lf 999917878962176198) (lf 16980549861)) (node (node (lf 4228112407) (lf 13893025846) (lf 4228112407) (lf 4228112407)) (lf 35738356244511) (lf 53332690034719) (lf 16711950529)) (node (node (lf 1026915284316102818) (lf 139651399532616) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 125908377215173) (lf 130307497681093) (lf 3473719))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (lf 3288719403) (lf 1695943) (lf 139104127393965)) (node (node (lf 945853788618670227) (lf 1245263) (lf 945853788618670227) (lf 945853788618670227)) (lf 11437260579116744491030) (lf 136903762043033) (lf 8523833403)) (node (node (lf 4362346527) (lf 117660227125306) (lf 4362346527) (lf 4362346527)) (lf 96114251522628260181950494) (lf 9371954918371161129118) (lf 3482023)) (node (node (lf 100616656707747) (lf 17047347326) (lf 100616656707747) (lf 100616656707747)) (lf 8486430125394151096454) (lf 1612349146651181094) (lf 3178821))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (lf 16040452267) (lf 6107619411) (lf 1144045712696787118)) (node (node (lf 88520954929289) (lf 109962437656616) (lf 88520954929289) (lf 88520954929289)) (lf 101717107875993) (lf 6376087635) (lf 208915598884956)) (node (node (lf 2885984291) (lf 126456722931776) (lf 2885984291) (lf 2885984291)) (lf 140200551833759) (lf 12986944727638820388896) (lf 3522847)) (node (node (lf 1333091880732508196) (lf 16644833376) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 119310502125705) (lf 128108608659625) (lf 3293515))) (node (node (node (lf 1302673) (lf 12885426183) (lf 1302673) (lf 1302673)) (lf 4362477609) (lf 1098999269653364932) (lf 679987)) (node (node (lf 102265185853586) (lf 109962706092076) (lf 102265185853586) (lf 102265185853586)) (lf 7010609527555859234970) (lf 68725987057741) (lf 1720444884831944766)) (node (node (lf 55528088969251) (lf 15436636262) (lf 55528088969251) (lf 55528088969251)) (lf 12953526449) (lf 15369789603) (lf 3326251)) (node (lf 8560118009301034123400) (lf 1925325) (lf 7449960491) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 14832738501) (lf 7315497005)) (node (node (lf 10805715081) (lf 16912449543) (lf 10805715081) (lf 10805715081)) (lf 12282388627) (lf 999917328870719638) (lf 16712114361)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 69825364451415) (lf 138555109933248)) (node (node (lf 1368103) (lf 14362992726) (lf 1368103) (lf 1368103)) (lf 117111747289221) (lf 130307497435301) (lf 3391803))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 5436448841) (lf 7449960551)) (node (node (lf 1252047977422446598) (lf 15033630816) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 105015642841239) (lf 136903762026697) (lf 16980599019)) (node (node (lf 6509830161) (lf 16644522042) (lf 6509830161) (lf 6509830161)) (lf 140200686117051) (lf 53332690051153) (lf 3227913)) (node (node (lf 127005875314855) (lf 15436775526) (lf 127005875314855) (lf 127005875314855)) (lf 48933166964805) (lf 128108608643239) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715651750) (lf 14698602707) (lf 7449747505)) (node (node (lf 119307817394313) (lf 117659019165736) (lf 119307817394313) (lf 119307817394313)) (lf 136902151184553) (lf 14832853203) (lf 16980599005)) (node (node (lf 87650737709102135901454371) (lf 13422362691) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356162593) (lf 15101272273) (lf 3211559)) (node (node (lf 1333091880732491784) (lf 16644866148) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 128106595131529) (lf 136904835899593) (lf 3408215))) (node (node (node (lf 1433735) (lf 13422362631) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 52232775721031) (lf 2007251)) (node (node (lf 6241394715) (lf 123156845821996) (lf 6241394715) (lf 6241394715)) (lf 9224218816401005428890) (lf 123709890978005) (lf 17114718399)) (node (node (lf 55528357437477) (lf 16913031292) (lf 55528357437477) (lf 55528357437477)) (lf 680003) (lf 1876069) (lf 3457325)) (node (lf 32438613270563) (lf 1925315) (lf 15906726059) (lf 3490145)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 103915728511147) (lf 14832738445) (lf 68726792233005)) (node (node (lf 14027071633) (lf 11275534376) (lf 14027071633) (lf 14027071633)) (lf 417829) (lf 123709622509781) (lf 1121530463204868280)) (node (node (lf 10671579287) (lf 139650191573046) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 123710025195735) (lf 3219847)) (node (node (lf 56628003282983) (lf 15302516836) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 9003056068993060733092) (lf 3350935))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 53331750363153) (lf 8523735087)) (node (node (lf 100615985504407) (lf 16912679036) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530086) (lf 123709622395033) (lf 17114816731)) (node (node (lf 123705863954585) (lf 13087801408) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117039) (lf 53332555800657) (lf 3260687)) (node (node (lf 6715398561535624495238) (lf 123159664394326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 44535120437257) (lf 127008828350631) (lf 3424585))) (node (node (node (lf 5167521805) (lf 11274616839) (lf 5167521805) (lf 5167521805)) (lf 35737416622121) (lf 121510599237843) (lf 1657385143260282928)) (node (node (lf 972878684850667656) (lf 16644374568) (lf 972878684850667656) (lf 972878684850667656)) (lf 1116998273120780456) (lf 16846151899) (lf 9335178535360133824700)) (node (node (lf 11476983971) (lf 1736899) (lf 11476983971) (lf 11476983971)) (lf 1441187619047604256) (lf 6913040483) (lf 3408169)) (node (node (lf 101716168335497) (lf 138553901154406) (lf 101716168335497) (lf 101716168335497)) (lf 8560262138234951729288) (lf 1117020816129425608) (lf 3539287))) (node (node (node (lf 927837191354318982) (lf 1736711) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390276241) (lf 52232641470487) (lf 2056371)) (node (node (lf 6241394701) (lf 138550008840236) (lf 6241394701) (lf 6241394701)) (lf 139100906021037) (lf 139103053717709) (lf 17114833121)) (node (node (lf 95119098552483) (lf 13893173320) (lf 95119098552483) (lf 95119098552483)) (lf 1728707) (lf 59930162274341) (lf 3391797)) (node (lf 96218878664867) (lf 5436448837) (lf 1941613) (lf 3375461)))) (node (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 647239) (lf 139104127639725)) (node (node (lf 12013723795) (lf 12886147136) (lf 12013723795) (lf 12013723795)) (lf 1396149973036711974) (lf 136904298930391) (lf 8389615707)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 140202699612319) (lf 3293443)) (node (node (lf 88858040197222780681601030) (lf 2031823) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98530627489893313900199942) (lf 61029808365607) (lf 3473729))) (node (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 123709085524113) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 102265856147496) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 1794139) (lf 2072701)) (node (node (lf 1008894837821472912) (lf 14228652096) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 140200551866551) (lf 12986944728738600517712) (lf 3211543)) (node (node (lf 1384489) (lf 138552827412566) (lf 1384489) (lf 1384489)) (lf 12101460473106039095304) (lf 1071984270166769830) (lf 3162443))) (node (node (node (lf 112159850864772) (lf 12214255623) (lf 112159850864772) (lf 112159850864772)) (lf 3288703017) (lf 9003002018649834406084) (lf 1007699)) (node (node (lf 6107389979) (lf 102266124582956) (lf 6107389979) (lf 6107389979)) (lf 11585104751532957909018) (lf 1810525) (lf 69827243532351)) (node (node (lf 8338730055520019054755) (lf 15033983072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953575601) (lf 6913024035) (lf 3522857)) (node (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12175328519692063703106) (lf 1117020815994978472) (lf 3211615))) (node (node (node (lf 3288473609) (lf 15033171975) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 12617996333166656897046) (lf 1126034062429536434)) (node (node (lf 2214846487) (lf 12214362166) (lf 2214846487) (lf 2214846487)) (lf 138551351550124) (lf 1135030266232471756) (lf 17114603713)) (node (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (lf 1459208065542299714) (lf 13134568224772871192612) (lf 3522869)) (node (lf 129205167038635) (lf 7315497029) (lf 68726792478821) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec15c824915512e7e33c85c088d319f4232446188c219bc2344b9d8cc219943648b9b8ffa15ea5ccc4bb0baa01341eb4aa58aba157c4fa475b954a1d6a5cbc6c5172b294c32d4b93834e2992561c5d10b2d1dce1ce85a884e309e4138807684db09b43b980628ffb2b0c3fe4b918c0a1b12399c73300c52e3e1ce8ae58aae16924ffc6ad134e1abc4b989b513fe2b9433a866b071a119a5c6c79d0f0a2d42393c7270eb52e2e3d18354971302d4053423b8476082a5c3c1af056d1c6e38d81ce970b20c43ac4b838e02272a38dc71b0eb12e0638d87b696ff10d42a34b7d8f860f7a5bdca970ead2de605d848a96ef175425d869696eb09841ac4b7381760ae25b8c301056d2dbe38083590262272a5b6c0bb16d70b1c15c4b698b8e164a559cab31405031e06381de96cf069c15b47c5871a166238ec3df0e3a1f125b2c18f0b512d8e0ca8315053d2d86121815704191c963bc877b0e4a1c9c41e87fd16bf1b2432e857a96bb0bdc0ff822296b70a0c5104b218ac6171c5904b59965a06040f285930b2e104400d8394945304dc5144b57886a0efa5aac0bb05752d4e2b183a30b8a16f25a8c199053d2d3e130860d16952d362e381e096971a8418186c51693284c1a84839805200ac15147f98ff220e45a3c57b0cba1b125a2c199038d29ee3308a7a94170a045054b418cfe0bc42258b4096870ba417386bd1683045c0744b3389e22cca59fc8470f990636145832905d5061e0c3800703192cf626980e8864f018c19387958e6e205c3ca4b3b8ba22ce60c081e4966f045404a8076966b0e3422f4b338896119a598c563070e17142cb4b2f889202d4231854909112cb634581810726165a28bc517089e121a595c0b700ed2ca60928352964f0c3c1a84a2d945a1e32592ca1716152c8e225845e964305e42c94845908a211c3ba4b1f8f0220da58ec5f10cfd2c6e2b28590963306bc2de47bf808a0e241eb47138e261efc1ef4b1781762b2258ac6330a121ba2589c5570af527c64f8829e962309ac21d865a961f0ea42e683a4961b0bac26c86f296171a6c3624b09906220f2583c30f0c6627ba582c5570b4d2c0e35382dc960319843734aff8cba19842be8a07940e0a6257ec171139d2bee33586968aa304442a84af986320a8257bc6610d8d2bbe0fc8aee95eb0e1c2c84af38c66194a578c6730dad1f063e083de95df0cec1744aed86322532575c17703bd1c8e39187c8865b0cac1964ae98a121b9a2f2c33f05710ad60d5833b0569084610882150bca07d2573c67908c52b9635786b107e52b8e523883695c3079c0a881e894df29bc4014adf86520ae256ec1ab00ed2b6e0bc81e495b32a241ac4ad78ac6164256ac6230b251d1641d874495a70d1c15c4ad1835e0792567c6830d2d2b3655183d707b20e142214acb8d021a5a564c3a309152b1e34d86130d892b1635086c695772aec20545518aa20502550c21515421b12561c823107d2b060bb826f034a078a55fc1a7157b0a3415d4abb87b20f5c1c18442957304f425c80d8956f005455ac37306ea0f5a559ca070af9106610d821d0832017a196c32d00ed2ac60d58aaf86620af2556c1a7051a0ad2555c23f1553044c03b4aa784e606ac0f34aa58e4e1dea551c425084e0f62550c83f0edf208c3b74a9f84e601da54ec65b1537160454cc81d152f20ec3fc4a958896118a205c3d907ae102c1cc4a938e4a1faa548c13d01a52a3e3458a8d8cf211923b5c83b0ed52a2e2e7869695131ddc3cd4a878962035a3b0c8350ec1255e4ab8014950b12ec25889b0950719e422f4a8190f2262c03b4a7f889a029a3fdc8310ff5247648e8865002929f64d589b50df626c253dca4d06a129e63718a77948e1f9a53ac5830cfd29ce3c0875494e3046c0744a6f908e206a536c63514d718bc534c06307be1ccc41a87c094cf0fc427e4a65856e0aec08e80c294c70dec2324a6194260d62505c30f14160d4252fc7a10fdf1fc43f74a5d8d2216342324a5b89661a5a52cc54114af20e441d87e894ab11242454a5394222072528c6550dc6293e523881a949b1b94518ca311089292e52285a6900f20c4403478b81660ae2394c7290f1529262e88592948f211c4224a45900e20c44254a438ac6171c2dd40c1822e02740604a418a021b8a51fc13106ad28f622484889477212c3c2c8310f0928e64258a3790621f4251ac44b0cfd28ce0cc85a69463211c3cc477f8e521dfa517c449090d20a633486c7105228b64238836945711342314a29827601da513c8290cd128962d386650545288e3d8873b80c61c8c39d4a2182da0a6250fc173053128760ab81bc94370a0414f4a1982e20a6250bc9f7107928561a98a138f36284641d883888a7114c33f4a0f8fee2836423880294170a7c504c7990f03211c3c0471b90621e7238cc0010e361c62503c77b140b208c3fe4a0385060a62500c28105311e8e39487a293ff13c427b83f293fb04c41a949fb859a04e44fcc04901a127de392877893eb0f7c3e4872180021c8c39049f38d421b123bbc83b0eed1dce39888330ee527c60ce819b0e2f018c39987158e2e1c5400043ef87de00524f7c1990b4e27b6332829e93d7067431a85a68ccf02ac285830d08fe199c15049e9886213a42a349e789c6140c2a049e5870e117a4f1c92f11ea0c0c4f0c26106a1) (ReplayFast.packedGroup 6 0x1fc23f1c8690fc520b643c89568fbb21f43ee47db91121f6a3eac8850fa91f2e44a87ca8f8f21643e347c190ba1f023cbc8710f2d20ae3588ba29047109c58743f390ea0fca1bac03506e920860198a1c8753109c1d443a5884e0e921d3c427074d0e8620f83a0873f107c1cf43a186da0e821cfc36d073d0fce43683f28027004c1f9400980120fca008c01107e500564af8014901f25bc00a4809914600523fac96b00291fc648080148fc724dc00a47dd92b600523edc96700291f564b180148f9725cc00a47c7918a00523e0c8e500291e5e4a8801487db0fb400a437586ea00521bbc37700290f8e1f1801486e70dcc00a437986f200523b3c7970ecd0f7e3f183de80c71f8c03140018fc600022b0c82f0ac11d4641787508f5f20bc3d747a5906a1f02398c8330e6104363d2810c8ebf1e943af47718f4a1dc2334c8310cd11ede41887b68e7320ec39c47358fe21cd2043c7f1010d1eee3f887d48f731fc43dd4409904610223a4c82310411d1e41188088e7b208c3dc45e9908e17a2265c8470995053e423814e8cd320b43344739905619a22f4c80f0bd115863fa856089971f6c26547358fba132a204c7cb08110f7e3e383de829f1d240a7410d8e8e0432043c73d010d018e39c80628e631cc4031471f8e6a018a000c71f00012aee2498be6956b2ad455d479584ce1e5256ec2c715b92d660048b58954b0dc45524b0d8d7a2c32597c4ad165d102e55a840a94bb1a1452e4c1985160ae25d1c44b17451efe25887be96bb187c5ae4b0f86ea2c3a577c28b15dd0ad614582b48aa3025c2a84af9850e2be2553c2c1154d2ae61688ab8834700ac0d1419f8056067a056c0290159068601581a08ac30dc42b0463d884618f228ac4210a290e061b5838086ff0dac1bf403d804e00f201dc02700750e8601683a0873f00b41cf40af805202ba39bc33f0e6d2cc63458b30966f10a459b4b338d122cca1cac3730729014e0178052809f00bc0274051805e0142221c425088511062128440818700c406140c58062031250ec243143906ee01981ba837300cc0dc4645885619120dbc033036d06f601981bc8a4f10a4293445586ee11521cbc373072d190e21586428c8f10ac323464988561922295c4290a55149621485248a5310a429445238852148a1d4c37507510e961ba83a4874f0dd41d34bbd848e2ef2060c0310181304621484251821305e3198b04982b0e8c2dc42ed85da018a39bc6b90de50c8e372865504b21b8c32a810b04d21cdc1914c138082077a3c7c78f10762122608c5531325303e329865b0c6209a45344c0d8a021bca605ca050b011e4e3d287928f1b211c3c64aab812a2aaa604c56702bd1d2e332857a8e2300040ba871110661d2a603c27700ed289e4238a26980b07ec1744c038d760ba2600c1fd02bd1c8e0f983df0e461d9a5ffc04901b52ff62808486817f02fc15c4bfb882a105c1104bf9806200bc0684bf781761232584c92316112fd602680da97e719e433a85f497e30a2c5f7c6bb03fe0ba25f6c89702e222c25f5c1590cfd2fa6289850f14d12f9e29f83ad08f92f960bf859497c7066431985aa97c31a6c363474d906a1d325efc3a30919205e01b80d28f2b09641348325864a1cde3ca806285db205c39b42e785da19dc1734bdd82e223c25edc28116a12f6626884d305d52f5e49489330a12249a1ccc37307312f5605482a297a702d42444bd18856109c2df4add85720adc05b8adc973b0e6c5ce47798d361de25e7c3010c5a1b925e6c4cf099a121a520c62d14812f2e199833100ed2e761bd83d08e4b2e743928298979305cc0b688d2978f00cc01a85be978b0a045104a9f84f62a7a1a3c345068e01da5e1c0bb01b1166e024809a8b2b166c3368594978310d432d44ff8ac616e227dc4ff07ca13ea59cc04716712c2643280768ef31de458486c6977f02a42808488977b17cc1044bb383f6057a58cc66d16312eb6223850308f92e9634d86e68f4f0dfc3d38b6f90661c4400047c387be1f0c1bf87a9905e1ea2558c04d03cd2a4e05484808e5f20bc39748038976175402683da8fa32cfc3d947cd95261f422d1c2c115610a76245848d089e149a066c11502222dbc4c380cd175a124424989b5147a2702066cbb3175a033445c40cf941a20da066c9dd16de049401b80cf019a0a745df88db0b46261a3acca0d0ea9168e21a826706b21e743cf883110461d643db8821175e07341df865913a6168c2e189d8853b033406789dd16de261c0898111024a00dc5de8bbf0ba2172c4e989d9086a155c4da868508c2118c1bd867d088a11241e08ba513821ecc3dd8917073a211c3f887cd10061e8424085a9053a0d4a5dfc6970d0a26d25dec037024a04545b789dd019e137c5df852d17792efe4c3889512e6269c2e589d9074e10d42a387eb10621edc1df839d138228bc4da4bbd819a033c1a689dd17772b2c3854bb98d422ede27586c68f931f241ef4bb5889211925b7cb6f1767253409a88b8976328241a94b6f91720d345b78071112a269c514870a975f05c40e74bad939604dc45c4b7b8aae2d145bd857a8ff320ec3fc4b6f806e277445c804d019a04d446d894d0976099c5b7879d10621d640e7817113a62eae2e78ace975317dc36b4ba785020a8a5d2c2b903ae0afa5d1c4f109b92e8621b83be9553)) (q (ReplayFast.packedGroup 6 0x16926bec171162535ee23f865f15d135e601083949aef354c45f4d758262150a6b9ca6f0cb135c61ab8d6f941221726b6ca5f06ad35ae21a86589ad3182432a4ad982622b626b3c281143131be32d8827103a1dfc54b8c6f0cca28826b2c2cb1139358e40e8d61952e355a537ca6f0b49357e25989249abb18cc53c4d5b8b4a202c40387bb109611f46acc65f1a0d355e0b8857a9aab35544954d479a8e24926aac68102c205b4631862311bd354e169889c971b099c1878b8d164d34860cc8633054634842d34d3d924613c469e4d5196a228241ab4d4f8f76202a6a6ca3b18a1352e6408d069a9334bc1ac4d47896622726a2c17b03060fba58fcb1f0545350e50685a89a83158c2de471b8e360d6269fc67d08c534f627b8c2a8b1f119c2c786d69a7712c42324d3981d20bc269bc669107934d61868d3382560d4a698c12501b534be3a4879e9a5b126c517420984860822602c291180928d63428a348413055c1044d2b85020c3c1504d2986ae1d1c3cf4adf85162b7a5b8c18f16e1349e1cf87af16f9288e2d385a5032e288c1cf4d2583322d44691c5ab1a431d1c3c34d1f8cfa19c42314d1d813e0312677c879081e2f9a595c2c317960adc15c81b5165518063008cee9a37111c4fa451189061c642884d198176295268bc20502bd3456146828f06e514465be85110e3d0a2614487149a271a2c1c38597151b19b45464a6194c21b2a688c6e3149e194a687c69b0b9e1724495892d0c0a155c3618837107a20fc50687fb19eb1d2467a857a9a1b2c2c685ca530ca933f667e86131a13281441f86c49a0f14243714d058d8a294c3294d038c0a05c4680c6c5142e0a6267fca17158933f63098c6e99f716f42dc8cf9849606da67bc60d04be2e5a53cca790a7d29b632d8655087610c45364cf58c6619540e085a699e70a1c18c8b511476318218bc317062a1c7a678c66f0b2133664c88cd899df156463740fd860e03f41a94ced846e08b40e340fd81fa0b7a675c5590af12d8e1438b6299d3198c2d44ce7831e0ada672cb7d0ab61c62651c7a51982328c534425784ae0c441a84ce38ad606cc2dd4ce18e66337e0b2871499bb178c5344cdb86321b9266cc87f12ba29a266bc6310dc9335630586c282cf156c0b34cd3889e19fa668cb3f0901058e0b18191038d333e2b38598999b179c0f94ccb997a16ea664c9a300260024008880e998f0c24662c26706a1330e12f826711c13306190831f0e65059e0b3857a997f04bc2a34cbd831e05840e34c538cb6314c21d873299770c246164cb9883a108c32c4cb786ee0de433f4cb5883a10842a24cb38e2a1d3a658c257060a0d42657c623195b1a1c36b4cab8202040c3734ca9884610843714ca786de0dc45134c878d4e14346434c538cb619542188c52994b1a9c18d8ca38c6e1b92578caf10b3132664658c98994318b42dd4c9f909a1d1c2d24c9d8cd2212a64dc60716f93266004801300221f1a64bc30918c1319e6338658992b12d42e4869699271d243bd4c918a02323e31986e2991b17e42ac857a9917196429a86e8991318c42fc8654990f0c743734c85846e068a641c3850b8a1642528c63314a13206527865498ff2a2414c4c7d8876151261ec93d18792f760b68bdc98f718b42dc4c798f32291c3744c778e8e1dea63ac31106261c7a639ca970f6931c6353830915d131be0b7857a98db17ac3224c6b920e004c00480110fe131a654c865498cf1fbc4124c658d4e2ba2631c5630b86164a630c6a718a1317e2dc85bd0496191a62ec1c7039e063c01b85bd07ae15541bd857c96a70e8c2b18b530b72092c32381b70bd605442c94c5b8dc628e423e4a9d84be182421a8a9c98b31a9c1848c5786a228c46284c558ac6170c56a4c538c621e92628c6330dc9313e3db881e989b0664625c5570b5131263db884a985700246154c47885a196a622c5c90b75310e34389ce985300246144c418a0a14345344b9f973e123a61fc7030dea253261ec013002200243f14c3b832a18dc14f8c3994761b9261bc01d0fe930d63cd8777144130ce2188a689863179c617c0010eca07ca616c25d06a129ce53981c69857004c008891c8fc31f8428a4c29802600443fa4c278e061c044a14c2583da1c5a611c25f0cb5308620f8a230741307e130865a983b165c2c984110729306e31f85b897f72324461871697df045c04e80c497cf19ac5d1c67508c52c3e4ae899110fe1c5a573c25b0bf629a2566c18f054602a40ebc0d303ae035255ac66d15cd287605480d293cb0a2c0bb81a705760adc05b833b00ee012413b81de92e702cc05380d1056a012403b496f86520bcc161836904e202dc60c496b84ea0b341b4496785262fbc00849638d16159433f495f85260a441f6495b8d1627924abc2850e3125464a88bfb0442104c2334951882a1044233493785160cfc35c82e89203010404d48e58d161662058c60511a5029e149844d0162038c05348c58d961b1427284ed0d3a2df2423c4d30d7a211c451c29105dd21e6335867508c921d606d80d1093a0312436c6710cfa119a42ec2810541211e35e83ed108e0a4c177484781ca0fb241dc509174920d61b984669067007c02f4831927a07fc004893d03f607fc00887e2905f2b3455a401591020052407c891101d202642a88088feb22343fa47f190c2) (ReplayFast.packedGroup 6 0x1b7e13386330aae0c441898c7514461ebc506839f103635cc6448c3288db1c0c48c86f50e022eec0f8891f0baa22fc13389330b9224b431985cf1256155c694831106260c0452588fb08da24a4431891b124215c436f875d18661a8c2fc8a508ebb1a943718849109a1d1c51185a7088e063c39c827f056d1b7e38089290e0624642b882670dea24cc188831310c6246c49086591b0220743718a970d461a946cf8d568ae310ec63341f19a521bd4380870312322eec2368933125210d46c4892d0b86172c49588bf04ce07c42b88133007215143f987eb0fda1d7c3db8749039e0f042bbc5770cb515c637a89330e0224a4381891908da2eec6948d89125a170c49585cb117e07c421a85710fd21b7a2b8c70312321bd449988631a52248463a8701125211b45dd8d89125a170c49585cb117e292c47d81f1184218c4133843506220c4c180891b152e1d8432d860714d215c46d385450fce1fcc59f875f02e215f40e781c7113a0ec40c78bad057a02ec49345718ea21ebc331855b0ae215cc0d181c70eaa1d7459f87b90fde0eec1e08545074200dc092847f113a02a406c47618e06246437a89331a521c04494846d1776362449685c31256172c45f81f1086a1d82610c267086a35ac3b0c8250fde1b7e098854483e3099c188831310c6246c49086df0dc235ac40d8827103a207c3af8a970f6e07c401c8bae83e310d43998c210ec2156430085f90bd2059c0f84d8987561bd44998703123234a452588fb0e022eec236892910ca16741d38d8d0a0236245eb4d8d875621942ce83a70c6610d4188831310c6246c4908d810dc61a8c3528c670cba29a46d1892b0ba222fc1338d73073a36344934c67826609ac63385449b03213c42687ef0e9215141a786589a531bd4380870312322eec236893312521a0443288631236248469488bf0b9617542e8892d074e247c49586330aae10d429e8d9904d6096c6d18da9109e21343f787470e92169c329818f0bf23604620837b0a7e249426f8dab8892117a6d4c63318a21ba43518c409b4710d42ab860706fa2bcc54c85789b33247c21a86330cb2206c52386e90a023622694ca4b11f61bd4380870312322eec2368933125221941338d291256170c2e7892d074e247c319853d1ad6206c52386e90a022fdc44e4d298e0624641338a4b11f61bd43808bbb08da24cc4948863123624846cc8d290c6618dc318892d0b92247c21a8da706ae1e743cf87a10f6e1d243f7865b0a8e151430384c10a1214346d18c209b4f1c044948703026224626d2c6a514d130862848c4118420df41dd4d2984ce24cc49486e90a022f5c694891f086a35ac413881f0f461edc1ab889d024a02ec24680d9073600dc1df4d298a1a1424133886312420eac2e4892d0aae34a432c881b104e28343d18a2302660d5a694c267087614d46948a229b33099c6d04a4b8dea1c043818919177611b44998929061e292c2ce85c30b92172c45f82671b3236866ce88509b33099c494891f125624cc6cc863104ce10d41878863123624846d086e715d214342828d9d086a1ef4413865b0c0e328c6d1cb7d00721ebc1d08b569b4318c431b8267061e218c48d89210db61a946ce87f3104e151432d812b0266367e3038a689b3b1e8c51f4d999252247c21a8933061e196437486e5103614045eb86610f020a84054848908922492525c6f512661c0c48c830f0e022eec4968633149636642ea88bf0332169c40688070e52212c5a8866118a1366637a8933125a1c0c48c830f0e0211b4432891f074e367429e4d8b8c66203440387291096314437486610a020a84054848c9b032124427884d152e1ee43a4857d078219640b0803704a2077a525c30f0cba155c628892b10a221342e887290e8e2c1c45f453d926618cc494892717ae2c541ce884f109a1eec3a38d8088db1c0438189190dea24cc494868109222eec2368a4b1b16366449686330a7a367644e89250dea1c04340844914aa34b405c8d949b331bd4380870309222eec34085c30b92249422484631b321b3c69e8005000e0a546cdc5690cfd3666232846309ee0e5a6cbc4650036035a6c5c6810e021c0c48c86f509222eec2368a4b126624a46c58d85113a249405d8449091204846cac5271b1f13c42314d8b925a18cc6c7853d925a21941cd83a71b16173c2ea880d125622fc3d1855704ce0d5c29e8d72949724cc180830f11f636144968633126624a4180830f11f63614496831106262194431891b1242292c40d8d8f07360e9c6c585cf0baa201c49588bf1096155c1338d73191214cc6198d938d4a1b8a6c8c84b0dc5363e2488d8d913a34644924a4b92660c0418788fb1b0a24b45068a471b1636242808a4b0dc5362e496886507360e9c2d285cf0aae24aa6c4cd2d12493616248889d124a02ec68c85b50579292e32e85a7031e0af405d889c88db1244499892910c6246c490892717ae124c492891f0b9e17242ea892b125a22fc2ab863304ce292c47d8d8506020c4c188846d109a341c35186a51866196440d8a0d0b4e063c15b867d051e0a3448e8d8787121192619c43b186511b631985570e8e1d242d385a50cb232240c7846d087610c415b8a6904fe1a9464e86e29b0b18cc58a8d8390a221343d1874906ae14f432c4a4b8c660c3c0cc8a4b1629360623e8d7f8cc6))) (q (q (ReplayFast.packedGroup 6 0x71a572c5bb05760adc12680b706952af63198ae48fbf18145858837148e2834338866d0d361f7c18082b7031e2af460b892c957b18143368b190b7222fc31682671a191f7e62886e518f624b21dac3b51249146e49380bb0fbe122c246867d0a360ae415d824906951f7e0f8893110ca0e9c2da85c30b960aec49588bf04fe340a1dacd6506661f0c49484910d2e14dc44e8865076a249c59780bb089234646cb83a7123a16d455e43b59aca0ccc3e1892909221a5c29b891f03e224c437d89330d360d34431891b12420ed4302860b0bf6183449588df0ba2170c45f892d04ce18cc1ce8b070fbe35dc12b8d730b4a10e44038be91b212c1e583844d14b935de331855506663594248869703e224c43e189290df624cc29b891f10ca0ed4302892b0ba222fc44e85c3125a0e7431982670bf6182c2fb834d1246218c48d89210b321f7c1c9835104ae345418082b9056e02a405980b7031e24742d581b1101601dc3dd807917d212121dac1f112620ed449585d10b8622fc49682670a750ed60f88931161620f43fd8837141a1a6c5c7892d0b9622fc1338b97076a355e0b88580971f18cc5c7453783e224c464a85cf0baa24b449588bf0c0a14da3e1c1f112620ccc1a6889d1aca124448d89210a5a1c2c6458697124a35544938493123e173c2ea85c9125622fc49686050aae130c40e8a97142215e436286cb07fa1a7434f87c29aab02ec22484891b2e1bc415c828f051a2472199c9191aaa0cca557c60512550cce38389290dfa22746b28491123e124c49289270d0a112405d8aaf0d2e12245a98d970666149c2e183e5099a0e5c22f4d559aca12446248d5399161a5a624c5c9189224b26a8c501145d2abe24881f1059602ec15c86710d2e36144968aaf0e15351e284850b064d343e13385cf123e10d414d8563125a1554431891b12420e742498d730c6a34a43cc8b3f175a1f245be89571a1d34f609280d89a530d641a8813302020c9a692c52d0dfa2abc4998633015202ec4938bd7073a124c6838a390905343e2e888bf0f361ddc14c88631236059439047df8f3e1d243cd8a110f32291c48c826703e224c40df886510c6246c49086d90d362c2c38586c70bee100c2fd86050a5a24ac631892d0c66314432c86e306220c4c21684c114d21e9403c84390fbe247c28a85cf096a11ac2ca8acf07520e2c165804f07b133d6585830f1429326e1bd85788a6f155c13385370ff6355a29dc6331a1914de40f86550c661bec49944c384ce155c6ab87f70ff62cfc32d8863123624843ce883d0d961b1429784c30a6e14ec32f847f14da041c1aa4c8b8d0a2492624c29b03e224c42e7892b0c0a155c2ea88bf10c6248448c8d570fee1fec523881f1892319e37e8932989318cc34d8322955f07c4498859d16a62abc2ea85cf117e24ac2ab86050e0e1bf44998bd70c661a6c3718849109a2a5c3a38cf4955f16745a98927058a07c4498892310ca247c1ce8c49024a04d409e8139125201dc2498435155e13ac0c785470fce1fa45068a110b5219743634c498b3a2d4c493891f1abe0e7416281f11262036438386fd006e24a44998493086a18cc34d83bf1892341a5a9c4a7058a07c4498892310ca1c1c37e8929017e24cc1d385d5117e13ac6874b0782f6060c48e4a3f851a06cc15f453d886a15120f8c6f512661c0c48c8b0711f60c3c38081f11252227416988bf04ce14f405481311ae114f651f81f1113a0b4c45f87031232099c58388fb05021bd4499830f0e021a4c29e83ab0d2a24a443289250892295424483a70a02326c539862d0b76063c14f87870e4e34f40e34b079aca07c229ecd47125224cc4938bd70926354c45f8267075621941d28863123624841878c670a7a1e144968a1b031e16fc3168a738dd2293c6b54a3f83e21bd44998703123235543818919147e34a40f886950d261bd438089290d02359413381bf123e24cc431892111f60a046a8812b02663494583881f109635dc4968b53125605c4645862d0b7e063c539829e9aef11ac3198d8b18a219745114d2587360e8c49686331a49354614082671aa20d5c496879d07462c1a694cd7703e13176628865d0b4928fe0f88703123228fc1338d76947f247c49387010dea2f5c4328c5d075228fc1cd893303e21c0c48c8d291aab0c3c6a3cd6511f534f60b88d549a531bd4499870312321c044948863123624846338a3708fa197c6d086e6947f1bd449981f10d261c0c48c87011252249444e82cb11f60c3c51f87851436063c64d85bb0c5a360c3744c9b83e21a542b48d3d156928fe37a89330e0624640f887011252227416588fb061e28fa62ec6f512661c040f886950d261c0c48c8929113a0b4c16588bf11f6099c1878b07147f1e7451f4b07861e099c5c287850ff6201c50d8b07031e24b42de8563125605c462e4c678f3a1fac40f884b06ae1ba4574812b026618dc31886a514d2314c61984030a7d1e263c487850f76212c6bd429d86b2297c2a240bf891a122c14e867d024202fa610c39d0b5529461d484a3074d292e6318d790b211d8604b80da8dbf112423141f19a8e07c2236c6a31b4907c6380870312321bd4499892910c6246c4908bbb1a5207c448f85cf0b921754495892d117e155c319826708da142428286df087635cc32c839f1ac61ebc3aec5f91935) (ReplayFast.packedGroup 6 0x7c449885cb0ba224b449586050e0e24a4529c43509d6294a6d4c5d1159d35762e586331259322e19988fb05021e6c5088777051222fc14c889d05a607c4498886312362484492868509661a5c2e8892b02d6181438c88c4976f1a6c5db4bd78d3e1b1a5cbc4e70c161b2a40bc6c70d8a100c2708b7c8513227414482d112321a54347869304ce205a572c29f0383070414c4817866623ec14081f11262218c48d892115ca0d441ac830b061e0c3449986fb125210d409987df0e76181430585fb12561f24270869f0d8e210c41f877f0e920a645cb881695cb0ccc47d82810f361e7c3bb87491ace0a644958165172e218c48d871515c92e5e0b0833311f6063c0cc892d0ac6318c2dd85f70c5a1952572c79d170a1e643c0833311f6218c4908a1b06160c3439980390399205e140883710861e043d1875f05460d640e680a9024a205a3efc65b172a2e5c41384e109ce1a743d18bd48513322c44e8bd7125207c449884eb051224ac19988fb086a18145ca826712321bf4499869b15c90a260f889310fbe249c2538bd7125213ac34b833311f6218c48d89210b8624b414489190dfa35744994a538d361b0c5298af29abb18cc34d84350d8e341441b883f0bf6182c523874918a21b8c6b5831f04d23102144cbd712521f7c49384a70d2e10d419988fb0b8624b40cc81f1126213ac431891b1242099c5ca85fb0c160a2457b86c70cba1a7c5ea87990f3a1e045068b85053e0a8c4f581cd020e00e45344bd586a20d6469a830b026629a2144c267033220dc421883f0f021e8c3af874906b234d40e68d65024a04cc01b873301b20a245ea4bd78fbe249c253833311f61c1c37d891912662e344968d431b5224aa572c2811a051f7e0df83ab0666219423583a515ca24b46ae892b1b522b944968333075606fc432846b074a35746af892b03e224c44948493124a181421a8bd70dfa246413387df172a196c32e84df103a118454b8c9a97af24a4572892d06660eac0df886508d60e946ae892b086a07c44988605092624cc5eb869b160d36a638386fb123224cc19988fb03e224c46d0c69b0c0a099c3628a13164d357634185c30ac6350c2de8cfb0966001c0a88c1c9a87170c5674ae59abe07c44988d5d12320ccc47d8199073a36b46d489330df624a424988631236248421a8267172a182c2fd8da10d8e2b9441b86631a85368621a8493073a197432f85a91ae6202c3dc8da0989318cc6244dad83e224c46d489330df613ac4944da99aba246419988fb171b0c3c5c6863304ce29ea6aec1f112621c1c49484eb0e0e1bf4494849308d607c4498893317ae1a6c21a8d5c9b4f1a142314da5806e036a6d1ca110f9d36861ce843516ae18d401c8d9f0f9b1f3429f4d9f8a16140c5344d9989d62e526c8c25f172936363168d069b17137c231474b8e960a626c4c6051af92e565ca86ca9b0b17fc5be4d83812e0f4a199cc8b06652bfe0b8858115fe34226c0c38708c135e6188831314d135de1bd84669acb18d432c4d638baa34a269ec5fb1a79355612d8ae714d234f634e86c49a5312bc34b4d258c6e18c45344a5994b21b1a687c01b00420792535c25b14d5327e2e8817f03c131ee21a8af295c7172c2df45378dde146e126834a86670ccc44e44c38c0a2e5a251c4a30baa1a5a1d6c60515c62c2a199c1f112620b2c26187070df612e448c89330d2e1a6c29b851b0596130c383891909721a5c29b891f03e224c437d89330d360ccc431891b12420eb4496839d0c66303c49585d1117e099c68685fb18f6182c6878be918b61b8c3318c9e9a1f00e421c87c3189e196263dc6330622065c624cc51148a16aa607c605171e033c58543ad89861bec49982cb0e0e246425c86970a6e247c0f889310d360ccc431891b1242170c2e5892b117e18141338b0b1a1a2e5c41b883d0c6e18c421c842f167e291c3fd8be9174a0c4c534844708fa0eb46ab44c39abe130a5c0c39d0c6a35ca3e1c39d077d130e165869709861f0c0f8870b1aaa24925a9c0bb16f2123433e86f105711f0e05d82cb1246219437e80bf16a616d415d82bd051e0a341b08bcb123a00fc06c44c385961a5c494833303e224c4261892d0b92170c2e5891f125622fc21a86050f861f7a583c4eb11bf1b0c52b853e8fbf24a421a892703e224c4431891b12421b146828b97106e20fc420822d04ce291c3a487ef12321bf44998bd715d214f429f810109ce138460747c383e224c4302865d0d3624cc37e891904ce358c32d44c3924e0b2c34b892903e224c43e1865d0cbe1a6c34e89330dfa24643ef891f0b9e175449588bf0c0a358c26147df8fbe24923e6c7cd08f91f7e1ce843505960ccc0f8893111be13ac3ef86ca91bf0e7421a89330dfa2464165869706660a6c0f8893110c624842fb86050c16183449588df0ba22c1c45f82671a1e35cc2cc863506f634a45c083ba8f870b2c34b8929066607c449887c3123e10d4692891909d61b1c42087ef0262151a572c6c70fbf20dc41e8841167e1edc3f78481077e151c05480371a791f0e0f889311892173c2ea892b117e18143628a5309850ed624482bb049204841a5433383e224c4199834d113a35943e189290df624cc1da866d0ce21a0c346892b0c0a2c2c41b8843141a1d7c3ef839b157a24b4572818f035e22fc1338b2f82e2)) (q (ReplayFast.packedGroup 6 0x29bc3294a5789d604c452b4e0f88ca118c1bd84df0af21ff43654e0d88ca118c20783969c1700c401982ba94af151c52b86ca9c13078458e827c9c0f06ac1a282b69c0b0e7421a8805101628443dc86c51a7a205c1dd860b0f520e026a7c65d0cbe16a46a784809c0718146848de69c03078400c81e697270a345c94dff84ee01046fec17d03d12d9e1468b669bf719e42334ce999d212026dcc60d1615305604e8db894830e8c60a8a41090d352e3198d4a9bf30c4431d86e49bef17dc32b4047808e06040f44df5863231926f9c6051a1937c64a0826111d937be47b86f511f137b64a3826111e5319e3028c671bcd37ae146828f0fc537a649f87031365309e61389c89bcf18145894de595c206f26f1c69b0a12378c683864f0c9a237a6f1c849109e28443f786c30ca214fa6f0c6050d3637826efcddf0d2d37866ee86c29ac71a146b14ddf896a1c2a6eec633106e28345824d598a1218cc582880b100e1eec4258d5908fd376e1438319054d375e2ea804d03d117a6619864f0bd1089e099834f05ba051c11387169b73045c0614533907e1d2441b8a470c662bcc29986e2978f0a340d982ba963316d41d34a65851a0dd2295c52b0aa50626002800f03110f1e2e581af17a20f1c3368671163216ec15d82b7006a093408e807714ca02ec02483a503ce12ec6dc4b1d83c202440f24a65878e1a1445543c7835e172c34b8dd7163a0f1c15b82bd0cf600c42de83a50976358c45543c78b961a5c5e381af049a301c2de8035074a0f1c25d81e503ce37745324c07835e376a5e3c1af0b962b8c2dd8bc7074a19ec25d8a64963b375c2e58697035e2f44002800b001e0a3c15d82b7023a2c7457185bb078e158c0f281e7031608fc6034b1d835e028252cc4eb14b1028614782b7049a1bbc15d80a11bb62c743234ddd851a0a2c1af83750a6e05f4033827c9bb719ec2b482b70dde191a6ecc563030205e41ba85bc9baf172c34b84a7093622aa1e3c3c7074937563bb8a11053219843644d5b8516158c2e186830b7a317c2dc81b30d7617ac2f9867f18c6164417880a500420dda199c69b0c0a0ccc31886370d8a130c41b842f0872291c5f486e698b70e7424985091ab619743318c5a9ba7267c30d86211851374635986bd1991334e35b8cd28bff1a742ff86c49b9f138c282854099cb10d429f45598ab233926e6c6330b4d09ee166827b04e62f2c03b8dcb816e0af2543c0b3150d372605d8dc7893a29526e2c0bb01a11c960b987249b8702dc06a4d8596fa2f5e2728bd695ef0a64330828515ee1c6436284e509da36126e0c4e30a0a14fa281c50315752b461638ad09b7f013425882c70176035a6dec2c7016e03626ddc0db0222035a6dccaab01b536de11585470a820214085871e9b6b1d4438f4db3845a08a42d34db182d61c526d7c2991b5b19942be4da38532362e0b587189ac3158c6afc6870b21020603f80810cb524be0f8892e9aa70e8c68c4af58d162bd2670c6310cad337624d869699171a14224849b08c52b9e1868ae709c2139c6aa4c818d3a180c3624ae78d8e1b2c34f8ae698cf1ff45854c4f84d62b9e3058ae6987306540c8871695cb2cfc2414aaf9b161b1a432c19910ca3142495c6e714ee1502492c44909361a146968a55023e118c48fc4cd0a4d219651d82a490c70dec546433399021b92144c65b189e0f020f8c33311f607c44988289123e249445f88651232218c499869b061e2abc2e785c9125624b41338c510c6618146404aaf955e219448c886312660ccc47d8925171a22fa557c86512320ccc47d886312660c3c0f889310d36249445f892d1242210c3628ae50ac62aba572c33311f6218c499886512320c3c0f889310d36249445f892110a21b9431685bb031e286c13387810f322c9a490c2810f461dfc3948ae506a1246e2de85b9031e18b461c8a1a90c7249445f833311f6219448c8289123e07c4498892310c6246c4908c670bee322c49586830b9e1bec49484eb04ce182c2fd828119ba27dc14c816102ca164c2ca8565070a30ac25f89f499bb1e7441e8bd717a9322e63381f10c0a24c2633c33311f60a04432891903e224c449288bf04ce218c48d89210df624a427586cb14c2210c099812b0f461dfc1a8829906163382432cc67124a22fc144891f066623ec0f8893110ca173c2e4892b125a2eb630281990c66155c2d38d611009219644e82d10512219448f49258512247c44e85d505a6219625d8d52875b1a1452d4289913a0a2445f82d307560ccc47d81f112622194431891b1242322c1d686fb0dfa24a448c84351a6a249434284b31b521a5c49585cb19ba24b41d387df175a249c2758a551a5a1b2c0548501106e21043c087ef10ba0d3c2a14bad84b609ac38f872f0aae10d4249839d18e60df401d83bf0f661ed459f8a11175a3552639c57918e60eea6aec69f175a368c3634cdd83e2337449843ad9266357c1d68dad123133762e88aae875b0b4c19988fb03e224c434d886312362484187835106a633742e88d5d12560eb43724cdd824a020c12882810d3636bc3638b0b080636c43ba829902c20784566878510962e943728cab098208b466e4db188061a6c3c08a4714362e943728cab046e130466e4daf850220dc42187810efe286c14c818f02c207826d6c2d31abe249434286971266) (q (ReplayFast.packedGroup 6 0x32243ce883d06b23ace092813113261bec75789a709be2f82644c3e9134622a427c89971db6266c214842b170a27dc7288a0314020a640c7892f120e09fc39b82cb134e0adc3198301149913e61f489a312a621cc20d81710c0a3ad457b8eb305310fa638087030dea264c49e89a70262099c1ac879b0f3a1ddc5c283e913363b6c4cb81711ace2cbc6448299120e063c180827f1de10fa6381893d07c20fa438089930262099c1ac879f0e921e6452386f5134e1a044a98873084e10a43198c590caa196449785f70d663bfc47482f70dae13e4696898f162a341c18883130d461a946194eff8e02264c381893d0262099c1ac879f0e921bd44d386330cb210ec6b58873083605b477b871b18ea1cbc01e4efd82c21c6a0a7c55b029d3bee0ab81b69df32f6c51d8b149def29ec61a83509de33bc415b4ef59a5e196276dc5c31db5322613383510f3e1d243cd8a970eee1e64523895310e6106c0b88c890532199458082850af6141439086070f913bce05484829de30b2c4544eef8ebe2eba615c42907c210ac6154eed81660aea775c30313f93ba601e872f0e3d3b9e099873a9dcb06641524ee394222eda740c2871d013b8624e8a2e9dbf05b40e341cb82e2072a76ec39d131d2a8e0268aa29db7109c21584fe9db30a04187829e98570c041818c2b0de53b5e503857a9dab09740b682129da70b240f04ed1964e284c5854ecf8efe2f12766c77f1acd3b2e4c78d2d13153b265cd86c49493159c5244ec7849a19226f8c6331be223bc762c26118d137c63198df118d23b0e76188ec9be30d341308df11d87387c4734e35939a38d44e14ec18dea269a75fc2811d7b38840b98a0698d318246348e20949305e45244d2999ba34a41d24ebb9c2a388c03b4eb993aa18cc4ee4e779cee2c4a75bc17113993ad63bd89f7140a20f45a34a4d8d3629346624eb3907a19943fd857a9d630b147164eaf8972154a756c781148e34ac755cbbf0dcd3aa612086469d4f0b2c5aa4b6f807a2dbc3954bb383522eca752c6331be53a8e4e7860513b539764a288fd1cba3622750c3db07a617241d44e9f82f63a5411147c582f618943e24e9d84ce234274ac61d1d293a6e1d285c09d33250c49c894d1c3e251a74bc6270c3e004a74ac62500253a0e46888c7119e3a0c46a4e93921e27345c689449cbb0a0472e8b509d2318142c04e8f86022fc2746c28118fe2c9a745c4a709760e92744c3511d0f2a246b34e85929a1bec4a14ba180722e82741ce1f11b53a0618c829e94cf0f9c5334c6b89e213dc6354e7f8a4e019c08a805301a539f6257895a9cf709a412c8c409cf31c543a781a29cef18cc6344e75872621b2451c205114539ce309816f154139c6195820305d1228e35d88a29cdf0a4c3f8421b83f2086a601c5ef18052f4e2288bd29cdb274c187890e9cd7139c3654e699c2a0adc0af82450695399e0b287189ccb0b0c15c4e6396022d425d9c2910ad605dc5d94e61817622da72fccef1ba1397639488009cb71a144d94ca1831e328272cc6bb0bde0bc2678c67919e1395e3458a8d0b21386657a8e05870e12c45464a9d82de2a724b9c00b12e5346e1b68d1a93cb00344f24d178ada345a615c6b90d6a1adc6154db789263812191cca9064535561358d54994732a465145e9883a17a2536ccb914d9140e223850294971a0c5254cb5996a36da6cfc36b1c31351e2108d469a4b108c6924c33883a30ca693c4211b3d30e60158c388b1f1a1c2c74be988422fa24b9c2c712e531062108c40905f2a8c4174d1b8842349a578c68715e11e9e1b587a697f70dbc68d49e5858e27925acc85717f52aa67058aa896732ce45ac40cd811e033258bc4a5162d37662e38dd8972700345c94273858209ca6b2c2591ac9304e13b8c12808f174c02343c785920f1a6ebc2d31bad345e1488d169907158c6414b8988a22e22631c68318c5306e2b48c1a9857248c6154c29933e30a258cc0331631374635d8dd094a300d45284833882620ca411c03510450ea601a83a8874f00d41d34e5586a20d6418281330e3d38de4d380091c6d394e0ab81b89ca3099c0e34e4f83f20ba259dc0a9006e035a11ec043167607a411e81bc9c9b36ec0624e4b811e014a066c0cd0281154602680db07b2154406b4e4989262dfa723c39d0926391621a83ba9c87071c3ab87770531337e66f829897632ec450d4e41896622e264dcc9b08bd38fe50b86ca9c7b0e1c2324e3b89de13cc0094e3981aa119406b808f070e014a71bc9a7002600443e54e3592fe387c4dc45e98ca217a257fc60515fd38ce4d884491379045e17881171a7134662488493116a26f468c89b09aff0e7459f8a0d1afe1202718c28f0fe938be0d78e269c5b0ca4715c28b056d304e0be8c12878b123c1e284889a4f14242828d269673174c59c4b1b8ba62c6a578c3930b322bc42b284f109ee0022713c5c71a812a9e403884b18c109ce55381ab04e6389c00c81e09c5318247108a9915e5292e2b185b918be0f9c2f58a4a874b00d41d24e2780d201445534e25963a01440f24e23851606ac19d82b69a531a146944e2182e618245894e1f8c66316a70ec56b035216ea5c9c00f172533763428cdc886f10dc2a24e1b8aae1dca70cc37d13e9385e2848ae90cbe11f270ac2bb023a0ada709c69b0dc5384622a867e94df) (ReplayFast.packedGroup 6 0x13dc614493d812602640f349238b96170c469490791aa2604474c2c91ac5232e46a89cd059236a2454c5cb0b92231a439c5cb093d1e2626b867e8ef31de414c474d8932256a2f4c9bb191626ba281c6b30dae1a0438644ff98fe0d621fcc54107f21512264c9bf191626ca1f4c30906a5030e14582ba80a3267c02889a301861c044c940c380a2268c34080c307d2266c454898b0853172c1698a5a884f14243c443e9884e0fa470f8977085222a224fc2c90d2d10a606185d509762a8a213c42708523b2a215ca990ca5109617b822488373bd41ab43eb85ee1b5a1f4c0511d82268a1f0c75118e90f361bd8227873a3912099c28b16d903f6099826b06b101ce21d8cbe80d715ec2bc816b1b3d01464cf80c300e624f4167895310e6109c20d8429085601444cd8edb14922b8c2e585b9132e241c0c7866d0cf2181414086fd0d2e269c38384911616264c41b884310821e043bf87ef1d02286c1518a1f0532248c18080a911d205ac179848f0e2a09d41b4898f198204942848c7c80a3030c039893d059e089c4cb86fd134e1a6c0288b0b106e291c64788a900d6264c284898f094e36a2035c0730e0e24f2028c0c300e624f41678227132e174437e89a700d617dc30688e902fe09d42ca81e91b520f3400d80fd00a1089e039893d044e1bf44d342278aae181403983e910e6106c34d8b0b0c66319c75288371a0a05cc5068a47010a36cc6478c51021609b207ec073127a03f4383899281fb109c2148ecb0186387c4c589770966175455140c387d2232a03ac2610c1a3432039c073133601d4687890680eb030c49186a100ea265c30286c510861dfc3d188370f1a0a0c4a9887308362d2c50080fd04d6096c0b5871680eb01cc4cd83e91196109c21585c709fd01ce24f899f0a06030c4918073158a210c3d1807502eb04c41ac40758d7e0fac1f08425132e0fa4465899f0ba21a0c0618923050601cc56288430efe0a640b080750b2618ac10785f7106e1e3435087a301fa127c4a98873083610a4215826b04b61ccc3a681750292051c41482dd05c60c0461584c90de60b242f48a5709222bea03ac0c312460a0c0398ac510861dfc14c88370f1a1a843d180fd093e267c4a98873083610a421586730de60c0437d835306a2089c4c94073893e10944cf80c3069a01cc4cf849f0a06030c49182830d421b14421877f05320584212899707d2232c4cf85d109c2139c4c5807512ee0d262578d1280eb030c49186a10d8a20dc3c6828310861e8c07e883f0e92254c439841b086a2c445368a6b1a0901ce4cb83e91196174434189230d42254c213841b00ea01cc214842b0bee1834474817f0b2a164c2aa86730de60d2437d82c9132636a44c58d2d1ac612cc1c9898f12ee38941ce8db716c914c61ce847c884b267c24f84250a071bec4c944259152030c49186a10c0a1b1441f87491622155c41e87fb0af20dec42188370f1a0a0c3d180fd10821fbc59f83e91196254c439842708361094214880312ee10d41be898b0cb6341469684b304b618bc4c7846114d2137c281449f8186248c4d38309192e14c460840c39e06269c5e88301061e241c14589a71a1e266c31983e91196030c4cb8605161620dc4cf8a0d0592339c58240c3934e343c4cd8633069a1afc1f488cb01862c2c41b899f05921a0c2e88da90572377c3858491093e02a44bb8d7f131d030e1a683e9119617dc30688e902fe313c2ca80c3069a1afc38540c38d7e0fa4465807307c2267c16486831b520ae46ef84b90956127c06180050729313e1f488cb0ba2267a5e8cf03134e1a6c1f488cb17a23044628899b1a1e241c67a8bb10c0a063c62789969a1f29244cf4c1190a21e8c1a94bd19e0614c2524c3e9119606bc2e58bd08a63292448389a70d360fa44658c110c0a14c44cb8be1106e291c628899b035e313e2e38bd098231a6c1f488cb084e10ac5858837148e31444cd81af15c6267a298c4df024a269c4a988730836182c608812b026614c42708c4f1a4a31e41a84c11884a10a44c9899f1d5e22a2524c125134e1a6c1f488cb00ea0f8414d8f0d1326267c78486c50d8e17dc302860d09be265c4748c1102fe1a0c2e88edb14921a5425a84ab0b2a06f468783949e131a6c41b88430f02291c3d1877f14361b945938a01046e09ac7844f0d869a1afc785c52d0e153c16253848c985730ac4834f03885610a439b8f031e0a267a784c95310e6106c1a9885d143603fc783c1450e2d3c1621584290e6e241c61583530df604c44c94f03920e1e643cd87810eee28445008c2b1a7a254c439841b1436051438c899f0df6264c40b869f172e2df21f4c3e9133d3c065088bb89dff2df4778ce671dbb255c14c4eb38c1613b43654db58c1a1b120d1cdb5034535366a68bda9913111423f44f9896611821f4c3e91346322449e86fd134e1c1c4c984eb17c220dc523869b084e10a427c89971db6266c3198d071d9532261f489a312a621cc20d826719123acc4d386fb132613ac098835914c21e6c2fd860b14222f5c7338b7c9d673acc40384f9132e3b6c4cd8267069a0fa44d186d9171a18cc62c870b120e2934497828b060222a476d899b09720b2c15b8acf0572063c2e780bb0b563b744bb4eb384ce0fa44d1842508521e7441e83591d6622a2644c26707d2268c21284291152))))) (q (q (q (ReplayFast.packedGroup 6 0x19f45328b7887d32a241f440ad815a3e5c6154d7b86f63912615c0ad13b924ae0a285a88c7705dc0ef826f04ee01da056c0ad096618ec4d547bb97d2323a3a0c5d1171e270a31dc0ad096635ec4d784b30976129c7ca86399c3e25e22d6c1131e5a0d2a241cdf1137111f60d581de815b02b44e342ed8e2a1d3c0cf410d948e0432056c0ad1291043659f8a0d08fa197c33186e7185616a2056cd7b092226744b4888b13aa26c4542849d13063e5405680a9073a14242418a3710960432056c9b1093a3e546bd89d5150a260c4458969133a3de4248829b015a0bb449740ad826214241ce86a7061231c4141892b10a2213c42684e909c61e8c3c987bb0fde1d1c1aa82df090611f421b80dd0cc602b2176c509073a0a2c6e7884f109a1eec3a3847d0cc60e74163863a815b02b439f87410f4a0bb431c82290b59373e163828b1b9e0c0415c4dcf8a120e743738e170cba1f4c3a3863b8b52063c15d410d826214241ce84830fae2cfc3f38dcf086e15041fc810d06263e72086c6e70dd21a8c31d8a6901e604327cec31114d211b431c8d0696532ca4068483586ee20d27cdc6a30d4a35e275acd0f1d6a0af236dc65d0db6169a7ccc4b3127d3e5e25989b49f2b26f425989a89f2709741a887990f36291c3bb8b0114413e4614582e9056e394e1218e529f1f07fc2fa4f8d8a16120a790c02f1e413e2e3118cce94b304c452c4f8984ba0d6221bc12f086d3e1e1328c749f0b049c096871e9f070bdc6574f81948e2cfc1b68e1712b13dfe12e81749af712447bc81af058e301c4e3894913ba3dfc24e84b1137a260c28481310a7a1f9c59f8a4718e224bc14580c3056e02a41808d7a9eff301c4d84ea98b7a16fc2b48ea8980f0b1c0d78e8b0b96301a7bccf151ef212cc49f84b3136a12cc4d584910966233425d8f75935225e428481311ee93df642888490efe2a5c6d74f7b998e2a265448a029497170c5254f79938e277478a89bd0a12252446b8491026226c42588f7513053dde4fe8a3118e13dd67b987a10fde14f27b9c26706b13c562538f14997705b45018a8919753dc63578d9a9e6315ac79843d5803200841ea4f6f85be03b41a94ebb817612746e48d9706e92ce6338867b035e2ce475d4f6d9b9223327a7c00900263d3a7b5c6b50d6e004a0d1c02b03453da621683ba9b4b1a2c6d24f1d858e06bc78e8e2714ca0aea7b3c2c7035e0af213dc1af04f50166307805904293d9679280769ec706bc13d81e69ec319f47074f5f9b661fd40d982b69b4b0e4c2324b579b4a2d5a7aec393030623927adc139026a01da7acc04b01b13d5e232801b1c193d5605d8ade9a1318146844f53830205e43fa4ad58d0e05fc56a4f518c4a18746144f4f802220227a6c0d501b602e402480769e970c2c12d83509e93002400880130fa93d167a288269e8f210c7a2c7a302e93d0e31e800110313d0613387270e92071c6508f1e9a83170c6a04f3f8c5a3c7a79ec0490276036a79dc2c705763a9c6d94f398c823c3a575cc1304ee2bac3fa4f378c46166203ec07d03993cd635b8e7c9e671a2c2cc86250c3a30a42778b229e6306cc2de4f2f9c160d1c4d34adb834e2b6a796c06902813cae4b18e7c9e5310d452b4a5f94be0d6274ac61f1d293c9e4d4849312f13c9601f80da9e47382c1a382b7057206d405b80769e43012c03b4d0b9a161b1278fc2671ad53c7602182c7035e0af415d8f031452034259cc5c716713a9e02180d68a9712e478e80bb0592128c24f83a716f2123433e854b1d4e076c06c4f1d835e21cc3388ea69e37172c2ea83a6980f16f42df867b056e09346034f198b960b245dd4f178dbe26f278ac49d13613c4605d86851e223372789c3ad13513c462248dc91b2e16d45328ea69e1f170441185ba9e1b18fc2b485c09e13187c6144f038cf606bc2de8e0114c93bd62fb860d0b2605fc47a4edb8d6a258a765c5c70ac62cb475d867e9d830cfc14582be9d7706bc5328e269d6b06ac03b4eaf8d6e39f42cb4a65851e2992750c0090022004c3ee4e9f8022002400980149d2f189c74acadd002200243ea4e858012061273ec393071a0fcc008801306e538ee008801300121f6a718c5670cfd38961c686250b29179614585e49bef3ad414c4ddf871211826dbc6b9051619fa6d9c28d1c6135fe2e2856315ea374c22584f112b5343e0188033057932fe4c385d511b5313e6278e8498fb158c0bf8596989f1c1c37e89ca9857063c18082bc970730ac5c189de98571bd437d89c8982326d437a89b297bb37dc6314bd986f63a825e8c4f718792f2e0fe821e979302a452a4b6d97922f7445d4b6589be150a5a5c67908b61662595c29300292bee33c85f70b252bc61c38cf11cf91d36224874c80a3014475d4a9f80a22a7a56ec0511d2d2aae0288e949553014471d4aa380a23a7a535c05115e109ee028827a817f014405f4a5b80a22caa004c05100110046028801092cf01444b3497380a225ca138c05104e1279602889e480270144009496f80a225ba524c051179528a60288aaa868f01441a349a780a22b724d1c0511551267e0288a28865b0144196407780a201da1c8c6250721266e1c784608723060c1c88594932f01445ec801100120fcc65b499398261fd24c7cdd91699262e03c8c7492ef158c1c6867f0d761af4614495389e2) (ReplayFast.packedGroup 6 0x35a440c8510f2603ce07982de8ed70b1c06b4047858e013405d80d905720af433e8a890356122459b80468b5f00c4019806d00de343c061834a853b210c5f0414f8d0a26aa07bc70b01ee23444a1870d059602b434082670d2e053c2e485cf138a270c3198fbd02e231a449488ef0d6631fa0a7c0f711a2250c38680ad05961a0434b888110fe25744c8897d029e26dc14e8d43138605c47bd89290d6626ac2d788ef05ee2bcc1808cc50f321e6c5238777152e0a646468665050a2c042be850f1b3d16be145817104ce18245d182b9056e02cc0c785af165e2d043ab81eb0ed63b525d1c26706020cec19e8cc51dee3e4c03b879b0c6e144c03c87771dba1c7a579c28b05963eb2491c6610cba3b5a14ec97d11a20b2c34082670d2e27142ed8633073a3ef4494828b13560a74477865182da3bdc18082b7031e39442d6c7590b550a7635982f70c4632bc57784f109ee192474f81ff0aca17d20a7c70d059602b434b80bf0b5a0e9a07bc0f70e15043659f8ef3021903de14e88c10e1a0b2c05686810d2e194479689410a12248c6a185c9128a24e41d2849301ee24645d18af30da2053a5d1c84f0fde33945b8c0f50a792bce69f86a70a12321c6528c650dc60c043188ba305961a5c2e48939092621a4433893512760ae415b80a9016602dc0da81b30b5e1f8c03b867f00f200fc22280db08fe049459f87e71f4d053e14186a7086a05c443389351276137c27884f70d9e339453c8c3d0fce1fac31686370c6215a43c68a470f6e17d42e08c8703d6063c171814f0e2a037c6cf8fb90e6503de796894105961a0434b85c91272124c6a1894502e2142457986d101ee189c30f8b65952a30f2579c6b3051605c407b82f715e61b5a07bc43511c2330c304865b104e20943b887ef042a339407b853c95e713c427b8c3d10622fc47b882ef067a113459e4923853a02b438686511e5a250428482cb0d021a5c460894707f6173c4a281710aae248c48c86a70506323c4248a970e7215f42228a629247251c2ab88c102e20a2c3598b710fee2c4c710857d0bee23841bd82f715de1b5c32484f109ee30f44188a8d0be9194614e893e87f70e9c74c80bf12810a76385870d05960fec1d680ad1e5a0a7446785090ca222a4249892303e20c24632884f0fde04c429e4923815a1c3479688cf0a120b2c1d688a90926248c42b88c90d0a0a2c35981310a7a1f9c3f987e9167e291c3d18a9700d60c0415b82b90b5e02a4644867e80d71ba437383550c621974352864d00d5194638683fb053a02b479688cf10ae230c16583ad05363a0c46a85cf0c66234c32881f10d4e0c241418c6510a221343c9874705ba2c14117814b05d9194646a870d05960eb40568f2d1d06173c4698557119e142414586b316e21e643f387f7103604c471088bb05ee2bbc7c88301067a0d54790865115e615e42168bd88ca317dc3288b650a05262e2b48f8e853b02b438682cb07f63cb44c58d43053a07c41848f9b137205c47bd429d8e1a0fec0568f2d131602b43868f2d0596350c1d685c91eea14241458267053a05c409883591f561e741808b85056e063c597429d92fe124c14e4fad856e0ae417585af016602dc51a80e89eeb263443d8959137225ec0b88267086a3ebc0988801104e0d6438d8c8d0cb2196c3cd80390c6e181c3bb8c411dba31d47d54b718c6628345238b0516e22c524c5c98b03e20c247ba8f9b98ca21443d18cc69eeb3ef44dd498b85960eb47ba85cf1f360a2c4c54fab86a61e643cd8a470eee2c0414c498b8a120b2c1338fad110e25944cc8eb702623eac1ac871b10a21e6c01b877701b636ec77882990282262c5804fad8c663eb40b88a3106020adc0c78e510eb22c12518cb15146233127d6c63304ce265444189611f593e6e35982cb137626e40b882670c6631a44768c7f85ee3e441808a7b18fe33127bacf9b1ee90a7621a813105393e6e7cd898110de25d44a782670c663eb609883590f321e6c3cf8a470eee1d2458a8ef10cb210ec63a4f9b8a12124c70f81311f562c627bac9bb12f6099c3198f451e3d3cb634282cb1e223cb21fdc8cd1f622334056870d05960fec34086970b5a0b2c34086970b923c9c7ba4b198fe614f22d6c5c9059602b405d80bf1632035415e80c30b590fee7dd89af135221dc4aa89890c66099c7d6882710a2195432c8b151a0e10ec1fd8f9a9f7b099c62c4fbb85963e8a05fc2cb017602fa7d7c77f0f463eba5e8cf7108c613c45e84fb980720f027dbc4db08a93ed65db8d7f9f52210a108c50912d226745748b010d461a9414c8b7d15fa0fe46bf8493130501563b187770ed609740b68f9314420c4463a828500aa08427d9c62d0dd13ec64d98fad10862eda7d7c98d10f625647c345b7851602ec15f8a55089216dc70b4fad8efe1e8c4c4887712aa3e1a7d5c77f0f46221c4b289991f0d3ea63d1877f1f0f3bc412b8f8506a63e1c1ac4fa787f2279c5344fa3817602fc7d080d71f460e9a1dac0bb08922a241da82b89f4b1acc344828b017611240618e0b196e056c70b4fa3808a29927d0c0bb01ae035404789a29f3f142423f4f2d81763cb2771cee310913e762be8f97850a0ffc3d34f7982e2280a796ca5508920e9c244846308ca13341e18527022a034a70bc6b30d1219fa6e7c68b1c7930ae132871e9513)) (q (ReplayFast.packedGroup 6 0x3eac46e816102e2243c3118c6286af23fc42f83530f361ddc77887630f321e344828fa910a21124342859d06ae14046968bd3074e361c3f88143131a2f7c0f886a7050632ec16e86e51bf233325efc2911c2d26362b68c6b08c50a7609884eb13190846035829d0422235c61689db137a14243c3421191ae03344f7829d00d6244c187813112420d4c5d887f310a21e6c01581990eee25a44de89d51de2084214ec06b13de03345ef88d7089230b414e89db061e1e1c49084210a0a14344218be109ce25a444589cf1aaa3a2214ec68b061e118c26f829d13b530b642f88ff120a3ed448a4bdf91ae2f7c0358913061e04c41a9879b0eee2bf45004bdf819a27bc2248da500d61a24489830f05ae04c41a987990f0234ac0548e3893df27bc49f4b198b86158c0a08c5f0c36318a07bc63301ed1b6e36d8b18884f109c42e49ef93de23325d0cd2508da1b925a8c2810f02289c76c819d08d927be4d880cd10723ec44f785010a1226a418789fd0f3e1d243cd87770f321e046958bdb1db2359c05489af031e26b45ef85c30ac625e479f85ba93df0c3c09889fd0f321e6c52380bf0eee2c044d782670d020c3c5108e891f5623ac4d6816118a9046608c80e886af099c3198c7906ad1b6e36d89ef0cc22d424f7c63318a21b6c52289ee973b10b45ce4a3b8d4e3a0451d86e688a70a4c2294787861e24844288ba48db71e1442587870e8e066436d8c5097171a9c18782810906331c7bd8c3b0c621e640b287810f1a329c1528c2f05b928e651c86e88f9f1f3c43d4b1997b618cc3c2884b0dd128560cc8b048817102c01083d6853b248414e40cd819a12cc4e380cd0966252406684b311ae01ac24880cd096612742588a1512252afe1338d6d0a7928564c189bd061e14240988921163103364d580cd127d0e562078394819b233403589b10976129c24880cd061e2422066c90912aa26244d489790a1227f43cc87a10f022cfc52387ef0cce2c0421b80cc825704ac773498d942a2f82152c02900560a9241cc06b1211200e00f83968f9f00a421388388e1b28844704483986a30b20a0c5bd0b72054467c40cd98720a7a05fc781148e398a056c30f061223ea035c0ad00d6272c24180bf0e1a3c644ec86851d06270416383ad037e32fc21a839d092636a46b18141006e010c06683bf1c1a03543d984450c9b02a4668414180d6272c4a680ad090602fc3868f1913b21a1474189c1058e0eb40988da913a6155c0df8cbf073a124c6b180d701b636ec05480b30282022c04a880302c20754483867d088a0adc24083010fae1f3c3e987a3152e1d1c1aa8b130c9a1692483ce0d00421192401c1df031e069c62587cb1016008c3dc8d7a817f01ac46d8483129a272c4d28971112602b438682cb075a02fc6a18f110b92274c4e0898702e2124c133813106b21e6c3d08777152e1fbc7788c8d13ce27a45be40bf80d61c3424182cb075a272c4a688db1126276409880bf0756173c4e982670aae05c41ac879b0eee2a5c14c8f9d162502fe035894d1396276405689711126261c1d380bf0ed627023e8cced1a4d1dae1ce84930262099c21a83590f3a1e7c3d087b70e921fbc5d08d6b0cb6359429e89e90bc6349a3a0c4810fa23912386c06b13b9120e03589b4884b158c14681b302f6057c2e081f703fa191a1fdc6871f1503de5068a470b4e1974647409782820362035c0f7015a1c34035893f1e320b1c6b183fa80d702b407b870d1e320b1c2d7806b138a3a0c4db8097009201344be89ab075a076c3a088071096325c494828b00a1025e05680f70e1a3c640358e83136e0b1c6d489c3138a26ac1d68d6312fa1c2c3a08df1100e212c64b892913ca025c00a80b301ad025e6dd842480d703dc163870d0b5e02b46d4806b0086012402683a7017e025c34283ad03b6077424180b3016e01dc7068e230cf219f4734837689072afc15d828f1dad025e056870d01ee01ac02683a7017e200a035c0f7058e1c342d780ad1b5201ac04b8d631d0638d4385876b016602dc2418493130237c42128ef70f2d120e1638da91ac638d44dd84831e5a1096319855702fa036c0a080950116304c011818f06f62c144028807152e212c2bc8c970bee10940f84097858e025c1d485511e4d01ae07b82c70e1a16bc0568da9037e3b146b18e831c6a1c2c3b580a9016602dc4c6850900d6356448387db086a04c40d38b670a8a18ec18087f31bda2e2a6acce1f1ab237c43cb818f0c7501ae1638da91ac638d43b580b3016e263428480a90d0a06fc06d812502823bcc4438999120e14f43f387f30fd22cfc52387a3152e11fc638806b088a07c4180846305161acc59e86d505d53bce6ac8df1031e304a4c6ce35058e263443d8959137625ec2418ef31e5b1f7477bc1a70c753bce21a86330aae04c40be80db028201e40458c130046063c1bd8b05100a202c5068a970fde206c2bc853d13d2370432c85f90a1a096c5344ed78fba1e5c70f87da9d8b03dc163870d015a025c1d48ec50aa317542a84ec581ee1c340568097100726a431c89ae812f0b1c6d480bb017e036478d83a70d2e19c433789a30912019c04a80970a4e07a440183e500420e6274fc837176d3a0e1638fa2991318b47874c7f835e171c6ec8ad097e318cc7624bd9808638325d1c04d070e174c1eb4af3805e) (ReplayFast.packedGroup 6 0xa744b4888b026227f45d887990f361e043bb8d2b042302a4224846b0d1228040a284630e2a13c439f80af01f608423e7c98d05020c3c14e8491093a12c43e7899d12d23e544c18427861e109a4c6c06b122524f61c38a8e90731ccc38f8db11db90a7649f806b12120c3c41c829d136521160548dda9073007c4d882d3127a124442289af0c66262c41c893f061e27f43cc8781148e34ac3748b150152140424689a8927b20e449f830f1362007c169893d108a26bc31989fd0f321e045238d2b0dd22c540548501135212344c5cf1b159524f649f830f1312255443b84a7097626a44bc84278a12109c055813113fa2ec43cc87a1148e1fbc57486e9086e1a8c11b8fa68133110c03480991bca24f248fc609086a307a422c5cb177520c60a281a08e1b09846b68b7e8dbb280c4228c708a07108c21086e8890718cc634421b85a6114405a86971e36122a101c26f0435007e00f894311a201ac486830f10fe25744c8820313921a6c219c7871242210c4288b0b17c21b942f1840309820f0e5be8ef113ee1e7466242038786080c00f894311a201ac4868433138a243446889431d3a120c477830f0a063a244e1450391a2188c2e185631632318c57a816102f6060c1d28f7b002a112449482931c2d120e140830f090510ce187887f12ba26445ed87830f021ddc3cc8f868787007c4e34203803e26aa066c6050d861ff46ab401f803e1c2a02ac685191611941c383a71a5a122c08f891e803f080c386843300aa230403588fd13de03341e183191232140c34286b3080e1b744a2846308ca2f4427884f7003e30f236ecda50ac61f8c36dc2930cfd140e02a88c100d623f44a38199019a27bc219870d04060f0c14089410d0a11941bd8503128a05c42ab857d0fee1e0450686dd054611e462645038d0a11941c38e98878723f446083c30d0a2504231846517a21b6c27884f706f6251461e8171003e24647be8c64803f262c149801f0fc50f0e4a08ef9128d080e4f780550e1a10cc03580cd0a0623f418c891906020a0422586750cfa250434288c1131a25140b88a31128e080c230837b10620bdc1e188e10ef6182460548318dae10446018c3c840723f4140844b0cea19f433c88c109be13dc4188c3d0efa1fbc54e89390b921b5417485f304063bec2dd4a9d8a12124c6724a31863224641408675088a1b743ba87f7078620c45d48d7c8dbb155c5068a270dba28524c6c941015a0e9458c8e98815b19e41c385cf015a2bd2281c06b00aa1c344a085090866230447e89ef019a1b6c4a285031232319476688508db7230447e86db128e170c58c83a5070e02b470c4503850205c436d8947010e1dd43fb83c310621184281837b0bee1602418c3c3089a112c33a867d09ee288447088310231021e33c8781148e286c374818f0c5a021a386c9ef0866015403588fd019a1c3418c891908921a144608c8b08ca13c427b8c3d131626344a2801f0fc6029c2938bd2803f0dec3428d870042007c49c8b5d153a23824c6c4491b4a0e1c4c687e28e1b0154460806b019a27bc21984490d0a23f4645846509e213dc61e86af0e1a246435387f10eea359c4a28da5070e258c30d898d052a054c63186db128d263605a8e7f17a51fc63c08a471d562172386cc8b09e213dc61e806b08921a1447e870d0eea262c1408a210fe223824c5c56d17bd1fc634284650db6251c5e88293131a1f8a386c44908ca01ac47e8781186a21744a380a917a2101c24482930a4e1f8c08a801b01a510ce02a894887870bdc38642118a4e12220cac8370d8d02fe249847e80ab01543854087988a3a6a02ac06b00aa22f44f78211019a0f0c4678509117a0c3c42b88c3119204c44fe8bb10f321e6c3d08781148e1ddc3f78d2b15d21ba405586a30d4a08dc50081450e322d645be84e90866150a02ac087042227bc066806b00aa02fc0f886a7061e24844288b8b0dc902fe3598281061e1a1405f813113fa2ec449087990f3600ac0ca81990fe621443c087771a560a646b381610fe2118c26f84f109ee28c44c586231d2928c62868509015e256466f873e93171b9c37485430a821a8c352862d131602ac2498c33129e2594598896093173a844c589ba8fe30bdc359867d0896113408c81ff0fe21b5c6578e968fe3112c27b86d116963d2208cc2e902320bba05fc281061e120c4fe88ed02621e6428480bf1f5623cc0b08b6d16620e9458c4055810e27bc108868500d6242c28487f102623dcc3cd879f0f421d243f78054815b1b44230405584ce1ddc09880ad0d660c2448288ff10be3bc463a8055087623742a182f709be138c27486d716fa17dc67047f1921628c4488890b0a1204c43f84c358f0202fc5df8ee4985b0c3c756408780d603344f78211010e0f0e18784490d0a04c41a987990f0234ac054848b0912322c23284cd0a4e019c08a80d300360f0c029498d803e00845ae44078ad62f7a1abc5cf15e9021e098890511fe217c22486851f52200404380ad06ae243c0b884071222099c1ac879b0eee322c14c8c6b04fe3dc2203c1710aae298c2be4357889236941ab8c6b19150d5e359856512c62f7c737408790be241447f8fa9104e04c41a9879b0f421ddc77883571222099c3f885010a0a143469683a3120635ac21a86310c6e314c5be871f080e00e404347f19f26))) (q (q (ReplayFast.packedGroup 6 0x63c5978757170a1ddc3ce8f869c73081468b88638bea092c0dd43b78f362a5c0b78609076e218c2c043b78f3e1d243ce8b8504ce05bc1db8c33038e229471ac62d031e31125ecc04d17b1386636c830f1cda22f41f0842912210ede304816f0f361e743cf8a97170a1d242c081cf076e196a705c01b01b537ce70f88ac9be3126c2578de5915a387c452402d805a00ac2d446118c2215e26edce61137d02960528fb6980f00240098cb68a07301c43940ff81fe32ac33082a0854b1e043c68a47054a140c7c28751192e31a614386a718d23a0228ac7810c6614546284ad58b8e2b526d8cbff00ed32b63198e210caa273c2fb8cac9717097c5c54047894a011a11ec181047936563458eca80a30a2c0284d6d859635b21fdc17b07f51f1634587c49743140c5d049f1854a27c211fc2c7047d35761468e68987713846ae4b59858e2d6251dc2c11ec50c7e18f8c3a8ab30c6451d40e1893603821b8c3710ab116de24e85b69b1f112475d4d878b8e3c72028ce0b00a118ee006863a9af70b1c7974d6d894e3c425bdc17116f52f461658bd094630bdc518421b894e086a6acc4b11b0d354e24c8d5298fb0b0c7aa4b4b8cde2d2a578c5cf15e1200e2e38c7c8f8b159c3e244298d0a10a2209c413100534c61218efa95ab158c56a49938092077a061c9e5111a0b1c14581af0186014405989929a1f09ac352c12d06b1145637487cf0cc21a94150847b0a2933e613780768b3f267444589690d3620dc4218a47131a314437289cf13aa18b42cf4ced8c6601d25a4c261169236e2672c6331be6099c1f04ce18d3618145858837148e32a441e87fb10861e04372862d0b7631740c78a1b10be2632668c69b0c0a2c2c41b8a471952210c42988a11996226a666c69b0c0a2c2c41b8a471952210c44389651222332e187898c896b12d44f7498d8f461dfc1a8835304d6096c4c643e18c66181434d8b0b18ce3a94682883704d6096c20e8a0d148e305c372802b028a0c3c1f0419f8ea2067a65dc5cb0d2d329e4eb8ed1122132866288a45171d31e67de89cc98eb0c3c7444c7191362e344594c578842315a635c4b911220c04184830f03e22454165828b056e0ae40da81b3016e02cc4cf8f65101d31a616e814b034131761b583710af1315e3c3890498ab099c34d83510f321e6c3ce8a4714222e143728b0b0c5a17dc30288b118a7170c2b18ccb18c501f63cd875700fa0d62527cca9149e32e22d6c02d004e00ac2d681cc989b03fc0414bab896a2eaa1f0c3e1033d1d665828759165d30e61338c56986b134c0754c3384c235a211fc04d035e17340f38f0f0cf60adc11f8bde985734c41aa4c1f8bb61a5a605c4b91a852f7e25b899f01aa036c05b8f2097a312e46d44bc989721c046a189d697770db41b885a49753183429d4b8b82de182473b4b599a1e3cf44d34b198f02291c7408ca10dc915fe1b8836b0afe2582572c5d10c462f92565c60b1a492b1e11a85a69463187c0ff821c93df175424f498b8b9606bc769476f8aca164a385c6270dad167e0d78a4287f31a9428286e6803f007c38540ad85a636a2035c05b0045007e035801f122e25344e589a512e2224c2cf868107f212cc05681bf05a610a407083ad1b5227644e08cbf13a6124c1ce8435026215dc12d826b0ed61c7c41c872f0efa00ec3dc83be8ed734d4055850b15ca1e622bbc43506b21e6c3ce879f0eee1edc3a48a010aee3912056c8db0966245c4a6828104ce02b447c813106b21e6c3bb8d6713a6188c3b589870b9e38623b5c26702620d643ce8b850f321e043cf897111260eac3b7816118c627641d381990ed60a8c5e489c08edf1e3c4ec85c30ac63d02056c8db04ce12cc340891702da1dbc4e9813106b21e743cf8b850f1e27642e185631e82261c0568e3c8edf0a0451089f70f3a1dec502876f0e4e09744d28893165e03f44f086091a6a3d2c0c880630606180476a876503e91e3e0cc8e508e8700e461c459f803e2772041c35106a6286c04182291e0d11de3d1877f06b23bc461543f9936a007e00f870a80af1a6c1878781148e015c42e8477174908f6003823c81f31e3c581405785020c3c3c08a47144e3b642cf86e4803f0fe43448057128601ac486830f10fe25744c8801f0e8612cc1698429131603844e280f9136e25f41ce87cf0eea1e646d489c313930d441a98f4b0106263609388388f9f18cc5068a4718b9078e0bb81a903c51d0e02b89c687f3015c4d5423d8ba20b4c11e405780ae1c2a14eca1f142e2b1a02bc057053a007c03586890e8625041fc84b305a610a44c580f91d311d16344844b1b1d1d0e14e801f093a0fe416980e087f3252402bc70b053a1a2400f806b00ae12cc16984291316038407c8743061e04c44fe8bb10f321e840158a470fde1d142848ae90d461a947d5814507f2124c58a898087f3291c2818f8107f227d23a2c30f13fa1e6452385030f3e1d243cd8777005625644dd897b033a18cc21a86e90cb214341358da9107226e23a1c9111216387c48140f985a612cc04cc04d0baa2e641ec8383013103864c58689089234b452a811f1b29015e4c6830f0f9e26744b4888b137a14240988f7713fa2ec43cc879b0f02291c3a28d2b15d21ba405586a30d4a08dc7d581450e2a1c64399874316fa0384274805701f11f3e3e7898d061e) (ReplayFast.packedGroup 6 0x220c4b08995139a067c4878e1918a221443d1877f0e520d4c5008c4d10b9067e21489cd0db20d3400f8633132a258416981bf0d361a1414d84b50a9625fc4dc839d00ea23c42378c510f9e3124428884d106e063c3c9874716162f8469e85a50c16137c332855f14561cbc49782df05ba1314117819f16f91cbe4f2805118261f5216ac0870422038421482d5199a084404384290db20d3400f8605161620f43db8837148e25944cc8887037e1a1405084b50a9626044dd833308df0c04184846f125d1a5602180da88df0a2c5ac40e1810e084436c834d003e028407088d308de27344ca896111061b641338695121e39b43c38195164e3b4452689b90f36178c305850f0dbb1ddc77f4695932a258444186d9069a007c1658d6d13721a545268cc50c621e643cd8a470eee28445d28b0b0a1e182c77f4695910a0c04184892f05160ae415b80b7016606cc0da86950fa911be46988850d361a141a686d90142167474982cb183e31e461c892f06020a2c5b982b9056e02dc0598e53055235643ea815b036219fc4cf80770d761af421f8aa90a550386043821119ca1b641a680a101c2232442b88c3016223545858837108620f452387b708de38644c6446f9186215c46488590db20d3400f8685059635b464a88cf118e0ccc1808309117e0a2c15c82b7016e02cc0d981b50d2a1f1a199c69b174a1b9419985130a1e18dc327826b17421c7c1be872f00760ef423783c08d2b267c7b24057917a0c3c0ca88cf00ae1e6441b835301ea2f822b8c85f11fe315c219c69b14e50aa633c8675168108461a686d9010e028400f821112120aa42b88433015a2332219c69b061e25544c4887708650aa61a686d90142007c4d682a90ae31c044d942a98422242418782a9135e368446682d31976172c3368ce085532e341f0421192aa262443b86d9069a007c165870113661a6c10889ad17a2302c5d588cd135e35fc4bc42118db20d3400f870113660aa41e3821085530d3436c801f0e0226cc4d782a905ab06fc1f042a98db20d3400f87011366084646680e182e21b72050c4b9003d021e45582a9112e028416a88b701c2226c1878087042222b42b888b315aa2264380826113c222bc50587990a12063c5238fb3148515c610888ad1156038444d830f0e0222bc4558e1f162a229442883870f462b944f08898842322ac070889b061e1a1436c8701115e249410888a5074e10d456a889904c22784505879b0f3e063c3bb874914862804316816117b908463a6838709ee13c43688b1b1e9d021e154889701420b544588211116e15c445988ab0d0a1c04457850908d6038444d830f114e228442987450d2a118c04386cd8eea1e644e44695861e229c450885309ee3d3c2b48131131a2ec4428818f19121ba2108c2d5116e028415488971156038438088af115a1b6444d830f1142214c09889fd17621e643cd87810eee084442e45719156038444d830f114e228438088af0d2a22b42848281061e18cc58a8851109a1ca43a3885d157a02ac239857113e11a56070889b0db21124492839b0c662af440688070e52212c42e8bbf0dd1038634286d913de21cc1648701114a22cc45780e11be50b5605082a9112e22ac342869b05aa22c42e8849f11360c3c0ca88ad084e1e04523805714361b94459818f0c5a290a213c69b0eea20dc5008aaf1616058457d42d581420aa4455868505aa33420cac69b0892322c61684df03290ede41b8aae85ab225c43983e11165028615488971156229c4508853092212ac24d84af115e22b445280a1084e226a050c4af09360e9425588af0d0a1b641648b931be222cc2e581af15c63aa40508e0110110aa61a681bf0d2a2afc45b82a905aa0edc6a18c70876f22c4154889b061e099c74442a991561c0445783b704ce0aa427b84f11e9e186c2b2813106b21e743cf8b850e920d5c4528f1f0c5a18cc62988b285530edc4558701115e2e6c45981311a86099c1ac879f0e921e745c285630b8622743168c530b761b34310861b05522b2a5cdc8ab04ce18cc7a2889d9ad6394432a43b78e0222bc0df88ab0d0a22c45f68b9b04ce3dec44e828b18aa13dc2788f4f1ee204c42248359115a0edc28488991f560bdc7474c55916206fc5f682670e0222bc45588a71142214c0988fa906b220043cd877708c20a641bd8dac973722c40df8bed0e0222bc45388a110a622cc2ab8fa9100220344138d7d0afa0ffc3198c171e3e064c3d34acb946a3d3a55fc69511562afc5cd8e3d159636044524acb98aa229c45088530626099c7d48c1510862f5c5858acb0bee04b401c8efd18c538f64558b9b04ce2afc45986331c7a3434728c8a50bee2bc271ec8b30d36229c45088531aff30e46adc633182b099c68685fb0c163ea441388430cb22f5c21c8d78973706fc4588bed0db92afe34d88a71142214c539c4df1afe1b1a36ec69b1a0618143328b9b16151a5634a88ab0dba2afc45b81bf093612bc1d28c15095622bc24d88ad0a1212bc45283a504ce37c453988b30c5a158c2e185b8982b1b641a6830106120c3c44e889b05161acc2d782b7057230541788d5b1ca52afe45584ab115e229c45088531f691b760df8bed1156126c45684ab115e22c436e889d0a1212bc45284911c7a04c455f4e3d84ce229c450885306020c3c44d828b056e)) (q (ReplayFast.packedGroup 6 0x10bc21c865d0aba1eea081cf7b125d03ce02380f300ae273c4c1805711ae01d436c834d116a007c02384f50d1212b44ce888b12d211bc78b40f380ae273c46b80750db20d3445a801f133a222c4b48301061224bc2ef8fa90516260c08180f30b6e0e9427a84ad0d1228ac4468f310fea2ad423085bd003606d4155899f01a503ce4c189d5074e03cc0ca410389ea12b43448a2b111a2dcc4de80f313aa3d7c15b81b508c2267c70540f3901a2e3a03ec05711ae267444589691f51011e02b899d111625a44ed869b008e244c18780f2808f01f402b89db00ea040c12b83870ba6011c2cf8b49161623d42fb8be4808f015c45a86d9069a007c03a84ad17460b1c44683010612011c49783a905162e1a12bc05713b6273c12b80570a95095e02b88b5058e06fc1808309125e0a2c5c383e113a9040e02b88d700fa276c34d88b50db20d3400f8075095a267444589691f52210c4288b0b0d8e2f5c20184df020636044e741038bfe2bdc4fb879d04ae04b46bc8a69174a040c1a9412d84ca1a9203ec4c500ae276c34d899d111625a403e891301e70a0450087790eea27dc27284ed0f02291c3ce883d143634ac5d286e506a62c2c11b81090bc604b203ec0750aa2131403e805713b61a6c45a86d9069a007c256899d111625a428783a51c5e27542d686c709be15c419e892f140603cc3ba433d858e0d3419e801e8ae31a2c1a6801f095a15c22d6c8371086291c3d1877f1bf20d4c76e8f84867b12b419e45719a7e0f0a079cac505061a6c3c680f28aa3131402b89db0d3626744458969139e1544489828114021de43ba89f709ca13b43c08a470f3a20f450d8d2b174a1b941a985ff046e0424096c12d14d1154602b84c500fa152e4ed8ea30b3e2c2a19ec88d06770cf419d899f1b61143e6e480bb074e06bc79d44c580ae0c0403e8309125e22d4187891305161b641a6801f00ea0f0e2568b58862718cc2d2407d80ae276c4ce888b12d2235c03e82118d363ea4421885116161b1c5eb86e50806178c1e141959b9226f2070c68b051611246e48dab12ee0e9a03ec05700fa260a043c02106e501f602b83110626235c4ed899d111625a41338fa910862c2c69e860b17ae29a401c812d0e3501d64d880578db20d3404380a101c202b407082110d0a0d3436c80870142007c02b807500fa22f446a830f0b86158c38088d90d36109c0ca891b0f02291c1d28a1b1c6a1b9203ec34d0db2007c380834d0db2007c34280a100fa173c1c384c513ae158c5988ad708c213bc279854d19920f6c30e85eb003206140a885ba898b099c2628d8080fb099c36c834d003e01f426289d7122a170c2b1830f164e15243cc8781143621740c780a90b7a28f41d244c589be15c45938a1317c101f636c807d13ae170c2b184c908d60e94287407d8db201f423583a5098a170c2b1850f98be16e40a085eb18c5131662b8267110e25944888ca70f0e2c9c2fd860b0a1e067e36e879a80fb322c13389bb033e242a03ac6d9069a007c34280a105960eb43808bc918162354443899912ca10cc46a869b0db201d46628b490f321e6c479878d1422152c363892f050603ca03ac6d9069a0c04184892f096a152c17f8f9080af021c36c834d003e1c04043821101c21b641a680a100ae236403a8b8d122901d6448859d0db20d3400f868505962eac1d683a7130a37243198267137e31641ce892f0516194447b854b09de13cc6e884c51991015e043821101c21b641a680a100fa015c46188c910b2167436c834d003e1a141658bab075a0e9c4638dc90c66233c03a839d1176052c45f828b0a9613bc2798c990d7613164b1861d089a35145a5414b8c6601d434d83090506325c3e78c4910a220dc3c98b0b1a7a2f8416f82dd0c1613140a5822f0e4501f6043821101c201f462b869b0c66099c5c68c390b5a343447f85710bee2bc460a890280fb1b641a6801f0d0a02841658bab00f9152e515828b096a15442a586431d8e17cc15482b88aa30a2c25a854b0cf2154430e8f8e8aa3112c73e84608a97117c2c2867e896b19d435d86bd1cfa117a16ac25d02da071c3aa8757141a1ddc2d48665053101f62ce83a71b921a6c319826718723ef42d68d0d06020c4449785fb0c160a2c15c82b70166063c72982a908c6137c36388371086284450680f71f5e01f45dd8be8833f1a6c1878b270f321e745238b850dca18b476885f718a503860cf80870db20d3400f80e10e0227420cfc0e1010e084436c834d003e02840cf84290e02275c16a8915069a18cc187888f12da2684169898d101a214455e86e90736140469689bf171e15444c242d58db20d3400f842905a61a1425a854b0b5e1c044c289bf13ae2e3c5f8880711ee212c64b892f1c4627944cf89730d2a203a0cfc0870422038436c834d003e067c3ac874d069a1b6400f826718ea0b523acc6d9069a007c34282cb0e0226844b6888f11b2275c6b68c9518d626fc4c2846f84ce05c41a88fa90f361e744288777170a0a645d781c7160229ec01c82370a2620e20cfc34d010e0844070819f0db2007c237874d8e022362397cc97131a2142237cb8d05ab1c0448a419f8b3a1b641a6801f0d0a028416585af0e02307c46c817104ce18cc7bd87591262063c14582b706762f7a070c08704221b641a680a10d3603840df842905aa) (q (ReplayFast.packedGroup 6 0x1ba432c85a10cbe0424217843916a1053627a823f11ea12b407982910d66159c0a18983111a2674445850f058e069c4de83a502be38bc10089d5133e18cc1ce87cf0fee206c65686590caa0b94216842f0bfa0932081c0570296235c18781031225052e02b88b500ea1b641a6801f095a030c07084f501e6050c023888b12d205b447a823f125e0c243538283198e1e643c68a471606329437285e703e6399c3b140e180ea030c345804702c2015c36c834d116a007c4ed80e1034224bc184814b09be13bc2798be1185220dc2b28a47192e08420a5c1a1125e0c2407081bf00ae276c03a80c30d1622d436c834d003e12b407985670552244c0a589d50b8e109c77a8a47029a33d20a5c05713b6068445a80750db20d3400f84ad018624bc3458983133a25a40a58463073a38ca154c057008e058445a86d9069a0b1c0d38d5c8343038402b89db0d3601d4061868b008e058436c834d116a007c0d082a909be13bc2798be1185220dc2b28a4718a208464ea85c70b263d4410842a9818603840d0805713b61a6c0238161116a1b641a6801f00ea12b4079856705220aa44898b4911ea2ecc0fd89d502be31440c788510e52286a154c057116a01d436c834d003e12b406180f301c206844ed89e504232d2447a41a180ae276c1a686d9008e058445a801f00ea12b4180830f12260b1c1458b8713aa33b447a89e501e613bc2798f5118522d2c2b286bb03fe36942fa82f10fea192404e82b481e71a2c1558a2b0fe9038602b89db133a222c4b488d701c224bc184821081c3015c46b80f313b62674445896904220c3c070891281e7015c4ed899d111625a421940e180ae011c0b688f5130601d4061868b116a1b641a6801f095a26744458969055628ac07087f5074a10946ad89d48187011c0b08057116a1b641a6801f00ea12b44ce888b12d2273c57e817302d6235c47a80c30d1213d451580f301f224bc18481a1122626344288c97194a1b343c0878d04af32cc63441a1925e1a9c4c1888d0db2143c16389bd074a32844ea81af1e7602dc12b804318262ad40ef807704823c3a07cc6b307d503ce34486270c3e2a5461440c380ae011c4e7817311ea2bf446b8983116a1b641a6801f00ea12b44ce888b12d2276c75183e11616275441b883d148e1edc03e89130a1e030c4de892f06120cca03ecccb1085011e07c80f300ae01f44898281061e22d403a86d9069a007c02384f5034223d456a823f13aa24bc64b86a7054b21443d187931edd08fe3598f828343015c03e891304c23a3207cc057139e015c07981bf00fa244c18780f9125e280c1f48775148e053665282a481f3011c359805701e606fc03e8913061e01d436c834d116a007c27a86890a5a26744458a010eea1dec4fb8781148e28143ce8a1b164e3d2c4f0835304d623d40938f850e760bdc3a887e50dae14542fb81a1029a15ea079c07d069a015c16b88d7122601d436c88b5003e12b41878267198a1e643ce8781170a34ac59d81ce80fb015c45a80750db20d3400f804709ea12b43448a2b00fa0b1c0798ddf009a1fd402889cf0ba62b6a028c057116a013403a86d9069a007c27a84ad0d1228ac6ef87f5034e0b1c07c863b11ea22340288bf1076a275411f851b1ebd03e609b8dbc80a3015c45a80750db20d3400f84f5095a1a245158ddf0fea069c6d982c7111a3e944f288f517e227542038e231c2a0144225899f087e14aa079c07d00ae22d403a86d9069a007c02384f5095a1a24515850f074a03cc1558e2f1b661fd44ea81a702f2159c0af81eb02060aa4497828301f2325a154c05700fa011c36c834d116a007c079807509ea12b43448a2b05561fd40bc89830a1e26f41d28e2f13aa0e746d981a70ace057c08187cf10361fdc3b4863303d6050c163888d133a222c35989e5040223d44cf8261042632b432c860f0bfa0b94216824d955a154c0548bfb0a0228e4242410380ae22d403a86d9069a007c18083c281e7011c03e80f300ae273c45a80750db20d3400f84ad0a1e0e944de8983058e13d43448a2b111a040c49786a7194227540d78f3b016e095c0218463156a036c33e85c1133e09345c342578fea3d7c2b5834b049a1702081c057116a01f416380750db20d3400f84ad111a0a2c19d83c281e7015c45a80750db20d3400f8301061224bc14583c280fb015c45a80750db20d3400f804709ea12b403e8d81020601f414d805711ae273c13388b500ea1b641a6801f008e13d425686891456377c3fa8143111625a4662879b0f3a1e8c3bb8b8501e60a64597859d14f608dc73c4103808e0c24497830100ae01f446b80750db20d3445a801f09ea12b44ce888b12d2099c7d486891456377c3fa8db301e6101c51f844b08c20e0c6148205055103ce413880d1002273c36c89d51d7217642ab8abd0cb22e742be407d80ae235c081807d00ae22d403a86d9069a007c02384f5095a1a2451580f305561fd40a1898311ae2674445896901c226f41338cc50f321e6c3ce8a470eee2e1414c81c7039e2c0453d82370072144c38b407d80ae235c36c834d116a007c023807509ea03cc184892f04ce12b43448a2b05561fd407083a5067a26f4188898300fa2034413885104ad0cf60d98f310e8a11842c68d171cf90aae1c9846084af222c4b486d913aa3ae41ce86590626) (ReplayFast.packedGroup 6 0x284469e82a50ac2205a565c2d11d622b7c194828b05e6394c0598b4294bf297c5bf4a73809229cc1478d7a957f22cc4ea852d157e2b2c4e6860515a328144eb4acb89222b445658980957f12445688981157e2734565cd81135d2afe55f8ad1130212444ea852d1596007c37a89d715821754169869695972afc5688981092227542968acb15821c0c4eb4ad193aa124c2f44acb85a2175402689ef0946036c1d4854b027200144174ac18ade235475b8768957f275434289ae933f3adc4cf4aaf886a370454e850909d2151421b81291a4a11b432c40f581ea1512242c13109092ab60bf8f3695533d6c06485a2952712c45d14a8f85f232ba53dc26702e929ce1638889008601243ed834716cd29c62528bc2949b18346c84a058e06281251fc4b10205086610c801d031528f605b80d09473112424e8462944b12c46894a1f93b2011c4a34a1d85be28b43624a138c0a1da2507c6bd0d7638ea505c7030e02281637a801e93cb27544f1c2d3139312cc6d4499f91aa175445982d3075a26ba1a4c5cf069125de5558cce83c71b1c0f186c492e71dfc7784925896626ba48dc6050af11a564a5860d129a1a6c36288430ebe1dfc0b6825f041e219c49a829914020a1438a874f1a161a543198c8491ff2a5c5088b5e91f701342e681e4913b158c5b44517889e121c28b851d003d114622880b50915185e275861690631a9c16f8b0301ba309231dce0d08ca001431d47fd9dc620ea04cc42909661a144f780988c23111c5fd8d9f0c211b9670d8a0f1625179e151829f020e02ba0a3c5ad16061b942f38147185d1f962d683191d022c0c372814518611a9669e8bd71d6629a46aa86a48f772d3c49743e187c20a622e9c1030ba62e8c596817906e91e1e3508b91131a210a3b3ccc50c2b28245ed4187830e0544787440186fe07d43b387aa87e70fcc009800900220dcc1bb845e842b185410a84010b011dbe0e188308ed337dc49186651d911d6633e844515260aea3a8c635032e16aa3a6c03904d20732397c6f50e02192203ac31900e91c8e3538cda8e2f0b2c05d85e48d9b189430e8c3c8d2b23846618ede8cef0b2c44f46519f32227a10bc2eb042e0bc2324c01f113d190e51a8e7c82971aec0a5463b8036152a313c26904b229a230bc60d0d95082e105815e8c0705b414081991c850cae33586710656393a082c31d05be041437345ff808e1c0c44f40e18c5e03821a8cbd706a20d4c0938d548be70a0c50f45d99bf623922dbc5d117c9081610282e88b5f129c05645ad86360b7411986e48b43189430e80108b3f18146fb457d941a1e043198199144911b637186e9045611b22b8c1a70c75154602388f50e0623822a5ce4d01ad14ae0188af28a3706b479c451588ce3b6c79a867e8a271ad46cd450f8ffa160227ac15102a60ada084c10910b9138609d8f5b003d0dbe37986fb0a490576007815d061e0bc21b6c36d06de1202129c30b04a60d4226ec45919e1131616485cb035e2e1c33d85bc898718743b7448f8cee1bca242c4eb16fd11be30289ac88ab189c784443f963a33e40f0443386062ee450989fc884f105431544258d1619cc75744079ade0d4a1a2c1ab068a0afa020c04102fa008a1f5cd2f06a10fa61f4868118850fa64ed868313a1079e337848914a2123a047ca29011e079a1e2c48f078a0e9a1f0c281050623ea060c44f0a3a03021e1c33f056d0ed6494830312190d2e32c85450c5a3032123c5f3048e191219dc3f30675056e007815b0cfe135422a433d82b6003c708433b8022301a199cf5111e90c462f585f3043d0c3e26c8a70841317cc104430999521a6c4d041a5834a057a172c95702d20a6215ac00b00062022154c1a70fe9024e25785cf009f0e1c1eb83d10126013c00c8d12854b1a6c5c8424d880e093212bcd43074d093670b821185260dd2060c48f018213720f1c4e10343185c30187c8829b1af433f414b8d7a39f2070c55d0b49030e2268e0c80fb09ac21c84c280eb291c3c086a71d562be2028c25d0e35011e023816100ae22d436c834d003e01d4256888d018601f434484f51456377c3fa80e111ae013408189cf02e6014447a8913061e052c497814d13aa17340f18ac104a2267c59387990f02287457c414d80ae1b6445a8075018601f4023834d003e12b427a8ddf0d1228ac3fa80e111ae058408189cf00a205cc47a8913061e052c497899d111625a4397414b869a007c25684f51bbe1a2451587f5133a222c4b48bb301f227542fb8add0aae263422588011935038657e816d070e0fec47a407d8186011c0b08057116a1b641a6801f00ea12b44ce888b12d2276c07088d7009a040c4e78ea307c22c2c4ea807d0b9a2b4448941038ba6344a070c0c3008e058402b88b50db20d3400f8075095a2bf40b6838711ea2a3c79940c380ae030c070814b11ae040c49783090d4e0a0c0a68ad513aa0a9464b414d80ae01d406180e10296235c45a86d9069a007c25684f501e6159c08182a9122624bc1848143111625a447a89e304c21e6462c87810f1a291c65282568207015c0a588d7018622d403a86d9069a007c25680e109ea03cc2b38983008e05844ce888b12d208fc14888f504c2040c0a689131416063c68b815f0402191c0d089d50b8e38720d0cb270f321e04695879f0e92291c31987cf18a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4468031005e2ae400a8a0511221a6c3028b0690330afc44a888d00da00d4017800d000600c400586330332215455c87fd002a149c43885cf097622142468c1710fa201c284884b1c261c0c44843d780de0f9c32383e5006a00cc00685bf00aa0f5c43882b50ffb2254446806d006a00bc00680030062002c55c80150a4e387c782887c87af01bc1f38647006a00cc2df8055112a0f5c44282bf0332305c4028a97111a1c0c6c4889087af00d4446802f001a0e141eb84bb05691f6e21c86588dbb01bc0368065005e00c45408855095a2a422f4c035006600c45cf42bf857e218400687db0066003401882bd06c22fe415a42bf857e003400580030bd10afe006800300161f2c15f858d8dea223215fc891057e21a436e8861006600c440c82bd06020cd444a887d005e00c42c680d1001a000c005813d0ffa005240cc861001a1f6e16182b4857f003415a8891057e2184019800d000600c40058047111a1f2c16582bd06021bec00a8bb9108600bc01887a316511b760068003001620b436e8860857f2184037806d00ca0afc58446dd806a00346e482b4857f00c40198ec1112a0034005800305160afc19485e9808e1f8a2c6c00d056915d60068003001620b22b0c0e117d1148e4908cc510861e6c27dcbd71a7a3acc36e447582e60e56309876883471c647c2405580aa27520a3c78d148e1dfc0a38a02831b1a846da405580aa271438386fb143d020e09a8a3c80c7013405d8a710b463d6a02ac06309be26644b288871166063446a89d50346015448882cb072a275c04189cd0d0613ec34b85cf130210d452688f31596251c1338475172913ee459892513a901560c688d500aa251c133806309be26644b28887072a275c0988a6108eb17ec3058a7b0f361ddc5088ef11b09015614089d5116614b450289d500c6137c4eb805513ee20f45f086fd13b101564eb818d010627344ea88b300c6137c296829902c211d425983490dfa26044ec8be110821fbc54e89bb0892015223ac0630a5a13ea0d1c9d5031a235403184df12ca221c4968283072a275c56286a1106e210c3c0878d148e1e8c3bf8a210532068c3f289d9082e1bf44a34417860633120d1c18d11aa24b4141839513ae018c26f8ac510861dfc14c816502c221043f7875f0f46020c4e689d51166266448882cb135e12cc1a483a71302372421a89bb09262a742a3853f13b2049428586fd01b6251c01b826701fa32c40d181cc879f0be4359896f15de3d6a0c6c18d13ae0e56459852d140a275211ec45d01b506364d7818d13ca22ca0c6c8b313aa24944d7852d00c622cc35f84df031a24b456288430efe280c14189cd107a275411e8981086a0e9c16988410fde1edc3508685072a116c5ec80db024a150c2a3850109260f3a1cac8b3075a1a1421a806309be119422489bb09260e5401b8560872b124c29f83bf078211d42ba8828847b0b4c04c84fa831b063403184df11e6183436588410fde210c3d186bf116614b427d823d059a275437e84b301320e541d384cd0a4e047c52a8522872b0b3403184df0a5a1bf44ec8099074e26046968a9d137502662ea8d29013108f64a38ded02e9063635f88b300c614b40c6841514ce13ec4f28628831b063411e88b305a627520c6c8b30a5a063400f894700c6137c4cc8965110e29cc021804d1222260421a8395139a18143658b95108609ac12d87a30efe34d441c439593aa27941ca85b6847b22cc35f823d00c614b44f284fa847b063420b88b30a5a007c4a3806309be273430286cb106e210c41f88410f021e8c3a487ef01fa2754509899f130210d45ca865304a2096c31681df03d2063c11e85610922124c06b89bb015202ec15189108ac3151c092869101b508f635c899912ca221c140895712221c7c19f87170e6e03ec266836e831b1afc459823d031a105e0b0817f142627320c6c27505e60b34031852d1112089410e841709fa07e450784d31eb606344b5882113260cb211ec27505e622cc16686bf00c614b44448415141e13f453384d30c5206344ea823d193e208442343cf9a5a26ea144c1830b31024621d82690cb5018e03188b281071814560406393aa14b456883cf128e024448889af13aa1a142598463089619f4230837b17ce2ad4515899912ca221c03182d311aa099c57f89cd1b020aac73e89810fb610d43ef85f70c1a23cc0bd81fd10c63002031c3cf128e0244488804713aa26bc34284b308c20dec5158c8b0bd22afc4cc8965110e0eb42a58561006e260421a83c10f661ef43da87b70f022cfc3d1877f1422207c33380fd1e96280469e80630106206431e8ae70cb1024629683cf128e26bc4ea86850966118c225846106f628ac55f82cb140a0eb44eb8561130210d441d89cd119627942c482ab1cfa163413387db15b6036c01b805305120224048860d179623ca56dc12509d6297a41dc9d5135e12cc230837b079e251c16583ad0a5a28144eb8561130210d455f88178c0a295a2b0c5d50b9e235457f89cc879f27544d786850966118c222867d0bd22afc29686fd140a27644eb83cf1d3e142459f8a4708fe20ec05483011cc90f3e4ea82d10a5a26bc34284b308c628144eb86fd13b21a6c1d6844508c20dec5158c8b157e26644b289110a960a0401b83cf003626043ed843502860f043d987b5144e) (ReplayFast.packedGroup 6 0x23560d78947089a235255cc8090bc52ade09c8bfe8dab1b541b44aa9859a19f422b8a9f01b6012403b8064953f19f44048139066201922e9c4b10ba52a462b5828d0cfd2a0e6df83a71b91148e29189c686a70c1c0938352950300d41754a73856627ea533c25f1dbd2926166835f1b9615d2514c291165528161638a40934f19c433681af058e0aec15b80bb0dde247247dc2c7035e23ea4cdc0b7006525be0b68bc50eb71d6c3c745239706011c613419f8a460c341858477108634f45eb8eb3033e1a9223bc77f08ee3bc47c24821836620845e782b692bf126c66e8f1b14a908ae59f8a0d19d1072e0cc828105462f6c0838b45039608ac03f8ee8924b1a0c56141a5852208040d24921801e07ec08c488d889219fa435c8090b3600d44b54063882a266a001c00300c50f3e00183ce90ab000c55444e180061382043c003010d023e001808e887f000c21f48358006301a417c003106909ee001827a9013000c7ad45e380063d322cfc0031249163600189208aeb000c54f452b800634521f7c0031a890fb6001885487c7000c65b43d78006257a138c00304e10dce001837286f3000c1bc437780060fb21a3c003156d0cb600183ee857f000c1bb42b580060f8a04bc00312dd01de0018a4880df000c514406d80060d1a032c003134d01560018b36806b000c1964033800601da018c2cb094e2d4a017c6830ac6170c2cb40258a1a32ac2a0400d8d2221c2005c499090d000e0058003001a2024446806f00da019401284b315010096012888d05a614aa012c58d111a019401a802f001a000c0058575004a1e5c25780310b9220ba018c00d0016000c01980470fc6163400a857500621f74284888d004a1e5c25782bf0f8e019401a802f03321c0c319880f105e384c2e7884d0faa1d1c60b4033801a000c0058809001a000c00587cb004a1e5c2ba858d111a1bf404b86930b3d0096006800b000616344468025101e281440440258aea178c001800d00160eac01887dd111a1a142c68015056a00d40198435004a1f8c37e87cb0d36387c284805507ae0e5c30288df09be344431685bf0b821a445414031911a00d4018849b14a9178e00680030016163400a8035006212444354025801a000c005858d002a10d43e38575111a0afc01a803104ce299c1ac879d0f3e2e143a48f1f0cb6178c30283d7033235943a68809004a12cc435c49314aa1f72012ca6706b21e843f7800d0006002c2c68015111a00d4435802514be139c29e85011a5a349c3ee4a67801a000c005858d02620052442c25f0c050f5e442805587ae01522cec59d1595091e2ce82468a37146c02a4187830e015244ec89d00a9144e289805491f723ec02a4a5b8b3a31b21e2c59d0789079e2ce81e6898b131402a424d849a0152528cb1900a9292e2ce8e389487387402a45038a060152520cb8700a928ee65d8054943f38bc02a4a0f95aa01524c5c98b00a927962ce8f9093b331fc02a4141828201524ebca4b00a927566a98054939b2f1c02a49c59ee2015213dc27b00a926ee7918054935f290c02a499f967201524cccf0300a9264e7b38054931f2b5c02a49819ebe01524b2cf0d00a9251e6ca80549007200c02a492d9e620152492ca3b00a924866c38054923b3c3c02a49119ada0152454c8a900a910a6214805491e7167472948d5931e0152465cc4500a921ce439805491672ecc02a489594820152448cb1700a922267138054910f376402a43c7878e015243ec59d14a121c662f805490d3358402a486395c60152430cd4300a9216667d805490ab296c02a48479906015241dcc6300a9208667180549033306c02a47fd9642015236ecb3100a919165a680548c832b2402a41b5836a01520d6c1ad00a916d62da8054835306a402a41b3836601521d1c3a300a916ce2d980548c7f190402a46158c7e01522b5c56b00a906be0d780548bb716742ed45b18b6201522e1c5c300a9171e2e380548b97172c02a45cd8b9a01522e4c5c900a917162e280548bd3167441041bb8b3a06ea0dcc59d037117762ce8644837b16740de45c18b8201522dfc5bf00a916ee2dd80548b7b16f402a45b98b7201522b4c56900a9158e2b18054875316741d445d78b3a175a1d3c59d074d13e62ce85dc87af223401a80331a810ad600680030016215441682b50822105427c888c856b2234006800300160f5c42c858d056a2154169882d012f22340368065005e00c425980968b3f22340328035005e0034001800b0b3d0ad60068003001616341eb8859111a019401a802f056a21c42ea859f905e12bc41642b5801a0ad41eb885907ce0f94446806f006a00cc40c86470ffa2b8c444458d911a0034001800b0dba1f8c02386fb0f950f5e42a883b057e2234140861507ae22442ba86850b1a17a4442458d82e2167a1ebc00d0006002c1eb87e3008e16343e54615801a002c00183d70fc6015430a806f07ce191444680470f960afc1f2806d006a00c43b3830106de29544164615801a000c00580470f960afc35c891d082f0c0c30a841690770034001800b108e22321ebc3d710331bf444645e98b860e3456b43d787ce0f94446806f001a191c1eb8819111217242e18871110a0ad4446889500da00bc00680030062002c55c80150a4e10d42f4887d0a12124c41d4847896620b241dc00d0006)) (q (ReplayFast.packedGroup 6 0x155c3028a6e803f007c4d284770d36070c428884d0efe1d1c0e08a4e83871afc184401f933a11dc26d893b003e25d4211841f083a1bec13384fb002a32e46b9881b104e207440f86650cba28343bf8a110f6e1b1c2d582990a72070c1df44db8dfa2672260c4b31311007e00f84db002910866b38c771429007e23b88a7133a1084211852d0982269400f8e1305a2212454b8d89032e2652260c99d0dfa24ec4ce88a708ee108c20f8267026632e44ca881b032e283416584c089f7099c6a48cb889b7267437d8707134a011c49d44c18b5606644824477933a0b664d082d906271c0400a42d9933a268429687030dea04fa0e0c423083e0b642d5866503810b6620f84230b490b062e585c311b6086e09989d2837b09fc141867f0d7a24ba0a3c5b910e217ac4c7413f8c92011c00f88b880a305b402840318632294200ac03111a2148c0998015138504ce30281710ed1005600a8133128626ac0de89c6802b271c4578133128600c446885230dfa272c00a89c3021b05c463340158266250c4d586fd139618cc291869b027e24a410d810d05e6005426f8be1106e28345238c8f0a02169c2d5866507361de46968161136e0d240a3421b806223440c781991d62243200ac9ab09661a140868a2b096a0aac00a8a29152a248209fc5230266250c4d5803111a226444ae887f0d420a0c68189c3027e1dd43bd89f70f1a291c3a4883d1a7a1b1c36284df0bee182c4e38af112fa086c37e89cb0c66329464781050982189c3ed8cd8843706f44d5413f938e00c4468852313561a841418d03138604fc0998943037b170c457819f85a20eb209fc03111a2148c501816502c21a841418d03138604cc4a189ab1322257443f813f103a21244e383490dfa25f44e58633194a318418e8b0f04d21f6a099c523026624a401888d11322257443f815d827e1e6c658835308ee210c3524133826624340188e9d13562344291899112ba21fc16c89c7008e272c09f879b100a1d5c6628359025a0404457832709660b2c38b8235047226dc59789c310c2065c2d58147873a25f209fca1109f504ce01888d10a4626444ae887f033d04464eb8e8b10c1031e13b826f006501fe40481ab018e168a018c9c700fe00c437e894280ff272c2918111125204340df820f12ba21fc4d5807f106e210c0998a0d0efe0c6418d8a03121a22bc09f89c302d60bb460b8429138d04fe0188943058227244e3407f8a46044449489ab021a26444ae8ac513e62f5c7598d3d054a17dc5be89c30f5205fc345889d027e0c6418e831b121a3364319810d138605fc4d5899110fe22bc1c08aa5147e2a0c4be89b708720e741898d73101601fc3dc83bc827f0a0c350888118c104ce14186a1106e051c42141118062250c099815d06520a2c16081bd0222019409f4111822230620dec031128604e4457415d826624344e388af0a4600c44a1810d05e609d409a880902720d8462781f90d360b9c0ae89f7107a2e4458589c30bee05fc10e415d821a07e4018894305e60cac1408275053226ac0b08203083220cc00280e9167a136c2334133938e00c44a1810d05e609d41678369006a26ac45784b3156d026614186a1158a1de441b87810f1a291c3f24031869a148c35f870f13560d34457801f0a4626444ae887f05a610a41d685d1138618142ab876902d604cc0188d7b121a026441b8843141a1e8c3bf898d13d6343c1868838806322bc29189ab05a60eb42e889c30c0a10a42ab8769026605ac0188098826712cc3428f610a450266291899112ba21fc69e8bd71d6627d2018c8af05a601244d5834d003e0eb429185d1138618143b48161021a09dc0ef818f00d202644be8429074e1a1401886b91322257443f8837108628344c68e1b060226dc0998d2d12be086c2f481bd02ba2d021dac2c7029f02cc2f2403180620ed449489c70a4622bc169899112ba21fc3c38ad48063271c0a789c7115e140c02b89cb12520a0c29182d30d42264443f8ac30baa174478d897d138600c429d8e030aae26dc41b883d02d60e745068a270ff603843084ac3958622ba545c0491af523be5b0821e912b0a3c776453b9722148a111c1ff0c3a088a1cac5cd11290b5609c83ec821b04344e341278b9a01342cf410d915e2b2448682cb0a4623bc4ae887f072a270c0cb897d024e1b6416a84911d16129c25989d7021a26da16ac5230c1a36a443088d104be14ea0cbc68309762a2a093cac9121a22bc1ca89c313960eac12b89b70a4623bc30682cb132221fc4d586fd075a250c2e885c304c223441ce816d05aa063c0cb8adb0ef627dc393879d107a073c6628f8913e600e4093832695b705b45108a0304fe0f0c49442578596129c12b80308ac30a2c1e1439591de05cc1ca8522821b0e74306869b161618cc29d88371a0a09541318a0d021a10bc2b04ad7881e10341ed4a93870e1a2c5498bb507512ae60d68ab895a3334c73e4ac9915e271c29188ef0c1a26444ae887f159223445e289f7107a2c2c0cf8c4e959323bc56889c31d7e2b22568c2d315a12b564e18ad18ba22b0a565c2d30852218474584bb13ad2b2621489aa95630b345584ac3875a26aa560c5630cfd206656780d501ae173c72546438ad628d449041598ac6170c2dc8141103216f442c86eb0b2e05643214abf87461142320c4990c81) (ReplayFast.packedGroup 6 0x127c2cfc67100c9148e16380da87e7387c63389be865b0cb41bb82b509fa0fca25ec5a310120b1c06884b780fe0b1c0e9804900ee0af21afce1f136905de02684b701b101fe0bb807f035609ee40482c70a92266c06a407f858e29240ef804900ee01fc0324177950a0b1c0bb807706be012453981de82ef103442a807f024e0b1c5b9827b031e06ac0d38523015202cc05b80cb0aea07a41b48691130612f42cf89db0da605dc2eb459f892215d40f48691137a0e7411588371a9e1afc36285f702ee3a8a291c07f16d5103625c89a484f70b1c52482bd0196077a11ec9ad1366181410cc4eb0d9505de256868b02ee08f42cc81870daa19cc2b2852d0bba1bca0c3c4cd0a4905de34585d9105d020e33f86f30896149203fc2c702ee020c0ef807f05620342041c177058e020c2ba4177851e0a3402181770f961bf46d94177851e013414680430f2e049c0bb87dd150620b20bbc63318b613046d94127858e06bc13d812703be1914021804907da01dc338867d051e0a344c980cb17b220b2093c27b058e049c02481dd13320fb2093c99f027201a42cf85cb099606bc1638219140a2d5419a812702ee15ac0c386470bd617c44d8840d0b3e172c163852d087b12b406d440d940a1a244e28aa906b61b5a093c1af058e08645aa8a05066a0aec059899f027201a42cf85cb04f6049c0438991003a240406d840d0c8e0f9c22089a4881b04e416380db0b3e172c0d78127123a10342208522881b19e4336840d087a119c25e4991865a0de4323891c8433267c09c82c71b8a267c09c82c713220a3c1468087133e04e42cf85cb099609ec09382c706d208642cd80db0a4612f4220840d10d9267e2cf85cb04f6049c16383ed00ee19ec338867d051e0a344c98087016e02ec019851b133e036c4d0852d134b12b44d849a1883e1b5443684bc933f167c2e58855133b11944d84995895a15224c8c2af01a126363448a388bb31a2c0c083930bb1262609d813700651bee16386fb034e0e743ac42bf889a0afa4bec20f05f525d62268389057d070e2b581a90385257625b8bf492b702a406b49478ac6164a3f0c04d0962036a132c03904ca2eba38ec71d0fc120c60d68830928704fc4ef493b84b62e0246aca0b1171221e13a85d1059e05fc10e81e10bd220ea071c2931502038c01948319012036a3b9c5c30ac616ea37dc1af128e1bec2e388d5133e38542268241018e221c7044149829205143b944e194e202ec27089a28b1b12e46d440c18d6e2f3406044e59cce1c22265c58d016627620d0c1a11cd5041601a82e880f7291c3c6869b0c1205bc12f8cf719fa39cc3008167042a3434332866300f604146928831060e139437084ca860f037c4234245874a16e2112c3071a65044e112821d0116044c122462987ca0fc43144929821e0b9a122c245006524362608a7d008e24fa3adc75b14012416275877891a3112c277895a919313cc2778e36918b297466e48af8d0619fa005c4490015229e3d4870e910328e4515854a8dff1fbc2a146cf8e321c22357c62d0b71057635786ff13fe011c367401f803e05720e5c01f0395078e00f81e290ff007c55741a3803e068a308c01f0c211d7600f875c8c4f007c313446d803e11b2418c01f10611a9600f86a486a3007c1a841a1803e0682423c01f13e920e600f898c8e87007c3a14833803e20e21b8c01f06e104ae00f812a9017007c7c2426d803e09b23f2c01f1ca91f7e00f8d9e8fb7007c6aa47c9803e1f7a3dcc01f17a91e9600f8bfa8a23007c2884325803e0c923cac01f14450c5e00f83168f13007c6604787803e29a21efc01f07bd1c4e00f87128e3b007c38e473b803e1e92399c01f0f911cc600f873a8e3f007c3994717803e1cc2387c01f16f91c2600f871e8e0f007c4624705803e1e52193c01f064d1c0600f89f08dff1abc4d846fb835e26ba367c6bf1bd11ac673280b313011abe35786b11cfa19d434386cf08cd1bde0098e848c93142464744d589aa1e22310c63504aa196230dc5c90d2d144e22485130ac62b422d6c13d01a9169e2e2856315e9002e1d1800a803f007c4ce45538d422872006c6fd0019153e35385ac820b1a9c08240ff820203fa176c02b05d901fe166807e8a9b12c45494549859a2ada252c4a5157d000e161800289c301a4270452d8a5a1c2225ec52d097913f629684fc8a7714b438744438a5a110a220c52d0881149e29685268a4b14b429245298a5a14a200ac553002904ee09d8014826f04dc00a44ef89de005209ec13d0029125e24b80148943128400a44b7896e005229cc54d002910f621e80148a47153c00a45198a32005227dc549002913ce2798014895b12b400a44b98972005226dc6f700291306383801489571bfc00a44a989560052211c6fb0029107e3828014883b12a400a43098c362bd216cc6870c42211a0e1c3a30b790706345817f1139007e45382d903860704464801f09822184099899483870704464801f0846107416582d1120a24ec1408047134a070c4d08309132a1bec00a8267083e0a640b0883b0bee195c41384778f4629ea20fc1c1119227dc3ce8a7a8613070409988c883870b4449d80470dea269209fc6f50e061c0409f41c1914e007c2148988803f2674453801f11920b4c0e089950ba226742608ace838311dc211841f083a))) (q (q (ReplayFast.packedGroup 6 0x160c36b40238082235c0018949008e2774163804300ee008c6bd806d06be19f414589b1011606ac158827d0066061c06881e9021e0bec29d81150bae20ac6e98a6a8117010c16381e5057a175c05b8da5030212b2011c8d700ba11ac0208077074a260c02188f5058e022c0d78a1f03be273c04a808d0c12010c0018949058e26c47928023095a0dec0b98a9b123d022e46b805d08d6010403b83a5130623d41068d19086a000c4a4805d073a019c03c804304c2011c4ee82c7111625a44d884bd139e0604127818f01160344054813104561e643f3881b06aa15144f489e71782188408585fd0f0d083646b8137858e04ec4d884ad1e4901de0018949008e277403b8d7b024f19c433e8d59136101de02e846b11f60ea402182c700ab26c425883891b063c92020c8d7058e0b8403b87f5008605f41378041136212c41c48dbb0046016c01940418082273c4d880430006252409b804713ba0e4c345824f00b635ec33d8aad0a7501062b78983058e010c0be826f0082000c4a4804713ba017409b812704a2015413b82db06be10d4316839d0aae35ca093c2c7008605f40ef81270bae06ba03bc8d700820b840018949008e2774163805d000a0a3c05983b5112a0d146bd8ad3125e063c0d7804904ee04ec0458077130626c42268a7f01d60f941f886b7041a0cc44e783971c362ccc4028f0113b50cc60bf868b03d229d410f407780ee235a020c2e10006252402389dd058e010414780b313f235ea170c0031292011c4ee82c7051a2a2c19840418fea01043fa8043058e0e64575818f035e260c02e846b000625241cc83a5008604dc68c805d073a0b1c0218f2501a202a4170822b0f650e66163804302fa09bc51e803280830b1c021817d04de01040198a851b790106163827700b637fc2cd83c900810cc6007828d034e2bac6bd4137866204ec09b82c7006609bc0be81ab0ae2011c1cc8eb500da22543e54399858e02cc05b80330ae209bc0be87f508461f2a1afc1af00ba11ac1638d7b00da19ec15e851b13350cc6206852285c3124416380670ae209dc05987f500b6010404d837b1ed1061e25680d68303017423582c700860e4c0c0824f03be02340198d7b048221b40c382db80da123c6bd424f8726060401141dd81be03743c3417785b61984170405d80ba3c5402e82c71f42017405d82c71d4e2a22035c06b00ba02ec16384a103ba2a245aa81ab035e03644d1803302ee04841d38bf681b3012409d80d883bb017425080bb058e3a9a035c05d03ba0b1c5b98671094e128c03541dd80ba02ec4c98a83136101ae05d82c716e6264c33e83a716f1017620589b900d60b1c1af805d034e0a341e189270662168c476406b80ba0a340d3833111da0b1c5b3840b1372000c4a0856b04c20faa02ec06b06f6102c4dc835f00062504163805d03ba2254127808703be09441cc859f07860adc49383eb0aaa11f21ccc2c706be077444a824f00d6021c0f2805d0816000c1cc806b058e0d7c0ee8895049e021c0f281df00ba102c4dc83cb01b601bc2ec82b688fb05cc55941dd86be06bc02e840b0006077423e839992f6083c25b85d683bb01ac0ee8373071226a20eec06b08160d7c163828f0166053c6bd8ad300920e641f280eb14fe26a202ec06b06f6102c4dc835f058e23b40ee828f029e22546bd8927035e012413b8557073201740b08ab2873300141cb8a87073101761f3841100ba23ba0eec8ed00d60d7c163824f010e0dcc0ee81df1826031c0368dca83bb102c4dc88ed06be06bc2ab806b06f617cc0ee82f7137e18142bc87fb107a1b2c4de84eb0845077635c833f05160ba4175830f03b917ce0d7806b06f6102c4dc89270c8a17cc4df46458aae18143508d090af117ce1af86f51379176614589270b470a0c75e43eb8602247431683eb1865167e0d7867b05162474493862d0be6324c619433186be0b1c44a824f1af6385460985710fb901ae23e8823081626e41af800312820b1c4de85cb173225ec0358d7b051e0a34211824f0fba12f4476817d04de00cc05b8f95066112f648f8a991c4101ae23e89bd10462e644bd840b06be000c03584b7937223b44a08423123e207450886f50c2e26fa035c04900ce26f44118b99058e15c425b817d00d512de3ee89bd13523e5422686851c1911f61638f131379102e4d489e313790d7e0018941008e2702198cea70fb9093e0218049049e1f7213dc13b01a109be137847c83bb091c0ee424f851a35ea0eec6f30e6e1ad45b04127808637f2065c44307a501fe4048361049d019609e843c800701fc0b0812700ca032c00189790dfa278c4c3870312fe319c4c2400380fe049c163804d000617546b1819709760ea420540cb936201944c184b1058e1f8413d8549153e0cc4322859f1ab101de02682c7150e26c2032c2c700ca02ec2d184b710120342032c3ab00fe049c16384bd016602dc2ba8065019601dc7a981dd0fea175c57041dd80ee12f4059807f1ea6273c4de80b70aea0eac0b08127058e05f447a85d70c1238040c786e480ef019409386fd097212cc1af8f9500cb0eac03f8127058e0774291813d153e04e403b85d91b52019433889070dfa0d7c4d445d983ba148c09c8077097a2a7c059807f058e01945b38671010e26720eec07f003201240ee80770bb219166d980648bb3) (ReplayFast.packedGroup 6 0x179a18bc31714350cc606a8e4b01ad0c8e6e4889e862306b40ef430b8046244a182c6a70061081635d8291040904be21d812f0a85027604e8b4285f706b455842ed8a5e194a170c44d0892031216dc4d90237046c29242c7870e17144c742bd8cc61842158c12f025209b2157c5630dba2bd40b085f7164a0a62156c4490fe10aa6224849708c50a8620e88d084fb28343c089eb033a0c2c4f6427b861a0a82137cd771aad093e3bf87a31072343c7a5830d1065092624e8488848b159c148867e807710d4329822d077e02040e2803b0e561c5c0558f8c847717dc2c485870d5e194a106c1070e09082e34e869f0e1d021632a80850ca504de0ae813683df177c1224085810a09b20f2c9f30645075652387ef0e9221fa0e1c28d1c61062e5088eb317ae3bc469e870e830f0a646d78f970e950606182883282ab25d4230413b8b9a070a09bc6871581049e2b185b910e205042f5883a822b1a14257861a821f1a6c6f18d4a81e306645d340eb8b86263a03ec07d11d502d62788b2280fb226447a84b30d0a01f445d88e310b6043c07588f90dfa108c4708cc3016a0eb4165813311ba23c40788159024e045447341278ac61b7457a8d8102c217dc26f81219c7e280208ac3ab086a0e943e484490bee11946d289470a26054c0c240f191ea1bf447086bf00fa22ec09988f1075a0b2c46e8cc309661a14471885b082e1d9c3ad892f0602058435c8a2511ce10d43e485f70b26165433d85670aca2ad41c682ff132d02d647a8899021e03ac47c86fd11c201f445d842309661a1434980f1022a23c42e788e7016a048436384df14720aac231846111da2064222837b09260e740548740824311dc42140b591ea03ac47c8423022a23c42e788e7086a1bf4470807d1176043c07883a70d26330c259868511c6216c34c865d0d3e1a8434e892f02422e542fb860b0e66049c4768dc90a2e112452a88c5016a11946d285850f82292c73e4127886a24ec249812b14bd048632f84b30d0a137c3608a3905562f0447688191036124c1ce864c822b043c03e8133117503c647a8693021e01f408a40eb821e23d403e804711c21304168869b0db222ec09080eb0fee3624478819f098212cc34285cf074e03c45178a551472047c5e6852681d718cc36c8685148e323c0758d070a022374476857d19ba112405483c482430b4408ac4b310c223c45b68a12821f23d447b85511bdd03ae47c8633011e341c476407d91ea03ac08785d50ba2239c478811511f21bf42118def0d221a34470807d0cbe1a744758605086a155c707844911da124c1ce8c7306f60df421a88e310b61194230844909be23b45ca8493073a24ec1358d270f9901f64758605086a155c471885b1722341403e8837107a210431a862f167e1fec3f7891b06f60df42328461088a112426f88ed1a4e2aea08ac0eb11ea043c2e888f10baa3c6c02388e1098218cc47384351d86129c38188f70c0a1a6c4758d511a21043e47a82d3075a23aa078c6fd1d8623e2075c8f5085223aa047c0bb093a372422483a71b2e12245328b7316aa138412481211e4101ee1528837108620f43b887fb00f5022e25685ac810f3774152407787e2177202ac5690be901061888646804722d402088f511ae000c4a4804713ba017423582c704c2008c0b080550516053c1e1808b1ea6063c0d781d5139e0ea471086090ff61b9440f8983188e0f5202ac02302c2010447a88d700062524130804713ba017414d8969125e01dc1478db31ea6273c304805506be38844008771042607b40f7812713060bb43724055851e3d4c4e78db300860a3404380031292017423582c701e203ac18082ad055e0454068898300aa173404740eb9b66010c001894900ba11ac16380eb1326015406840eb800625243048db30cfa19c4130804713ba017423582b113623564436846513060e9426f80eb086a25945ca895313b503c609b8db280ef010447a88d700062524011804713ba0b1c6bd8067009201dc05982b9060203c44e782fb04f6098402389dd02620d543cd8a110c2e26c44ed844d14fe1ab461a858e81e3003c002856f031501de46b80031292011c4ee8d7b0092010447a8023058e3d4c4e780770fea043c06d80eb134a28141808003129203c408ac261123e3674413410f8006252402389dd1af60124130805d08d60b1c092813b00aa06bc502808f060217341aa89830f3e1d2448f405582760ea425e8055130501de47a8f53139e18240018949008e27746bd804902c209841638b67060201dc58988010f4630ac075c0eb01e32a144c140eb897a269204ac55301e22a8203bc1550006252402389dd034e0174235891d058e1bbc5b340238082235c0118076811736cc0018949008e2774163814f05520f0a03bc0031292011c4ee8db31af6012416389b100ee077c44a80950fea1f840018949008e27741638e070ac201742358d7b0092079441180eb03be02544c185d7011610f2075c56b12ca082a045c05d08d635ec02482c703ca208c68c856103be132c2b38c090d160e7411d86b51db617bc37d85990fa60dec39e8e4480ef26c40018949008e27746d98d7b0092019c47a82c7034e06bc3fa80b3076a2a1c22682b914fe035c068898305f60c0407584d3092212b409280950e1a1adc25e81e909d6273c4ed83e90a2a)) (q (ReplayFast.packedGroup 6 0x156c2aa8e9106f615bc2bf8c8d0dfa130435f8b47106e20fc42084eb148e1d243f78253086a102c1be8653045a09a4316825d10ee26d438c87df1cf61c241fc81010a85097626082d11222118423283a50cfa112c22685c107da13f40d981391e4a0ad2129c37b10de25e43d3868509660fd42328461089613f2123c17b048d06860cc883a815702ac13d412b84ba3e24129812b03411b960b6829913ee1e747bf46db857e1b6a36ac94d1172000c46d456d8ada07f42fa46d39a0e1c8c48546cd92721c0c4c242c782620b1a207cc8b093613f420784648c971adc51a415582aa118a298ccf3125d106632585928823104420a845e80fb106403e448f8a6201f2121c48f00f9083e10782428083010403e46c18e1601f2357cf5d00f9044e089807c8447088c03e46438c8601f2354c92100f9085e10b807c818f031c03e469f90d601f234ec20f0ded1a3e401807c8d1b22cc03e43cf879e01f22cec59d00f9109e107842686570cac03e45b78b6e01f2331c6cd00f916862d0807c8b2b165403e4203840601f222ac45500f910fe21f807c8987130c03e4209841e082211fc23f00f903e607c807c8cbf283c03e464d946201f21fdc3fb00f90e461c8807c8c972aac03e462b980a01f2312c7c500f9188e551807c8c4337fc03e43ef87de01f230fc20f198518764b3807c8c3725ac03e427184e201f230cc95100f9025e04b807c8c23083c5de45ff96ba01f202dc05b00f907de0fb807c83ff07fc03e41fd83fa01f22f9c20f0c55179e30f807c8bb3187403e41fb83f601f213ac27500f906161078184840f083c103421f843e01f2110c22100f916b6312807c843b087403e45a38c4601f217bc2f700f905f60be807c8307060c03e427784ee01f213cc27900f90bfe10782fe8b3f1acc174459b865227922cac56d1801163e5538c168b0f0b3403881350bc50206329873b0f0e204c04087c30c7907e60fc807c84030bd43598291040204122c2c16b185d10661668a1b174e0c04054896b02723a9c20c458383be078402685d68ae308dc11c8a1a8213042c084413b894a0e8c02685cd02761efc1a345518e26204430c45418d46335a062cbef018a019c54041c1838222da29dc30315d90d16140834489cb041c272453180a6006c5468f5c839728540b8880d0e521d7c0e5424792ee01f208dc2eb05d2091c586811b0de514be45a852f0dea22e2297c5ff116914a612f8d68893f0afc147867e884b1824611440d951e01f21a9c0fd044a0d2e3f2825b0e110b9611a83268383136c20f88b9008e227a0c0c353030102d634480b483471aa4183417f83460b944054103886a205a060c4eb02620302027c04f1155030652c85410cbe1f9c59f8530809f0d2c44b889f081a098403e817f009e22942578102809f227c1a58897081a098403e85d10d0605fc2618e251e9e011c45c842509d604c421a804f0922126c2a38a57115a1fac2fb87b70b6e0f340e0404f8756112c2e88683113e011c45c804f093e124c44d88ad018210cc1d3892f0ac62cb41eb867e881b13ac09883590f361e844558a110fde1b2c30b85f700fa16dc0e08387074e229421a84850a8612442498501145e22b21a5c4eb113e04c413388ab0696124425785288697227c098826706b21e6c50884eb0d9617dc3d087ef0f3e1d243ce8b85009e0d2c29788a486970eac24984351ad622b42a1862d0a0228bc1d3840c858f214c45086050d9629844218267112e0b24127889a809f227c098868510a62284027884310821e8c3bf87ef090a22941ac8267112e27bc44d8281049e0a6445881610205013e44f84eb0d961814458861700fa17dc75981310d0a214c450853b0602013c44b85d102fe16dc24f84c3070e39f444d88a5097e0c343ed8a5e809f17dc3428047117206fc1338a5f06b222943cc879f0f420b1c2e78357009e28343a487ef0aaa19cc1cd834b0c96169229dc9fd0f361e8450887ef09d61b2c2fb84850c0a2294458852f870e173c72b452994be229218ac3150f021e3450d822f02ed08b632d822d0ca5148e3198435087610c4284850d0f2a15746208d1b0ea10eee1c083ba8a371dd450045158a2622da14ec2810539144e140890489cf1834680417b82f601f2270cdcf1b0219f4226844b082a20d2269c013001200441ba41218c1a0482221ccff14050de656c8a00834332040d041e38ad60de20d0c1e30d3e06843dc43d988d60ea426086fd13be387c22143858baa12ec5cc804d070a0f62221c9b3130a22dc1c1c4af0baa2e64026838307b30f642a484428997155c64e8c8e896f097c5d444a182fe01f2087c605021d125e78d8cdc891f112c3668b4a88fb139c66a4477850e0c6458144598abe064c6e64289851201f221ec4590d22158c1c9800d0b7214ac2f88962828f158c0a3441d8bd616e2093c5c3024d105e2fb860d110e01f2206c773197a20ea205c60517810fae2b185c30b710bce179807c87d313ac6ba43e5879614a41eac527099a1b7a1e5c135023e035213ecf4b04fa1e621e2c4eb078901b603682b687931d841ec41e78d1e19bc338889101762dcc37881e6878b04c4530432b85e60caa121cbbd040e090c2dd42f985f201f21e1c00311710efe1b588a707010ed624b8a2e8733233c7b68896871314146c9435f84722b1a1a2ccdf0e7e) (q (ReplayFast.packedGroup 6 0x21043f7883f0e9220f43fd88430efe20dc00b860518ba291c08a869b00822a7421a840b1a0a09441b48301174a0fe4286805380a622f415688ce80a7359c6ab826910be0df46924041918e359c48140178d7e3c2c105806b021e0b4434d84eb0c0a1b0c42087ef107e1d2441e87fb106e291c08a868506c6010400b80d4808318140208a631aad010645e88c7153a233c23a82f300ea24ba00bc06b021e1a6c33c844905c20e94038806701b6014c0038019002e06dc2e0862d0082341c29488ce828f1afc785820b0d0a0b44035814719ba08d42e48197011e234c4418961121e066431984490d360b043718501091234b4054839b1a4603c2160c18b109108d635f8f0b05a23374224820b09d61a14035823511a6220c4b083e512fe176c2448d2d086a244405c85b50b62243c526809904e224bc179807f06d20a5e01a8f251c1901fe40481f900fd08d6168806b0d3621841d38d2d0a020a5a0a3c6bf1e16082c035823504160b4403584eb176e1a1403588371082291c3f78641153a051c08a897e846b0b4434d88cf1372218411a82979dc6323a11ac2d110c218cc43d89590d3608d427586c3106e20fc50687490a46194a11ac87b12b2182c2fd8e7b176e18cc41b883f141a1d24291865884170b44035869b000610a4319810f09d6082c3068bb7106e291c32086e30a02086c36989b9125e0bcc20b421b892e34b2105c69b0d8610a434282d1106e20fc52387490c8231ec10585af094625fa105c42907520e0c4bd410f8c661a6c3028557021e15e43fb87fb148e20f440f86e305da1b0a087c20b0aae1814319869b06d613ac3618de1106e20fc42085330056283452387490fde043c01285a50dc631441c4865314da0e7c29a87af1969082e3028a52807710d4249839d09d61b2c5ca8837107a20fc59f87b70ff61d2401d8b12833f05b421a84df02ea04c43cc879d0f421c6c3c08b850fde299c2a181090e8501ae4ee89b51c8222e44ee820b015a236c11a89b513ba01ac4b88893061a277c10d818b130e1e6c3c18757103a10d453d894d033e0b040cc8bdb01e235943a68107064a1c2414b8bb8861b08d44da89dd00d60a044b88893062629ec3cc879b0f3a1e043bb8b85053228840b081650b460d2438a883b130e06645ed827d0e9a0c3438f420b846a01ac4e9820b11b604cc4ef831307873a1c53d4313987e2772105c23513ba26d4342806b050225c444982d30852358c2ab8987128618143b484eb0d9620dc41e87fb0af20df47078d8b088a082c5134235936a2774035828112e2224c2548235189e22e41a889f705320c4c3cd8a11031634f45eb8eb311b61c3c0568d8b13a50c4e449897100d627741a889f711723d2c1898843049e274c05688db04ce3bc41d9c80b06b10d463ce883d06273d2c75986a5061a0d4214bc973108508d65c189dc843727740cb82d11e1506ae41b88430f021dfc1a2409d8d160e1c2e9844d1a7501ae378806b04363c2a035c9dd062627744ef809d11b6245c16488b9097201ac2c689d3078e0ecc0388e23035624cc3508e0302e6236c449816102d60a5c21f8235197d0ece4c480db01aa01244cd4235873a155c30289f30d42191441b837d141a289c07087a48437027446d83c3122d07de14186a109cd07c60d881f71811040616581968143097c3068bc0813b02744a189dc813b245c4ee8971112604cc4e9809d09d626d42548c4f04ce007c0c5879b100a1d5c40e812d198a0d6408088b9064e0b2c0f8409d922e277409989d312e2224c37b809d069a099c00f818b0f3620143ab881d025a33141ac810111720c9c16580a103e3065c11a823910c2261c0e68659076616aa04ec9dd0c1a245c04e894d05e607c410d8ac48def1b2c10dc83d0f6e210c3d18837141a277448b809d0266274c3418971112626d445c84b30596065c4308987011e27041ce87510436099c0968cc506b2007c25ac101064d086e4a68c4f06ca124c5ab409d8de2277c10d89dd0d061bc40df89b5096a1bdc4a68c4f058a051c04e81f109be277c562883d0f6e210c3bf82830d062d6c14c8161069222e44c384b3011e15fc4e0837b1c8d1bde25a868313be06fc4b88893069a3c2c00f818b119207c43cd86bb0aca0a2c66288af060222e422d8c0305d20b2c07588f3056d12d634189df037e12d44a68c4f058a051c04e81f109d62b1441e87b710861dfc141829902c20d2464588b9130e27042598493079a118225ac68313be06fc4b88893069a3c2c00f84a903e212d40c5879b198a0c0445c82cb13ca21820c5c77703151bc646a89dc80b3097c0b680588dab3de449746498496077a04ec28b065238b456f88f3013a0b9a311c1fd0c4509e6179868b199e07ec148814b020a09e410e46418d3619222bfc68b08ca2a34225844d09fa091c2d686af056915f615f8d3a8abb1abc15f448d88921902236c27906d1051e43085c31a52051c093444f8c661a6c14081990afa03c469088650eaa206c41b87850aba0c843a68d6b08fa212c73d846c8797122c246844f0796149a21ec87d0d2d051e21e814685ab158c430800d083a20ea13dc36905a214b212ec6051d91094e302825d107a1fec1294097812e0a2c16a425d898227cc497828b07da04e430b809684a718142bd8665069a130437e8253120a1b52129c6050af6) (ReplayFast.packedGroup 6 0x22ac2d780ad182226a424884bb12f210d4250868314ae12142fb87eb113a16dc3db83cc8257011c608812b1422185a095c23d119a040c4aa88770f36207405088ab12f2065c1658909178a285c095423d820622ac05684910c1a12ec794897883cf182448f87f91039040e4d8804700d622ac4d6810312f20c3435f8133119a0b4c5bb842303ce269c11e41e7936222ac4d6810312f20c3409988cd05a6011c0358b770ce2175402684bb0626079c6bd83a907910c4e4d8804700d60c3435f823d08450c360238c10847b24244d6895510ee08f2081c9b1008e01ac45589ad12aa21dc60886f5084604cc4668103121208f611e824f1085040e02e849302050bbe3658b9510820d3c37f42ed808e0b0637a806a80ab07fc02a42af9a6e1b12156c51900d50aa637e8016827712c409d4297889612b4277846285131fd4022854a84f71a84141866884a734ec230844b057e13f40228ad68113022406840e39ce2038a123cdb307d908d620a84fc845703541d4420b8d3607ca101c5d90d5d07ce0b684e683e334c42fa414d851605320f6c0030036202409c81b507da19ec33e85c10b7a369431f80170bbd006e1618f2501b60fb400d867108d1077634584f3166907562af892a83970e2c14441b792921afc2b78ea30502222c4b481b710860d4438389f71b4506de4458969049d01c616e82df03e6037c038417d85ba0b7c0f681dc828f24e4050894a824f05f4101410f808e252207fc39d045503d6059833081ab112424c8dce811f0e1c150824680ff00cc0d8806c80e30f7c3b24053821203fc29e4031930a387c4df4017802e282c0358071021e12cc029804712961304047803105a20f9403f892f01aa11ac22484891bb624546b380750ee903563538435008e252c168896d111e05c42b783ab096626fc1d283f30a12124c0938d67122a03d406a80db01523d5c222847f02331f4c59f8a370e921f9c425887e81eb14240928809027215140da83ed0fce19ec5238d8d0b8101fe03883ab021e12cc029806b008e005c505894b09820b44047803100fe26fc70f80f50232025c48a411985e615bc14d863b1cbe19f4225844d023203140fc880901a9049e24987750efa07543bd40f5886a03d4212407f802e282c03580710756043c2598053037e011c4a584c1086a023c2b7803105a20f942248cdd091234b405c8c7d0bb616c42da8915024e15bc13882f300fe0a5c13d40f58926142421a88250fde03d454e4127824e1092047c017011e1c0c03883ab021e12cc0298017011e1304168803100d627444308e1f074e26fc2248d2d14aa11445bc80b91b4a149c26b880f122a09142984071802e01c404782d10e0626140cb89d0811f01ac023872f129501c6087801700d6023c02386cd022a0b44038412799262f12088cbef05de0b9c08e8d1c811f01ac319806b008e005c0298111024e01c402981bf02e2043c00b803100d60b44381896d122a023c26089bf171614242ce892f0d4e0a0c68384cb109221342238a970e8e35f464684590c0e211a093c88f0e06219a088c557050218cc69080290395043e00b806b008e37a2029c01700d6011c6f4801700d6011c02980719416252a029c703002e236421482d10966005c01884c107b226fc4af821b01720f52018c6811cb5005e03580470d36005c24884bb0966129c25c8979127e3e5421a82d10a12387c088846f160d005e0358047002e014c49f806b008e1a6c01889450c0a0a9441b883d107e283452387fb0e9204cc0238867118210a43198557191e3144710835f00cf042c042403180d6011c01880ad118100c603580470d0a1a6c0df806712320a0c03888610b86158c16582af11fa049c1d2803108920eda038c06b008e019c48c869b00e223f429d8d4c80e301ac319804700ce246435f86950d0a219c49a869b0596023c0cb894112720e740388a2b05561f8c2b3817b051a07c46ae8989031e370c62485ab00660c6c18e880500f228443988eb317ae34f439940718c66137c27984ef17c230f433188370aca1abc50687cf0b560c040c782b7112a0a343f1406780d6011c0df868510ce24d434d818b0f062014424806710c2170c16588fd024e0a0415783a500e213ec1544071889236945e9837508ca052c1224067808e18cc6478c510a020c04033807111fa0b2c14582b7032e063c610893880e303c423d8be280cf011c4a08449076a12241cd80bb17c623f2029c0170981010609988c0802f1afc0358f0b05a2005c02080530d062b2c2e885af087a26a41c2863880a7011c0018909037e21dc168869b135a11bc5db8837107a20fc5068a470ff61d240298a3b0cda019c2e58979086a194c31685b90b762ae41d2406785a228ec337866d009a0e544d48d070c5a20c446540538c66155c6478e2113d614340424041802e1afc78582d1119a04cc4d68861032e005c466806b12aa21dc35f8f0b05a225e41d38e1f13520f2c05480bb089e242200bc1470d7e3c2c10584eb0d0a0b44035869b0c0a043c361811510821fbc00b8911074a01040b882528083231c54e8398802f1afc785820b00d6043c16886050d3613ac361883d0ff6317442087ef107e1d24421877f106e045400b812500822a7421a840b1a0a150c28685050dc2014a00bc6bf1e16082c035810f05a21a6c27586050d86))))) (q (q (q (ReplayFast.packedGroup 6 0x252c328805710ce20dc41e883f0f0228343a480f117b616a432d80a9020e0e6c3828a5504f611e44a0409d8d3618cc36180cf146501061f782428077015c342803b0082027444f40678c6620dc41f8a0d148e1d244f58c8f00ce3142020c72f1296181443388c11afa1fdc3fd8a47107a207c020869b175a18cc0f2404191821cbc4a586051afa1fec41e89f3041a010401d420d8e5e252c3028d7d0fee1e042b7886711fa39745bd820d01e100ee17e893911fa0a04397894b0c0a155c32880570d0a219c707844508920abc4a0869b0076313a17ec65100ae1a1449c872f129618142ab893510ce383c222844912820e746078c4f086a124c6398a6f18760dec1be862d0c5e118438784df12ae20a43e686a10a020cf448c4201835e131417e820110c50cf60ad81c300d50ce631a87b30f6e283440f85ab0452196216dc2db00d50cde2328907082617fa178c74505e101064a5805711d2010219ac48b065f047c178432d8856160211ac057095e1a14397838704560cb41ab846108ca133c11a432d80ae12bc49e422b8b9e015c1c384af065a08ac1e8432d80ae0e1c257853908c10c3e33180bf03961f8a040c22d01010c2636c852c85fb1b6478542f18db2149a176c6d90c8d01ae379806a85ab12ac03542bb8c2a01aa159c51f00d50a7e1a0806a851b0d0c0354279867201aa139c33700d5095e28e806a84a7148403542278c7e01aa10bc32f00d5080e19a806a84031bbc03541c3867e01aa0dcc6eb00d506c637c806a834f1bf403541a18d6e01aa0cbc6b500d5056e35c806a82b31ab4035415786da14420a9c28d1041053e34584e08183124c060411b82e61612089c2750d3d03d600280f482070a4432140eb850e0a7a072c17b04f103262e182d4817f05ec20c40a58d7a114a02ac6bb00a9023e345808e813b0b4c5bb409b85221aa2037c06f022502362b28308802f095c00b4083800609ca03fc565040501de034820080db1a0c075406382ba103202dc423002d015e189893e809f381404e4007809e001c2e882d3075a040a003c04f000e12ec2e7839905da1a0c18983871c0a28942c8825310f211840a98a350469001e00382ed0732016c2358057111e25b448a898511b2099c53d879f0e922f042fb839914f61e6c3bb87990f02099c140813109fe0d140b081a080af013c02d84a7000e0bb41cc805700d61a0c03b8063117a10cc49783130d7211246d282450f8e103c14980e51711018e1cc843509d6013c25382ed0d060d3453d879b0f4228443f78313158a1b1c1f48449125e1a6420785011b4a091428b8bd306e9016e003839900b601b4031807790de253c09588c680db233c4ac887b0255018e27581310926392452f87e70fe61fa4133825b0f022cfc3d18a1110ae22f446186670d49016e1d28007073204c4176805700d61a0c2b78985137e2364249826714f60c4c52f87a309c60edc0ac4007873204c4176804f00ae01ac165819704ae040c25989e3000e0aac1c98da509be133c27e857f19de018c1308077169618b400c8dbb06de0c041aa879b0f4228443f78617130a39244df4007809e015c16582ed0732065c0358257069a001c4978103096621844f186830ade03d4196805b051a0adc15d83010dda02a40e1844500da07ac0418985137e124c03f408385061a845dc8a2d05b901fe4478985137e23641ce8267044e1202036c2ed0732015c02782cb032e01ac12b834d000e040c259868313c603d4196828d00b60adc37681c3088a01b403c82bb0152385429b83010ace192c1d688610262057c0bd858b04c201dc5f983550c6a18bc00987990f360fd459f8a110c2e223c4b68985137e349c05f405b85da0e6402782cb032e040c259868313c603d4196886111e6015c035804f0d06159c0a8805b0cea1ad435b8f6b020612cc73e841111c9016e0d3804f0596065c02d82b300fe12cc198407f8d060b2c0cb82b302a2069c2b38c1d0d220cc202dc68300ae013c16581a7036606c40a8828d0ace0bb41a6806b0732001c17e819704ae0ae405b807f00b6020c325862d14b6177403b8623011a087203bc261077e209c40e87a3142229ec30b88d880b7056c19e80770de5001e165819704ae1a0c35c828b067e15842f2814f000e0f8c2b3824502ae2d0405282f0800f0b2c08d809b00d215840cb8257074a001c02d81b905fe0fac30889368137179405b814f0ac20cfc14586b9137600cc479824b05e20c3c39b405b800e0b2c2f28561067e0a2c35c819704ae1a0c034803f00b606e42e1856310c20eb41c88db70192110405282170135046e165814f067e0a2c35c819704ae1a0c2e885031af62d9c08d83e305fe18821dfc6590caa10d4306898486a728244f0422789261f5c3e987a30e7a1d241a9822717821ea41ff8380876f0e7413384930f7a2034413822701c22f041ff83be861b1ddc50882990d960584186439980ae0e56211806a809f015c035842305da22dc1a6804e8717011c03586f511690e1634484f70d810e0e092887486c70b34404849d0bc50d7e16182cd12262f1446b434f805200ac5d3885e853f0c0c14f401d843a007402f4313820626c2186c5f7128d08f626d806a8207011c0818a7c825729ec0c5879a803f007c497410382062334023895510ee29ec3cd818b1821040e09580470206) (ReplayFast.packedGroup 6 0x56c14f806b048219220e2c1c5072a235a0e2c14503890746344868513b507161ca823d13b5051609980c1939e08344e788b1040e0b4c0608d63135903060f2820712fe10d44a288b1026207444e884eb12c2220c0a2890f00ba11ac24983a514ae297c100860b0bf609ac12d8d2701810516458820705a606fc0f281d113a22584441835113ee1e144d68a010d0a12cc0028145038a1c420a2c281040e050c0a287d50546010c4ad4207939e22c4154896103a227440f288d3128a220c09541e5939e0794103820d855222c2103c047128907d60e18e2a83cb0e544e741bd84ce0d440c589f70f363bc47a583b281ff0a2c0e181bd056e02a40c780fe83c7044406941d183a2251402382c1139d074638189ce839f1d0c0e741c584c227447a38616837b070c15c40c382b60a7c061401d803a08820c2c45b072614ac79541518aca05ec357849f07dd051e2dc85eb0019030e0fc82e8813b0bec404400b8892356404e800b094a0f5c0f184d4800b0014061411f93ee1fec3a54101855a0ed2067c27904e600ca056c56b17d50276246832f001501b60da8206807728e44de40199292005e00c80570d0a00ec328846508920e942258a8d08c2005c03684f3187a02b404e406d80ae1a1401d865108ca11244a0844b08c2137c00c8939002e1cbc4a5893510ce13f421a849307ea105403689450c0a1b2c44f883d107e210421487fb0e921fbc460822d00e614fc0b88c8d1a4d02764a280418b86107403640198082137c02b8017022a172401d872f12961944342893510ce21e42328a8d089a112c05689450b4e00bc18785f7029e17ac0b086cb0bc2232c2218dd5108607440a8881d0efe1dc446081851442187c00c828512ae084c1ed8763085a07d411986568083015c01d865108c100ee397894b00ae00ec1c38945002e027201dc37b0e5e252c06789450c0a00ec26f81010d9500ee01d865100ae1a14020838f16c90106067837b0ca2015c0a38ab5128a005c397894b00ae1a140208919023e230423a868d057e19fc08082a502b5010614189450e5e252c302801700ae01040ddc171140e355a0a3c6511a3e015a067c03b0ca2015c3428e7d152a00ec02b8e7d0d0a005c2b1844b037a0e4c2e1893906f61cbc4a584df09a213bc51a843507ae0c3448c87b5103a110c0b0883b113e17dc21488c104762f041cd81c5077900ee1bd801700ae1a142b4803b019e0e4c1c3814708b619fc13f84df002e170c397894b00ae1a1418681bb057617ac3bc8161107506ee3c18deb11fa005c32885c30ad20fc41f3872f0b7216ec1d2818f174e02a424484fd09f5051e00b85c30ad2015c0a385eb0b72322c1d24147802e170c32880570d0a20ec2318c8b057e0e943fe892d0281047e3978133129502b600b872f015a252a080c72f1296181400b8057107a1fec6ab8040819f1cbc4a58945002e02b602b809d826601064608429113d00ee00b85690e5e252c32880570d0a19d434c86bb0bda065c48c8283007625145c888371b4e137c06688c110e6172c18288fc80771cbc4a580170ca2015c41d81610ef2137c5f340178e5e252c32880570076251402080170cea1a645f381971b9e137c5f08939074e20dc4208a470fde323c2808d2d12822a7404e404180762514328872f1296015c342804108c2119454684df089630f42798415023e164449c85d1086a230452686250ab90106020803b128a194402b8685126a219c1bd83871cfa24e41d38a95041a137c26684351a5a25041ce8e4709261ecc3db8339141a1fac07080731a4e14fa00bc89f0076251432880ad0bc2010401d89450e5e252c3288057126a2304067805b02020b2c00b8939128210d41ce849318761c3c3d483bb0f661edc59f881f028e01fc6f5833112c602a42228480819f230447e81e5118223f40cc803b128a15941f8872f1296194402b8685126a219c331807f06ae24e40dd867d1a3e137c11584c3046a1f8c2b680cf0c5a1b1c41b81ab141a308211ac651013e1a4c198422b80ae194468f84df00762514397894b02c20fbc2218293123106ee03f8565037605ec15f88ae837701fc0dd82bf12c506ee2ca856d049606ea106c4ef1529079630f8602823f00ec11a8944817b10d45264041807625143288041015a227a020c8c1013a047c397894b0c1607942028b950d9620f43db825904d220dc3c088430efe0834020865100ae1a1414c80bd0cee1a5a020c0410076251402b8161069224e41d38e4706462502106c8c1126a219c47e828103322e9c50d84e50531079608f80410e5e252c30581e5081220fc36541e58e5e13b44a5411f807625142178431045624e205ec03b128a173c49c842f00821cbc4a5860b04fe19841418281123223f404e847d1a0a20f431686330f6e0cf40ad81c30d26391c15b82b9128223cc05e811f04ae34e204ec05b113d010601d894506f60ff404e85550cca1974397894b0c160fd432880570d0a1184232844b187a010436488430efe0a640b0816d124a2302020c44d008102761fb83fd06f61cbc4a583f50076251432880570d0a227c05688c1013a23f408082cb01ea2934230846508960792067c72f1296015c34286990d42091448c409d80762514328889f0e5e252c30583fd015a23041fb809d019e1b2a0f2c24307de30f2067c1990e5e)) (q (ReplayFast.packedGroup 6 0x133410040278c7a194a002c04d000a01ac00282a9018202bc3028171036e13ac365883d0ff615ec32e81671d22362462e88ff103a222c39087ab004e0eac1bf84311a0a08b404e402791160304057860502e206dc27586cb107a1fec2bd865d1b12317435f8983004e10d412c809d1a090136002804d00d7069c45a404d800a068c06980af0d7e05640028275009a24bc10b82f30c36069c09c8809026a26c406181f9065619f414982e70c3203a4314801c809b00140ac81b7015e13ac06086050d9621043f7883f0e9220dc3c686bf069a1a8414181a7111626c4026898300de10d4116865301ba18b403e82b10a86151c280849300d638cc4de866b02ed02763028c8d01fe15ea03ec0af036e030430286cb107e1d244c184350ca6222c002815904ea20f43fd8837141a155c6f385d7074e18bc414857902c205ac15e844503c226f40c7849d090e312c28083af11bd01364d8830b04ea13ac30286cb107a1fec41b8781009a2a143f08365013a000c13a8de702c2077c0c785e900f903761a68301019e0b7c03c80dd04d902762e6809c8347031c44b82cf1169061e2b482bb0b7502be05780050303276c15488b682ef12744838bd90b0e036c2ba83111011056600281a7015e276c0db84eb0182184c392410b8a4a082419e40ff8ab63d0a06bc04d0b9a2a143f08dbb0aea0272069c2a911ad031e16682d111ad02be0d8800481032f6448381e880df260c20589da80c312742a4405d8e06236202bc0a900b900160028018804f260c4ed84351b3100160028027036e03040b98061116a0984037852f059222dc02b81e71ac62292037c379113501860028027037e06dc06080610c12015c037830b05a610a46b18e21097a26143fd883d043101be13086091d7e0f1421489da80c305cc09881bf14160c2c50089f70f3a2dd202ec18f054d001602e8027000a14bc0df8a0b061500a63448b3310da0cea002c019036e017401380c1000a0bdc4978287060604c44fe84071762015c3cc879b0f3e00a4344838b14161e043c687770e9225a4500816b1b1601844a98a39137a02ac06b806f04b615c418a822f0cae0b7421881a280c304c41818407005227f43cd8777140205ac38a873f1762063c2f0808100c206740578569057611ac48e408193fa1e6c3bb8d8b0f3e1d243cc878d023605dc06f80dd0eba01be5888832800b006402e838b003206dc098805d02b2009c0608281000a09f402b8689141625a4445824f0f7a1fcc400882701021b5c26f89530bc203841d5806f125e3bac1818799080e2ec43c0878d03361c8461787d9030d01be50586890dae254c27883850136282c0ff86890962013403783010c3a167c0ab87f480df07fc09889fd080e1e6c054877701a628040b0864d00de24a406340e1874e260c21a8b7f1c92150c2488e3317fa26f2040ca0b010206da002c019036e04c414d805d02b2009c09f80570d12038436b89530ad20aec058856d125e0c0c5d8818f123a127409d888d000a0a52070c1b7027e25a4060888b049e209c40087f30f7a020609885f708aa1b4425f8689111625a40db80c114721d1459989bd09222a141bd89e9130633ac21a853d0a16020206bc5f90c0e15cc3ae87a50d561ce2058c5e701ad017605889db036e006445b802705a6030402b81d10852358c25989850262038448a805d09260e7407f87bd0fae1fcc4068e471c92386c1bd84df031e1d6422f40ff886a155c49d8493122a04c44b6888f0f4620e40c080fd0602351c498854501fe1f9a070c1b702620b4c6b18985018210a44b6888f053609f412787f3101a042c249839d0a7a27a42bb80e104d6349a0c0c2830f461dfc07e82070531042e25982d31ac600140db8985086a26fc264821b0892137c28082531eae0e0c2a140b1818206dc013801900ae18142758131078a1b2c12d826b108620f442087a30efe1fec3f789fd18ba02c442988b5058e20cc6b1810b114a10d42a140b18c0a13ac365883d0ff6317442187a313fa21043f7877f106e1e041e2826b04b60944098876902d605840df820d01620a6c011805d11d2262c43785570302351c2bc854307ee1e9a058c0b1069e093a106c60509d61b2c42187a313fa21043f7877f106e1e041e2826b04b604c421a8e4907d20174085834f1065081e1128d8b069502c60df830b1bae240a013c02701620b0446b418782ee0c1c4f48495015611c4380843b0a85009e013801882af19f46ac4027836e03040b8813104ce29ec38d879b0f3a1e7c3d080270eee2a5c5c2811f0e921fbc6d78a19191a061c597860706d60a144ab884704ca3c7c1dc853d046e141c38440d785760152058c0d7003206dc46c889710ae230c02b80c111ae02c427586cb1086093c45e82cb075a13ac365883f0e922c4442b88c31086093c45e877f0f4620dc50683c513fa096c1808181064e22fc085828b05de0adc21a864f031e2c1445440d78032015c0a280c1036e081c45b89db09660b2c1338171116e223c09881750e361e643cd879d0f3e00dc59f8777152e2e1408f874901ae28646d78187191a2cbc30380a91bb60a141dc83b104ca35ac11b8156840f0f0c48a41b785aa06da0e2c197185103fe14580ff148106de11e81b7072a22d20dbc1c5037e030402d8023036d0806316806a836f276c0db891283cb) (ReplayFast.packedGroup 6 0x1a9c08d82c300b600b46838c650c5a0c040f785bf0cf606d41f6880908d900a606d8004804b00b4002811b0016030445a8097125e0a0c353888b001e05c402d8bb7106e20fc3c68a470e92153c643825d0c0a156c04886ce801f00b4002811b008e016c060802300d6003c31980dd00521a6c2758bb71d4a021c3028837107e210401582290a66291c3a487ef004a0212014c68500b6001446c8d63074e00c400ec49b0892056436f400f800a046c01182a90106225a005c139000a046c08f800b000a046c00782a9003a1c0c002805b018205c428a401d800a046c38180c1000a016c2ab811b008e00b40c081330d362edc3028066801f03040058005001e18cc210400f8016001408d805b005a235c13a81630d12068c45a800f1306175c70f8e33137a1274040400f916a001408d81a3001600b40b182f90c661a2446b8275050203042ab8a85001e24bc35383190e46163c4288849031e1e4c54b87390b0611dc222816103d62c4c2a486190bee0072007ca85005a001408d82f90d660e140078549006a18ac14487450c39003e016800502360be4359838504ea26344a986d103fe018400e400b800a046c08f800502360454089807b000a016c06088b500161b5449787750d4e0c643c08a4710ba2ba437380a91c6626f42808248801722d403d80c1022a276c0b881bf03a2002c4de800f1306146c02d8493005a001408a89db086a1424060888b02e207445238029153a1fa43f68077152e1d244a986d1191a015431686e90712194c32c83210c0e189a03bc7e9152e00b406080f90bee1154225826e8053291c3c0805b086a00b4002811b05f21acc1c280c102e2137c27484e301f217dc2f380d300520dec6ab832d0ffe34943f78052801f1acc016800502360be454280d701de003c03b81fb052203144048f59020903be06b8a85000a046c016828902aa0624053895304e2193206bca85005a001408d82f90d660e141b3835d0c5605543a289530da218740ff864d186e0882005c02d000a016c224849d00161b7c19b895280f7001408a811b00f604fc0c0407b800a01ec49783190d4e04540e882810236016c46b81a3116a049c4de85091bea214442787930fde0b7c06b813500ba124c077853c81af001406b811a824f001409d811a80f7001408a811b00f6044e15480dd116d01ee002811b005a0bcc08a81d100b6235c4ed82750d660e140d188b501ae01ec220846b02262ccc22a8c2903fe04444fd801c8227001408d802d05e6104c1cb812702250456060800500b61afc2758bb7108621043bf87ef1ace04540b1c0050612016a08ac0050236068c02d82a9022a225c45285cb153a337445640bb800a0304224849d01763724244839b0a022af45228c8e81eb000c161849d13aa02ec07a89cd1b1d04ee224813b02ed04d61a6813481070b146b18082828b0b1408a4083835e172c0418d290b7a16fc2b482ec8267222c1548852819b1a1424d84491916119426f837b0199047e48982a91135034e060805b04d2024401c8eef104d016e02d890d1361016e002811b01a60aa402d8145015d034e060805b02660702057c41f13b5026e35d809a80b7001402d80af008e2302045c0b3011502be02d80d302c5016e0578163023e016a08dc047003102be0b180af00b7016c0878004815f058c02d80050182107c751896911160c2c4c189db05021a6c1528837107a1e3452387fb02ce24bc18c8477194a154c2a080df023602bc1b8857a82cf00b409e82f30c36265401a4163800a011c00c84c1116905665e68157866a121a09cc8ab0626006415489b0826b1b344c1411f827a0b344ae402d818211d4002802d008e006415488b7005a037600280470e060062016c02d018204cc0ab802d800a011c00c89db083e0304304802d130610d406e825f18dd03764ed800501ba011c20f801881bb00b44c18435000a235c4d881d11116011c00c80c10c1205cc71481a3116a03742c0857b06fa01ec08f84e306e1047e00280c102e6182454e811f0fd5037600288d71306222c4b487f70ffe1fec52387ef103e01ec249887e80f700140238019137a38cc0bb405d95d229dc54e402d800a011c00c80c100f60374016869b026900b6016805d005a037403d83ab000a011c00c81150e060b144478163122901760028b8b018100b603d8005008e006415481c1000a011c00c80dd00f600b402e40dd80f600140238019055222aa016c0050182155c31983ab0c1205cc7108e2909061fdc21d843104aa2834523802d157a2eec1c480dd073e248c683407b87560304304800512d2222c09c869b1722210c41e883f0ee21fec3a4816b02de097c03d81670a52084c3008581042a18dc200415782b20c2a09cc16b1362074445a825f0182001424183ab1116058c48980db808e006425882c30096036c09c83ed02ae091a0b1c0c104be05bc3048bc50502047c0dd877b0eda1c9c02c81630f4d05ae4d888d7061605ac00280470032068c06b88b482d70a0475e80c082b3001414e80c0826b05cc5c88e03108604543bf82c5059e280409988bc81ff092c176405d822a0b3c02e404b8552011402540dd8f5a1ec439d87310d46143464740af89da0df428786c8813b124424e8f9f1379012e025824680fb06840e2406f86d2069c13a88d680d70b14011404d8ca6))) (q (q (ReplayFast.packedGroup 6 0x1360b38bc511ae05c4062800d009e003c016835f0096026c1138087036e20241b182bf074a05340e980d1013e06e433f404b82e2003402781670b7216ec1d281ad06c500be01089db12260a04007804111ae1b944a48217014200bc4c1404182b600b40b38171018a010404d82bb010e0afc33f83d70526037415a85f300ed01060b385b9001a00b402780c5148601041d2402f82b600340b384b10346052c0a28141074607040a7867d02dd009e04084fc8043003c445896913b6244c010806911ae0b540de89488043244c4ed800f009624bc010843312910086497891312d2222c010802f11ae260c21a828109d62ee40c5844310861e0c3da881d02ca1dfc5b18e6719be1c8440a87ad0e9e1eac04c804d010a0f741ff8026809b0f041de84930741012e4ed800f122625a4445804b005e235c4c18435009a06f400c404d8096235c0ad8969111600b40b3821705e618ac02681ef03ce1b6c3fa404d82ce01340c5881c81332d8c01c876f062d01360ad82f3042e18ac016844b014a19fc1bb81e7042a17dc0264095805a112c05281af01f20dda034c0990019012e016816702e2031410681bb0d1a044c052837280830844446403382ce2162017c00d0962052c0a280bb08960702010c00d005a059c1668171018a083413a811303d2078422581a1009206b40d4867f019e00cc40483770146027c1598122801f003c087401b801a12c40a2817b03060afc0e0400f801e003416189db00461a6c010816d005e12b4045813d003626041808329125e0a0c306825f012900be011869b001a33dc21684351306011c015c4b10296012c1ed4021805a003400780f50586059c01084ad011604f400d8db3048e1fd4034808f036605ec2ca83a5005500864ed800f001a00b407a89bd0d360b0c5db88371082291c3f784eb153a260c258814b028a012c0a98183150e0d1a007c969001d003645a8017001a1c0c45a400d916a005c0d388b5002e003444d8281116e1a6c01085f70206225c0f98197010603044978f4f0d7a00ba010c8b50276058400b84c1001a22dc289889a801b04d40168167058a34a434b81a7019216e4006818507e217ac0208115004214ac08f4103826a00b40b382cf1a52051c34b402f805e061c09a802d02ce0bcc081885906ea0294269402f80f6060c0174197826a059c4f98305106d061e09a820d059e34a4064416f82b60aec16d8e588027112c15f80db036605ec2ca801282bf059c0b880c5005a112c15f80d302a9049e02381a31666034a00bc007002d028646b8bc50ef61d2405040bb830605ec1068167005a05041ba812700ee03740cb82bb03e2061a007c11b13b622d44898309001d026e0b88167005a05ac05d85eb010217ca04cc20d0431003e09e84ad0502059c016800f0c1a082c0da8b0b11ae058441b817102d61e0405d80810be62b342f5816e801f12b4140800f02c205ec3bc84df01e5003e256888b02ce00b414b81ef0226079c03380dd02be137c04c892f05e6026c00782930fe9057e0b380f31a3e2f9c0fe815f0b6615b210cc167005a05c414b8113805a02ec08980dc80af1ca402b41b58d36139a0d7c6bd035d06160b385bd0b7206d42f882ec800b06140024041808200120a8c151000907760ee800480ff01fc00241cb8396001210ace750009001e003800481cb0394002404f809e0012064c0c90009035606a8004811f023c0024213891e00120c1c1830009083625080048413381400242078b4600120fdc65f000907be19980048017002c1dd41e78d5e00120e8c00b0aa102fe05f800482f705ec002414f829e00120e2c23f0009018e03180048383373c00241bb8d1e00120dbcf53000906be1228004826f04dc00241a38b4e00120aec15d0009062615080048303002c388417984460012046c08d000905de2a6800482e70b6400241718b8e00120b7c9af000905ae44e800482cf158c002416390d200120aac7fd0009053644480048297171400241458dba001209fcd81000904ee41d8004826b170c00241339abe0012017c02f0009049e2d08004823f3cac002411589ba0012089c4c30009024e049800481e703cc002410d85560012082c3fb000903e66d2800481df2d2c00240dd9cfa001206dc6250009035e535800481a7374c00240cd91ca0012062cb2d000903062ec80048177165c00240918b120012043c179000902160058380810716b40024081871a001203dc393000901de2c8800480d7164c00240678b320012030c5670009016e2b2800480ab1a1c0024047870e0012018c683000900b6345800480570bb42e0402989be2b12012c0050d16112c0a6400f800a158c357868b01ca052c15f867e801715bc002c00b000a046c4b482a91141002e09c8005023600a438180250182002c0078171000a046c0608c67030100a6012800b0052276c45a8005005a046c319805b111603040078171079e24bc3538283017626f42848d07099621244268a970e8e35f464684590c0e1e92014c0050016003c060810d004b001408d8025055214bc002811b001600940a282a90182003c0b8805b114a0604302869b09d623fc3f48a9d019a22b2012c02d000a046c005800f037e016c45a8097125e00940e889db01ea0be44de85090052260c249802b109e1fbc5b88a9c80570e942ef89bd000a) (ReplayFast.packedGroup 6 0xbd42cd401f820a007a00dc41f0013002426089db0036002445a89b1000200b402381770312082446b84b7011e07bc00fc1cb0af9006e16a800980120aa400488ab0002006c06a83a88037024c1678d62801300244ed4019896204fa004c00100320ea445a89bd1362006c275804709620024161801f040600940b6861704be2934421842d0ebe0f4c01b8045039236cc67340258962009404180c100fa053a012c209008e00b406681cb02f636cc3c587f480430004101815b05e6279200fc00109d61a6c5f08509106e291c64740098002006c4b4888b09d60eac4898199003e0004140819909d6062c0048783100a1fa40788bdb020e11c423987510b52197436388430efe337c097871e80130004275818b0f061d5c3f480f117b601cc083800904b21c143848e6708850026000819900122dbc0e6401f80022f8428480f7106d006e46b804f1361006606a89b080232ee41438b1e801f0544033400d8ce619ec02d833a8003003400b800111560aa4006c001136100260c88165038d000600680010552005a000c0090002107c087823c8003003c0008009024e05740318983004626f44b4888b002200644a48013886a124c12f816d14f604c43ce879f0f42297c0288b850e921fbc274803917823c7c2a285fd0fa10046004800f024e260c016800102ba018c1d2804d01a610d44de8493001a059c08785090586004449786a70026137c002895314f20174033862d060213d40344013911625a4004815d001e018c4de8127130600b41d2804d01a6043c009800d05861b5c1ad804100f607b410a846705721114054809c8027124c08c40118012003c093815d00c60e9402680d3001a00b4145832905ea04dc02086d708ae07b2007c009001e08f4004800f083e043a007c91312d20004004801b1306003c008801311ae007c4de81b11292097c140817502621e643ce80510f022e14055874314cd007e000801b001e004400988d704be244c4c18969001a00b400c8949033e28e2009c00901a600040ae802d02ce05c40af816b02c604dc0db80dd05260aec01585f48023003c00d800900020574006802d02ce112c2788021026e0e9410a83d70022007c00986d7036225f2009c033001100460078009089604dc00684f1042a0f5c497801b02ce00841d28913000200640a68949031e0c0c1a980ea801f006c4c18009086a0004489896911160574016810f004a034c00888d704be003c4de80531ad6196c318860f002624bc17a86d709be2a7476787f28027142435383190ab201740c884e3108d003e0008009001a1274224800f125e01d43ba8bc48023002408780d300360a044c1896911160004016817102d6058c0db80dd002617844de80110a12124c49786a7063237d402e8851109e13a43c987ef086e05f2012c0090036043c4c18435122625a4445800102ba00b425f84f1004a26f4284804b11ae097c0298d6b0cb618c42fb860f0dae0bd449785590322211a029c25f02da124c40d8827104a1e04523875f0fde014c0e78a668097006c1d283f1021e053407f804a804b00242788025001901a62fa806d0b81018e006802d02ce372424e8449111a03e4532404d82ba00b422584f1152204dc147821506ed00ce0488b32803f059c00f401b801a013c00d402b82ce05c40aa820e8043112424e802d09e2095c04a8a2b004220aa012c02d1471008624480b901cd007e2de80ad0065006e0008009001a011c258814b028a05cc04680b50d3900660d880088027003424e8bd30b0e0bc2008c16702e2031417a815d001a00b40aa86d7026613c422e837301ba152414980e2801f00340b3849d0892025407c800e800300240b3820703ce00046d98013026d00060048167040e079c0d181fb001a000416b8011003208f448988d71292260c497830304ce04c421a8bb11ae2106c0c780a90c5a17041d2849d0661006600480110162254c0e24011821e00060048207034607ec006802d0362018c20f84df09e2222c4b4891311ae260c4a98281086a1784008892f0d4e0c6418f805d137a38cc24e815700ea0e6c3ba87b302ce0f84778816102ca019c0008c2f06f61d4c23b83bd0f221e1404c40118012018c27b84f1040e057420f82f90362059c0f3800d01ca1fd415f800f014e18740088271006a0d741b081ff04420444044400f801a059c24e824d02ad00260168167001e008414d801b00120064445896913b6008c0b681f7125e0a2c01281c302b619fc22682ff03160bac3cd875701d227840968a6701f60b92004c01b0042003c0048019111625a44ed801f004500260168167051600940ad867f002601fc0f380830011006e00782d513b6003c010801b009a080c0068023125e0104350807b19ee10b421a802b13050136101802d001a03d41618167051600940ad81f515be02cc05b810b022d006e4ed8021001e080c00d800d012e00b407a8167125e26f44c18493086a13ac5dc883f10821d243f7853f0a0201040f385f703de194c0d0820080830b0c6d986b0805f1a8414184eb1772062c22188370fd205943c680730a8e1c64076812905c60b7c118870880430084020802f13b600643dd8912805f003c01782d4808300bc010800f00820b5400c888b12d2276c48981bd11ad00be01089db122600bc497818d10861dfc0268b4f1291)) (q (ReplayFast.packedGroup 5 0x254c27b80d702f2193413b805e803b0004140813106063bac5d8879b03361ddc00dc1810531005e00c80068023000c00b400b800625a444589490256000c0008007129225a444586bf11ae0c2c0bb83a7130600442498001073a09f461d876b001620dc4218a0d0f461dfc07e8a010e3e075438a400b886a34f45cb87db0e1e1ee43d4879d0f6e002a00ac001086a0092008c007005a26f4719849d004d002603d8a8d03cd001e00480071169002644f80038006069c00182a90006130445580010012000c1d38de500620072001c00300220b52001c011116a00540118003083e00ac4ed40038002002400184f9058626c404584ad005a002414b806503de084c01f80330fe900560088009130622d409e8913004202bc00086330d36006c21c842f13620004445869b1b7220dc5238c510f120c8431986e3107a0a044b484ad002a13cc2778c290bc2328c26386690abe1c52010c0010c66244c004898312d2222c20f89db0d3600a40cc818b1a9a2014424832117c61b8c1ce81ab004100a614089b10002235c1068275018e107c4ed869b0c6625a4256802f125e0c64391885110921ca43c98a1108ee34f458580291d6607ac2fb810d01e6087c0a180db00e2017c0ce884501b100be000820d04ea04f4179861b060200d4628804901b2214402b81de805712dc000402197ae34f4759871c802b0004319869b0c1a006c585842d106e00545238c90802300ac0d888b5005600044ed8009130610d44b4888b074e13ac00889130616346400182c3017a00bc010892e8023276c2758009130610d44b4888b069a00e400886170c1a048441b8841172a05a43c087ef04aa098c38a871f025204242a140398002276c21a8969111606640c587830eae20740788bdb0e9a35940838325005e124c01c4011800213ac004898312d2222c1d38041125e2ee42218837141a26c40c0819b03aa00441ce80a91b8e26f2020c8d704ea0834063821702b60bcc037862b1012030c0fc8293043a0b9c3fa81ef008613640f24039800206644b4888b03562ee2013ca391dc211942668026806701840bd806a80570c2445a80010012260c4d88e1f137a38cc000849d00aa00241d38159147100961ce800a80371834682400980361c0c004401b803600240d889b1000218cc015802312d2222c45a800901aa00944de892f0a120a0c3538d0710a2213c42687930ee21d2400f825f00b2195432c85fd087605f418e831b0f0e138c06f84470e69007e02384b1016a034c1048055003d00ae48989b1000222d40048055008e05dc258820911ae02d40698067110a060c0bd857c804b0004161800302ba) (q (ReplayFast.packedGroup 4 0x12b40d28989002e006468b81d717de0b8408e8e588033001c005802d052e12b406e842708c1005e0038679001600b414b84ad00d603bc06680dd1a2e07640ed8880802b001c001811b001612b400881dd01f20bfc61487f51146081414680e88013000c0038001050200444a489db12d2222c08d800b095a002422681c106a206f41d3898313ee201c00a8101053205244de4009800e0004005802d052e00440f784ad00121fd40a1808f006613e40df801580060a04008894913b625a4445835113ee006a009c0070002002c0168297095a004400b8a2b021a2ad427c80bf105d002e0018001000e00444a4888b12d2007400a8a7b02da1e745c2878f1226002c1d58013074e0652005c003000e000400889691292007400a888b14f61e745c28a6703261c54396813100a200dc00589db130600f40238a8501aa006403c83a909ee032a00ac0070002000c008894902620074130896911ae05dc4c18175086a1e743cf87a10f6e1d243f7865917820384317860f09be138c38787a9003e124c00a401f800e0044016803a803b000c00380010022002c4ed89691292007c0988983003a29ec133879f0f421d243f78f1f17820384317840309c6074200ec0030022002c4ed894912d2222c46b830b004200744974021841a081c00881c505ee) (ReplayFast.packedGroup 3 0x1390002000c08d800b04790006001801113b625244b4888b0236000414d802304ce00140b6860d03ee062c3cd881d198a0d646878655047212d2002c0070006004401181bf0236002c016829703de004c279807d18520034002800e8003000c0008007002225244ed89691116002c256802d12260024130860d04fa005451584df06a229844fb817e802b000400180070236002c008894913b6244c004896f11ae05dc1d38101169e24bc0ad860d04c200b414b84ad036e005400b80f3057e137c07784270086298417f85ef024a078a00bc0010006001c33e86790236002c0bb83a70202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h56 h58 h59 h60 h64 h123 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z3783,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1060,(R u37 Z1912 37),Z2760⟩,⟨⟨(R u7 Z341 7),Z3926,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2194 u59 59),(R u121 Z2973 121)⟩,⟨⟨(R u7 Z713 7),Z4037,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,Z2382,(R u128 Z3302 128)⟩,⟨⟨Z906,Z4109,Z906,Z906⟩,(R (R Z1737 u2 2) u42 42),(R (R Z2567 u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1126,(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨(R u65 Z428 65),(R Z3946 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1364 u28 28) u59 59),Z2256,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z751 71),Z4054,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,Z2427,Z3327⟩,⟨⟨Z940,Z4128,Z940,Z940⟩,Z1791,Z2610,Z3618⟩⟩,⟨⟨⟨Z179,Z3878,Z179,Z179⟩,(R u71 Z1165 71),(R Z2058 u120 120),Z2850⟩,⟨⟨Z540,Z3984,Z540,Z540⟩,Z1425,(R u37 Z2278 37),Z3166⟩,⟨⟨(R Z808 u78 78),Z4071,(R Z808 u78 78),(R Z808 u78 78)⟩,Z1594,(R Z2458 u64 64),Z3427⟩,⟨⟨Z971,Z4146,Z971,Z971⟩,(R Z1844 u52 52),(R Z2646 u123 123),Z3663⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3906,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u56 Z1197 56),(R Z2165 u74 74),(R u57 Z2925 57)⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4002,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,(R Z1471 u30 30),Z2332,Z3231⟩,⟨⟨Z864,Z4091,Z864,Z864⟩,(R u128 Z1642 128),Z2511,Z3519⟩,⟨Z1018,(R u101 Z1889 101),Z2700,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),Z1931,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z361 71),Z3930,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1250 57),(R Z2219 u123 123),(R u121 Z2978 121)⟩,⟨⟨(R u7 Z723 7),(R Z4041 u42 42),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1557,Z2388,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R Z914 u90 90),(R Z4114 u42 42),(R Z914 u90 90),(R Z914 u90 90)⟩,Z1753,Z2579,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),(R Z2800 u120 120)⟩,⟨⟨Z493,(R Z3950 u12 12),Z493,Z493⟩,Z1369,Z2260,(R u57 Z3123 57)⟩,⟨⟨(R u14 Z762 14),Z4058,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1580,Z2433,Z3339⟩,⟨⟨Z947,(R Z4132 u42 42),Z947,Z947⟩,Z1817,(R (R Z2618 u52 52) u59 59),Z3635⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,(R u71 Z1172 71),(R u121 Z2093 121),(R Z2857 u120 120)⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,Z1429,(R u37 Z2294 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u1 Z821 1),(R Z4076 u60 60),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1600,(R u128 Z2464 128),Z3477⟩,⟨⟨(R Z993 u52 52),Z4151,(R Z993 u52 52),(R Z993 u52 52)⟩,Z1856,Z2681,Z3670⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3910,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1201 56),(R Z2169 u74 74),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4007,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1495,(R u14 Z2344 14),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u26 Z869 26),(R Z4097 u60 60),(R u26 Z869 26),(R u26 Z869 26)⟩,Z1653,(R u121 Z2525 121),Z3527⟩,⟨Z1022,(R u101 Z1895 101),Z2722,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1097 u30 30),(R u101 Z1937 101),Z2770⟩,⟨⟨(R u71 Z366 71),Z3936,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1279 121),Z2223,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z736 71),Z4045,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1562,Z2395,Z3317⟩,⟨⟨Z919,Z4118,Z919,Z919⟩,Z1757,Z2588,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1143 7),(R u56 Z2025 56),(R u56 Z2808 56)⟩,⟨⟨Z520,(R Z3954 u12 12),Z520,Z520⟩,Z1381,Z2264,(R u121 Z3137 121)⟩,⟨⟨(R u14 Z774 14),Z4063,(R u14 Z774 14),(R u14 Z774 14)⟩,Z1584,Z2439,Z3382⟩,⟨⟨Z954,(R (R Z4137 u42 42) u60 60),Z954,Z954⟩,Z1822,Z2626,Z3651⟩⟩,⟨⟨⟨Z189,Z3886,Z189,Z189⟩,Z1182,(R u121 Z2106 121),(R u56 Z2875 56)⟩,⟨⟨(R Z593 u74 74),Z3992,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1439,(R u101 Z2310 101),(R u128 Z3198 128)⟩,⟨⟨(R u65 Z840 65),Z4080,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u128 Z2481 128),Z3501⟩,⟨⟨Z998,Z4156,Z998,Z998⟩,Z1865,Z2688,Z3719⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3916,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,Z2177,(R u121 Z2934 121)⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4011,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,Z1499,Z2361,(R u128 Z3247 128)⟩,⟨⟨(R u26 Z879 26),Z4101,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u37 (R u1 Z1678 1) 37),Z2547,Z3534⟩,⟨(R Z1044 u5 5),(R u101 Z1901 101),(R u101 Z2740 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1119,(R u101 Z1941 101),Z2778⟩,⟨⟨(R u71 Z370 71),(R Z3941 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2251,Z3105⟩,⟨⟨(R u71 Z745 71),Z4050,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,Z2414,Z3321⟩,⟨⟨Z926,Z4122,Z926,Z926⟩,Z1763,Z2592,Z3614⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,(R u7 Z1149 7),(R u56 Z2030 56),Z2817⟩,⟨⟨Z526,(R Z3959 u12 12),Z526,Z526⟩,(R Z1390 u123 123),Z2268,(R u121 Z3144 121)⟩,⟨⟨Z801,Z4067,Z801,Z801⟩,Z1589,Z2448,Z3388⟩,⟨⟨Z966,Z4141,Z966,Z966⟩,Z1833,(R Z2641 u123 123),Z3656⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3900,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u56 Z1189 56),Z2145,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z597,Z3997,Z597,Z597⟩,Z1447,(R u101 Z2317 101),Z3211⟩,⟨⟨(R u65 Z851 65),Z4087,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2493 57),Z3510⟩,⟨⟨Z1005,Z4161,Z1005,Z1005⟩,Z1869,(R Z2695 u120 120),Z3732⟩⟩,⟨⟨⟨Z334,(R Z3922 u42 42),Z334,Z334⟩,Z1222,Z2185,(R u121 Z2942 121)⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4016,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1541,(R Z2377 u78 78),(R u128 Z3294 128)⟩,⟨⟨Z894,(R Z4105 u42 42),Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u52 52) u58 58),Z3566⟩,⟨Z1051,(R u37 Z1907 37),(R u56 Z2754 56),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1064,(R u37 Z1913 37),Z2762⟩,⟨⟨(R u7 Z342 7),Z3927,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 (R u26 Z1242 26) 57),(R Z2195 u59 59),(R u121 Z2974 121)⟩,⟨⟨(R u7 Z714 7),Z4038,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1554,Z2383,(R u128 Z3303 128)⟩,⟨⟨Z909,(R Z4111 u60 60),Z909,Z909⟩,Z1749,Z2568,Z3574⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3830,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1127,(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u65 Z430 65),(R Z3947 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1365 u28 28) u59 59),Z2257,(R u57 Z3116 57)⟩,⟨⟨Z754,Z4055,Z754,Z754⟩,Z1574,Z2429,Z3328⟩,⟨⟨Z943,Z4129,Z943,Z943⟩,Z1799,Z2613,Z3619⟩⟩,⟨⟨⟨Z181,Z3879,Z181,Z181⟩,(R u71 Z1167 71),(R Z2061 u120 120),(R Z2853 u120 120)⟩,⟨⟨Z541,Z3985,Z541,Z541⟩,Z1426,(R u37 Z2284 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z811,Z4072,Z811,Z811⟩,Z1595,(R Z2459 u64 64),Z3445⟩,⟨⟨Z973,Z4147,Z973,Z973⟩,Z1848,Z2675,Z3665⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3907,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1198 56),(R Z2166 u74 74),(R u57 Z2926 57)⟩,⟨⟨Z637,Z4003,Z637,Z637⟩,(R Z1472 u30 30),(R u14 Z2333 14),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z865,Z4092,Z865,Z865⟩,(R u128 Z1647 128),(R u121 Z2516 121),Z3521⟩,⟨Z1019,(R u101 Z1890 101),(R u37 Z2703 37),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1073 u69 69),(R u101 Z1932 101),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z362 71),(R Z3933 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1274 121),(R Z2220 u123 123),(R u121 Z2980 121)⟩,⟨⟨(R u7 Z725 7),Z4042,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1558,Z2389,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R Z915 u90 90),(R Z4115 u42 42),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1754,Z2580,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),(R Z2803 u120 120)⟩,⟨⟨Z512,(R (R Z3951 u12 12) u42 42),Z512,Z512⟩,Z1375,Z2261,(R u57 Z3124 57)⟩,⟨⟨Z768,Z4059,Z768,Z768⟩,Z1581,Z2434,Z3351⟩,⟨⟨Z948,(R Z4133 u42 42),Z948,Z948⟩,Z1818,(R (R Z2619 u52 52) u59 59),Z3641⟩⟩,⟨⟨⟨Z185,Z3883,Z185,Z185⟩,(R u71 Z1174 71),(R u121 Z2096 121),(R u56 Z2862 56)⟩,⟨⟨Z581,Z3989,Z581,Z581⟩,Z1430,Z2299,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4077,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1603,(R u128 Z2471 128),Z3488⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z4152,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z1858,Z2682,Z3675⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3913,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1202 56),Z2170,(R u121 Z2931 121)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4008 u42 42),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1496,(R u14 Z2345 14),(R u128 Z3239 128)⟩,⟨⟨(R u26 Z873 26),(R Z4098 u60 60),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121),Z3528⟩,⟨Z1023,(R u101 Z1896 101),(R u101 Z2729 101),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1098 u30 30),(R u101 Z1938 101),Z2771⟩,⟨⟨(R u71 Z367 71),Z3937,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1280 121),Z2228,(R u128 Z3096 128)⟩,⟨⟨(R u71 Z739 71),(R Z4047 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1563,Z2401,Z3318⟩,⟨⟨Z921,Z4119,Z921,Z921⟩,Z1758,Z2589,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),Z2026,(R u56 Z2811 56)⟩,⟨⟨Z522,(R Z3955 u12 12),Z522,Z522⟩,Z1384,Z2265,(R u121 Z3138 121)⟩,⟨⟨Z778,Z4064,Z778,Z778⟩,Z1585,Z2440,Z3384⟩,⟨⟨Z958,(R Z4138 u42 42),Z958,Z958⟩,Z1825,Z2627,Z3652⟩⟩,⟨⟨⟨Z190,(R Z3895 u12 12),Z190,Z190⟩,Z1184,(R u121 Z2109 121),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z594 u74 74),Z3993,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1440,(R u101 Z2311 101),(R u128 Z3199 128)⟩,⟨⟨(R u65 Z845 65),Z4082,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2483,Z3505⟩,⟨⟨Z999,Z4157,Z999,Z999⟩,Z1866,Z2689,Z3721⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3918,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1213,Z2179,(R u121 Z2939 121)⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4012,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1528,Z2366,(R Z3263 u123 123)⟩,⟨⟨(R u26 Z882 26),Z4102,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u101 (R u65 Z1692 65) 101),Z2548,Z3545⟩,⟨(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1123,Z1958,Z2784⟩,⟨⟨Z386,(R Z3943 u12 12),Z386,Z386⟩,Z1341,Z2252,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z746 71),Z4051,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2415,Z3322⟩,⟨⟨Z932,Z4123,Z932,Z932⟩,Z1765,Z2593,Z3615⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z3875,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R u71 Z1158 71),(R u56 Z2031 56),Z2824⟩,⟨⟨Z529,Z3980,Z529,Z529⟩,(R Z1391 u123 123),Z2269,(R u121 Z3149 121)⟩,⟨⟨Z802,Z4068,Z802,Z802⟩,Z1590,Z2450,Z3390⟩,⟨⟨Z968,Z4142,Z968,Z968⟩,(R Z1839 u52 52),(R Z2642 u123 123),Z3658⟩⟩,⟨⟨⟨Z285,Z3901,Z285,Z285⟩,(R u56 Z1191 56),Z2148,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z598 u74 74),Z3998,(R Z598 u74 74),(R Z598 u74 74)⟩,(R Z1468 u30 30),(R u101 Z2320 101),Z3225⟩,⟨⟨(R u65 Z853 65),Z4088,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u128 Z1636 128),(R u57 Z2497 57),Z3512⟩,⟨⟨Z1006,(R Z4165 u60 60),Z1006,Z1006⟩,Z1870,(R Z2696 u120 120),Z3733⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3923,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1225,Z2188,(R u121 Z2943 121)⟩,⟨⟨Z705,Z4034,Z705,Z705⟩,(R (R Z1547 u78 78) u90 90),(R Z2378 u78 78),(R u128 Z3296 128)⟩,⟨⟨Z897,Z4106,Z897,Z897⟩,Z1712,(R (R Z2563 u52 52) u58 58),Z3568⟩,⟨Z1054,(R u37 Z1908 37),(R u56 Z2755 56),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,(R u37 Z1914 37),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z344 7),Z3928,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2196 u59 59),(R u121 Z2975 121)⟩,⟨⟨(R u7 Z720 7),Z4039,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1555,Z2385,(R u128 Z3306 128)⟩,⟨⟨(R Z911 u90 90),Z4112,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1750,Z2570,Z3575⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,Z1128,(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨(R u65 Z431 65),(R Z3948 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1366 u28 28) u59 59),Z2258,(R u57 Z3117 57)⟩,⟨⟨Z758,(R Z4056 u42 42),Z758,Z758⟩,Z1577,Z2430,Z3333⟩,⟨⟨Z944,Z4130,Z944,Z944⟩,Z1813,(R (R Z2615 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨Z182,Z3880,Z182,Z182⟩,(R u71 Z1169 71),Z2064,(R Z2855 u120 120)⟩,⟨⟨Z545,Z3986,Z545,Z545⟩,Z1427,(R u37 Z2285 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z814 1),Z4073,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1597,(R Z2460 u64 64),Z3452⟩,⟨⟨Z982,Z4148,Z982,Z982⟩,Z1852,Z2676,Z3666⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3908,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1199,(R Z2167 u74 74),(R u57 Z2927 57)⟩,⟨⟨Z644,Z4004,Z644,Z644⟩,Z1475,(R u14 Z2339 14),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u26 Z866 26),Z4093,(R u26 Z866 26),(R u26 Z866 26)⟩,(R u128 Z1648 128),(R u121 Z2519 121),Z3524⟩,⟨Z1020,(R u101 Z1891 101),(R u37 Z2710 37),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1075 u69 69),(R u101 Z1933 101),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z363 71),(R Z3934 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1276 121),(R Z2221 u123 123),(R u128 Z3089 128)⟩,⟨⟨Z728,Z4043,Z728,Z728⟩,Z1559,Z2392,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨(R Z916 u90 90),Z4116,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1755,Z2583,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2011,Z2806⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R Z3952 u12 12),(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,Z1378,Z2262,(R u121 Z3132 121)⟩,⟨⟨(R u14 Z772 14),Z4060,(R u14 Z772 14),(R u14 Z772 14)⟩,Z1582,Z2435,Z3352⟩,⟨⟨Z950,(R Z4134 u42 42),Z950,Z950⟩,Z1819,(R Z2620 u59 59),Z3644⟩⟩,⟨⟨⟨Z187,Z3884,Z187,Z187⟩,(R u71 Z1175 71),(R u121 Z2100 121),(R u56 Z2863 56)⟩,⟨⟨Z589,(R Z3990 u42 42),Z589,Z589⟩,Z1437,(R u101 Z2304 101),(R u128 Z3186 128)⟩,⟨⟨(R u1 Z827 1),Z4078,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1606,(R u128 Z2475 128),Z3489⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z4153,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,Z1859,Z2683,Z3716⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3914,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1203,Z2172,(R u121 Z2932 121)⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4009,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1497,(R u14 Z2349 14),(R u128 Z3241 128)⟩,⟨⟨(R u26 Z875 26),Z4099,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3530⟩,⟨Z1025,(R u101 Z1898 101),(R u101 Z2734 101),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1102 u30 30),(R u101 Z1939 101),Z2772⟩,⟨⟨(R u71 Z368 71),Z3938,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1282 u90 90),(R (R (R Z2247 u12 12) u42 42) u60 60),(R u128 Z3097 128)⟩,⟨⟨(R u71 Z740 71),Z4048,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1564,Z2404,Z3319⟩,⟨⟨Z922,Z4120,Z922,Z922⟩,Z1760,Z2590,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),(R u56 Z2028 56),(R u56 Z2813 56)⟩,⟨⟨Z523,(R (R Z3957 u12 12) u60 60),Z523,Z523⟩,Z1388,Z2266,(R u121 Z3142 121)⟩,⟨⟨Z790,Z4065,Z790,Z790⟩,Z1586,Z2444,Z3385⟩,⟨⟨Z961,(R Z4139 u42 42),Z961,Z961⟩,Z1829,Z2630,Z3653⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z3896 u12 12),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u56 Z1186 56),Z2112,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z595 u74 74),Z3994,(R Z595 u74 74),(R Z595 u74 74)⟩,(R Z1441 u90 90),(R u101 Z2313 101),(R u128 Z3200 128)⟩,⟨⟨(R u65 Z847 65),(R Z4085 u42 42),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1630 u30 30) u64 64),Z2488,Z3508⟩,⟨⟨Z1000,(R Z4159 u60 60),Z1000,Z1000⟩,Z1867,Z2693,Z3722⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3920,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1219,Z2181,(R u121 Z2940 121)⟩,⟨⟨(R u14 (R u10 Z665 10) 14),(R Z4014 u60 60),(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,Z1530,Z2367,(R u128 Z3291 128)⟩,⟨⟨(R Z887 u2 2),Z4103,(R Z887 u2 2),(R Z887 u2 2)⟩,(R u101 (R u65 Z1698 65) 101),Z2551,Z3563⟩,⟨(R Z1049 u5 5),Z1905,Z2748,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1124,(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨(R u65 Z424 65),(R Z3944 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1358,Z2253,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z748 71),Z4052,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2420,Z3324⟩,⟨⟨Z935,(R Z4126 u60 60),Z935,Z935⟩,Z1773,Z2594,Z3616⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z3876,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,(R u71 Z1161 71),Z2052,Z2832⟩,⟨⟨Z535,Z3982,Z535,Z535⟩,(R Z1392 u123 123),Z2270,(R u121 Z3150 121)⟩,⟨⟨Z803,Z4069,Z803,Z803⟩,Z1591,Z2453,Z3397⟩,⟨⟨Z969,(R Z4144 u60 60),Z969,Z969⟩,(R Z1841 u52 52),(R Z2644 u123 123),Z3660⟩⟩,⟨⟨⟨Z289,Z3902,Z289,Z289⟩,Z1193,Z2154,(R u57 Z2923 57)⟩,⟨⟨(R u14 Z602 14),Z4000,(R u14 Z602 14),(R u14 Z602 14)⟩,(R Z1469 u30 30),Z2325,Z3226⟩,⟨⟨(R u65 Z856 65),Z4089,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u128 Z1639 128),(R u57 Z2499 57),Z3514⟩,⟨⟨Z1012,(R Z4166 u60 60),Z1012,Z1012⟩,(R u37 Z1876 37),(R Z2698 u120 120),Z3739⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3924,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1232 u120 120),(R Z2191 u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z707 7),Z4035,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1549 u78 78) u90 90),(R Z2379 u78 78),(R u128 Z3297 128)⟩,⟨⟨Z902,Z4107,Z902,Z902⟩,Z1724,(R (R Z2565 u52 52) u58 58),Z3569⟩,⟨Z1056,(R u37 Z1910 37),(R u56 Z2757 56),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),(R u37 Z1915 37),(R u56 Z2765 56)⟩,⟨⟨Z360,Z3929,Z360,Z360⟩,(R u57 Z1248 57),(R Z2217 u123 123),(R u121 Z2977 121)⟩,⟨⟨(R u7 Z722 7),Z4040,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1556,Z2386,(R u128 Z3309 128)⟩,⟨⟨(R Z912 u90 90),Z4113,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1752,Z2573,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨(R Z436 u74 74),(R Z3949 u12 12),(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1367 u59 59),Z2259,(R u57 Z3118 57)⟩,⟨⟨(R u14 Z761 14),Z4057,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1579,Z2432,Z3335⟩,⟨⟨Z945,Z4131,Z945,Z945⟩,Z1814,(R (R Z2616 u52 52) u59 59),Z3632⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R Z2856 u120 120)⟩,⟨⟨Z577,Z3987,Z577,Z577⟩,Z1428,(R u37 Z2287 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z817 1),Z4074,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1598,(R Z2461 u64 64),Z3467⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4150 u60 60),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z1853,Z2677,Z3668⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3909,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1200 56),(R Z2168 u74 74),(R u57 Z2928 57)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4005,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1494,Z2343,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z868,Z4094,Z868,Z868⟩,(R u128 Z1650 128),(R u121 Z2523 121),Z3525⟩,⟨Z1021,(R u101 Z1892 101),(R u37 Z2716 37),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u101 Z1936 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z365 71),Z3935,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1277 121),(R Z2222 u123 123),(R u128 Z3091 128)⟩,⟨⟨(R u71 Z733 71),Z4044,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1560,Z2394,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z917,Z4117,Z917,Z917⟩,Z1756,Z2586,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1141 7),(R u56 Z2023 56),(R u56 Z2807 56)⟩,⟨⟨(R (R Z515 u9 9) u12 12),(R Z3953 u12 12),(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,Z1379,Z2263,(R u121 Z3136 121)⟩,⟨⟨(R u14 Z773 14),(R Z4062 u60 60),(R u14 Z773 14),(R u14 Z773 14)⟩,Z1583,Z2437,Z3353⟩,⟨⟨Z952,(R Z4135 u42 42),Z952,Z952⟩,Z1820,Z2624,Z3645⟩⟩,⟨⟨⟨Z188,Z3885,Z188,Z188⟩,Z1177,(R u121 Z2102 121),(R u56 Z2869 56)⟩,⟨⟨Z590,Z3991,Z590,Z590⟩,Z1438,(R u101 Z2307 101),(R u128 Z3187 128)⟩,⟨⟨Z833,Z4079,Z833,Z833⟩,Z1614,(R u128 Z2478 128),Z3500⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z4155 u60 60),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z1860,Z2687,Z3718⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3915,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1209,Z2175,(R u121 Z2933 121)⟩,⟨⟨(R u14 Z656 14),Z4010,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1498,Z2356,(R u128 Z3246 128)⟩,⟨⟨Z877,Z4100,Z877,Z877⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3531⟩,⟨Z1028,(R u101 Z1899 101),(R u101 Z2736 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1104,(R u101 Z1940 101),Z2773⟩,⟨⟨(R u71 Z369 71),(R Z3940 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u26 (R u10 Z1296 10) 26),Z2250,(R Z3102 u123 123)⟩,⟨⟨(R u71 Z742 71),Z4049,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1565,Z2409,Z3320⟩,⟨⟨Z924,Z4121,Z924,Z924⟩,Z1761,Z2591,Z3613⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u7 Z1148 7),Z2029,(R u56 Z2815 56)⟩,⟨⟨Z525,(R Z3958 u12 12),Z525,Z525⟩,(R Z1389 u123 123),Z2267,(R u121 Z3143 121)⟩,⟨⟨Z791,Z4066,Z791,Z791⟩,Z1588,Z2446,Z3386⟩,⟨⟨Z964,Z4140,Z964,Z964⟩,Z1831,Z2636,Z3654⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3899,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1187,Z2144,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z596 u74 74),(R Z3996 u60 60),(R Z596 u74 74),(R Z596 u74 74)⟩,(R Z1442 u90 90),(R u101 Z2316 101),Z3209⟩,⟨⟨(R u65 Z849 65),(R Z4086 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2490 57),Z3509⟩,⟨⟨Z1004,Z4160,Z1004,Z1004⟩,Z1868,(R Z2694 u120 120),Z3724⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3921 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1220,Z2183,(R u121 Z2941 121)⟩,⟨⟨(R u14 Z667 14),Z4015,(R u14 Z667 14),(R u14 Z667 14)⟩,Z1535,Z2372,(R u128 Z3293 128)⟩,⟨⟨Z891,Z4104,Z891,Z891⟩,(R u101 (R u65 Z1703 65) 101),Z2560,Z3564⟩,⟨Z1050,(R u37 Z1906 37),Z2753,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨(R u65 Z427 65),(R Z3945 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1363 u28 28) u59 59),Z2255,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z749 71),Z4053,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,Z2424,Z3325⟩,⟨⟨Z938,(R Z4127 u60 60),Z938,Z938⟩,Z1787,Z2607,Z3617⟩⟩,⟨⟨⟨Z178,Z3877,Z178,Z178⟩,(R u71 Z1163 71),Z2055,Z2843⟩,⟨⟨Z538,Z3983,Z538,Z538⟩,(R Z1393 u123 123),Z2276,Z3158⟩,⟨⟨(R Z806 u78 78),(R Z4070 u42 42),(R Z806 u78 78),(R Z806 u78 78)⟩,Z1592,(R Z2456 u64 64),Z3424⟩,⟨⟨Z970,Z4145,Z970,Z970⟩,(R Z1843 u52 52),(R Z2645 u123 123),Z3661⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3905,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u56 Z1195 56),Z2164,(R u57 Z2924 57)⟩,⟨⟨(R u14 Z609 14),Z4001,(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1470 u30 30),Z2329,Z3227⟩,⟨⟨Z859,Z4090,Z859,Z859⟩,(R u128 Z1641 128),(R u57 Z2503 57),Z3515⟩,⟨⟨Z1017,Z4167,Z1017,Z1017⟩,(R u37 (R Z1888 u5 5) 37),(R Z2699 u120 120),Z3752⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3925,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,(R Z2193 u59 59),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u7 Z710 7),Z4036,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1552 u78 78) u90 90),(R Z2381 u78 78),(R u128 Z3300 128)⟩,⟨⟨Z903,Z4108,Z903,Z903⟩,(R (R Z1734 u2 2) u42 42),(R Z2566 u58 58),Z3570⟩,⟨Z1058,(R u37 Z1911 37),Z2758,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
