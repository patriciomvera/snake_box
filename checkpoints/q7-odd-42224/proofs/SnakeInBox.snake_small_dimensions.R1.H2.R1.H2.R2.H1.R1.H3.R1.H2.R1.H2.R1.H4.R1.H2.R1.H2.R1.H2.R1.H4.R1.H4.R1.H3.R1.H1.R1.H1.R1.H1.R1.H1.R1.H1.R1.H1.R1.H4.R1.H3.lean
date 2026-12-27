import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 126458870415456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356211759) (lf 13134568226422339960868)) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (lf 125906229502117) (lf 12027736546106338197510) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 92369446043676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532859376786243596) (lf 51132995510293) (lf 1153060608667254972)) (node (node (lf 102815008776339) (lf 116560447045686) (lf 102815008776339) (lf 102815008776339)) (lf 3959840803) (lf 123709890978005) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 106115691372719) (lf 13208337187768711561254)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 100616656707747) (lf 1794243) (lf 7449976913)) (node (node (lf 117110136283269) (lf 138548935098396) (lf 117110136283269) (lf 117110136283269)) (lf 4228259887) (lf 1777753) (lf 3162371)) (node (node (lf 121506840682645) (lf 138550948364346) (lf 121506840682645) (lf 121506840682645)) (lf 1396149973036711974) (lf 9298167940976811344076) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 141300197630113) (lf 136904835915945)) (node (node (lf 14026940553) (lf 1695879) (lf 14026940553) (lf 14026940553)) (lf 10920940892388331913224) (lf 14832738501) (lf 1666398938913718322)) (node (node (lf 7896026205551422750854) (lf 138549740404776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3288719405) (lf 1117015867454570648) (lf 3514795)) (node (node (lf 6375596059) (lf 15033172035) (lf 6375596059) (lf 6375596059)) (lf 104466222637210) (lf 1843297) (lf 3178801))) (node (node (node (lf 2751668233) (lf 3539307) (lf 2751668233) (lf 2751668233)) (lf 55528894275589) (lf 6778626117) (lf 68726792478821)) (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 102816082665643) (lf 663629) (lf 1007707)) (node (node (lf 720660063086346376) (lf 105565196386356) (lf 720660063086346376) (lf 720660063086346376)) (lf 106114751783085) (lf 53332555816989) (lf 3490065)) (node (node (lf 1318945) (lf 15435874383) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 9445746397716005191840) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 16644866148) (lf 106113677910173) (lf 106113677910173)) (lf 4362592287) (lf 130307497435301)) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (lf 1368103) (lf 5436399625) (lf 1957999)) (node (node (lf 99516339626131) (lf 102265050841116) (lf 99516339626131) (lf 99516339626131)) (lf 130304007577765) (lf 12544200348022960848916) (lf 210014909087806)) (node (node (lf 981886983952621714) (lf 126456051843126) (lf 981886983952621714) (lf 981886983952621714)) (lf 169328347856932) (lf 121510733455517) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624773784) (lf 864796144030826654) (lf 7047274597)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (lf 8486285992611741450374) (lf 1679437) (lf 1657385143260479568)) (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 6510288921) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 13893107776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3424553))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 29140078338083) (lf 9445602264933595480224) (lf 136355080093864)) (node (node (lf 1204243) (lf 1753223) (lf 1204243) (lf 1204243)) (lf 1044928033423917192) (lf 14832738445) (lf 1892567)) (node (node (lf 48929945346069) (lf 105564659515436) (lf 48929945346069) (lf 48929945346069)) (lf 35737416605737) (lf 6241869851) (lf 3178765)) (node (node (lf 86441664369572614550798358) (lf 15435874371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187765) (lf 53332690018337) (lf 3473717))) (node (node (node (lf 756683911430455428) (lf 3441009) (lf 756683911430455428) (lf 756683911430455428)) (lf 99517145063587) (lf 6778560517) (lf 7315693645)) (node (node (lf 46732801122323) (lf 102264782405656) (lf 46732801122323) (lf 46732801122323)) (lf 102816082649251) (lf 6510223377) (lf 2072701)) (node (node (lf 972865490711117960) (lf 14362771508) (lf 972865490711117960) (lf 972865490711117960)) (lf 106114751766673) (lf 53332555767885) (lf 3195157)) (node (node (lf 53328528793625) (lf 14363033684) (lf 53328528793625) (lf 53328528793625)) (lf 103915996946589) (lf 6913040483) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 16913465468) (lf 123708011454623) (lf 123708011454623)) (lf 4228341807) (lf 127558718357668)) (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (lf 56628540153895) (lf 12101532535097922191368) (lf 909415)) (node (node (lf 99516339658901) (lf 10469629980) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488486564) (lf 119311307415701) (lf 141304224751841)) (node (node (lf 10478164982626875818004) (lf 12482797626) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 169328347742228) (lf 123709890928797) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (lf 2617548835) (lf 1441187619047604256) (lf 7047274537)) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (lf 26940786663461) (lf 6241755205) (lf 1657385142991847472)) (node (node (lf 30238650327059) (lf 11274936360) (lf 30238650327059) (lf 30238650327059)) (lf 12819243183) (lf 136904298930391) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 125357211287616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11584834533905444192282) (lf 6510338079) (lf 3244331))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (lf 24741763391493) (lf 565315) (lf 7449960491)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 25841543503907) (lf 778319) (lf 17249018073)) (node (node (lf 10330320810210796666888) (lf 14362705964) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362477613) (lf 104576584825608357357961242) (lf 3244303)) (node (node (lf 14966595743) (lf 16912449603) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 12986944728738332016672) (lf 3408183))) (node (node (node (lf 42334217707533) (lf 3539313) (lf 42334217707533) (lf 42334217707533)) (lf 125906229436579) (lf 55531042021381) (lf 7315497005)) (node (node (lf 29138736029701) (lf 10201194520) (lf 29138736029701) (lf 29138736029701)) (lf 1417261) (lf 114912791199888) (lf 1711436586065690716)) (node (node (lf 50031738724379) (lf 16644472884) (lf 50031738724379) (lf 50031738724379)) (lf 864788446912512144) (lf 53332555702301) (lf 3293463)) (node (node (lf 53328528777241) (lf 16644735060) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 6913024035) (lf 3522881)))) (node (node (node (node (lf 1597603) (lf 3277139) (lf 1597603) (lf 1597603)) (lf 106113677893777) (lf 96111964126363120197550110) (lf 61029808365607)) (node (node (lf 1302663) (lf 3473791) (lf 1302663) (lf 1302663)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 7449927727)) (node (node (lf 117110136316053) (lf 123155772080156) (lf 117110136316053) (lf 117110136316053)) (lf 8707709976289488437388) (lf 118761551593620) (lf 141304157634784)) (node (node (lf 88521223397517) (lf 123157785346106) (lf 88521223397517) (lf 88521223397517)) (lf 103366241058964) (lf 139103053717709) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 1441187619047604256) (lf 7047258153)) (node (node (lf 11879456909) (lf 12885426183) (lf 11879456909) (lf 11879456909)) (lf 10920688686960707141640) (lf 100344827939109294114897932) (lf 1007667)) (node (node (lf 100615985504407) (lf 123156577386536) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 123709622493337) (lf 3424517)) (node (node (lf 4228128799) (lf 14227767363) (lf 4228128799) (lf 4228128799)) (lf 94905178124557991190806554) (lf 122610245099679) (lf 3391789))) (node (node (node (lf 2751537157) (lf 3359083) (lf 2751537157) (lf 2751537157)) (lf 55528088969221) (lf 1614019) (lf 1941613)) (node (node (lf 10403111059) (lf 2031751) (lf 10403111059) (lf 10403111059)) (lf 58827831861283) (lf 1827023) (lf 8389615723)) (node (node (lf 10330573015638421438472) (lf 16644407340) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3288670225) (lf 122060556427418) (lf 3375377)) (node (node (lf 12819095703) (lf 1753167) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 141302345474265) (lf 3522871))) (node (node (node (lf 42334217805837) (lf 3539315) (lf 42334217805837) (lf 42334217805837)) (lf 99517145063557) (lf 954875284410613892) (lf 139104127639781)) (node (node (lf 46731190509573) (lf 125354526933016) (lf 46731190509573) (lf 46731190509573)) (lf 26941055082509) (lf 1744981) (lf 140754468831452)) (node (node (lf 102815008792731) (lf 12214362166) (lf 102815008792731) (lf 102815008792731)) (lf 3557187603) (lf 68725718556701) (lf 3473689)) (node (node (lf 35736342700049) (lf 15436791910) (lf 35736342700049) (lf 35736342700049)) (lf 35738356244535) (lf 13134568226422340206660) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 16644833376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211743) (lf 130307766132933)) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (lf 125905692565637) (lf 963883583311200390) (lf 130307497500845)) (node (node (lf 86321931657363) (lf 94568469331996) (lf 86321931657363) (lf 86321931657363)) (lf 97318390292621) (lf 12544200349672429731908) (lf 8255299679)) (node (node (lf 120409073901723) (lf 14362787894) (lf 120409073901723) (lf 120409073901723)) (lf 3959840787) (lf 139103322218715) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (lf 123708011454617) (lf 106115691372703) (lf 13208364209916567142438)) (node (node (lf 2214731789) (lf 10469212167) (lf 2214731789) (lf 2214731789)) (lf 127004935774371) (lf 1925315) (lf 7449976881)) (node (node (lf 6641530511650192507012) (lf 94569274638376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449485359) (lf 6510288981) (lf 3195139)) (node (node (lf 121506840682637) (lf 12885450816) (lf 121506840682637) (lf 121506840682637)) (lf 1396149973036711958) (lf 8265136760400524181660) (lf 3309863))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (lf 24741763391523) (lf 869299194305052832) (lf 136904835899561)) (node (node (lf 11879587985) (lf 14227767303) (lf 11879587985) (lf 11879587985)) (lf 792726454291169416) (lf 15906480325) (lf 2040039)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (lf 35737416622121) (lf 1117015867454554264) (lf 3522821)) (node (node (lf 4228112407) (lf 15033983072) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 53332690051161) (lf 3375413))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (lf 88253503491431971867082756) (lf 5167947781) (lf 59930565189677)) (node (node (lf 46730922074131) (lf 94568200896536) (lf 46730922074131) (lf 46730922074131)) (lf 102815948431523) (lf 6510223437) (lf 1007675)) (node (node (lf 972865490711134356) (lf 12080144436) (lf 972865490711134356) (lf 972865490711134356)) (lf 106114751783081) (lf 68725718605909) (lf 3358995)) (node (node (lf 18144022470681) (lf 2031695) (lf 18144022470681) (lf 18144022470681)) (lf 106115557073053) (lf 9445746397716005126304) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148527) (lf 129757943210180)) (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (lf 30239321546787) (lf 5436383241) (lf 7449960551)) (node (node (lf 117108525670547) (lf 105563585773596) (lf 117108525670547) (lf 117108525670547)) (lf 130304812916909) (lf 12544200349672429617172) (lf 210014908956734)) (node (node (lf 1286173) (lf 16644489270) (lf 1286173) (lf 1286173)) (lf 169328347856916) (lf 139103053766813) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624741008) (lf 860289795624386718) (lf 7047274597)) (node (node (lf 5435957257) (lf 11543085063) (lf 5435957257) (lf 5435957257)) (lf 8486322024707362447494) (lf 5436448837) (lf 1657385143260479536)) (node (node (lf 17044108140563) (lf 105564391079976) (lf 17044108140563) (lf 17044108140563)) (lf 7449468967) (lf 123709622509781) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819292327) (lf 9298167940976408625308) (lf 3457321))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (lf 55528357404707) (lf 1153027620231053472) (lf 1925227)) (node (node (lf 1543675923) (lf 15033171975) (lf 1543675923) (lf 1543675923)) (lf 1044931881915957384) (lf 15906480269) (lf 1892535)) (node (node (lf 18143619768329) (lf 13087637548) (lf 18143619768329) (lf 18143619768329)) (lf 26941055115281) (lf 6376087635) (lf 3326221)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 53332689952801) (lf 3506485))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (lf 125905424130211) (lf 55531042086981) (lf 7315693613)) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (lf 129205167055019) (lf 663569) (lf 1711436586065690716)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 106114751733905) (lf 68725987057749) (lf 3211543)) (node (node (lf 53330676293663) (lf 123159530176596) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 7181475939) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 4228341791) (lf 129757741613220)) (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239724199971) (lf 12101532535098593296392) (lf 7449927727)) (node (node (lf 117108525703317) (lf 13892812828) (lf 117108525703317) (lf 117108525703317)) (lf 8707655931444491223180) (lf 121510330671253) (lf 141304224751809)) (node (node (lf 10478164980977407000588) (lf 13087752250) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12617949348) (lf 139103322218701) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3293535) (lf 13221568645) (lf 13221568645)) (lf 2885984291) (lf 175926223028272) (lf 7047274537)) (node (node (lf 82209907429036952849055752) (lf 12214255623) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57727112241189) (lf 5167947789) (lf 1657384043480219696)) (node (node (lf 10256524826167014998022) (lf 13892911144) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11745452199) (lf 123709622509721) (lf 3350935)) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (lf 11585104751532957909034) (lf 12913153249393756454942) (lf 3260715))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 55528357437477) (lf 581699) (lf 109412288176133265261609002)) (node (node (lf 82814444134824463330082835) (lf 15435874311) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438747504683) (lf 909391) (lf 16712016089)) (node (node (lf 10330573015638421454868) (lf 123156845821996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3288702993) (lf 14967087323) (lf 3260687)) (node (node (lf 10671579287) (lf 16913031292) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 12986944727638820388896) (lf 3424567))) (node (node (node (lf 24740957888517) (lf 3359091) (lf 24740957888517) (lf 24740957888517)) (lf 99517413531813) (lf 125908377247941) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 26941055131685) (lf 6107603027) (lf 1711436586065690716)) (node (node (lf 10404368998033204142098) (lf 138550545711156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691421747) (lf 68725987057693) (lf 3375385)) (node (node (lf 35736342732817) (lf 138552693194836) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401632412) (lf 1876069) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863938193) (lf 106115691405495) (lf 56631493189671)) (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (lf 88859811084653856798556166) (lf 1679555) (lf 131407344877774)) (node (node (lf 99516339626117) (lf 125354795368476) (lf 99516339626117) (lf 99516339626117)) (lf 1433647) (lf 120960574849172) (lf 141304157634752)) (node (node (lf 121506840682651) (lf 125356808634426) (lf 121506840682651) (lf 121506840682651)) (lf 103366241058964) (lf 121510330736797) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 175926222913568) (lf 860201)) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (lf 10920940892388331929636) (lf 14027432133) (lf 811091)) (node (node (lf 118208171548823) (lf 125355600674856) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 136903762026649) (lf 3449251)) (node (node (lf 6375612447) (lf 14228676692) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 1008928926708908190) (lf 3440941))) (node (node (node (lf 22541666230281) (lf 3391851) (lf 22541666230281) (lf 22541666230281)) (lf 29140078338053) (lf 1630403) (lf 7315742821)) (node (node (lf 84672462880915) (lf 16912449543) (lf 84672462880915) (lf 84672462880915)) (lf 10994520702001000833058) (lf 1958095) (lf 8389615707)) (node (node (lf 119307817394327) (lf 138550008840236) (lf 119307817394327) (lf 119307817394327)) (lf 4362477585) (lf 1810525) (lf 3408145)) (node (node (lf 14966579351) (lf 1753295) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 141302345474257) (lf 3359035))) (node (node (node (lf 9887797112474236461060) (lf 3252619) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125906229469349) (lf 1026932878448541828) (lf 130307900350637)) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (lf 59926403915789) (lf 51132995625029) (lf 140754468831420)) (node (node (lf 120407194837147) (lf 13087719478) (lf 120407194837147) (lf 120407194837147)) (lf 3959873587) (lf 68725718491165) (lf 3490073)) (node (node (lf 53328528744465) (lf 2031830) (lf 53328528744465) (lf 53328528744465)) (lf 35738356244527) (lf 13134568226422340206628) (lf 3342663))))) (node (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 138553498501216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 4362592311) (lf 130307766132901)) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (lf 125906229436549) (lf 1035941177349128326) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 130303739125901) (lf 12544200349672429731860) (lf 7449862207)) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (lf 1482805) (lf 123709890977949) (lf 3277083))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (lf 123708011454609) (lf 105015911309487) (lf 1071984270166769830)) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (lf 100617059377319) (lf 1925339) (lf 7449944113)) (node (node (lf 7822122132367603810436) (lf 98967321215016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3154468903) (lf 53332287332377) (lf 3227907)) (node (node (lf 121508719763613) (lf 13087801408) (lf 121508719763613) (lf 121508719763613)) (lf 1396146124410372118) (lf 9298167940976811344028) (lf 3375401))) (node (node (node (lf 188423) (lf 3539297) (lf 188423) (lf 188423)) (lf 29139809902627) (lf 1153027620231151792) (lf 136355080093924)) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (lf 1044931881915957412) (lf 13758931085) (lf 2040023)) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (lf 3288719401) (lf 1794139) (lf 3547567)) (node (node (lf 6375596055) (lf 15301640259) (lf 6375596055) (lf 6375596055)) (lf 103366643761306) (lf 53332690051153) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 3375473) (lf 92919001391241) (lf 92919001391241)) (lf 88255274378863047984037892) (lf 6778691653) (lf 68726792478765)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 129204227498147) (lf 5436448785) (lf 8255266875)) (node (node (lf 972861642219094152) (lf 12080242740) (lf 972861642219094152) (lf 972861642219094152)) (lf 106114751766697) (lf 51133398294557) (lf 3490067)) (node (node (lf 35736342749213) (lf 2031823) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472877) (lf 9445746397715736690848) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 16644882534) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148511) (lf 129757943210148)) (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (lf 56627600613411) (lf 12101532535098593296452) (lf 909419)) (node (node (lf 117110136283283) (lf 10469531676) (lf 117110136283283) (lf 117110136283283)) (lf 130303739076749) (lf 121510599237829) (lf 210014103650366)) (node (node (lf 18143888236565) (lf 138550679928886) (lf 18143888236565) (lf 18143888236565)) (lf 1387137825643986964) (lf 123709890928845) (lf 3440925))) (node (node (node (lf 78582687194285503361908741) (lf 3211615) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8265006124671490523280) (lf 1581121) (lf 57731273498665)) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (lf 8486322024707295297670) (lf 6241787981) (lf 13577299093589848621104)) (node (node (lf 30238247673875) (lf 11274838056) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 136903762043093) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 14362869824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104465886920854) (lf 1826911) (lf 3522857))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (lf 55528894275619) (lf 1153027620096835744) (lf 7449976939)) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (lf 1044931881915941000) (lf 663631) (lf 1761463)) (node (node (lf 48930482233367) (lf 11543371820) (lf 48930482233367) (lf 48930482233367)) (lf 3288703017) (lf 6376087579) (lf 3162383)) (node (node (lf 10805829783) (lf 2031683) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 12986944728738600517712) (lf 3522869))) (node (node (node (lf 24740152582149) (lf 3482023) (lf 24740152582149) (lf 24740152582149)) (lf 99517413499043) (lf 46734412128261) (lf 8389501005)) (node (node (lf 29139004497941) (lf 10201096216) (lf 29139004497941) (lf 29139004497941)) (lf 129205167022243) (lf 6510223377) (lf 208915598884972)) (node (node (lf 32437673631771) (lf 125356405981236) (lf 32437673631771) (lf 32437673631771)) (lf 797232803100295312) (lf 53332555767837) (lf 3227927)) (node (node (lf 18143888220177) (lf 125358553464916) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971869) (lf 6778806307) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3539277) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 4228309039) (lf 1062977070777794724)) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (lf 56628540137507) (lf 12101532535098593280008) (lf 909359)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (lf 8707709976289488486540) (lf 120960776315076) (lf 141304224555201)) (node (node (lf 10478164982626875768844) (lf 116560715481146) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12617949332) (lf 123709890863261) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (lf 2886000675) (lf 175926223028256) (lf 860261)) (node (node (lf 9731940489) (lf 12214919222) (lf 9731940489) (lf 9731940489)) (lf 26940786663433) (lf 7315628109) (lf 1007715)) (node (node (lf 10256632915856606773254) (lf 116559507521576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819226795) (lf 136903762043033) (lf 3391749)) (node (node (lf 2214846491) (lf 16644571200) (lf 2214846491) (lf 2214846491)) (lf 11585104751532957909018) (lf 123710025195735) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3408231) (lf 22541666164741) (lf 22541666164741)) (lf 29139809902597) (lf 680003) (lf 15906726059)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 32438613270563) (lf 1712335) (lf 140754200363224)) (node (node (lf 10330573011789929414664) (lf 125355869110316) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35737416572945) (lf 14832853147) (lf 3293455)) (node (node (lf 12819095707) (lf 14227767375) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 141302345490653) (lf 3473719))) (node (node (node (lf 42333143932933) (lf 3391859) (lf 42333143932933) (lf 42333143932933)) (lf 95119098552453) (lf 125908377182341) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 14362542104) (lf 46732801155093) (lf 46732801155093)) (lf 59926672416811) (lf 5704933395) (lf 208915598770268)) (node (node (lf 10404369013426501156891) (lf 102266795671606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3959857203) (lf 68725718556749) (lf 3408153)) (node (node (lf 53328528777233) (lf 15034138720) (lf 53328528777233) (lf 53328528777233)) (lf 9298010295745849426076) (lf 57731139018789) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 106115691405487) (lf 13208364209916567371846)) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (lf 88859811120685952352403462) (lf 1794253) (lf 131407344681134)) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (lf 3288719403) (lf 990910679573102740) (lf 141304157438144)) (node (node (lf 121506572230805) (lf 126456320278586) (lf 121506572230805) (lf 121506572230805)) (lf 1499191) (lf 139103053717661) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 11476983971) (lf 141300197744817) (lf 136904835916005)) (node (node (lf 10805715081) (lf 1105987) (lf 10805715081) (lf 10805715081)) (lf 10920940888539839889416) (lf 14832771277) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 126455112319016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1450033) (lf 136904298930329) (lf 3457285)) (node (node (lf 2080595991) (lf 1753155) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 1008928926440472734) (lf 3457325))) (node (node (node (lf 1677860873) (lf 3441003) (lf 1677860873) (lf 1677860873)) (lf 55528894341157) (lf 1613893) (lf 8389501035)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 10994736874783114616866) (lf 1712209) (lf 8389615675)) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (lf 91880723694654925561987088) (lf 53332555817045) (lf 3440913)) (node (node (lf 14966841503) (lf 15033172047) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 9445746397716005191888) (lf 3391803))) (node (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (lf 125905424130181) (lf 1026937276495052932) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 16644243480) (lf 46732801122309) (lf 46732801122309)) (lf 11068532859376786292772) (lf 51132995624981) (lf 140754468700348)) (node (node (lf 102814874558611) (lf 12214460470) (lf 102814874558611) (lf 102814874558611)) (lf 3691405347) (lf 105181121531399715726917660) (lf 3522841)) (node (node (lf 53330676293657) (lf 16913186940) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244511) (lf 13134550210374361710628) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 4362592303) (lf 128108474179749)) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (lf 8412490009117514285188) (lf 5973270597) (lf 1067481769849749676)) (node (node (lf 117108257235091) (lf 100066027552796) (lf 117108257235091) (lf 117108257235091)) (lf 97318390243469) (lf 12544182333624451366932) (lf 210014909087838)) (node (node (lf 981871590655615122) (lf 125356540198966) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387137825643986964) (lf 139103053766869) (lf 3326235))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (lf 8264866511433774596240) (lf 105015911309471) (lf 1908841)) (node (node (lf 2214731785) (lf 11274616839) (lf 2214731785) (lf 2214731785)) (lf 127005875298467) (lf 1053962173398220994) (lf 7449747505)) (node (node (lf 7822230218758660702340) (lf 100066832859176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468971) (lf 5973385241) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 12885549120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 3408169))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (lf 55528088969251) (lf 1153027620231151776) (lf 128108541542568)) (node (node (lf 7674638256168252833928) (lf 1753095) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560081976655523119240) (lf 15906611405) (lf 2039991)) (node (node (lf 13745439023113) (lf 102266124582956) (lf 13745439023113) (lf 13745439023113)) (lf 4362477615) (lf 6376104027) (lf 3383707)) (node (node (lf 6375858207) (lf 15302418532) (lf 6375858207) (lf 6375858207)) (lf 104466155389082) (lf 53332690051105) (lf 3424565))) (node (node (node (lf 684626317392527492) (lf 3408241) (lf 684626317392527492) (lf 684626317392527492)) (lf 95119098552483) (lf 5704818693) (lf 8389501029)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (lf 129205167038635) (lf 794705) (lf 8255135803)) (node (node (lf 972865490711134344) (lf 116560312827956) (lf 972865490711134344) (lf 972865490711134344)) (lf 97318390276241) (lf 68725718605853) (lf 3178773)) (node (node (lf 35736342749209) (lf 16912449615) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 9445746396616225063072) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 4228341815) (lf 1062977070777794724)) (node (node (lf 647185) (lf 3539325) (lf 647185) (lf 647185)) (lf 30239724216359) (lf 12101460473105837752328) (lf 7449960495)) (node (node (lf 86321931657349) (lf 13087506460) (lf 86321931657349) (lf 86321931657349)) (lf 6936768500368374268044) (lf 121510599237781) (lf 1720442135247568958)) (node (node (lf 10477894764999764770828) (lf 105565599039546) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1387137825643986964) (lf 139103322218709) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3244383) (lf 10000343173) (lf 10000343173)) (lf 1335331) (lf 35738356162593) (lf 860263)) (node (node (lf 5436088337) (lf 12080021511) (lf 5436088337) (lf 5436088337)) (lf 1384489) (lf 7315529805) (lf 1657385143260282928)) (node (node (lf 30238650343447) (lf 13087604776) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 119311441764505) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 123158187999296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1531963) (lf 6510338139) (lf 3195179))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (lf 29140078370853) (lf 1597507) (lf 7315742763)) (node (node (lf 3422724115) (lf 15301640199) (lf 3422724115) (lf 3422724115)) (lf 1400875) (lf 647239) (lf 17249018089)) (node (node (lf 18143619751945) (lf 116559775957036) (lf 18143619751945) (lf 18143619751945)) (lf 35737416605713) (lf 8255135771) (lf 3211535)) (node (node (lf 12819112095) (lf 2031811) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 12986944728738600517664) (lf 3359031))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565667) (lf 55530505150469) (lf 8389500973)) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (lf 1053937981860438178) (lf 123159329751244) (lf 208915598884956)) (node (node (lf 32437539397651) (lf 126455917625396) (lf 32437539397651) (lf 32437539397651)) (lf 864788446912544912) (lf 68725987057741) (lf 3277079)) (node (node (lf 35736342732825) (lf 126458065109076) (lf 35736342732825) (lf 35736342732825)) (lf 139100905906333) (lf 7181492323) (lf 3506497)))) (node (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (lf 123705863938201) (lf 4228309023) (lf 1892455)) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 56628540203047) (lf 745549) (lf 7449960551)) (node (node (lf 117108257235077) (lf 14362574876) (lf 117108257235077) (lf 117108257235077)) (lf 8707709974640019669132) (lf 120960776315028) (lf 141303956119745)) (node (node (lf 88521223397525) (lf 14362820666) (lf 88521223397525) (lf 88521223397525)) (lf 12148048020) (lf 139103322218653) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (lf 6644097059) (lf 1441187619047604256) (lf 7047258153)) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (lf 57727112224777) (lf 7315496973) (lf 1007699)) (node (node (lf 118207768879251) (lf 14362673192) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 136904298930389) (lf 3416479)) (node (node (lf 2214846487) (lf 138551351017536) (lf 2214846487) (lf 2214846487)) (lf 11585104749883086422042) (lf 123710025162911) (lf 3326251))) (node (node (node (lf 1677795333) (lf 3457383) (lf 1677795333) (lf 1677795333)) (lf 55528894308389) (lf 811075) (lf 130857723322538)) (node (node (lf 10403094675) (lf 2031623) (lf 10403094675) (lf 10403094675)) (lf 58827831877675) (lf 1695943) (lf 1024123)) (node (node (lf 10330573015638421454856) (lf 126455380754476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4362477609) (lf 14967070875) (lf 3326223)) (node (node (lf 14966579355) (lf 14228774996) (lf 14966579355) (lf 14966579355)) (lf 103916399599773) (lf 123710025212065) (lf 3506487))) (node (node (node (lf 42334217674757) (lf 3424627) (lf 42334217674757) (lf 42334217674757)) (lf 125905692598437) (lf 1026937276964839618) (lf 59930162339885)) (node (node (lf 29139004465157) (lf 123155503644696) (lf 29139004465157) (lf 29139004465157)) (lf 24741897609229) (lf 12470404363979179180050) (lf 139104127525053)) (node (node (lf 10404369013426501148690) (lf 105565330604086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3557187619) (lf 51132995575837) (lf 3424537)) (node (node (lf 53330676293661) (lf 15302574180) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 59930162274341) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 106115691405471) (lf 13208364209916567371814)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218610196643) (lf 1925325) (lf 131407076245678)) (node (node (lf 117110136348821) (lf 16644276252) (lf 117110136348821) (lf 117110136348821)) (lf 3288719399) (lf 999917878962077846) (lf 141303889002688)) (node (node (lf 103914654638229) (lf 16644522042) (lf 103914654638229) (lf 103914654638229)) (lf 34638307581975) (lf 139103053652125) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 93469629776035) (lf 141300197744801) (lf 128108608659625)) (node (node (lf 11879456905) (lf 1597575) (lf 11879456905) (lf 11879456905)) (lf 10920940892388331929608) (lf 14027432077) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 16644374568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416622125) (lf 1008925627905638552) (lf 3482023)) (node (node (lf 4228112411) (lf 1753283) (lf 4228112411) (lf 4228112411)) (lf 104466222637226) (lf 1004422578034032798) (lf 3522861))) (node (node (node (lf 2751602697) (lf 3457387) (lf 2751602697) (lf 2751602697)) (lf 55528357404677) (lf 5704884293) (lf 7315742765)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 10994736881380318601250) (lf 6510223437) (lf 1007723)) (node (node (lf 88520954912905) (lf 102266661453876) (lf 88520954912905) (lf 88520954912905)) (lf 97318524526761) (lf 68725987057755) (lf 3457297)) (node (node (lf 8191210140627843104918) (lf 15301640271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 8302034753247350751392) (lf 3440955))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 99517413499013) (lf 1630279) (lf 139104127590605)) (node (node (lf 83417800140907063963435012) (lf 138548666662936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 90673421184014633310388236) (lf 46734814781461) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 13893025846) (lf 120409073885339) (lf 120409073885339)) (lf 3691405331) (lf 105181121517887267174711324) (lf 3162395)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 4362592315) (lf 13134568224772871192612) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21342fc4afb83e2174a426cafb10991dde3bb887d107a2f562948bbc97a70f741c94ba78a522e9a5e8c6670dd91df643e87768e8b1d143be474f8e9e024a5e7c5e90c392f361f08ab697970fdc2254bc9823e0e520ebc1d703112f1e3f587d3170d1cfe39f87aa97331a145cc4a3d947a0b023d4c87d0f512f1613d839297870a041cc4bc181de2e9a5dfc2c1087228f651e87a8977b139c2e9480b901612625ddc1ef08692b6e56d8ba8977307f41ab8061058205643d5886d0ef12ede42487a6976b17a42fc4bb388ca18d43004bb18a4a07f40a94b9781b22e5a5d7c0fb175b15b45d44bab8bfa1aec2834ba98a4611942854ba783e22e825d2c45d0a152e8e2938ba180c205625cfc3e50e261c025cec0f50a0d2e6e2398612901b0944160472b89321cac4064b99810a0c625cbc1d303111dee421877a972b054c5c9c431172328f43bb473b8f8e1f2439d873f111221345c7c6f30d6a17ea5c6c3d905ce0c5a5c5c37514c92dae5b5827d0592183430884c3006611e25c4c63b09ce124a5c3c29107412e1604b83690856112a5c1c63f05892e06527843296ff011402383a496fb17ec35a86ec96f718b414882ba958b1ae45624aa186e62a825bcc2910c660af25bbc5870a352dd607a839096e7035c2aa818696e30f241c947e38ea6218c3f147678c8609f41644101800e0404390887f0ecd2dbe239851496db0f8437e4b6b84fa11d43084b6983c210d25b3c405086529e653c87da9123224444987c296cb045c28c4b6386ea0e225b0c5e90bf52d7e440872296bb13b43594b5b8dae1bb25acc375071e29643764a1f90fa2222116c4050d2218c450f4229845202541164b578152029c21c4b55892202ac2464b5381ea149c1c586bf0a0d2d4637183b2969f1ae43854b4d8d6a1ae42fe8b4b946a0e225a4c97104ae28225a3c889103f21f440f4b3186ca2cc25a2c40f07452d0e35c86ee96831e3c04f8b3f82f2109c1e0478f85c21e3a59ec33705952cee27985630a112ce634886a8966f05f406d4809901212623c7c425077d1d063a0878e966b09ec1cb4b33851208fa598c26705851d1e3a387db07692cbe17183c49633044c2ce85168e671ccc4084af3883a2bca0e5c1cb07820f140e78b18965b0d7c04f4b2b87b61bf2594c6cd13f50a96152842507592c9e1b9838e964b1674591c3e70df92c865458882963f0b2c11c82cc956b15ac2e94853956a214a58eca770a0d2c6e53b838e96330cd404f4b1795aa10ea58ac6910c3d2c4e1f5826d07312c46340860c961f09b4583478b910e1e2a586c43b16172b541c84b098986130437c4b0787d60e4a566c53d15991fe643187f8960b1b5c33a86ec960715e4580c6dd0ddd2bfe35b86ee95fb19bc575c30115d61bb257dc86d11152be6426873f0f920e3a57bc38d15eb28d42fe4af3883e027a578c84d10da2082577c331039e027a576c73f0f911e362b681950f1a1cec3e3881f071e1afc28447918e8a1e42575c88b0f7b21b43de4ae986c6027a573c6b30c022b964338849910e2122571c26907251dc61f083928e5f1cbc3b84ae18ed62b7e44087808f73221c3dc47bb8f761f1a56ec3e107291eee43e87ba95b7174c54eca9d10392b66082839494a7294c4244ad78d021bea56aca210fd12b4e3b58ad191021eba567ca530f151cde424873710ce1aca4ddc9bb00352b3638886d495971c4c36a4993918a275c04f484b90fa212a45bc993116e006a3d9c78510c61eca564c96112e61c4c4b84ac78dfa26b41f089688c33186438447a190c61e82562ca9308652b0e32186d495830fe45234abf8e0e2af6545883895770e9455cca3f0f492ade08c8394956b224c4324ab3881e1c2a558c1530f9f1f3c4498772955f024c24c874f155b22044044aab8f9e1d1c3f384349553164428b4aa78a6e2a8a552c59d0df92a8e2c7851695431014521ca4308652a7e3f7884190862102442c885153b221c41d4a9b880a10d254cca4d10cd2a5e5458864952b04341ca4a9394f61c22548c43914f729ec44847d98e8a1f62547c6430c192a360b583b49517224c448413d83a6036409e4a898d221aaa543c1ef08752a162d687069507167437f4a81912e1f4e43e87d294ff0a4430f4a7d83fa10e253dc8930fcd1f363a287cc8f8b1f14443877490e71b04377887314f3224c4414a7790461f2a53ac1070a2d29ce2bc86ee94e309041664a6f90e61b02536c11f073129ae30f86bd074929a63fd875781261ccc3ab4a6780fe027a532c24f0711298e12e838894c308f41564a5f81ba0e5252ec2570711296e1ba86f307162966513888890471d044114a5786ea0e2a528c1fd14a12956527843494a7221c3f44a51886a1bbc527c7e9149b221c4424a4b908e29264498852948f0d24522c2910862290e1d08a418fce28fe44987ce850f002c00a8286947b21f43f54a3b832a0644039816f02da28e600380930e4622043a74727800e1c963938724946f17ec51ac7c9146721b44264a3186e60e2a3f8c7450fe128be443881c945b001c24c872510f6202a515c58f0df128a61f086fa944f1cec3e34a258dba1bb2511c17f0789288644387c48f831d3443f87c08417086c105809e8947128c00d4a1f8522287630f8a1b8d7a0e8250cc2970d26187a50bc4e30ae2174a50ac99f12b20fe4509c3510865) (ReplayFast.packedGroup 6 0xdec1fc81ef148e26fe36189ee9377094c16049a58516090c15c497b86f60a3c1d0494b8ae607dc0c8492f926224b451c490f83a603640a048ef87ae01fc18748dd93fe093446ac9c113ba232c51c48d1868e197455748c585c6099c150823e917f106c1e588c108860d843e08139117d23061b28442917f0eb436583bf05c60aa245ecc4d002d22d61b9887b071622b651087d0915306142da8558914b147c364848491430ddc1bc87269127131c261851a90ef21dc1e0488782f2109c1e143bd87960d841b483bc910316bc408872b0ebe1cc42f687b690ff199c49d43bd95e60ef404f487d9202095c48d487b86e60e8a43cc373074121de0c284a090eb275c17182e7001e21b600b88428f33116428d47218072021a132c7210e4e1e64405867304c921ae2948b6a90c70f5c5a0409d8dba2d6204cc099013921861bd8ac08037233400d485f91ba217a42ec8a110b9216e46c885a90b322d442c48579176215a421c8c5137520d646488429067235441a4827914a20ca40cc8d1104d1f9645488188b7722b43f244a79182129a227c8bd089d135e02785ba88b7135c22d448589ae121223cc4cf08a611e2253c8bf094d006600c84a6801f003c2534017802e129a00dc9c30035217e4e9801a90bb23bc00d485b939e006a42cc97b0035215e4d2801a908726fc00d48359396006a419c90f0035209e4e3801a903324bc00d47e59296006a250c4a10035113e227801a8937126c00d445988b2006a398c7e50e611e1e3f287868e971f943a54499906a1262049c8350125001e41a8006901320d4419472990c61ca2278c87b09e11e7e43d879e8edb21ec3b647f790f61fda3f9c88110111c8e44087228ed322043b4474390fe1d0a3bfc87f0efd07263f981c8805b1fcc01647ad8fe61eb23dfc7f30f7d204e43e88128e7321f439c480190fa2002407c887101d1d8644387608e5b221c39647dd910e1f723adc8430eb51d464218750900b210c402476390da1d8a3aac86d0ea91cd64368734902f21b4435481590da215a401c86d10051e4e44987928aa3224c2a840d39126034a360c8790d81204e43b86c0901f21d4360465390ba194a3c9c8590ca51d9643086528ec7217c329476190b6194a2a8c8270aa113c640b84f08ebf206427844b9902612e23aec81509711266407849883931e4c0e440d38ec6034a3adc76501a502ce3ae80b28eb31d6c05947558ebe02ca3a8c76101651d363ac80b281271d5404947438e9a024a39ec751012500b63a1802c8e731ce401647358e7a00b2396c7350059001e39680068e531ca400347318e62001a5b5c63b17712d160228bee94c3003c5b5478d812a2e1234fc0fb0f191a6e22b8bf68397148c5e0409d813a072a2d9c67d171913de1bd8b44853b011c14e4299808e0a6214dc047053513c622a84f6890313442d944798092120209ac045026904ce022813280d3116423c404b809601a2033c04b00cd135626a84f089df1354277413f809a04fa0a0c04d028116ee1998a608557013c15542a9809e0aa2156c04f0559136626c85ba88ef116423b447b88b211ea23ec45908f9136e26d869a8d3b136c34e45bf89b61a7a2dec4d90b7d120e26c85bc88b7116c241448588b612120afc04b02bd2dce0ce8b72827b013409e4c6d8d2231ae2f4861e98d32fcc3774c678ede1d4e3a9809298cb04cc5afc00716be1daa50fc579143d1f8e1bc837704aa1c9a20cc7e30831318e0b581ac955b1264556882c8e471c8c0034c618fba221c44a4c5f81ba06aa62ec4650921316e14882bc98b30b941884aef876a1f863f987e08fb7224c3ed40c381862bba62bc6bd0bf529be1b3809e8f6f224c53743b782e60eda3d7c2e3077d1c960b980070e4a1e0a399c2dd09321ccc3db478191021e043d7800582e6001416e4be797ce0e2a62ac4c709920c52629c6ef18a329641c84be397c61bba627c3d7189b0b9c1df4c4b91c2095c47c4c4989fe140a623cc47012508060498201188f1d3443f8794988b025c04a842a943f03ec50f4c4385221a443114c418dae1bba3f1c7e301251d4e4318752987f095c4aa4c3d86e62e1a61dc555078130e61c68c378f560aea61ac08104ea0c5a27fc6bb09fe17f2307c2770c1d1f1e36b87c69867085411185a497bb0f345ee4c318846108404f4c2f84ba093c49d4c2d86e62992574c36b15d130ae06e838a818f01940634c29879a111a613c6b70a0516ae27386b28b4b16ac24e85a4943f0e2c3e3c7c7143e1bba612c27d0c19308e13382e3061d3086171823e983f05f40d54c1d86ea0e3a60dc6d70e15306603f821303611c8643f8721000d305e18f86aa982b0d94222415f817a00bc0af8066982729243d24c118716303e53b85049023204424c4c0d87a20e62605c2570c6e0b02604c5e90c5a2dec5db85fa980f05643e2838a980b196437f4c0386e60e92600c5870ab12ffe274849297fb20f42e94bfb8d721af43798bf9909a17ea5fbc5ef0be228b25fac56b0a092fce35b850497e30dcc1c44bef825e04b451c4bed84ae2c9a40ec81d0922221c3ff4bb588ca2ed25f5c3e907252fa61c68be78d7e1412576cb750f572bb43d54be58de62f8e5a3850497c31bb45efca990d652f7620f83bd82f20ef25edc6430c212f6610c8af28f830da41b0809e86bb0d743e0809297af)) (q (ReplayFast.packedGroup 6 0x24645c2c1fd16d70d5c661408d87f20dec46189b913aa24545dd86e30fce28fc3ed8a8b09ee21b41d08b510e1204b4046828b16b319444bdc0070f6a0b724afc3b10dfa0fac3a8c6c512d10ec61d8875112f62d644af497b92f62d64472497b92f6250c5acc3ed023606c401b839a92f700741fc8c9d0fce2a2c3ed8a3f0fda0dec0c5897b09ee2dfc1f6812d025e258c4e749c387f232743f38a8b147e25ec3f647518ea224244ca8b8511d11d461d8801d06f60fe43a887111386238c47988ed113e23c446f88f7193a2d640fb86e30fce1fbc6548a3f0fb621040b7817107422d4450b828b05ae28b24e1c7111386240c4a78b591949270e1fc837b0e2232d43f38a3f15161f6c27b8b7f025a04bc4e18cb08ea30ec400e8b6b0ea2240c4a78b8583de03bc5ac8b848ea30fe464e87e715161f6c51f837b0dc613dc5bf870b025a04bc2d68cb1177231e43a84bb98bc2270e65389c30a4a2ee2658c90d139d270e4e18914994f27ac63b89188763329c1d8497b87f225ec1bd86e309ee2dfc384870b025a04bc65c4ca7994e2daa656ca3f19592b860b98ae10265329e65387111962331265fc7eb0fde07f465f4cc5928e26544cc834903fa1014661c43919831fac3f78cbf8efa32f64008cbb90821494030863b09ce2e8c24a85010ba532e626986e303160d24654816b0a9a06b40b9806b0f0a2b7c3a9882d00b607e43aa84ed090132c61fc8cb50fce28fc6584cb78cb21aca65acc9d12a632ce0fe8357087132c61fc8caf86f632b65c38bf69957018431d835717662edc1604ca9869210cc1da87dd0fd12a3654681aa994f328c4a1895f06920dec1fc84330d861f9c4b78a3f170d328e1f686fc993b0d242194c9395161c221d8c39d076131de2938bb895a707c42b6852518ee072a436c40f06f6324c27b40c990da032464e89f08193148456988ff11d2239447988ed113e23c446f837b07f20fac37e8711161e23dc42e856d03ee1b8c1ab8b6701921f9c3f487ef072a28fc3ed878b145e210406e83a1076a065428585d3051e0a2c0b680a5004a28e2569c52115a6328c4908c9b1341328e651890912be03bc1f586fd0e222664583824110d5328e29083f919461c44652890512320fac0fe835708721fac1ca877d01ba2e8a652c3f906f607bc5dd87e70fd21fac3f78a3f145e1df44208c949947326c4828ca187d61bf2569c2f1132a259c4dc89d513e624541bd83f907d607bc5dd86fd0fce1fbc3888a3f0fb62a2c42089eb142e1b8c5a883a1076a1c241938651051605c4399486d90da2b4c64ec8fd133e326c48f4ad385e2327447488df06f60fe4371835716ce1f9c51f87db151613dc1d083b507661c24147828b02de05b432882dd15a604ca64ecc9d1212268464fc95f01de07bc1f586fd0e222664202835708721fac3be8ba6993b0fe464d890512420fac37e8711123207f429286e306ae10e43f387eb147e2a2c40084f70e16245c09485ad0a3e11fc0308b88904f006400b8826993303bc0f78c98993703bc0f783f919332eec64bc7eb0efa2e8a64ac0ef02b2054c02a805b192a15b42e9850b099a11446494c9593822774649cc7d074121b64ca896711e627cc4f8891507f20fac5dd87e70fd628fc545880113d21bf438889eb0dc613dc38581290b5a147c23f80610a522e22396c01910d9016607c807308ce0164128872c98fb0a3c63e4c9190621202647c98f1342291c4af4c89940a14c44fe440b881625ea63cc3490a422ee448488a3121a0fe403084330fce1fac3ed8a8b0efa245c298891903fa2e140ab80e301e604bc4e7c37b0dc62d441da870b05aa272e2a687248763273c1d88c891396149c63c4c8d8032005c42d4c8b8e261c444d749cb924a24ac4a089cb127d322647f88e511d6272c47e4c8786f61dcc3ba8a3f0f160e844bd8195051601bc51d4c8585a628e2641c05b00aa0dec51f83a112f631f61458b4498f331f44da8a11123e25c407783e10dfa1c5463c8a029903119c2854c7d98fa241448589cb124131f663e8c7f8d8a27f263ecac718f703bc3898711135e31e62b681f1174e31de2738bfd8efa2ff263ac1550ee628fc27b4c73869a1aca638c6b318df1ea44344ba18516090c15e4ac78d8a2b1a534c4cf14d211e21d8c9cf0762251449388e7120e149c1a481ef08761fac3be80ef17410ec61d88b590a4e23825accb590a4e238a5acc3490a4e23a45ac88fc97ef1b0c36289f887630ec44818909123e237c480834906f60fe403084330fce1fac51f87a9170e247431d82c10482094c48d863d17df18443068bc1898601a21d8cbc1124624a449888a7125a23841bd83f9177603bc0f787e70fd21fac3ed8a2f0efa054c0ac805700ba0ec42a7c2d516a10ec609680ef06f61cc45a282d307620ecc2a786b70dca14142bb881097832ee45b588fc977303bc0f78b85970a0fe44a3834900c210ec5c6cb9102b12e1621a87eb0efa2e825b5c8e311d20d245acc37b07f210cc3f38b41947e2e1c560c6c311f5273e4ca896713e627c44e78980948f0f8438989d3888e1134198842b134b02541b647518a4227544dc83f9177607bc1a487e70fd61fbc51f877d0f5227a44bd853113d601845d3815701d61d444d28b448ea301bc2748750939f253c48a893511e6270c4d589cb87c2271e38986fc9387) (ReplayFast.packedGroup 6 0xd640fd84ed00ee0acc3ba877914421d541c684b7004628b2236c5af10f20a2c27b812f025a1b8c1bd886d056e1d3412a807508da07c434f42b386b213b403b87750ef2288440b838d05661aca3a6c0930ea61ed43c282dd02e60ee239cc0f5070a0dec3e1838d1692172e34086fe870f27c447e89b50e2a280c4f188d7139a25c41f089a100e2247c602806c856f16bc2d88aae80ef016c0fd815880e31494371837b01de07c42b68807190e054c641815880db0d341bd86e3153614944f188d7139a0adc51f8a8b09ee0e843858709025a0a2c2d7868d00da03740798145028e06c4436873100d613b440887550ad220fc2e9406d89ee04b4292806d10da094403b406d869a016c0fd84ed02b21de43aa807100da28b203bc4f7025e21b43ab80551022138c2b4807708da1ce425c42b7869a0dec3718a9b13c6235c4e682b701ba038c07981b1035601ac0b585cb0fa21f741dc82d505ae1cc439383868b9713dc4368145028e13b43a643878faa1f4c44b870b0b5e16c4408873d09c6016c0fd8754856f21943b9834d06f61b8c54d852513c627345b5825104860e1c0fd886d168a1f4c63a8897056e1c2c2e586b296d71e94564c061139f18ec16048078ada07c454d85250ee6206c41c8807142e173c2e987d30b5e225c384868d0b6213b455749a1936a1c545018ad312b225c44d0891e870f05640a9805b1689001604689cf000a103c1c347fb80aa0af2069c4f5025a034a1c3c7fb070e052a39ac4670e690e1e1bd86e31592270c4a7824f070e1dd444a870b13d216b437e83e7122a03b45d389eb0a6217821c3ca21070e2c8c076891495930dec63c8ac7995a1f0a403c5250b8207c464a47fb8e26052a3ebc4f50a09052e36289ac800b103c002814b158d1d6636189b285f7006400b800f10ad052e1bd8713191626ac45c89a3134e2524292834d0dc62a6c0a58759170e13dc1d0812d0516018431d84e716d61f5c39f88170eaa0b0417d86b28faf139c292883f0ef222642e98ba30e1215742b480f30d1a28b23acc7d50fae200c3bd8cba82970dec3718a9b069a269c4d188b903d207ec3ab8759170e13dc4368a690296094431d8b8905821eb44034759869a269c4d187d50fa6205c44b870b0e1216bc2e5868d102219c431d86b2800b1d6420780048eb3258456489c2800b0bc41f58ca10e2626ac3898c8b0a4a001463d837b0dc62a6c4d389a31172242c3fd8b8700c2139c5b5835918ba2e8c06e81ab036205ac03583b50fba1d6262ec7730ef21f6c3aa83b500d6318a5b5c06109ee04bc292886d14d203cc5b54b41876205623fdc6e30a4a0dec3e887d70fa62d043ee877b112e1e141da870b0382153464d400586f61b8c54d89a7117207c40f481fb0ea6024c3ab87850f6a1fec0028b8709ee11e4096814b17121ff43ed8a8b076a1c2c2a68172800b1b8c3e887d30fba225c1da8b510e161c242a6865100092dae0ac83b117112d063eb87d31082225c38587090b6216bc34687530e5613b42b485d295370a3c34a83a115021c224e7c39d11d61c4c4e18a47081e239438989c311c60dec5328b410f85270e1f286fc811b02344f888fd133e0fe44e180f5139d270e046899f11fa27c45088971153625644e18c77123d270e1f689c2953702345088971133e0fe447e89f11342326448f49a1961e0fac1ca80c98236042442d408d819202344f988ff134203d41fc89cf9972295a046c373011a26544748b6b139e251c63c834914421fa45b349cf86e61bf41f78c79121228840f787e9153502361b983f9011a317c62e8c79118626e44ea894f193a093c3f38387147e1f6c54580ed01e2273a62fc8e30f6732743f48a2114c902361b982f118be1ecc62e8c79122a03b41c38255011931e607a838a98bb0fe465c47b398be0bc41fc837303160fbc37e871118ba31e437187e7147e1f6c54584f710f22d441da870b0e1204b4097828f051619442a681730f660b7262ec3f906e603d41c587c3144228fc3f48c5c98bf0fe41b988f318be237c07d838b197328843f48ca986ae10ca62fc3f906e60fbc371835716ce1f9c3f487db14420ed41c5816b18bd032606489a112e632a44ad83f906f632743f38a3f170e32d63618a0e939f13dc09689ce9967094c658c66b1765273e4e7808b10d932a64f983f911fe32a464c892099530fa465483e9072a042442f8ca784da0e4a652c5c10e390ec6401877881930ec406483ef194a265447486fd16d71c444cc81fd080a2daa652c3ef194a23946538ca98102046c0d84ca787de2c3c64f885c994b0fe41f786fd0e22329400e80810362037408d896312ca259c4b581fd0a4a0d5c21c87e70fd628fc3be886d00b60562652c711194e07f41fc8357087233046524ca787de25ac5878c9f003532961f78967161e210c64fc1090729326e0b980cd025a054a15cc061057131e665989ea98bb32cc1bd83f907420a3c27b812f16fe1b8c5c389c113ba0d5c21c80610a4e18ec0fc814510da1d4c5348467106212443fe87ff151628bc385850b0a8e12025dcc4e3155d257e31c8c5c88ff16b423f851e81930ec40648909132a327c47440c987620dec1fc895f11da227c064801d0dc60d5c5b387e7147e1f6c54584f707420ed438581c501a20a2c632495f8762257c38883f905e2032400e808d1936))) (q (q (ReplayFast.packedGroup 6 0x15ac5284d7f86f6103c5c38a8118f535f652686ee9a3305c468c4d7b9112207c2854d79923a04244194d7789ea141a6bac5eb19790ff60db81c50b9d06d61fe81b508690e0e1c184f5101d06d60da83b49ae717ac2fc440d86f604bc2064d71901617b439343b78d7e13d41db4d0d8fe6350c6868aae86870d0c20384329adf0a045e94d6d909228bc2388259175535ae12287229ad3103c3844d6789e6140a6b2c35503f210ea6b1c68d0e1135860de83b49abf2464084811b003535762ba8d5b8cda1baa6acc45508a2140a6abc4cd09a61aa269fc5ed1a7d355658b8d21155d354e4ef89c5119e2aba406c05d02b1090e121872700aa2032121c24305160aea63ec3a118fa0e8a6a8c05504b20b026a7c2c104620afa206c40d0745342e6748d0b0cd21fca6a6c6690cb617dc408873109ea038c2834d4b8b5a1c2a6a4c1fd0869351e1ff8ca893af13742ef472d93ae1cb26a2c34d06ae25226a1c417082a1d3a6a0c8a1101534fe12385fa83eb07d42e94d3d84820aea68dc1f7086920ae68d85051a5220aa69dc10902362172347c7230e4e1d3c347880a9a73344c1bd89789a6f15742e74d35808a010c0ab4d33899a134c35844ad895a12ac2854d3187d60fb44814d2f868a0ca419682bb0bee1aaa696c4cd09a21742695c4e30ad21732694c5050962141a415c72b105615f2693c7230f39349668d84809a470fdc25b4d2188aa11442834d1f83ce0ff421a4d1d92ee1c544c24d1b89e6151c2824d1989e615742d7855096bf2d7c09a4ce38dc607146714d17837206ec3854d1589a613443834d1388aa115c3db4d118dc616c46714d0f8dc61044686c6950e11342e674860108d61fca002c0051a07342449f49339266340a684c6c5126d1e8608d827f07350fe637183f906f610d43f38a3f0fb62a2c27b83a116a20ed4680870b0e1204b4097832b046a15340b9829b0f421e12683c6590df13416334880a9a07003c00c80170fc934061ff8c7a99ff1b8c3db486b87ca266a002c00510d6284467ec6c713191d560f8856d09ce1d5267dc4e715b533e61ba8c7899ef1fa42194cf5896e0fdc2214cf3801a049a2d5c63b0b5533c63cf829c90d700144358ce099df16b4676c6910e0d33ae06b812699d3196c2f585fa99cf13cc2ae850499cb1a3432d86aa99c7104c3854c9987fe3262670cb291315337e3488c7b19bb2a5c3554c9b83de326a66dc6790dfd21ae002886b19b31b1c4c04cd795aa0e2266ac3ff19391cb6007872c99a70ffc5dd49cf939e27b2523c357159121ae002886b148d333e2fe8851109e1f34411838d0d7e2e724cdc44d088e108c3e0486b8e9a266c43589a9049e0d346674cd18d8e260a667cb75199b1f2439f8ac893531b1c4a242fb93520bea435c86b0dfa0f946464ba396ea1f145d14ccb81ea30fe52b8a210fd22e961ff8434904f003c4134b89849e30fa58bc045008605524cdc35710d603d45d28b1703de2e244cd890904ae33044a38b750cd633263e48a3317652c5e58b899b04ae2c325d2c35710d603d45d281ef17122424030863b1982251c1278b750f560b02660c3ef0df92e261ab80f517112e9658b8cc90d021be258bcb1714ad21ae389886b191901b61c687cb0f92208c519806c90df0184605486b8e2203d41ab8b89133207f41ab80f5174a21bc435899a933b20543e4486f8c4e18f44ce869110dd2e9607a835703fa33242928cc11336172c34083ef161a10ec48482410fd215b430a8a2f174933264a38cc7849e2c32662c5b10269330e20384090e79330607a886b84ae21aa5c4cb8914ad321e2f4862d0bf5072e077856d190e072a650c8490ffd323e42885fc990f1dd45178ba8948f321c0028c8f0d8e25744bb8ca1148d32fe0fe843a991f1d343638c8e997b094c2fd4cbb86ae2dac656c6c312dd326e0778ba2992b07f40f78918991f25741ab86fd07da241c0f780ef192e10ea4bfc97f0032003c00b8858990f00143a68c870e261c44647486f89ce1ac4438886910de1d1465e4c8f931e26640fe8357197e10ea643c713000a321c646c6c712ed322e57286aa8eab1d543584c878e221d341ab86c30d8e26244c281fd07fe2a465488c7a990718f43064c7b8dc612da63bca7b086531d607480fd14592e2e1ab8b8a95cf0d3433584e715cd318e23285fc98bf140c3988c5d8aba15a44084b8b96c62e2651087e907fe10ca5b5c6e307fe2b1e2198a7b096d273e31e8b10934321244338a88900f13a426f82b68eab21bc42085d28e9b1b1c47347398d2a1cf234fc81709ce1ac225bc6910e110016002846d98fe284215cc80110d1023631c806d88ca2eaa002c08d073a00144c7899f132a23a438989c3191e251c1b980f5049e0e343e587c90ef61cfc03687131386251c1a682b90a4e0aca15cc39f05710ace030815480db1c4c4e18947049e0dcc07a8ac7071900160468005081e26d403682b2870f07540ee8558856723f44f189f1139a270c4ac834d16da25c407a824f171622d43e187c919061cfc4e74071801e3232036c8fd13c6235c4f889cd136a0dec38a8a030dc6149454d838701ea0acc0388b8b123e1f0c3e583e700da2a2c3bd865f0ce21c2c03b82b6856703d41bd86e3153614944f188d7139a25641f28739147e1f6c54584f710f21c2c384812d051616bc346846d00b6) (ReplayFast.packedGroup 6 0x163c6d74ed793ca19e433f80709dab018429481589da71adc6a58558866f0cd419b823e9da309c41c94ecf81ae1562766c945049e249a765c3e914d93b2612b837901c20e32763c5070d7617e22fbc5f71a9a13cc2834ec58ac216bc2e7475f90161d7c36f87b69d87139c2e64d718bd635c2760cbf9160939ce2b38e729d7f15842d785cc839b05a40e681649d7b0c842e985cf0162071c39e4ebb849a098445087231d7303941c54eb7849a1c9a75ac0e50e453ace12b86009d5f08647574eb19b3e267a757c209013d3ab60d581a709920222755c0a901561aca754c6b70de53a9e19e82ca9d4b1f3472f4ea384620e22750c52d0a2d199636c86650dd93a7e4208bbc9d3b18a47424e9b8e2e08742264e998cce2d6a74bc56b0a4a303a57fca4d145e15ac57f8d809d2b220c5ad48d186b619b4468428f851e0a2c51c4e65871639943774e8f85223a3c25b4abd8e162af42e74e938cc2091c5164e918e123a3e54083a699bb33743844e8d857e2ae41d34e8b8ac62aba15cc6b305721252744c11f15513a1e6d383a49d0b12dc3488cdc9d070ac444786ee978f0dcc5e342b186e61fc43e687d9056210ca740ca4d0f4d39fe54584b69cfb1bb473dcb21096d32862fc8ca109192f5e37a86bb17ad39e610a811302c539de3f48a4d0ad61bba73ac55f1ce71b6c3774e718dde1bb425a855f10150ac61d082b1071139be36b83731ce20e8415883890f86289c54588891cdd39c636b87d10fa6293444b8e6f8dde171c60d4e6d8dae1bac54c8b389cd71b5c33383570dda293c5b34e69880a399e5e3869106ae2b125efc34d17bd399606e8e638ab6145a730c391071203c44504e5f8e9e1cf439188a101c20e2a62bcc5707112d86333825716c139762b58c0e97fb2ff40ac4bdf97be1bd2607c0f5181e223c44487cd103e2f9a607c0f516861bbc63c86b7181d396e2328cce9cb3156c6204e57909639564448b5a969b095c3008b4d1b35394e31b82570575394606e83909c9f101c2048aae9c9719747254e4d868e23445578e4b8db21bb2724c6950d1a2aba3f1c3910fc60e2a723ca8b18352e4621a8b9102ad3916019803f0591390e321827705893906273862f167136166c284949c03380441d4e3f8cce18d45f04bb58c522ed2576caed148d221644286f49c7b1bac44285cc979f18a43488bce98db18a46364e3b82320a041cb4e398ae6310271bcb5b080a295271ac6911b4138ce034867f09821bfa718c6110c1a19fc0344ab1956221ea705ce0b1a9138be3868a971c1938b625b86b50c3938ae3538bb90dbe1c2254fca9f0ba122de08a88b69c2309cc58347499c22182a3a1c7430e9201ea714c16702d203540a04e2789ce1742357c4391b961aba6c5c4070d2a0d1c6c5870c953b2a742814e218dbe3882712c407068e10e2682c65b1a09388e34884b70e1a1b7c15b4e218dc22aba70fc2b714d211842464c7786ae31da70ec1110729386e08b85190066059270cc5870a2d385e3708706977313b45dc4a7194e217f270ac6bb0bfd2e8e07a8ba2990f095c6434e138aba15a463a4e11807e01a2520c439148221ea707ca9f08713836273863b0d61382e56a838a9c131fbc701c84109ce380a703c66b0d5529761b98a5c9c0b161c37e4e038a46174a700ca2f0a0937fe1c887c5174d37f6425886916712b6e0778ada9bf729dc5d44adb83e215b456d4df9843237de1b5844c82ab0e943e781549beb0d345644df381ea22d26f8c8510f5a2b22667c0f5199d37be1ab8b66978f0d5c2028bc716cd37b631882910d220e946d8861e9bd728645a24de987c22f126f3c2c5059202fc0334de583e2054a6dcc63106ae1a446dc4de3950212da6f0c58f0e221bf26efcdcb0875377613782830945376e09485ad114928f651e843a9bb3146c30486fe8de31bc454c86ae9baf25d436e898c9bab0f1c1df83cd030d100e2018dd383d610d26e8c3a507421ca40e1876f0265373e53b838a9b9b10dc3598dcb902e1fb26e4c3510cde10dc52786ec9b8f10d456a8cf895e3119431c8ba915e218025c6c0f1161a10ec00f8b8c963b03c458e81590eea2884517838d00562e726e2c26107192c7600f80211639370e0be83c09b8303ec20288b49b7f0dcc20283a29b7b09cc1e883929b7728845178b529b730a4420284390c3e20543f64db799361df43f58a86999f095c66786bd0d762c7658e838c9b6b292458a4ccf84ae333a67dc56d03e214940778cfa9b67164408985169b6320543ea4daf8a2a145c6d6c03d08f5015602a80eb02b136ae35c87089aeb198c6ba4da985da08fa6d3c37d06fe1c8a484c3df121136963838da3952e1aa26d0cb5b15321aaa6cfc6c5132d36763be883c9b2b365433a8d9b9466222c3764d998dda2a643544ba18cce095c3768a5907110d2e291850b19ce117c557425180c218cc1488b7917420e9415f825106962d126cbccf914b22c026cac6751979364e2fc86bb0a0536461da80d11b1f0ecc1da864f02e61e1c4084d8d8cde0d345f04d8b952e1ac255fcabf0b9936264818c9f0b7535e648e811b1af1361e483811b10b135ee292856b1a6735ec37544cf899a133c69982b909252076293845308aa11444b1881d173936164018820950f0d5c5434d83903e212c30085f904821aec1cd80dd0a0d36062928bf494a3)) (q (ReplayFast.packedGroup 6 0x3e6c4fe866713ed3e6e4fa8bf713fa1b5c27384b7152e2ce27ccc93b1282395c49e4bc792da261c5038bc71361299e1988a669f2f3e5c31b8631140d3e5e49d862912793d861b98f61170d3e5617183d700260cdc1878a67877a10a20cec2e300262cbc1eb8f93033a09bc19b8f9508e6006433d83c5062e07545334f9584de1454309859b0cf600620cecf9305c600341eb8f2b1f2a14540ce83c49f2b0b8c1eb8013001a11ec26184c1098a0c540618331077a06b40ea86c708513e4e1eb87ae9f23199c3004cd786e6335c5b34f8f88662b5452e4f8d8df6131c37e4f8b835606bc05b80889f13103c1d04f7b944229345a1838a9e27161c2cc897e9bff03dc4504dd781da37fa597c3d702fe2cba2fbc0f51b8a17dc1c64d6d81e635b268ec0e30fad2f961ac8345056d2f7637085af0e0e1a842e649d393a62f244c049d38316327c1c983951e26046c6c389271ef608ec7688945130e0d3433589d31f122f7421683bf078a0fdc5b98d1d131a1b5c5f24d1d9a3a1bf25f2c6371d0a2624361898a93a7062c64f83951b0e3b444c38f13124e0e4c08d8f7b128a274c10e8ae71309274e0c58c9f07260e5478989270222239c08d8f7b128a361c768898713a618dc33580dd1f1614944c58713131a375c2b58d950d762f927c5c9850e2e262a7c4c945130e2b9e2328ae69f0f096c4504f8585da0f12781ca271e053e0e0bf81ac95d719d41298aea82af07ec02d81569f03107417583be8e8f05ac3a34f7f8a6a260a6c9c67508ca364a7beca2f17d13dee084826d10b13de6170830e9eef05fc1e04f758caa0efa7b9c10507a6085c60f4f718ea63dbe3b781349edb10144c44f6b880a261a723cd491c8e1f9a7b4c357197d3c7e0888f1e9ecf09541228726988f311c10147cf8f9e0e8a415c68d10553d9664f8ae31e2a217a610c267184126ee31c89ba9ec7055c3e783a69ec31f644284f3382fe1562773c06502c1220668988809c571334715482b9a4220aa1dbc4f3076d2b9e1298ae69b0b148c6c240d381c6034a0c2c0110309220626888809c9b0d6c7264d0d9a2a34321a5cee7069520ae268882a8d1f134c3474ebd9a5a3af21dbc6b7076d34be31b8d2e8eab149c3aa4ae78c762b9a719c4511e65361631a8d84900f1344403447d9c6611f2724c4d31c912ee62668bb8851f011c14742b789a20ada56dc52715b52d863188b609c6300347184d19855e0012497c8a7125d1b9e3738d1881a70dfc0694c598cf63162534c04914d1026604a80989ebf14e46d94d3b8d8e2ca2390c1111a7501c64f28070890b1314390405180a2121262cc26f18b10fee219843b07f607fc39e42a9847a0aa27aec63106ae0aea3d5c7ab07113d6e094805301ba05923b3c0630ece3d66166832f05593d5e08a8279072d386e29d800b0d8a1b1c08b80631c363d560e681409ea70b9c1e24f518cfa1bea6b5c38b071203dc6b54aab955621e27a7c1d516e53d3604a80650282059a7a5c46904c217f205ec16302ca02f40254f018cce2d326eac4bb09a9074e1e381d31ba921de20e83c504760bba0c2c185002a002c25288771e020f127a4c89d0fc22d427a3c68106313d1607a8f4388ca141a6d1cda30e1904fe366813e806300c4162826710b53d0623a86129c7b19e437d4e1f8c6a139c29486d70cce1bac71e8889111622342d88801102e210435485d30d1a1a540fd8e1e9387270c4a745f7849a17da79fc62f1e7d37f63358dfd1e753cfe34886d71e7b199c6cc4f3b84ba19ac77b4c1587ca30525e0c445088e0d8c75745118c862b0c13d8b351e721844306851117813ce601e86109e6f2c8463d4f3585ae1e4a6becd7d1129318e31585e918c513a627481ff0ba53cce230846914593c9648d811b1e351a2e1e98f248ca71a2c16b86529b0b11942738d8517513cc61f789489b9b07f42738dcc95f319ac12e8af91ded0dbe29484e706dd364e3798889103e212c6c94f2f922e0f8c4a84f259e4a1bb2796ca4d0ab61bd2795c5190a2e130423d488582120e5a1b7c1f10ae622142e942c9858a0b241b74f298cce366c77e4031858a00c41654a2385de288a793c66f16b504fe06c813e95332a643754699880e1a643844e0183ee15b47004e9d8dae199c74e4f258dba367a791cc9f1e2a2b8c00d4f1582363c52790c6671b413c7e1e983949e3b090413d8ef713fd3c6e40c810912353c661ea83c09e2f241c1f68f129e2b09e41cd4f13920e327c1c9839504d2361a788c9ab06a2253a787c9b306a2255a786c9b106a2255272bc6671cae3bf219dc44306763aba785c9ab0e2627ca784c40f18f53c1e330867310213c1628b8515021a1162781c88916093c0619a82ee9dff19541774efd8cce3bda77dcd430e9e3be62d8870a9def17a431485fa9deb1b1447a4e019c02173a779c9ad1de30d444a84eef8cde2512776c3e907353ba6348888314923ba2775c37b081e0ea2774c5e90c52187a773c45508a21422217c1ff085e0ecc119831d14713b963a98785155e05cc37283b4933f0f541f0899f07fe26d209fc1d3027d3b8e078805702b13b862958aa29dbf012c0b3402f82c600bc0b34e5b8a4e18e472d42c9858a02fc1644edd81f603b4479445b80a2116a537c33114dd244e23286350d62219c51788491755209e48988269db72a742e64ed98a56) (ReplayFast.packedGroup 6 0x1b5c73f88469437286c4b68987140e30f436b8de2943708640508a1b1dee3e86300846513dd286e4238a8b14363ec44b74a1b90a21f344238fb313123ee436b8a1a95272cbc1eb8f9b05c60f140bc8a6f0f5e3e741538a931d361b2c36c892504da3e5274dc6e91d363c061208f989d370fdc171830f1aaf0cf47db4a93854e2cbc32c83d71f360b8c1e2817914de1ebc1fb8f9d06e23e5c549839312ce321e7da8b4d940e095c4b74967885a259a549c3d71f360b8c59783c502f229bc7ce83711f2e0a9c21686590f5e0fdc12089679f763e94503487f8c6e09642388f9086e31b640988c211f360b8c1eb896710fe0c3c11f832f06e1259e1eb86cb0262025c04a84290f5d21fe13686c312e11b66365813107ae2cbc1718f9b1f3a21fc36c824104ae26c44c383731ed6259a36cc22f07ae0b8c5978f9b1f3a067415381310d9621fc36186d894873ebc5a6892f14ba0e442808980925f1f245138a3311122df236cca09131627c431b8f0106e611ac36c8ba090ff04c461086cb07ae2cbc1718f9b1f3a0a9c4958927184208bc43f892e92cf0c3c11f833d0512290a497c3730dae101471b8b5b1106223c51f8a8b0fe21f346df83a10e12345c2198a310712032c195835b004e24ba27dc6d7152632a2098c3d70262106c3d7413185c60f5c0098c21077a3e847d1896705c63e6c1eb8013165e3e740ce82a7077a0c3c1368fa10dae17046438241062a19646ab8971045e262c5938373141227c44e688d713c61f0c3e587c9144e18dc545873f146622246ae8ce91f221bac27d84710ab6158c0d68d0b102205ac41687310eb604c4686848106b2306c1cf8e529aaf0b8c1eb8013077a3a6c7d0496785c63e6c1eb8013165e3e740ce82a718420ef4187826d1f421b5c64387af15e602846ab89671f473a6c49f4d579d3628224b3c3f707ae03740d8855b061e090418a86591aae259c375888910962eca6abca1b1d36262a50dc3730c6e03740d8855b061e090418a86590dd63ef444487d110ce22544258d571f2228d4228802914360e8c065870b038a0a3a7d0cc8700260b8c1eb83bd054e1ba422686c30e313e7e27386a89ec322543844c8787ae004c757841d0f5d2fa607a856b0a4a1bac44788890f9a207c5f447c58f8a054a63accf11f49299e44486bd109617ea36cc6370cce1ad436d86d9077e17ec1fb88511f4a1f344d588b9134e268c4bb8c7517d90a9e1eb8b2f05c63e6c7ce8a670cb21b4c5058a11054e308c187894104da25cc363898d0d860efc50783f71ec2321a7c9ca3f025236fa184c6371342321a153c3d7165e0b8c7cd8f9d14ce1b4c32c8309054e25045378179078920c626381ac854f0cf450583d7054e0e4c4b942a78c6e0b8c12b8cf110621e943d38a3f1092321c507823f05120a9c43c898c99e30fdc3d74a6787ae004c59782e31f363e7418b8315048209b4133833d077a33c45058a1112e625044db8f93141e33f42028a669f2733c43618a1099e30f5c37f83d705c6004c7cd8315077a0efc19883c503aa165c37d84290d8e1c7a5eccd5901d21c8a5bdc0f511f9299e5bd8ab9187920c659982ba8e3733c4661419d833a299c50882e31f360f5c7d183150cb2004c5978fa10e3630847cf823f04823e4c5ec819d1f3a0fdc50489cd13c6235c4b886371f4a26d420d8af31316028410c86d706e62a6c7de87d1112a21e443d870b0e12071434687530eae20c47e086eb111e22243e6884b17da3acc01480cb051d3f060e289e3139a151c408856f09013ef65108a4d17da1bac06e855b03613e8e171871b1f3e08fc1208f9307ee30847cd8bd914ce06741eb8013165e3e741de8fa3141226d47df8fa58c6e32a43f48849149a2df27d1ca67033a28427cfcf9307ee1c6c6108f9b17b206747d083d700262cbc1718f9d04720a9c187833d077a25c4504898b1f1e26d27cdc3d71f461eba610c2a318412f660ce893e965b1a447904a6f8026308c1b38b2c946b0c541878659048217ea38dcf931f46299c5ec8f9b14de0f5c59782e31f3a06747d0871b062a0c3c32c82411f7a106c38c85910362037449f8a0912e22834508898b1dfa28d45f6471b94de004c1718a67033a0ef438d4f9b9f460f5c0098c2306ce0cc47cd8fa494df3e8c1eb80131f4a07547cf8a6f18453e7e7d08fa307ae2cbc1718f9d033a3e7c5a4893e9f3f3e8c1eb8aa517b23e940ea8013165e0b8c7ce819d1f3e3efe504866714213e7e1eb8aa51f7a1f041eb844c97b30f5c0098b2f05c63e8c7ce819d01863e7c18a830f0cb209045ec8fbd87ee28447cc8f97141a3eee36b84b71d0a22541ab88491dfa26c27dcca0712de2fb44c44fb792763a7449e4f9d84de3e7418b4fb599521f9c7d9ca8b1f631b5c25b4faf8dea223c3e6838906e62fec4c34fad86ae24925cdc26f0d062e6a7d5c35712713ea656484e718e13e9e31d863512753e9617183d707893e7633d8f9c9f470b8c0098b2f07ae021403f801915e60f140ea886308520cdc19c830d0cad3e7e171801307ae099c47783c5066e3e6e0ea809e94cf2cbc1eb859d0dfe1b4e342867d003106761718013165e0f5c363819d077e0f1429b853b0da61b441fb81d5154a299c7cf8fa30d8a3e6c49b4fa3801a2c7c61180b500cd3e861368eca9f3f09bc62c860d1f3b1a0c00c4f9b8c76)))) (q (q (q (ReplayFast.packedGroup 6 0x156c2b985171faf044c48f4fd583ee30fa7e9c0e91ecd3f4633e807088ff04a423f4fcf8b16167c0384fcd8d0a01c27e5c6790c253f2632c866f0c1a09dc4ac4fc78cb232827e2c3db07813f0e0078017003220d27e0c017001e006400d46d38da6005c00788189f7b11d423984a7002e006422c492f925e0e227ddc7a305392a4e2b58a929f73162c3964fb78b1619f44994fb586a232fa7d9c24f15d93d162938f44985f0fbc56b4b898b1e2c22599cb33057d2a7e0fe8a9f08690cde6178b8912450aae19b82aa81870cdc0614ae9866e2ba2369c3370da50a9e19b82a69d5f0cdc757499b866e266a435c33710d5003e19b800e802f0cdc00b48bd866e22f23e0c3370f81006619b8018917f0cdc45f4c31866e30c2431c33710c52bce19b8af2813f0cdc04f420b866e082a51bca3707113ec607a8bb09f5f0fdc38640318062256201ec515007a145a6d6c5870b3201c2584c5150a2e2c246d64d81946617e2549ca931b013e961ec86fe9f471b0c4fc47c78f8e0e225d3c77b174d3e8631b85fa9f3b351c7584bb7976e17f27cdce5b141132266448a109d3f3a7c3f74f99929e172c4f64f9593e2247c2ce8a1095cb2ed457286a89f1329bc21c4f6d8e263d761e786fa9e030fb470e4ef18f3e330a3b1c68d0ec53a6e0ff835b087507d627681f49cdb08544604dff84f22d32596c4e70c5e15ac736479b8c522cb2131c0070f36098a6f1c66f06a238d25a3c351168d372e03382c29b6b08c451c49e58cda1bd219bc33713c9355e1f48e1c99e319b42bd86f4992719bc376487790ee0f02645c29118d904fe09f83ac990f37fc1c84c758102043c0d84c239bc630f2604c66d17c92f1e7b3880a97830d5c5b54b4d822a0e6a5a3c66f1b412cbe23286670a062a4e5a386ea95131b5c43288671516293438385470ddd29be6e586b09487093c1c84a1b87aa0e524edc281181926ce0ff8756934309d401a831892c30a54391488784e60e6a418c37b1f111eee20d84468f5721245da46cf84ae0af21d2c0cb0749127e1b9840507410ef63dd82fc86e32d9c19dca4f16b508f61bf812d0749004e63f823d00261b1419b89ad0e260dc219bc6c513b508f663f86c30d8a276c363842d047a0ef4135833b066e19fc33c842900320774164c58b1e6508f615583db07820efc0bf823b047a0bb417480191f1a1b3c16443bd85561b14363842d07b6259c24f89610dfe1bf432c86d1077a145428b84c301ba044c34382ed078a05e421483370482221c4d087aa877b196421689f7077a20c24b0c96105561b14363842d07b6127c2cf858b00320bb41e2865702f2196421483370482221c5fb89a1885a1a4477b8629109621a477986aa92cf1c442cb86fc92c30ce42df4887885a3c344b68cd7130d20c64ab896f1e1e27bc500825d17661cde31a84e70e6d0ef634889691de20ef44a847ab92de28047b6898911f60dcc70546d986e6136e79d825d16950ef633583bc893f0f4c57143bd9e7618a46454371879a37e45798bc0867709ac547432f9e76212c43486290cd60d445444309976618d442588691f3d0aae15586c301850aae1eb8ca701861b644b842398386054a0cec9a11ded04c64f680f511f1030e1eb8cf107ae3e6c17180c3110e29bc098849f054e004c5978f9d09b6067465386e907ae0aac7cc82390cb20c5419e837113623a744d942ab87ae09041878d57190e258211ccf970dd23e644b38fae833b106c11c40c38262127c153819d07ae004c59782e31f363e7406183bd18460c541878c550cb2090413684db04720fdc5798219036203741558fa5130d0aae1558f97061225b45038373071a3ecc3e14309861225bc3488ef70dae324c423430997da1f0c3e48a3f146630f47d0423985c60f5c7cd8013077a0c3c11c833a855724ec49a893d124e249436b85e91dee0dcc423885110961edc3e688890dd613f459340c382620a9c1eb8013165e0b8c7cd8f9d05560c2419780c30f56099c537831702f220c23d5c30907ae3e6c59782e31f3a0a9c15583d71d350eae56a8a30865f308c74d430985560a9c37483d7165e0b8c7cd8f9d078605e4537892b124e10146ab8f01061d0aae15783d705c63e6c184826d061e08fc19782aa86130a9c1eb8013165e0b8c7cd8f9d061225845a68357178e095c4ae84051d390c261eb8b2f05c63e6c7ce82a706120c5432c8a1b06ae0eac63a8987140e0a441b987ab1eb9286e1578f97136226cc4bb8ef70bd20a446da884686130f5c59782e31f363e74153833d0756286c4d889b30cce0c2250dc2a707ae3e6c59782e31f3a067419e83ab055e3e5c1b88f6b0cce290a1b8c2af1f2e3ed44b38667140d04c61eb8b2f05c63e6c00c87af02620c5432b833106e216fa1d5c96d12de25743338c0882630f5c7cd82e300262cbc1e2817914de1ebc1fb82a71f3a2a4c1d5893b12560ef4098830f127a09047d143ab85c6286c136823f07ae1ebc7cd83c502f20eac7ca4a1b87ae3e6c1718013165e0f140bc8a6f15263ec47ce896114353ec61eb8b2f05c63e6c7ce8f970c6e04c44d8496187ae090418783bd1362095c4b04a1b952619641eb8b2f0f5e0fdc15382e31f363e7450d89610db23ebe7dd89b29437004c597865907ae3e6c17187af07ee0a9c0ce8f9d077a04c420d8a1b15e53e964c48fa39dfa) (ReplayFast.packedGroup 6 0x15a42ae8c5d0dfe354c22884571f8d424e2028cc721250a0e1ed85cb0b16167c04082830b66003a849c40506ae18ec40784e71d8638bc0f581ff1b1620e441d868d0ea628fc517876f1b7e0d2c0748132a1234234116508f8c6e023423284e70ffe219c24a86b1091a017c34a869114d1423669d908a982313d4608508b8d8a260a844ca4d188108b611689b498d70a446355087852220c26d5c31f064636ac1d0508593e225c4841c0fb21030eac21a422d93f608b449f4def9882223c3f88deea0ff044450d506f8ab64072829c6c9141940ce12c906ea02b3f6c1cc422d8d9208b274fc2b120a5383e4b8895906e61eca700c0ab0ba52cde0818b3697b31a4438640cf98be033a407c3571c1e389a067c0cf101e2f62529c2531962294c64e4bd99406033e5ec80cf206529963718e011b3e037450d40cf819e34ec80a85350a42299474f907d880a260a74fc9e903ee15b474f8d1aa0f703ec51849b383d626ca52aca5518814056067891f13e233842028521202941ae1408392a0cb309c3844fe7808a011c1d34f7f84e241aa780c3ed1791033e0678c5f8a5e14ec4fd44ff807211ea067c0cf101e280c067c4ff0a6a24dc27f85351a7626b429a85211efe101462f80cf1d0704444f489fd0dae15ac1ca83e90dde254444787f11939033e4b489e90d86033a62fcf7f0a6a3c0462f4e7787da0e52663c4d306ae38ba62fc9691f461f562028c3d0d223f9c3ea44ff927e26d469d906509fe04444f88e7707292cde09b8b3689ff26d44f885211a7625c44c584ff14222b5e36b856b1d0513fe4b88d3b1316331c46b89cd13c6050c56b8a09169218e4232808d0fa220ec43d8879051641ec3e587c9104628cc5d585fd09fe03a407e85eb18bd41ee46b89cd17da03a407e8729203a1dbc2ad83fd02652b5e4c583730f662b5c4ac50798dae35747245077839e10a2663ccc712e141d63198a0c845b34ec1168a0ca0570a0c0344d8182fe40aa302c6050df51ad641086b51b0141ce3408fe4899706c437f84cb0111401e0409006a0e30aac42d4e7787a60fb41f48eb1142225643718e77193941be23885fc9ff302040d881a7008215547fc506d850a09c43f2506b850a2162834c3eb1785419e20283ff12e94196202898a9fb70a14138885a9a7b0a4421c87eb0f5234f41cc422d8d223f6c4328a3f149208b44c550639e5600fc28c506184ba0e4282fc06302320e5c13d8f2aa0bb04640b283971eae013413484590a31416e5248a8b0c3e1ad4676505987b61bf437d8f751f9d415e08b885aa0ab15e48119053911e310251bc6b90d6a28da609cc130c4541461ec8942a09f10d43f387e9151628845a78388a09b0f6c48b504b8d962832824ce39208f223c811c7f10f9a408a822c24f16163272813ca0f204e223c71c50278f9a1fc446989c913c2408e8138eb9a0460de475c50278686409421a90270875410e2b98f7a99ab33544a8504187aa0e4a81fc59d07de1bfa2e4c5c9086934de2d78d36a01f403c5d2503d8ada2ef45f3883a803709a413c801a9ec310d421980ad067e311a103cf61040d40ee391879d053140e6134827910ad40de1348279108540d613482791069081e103809e9ec3019410981608e071ad4381861e97b326d429a89ac901f14d44fa46998bde1a5c4078f60819f231c4ec89bd13fa27e436b856b1882220c4478889111a2a2c3f8881f10821a646e984e9019e1d3c39e824504aa3d9c5ec84f517e940ce49f8535126d2f9e5108a2f17cd299629a891686670d2453242a986660aa263bc3ff18ed40c629d853513d140be1738656a05b306404f502b8b1606aa814c18d076904060658100a04f0d54661502583ca07cc39e50239ece321a810c3d90b95374e2048dd2a03f1a1437f4c87990e0e2280ec71f0df9406e0408842811b11944248a2f04ae0232709c42f0865020e04181b0811b17f4624808d0bd617b47094c4988ca21245178c49175140660f585cea02f041408a885aa02b280c2b689b503ee0d5c809ce0f177940464268600a01f2b545b1500d8d1a3172805c103021e217a532c4330fce1fa45458a21169e2992804c103021e20d2663d009123e07dc07d856d187e3ac48058a1107b225641a48cc6a01703ec36b8a1f0d7e2f8a804d00b14220fbc1ed89591d62093c804500b91ae27344f1856b0dae1bbc447888d0fe221041a184e9019e093c12a895920160f5c75840cf8dae15ac377888f0f9a220c54583890722033c1bb80fd0e461c9c3a78cc30b62306a805c6d70ad61bbc44787cd0fe2220c3ed837507fe2e945b18a57086603a4217500996c62b5466a5007836201042cf847695af1c7c56b50058e3e1bea6c8c26904f2216a6b0cd611b21400e1cb82791e553fee57183951ff60e4a800c68506313ffe4ad83e312413ff61f28ad69fd7003c00c8fea96cb11d45b24ffb8076216a7fcc4c10b413fde23a82830c253fd610f820d013d3fce0b4851900663caa7f8cfcf123d3fbe13e826b10b52c4613b8b108d071a0c33d80709fdb14bc58c4feb802e21727f4c16302d204ec032809e880310041a384329fcf205c7ed4819801e005c00c88189fcb0f6437d4fb792023edc4914fe3821e3f86081885a9943139c6504fdf8ad627c42978fd88da719f43694fdd8a4627a2217c1eb085d3f6e1ab8e0c9fb3)) (q (ReplayFast.packedGroup 6 0x1c2a54ec40506e603a400387310e521e8c3b78133012216c420181eb05362a743f585e909fa317436f8812984f2824130824d08ca101446b89cd13c6148443d87d1147e1f4c51787e7112e22d42018433086a03a40ff87270e7a0c8c3868c270e1130be0fb908497331c7c6174477842610147bc8521017a34ec0a1900108ee2e64815849e9733282423288d713c614840a18bf10f96289c41187eb080610cc21a831f03fe3f6223bc8d9080a0dcc3748dc110f6247c3e883ef14420e345b180dd1d620a9c081885b00c609d404090070082056c103c20708ee0d7c5cc500191ae278c2028681205e40ac24f8bf10f96289c41187eb1a36100c2198435123e0c7c0ff83ef0e7a40043b6855b212140be202887b20571f445108bf0a04f134c268870ca0031c7c3804f7993e2084c05e89591ef226d251cc7c30fce28c45f8843301fa09241a7833f14713f663a9876f0266424c07485069ef3101429082af0286278c4e688d714260d443f387e90fde2a8451f8a8b144221046df8a3117e203f40748249000e1ca43d1876f0266024404585b1053634ac7114c278b8e309a537c69114dd36061ed8d808e6f097433583510e6e32c2109cd3b211633820e6c3ef1cde018c0878081039a05a40208213013e0d7c80084769d3f09d413388589cdf190c5884e67826e22926edc35f1ef136e61f683929973280c312c6c513e9116e31286c908b5213665c8eb8817b02f442689f4995f1014657484d8d8a2132657c6c31cce2802426c0bd14051b4e33386370dd6213475940bd817a26b436280bd136908b622d86248203376c38540cf89b2229205ec6d3019e02f41168d3b020232bc6dc84050d8a27f443089169b7326344ae8907023207dc2b9886120ce0e541e88945069210ec3f48a4d19ab19bc37a4caf820202f469d908b080a36e466a87e7147e25a478f8caf1b3d335605e81011a7608b484584051b7232748478d9f19aa25a41f48bc899ab101466a8c3d8d86255a080c0cf1a763a7c7ec84051a76033c74f8fd906e602f411684f9028639bc3f387e9147e28847f38dbf093e0a2c61e8fd702021b0c8134e6f9a3639bc4904fd9916625e44be898d2092241a74fcd3b1b7241f46dc822d0316033c27c8d3b0286260c1b98e9f0fce1fa451f8a211fce36fc24f828b1fae04061b98389146209540804fd793a21b5c6894e9f93fa39be2198e6f086935ae30b8050819f033c369cd090179033e6dc80bd045a34ec06786d31b3e419c4c18d6b12d204641f58b1307362a546c5c27f106935ae5fb8cd586f62e1c51f87e719a91b4e4b481191435033e6dc80bd045a033c74f86d31b3e1b8c2028d8a8da72c641b9840502863f5c48b81f71a362aac15887e70fd2011c44e8a3f144236fc5188a5d0196037428b85870b3235ac7ec86810da535ae2d88133137a35ac3b54fd98e1a1a248178fc2830f0efc0c383c49faf0dcc20287b312a13a7e6dc8d3b130536e636280bd93f624fc05e822d019e34ec6dc4def947e2a2c1d18ddb183536e64c58a111fb237ba430c1f7205502f649f822d019e02f469d8b19131625c448f840503ee21845049053123e07dc4c585e91b7134f604b842890c304643648a0d20ea2184834895890c30d244308d3d07aa3ac205ecd3b045a033c05e893f131610147eb8e9f03ee03748404fd79fae3a7e20285170ab63a7c50840bd927e02f469d898b080a0e1484c81f7086a1fa45108b4917e1426611680cf1632247a05ec0cf045a2d9469d8b1913160dcc202891f03ee10d43f387e9147e28846df838b0252037405e505b8d22416a63bc7c3146108b61168c77135929ee68d8a7b18f529962b681f7157a1adc53250979c9238843844b5586b610e43f5880116a94256361893c86671c3438586e11c9108b61998d090459424e27a8132a12304cc3ebc0e90fad3b6e1b98a3f0f6e127c14b8e20953b2af42e786b715390cce11683331db64242815c4350fd2293471c4edb9c5e07dc202856d06ae382421c418783aa061a741c6c313112b5e2738465157a1adc76d4333845a0ccc3eac6c5122d18f631e86810b96183430584c120550cce1168e2f06664244202822d0faa1b1474189688fab2b5c3ea8cb495af101456b508f9e3e25a283fc6e310622a043855077880a0ac444e8c1a811b148c0464fc78dae2e82199c333045a38be36289e8866708b484883331b3e258e6bf8bf686670ccc116907f0ea10cce1999091080a08b44b18d9f0dc6362e158889d1aa71c24663c6e3080a0dcc3d98d4717162a6c34687e7048a095451f87db1a263f9c27b83b5076603444bd4963880a0dcc3d985b109a234ec1ab8c77118e26f44a882ab020620d4141896313ed31de362822c92c7148c8474333845a424419989631b3d25961f683ef1285258e20286e318ee1c2a199d091066641fc4b28963115e0d5c29184050c76203c2738e2f03d607fc6c586910d1a29a43ab84e718ba3b0c41c883d15162004385848d08be3882199c3330a46331a081c3db020605f46e183c505ce0b8483b81a7035602142c58016866708b43628fdd07b6050c19985cb0ab6354a746c17d1ea6005a6a9c8c721250cce202833312a1331e0a183db0c7610141ab8cc7008a010c0238e8c998f1f54202880f03fe07ac31d84e71b1629a41ab8e2f0d1a331c84989b30ab6) (ReplayFast.packedGroup 6 0x7dc55584051a361f9c54590270fda205c3f48a21008e26f44fc82970d22139c317870d0d6216c4779835b1cde03fc4fb40e58a762c6448b40cf93f6172467084050012050c58c89cd11ae236448f81f71a362aac3f387e9147e28846df812917e228c411880dd01ca03dc28b87230b0e1dac09981b3019d172662f800881ff1d3c39e8ebb190d0026004808b9c5e27c2004c0ff029603fc0048143211a022c3628fdd005231fa201c17304271e1c62e4029880a2184014408b801203fc84681430d8a3f7404589fc81ff03fc0048d3b042626d21fdc1291dd5084e2918143042628442b58c41111a21042478889103e356436b88831516223c3f8898b080a306c38485af005207dc21b85d30646235c71542138286148c1c2898b080a084c53b878907ae0fea07fc0ff080626b207fc52301fd0736441888f15161fc42e48c1a81ff00240e680bd211a101439b86150dae15ac07f81f71c72220c447888d15161fc44208709086e1a9c2e940ff8e6e02f400481cd0c2a42340a180298ad631044468841091e222440f8d59080a1b5c4418a8b0e12409c44787f1147e3f9c5b38c27064603fc3a786bf1b4e2fd401485028e6f073484681430e6e1b14045478983ee420a39bc00913fa100e36281cc811715ac2028373118e30444ec89bd1882220c447888d147e2a2c3f887cd108236fc24f8c27080628c407e808a8c2b25cc5718dff15b2217a0e6c009017a34ec4da898b0c2a148c4fd898b080a050c508891f0ad61cdc23e837307f631043e381cd111e0904031810f1ff21fc45b447378286084c2174615880a07dc841842e88fb25c4139839b0222247a217ca9d12e10fee50886d70ad61bbc75883fd1105084e508856b0ff1073659b90708013002423e89e880831fc43e687e107f50026004847d1359002629180090426101402081cd03ee420c36186c512d20f541f58d9f12a227e41a88a90863b19ac74241cd8012084c020847d063a050c0e6431d92d20fb448b41cd863a41346cf40098a46010405e800915c62b646ff804d8d8a20d2004c213080a010400481f721061d42004c213017a010469d80090ea20104109814308fa245c21780bd0082084c69d8615009a1cdc4fb404d8dd225443c48013020601340e688348f131ba44a880130206402441a806302c918562028e6f0f1111f63628040839b09d40e640098a6a25a429a8143001210be6cf831d8dc610141b988c713b226f41fe87c30fce20e452b8b63174a100c21980fd01d207fc21787df0fba1f4c44a8dbf0116127a0aec6430d0209dc141847d0c29056e31a85f88013101429a88c713b2245c4de8a3910f628fc004831d12a1002637482a702060024804883502b6057413a8283200d28e629a8405025200243c4c9510d8627e45098ef309ce18bc53740098dd20a9c0819009106a0a0c004404193e201044da42938cf21832020c041042602f414988d9040e2a7448f83d507d63ac44ac85230dc615b40fb8405157a16b44fd8e671472364446b89cd13c61e243f38437069e0cfc7ab885b072e08bc06e8a3a947315b4371840503ee2af41bd87db16a20b4c16b88d7139a0d4421b87ef1082201c2e9429392e20a4c10981430a46101451c83ef14ef30bc48f4a39880a1fe42b689e3139a235c4ac891f07b63ac41fe831c8ff331944ac4293852625c207fc3a101fe0e8a149c9fb0a460a4a1fec6e306e6101451f87db151636fc1da8d110e1603442a68ae0863b1f0c3f38a31080603a451c429384261014617891f008202f40a18c6712b22e648378a0906e629dc1fe87e70ffa206c41c87d7091e0c742028dbf0526127a247c5b120310fee3718ba51c262d8a18ec7d3112e1f443ee87d706e6282453b8959080a30bc48f88d911ae27344f186e908ca2ea4274850301ba1adc279870b0e1216b44528137091e07843fc885b045e0a9c39187271d623bec1d9831d07f51fe60318275200d123e21c85d3064638aa1fec373141229dc2028a3f1b7e127c1fe8845107620f43f88a2f10021f5c14985b103d62b5a149c8d7139a278c0a181330ed61dbc3b687230ff20a4c14a873d08f207fc5ab84390162119424743fd947e127c6df8a8b06e6282453b81431aee0ff253bc0fd08e22d3453b850a9aef0dcc6084c67a0de319646b89cd13c60dcc2028c1118ca1f9c2018a3898cb0dcc60888d713c6101451f8a8b1b7e127c63287e90fde2f9c42080fd07f931962198403069e0cfc633813287fb235c4e689e307fa13a40454c1181d23042045c08b02660a4c6334c2783fe10e405885d2969b03f46e24041808227c2421cae315b2210c81b8b4c808301044da4a9d95c6405c1ca476986a2404a283d035073501061098405008202f44b88207123e11de0fb856d1c12346a103c3ed0222327c6c8839a81ff409c07f85050d6e424c384876f06561d4a07fd027019604cc3b5876f0ed21d4c07f832b00524192020c47713e1002613a8063010201040048207200d11de23b89b4812303a46bb408b8e621ca4391876f0266024404583fd1df61b7c62e4477842610147bc8385017a050c4e688d708ee30bc48f8b99141209341308c270a0e127c3e88a3f14421f9c518840301d23192283ca0908ca235c4e689e3080a14841578143153a28c43e187cb144e2a2c41187eb1752141c21a85c70d6e))) (q (q (ReplayFast.packedGroup 6 0x290401083d907b6102420281fd0a4a03d404787e90eea20ec74d8fb50ff22ec46968cc312061db4548408f8a4a03d45f3856d151d0086520800703fa149407a8009011e227444a889b0f9a1d1451788410ff22ec40ac8455145e10140fe8525004231e2047ca41081210141fb8a9d000e07f46658d9f0a4a03d4004808f15ae1fa43ba883b1d361fe45d88d2d19861db45478a918ada2a4256bc52501ea28845178be718f22dd422a8ce70ab615b42b486b90d7a1afc37f88a312220efc5ce8659059e00ac45089a995ae202a047ca41080a0fdc54e800703fa332c6cf85251b86023c3f4883b10ce32fc7da833d06ae26a415586c710b2249c14180811d3e3dac18c84e71c4e18d432c87050d51023e5208405000e07f429280f500122884517808f18f211547da87eb0fde1df442087f9176200840ac4a8f8d8e241a047ca41080a2a7404786c71165023e54e800703fa332c6cf8a4107ee370c0048525145e115420280f5151e023c4d482ab16321b1c42c801d01022bd412085b312fe05fc7e24af5945e339c5108abd071a156c2b486b90d7a228437f83bf101619641678ad78d1a1d82547c1fd1996367c1fb8dc30a4a03d45178ce7080e102420289a905562a3c3638859003a0a0c7b5824d12fa28bc20384090a4a330c3a78ad11a9a0b6c3938b370ad23472547ca2f19ce288455e838d0ab615a435c86bd0dfe39241df8d150cb20b3c3b08aae9483001c004876f83fa149407a84351c161f9c3f487eb0d721afc1b9837706f22a2c5108a2f0efa1c2c5ce8b7508aa1fe45d885b100562d7a39cc46b0a15138e2b484e30ba50b7e724909706660d1c2e286ae854f16c47244007953a0024020800683d715b40c8878b0fd20d4421d4041880a1d32003c1eb0012001c1f783d911be07fc474400783d62a74004800711d201040ffcedd1fa9010616f82410e722a3c47c824d00820a9c52b4041913e23b447880fd01d21ca4393876f008222746888d0f0d8e04cc39e88e703fe0d6c520404186ea0102547c681151d29be2cf858b1fd51ce612088e118962f0434083fd990623ea16fcb63054f0ff43e140078012227c47688f1000e237c76e81f70ada346c3f387e915161e2c5108a2f032a0e441c580230d721afc1bb8379169e1c2428487310b5e1a342598810800f00240f58a9d054e001c5378ad715ea03740f084350fd22884518874c800f23e444f88ed11c2312c65483570fce1fa43f58f8f151628843d483910712394c07e80e90d720ddc562832b000e12dc7dd41eb953a002447182df11be07ac1ed873883d7002454e88e305be07ac39cc8e914261f9c1fec3fd0e990b7e0fb856d0a461da20f5c009153a07ac46f8edd0ada346c3f4852317cd07ae29188e314261fa45108351113e23b447881eb17ce0e2c1c8837706f22b1412d8731201907ae47186e901ba07ac120824f04ba238447c864300260b7c2cf858b05263faa16fc6ff19b619fc7f5817f030a06bc42e80390c2107ae07e889f11da23c416f81eb03fe0d4450987e914420e24450873915890b7e1d7889f11da10d482787e70fd21fbc2d78a8b0f722884517884107121ae435f837711421c243d88b570dfe19641a8868d0d2a0b7c17e4b5791da23c42ad859f0b16174c2818feb0956192c4054b379c422abc72485eb0ec12c662cf901e95eb1bfc342867d1fd605fc0d68ae1860a0f12153c6e9054e172c141859f0b163a3442e4ad78dfe1a1433e8feb02fe36040d7807f060a08ac0e783c2957b28847be4a9d93e22a740048a0311fa3a5c5084a9d801223f450189f1153a156c2b68a0303fa332c758891f07b6407254ec00911fa280c4f8852501ea07f446b8be70fd21dd441d8dd31a9210ec5d884051d7a1db4548c13514ef0de4608476b91420e22010c6bf06ee0de45ce80210e461dac2458cc50ba121d62cf858b0e5a21d433e831494df1ba4153859f0b163a347f5885d0cfa0b9c61a4a3b8dc216bc385445588aa11444dc8b9d11d912c625884b50c0128e632687088ff301144618fb1113d1e260888eec8d33009c43d80cb0d311d9e08a828507351cde0748dcf01211a6e57a8bf08d3310cc21a8879015a0c7c6da46258cea38da2a9c00d0aa5186636b8373143e101434c86190f861f9c4418bf1146218945ad8c41004e03a42b1857504ca1a6c11886c10fb2127a30cc373080a28fc54587b70c32127a312c405086a3d840db8d17150236fa30ac433086a100405680ff83ca03fa0d9c69114922a2c71641a58dc634045b5889d06b60d1c3f887cd0fc210d41c581b5034900260048625036517261448ea68aa7190c3b344d98cf230920d9c0091405069607d8c46819f052c4da40119e06298a004c009135a1b144da8009801202f406784d9023200444fd853b0c29004608c852f0a32145c0d984c1072a06942d385530021136600484d9017a033c36285c9080a27f443086c50a761c7448b86d50226386c3218f2a8b93423426cc9fb12e2002469d80cf18be262c2028373142223646f780e58dae0dcc3e188831cc9033e00480bd019e039429d86c512d2074608c861481cb002405e85c901ca27ec08c85170b0e06cc0e880118022417c82e40118022399a0e8c1d109b118561cb827b200506ce08c905f02d103964b880cf801202f469d80cf0d861b144c1840501ca) (ReplayFast.packedGroup 6 0x149407a8abd136a20ec44a8b750f861f2c3ed8823026a24ac41483f703160b644c782b310550b662928d1d0a16141445c89a3134e343c20984e708ce174c0fd874f06962b7c39182d9076d0ace1ed82b2826b002447580f5135e2dd43e588230a4a347455e88950f4e1dd41fb88b9134e01dc72d8ba71362242c22a898f081e343c209873d0eda04d222ac3db09e10ace32186e91b86004c42b84d90f6e115437f4135826a0aca31ec67f0dfd13c66e188eb0a16117431e87b70b9613c231ec8bb1f963774278cd4515910cce0048007135e0ccc47589ab0a4a03d43b784f10ab615b42b4855d121621bc3b1898f19f21f0c3e58a8b0ef618f23b1c92b09e215b4485855b0dd203d41ed80130dfe196422a89b1049a098412e8949163219f417d817f0ec61ae46e789928ec715742b488b91346269c43a889d11321f3463c86bd11420f1440582cf0ec5264e35b8f4490df093c798886e89e3149407a8be71076225427888250f9a28c464648758a4a03d445c89a3134e1c24363870b0d1a25dc2e38c5d156204b4398486f84ae093c4d885cb129120ae5d489b088ab19e433f82fb02fe172c1e28455066a3f122d9c2410b3e162c3db8293136209744a485b31d1a020442b42938c860a4a414c90b03e22ef23dbc59f0b160bea3b7c00713690cce00383331355084e0b9865104250cce4d7800911d603d44da8b750f9621043e18a8b104613c42b6890b0ad2156c2928ce70f9228cc3bd863d131e0f6c37f876f12921b1c4bb8df3025e0cca3b7c9af001223ac07a8b750f9621043e18a8b104613c42b6890b07de156c3e48a330dfe172c32c8bb313610cce65888b9134626c466d867f05f605fc2ac85ad066607ec713463d9172268c371870b054e171c40644f18a4a339c45c89a3134e141435b870b0e1216c434a868d1772174c0fd834a88ab336c33f8a2305f50a9e38482a70e15007645084f10f6d001e00e8a9d000e002447989eb13e6115436b89d51372230c6a48e470fce1fa42d78a8b144229343848b5b1882193425a880b1cc2090432c86d7096e199c4f78c8313d915fe48c8c95095315e452a413189ea1eda00eca9d003a1014098882a84570524122825503fe2d6c44787f10f9a359472f41ff81ea19b432e815d0fd2359472f8aaf144e158c4448c4082bb28847bd838b0ac635020a4c6d701ea2dd45868a2703f222246208d5d1c963a2a098ca9d000e007420281311d2e33f2098c0090e9900760038a9d001200743b78009003a03d450286d70d8e261451887c3144e2a2c3f588890e1210cc3518b5a803b23c4476889f11ee23fc36b856b1882220c4478a3f15161fc43e6870b0b621b1c4738a310d322fc2003c00713d600244798a9d026200746cf814903fe24520a4c9eb11e607f45d287eb0f52062c1f78149129d00761ed801c8263001c0048a9d026227ac479801d88aa24540768d1b0fd228840ae89151a361fa451087e715161b2c00e838a82bb28c44c04131800e2a7422a81310316001c4f5800911e607f454e815d1b3e08ac1fc8cd8845727ac0fe8ba50fce2a2c68089ef1716090412b89ce82bb001c4f484a90012001c47989eb1a921fbc42087ed102e1fa451087e715162a740988b1902ba0cf431e86ff0cfa1cb40bf85590b5a16e45a78c2b045505760ae89ea8953002400388f313d635243f587a9153a04c458c89350afe1e3c59f899300fe12a4523422b82fe36040d7807f045518f6155858b10ea3a3480d415d83fa14a42738bbd02ba156c4f686ff0c6a32da2bfc98106e623cc0fe893506ae29f452287eb13de1ea431e886f13d912a6178824104ae16cc7dc8f9888ab101466c41318012001c479894f13d63ed43f587a9031607f454e81311b3e05263638981151e0abc1fc41318012001c479894f13d63ed43f48a210fce28fc7888455130236fc518814911e63ed43f38a3f1b7e07f45c6812d0fde21043f48a211372230c5f8824904ba1c9c098882903161ba47138bbd0b5a16bc2ad857f19b612a4799872c951f23cc49a824f148d11563638a9c803b1ae425b89ee800f2a74004800711ee007454783d907de26641ff8454951f254c5208d9f07b6233422a4a4199f20ffc51389a98fd6284a00ec007153a233400e48dd81ea1e2c5108be7031e31e45ba855b0aca15dc01186b90d7a0ddc1bc86ff0e4e19644d448cd880a20ae36389848ff331e47c38b74803b002400388f71196277454e8455003a266467c8dc70dc60dd43e181f903ce1f6c54583b51a1e1c2c2a6857d8eae20dc2404455923232548418435130a1f9c3f48a8b144231e435c84b70d96280200ec52703161ba43fc8953163211543f487d1112a007222ac18b01ea232c4e086e9144228bc5f38c7916ea1afc1bb837904822e7469484550056151439388290af91fe607a835114261f9c3f48a8b144228bc63c86bf169e20ac562401d92322c64363898506e636fc096812f11ba07840fc801d0b1605fc0108ae10dfd007615588cd138227747e08e8d0ff2128c49c801d18f923761b980f5119627044ee8e2508723eac1ad87f90a8a162c0bf8ed3212e172c6948b1d11ba20943e68b268ff30aac4668fc11d1a115413a84a288ab0aac4668fc11d1a16cc04084a2850719f41738310811f0a0c25140218b163e0a003ca9d0012001c0fe8ccb1b3e)) (q (ReplayFast.packedGroup 6 0x1ec1be84d9119a138c307835103de10d43f38a8b0fb628fc2188985055e006c1ea863c803707bc21a87e90f721f9c54587db147e0abc00d863d93321b8c1bd8831081a2d446808d0f076a1c2c16a81710536120440487a28037286c1c9801b04f6035c4ff83c50cd60b3c17e460f9c22254a218ce110d96254c500835116d610c46cf87e907aa21241c9827b1e3a19ac4ff45ff886207bc0778c9689c724e407781ef1f56325c21c44d980f60ccc48c83ed1e4601ec1be86c7127232bc4c243a78b3e18f21bec07b14050bfe07980e3028a0e8c1d386b906fa1c2419588d480f70ccc020807b07aa0bfc6cf84ad895a02a62b680ef07fe02a2256c3ed114624344888d3107aa367c1ff86e303fa149421a87e70fde28fc3ed8a8b108234443848d370d8e241c1bd84f7106204b45a883b5065608d416b81730f061e143c387270ea6317407984d885ff0ccc03d804107da247c4cf81eb8ada03bc054c1fd0a4a12b203dc07b008207f419980a905fe0fdc20283ff1b3e3c640b584e301de07aa271c3bf1e32286c06b86c71b0e08ec1c942ff83fa149417f80ef0ada12b668d84d901550bfe17f8d9f0d8e07f429284350fde210469b87eb0efa1b8c3f38a8b0e12344481387e9145e343c2718a5f0bfe1abc1fc8f17124d0bfe50d80dd05fe07f4292835108721fac3be815900ba07f429280dd0fd61df40a9812f0fde21042718d370fce2a2c81387e9145e12b4055855b0dfe196469082de85ff0bfc3638f1685ff1b1c5c2892681571fbc42081fd05fd02a603d8333001202a41fb840507fe367c78c80ab0316286c06b86c7024a251413f839281573c641ca80d70d8e25143d78d86815301ec02083330152183c05546af83fa01dc1aa8b928c1f156c37f865903fa0d6c27686af09e31a445fb40ab80820ccc03d80a90aba15a427880ab0dc614946a487e70fd21fac5458a2f0efa409c68887091a1e17fe3468d548157367c2b68395170a16cc5718dbd01560e4a2d9c90112460aac084811b0fc913c652f833289b31fac3f7877d108238040ac445588a2117c72440ab80763622054c1fd0a4a02ac52f8455016202a45fe445588aa297c0fe8d4905ff14942e98d370fce1fa43f58a8b145e1df417f44ad808a010c0238f62815707f429284390fce1fa43f587ef151628bc3be88410ba612b40558a5f02b112b629285d31a6e297c17fc5251a6a142c5f984ad08a20a9a168cda718f901ee03d83ff07ee0b442b682ff1d610b46168804100f60ffc1fb83331d623c64278893f06921362278ca1b01ae3fea26ccf1902d607f426c82ff08762b3c0c844d981de0bfe48f871f20b10b4603d83ff07ee0ccc7588959189a3c6480e85551f9e168c38f8f8c80f701ec48f856d008203bc46b89cd03fa14941688d1b0fce1fa43f78a8b0f1628bc42081950a162fcc69b84b300de0a9a168c07b123e15b402081fd05a2380c44d42d192b201ec48f856d008203bc46b89cd03fa149419982d10fd21fac3f78a2f0efa21045f981591a6e123c2e984e30e1202ac72442d183fa10e41ab8e11127d01ee19980410e3e278c4e688d709b225641a8818b03fa10e403d855b194501ee29281fd0fde21042718d370fd228bc3dc87e715160d4424785d309da425c15386b70dbe347437d850510221964079874b0e6201ec16882fe89b31bf47a88fce88cf115c22885ff1389115642287f11a910ff632186810c1d0cce003875106650d2e20286c712b90cce003897084530fac219834911c5010600488f7000e23941598041045215b446f82d911c2148c19942d987da0b641ca43338012001c47288f705660104114856d11be0fb444f88ed11e20ccc06e87211da223e431b83570aba15a4273846512261a54348868d18ba202c4d987f7101e0adc23c8b548667002400388e511ee0acc02082290ada39dc46f4229801223dc291822885f739a447d4229800e0acc00488f711ca227c47688f105f6037411488e105b2237c0fb8a650b5e16c45de8839108a20ec54587f1145e10e4712850b06b6117c84b42d987da2b8c390422985f60acc00488f704520ccc47c4229855e002400388e50dd20b641c983ed07aa08a46cf800517821bdc1fe42d9801223dc140827111c61c8416c88de866718dc1ab8c4919ed0bee003800911ee23941ca83ed07d6237c47182d983ee1da2159c00911f9004e1fb83ff11d20f5478c86fb0dfa3e342aa8f751fd5001e004800711d626bc4d58525002639744db41c38a4a03d46738d1d178d04d6194861e802704d41998009000e1dbc1a589af11d626ac29280f50026242c047c1f12079004e1fb86e907b6370c047892b0566004c4d885b304ba1bfc4a4867d0d0a0b62047c8bb04ae093c43789b112921edc155808e837f1a1417d413586660fdc0048007135e26ac09a855b0ada242c4da81bf1256070c1a5c98f081e32320e1c3db056611544d841bf8012001c47589ab135e2dd43e4881714661cfc3e581350ada242c2ae85690ab60ccc37481bf1a3207845d141bf801223ac07a89af0a4a1dec03b88231172268c4d383db0dfe0d2c32c89b10c6e3e846678ce91a7e1af435d84711a5e35544058727037e070c3ad445591d603d437f865919922c9c64643b78d1a202a1a5ccdb07ee1bfc33f82d99eee0bea09ac007135e0ccc00489ab11d6) (q (ReplayFast.packedGroup 6 0x572254c1ef095107fe0a48255048a07fa3b1ca87149e29ca0d2c37507fe06921a1c357068632a421d8409188d1bde2ca81b08dcf3bc414c468b86ae2b1a016c07304be015c0168c8e8c1f18d41cb80dd0bfd0d3e31a834e8bff199c23286ed1112207c4258ec68b771b8c66e87e70fda1f6c5458817076a1c2c3598171038213ac2708e4884c718d4333846514e615e4444834f103e212c2fc86bb0bda142407c80e704c61c9c8128dc88aff18d4120834e8a933d6472244d984f6190c26c8f39072d13a6582867509c722244258bb489bf123c33587ab10cd136613d864317dd12b60328168891f0d44703447d8c5e283223bcfe1123d10c613f826d10b5100e582867504a640421a7c4650cce366c7c8433f8cd6337a17fcad91fb50bd61f4847c85b318cc49f42b3923625541398788854f25646ab891e84f31ba47df41f788a6115c30e41cd8c2e17cc323414d8ac61bba095c6b10b5a156c4eb40ab8cde38d2054cd91127d01ee13d906c805300a4139826904f216ea014c92304fe09b43f2401b805202ac21684f9000e25ac03d8a0507aa2664371800911ee0fb464a8919003604ac49c80a9039a254c4e089dd054e1f9c3f48a3f0fb62a2c3c5870b029a26142188a02829b03bc371837b081a0ed45a8817109020b5c17b882d032a15dc3f9407b805201ec014842d09f2001c4b580ab001223dc054857f07a626640c586d7138227741bd814d0fce1fa451f87db149a13dc20683b50dde1bb409685490aea363a0a6c029085a13e4003896b0156002447b80a90afe0f4c4cc837b0dae07344a988cb13ba10cc21a8d1f067e0d3c3ab883703ee1f4444a84f718360bfc0a684810a96158c5f141f78dae1f745268b5105ea1bb20e6c3d103ee0ffc4cc40ab805210b427c800712d602ac50281cd00350a9e64a8434815702ac014812b127210b427c800712d6002447b8f230afd04ae0148a03005210b400488f709f2001c4b580ab025607dc4a98349054e28141f68919192a17fa153c42d09f2001c014896b001223dc055812b03ee254c1a4857f08661fa4526866f0d15084e0fc874e83ef0fac1f4857f140904ae216802909f2001c4b5812b039b09041c9412b885a13e401480ab0036281436b81cd005210b427c801b140a002447b80ab0afe062c003896b025600a44a9842d09f2001c653896a83d71f9c51f87db1ac213da0e6cc9d0fd22934649412b9abe0e52055c0290153101403dc9850d8e280a014c42d09f2001c0148971085a13e400380290ea101a6071812b172900a60148069015607dc508821300f609041cd802900d202ac0fb8a1103d607341f68eb10152247a0f5c1eb01560a9c49f891f15c603220f5c1f700d207aa153c2a703ed084e1f681eb123d07de05582b2839b0f540e640ab80f609041c9802900d2100c6cf81f7085a002416c84ad01521b8c4e889e70d8e26341bd860f1a9202ac3f3855d147e1f6c54584f716a20ed4384812d042508a6490888507362b8c11442d991fe238416c847711bd07de0fb82a780d22e12114c4d9124107de216800911da00a447f889f0806367c371806900f609041c98397160e0fb411480dd11c6237c3f387e903ee15b454586e70f1606540378079054d100e034802900f60904216800920820e4c47f81cd87a607ac490406980f600a403481cc8697210469641cd87fe3ac41209041142101a620283ff1b3e09041c983d519f900a621684f9000e07344b8834b005100e601c8068869710b427c8007039a0d2a17cc0c9123d073603d81cd05f10df64ac837d123d073612086d703990be617c82b3885a0aca17cc6d700f6090417c81cd94a214940fe856b0dae10142038409039a0e5c69685d301ba2bfc5f187e90eea13d465f8bb101621cfa17cc56b00f609042168009113e23b4620888311122234545881f1082148c274839701ba339c17c8d9f07fe306c2b58c4111062a2c36b83ff0b5e148c446884109d2222440f850b08be0a9a17cc56b18822234420848f1112207c44787910fe223c444f8241075e0e5c1c980dd07a20f4c5fa88e311be13d40fb894b02ee06543c282f90ea6101c21b407b885a13e400d86f7001201ec00384e311fe14940fe89e713a21d8c6cf86e301520ffc490876f12b635243f387ef147e1f6c54588411a2234dc0558cfd06f613dc1d983b5025a0b5c20140ab87fe1b8c6a487e715161c240fe85250fde210469b8d110fb628fc05489e713a2236c2e984e909be02ac07186c7131a0dec418832b1dc91d8e21684f900361bdc3b18941001201ec00384e311fe1edc490878703d51ede1e98f648f0f1bdc21684f900361d6c03d476f87d20e4c1ca8c9f007609b442f4763885a13e400d86f7001223fc03d8b850eb7101467e474d84e62faa3a5c3d120d51cfe0228f708def10b427c807b001200a4202874d039a14940fe856b177907362b58041a11220ea014c56b0dae10b427c80070012010437788f5039a00a436688e68d5f36f45718d888c7b0c7c1918e908c1f10345408d1089c70d2c4b986d700122944472437d8556032203dc009000e006c4b8837d00f6138c47e8a110ad6310444787f11f69138e1ff89591b7a3ac226cc11b10bd0df6004801b11fa24fc508856b1882223c3f88f6886671b2c36689f880f723f450880418dae294200dc0410666) (ReplayFast.packedGroup 6 0x123c5e8895b124209cc1f48228856710b46de82b314162554786866f06e21eca159c2b3196a1b5c29382fa856736f434886290756062c3db83d3168e3c543574263800a0cdc6cf82b304c6133e3618a0684c70acc1ff86e3000a0e14157801b0b821b0c50789e111a62724199866709222d6c1a3826303fd0ace0028d01112a29342678a0b11f23c9c58182b2899f340444a8849176a199c63f43379b7a0cdc78f86c3085a0eac5078a071e1e199c199849087570eac490891b09d2240a248ca0f06e226221d5c6910c5e0eac5058b4712a90eae348834312b61b5c539866709c50d0e31784de866f23fc47c88e309d22b0217dc57f0c1d029e1d58a12800b001468440139cd225ba002c0130036029c17d80610a4e03d40a187110dd213e419b86c30922367c1ba8c0703c207bc1a18597000912463c990731b6e3ecc481433795da36dc268833685f7004c00d80a705f612443618fad12de1c445b58db70f56367a248c7110d8612442678d9f1932259c1a144cf8f261bec37e8f8d0cf2160c6db882689230fb41ea8d9f19320d0e5e0891c85f718ec00980a7003616ec1a182fb12d90d0e0538491003636dc1a1891a8923119420280610a4e0d5c21984cf0fd21fac6b68801092a124422986a10e3516ee2dd87b38d8e261a2ddc63b05f61b1c2dd46058d0a25fa2ddcdb7120e0d0e1f6896685f71c447d6806102861ba427c8db7120a165c595800503c228f412989650df90ac636289f68027006c053801306861b0c17d853d0d8e006c388863b0b7610141b98e6905621ecc44e895720e6367c3718d528b77006c38885c112fa22cc4bc89890d2206946cf8793120e03ec8398945208a093c204840706ae006c81180fb10e2227458686ab0d6207840f9867109ba388454285e485f71b0c36382fa868718ec38886c70b820d5c1a1840506e62d9c7c787b30fd225545108bf1146203ec268c87d0b2e33021a1c97d116625e44c3825708ca0d0c5c588511b3e3acc65886591fca25121a1c3570fe21eb4811834300be302a009c0a70d8e004c36182fb003613447348bf680b31f9c54586e30e121a343f4863b0b7601643388a2c89a314f4388898912ba2f046cf86d520820f5430242fb85f6239a009c6c70036029c00986c309a11eae48287938b2e2caa268c6471599004e31d801b0e22227c47688f111ca239c47c801309a21a3c47444d18e220f5437d86fd1f1a160c7f58a530cfa238a16dc4d105b51dbe3988f068e6706ec62346a186ae10cc3f587a90c6e354440087e7147e149c0308465092a1a842758ac518f91c6e31b87e910921f9c51f846509d617e435e8c7c8d1f0dec371835708661f9c3f487ed147e1f6c5458849102e3394418840b09ee0ecc1da87090e160a2c671854d01a21a3c334866b0e651a3e5d986b304b213ac270868e8de30ecc11a829a8b67248c2d98c0c85a3223c3d6802a8127337421c869503ce07e404990790ac61baa034c7e9109221fc03440938c6e0d5c44788890fe21eb442584391a7e079c0fc8061057e011c04987a3053a0b4422884570bf10b46441888f147e1fc43d684391aa2079c0fc82d10e9d01a636b83570c6e337434a868d0a4e01842328cab0572091c27084eb0de21bac2b1880b155e1c9c0f380688de3223c44487f1100210e424881e714d1139648d83e907260e5413f826d1e35125e33383570dae1bb444787f11aca222442587ad080e101431b8d3f00c20afc023871a85b741dc4be41ff8dae220c4478a8b0fe21c2460d8433086a1a540dd835b188d05460be81ff0355029e36180a68293288452683891c963502015c061057d007e6ae8563068e079c01540018dae101c204800106b6330c3ab8837003e23445ad888315161204676402b91a20d6c3a78ad106a239343f98883111e17bc3c987cd05b60ddc63c401f81ea158c0158c528003102420380f50d221b5c00084970aea19b47bd86f1112a13942be8cec80031024203814901ea1eac0fc843b0fd21fac526876f1ef61df47258001003e158c3958f6f02a11eae204840702921a4436b8cc30056393c32e862f1b4100ae07a85630dde223c44487cd103e31e459d802b11411e2636b8d5d080a2d9c20084350dde392c1ad81e71d15057621d8b0d0fd209540ae422b86ae101c204822a8d330124021804718260afa0ffc5850b2a3a32053c6c7014e2504507812b9cd22632053c6c70dae029c49388a7125a24c449e8405096e227444a87f10f9a1f645268f2714e62404014892517e221ec21a8a31015f06dc34c402992460fa464f80290725029e36387890dae0d5c053898911a627844e4896f080a0dcc1588ca909f60dc444787e90d1a19b43778a210ac62fc41c58fd31015029e1ab8e690c621a44459897d12f2257427d8da1080e10240ff8e6912fa22cc4bc9055120e1a4431883570dae006c473853d042e029c3f387e90fda2a2c526881719da04ac37740a786ae3684336865d20aa006c2e0843b068602bc05386b110e2219c54487ad10160b0412a8f6701d21dba3c4c6d706ae1eac4c4878911f61d8c7358a070f72255c3f2c66f06e11ee648e828107d20e6c7688d788f130d5c36b8e6b16ce0dc450387e90cde29344ab8a7305021e2448e47ab86ae39a43188691168e25143cd898717821d2c6cf47878c5e2d1a3b7ca4d1c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44f188d702921b5c02882af00361704049898b06e6287c0ff8b5b18823efc0d282d11419069600089e311ae273400d85c10c3213f41a14093800223f4051817312b2278c46b814900a2006c2e0840701263ac40d2904a812731042ad86d714e6247c46c88c507ae024c7f18425084e40b2203c6d711062a2c17ac4b720950b4631f8fc8854f101467040938dae29cc620891f0ab6085c1eb8c4f1eee024c038415d8d221e1a0a4c14902ba12a40b98051000225c44ac874d123d0a7615588d91eee0efc6e182e105ce216c105829d00e105760a4815d00a10a7604086f682bb10141ff86d7055e00044b88eb11316057448f83d30d9628341318bc5141108ae48f83d312b20df4443415d83de29cc44787f108760d446de895882930144000801b0b82028c0a4815c82e70d445c08f2682bb235c4f188fd03fe0574793895882bb247c17a897082931b5c15780010af229cc52a8883111e07cc0f28a3f15161fc468a84b70e1210cc34a8351141a235c4b888fd12b21cf43b6879f1a76262c0a48eb109ee20c41bd9093053608dc439414984e60f4461090170735028e202806980023382028c0011422014400080a3127e1b5c000801b0b8232a427d87e70fd2134c3468a8b149a306c6208d5d0ac6273446b87f300d220b468b84808147000449f80010146273446b89e30455028e1ab8409080e10141ff86d70002006c2e089cd11ae278c758898b20aa247c0348c47014602840a48959049e2bf20a4c8d910c5024e0428fe3036101a61ab86d708761fa45268e4b188235740ae856301fa03a44058f67029101460008a11000224fc153805100d21b5c3b18357000225c448f809308661fa45268f2712b20a041f4839b1da20322049c6d70ec6278c46b835707fe101420381731e4e223c3f88d6519861e7c31d888f0f5a0b440308d4f053901a61ab86d70002273446b89e314123efc31b849700d2024a24bc9e3092d0a9e000893f00a20d5c00088fd141a134400089710dae10cc3f48a4d14e63c9c15344d1880a123a266c1b10102216a247c6cb13150eae14085b282e725c44ac8eb106fa276a028c00114220144000893f0d2200043188b4712e225643a58bc11d61029e49b8e69130501460008a110c2e3e5c0008a09000b1a44790835704c500065fb8173000a0144321801b00021b143638acd014e03d4588908d080a28c451389a912a1029e38885c109f2227c47888e7034a10146cf879320e6237c4718edd014d0d0e20286d7096e224451840018d8a0d0c0b9801b0b8227f446389d9137a00021a1c3ab06861b140b9862f13fa1a4436b84b7113a22643f887cd0fb2205421a8a3117e221ec7f381f713b202ba1d5c4050687185c00280510c8613e4348862f0d8e26344738b47128a09dc2a98bee866f1c44288432f8c8609ec5308de6845318bc5a3894482e71b14002805109f213644b4405185622fdc02881730c5611941148dbb0fd21f4442a86c70d8a17a44ec89bd13062d9c636869b1b7e0d6c14a82611bd508a600d86c70d8a1c442e089d9118e26f44c181a5080a367c19b8793122d05ce0b98bf6840707bc0778b9482e70144362800512d21a441a18e1112a1000600f84050001007e36b801f096e224467c40e38a4e119431a8ec70bf2038c0798d70829f1b5c3338b5b11062a2c68a888f11a627244c480c3880a03fc0ff40518452006c0288d9f0dc60ffc0618a0b119e27144b68375029e332c67c81e703f21f0c51387db151622241da87091836153483c414f93be233c2e081a5099d030e061814f12e633e43e18a8b1a0232d2061c01b0b82030c46d89e712e6069465a40c387fe1b8c00282af0036170433382630dda220c44787db15161fc43e68c1b086610d40dd835b195a295c1ba80e901f60ed4101854d02e61dfc3ca40518452014450588cf138a277c4b680c301ea1b1c4c382fb9462289c3f588890f11007e07a86d70d2212dc44e88950fe229347bd8433003e10d2061c6d713be233c00d85c10d86281c06184b7113a22543f887d9149a10cc21a8a7306b60d1c62381b71b7e1eca061c6c71ed5014606182fb12e632d43ad89e713a2236c34886290d8e26341d58051065e1c32028c6b70c2e006c2e085ad191227f40288f450a3e3e4c40d43ab8c52279c4e888db096e0cbe232852701ea227444a87cd145e21247a28ec70d7e17da109c1e704250bee061814f8cce1b5c5ad8883111e222454587f10f9a200440f814f080a1b1c4ae846516a5030e002801b05f6236c4e889e711fe25cc29e86c3141e0cbc4ad875b01860cdc49040c38186402c10b83d702d2018c0a8885e866f03ec07f8825113a12dc35c86b70dbe1b841c58a270fd610cc21a835b068e0794557846b0aee142207fc7f10f9a10cc21a835b068e03fa17dc00505661b0c36b866716b6220c5458d151112207c00d85c111a625bc17d81ff080a1b1c4c442fb8af2287c07d86bf08ca1422159c2af04c718a434886670dae2d6c72b879b1b32220c1ad8347099a29245458c6d0e12011c11884050dcd08a613180050566367c1148a0b099e0ffc254842d16d613947864229800a08a465a8d9f07fe1b8c5e88883111e222454587f11002053e3848433086a1a94353852708ca17fc0a784948453367c37186911a0218a444e889511321fc4526881719a6) (ReplayFast.packedGroup 6 0xc6417086850416008403841498b2e0f6c46c88630292086c03f8367035a06c40be83bb024e00ec477413f85a2006c0118001123e165c1ed8051019225c407a8083127e41144ac85cb1f35020e20283f700460b4406480510286006c0008971123e262c07a83db077e0f0404182cf141204fc0c7814912b2097433583bd072105261ed8f771b86236443182ab053a31341b38148831f0f6c7bb8dc3067a0d444ac82ab053a31340a4c85b1f9a268209fc40513160fdc09f86cb0551008e0a4805101de032416881b5000206943f387e915162884517838b14621ae435f898b00460bd425b8959141a1a847a28a08804703240da805101de06943f48a2107160ddc35e86b9084a2dd43c587f10002278c4e688d703de0b441d783f7040625641ec83bf07820b3c0b5818f0322008c2ad85770aca1cc42e5881114121a3432d87648407102421280ef03de1fe43c18cc300de063c0ca856502ed069602881ef034a10d20dac00112e1069602881ef1c4a10ec00088d713c601440648971139a07bc16883f706a225641ec83c102d60efc167852711ba1dd41ad8cc300a203bc0f782eb113a20942048757106e006c2e08405034a054c692873f0e0e29dc1bc856508a905260a487eb0efa00040288c9b127d05260288001150e24fa071c9910dc634e2064c1b50d92000407182d10292247c1f680c88293014469d80011316149c02880ef03de2834348840513c6273446b820306b60d1c103889d11321d143ec881502920564097812d0e9e28344e688d708fa015c4b08a1c840f1a4400d85c1080a014425b870d0d721b84103812f0af9081e3e781488407014407781ef0d22006c2e08405040610e409787e70fd22a2c51784b70e1a1adc36f86e11a4a34a455641b5800227ea064c93f15c6327c06480a90735038e69d80010d4a262a041c5971eee0e9c66d807080d3199c2938b2f0aea038a028c2d1014601440348083036a1f9c3f487db1516288400088fd123e24fc103862d12e106d6041806900a234ec00d85c101460b4400080ea82072a2c8138a3f1fce10cc21a835b036e311a075c91f142603ac4c58eb1085e2e942198401015a194a075c3ef086610d44a68947115625141ad834706f61b8c62381b501d5020e03480511a76028c1688001003610b44c588fd123e085c2cb83db085e020c4ac8a130fd228841b983db17e20e2c12e80dd1412360417d408387b6040a034c0690106014405182d10002006c75888fd123e0dec37182170b2e3e743f387db15161c2434783ed02222a32041c0511a76006c05182d10002020c03441b7836e345c35c83a2810710b447e891f042e165c1ed80831c1e040e08182ab02673f8c266408387b6165c10b8f73022204cc1df86ff1b020e6414e808304763bfa099c3db02221bfc0d88399035600dc18681791a7a132a02cc37b0dc613dc687805919c61e8c39783b501a204ca07cca3f0fb62a2c7f39027204a1e7c680805986f61b8c378883080a3125c69d80a30002262c75888d7139a278c1bd86e300b201443f387e9147e1f6c545878b106213dc1d983b51a1e3404384823501a219440b8829b0f3a1e7c56887230fe6409416e80730aee03e40ca405180b2125c0008d3b1316028c1688a15086610d4178805112e20fac2174059800234ec4c584971d621b8c051835708661f9c54587090d1e0dec3ed83b502e20ecc1678a3f09ee034441882d1090a0162347c001198e25c2242c6370d1d01660c58a0900b225641f582810d02184c18b83110172121202cc28b06f6278c4e688d700b11a3e05184971d62000469d898b13c6273446b868e892f125c3f48a211a7600044c5907b000234ec4c582d112e20f5421786a59cd2127e3538a0c837b2a2c51f81c1037a2d3c1d144978146125c5098433086a32a4028c1e5068e0d6c07d8d3b0036170405182d10002262c46b89e312b20dcc6e08a31204a1d3c3ab87c30f921f343b6879f106e28fc5458a332126127c35786a50e1a014438446af951624fc4f189cd0126283414d86a1046208dc5048d0b0dc21b02353c6c913f5125e05182d1000210cc1ab8351092e10ba049c691012612da217c93f085e23f2316c42500023ac446b89cd0dc60dd452b8b630e160ecc1da80fd046618b2350c63f162103ae8138947115603aa329c4351d62235c4f1865281d71b8c075870a8d370f6c1ec89028ca7311c07586e306ea1c2c0dacc61036918b60e089ca81d710d421980ad0e6500b6075802c8aa709f42a9457f8cbe15fa30cd027212d023631c808c884f0f5c213429d87ae0a72016c46900590676314819c8c1f18bc57245ff882a2a6a2ddc40f20fd16ce22b8d708aff1b9432944ff8c5237f20a8c3d702a10de61bc873689fb18b463544fb898e3eda274c3ef163100861ed802085070f6414144e587be274a271c21f1dcd137e1f08ae289a70f7c70e44d1898a13fa24bc3d520a10bd650987e70fd22a2c510838b0d720bd2213cdc30f5e31d442c442581d2101e1bc838a85f73b5c37f42eb8f9a1e44643838b031e008c450408385d20bac7f1885b010601c20d2c6b703490b46000801f803e28420d2cd291c4105260f780ef02a5024e38680518dc2120200fc1490002273446b89e300a203d400f82fb1315007e00088d713c6028c0a489cd00a2007c82540518146)) (q (ReplayFast.packedGroup 6 0xaa40578a110dae08b40618093048210b447e800901b204ac2ad85811882220c54584b70207283431f860d0d06040a095c0c3055203640578a110dae02f44b88093048223f42168009045a14e4075812b131605cc4ac8c2105c6283411f84b70512057644e87d910f104ae05788fd045a10b40048539018603ac15480d914222314081c17312b103660578a11085a23f4004822d0a720fdc202898b0d9628340ae8959118a03ac2c0858d0d0601c41738b650cae0f1c42d85bf01b20a92075c11714ea216a061c093015e23f405e8971085a0024116853913c6235c4e68a09169209744ac80c30b1e03ac81f891f1f4a3ac41ff8b29131603fc44e8d01020628fc3ed805882071f0c3f3861481d71a146d740c3815e02f44b88a0911fa10b400485c113c6235c4e68a111f7e2d6c67080c3111d024e04982c1017a02bc4b8812b13160dcc20288fd045a10b400481f30b1e03ac4ac86a10d024084506903f1d62340448f86e3113a1fc43e687e1086a40a41c840eb815e02f44b8812b13160d4466b4093815e282405e80af12e20b04157812b131610140f9842d11fa00242e0863501263ac45b1900f0f86289c54587eb1a1e03e4075409383e602f4057897105820abc095898b080a08b421688fd0012163c2e089e311ae2fc43e187c9144e28fc5458a330fd621e45b38401142610d4081835b12b20794812875707b21e7c41b86ff0126196414d82370bf50b06095842d015e02f449f898b045a25c447e80090a7210141ab863b19521f9c3f487eb147e28843d48dbf07223d6c16042d19e92340208bc475022d07ce057822d085a23f40f9891f1ebe00220f9c29d015e284436b80bd12e2278c46b89cd0256262c1b98bf10f8e1f0c51385670af628fc54587eb111221e46df8c1b0e1210d45ad832b038a19340f98aae822f045c28e42b38d2218bc30e42a9815e284405e897111fa10b4004822d0a72278c46b89cd127e0a741548db3123d0aa636b9023111e22745ad86ef1ce61c2425a864d109a202a14ec0af080a262c095c6cd025508ee01f8458845b02bc105c02113e104ae4fd80af817a10b477a8213043602bc09586c30c861b1c0048acd041625bc4c48a0f080a039451f817310f230f414482771c86183419e865906e1082e36289690d8a27f436386c50dae260c2028e7f01c904ae5fb80bd1dea086c057823b085a0024109812b0e221b1c36289370d220d5c734863117823ac48398ecd1456196433f86790d5625fc4388e190f9a3942095c20b128204ac36689fc8417342405e8ef5043608ec36382db0dae10b4004869106ae39a4318868b0d322d1c4bc822d07ee419c4a2820b120e085c213423b995a2494734895d0d9a25a2057c0af1dea086c2168009042631fc0c7c7111711053e56a8bf0815f02f43a886d704760abc361814f119e27144ef8a070d8e261c0c78343096e22743f887cd0fb210d45f880af10f5053e05e8ef50ea210b4004823b0d86170415986c7029d08ee15880bd1a12081c3a8422d916625e416d86d70ab616443779047120d086e0008e2e840f095c10342138a7a0022105c3571b421974336902310e2223c3588e7309d6393a103c6d70c6e2e8433386bd17f22d6a0dace8116b50696085811d10b902f6010842d019202f44f88119001214e40d28aa3142106960648021017a27c469d898b080a04640da893f166a10b40048539023224fc101816903c224fc36b8dc9034a25620dac0c9004202f44f881190dae10b469d898b001214e420288d9036a28241cb8e3b1fb6256453a8c9d0a32156c3f387e90c0e28fc5458a4d0e122d0c3448b87074237bc5068289045906d605e8d3b02a339ac4c540bd819234ec2168151017a06d4004853b02322a9c0e88940836b046436b853b036a1b0c1038b35127a39ec08c8e3b0a2e248c2ad8cd4840f101459a8926836b063c0da853b03a1080e0318f2a836b425408c86d70a76098c25b893b112a293428b855b0dea19bc4aa81a584e60e5a0c7c4051ed6098c74140bd8192054469d842d055e063c05e8119154e26347348cb4831f03240a881190a7634ec0c781a50d86262420283971c760d5c142827112ae10cc419866f0fd23cb453a41a5823206941ab81b51cd6133a0dac6d70a76261c33386ed111e1fc421b81e11fe5069636b9067080a3dac31b8667072a0d5c3768be107a2223c4a287ad0806122c4dd418f8192054429d8d3b031e069436b8e6906ae18c47428e3b1ddd069669d8e6906ae3a744c3418f8232419c2028395072e0d5c318869107a21e6c4a289870cde3dfc3558a751e5a219a0a8c021019234ec2168981080a054449a884309b21b0c4f689ef0c52098c4f983d507d63ac44a78f11067d05464df8e69130104fe25a8d8e81933bd447e40a38c62378a041c049008e1882028c1510861008e33985f88043008c00080a30042014475888d713c633e466586e314820dd43e181ef03ce1f6c5458b51076a343c384870b0a9a084c3468780804703240da40218106008c06482d100a2050c27c842d003600044b8891f01ea04fc010895914261fa417a8a21029328c44c540218b2e0f6c46c82ab0292063c42d808100420d9c1af809f041605e40d6418f91b205f46e183c5066a0b9c1058429035a05440ee80851d9e01c2010c3db11b209d40408283061e) (ReplayFast.packedGroup 6 0x20c427b8b510e12123409682350d1a38ca0b9c6550789057e5458d4b114903fe0fe80ed036a03fc54f8e0b04c2211444e85af0d72228450b83b70e1104fe12b8b62815f161c7e1404f8e221e4c51586c320e6241c32c8989128a07bc317869106a2377c355401f8a6e063a009c6c5080a3342000c0590002273446b89e311b2284436b813f131610140578013055e013c00f897106e608b4010891f13e2057c50181fd1a92391c2d78e0b029e38dc55587e701c203c41188a8b147209920afc3730a562aa46f780dd18ed007e000813f1316101450886d7015e007c4f8815f0fce2a2c25b905282bf05cc02c4013800204fc4c58405127e004c4b8837302be1f9c65440138026000409f898b127e013c4ac801f13e202bc02c84050e963ac41bd815f0fce05ce6a48bbb1406247c2958e88809f000409f898b080a013a0afc001027e262c2028a3f015e2e1c82941518242043442d404f82e62842009c0011422278c46b89cd00b228240098a0303fa054409f898b080a1894430801b009e25c41158eb103ce16bc723404f880a07f436b8373086a053c71b8e471c161f9c13086730cc2038444040138002282450888d913c6235c4e6805900263ac41ff802113e2013c4b8813f131627ec295810102bd013e1ff804f174a347c21981f90cce07cc1a38b5b04c20934752888e83d72a547fd41e786f60ffc36b8e37086a19cc0f5415f9d121f9c669891e802700045088a090dae23644f188d7139a01640a8813f13161014009897106e627ec01089f10a5637bc3e187e717e228c421a843304c209340a281e703f218f472f401380b2262c508826302be27c40098fbf1c6d057e4c5840500b2057c5084229944e199c72a418d84ba00120afc4a9045505460008a09142224fc0a8813f8d9a02ba072c253031902be00089fa80a3134428d401392b207840f7891f06fa014476540018d8a27f400080590026029c362842d0d8e036405789f501ca08dc4b440e5a0fa07f436b8d49130626f446387e70fd20dcc0a78e3715562a2c5268e0b004e08c438480e10e4e1934738404f81460dd436b87e71a26013a053c6c50d8e1b0c05389f880271b0c10d85370d8e004c362907d13f21b5c25b8a8b01ca260a051c1ef01da30fa027c37507fe1b5c3f387e90fb62a2c5108a4d076a306c52b8b5b160207042a680e1027d004e10d800100b210b400980a31d621d4429b86430d8e050c197827b0512013c1cb86c50242043408f860d0c220e4c289845907e60c2c58f815f00ce03042ef85ad01f316ec4c140a3814632b4363895d080a1b5c25b889d0fe22d9c21a835103de250c07c89048147190c363827b1b7a183432c8bf70dae028c2028e7c81471a441144013843601640098eb1014632ec49240a38a6e1b5c051909507fe12dc44e87f119a63a2448040a397822fda009c21b0002016436380a3124a2574361801281471b0c051426386a21f92051c6d7014624f44938691080a1c2444e87f116ce10d41a881ef0756248a051c6d706ae028c13189571312018431d828113b62d9c090810d0fd620cc3d482e31665098e734868b128a0fdc1e889db024204343d7885881470d5c33780a3092108de38e85108003000463f414f880a053c6a4422d83de03b484040bd817a145a000c6c5000227da057c6d71a2a277444d81fd0695000600080ae83ff0124021849283e7199c31a81e596b6299c497400193ee081c00041b583de03b4585843480031b140004101951628fc371810109ed000600089fc8367134428e418d869228f2000c001056103e615588b10a6e03e2095c03d1e0903e62c88aa9017b145401e810b08b100063628001015f098c7d1400180b2000436386c500c203e406c89bd017a02ba07cc0f90a6e39ac4ae8e89120d02f612c82471306276446380bd13e903e6333833b150d036629489f4818727bc36489e8817b10140fe8b911c8e38dc09685af0edd001633a8ec0800300044f68635000227cc361800513dd02be33381b5148d024e083905680b302bc47e80bd12e210b4004822d0a72030c06c858f01d603e449f80931d6204ac1ff86e306ea262c02c86a10d02283481f8d01123e22743f887cd0fc210d41da818d14610166057822d0186036407c893f11fa10b400485390b1e03ac049812b13163ac41ff8959142a0d443f38b6b147e1f6c5458058812702bc07c893f018623f411680bd12e210b4004853901b2163c07580930482278c46b89cd204225641a8829d1652262c55082891b5208fc174869d0206283431f845a82072d9c3f38a3f1b7e1fb440b8a8b0d2218bc0d984b70e1a1ac430d86b7038a13842758eda81f302bc47e822d017a25c421680090a72030c06c858f01d608bc04988d7139a093c4ac8681204240fc758891f07fe1b8c1ba8d470fce1f6c5458b51076a343c384865105ba05bc7b387b081b308b40618093048202bc21688fd0012284415480d91d620ffc07c855b0b0231044418a8b1a02040a07cc0d91d620ffc15482af017a02bc4b88a11045a030c47e842d001214e42e089e311ae03ac095898b03ca283431f80e51f922a2c5ad8e371a1e03e40ff41e5815e02f44b88a110552036447e822d085a002429c80c301d604ac4c5834301ba145a095c0bd015e25c4758837507fe024c12082a1047e0b3c168833281b3))) (q (q (ReplayFast.packedGroup 6 0x31bc01542fb8bd2119431c8bb716f100461b98010837f19f40df40f381e63202015c63300550b6e51382da85a30b4448542f581ae0f02175c3d3121500ce019816485bf0d641a28aae85a30b4440f82db911238e2168c0ef0a4a15e428582d103e220ec2bc877501de14942e9848b02b10b465178a4d18d10b2615588e2858f093c1b98291186e0e22160c413076a070438542a986ea298a003c711000d0a9e17683be854b10441d983270e110026388800885431b745d0429f871e212c35e8fa085271274252868684e3090408c82930076043442b827104da25244958d45136219ac47589b51be23bdc3ac429d8a5a1452149c10d207105361a6814c84cb292451f86910c620a44535426386e6287a11cc7070e1a0c8471042378cca39c2115c0330a91086e33a8b7c82cb3d540b241c5838a21ea105c05708c612520fec4e109d618620fcc66713d907ce13b8fca83df1a147e841eb8f8a28c20f3c0ed146106d65808a5914ad0156450838b01c201520cfc2611d6d036e2b4855d0a02036a0c7c25d1765057e2b48738829f0dcc1ba8974829b18dc12982ba824730ec7e14103837208e207fc68312b103e670a850881cb15d44f240df8db6053206dc5b30bf903661c0854e81a30a7c11f404f809e16cc2fe8e930bf100e62628038815f1d2430640a38556251202cc25b0721015639388a104920e22027c5631acd00861d083a3052e0a545a2401f87aa1bfa00dc3d1152a10c41c940139c7203b4628400180b2004c4e688d713c6006c4b880551d620ffc37183750002280c0fe85291a921f9c3f487eb0fde1f6c5458a210efa21041da8b511a221c243858ee3015e194419385af100e174c00f823316c5007e39287270ae2202a000c00101f2007c009858f004225642e58013000203e400f804f1dc203742c7852b0a2a006c4b880551d620dd437183ff00b21344051838b187e247c3e181e10e8e06b2010c01301f2013c29580550041029e2478a0c80ab004c216805902860004027801b003e03e4053805512b240746d6867d0e3e3f9202ac01300b2050c000804f0036007c07c80a7085a015480e85871dae401202ac013003625c402c81430002013c00f80f9014e280c504825d029e0152053c58f0a563b8437f8515007a130c76c8ed70b6a22a41648122803f0164009801b12e2235c4e68001085a007c75883ff0dc60dd40538a0303fa14a46a487e70fd61f6c545877d076a2d4468887090e163b8c32883270b5e02bc068895912f60fbc11981b5123d034617882d507e2062c39240af81c203440a940a7803e3ac437183ff009e03e400080590026006c46c81430b1e14ac770803d014e25641f7891f0246334c06a815f0fcd029e00980f9009e14ac00f80219d620ffc46c835114262dac05787e6803f004c02c800107b6247c0f7801b12e203b40108a030a52029c6a487eb0efa056402e87ef10823b143f38a8b07b225644f188d7139a10b400f8769142e1c7c2d8855b1a0e0b7a053c013054d0156366898a80430164009800107b6247c0f783d912b2013c07c801b11b2050c2c7852b1dc200f409180d5114a0d442d6843b0d9a1b243f3898b141a2a2c2028bd88037004c01080d903d6006a010c01301b203e40108a951fb60e4a010c0f90026000450480211e02247a010c42d00b20004009802101b203e450181fd127e018431c80e512b203fc75886e307fe14a44f189cd19a62e443f387eb025228fc3ed8a8b0efa1ea476a805501ba037c1cd824108620af45df80db063e0d540b5886d014e1cfa07fd01d0b0e36b42ce82e7152a061a07cc0130415036600980211406000402783d5133e0fb4758891f0d9229ec50640a78b622d3c1da401b8026008400d89f080430004027801311b201640a180a7004227c42c7852b0a2a036466d8fbd0d9a16d4600813d11490366009804f0002029c01089f10a56163c28a8ed909861bfa053c01300020fb448f83d51d62267c02788d900b22eec3f3802113e214ac36680a6815f283436580a78202262a027c01313f5007e50184e7153d004e362821b014e004c0008059003e013c07f80af0d860362057c3fd04ee40842398293015d036621689f513f23bcc0fe84e70c5e1a447c4404f814e007c321818f0436004c0008059085a1c4429b858f16221b1c6f08a2b154e145433f8609009e3ac41f8819f0bc2179c2d684d501820314163828901f1013e3218b110d8625a4027842d13b226f446389f91de6040c550404f8d8e013a00fc18f0436004c0008059003e036407fceb113ea35243f38a8b1a023e8a06cc6c313ee1b1c4c180d90c6a27644de88c713ea25a44fc84e70db21a4407f89510d36245c274859d0dfe196433e8da31f8616b4799401f8436007c000418f8d8a0004053801300b2050c0c7832f04f60a248208db91d621b1c4c18831147e1f9c5dd8916831f0004053821b002601640f98eb103ce036411581f90c2e27d411b818f13ed08de0fe82af07f23c5a0c7c4e703fa1b8c5dd89d9137a231c4c18a9f0fce1fbc0c785af1516210423c8709142e1fdc1db41f983f20fac1398b0f152a0e6c116c121106908ae70886cb03f31b8c4fb89510c6a19ac1a8831d1b9a28020f9c3d520822a5481a41e7866e007a0c7c37b0c6a139c29486e317761f9c3f58a9f147e1f6c54588010b5e) (ReplayFast.packedGroup 6 0x368435e86bb014a343c01282c11c921a6406686f50ace1c142a84099888a111c04c84b28e1712cc22546f7890a08941aa46f582de05c435746f1888a111c10884b28b471a1c25285a2816f0c6418880b70db7073c36d46ed8422089404f46e786e62aec36743a185220dec1ff8ab907411b8636e8a5a8db70cd404f46d9800226aa365c3cb07461114112847c8273025409c463981da18e2364c3df193d02d605a82c28d870f841cd42e585ca19f418846058cfa1812360c6c512a1185600089b48487185412145498c2a152202ac61500a90ede30a83b68d6b185468242df8c2a0b7a11cc6150471033630a80cc81b7185406d404f8c2a013a357c6151459008630a802080d3185403441c38c2a070a2d9c6150b65106630a84188403185410045f78c2a17da1aec61506b91a9e30a875e8d4b185471946a18c2a387a34ec6151df51a6e30a8e22851f185414746998c2a1d0a347c6151ac1094630a82508d17185463e46898c2a350a341c615155d126630a84988cf7185439546778c2a1fca332c6151021198630a87568ca718543a946518c2a202a326c6150e79192630a8b448c8f2dec4f8464591d2421c4734641844a1212003c713000d023e29380fb011d18fe41889968c7b026c4d24639869a093c6668a428c5b1a4c1a086b08c4b084404f45d78dfa154e2c185d70aa616f224ec58f0df90d2e36e834a854b1b8c15242c18dc60b020dbc1b9036d023630a808c87ff18cc1ff43bd893a0ef2267c0472075133629484ce865718ec195418f8cd6063a10fc21f099917062e087188a8717042a142278b82089a2d3c5c10b4d168e2e085a28b4317042d045418b82150229fc5c10a7d13be2e084ee8907170424145a58b8216922f2c5e51971177e2ef8cb88bc7178c65c45e18bc232e22eec5dd1971179e2f38cb88443088465c4225844a32e2107c20f197108461088cb88b6b16d465c45858b0a32e22c1c583197116062c08cb88447088c65c452b8a5632e2299c5331971176e2ed8cb88baf175c65c45b78b6e32e22eac5d5197116362c68cb88b2b165465c45938b2632e22c8c5911971085e10b8cb88b2f165c65c45d98bb232e229cc5391971163e2c78cb88a7b14f465c46218e2e32e2298c531197114de29b8cb8843b087465c461d8e2232e230dc7151971185e52e899d09f918564f186c513b1184600080ce8207040c77c42e987960ba2303c3dd072916fe3f18f6701fa1daa1b3cbfb0b7d0d7e1b3835f013d06d623285090d76056a065c3750dba2c040da87c7110628fc3ed8a8b019517e6173867b062d090e12182bf00b61cf2256c21f0959173e36b834e827304e401745bf8e760e3a2ddc4650c721804427884b1046222475485088afb1b5c318866f069a3a122abc5791b25086e10d87a7137502ae1a680aa8aa70774223454f9be22eca2a4c0d90199140620a8695182e21e214dc83109ee0a6c0968d2687b70f6c54144e988fa0f0226cc3cf04610ee61ba80fd01f603a44bd89cb07710c361a6830c875b04e41d644d789d629a2267c05d17fd0ba61d18231041a126a068c2e901a113361b580c6830f005417182ab030d100e25f80c708fa23021aac40306a90fe620183f887b3100c1ec43a388060e8a080c403020108ee201823a8463100c11840bd880602f2095c4030255132e2018798897f100c7fa44b588063fa2259c40315d112a62018eae894f100c4cd44a388063772250c40310d5126e20187c088b3100c22c449788061282249c40309451246201849a891f100c452448b880622fa242c403186111f62018af2813f100c04f43bd87b60ef2051c9750146241a23ac5b11a2e173a239c0ed1bc9118e1ea86fc80ab1b5c02a44058ad618d4232866717ae101222dc3c91d610b1e1a682c688ab1b5421a8bf68457185c115443b8c2e154a1abcc2106ad10e66418356886f2e0c1ab42a385460d5a21ac6170c8d10ce3648356885319041ab44278c2e135a156c6170559106e30b85be8823185c32244098c2e1922203c6910c1d101623285230ad62cbc35a85028807236436288c8880312fc26a43ff80c2316a1fec0f11b89035e06b81d687f30f3c118844706d62bca1f9c6dd19250fc62938c0e87db1b8c06543d987ca22fc3c78ff4804f0e243718026877f106c1df43d389da0d6435943d187ca3d421dbc73d076e2aba1e3c3e50b950ef60bf8f8a876f067c67443ab879e1bf21d1c44d088e0da457943998cde2f7a16dc3cf138d00261ec80090df908de16d838880b314bc28b4055846e0154078805887031b6c2af86ea86e31b8c55941e3825e078c0a9403f807e181c79541739436410420f8b7302e621da1adc56d15f50d5e5fb8a0c86ab1134223842315d10d46425815a86970ed453c86ec80131c4c004434999b611d45bb800e868f014c24a421b949a2124129821a82b7199c0ad426984d229b21a1c849149a2e3a19fc0e1080d075e2ab81d686770dd467f42338ae63352118c44d088a087c57940cd8dc60ed45a8816d02de3212017c02f1dbd00ce7958519001600ca013c2a5004e2d441da87090ca208cc066897a81970a94013840f09ee20c45a88709019608c45ac41bf837e252219bc4a70032003c00b84590a290cbe33b830109661802195c05f064f0d6415f4101881e040218ec6e31ad10c3612782ba8617)) (q (ReplayFast.packedGroup 6 0x1a4c35543078522292463642bf857e0ab66378e0c84ef1f3467c41a184ee01ca090cb1f055900a61ee8ca7005218840908a95072609fc24884971792169a090c3dd194e169436487a10b4100a61ee855b005204840458c33034216942aa86c70d8a084411286ed1b3e126c2228bf707ee0cd41c98d6f072a3154120827304fe037404383150cb223d449b83a1131a16ec4c341a187ba329c10e86c903420e6c13f85a082430f743628a95194e08b4303402987ba129c22683a3088e1e3424d81dd03aa00a436283070242163429b84d50bc9048654a8ca70242362c1cd41218242143c37c4307823e0c1a2d0c491092e1682014c3dd094e022c2268365088e0fdc1d18d9f05e21b144c185d112c600a2183c39b060e069a2e8c91713fa367c581888315161bdc5fb457f8a7a00ba2b2c5ef0afd151e3a889708a8315bc6ad451b86f6103c5a8428d8be20a32250c4a100e5140e16f8e0c89b71bac445881709af39045fb44a98cb219bc162c2c500e5120e0f880ef06b636740a9447b8ad61baa147c4170d120a3c743435188ca1b5c3338b2f0dd61aec1a8888885f7018417d446980c218d4293895f09ae1252233c33d069a1124220c3cb00e510f61cf805b04b2192221bc6d7111221a444b86eb0d521c1c2ad85dc83b7025410681db005d10ce32c866b04873f94039423d8d2218c4148866f069a15f43558415082e21944388a3f0f5a08f412144138e461a221d2c85519150ca6223844d188a0764198809e831b0f84111861b088d001633386dd085a0abc2f48629000a2f44441888b14922a2c40b86910e12343c04184130e85001631485e90cce1b74348818d0e3600143cd87311b3222bc194840f0826092c0588299874a0a621f2c7d5123d0f6e32c866b0df60ef61f28072874f1fdc35a432d865a174a1a4c5af1c2d0cb62a385d085b3157428142b98a0613d427986ae826b0cb409a42a997ee2842149c4f30aca140a093c35316b900d601a812682f7022c0bd83e7019d062626d8bf682f7033c0bd83a703122f344b84189819e05ec3658073031216744b8811f1bb229b2134c52911f906260c48fa709ce25c405488fd14120d34129866b18e22b220c4c59d12e209a43a6417b819e1b2c1548a83164a1c4c0bd8fed13f505ee2ce8b250e26224c0c483491f16336c3a78fbd1c3205ec1de80730a820a4c0d88089012e02e4366842b08850a4e2ce8cdb164a1c4c449874f1f7a38642a083490a421824301845d0432110403382cd0cb21b3421982d909ce24fc1a686b3057221940308a3f0c890626149859d0d0e146c2ce84d108f606c40d7800b041212a47c081888553033c15483a78e262c92154c10b023a216c06786cb0b3a01cc154846715062a947588a09074e336c76b863b0c5e05fc7bb893f10ee10f41518436874f16745048eb1074e336c1ed84e7003219647998f770b5a07741fb8da309061a442194467823a044c23384e715061964594898b081e029424f44678c4e282431d862f127e0a8c1358de6855308bc08987591d6218d415487c9102e28cc3e18a8b0fb628fc12e85f30cd6119c3a98ef708d20dd446b88fd054a139c359834d16520a6c4c5475984ba03741ed86590eb21f245198ef7093d1d6612e8b2719c11d5e27384ff17ed1d4e12e86008e9f167428d46cb8e7e1b2c552474d823e146a3a4c4eb0d651b2e30e89b487f31b2c1fc4747883a0f020e4c1e9082e0722326c57315f5123e2958516839304bc0de85b1039109a608f826907361b2411d43ed80ba19221d2c79f0c9904f609e848e809f0fb45b140238046013a1bfc37f07491d0e35587430d5104c61bf81308e8702c41ae473f8c361272267ccf11ce63ae4725865086ef14ac28a433f867e133c1bb8ea28e7b2dc4758473b8c62310a39cc29116c2292c636428d851a2c521c0c6670c7628844248a4d1d9234fc7598ce907021a9239bc29118051cce44588171c81168e16d8f6d098e168a360c587161115262c78b0880e71b044ac40259d32220c44788890f7e212c012406f80e601bc1bd8548815324fc54a8ae3015205441cd47319dd23a62397cdfb1839189630d871d0c4a112a05ac277016a1cae1f28f468e3f18ac0c6471d844a186c225471b9e6e0fca1fac44b088a08741fa45578a4e155a38cc7cb0f92208c5198ec68e2f197c34147158cfe19e400b416d82e205b4341422180ca08840b34423800226b21d6c42307591c461ba8af88e1b088c29c81688df3124c24b84910b4e0cda37bcc7b132d1b0e29989fa813b25c47588a111f7e0272107c221041e027a164c1150d85069647488df05920692175c6f707920baa37bc909131d1b2e1b184be87ab41041ea892911d2263c26f86c315b222da1eac3d507c2263a35cc2d705a61a0a1aac61b06aa1bdc10884b3088919d633d8c9089cb139448341e58cea079221cc25501e22c9a162c3650c8609dc18882c5084e10e22d4c6210d9506062748181013d15561e585a50422089424d847d013e0b8462a83c30aaa16a2193c5250ad603d45f486b916362fca12cc2590ff5079612e81e480b7016c19346998b1e1be22eec5ad09ba17722dbc5830b261cb22b3c2110b6e17922a8c0a100410cbe2c986f8819b139c052cb39152e31ea012ca8b0fb61b5c3358253069a18dc6c68d9515d635d469f832f0c02) (q (ReplayFast.packedGroup 6 0x2124526815b0dd611742d5c55b0ae614742d4c11307c902f605e83e487c70f8c1f2437f9106223c51f87cd06fd16460fd8eab02b114fe2c883e481af035c2f14501869a19bc2d544cf89ce0e621b3c57901f60d9a263ca21099d087610e83e4827f04fc75844258a020d7435940e58c361a6206fc42501be039472585bf0ca1045608a806302d1122e111848a89870b3c1884421877a128425f842106c2111211cc6910dae0dcc14882650e6e37b474787a510ca220c3e985ef082e0cac7068541112e2f9411c44978cba3022122c2450c910fa61b285a88457214c720400d8c8618845fb86c7158614dc5ed8bef001a08aa1c0cf6d079e061438a42ab8a521ddc0ac413385563f8c60f813286df095c1c042fb821a1dba168c3d11e250b2e2078eb08573090412e87710ea109fe1278dd6816f2ed463186590482097405b426d802a1d42005c00b00960352090c0ed2085041609082ca81cf13d4073850480530a043408612802b0b4412c83dd0f1e005408a81050099005613682d104b20f743c780150e4200a404580dd05f6237c3af8241175a20845198c6317ed09ce18e8982833b3bdc0ce8847067a2a2c6918444802b00a400a826d0be60bec0a182590d8a1d7c29f827308a909b62638258802b0964136801507ba1c4c3c7827f15b2013213fc02911e623fc36b875f0ea609041a788f884db005416881151de9005600a83e90572000413f82fb0ebe09b41c942b980520dbc15c89ec86df00a4168801507d2046c48a82fb0be61b642168f0b03f20dba00ac2d101ba00a417d8109002a24540f886d9085a1d7c78582730ae604ac49a42b980521d4c36c40158986000417d8015092e09b41408392802b0bec26182d1002a1d7c3a982b915a63c92261c00105a2042417d84c309ce2b6c48587131241130e20282fa87d3050c1688029024a0fa43c7804c85a3181c12c42b9850209cc49d427199d218045d585fd0cd2036c2f682b884db0fac1f482d1136d04ae5ea8d9d1da900a613880290e260f44362812b0b0e16647e1412b80520fac4e34029898609fc136827107ba00a454a812a84e3130c1408001135a09c42969062825704ac2968834898700043af814a85f709641ee84c305f60e4c13986c90be6115217dc25907ba0e4c139824117ee14dc045853d211a1b1436488f505f624da21bc6670daa189c5fb83930d22090421b884b1df91b262618001098e125c5fb874b1d621b1c4bb8d7f0a2224aa263c6c50ea627da234c46508d1130e3108258847709b411d436d8986131c28a4331889a3114198836c80e71b2403945a39ffa01ca1e5c3cb00e500a60148072816b02d403942f185e2168a1fac2f107e905ee178817a8e571cac03946058c0a01ca3cad01f00e516a62d4807285cb0b9403947939fee01ca05bc0b700e518f6178863c8bf317e403942e985d201ca303c60700e5061e0c3807286bf0d7c0394403880601ca3c7cca700e50d5e1ab807282e70bc40b943d187a201ca004c00900e50f661ec807287470e8c039428785e20a1a3c6c2f11d591e266ed807283df07bc03941f383e601ca00dc01b00e51e1e7a98072826704cc0394431886201ca3c0cfa500e51d2e3a5807285070a0c03942ab855601ca3bfc9db00e51dbe5e180728edb2684039476b98b201ca3b4ca3500e51d9617888768ec72e6c039418585e206123afcbd300e51d6e60a80728eb3384403944a7894e01ca251c4a300e51d4e6b780728e9f22f4039474d918201ca24dc49b00e5122e24580728e93306403946f98f1a01ca37bcb9f00e51b7e59880728dbb2c4c039407f80fe01ca182c30500e50c0e181807286c30d8403942e785ce01ca33ec67d00e51a1e17886868103020403942e385c601ca1f7c3ef00e50d961b2807281130bc4044436d85e20db2177c2f105dd0c5e18b807286270c4c0394315862a01ca042c08500e51a16342807286230c440394319863201ca340c68100e509d613a807284cf099c039426d84da01ca13fc27f00e509ce139807286d30da403943e387c601ca1ebc3d700e50fa61f4807287bb0f74039455187ee154423e46cb8a661782364c3e31cd91a4e29e85e50bc212f426a46539b7a01ca322c09b041a12d226cc9fb000226b438983f8807b14bc01e42e185c201ca01ec51514ea00f422c43f987f21362304c24d04c225ea0e2c1c703890c3e18780728bbb34ec4bb45d18dbe358a1bfc37306fe09141c440d582ce03540b4437f86e60e24518825506fd133e52684ce86ff0dfc6e843a7874e11e2066c6290199169638985a487d70fac03945cb8cd631ca1e3c3c700e516ee24284448b4f0d4c3a445a5800223aa140c28100e5168658780728aab172c039450f97ee127a191c6b306461aa2102c6530f2e0812175c2eb0729108e11b8422892f00044d8449194de237a1e5c3f7081e11141e58eb088472d8c065855f06890e862c1859300e108de1b98236868b289c44487c30fb628fc1b986d7081e2c0451284f70ade1a3a137c26f00e50c1e52c8a2485770f847688ad9202e405212cc6c50845091e31b89bd00b60964324824700c20af20a6c637137a0a4418387a500b609640a68649048e0ffa0a6c9bd060e1e944238865074227f4148814d00e618dc1a28e53057625a41208b0687430a4431b825900b6199c69f8649068a) (ReplayFast.packedGroup 6 0x1874002875102960f8436285d7008100160048eb10066001c30e800b000a02dc12c822308420ef422686f906520d942bf40b78c3a000438880fb07ca1b142cb8b231359002601980070c3a002c0008143075e10cc00480b7108e21444278a490f9a208c5e786c501820b6c4d640c1801603043a8825d000a156c2cb83e501f60e3c35f8505090e1422060c61d0a7a00040a583e116da154c02040b78c5217a477b824104ba32f41ea87508013187400482430b060ba40df40078016000400284f90be600cc05b86e31d6203043a880070866033412b86c509b224da066c6910611030600a814b1e3e0bc205bc001016e1d4400a814b07c219ac38982b9033902de34880010182225444c8849102a3cec27c80070d8a26b421083bd130613f449b875b06ca02dc22640c181821b1446340c18d221c241fb87070b620d2400084f9000e030432d8669086619ac7588375081e033412b8c63108e212c68988690a0503362ee86c50eb624da060cbb5109621a472040bf86421aaa019c033001631fc2028004813702343ff86370a461194273849500be123444a883b0fa2026c34a8a69038a06dc713409b811a1ffc31b852308ca139c24a889510ce1f4412b83091c1a0d2432d8669056a0b7c20b88788067002c000853d017e26dc31086d5006607345fb4033800a002c0198751000202fc4db809b0c420ba475883750dc614f436a86270446274446d8d3b06ca10a44c686f9089a112c1e585e90d221a4c7ff84650b5a077407d870f013e2bdc44e88950636098412687e110920e0c28d8bb50c9e25ea05fc00b1d322224333800b000a212c5da8bf68137002c63f80050066026c3a840ad842e0f9204dc25d0b9d00ce000814b006614f411186c517ee27f434886210daa189c00a843707923c84758833d17961c6a019c405002a19ac27384070551002e002800b0a6a14f40198015015a026c5fb40ad801614d44fb800b042600cc1f08ad90a6a3b443b38834806700cc3a8800b0a6a02b44fb82130e2614f429a8bf70b461a441a68e0d10e21f346168cd0815b00cc002800b0a6a14f45fb89fd0ad61a442908c41111622344de88c7102e21047208e0d092e3b0a019c751001614d44fb8005042614d427c8bf70d2224dc69d86430876260c1b986d117de09040d080ad07f23ac41398033113a05ac3e6838f01ba03ec1f2821507ce37e43c640ad8a7a14d404dc9fd0cde2cb2019c3730dc609cc2078aef113900be3e1888301bd002e5fb800b005e00cc158407380ca03547a6403384b20014111862115861b1c3628937130601cc01985790ea2025626983e480e71b5c02085ad1afa33b2020c62104461b1436386930bca02540608e2880671b5c61182631afe0fdc1f28c291d6100be5fb800500161b1427c8fdd0ad61b5c0008691165a139c317866f0cda197455f89bd118e16c40208ab51882220c4458a8b102e12dc358832117ca02b41ae400b98fe002c12c8acb0d8e1b145fb898313ee1c4c56187130b46189c348893705220d34706886514922a2c82d831d0e063ac425b8f6d079e0b6c1fb867f0cf2048a005c001029631fc30e86c70d8a002c56189f680172fdc1118acb0c3a10d42d1802f0066050406a800b0702025c05f8c450c4900ce04d81d90c7a1892017c223005e059c04b80bf0c4a11341e78c44800b00040028e2f00661d440a58ab707c231fa019c00518fe01cc2f98e2f00660abc5fb84350a762b2c12c40739c5e14ec019825900e61c4c56586c70d8a189c5fb8983019a0b1c2d140cd930e0b1c1de83d10dfa3e342c38818806700cc717403f86ca0ef4226403384b2001401f80cd18fe1c4c3628f8d0dfa161c49b83f91d6200cc1e88fc2819b001401f8073077a0f3c3628eb1126e00ce29d8bf70e261b143638ac30066037438889f680e7001463f403f8a7600043a8801502962adc08c81a9007e0f847588941055234ec59a898d1416103c33580cc800b40c400282588097071c3a1400580e61b5c3108223000a1b1c362804b17ee386c5618f2b020e3d3434985ad19da225452686ef0ab614546ea85e6800b044c039803f070a188436a8935158610a44f680050bd23ac438f83e8822701cc1578e2f009718845fb86c50d8e1b54111843516ca044c083804b02ce050404a81db0d25012e02580950182179c2f285810b79044e111870d0a2e012c2c08095018216f42f2403f8c421b543a8808b02320e5c01f851880e7044c7178bf700e61b1c36a86c50c4e1a4436b898304b226f449b88c709ce05946768da502d219bc136407380022fdc03986d50b7e190c4d84113822638ba0d4c3c9156d044e08985bf17ed044e362811282d3227444a87d9098e1cdc1f281291cf1044e3748ca500e61b5c49b89f717ee059467688951132293440b8e410cde38e41f28f2f022608540b48c410ab6045c3a4804a82cb2fdc31886910dae05940d486eb1116205c7cf41a98ae616ac2e285c307ca117459c8113042a21a40b48801068d059646389bd0cda19745f281651c720f940898e631881059631886910d3e222a039cd3b17ee1a442df807302ca19bc620888315161b1413989f71d62110425441658dae136a039cd3b0ab615cc2d58a7507ca044c10a8e791d4212b40b28141121e018c0ec81a900e6131404445bf8bd2199c36b8e4110ce))))) (q (q (q (ReplayFast.packedGroup 6 0xac433589f1176a212c4348e410c36211c5248c6d109e208c3ed85e90d22119421a88d7139a24fc670829501fa0e1417c83e1085e00b437880ef0a4e0fdc0b98f430a163ac435f86b70aee077437a83b481fb0ac44f8866b176a211c5248c6d19c20a5449f8001019e212c4348e410c3621443e68a8b0fb617a434888d7139a151c12e8373059a0fe475886e30e22103c19d83b5026203ec07e870f09e60704392425f8dae0ac45e88883151617a4794879b096e04c4125825f06a6104a198c61b07c2088c198818c8b570f84054457b927e0d6c571859c88c30ac43358e9485f30d6c6818ae314220be456e442f885e28420b1c57b08c240443794115a02e14cc0b181150b3f04dc42d41238246146a088c111008223ca0bac67b0d5e1e140ba80d28b3b0be41ca4445889a111410c847c875b1a5c3b0428985120eb22cdc6770d1100461588547002233822cbc39b152a0b4a2cac1990785162e08e885a86c321944338a3f04860dba0c0c3e306d2126c1b08179030214d40d345898eb2340a2c3c2b119fa13f614885e906e618dc12b8bed18721f0c3e48a49146613f43518fa087df095c43c840b0c760a2c1f785fb146e11ac2f580088b0b0f8c1b284288aff06a439645539f5223f2243c209090d14f63748f950df9046e084811b09250b362a38ce10c8e2c9a101c20320c60b3223bc37d0df90ea609483a883b307640e78160820b2cf408243a985120ea2087c10f08ed0c8e53487f70d6a0c8a29dc4650a46209442882d90d6a067c03680fd04e114d6040885a8a2f0c64188807f0102109c6e544bd8d0a12f227dc3cd0df613ec37e40d7874606c406b81ac8a13100c67581b08a0724fc31c854689d33d747c6868680e7089429c807289b703bc2bc852708ca34ca26cc3dd0151134e10e83e308910d9e12b86370cce0d9a13bc667040e289449a8277111d131600a82b911f912fe2c18932897b19f44994023909228bc35d84f52066008a25ac63505610fc62bc83f0891f0f8c24744af8432082423e849b088910060bc8400878b14fc29c85a90789118e10e82de87ab1a141ea430582fe100c0d6847d01e70c141e140d58a4a03d44328867151628bc55e83490fae142c079824901a905062c18223028110861d1842082e7118c0b98f5c8957129c3208482895308540d88161034e06a45cb42b1856228220abc6830d5e04b40ab4499868e02140d8449789d205e404f448f894e082410c849b0b75121e10c809e8907111422383610dd910ee1128df6886f243c0d3403b802a0f84389849d000a1bc401d4037862a0c4401b8086886b18d450443e5800a28420d9c53f0a5608740d981b0878b0f141f244318a560db21e2c4d10361037e20780de85df289c4258c56850f28c4670403b87262b74143803b02490616252817f030a13a41e2821905de33cc0d5442f8a8e0f842174429842a1132210c35f0e01052e16d814a8757160c1d58614880701fc0d64401835a0c0c1e143f38b5201621f7c25716963aca1f3c16d0a2d0f962d4853f0a39012e3488883111629245458817143233b402584b6847708ec171818702fe0f1210dc061043508ce1f9823300820baa1b6c36d1b5d0cae07681f10255070e07a8a2f03862af2156c4e70a4615ac1488b2d0d221b5c2ff866d0cba2afc15b8be5055a0caa1efc17d0f0d0f5e441888f0f9a009a1eac0850631089e207871a8317062c113412583160492043c18b010d069e0d383e4835b06b41f241af835e0f920d5c1ab07c90f361f783e48747165c1f243978b2a0f921c1c58507c9082610483e480ff01fc1f241a383460f92040c08107c901f603e83e4821f043c1f2411d823a0f9208dc11b07c9065e0cb83e4843308641f24215842a0f921bec59d07c90d8e1e683e486bf0f9c1f2435b87be0f92085c10b07c9042608483e4822304441f24085810a0f921a3c59b07c90ca62cf83e482ff05fc1f2419b83360f920bcc17907c906660cc83e482fb05f41f24173879e05ca190c25d0c110c6e20a8daa860f0d9420143018a4a120a05ac36501690a861ba82a083bb1b940ee42ff8c6e172a16cc4f305b10bf6292835a837b105c0de42f193861b6200dc015003502661e4809885bf11041d140f38a4e03ca16ec01506f909ce2c1827285ab0f245e242d3802a10c215ec0011e150ae600a81b6817702ec20042b58cf2195a13ac5990f2909ce30d8b6c84b312fc29780930969009e54587db06ea009c52b4243808a011c60188b284770f5c1f2422d897a13ba10bc4ab095e1802109c043008e0af20bdc0ed01ea05ec1f2420f8292151a099c56b0ab615e409983e4836f083c00081b71369083e80b80010c0e26d20d8c1b107c907763318f3483b720c4456907a839b2dc41e482fe837f0c1c52b41b787ba1e3a03cc30105fa01e435c41a98b160f920cec23b0a3105b62c483e4809f0dcc0278a56827b16d409e855882d3295c08087c282cf16345b7410d821a08b20b2c0dd01da14fc247413387ae085c099400987660ed416e8171001105062da86ca82470b5416b86ae823f083c29984b48227163c2db40df87660ed4169816c81ab117c35740cd86c6110a060c35f04ea0c3a05bc2750f11010608f83e480670004495400b81f64182002c00517ed002624c87b4800f095c5a58cb2800b00cc00080070a7a) (ReplayFast.packedGroup 6 0x205c1ed8e40812f0ca42bf40918002033c00387130eb600fc0e78691056202440c580970d8e10ac21984e70c1d02665f388948123001c389803f0eb60fdc1de82b10c5217a41b2844504323ac436d8c7b112a21243b481a30df901b600080cf000e0d9400182b1139a235c4f88ce1142223f4292809908ca18d467d82f90a8e03d41b989fb014e156c2ae8569015202cc7588091048201b2048c3bd07aa0a0c0388091088902ce2738d11063a0dc472485c700ba05641d88494815303d444e88950f9a28bc42485f71d8d029e15880f509ce18d42328525000e2ea46c2881b104a208440f805d147e2a2c0e48803102e20f4212848d17ba0e9a04cc9f1000623f42928b2919c2235c4e68001019e0ac4314869108ca139c67d860f05f2151c07a8373041e0de43e6853a812305fc2ac87810b720c1410c843f00a7027c17083c280070014001803b856210144f840039a060264061809917ee0ac423280990076001c15c8547139a3384508843509ce000c2b68baf1042207c4018817107a12340fa8ebf0ba6173423c81bb0645000e00080cf000e0ef41b282150886014c00189fa80a708541ab847d083a043c03f8307045a06c2001c00706ca0ef410a844307ee139c21a88d7139a0ac423282b90a8e3ac40538053092a1ff43ff87db151628bc4248d1106e228ec2e88d0f012202a4001824d04e102a604886e3000e0ac41dc815f1756098435740a7842a0ef4053810f02c212a409b8534814f0a8c36f409981160ac400080cf0132139c348860f0cb231fc00383bd0e261bea04cc2b108ca18ac2f48001019e001c1b2803b0572151c6708a110822139c04c80fb0ada2ebc6c2882100a628cc5384099877a34ec1b28215088604140298065092a11f43fe8eb115163c22028c005127d00ee2918fdd0d8a27c2016c515097636ba008c3cf1f0a3d3c15340078002033c003802d0c4200441a682b104a60abc335800508aa032429b854f011500b6016908d000d00b600880070562139c17f88651492322c5fb4011800e000406782b10022340c01686d7007618845fb85e90c5211845248a8b010631b425b8ced07ee04d40e380991d623ca43cd822704960d4c14c403b856200b40088007000200ec119888b102e19ac26b403b805a0ac4202808a805b00040678007014e1884362802d0a6e15244fe402d8562001c0088d030002033c053862117ee18a42f4800501921b14335808b08ca2ed42938847109e27f446389bd0fb6208c02883e1052600ec077802d06aa05cc7a1850b13063ac427a85770245029e00080cf0022001c68180a70d8a27f41f084df152a043428340a78116001c2738bf7056219ac2034011856200442a3863503c900462a380070002033c15880a7000a004431080c90152127402883cf01da3ac43888bf6814f151c05380110152000406780070c42014436280051dba2fdc00382b10002033c3888eb11eda0f3c2748655077e260a053c0a70a8d02a663f8006814f0ac40038373031101460038001019e1884012c3a306be1bf2008c0070a8e1d5c1584007856210d40288011069a235c4e680251d62029c2a380070002033c1e48ab7043623f2053c0510562081c008c0510dae0ac4003843511ae273400080cf0cd6338400880a90af60f245ad8eb111062224207837b0fb62a2c425834b076603642e882c1054a05bc0b881fd0d4a38fc1798f9080230044028c0070002033c50880b90c36163c02883e10e0210c44fd40518002033c0038a110172029c2c7861b00a20abc2a385030192088c29c849d0bc21b041e785ad1d6202cc4c581390d9a16f2059c2b10166297205cc001019e284405c854707c20ac421a805104a619ac1a68007156e154a05cc2b10cd6139c21a8051069a1acc434825305dd01460038a11086a000406782b10cd633842d5854700a209741b9858f07121f24519860108ba0ddc4fd40b38f862a2c1b840a78c3613e41af853c80a3139c158854709fe127a005c0510361001e15889f1000e1b5c0058253069d002e15889f1000e1b5c0058547080a10d446b89cd0002033c335893f19c2029c2bc855716b60d3c12f88fd13f6220c4448241044604543ed881f10960a8c0da823f01ba0b3c1cd851b08b5029e00382b113e21b5c0058547000215ec067400b84ba0d3a003c9f1142203f405980070a8e029c1a682b115ce094c1578001019e19ac1ce800b0a9e23f2005c61b066205cc0c64007856227c40598cb310a21f345088e5b0192002c1588ae70002033c111861b06be001c4c587bb088e113424280c50172035a003c2b106e6001a059ca11056227c4232843511ae273400080cf0cd624fc67081270c3605ac1c282f907c210bc21d86f10a4e11f41fb8d831d621f7c371837b00de0ecc16b818f01be07b41a9805d09d602ca0c7c57709c212e20b5c001019e186c670893f13e20ac42a3825d031e0dcc42388510fb61f34166822307f23ac4371840f071e0ed406e80fb02d60d7c1d181aa824f27c400080cf0562049c1c282f919f610ba093c9f10a46139c07e82b108ca10d44e6866b0a8e09740c78309109e212c34a868d100a208c4208869091a0b64093847914d21fd42d88d2b0ced03f607e82b113e219ac5da88510f5a0d342f4884714920acc21a884b10d21a443568489137503f600080cf1422)) (q (ReplayFast.packedGroup 6 0xac40358a1104522d8a035c0070002033c05883e300d502c6003802305723ac401b85470002033c11182b1027e1f0c3e48a3f0fb628cc061898b01620d9c50840c3806e001c01182b90a8e0dd44e682b1081e030c1f7403791ae273400380230572151c00080cf0446338449f840f007e28447df83d71449008e0008023019e1884003803708c6001c00e8001019e00dc1f1821d00461884071848f002a1d4406b82b11d62053c7e38007002a1d44158827711c102a636b82b10cce1bac44788890f9a0a7a040c3e30802126a011cce1000e007400080cf006e008c040854706e623f407a83af01ae1ba47df88d7139a1b5c158843508ca149c05483510e32158c2ba82cd169a034c40d88471d8d034e158824d01a617ac6b98131109621a403a40d38d5e05d40de80d2810308741f182dd00d20e5c1c1807107be0b4c1cd402381ae1ba47df88fd1d62008c2a380f5037d008e75880d711ae273447e808106f61b5c2ff8d7f0562149c1a8856300461f443ff840d08d1008e29384650c6e008a040c001019e00dc2bd4069836206ac040817d02fe061c42d4023945e21240118068818301fc20185090776030206bc0c9000e000406780c5006e08741f182b101ae18840718e5b09f62502071c3650899035e0038001019e00dc1f18a1100d7186c1d186fc806f00040678007056200dc220806b01c603bc00a83e90ea2035c1b3892681c701ac00382b101c603bc00a83670ea103be03588fd04f203bc2bc86d705621bac444881f109606d2071c06b0dae00dc00380e3002a098c3a840e3800e24fc07186530a8d038e04e88fc81af1884255406b856203240038001019e031401b8e5b0002033c003806b01ae0fa44a084bd0b06052a06bc0070002033c50881ef0c360eaa035c001019e001c03583e91eda2502035c001019e284430d8f5c806f0ac4758803701ae01ac1b3854680d73ac406b86e30562001c26284db00d6035e75880370192001c00080cf018a396c15840c58a8e00541ee8a110c360f441d086fc806f0ac401b8579018a151c07d86670dc1031637182b1000e131426d806b8cce0ac201bc6e3056200040678007019203bc062837519f21f0c3e587c9147e1f6c6898823146600dc236806b0ab6038c0ed851b16fe0c9411a80c301ae0a6c130847101f1030e15886690cb6030a071c61b077a129c01f892681870dd43718007081e076c28d8325018501ae003800101c6033a01bc0070002033c0628cf90f9228cc3e5874101de0ac40f082110dda089424d846d077a03f42ad85830b2606540358103006e0c3c32c81ef04823bdc5fb41038002033c30d8007077a0cd424140fd8002033c003846d01c70ef430d86fc81af2ed415840c58a8e00542c48a108163186c2504075856209340cf87230d5e1ad434685d119ca1aa40588688805b0ac435787230ba233941ac8688803b184401680050a72007400380750121030e11a8008817f19cc0b14075800e01d42a380b9840e0ac203ac3dd02322b640ce839a805b001c016854707ba0054303878f02a100b6158801d040e001c048802d04d90146362814c805b001c04886c70a6e188401680c901da007431d82b1000e02e45f683730f861f243e68a3f0fb628cc12180511d62038c03a40b9931a0ef42c780b880eb0ac412b8ce90dc6001c20784f71062146c205812d051625ec004866908de12c410b80750eb902e64c5898d0c4202ce37b8e050c09014606480ed003a001c220873f1422161c5fb4033800e14541b684d1062d007600e8033003a014400e88e1000e02cc4a0893f1a7602b431085370ea2249c04e802d8a7e087401685e681670ef430d858f1c0a12f43804073888208ec0538072813b0ac411481e6812302cc5084073836214740d5808102fa116200ec091000a18540488005086a14e400382b1044600740e8803f1f7e273446b8ce11422151c1b986d71d32220c44487db1516212c0398eb1081e146c687834b0ba205bc0b88321013a058c2fd80f70b6501ce0038223007e001450886d71a7611043a683f7083a11f425b807306ae096201fc61b007d024600080070122033c23680b3877a1cfa048c007019e0244056c01509b1029e085858a8123151c69d800706ca0ac474c8883111e1f3404883e90882338447e8a3103ce03740d989fa8123151c51f824315161f6c003814f1d62038c1c5804f004e338447383f70c4203b4269403b8216047442c401d800e0f8c05683c4800701b40018007007600542a38091003a26040538332803b00ec0038015000601b42a3809111e626e446182b10cce1b5c31a84e7014e1a842af856f016603c407085b31e7a1a34328819f0bf6007442340b391860ac44dc86a10ade157c294863501661a5434686650cee1fd423c80b90d1219840f4812f156102e6294805d03f62d0426640b38a52139c158863506e6199c36b8da50d52171c432887115161f343a2870907fa2c9c0a98159082a09341f640a789ce3cfc15840918562199c36b8ef508f6149407a8883111e222444583271af62a4c54587451096205c2fa845108d613cc27a8b170206164472483b7017e1c2201dc03b00db000c00080cf000e0ac4036893f128224d4470871319f613ea036c06d17ee01b40018c7f0002033c00382b10e2600fc0f0809111e60bc42ad8bd5107e) (ReplayFast.packedGroup 6 0x10e00380150ea225e41b982b108ae11444e88fd7108e056a001c0070006010c5948713091d010e001800707c601b41be804300a3262c38980b28087000c028800700da010c041cd7f0a1d0146001806d000e0f8c02880830c0a262c3898e0481070234001806d000e010c25a80510cb202b42a3850f081e0dd400e82b118f6029444e84ed0f9a1f641fe802080a3000c003806d06fa0f8c37f404386fa0f8c2168eb10dfa052c3c0823b03de029c182817f087e03cc0d740039a76000a013c24d033e1ca4353400b87c611f420f80c0800711b41588007011a000c02180ad0a8e009c4c589270cce2fdc0058975144a395c01dc7310f36223c130831f0f9a0cfa005c00706ca0f8c1d78445014600ec0058209043210fc04f82e1078606640be80b710b1002e15886670dae001c1f1800b0886156c1fb8e7b0dd5009e003808d0006010c0568547085a009c15885e90c5201441218db10105014615886290cce17a436b800700963a62027c069093205b40384027811a001c0018043015a151c1588667004e01446cf8a251106223c51f87db15161f34121804e80a3001c1f180970412086423e809f05c20f0c0cb8199033605f4750893706ae014204bc007014204740858097015224dc1ab88348153001c1f1852d053a13441b68459035a0b8c0bc849b0629025e1588667011a007436b809681430ac4333808d003a1b5c00383e30016025e2ad86eb110628fc12186a0804f0ac43338007015a151c00e88d7127e025c758840f019628942af8883068a009a04bc00706ca00742e083e30889014605b84ca8087023400382b10086263450880150ea20dcc15485e900a237b2021c08d0006001c1f180430a8e010602085968087023400180430151017e1f182090432126c23e809f05c2165418a4043811a1b5c00382b10542010c051803b00be260a021c01d0562199c31b836107a6095c36b83730bfe025c2af856f01422fb406e805f0162011402180470dcd02c61588ec90872007436b83730bfe0dbc3e887a70d160a3c1cf824681431b5c3e180a1147e090a04bc2b10c6e199c12b809706861e9c10940a98562095c00e800707c6262c46b84231d62170425782de805b082424d40038046007400382b1118626044f989f100061b5c00a87510cce095c31b837306c217fc1e980970abe15bc050836f08722fb476487d10f4e2254016868b051e0a2c0a386ce8143007415887c30f922a2c519869d19d219da04bc6d706e617fc158863704ae199c05486eb0686038407888890fa21e9c425868b051e34fc21e408d812e028404680b08143025c05080b18d9a23d2050c0a1012f025c287842d016202e447f88e70dae0ac444f85e9000e13142a388fd0e72199c314804b0dd628942ad81a51d4223d205cc50f000a001c00e84c5013600fc05c893f0b82161205cc5470e720ac2058c023130227cc00e8007056213142a3873900050286003801d091e00142e04097800e0f8c036808d11fa169423b408d80da0df400283f313f501b63748023000e27c415e82f107a2025a035c8d7000a227a02fc52d1d4214642ad845d0da500fe4c5800511cd008e0468007004600543a8806b01f6007427c803f00da0ac412b805f1d6230743e58823175d017e27c8001019e008c02f8713000e00543a8806b01f600742b682b1007e01b412b843315e101ae01186c700d5026e1f288fe80d7007427c803f00da0ac40038023002a1d4472d806a811b0ac400e84f9007e01b40038023002a396c3a8406b80d6422c011406b800e008c27c8001019e017c035801d007e258c036406b8e260f441f18eb10dfa0ba4248405f804600fc00288fe8047017c00e8023000e0004067803f14220ef403585470b421672035c01d09f200fc03682b11cb6017e00384c50a8e017c07d801d0ada13e401f806d169223f45088001019e0ac403583d90e5e3ac2035c03f000e13142a3801d09f201b44e6898b11ae01aa02fc8fd09f200040678215003a00fc0368007098a2d242a38a11077a235c4e682b10136262c1ec8eb106ea18dc02f855d0ad202345108849169a0e3407480da811b00743d388951a1e3444046844307ee12140508618811b001c158833d09360a24729405f803a13e401f806d056223f400080cf1422026c4c58637000e0f6475886e3098a151c46b89cd0a461194273808d0ffe20ec44a849508ea174c687805f0401026e00e84f9007e01b44e688d7000e13142a3806b803a0ac404683a5013500fe15884050039008e15881cb09f2000c00ec007003a0004067802313e2188401f89f305e20f44089403f8046007400389f1002a1d4400080cf11860ac40fc803f126a0fa44ca863506ea2894441888b0fb62a2c40b82a5058213c43a1403f803a008c4f88007002a02e43a84037844624fc1f1874d165208ec20e847d021e047c03f843709c5008e01b8005004500de00380230572151c00080cf04460ac401b803f00d602c450886d70266119436940b18882186c1d18421060a07ba035c00700460ae401f854705620d9c0038001019e00dc508861b00d60f441d0406b8002033c30d800708821bf201fc00700460ae42a38001019e00dc245898b06e61104111893f05be00fc3a68a1108fa1b5c50f807f0476087c08785db00d100de003802305723ac401b8b490a8e))) (q (q (ReplayFast.packedGroup 6 0x27ec06983650206156c6d68bd50506041441c8eb10a1a0402027c50f005a10b41af89cd11fa151c4f8898b0c5e139c04880e106e605ec32c8051167221944388a3f15161f340a883911d62096c0bf8148805b143c029802d0286013c46b89cd1422151c4c58133127d013e0168053042a28442a389f1131624fc2d4808907c6020c4fd8eb10a5e013c1f380a307be061c249408986e6093c093402d80a600b450888fd01ae151a016c50f0b82235c4e68a1111fa151c4c5893f0dae35fc0a98c231d620f2c01682de80a727c428780530d221704508898b0dae38e4273862f110601fc5458365079612da01ec52f007a145406880a10276027a029c50f00a617042c2808906c63ac45088227131502262c282150b5210a422384b306d607640ea80630356069c1a3808880a7151c07f850f0b821a44508898b0dae139c317807f07c6014a03fc66f1b31014e28783730c5e139c36b89cd11ae1a440298eb10196103c0a88d99013a15bc44e87d90fc21a3c43d405382060d94029823b0892029c23e804f00fe02ca029c103090e014c0cc878881ff284447e80d781da03fa04eca3b164239d200fc50f07c21ba421682f91afe3ac404e80d700a2007c7f88f810836045c176811b05d505262a883c081b7036c75841398a1e0a443188a4904ca416c23f873a82670a441bf8e3881ff38e444787cd029100d617a80348087143c1f186d7043a262c0418c231d620fdc0218397070601c4077874f054e0b9c07f810f0265010e1f18043027203ba0a9c23d0a1d0546784850e8103151c4c5850f05220dcc31883e3043a1b5c6118d7f07ee3ac4221833d0936020461c8179072e0e0c12083c300e20c0c059411d9122295a01ac17f06c6047401a81aa80a70d8c02940d786b6129406b410982120e520a7c6fb0dfa160c028414d8c3609cc0288a2881af05fc3b28b70808711040348081021e0b8c06b83108037006c1974027804e010a012c61b0049052e30d80f281030da423e8080819b1074066414786c60e0c09c401980321304057413f8a0219bc54c409d85ba027206ec0dd0139007600e82c882770e1c106813b0b72060c0ef413982fe0c14029c219041211f4029411386c606140bf8746819f0df41f9409186fa0f3406740758dd203f4069809100ea03861be835f0dfd00a607e80e1022600a209bc54711fa13e449f85030c76093c1a68f9506be30142a941358a5604f2089c0fd07d6044c37f84590a261b72099c181062104c63ec83a8824f1f1c7ef89fa823f093c6fa411d86c605fc0d6405f80be0b7a000c167000104660e68000822f0ad4000400d801a000208ac2d50001044e17d8000821b0e04000402980520002082c1f30001040e0d0800081ff128c00040fd8d02000207cc281000103ce2d1800081df03fc00040eb85760002074c2c5000103863c9800081b71d2c00040d784de0002069c3c70001033e2aa800081871d4c00040c19586000205ac0b5000102fe7f7800081731cac00040b79c7a0002059c5f9000102be0578000816303ac00040a9822e000203dc07b0001028e5b2800081433ef4000409d8efe000204dc76b0001025e3b1800080db3d04000406b9da20002028ced70001012e2888000808738c4000403f9bd2000201dccdb000100ce33c80008063180c000402784d60002011c27d000100761428000803719fc00040198c160002009c60d0001001e3218000800709ec000c0070046184400089b9139a000c38983bd006238141e88019001e01b2001c001139a34ec02140019a760004011808a80030ac400d85470a1e000401f8013131a081c0014013931618440038713077a0b4402840038562000c00e8e390076004a000c50f0036151c3088007004e00140008033000600741588257046e23fc07684fc80031844003800100671c4c1de8e0507a200c400bc019001e005c02640318c22001c34285990ded00061588629003a17a40008003000e00c404d806b0dae38e4333804a8063000c04e8c7e804f0ac4287801b0a8e009c3488616804f143c3088007127e0d9404b83bd004e23f420889fb0a5e080c049810704ce00c417284271b5a00ca013c2b10a1e025c3148691003a235c00d85470006050c0f880ed01423ac413480270ee61f0c41c886508e63b8c5938ec5142e3904096824d0cb61aba050c0030a8e03b418e8891041d025e49f88d70036151c1b982b10a1e17a40018023003a284436b8e391106223c44487db15161f3442581e711fa18ac7a580971d62103c152851b063a0dc41da869702de0c8405f8880812f0074308800706ca11042e0823080eb156c1954027803a184400384e7000603b40f8893f06ca235c0008a3f004e2f541558845107e01743e681c9102e2c9c21282410cb20a0c6d68780804f2a2c51f801d09ce14a400180ed03e20dcc15880070ab615c42b087810cb2009c3ba87790efa288440b883d07fa2c9c3548e2700ea1c14096887a804f28fc00e84e70a52000c07681f106e60ac40008023000e054c0ac81e31dc604b402e85b3084a21c43e68027164d006e3088007002a13644c580971afe006c7584097800e005424f405b8d06055c145805a8007184401180070562000c4dc89cd012e274433382b1000a23b422b845108a6007425a85291941025e1f1808d86fa271a036c017089d) (ReplayFast.packedGroup 6 0x1d4447a89bd118e14a401e8a21149a01544fe835f0119004600086c50ea2004427388f50a5200644fe80378e2603ca008c0010d8a0f8c04889fd002223d2004c50f05221a441b98a49001217bc53f40318a1e1b5c2a0866d0e650026287905b00122f9412a8c388023143c29488c7137a18bc27380010ea21b5c348898306e6366432c865d0cda03a449b80610522308c2ff8239082e002c5188c070f8607ec15b905a801704b4078814500121dcc3d28839065a016a004c50f0d222924545828d06921aba000cb290a1e00440008547131618bc00482c7002210b400082231316151c00580090062284430d801b127e0fe4361803509aa27ec30d83f90036088c0a080710ace1c2c2158339066a045a01ac36b188a1c72018c50f0a8e18bc348814311ae1b5c793866f00fe220c6d084eb09c22a2c1a084b7082e0814018826313e100c628788d70dae3c9c4418a8b096e1a2420b86910e0e223c3c8888906e6273429c803b0ab616342c080710c9634342a5854d102606442f880f71d69002628786910016262c0a189cd11ae052c50886d700120a442638c23112a105c383837f009d00260a58a110dae0dcc49f800913e215e462089fb110614cc545803102a23ac2004c50f127e040c1b2814b14221b5c34889cd0a7200c4758840f063a227444a87d90fc2293428d8e4b16b6396467882cf0cb202a40588313045e025c0048087052e0fec11040318a1e040c1b2822308821d341fb847d096e0194110889d02620b0a005c50f1316088c0128a110dae1a44317800b1e4e089c33788831d6236845458363067a33d2005c50f004a284436b898b04460f8c021893f06ca040c3a6803707ee3ac425b889d112a1f84526851b00622d6a000cb290a1e23f42a380111ad610b44c580011422052c012861b02f6053c1e78eb10a1e103c371862f0d220dcc4e688d7050e22d43e187cb144e27ec094812f025a1f6c54588050aca0ed406c870f02e216b424086750a3e20bc270852104161c9a000c98b11fa151c4e688d70022000449f89fb0016014c0a98080801723f40b286468003151c4c588fd139a004401a800b131623f42a389cd0022014c000864700b2018c758805f028e03ba000c50f0c5e27ec29f852b00760d941f180008017262c47e8547139a0044005803580a60872005c9fb0a1e00444c588fd0a8e273402980510c8e0164758836300c60d9408180350016145c1c180ee80c73c9c44787cd041d00d62878363002235ac01a8397070617542ec80710e9e147c17381d280b304740a8403587c6040c1b2823b00d200d4077876d0632216c042874e80a3273402981650a5601440b48eb080a7143c36b81e70f86289c51f8a8b111233b40e2804e80a3143c317853f007601ca027ce731c9633c433a403b8a1e1a4436b866f00fe2d6c26e88830bbe2a2c677403983da2032000c52b0a7e000405e809b066e1b3409e40318cb2130a00cc12110761932008c0110076151c0188b290a1e27342918019007a28bc3ee8a210f16139c317869111ae262c1b9804f007203ec2b6838f01ce142c2828bf319ce096c124845f0d762afc09187270d5e16c43c1865f075a05dc17b8192807b143c31787ff1076219c44a803c809f143c1a682910d6231bc18640398a1e050c273862f0d22235c21680390ab6013c44d88991082205c2e98ec30d6218b42d883530401013e2878039065213bc7f8893f042a0d7c4fd81511d62033420d811705da043c24b836b018e01f42cf84e28073143c49f821506be27ec34886ff0cb20144720886515160544758817f0276156425985ad1f5e110a00cc9fb0d9a143c27c803901a603f402782af08120062027c50f01a60ef407e893f06ca040c05c83110992109c05a82c300c6021a018cb290a1e00442a388fd007613e43238031011e18bc3488523139a235c4c5804f0ab63fc432580d50132014a027c50f131600ec008854711fa13e43238031011e0d7c2a189fb0dfe19640288e4110ca04040898eb08063143c273862f0d22235c27c842d01a6156c01c81f115a60c0417e8755055620e402e8a3f1516338409780308073143c06980fd1fe20ca4057840906ca040c0828039017100f628786910692139c72081ff0d6218b4338865f06a61a6c34182b70372389a01dc50f002228442a386d70d2218bc27385c100fe00ec594850f139a235c4c58373007a0ab449f403d8a1e1b5c1b28585079639ec71c403b8022148c508856b0a8e303c47e403186360d72016c6591b31004659489f10a1e00b40278547002218bc4c5893f1afe0b1c75883bd01a636b41738f810836045a008c50f0d22235c4e689f1131618bc273806d06e627ec06780111d62103c3718151014a227444c86710cbe1f8440b80df06a61ac2008c059020e024c05f8031002236b2018c3cf0a5e1bfc01d803d0a2a0dac0328031163d01661e7852f00b219142568dad1f02027a036c50f01fa02441de827506ca040c05c806d0622021c21380b480a7143c348834909ce3904358862d0ce2197c1a9859b0d35013e016804f0a8e23f44f8893f00a609fc03a405393e21ba409b8090809f00b4027854711ae273447e89f1131607c402980898a1e18bc273869106e607c40768529146207ac60387c30f961f24097805d1516210440b8349142e2ce4316871680a7)) (q (ReplayFast.packedGroup 5 0x1cec024813f02a6156c47e88f511e60444750400b8a1e00041ad801501f210240098659165a0104045400985720002003c50f000e15cc0048cd50cde1cca004c0c30001001e000835b021201ec1c94001800e0014000400781920004363850f003200043a8800b0012004400b80250c7210b40bd8007126a249c453892d0a4e41ec1b987c30f961f2451f87db0ef600e40118d9f081e0084037825b00ae1cd2011c62100360f3c16d80b7097d001e00086c51306143c3488019000200240058011002e1b1431080c10a421d44012842d02f6003412083910f861f2c3bd80390c5e29240fb8a3f04861f243de801b000e02bc01986590046009c0f188351f8604342a28d9f006a18fc03c80670b9100660008751001600240088017004a18e4310801b0a6e163c07280c100660cdc09a8936802f00043a88017023e093c3d38a210d8e26344fe8b2701ea05944f94017800218844a08c8901810046287800b0c5e1a4400080090c421d4421686e90dae19bc793807f1c6a220c44784eb067a0d045248a8b0f9a33b425b83f7038e00440f383f5075e106402480470c450046310821d0895002e06480010012052c63f80010ea20044005800907e226e40298cd8801703240008009029631fc00080090c42123c00c8983002e000400486210106002a00cc50f002e1b5c000875100121884247821d002214c400c88b312f226040168d9f1b2e00bc2ad8a8b19de1782016c0010c42118a00cc50f0012000429886d70c421d441488083184604e46cf83f70f4a119c015401780021d440048621091e0f8c10e80e30022249c49a80f500b2002a008c0c900020024310853700221b1c0a5875118fe1b144c189bd00a5004610e83e30a7e17842f380bb036206b408581d7047602f2005c4631b3d00260008ef50012004400087510016023c717400b8a1e0004273862f001631fc000871306be1bf405b8f8d0352005a005c50f0d221b5c03f400980023bd400080110d8e000401b8c7f0a1e14a400087510c5e139c34886d700620064016803b00c2002c004881d0ad62cb455f865d007a011402388b306e6055201ec50f0a521a445f281c310ce3832004c50f0062002c36b85290c5e26e4461898104720dcc2ff812d00121dcc3d287c300ee0ffc21c82448017143c36b85290c5e139c34880f51372230c4c0823906e617fc097800b0bde19741158a7e8077143c36b852909ce1a4449388a7125a24d407a856b165a2afc32e85b10b5e19dc01d82b71a1a1a2414b815c807707ec02e82aa805b0f8c01680e88023000436380010ea21b144c18011007623d44de88c7011100ee00880010d8a) (q (ReplayFast.packedGroup 4 0x1400083e101d6007456c806b00990016287869100060004002898b09ca239c4c680150e2618bc1f0804b16da02dc7c689271e2625fc1a6808b0eaa09ca002c50f000600041c280050522001c06480c5069a00ac3d28a3f210e3ac41e4846d029a009430d801b0e7e09cc0868add016e003c09240078a1e18c414886910002001c00480150e260d345148e0d0cb221944388a3f1492416c3d681f70c3e1c0c35e8cdd082a1b1412888f48013143c00082910d2223f400f8ad313e200a41a6830b1c19001e28786310522284447f801500c20d3415f40058002340c01f846d0007143c0008003000e00140db811913160b2c2be40078a1e000c3188001000e262c0558014800f143c00186310d220004003824101f219bc1a686ab10e21eb41ff80c8800f143c0018001000e35fc06d40078a1e00042be840f0e79000e2878009000e1b5c0008d03000604540068eb11316235c4e6837b02a218bc44e889511321f8452688170a362c0c67889f1015a19bc16b85a701bd002600380010af6340c310804a800f143c0038633001600442b984cf0011004600080950017143c0038633001615cc27383990a1e002c2b9800700020054262898b03e235fc09580dd1d61002e28780070c660abc36b80010d22002c3378501165a219452484e503ee) (ReplayFast.packedGroup 0 0x61100061b1c000400396520006001800507ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h36 h43 h56 h58 h60 h63 h64 h92 h100 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z4148,Z779,Z779⟩,Z1558,(R Z2567 u58 58)⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,Z908,(R Z1791 u43 43),Z2797⟩,⟨⟨Z462,Z3960,Z462,Z462⟩,(R Z1102 u30 30),Z2135,(R Z3210 u122 122)⟩,⟨⟨Z637,Z4041,Z637,Z637⟩,(R u57 Z1253 57),Z2356,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,Z802,Z1584,(R Z2618 u59 59)⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,Z945,(R u101 Z1898 101),(R u56 Z2862 56)⟩,⟨⟨Z486,Z3978,Z486,Z486⟩,(R u7 Z1137 7),Z2223,Z3317⟩,⟨⟨Z691,Z4063,Z691,Z691⟩,(R (R Z1363 u28 28) u59 59),Z2376,Z3503⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z864,Z1652,Z2682⟩,⟨⟨(R u71 Z367 71),Z3920,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z996 u28 28),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z545,Z3997,Z545,Z545⟩,(R u56 Z1186 56),(R Z2274 u100 100),Z3337⟩,⟨⟨(R u7 Z720 7),Z4089,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1496 u89 89) u125 125),Z2435,Z3545⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3809,(R u36 Z161 36),(R u36 Z161 36)⟩,Z884,(R u36 Z1724 36),Z2758⟩,⟨⟨Z443,Z3940,Z443,Z443⟩,Z1051,(R u56 (R u36 Z2023 36) 56),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4019,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1210,Z2333,Z3397⟩,⟨⟨Z758,Z4122,Z758,Z758⟩,Z1539,Z2484,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,(R Z4155 u60 60),Z787,Z787⟩,(R u63 Z1563 63),Z2586⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,Z917,(R u36 Z1825 36),Z2806⟩,⟨⟨Z472,Z3964,Z472,Z472⟩,Z1115,(R Z2142 u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4045,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2362,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,Z807,(R Z1604 u127 127),(R u56 Z2648 56)⟩,⟨⟨(R u7 Z340 7),Z3900,(R u7 Z340 7),(R u7 Z340 7)⟩,Z966,Z1905,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z493,Z3983,Z493,Z493⟩,(R u7 Z1146 7),(R u36 Z2241 36),Z3323⟩,⟨⟨Z700,Z4069,Z700,Z700⟩,(R Z1367 u59 59),Z2380,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z869,Z1656,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z387,(R Z3924 u43 43),Z387,Z387⟩,(R Z1020 u92 92),(R u101 Z1940 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z550,Z4002,Z550,Z550⟩,Z1193,(R u37 Z2285 37),Z3372⟩,⟨⟨Z728,Z4093,Z728,Z728⟩,Z1527,Z2442,Z3568⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3828,(R Z190 u100 100),(R Z190 u100 100)⟩,Z892,(R u36 Z1728 36),(R u56 Z2765 56)⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,Z1060,(R u36 Z2029 36),Z3158⟩,⟨⟨(R Z598 u92 92),(R Z4026 u43 43),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1222,Z2340,Z3413⟩,⟨⟨Z765,(R Z4132 u43 43),Z765,Z765⟩,Z1543,(R u57 Z2490 57),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z794,(R Z4165 u60 60),Z794,Z794⟩,(R u63 Z1568 63),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z314 7),Z3880,(R u7 Z314 7),(R u7 Z314 7)⟩,Z926,(R u36 Z1842 36),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z478,Z3969,Z478,Z478⟩,Z1124,Z2158,Z3302⟩,⟨⟨(R Z675 u30 30),Z4051,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2368,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z814 1),(R (R Z1627 u28 28) u30 30),(R u56 Z2654 56)⟩,⟨⟨(R u7 Z344 7),Z3904,(R u7 Z344 7),(R u7 Z344 7)⟩,Z971,(R u37 Z1910 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z505,Z3988,Z505,Z505⟩,(R u71 Z1163 71),Z2255,Z3327⟩,⟨⟨Z704,Z4073,Z704,Z704⟩,(R Z1468 u30 30),(R u63 Z2392 63),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z876,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),Z3928,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1024,(R u37 (R u7 Z1973 7) 37),(R u123 Z3084 123)⟩,⟨⟨(R Z567 u28 28),(R Z4009 u43 43),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u56 Z1197 56),Z2299,Z3385⟩,⟨⟨(R u71 Z740 71),Z4099,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1531,(R Z2460 u64 64),Z3574⟩⟩,⟨⟨⟨Z263,Z3832,Z263,Z263⟩,Z899,Z1732,(R u56 Z2769 56)⟩,⟨⟨Z454,Z3949,Z454,Z454⟩,Z1076,(R (R Z2060 u100 100) u120 120),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z609,(R Z4031 u60 60),Z609,Z609⟩,(R Z1233 u120 120),Z2344,Z3428⟩,⟨⟨Z771,(R Z4137 u60 60),Z771,Z771⟩,Z1547,(R u57 Z2503 57),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3703,(R u65 Z33 65),(R u65 Z33 65)⟩,Z798,Z1574,Z2607⟩,⟨⟨(R u71 Z327 71),Z3884,(R u71 Z327 71),(R u71 Z327 71)⟩,Z938,(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63)⟩,⟨⟨Z482,Z3973,Z482,Z482⟩,Z1128,(R (R Z2167 u105 105) u122 122),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z680,Z4058,Z680,Z680⟩,(R (R Z1339 u89 89) u122 122),Z2372,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),(R (R Z1631 u28 28) u64 64),(R u36 Z2663 36)⟩,⟨⟨(R u71 Z363 71),Z3909,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z991 u28 28),Z1931,(R u57 Z2925 57)⟩,⟨⟨Z525,Z3992,Z525,Z525⟩,(R u71 Z1175 71),Z2262,Z3332⟩,⟨⟨(R u7 Z713 7),Z4085,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1473,Z2421,Z3528⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3801,(R u36 Z157 36),(R u36 Z157 36)⟩,Z880,(R u101 (R u65 Z1692 65) 101),Z2753⟩,⟨⟨(R u65 Z424 65),(R Z3934 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1041,(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57)⟩,⟨⟨(R Z572 u28 28),(R Z4014 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u56 Z1201 56),(R (R Z2325 u105 105) u125 125),Z3392⟩,⟨⟨(R u71 Z748 71),(R Z4116 u43 43),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1535,Z2473,Z3579⟩⟩,⟨⟨⟨Z267,Z3841,Z267,Z267⟩,Z904,(R Z1760 u100 100),Z2784⟩,⟨⟨Z458,Z3954,Z458,Z458⟩,Z1088,Z2117,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z628,Z4036,Z628,Z628⟩,(R u57 Z1245 57),Z2348,Z3436⟩,⟨⟨Z775,(R Z4142 u43 43),Z775,Z775⟩,Z1554,(R Z2562 u58 58),Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R Z4150 u60 60),Z780,Z780⟩,Z1559,Z2579⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,Z909,(R Z1813 u100 100),Z2798⟩,⟨⟨Z467,Z3961,Z467,Z467⟩,Z1105,(R Z2138 u58 58),(R u63 Z3225 63)⟩,⟨⟨Z641,(R Z4042 u43 43),Z641,Z641⟩,(R u57 Z1254 57),Z2358,Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,Z803,Z1585,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z336 7),Z3897,(R u7 Z336 7),(R u7 Z336 7)⟩,Z947,(R u101 Z1899 101),(R u56 Z2863 56)⟩,⟨⟨Z487,Z3980,Z487,Z487⟩,(R u7 Z1139 7),(R u36 Z2234 36),Z3319⟩,⟨⟨Z693,Z4065,Z693,Z693⟩,(R (R Z1364 u28 28) u59 59),Z2377,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z865,(R Z1653 u92 92),Z2688⟩,⟨⟨(R u71 Z368 71),Z3921,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1017 u92 92),(R u101 Z1937 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,Z1187,(R Z2275 u100 100),Z3338⟩,⟨⟨(R u7 Z722 7),Z4090,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1497 u125 125),Z2436,Z3563⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,Z885,(R u36 Z1725 36),Z2760⟩,⟨⟨Z444,Z3941,Z444,Z444⟩,Z1054,(R u56 Z2025 56),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z595 u92 92),Z4020,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1213,Z2335,Z3401⟩,⟨⟨Z759,(R Z4126 u60 60),Z759,Z759⟩,Z1540,Z2485,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,Z4156,Z788,Z788⟩,Z1564,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,Z919,(R u36 Z1831 36),(R u56 Z2807 56)⟩,⟨⟨Z473,Z3965,Z473,Z473⟩,Z1117,(R Z2143 u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z652,(R Z4047 u60 60),Z652,Z652⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2365,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,(R Z1605 u127 127),(R u36 Z2650 36)⟩,⟨⟨(R u7 Z341 7),Z3901,(R u7 Z341 7),(R u7 Z341 7)⟩,Z968,(R u37 Z1906 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z494,Z3984,Z494,Z494⟩,(R u7 Z1148 7),Z2250,Z3324⟩,⟨⟨Z701,Z4070,Z701,Z701⟩,(R u123 Z1385 123),Z2381,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z871,(R Z1657 u92 92),Z2700⟩,⟨⟨(R u1 Z389 1),Z3925,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1021 u92 92),(R u101 Z1941 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z551,Z4004,Z551,Z551⟩,Z1194,(R u37 Z2287 37),Z3380⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1528,Z2444,Z3569⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,Z894,Z1729,(R u56 Z2766 56)⟩,⟨⟨Z451,Z3945,Z451,Z451⟩,Z1064,(R u56 (R u36 Z2030 36) 56),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,Z1225,Z2341,Z3424⟩,⟨⟨Z768,Z4133,Z768,Z768⟩,Z1544,(R u57 Z2493 57),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R u65 Z26 65),(R u65 Z26 65)⟩,Z795,(R u63 Z1569 63),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3881,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z928,(R u36 Z1843 36),(R u56 Z2813 56)⟩,⟨⟨Z479,Z3970,Z479,Z479⟩,Z1125,Z2161,Z3303⟩,⟨⟨(R Z677 u30 30),Z4052,(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2369,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3755,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z817 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u36 Z2657 36)⟩,⟨⟨Z360,Z3905,Z360,Z360⟩,Z974,(R u37 Z1912 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z515 u43 43),Z3989,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u71 Z1167 71),Z2256,Z3328⟩,⟨⟨Z705,Z4074,Z705,Z705⟩,(R Z1469 u30 30),(R Z2404 u43 43),Z3522⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,Z877,(R u37 (R u1 Z1672 1) 37),Z2722⟩,⟨⟨Z410,Z3929,Z410,Z410⟩,Z1025,(R u37 (R u7 Z1974 7) 37),(R u123 Z3086 123)⟩,⟨⟨(R Z569 u28 28),Z4010,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u56 Z1198 56),(R u101 Z2304 101),Z3386⟩,⟨⟨(R u71 Z742 71),Z4100,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1532,(R Z2461 u64 64),Z3575⟩⟩,⟨⟨⟨Z264,Z3833,Z264,Z264⟩,Z901,Z1755,Z2770⟩,⟨⟨Z455,Z3951,Z455,Z455⟩,Z1077,(R u57 Z2070 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z621 u5 5),Z4032,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1239 57),Z2345,Z3432⟩,⟨⟨Z772,Z4138,Z772,Z772⟩,Z1550,Z2541,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z799,Z1580,Z2610⟩,⟨⟨(R u71 Z330 71),Z3885,(R u71 Z330 71),(R u71 Z330 71)⟩,Z940,(R u101 Z1890 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z483,Z3974,Z483,Z483⟩,Z1129,(R (R Z2168 u105 105) u122 122),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z682,Z4059,Z682,Z682⟩,(R (R Z1340 u92 92) u122 122),Z2373,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u71 Z364 71),Z3910,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z992 u28 28),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z526,Z3993,Z526,Z526⟩,Z1177,Z2265,Z3333⟩,⟨⟨(R u7 Z714 7),Z4086,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1487,(R Z2432 u127 127),Z3530⟩⟩,⟨⟨⟨Z158,Z3803,Z158,Z158⟩,Z881,(R u101 (R u65 Z1698 65) 101),(R u56 Z2754 56)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3935,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1044 u5 5),(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57)⟩,⟨⟨Z579,Z4015,Z579,Z579⟩,(R u56 Z1202 56),Z2329,Z3393⟩,⟨⟨(R u71 Z749 71),(R Z4117 u43 43),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1536,Z2475,Z3589⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3854,(R Z269 u5 5),(R Z269 u5 5)⟩,Z905,(R Z1761 u100 100),Z2786⟩,⟨⟨Z459,Z3955,Z459,Z459⟩,Z1095,Z2122,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z629,Z4037,Z629,Z629⟩,(R u57 Z1248 57),Z2349,Z3437⟩,⟨⟨Z776,(R (R Z4144 u43 43) u60 60),Z776,Z776⟩,Z1555,(R Z2563 u58 58),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,Z4151,Z783,Z783⟩,(R u63 Z1560 63),Z2580⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,Z910,(R Z1814 u100 100),Z2799⟩,⟨⟨Z469,Z3962,Z469,Z469⟩,Z1112,(R Z2140 u58 58),(R u63 Z3231 63)⟩,⟨⟨Z644,Z4043,Z644,Z644⟩,Z1288,Z2359,Z3446⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,Z804,Z1590,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z338 7),Z3898,(R u7 Z338 7),(R u7 Z338 7)⟩,Z948,(R u101 Z1901 101),(R u56 Z2866 56)⟩,⟨⟨Z488,Z3981,Z488,Z488⟩,(R u7 Z1141 7),Z2236,Z3321⟩,⟨⟨Z694,Z4066,Z694,Z694⟩,(R (R Z1365 u28 28) u59 59),Z2378,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3764,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z866,(R Z1654 u92 92),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u71 Z370 71),Z3922,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1018 u92 92),(R u101 Z1938 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z547,Z4000,Z547,Z547⟩,(R u56 Z1189 56),Z2276,Z3339⟩,⟨⟨(R u7 Z723 7),Z4091,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1498 u89 89) u125 125),Z2437,Z3564⟩⟩,⟨⟨⟨Z184,Z3826,Z184,Z184⟩,Z887,(R u36 Z1726 36),Z2762⟩,⟨⟨Z446,Z3942,Z446,Z446⟩,Z1056,(R u56 Z2027 56),(R u57 Z3123 57)⟩,⟨⟨(R Z596 u92 92),Z4023,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1219,Z2336,Z3408⟩,⟨⟨Z761,(R Z4127 u60 60),Z761,Z761⟩,Z1541,Z2486,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,(R Z4159 u60 60),Z790,Z790⟩,Z1565,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z305 7),Z3878,(R u7 Z305 7),(R u7 Z305 7)⟩,Z921,(R u36 Z1839 36),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z476,Z3966,Z476,Z476⟩,Z1121,Z2154,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z653,Z4048,Z653,Z653⟩,(R (R Z1312 u28 28) u58 58),Z2366,Z3454⟩⟩,⟨⟨⟨Z61,Z3752,Z61,Z61⟩,Z810,Z1606,Z2651⟩,⟨⟨(R u7 Z342 7),Z3902,(R u7 Z342 7),(R u7 Z342 7)⟩,Z969,(R u37 Z1907 37),(R u56 Z2882 56)⟩,⟨⟨Z496,Z3985,Z496,Z496⟩,(R u7 Z1149 7),Z2252,Z3325⟩,⟨⟨Z702,(R Z4071 u43 43),Z702,Z702⟩,(R (R Z1388 u89 89) u92 92),Z2382,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z873,(R Z1658 u92 92),(R u37 Z2703 37)⟩,⟨⟨(R u1 Z392 1),Z3926,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z553,Z4006,Z553,Z553⟩,(R u56 Z1195 56),(R u37 Z2291 37),Z3382⟩,⟨⟨(R u71 Z736 71),(R Z4097 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1529,(R Z2456 u64 64),Z3570⟩⟩,⟨⟨⟨Z259,Z3830,Z259,Z259⟩,Z895,Z1730,(R u56 Z2767 56)⟩,⟨⟨Z452,Z3946,Z452,Z452⟩,Z1067,(R u56 Z2031 56),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z602,Z4028,Z602,Z602⟩,(R Z1231 u120 120),Z2342,Z3425⟩,⟨⟨Z769,Z4134,Z769,Z769⟩,Z1545,(R u57 Z2497 57),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3679,(R u65 Z31 65),(R u65 Z31 65)⟩,Z796,(R u63 Z1571 63),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,Z932,(R u36 Z1844 36),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z480,Z3971,Z480,Z480⟩,Z1126,(R (R Z2164 u105 105) u122 122),Z3306⟩,⟨⟨(R Z678 u30 30),Z4056,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2370,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z823 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R u71 Z361 71),Z3906,(R u71 Z361 71),(R u71 Z361 71)⟩,Z976,(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨(R Z519 u43 43),Z3990,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u71 Z1169 71),Z2259,Z3330⟩,⟨⟨(R u7 Z707 7),(R Z4076 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1470 u30 30),Z2409,Z3524⟩⟩,⟨⟨⟨Z155,Z3786,Z155,Z155⟩,Z878,(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z570 u28 28),Z4011,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1199,(R u101 Z2311 101),Z3388⟩,⟨⟨(R u71 Z745 71),Z4114,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1533,Z2464,Z3577⟩⟩,⟨⟨⟨Z265,Z3835,Z265,Z265⟩,Z902,Z1758,Z2771⟩,⟨⟨Z456,(R Z3952 u43 43),Z456,Z456⟩,Z1080,(R u57 Z2074 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z623 u5 5),Z4034,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u57 Z1242 57),Z2346,Z3433⟩,⟨⟨Z773,(R Z4140 u43 43),Z773,Z773⟩,Z1551,Z2557,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,Z800,Z1581,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z331 71),Z3886,(R u71 Z331 71),(R u71 Z331 71)⟩,Z943,(R u101 Z1891 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z484,Z3975,Z484,Z484⟩,(R u7 Z1132 7),(R Z2169 u122 122),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z685,Z4060,Z685,Z685⟩,Z1341,Z2374,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z849 65),Z1641,Z2675⟩,⟨⟨(R u71 Z365 71),Z3913,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z994 u28 28),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z540,Z3994,Z540,Z540⟩,Z1182,Z2268,Z3334⟩,⟨⟨(R u7 Z716 7),(R Z4087 u43 43),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1494 u89 89),(R Z2433 u127 127),Z3531⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3805,(R u36 Z159 36),(R u36 Z159 36)⟩,Z882,Z1712,(R u56 Z2755 56)⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,(R Z1046 u5 5),Z2011,(R u57 Z3112 57)⟩,⟨⟨Z581,Z4017,Z581,Z581⟩,Z1203,Z2330,Z3394⟩,⟨⟨(R u71 Z751 71),Z4118,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1537,Z2482,Z3591⟩⟩,⟨⟨⟨Z284,Z3861,Z284,Z284⟩,Z906,(R Z1762 u100 100),Z2788⟩,⟨⟨Z460,(R Z3957 u60 60),Z460,Z460⟩,(R Z1098 u30 30),Z2124,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z631,Z4039,Z631,Z631⟩,(R u57 Z1250 57),Z2353,Z3439⟩,⟨⟨Z777,(R Z4145 u43 43),Z777,Z777⟩,Z1556,(R Z2565 u58 58),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z785,Z4153,Z785,Z785⟩,(R u63 Z1562 63),Z2583⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,Z913,(R u36 Z1820 36),(R Z2802 u120 120)⟩,⟨⟨Z470,Z3963,Z470,Z470⟩,Z1114,(R Z2141 u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4044,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1309 u28 28) u30 30),Z2361,Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,Z1591,Z2647⟩,⟨⟨(R u7 Z339 7),Z3899,(R u7 Z339 7),(R u7 Z339 7)⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R u56 Z2869 56)⟩,⟨⟨Z490,Z3982,Z490,Z490⟩,(R u7 Z1145 7),(R u36 Z2238 36),Z3322⟩,⟨⟨Z699,Z4068,Z699,Z699⟩,(R (R Z1366 u28 28) u59 59),Z2379,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z868,(R Z1655 u92 92),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z386,(R Z3923 u43 43),Z386,Z386⟩,Z1019,(R u101 Z1939 101),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z548,Z4001,Z548,Z548⟩,(R u56 Z1191 56),(R u37 Z2278 37),Z3341⟩,⟨⟨(R u7 Z725 7),Z4092,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1499 u89 89) u125 125),Z2439,Z3566⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3827,(R Z189 u100 100),(R Z189 u100 100)⟩,Z891,(R u36 Z1727 36),(R u56 Z2764 56)⟩,⟨⟨Z447,Z3943,Z447,Z447⟩,Z1058,(R u56 (R u36 Z2028 36) 56),(R u57 Z3124 57)⟩,⟨⟨(R Z597 u92 92),Z4025,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1220,Z2339,Z3412⟩,⟨⟨Z764,Z4128,Z764,Z764⟩,Z1542,Z2487,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z791,Z4160,Z791,Z791⟩,(R u63 Z1566 63),(R Z2590 u113 113)⟩,⟨⟨(R u7 Z306 7),Z3879,(R u7 Z306 7),(R u7 Z306 7)⟩,Z922,(R u36 Z1840 36),(R u56 Z2810 56)⟩,⟨⟨Z477,Z3967,Z477,Z477⟩,Z1123,Z2156,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R Z673 u30 30),Z4050,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1313 u30 30) u58 58),Z2367,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R u65 Z63 65),(R u65 Z63 65)⟩,Z811,Z1614,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u7 Z343 7),Z3903,(R u7 Z343 7),(R u7 Z343 7)⟩,Z970,(R u37 Z1908 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z499,Z3986,Z499,Z499⟩,(R u71 Z1161 71),Z2253,Z3326⟩,⟨⟨Z703,Z4072,Z703,Z703⟩,Z1447,(R u63 Z2385 63),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z875,Z1659,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z395 1),Z3927,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R u123 Z3083 123)⟩,⟨⟨Z557,Z4008,Z557,Z557⟩,Z1196,(R u37 Z2296 37),Z3384⟩,⟨⟨(R u71 Z739 71),(R Z4098 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1530,(R Z2458 u64 64),Z3572⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,Z897,Z1731,(R u56 Z2768 56)⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,(R Z1072 u69 69),(R (R Z2058 u100 100) u120 120),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4029,Z605,Z605⟩,(R Z1232 u120 120),Z2343,Z3427⟩,⟨⟨Z770,Z4135,Z770,Z770⟩,Z1546,(R u57 Z2499 57),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,Z797,(R u63 Z1572 63),Z2594⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,Z935,(R u37 Z1875 37),(R u63 Z2817 63)⟩,⟨⟨Z481,(R Z3972 u43 43),Z481,Z481⟩,Z1127,(R (R Z2166 u105 105) u122 122),Z3309⟩,⟨⟨Z679,(R Z4057 u43 43),Z679,Z679⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2371,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z827 1),(R (R Z1630 u30 30) u64 64),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z362 71),Z3908,(R u71 Z362 71),(R u71 Z362 71)⟩,Z986,(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨⟨Z523,(R Z3991 u43 43),Z523,Z523⟩,(R u71 Z1172 71),Z2261,Z3331⟩,⟨⟨(R u7 Z710 7),Z4077,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1472 u30 30),Z2415,Z3525⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3789,(R u36 Z156 36),(R u36 Z156 36)⟩,Z879,(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z3933 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z571 u28 28),Z4012,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u56 Z1200 56),(R u101 Z2317 101),Z3390⟩,⟨⟨(R u71 Z746 71),Z4115,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1534,Z2465,Z3578⟩⟩,⟨⟨⟨Z266,Z3837,Z266,Z266⟩,Z903,(R Z1759 u100 100),Z2772⟩,⟨⟨Z457,Z3953,Z457,Z457⟩,Z1082,(R Z2086 u43 43),Z3204⟩,⟨⟨(R Z625 u5 5),Z4035,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1244 57),Z2347,Z3434⟩,⟨⟨Z774,(R Z4141 u43 43),Z774,Z774⟩,Z1553,Z2560,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,Z1582,(R Z2616 u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3895,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z944,(R u101 Z1892 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z485,(R Z3977 u60 60),Z485,Z485⟩,(R u7 Z1135 7),(R Z2218 u105 105),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z690,(R Z4062 u60 60),Z690,Z690⟩,Z1358,Z2375,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z859 u89 89) u113 113),Z1642,Z2677⟩,⟨⟨(R u71 Z366 71),Z3914,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z995 u28 28),(R u101 Z1935 101),(R u57 Z2928 57)⟩,⟨⟨Z541,(R Z3996 u60 60),Z541,Z541⟩,Z1184,(R Z2271 u100 100),Z3335⟩,⟨⟨(R u7 Z719 7),(R Z4088 u43 43),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1495 u89 89) u125 125),(R Z2434 u127 127),Z3534⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3806,(R u36 Z160 36),(R u36 Z160 36)⟩,Z883,(R u36 Z1723 36),(R u56 Z2757 56)⟩,⟨⟨Z441,Z3939,Z441,Z441⟩,(R Z1049 u5 5),(R u36 Z2022 36),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z583,Z4018,Z583,Z583⟩,Z1209,Z2332,Z3395⟩,⟨⟨Z754,Z4120,Z754,Z754⟩,Z1538,Z2483,Z3593⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,Z907,Z1765,Z2796⟩,⟨⟨Z461,Z3958,Z461,Z461⟩,Z1099,Z2126,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z635,Z4040,Z635,Z635⟩,(R u57 Z1251 57),Z2354,Z3441⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,(R u63 Z1557 63),(R Z2566 u58 58),Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
