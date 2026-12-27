import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479550 : Store4 := (node (node (node (node (node (lf 548869) (lf 97318121808009) (lf 712789) (lf 1153061708850118878)) (node (lf 385041) (lf 3557187603) (lf 6510338141) (lf 1409159)) (node (lf 101715631349897) (lf 140750441873568) (lf 7047028777) (lf 117659019165736)) (node (lf 11208532131) (lf 1925315) (lf 974947) (lf 15301640259))) (node (node (lf 4630585349) (lf 1053937981860438178) (lf 6376104027) (lf 3293449)) (node (lf 1187857) (lf 531458844581576742) (lf 7181475939) (lf 15033171975)) (node (lf 121506840682651) (lf 55531042021381) (lf 15906726059) (lf 15436447846)) (node (lf 125905424130211) (lf 1695823) (lf 1859795) (lf 14362992726))) (node (node (lf 1237127) (lf 7449485359) (lf 123709890978005) (lf 3309873)) (node (lf 10403111059) (lf 106115288703129) (lf 130307497435301) (lf 116558433779736)) (node (lf 14966595743) (lf 8412670172895966150788) (lf 69826438324327) (lf 12214362166)) (node (lf 1368103) (lf 15101206673) (lf 17114783959) (lf 139652339056726))) (node (node (lf 110512261177481) (lf 106114751783085) (lf 69825364451415) (lf 3277139)) (node (lf 100615582834835) (lf 173727132581916) (lf 131407143297191) (lf 116558702215196)) (node (lf 123705863954585) (lf 1044949476249747592) (lf 17248936173) (lf 116561118134336)) (node (lf 6715398561535624495238) (lf 120960574963908) (lf 8188166236) (lf 6715398561535624495238)))) (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 712777) (lf 141304358772929)) (node (lf 647199) (lf 3557187621) (lf 123710025212065) (lf 12885426183)) (node (lf 828750302635278472) (lf 565315) (lf 15638257865) (lf 12081004596)) (node (lf 15235080355) (lf 6241755205) (lf 811091) (lf 17047249022))) (node (node (lf 9463472261) (lf 95119232770189) (lf 14832853147) (lf 3260687)) (node (lf 3288604689) (lf 101167352037526) (lf 15504023779) (lf 15436144742)) (node (lf 120957017759898) (lf 112713432342661) (lf 1941613) (lf 12080144436)) (node (lf 99517413531813) (lf 1712335) (lf 16443416757) (lf 15302516836))) (node (node (lf 22541666164741) (lf 11879702699) (lf 123709890928797) (lf 3350935)) (node (lf 29139004497941) (lf 864792845495992472) (lf 9003056068993060733092) (lf 126454038577176)) (node (lf 1318945) (lf 127008023060679) (lf 16040943847) (lf 13893025846)) (node (lf 56628003282983) (lf 102157552558725185994768402) (lf 16577650871) (lf 126459138850916))) (node (node (lf 86321394720901) (lf 12953460911) (lf 123710025195735) (lf 3211631)) (node (lf 118209782161559) (lf 69823350956079) (lf 9076843046387410583718) (lf 126454307012636)) (node (lf 123705863938201) (lf 745551) (lf 16040927441) (lf 126456722931776)) (node (lf 8486322024707295297670) (lf 134155184283844) (lf 572024230805094494) (lf 8486322024707295297670)))) (node (node (node (lf 1335431) (lf 96218878664867) (lf 6510256153) (lf 3187075)) (node (lf 1302673) (lf 12349513892) (lf 1153045214564942032) (lf 13422878792)) (node (lf 14698127515) (lf 1614019) (lf 15638241449) (lf 1597612)) (node (lf 55528894275619) (lf 15906513101) (lf 2056437) (lf 117661166649416))) (node (node (lf 13221601413) (lf 792728653582860428) (lf 9224371956933029675162) (lf 3211543)) (node (lf 10805715081) (lf 135252212498582) (lf 15504007331) (lf 11543969816)) (node (lf 2214846487) (lf 125908377247941) (lf 15906726061) (lf 13893009460)) (node (lf 125906229469349) (lf 1712209) (lf 974935) (lf 117661971955796))) (node (node (lf 79791760533807327459983364) (lf 16040452267) (lf 1008927827197329564) (lf 3211591)) (node (lf 46732801187861) (lf 1392794) (lf 61029808365607) (lf 98966515908636)) (node (lf 35736342700049) (lf 1646665) (lf 16040911023) (lf 125356540198966)) (node (lf 100616656707747) (lf 14698602707) (lf 1007707) (lf 100616656707747))) (node (node (lf 112711552868493) (lf 106114751766673) (lf 123710025162911) (lf 3187075)) (node (lf 6715326495144419672198) (lf 1581121) (lf 7047274597) (lf 100066832859176)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 17248886961) (lf 1597519)) (node (lf 468400752277372936) (lf 122609976533143) (lf 572022031244836926) (lf 468400752277372936)))) (node (node (node (lf 873787397950718084) (lf 15772000427) (lf 794697) (lf 3285391)) (node (lf 1433759) (lf 16376045732) (lf 1153045214564843680) (lf 14227767303)) (node (lf 14698111123) (lf 1613893) (lf 1925227) (lf 14228488276)) (node (lf 55528894275589) (lf 15906611405) (lf 2023651) (lf 139651399532616))) (node (node (lf 188423) (lf 1062944631225090188) (lf 6510321741) (lf 3277089)) (node (lf 7674638256168252833928) (lf 106115288719529) (lf 486445941139456036) (lf 13087473688)) (node (lf 6375596055) (lf 8412670172896167502018) (lf 15906480301) (lf 125356405981236)) (node (lf 125905692565637) (lf 14027432081) (lf 8523800631) (lf 139652204838996))) (node (node (lf 110511187370117) (lf 35737416572945) (lf 1826911) (lf 3195211)) (node (lf 30238650343447) (lf 16778608794) (lf 4353927054535982366758) (lf 13087506460)) (node (lf 88521357631641) (lf 1044949476249747652) (lf 140203773485231) (lf 13087801408)) (node (lf 127005875314855) (lf 5704933397) (lf 2089211) (lf 127005875314855))) (node (node (lf 918820095555379332) (lf 12953460905) (lf 8265145767599913156766) (lf 10469212167)) (node (lf 1677910037) (lf 141300197695665) (lf 7047274537) (lf 109962437656616)) (node (lf 7084274890716363292816) (lf 1925325) (lf 1153052362329948336) (lf 14362001475)) (node (lf 101716705222823) (lf 1108003719927611542) (lf 9445881521099734106334) (lf 101716705222823))))) (node (node (node (node (lf 548883) (lf 128105521160357) (lf 5839167513) (lf 1148555360443678942)) (node (lf 647185) (lf 3691405347) (lf 53332690051105) (lf 12080021511)) (node (lf 87971199107208) (lf 140750441808032) (lf 15638257893) (lf 123156577386536)) (node (lf 11476967587) (lf 1925339) (lf 974899) (lf 15302418532))) (node (node (lf 2483200005) (lf 97318390292645) (lf 14967087323) (lf 3162383)) (node (lf 2214731785) (lf 531458844581576726) (lf 6778806307) (lf 15033491552)) (node (lf 121506572230797) (lf 97926090784102505085681668) (lf 16040943787) (lf 17047060606)) (node (lf 99517413499043) (lf 647239) (lf 1126035163149254866) (lf 15033172047))) (node (node (lf 1368199) (lf 7449468971) (lf 123709890977949) (lf 3326257)) (node (lf 14161240211) (lf 101716973658265) (lf 9003074085041039229124) (lf 117657945423896)) (node (lf 10671579287) (lf 1630279) (lf 69826438324271) (lf 13087719478)) (node (lf 30239321546787) (lf 1728595) (lf 17114783927) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 11879702701) (lf 69825364451359) (lf 3342675)) (node (lf 118207768879251) (lf 35738356211759) (lf 9076870068535266394310) (lf 117658213859356)) (node (lf 123708011454623) (lf 1044949476249731208) (lf 16040960209) (lf 117660629778496)) (node (lf 8486285992611741450374) (lf 134155184283858) (lf 2089087) (lf 8486285992611741450374)))) (node (node (node (lf 1335429) (lf 8560118005452542083208) (lf 712729) (lf 17248821441)) (node (lf 647215) (lf 3557072917) (lf 123710025113761) (lf 12886007872)) (node (lf 101165808427144) (lf 581699) (lf 15638257833) (lf 12215222326)) (node (lf 1017906985415508131) (lf 7315497029) (lf 811059) (lf 13422420040))) (node (node (lf 11074084997) (lf 130303739125925) (lf 14967070931) (lf 3293455)) (node (lf 5436219409) (lf 135252279746726) (lf 15772459235) (lf 17046757502)) (node (lf 990879889489084556) (lf 125908377215173) (lf 7315742821) (lf 13087703092)) (node (lf 95119098552453) (lf 1695943) (lf 2023543) (lf 15436734566))) (node (node (lf 22541666230281) (lf 11879702695) (lf 123709890863261) (lf 3178821)) (node (lf 29138736029701) (lf 833265998702641304) (lf 9003074083391570215076) (lf 139648178307096)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 17114718443) (lf 116560447045686)) (node (lf 56628540153895) (lf 14430150867) (lf 2056315) (lf 139653278580836))) (node (node (lf 95117487743109) (lf 106114751766697) (lf 140202833862875) (lf 3285391)) (node (lf 118208171532435) (lf 69823216672815) (lf 9076870068535266164902) (lf 139648446742556)) (node (lf 106113677893777) (lf 876623) (lf 17248919785) (lf 139650862661696)) (node (lf 1384489) (lf 1761367) (lf 572024230805094462) (lf 1384489)))) (node (node (node (lf 1335443) (lf 11745468587) (lf 696393) (lf 3195139)) (node (lf 1695889) (lf 134152768102564) (lf 1013431976714698912) (lf 1695751)) (node (lf 10671579283) (lf 1630403) (lf 128108474212521) (lf 13423181896)) (node (lf 29139809902597) (lf 14832738501) (lf 2007267) (lf 123158724870216))) (node (node (lf 13221798021) (lf 1062946280693907620) (lf 1810525) (lf 3277079)) (node (lf 14026940553) (lf 106115288719541) (lf 15772442787) (lf 98966247473176)) (node (lf 4228128799) (lf 117111747289221) (lf 130307900350637) (lf 116560312827956)) (node (lf 125905424130181) (lf 123709085556937) (lf 974903) (lf 123159530176596))) (node (node (lf 84122371432581) (lf 16040452263) (lf 1008927827197264028) (lf 3227975)) (node (lf 83418980732527781374738436) (lf 2048170) (lf 4353927054535982596166) (lf 100066027552796)) (node (lf 53330676293649) (lf 40136939708425) (lf 17114718383) (lf 126456051843126)) (node (lf 127004935774371) (lf 14430134419) (lf 8523833435) (lf 127004935774371))) (node (node (lf 95118293049477) (lf 12953460909) (lf 140202833862815) (lf 3219847)) (node (lf 7895918115861830975622) (lf 4362592305) (lf 57731273498697) (lf 105564391079976)) (node (lf 123705863905425) (lf 1695949) (lf 1153052362330144976) (lf 1695939)) (node (lf 468400752277356552) (lf 1108007568553951430) (lf 141304358887647) (lf 468400752277356552)))) (node (node (node (lf 1089541) (lf 11745452195) (lf 794649) (lf 3326211)) (node (lf 1695903) (lf 1499191) (lf 1153045214430625952) (lf 14228185172)) (node (lf 981871590655615122) (lf 55530505183301) (lf 7449976939) (lf 14362706006)) (node (lf 10773348921001831055364) (lf 14832738445) (lf 2023635) (lf 14227767375))) (node (node (lf 319495) (lf 1062946280693858444) (lf 6510321693) (lf 3178789)) (node (lf 1204243) (lf 106115288719513) (lf 468429893160960036) (lf 109961363914776)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 130307497500845) (lf 126455917625396)) (node (lf 125906229436549) (lf 15101206729) (lf 7986798647) (lf 123159664394326))) (node (node (lf 110512261111941) (lf 1369121227842846736) (lf 69825498701915) (lf 3244363)) (node (lf 47832447000599) (lf 532533) (lf 4353927053985891008550) (lf 109961632350236)) (node (lf 106113677910173) (lf 936859236700815496) (lf 140203773452463) (lf 109964048269376)) (node (lf 100617059360931) (lf 6241820741) (lf 2056427) (lf 100617059360931))) (node (node (lf 918828891648401540) (lf 11879653521) (lf 9371954918371161129118) (lf 10470088732)) (node (lf 88520954929289) (lf 141300197630113) (lf 57731273269289) (lf 11274936360)) (node (lf 8264866511433774596240) (lf 1794255) (lf 1153052362061512880) (lf 14362894422)) (node (lf 97318121824393) (lf 1108007568553853078) (lf 1153061709118619886) (lf 97318121824393))))) (node (node (node (node (lf 9518817198302440767492) (lf 6789194545579406164104) (lf 794711) (lf 17249067233)) (node (lf 385031) (lf 3691405331) (lf 436900847076114464) (lf 12080701492)) (node (lf 101165808427158) (lf 1153027619828400288) (lf 128108608659657) (lf 125355600674856)) (node (lf 15235063971) (lf 1053962173398220994) (lf 1007715) (lf 15435874371))) (node (node (lf 4630683653) (lf 97318390292621) (lf 14832853203) (lf 3211535)) (node (lf 3288473609) (lf 531454995955236886) (lf 7181492323) (lf 15301640199)) (node (lf 87971467575436) (lf 117111747322053) (lf 15772442795) (lf 100067638165556)) (node (lf 125905692565667) (lf 778319) (lf 16443547861) (lf 15034081376))) (node (node (lf 1630343) (lf 7449468967) (lf 121510733455517) (lf 3326269)) (node (lf 115459056910483) (lf 106115288604825) (lf 9003074085041039229092) (lf 123155503644696)) (node (lf 14966579355) (lf 56630687899719) (lf 69826438291503) (lf 109963377180726)) (node (lf 56627600613411) (lf 5839167571) (lf 16577781975) (lf 126458870415456))) (node (node (lf 6198790635083801870468) (lf 106114751783081) (lf 69825364418591) (lf 3277151)) (node (lf 100615985504407) (lf 35738356211743) (lf 9076870068535266394278) (lf 123155772080156)) (node (lf 88521223381137) (lf 647245) (lf 16040960177) (lf 123158187999296)) (node (lf 8486322021408760414342) (lf 134154714497220) (lf 69827243663455) (lf 8486322021408760414342)))) (node (node (node (lf 1597573) (lf 8560118009301034123400) (lf 6510256201) (lf 141304291655872)) (node (lf 9961593105864873607174) (lf 29140413874196) (lf 141302345474257) (lf 548871)) (node (lf 10671595675) (lf 680003) (lf 128108608430249) (lf 12886310976)) (node (lf 1351717) (lf 14027432133) (lf 549504032302579762) (lf 13893173320))) (node (node (lf 13221568645) (lf 130303739125901) (lf 16846151899) (lf 3326223)) (node (lf 10805715085) (lf 135252279746710) (lf 15369789603) (lf 85772107743256)) (node (lf 120956816408716) (lf 117111478853765) (lf 7315693645) (lf 109963242962996)) (node (lf 125905692598437) (lf 1827023) (lf 1040503) (lf 17046683727))) (node (node (lf 40134926016521) (lf 16040468655) (lf 121510330736797) (lf 3195205)) (node (lf 46732801155093) (lf 864792845495894168) (lf 9003074085041038983332) (lf 92369446043676)) (node (lf 53330676293663) (lf 8486430125394151096454) (lf 16040943791) (lf 117659958689846)) (node (lf 88859811084653856798556166) (lf 14698586323) (lf 1040507) (lf 139653412798566))) (node (node (lf 95118293082253) (lf 97318390276241) (lf 123710025195679) (lf 3309935)) (node (lf 118209782145171) (lf 69823216672799) (lf 9076870067985174806694) (lf 11544100904)) (node (lf 123705863938193) (lf 745539) (lf 15906709681) (lf 13423370312)) (node (lf 468400752277372964) (lf 52232641470487) (lf 572024230804963390) (lf 468400752277372964)))) (node (node (node (lf 1597587) (lf 11611234467) (lf 5704851481) (lf 3227907)) (node (lf 1302663) (lf 16376070325) (lf 1153045214564941984) (lf 1105999)) (node (lf 120407194820755) (lf 1728707) (lf 15638012073) (lf 1409103)) (node (lf 55528894308389) (lf 15906480325) (lf 2007251) (lf 125357748158536))) (node (node (lf 882795696314450053) (lf 8707655931444491223180) (lf 6510321755) (lf 3326231)) (node (lf 11879587985) (lf 101717107974313) (lf 1876069) (lf 100065759117336)) (node (lf 6375612447) (lf 125907840311429) (lf 15906676941) (lf 117659824472116)) (node (lf 99517413499013) (lf 14027432137) (lf 8523800679) (lf 125358553464916))) (node (node (lf 92918464454789) (lf 1071953480082866342) (lf 995415378645057692) (lf 3342663)) (node (lf 1237015) (lf 2048154) (lf 4353927054535982596134) (lf 105563585773596)) (node (lf 87045020344130017658339344) (lf 114912455614661) (lf 140203773485287) (lf 139650191573046)) (node (lf 100617059377319) (lf 14698569875) (lf 17114816747) (lf 100617059377319))) (node (node (lf 112711552835717) (lf 11879686289) (lf 140202699612375) (lf 10200743943)) (node (lf 7896026205551422750854) (lf 35738289045536) (lf 57731273498665) (lf 11274838056)) (node (lf 123708011454617) (lf 1679555) (lf 1153052362330144944) (lf 14227767363)) (node (lf 92919941079177) (lf 999917328870719638) (lf 140204578824415) (lf 92919941079177)))) (node (node (node (lf 1409359877) (lf 15772016811) (lf 598041) (lf 3350935)) (node (lf 1695919) (lf 30239992635415) (lf 1859683) (lf 14362001415)) (node (lf 1286173) (lf 55531042054213) (lf 7449960547) (lf 15033794656)) (node (lf 95119098552483) (lf 15906480269) (lf 2056419) (lf 14228774996))) (node (node (lf 581639) (lf 3288719399) (lf 6241820749) (lf 3211559)) (node (lf 1543675923) (lf 101717107875993) (lf 486444291670442020) (lf 10201194520)) (node (lf 10805829787) (lf 8412634141899923931268) (lf 1067481769849749676) (lf 139650057355316)) (node (lf 8412490009117514285188) (lf 123709085524113) (lf 7986667575) (lf 125358687682646))) (node (node (lf 92919001391241) (lf 1369129474381430800) (lf 69825498701911) (lf 3260747)) (node (lf 84023517438318590189256710) (lf 532509) (lf 131407277777095) (lf 10469629980)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 12885549120)) (node (lf 127005875298467) (lf 414377900465750036) (lf 2056411) (lf 127005875298467))) (node (node (lf 139271) (lf 12953460881) (lf 9371950412022486253726) (lf 11275395112)) (node (lf 101715631349911) (lf 106115221553312) (lf 7047258185) (lf 13892911144)) (node (lf 8265006124671624741008) (lf 1925327) (lf 1153051262549885104) (lf 15033172035)) (node (lf 101716168335497) (lf 9076798001593970114710) (lf 1153061709118619870) (lf 101716168335497))))) (node (node (node (node (lf 1106053) (lf 8560118009301034123428) (lf 6510272537) (lf 17249067201)) (node (lf 385055) (lf 1482805) (lf 123710025212113) (lf 12214919222)) (node (lf 101165338640520) (lf 1153027619828400288) (lf 128108608659625) (lf 126455112319016)) (node (lf 11476983971) (lf 1679437) (lf 1007667) (lf 15436636262))) (node (node (lf 4630814725) (lf 130304007577771) (lf 16846135515) (lf 3244303)) (node (lf 5435957257) (lf 531458844581478422) (lf 6913024035) (lf 15301927012)) (node (lf 990879889489084556) (lf 125907840344261) (lf 9224444023324234498218) (lf 105565196386356)) (node (lf 125906229436579) (lf 909391) (lf 16443547829) (lf 15301640271))) (node (node (lf 1122313) (lf 7449600047) (lf 123709890928845) (lf 3244351)) (node (lf 29138736029715) (lf 864792845495992488) (lf 8707908163813707907236) (lf 125354526933016)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 13503516619794991923246) (lf 12214460470)) (node (lf 30239724216359) (lf 5704933395) (lf 16577781943) (lf 139653010145376))) (node (node (lf 7379454313395251101828) (lf 11879702697) (lf 105784551419033653416149022) (lf 3318163)) (node (lf 118208171548823) (lf 69823350956087) (lf 8781695141208057757862) (lf 125354795368476)) (node (lf 106113677893785) (lf 630851) (lf 17248936169) (lf 125357211287616)) (node (lf 8486322024707362447494) (lf 1098999269653364932) (lf 69826438225983) (lf 8486322024707362447494)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 794709) (lf 3162371)) (node (lf 1187975) (lf 134702591025317) (lf 141302345474209) (lf 1597575)) (node (lf 10537361555) (lf 811075) (lf 15638241481) (lf 1409091)) (node (lf 55528088969251) (lf 14832771277) (lf 2023669) (lf 116561655005256))) (node (node (lf 11074117765) (lf 130304007577765) (lf 14967070875) (lf 3178773)) (node (lf 11879456909) (lf 1107986675685179542) (lf 15772475619) (lf 92369177608216)) (node (lf 120957017759884) (lf 125907571875973) (lf 15906726117) (lf 12080242740)) (node (lf 99517145063557) (lf 1958095) (lf 974951) (lf 17047347326))) (node (node (lf 40134926082057) (lf 11745452199) (lf 1008927827197329612) (lf 3227973)) (node (lf 46731190509573) (lf 16845725851) (lf 1892455) (lf 11544002588)) (node (lf 53328528777233) (lf 8486466157489704943750) (lf 17114718439) (lf 123157516910646)) (node (lf 96218610196643) (lf 14295916691) (lf 1007723) (lf 96218610196643))) (node (node (lf 112710479126669) (lf 11879686313) (lf 140202833862871) (lf 3252619)) (node (lf 118209782210711) (lf 11732417495893667069982) (lf 1908841) (lf 98967321215016)) (node (lf 123708011454621) (lf 876635) (lf 17248919729) (lf 1695811)) (node (lf 468396903785332744) (lf 52232641372183) (lf 572024230268092478) (lf 468396903785332744)))) (node (node (node (lf 1597603) (lf 129204227498147) (lf 696345) (lf 3252619)) (node (lf 1433735) (lf 134152768102564) (lf 9445746397716005126304) (lf 1695879)) (node (lf 14698143899) (lf 1859779) (lf 1049465172316979368) (lf 1695916)) (node (lf 55528088969221) (lf 13758931085) (lf 2056439) (lf 126457259802696))) (node (node (lf 73735) (lf 1062946280693907596) (lf 6510321749) (lf 3178785)) (node (lf 14027071633) (lf 101717107974297) (lf 486445941139456068) (lf 105563317338136)) (node (lf 4228112407) (lf 125908377182341) (lf 15906676909) (lf 123157382692916)) (node (lf 125906229502117) (lf 15101206733) (lf 8523800663) (lf 126458065109076))) (node (node (lf 92919001325701) (lf 1450033) (lf 1008927826794610844) (lf 3162443)) (node (lf 30238247673875) (lf 16778608794) (lf 4353900032388126785574) (lf 10469531676)) (node (lf 87046200935750735069642768) (lf 110514274869385) (lf 131407411994799) (lf 12885450816)) (node (lf 127005338443943) (lf 1744981) (lf 17114816731) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 106114751733905) (lf 140202699579551) (lf 10201653272)) (node (lf 1253401) (lf 106115288670369) (lf 7047274569) (lf 13087604776)) (node (lf 123708011454609) (lf 1794253) (lf 1071986469257216176) (lf 14228676692)) (node (lf 128104447402149) (lf 1108007568553951382) (lf 140204310388959) (lf 128104447402149)))) (node (node (node (lf 2483101701) (lf 15771984035) (lf 1794139) (lf 3227913)) (node (lf 927837191354318982) (lf 279253416822489110) (lf 6913040483) (lf 14362402902)) (node (lf 88521223397517) (lf 55530236715013) (lf 16040960235) (lf 15302230116)) (node (lf 99517145063587) (lf 8707854109071898083468) (lf 2056403) (lf 14362001487))) (node (node (lf 1122439) (lf 4228259887) (lf 6241820701) (lf 3178801)) (node (lf 5570224147) (lf 106115288703145) (lf 486445941139210276) (lf 13892780056)) (node (lf 10805829783) (lf 8412670170696942895236) (lf 1957999) (lf 105565330604086)) (node (lf 8412526037914533249156) (lf 14027399313) (lf 17114783975) (lf 126458199326806))) (node (node (lf 110511187435657) (lf 97318524526761) (lf 69825498701855) (lf 3342667)) (node (lf 87421443301523) (lf 434205) (lf 131407143526567) (lf 13892812828)) (node (lf 106113677910169) (lf 1044945627757707400) (lf 16040960233) (lf 13893107776)) (node (lf 127005875364007) (lf 1098999269653364932) (lf 893021) (lf 127005875364007))) (node (node (lf 253969) (lf 3691421747) (lf 1843297) (lf 1409031)) (node (lf 101715094462601) (lf 140750441873584) (lf 7047258153) (lf 116559507521576)) (node (lf 3615787041520735256611) (lf 1794243) (lf 1007735) (lf 15033983072)) (node (lf 128105521160359) (lf 5839167561) (lf 1153061709118554334) (lf 128105521160359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eca3e7c32b07bd 0x1b0a3e8c7b1080a 0x1e4a3e9c4050836 0x1e423eac7bb0812) (w 0x1f563ea84050832 0x72c26a858b0541 0xe061c080188faf 0xc0a3ecc1830442)) (q (w 0x57404f47db82de 0x175c1c247dd82da 0x187430d47df8baa 0x19bc32d461b800a) (w 0x1f8600283710c2a 0x185600286170c29 0x23430986730c49 0x4c0de4617800a))) (q (q (w 0xf542d147e38012 0x1f9e15f82fe8fcb 0x1f5a3f4c5370989 0x6dc26247d78b76) (w 0x72c15047eb8a6e 0x58c0bb809e8fdb 0x1fc613983028fdf 0x2e23f9c18703d1)) (q (w 0x187431647f580da 0x1b411d461d811a 0x13542c582a48c5b 0x43416a47f78b76) (w 0x1fee16d872c8ff3 0xfca3fec3cf07c5 0x102c3c847ff8796 0x112c22183849003)))) (q (q (q (w 0x201608782d89007 0xfda403c1cb09a9 0x11642f448098796 0x50c06080f09017) (w 0x203e1e583f8901b 0xf92408c44907c5 0x19cc32c48138632 0x205604683710c4a)) (q (w 0x15ea40bc1450235 0x6c4105481984f2 0x1bca40dc5130586 0x1ce240ec2c10586) (w 0x5d43e1481f8a1e 0xf3c06248218ece 0x20962d083de9047 0x209e24f84f10975))) (q (q (w 0x62414c3bb06c1 0xb1439347778eee 0x144c104482b8586 0x9e4386482d835a) (w 0x182c2be482f84de 0x14dc13988318776 0x20d62d083e49067 0x5d408148378b4a)) (q (w 0x20ee1e683e29073 0x27a41ec19f0525 0xeac1b0483f84ca 0x75410648418752) (w 0x754154426584ca 0x8cc1ce80789087 0x9fc150439d8462 0xc44189835e908b))))) (q (q (q (q (w 0x170c2fd48478032 0x212e13f828c9093 0x13220e7c1cf0411 0x1d9a426c5a50656) (w 0x165c16a484f904e 0xfe2429c2ad10a3 0x83a42ac3490b8a 0x17aa42bc1a904de)) (q (w 0x68c14c485985ce 0x217625484c290b7 0x217e1e585c107f1 0x21861068181041d) (w 0x126a431c3bb0935 0x16841f148658766 0x21a610982d290cf 0x17b2435c13d05a9))) (q (q (w 0x434429486d88ba 0x21c60b4810290df 0x27a439c21505b1 0x17042fe4875821a) (w 0x6c414b487788de 0x21ee116812a90f3 0x131243ec65906e1 0x164c14c487f895a)) (q (w 0xcac26148818316 0x21d610988749107 0x221643487f9013d 0x221e0b381690ec9) (w 0x22262c8806d1109 0x222e2c185870bd9 0x17be2f8857f0bdd 0x4bc0b28159013d)))) (q (q (q (w 0x11ea2f8c2290426 0x12da446c145085e 0xbd228ec51b0a3a 0x180a447c0a50146) (w 0x12e2448c2d5085e 0x195c1b84893893e 0x93404f46118c22 0x9a404f424d816a)) (q (w 0x16742fd465784fa 0x164196835e912b 0x22660ec84e8912f 0x226e29784ab0985) (w 0x27a44ec267013d 0xf441f9489f81ca 0x11cc30048a188d2 0x153c2df857b0cae))) (q (q (w 0x229607383f69147 0x62453c33107bd 0x18ba454c1b9034a 0x14069860f0ce2) (w 0x18be05a809e81a7 0x7ba455c4290235 0x46a456c1cb09f6 0xb4c16885dd0286)) (q (w 0x13d40e581ec915f 0xe401d82a49163 0x1fb62dd87ec9167 0x17141a4850509d1) (w 0x3a408248b58952 0x22e619784c8916f 0x167c2c8832507bd 0x22f603b823a9177)))))) (q (q (q (q (q (w 0x197245fc1c109ad 0xaaa30cc3710c32 0x3ec102465d83a2 0x230628384c4840b) (w 0x230e07482bd0559 0xab2462c5af0f99 0x127c25b48c781d2 0x196e32d83709193)) (q (w 0x1312465c5b30ea9 0x6dc14c48cd8a06 0x234607180c4919f 0x164424d838d07bd) (w 0x127c26948d38b3e 0x1896312808c91ab 0x27a46bc53f0af1 0x135a46cc27104c2))) (q (q (w 0xc7446448db868a 0x23760ca884a9193 0x185e06c80d70c2d 0x228427184af0709) (w 0x16541f448df8692 0x16a414b43e187c2 0x23862d4829887d3 0x1daa471c5db05a9)) (q (w 0xf2c1f148e585b6 0x23a613f82a491cf 0x1f1a475c1c10561 0xf2c1f248ed8836) (w 0x197e32f837091df 0x1e2478c2bf0521 0xae442148f38736 0x16fc2a784e29087)))) (q (q (q (w 0x187e337861e91eb 0x193a47bc0630419 0x183c002464f8cde 0x594097460f8ce2) (w 0x1644442888911f3 0x23e603688f89113 0x226247dc5cd0bd9 0x139244cc58f0b26)) (q (w 0x163c2c981d70aa2 0x23fe087812891fb 0x8c2480c2150315 0x882481c19d042a) (w 0x11641fb49058a46 0x8642ae490781aa 0x1c3429b82330426 0xddc22849098ebe))) (q (q (w 0x143c261445188ae 0xdd41bf844e88af 0x13342c984c69217 0xebc1d4857a899b) (w 0x18042cb85fe921b 0x11cc34f809e8bff 0x100424c83ad08de 0x243e073809e8c03)) (q (w 0x17fa41fc277107d 0x244e32b891188e6 0x2456188831306b1 0x245e37b88030d99) (w 0x182445184870bfd 0x11427548a38a9e 0x14f42b949198086 0x228c1b983a906fa))))) (q (q (q (q (w 0x153c2df86091232 0x12a41d588f49237 0x142448c891b1146 0x17fa451c5bf0a9e) (w 0x17f248cc3af075a 0x11bc24c838f0fbe 0x202a3efc6090b82 0xe3c1ac491b8a7e)) (q (w 0x243c1fd491d8726 0xe1424383bd0aae 0x228448e836111be 0x23122abc5c50692) (w 0x108c1f948a18b5a 0x5d422848c5884a 0x147c1c248df82ce 0x243e2bd857d0732))) (q (q (w 0x22da48fc1d50555 0x181448448b78576 0x6b429b857d0aee 0x13c441787670776) (w 0x1adc03185570ed2 0x100420b87650ec6 0x1a2c3af8759081e 0x131a2abc4ef0e1a)) (q (w 0x17e2263c1ad0952 0xe141b1851f091a 0x110c2e0846f00c6 0x105c3b287630d6e) (w 0x1dac18c840f0802 0x16142e686d5096e 0x10cc2f082df0b96 0xe64294875f0eb2)))) (q (q (q (w 0x14dc3b3448d8a2a 0xfda246c70d091a 0x864169490981c6 0x34436a8443070a) (w 0xb62068c75f0eb2 0xe1410c82390246 0x63436a844b0886 0x1d7c3ac884b05be)) (q (w 0xe142ed80d09243 0x1d7c3ac844b0886 0x248e21482d481a3 0x344492c40f0ec9) (w 0x34616f86d50e1a 0x110c493c5db0709 0x103c3b289210896 0x1d6416f86d501a2))) (q (q (w 0x155c246870d0ebe 0xe4c493448d8e7e 0x164421387670996 0x24840c681950b3a) (w 0x1c343af87591096 0x1d9c0ca828c8aaf 0x9fc38685570a6e 0x176c1694557924a)) (q (w 0xe14494c2191243 0x155a495c44b0886 0x10043b140d181a2 0x1bcc068873e8aaf) (w 0x109c49140d1891a 0x248e2a985fe891b 0x15e2496c4890fde 0x1262497c54b0a62))))))) (q (q (q (q (q (q (w 0xeec1d686df02de 0x1f7c16f86e29263 0xeec4978803125a 0x237c30047df84e6) (w 0xf5c04780970cee 0x11bc3bd408f882e 0xeec49687df0932 0x180608e8454812f)) (q (w 0x1f7e1b9837b1262 0x1bb438f81951125 0x13bc28a850f0a52 0x1c5c388890f0af2) (w 0x110c401854b1226 0xeec38b86810e22 0x14242a7857a9227 0x19ec4388676925b))) (q (q (w 0x25a438c041007e 0xf5c3ef8401011e 0x1b3a047c3bb0c16 0x1c84489809785be) (w 0x23e305808f1146 0x127c42583d90b19 0x1bb4390871f032a 0x243c28a85090a1e)) (q (w 0x126421184710cae 0x105c38d86b111be 0x17342d6827f0802 0x1c4434087170e16) (w 0xeec30583d70e46 0xd041b1408f811e 0xc441a043d9922a 0xe641eb83d88683)))) (q (q (q (w 0xf661dd85150afa 0x108c12987ef0931 0x340d5890f0412 0x15ec41983d9000e) (w 0xeec13987df0a2a 0xb5a1ecc3d70c16 0x108c24c87ef04a2 0x245448784270852)) (q (w 0xfc1dd860b0af6 0x1f7c139851507b2 0x115216bc3d70c16 0xf6605c839b00da) (w 0xc0a3efc915121d 0x20ce139860b11be 0xbfa451c5390af1 0x9cc30582870596))) (q (q (w 0xf5c04782d71066 0xb5e0368124811f 0x9e4487c2c505f9 0x1fd61df87f49227) (w 0x1d362d885b30e99 0x24561b9837b089d 0x494497c875046d 0x1144246844f0736)) (q (w 0x10043dd4931922a 0x1fb249ac40f1267 0xe64227493784fe 0x1fd4498c48d1262) (w 0xf5c46f827308a2 0x24e402081029273 0x24e61eb808f11be 0x24e449dc40f0e39))))) (q (q (q (q (w 0x9cc4984939811e 0xfc02f83d711be 0x1c7a49cc08f1272 0x434092493d832a) (w 0x23c49c893a927f 0x24ee20b86c49273 0x16b44654941881e 0x9cc0b587f49197)) (q (w 0x251610982d09287 0x24c4090815b013e 0x23d2228c451122a 0x250244ac54f112a) (w 0x135a047c08f1272 0x19ac314493187de 0xb4411281248c53 0x22d4390466b821a))) (q (q (w 0xfea49cc1c10396 0x1eaa4a3c5c50692 0x166c1fd49498396 0xea424c43f587ea) (w 0xb7c35643fb875a 0x23c068494b882e 0x14dc0d684cc811f 0x8ec08788a881a3)) (q (w 0x19c431b48a9824a 0x55604681550c46 0x23c311c4130eb5 0x5fe0e1817e8ce3) (w 0x2536209840f0f25 0x5ac228408f811e 0x25463038302929f 0x17644a9c7f90cad)))) (q (q (q (w 0x255e298823892ab 0x9cc4acc60b0605 0x20ce1eb883292b7 0x257623284611029) (w 0x20ce3388833011d 0x252c4adc16f12b5 0x19c6419808f0ce2 0x2562419c9550605)) (q (w 0x5bc34085db12a6 0x23c38b87111006 0xb4a047c6710e1a 0x25a401c5db0a42) (w 0xf62047c671011e 0x14dc26643d98056 0x6fc1ec823a8ce3 0xe3c48584511152))) (q (q (w 0xe6411b88bd0306 0xae44a7844f0736 0x1234143894f05fa 0x56c49f43d987ae) (w 0xf641308271013e 0x1234227839b122a 0x103c35143d987ae 0xe642bc43d987b2)) (q (w 0xf640474451871e 0x152c2fd43d9924a 0x1d7c3ac892a9153 0x182c3ed490b87b2) (w 0x10402182a8924b 0x253e07483f49257 0xf661ec895b1215 0xf64485c2df0da9)))))) (q (q (q (q (q (w 0x237c15d82fc92a7 0x170c158495587ae 0x10402186ab12b7 0x252e4aa894a92bf) (w 0x25861cc839b046d 0xab24a5c2731295 0x1b0a4b1c5c901de 0x254a4b2c401082e)) (q (w 0xf6604783d91296 0x237c4a5c2bb0601 0x105c35848df87ae 0x254a46fc8df12a7) (w 0x394437495592aa 0x1a0438b82f90cae 0x25c4a9895511be 0x23e04783d90e1a))) (q (q (w 0x19a204bc3bb0925 0xdc42a386590ce6 0xdc602f87f485f3 0x37e06f83d50189) (w 0x27c00c8385021a 0x1cc10982150432 0x1b411d8233117a 0x21ec16843d98476)) (q (w 0x14e429883850222 0x4ac43a82308cb3 0xb4c08889268cd3 0x19a411687f585a2) (w 0x19a6334807707b2 0x149a437c08f11f1 0xe140c285db0a9a 0x1dc039809f0032)))) (q (q (q (w 0x17c40868111021e 0x1d6432c8129025e 0x21bc334868b0ebe 0x1a2c3af8759011e) (w 0x17c6497812a8a9b 0x17c403b82290fe9 0xb4a1ecc3d911f2 0x172c16945f1842a)) (q (w 0x8dc29485e10cd3 0x27c10982d1023e 0x221c0b28159086e 0x1536345875f0a9a) (w 0x27a1ecc65907b1 0x19ac32cc27504c6 0x19ae3af868b0a9a 0x153433581590cb1))) (q (q (w 0xb522a6c75f0d16 0x1fd6087866b8bba 0x1242437c4170d6d 0x153443748758776) (w 0x3b4156454d9216 0x237e2e685e090f7 0x8da485c58b0971 0x12b40c549278a72)) (q (w 0x255618e84be925f 0x23c1ec840f0efd 0x259e21b85e087b3 0xf624b4c2170465) (w 0xf662a683030c16 0x125a4b5c40f0f49 0xea41d6896b0c16 0x25042a6808f07b2))))) (q (q (q (q (w 0xf644ac854c87b3 0x16309800487b3 0x138a309c1d704a9 0x176430149598b1e) (w 0x218a4b6c5c312d7 0x18a404648638c16 0x1b6c43186e48c53 0x23c207841305be)) (q (w 0x138a1ecc3d90a9a 0x13522a6c5c50692 0x181c1824863893e 0x2036020880c92df) (w 0x2412446c3ad1119 0xc4c1a6490584a2 0x79602181e4869b 0xd2a2aec3af0ab9))) (q (q (w 0xc4c1a7434b8626 0x11e61d68478869f 0xcfa23ec3ad08f9 0xc4419e433f8622) (w 0xce61888338867b 0x1f4223dc3ad08f5 0x10c0f447d1926a 0x78602181e083d3)) (q (w 0x79a0f1c04303c5 0x93c3f941e78086 0x3c602080f08fe7 0x3ca07ac04101e9) (w 0xfc03240f38082 0x19e01f806680cb 0xa5219dc3110675 0xebc12649358b52)))) (q (q (q (w 0x23f628588fc849b 0x3723f5c5a70fd5 0xf41a340dd8072 0x14601b8050868f) (w 0x119a191c3090645 0xe9c2a34467874a 0xf2618683c88a8f 0x206a0e6c03b0399)) (q (w 0xae4132481b80c6 0x224e278889284cb 0x245a263c507098d 0x111c46945078dfa) (w 0x22462ee889091a7 0x185a17cc3a705f1 0x24343ef46178072 0x189e313808c8fbf))) (q (q (w 0xf22046c62b0119 0x198c1e4462b8cc2 0x1936339864c8793 0x21f2002c6730009) (w 0x19bc32946618ce6 0x188633386208ca7 0x18d2046c6670119 0x192432146358c92)) (q (w 0x191632486448c87 0x6218bc3170031 0xdd400c43118622 0xc5618a801886eb) (w 0x62189c3130031 0x1dc400c437f86fe 0x198e3b980188c93 0x62333c76d0031)))))))) (q (q (q (q (q (q (q (w 0x1bdc00c466f8e22 0x1bde3c480188ce7 0x62388c7830031 0x1e1c00c46d98db2) (w 0x1dc63bd80188edb 0x62395c72b0031 0x1d0c00c47598eb2 0x1ae635c80188e87)) (q (w 0xe1200cc77f0031 0x341c24015802a 0x5e00b8384801b 0xd1a1c2c68f0709) (w 0x198a1a3c3a30616 0xeac1a646638d2e 0xd2e1d5834a869b 0x1fca1a7c3ab069d))) (q (q (w 0x114189468f8086 0x192634a86488627 0x199a1c2c6970709 0x1a0433746678d22) (w 0x19ce33e86728cdf 0x1c42340c6ab0ded 0x19ec36c46958d4e 0x1b66354876c8cf7)) (q (w 0x1dda37bc69f0ee1 0x1a14395469b8d36 0x1cae34587588e23 0x1ae23a1c6870e85) (w 0x1a8c00c46b98cee 0x1d6630388328033 0x85410c80150e55 0x1d7c10c800d0ebe)))) (q (q (q (w 0x5c00681be8edb 0x8dc11885310a6e 0x196c296819a8ee3 0x66e30786150c76) (w 0x27a31dc03100f1 0x1dce10982150cc6 0x1a6a3bbc31107cd 0x864006877b802a)) (q (w 0xdfa3bfc79d042a 0x166427547838232 0x9fc15144e789ce 0x1b340ca86e68f0f) (w 0x16442cf83e48f13 0x20ce08682d08fe7 0x1694265487d813e 0x186c251858c922f))) (q (q (w 0x117432f86190c56 0x9c443e462b88b6 0x176416a497184c2 0x25d62ec82d292e7) (w 0x25de2ee878305a9 0x25e61cc839507cd 0x258411b839707cd 0x444335497b92f2)) (q (w 0x8b411580348cd7 0x1f3e2d287ce92fb 0x25fe02f83bf0171 0xfd41fb85c50699) (w 0x260e20c86ba9303 0x10743c949858836 0x1b0a4c2c9850d8a 0x1aea4c3c409083a))))) (q (q (q (q (w 0x1e62400c9871002 0x26263658987883a 0x10c24c5c4050f41 0x102c362498d8bba) (w 0x1ae24c7c7d30f76 0x1bda4c8c0190836 0xb524c9c6b90816 0x10643d249958b22)) (q (w 0x262c3d249978f1a 0x43c47180149317 0x1afa4ccc48d089a 0x524cdc7a50836) (w 0x248400b499d9252 0x8540f14921842a 0xab42cb85c705a6 0x9ac487499f8552))) (q (q (w 0x2364072899e921f 0xaec48782fd04c2 0x219e2c98866933f 0x26862c8859f07c5) (w 0x268e0a180c101e9 0x26963e184ff0e05 0x269e2df855509c5 0x132426283950675)) (q (w 0x1dee00b877a9353 0x26ae00b80150cf5 0x19ba4d6c5a107e5 0xfda4d7c015002e) (w 0x3439549b1901a 0x1c424d9c017002a 0x26d600b8015001a 0x7ba4d7c00d135d)))) (q (q (q (w 0x117c40a49b78092 0x127c26b49b988b6 0x26ee2dd81cb09ea 0x12ea436c5b710d9) (w 0x543a149bd863a 0x26fe3a48017001a 0x12e24dac7311369 0x26aa4e0c49f09ea)) (q (w 0x1d7c4d949ab801a 0x1dee006877a9367 0x19ca22bc32708ad 0x270e0068017002a) (w 0x270a4e2c1b50521 0xc3c2c649c38dfa 0xe942f449c7861a 0x4d42f649c9874e))) (q (q (w 0x54417a41338266 0xc5c2d1413584b2 0xacc14a49cb862a 0x273e25384d6939b) (w 0x7c24e8c04f03dd 0x7b200fc1ed003e 0xacc14949d3831a 0x275e0c784b893ab)) (q (w 0xaaa3bdc79d0ef5 0x276e2e189d98566 0xd24eec077073d 0x11bc2ff49df80e6) (w 0x278e25684ca93c3 0x168a4f2c2b30601 0x1a9440a43d187a2 0x13124f3c7a70f02)))))) (q (q (q (q (q (w 0x275a4f4c4a90a0a 0x10743c749d78946 0x233e2d388ce93d7 0x1f4042825d03e1) (w 0x190c30d80370076 0x6dc149407d8cbe 0x1cc09740858b4e 0x27b613983d88c87)) (q (w 0x27be32d84a30c29 0x27c60f681c10555 0x27ce2a585d50bf1 0xbe24fac4a1096d) (w 0x9040f649f78482 0xf1c2c649f9848a 0x27ee138862c878f 0x1faa4f0c60513c1))) (q (q (w 0xf4c42a49fd8952 0x6ec33749ff81da 0x280e0db86709403 0xc1a502c25303c1) (w 0x11742f4430784e6 0x16e42f64a078b6e 0x282e2e68a0985ce 0x17ea506c1cb03e1)) (q (w 0x164c41a45598ab2 0x169419584c9106b 0x9d41dc88a2941f 0x284606d82a69147) (w 0x284e14182850009 0x28562e480e9101d 0x227a50bc2b7055d 0xaec15582ad03be)))) (q (q (q (w 0x1fcc1c989a0913f 0x286e1dd83629433 0x28761a386530cb5 0x287e13f82e70545) (w 0x88213dc27b1139 0x43c16a489d830e 0x2276127889c9443 0xd1a511c3b5073d)) (q (w 0x2602512c0050ca2 0xe02513c0d508b2 0xcea514c1a50372 0x6544e04a2b8066) (w 0x28b619683e49383 0xfd2517c4af0b45 0x28ac2614a3181aa 0x28ce46c82fe9457))) (q (q (w 0x12da51ac18d0531 0x16142f04a378632 0x28ee18c83e69473 0x12da51ec195097d) (w 0x56c5194a3f9472 0x29062cd83e49467 0x16e427481c11089 0xb9c2dc88449487)) (q (w 0x291e5098624948b 0x15d251dc4331475 0x16fc2fd4a4984de 0x16944414a4b8a9e) (w 0x29361a48a149107 0xc42d283970675 0x6b426384c50476 0x1532527c4a90a6e))))) (q (q (q (q (w 0x294625488b5140a 0x4a4092839b00f5 0x29560d4829094a7 0x27a42cc5cd10b1) (w 0x9bc45e4a5782b6 0x1524257854c94b3 0x295e0b58a5694b7 0x41a4fec50313f9)) (q (w 0xc8a52ec10b027e 0x227a307c60f0c96 0x12844f7464b8b8e 0xa04063828c913f) (w 0x181c17f4281832a 0x297e160829493df 0xf462eb85c107a1 0x1714286834909d5))) (q (q (w 0x18be09e862e89d7 0xd0236fc6df1355 0x50c07949ab805a 0x298e031820e94c3) (w 0xea41d589ab06b1 0xeb42fc4a6586e6 0x154c2fd4a67875e 0x29ae1a4835e94d3)) (q (w 0xd02536ca5705f9 0x15dc1ae8341872a 0x29c6482860294df 0x16d417485450bd5) (w 0x50c471822094e7 0x9ac13b809f10fa 0xaac0ea81d114da 0x3045304a6d855a)))) (q (q (q (w 0x29d60d5820e94c3 0x29de0208043055d 0xf941f183930679 0x67c0d7831494f3) (w 0x29f62ec85fa94f7 0x1ada53fc5cd0bd1 0x2a0e3598a8185b6 0x2a1618d831f0fc1)) (q (w 0x236e279849f11b5 0xff2543c10f0259 0x27a544c3d301da 0x1141a5496392c6) (w 0x117422d8a1c8697 0x2a2e2e48a60943b 0x4e009800912ed 0x2e41cf81210235))) (q (q (w 0xac111822b05aa 0x2a3603580090066 0x1ebc00b80150d01 0xc7c0cc84ba951f) (w 0x2a4e19583e49523 0xb6254ac59705a5 0x2c40334a978432 0x2a6e52e80f49533)) (q (w 0x26f254ec1af052d 0x291a4dec49f09e6 0x78a025c04b0092 0x345474a47830e) (w 0x43c3404a8f8f5e 0x2a7e097812900e6 0xd324b4c1a512d1 0x1141a7434d808a))))))) (q (q (q (q (q (q (w 0x18ee1cb863a869f 0x269a4d7c717135d 0x142452d49a7895e 0x2a262e48a8894b7) (w 0x115a468c3d311a1 0x169c14a44578a6a 0x233625488cc9543 0x29a2551c5c3123d)) (q (w 0x29944204aa58c0e 0x13ce27988c894cb 0x2942464c53312d1 0x16fc44a49698a0a) (w 0x294629c8a58912b 0x293a307c3090c1d 0xae45364a4f8a06 0x29b62d483e294b3))) (q (q (w 0x26e250ec3a51439 0xe944ae49b9874a 0x28462de8a1092bb 0x12a542c3091509) (w 0xe943154037806e 0xeac1d784e68097 0x4e00780128c57 0x2872527c26f149d)) (q (w 0x271c0254a1d8616 0x220c19588348097 0x169441a84c2938f 0x2636088898c954f) (w 0x86429885490a4d 0x2aae088812c9553 0xa9250fc5b9143d 0x2ab613f85bb0396)))) (q (q (q (w 0x2406258819d1201 0xab2557c88b0fd9 0xb9c3a84ab18576 0xe5c4df4ab38f96) (w 0x25dc1f3812d0bb6 0xf3c0878a211332 0x68c0da8743001e 0x16a414c89778e92)) (q (w 0x23fe0b488fe956b 0x237a484c3d31211 0x1a40974ab78866 0x44416a406982d6) (w 0x2aee10982309573 0x2af62268445137d 0xb6255fc52f0989 0x112c4df4ac18bb6))) (q (q (w 0x87c3a14ac38886 0xb4a562ca2105a6 0x2af42ed8ac7843a 0x2b26178808f0e96) (w 0x86411b806d10f9 0x2b2438582730a62 0x1d24047874b157a 0x22a243ec2f10d0e)) (q (w 0x16742fe48a98baa 0x2b2e0dd82989593 0x1c2a566c02f0249 0x2ad643e8725156a) (w 0x1c2a567c1b50e15 0x103c3a54ad18352 0x2ad63a78ab515a7 0x9cc56ac0730475))))) (q (q (q (q (w 0x21f43928acf0e16 0x249455a487d8a52 0x21f403d893e924b 0x9cc13e843311be) (w 0x24943a486870cae 0x1d5455a816f0896 0x1d542a589108eab 0x182c56189250cae)) (q (w 0x1d563438749156a 0x2b0243ec10d0251 0x176c5624911843e 0x26fa492c111137e) (w 0x4a255ac5390a62 0x4bc03b8073124a 0x8da3aac7550e16 0xb44088811f156a))) (q (q (w 0xe442ba49258426 0x164414a43918af6 0x24943854ab585aa 0x1a1c0ad865714ae) (w 0xa423aac7550e92 0x249651c84b9031a 0x21ca561c90b0519 0x1ea439c1110bba)) (q (w 0x2b16094812d015a 0xc94567c44d07bd 0x2b6629d801695af 0x1dc256dc1a311c1) (w 0x1aca3b8c2370a72 0xb6c3b24add85b6 0x2b62570c73715bf 0x11242494ad98a66)))) (q (q (q (w 0x164432c897a95c7 0x63425c4ae58b3e 0x2b9e11b82310a52 0x1cec574c2db0ed1) (w 0x21cc572892095d7 0xb4408685f10022 0x74c4804ae5842a 0x21cc03b89209203)) (q (w 0x2bb616d873e9243 0xa82483c9070bd9 0x1dc2577c58b0b02 0x240449082310346) (w 0x44439821512e2 0x1bfc27f87b495e3 0x2bd64b0812e95e7 0x240443989210ee1))) (q (q (w 0x12c40ee818b0346 0x20cc0088659042a 0x23c3b04af7842a 0x1dc4419865895f3) (w 0x248410a801110e6 0xa7a419c901050e 0x5a14fc2a70b06 0x8da153c8730a62)) (q (w 0x2b0408682a70cb2 0x21cc10a8921002e 0x92c0f342a78022 0x21ce32c89268b07) (w 0x85449082d1021a 0x1bba490c2a70022 0x434529492785b6 0x2484008800b013e)))))) (q (q (q (q (q (w 0x1e9421d86de94a7 0xdf41b9817502ce 0x107435f4ac186f6 0x2bf61818ac115f7) (w 0x12dc17c824515dd 0x1e7418e843d13ea 0x23ec398842111c2 0x1d7c17382db0bd6)) (q (w 0x1dbc2e685e115fa 0x14243c684ff0b66 0x299a57fc7ab0c56 0x1ebc2ec8b018b7e) (w 0x784315856b15fe 0x1eac294809d03d6 0x89c11582150e92 0xdf41b984b50a7a))) (q (q (w 0x2c0e470873095ff 0x2c1e3ce8b0585b6 0x16fc3014b0992ce 0x2c2e1d683af0bb2) (w 0x259c3ce88451605 0x1e32586c5cd0b66 0x1e742098a6594ca 0x1e8406d86be961f)) (q (w 0xeb424983f502d2 0xa7c06a83ab0752 0x182c3af82dd0dbe 0xdf41b98b0d0f4a) (w 0x17342f0843306f6 0x4bc560899a961b 0x1e9421d8b118dbe 0x2c34173875f0c16)))) (q (q (q (w 0xdf41b985e10866 0x173431581c106f6 0xea42bd8b0b0f5e 0x2bfc37e850b075e) (w 0x14f41158227045a 0x14a41be8373096a 0x18aa57fc7490f56 0xdf429b8503113a)) (q (w 0x65414c8730913b 0x164c37e84ff0972 0x18ac27181d9093a 0x2c2e1d785c70756) (w 0xea458484910f49 0x14a42f084330456 0xeb44b687af0b9a 0x2bf43af4b0d875e))) (q (q (w 0x15ac3c685e1161a 0x1ebc2e68b0b0a12 0xeb41d78aff12da 0x89c11587a90a52) (w 0xdcc3d5889d0a7a 0x13cc583489d86fa 0x178257ec5150f1a 0x2c143ce84b707b6)) (q (w 0x173427787a9093e 0x1cc44e086fc95ff 0x1d7c17f82b30572 0xebc4b687af15fe) (w 0xa92583c7a9075a 0x2c4e1428b0d81ae 0x2b0435f83db0c1e 0x17342f083890606))))) (q (q (q (q (w 0x65c0e585bb0d26 0xd4444984b713ae 0x1ea424f84cf0a2e 0x1bf448c87af09de) (w 0x1b7c0b7899687b7 0x23c439882df0606 0xdf41b983db0a2a 0x15ac583874906f6)) (q (w 0x14a411582270a6e 0x299c2c7829887b7 0x2bfc3d785d90c1f 0x2bf437e89c10e62) (w 0x14a42b583db0ebe 0x14dc3d4822b113a 0x29962798a6487b7 0x2992583c2db0e61))) (q (q (w 0x14dc3ce87a90a52 0x2996115875f160a 0x178416f84331621 0x259c3ce88e10e62) (w 0x182c3d787a50b9a 0xf6c4868a650c0e 0xdcc1158227045a 0x2274294837b06fa)) (q (w 0x1b7c0b78496844f 0x89e11387168457 0x290a116c50b0c55 0x7e448643db8952) (w 0x7643a441f983fe 0xb6c3af41ff8f56 0x243c35f489d8c0e 0x186c08f80d7121b)))) (q (q (q (w 0x6340c881990462 0x12a30dc76f0d26 0x24042f486630036 0xa343d582f9017a) (w 0xe8432f861b1126 0x1bf4137876f0d26 0x10dc21a82db0ebe 0x9fc2e685e10872)) (q (w 0x1b7c11382d1021e 0x14dc3d4852905be 0xdcc1bd837d0e2e 0xd7402d86628097) (w 0x13f418c89010f1a 0x224c25c84bd0f56 0x243225ec3ab0752 0x8c41e4811f01b6))) (q (q (w 0x2fc25e818d0c36 0x43c02584a10b1a 0x211415282eb05a2 0x1bf4137822704fe) (w 0xdf416f86df0ad6 0x1e9421b843506e6 0x178416d875f0c16 0x1ea444e87af0b9a)) (q (w 0x14a41bd87170a6e 0x13c408f8ae68097 0x1eac17e82d1093e 0x1d2205fc1d90572) (w 0x1d7c36f80bf0096 0xdf41b982db05be 0xdec37e826f044e 0x70438b85370f52))))))))) (q (q (q (q (q (q (q (q (w 0x2fe279878c8097 0x74c0fe87ab06ba 0xb4408786630522 0x2384039879d0682) (w 0x1ea429483ab0752 0x46c16841fd8352 0x7f41ce800905d7 0xdec04d80930462)) (q (w 0x15ac29b826f0352 0x16bc2d981fe83fb 0x1cc2025c6fd0096 0x1c5c113804b03fa) (w 0x17243ff404b8dfa 0x1d7a0fec7a10f3a 0x7dc0fc8afd05fe 0xea42bd850b0f56))) (q (q (w 0x14a4025826f075e 0x1c5c29b87a90dfa 0x6a415a82908097 0x182c162899a83f3) (w 0x15ac10382db0ebe 0x63438b826f0096 0x220433141ff8dfa 0x7fc39882d1021e)) (q (w 0x15ac1048029073a 0x634118804b0126 0x89c37e871704de 0xea457e857a83ff) (w 0x198a1a0c26f075e 0x16440c582d9021e 0x10cc1e183e70b26 0x1ebc2e688df0b1a)))) (q (q (q (w 0xa2436f891900e6 0x1d7c478873105be 0x1e34279879d0682 0xc640ff857b0a2a) (w 0x224c0c68231096e 0xdf41d48373075e 0x16bc24f826f0a52 0x1ea411687ab09e2)) (q (w 0x1c5c1bd804b0a6e 0x7ba025c2270dfa 0x253c4c541ff832a 0xa2603d812e845b) (w 0x14f21a0c5370e2d 0xa621aec37d06e6 0xc7425b849d12b2 0x1cc3ce8a6f0f1a))) (q (q (w 0x11c0c6823111c2 0xea41d781f103da 0x18ac0e087a90756 0x6344708b0e873b) (w 0x27da1e4c3410787 0x12e425f84a10712 0x17b42f584210792 0x1dbc2b7839d05e6)) (q (w 0xdcc16e86df044e 0x178416d873106fa 0x1ea427f875f0b5a 0x12c1a0835d0b9a) (w 0xe263d5852906f6 0xbd41738b0b0e91 0x2c243d284970292 0xe242bd8257045e))))) (q (q (q (q (w 0xea41d683af0f56 0x1ea43af85e10866 0x14a41a0835d0b9a 0x8bc1e18892845f) (w 0x1ea429482db0e62 0x183a117c3410ebe 0x2c243d285d90c0a 0x6340ca87310cd2)) (q (w 0x7821c4c75f1126 0x23d431584b112da 0x8bc3d783890f56 0xeac04e83ad075e) (w 0x1ea40f582270a52 0x14f2117c04b0682 0x1ea21cec57b04e6 0xebc1ce43c39126))) (q (q (w 0xe761be83a906e6 0xf260c681951605 0x17344b3879d0786 0x7821e1c7a90f4a) (w 0x1cc42d489d515b6 0x7ac04e818d032a 0x62454a84e28843 0xeac04e83af03c2)) (q (w 0x12e20c4c62b03d6 0x6242e384e3093a 0xf0c3d5862b0842 0x14f42e689670f3a) (w 0x181c30587af0f4a 0x1ea427f822f073a 0xdf41b983af0682 0x12c11385290756)))) (q (q (q (w 0x178421984908313 0x8be1d483ad0b9a 0x1e9421b88e10f39 0x1ebc2e6822f0bc2) (w 0x224c398818d1232 0x8be3d487ab1382 0x1e921cec18d11c1 0xdcc4b3843f0456)) (q (w 0xdec1be83a9075a 0xeb4248422b8866 0x2b0418143c38752 0x191417082810d7e) (w 0xc7c18d807d0cbe 0xf2425c84bf0942 0x15ac178876f0742 0x12c27789d70ada))) (q (q (w 0x624284878d0a52 0xf0c3d2843b086a 0x1784219822b0f3a 0x624294856b0b9a) (w 0x1f448c87ae80fb 0x6242b587a9045e 0x198a03ec5290096 0xf9c0d181b5079e)) (q (w 0x1e7421985a9160a 0xb6c4aa85e10e62 0x12fc3c685850632 0x224c3d585090972) (w 0x17fc3d7422b89de 0x8be1d683af0b5a 0x1e3458284130f39 0xb86115818d0a12)))))) (q (q (q (q (q (w 0x1eac1c48aff0f5d 0x14a4115818d05c2 0x1d7c3d48189044e 0xd041ae804b00fa) (w 0x1f62d489cc8097 0x6261d583ad0459 0xaec113c5c9118d 0xb861398716845b)) (q (w 0x62418fc60b0af2 0xd0602583a9075e 0xeb4205841703f9 0x1d7c1a086bf0756) (w 0x1eac284899683fb 0x7f43a4847f0396 0x9fc51882a48683 0xd762d983ab075a))) (q (q (w 0xeb42c7859507f9 0xe2616082950756 0xbf40b3811b1569 0x1cc4160838901c6) (w 0x26c20287a106ba 0x7f43a4837b05c2 0x13c3c641fd8ebe 0x266a170c1f10a12)) (q (w 0x7f623f834103fa 0xebc0fe831f0f49 0x7f63af804b0752 0x24d218fc1a911e1) (w 0x6741194341857e 0x26c04986630ee6 0x6ac56a435d8d2e 0x15e430589968713)))) (q (q (q (w 0x7f437e851504f2 0x12c1d483af0ebe 0xf0e0e5829e83fb 0x1eac37e874905ce) (w 0x142428a818901aa 0x265c4c5899b07ea 0x11fc0fe83ab075a 0xa640e589d28313)) (q (w 0x1d242c787ab0793 0x17644b68a671602 0x1c5a210c3ad075e 0x15c421086fd04de) (w 0x5f2210c4ef04ae 0x43c14881290586 0x8ec48a807306ba 0x1c5c36f81a9160a))) (q (q (w 0x24c1be837305ba 0xbc4025837b0136 0xd763d7842108fe 0x31409480fd0599) (w 0xa6408782910b2a 0x8ec11980730ee6 0x12f634b809b0126 0x43c543822905b1)) (q (w 0x12f40d181b50cc6 0x3f41148124897b 0xf3c08780c505b2 0xa540da82cd0cc6) (w 0x24542d48b0515b6 0x176436f896d097a 0xdcc1d782dd0e2e 0xbc41bd837d075a))))) (q (q (q (q (w 0x54e0a9861c8a7b 0x1ebc210835d0a79 0x7f4025847f0312 0x8bc30287ae8313) (w 0x123c096422f8b5a 0x88c1148579024a 0x198c08782d906bb 0xa540da81a30b22)) (q (w 0x12c1d483af0522 0xea41d7835c8843 0x198c08782d10096 0x29821aec1b50346) (w 0xeac1d682b107e6 0x70417081e2891f 0x1cc11d8257091e 0xb5416985f10ee6))) (q (q (w 0x163c2c885951442 0x26c049835d0532 0x13bc0258697013a 0xadc35f82b50dfa) (w 0xb7438b86df0842 0x7f41bd837d06e6 0x200204dc1890f4a 0x119c28a82c307d6)) (q (w 0x186412c86650dfa 0x17ac28d8241102a 0x15e430287af0bda 0xe841d483af04ae) (w 0x8bc025876f0d26 0x283437e409d8f4a 0x223c0a886bf0586 0x1a4c1d082f9102a)))) (q (q (q (w 0x55a0a8c2f50ede 0x54404082451422 0x186431b866508ce 0x17b42f5851b0c22) (w 0x54617a876f0742 0x163c3d583c90df9 0x15e45338b0104de 0x5443d786050bb2)) (q (w 0x12c1d483af013a 0x1b7c210822f09de 0x1e941be837b06e6 0x2c044a486fc813b) (w 0x1afc30285d90586 0x4c40a587af053e 0x18fc12d41318266 0x27dc14f86110396))) (q (q (w 0x17b42f581390a36 0x95c2bc86050f5e 0x21c03f813105ea 0xe841d483af013a) (w 0x1084117804b0ede 0xdf41bd83730dbe 0x118c2f6407f8f4a 0x95c2bc86050f5e)) (q (w 0xea41d7813105ea 0x2bec3c640878096 0x151a04ec5150586 0xfd433680d50786) (w 0x27437e8259011a 0x17ac23082410f42 0x15e430287af0bda 0xea41d683af04ae))))))) (q (q (q (q (q (q (w 0x12c34983ab0742 0x1b7c210808706de 0xdf41bd837305ba 0x1e94117809b0e92) (w 0x13b2043c1fd0312 0x1eac2e2808d935a 0x35414f81c10396 0xeac1d683af07ea)) (q (w 0x1ebc30283fa8263 0x4c43d084610267 0x2763a4809d0dfa 0x52404e88fb0265) (w 0x1b7c210808705ea 0x7f4117809b05ba 0x1e941be837b06e6 0x14b403f40878312))) (q (q (w 0x233c3d485e1010e 0x62404d874905ba 0x15c424b407f83fa 0xeb416684bd02d2) (w 0x21e210804b0752 0x142c28a80bf0f55 0xa643ce8591010e 0x233c3d482f1160a)) (q (w 0x8ac0c685df0866 0x1b7c46787a90bbe 0x6243d2809b05ba 0xdf41bd837303fa) (w 0x1ebc3028918810f 0x18142ff409d8b9a 0xeb41d782e70f5e 0x21c04e807e817f)))) (q (q (q (w 0x26c3a480bf0e2e 0x2c1c0fe81890f4a 0x187c313407f83fa 0xadc14a408780a2) (w 0x9cc4b6860c8137 0x2761d683af0e2e 0x25aa099c0e1055d 0x7b20a5c3ad075e)) (q (w 0x1eac0e584f9146a 0x1bf412b858f0b7e 0x1cc40a5874904de 0x9cc3af860d05b6) (w 0xebc2bb8573013a 0x1c5c03f804b0752 0x1d2405f8130813b 0xeac1d683f501d2))) (q (q (w 0x2b8c200879c817f 0xdcc16e86df02d2 0xdec1be83a9075a 0x9bc37e41318ebe) (w 0x4c43d08717017e 0x15dc04e860b0ebe 0xea4025807f0ae6 0x167c1fe409d875e)) (q (w 0xd640168064817f 0x9bc20e878d1082 0x1fc2bb83ab0126 0x1afc02583a9075e) (w 0x782025c717013a 0xf3c18a407f830e 0x2760d381bb0127 0xaa2098c1951585))))) (q (q (q (q (w 0x4b20a5c2ab1516 0x59c487415180e6 0x7f62e488c28313 0xa32115c16d025d) (w 0x176c55440cd819a 0x11344d9822f895e 0xb7c36a870d088a 0xa3621685a284b7)) (q (w 0xabe28683491131 0x6ac104802d07c1 0xd7618c83e085c3 0xdbe16f82db0da9) (w 0xcd60dc83350999 0xcd21b9c33307c1 0xb6c38643358a76 0xdf603b8af486f7))) (q (q (w 0x29aa1d0c88d07ed 0x1f721d4c05b0652 0x12c04f43ab8096 0xeb60258884813f) (w 0x195a1d7c04b0fdd 0x12c44443c98096 0x1086025865887f7 0x267a216c04b0eb1)) (q (w 0x12c00b44638096 0x119e0258970802f 0x2672247c04b11b1 0x12c4cc44bd8096) (w 0x5602580148a7b 0x9ea006c04b0019 0x12c325427b8096 0x15ae0258a568a8f)))) (q (q (q (w 0x258a2b7c04b1465 0x12c52c45718096 0x1846025862e8c1f 0x1dc230dc04b15c9) (w 0x12c56c461f8096 0x18be025883e8c57 0x2bda31bc04b15e1 0x12c419463f8096)) (q (w 0xa9e02582a68c8b 0x2482325c04b10e5 0x12c52946578096 0x6b425487e88097) (w 0x197e49e86ec8cb3 0xeb2331c43307c1 0xc64331466584da 0x19b620a87b28cd3))) (q (q (w 0x17ec23b8553013d 0x1141fc46938bfa 0x16b447246978082 0x1bf600b86668d7f) (w 0xf2c38bc5d90b45 0xb6c3b487630952 0x16c42d786bf0b56 0x96c1f047318b4a)) (q (w 0x65427f84bb0632 0x1cc416d87670ed2 0x1bca2c0c5810b5e 0x16062c0873185b6) (w 0x1d2616d84110ec1 0x27822c0cadf0b02 0xb6c3b487630a9e 0x16c42d785810d7e)))))) (q (q (q (q (q (w 0xdce22683728b03 0x1b623acc5ad11d9 0x1d7e00a8017001a 0x1dbe303854f1091) (w 0xc423b8c7f10e41 0xe143b9c015002e 0x32198c3370662 0x1dbc3a6478d86e6)) (q (w 0x1dbe3b785808e9b 0x1d642d985810eaa 0x1fc44af856a8f3b 0x1d4c3908607154a) (w 0x16042d685ab0f3a 0x1e763ac85b30b5e 0x16cc16f876f0da5 0x1ba23b7c79d0eb2))) (q (q (w 0x1e743b787a185be 0x1d663ac85d90b5e 0x5400680170031 0x5400b86f68edf) (w 0x9c41d6479d801a 0x2a3c49487228f4b 0x1f0424a84690f53 0xc0a3d5c5ad0b62)) (q (w 0x5bc35587230f4a 0x16b43ac85810c16 0x1e962d682df0dd6 0x5bc22488d30f55) (w 0x16b416f86eb0c16 0x261c43287aa8f5f 0x23c16f86eb02de 0x1e9430587af0f72)))) (q (q (q (w 0x1d642c082f10b5a 0x21dc3a687be8f4b 0x1e942d885af0c12 0x1e942ec85810eb2) (w 0x1a622680688b03 0xaaa3a6c3cb15ad 0x7642d587598572 0x1afc2c088a10f4b)) (q (w 0x2b40be47ab9196 0x5f6094812d027e 0x323d7c1110edd 0x17d425889cb0752) (w 0xfcc27489a708ea 0xd2428684eb0d2e 0x7641e582af13fe 0xea629f8a7c855f))) (q (q (w 0x153c272825b10cd 0x1da439f81d90a16 0x16ac2d785b305b6 0x1d623eec7ab0b02) (w 0x1e942c0475983b2 0x1d563aa86d28f4b 0x16cc3ee82df0f4a 0x16bc2d887be8f4b)) (q (w 0xae453b860e8fd3 0x1d4c2d5860f8f42 0x16bc2c087dd0b66 0xb6c3b047a58f4a) (w 0x1d263d287488fbb 0x153c275866d0f25 0x1f143dd874f03b2 0x1e943d585810e92))))) (q (q (q (q (w 0x13ae2d985b10b5e 0x16ac3ac84110e95 0x13ac2d987a50b02 0x10443ac874e8823) (w 0x13ac2d985810b56 0x3c00386d88823 0x104430787528cdb 0x16ac2d785b309d6)) (q (w 0xb6c3b144118b02 0x822307c5b109d7 0xb840598313033a 0x27c1d5826d15c6) (w 0x180c224855b09ba 0x7644c080ed01de 0x11bc3ff83cb055e 0xf62157c3cb0d2e))) (q (q (w 0x156c1d582db0cca 0xabc3ee846f0c06 0x183c4af836f06f6 0x16b42d588e50bb2) (w 0x2bb2157c4110b02 0x2ba2157c2af0b66 0xabe15782e18b5e 0x25ba26ec41713d5)) (q (w 0x2a8c2b883af04ee 0x1b4c13587da84ef 0x18243ac82df0e16 0x1eac2d985810b56) (w 0x9da1d7c2af0822 0x1d4c15c865d0cda 0x16cc3d583af0fd2 0x160420882af0b5e)))) (q (q (q (w 0x11d42fe42778b56 0xebe47c83ac855f 0x27a208c1650215 0x17c208455b80be) (w 0x7760ee84e88823 0xdc21d7c5d9075d 0x26321b8c27502ca 0x5c34a4571891a)) (q (w 0x27a2c0c00d002a 0x5435c460f82ca 0x175c23a85f88cbb 0x19b62858a488ccb) (w 0x1a5e0b8815f013d 0x1d2619b81b9122d 0x27a3acc5d91441 0x175c157447788ee))) (q (q (w 0x1e9619b83e4855f 0x3a42d58ab10d7d 0x1b2c2d887c11196 0x2a0235fc5ad04ee) (w 0x16943d247ab84ee 0x14c0b281028f4b 0x1d6439583ad0fb7 0xdbc1bd864512be)) (q (w 0x1cfc074873f0bb2 0x16c42d682db0ec6 0x1eae3d586bf0b66 0x1fbe221844b0f39) (w 0x197600680170cb9 0x1b02037c06f025d 0x15ac24783d900d2 0x197408686b9075a)))))))) (q (q (q (q (q (q (q (w 0x24a43ac886912be 0x176433582d50c6e 0xbc416f86ad0d62 0x16cc2d682770d6a) (w 0x118a034c7ab0d7e 0xb7c371871b02ce 0x18dc2d588c68c6f 0x16c43d582bb1256)) (q (w 0xb7c3aa406980d2 0x1a603487ab0b66 0x31223bc4770bf9 0x1a41704637821e) (w 0xb8415d88c685c3 0x1d4c13b86c90b56 0x1a43f485af0b66 0x1bac2db86e280d3))) (q (q (w 0x77625881dc84ef 0xf4c07683a10189 0xa5c0d78a7885c3 0x77c15843a18b52) (w 0x1fe404f46bf8b8e 0x171c15547ab8d7e 0x20ce15e87e983b2 0x1c2241fc2db0e21)) (q (w 0x1cc34d484185b6 0x219616e86d09093 0x1c6a439c5cd0bd5 0x1b9243bc6f7036a) (w 0xb7433d488185ba 0x22262d4809a910b 0x68c447c1b50031 0xb4c12781e29133)))) (q (q (q (w 0x61c169489d8562 0xb5c04f41878562 0x156a16bc00f021e 0x61c44e455b807e) (w 0x22760ac8124830f 0x291a450c2190a4d 0xb4c15588c3849e 0x234e210823a9197)) (q (w 0x231e2e482b7118d 0x26e49583fb0135 0x13521fdc6e10e32 0x183a2f2c5850bca) (w 0xb6c39a460f82b2 0x1dde18a877691b3 0xab2476c7dd0e65 0x6044e548f18b1e))) (q (q (w 0x26423d83f691eb 0x61c0f1859f0bba 0x78e32b85c90562 0x1ce447cc5a51525) (w 0x70426b849f121b 0xf2c1a1834d0562 0x243e26785c9101e 0x243c48ac4050e69)) (q (w 0x1bbc27c840f0e66 0x2452487c2b705b6 0xadc16d890f01d2 0x245e28789c6921f) (w 0x78e07481e306f5 0x78c48cc4050ec5 0x1c9c16f84cf0daa 0x1f420f1c90f056e))))) (q (q (q (q (w 0x1b82487c1e3044e 0x101446c492185ba 0x78c4878935044e 0xcac287835891b3) (w 0x78c1138918921f 0x164446541e391b2 0x133c46cc2950b1e 0x1d9416d8737056e)) (q (w 0x43444e41e383c6 0x1cc3ed809f113b 0x210431f8711000e 0x171c07482e10d7e) (w 0x78c16d873b0e6a 0x18fe1b786d085c3 0xb8616e840505c2 0x89c15b89350fa1))) (q (q (w 0x1ba2170c2e1056e 0x103c3b047db85ba 0x1d6a4a7c2e11293 0x246452689558832) (w 0xb840f1894f0ed2 0xab24a7cae105c3 0x68c00c895981c2 0xadc38e8291036a)) (q (w 0xb843e2894f0b8e 0xefc1b041e383c6 0x253e070810685c3 0xb824b1c861108d) (w 0xfc08342e18a2a 0x9ec44b896292d7 0x78a4b1c0630a2a 0x7f40f148339066)))) (q (q (q (w 0x2974020896292db 0x1f54031894f020e 0xd3c0f182bd0fa2 0xf920f1c83312da) (w 0x1040cf8a7b0622 0x16a40838297153a 0x6c40498a789067 0xfc2d48297033e)) (q (w 0x277a049c06300ae 0xf924a7c32f0372 0x18da4b1ca790066 0x96400f463787a6) (w 0x18cc50986298c52 0xc2c22f80dd0c62 0x222c01c83a70a8a 0x1f5c57784d7050a))) (q (q (w 0xb9c0e587ed0786 0x167c062445f89f2 0x12ea4b6c10f1442 0x18a400249718642) (w 0x151406e86310c66 0x1f5c14182850272 0x72c3f68aaf0786 0x2bbc498413985ce)) (q (w 0x72c27c8aaf0786 0x138c0c08a048c53 0xb6c392463189d2 0x24c607186368c67) (w 0xcf24c3c45d1415 0xcc41f3498b8062 0xe401d829e932f 0x5360a681529333)))))) (q (q (q (q (q (w 0x10820a9c1cb11b5 0x8ec2c78595114a 0x22960da80730532 0x253a46dc1e315a5) (w 0x6c34d494f80b2 0x1c6405e80d30c8a 0x211449888dd0386 0x1ccc3da87b7143e)) (q (w 0x3dc1f5845f0eea 0x232069c2e71332 0x222c2f584590a7e 0xa7c15181c10b0e) (w 0x14141ed408d8b8a 0x1edc3c785c50692 0xb9c20784190e66 0xa7e07b83eb08be))) (q (q (w 0x236c14f840f01a5 0x91415040d3924e 0x34e06987d0848b 0x5260a4825905e9) (w 0xa7e0d381bb0db1 0x2321edc1b50531 0xd244a3808d81aa 0xa640d38a008c8b)) (q (w 0x169c49888cf108b 0x266e22f87b69117 0x17ac25d851b1509 0x162c14182851216) (w 0x233c38c451b8b0e 0x191420c878e8b0f 0x103c4cd88fb08b2 0xfac46d82e701ee)))) (q (q (q (w 0x25c60cb89709217 0x195c33980071149 0x14a422c86ed1262 0x1bfc2e6896711f6) (w 0x34c46d82e71216 0x103c37040d38fa2 0x218a069c2dd01a6 0xd0c51848a58396)) (q (w 0x72c27c84d90fee 0x34e069894891b7 0x242e0878a970029 0x117a4cdc32f0999) (w 0xe0222fc2e70c52 0xa9c49888e1036a 0xb74369870b157a 0xf8c1f283930d0e))) (q (q (w 0xa9e1e587250b52 0x19141c0c4190e59 0xb9c39d88fb08b2 0x1c824cec0f708be) (w 0x2324cfc6d915b6 0xcc4cf88550692 0xb9c49888e112c6 0x2361e585a907ca)) (q (w 0x2324cfc1b511c1 0x23644580f708be 0x1b3c467896311c1 0x114c37484230c8a) (w 0xf8c1f28393011a 0xb9c1e5899d0b52 0xa9c16e80f708be 0xa8c51388fa811b))))) (q (q (q (q (w 0xb6c0f1808c854f 0x233c376408d81a6 0x19cc56d86ec88bf 0xf9449888e10066) (w 0x1bbc16e85a90d9a 0xb6c06983cb011a 0x21b643686e2811b 0x1b4c14c89770e15)) (q (w 0x222e39285a905ba 0x242a4bbc9870e69 0x11143ce899d8bb6 0x21dc1e783e3089a) (w 0x16a438d88e10346 0x173416e886c90ef 0x25dc173898710ee 0x78c16d808d1116))) (q (q (w 0x864006408d81a6 0xf3c18a82d306e6 0x21b630d859f079a 0x21de03980330471) (w 0x186e498861b0e55 0x1db430d852910ed 0x1134222837b0bc2 0xf2c1f183e50866)) (q (w 0x864088878c90ef 0xdec16982d50c36 0x173430dc8770b22 0x86410e87d88f1b) (w 0x176c14c82d30066 0x113422289b31262 0x1c9c2d483e307ca 0x246434583cb0f1a)))) (q (q (q (w 0xdfa3c6c08d01a6 0x234416c8183036a 0x10a4213870d11c2 0xf8c1f2839308a6) (w 0x1c9c2d4868b0796 0x1e3448c86d505be 0x1e1a046c08d01a6 0xc6425f40d3920e)) (q (w 0x13e4314813885b3 0x223c14c413985ce 0x1f14322894c884f 0x1e8c3be86a10272) (w 0xb9c47d845901ee 0x1f6651080188f1b 0x1d3c3c689330f65 0x1ecc3b2870303c6))) (q (q (w 0x23456f478d811a 0x222e4cf8a7890ef 0x16a4470886d12c5 0x242c2ed876e911f) (w 0xf8c1928019088a 0x21b444781b507ca 0x1a8c372865711c2 0x4e43e289fd0b52)) (q (w 0x3dc3d1877d0d42 0x1cdc38182dd0e3a 0x1d3c3b2878d10ee 0x2aea046c1e3011a) (w 0xe942f7425f84be 0xb0c43c43a5874e 0x1ce427e851a8f1b 0x13c446a451b8e5a))))))) (q (q (q (q (q (q (w 0x18ce161863290ef 0x8ea43cc2c314a9 0x223e03981ab105e 0x1c943198ad10521) (w 0x6a438d463385b6 0x27a46ac2c30522 0x1c62208c41114ba 0x1d8416d873310f2)) (q (w 0xe82483c08d081e 0x20cc1e782970362 0x25dc39240938126 0x66c25b43a185b6) (w 0xa0c142851b0a3a 0x116c15385eb0b16 0xcb439684fd1412 0x1e9401a87390632))) (q (q (w 0x6c02b81ab00e6 0x210449886570e22 0x1a0c34283cb03d6 0x1b442e6872f0e52) (w 0xb6c39282e705ba 0xe840f18907011a 0xb0c49a419b83c6 0x241c046819b03c7)) (q (w 0xb7c30d86d48337 0x1c9c20287630b9a 0x241c0f1819b120e 0x74c104419b811a) (w 0x295438e41e3833a 0xa9e16d87370586 0x163452284d10bd5 0x2321d0c27f05ce)))) (q (q (q (w 0x2360cd8765054e 0xe843c383ed11f5 0xf920cdc5cd05ce 0x27619588e1013a) (w 0x2343e3840f0f71 0x17742ed89968743 0x23447243ed8b3e 0x11144ce8a8e89a3)) (q (w 0xf3c53683e50726 0x238432b81b50d02 0x16a416e86eb0e46 0xe84268873d0a37) (w 0x27c2046c08d0ed6 0x250436043a185e6 0x116c2f644d18836 0x9d4316445b8ba6))) (q (q (w 0xad414a45d3875a 0x18b604689408c37 0x17823c3c52d0bc1 0x14040f948338a56) (w 0x3b41fb4907809e 0x14dc2be491987a6 0x178c178862c9267 0x25de018833a8c5b)) (q (w 0x242a4c3c8cf0e39 0x31403b859f07aa 0x316087817d150e 0xa520bec1a710fd) (w 0x19ca43fc0e111e2 0x23c637681b50346 0x6a40cf81af0cdd 0xc3c26948f191e2))))) (q (q (q (q (w 0x295438f49978616 0x20a628a8828933b 0x295438949a7869e 0x6160c28316935b) (w 0x42a040c08102ad 0x5a4085415780ba 0x242c2ed8014938f 0x274e221844b1217)) (q (w 0x1dc16a85dd1215 0x275e08789d3150e 0x195c14c81b50db2 0x278602781f093bf) (w 0x27ae08789d30251 0x4a4039810f0e21 0x12da4f8c657025e 0x1082500c309061e))) (q (q (w 0x187c0928a05821a 0x26d4388821900e6 0x27c4221844b13a6 0xb74368865702d2) (w 0x277c3904a0b8d0a 0x1dc48549df8dd2 0x23c44e98a11950e 0x274e36686ed0532)) (q (w 0x23c422183d51319 0xf56366829913a6 0x22f24e9c0530171 0x57400380330842) (w 0x3437e433f867e 0x18f40e646fd802a 0x27d42518aef0cc2 0x1f9438841cd896e)))) (q (q (q (w 0x10f43c344a38bba 0x18f646786b0887b 0xe823c3c44b1369 0x171c15b8291031a) (w 0x1e1e3c389f08743 0x19ce09780730ce5 0x7e635981f90d61 0x27d6148887f11e1)) (q (w 0x5a433589290f0d 0xaf44fa86d10e12 0x271a3c3c1eb03f2 0x23c414849c780c6) (w 0x164415682d50182 0x7ac15a82950b1e 0xa8e50982a2943f 0x3be02080ef013d))) (q (q (w 0x1fa1eec58907b9 0xe5c4c5407f849e 0x7762e381dc849f 0x5f22c4c5c10cc9) (w 0x11fc268417d8b4e 0x19962e4891889a3 0x196238bc5c30e2d 0xb0c54e46598a06)) (q (w 0xb8603082e09233 0x21fa3c6c5a70f19 0x1a4474487f856e 0x54e2de815291d3) (w 0x17922dec4f51149 0xb0c4ce457f8afe 0x229615b82908bcb 0x1a4a4c5c657153d)))))) (q (q (q (q (q (w 0xc3c44f46938b86 0x24e1618092913f 0x96a0cdc5b70335 0x16dc314425b85b6) (w 0x18a62dc86448b6f 0x34a322c0911519 0x16ec2de40d380d2 0x24e2d480928b7b)) (q (w 0x19122ddc5bb11b5 0x3b431b464586ee 0x3400b89ca8c6f 0x26760d4829891b7) (w 0x1fa2513c10f0db1 0x1cc3a14a31856a 0x7641584a33825e 0x7ac46c4a438b8e))) (q (q (w 0x7e435748d9899e 0xec26b41f991b2 0x18c4d3403b807a 0x104c46387010f22) (w 0x16b431684cf0802 0xb5a0fcc1f911b2 0xeb443486b902da 0xa442c881b50ff2)) (q (w 0x1ab43588657052a 0x29dc2d6862d05ba 0x1b6216bc6c90b8e 0x1004371470193d6) (w 0x269e200871a91b3 0x27ac0da84010ded 0x5a414889a70cae 0x89c2d6862d11b2)))) (q (q (q (w 0x242a16bc2d705ba 0x31446cc44d088a 0x24a4335865c818b 0x110c225800c948b) (w 0x29260198310948f 0x2afa19bc33707c1 0x14e44ee4a538956 0x93c1f049dd876e)) (q (w 0x295e29c857c94ab 0x130a52cc5dd0661 0x16845364a658a6a 0x61c3fc80f294cf) (w 0x283a079c59f079e 0xd6405980650056 0xb32059c32b06be 0x195c5194a0f8352))) (q (q (w 0x23fe369816911fe 0x277429c833f025d 0x1ac43568a4500ee 0xadc0fc82d6867f) (w 0xb5e143833f03f3 0x1c6437082b70135 0x26e16e82d70d82 0x1ad416bc8ff0e15)) (q (w 0x26e17382dd0136 0x1c24368816913e1 0x27c616d88ff85ba 0x26e178809b1506) (w 0x1ae2519c2db0e71 0x1dc4ee8a870652 0x1ac43568a450cae 0x18c42b4a6b85ba))))) (q (q (q (q (w 0x2bcc51887b694df 0xa1c0fc4a3189e2 0xb5e17382d683f3 0xb5c15b81f907f5) (w 0x27c404d8a6b05ba 0x1b0204dc09b14d6 0x178c178808d0c5a 0x291435842d78b5a)) (q (w 0x26c16e86ad0896 0x27c60fc83fb85ae 0xb6c535c7871415 0xb5c4f882dd1082) (w 0x24a44df49f187f6 0x1b4c221844b0e16 0x26c4f882e705ba 0xe84465409b85ae))) (q (q (w 0x1e1c4fa858f0b22 0xadc51882dd052a 0x1ed41fd82d7050e 0x23b4173809b0e96) (w 0xdd204dc2f10136 0x2a1c19f832910e2 0x291403b844b13ba 0xca635686b10cae)) (q (w 0xcfe00780070d71 0xca616e832905ad 0x29ac42041f983f2 0xb7419482d703f2) (w 0x14542bd41f985b6 0x6d451086b88653 0xa542c886570522 0xb7435986b10d5a)))) (q (q (q (w 0xbc40f582cd05b6 0x1ac40d48a508743 0x1974219898c87f7 0x15dc29485310bc2) (w 0x104c35d83bb0a2a 0x9bc0d482990b2a 0x17ac35884590a7e 0x1abc35983fb11f6)) (q (w 0x16b416e86ad0b9a 0xe8616b83a105b6 0x17844df85291141 0x110c22585930b22) (w 0x6d409782990866 0x195c4f5874300e6 0x17ac38587250a7e 0x1b4c2e682db02d2))) (w 0x1fdc2dd0b5a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(6,128657491853445),(9,1794195),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(15,468400752277372933),(27,1582191373794627758048966672064521),(29,531481937547378695),(37,783715956098834576),(40,9740205143287027277828),(50,756688309946753156),(51,900812294115631236),(52,974901),(55,990904628702060689),(62,117110941868213),(63,100067035119783),(64,87046200998802779254521880),(66,125906430894253),(67,1582206226354241226135316910358532),(70,1144037463540572278),(71,121501739647029),(73,959376683940782233),(75,1013431976714641568),(77,8412670130555909038104),(78,9003042549396407754886),(79,95668115996806),(89,70126147105811485945036952),(95,9261373532570748764310),(98,67707705076180880800809107),(102,382835108740366361),(104,1044961020786090153),(105,609131486839415916753567801397),(110,10256777031044749778962),(111,986375739904565395),(119,968374536876777616),(120,819742003801809042),(121,4990042279601772811935676493963416),(122,963870386419851410),(152,3984965149811403989012),(153,9076626847212990832787),(154,292768063391211537),(156,21103888012457994960991766700489900038),(164,725115278295638033),(165,828762947891454104),(166,123616244075262640916799494),(168,990887036314665093),(169,3800484190580187258921),(170,1582186419313723367543556622385158),(171,828755250907390097),(190,1062977070777671843),(191,29620711947609596695445539),(194,1022407834921386116),(195,9224480048819228442774),(196,869289847180992665),(205,4685936913316963606581),(230,9866295829585907323077916081015823115552981106728),(231,70124191579785292424700040),(238,1044962120432017571),(240,819750800968704162),(241,70126220726139199461548168),(242,1035927981128999074),(243,1035927981531660455),(244,1035927981531652258),(252,68916593961749672310087704),(254,118209782292633),(255,3837377660033761067016),(258,455615133428830169469295992983),(275,118209849516185),(277,1013430872974696588),(278,118210453495961),(279,15772475565),(290,4353931535042644164655),(294,1076457628526428294),(295,125357748953229),(301,1040453024253214773),(303,788225053888381068),(306,8560158545546373832840),(315,1144031963566235676),(317,97318121750662),(320,454892702174224403),(324,66498447125093785481117828),(326,9076897086833958805714),(335,8486533697737938059366),(337,973056536625236998775969464324),(339,1008899235531980865),(343,1153061708849963223),(363,1008922873286893592),(364,887268507200036900),(368,110514207531153),(373,981878187859607698),(380,33551602663466231138893870),(387,1153027619828375712),(392,887298196832829572),(393,109412279795844),(394,950348591616016516),(395,1022406185653944452),(399,106115020202153),(401,11953868503918762827780),(404,9445804936813304217769),(408,1053968221517553861),(410,1044961021390069893),(411,125908847075461),(412,1026937276964864197),(413,954875284611965060),(414,1026932878649892996),(415,89070643503128),(416,117110941851817),(419,179226167279687),(421,14362935495),(422,15436677319),(423,15436792007),(430,14765695045),(439,12886179893),(440,905318643394617489),(441,117111746961541),(442,923326993851793540),(445,12886310965),(446,7563957798874498990237),(447,986377388634980484),(448,109963243167796),(450,128657491853447),(452,8707655931444424056965),(456,1153052362061488304),(462,14295670821),(464,524941588390175904478664310808),(466,8523472958),(468,140754603130991),(469,1013405584475791494),(470,1125995025135698054),(471,9408830364628185981062),(481,463904850170945558),(483,4501537032622934736915),(484,106114751643782),(488,1148552060566462679),(490,73752777031224183308484636),(492,53199119357142800555049013),(493,134152566710405),(494,445906946349367316),(496,14765695172),(500,117110337872036),(502,1130537662258315477),(506,122060220711062),(509,68008792657286287692644406),(520,60755311621166898237997190),(528,97318390186118),(531,73752739953084052718895200),(534,1148524018590261382),(542,67076987985997),(552,1153052361323290800),(555,1099004218328064201),(557,572022030372397118),(559,125906229461032),(561,7121267466302190198918),(563,7121240444705097097350),(571,633902378359595173930526179462),(572,1008928926708973726),(573,1144037465621479582),(574,1144036915530088606),(582,1810651),(583,869292046472691846),(593,609140252142318296232056881204),(606,119860459053203),(611,8707903660212067082409),(614,1062977070777794724),(616,14228324449),(622,14228717593),(627,1071984270166769830),(629,117660629778485),(633,486445391383535689),(643,8634089657919538003996),(653,1144031415488200769),(654,499958389490360388),(670,121510330343571),(675,8523265057397478129798),(678,8781695141208057897161),(683,117660629770304),(684,9445881521099734081711),(685,905319193217540233),(686,1144045712696983726),(693,869290396399935622),(695,77378373727306169065906310),(696,122060489244829),(703,4686026994657910317094),(704,1053967671761666148),(705,1035927981732987047),(707,125908309942356),(708,1153061708313092311),(731,4685936913316762279977),(733,8191322703126977765417),(734,495452590638030889),(745,9224434981485598187654),(754,1026920232185438308),(759,69826371108926),(760,16778633379),(767,140754603065566),(768,995415378645057565),(775,783714856385847430),(776,797232802361991302),(777,8781690607368437842089),(778,14647012050793696116740),(779,1582191373794443236556237485244420),(780,14794766178158820032578),(781,134152700993705),(782,15089787958356128956422),(783,65893098789592479042961548),(784,3318025),(785,109964048375872),(786,14462598659850004201478),(787,14610172612439680614406),(788,69823657405497991206780983),(789,1067479020399337635),(790,1008876143438897217),(791,869292046204256390),(792,609136625549358428175966994597),(793,819748051182166070),(794,3350807),(795,118209782194323),(797,108312365498509),(798,125906229329944),(799,105565197139996),(801,990887036516016261),(802,619032891349254385142416416901),(804,89070240825423),(805,7563944286425543966854),(806,3219781),(807,3252549),(809,3252551),(811,11611168925),(812,1099005318040756393),(813,14610298737421724516418),(814,1053962173263577112),(815,1026915284315185189),(816,14499618272979467206722),(817,14295793757),(818,122060220588179),(819,900808995714924616),(820,14294949957),(821,1794205),(822,9445804952208480247977),(823,94568872820868),(824,1044961020786090148),(825,544745909526101333544931573800),(829,729668911339962396),(832,1144003375592931454),(839,126456052408487),(841,77380661420831975677231238),(842,1026909785281298532),(843,869290396399902854),(845,954852191243370580),(860,729666712316706840),(863,127005875363990),(876,1035916984536039526),(879,1053962173263609884),(891,963859390498111574),(894,1053962173263970376),(896,569520426531931369959280640102),(904,810737003167514676),(907,1148552060566388919),(917,864780198695960640),(920,105564390989864),(929,819744202422255670),(932,8707894651364685750405),(934,9002979499001893167261),(938,106115086336028),(940,17114046611),(943,1053968771273293926),(950,8043699256026075586624),(951,1053965472738410592),(952,1153047961397362790),(953,8634058123378244501636),(955,73752592523240602730545284),(957,1053962173800874068),(959,8043735291420164317268),(961,986377389238960260),(964,8412471988114417819676),(966,125906229469337),(974,1053962173935091798),(976,126454307012661),(978,125908377288837),(980,139652608131198),(981,75566386945921430771073158),(983,8634085144973324542048),(999,1031445275242807497),(1000,15034138836),(1001,14362542177),(1002,15034138824),(1003,4058752127206357917737),(1004,9224380932242285822048),(1005,126454307012673),(1006,116561118134325),(1007,77379812740001846789742768),(1008,2150158270771006118228631549427716),(1009,1026915284316102803),(1010,9224480056518695936147),(1011,1153027619627073705),(1012,127005942538409),(1013,1044961022799421613),(1014,463904850171019305),(1015,8634089657922625970262),(1016,140750441783456),(1017,16846069956),(1018,14698127507),(1019,4058752127205888016406),(1020,16778518685),(1021,109963242963009),(1022,134155184283795),(1023,1108007568553976006),(1024,14362935448),(1025,1941739),(1026,137450363265171),(1027,35667370430758769427669033),(1028,1108007568553975958),(1029,1004372544080232558),(1030,100065961246871),(1031,1108003720128938134),(1032,1099002018432434333),(1033,134154714497093),(1034,2150158270771006118235229424582662),(1035,1004422574141300882),(1036,9445804950007913652393),(1037,8449514108801221181593),(1038,833265447134036008),(1039,1049449226176331828),(1040,8412440461270913384512),(1041,117108324352147),(1042,1099003118413848772),(1043,56631627382820),(1044,1013420430365892744),(1045,833258850064269364),(1046,69218419556783805007446152),(1047,11879653440),(1048,8707908161613006905520),(1049,67077390770268),(1050,15235457220),(1051,125909316837572),(1052,1013416029299327112),(1053,134155184333013),(1054,1098979476296245411),(1055,810737003167514689),(1056,12081004609),(1057,869295345141883030),(1058,1099004215307894930),(1059,70125113858429536483459204),(1060,64079451742694310860136532),(1061,30240126828564),(1062,8560320698775009566884),(1063,8412580045369423429668),(1064,2023578),(1065,101167351939222),(1066,1040449725517078678),(1067,8560118012050081652872),(1068,572022031244599351),(1069,134152566710435),(1070,9003074085041173471428),(1071,1148536116775272598),(1072,8560118009301034098824),(1073,4353927054535982620710),(1074,98966516015156),(1075,15235514581),(1076,16778649773),(1077,16778535071),(1078,959382730717765766),(1079,105563317510208),(1081,69826908110910),(1082,1153045214564942025),(1083,531485236082286662),(1084,99517413531801),(1085,1108003718182658195),(1086,120957017776285),(1087,100617461899411),(1088,123155772080193),(1089,8707908163813708046537),(1090,729668911339962433),(1091,725165861937872960),(1092,117110270763161),(1093,73752887671172173986701485),(1094,139653010940059),(1095,8707642418445713186880),(1096,140204243271899),(1097,59380540940324),(1098,1153061707910537414),(1099,8560248627436069265541),(1100,8264956591673263145056),(1101,1099007517265797316),(1102,87421711753356),(1103,250093812170447533423001124868),(1104,9224444023324234498221),(1105,1153052360249286801),(1106,100617461989529),(1107,9003042553245503996109),(1108,140754603131115),(1109,995382389537726610),(1110,3800358072196287201288),(1111,93468958580882),(1112,3800484172986323378212),(1113,64874877435911),(1114,1040457422434017446),(1115,968380035038970009),(1116,73753035317191153861034117),(1117,1130524467044917449),(1118,8707786537483153735837),(1119,6161744002556537618502),(1120,73753182900152593737392292),(1121,126455314186407),(1122,1108007019066613958),(1123,118209782390937),(1124,1058471818326024355),(1125,9224480048819295674536),(1126,1099008066954502308),(1127,15369412781),(1128,118207836004499),(1129,8707642415697001283718),(1130,963869837402251350),(1131,1153051260939010159),(1132,995412627248357523),(1133,619044377583661507287331258502),(1134,454893802491289620),(1135,8523710556),(1136,14295670948),(1137,1925274),(1138,139650862661685),(1139,134155184300245),(1140,30240126844950),(1141,135252212367399),(1143,134154848739524),(1144,99516876472360),(1145,995381289220677764),(1146,619044377583359736971346886788),(1147,70125113957525223174881433),(1148,125908377288905),(1149,69826907979838),(1150,134705677983913),(1151,8302025724053634424884),(1152,127005204226211),(1153,792728653515743372),(1154,131403183644834),(1155,328789163828871193),(1156,1108007568553484435),(1157,981896880563921043),(1158,7859258841835015798836),(1159,1031441426616492230),(1160,15771918490),(1161,106114214789273),(1162,117659824562228),(1163,129757741752521),(1164,1098977826223366277),(1165,1076482915011870838),(1166,1044956623343788230),(1167,1107986675685253289),(1168,116558702215233),(1169,140754602934447),(1170,6789217030038277103708),(1171,98967321321512),(1172,1925293),(1173,12349530247),(1174,9445881510651823202480),(1175,1031417784297619619),(1176,118208037331091),(1177,9445777926760881848493),(1178,14295695541),(1179,463904850171043881),(1180,69218936178207302151905319),(1181,123155503644757),(1182,1026915276597567525),(1183,87971601817740),(1184,15033630805),(1185,7416460407477615337608),(1186,11745468570),(1187,1040453574143320214),(1188,116561118240832),(1189,1153027619761160345),(1190,15034024021),(1191,8449514104402369257605),(1192,140200685994144),(1193,11543969877),(1194,109964048474176),(1195,1058441031597719692),(1196,1107986675685073043),(1197,140200014823574),(1198,2576128491667288936085706539925510),(1199,12282028158),(1200,995408229403304106),(1201,9003038045797384519845),(1202,14362542165),(1203,67077457846357),(1204,69823915659915026832359586),(1205,101165338640519),(1206,10537320595),(1207,1148524020201029792),(1208,3837377684775725506565),(1209,2089114),(1210,2089130),(1211,954875284611965069),(1212,1099008615502201037),(1213,73752334255336413428293802),(1214,8744639491584524615813),(1215,7416383839136856023180),(1216,8191322758109069492358),(1217,109961364119576),(1218,15034024088),(1219,125909115248736),(1220,139651399745662),(1221,9371936876480968237182),(1223,15034138776),(1224,1008895387174584452),(1225,963859390900879492),(1226,2007194),(1227,531485236149411907),(1228,4161200135),(1229,8707908163812029923461),(1230,134152566710441),(1231,117110136479877),(1232,16846127317),(1233,117659959255191),(1234,1026943871617933408),(1235,14362706005),(1236,604184865318429938479321612420),(1237,1026937276964839561),(1238,900821092691943496),(1239,128657491853484),(1240,74357129229057802106003608),(1241,1053962173263904832),(1242,1053962173263806516),(1243,3837107435809445978117),(1244,2576128492272046993798200480104454),(1245,463926291654434857),(1246,463926292661215268),(1247,1053962173263822902),(1248,486445391383273513),(1249,1053962173263708200),(1250,101167217877125),(1251,8301940157860812136601),(1252,69827176611919),(1253,75566940622965967837773956),(1254,134153372098741),(1255,4353900032386247475235),(1256,3837251552646923583513),(1257,62870636594534725597626501),(1258,1098984424232886436),(1259,123706669244563),(1260,1107991623487627430),(1261,1148524020133961894),(1263,9003047059591762067484),(1264,3837251556495415623705),(1265,9003074083389556687011),(1266,1153027619761332384),(1267,564532698138107373520033136656),(1268,9003074084491283210404),(1269,1013405034652868755),(1270,58337054090504974547550261),(1271,140200686059696),(1273,1153061708850094302),(1275,33551602663466231138893873),(1276,499956736397221924),(1277,8707732492637753811089),(1278,127008962420909),(1279,1040449724912951443),(1280,59380608049219),(1281,1044961020786155693),(1282,797232252337741958),(1283,572024230268117079),(1284,572024229194113079),(1285,68008718960404531295821876),(1286,3837386668332997222408),(1287,58035265456564122514923672),(1288,990911776400056467),(1289,14499438109751106387972),(1290,968391031162069145),(1291,9076622342513851834518),(1292,16846069965),(1293,1044958822098567304),(1294,38387305919409498479984711),(1295,12282405033),(1296,16778502291),(1297,8707854107422362206348),(1298,212947450041573385342862540804),(1299,8486231943368093499494),(1300,8671001134076987064454),(1301,4949492321115697447297210518143141),(1302,1098995421161267333),(1303,9224480056519300014290),(1305,125356405981249),(1306,16376045605),(1307,887268507200036962),(1308,7248568412),(1309,1098995421160382533),(1310,3984965149812410720297),(1311,486445941139406916),(1312,135806062338244),(1313,127005875314838),(1315,1053966022695166085),(1316,887299847174111366),(1317,140754603163879),(1318,8523364153085176242329),(1319,1040457421427155113),(1320,923333042709495965),(1321,1099007517265797284),(1322,1026941675615355021),(1323,9445777915215808430253),(1324,1130532164700119237),(1325,129208120172745),(1326,101165741318280),(1327,134153372082329),(1328,117658147291287),(1329,70125113957525223174865049),(1330,9003056068993060806852),(1331,124809335447733),(1332,1153061709118619823),(1334,120960574963893),(1335,70125113957527972222410905),(1336,77078245480477030331277474),(1337,572024229798092847),(1338,70124486732196270763475077),(1340,9003038045797384519812),(1341,7785341243557791547526),(1342,140754603131118),(1343,69826908110942),(1344,105563317248024),(1345,105565197107224),(1347,120956816351372),(1348,999917328065290387),(1351,1144042962843959422),(1352,3837377684774920298501),(1353,1099004217455689929),(1354,2023594),(1355,137454725472410),(1356,900812295256481924),(1357,64684320570941040917364872),(1360,15369437365),(1362,1148555360443310255),(1363,1062977070777934020),(1365,120960977182860),(1366,463901001746030614),(1367,4685936917165052977193),(1369,9371972910221762240575),(1371,14832099436),(1372,16779010205),(1373,792729753295814796),(1378,8117486221324723634308),(1379,16779141295),(1380,1153061708850028766),(1381,134155788001413),(1382,743181909983707269),(1383,9002970490153370943645),(1389,117110136479907),(1390,98966247579672),(1391,123158187999285),(1395,53199119402182096639008866),(1396,126456722931765),(1397,126456723570790),(1401,1026937274548166740),(1404,995412078766850101),(1414,4353679326865300594707),(1417,531454995149824019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b409c830b1375 0x18e404082f48f0f 0x119430c89f705f2 0x4ba040c3a508c2) (w 0x8bc3338073148e 0x1e5c0b4865713d6 0x26ba30cc6db0e26 0x110c22580810a32)) (q (w 0x5a431480970e36 0x116423f86cf0e42 0x18e629888a08a33 0x1b64221844b001a) (w 0x27ac2c98591012e 0x1ba44ef81690cae 0x25c0a4862490e3 0x25c42c684331426))) (q (q (w 0x14ac25085430bc2 0x10f41e284650102 0x23ec22c85cd0bd6 0x26643c384130c32) (w 0x11fc2d684ff074a 0x8bc3f780968293 0x18a40a486e302d2 0x7ac28c8a0b10e2)) (q (w 0x14fc47d8459087a 0x104c30c85cd0bd6 0xe944cc878705b6 0x10043bc40978b5a) (w 0x186404b87850c52 0x1e1c47d84590826 0xfec2d683a51332 0x25e1d082d705ba)))) (q (q (q (w 0x25c1d086330de1 0x141a0a4c09b03f2 0x164c2c884930c72 0x1b341ea83bb02d2) (w 0xe9637786ed0df2 0xf1639682c31359 0x824161826f0e11 0x209c0e0818d0416)) (q (w 0x286c1a1831909ae 0xf1428a80631052 0xb6c24f8413074a 0x1b3a1e2c53f0b5a) (w 0x145416189c710ae 0x8bc3ce43d580c6 0x204221844b0c52 0x1b4438488ff0e76))) (q (q (w 0xc6428e83d50e52 0xe9428a80631436 0x14fc1e284130c32 0x23ec2f5843d08b2) (w 0xb6c2e685ad08fe 0x112c11789b48103 0x1c2447f873b0886 0xe9616d83d50da2)) (q (w 0x195c28389eb0ce5 0x1c1c366822f02d2 0x13f430c83a50dda 0xb5c16e808109e2) (w 0x26c0fc80970742 0xd2439a40818292 0x112c2c040978e76 0x1a54039812f0886))))) (q (q (q (q (w 0x1c7c32b822f13d6 0x1b1c16e86e702d2 0x1e0409c87c905ae 0x1a943d381f90ea2) (w 0x1ce204dc0810b5a 0x1c1436382db0bca 0x29ba040c0810136 0xb4a04dc2c30a2a)) (q (w 0x110c22585910efe 0x1cc0da812f0532 0x1ccc32b89eb0d36 0x5a417887190fba) (w 0xb5c36082dd0dc2 0x18f454141398102 0x7e609c814985e2 0x13121d0c6570e15))) (q (q (w 0xe5c4bb43a59456 0xf563c6845e878b 0x1c03981b511a5 0x10f60c6882687f7) (w 0xb4a22fc5db152d 0x141e33784a1843e 0x2722250c5db0941 0x227c25d45198b9a)) (q (w 0x150e47882988a3b 0x17963bc869d1029 0x186614a8a0f0531 0x1ba312c53907f5) (w 0x5c1d5809f0896 0x205a314c21b043e 0x6dc1194633885e 0x17963cf85e48c73)))) (q (q (q (w 0x18f61dc827514ad 0x19ce0a2842f08f1 0xe161c2801511b5 0xeb4390469d8a96) (w 0x29a404f46f18d52 0x1540d580348ef3 0x1e1651c84b880ab 0x3c00380110cdd)) (q (w 0x180a13dc27b04de 0x1dba3c3c2d304a2 0x26ba3c6c44d088a 0x68410347ef888a) (w 0x215e1988a64902f 0x4a2438c4451555 0x16a440848a18222 0xaaa46dc3cb11a7))) (q (q (w 0x175451741818302 0x1496292897491db 0x1a76301844d0d39 0xd8c1ad8509069d) (w 0x149629285a291e3 0x170c34ec4450d39 0x111422484790b52 0xac401788f491ff)) (q (w 0x5140a381251046 0x23fc04a869d0282 0x23842e185a90bb2 0x176429283848d3b) (w 0x113434e83cb088a 0x29c21c2c5a90b86 0xb4c3fc818308f2 0x10c4ad45258b86)))))) (q (q (q (q (q (w 0x2b6c1ed89cb0082 0xf3c1e688e10a4a 0xf8c2e185a90b3e 0x612292c3850b52) (w 0x1c5c510895f0066 0xf9c2f185d911c2 0xf2c019c3850b52 0xbc11541858a4a)) (q (w 0x18a453087770f56 0x19ac019895f01e6 0xb4c16a8a210ff2 0x61446d85d911c2) (w 0xe142e185a90bc6 0xc52019c2b7056a 0xa52079c1bb034e 0x25aa019c5a90066))) (q (q (w 0x2a6c08341858082 0xad628889328457 0x1cc0a8813d025d 0x25142b5438587f6) (w 0x86423382368a4b 0x1a7633584bc8c53 0x195c03b80730eee 0x1eae2c888688e2f)) (q (w 0x51c23d842314d9 0xf2c1a488550ffe 0x29b247ac98f0b8a 0x173c41948ff8796) (w 0x20ce2ed8a588b9f 0x16f41528247006d 0xb5201bc1cb0786 0x1de63bc85fd028a)))) (q (q (q (w 0x192a27dc4fb13c1 0x1dc09682cf021a 0x25162a78a7c9267 0x1a124afc8e10e4d) (w 0x15624b5c68b05b6 0xc943b945598baa 0x4dc06e4773865a 0xfe206ec2a50542)) (q (w 0x266a4bbc3d301c6 0x12a4460498d8a26 0x18c286820a9183 0x23c22487608417) (w 0x1cc087872a9337 0x26b632b812f0252 0x1134222876d12e9 0x23c4cd8761011a))) (q (q (w 0x25d24e3c069135a 0x5a4307808d0426 0x1a4386868b138e 0x27c1dc86448c1f) (w 0x8ec10982cf0eda 0x1a2c29484210c3e 0x12fa4e3c11100e6 0x4b409e89c706ba)) (q (w 0x1c3414381eb00e6 0x13fc0ca84170ec2 0x1dc2ee89b2938f 0x43c543845f05aa) (w 0x1c3432b89c70e56 0x11143b682d0938f 0x1d844e38121089a 0x8da4e3c70d082e))))) (q (q (q (q (w 0x1cc2948125140a 0x3143b6872b0f0a 0x10cc4cd844d088a 0x105c3b089c7135a) (w 0x1c3432b860f0d6e 0x183e0ca84ff0d16 0xdea1d4c5c30751 0x1adc44389c7935a)) (q (w 0xfb2443c99b08fe 0x47c16a43ed8b4a 0xeac2108213046e 0x1a2c4d683ed02ba) (w 0x183c3b3899b0a6e 0x221c20b876106f6 0x221e1e58a928757 0x101420c87630eb6))) (q (q (w 0x1d64046499b8b4a 0x103c4cd8760935b 0x183c3b383ab0eca 0x215441387688757) (w 0x1cac14c80e3031a 0xf9418c8a2d15b6 0x1d9c38685a90796 0x266c35b87630eb6)) (q (w 0x1c9c20d84050832 0x16fc47643ab8756 0x220e28788828c1f 0x12fe25f8a3b11bd) (w 0x278a1d5c3ab1291 0x14d400648ed8c56 0x15ac56649498a5e 0x8dc0df8213059e)))) (q (q (q (w 0x176c3af8077117a 0x2ba413986570bba 0x14a439082df0dd2 0x24ca4cdc2870d52) (w 0x176c2f0875f0866 0xb7c39086e90bba 0x7ac4cd85cb0d52 0x4ac16784669267)) (q (w 0x1f124cdc08f07b2 0x1aa44cd816f081e 0x1d7c03b8ae905b6 0x1ba439085dd0bb6) (w 0x20cc567499b85be 0x176c3af859f0b22 0x266c3db49c98bba 0x24cc16f86e91392))) (q (q (w 0x17742ed875e9393 0x15ac167812a9397 0x22f412f82310732 0x4b24eec07704d6) (w 0x1b643db810f089a 0x1dc4ee81ab1336 0x1c8437486571396 0x1c1c35482df15d2)) (q (w 0x1494095499b9392 0x12640b188aa8257 0x21d631983bb10ea 0x112432b86430e01) (w 0x2ba439086e902de 0x68c36c470185be 0x272614c88ab836a 0x67e48c819f0db1))))))) (q (q (q (q (q (q (w 0x256248cc1af0db1 0xb743b44959856e 0xa44455872093bb 0x170c15b88ab92b2) (w 0xb7401986e893c3 0x1b2420b87b713d7 0x27863e6876913c2 0x27c623f80c50e41)) (q (w 0x27c44e4c9c90e41 0x1edc2d482dd0dd2 0x178c2d6862d011a 0x27863b4847f13c2) (w 0xa4a4f8c5a91391 0x20415b85a7053e 0x27c43db84170d92 0x2a82040c7cd0ed2))) (q (q (w 0x1f6a14fc6c9056e 0xa7c09c83cf11a6 0x1f344f087c50ed2 0xb744ef40818102) (w 0x1f1420b87b70b52 0x2063b4808113c2 0x22aa14fc76913d6 0x1b2415b80810b86)) (q (w 0x20614f87b7082e 0xacc148429f939a 0x6bc46547db8102 0x21ec3ed81810db2) (w 0xacc2e4829f0b22 0x163c4e641818102 0x6be04082b31196 0x163c070819f1149)))) (q (q (q (w 0xacc15582a90296 0x67e0d7808105aa 0x298407089191149 0x7444e6858f055a) (w 0xacc16a81af033e 0x27320c0c0810302 0x20604081810b22 0x60611182490441)) (q (w 0x67e17e82730e41 0x17ea0d7c26905fd 0x105c3db42218b82 0x1eac52f4269926a) (w 0x1c8413486c90d2e 0x2b220cfc19f0d52 0x11043af42698b32 0xb4c5368219088e))) (q (q (w 0x272c22388ba853f 0xa7e1e5829f0fb7 0x21d414c809d0fc5 0xafc3ed829f05aa) (w 0x1edc46d85a90c16 0x1efc20e8797082e 0x67c16086c90816 0x14a446f429f8d52)) (q (w 0xeec48747bf8866 0xa7c20d87c48fb7 0x67e0cf82c10d92 0x2e214fc41b0d91) (w 0x10d42f047e38056 0x18943af48758ba2 0x19ac36c8219021a 0x17643ac82d305aa))))) (q (q (q (q (w 0x1d4c2d9862d0f9a 0x1c8432b847f0102 0x67c3b482dd0dd2 0x18644d689c88c5b) (w 0x1c8431687b70b52 0x67c3b482dd0dd2 0x11fc04087530b66 0x18b60cf89dc8103)) (q (w 0x105c3db85a913bd 0x18b404087c50d92 0xf0413a89d28ea7 0x1f3403986050ef2) (w 0x16442d481390db2 0x233c32b89d70b1e 0x3dc0b4872113be 0x1f1431686e90ea6))) (q (q (w 0x67c3b486a90102 0x4440178ac48103 0x2baa0cfc37710e2 0x8da316c2f10102) (w 0x15ac2928213023e 0x1b6408781248ea7 0x1d4c32b823b0372 0x1aa43b4853704e6)) (q (w 0x1b644e58a208ef3 0x195c3bc807300ee 0x1cec16f86e90e42 0x205a3bcc62d0102) (w 0x1de43e4481783a2 0x2043d0873a8ef3 0x1ba44cd8a208f43 0x1f26040873b05be)))) (q (q (q (w 0x15ac3db84450c85 0x14c412f89670ebe 0x6ac03985290a72 0x195c3e486d9111e) (w 0x1aa416f86e90e42 0x1f342e680810e76 0x1f2631687690c0e 0x21ee08788d90251)) (q (w 0xbfa23bc5c108ed 0x1f2413c829f058a 0x1bc214fc62d0ed2 0x12d4040873b1266) (w 0x1e8414f87070ef2 0xc040d7856a8f93 0x1e840b587c8835f 0x1da23d0c62d0ed2))) (q (q (w 0x1dc63d0862d0ee2 0x27ec0df802b1285 0x195c25a89330de2 0x1da416f86e90e42) (w 0x1de414f87070c5a 0x4a2378c0810e76 0x1d7c21981110a4a 0x14a429885390bc2)) (q (w 0x1f342e686a90de2 0xb7c37487210c0e 0x1cec31687690ee2 0x19a42f046f18102) (w 0x181c3e685cd147a 0x1e5c20687b709fe 0x1de414f87070de2 0x1da43b880810e76)))))) (q (q (q (q (q (w 0x190c513429f8c5a 0x18a2334c6570252 0x111436c875f00e6 0x195c35488d9089a) (w 0xa7c29487530cd2 0x1bc43cb840d0f6e 0xb7c39086e904e6 0x1cec354862d0ed2)) (q (w 0xb14107429f8102 0x6e426546a980c6 0x204380873a8997 0x1b2620b86c88db3) (w 0x1f1436486d90f6d 0x9e418146c9853e 0x1bc631982d48db3 0x18b43b481750cd1))) (q (q (w 0x1ba414f87c50d92 0x1cec04782df0e42 0x1c043db862d0102 0xa7c3e280810e76) (w 0xaec15b896a8103 0x1a7c205892b0cee 0x10415886870b92 0x1a2a021c6870086)) (q (w 0x1aac47d82e71072 0x19dc1fa845908de 0x103c20b869f0d46 0x104007869b0802) (w 0x11401f8011000e 0x20e214fc0430b66 0x18b64b5803f0082 0x61416082dd0e55)))) (q (q (q (w 0x18b408181690cf6 0x3c008803f0082 0x236c3784185800e 0x237407c82a48c5b) (w 0x19f4353827f0396 0x18b441487db0d0a 0x1a4442a85970102 0x10741e5880f07ea)) (q (w 0x3c0c2833f1326 0xfc00880070082 0xa7c02185b3008a 0x11ec21188e6807f) (w 0x203c1fa858f0b82 0xfc00c84050d3e 0x1c020800f053e 0x1e04a80450022))) (q (q (w 0xb2a007c6070bf9 0x46181830104f2 0x7ba01fc2c11269 0xb52020c1ed014a) (w 0x176411040439342 0x2562818080808b 0x79207cc4cf0699 0x133c2ae4185899e)) (q (w 0x886267834e83cb 0x20214fc4a90101 0x137c040433f895e 0xd3e2a78080869b) (w 0x202254c4e30101 0x139404044af89d2 0x138e273808089bf 0x7a2272c4ed0101))))) (q (q (q (q (w 0x133c0f341e9899e 0x139e267868e83cf 0x202274c5090101 0x171c04044ed8a0a) (w 0x141626785168a07 0x202284c50d0101 0x1714040450b8a16 0x145e2df80808a1b)) (q (w 0x2020ecc1d90101 0x152404044b18962 0x153e2aa80808a93 0x2022a8c5510101) (w 0x74c04043498692 0x1386270808083a7 0x2020ebc1d70101 0x215404041df83be))) (q (q (w 0x157645a80808aab 0x2022dfc92d0101 0x184c04044c7898e 0x171e47e80808b8b) (w 0x202309c9e90101 0x151c040462d93fe 0x19a652580808a8f 0x20233bc8cd0101)) (q (w 0x25a4040467d94b6 0x1a1e44a80808d0b 0x2022a6c54d0101 0x27f4040468b949e) (w 0x1a4648080808d1f 0x202117c22f0101 0x251c040425b84b6 0x1a8e26788c28d3f)))) (q (q (q (w 0x2022c1c4cf0b05 0x217404041dd83ba 0x196632c80808d4f 0x202336c66d0101) (w 0x293404046ab8d7e 0x18c631880808d7f 0x232a0c3c4cf030d 0x78c04044cf899e)) (q (w 0x1b263f4808083c7 0x202374ca430101 0x183c040420b8416 0x1bc647a80808c1f) (w 0x202380c8c10101 0x20444424081928a 0x16a407b83151322 0x105c34d82db0e22))) (q (q (w 0x1d5439f4707800e 0xe861d086d28e43 0x84c1678645013d 0x484247837d0476) (w 0xe3c1cc8073021a 0xd1c4e74121800e 0x27e003809e86fb 0xf221d6c0070759)) (q (w 0x1c12643c9800e 0x10860038420849b 0xf62216c0070859 0x1c23143d9800e) (w 0x1916003898088c7 0x119a1bac00706e9 0x1c18a4467800e 0x1cee0038846862b)))))))) (q (q (q (q (q (q (q (w 0xc5a1bfc00706fd 0x1c1884317800e 0x123e003848e8623 0x151a3afc0070f05) (w 0x1c5144547800e 0x15ae003856a8ed3 0x29ea2b7c0070add 0x1c3084771800e)) (q (w 0x18be003862e8c23 0x1a4a325c0070c95 0x1c34b4693800e 0xebe00383ae8d2f) (w 0x2723bbc0070eed 0x1c208409d800e 0x1de6003886c8823 0x29222e9c0070ba5))) (q (q (w 0x1c3b94783800e 0x1c5e00387168ee7 0x3ca292c0070a49 0x1c31440f3800e) (w 0x4ae003812a8c53 0x11da3a9c0070ea5 0x1c0d74477800e 0x1e00389ec835f)) (q (w 0x1e5e04f886b05f9 0xc1c17f815f091d 0x8fc05280868f43 0x24dc09b88b103fe) (w 0x72c13f8069054a 0x4fc05a809e810f 0x27a052c3010496 0x84c04f40b581ca)))) (q (q (q (w 0x76410541ff85a6 0xaf4364420b857a 0x1f1607282a88f6f 0x25ba3e4c2c50c5e) (w 0x1d7c16a47cd8576 0x204634b81088fd3 0x17e2414c50b09c5 0x170c4ac4839869e)) (q (w 0x21561a48976908f 0x217617f815f0791 0x123c112810d0255 0x239c3ea412b88ce) (w 0x221616288f690db 0x1b22447c8ef0441 0x5c42a346c98572 0x55e0b881568a8f))) (q (q (w 0xd3a0b8c5131171 0x22561f985ff01f2 0x2132452c59f0bf5 0x238439b484d8a1e) (w 0x22d628182aa9157 0x22e610c85330471 0x8c429088710edd 0x148638e80730712)) (q (w 0x62164c2c9041d 0x31638e8657018a 0x1c741378a510a42 0x3dc20b87b31102) (w 0x6ac062452185e2 0x105c3d988810a42 0x1486178871d01ee 0x1b12460c51514c5))))) (q (q (q (q (w 0x1f62153c521054e 0x1cda290c71d0cae 0x14c43d747d9863e 0x1c743a985250a72) (w 0x1dbc3c688a09187 0x232e38e85390a62 0x232c1c4887b0031 0x9ac46183d90f66)) (q (w 0xe2638e86570eca 0x1cda465c31f0e39 0xa9c3b288cb0712 0x232e16f86e48713) (w 0x4f442943898712 0xe243ec4853827e 0xa9e15387650e3a 0x11da1c4c26b0fcd))) (q (q (w 0x8144214477954a 0x62102c69703aa 0xa440d181b510fe 0xb044f747d98e3a) (w 0xd243e847e784e6 0x1f6415384e90c62 0xb743b282c10522 0x163c4a682df0e6e)) (q (w 0x1cdc3d98a5f0b26 0x250416e876505be 0x188432047d18f66 0x7bc050825d00a2) (w 0x6343cb89bd1162 0x151414885910f56 0x25c40e585bd14be 0x1f643e1874f093e)))) (q (q (q (w 0x250407b82c1010a 0xa9c38187d109f2 0x9cc16f87370f66 0x14638e82dd0eca) (w 0x1443e387e71281 0xb7c39b82dd0eca 0x1eba028c7b30e3a 0x97638e81250c52)) (q (w 0x195c039869d0031 0x24ec3d946218e3a 0x1dbc1c780b88c83 0x59413a806d01fe) (w 0x61c49484cf0cd6 0x170c2ec83af075a 0x118a1d6c71d054e 0x1c741d6808d02ce))) (q (q (w 0xb5c0b38006875b 0x1ecc38e87c7011a 0x190407b80510dca 0x133e13987cc875f) (w 0x6408686250edd 0x1d6416a866b1252 0x1a762ec871d0cae 0x1c7413982c105f9)) (q (w 0xeba3cbc6e502ce 0x1e5c39b806912a2 0x1b9438e827302ce 0x1cda1d7c64100a2) (w 0xb5c3e382db0d3a 0x1b941d7876501ee 0xc1a028c64100a2 0x22f431042d78ade)))))) (q (q (q (q (q (w 0x119a1d7c71d0476 0x48412e456f8446 0x1cc3a9812f159a 0x2aea12ec71d0ade) (w 0x18860ad856b091e 0x1882320c2c11389 0xfb409785210372 0x14438e85a50e2e)) (q (w 0x1da423382328c43 0x1e3446c82190a66 0x119e028871d0c42 0xb2c16f81af0dc9) (w 0x1420d7c2a7050e 0x23840284621926a 0xc6421e82988d3b 0xf2c2d4843d87ca))) (q (q (w 0x1c5e02887c3131e 0x1c5c39b81af15bd 0x212c0128086835f 0x960ca84f5104e) (w 0x9238bc58f1481 0x1c0c1a887a30d42 0x1a723b4c0f7054e 0x16f234ec827031a)) (q (w 0xa9c38188a50a7e 0x188616086208f2f 0x1c5c1f28797011a 0x1cdc2d4869d0632) (w 0x1443a781af0ed2 0xbfa0d7c7c30b5e 0x1c7404682730576 0x175c3b987f28ed3)))) (q (q (q (w 0x133c34b8aa50ab2 0x226414b44cf8b86 0x16a42acc2b7108e 0x133c3b282db0e6e) (w 0x16bc028871d0ed2 0x16a41ed80c4899f 0xb6c16e87370dca 0x3163b280510e3a)) (q (w 0xb7c37288c30fe1 0x9cc03e87370f2f 0x1c740d784cf018a 0x28d445641af80a2) (w 0x13c02885a90e9e 0x6bc3c982a70e06 0x133c03e80c4899f 0x1da2267c0510d8a))) (q (q (w 0x16a42d7871d0ab2 0xf2c445455980a2 0x15643a781530f76 0xa9c381871d099e) (w 0x16a40d787930f86 0xd4c4dd44cf80a2 0xea43b44559915a 0x13c1a986c509a6)) (q (w 0x12ec2ac874f0b5e 0x1cdc0ca84f5093e 0x1f0c0d78793099e 0x1dba1a9c2a70e06) (w 0x17642a586930772 0x4ec16d82ee8753 0xea43e385e90bd6 0x1f84323841f0ba2))))) (q (q (q (q (w 0x285436282810c2a 0x14fc26983450f76 0x8f40e285750afa 0xd4c0f981ef04ae) (w 0x14b429585590e9e 0x270454884bb0a52 0x14142678737032a 0x1e8c3be86a10b5e)) (q (w 0xa9c38184f500a2 0x3e43c987c3093e 0x1fa43b7413b835e 0x2b7c139857d076a) (w 0x167425687370372 0x220c50186711136 0x1c7429b850f0656 0xfac3ea80510b4a))) (q (q (w 0xeb446541af8276 0x208c4468644838b 0xf2c4bb80e30b82 0x7ce41982d281c7) (w 0x1442d289e3042a 0x6438e81a50a6e 0x4ec071c7a501c6 0x1440d787bb0796)) (q (w 0x14dc48b898501f2 0x4ee09d80510e3a 0xb7c3b284670dc9 0x1420d7c73705b6) (w 0x8f638e8537122e 0xa0607c8a151309 0x1cdc177c5a907c9 0x1441538703032a)))) (q (q (q (w 0xea6177805086a7 0xb7c37287f30ba5 0x14438e83a90e6e 0xea61a988930a52) (w 0x195c0df825d0189 0x1c7439b82df0dca 0x1f0c4498529054e 0x1441a983a905de)) (q (w 0x312177c23d0f86 0x65439b85a913aa 0xbbc18c8827031a 0x1c0c11e87c300a2) (w 0x284c58642ef854e 0xd4e0cb818f000a 0x7bc1c580490645 0x19341a988271126))) (q (q (w 0x72c4dd83470ca2 0x1a8436282ef0e9e 0x13e42d783d70efa 0x1f0c1a883cb07d6) (w 0xa9c3818051047a 0x285c0e287368093 0x7043a785c901d2 0x13e42d784d71376)) (q (w 0x1c0c11e87c3093e 0x1a720e2c049054e 0x1cdc2d483e50632 0xd0c50a874f004a) (w 0x1f0c02480f7038a 0x1e8c3508351047a 0x1441e582a70e06 0x1262ac8826804b))))))) (q (q (q (q (q (q (w 0x1240c681951155 0x1d3c012879300a2 0x38a0e2c2a70e06 0x9407c80510796) (w 0x944c281c50f86 0x9602880250502 0x6fa071c4671195 0x14a432b83af04ba)) (q (w 0x1f0c16f89c10dca 0xa1c153870301c6 0x38e56f871d04e6 0x1f0c07189870e6d) (w 0x14407188aa838b 0x7bc1768036847b 0x1b140e585b701b6 0x63403e8a5f0e9e))) (q (q (w 0x181c3e381c5047a 0x1e8c3be82dd0eca 0xa9c38184f90b5e 0x16a401287bb0276) (w 0x9602880e30e6e 0xc641e788d907cd 0x6340da88270032 0x943728adb0b52)) (q (w 0x38c39b80510e3a 0x38c39b85a90532 0x233c3e1402580a2 0x1c740718737004a) (w 0x1c7434781ae804b 0x9cc4614037804a 0x38e38e87f10e3a 0x114a09dc7f10e39)))) (q (q (q (w 0x84c22882d10852 0x944c286970aa2 0x4ec071871d04e6 0x29e2071c05110da) (w 0xa640da8019079e 0x1c7456f873710b6 0x38e071803700a2 0xb6c3b282730f2d)) (q (w 0xd541f2413b8e3a 0x9428b8080835f 0x16b404680c48103 0x1dba040c0810f8e) (w 0x15f41f183b5091a 0x6341e784bf0a52 0x8bc4cf82990032 0xa9c01b89a50f86))) (q (q (w 0x1f1c42d827309d2 0x1c74028802501c6 0xde040813b0e6e 0x229434381af0b7d) (w 0x9cc01b834f0a2e 0x1c7407184e90102 0x220201bc02500a2 0x1441f1860f0f1a)) (q (w 0xdc3038765004a 0x2041e784268103 0x1cdc028871d10b6 0xdc303876505b6) (w 0x1e3432180188103 0x195c00cc22f10f6 0x1cdc16f86e502ce 0x94028871d0c42))))) (q (q (q (q (w 0x23604080370c1a 0x1b9432b88c30031 0x9cc012805105be 0x20438e80370c1a) (w 0x1bc404689848033 0x20404680190e6e 0x1dba00cc02500a2 0x1484039887106e6)) (q (w 0x1c7416f86e5045e 0x16a439b8591004a 0xf8a00cc0510032 0xe9c26940258ef2) (w 0x103c3cd40378746 0x1a427c803680a3 0xcac44787da8103 0x1304354408d8b4a))) (q (q (w 0xb6c3ae82791062 0x31628880631436 0x1c52071c2791109 0x1c5209dc063105a) (w 0x1af209dc13b04de 0x4ee00c813b0836 0x2340d7c4170f35 0x1e2c09d80c50d7a)) (q (w 0xdc26d84f70382 0x1bec1d383a300d2 0x13c401b40818102 0x20603480810f4e) (w 0x10b2046c0690a31 0x31616d875d02de 0x1eb406282df0db9 0x14dc38a408d811a)))) (q (q (q (w 0x127c3d3849d1106 0x23400c80510102 0x31620c878a8103 0x20604680190102) (w 0x2252046c5190f59 0xf2c286846f0c0a 0x1e6c04680810f3e 0x106420484130032)) (q (w 0x12ba09dc06906a2 0x19220e2c50d0692 0x8f600b8015001a 0xb542a980450ce5) (w 0x181c2b589230bb2 0x6212ec42d02de 0x182400c416f82de 0xa9e30580188503))) (q (q (w 0x620b6c16d0031 0x112400c416982d2 0xd4e302801885df 0x621c5c3b30031) (w 0x111c00c43a98896 0xebe1db8018875b 0x621d9c46f0031 0x11b400c43b788d6)) (q (w 0x10b62398018884f 0x62223c4710031 0x122400c4449890e 0xeee1dd80188897) (w 0x621dec3bd0031 0xf0400c44678916 0x5d60ba80188783 0x62220c4410031)))))) (q (q (q (q (q (w 0x11a400c44438886 0x58e0b1801888d3 0x620b0c1610031 0x5dc00c415d82ba) (w 0x5ce0b9801882ef 0x62235c49b0031 0x125400c446d8922 0x11c624b801888df)) (q (w 0x62239c4930031 0x11fc23c40198932 0x11ee23f847a88f3 0x114a227c47f089d) (w 0x11fc0bd445388fe 0x11fe23f860c82f7 0xc02068c51101a1 0xb140ab44878572))) (q (q (w 0x38e28a80e282af 0x812244c2bb10b9 0xddc42b4205858a 0x67e222819e8917) (w 0x15ea003c2f1000d 0x124604f83c90aa2 0xa4c15b84170d79 0x12561d985e48927)) (q (w 0x11b224bc3bb0af9 0xfca24cc46f016e 0xeb4236449b8692 0x27cc04644af875e) (w 0x14344738441047a 0x22404184090bca 0xdac1b483650116 0x4ec39785a9095e)))) (q (q (q (w 0x162411e44c18f16 0x1eb42f289f3069e 0x13042d585ad0b62 0xd9404580890106) (w 0x1306257836b06d2 0x1e7c2ff85b10119 0x110411e867d0a92 0x12bc26083bb08da)) (q (w 0x127c2d780368983 0x1e9c26084cf89e2 0x134e2d685188983 0x11b444d84410479) (w 0x12bc1dd832b0a1e 0x29b2260c4c10b4a 0x1e7a26dc3cd0882 0x27cc2e084f58812))) (q (q (w 0x134c3d684db047a 0x136e260878b095e 0x1cba0d3c1a70c91 0x13043c5813b09b6) (w 0x16c424a87ac8983 0x22c04480830b5a 0x12561b5836906ca 0x14643d683b309e9)) (q (w 0xf7a26dc4c1092a 0x115a27ac4230856 0x13d411e83ad104a 0x1694195850f1136) (w 0x13dc26d878a89ef 0x127c01b44db8982 0x16fc2108714806f 0x14643d6842d006e))))) (q (q (q (q (w 0x125426d87a70776 0x10243c544f78982 0x23227bc79f09ee 0x125427b85218766) (w 0x1dcc1ac44f78982 0xeec23483490cfa 0x15ec0fd84e28ab3 0x27c213823c83f7)) (q (w 0xc940fd85510a92 0x1304170835906c2 0xeb423541fb8776 0x27c27a8141047a) (w 0x186260806106ae 0xd8c3b984231075 0x16a4260855100c2 0xd8a170c1fb0776))) (q (q (w 0x99c21380610ee6 0x1304170857b04f6 0x1860fd83bb0b52 0x15ec13d842d0119) (w 0x1e2c1dd80610a92 0x13fc27e84f10df6 0x136c3d384f709de 0xdea030c4c1092a)) (q (w 0x10b42df83c90842 0x20424a85190f5a 0x1cbc09d878b0776 0x1eb2030c4c100c2) (w 0x18409dc4d306a6 0x18419580c480c3 0x101447785e483f7 0xd9404580890106)))) (q (q (q (w 0x99e030836b06d2 0x156a0fdc5a503f6 0x1554129835f01ce 0x13a40e2854d0692) (w 0xd5e278803685c3 0x99a1afc41b00c1 0xb84040872f0b52 0x20c20285e50796)) (q (w 0xda41b2808b0112 0xd7c35e806106d6 0x1eb2170c061018a 0x13a42a68519069e) (w 0x23143b9435f8102 0x14341a4867d092b 0x16a41f183570983 0x7ec3d3835f0e5e))) (q (q (w 0xf2c17084190f16 0xda403084050bca 0x20c045808906ca 0x130453342e186d6) (w 0xb840fd87a706ae 0xd2424a886683f7 0x7ec3978081067e 0x164c13382e10b32)) (q (w 0x10143cf41fb85c2 0x184062806103f6 0xfcc3198972818b 0x10643c583490c5a) (w 0x17943a383cb0066 0x16c42d9872f0f5a 0x16ac03485ad0b5e 0x22c0448083018a))))))))) (q (q (q (q (q (q (q (q (w 0x1841b5836906ca 0x4ea028c0510067 0x186019879b081e 0x156c1b0840f0779) (w 0x1e6c34f80e7013e 0xd82062c3490066 0x111c04f855b077a 0x94c06280510277)) (q (w 0xd242ae829f0a9a 0x10043cf40c589da 0xcc3cd80c503f7 0x1af401981ae818b) (w 0x16cc28c40c5818a 0x69e0dd81a6835f 0x1e2c01984130f35 0xeec1ac40c5818a))) (q (q (w 0xd62133c3490377 0x99c2f242e18692 0x2240418401081e 0xdac1b483650116) (w 0x99e27480330f36 0x15cc2be84470499 0xe4c1ca846d08d6 0xeec13383611356)) (q (w 0x17943c5834909d2 0x20c200840f0826 0xda41b2808b0112 0x184019879b06d6) (w 0x3f414b40c5818a 0xfcc2ca849281fb 0x1cbc019879b0b92 0x3c2126c0c50102)))) (q (q (q (w 0x6207ec13f01fa 0x16541e980fd0776 0x314040872f00c2 0x23207ec24d07ea) (w 0x16bc07e83f30b82 0x13fc01b408d818a 0x1dc40d386fb0f4e 0x1eb42e083f307a6)) (q (w 0x20439785af0a32 0xd5c3d34037818a 0xdc04640fd834e 0x1cbc2d780fc806f) (w 0x312046c0c50102 0x169c24940fd899e 0x20c04680fd13ce 0xda41b2808b0112))) (q (q (w 0x1cbc019879b06d6 0x23633280c50102 0x4fe1de81770031 0x3c41c581630031) (w 0x17542eb83f7047a 0x6bc3d685fd0b3e 0x3c6046874700c2 0x42418280e70c5d)) (q (w 0x27a084c06302ea 0x167c1fb80eb0aa6 0x17042fe85ff01e2 0xafc08481af0f5a) (w 0x1d1c06280810e5e 0x3ae030813f011a 0x3c627c81cb09b1 0x3142d783a70746))))) (q (q (q (q (w 0x42407586fa8213 0x4e2075c08d0e8e 0x314040872f07aa 0xcc3cd84170d7a) (w 0xd5422a846c8213 0x12b41e884c9064e 0x83c12581e90822 0x169c0d885131036)) (q (w 0x18c046803700c2 0x105c35e86fb0586 0x20439780330f36 0x1d7408487ad018a) (w 0x3f44f380f101d6 0xe9c1d1808d0e8e 0xd9404580890106 0x3142d7836b06d2))) (q (q (w 0xdc209878a806f 0x16bc29080330f36 0xcc3cd81fb018a 0xde0e089da8067) (w 0x8ea019c0510065 0x10ac14640518842 0x162c14e84d680c3 0x20e244894a8103)) (q (w 0x189a044c0330c2d 0xcc32d408b8066 0x316019861c811b 0x2052075c0330cc1) (w 0xcc0aa40f18066 0x426019814c81fb 0x73209fc033113d 0xcc28e414d8066)))) (q (q (q (w 0x69e01987e082ab 0x255a019c033010d 0x117c3838123036a 0x1dec32b890b0efe) (w 0xc8c327808c810f 0x14341e5849a8247 0x6c628b8838835f 0x7360bb827d0605)) (q (w 0x15620fdc5030b45 0x14341a483f309d2 0x26243e0820f8796 0x92e4098826847b) (w 0x9361e684410f9d 0xa9c0bb81630921 0xd8448e89aa84cf 0xd2413382e108d6))) (q (q (w 0x11ea146c3bb09d2 0x5d445b4297885e 0xfd40ef813a853b 0x4ee074855d0692) (w 0x1dea191c1830f05 0x1c621aac5db0bba 0x2bcc16d87330d1e 0xd5e3b081eb09f2)) (q (w 0x21e1d48443010d 0xe141cf8a870621 0x1dec1d7853900ee 0xea439986570cd6) (w 0x1b84335877b0fba 0x1ec21afc76105ba 0x43c42443658816 0xda632b8129025e)))))) (q (q (q (q (q (w 0x18421b5c9290ef5 0x2c404f438590d2 0x8c41ca821312fa 0x4341b583850476) (w 0xf6c0a880730b22 0xda4508869b036a 0x17f20a8c6570cd6 0x125a1b4c5c10766)) (q (w 0x14c43bd436b8a2a 0x97437043858a72 0x5bc181425d85be 0xe561dd83608717) (w 0xf6c11188050d35 0x11b2111c6570532 0x106c3d883bb08d2 0x1dfa1d1c40b09ba))) (q (q (w 0x10bc2ec82d31146 0xa3c1a685a2874f 0x17640c382ad12b6 0x1d2c2de8668830f) (w 0x17640d486ff030e 0x1420c3c53f0f6a 0x84c04f8071070a 0x51416982190ef6)) (q (w 0x1462ec82d5085e 0x1a6c06180c1030d 0x17cc2fb8051036a 0x176416a88cf0be2) (w 0x1a6c0878920830f 0x1d82147c1a3036a 0x7fa147c28f0c0e 0x17641478187074e)))) (q (q (q (w 0x13c3c74187828a 0x7040c2855503de 0x273452f82550d82 0x2bcc16e8761091e) (w 0x43c06086e10dfe 0x6d40d181a90d36 0x10bc23e88cf031a 0xb4c2cf8591028a)) (q (w 0x16e42f4404f8426 0x94c06082b10e96 0x6d4027869b0a7e 0x165c2e5885b0532) (w 0x116410982d30b22 0x5dc181404f8f72 0x21c0a84185891e 0x7fe09c82dd0dc2))) (q (q (w 0x1ee2147ca090e95 0x27c0c2876103fe 0x10bc23d88cf009e 0x61c028404f828a) (w 0x5dc04f404f809e 0x84c3f8805182c6 0x13420c2c04f05a2 0x11ec0a083070582)) (q (w 0x25cc16a85dd030a 0xadc2684141809e 0x16b447d82e70e96 0xab414741858ec2) (w 0x172c2ec87b9030a 0x11640a382d510a2 0x54449041858ec2 0x61e3b0847b0846))))) (q (q (q (q (w 0x61a147c4210af1 0x504027818512e6 0x61e2d688fa830b 0x17643dc88cf03fd) (w 0x5040c2876105aa 0x143c3c7404f809e 0x13643da83450fd6 0x1bfc0e584f90b7a)) (q (w 0x1d2c2c785af133a 0x13e406d87f68283 0x5043d841858396 0x17fc2e185c10a7e) (w 0x17640d885fd04d2 0x11443bd4141809e 0x163c55c81510446 0x24a40f289210b2e))) (q (q (w 0x7fe0a0859710d2 0xf4c2f883db0d35 0x3541a183fd0b3e 0x1fb41e187b10102) (w 0xd5c2d6874b0b6e 0x1ec2040c6ff05e2 0x4d4296895d0cca 0x1a6c3da81391126)) (q (w 0x6340da81b70346 0x17ac2a080810532 0x16b434c8775030e 0x2062e686ff14e6) (w 0x1b8431b84070f61 0x1a6c09c82dd06be 0xbc40da81b70346 0xa64173874b1252)))) (q (q (q (w 0x7fc027899d0102 0x24fa027c1410f72 0x1a6c1fd807310d6 0x10cc2f08a210a52) (w 0xb74370865702a2 0x1ee42e6804f0b22 0x1344043404f8282 0x4e449080f702a2)) (q (w 0x13c0a087b90d1e 0xbfc429848e809f 0x1e82040c2b3060e 0x1d4c18140878582) (w 0x54421985e10a52 0x5043dc82730b9a 0x15420dbc04f0ec2 0xebc147853f0b7a))) (q (q (w 0x27c10982d306aa 0x106c36041ff839a 0x88e0278761010e 0x7fc10986390f69) (w 0x7fe0e68163013e 0xe2437f83030446 0x9cc040874b0a52 0x7fa111c04f0ec2)) (q (w 0x1bfc18185e10876 0x2043a585cd0712 0x1ee4027876104e6 0x88c0db86e10282) (w 0x178421983a28103 0x2041c287b90b9a 0x1d8404386c10446 0x2312027c141009e))))))) (q (q (q (q (q (q (w 0x602040c50d0692 0x176c1688293107a 0x18bc435813d0b22 0x50615f82ff0602) (w 0x606237838f0031 0x62027c04f0e31 0x6c20dbc163088e 0x214c1e441b1876e)) (q (w 0x7fe15989e505fe 0x88e261838d0ae5 0x27a134c2c11541 0x9743ee429382da) (w 0x14541dd836284bb 0xc1e153830686af 0x18a21afc7f90c5d 0x13842bb43858a62))) (q (q (w 0xeec0b4846a8713 0x65e0cb89b68747 0x86434087f5151d 0x22f411d823300e6) (w 0x48434043a78cae 0x492090c657021e 0x2a3a1e1c56f0ea6 0xf0a090c1110242)) (q (w 0x48609082d10452 0x4860908273074d 0x2a3c21284230ae1 0x2a3a090c1210732) (w 0x47c08882130c96 0x262c292813d0ad6 0x1cc1c241218242 0xde41c1890b0d02)))) (q (q (q (w 0x8ea090c6570242 0x5fa09ec27100d6 0x185409f818f0506 0xc841ee897082ff) (w 0x44c04f40cf819e 0x70c002422985aa 0x284c15182a101ae 0x224329837c81af)) (q (w 0x22606d80d90116 0x22e0c980cb1095 0xb7c39181210dd5 0x4861d7833a8197) (w 0xae413c82a705fd 0x70e12c8a0c8327 0x5c2141c1750609 0xafc35741718366))) (q (q (w 0xbf2150c81d0d6e 0x24d437f42a384f2 0x5460a88718860b 0x1b02190c9350dc1) (w 0xeac36a437d91c2 0xe9e03f8a94870b 0x1fc21d5c3bb0ae5 0x5d436783af854e)) (q (w 0x1b521e1c40506de 0x5d417882a70602 0xf0c36884050582 0x24d4042813887a3) (w 0x1a3c09c408581ee 0x178429682f887ab 0x13fc21989f90b9e 0x63433d86e70ffa))))) (q (q (q (q (w 0x23844cf885b119e 0x1b342db83d50b52 0x1b3c23080850586 0x1b5417388fb0bd6) (w 0x3dc36b85b307a2 0xf0e2e683c30da2 0x1b62059c50f0165 0x102c35643d1854e)) (q (w 0xa9c1c543c38786 0xf5443e83c887ab 0xf5620282ef02de 0xc021eec3bb08d5) (w 0x16408143f58582 0x12c40e981c480b3 0x23643358a1083a7 0xff61e7831487f7))) (q (q (w 0x5860b98161013d 0x5ce37b84090ccd 0xaf43e4820505f9 0x55c05a8104840b) (w 0x2d60ea8697057a 0x7d41544157840a 0x20420fac157057a 0x1c4a102c2bd1086)) (q (w 0x1c4a154c1570356 0x4cc1548667033a 0xaa60ab81f7057a 0xaa42c7859b12c5) (w 0x38410242a982ae 0x55c0d082a8880f 0x199c0d982a88823 0x55c3c784070822)))) (q (q (q (w 0x1046204871a8553 0x55c0d580f9142a 0x1c6a212c2a90d92 0x55c20486f7033a) (w 0x1b2407c8a150552 0x1ec2203c425080e 0x101c10280e90812 0xbf2154c5150552)) (q (w 0xaf410280e50c5e 0x39615482650d2e 0x159c08582550d2d 0x1f14317820d0106) (w 0x55c0c180b5057a 0x5cc0d589a684ab 0x38405a815701c6 0x2d612a80e5040a))) (q (q (w 0x2d605a80e90409 0xaf40fa80fb05f9 0x2d60ab80b50402 0x74440b87c504f5) (w 0x15c53a40e3857a 0x1cd405a84ea81cb 0xf0405c40fb91aa 0x3ee0fe80fa82af)) (q (w 0x1cca0b9c4f110c5 0x18c1ca41d18802 0x7f60c682d883eb 0x1392100c2b70559) (w 0x9bc46042058696 0x7d628a81f484ab 0x2142132c1430861 0xaa6155814b8296)))))) (q (q (q (q (q (w 0xb4a16cc14708f5 0x26841f083cf0646 0x1fc169432387c6 0x155416c87fe872b) (w 0xa7438d42d98692 0x1c6a14ec4010d62 0x254c15b8401044e 0x101e1a98668844f)) (q (w 0x1c22212c2dd0d9d 0x22243844227844e 0x106c17783228857 0x1ac438485a911c2) (w 0x109411387190856 0x14240e942278e1a 0x29cc2bf85ee83a7 0x7262a281c905d2))) (q (q (w 0x89a174c4e90389 0x1764203422786f6 0xf3424589ae880f 0xcac3e7889b106e) (w 0x1ac2215c5a50a1e 0x10c6113822d083a 0xa9c0b782ef07b9 0x115620d86b088a3)) (q (w 0x1144202871b045a 0x104222fc2270e32 0x1b3c22f87130862 0xf2c16c441185be) (w 0x10c6202871a85b3 0x1c24113807d0e31 0x9242b544118822 0xbf2124c2ff0602)))) (q (q (q (w 0x58c1e4445f8792 0x29605282fe88fb 0x89c20b840f0539 0x11f417f42278822) (w 0x1046153829d8602 0xc0a23ec50113a1 0xb1414144898792 0xf1e14283c68507)) (q (w 0x123e2d984f9100d 0x7c2248c18d08f9 0x8c0f7425784ae 0x16244d7401d803a) (w 0xd4c4f9834f095e 0x26ba011c5c10766 0x8a249c3ad0882 0xecc2e087ff01f2))) (q (q (w 0x102438d841906a2 0x1c32011c4130e32 0xfc3844495854e 0x1b3c16e82df0e1a) (w 0x1074358841905de 0x34c1738494892f 0xf8c2c785a90e12 0x1c2c01187230b9a)) (q (w 0x1c6c1e58419044e 0x139224dc4970812 0x784376865f0092 0x40c10e82c507e2) (w 0x2c01682d30216 0x17a44d7833d0a7e 0x11ac22c8469071a 0xb9c386817508de))))) (q (q (q (q (w 0x1694384871f01a6 0x219c1f0858f0b52 0x1c8c2e689a107c6 0x89c38585b30046) (w 0x1074358841906a2 0x126c204871b0796 0xf54367400b892e 0x8e38d82df06f6)) (q (w 0x1c22016c21f12e9 0x2c38c40d385be 0x51414b433d8826 0x2bc014807a852f) (w 0x4a409282fd089a 0x41408582271346 0x39c22f407b82ce 0x1ee03d8167020a))) (q (q (w 0x176c0868ac7013d 0x19bc0168296815f 0x2bc02f80530c8a 0x113422289af05de) (w 0xb61e5807b01fe 0x244409280290cdd 0x26bc0b38931005a 0xbbc218844d088a)) (q (w 0x2ab433e87128053 0x354202871b0016 0x11344d780290206 0x89c38582ef088a) (w 0x1c2416286ed02ce 0x268a014c07b0582 0x23a40e0812905d2 0x35438982270e16)))) (q (q (q (w 0x40c02f8288805b 0x1c7c49e8827005a 0xc64192832b065a 0x2c1f088670e26) (w 0xb1437681670052 0xa603d82c10e12 0x1c62016c2a70745 0xb60168029081e)) (q (w 0x209c562880d0aa9 0xf8418c8325065a 0x1c64205871b0796 0x1c2c13f80f7019a) (w 0x12d40f5865f044e 0xb4358407b8e26 0xb619e871300f6 0x1c6420b83f50d61))) (q (q (w 0x5bc38482a708a2 0xefc1e588f080f7 0x1e0c04f8a2d0056 0x4340c1821d0cde) (w 0x26bc2ed82d505a6 0x67c191844d0a7a 0xae38485a911c2 0x912057c4170271)) (q (w 0x169c42240cd85c6 0x1c6a009c8410026 0x10642028713110e 0x39e20787190b4a) (w 0x39c1d6852f135d 0x26bc25588830026 0x10ac0738013075a 0x3fc005871281ff)))))))) (q (q (q (q (q (q (q (w 0x24c4565866e81ff 0x210436785a702fa 0x100438d852f05ba 0x1c6420987130a1e) (w 0x24e40f7417d81fe 0x18c0c686ed09f2 0xd8c26682e1008e 0x5f44d783270a6a)) (q (w 0x89c385850f0776 0x104c38980e70026 0x3fc38c84010e36 0x254c07f87188027) (w 0xd4c1b440138026 0xac38940e78bb2 0x1ba005c4250016 0x24144d7804b0752))) (q (q (w 0x19ac30182d30a46 0x1e1c4a9842502d2 0x1c6c2e0840f0766 0x4e439185d90802) (w 0x2c0098719082e 0xb62005c2f106f6 0x14542ba40138a1a 0x51423c404b905e)) (q (w 0x28b207fc42f00df 0xeb41ef41458b52 0x4e040801282fb 0x63c15280410111) (w 0x35c0028a13048e 0x26ec58983470ca2 0x13fc2d981cb0b7a 0x226205871a8083)))) (q (q (q (w 0x35e1e783cb01e9 0xe8a07ac1d71109 0x2c24a4183811e 0x1c3401f8454831f) (w 0x103c38c819f8016 0x1d3444d87ee83af 0xf2c2d2832b0f9e 0xb40208012848b)) (q (w 0xfac1a8870f0cfe 0x1b3c01486b10116 0x1c64005870d05be 0x4e113870b081e) (w 0x4c38f850f0489 0x75c38482df0d9e 0x103c38c85e30dda 0xb7c1a087088027))) (q (q (w 0x103c38c800b0e1a 0x176c5108506805b 0x19ac516874d135e 0xa5c4d8408b8796) (w 0x22c2c7859105aa 0x4c01686cf0052 0x178c20787190796 0x63c005870d044e)) (q (w 0x63c3038722831f 0xf720c7c00b0e1a 0x87c10d849300a2 0x2c386818f05a6) (w 0x2740de88e083af 0x67c0eb8935057e 0xf2c005870d028a 0x27636782df0e12))))) (q (q (q (q (w 0x22ec249802d0025 0x176c2ec89af0e46 0x16a406940138bba 0xb4009809c805b) (w 0x94402240138d9e 0xc0c1c5856b08f6 0x203416583f706be 0xb542c78249021a)) (q (w 0xf2c335808b05a6 0xa40158287031e 0x4c113800b0e1a 0x176c3a689ae8053) (w 0x4c01485910bba 0x1ac40c1807a8027 0x2c386840f082e 0xb7c1fa87088053))) (q (q (w 0x1ac40ba80290d9e 0x2c386840f082e 0x4e0c780130e32 0x4c0114029934e) (w 0x1ac2011c0290e32 0x8c384803f0112 0x1c64009800b0e1a 0x10e409f400b8052)) (q (w 0xa2c06387850972 0x2c19e87128027 0x8e20287b08017 0xa60828a99020d) (w 0xa4a015c3bb0241 0x18f4005402d82ba 0x195c3ac871080f7 0xb7442086d1129e)))) (q (q (q (w 0x22e210861e8113 0x1aca04ec2730015 0x28644da40c7882e 0x416265800a81a7) (w 0x17b2083c6710015 0x1c1a090c5ad08ca 0x268451083e1065a 0xb7400586d10cae)) (q (w 0x107439684170e66 0x4fc1778864827f 0x4fe20b87330836 0xf920c1c4f1041d) (w 0x84c3d58ae70c76 0x2c18181cd00a2 0x11440db849f0792 0xf2c15383bb041e))) (q (q (w 0x203402141838306 0x60a021c3cb0aaa 0x1cd420e872d0836 0x1c9c20b87330816) (w 0x1074396890d027e 0x1ccc20587350796 0x13f43964183882e 0x58400c418f8e72)) (q (w 0xdd41bf844e833f 0xdd41bf8452837b 0x7a643081e883af 0x1ec210dc1ad0015) (w 0xc5a10fc6c3082e 0x105c36342278962 0x3400a8312848b 0xbdc11b4249802e)))))) (q (q (q (q (q (w 0x6960d2800a84e7 0x15f423884270791 0x2282144c2a704ce 0x1a5a145c16f0886) (w 0xb0452f82fd0f56 0xb66065873c8527 0x5f2170c8cf0015 0xf620bec5810ee6)) (q (w 0x259c09585290ea6 0x6b4354412b811e 0xeec0cf41ad8a26 0xba62d78876833f) (w 0x2a17bc0c307cd 0xfec35c433d8a6e 0x1ab43598657133e 0xbc416e8a810016))) (q (q (w 0x5140eb41f983f2 0x155410788e701da 0x2a0a2c3cb0b52 0x29415641d79146) (w 0x88e29a8222814b 0x99e1dd84e904cd 0x180a1a8c1f90d6d 0x16ea037c89100de)) (q (w 0xd8e2e6835f9016 0xdee2de82e10d8d 0x2a1c6c2a70605 0x2a0416d812b8256) (w 0x1ae21dfc2df0d5a 0x25b429b86570e92 0x1acc16f800b0d5a 0x161435983bf0d82)))) (q (q (q (w 0x2ab406a848f093a 0xb5a1dfc37b0d66 0xb7c00586ad054e 0xa6c0f582cb1502) (w 0xb5e1df837b0d66 0xb5e16b85bd0d8d 0xdee27d801f1449 0xda42e083b3017d)) (q (w 0x35406d83430f7a 0x127c3e582a509b2 0x72c27c85b30b16 0x1ef42c282a706be) (w 0x72c24787f701b6 0x106c3b385b309f2 0x129c06d837b05e6 0x123c3eb87f709b2))) (q (q (w 0x16f43c086a51626 0xb5c0e584f90b66 0xeec2878360817f 0x17a44c440db89ba) (w 0xf2c322885f08b2 0x19406d80b31002 0x14062801b0142 0x10741a386510caa)) (q (w 0x129c1a1837b047e 0xe406a80d90b0a 0x265c24784d90fae 0x7ac2d98b130fee) (w 0xb5c05f81cb09f2 0x1616b81850836 0x3aa01cc04704ad 0x194418584350872))))) (q (q (q (q (w 0x21343c84047868e 0x11642dd87bd0f62 0x12742528047090a 0x634207848f0b7a) (w 0x10140e584f903da 0x29c12c81090832 0xb8c06284f90386 0xd1c32a82e5007a)) (q (w 0x16cc26c8419080a 0x13e43eb81cb09f2 0x11e27c87d6807b 0xb041f480f307c9) (w 0x63442640658b4a 0xcac03287351096 0x1ef43b187b10f22 0x12742de803d081e))) (q (q (w 0x18d406e80bd0176 0x106426c83470caa 0x162c2d9800501ee 0x13e43fb8405091e) (w 0x23b400540658396 0x203c2e082d88143 0x1ccc12e87b88167 0x3541a1840f0166)) (q (w 0x72c27c87f709b2 0x1942dd84590bd2 0x2ce24785850b66 0x2f63b0885f0ed5) (w 0x2f400282690165 0x16142dd84590bd2 0x1fdc06a8065091e 0x13e40e584d90686)))) (q (q (q (w 0xf6207803d0b66 0xf43da885f0f95 0x1942dd84590bd2 0x1fdc2c2834301aa) (w 0x16cc24785bd09b2 0xf620781cb09f2 0x760ca801d0065 0x1362019c04f0e65)) (q (w 0x1cd43968065868a 0x1b541d1875a8167 0x5d43f840bd811e 0x1416f82db017a) (w 0x13e40e58065007a 0x15f205ec00b0b66 0xeec28783610072 0x2c29b80bd0f1e))) (q (q (w 0x13e40e58065007a 0x17a447240398b66 0x123c26c858507de 0x16cc1538353155a) (w 0x2fe01e81cb09f2 0x2fc01c80bd0f69 0x1fc201cc48f093e 0xf400287671042)) (q (w 0x16f416d8767054e 0x2f601e83bb121e 0xd4c3ad819b0f31 0x1d6c0ba87f1054e) (w 0x13e40e5806505b6 0x2f4002803d0b66 0x15f201cc00b0072 0xeba05ec3bb0a1e))))))) (q (q (w 0x1416d876302ea 0x88401c800b007a 0x2fe16084108073 0x2a06cc005007a) (w 0x16f43de40db860e 0x3ae01c873505c2 0xe406c85bd0e71 0xeec48781d081e7)) (q (w 0x16cc07980d90166 0x88401e81cb09f2 0x1cf206cc0eb0072 0x2cc02382e70112) (w 0x72c27c85b30e4e 0xb8406c8039000a 0x73 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,684607623412506665),(3,869289846576422965),(5,172),(6,128657491853445),(7,1148555360443547841),(8,9445602260535011967128),(9,17946687563788351765350593908302725124),(10,128657491853459),(11,128657491853475),(12,1153043564357484640),(14,141574580498257781551788840027215957762054),(15,468400752277372933),(17,117661972045908),(18,1098999269653061789),(20,7379526384184502435972),(21,954878033189175392),(22,95668317429856),(25,140751716122676),(27,1148524020133961767),(28,8449572616559284117545),(29,531481937547378695),(30,495452590369595433),(31,117110941851801),(32,17115859182048210539405743432115732484),(33,66498853138133533479600230),(34,140754603065559),(35,495452588020785193),(36,3800484182882397790244),(37,9445804952206466949184),(39,140751716917332),(40,106114550341728),(42,7231902892548143808645),(44,905311496300576901),(48,1108019663920160987),(50,35667370430758768689618982),(51,900812294115631236),(52,974901),(55,77078245480485829242740833),(61,140753059291281),(62,117110941868213),(63,100067035119783),(64,995415928602173542),(65,140750441865369),(66,6789217065775693553729),(67,1153027619627049113),(69,65893098776080030759108748),(70,1783483732595408962),(71,121501739647029),(73,959376683940782233),(74,15638241382),(75,7416487432919978786868),(77,905323042515001497),(78,1581233),(79,11678236816),(80,9003042552144851140771),(82,9445840957362845180071),(87,1026937271796539457),(90,106115154387097),(94,9445795941158921568352),(95,106115020038240),(98,1841997538375368710),(99,98966247743540),(101,139650929770549),(102,4353931536691911606319),(103,31435797966661145585754117),(104,125907236135081),(105,9261319487176062697524),(107,959382731321753751),(108,7896075718755822788649),(109,106115221422176),(110,688330328327437770552456183826),(111,986375739904565395),(113,8560320675132556468377),(114,70124486732196270763614341),(115,17114521696),(117,7895701916137319489577),(119,968374536876777616),(120,262470491963644309505084358662),(122,574464933872088024874136838246),(124,13423403111),(125,100616656592982),(126,158470228893074475671022075910),(127,122609909063777),(130,9003074083391570215045),(131,127558718357668),(144,572024228724326431),(145,262470492258837264976979705860),(149,58336463623537489036705845),(152,3984965149811403989012),(153,9076626847212990832787),(154,292768063391211537),(156,1026937271796375576),(157,574473397164594660909236666464),(158,8707732492637753712773),(159,98960409002009),(160,140750441849001),(162,532378599609023373089900298342),(164,125904282460184),(165,1112490275312550040),(166,1204381815134998452523554919791654952472264744),(168,990908478402043988),(169,3800484190580187258921),(170,2109620689871344523598971118075908),(171,6493974569610130817120),(174,88521357631584),(176,95668317397088),(177,106113677910112),(180,88521223381088),(182,88521223315552),(183,106113677893728),(184,9003042556543233237125),(185,531485236082286630),(186,106113677860960),(187,106113677795424),(189,5940563246247708852321),(190,4949487368146208599243965267214432),(191,540385181999502115706661357786036221034500),(192,1153043564156158048),(193,12080021529),(195,8523595838),(196,869289847180992665),(199,1026930678283706420),(201,106115154387040),(203,3837377653436489867269),(207,9445732875369163464800),(210,15369281699),(211,262470491963644302907209203716),(214,69218419633346648208646297),(215,999917329072070758),(216,9445881521097921052768),(219,9445701354021337686112),(221,1044945627757707360),(222,8154415732770865184865),(225,31435871632023757810442248),(226,8560307181928007909478),(228,4685941425712683933737),(230,140750441554016),(231,70124191579785292424700040),(233,968384432145981542),(235,140753461944465),(236,100616656707686),(238,1044943977483362406),(239,100617059360870),(240,819750800968704162),(241,70124191570778093102628966),(242,1144045712696524903),(243,819750800968704103),(244,4705974644994263388395753490677863),(249,125908377182378),(250,905332388095271008),(252,83571407069208),(253,9224471039422762508390),(254,887299843549888613),(255,140750441865397),(256,1107986125795041430),(258,74357719574409956944035942),(261,7416415369282788204646),(263,968391031362732128),(269,15369314469),(271,117661972496470),(273,77380255538428507475165389),(275,124804368728166),(276,137450631618704),(277,7896035225944951242888),(278,118210453495961),(279,15772000358),(286,76774648543120772301586518),(290,125354526933077),(292,128657491853511),(293,9002970490146525061156),(294,1031444725486919776),(295,125357748953229),(298,7416419875081774465177),(301,995412628522975285),(303,788225053888381068),(306,75566055071195379098968215),(307,905329638778912864),(313,71333744633736623423758476),(315,1144031963566235676),(317,11879653534),(320,141304358510688),(321,9445602257235738828896),(324,584377824357790933357278576736),(325,120409476538464),(326,633894216818887559941291032672),(327,9445804952206936744094),(329,869294245697396889),(331,139652943274081),(334,140750441873504),(335,15369789542),(336,833265441161150488),(337,106115221495968),(339,17248559200),(340,101167352037528),(343,1153061708849963223),(346,9445764404414980137129),(356,4705994452035039537439940606623880),(368,1876149),(372,60480052568134),(373,981878187859607698),(375,121510330343520),(379,9003002016999425663123),(380,33551602663466231138893870),(386,828761848513462312),(392,108312768168068),(393,109412279795844),(394,116009349562500),(395,124805442584708),(399,106115020202153),(400,828761847708155932),(401,134155184283813),(404,9445804936813304217769),(408,1053968221517553861),(410,1044961021390069893),(411,125908847075461),(412,1026937276964864197),(413,954875284611965060),(414,1941733),(415,15772442726),(416,117110941851817),(419,179226167279687),(420,118210990497894),(421,14362935495),(422,131406874599526),(423,17114718310),(424,105563317854232),(425,17249067104),(426,138002938036308),(427,905331288583503968),(430,14765695045),(433,64984448808766276448477225),(434,117661971939353),(436,1153061709118365792),(437,9445795925764081000544),(439,12886179893),(440,905318643394617489),(441,117111746961541),(442,112710814679172),(446,815241702708772888),(447,120407396073604),(448,109963243167796),(450,864744459064385564),(452,71335183583371458252169318),(453,1153027619291373664),(454,106114684551264),(456,1153052362061488304),(458,137451168661671),(462,14295670821),(464,100066497314844),(466,604186074354943536047022768328),(467,135801901220007),(468,121509793472608),(469,9445804952208547586144),(470,121510330736736),(473,140202699579488),(475,140202699612256),(477,14027399264),(478,114912455172192),(480,14026940512),(481,702631366697082908),(482,116561655931021),(483,4501537032622934777875),(484,12953460894),(488,106114214789216),(492,6494033124647932264501),(493,134152566710405),(494,1153042464376094816),(496,14765695172),(502,138004079018197),(506,1153027619626942617),(510,117112149655684),(515,17113596000),(520,12953518176),(528,11879686302),(531,122610244640864),(534,140202699120736),(542,9002970490151759568997),(544,121510733455456),(545,121510732996704),(547,122609976205408),(548,122610379268192),(549,122610378874976),(551,995415378645057633),(553,995415378107793505),(555,1099004218328064201),(557,572022030372397118),(561,869295345007591577),(563,122609573568608),(564,122610245099616),(565,1153042464845856864),(566,1153043565163184224),(567,1153043565162791008),(568,9445732885816805687392),(569,999920077515260000),(571,77380661420849020255346832),(573,1144036915529629793),(574,328785315336847385),(575,141304291393633),(579,1153027619761234080),(580,140750441676958),(581,73753109117679898526916813),(582,1810651),(583,495452590436704297),(584,743134073442320409),(588,1153043565162668128),(592,1925283),(593,609140252142318296232056881204),(596,9076870068534930620518),(599,1153043564693397600),(606,119860459053203),(607,604179122219364580645621506084),(611,8707894634869326946406),(614,1062977070777794724),(616,14228324449),(622,14228717593),(623,9076870068534930358374),(625,1071984267951915110),(626,9076870065234516426854),(627,100067035111527),(628,15638012006),(630,128108474212454),(633,486445391383535689),(641,16577388646),(642,1049464070926041191),(644,128106594902118),(645,15637749862),(646,16577650790),(651,17114783846),(653,1144031415488200769),(673,134152566489128),(675,869295344202227814),(676,16040943718),(678,8781695138458540515430),(679,140203773485158),(680,16040452198),(682,968389382095683686),(683,117660629770304),(685,905319193217540233),(686,1031442525658071142),(704,1053967671761666148),(705,819752450236145767),(707,125908309942356),(733,8191322703126977765417),(734,495452590638030889),(738,8781442908838841098342),(739,134701919838310),(743,7181475932),(760,16778633379),(767,140754603065566),(768,995415378645057565),(777,9003074083389892231270),(780,9002875899166422573208),(781,134152700993705),(783,65893098789592479042961548),(785,109964048375872),(786,7563980316871830511749),(789,1067479020399337635),(791,106114751733918),(792,609136625364764877852272533606),(793,122606016749714),(794,3350807),(799,105565197139996),(800,869294245495906437),(801,990887036516016261),(802,999917328870736022),(811,11611168925),(812,1099004214770999398),(814,1053962173263577112),(817,14295793757),(819,900808995714924616),(820,140754603163750),(821,1794205),(822,9445804952204587901030),(827,1099008066819752038),(829,729668911339962396),(832,1144003375592931454),(834,69218936178212807294337126),(837,1031434277441839206),(839,125906229502054),(840,95119098536038),(842,1026909785281298532),(843,106114550341785),(845,954852191243370580),(849,94019519832167),(851,9003074085041038983270),(853,100617059221606),(860,729666712316706840),(863,7933059328928937877606),(868,106115154387046),(879,1053962173263609884),(884,100616656568422),(891,963859390498111574),(894,1053962173263970376),(896,9003074083387744747622),(899,729663412841750553),(904,810737003167514676),(907,16577634500),(912,100059853537308),(917,864780198695960640),(920,105564390989864),(925,8560194562796574277764),(929,819744202422255670),(932,8707894651364685750405),(938,106115086336028),(940,17114046611),(943,120407396147332),(950,8043699256026075586624),(953,1053962173867958469),(955,9003002016997143888004),(957,1053962173800874068),(961,108312969625746),(962,486445941139406884),(964,8412471988114417819676),(974,1053962173935091798),(976,1153027619828375705),(978,125908377288837),(980,139652608131198),(981,16443105453),(987,100616656592998),(991,15906611327),(1001,14362542177),(1007,77379812740001846789742768),(1009,62870636617056572025176197),(1010,9224480056518695936147),(1012,137453651640452),(1016,140750441783456),(1019,4058752127205888016406),(1021,109963242963009),(1022,134155184283795),(1023,1108007568553976006),(1024,14362935448),(1025,1941739),(1027,35667370430758769427669033),(1028,1108007568553975958),(1030,100065961246871),(1033,134154714497093),(1036,9445804950007913652393),(1038,833265447134036008),(1039,1049449226176331828),(1041,117108324352147),(1043,56631627382820),(1044,1071965574308085862),(1045,833258850064269364),(1047,11879653440),(1049,138004078960837),(1050,15235457220),(1053,134155184333013),(1055,810737003167514689),(1061,30240126828564),(1063,8412580045369423429668),(1064,2023578),(1065,101167351996575),(1066,9076766468696171503718),(1068,572022031244599351),(1069,134152566710435),(1075,15235514581),(1076,16778649773),(1079,105563317510208),(1081,69826908110910),(1082,7248552027),(1084,99517413531801),(1085,959361839124422803),(1092,117110270763161),(1097,59380540940324),(1099,8560248627436069265541),(1101,1099007517265797316),(1102,87421711753356),(1107,9003042553245503996109),(1108,140754603131115),(1111,93468958580882),(1113,64874877435911),(1114,101167352037478),(1116,1058471818124624012),(1119,6161744002556537618502),(1120,7416419876731041906841),(1122,1108007019066613958),(1123,118209782390937),(1124,1058471818326024355),(1128,118207836004499),(1131,1153051260939010159),(1134,454893802491289620),(1135,8523710556),(1136,14295670948),(1137,1925274),(1138,139650862661685),(1139,134155184300245),(1141,135252212367399),(1145,995381289220677764),(1148,125908377288905),(1151,120960709206197),(1153,792728653515743372),(1155,328789163828871193),(1156,1108007568553484435),(1157,981896880563921043),(1159,1031441426616492230),(1161,106114214789273),(1162,117659824562228),(1163,129757741752521),(1165,1076482915011870838),(1167,1107986675685253289),(1170,6789217030038277103708),(1171,98967321321512),(1172,1925293),(1175,1031417784297619619),(1176,118208037331091),(1178,14295695541),(1179,463904850171043881),(1188,130307497607301),(1194,109964048474176),(1199,959372284752560180),(1200,995408229403304106),(1201,9003038045797384519845),(1202,14362542165),(1208,3837377684775725506565),(1210,2089130),(1212,1099008615502201037),(1213,73752334255336413428293802),(1215,7416383839136856023180),(1217,109961364119576),(1221,9371936876480968237182),(1222,8707894637617837539461),(1226,2007194),(1228,4161200135),(1230,134152566710441),(1231,117110136479877),(1232,16846127317),(1236,604184865318429938479321612420),(1241,1053962173263904832),(1242,1053962173263806516),(1244,2576128492272046993798200480104454),(1245,463926291654434857),(1246,463926292661215268),(1247,1053962173263822902),(1248,486445391383273513),(1249,1053962173263708200),(1250,101167217877125),(1251,8117432171532124684341),(1260,1107991623487627430),(1265,9003074083389556687011),(1275,33551602663466231138893873),(1276,499956736397221924),(1280,59380608049219),(1283,572024230268117079),(1284,572024229194113079),(1289,14499438109751106387972),(1290,968391031162069145),(1292,16846069965),(1294,38387305919409498479984711),(1295,12282405033),(1296,16778502291),(1297,8707854107422362206348),(1302,1098995421161267333),(1305,125356405981249),(1306,16376045605),(1307,887268507200036962),(1310,3984965149812410720297),(1311,486445941139406916),(1321,1099007517265797284),(1322,1026941675615355021),(1326,101165741318280),(1327,134153372082329),(1328,117658147291287),(1334,120960574963893),(1340,9003038045797384519812),(1343,69826908110942),(1348,999917328065290387),(1363,1062977070777934020),(1366,463901001746030614),(1367,4685936917165052977193),(1369,9371972910221762240575),(1371,14832099436),(1389,117110136479907),(1390,98966247579672),(1395,53199119402182096639008866),(1404,995412078766850101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c216855b0205 0x354169821302c2 0xd4c3fb85d90016 0x16f43ca87671566) (w 0x19406c8039008e 0x13e42d9829b01d6 0xe601e80050396 0x1222012c2ef0049)) (q (w 0xb6c3b58175054e 0x11641d984470bd2 0x16cc24785bb0b0a 0x196002803d0072) (w 0x11c17380e70e79 0x11e032803d0072 0xd8a044c03d054d 0x26d2059c0390b66))) (q (q (w 0x642ea85d7071e 0x1cf41d9836908de 0x5d403280390166 0x1c9c0448005007a) (w 0x161708065008e 0xd8c00285bd0f95 0x16ea002c0390b66 0xf401c80050766)) (q (w 0xe64c5800a800b 0x3f405180a903e1 0x11e0c186b2807b 0x19615384470911) (w 0x2392012c0250015 0x3ec37940898196 0xc441f240a38e7e 0x74c44b873a8153)))) (q (q (q (w 0x21541a480630a12 0x8c400540b38a1a 0x72c00e88dc8197 0x7613f80691166) (w 0x2a034c2130015 0x267400540d590f2 0x3ae18f800a81b3 0x2a079c4630015)) (q (w 0x6a400540fb84e2 0x40e137800a81fb 0x2a084c26d0015 0x6d400541838372) (w 0x66e0d1800a830b 0x2a0cec19d0015 0x14e400541a38356 0x6ae11d800a8353))) (q (q (w 0x2a0dac2330015 0x1c400541b98a76 0x1d603a800a80e3 0x2a03bc0770015) (w 0x8d400541d1846e 0x88611c800a8427 0x2a118c26b0015 0x1cc0054215842a)) (q (w 0x8ce299800a80e7 0x2a10bc2170015 0x98400542198432 0x8de131800a846b) (w 0x2a11cc2750015 0x8440054225844a 0x1ae035800a8423 0x2a036c06d0015))))) (q (q (q (q (w 0x24a4005423b90d2 0x95e210800a847f 0x2a12cc9030015 0x25ec005425d87b2) (w 0x98e4b0800a84c3 0x2a134c4bd0015 0x1fc4005426b8eda 0x9be2f8800a84db)) (q (w 0x2a138cae70015 0x187c00542759192 0xb5e56d800a854b 0x2a16cc62b0015) (w 0x195c00542e3866a 0xc1e32c800a85cb 0x2a185c3710015 0x26c005431f9216))) (q (q (w 0xcd6312800a8137 0x2a1a2c3db0015 0x97c00540d181a2 0x15602a800a84bf) (w 0x2a1afc6190015 0xad4005436190b6 0x6260c4800a856b 0x2a1b1c7ab0015)) (q (w 0x190c00543698d16 0xdee336800a86e3 0x2a1d1c68f0015 0x8bc0054007800e) (w 0xebe348800a845f 0x2a0f1c1e30015 0x21ec00543bf898e 0xf664cf800a87ab)))) (q (q (q (w 0x2a1edc6410015 0x1e8400543df938a 0xfbe45c800a87d3 0x2a043c0870015) (w 0x4f40054085810a 0xfc63a4800a827b 0x2a147c28f0015 0x394005425584aa)) (q (w 0x22e045800a81cb 0x2a139c2730015 0x6b400542938526 0x6b60cd87828017) (w 0xff216cc2d90989 0x1c1c35c43fb830a 0x109600a800d0843 0xfee1b083fb0531))) (q (q (w 0x167c1ec826f07f9 0x6140cd83fc8857 0x111e12287b48863 0x11463a584170d69) (w 0xc441f2840f0d35 0xd143954455862a 0x294a22fc36114be 0x85c29344638a22)) (q (w 0x5c21242178966 0x1196044873c884b 0x1e3a0f4c1e90419 0x270a106c6bb082e) (w 0xcf455344798352 0x124e03481b4891f 0x29b224ac4170f71 0x92c11e449787f6)))))) (q (q (q (q (q (w 0x6343e580f70816 0x16a41fe88e105c2 0x22439e849507b2 0x1cf424a85a906c2) (w 0x72c0cb423d8112 0x8f2020c4ff0082 0x69405041978836 0x7fe15381fe8143)) (q (w 0x4ba11ec2df0e4d 0x10c41f2449580ee 0xeb224dc5a90863 0x151c07944a58836) (w 0x1a5c2ee823a894f 0x101448486e28957 0x25d416982970b2e 0x1a416884ab0236))) (q (q (w 0xb7c0ba869702be 0x1b841b182f682bf 0x1c41cb8007013e 0x44c16f82690736) (w 0x1914371439782be 0x181c14b80890786 0x27c181897f054e 0x44c1cb81d100d2)) (q (w 0x1c8404e80c10186 0xb7c178815f01e6 0x19ec2cb826e8187 0xf2c322805907ee) (w 0x22437083c30dc6 0x50c1818607000e 0x1c8404e86330236 0xb7c178815f01e6)))) (q (q (q (w 0x200c0d486de80b3 0x16616f80590186 0x1c51e835d0dc1 0x57c48986cd09fe) (w 0xb7c19e86e70a52 0x27c3c1813c8187 0x1b8c473836307c2 0x1c04486e10786)) (q (w 0x9bc06186070cf6 0x45c21481190606 0x1c8404e80590bba 0xb7c178815f01e6) (w 0x258c12781aa80b3 0x45e3d28a2d07ca 0x265408b88d10cf5 0x1b841e186e30796))) (q (q (w 0x181c10a80070112 0x1c8404e830305a2 0xb7c178815f01e6 0x2adc044405980b2) (w 0x16430385290186 0x16604e815f0606 0x13c424f835d096d 0x10bc32240438086)) (q (w 0x10c4738995101a 0xa6c20286e3079a 0x1c370833d0dce 0x10cc40181a90dbe) (w 0x14a402c82a711be 0x27418186070112 0x4c098404385be 0x1d7c366801b09fe))))) (q (q (q (q (w 0x10c39082d50572 0xbc418182fd054e 0x1643568679013a 0x107c19e86e70a52) (w 0x6a436f85dd04de 0x1ab2009c80305be 0xb7c02c801b8836 0x10c11d80508087)) (q (w 0x200c0d486df0bba 0x1b52009c2df0026 0x10e16d82df00b2 0x164044c4170d59) (w 0x45e27889248187 0x27406182930da1 0xb8437340898112 0x2bc07386ea8187))) (q (q (w 0x1b4406183d7096a 0x103c04486d505b6 0xdaa044c4010dc6 0xf0c37140c38206) (w 0x39e28b850d0dd6 0x4c6153826704d9 0x4f62a880690b89 0x1b420a1c0fd0521)) (q (w 0x8c4005415f8086 0x99e1e585548017 0x36214bc0890641 0x12941f140d98b52) (w 0xb542ee83218dbe 0x1b6c158814514c2 0x6340f689070382 0xbcc14c83fb045e)))) (q (q (q (w 0x1b4c28182b70d5a 0x13fc04486e10b52 0x258a0a2c3a30dce 0x19ec16a806f10aa) (w 0x17641a7840707f6 0xb3437583d911c2 0x51414d80e705ce 0x1b8436a82970b52)) (q (w 0x1be0f583a30112 0x51625d83190935 0x6342d485a3093a 0x7b604486e111c2) (w 0x1b842ee8a190dbd 0x8bc1fd81ed0112 0x22437085a901ce 0x39e1d186e709fe))) (q (q (w 0x7ec274834d0aed 0x11f41dc82cf0db6 0x95c0e0809f04c2 0x30408982b10d56) (w 0x25e414c818d0a06 0x22437085a907f6 0x27e429580f083db 0x61c2f584bf08c2)) (q (w 0x1b8c13b86eb0242 0xb5407685cb0bb2 0x19e41c381ed1046 0xe8c37384ff0dae) (w 0xa640c683fb026a 0x3c604486e10b52 0x1b7c090c5dd0fd1 0x8bc1ec867b01e2))))))) (q (q (q (q (q (q (w 0xadc35680890dc2 0x1b5403780e70da6 0x364366406f852e 0x1be04486e100de) (w 0x1bc04482d70dc1 0x39e19e867680df 0x6aa037c06f0c7d 0x27c134827b00e2)) (q (w 0xb5403481190226 0xb8431f40f185a6 0x22447086e08227 0x63412541198c7e) (w 0x44c373806f0232 0x18fc04486e10b52 0x18fc04486e10856 0x1b842d4832080df))) (q (q (w 0xfc41ba41138112 0xf3c22980a10372 0x16941f28835079a 0x46604486e10656) (w 0xfc40dc82330dbd 0xf341e780a10cf6 0x22437085a50b42 0x28408c83e68143)) (q (w 0x22437085a50656 0x28420c86da8143 0x278c10a81f28143 0x23cc17b41198b4a) (w 0x1774419811b005e 0x8ec1688273036a 0x9b4028816300d2 0x22437085a5039a)))) (q (q (q (w 0x104419e809d054e 0x3a017c0a100de 0x144181400f8bb2 0x14403489748143) (w 0x27403786070606 0x3c037411b80de 0x1c410181aa801f 0x1b7c17f81a900f6)) (q (w 0x3c2fa847508ee 0x170430388a9008a 0xaba007c06f04f2 0x2c413640458b82) (w 0xc642be850506b6 0x1e244e088270a52 0xee413e800f0d9a 0x22a402286df08ee))) (q (q (w 0x17ec29f82e90686 0x1bc30386690b82 0x1b4a022c02f0dce 0x201c26a86d1006e) (w 0x127c29f80450b5e 0x1bc30386690bf6 0x3c36684ff0b82 0x3e2ec802f0dce)) (q (w 0x3c37184050235 0x2241a086e0801f 0x129436f403780de 0x8fc04486e1091a) (w 0x22419186e0808b 0x6a403a81aa80f7 0xf3c13786df0cf6 0x224370859f079a))))) (q (q (q (q (w 0xf8c037823f013a 0xaec356804500f6 0x11603780890dc2 0xbf40ef86970035) (w 0x2740228411116a 0x304457407580de 0xaac15686a305a2 0x1a8c34b82a880f7)) (q (w 0x1ec2cb82d30476 0x27403a804505fa 0x1b42022c1eb00de 0x1bc02cc2c100b2) (w 0x2384248804080eb 0xbc37386d70cf2 0x72c00786eb0786 0x1ab416580890dc2))) (q (q (w 0x10636981eb00ea 0xf2c16a85dd0225 0x3c37583c30dc6 0x1b6a03ac0890dc2) (w 0x1d44068555083a 0xf2c0f586ad0596 0x1bac36983c30dc6 0x8bc04486e1001e)) (q (w 0x1bc02c80450082 0x6e021801a8083 0x1bc20889350da2 0x10602080890dc2) (w 0x1a41b589630369 0xa9c1e880510026 0x1b44037809d005e 0xf2c02086cd006e)))) (q (q (q (w 0x3c37583c30dc6 0xbe20d80890dc2 0x104366803702bd 0x10c01786ac8087) (w 0x6ac0fb8576805f 0x79405680b70026 0xaa442981d502f6 0xae405a823f0546)) (q (w 0xbc36981930d92 0x10436680370da2 0x3e037809d001e 0xa9c009c05104d9) (w 0xd8c368801b005f 0x224370800f0b52 0x2074377400f80de 0x1b2a00dc2f1058a))) (q (q (w 0x10143e04037832e 0xb941a284551262 0x27c03480ca8083 0x1cc0c2889d04ae) (w 0x1042c88a210d02 0xb74007830b05ca 0x146c3dc84170d96 0xea422187a88083)) (q (w 0x105c36581690072 0x10e16e800e8073 0x146c3dc80410072 0x1060b7800e8073) (w 0x1a5c114805f0215 0xb0414a859106c6 0x11601b83db0d02 0xb04022819b0521)))))) (q (q (q (q (q (w 0x1b2a01bc76b006e 0xda022c197007e 0x24406b40378072 0x104c3dc403980ce) (w 0x11601b8799008a 0xde01b84130f31 0x1ee202cc5a906bd 0x1143b580370a36)) (q (w 0x844497403788ca 0xbbc007404583b6 0x19e0d081ce80bf 0x3a012c02506dd) (w 0x6c401b406f82d2 0x1ee1e588f880eb 0x1bca044c1a304bd 0x2be439340ad870a))) (q (q (w 0x270c18981f4816f 0x5c0068015084a 0x13c427c87048183 0x1d9c05787b481af) (w 0x46e20b83648227 0xe2c10e816305d5 0x274136802f04d2 0x4161978104826b)) (q (w 0x57e03480510021 0x58e2d283ad114d 0xb6c0b4c8ff008d 0x3dc40084dd075a) (w 0x5bc24a417b8836 0x64e1d682df001e 0xeb40c98a6d008d 0x3dc40083cb0836)))) (q (q (q (w 0x5ec3ad419389ba 0xc7c333417b8326 0x5bc14582e506e2 0xb6c3ad82df001e) (w 0x20040b4817b0836 0x10a0b4c4dd01ee 0x13740b4816f85de 0xa9c09a41938836)) (q (w 0x5a40bd84410dfa 0x64c3ad841b09ba 0x103c0ba800682d3 0x1bf2003c1690d76) (w 0x199c11f866b06e6 0x3c0b382e507aa 0x1aec003878f05be 0x624007400782d2))) (q (q (w 0x1c396417b85be 0xf3444d879c800f 0x626195859508ae 0x281a0c9c445001d) (w 0x1dc51141978b9a 0x6b60d684308343 0x164c2c883950389 0x6e6335800e8363)) (q (w 0x3a0d0c3270341 0x6e44d9412b8256 0xb7c19e800f0342 0x68611780b70e4e) (w 0x149a0e2c2df0159 0x109c23741cd80fe 0x110414483c1013e 0x15442a480510662))))) (q (q (q (q (w 0x73e15385a50d4e 0xa320edc4690031 0x4bc00741df854e 0xf3422083e2825f) (w 0x7ce2d4849683db 0x7de13c82a70505 0xbc42e682df0255 0x7ee1d980368257)) (q (w 0x92424585a102c5 0xeec287890f1136 0x58e2d2824d0656 0x1092101c353006d) (w 0x54422183a9047e 0x10e39980f70086 0xdc02185870271 0x11fc399803306a6))) (q (q (w 0xb6c17885e30066 0x113c08683348087 0x1d6424682d50d36 0x3c17281510bb2) (w 0x10c01b835305ba 0x10e16d80330e66 0x84a09cc2df0e65 0x103c021415189ce)) (q (w 0x1ac0d181aa843b 0x6aa048c09104f6 0x1c6038839f03fa 0x7f62d283790915) (w 0x29615980a513b1 0x3a114c3b7006d 0x1340e1402d805a 0x163c22483e2809b)))) (q (q (q (w 0x10c3b041c38b36 0x2be05780428467 0x26320b4c41d02d1 0x143442a41b38366) (w 0x9361fe8a6c8497 0xad202ac06b00a9 0x144407142738206 0x1160d2804481c7)) (q (w 0x4ea13bc5dd0fc9 0x69416c413b89da 0x48e184812284f3 0x77a08cc1a50231) (w 0x271c1b741df841e 0x6262d08188841f 0x4d213ec5ad0bd1 0x176401b413586f2))) (q (q (w 0xa262e180368507 0xda145c5c1006d 0x175c01b428d8baa 0xa5e28b8036852b) (w 0xda14cc607006d 0x152c01b42a3869e 0xaae2a980368553 0xda156c54f006d)) (q (w 0x10b401b42818502 0xac62ff8036855f 0xda15ac5fb006d 0x17e401b42cd8bfa) (w 0x7962f181e4806f 0x11fa167c5e308f5 0x43c00742d78bc6 0x47e08f800e821f)))))))) (q (q (q (q (q (q (q (w 0x3a086c10d001d 0x113400741118222 0x1de03b800e85b3 0x3a0b3c167001d) (w 0x5ac007416582ca 0x1ce039800e82d7 0x3a036c06d001d 0x564007415b82b6)) (q (w 0xb96221800e82b3 0x3a175c3a9001d 0x574007416d82da 0x4a6094800e82bb) (w 0x3a096c12d001d 0x4940074127824e 0x1e608e8078801f 0x114a092c11d02f1))) (q (q (w 0x28040a6411d823a 0x5e615582b4829b 0xca2177c803051d 0x16740c542f384f6) (w 0x5b41de80b88317 0xbde0398089013e 0x68e0ce81a30e55 0x9bc395805b05ed)) (q (w 0x2654086810f04f6 0x1b405c405b8b22 0xbde088812884f7 0x1caa185c10f11c5) (w 0x51c1674313821e 0xb4218fc3f9059f 0x17c1f04321821a 0xca60c9883a8647)))) (q (q (q (w 0x95a195c4e90755 0xcd62be847102ba 0xd0614581fb1011 0x62e10a818b04dd) (w 0x99e13382cf035d 0xbfc18186970595 0x5408a80de859f 0x4560a3826481bf)) (q (w 0xa8c14c82970569 0x92425441478506 0xa5c2ce8295051a 0xd1628183a684cb) (w 0x20a1a6c2890599 0xa342c04083854e 0x10944d9434f852a 0xd6e15582b086a7))) (q (q (w 0x14541dd82a71031 0x36e02880da86bb 0x79c1afc8df0545 0x50e29484330286) (w 0x26cc00280850545 0x6421189bf1386 0x147c2b0853f0732 0x81a042c0bf0ac6)) (q (w 0x50c04281e781fa 0x2162b2855f02c2 0x2140a1c8df0555 0xa8a042c5290866) (w 0x105c05786af0b7a 0x141af43658a7e 0x114422383650de6 0x36c1a98441009e))))) (q (q (q (q (w 0xe6429484330286 0xcf428f85610a7e 0x5cc1514143810a 0x111c2d9853f11be) (w 0x36c1a9844108a2 0x50c0f381c104a6 0xe642948433010a 0xcf42b2851f0abe)) (q (w 0x237c08b82a2810b 0xcf429484330ece 0x35c492858081b7 0x10cc16e8a1f05ca) (w 0xe6429480af0546 0x36c19e80850a3e 0x21604281ff126a 0xb9402782dd10dd))) (q (q (w 0x15841cc83530882 0x10cc1af40d78a3e 0x123430040db8a52 0x144e141178732) (w 0x36c08b82e5137e 0xadc28f853f0732 0x21604280d70586 0x5c00a83150151)) (q (w 0x2a622085a9001a 0x21628f8399010a 0x35e15080050d69 0x237c050c2ab0141) (w 0x15942b085290866 0x237c0a34085810a 0x1aea06dc5290866 0x139208bc4dd0826)))) (q (q (q (w 0x92400b8015062e 0xd6c0284143801a 0xad20b9c2a70896 0xa2c3ff41c18512) (w 0xafc20841e783f6 0xb7c16e89b51366 0x11041cc88031386 0x54c4df425380be)) (q (w 0x26d44d981ff01b6 0x79c37b82df05ba 0x3400b80150dfa 0xe6440185810492) (w 0x36e129805f0882 0x94e0fd828b006d 0xac2161c2df05c9 0x5d40fd80190ac6))) (q (q (w 0x104c36087b10466 0x36c10181690812 0xa5414686fc862f 0x1bf4161872c86b7) (w 0xc5c1cc851f010a 0x163c51a872c86bf 0x1d401b82df1126 0x14a437e842305ca)) (q (w 0x80c1cc835b06be 0x1ef201bc803062e 0x1e54101825307fe 0xdc1a780db0f6a) (w 0xb0c39c40db8732 0x36c28f80850b02 0xde19e8399006e 0xd6206dc1fb0561)))))) (q (q (q (q (q (w 0x92400b80150622 0xe64297850f1292 0x6ea161c0370776 0x5400683110492) (w 0x1004027400d802e 0x224c0ca89b502de 0x6ee1cc85291366 0x270c0dd81730605)) (q (w 0x342b684e90a2a 0xdc10183990b02 0x1e72006c8030586 0x361cc800d1006) (w 0x80c00684230561 0x1f7a006c20301b6 0x157c01b83bb0406 0x1cd206dc00d0aca))) (q (q (w 0xb0e04781bb8802 0x76c16182df0065 0x2141dd80b702e6 0xdc06d82e50882) (w 0xb9416e8203001a 0x105c021400d81b6 0x3201bc1f90067 0x43c094400d8f7e)) (q (w 0x216127812e8087 0x99a06dc05f03e5 0x182040c8ff0102 0x6bc125850d044e) (w 0x1861e58a2d04ce 0x4ba042c0850645 0x52c48f417394aa 0x3d434b414b83aa)))) (q (q (q (w 0x6be08782d481eb 0x16541e981710629 0x756039812e82e3 0x76e15182990569) (w 0xe641c787e30355 0x94c1a5406b80d6 0x73427242278952 0x73614b82ad051a)) (q (w 0x76a161c2a30569 0xc5614b82a304ca 0x1954509863501b9 0x102439a40dd8ca2) (w 0x26d218bc2b103f6 0x15e4191c8030352 0x8a418b872d0776 0xc5e15882af0792))) (q (q (w 0xb521a7c06d013d 0x3741a34359821a 0x86403981d086b7 0x44408785810d2a) (w 0xd96141823a86bf 0xce21b7c28306b1 0x614029803500d6 0x4bc4bf810f0d2a)) (q (w 0x27c0368165001e 0xb74137836f04ae 0x44c223828306ca 0xc2c3b9403585e2) (w 0x2419483e514f2 0xd421585a90013 0x14c1ec869480a7 0xb7401a85a906c2))))) (q (q (q (q (w 0x14e0b5809e806b 0x44e49a84170f69 0x235a052c2890149 0x77c0db80050792) (w 0xa9c3b341858776 0xb54086809e836f 0xce6087800e83bf 0x1a520d8c4e90361)) (q (w 0x1dc097437180e6 0x3fa1c5c2d906e7 0xa0c15882b50516 0x434020848881ff) (w 0x14fc00282a2856b 0xc0c2338578871f 0x11b4234817c872b 0x6141e5800d1006))) (q (q (w 0xeec3da87bd0b52 0x1d440b484170816 0x44c15f87050566 0x106c01a8767054e) (w 0x21e14c80868227 0xa4c01a809d0ecd 0x44c36380350ece 0x44e08882d4806b)) (q (w 0x5f618182af0791 0xbac093810d0911 0x17742ed858100ee 0x8d40ef41278082) (w 0x1d9c0c2c30301f6 0x1040938184846b 0x17c04241278ece 0x61601a8a32810b)))) (q (q (q (w 0x4a4097810f06e1 0x1ce416d81268567 0xbf2093c1b7006a 0x49a0dbc2310572) (w 0x59c1224127830a 0x1d9c3da8283046a 0x6f20c2c7670532 0x89400741bd842a)) (q (w 0xbf41e4810d05a2 0x1ac0de422582ce 0x444087844f04c6 0x6f6036812f001e) (w 0x61401a812b0e71 0x49e3b381270f6a 0xf242c0810d11c5 0xc0c159819305b2))) (q (q (w 0x27a0c2c1270ece 0x5ac0ad823586ca 0xf2410a8320848b 0x6163b38303030a) (w 0x22604482590d29 0x444087811f0116 0xf2401a806905a2 0x6140b5815b013e)) (q (w 0xd7c168408b8ece 0x176c10c880304de 0xbda0c2c09d0b02 0x1d9c1c581850326) (w 0x2241524127824e 0xb44088810f023e 0x5ac0ad809f00d2 0x1d9c01a812705f6))))))) (q (q (q (q (q (q (w 0x1a413140898116 0x444086844f013e 0x14fc00282ac8117 0x1ce416d8088821b) (w 0xf740424089806a 0xd416f8738824f 0x3a41a040358112 0x616157819e8113)) (q (w 0x1420cfc00d08d9 0x121c15c8289123e 0xe4418a42598502 0x5e2131c29909d2) (w 0x23c10741798506 0x8cc02f820e855b 0x1caa159c06f055a 0xf7c14880e10336))) (q (q (w 0x38615b82890402 0x34157838f051d 0x38423580190e7e 0x8cc10186230776) (w 0x1bc159872701b6 0xd3c09740e18de6 0x27a100c36f06ca 0xafe1b282b386de)) (q (w 0xa0c137810f0e21 0xbee141826e85ef 0x65418ac4130e59 0x70614181c08643) (w 0x784102434f8546 0x9bc0bc849d04a6 0x12425d82970506 0x80c16d872d063a)))) (q (q (q (w 0xc8427f838f0536 0x1c944de834e840b 0xc8410182db0e5a 0x50a102c035040a) (w 0xafc0f0807503ae 0xa0c13781c1045e 0xa8c14b820306ca 0x15f20a1c89300eb)) (q (w 0xafc28283c10472 0x75e294820300ea 0x15ea0a1c0350286 0xafc28283c10472) (w 0x7861c7820300ea 0x7843a284f300e9 0xa4415b81d7006a 0x1d61028143031a))) (q (q (w 0xaac2ad827b013d 0x341578257051e 0x1d41dd846b0032 0x1d6070806f0406) (w 0x50e03a84130df1 0x3406082a9051d 0x11ac157822905d6 0x50c10183bb0032)) (q (w 0x66070806f00ea 0x17c0378203024d 0x27a00cc0190466 0xf0415781c302f2) (w 0x1d6101846b08de 0x3060ae816d0469 0x8cc03ac05f00ea 0x38600c86b7082e))))) (q (q (q (q (w 0x2592093c0c10401 0x109414682a904a6 0x49c10182e505d6 0x4bc03982f6824f) (w 0xb6c119805f0252 0x8cc06d80c1024e 0x6600c80e1024e 0x3860fd838f0561)) (q (w 0x8f407088c70e7d 0x2640c240e18032 0x8cc07085568133 0x43412940e18406) (w 0x1cfc1d68249051a 0x7b404488ff03ce 0xcfc0e640898b52 0x1d8c3ad834b02a6))) (q (q (w 0x264177410d8e7e 0x2224154810d0776 0x2241d680a9001a 0xd400c823d01c2) (w 0x6411e80e103e6 0x102c3b140898406 0x94a054c0890d6e 0x492070c28d0552)) (q (w 0x110408a846f0932 0x12bc0708353052a 0x2a40fd83410796 0x1adc00c84170466) (w 0x6b2044c2030112 0xb7400c40a98b52 0x1bca044c0890033 0x83a00cc0890032)))) (q (q (q (w 0x2074148408980de 0x26cc114846c81c3 0x30c00688030352 0x64209875b0776) (w 0xaca061c2030466 0x1cac039805504be 0xc6c2e881a70176 0x6340c881990632)) (q (w 0x1e1451f85e10b9e 0xa0c13787570d12 0xb7c03a80c2821b 0x36406141158e4e) (w 0xb32061c019022a 0x4560fd828b0506 0xbca042c06f0109 0x2661dd82a30132))) (q (q (w 0x1bc036805d02ad 0x17616e82bf0206 0x17410f84010465 0xeec0cf836a80bb) (w 0x1741018114824b 0x26200cc0190186 0xf5c1be405d8406 0x16204cc6b301fa)) (q (w 0x6202cc5a90c36 0x6606182dd00ea 0x10403ac28104d9 0xb7c35940c38032) (w 0x6403a8175022b 0xe3c18b40758186 0x5d41fa40c38502 0x6a432e41278502)))))) (q (q (q (q (q (w 0xac41ca82291006 0x1abc140838f013a 0x1d600c8075024e 0xbc414e82bb0e41) (w 0x1c920a1c0190502 0x49c0a182df0106 0x10418140838032 0x1acc04e82df024f)) (q (w 0x1ad400c8281014a 0x212a03ac0750106 0x20e09381950192 0x93417781a9002d) (w 0x46c1ec838f072a 0xf2411481fb0502 0x112c04180c3055e 0xabc1e4830308ce))) (q (q (w 0x6a44df40838502 0x20c155828f05de 0xf24181805108ce 0x20e14082af0452) (w 0x20c15882ab0025 0x4e01a80190502 0x142041c28102f9 0x4c144808302f2)) (q (w 0x20e00c828100ea 0x4c04182830699 0x4e03a80190502 0xaac14782ef08f1) (w 0xabc140805108ce 0x27414083030452 0x28415840758032 0xa04009809d00ea)))) (q (q (q (w 0x57c16940138032 0xbfa03ac2830502 0xb1403a40838462 0xa0404182810282) (w 0x6412c80130032 0x8c409340138026 0x26ec1e3835a8033 0x1c9a03ac49f0396)) (q (w 0x28610e8083838a 0x30e119840f0025 0x8ca053c0a703e1 0x156c05c40c9881e) (w 0x59415f40b9813e 0x1c9c0a288e08237 0x168a0a1c4ff05be 0x50c24e849f052e))) (q (q (w 0x16a4141842b146a 0x1bcc01a82df0e4e 0x50e0618013015a 0xb541c581111369) (w 0xb74141811b047e 0x50c0618add05b6 0x2a605488e0828b 0x10ac05482dd0011)) (q (w 0x5140a180c30b52 0x270c18585428153 0x16a40f982d90326 0x51620d80128287) (w 0x46c10040a98152 0x55e14b82c282a7 0x20bc393811b04b9 0x3820aec72705be))))) (q (q (q (q (w 0x7ac0ae80e181fa 0x74403682be82bb 0x26cc135880302bf 0x20bc0a982d90326) (w 0xb7c35b815d0466 0x7ac35b80e10e4e 0x43c048837481c3 0x44c16a82bf1366)) (q (w 0xa0c0868529047e 0x43639382df05f6 0x26cc0d483b900e1 0x177c11f8113057e) (w 0xb7c141810d0866 0x44c1a940718e4e 0x9c0918387047e 0xa0c43a8a3f0f0a))) (q (q (w 0xb6451140278b9e 0xafc4d9877300da 0x9c294823f0226 0x9e3ad828307ae) (w 0x1dcc03681a91445 0x8fc08982bf1366 0x9c219810d8506 0x3dc41780710eb6)) (q (w 0xd4a013c72705be 0x1d6c08682d90326 0x9c27884fd045e 0x38407b872705be) (w 0x4c01a80c301b2 0xbdc00740278152 0xafc08d806d00aa 0x1c651f831905b6)))) (q (q (q (w 0x354038843302a5 0x3f41be407185ba 0xf5c03882db0d66 0x26d410c815e80e3) (w 0x40c0a982d90326 0x354038852905b6 0xb6c04c407185ba 0x1c610e80710133)) (q (w 0xb640c9822f1369 0x13c406a82db02a6 0x874038809905ba 0x9c0548013006a) (w 0xbdc199805480e3 0x44c11f82d5136a 0x16416d8283057e 0x8cc07b80a905ba))) (q (q (w 0x9e0138071082e 0x76409981a30415 0x56404f4055857a 0x18bc07a405982ca) (w 0xa641f4407194ba 0x14e0ad80528133 0x18c28480710215 0xa8c04e826280e3)) (q (w 0x30e0b383008153 0x30c17f82310d5d 0x38604e825c8187 0x9b2061c2990185) (w 0x9c0b380f58532 0xa6412280108217 0x44410c865c8023 0x42086c2d505a6))))))))) (q (q (q (q (q (q (q (q (w 0x9c08586af0572 0x6a061c0270186 0x30c013811505be 0x45404c80268217) (w 0x7204cc0c30216 0x760ca84ff0092 0xa6404e8365059d 0x9c15d80c383d6)) (q (w 0x1ac09740998132 0x3ec036816b06ea 0xb5415f810d021e 0x1acc16f828305f6) (w 0xbfa035c0270132 0x9c0358299013a 0x70407b801080d7 0x56c0b5809f0556))) (q (q (w 0xb42008c29901ea 0x440134099823e 0x3dc02382df00d6 0x354182401180d6) (w 0x1ac07586ae80d7 0x35a035c2f10542 0x29407f82ff0a7e 0xbc414c809d02ae)) (q (w 0x4c043828305aa 0x460a280270022 0x6c2009c14b00a5 0xc6442740278536) (w 0x10402f83dc80a7 0x20ac0384087854e 0x1cfc463876280e3 0x35e12881e4814b)))) (q (q (q (w 0x3d6462831f07e5 0x8ca07dc49300b1 0x1ac39940ff82f6 0x8cc37f80f701fe) (w 0xb7c00c40ff881e 0x5a43594019854e 0x49200cc01901d6 0x16b400c835d1236)) (q (w 0xa9c08180110b9a 0x5a41a8401983ee 0x92075c0190022 0x1c9a085c2df00b6) (w 0x42e085810d81b2 0x4fa08ac2dd01b5 0x42c08a835105b6 0x3ae008801901d6))) (q (q (w 0x1c9c16f805f0111 0x6600c80eb0126 0x212049c2df0109 0x66075801905ba) (w 0x209c0c688bf0411 0x26d2042c49f09e2 0x78c192822f0242 0xd0c18c809b010a)) (q (w 0xd400885ad03ea 0xd5c19681030a2a 0x26e075801900c6 0x27c05c82df00d9) (w 0x20ec2e380df02c2 0x26c11782490882 0xcb404281e30622 0xd5c1a18319064a))))) (q (q (q (q (w 0xeec28a806303ea 0x40c2d680eb0032 0x1aba00cc011006a 0x1bba036c01902d2) (w 0x1bba042c2db022a 0x6437980bf0126 0x24c036409b80da 0x1b40f986ee80db)) (q (w 0x1b600c809b02de 0x1e2049c2df010d 0x84406581b50352 0x93402881770336) (w 0x21c153809d07ba 0xa9c09a405187b2 0x14422083ad1386 0x1b400c80930dde))) (q (q (w 0x14404286f280a3 0x1cc18940198032 0x1082028c12f0252 0x4a4097810f00e6) (w 0x1cc087831080db 0x9bc09783e10252 0xa9c09340799342 0xb7c043c09d010b)) (q (w 0x26e04e838c8127 0xd8c11d81ed01a5 0xbe049823f005e 0xf941d682690621) (w 0x10ac1b081f303da 0xbe01785a907b2 0x8f2049c3a10e85 0x8f205cc2dd03e6)))) (q (q (q (w 0x14c1f240bf85ba 0x16a41fd8a35045e 0x5bc11e89b3005e 0xbc05c8441075a) (w 0x74205cc0db00a7 0x1a416a8529023e 0xc640168a3d046e 0x164413783e100a2)) (q (w 0x1c9c02f84ff004a 0xbc01a80190172 0x43c383402580a6 0x9bc1f0832d05aa) (w 0xa9205cc05f1342 0x4b411b80690222 0xf840b9824f005a 0x441a8805f0172))) (q (q (w 0x36c00c802503d6 0x1e200cc02f00a6 0x14c02f801900de 0x9620b82328033) (w 0xbe00883510032 0x14e013824b08bd 0x1d8c463873f00ea 0x33c20984010eb6)) (q (w 0x8cc2d685cd087e 0x6405786890eae 0x7ac01780f70022 0x2bc11e803509fe) (w 0x1d6a05cc0110032 0x3f420980cb84aa 0x8f437980f70542 0x6405782330172)))))) (q (q (q (q (q (w 0x26c017c02f0022 0x11a05cc02f02ea 0x1aba067c0b905be 0xbc1538141082e) (w 0x13a2069c0b9019e 0x15e42be853f0b7a 0x105c35a81170776 0xa9c0ff88df0a52)) (q (w 0x33c069843f013a 0xd400c80110172 0xa9c02740b9805e 0x4e405c8019005e) (w 0x21c017c0b90032 0x21e20b8350809f 0x4405786f301aa 0x21a05cc04f0032))) (q (q (w 0x20bc12e80cf80de 0x13c39386f3005e 0x4405c8019015e 0x1a404c81d08173) (w 0x4402780868133 0x127c4b8807481a7 0x1d6c3b180a500a6 0x7ac39384130802)) (q (w 0x2bc344875709fe 0x2e42e680d301ee 0x13c01a80110b5a 0x2bc02782ad0032) (w 0xbc069806f0032 0x43c34d402f8022 0x14e097812900e6 0x64017804f0465)))) (q (q (q (w 0x16441b181de8033 0x13e2078018805f 0xd4203ac22d0e69 0x1c439640a58836) (w 0x6bc38840718dde 0x101400c40af84de 0x3c03b83548173 0x6f4027808b05aa)) (q (w 0x44400b400f8032 0x4bc094805300ee 0x13c04e822f001e 0x143407a400f82ce) (w 0x8bc124879d0796 0xe2c00880190326 0x22e0b3807902ce 0x1972007c0b9001e))) (q (q (w 0x1972069c2d90326 0xb4413080db8222 0x5ac04f802f00d2 0x27411782fd02b6) (w 0x1b040f582870596 0x99c4c140df809e 0x1b0400c80110326 0x1acc2d488e7009e)) (q (w 0x1b0436183cb01be 0x3e02780b9001e 0x22c06fc0ff0031 0x22e0078019080a) (w 0x34c1c580db0251 0x5ac09e809e81a7 0x1b0411780d302b6 0x22c3578231009e))))) (q (q (q (q (w 0x129c360400f801e 0x1972045c00f009e 0x1a42cf85dd04c2 0xf2404f802f0476) (w 0x8fc069815b02d6 0x3c04584a701b7 0x1ccc1608224801f 0x1b043a580df003a)) (q (w 0x6fa045c04f006a 0x12840da82a500e6 0x7439040df8432 0x2ba00ec2f1006a) (w 0x165c38b872d065a 0xf2c03c80f50832 0x59c00c80110e6a 0x10144dd8343007e))) (q (q (w 0xd400c801d0eaa 0x2be007808b001e 0x14a448980df1385 0xe2c219819311be) (w 0x37e04e801102ce 0x1ac06f816700f1 0x3c045804f015e 0xd1c01080dc80d7)) (q (w 0x209c02481ef0176 0xd844dd818d0d72 0x1acc2d483d906fa 0x16d4027801d0396) (w 0x101401a84f10cea 0x1ad400c800f0116 0x9c200ec01100d6 0x27c03482d1023e)))) (q (q (q (w 0x8fc069815b02d6 0x13c400e86af0462 0xd424f808b00d6 0x59c079400f801e) (w 0x36c360400f801e 0x27a007c04f001e 0x56c0b583c90132 0x8620d8018803b)) (q (w 0x4e15c8013036d 0x1ca2007c021001d 0xc342c6827f01b2 0x16b40278775061e) (w 0x1ca2024c7410022 0x163413f8155073a 0x4346830d09fe 0xd9c18783090006))) (q (q (w 0xd4027877506da 0x1ae3a080110b5a 0x3c03580490de9 0x552024c0110b9a) (w 0x1b2437a84ff032a 0xc2400180010d1a 0x1ca401a836d06ce 0x13c3ba804900fa)) (q (w 0x2d40094001801e 0x65441340038092 0x1ca400080030dea 0xc2401a804900fa) (w 0x6027800f0eea 0x411981430ddd 0x21643924003809e 0xdec06a853f0e4e))))))) (q (q (q (q (q (q (w 0x6416b85ad0006 0x162007c0010022 0x96c1bd80510aa2 0x3c16d80ad075e) (w 0x8cc294802106a2 0x4400c82d7009e 0x90417a400f8002 0xc642418873029a)) (q (w 0x10d421c86631412 0x1cd4059818f11be 0x1c9c39282e7080a 0x13c119800301aa) (w 0x173400c85ad006a 0x162009c0110002 0x96c47380790b8e 0x6416d84050ec6))) (q (q (w 0xd44009804f0466 0x3c00880010042 0x841a880130e62 0x3e0008011001e) (w 0x90c142801f02fd 0xbe404680cd038e 0x2664439845b13ee 0x16b400c84ff05ce)) (q (w 0xd4296852b0022 0xf6400480928027 0x2639285a90856 0x13c11982db0026) (w 0x64000800f070a 0xb9c24081868027 0xb6c21981f30e4a 0x3c1c2801311be)))) (q (q (q (w 0x400c804f0466 0x434056400f8022 0x402782330032 0x15d428a83808027) (w 0x1c9417388730a7e 0xc00980d50206 0x14a400c82d70b5a 0x44000802106a2)) (q (w 0xba450e8a7e8007 0x643ad804b0a7e 0x14ac29480110b5a 0x1064009c0350a5a) (w 0xb5c00182db015a 0x400780110032 0x26e40268a1c8007 0xd417389bb155e))) (q (q (w 0x2400881c90032 0xc1c2803b05b6 0x13c119852b0a5a 0x400c80110b5a) (w 0xd400784f1093e 0x237c51b86628007 0x44000804f0466 0xd400784f1093e)) (q (w 0x1afc1c040038006 0xd4444480b90e6a 0x6402782330042 0x2600080110006) (w 0x28541a188eb09ad 0x101439a85c901d2 0x13c401083511112 0x8cc01a8009093e))))) (q (q (q (q (w 0x6400885ad009e 0x1caa004c0010006 0x1ba407780ed0122 0x440cb8763075e) (w 0x15440008019015a 0x4416b837b0a7e 0x3e0008019015a 0x841a884090145)) (q (w 0x4416b829b0026 0x3c00c80ad070a 0xb6c00185290002 0x294008400f8012) (w 0x7e00080138032 0xd2c13e853f1051 0x28c02a83eb08ba 0xa6c28181d9003e))) (q (q (w 0xe1400885cd0006 0xee0008019015a 0x28c15e84090195 0xec449818d0026) (w 0x6401a8385015a 0x3c00080030536 0x1bd2001c00905b6 0x173444480d500d6)) (q (w 0x8cc00f80110006 0x1ca2004c04f0002 0xc3ab800905b6 0x20400840018002) (w 0x101436189830032 0xe00c80210d66 0x1acc2d4842b0879 0xe01a80030042)))) (q (q (q (w 0x13c00180210d81 0x2616f80008007 0x9c03040038006 0x204a007c0190022) (w 0x6340f4882706c6 0x1bbc46080630a2a 0x1cb401a801b00e2 0xfc04e87350796)) (q (w 0x121405580a68027 0x195417680c5029e 0x28741a38545155e 0x3c4dd85bd0396) (w 0x13fc46f852b0a5a 0x1a0c392801303d6 0x101401f872d0e6a 0x401a843b0832))) (q (q (w 0x3e00180190022 0x4610a819d0369 0x47421488d108bd 0xf941c980010032) (w 0x1d8c47f85a90796 0x640078727080a 0x1d2007c0090006 0x6448a803f07d6)) (q (w 0xc0078009007e 0x222400487268027 0x3e0098003001e 0x1ccc009c09d0525) (w 0xc004804f0466 0xb740004003801e 0xe25a80018006 0x4644da850d0945)))))) (q (q (q (q (q (w 0xcf4117873507e2 0x2540fe85a5080a 0x15d2004c001053e 0x25419e809d039e) (w 0x3e0048001054e 0x200cc3a30001 0x9bc388401b85c2 0x5bc19b87fd07da)) (q (w 0x439385a50012 0x2004c019001e 0x144c000400f8b4a 0x861938000803f) (w 0x2013c5110001 0x13340004035867a 0xfe26280008077 0x2024c4c30001))) (q (q (w 0x143c000404b865e 0xe001881e809b 0x2027c1070001 0x9d4000405588ae) (w 0x186171800080b3 0x2035c3310001 0x245c00040719352 0x1e619b800080eb)) (q (w 0x203eca530001 0xe9400040818292 0x23606880008117 0x2048c2730001) (w 0xda400040938366 0x25604a80008133 0x204fc55d0001 0x184c00040a38d0a)))) (q (q (q (w 0x2ae14f8000814f 0x2057c7010001 0x4ec00040b387de 0x2e61118000816b) (w 0x205dc0e30001 0x23e400040c5860e 0x3360d280008197 0x2068c2790001)) (q (w 0xefc00040bd817a 0x2e005800081a7 0x206ac21b0001 0x11400040d98306) (w 0x19e0338000808b 0x203dc07b0001 0x39c00040db891e 0x37e231800081bb))) (q (q (w 0x2071c1050001 0x68400040e78312 0x3ae0b1800081d3 0x1aa000c1710001) (w 0x12416f8329045e 0x3c04a80ab006a 0x106400340098012 0x14411d802c800f)) (q (w 0x17c16d89a104de 0x3c19440ed85be 0x8ac01c802881df 0xa603c800f07c6) (w 0x29a01cc0d5015d 0x2ac27483490c62 0x25404540af8a1a 0x33413b878281eb))))) (q (q (q (q (w 0x2ac27480a70092 0x2405580f481fb 0x3343af885081eb 0x3d407180a701fa) (w 0x3c2053c3770156 0xc40e9837f01aa 0x8c406981ab078a 0x6d2071c00901aa)) (q (w 0x27c318807f013a 0x1fe05584e90692 0xb7c399840d0e59 0x163c004811300fe) (w 0xf140d5407f81c6 0x29a027c04f013f 0xb7c089407f80fe 0xd42ee807f122a))) (q (q (w 0x22c0de802e80ff 0x240558095013a 0x24540958022805f 0xe601c80ae8047) (w 0x8418882190029 0x8c40698093036a 0x164413780a301aa 0x27c06940158072)) (q (w 0xe600480d50462 0x1dea04fc00909a1 0x6a440188df086e 0x103c39940a78a52) (w 0xdd2069c009015f 0x13c03b80cd0672 0x25404e802f00c2 0x34c16f81670012)))) (q (q (q (w 0x8c04f807f002a 0x6c03f8009014e 0x8e00480c8802b 0xbe0a38015802a) (w 0xb22030c0210075 0x42412e81650162 0x142c06a82df057e 0x1c9c1198015038a)) (q (w 0x640178009043a 0xa8c04a84de802b 0x372017c2970156 0x28c066826f0b22) (w 0x9bc2c8807080ff 0x1041e84071819a 0xe2410440a3802a 0x18c1dd81f50206))) (q (q (w 0x105c0fc80d5006a 0x24119850b0e4e 0xdc02d80c4814f 0xebc028405b8012) (w 0xb6c05b805b00de 0x540518009014e 0xfca051c0a900b7 0x2ac0fd83490002)) (q (w 0x8cc17d8965052e 0x16c051805d0012 0x89a000c099002a 0xa5c05582a30406) (w 0x80c05c826480b7 0x16c2c880ab0546 0x27401a857c80b7 0x4c202ec2a70776)))))))) (q (q (q (q (q (q (w 0xbac4da4099802a 0x116423980a385ca 0x1bc1dd822f1412 0x1c9c39280c70b9a) (w 0x155a053c0090466 0x8cc05382db00fe 0x400480150132 0x24055807080ff)) (q (w 0x344ca808a80e3 0x1942378181056a 0x25402080090156 0xd14271400d854e) (w 0x19604a80ab0952 0x26542b28631007d 0x19415a812710a2 0x254153800d0696))) (q (q (w 0x1fc00080150156 0x2418a82328003 0x2dc067820e801b 0x4119800d05b6) (w 0x6004801500fe 0xa8c10180350655 0xfe04a805a801b 0xb94175808f0ef5)) (q (w 0x36006803e80b7 0xe2000c0150002 0x5402e88df0a52 0xb743938733087e) (w 0xe6000850b0012 0x104404d81750595 0xb743938039002a 0x5600a800d0002)))) (q (q (q (w 0x600a82df0001 0x200ac035009d 0x36401d40018032 0x116454487110096) (w 0x15340ee853f0bd2 0x13a40558735012e 0x1dec02d83728073 0x1ccc0dc8041047e)) (q (w 0xbac1b9403b806e 0x6e4020823f136a 0x2401b80e0807f 0x2401d803f0082) (w 0xdc074403b813e 0x10743ad403f8012 0xdc01d8351007e 0x100c01c40378012))) (q (q (w 0x1acc21f88df0a52 0x17342d680090e66 0xe601b800105be 0x243c7841d0d81) (w 0x1acc20a872c8077 0xdc01c803b05be 0xbc412280e0806f 0x140c14181da8073)) (q (w 0xba01dc001006e 0x410e80ad03b2 0x34004803b006e 0x8cc06382df006e) (w 0x2006c0090076 0x6ea017c00d094e 0x10c3884037816a 0x28c0ea803700e2))))) (q (q (q (q (w 0x8c0378095045e 0x1ba011c0090466 0xb6c05b820f015a 0x1edc01780090046) (w 0x1c9a000c001001a 0x2fc000400985ba 0x6f2000c019005e 0x8ec1ac81df0792)) (q (w 0x6603d87d2801b 0x35400f81a900c1 0x16742c88054803f 0x1dec0d4801d001a) (w 0x6600c81b9047e 0x16742c880030091 0x26d400e8021001a 0x8fc0dc83d70646))) (q (q (w 0xc09580388007 0x14a001c01b0032 0xd54242826f0866 0xec41da803d0bce) (w 0x4dc29f85770186 0x2ab40e58005048e 0x1ccc37f84f9126e 0x13439080750d32)) (q (w 0x3dc1788035013a 0x3cc000800b02ce 0x4c001840f02ce 0x13402e40038006) (w 0x1cca001c003000b 0x1ec16f86b3082e 0x2e3e9801b0006 0x4c00182df015d)))) (q (q (q (w 0x2452006c00b00f6 0x4c001800d05be 0xe00380050016 0x3540da84e7040d) (w 0x52002c001006a 0x5a003c0d5004e 0xc042400b80b2 0x26a006c2df013a)) (q (w 0x45c360401382ea 0x34023401582d2 0x340018012801b 0x20040f380148007) (w 0xa006c00101f2 0x4e05280038036 0x4c00ac0eb02d1 0x12009c00306a2))) (q (q (w 0x8ca002c0270206 0x4e0018013010e 0xb200cc0030105 0x40c12e81b500d2) (w 0x1aa00ec03501aa 0x354046807d01de 0x32010c00f004e 0x4c01080ad01d6)) (q (w 0x103c00e400d8006 0x34119801b0e4e 0xabc12b401d8006 0x1341dd80bd066a) (w 0x832010c203006a 0x6c05b8021082a 0x34119801d015a 0x3600180130d6e)))))) (q (q (q (q (q (w 0x3400182df12bd 0xc35b802501aa 0x3400d8018801b 0x9400186b7002a) (w 0x202006c0030d6e 0x1b200ac00d0836 0x5402f82fb0182 0x3416e800d0026)) (q (w 0x4c01980808027 0xc4aa400d801a 0x39a009c4190ff6 0x4c065807b009a) (w 0x1aa009c01b080a 0x3c06d80d501be 0xc00980ec802b 0xa200cc0030e4e))) (q (q (w 0x3400787fd11ce 0x7b40138014803b 0x644938013001e 0xc163801c802b) (w 0x159c2b4846a803b 0x114068821702c2 0x344018013001e 0x219c3bb806b003a)) (q (w 0x1ff403c89a107c2 0x540f5800f03da 0x640b7801301d6 0x1cea007c01b0026) (w 0x1400881010126 0x2dc393820f000e 0x40c0138035043a 0x16001800f001a)))) (q (q (q (w 0x15c01881510411 0x1e006800101aa 0xcec0f2806300cd 0x400683770706) (w 0xde406b4011801e 0x41e2833b0426 0x7c0054013801e 0x15dc10180110026)) (q (w 0x1c188802b0122 0x354081808d000a 0x160078035004e 0x1e00780030141) (w 0x1c9c16f806f00a1 0x340018007016e 0x2cc051400b801e 0x46037807303aa))) (q (q (w 0x2c16d80090e22 0xc0068005000e 0x36441f872a8017 0x6d2005c0030016) (w 0xd410a818b0b06 0x140058001019a 0x2ec07283108003 0x9c081808d057a)) (q (w 0xb7c0444005801a 0x1c9c005c00d0006 0x40028007016e 0x20fc009c00f0006) (w 0xb6c0048010802b 0x54001800d01b2 0x4c0008005000e 0x88403b80168003))))) (q (q (w 0x85413785dd0bb6 0xc06682db0012 0x60098001006a 0xd406a810301f5) (w 0x1c9c05b82df041e 0x160078003001a 0x1c9c00280070015 0x160078003016e)) (q (w 0xc2c03780a30251 0x3416d8009021e 0x4002821d0006 0x1b001e) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h22 h28 h30 h44 h56 h58 h60 h62 h64 h74 h89 h93 h95 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1008,(R u60 (R u44 Z2226 44) 60),(R Z3262 u95 95)⟩,⟨(R u7 Z305 7),(R u57 Z1245 57),(R u44 Z2436 44),(R Z3902 u22 22)⟩,⟨Z589,(R (R Z1655 u94 94) u95 95),(R u60 Z2667 60),Z3991⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R u57 Z2920 57),Z4091⟩⟩,⟨⟨(R u1 Z39 1),(R Z1072 u69 69),(R u37 Z2278 37),Z3357⟩,⟨Z334,(R (R Z1363 u28 28) u155 155),(R u57 Z2493 57),Z3925⟩,⟨Z682,Z1732,(R u101 Z2736 101),(R Z4012 u22 22)⟩,⟨Z894,Z1958,(R u121 Z2942 121),Z4117⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),Z2356,Z3550⟩,⟨(R u65 Z424 65),Z1432,Z2586,Z3951⟩,⟨(R u71 Z740 71),Z1763,Z2817,Z4036⟩,⟨Z917,(R u120 Z2057 120),(R u121 Z3037 121),Z4146⟩⟩,⟨⟨Z186,Z1210,Z2394,Z3703⟩,⟨Z522,(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2639,Z3971⟩,⟨Z791,(R Z1869 u108 108),(R u120 Z2887 120),Z4070⟩,⟨Z964,(R (R Z2165 u74 74) u108 108),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z964⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1019,(R u60 (R u44 Z2231 44) 60),Z3300⟩,⟨(R u7 Z315 7),(R u30 Z1293 30),Z2465,Z3909⟩,⟨(R Z597 u108 108),(R u37 (R u1 Z1666 1) 37),(R u120 Z2679 120),(R Z3999 u22 22)⟩,⟨(R u65 Z853 65),(R u37 Z1910 37),(R u57 Z2926 57),Z4102⟩⟩,⟨⟨(R u65 Z62 65),Z1108,(R u101 Z2311 101),Z3386⟩,⟨(R u7 Z342 7),(R (R Z1388 u89 89) u95 95),(R u121 Z2516 121),Z3930⟩,⟨(R (R Z701 u74 74) u94 94),Z1751,Z2753,Z4020⟩,⟨Z901,(R u101 (R u71 Z1988 71) 101),(R u121 Z2982 121),Z4121⟩⟩,⟨⟨Z155,(R u71 Z1158 71),Z2368,Z3613⟩,⟨Z452,(R Z1443 u124 124),Z2591,Z3955⟩,⟨Z758,Z1799,(R u120 Z2833 120),Z4040⟩,⟨Z924,Z2086,(R u121 Z3041 121),Z4153⟩⟩,⟨⟨Z284,(R u120 Z1217 120),Z2409,Z3820⟩,⟨Z529,Z1562,Z2644,Z3975⟩,⟨Z797,(R u37 Z1879 37),(R u120 Z2891 120),Z4074⟩,⟨Z969,(R (R Z2169 u74 74) u108 108),(R (R Z3232 u64 64) u191 191),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1050,(R u44 Z2236 44),Z3318⟩,⟨(R u71 Z320 71),(R (R (R Z1335 u74 74) u89 89) u94 94),(R Z2482 u108 108),Z3916⟩,⟨(R u93 Z635 93),(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),(R Z4004 u22 22)⟩,⟨Z873,(R u101 Z1934 101),(R u121 Z2931 121),Z4106⟩⟩,⟨⟨(R u65 Z68 65),(R Z1123 u94 94),Z2325,Z3424⟩,⟨(R u71 Z365 71),(R (R Z1393 u89 89) u95 95),(R u121 Z2529 121),(R Z3941 u22 22)⟩,⟨(R u7 Z710 7),Z1755,(R u120 Z2783 120),Z4024⟩,⟨Z905,Z2011,(R u60 (R u57 Z3002 57) 60),Z4132⟩⟩,⟨⟨Z163,(R u71 Z1171 71),(R Z2378 u126 126),Z3644⟩,⟨Z459,(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),Z2607,Z3962⟩,⟨Z775,Z1818,(R u120 Z2839 120),Z4044⟩,⟨Z945,(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62),Z945⟩⟩,⟨⟨Z289,Z1222,Z2415,Z3866⟩,⟨Z540,Z1606,(R u60 Z2649 60),Z3982⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),(R u120 Z2903 120),Z4083⟩,⟨(R (R Z995 u28 28) u148 148),Z2214,(R (R Z3236 u64 64) u191 191),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u93 Z1058 93),(R u60 (R u44 Z2240 44) 60),Z3324⟩,⟨(R u71 Z330 71),(R (R (R Z1339 u74 74) u89 89) u94 94),(R Z2486 u108 108),Z3921⟩,⟨(R u93 Z644 93),Z1712,Z2700,(R Z4008 u22 22)⟩,⟨Z884,(R u101 Z1939 101),(R u121 Z2936 121),Z4113⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1127 u94 94),(R u62 Z2343 62),Z3472⟩,⟨Z386,Z1425,(R (R Z2563 u58 58) u178 178),Z3947⟩,⟨(R u7 Z723 7),Z1759,(R u120 Z2795 120),Z4028⟩,⟨Z909,(R u120 Z2053 120),(R u57 Z3012 57),Z4139⟩⟩,⟨⟨Z182,Z1199,Z2382,Z3663⟩,⟨Z499,(R (R u93 (R Z1498 u89 89) 93) u94 94),(R Z2619 u179 179),Z3967⟩,⟨Z785,(R Z1865 u108 108),Z2847,Z4066⟩,⟨Z952,(R u44 Z2121 44),(R u121 (R u93 Z3144 93) 121),Z952⟩⟩,⟨⟨(R Z295 u69 69),(R u120 Z1226 120),Z2430,Z3897⟩,⟨(R u44 Z550 44),Z1650,(R u60 Z2656 60),Z3987⟩,⟨Z805,(R u101 Z1892 101),(R u120 Z2909 120),Z4087⟩,⟨Z1001,(R Z2220 u108 108),Z3258,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1011,(R u44 Z2227 44),(R Z3263 u95 95)⟩,⟨(R u7 Z306 7),(R u57 Z1250 57),Z2439,Z3903⟩,⟨(R (R Z594 u74 74) u108 108),(R (R Z1656 u94 94) u95 95),(R u120 Z2674 120),Z3992⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u57 Z2922 57),Z4092⟩⟩,⟨⟨(R u1 Z43 1),Z1103,(R u101 Z2304 101),Z3382⟩,⟨(R u7 Z339 7),(R (R Z1364 u28 28) u155 155),(R u57 Z2497 57),Z3926⟩,⟨Z687,Z1734,(R u101 Z2742 101),(R Z4016 u22 22)⟩,⟨Z895,(R u37 (R u7 Z1971 7) 37),(R u121 (R Z2945 u89 89) 121),Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1145 7),Z2359,Z3551⟩,⟨(R u65 Z431 65),Z1434,Z2588,Z3952⟩,⟨(R u71 Z742 71),Z1765,Z2821,Z4037⟩,⟨Z919,Z2064,(R u121 Z3038 121),Z4147⟩⟩,⟨⟨Z187,(R u120 Z1212 120),Z2398,Z3706⟩,⟨Z523,Z1558,Z2641,Z3972⟩,⟨Z794,(R Z1870 u108 108),(R u120 Z2888 120),Z4071⟩,⟨Z966,(R (R Z2166 u74 74) u108 108),Z3211,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1020,(R u60 (R u44 Z2233 44) 60),(R u120 Z3310 120)⟩,⟨(R u7 Z316 7),(R u30 Z1305 30),Z2470,Z3910⟩,⟨(R (R Z598 u74 74) u108 108),(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),(R Z4000 u22 22)⟩,⟨(R Z859 u89 89),(R u37 Z1911 37),(R u57 Z2927 57),Z4103⟩⟩,⟨⟨(R u65 Z64 65),Z1109,(R u101 Z2313 101),Z3388⟩,⟨(R u7 Z344 7),(R (R Z1389 u89 89) u95 95),(R u121 Z2519 121),Z3938⟩,⟨(R Z702 u94 94),Z1752,(R u62 Z2758 62),Z4021⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),Z2999,Z4123⟩⟩,⟨⟨Z158,(R u71 Z1161 71),Z2370,Z3632⟩,⟨Z454,(R Z1444 u124 124),Z2592,Z3959⟩,⟨Z764,Z1813,(R u120 Z2834 120),Z4041⟩,⟨Z926,(R u121 Z2093 121),Z3105,Z4157⟩⟩,⟨⟨Z285,Z1219,Z2411,Z3823⟩,⟨Z532,Z1571,Z2645,Z3979⟩,⟨Z798,(R u37 Z1880 37),(R u120 Z2896 120),Z4078⟩,⟨Z970,Z2170,(R (R Z3233 u64 64) u191 191),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1051 93),(R u60 (R u44 Z2237 44) 60),Z3319⟩,⟨(R u71 Z322 71),(R (R Z1336 u89 89) u94 94),(R Z2483 u108 108),Z3918⟩,⟨(R u93 Z637 93),(R u101 (R u65 Z1698 65) 101),Z2689,(R Z4005 u22 22)⟩,⟨Z878,(R u101 Z1936 101),(R u121 Z2932 121),Z4107⟩⟩,⟨⟨(R u65 Z71 65),(R Z1124 u94 94),Z2329,Z3427⟩,⟨(R u71 Z367 71),Z1421,(R u121 Z2532 121),Z3942⟩,⟨(R u7 Z713 7),Z1756,Z2786,Z4025⟩,⟨Z906,Z2048,(R u60 (R u57 Z3003 57) 60),Z4133⟩⟩,⟨⟨Z178,(R u71 Z1174 71),(R Z2379 u126 126),Z3645⟩,⟨Z462,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),(R Z2615 u179 179),Z3963⟩,⟨Z778,Z1822,(R u120 Z2841 120),Z4045⟩,⟨Z947,(R u121 Z2106 121),(R u57 Z3117 57),Z947⟩⟩,⟨⟨Z290,(R u120 Z1223 120),Z2418,Z3868⟩,⟨Z541,(R u30 Z1608 30),Z2650,Z3984⟩,⟨Z802,(R u101 Z1889 101),(R u120 Z2906 120),Z4084⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2217 u108 108),Z3245,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1060 93),(R u60 (R u44 Z2242 44) 60),Z3327⟩,⟨(R u71 Z331 71),Z1341,(R Z2487 u108 108),Z3922⟩,⟨(R Z647 u69 69),Z1724,(R u37 Z2703 37),(R Z4009 u22 22)⟩,⟨(R Z887 u22 22),(R u101 Z1940 101),(R u121 Z2937 121),Z4114⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1128 u94 94),(R u62 Z2345 62),Z3488⟩,⟨Z387,Z1426,(R (R Z2565 u58 58) u178 178),Z3948⟩,⟨(R u7 Z725 7),Z1760,Z2798,Z4029⟩,⟨Z910,(R u120 Z2054 120),(R u57 Z3014 57),Z4140⟩⟩,⟨⟨Z183,(R (R Z1205 u22 22) u56 56),Z2385,Z3665⟩,⟨Z503,(R u62 (R u30 Z1513 30) 62),(R Z2620 u179 179),Z3968⟩,⟨Z787,(R Z1866 u108 108),Z2850,Z4067⟩,⟨Z954,(R u44 Z2128 44),(R u121 (R u93 Z3149 93) 121),Z954⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1227 120),Z2432,Z3898⟩,⟨Z577,Z1652,Z2657,Z3988⟩,⟨Z806,(R u101 Z1895 101),(R u120 Z2910 120),Z4088⟩,⟨Z1002,(R Z2221 u108 108),(R Z3259 u95 95),Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1017,(R u60 (R u44 Z2229 44) 60),(R u120 Z3298 120)⟩,⟨(R u7 Z312 7),(R u57 Z1251 57),(R (R Z2459 u64 64) u176 176),Z3904⟩,⟨(R (R Z595 u74 74) u108 108),(R Z1657 u95 95),Z2676,Z3993⟩,⟨(R u65 Z847 65),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4093⟩⟩,⟨⟨(R u1 Z44 1),Z1105,(R u101 Z2307 101),Z3384⟩,⟨(R u7 Z340 7),(R (R Z1365 u28 28) u155 155),(R u57 Z2499 57),Z3927⟩,⟨(R (R Z699 u74 74) u94 94),Z1749,(R u101 Z2745 101),Z4017⟩,⟨Z897,(R u37 (R u7 Z1973 7) 37),(R u121 Z2980 121),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1148 7),Z2362,Z3604⟩,⟨(R (R Z436 u74 74) u89 89),Z1437,Z2589,Z3953⟩,⟨(R u71 Z746 71),Z1773,Z2824,Z4038⟩,⟨Z921,(R u57 Z2067 57),(R u121 Z3039 121),Z4148⟩⟩,⟨⟨Z188,Z1213,Z2401,Z3754⟩,⟨Z525,Z1559,Z2642,Z3973⟩,⟨Z795,(R u37 Z1873 37),(R u120 Z2889 120),Z4072⟩,⟨Z967,(R (R Z2167 u74 74) u108 108),Z3225,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1021,(R u44 Z2234 44),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2475,Z3911⟩,⟨(R u93 Z628 93),(R u37 (R u1 Z1677 1) 37),Z2683,(R Z4002 u22 22)⟩,⟨Z864,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4104⟩⟩,⟨⟨(R u65 Z65 65),Z1112,(R u101 Z2316 101),Z3390⟩,⟨(R u71 Z362 71),(R (R Z1390 u89 89) u95 95),(R u121 Z2523 121),Z3939⟩,⟨(R (R Z703 u74 74) u94 94),Z1753,(R u62 Z2770 62),Z4022⟩,⟨Z903,(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60),Z4130⟩⟩,⟨⟨Z160,(R u71 Z1165 71),Z2373,Z3633⟩,⟨Z456,(R Z1445 u124 124),Z2593,Z3960⟩,⟨Z768,Z1814,(R u120 Z2836 120),Z4042⟩,⟨Z940,(R u121 Z2096 121),(R u62 (R u57 Z3106 57) 62),Z4161⟩⟩,⟨⟨Z287,Z1220,Z2412,Z3824⟩,⟨Z535,Z1572,Z2646,(R Z3980 u22 22)⟩,⟨Z799,(R u37 Z1882 37),(R u120 Z2898 120),Z4080⟩,⟨(R (R Z992 u28 28) u148 148),Z2183,(R (R Z3234 u64 64) u191 191),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1054 93),(R u44 Z2238 44),Z3321⟩,⟨(R u71 Z327 71),(R (R (R Z1337 u74 74) u89 89) u94 94),(R Z2484 u108 108),Z3919⟩,⟨Z638,(R u101 (R u65 Z1703 65) 101),(R u120 Z2692 120),(R Z4006 u22 22)⟩,⟨Z879,(R u101 Z1937 101),(R u121 Z2933 121),Z4108⟩⟩,⟨⟨(R Z87 u74 74),Z1125,(R u62 Z2332 62),Z3430⟩,⟨(R u71 Z368 71),Z1422,Z2541,Z3943⟩,⟨(R u7 Z714 7),Z1757,(R u120 Z2791 120),Z4026⟩,⟨Z907,(R u120 Z2049 120),(R u57 Z3010 57),Z4134⟩⟩,⟨⟨Z179,(R Z1177 u95 95),(R Z2380 u126 126),Z3651⟩,⟨Z493,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),(R Z2616 u179 179),Z3965⟩,⟨Z779,Z1845,Z2843,Z4049⟩,⟨Z948,(R u121 Z2109 121),(R u121 Z3142 121),Z948⟩⟩,⟨⟨Z292,(R u120 Z1224 120),Z2420,Z3895⟩,⟨Z545,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2651,Z3985⟩,⟨Z803,(R u101 Z1890 101),(R u120 Z2907 120),Z4085⟩,⟨Z999,(R Z2218 u108 108),Z3251,Z999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u93 Z1064 93),(R u60 (R u44 Z2243 44) 60),Z3328⟩,⟨(R u71 Z332 71),Z1355,Z2488,Z3923⟩,⟨Z652,Z1726,(R u37 Z2712 37),(R Z4010 u22 22)⟩,⟨Z891,(R u101 Z1941 101),(R u121 Z2939 121),Z4115⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1135 7),(R u62 Z2346 62),Z3500⟩,⟨(R u1 Z389 1),Z1428,(R (R Z2566 u58 58) u178 178),Z3949⟩,⟨(R u71 Z733 71),Z1761,(R Z2804 u126 126),Z4033⟩,⟨Z913,Z2055,(R u57 Z3015 57),Z4141⟩⟩,⟨⟨Z184,(R (R Z1206 u22 22) u56 56),Z2388,Z3666⟩,⟨Z515,(R u62 (R u30 Z1516 30) 62),Z2626,Z3969⟩,⟨Z788,Z1867,Z2858,Z4068⟩,⟨Z958,(R (R Z2142 u58 58) u170 170),(R u121 (R u93 Z3150 93) 121),Z958⟩⟩,⟨⟨(R u7 Z303 7),(R u120 Z1228 120),Z2434,Z3900⟩,⟨Z578,(R (R Z1653 u94 94) u95 95),(R u60 Z2661 60),Z3989⟩,⟨Z809,(R u101 Z1896 101),(R u120 Z2911 120),Z4089⟩,⟨Z1004,Z2222,(R Z3260 u95 95),Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1018,(R u44 Z2230 44),(R u120 Z3299 120)⟩,⟨(R u7 Z314 7),Z1288,Z2463,Z3906⟩,⟨(R (R Z596 u74 74) u108 108),(R Z1658 u94 94),Z2677,Z3994⟩,⟨(R u65 Z849 65),Z1905,(R u57 Z2925 57),Z4094⟩⟩,⟨⟨(R u1 Z45 1),Z1106,(R u101 Z2310 101),Z3385⟩,⟨(R u7 Z341 7),(R (R Z1366 u28 28) u155 155),(R u57 Z2503 57),Z3928⟩,⟨(R Z700 u74 74),Z1750,Z2748,Z4019⟩,⟨Z899,(R u37 (R u7 Z1974 7) 37),(R u121 Z2981 121),Z4120⟩⟩,⟨⟨Z141,(R u7 Z1149 7),Z2366,Z3609⟩,⟨Z443,(R Z1442 u124 124),Z2590,Z3954⟩,⟨(R u71 Z749 71),Z1787,(R Z2829 u56 56),Z4039⟩,⟨Z922,(R u57 Z2074 57),(R u121 Z3040 121),Z4152⟩⟩,⟨⟨Z190,(R u120 Z1215 120),Z2404,Z3756⟩,⟨Z526,Z1560,Z2643,Z3974⟩,⟨Z796,(R u37 Z1874 37),(R u120 Z2890 120),Z4073⟩,⟨Z968,(R Z2168 u74 74),Z3231,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1022,(R u60 (R u44 Z2235 44) 60),Z3317⟩,⟨(R u71 Z319 71),Z1329,Z2477,Z3914⟩,⟨(R u93 Z631 93),(R u37 (R u1 Z1678 1) 37),(R u120 Z2685 120),(R Z4003 u22 22)⟩,⟨Z868,(R u101 Z1933 101),(R u121 Z2930 121),Z4105⟩⟩,⟨⟨(R u65 Z67 65),Z1115,(R u101 Z2317 101),Z3412⟩,⟨(R u71 Z363 71),(R Z1391 u89 89),(R u121 Z2525 121),Z3940⟩,⟨(R (R Z704 u74 74) u94 94),Z1754,(R u120 Z2780 120),Z4023⟩,⟨Z904,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60),Z4131⟩⟩,⟨⟨Z161,(R u71 Z1167 71),(R Z2376 u126 126),Z3635⟩,⟨Z458,(R u93 Z1493 93),Z2594,(R Z3961 u22 22)⟩,⟨Z773,Z1817,(R u120 Z2837 120),Z4043⟩,⟨Z944,(R u121 Z2100 121),(R u62 (R u57 Z3110 57) 62),Z944⟩⟩,⟨⟨Z288,(R u120 Z1221 120),Z2414,Z3854⟩,⟨Z538,(R Z1574 u29 29),Z2647,Z3981⟩,⟨Z800,(R u37 Z1885 37),(R u120 Z2900 120),Z4082⟩,⟨(R (R Z994 u28 28) u148 148),Z2188,(R (R Z3235 u64 64) u191 191),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1056,(R u60 (R u44 Z2239 44) 60),Z3322⟩,⟨(R u71 Z328 71),(R (R Z1338 u74 74) u89 89),Z2485,Z3920⟩,⟨(R u93 Z641 93),(R u101 (R u65 Z1704 65) 101),(R Z2697 u124 124),(R Z4007 u22 22)⟩,⟨Z880,(R u101 Z1938 101),(R u121 Z2935 121),Z4109⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1126 u94 94),(R u62 Z2341 62),Z3469⟩,⟨(R u71 Z369 71),Z1423,(R (R Z2562 u58 58) u178 178),Z3945⟩,⟨(R u7 Z722 7),Z1758,(R u120 Z2792 120),Z4027⟩,⟨Z908,(R u120 Z2051 120),(R u57 Z3011 57),Z4135⟩⟩,⟨⟨Z181,Z1182,(R Z2381 u126 126),Z3661⟩,⟨Z496,(R (R (R u93 Z1497 93) u94 94) u95 95),(R Z2618 u179 179),Z3966⟩,⟨Z780,Z1848,Z2845,Z4065⟩,⟨Z950,Z2117,(R u121 Z3143 121),Z950⟩⟩,⟨⟨Z293,Z1225,Z2427,Z3896⟩,⟨Z546,Z1649,(R u60 Z2655 60),Z3986⟩,⟨Z804,(R u101 Z1891 101),(R u120 Z2908 120),Z4086⟩,⟨Z1000,(R Z2219 u108 108),Z3254,Z1000⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u93 Z1067 93),Z2276,Z3353⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1362 u28 28) u155 155),(R u57 Z2490 57),Z3924⟩,⟨Z680,Z1728,(R u101 Z2729 101),(R Z4011 u22 22)⟩,⟨Z892,Z1957,(R u121 Z2940 121),Z4116⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1137 7),(R u62 Z2348 62),Z3545⟩,⟨(R u1 Z402 1),Z1431,(R (R Z2567 u58 58) u178 178),Z3950⟩,⟨(R u71 Z736 71),Z1762,Z2806,Z4035⟩,⟨Z914,(R u120 Z2056 120),(R u121 Z3036 121),Z4142⟩⟩,⟨⟨Z185,Z1209,Z2392,Z3670⟩,⟨Z520,(R u62 (R u30 Z1519 30) 62),Z2633,Z3970⟩,⟨Z790,(R Z1868 u108 108),(R u120 Z2886 120),Z4069⟩,⟨Z961,(R Z2164 u108 108),(R u62 (R u30 Z3178 30) 62),Z961⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1239 57),Z2435,(R Z3901 u22 22)⟩,⟨Z580,(R (R Z1654 u94 94) u95 95),(R u60 Z2662 60),Z3990⟩,⟨(R Z833 u145 145),(R u101 Z1898 101),(R u57 Z2919 57),Z4090⟩,⟨Z1005,(R u44 Z2225 44),(R Z3261 u95 95),Z1005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
