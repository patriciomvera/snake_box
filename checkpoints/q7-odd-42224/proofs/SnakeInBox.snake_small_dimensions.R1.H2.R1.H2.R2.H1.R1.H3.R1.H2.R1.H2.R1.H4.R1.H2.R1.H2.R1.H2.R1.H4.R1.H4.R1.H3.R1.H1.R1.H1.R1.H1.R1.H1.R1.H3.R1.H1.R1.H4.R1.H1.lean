import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 7969930299079227113608) (lf 132507057873125)) (node (node (lf 647215) (lf 109962706092076) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 981901281160872082) (lf 2072701)) (node (node (lf 117110136348821) (lf 13423370312) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320592) (lf 53332555767885) (lf 3440941)) (node (lf 990879889489084564) (lf 4362592315) (lf 6913024035) (lf 3457383))) (node (node (node (lf 11074084997) (lf 10201194520) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 5436448837) (lf 1957999)) (node (node (lf 10805715085) (lf 13893009460) (lf 10805715085) (lf 10805715085)) (lf 97318390243469) (lf 5973368855) (lf 210014103650366)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 139103322218709) (lf 3350935)) (node (lf 10671579287) (lf 860289795624386718) (lf 15369543845) (lf 3252619))) (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 1695823) (lf 679987)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 48933972287513) (lf 3211529)) (node (node (lf 119307817394325) (lf 15302516836) (lf 119307817394325) (lf 119307817394325)) (lf 30239992635415) (lf 6510338139) (lf 3178833)) (node (lf 88521357631641) (lf 1614019) (lf 15503794345) (lf 3506559))) (node (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 2751782921) (lf 123709085556881) (lf 16712130777)) (node (node (lf 46732801187861) (lf 16107651130) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 6241869851) (lf 3490077)) (node (node (lf 102814874558611) (lf 126458870415456) (lf 102814874558611) (lf 102814874558611)) (lf 4362526745) (lf 12986944727638820388896) (lf 3318163)) (node (lf 8265006124671624773776) (lf 125908377182341) (lf 7315742763) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 2031751) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 12544200349672429731860) (lf 1711436586065690716)) (node (node (lf 7822230218758660702340) (lf 14227767363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187619) (lf 68725987057693) (lf 3375413)) (node (lf 1302559) (lf 4228341815) (lf 15504007331) (lf 3539307))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 5167947789) (lf 132507192090799)) (node (node (lf 14026940553) (lf 126455917625396) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907596) (lf 1540279456575832086) (lf 3195139)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (lf 3557072917) (lf 139103322218653) (lf 3375433)) (node (lf 14966579351) (lf 1441187619047604256) (lf 1612349146651181094) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 125354795368476) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196643) (lf 909391) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 16644489270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 123709622493337) (lf 3260687)) (node (node (lf 972861642219094152) (lf 1966287) (lf 972861642219094152) (lf 972861642219094152)) (lf 135802505322647) (lf 6510338079) (lf 3473749)) (node (lf 123708011454623) (lf 1613893) (lf 16711983305) (lf 10470088732))) (node (node (node (lf 42333143965709) (lf 123156577386536) (lf 42333143965709) (lf 42333143965709)) (lf 92919941079177) (lf 132506252353681) (lf 8389615707)) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 16846135515) (lf 3178785)) (node (node (lf 981871590655615122) (lf 126459138850916) (lf 981871590655615122) (lf 981871590655615122)) (lf 3557105689) (lf 123709622460577) (lf 3473761)) (node (lf 3422904355) (lf 8412670172895966150788) (lf 109412288176133265261609002) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 1925325) (lf 139104396091565)) (node (node (lf 1433759) (lf 138550008840236) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 119311307530389) (lf 16980590828)) (node (node (lf 2080579607) (lf 15301640259) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 2080595991) (lf 106115691405495) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 138548666662936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 14832771277) (lf 16175177905)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 6510288981) (lf 3326211)) (node (node (lf 2214797333) (lf 16107765832) (lf 2214797333) (lf 2214797333)) (lf 12148162708) (lf 139103053652125) (lf 3490121)) (node (lf 53328528793629) (lf 106115624206496) (lf 9076870067985174806694) (lf 3473789))) (node (node (node (lf 84122371432581) (lf 138548935098396) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360931) (lf 1958095) (lf 2056371)) (node (node (lf 46731190509587) (lf 13087752250) (lf 46731190509587) (lf 46731190509587)) (lf 26941189365801) (lf 136904298930377) (lf 3490067)) (node (node (lf 17044376608787) (lf 16913129596) (lf 17044376608787) (lf 17044376608787)) (lf 1107989974220161174) (lf 122610177917086) (lf 3408215)) (node (lf 106113677893777) (lf 46734143692805) (lf 16712081577) (lf 11543830572))) (node (node (node (lf 112710479126669) (lf 16644374568) (lf 112710479126669) (lf 112710479126669)) (lf 11342749833) (lf 1728595) (lf 1007675)) (node (node (lf 86321931657349) (lf 116561118134336) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607917) (lf 9224371956933029675162) (lf 3178789)) (node (node (lf 51129505521685) (lf 16108011622) (lf 51129505521685) (lf 51129505521685)) (lf 11585104751532957909034) (lf 1013431976714698912) (lf 3391845)) (node (lf 11476967587) (lf 1646665) (lf 9224444023324234498218) (lf 1695879)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 1925315) (lf 139104127393965)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 59926403964965) (lf 990910679573217428) (lf 8255299679)) (node (node (lf 3691241495) (lf 1966147) (lf 3691241495) (lf 3691241495)) (lf 12148170915) (lf 139103053766869) (lf 3309881)) (node (lf 10805829787) (lf 106115691372703) (lf 13134568224772871192612) (lf 3424627))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 8412490009117514285188) (lf 13758931085) (lf 1007699)) (node (node (lf 3422773267) (lf 109963377180726) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 6510288921) (lf 3522821)) (node (node (lf 119307280507029) (lf 14228774996) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 9298167940976811278492) (lf 3260747)) (node (lf 53330676293661) (lf 565315) (lf 16175128777) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 102265856147496) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 53331750363153) (lf 1126035161941164210)) (node (node (lf 46731190542357) (lf 116560715481146) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 1117015867454554312) (lf 3277079)) (node (node (lf 50031738724379) (lf 16107864148) (lf 50031738724379) (lf 50031738724379)) (lf 4362526773) (lf 106389051217826615441096736) (lf 3539287)) (node (lf 123708011454617) (lf 55531042021381) (lf 1080990369708572840) (lf 12214919222))) (node (node (node (lf 918828892453707908) (lf 102266124582956) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438613270563) (lf 745555) (lf 16980598971)) (node (node (lf 117108257235077) (lf 16107700288) (lf 117108257235077) (lf 117108257235077)) (lf 132503030800529) (lf 53332555816989) (lf 3309863)) (node (node (lf 121506572230805) (lf 16913399932) (lf 121506572230805) (lf 121506572230805)) (lf 1126004372998078618) (lf 6913040483) (lf 3539301)) (node (lf 15235080355) (lf 12101460469257547055112) (lf 68726792429645) (lf 15033491552))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1966087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969251) (lf 647245) (lf 139104396091627)) (node (node (lf 9961593105864873607174) (lf 13892943916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 117110136283269) (lf 1695811) (lf 117110136283269) (lf 117110136283269)) (lf 1466419) (lf 68725987057749) (lf 3457325)) (node (lf 990879889489084556) (lf 4362592311) (lf 15504023779) (lf 3506535))) (node (node (node (lf 13221568645) (lf 13892780056) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 6241787981) (lf 7449960551)) (node (node (lf 11879456909) (lf 116560312827956) (lf 11879456909) (lf 11879456909)) (lf 130304007577765) (lf 6376022039) (lf 1720442135247568958)) (node (node (lf 711652314142883974) (lf 16913031292) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 123709890928797) (lf 3375425)) (node (lf 12819095707) (lf 1581121) (lf 1062975421309026468) (lf 3449251))) (node (node (node (lf 1630343) (lf 13892812828) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 663631) (lf 1666398938913718322)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 53332287234073) (lf 3162383)) (node (node (lf 119307280490633) (lf 15435874383) (lf 119307280490633) (lf 119307280490633)) (lf 11437260579116744491030) (lf 6510338139) (lf 3375445)) (node (lf 106113677910173) (lf 1630403) (lf 16712081637) (lf 3539327))) (node (node (node (lf 7379454313395251101828) (lf 11274936360) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288670245) (lf 132505178579089) (lf 16712122584)) (node (node (lf 46732801122309) (lf 16644522042) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783081) (lf 104576584825608357357961242) (lf 3522845)) (node (node (lf 102815008776339) (lf 16107962464) (lf 102815008776339) (lf 102815008776339)) (lf 3691323417) (lf 123710025212065) (lf 3375457)) (node (lf 1335331) (lf 8412670172896167502018) (lf 7449960547) (lf 1597447)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 1695949) (lf 139104396091621)) (node (node (lf 1695889) (lf 126455380754476) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 12544182333624451366932) (lf 208915598770268)) (node (node (lf 7822230220957683957892) (lf 14228676692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 68725718556749) (lf 3424565)) (node (lf 2214846487) (lf 4228341807) (lf 8634112179769926238370) (lf 3309933))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 11879587985) (lf 16107601972) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 1540282755513368598) (lf 3227907)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 1387137825643986964) (lf 139103053717709) (lf 3408201)) (node (lf 14966841503) (lf 106115624206496) (lf 1612345298024710182) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 126454307012636) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 1712335) (lf 2023603)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 136903762026697) (lf 3326223)) (node (node (lf 972865490711134344) (lf 2031695) (lf 972865490711134344) (lf 972865490711134344)) (lf 135801968320663) (lf 778331) (lf 3490133)) (node (lf 88521223381137) (lf 46734412161093) (lf 16711983273) (lf 11274616839))) (node (node (node (lf 24740957888517) (lf 125355600674856) (lf 24740957888517) (lf 24740957888517)) (lf 11342766245) (lf 8855446076609906966728) (lf 8389615675)) (node (node (lf 99516339626131) (lf 109964048269376) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 14832853147) (lf 3359011)) (node (node (lf 981886983952621714) (lf 16107995236) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362412057) (lf 1013431976714764496) (lf 3490145)) (node (lf 6644129827) (lf 6912811079) (lf 15906726059) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 29140078338053) (lf 1794255) (lf 132507057627309)) (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 121510599237781) (lf 16980590812)) (node (node (lf 3691192343) (lf 15302418532) (lf 3691192343) (lf 3691192343)) (lf 3959840787) (lf 123709890978005) (lf 3473719)) (node (lf 4228112407) (lf 106115691405487) (lf 1603340847750594628) (lf 3482023))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 15906513101) (lf 16174948529)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 5973385289) (lf 3350935)) (node (node (lf 84628054144109948558278664) (lf 16644636744) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 99517749035156) (lf 9298167940976811344076) (lf 3162443)) (node (lf 53328528777241) (lf 106115624206496) (lf 16175128805) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 94569274638376) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 1712209) (lf 1859795)) (node (node (lf 46732801122323) (lf 109963645616186) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622125) (lf 123709622395033) (lf 3522835)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 1107986125593821334) (lf 1843297) (lf 3424599)) (node (lf 123708011454621) (lf 55530236715013) (lf 16174882985) (lf 12080021511))) (node (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 792726454291169416) (lf 696403) (lf 8255135803)) (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 1810525) (lf 3211559)) (node (node (lf 10478164982626875818004) (lf 16644882534) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11585104751532957909018) (lf 1013431976446263456) (lf 3424613)) (node (lf 12013838499) (lf 44535120453701) (lf 1941613) (lf 14227767303)))) (node (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (lf 95119098552483) (lf 1925339) (lf 9298240007368016167116)) (node (node (lf 5435957257) (lf 13087703092) (lf 5435957257) (lf 5435957257)) (lf 11068532859376786292772) (lf 972894631594852500) (lf 210014909087838)) (node (node (lf 84022336846697872777953286) (lf 1966275) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170899) (lf 121510733455517) (lf 3359035)) (node (lf 10805829783) (lf 105015911309487) (lf 1603340847750348836) (lf 3473779))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 8412526040113757855876) (lf 15906611405) (lf 1007667)) (node (node (lf 82814444134824463330082835) (lf 12214460470) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 5973286937) (lf 3547567)) (node (node (lf 88520954929289) (lf 15033172047) (lf 88520954929289) (lf 88520954929289)) (lf 3691405351) (lf 9298154428528259072156) (lf 3293515)) (node (lf 53330676293657) (lf 581699) (lf 16175128745) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 105564391079976) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 12396576851988690042896) (lf 16712130791)) (node (node (lf 46732801155093) (lf 123157785346106) (lf 46732801155093) (lf 46732801155093)) (lf 35737416572945) (lf 1008925627771322520) (lf 3490073)) (node (node (lf 50031738707987) (lf 16644735060) (lf 50031738707987) (lf 50031738707987)) (lf 3691421737) (lf 12986944728738600517664) (lf 3359067)) (node (lf 123708011454609) (lf 117111747322053) (lf 1117024664419893416) (lf 12482723847))) (node (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (lf 58826892337187) (lf 679955) (lf 16846250171)) (node (node (lf 117110136316053) (lf 16644571200) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607889) (lf 68725718605909) (lf 3375401)) (node (node (lf 121506840682645) (lf 16913465468) (lf 121506840682645) (lf 121506840682645)) (lf 1126004372998013082) (lf 7181475939) (lf 3359079)) (node (lf 12013887651) (lf 12101460473106039095304) (lf 68726792429613) (lf 15301640199))))) (node (node (node (node (node (lf 1106053) (lf 1966215) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 745551) (lf 132507057873069)) (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 46734814781461) (lf 208915598884972)) (node (node (lf 6641530511650192507012) (lf 1597519) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691421747) (lf 53332555767837) (lf 3522861)) (node (lf 990878240020267148) (lf 4362592303) (lf 15772459235) (lf 3539303))) (node (node (node (lf 10000375941) (lf 116558433779736) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 7315529805) (lf 7449927727)) (node (node (lf 10805715081) (lf 123157382692916) (lf 10805715081) (lf 10805715081)) (lf 792728653582860428) (lf 1540282755513466950) (lf 3162371)) (node (node (lf 819742003734659206) (lf 13422420040) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550824083) (lf 139103322218701) (lf 3522881)) (node (lf 14966579355) (lf 4362592305) (lf 1892455) (lf 3187075))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 647239) (lf 2056439)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 123709622493385) (lf 3211535)) (node (node (lf 720660063086346376) (lf 15436734566) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642841255) (lf 794719) (lf 3391829)) (node (lf 106113677910169) (lf 1728707) (lf 16175112393) (lf 10200743943))) (node (node (node (lf 1155085) (lf 13892911144) (lf 1155085) (lf 1155085)) (lf 10920688686960707141640) (lf 132506252353737) (lf 2056315)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 14967087323) (lf 3440927)) (node (node (lf 120409073868947) (lf 16644833376) (lf 120409073868947) (lf 120409073868947)) (lf 4362510377) (lf 123709890961569) (lf 3408225)) (node (lf 2617548835) (lf 7822338331541218279556) (lf 8255299691) (lf 1105987)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 1679555) (lf 132507057823917)) (node (node (lf 1302663) (lf 16107536428) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 12544200348022960848916) (lf 139105067180253)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 68725718556701) (lf 3473717)) (node (lf 4228128799) (lf 4228341791) (lf 1876069) (lf 3211631))) (node (node (node (lf 13221666949) (lf 16107372568) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 100344827939109294114897932) (lf 1076488969238724782)) (node (node (lf 14027071633) (lf 16644472884) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 1540282755110715414) (lf 3252619)) (node (node (lf 1677910037) (lf 125357748158536) (lf 1677910037) (lf 1677910037)) (lf 99517816152213) (lf 121510330736797) (lf 3424585)) (node (lf 1318945) (lf 12953567408) (lf 1612349146650951718) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 16107405340) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 1695943) (lf 2056419)) (node (node (lf 15944596496403) (lf 105565599039546) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 119311307448473) (lf 3440913)) (node (node (lf 972865490711117960) (lf 2031823) (lf 972865490711117960) (lf 972865490711117960)) (lf 855784546461073558) (lf 778271) (lf 3539285)) (node (lf 106113677893785) (lf 55530505183301) (lf 15369576617) (lf 11275395112))) (node (node (node (lf 42334217805837) (lf 126455112319016) (lf 42334217805837) (lf 42334217805837)) (lf 11342766217) (lf 8265082710607389065360) (lf 1007723)) (node (node (lf 117108525670547) (lf 12885549120) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 16846151899) (lf 3391779)) (node (node (lf 1286173) (lf 16644866148) (lf 1286173) (lf 1286173)) (lf 1405152774043533336) (lf 8302034753247350751392) (lf 3514795)) (node (lf 87650737709102135901454371) (lf 927851487757353094) (lf 16846282987) (lf 1695751)))) (node (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (lf 55528894341157) (lf 1925327) (lf 139104127590605)) (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (lf 1053944579064422562) (lf 121510330671253) (lf 139105000063196)) (node (node (lf 2080563219) (lf 15435874371) (lf 2080563219) (lf 2080563219)) (lf 12282405043) (lf 139103322218715) (lf 3506487)) (node (lf 6375596055) (lf 106115691405471) (lf 1603340847750594596) (lf 3359091))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 6641602578041397330052) (lf 14832738501) (lf 1085498367919390896)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 5973385241) (lf 3449251)) (node (node (lf 88520954929301) (lf 138551887888456) (lf 88520954929301) (lf 88520954929301)) (lf 99517749035156) (lf 8265136760400524181660) (lf 3195211)) (node (lf 35736342732817) (lf 12953452704) (lf 16711999717) (lf 3539325))) (node (node (node (lf 92919001325701) (lf 98967321215016) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 53331750395977) (lf 1859763)) (node (node (lf 15944596496389) (lf 12482895930) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 136904298930329) (lf 3211543)) (node (node (lf 32437539397651) (lf 125358553464916) (lf 32437539397651) (lf 32437539397651)) (lf 1107989974220062870) (lf 53332690051153) (lf 3473751)) (node (lf 106113677861009) (lf 55531042086981) (lf 16711753897) (lf 12080701492))) (node (node (node (lf 918820095555379332) (lf 98967589650476) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 6107603027) (lf 16980599019)) (node (node (lf 117108525703317) (lf 125357211287616) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 53332555817045) (lf 3227943)) (node (node (lf 10478164982626875768844) (lf 138553901154406) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 855786745484361882) (lf 1013430876934635680) (lf 3457381)) (node (lf 15235063971) (lf 44535120453641) (lf 68726792478821) (lf 14228185172)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13087473688) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063587) (lf 1053962173398220994) (lf 8855504637150434525356)) (node (node (lf 5436088337) (lf 109963242962996) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786243596) (lf 990909030104334484) (lf 210014909087806)) (node (node (lf 87421443301523) (lf 2031683) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 139103053766813) (lf 3440955)) (node (lf 12819112095) (lf 105015911309471) (lf 15369789605) (lf 3506547))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 14832738445) (lf 811091)) (node (node (lf 10134659219) (lf 13893025846) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 53332287332425) (lf 3383707)) (node (node (lf 119307817394327) (lf 15034081376) (lf 119307817394327) (lf 119307817394327)) (lf 4228309015) (lf 9298167940976408625308) (lf 3342667)) (node (lf 53330676293649) (lf 680003) (lf 16711999689) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (lf 2751782949) (lf 12396644407632502292496) (lf 16712130743)) (node (node (lf 29139004465157) (lf 125356808634426) (lf 29139004465157) (lf 29139004465157)) (lf 11215841098488869093392) (lf 1117015867454455960) (lf 3195163)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691421721) (lf 12986944728738600452128) (lf 3391835)) (node (lf 7084274890716363292816) (lf 117111478853765) (lf 1925227) (lf 12483354682))) (node (node (node (lf 385055) (lf 11543273516) (lf 385055) (lf 385055)) (lf 58827831877675) (lf 14698586323) (lf 16846119099)) (node (node (lf 99516339626117) (lf 138551351017536) (lf 99516339626117) (lf 99516339626117)) (lf 7084346957107568115856) (lf 51133398294557) (lf 3408169)) (node (lf 720662262378037388) (lf 1126002723126591642) (lf 6778806307) (lf 3408231)) (node (lf 8338730055520019054755) (lf 14564270279) (lf 59930162339885) (lf 15301927012))))) (node (node (node (node (node (lf 1204357) (lf 2031623) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 876623) (lf 139104127639781)) (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 12544200349672429731908) (lf 208915598884956)) (node (node (lf 7822122132367603810436) (lf 1695939) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959857203) (lf 53332555702301) (lf 3309873)) (node (lf 990879889489035404) (lf 4362592287) (lf 15772475619) (lf 3391851))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 11879456905) (lf 125356405981236) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907620) (lf 1540282755513466902) (lf 3187075)) (node (node (lf 1253401) (lf 13893173320) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 123709890863261) (lf 3547567)) (node (lf 12819095703) (lf 4362592289) (lf 1612349146651181126) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 123155772080156) (lf 40134925950981) (lf 40134925950981)) (lf 88858040197222780681601030) (lf 778319) (lf 2023651)) (node (node (lf 14161207443) (lf 16107618358) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 136904298930389) (lf 3244303)) (node (node (lf 972865490711134356) (lf 1966159) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642742935) (lf 6510338079) (lf 3424597)) (node (lf 123705863954585) (lf 1859779) (lf 16175112361) (lf 10201653272))) (node (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824421) (lf 123709085524113) (lf 1024123)) (node (node (lf 99516071190675) (lf 12885450816) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 14832853203) (lf 3522847)) (node (node (lf 837756402579759250) (lf 138553498501216) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362510361) (lf 123709890896033) (lf 3440993)) (node (lf 2886000675) (lf 8412634141899923931268) (lf 7181459499) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (lf 55528894308389) (lf 1794253) (lf 139104396091597)) (node (node (lf 1433735) (lf 16644407340) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 12544200349672429617172) (lf 139105000063196)) (node (node (lf 1677910035) (lf 15033983072) (lf 1677910035) (lf 1677910035)) (lf 3691405331) (lf 68725718491165) (lf 3506485)) (node (lf 6375612447) (lf 4228309023) (lf 59930162520101) (lf 3244399))) (node (node (node (lf 13221798021) (lf 16644243480) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 14027432133) (lf 16175194289)) (node (node (lf 14027202705) (lf 138550545711156) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 1777753) (lf 3285391)) (node (node (lf 2214797335) (lf 126457259802696) (lf 2214797335) (lf 2214797335)) (lf 12148162724) (lf 139103053717661) (lf 3457353)) (node (lf 35736342749213) (lf 12953567392) (lf 13208364209366475784230) (lf 3441021))) (node (node (node (lf 79790579942186610048679940) (lf 16644276252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875314855) (lf 1827023) (lf 2056403)) (node (node (lf 29139004465171) (lf 12482797626) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 136903762026649) (lf 3391763)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 1107989974220161190) (lf 123160269275294) (lf 3359063)) (node (lf 123705863938201) (lf 55531042054213) (lf 16712081609) (lf 11543085063))) (node (node (node (lf 95118293082253) (lf 16107503656) (lf 95118293082253) (lf 95118293082253)) (lf 11879653541) (lf 8855378520966094717072) (lf 1007707)) (node (node (lf 117110136283283) (lf 13893107776) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766673) (lf 14967070875) (lf 3522851)) (node (node (lf 51129237069845) (lf 138553766936676) (lf 51129237069845) (lf 51129237069845)) (lf 1531963) (lf 1013431976714764448) (lf 3375461)) (node (lf 11208532131) (lf 1035941177349128326) (lf 16040943787) (lf 1105999)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 1794243) (lf 139104127590573)) (node (node (lf 927837191354318982) (lf 105565196386356) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 990910679573217476) (lf 16980476124)) (node (node (lf 3691175955) (lf 15436636262) (lf 3691175955) (lf 3691175955)) (lf 12550840499) (lf 123709890977949) (lf 3277113)) (node (lf 86441664369572614550798358) (lf 106115691372719) (lf 1603336999258325028) (lf 3391859))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (lf 8412526040113757855906) (lf 15906480325) (lf 1007715)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 6510288969) (lf 3514795)) (node (node (lf 84122774184073) (lf 14227767375) (lf 84122774184073) (lf 84122774184073)) (lf 12148048020) (lf 9298167940976811344028) (lf 3244363)) (node (lf 53328528777233) (lf 1597507) (lf 16712081639) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 100066832859176) (lf 110511187370117) (lf 110511187370117)) (lf 6715398561535624495238) (lf 44535388905489) (lf 1728691)) (node (node (lf 29139004497941) (lf 13893058618) (lf 29139004497941) (lf 29139004497941)) (lf 26941055115281) (lf 136903761928345) (lf 3227927)) (node (node (lf 50029725442067) (lf 126458065109076) (lf 50029725442067) (lf 50029725442067)) (lf 9076653868811560468630) (lf 12986944728738600517712) (lf 3490135)) (node (lf 123705863905425) (lf 55530505150469) (lf 1117024664420122824) (lf 12214255623))) (node (node (node (lf 918828891648401540) (lf 100067101294636) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 5704933395) (lf 16980599003)) (node (node (lf 99516071190661) (lf 126456722931776) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607913) (lf 68725987057755) (lf 3260711)) (node (node (lf 121506840682651) (lf 2031856) (lf 121506840682651) (lf 121506840682651)) (lf 1126004372998078634) (lf 1859683) (lf 3506533)) (node (lf 11476983971) (lf 12101460473106039095364) (lf 59930565189677) (lf 15033171975)))) (node (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 82209907429036952849055752) (lf 12080242740) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 990910679573102740) (lf 210014908956734)) (node (node (lf 100615582834835) (lf 2031811) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 123709890928845) (lf 3522875)) (node (lf 14966595743) (lf 864796144299262110) (lf 15906676901) (lf 3539315))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 15906480269) (lf 811059)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 53332287332377) (lf 3178761)) (node (node (lf 88520954912905) (lf 15301640271) (lf 88520954912905) (lf 88520954912905)) (lf 3691307031) (lf 1826911) (lf 3457357)) (node (lf 87045020344130017658339344) (lf 811075) (lf 16711999657) (lf 3473791))) (node (node (node (lf 6198790635083801870468) (lf 13087604776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 22542605918217) (lf 132506252353741) (lf 16577781943)) (node (node (lf 46731190509573) (lf 126456320278586) (lf 46731190509573) (lf 46731190509573)) (lf 97318524526761) (lf 1794139) (lf 3326235)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (lf 4362526761) (lf 12986944728738332016672) (lf 3277149)) (node (lf 8264866511433774596240) (lf 125908377247941) (lf 7449976939) (lf 12885426183))) (node (node (node (lf 647199) (lf 13087637548) (lf 647199) (lf 647199)) (lf 58827831861283) (lf 14295916691) (lf 1135045110511911098)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (lf 8855234388183685070992) (lf 68725718605853) (lf 3522857)) (node (lf 8117288054694580748428) (lf 1564735) (lf 7181492323) (lf 3424615)) (node (lf 1351717) (lf 14027399305) (lf 13429720636300764741676) (lf 15435874311))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4030405f807a017a52fc17914bd2bbe2398113094d0dee1bd808294af000c52b86d48d531aa40014aed80a609ca575c3cf07f12ba63da8ae786e61c7e393871e8e371ee438d4a0b8156282a4d3c7b9134d1e3633d8376850b0a140fe47358812189c39a87a70f192b9621d843d05512a36546868695c72aec04b831d007e01041a64abb91ae2aea570c80f041e20a256fc431087618d256ec2fb08d218d256dc16906f12b662a6854b13b11ba6242848687e7155c1f984a4837f020c0df86c30f4a1ba256bc089010e0e823c8c44f089615ca364c6670d0d0dee3c886c886eb0dec328837495ab083c44444e989d213ac1bc4ad38a8a236a568c6130c690fa61e083e8959f05b429d44858c7a12142cb4a3186a20d3c0908a30959b047c0a24acb839a076429b4ac98c421a72563c3af076a069c5034ac587320e5c04b4ac3842a082c43549b190be26c44194ac185ea281a55fc05901612af623984a88a7b17ec4b545378a7a103c29b4abb8fba025a55cc3070655150623c854109492ade3d78682956b199c34f4ab380de072c0c346a58f4a1a940014ab1821a12a23a9c74f0e511ad62ad86b50ea52abe32280a58c1e1a3a02fc0a5003e04fc02f4aad85d20eb2030c0a5003e04fc0304aab80420cda39ec73d08112aa62658106954f192424b4aa58a5e1262278c51909e12a8e22c83fa94130d4c1a882c914112a8654a8a4994921a1a54fc67b04750cd632b8334953b0ccc32b849a953718ec31f868915331dd42ca4a9788e612cc1e7848b1422164a54ac50309112a4e31c8488952308f41a949ed879e27b2547c689151b29242444a8b84962752544c3eb0b552a1e17782e1012d28763418775943a1dd2506c4c70cc51b6e50686da8d8b1b140414a8582020cc2541c49d07920fe20d2c1a502d52a0626b866288b7116c04187410f4a1b0a53fc2bb052529f6127834e932b19443228011017a26541a982c906a110ce21984310d2d29ee328832e94f31944115832e94ef13cc24747378e6e10224f6c5790b251e562bc8473091627b43a187b90f292626062898894eb0384539c50514d929c62cb863d091529b625e8a6c94df0f3c4fd4a6d879e123a535c4d50cc51d7e09d82728e73092c1a746af8ebe10243578738931306840b545858c9a16144c4868e94d31a2431b859494cf0c541a949a9838e26a2532c08905de0e841d94a63946a1a1a530c37706ea19f40d081688e9f1ee43a7423b863a0e441bc4237846e002411d4a5f817e13ac0b44a5d8156025a52dc121012d29660ec857485cb0b9404b473385f60b9c04b46a78d4e1ccc2044a578f4e1aa252ac3ef0b820fb2529c6670d09294623984a681370fe404d83f6949f19c41b84a4d8c761a7a525c8ad041e25b2524c7af0e8f1e8c3a34a4781f60cd2522c15f073a0de2370c73508111ade35b86e094870c541984a41843609ca51fc31d02be0e745104a138726284a4ddc5450d3d1ede404891f13760cc235ec6710a8a1af43db869e947b09341cd834c9477174c4bb4a398ca6126251bc46509a615d251ac9c50f5128ce1c883509463093404b4a2f899e03d40a449ad935a0caa516c221066928ae110832e945310dc21a868e944f199c2fd8684944b265c2d54a238cd61a1a510c351143f19141bc4703853a1c0c3424a1d8f261ec250dc24b063e0d4a50cc24904e5285e0ec84d50295263e4c78596942b0a94153843f00e9284e1ca809694231dd43c987488dc70934371839706ab192c1aa4a0f84960c7c1a64a0d8eda1eca505c2bf1413067404b46e3872e0d3235dc6bb0dc51c0e3d887930e05281e17180968ee31eb43b84a05843a0cba501c2f712ed280618c832e93ff184434849fd88fa126235ac6b50ecd27ee239848a9397143434446dd8daa1e9c36e474593961d124fcc31b13ef039c19849f593ea0ba417688f893eb21ec17b888c93e7185c34849f18cf20c5c1be49ef862e0cba485c90b002d27b6239864293d7135c269896493d31fd449c809693cf135c266895a8ee71e8c3b948d191a21f7400b46f78f221bda4f2c65d0cc5278e4e2876293c3191433149df86360cc24eec0fb13b7192c19849d98106102436287a70e69275e20d853893ab0d3c1a981a70245274e325833293a319e44e7c52f0d251dae3b6876a939b156c3d5c7ab13971eb43b249c9863603bc198477f8f461dfa4e3c5050372156a4e2c7b90f6d270e081833693831dfc3d187bc937f0c541a849bd8cf219624ddc31b0632005a4dcc5450ab51a562978694936f1ef44dac7a30ea526ce2f986909363149c28b841c8e231aec38849af8c861a1c3ca87b90f5126b63a5870e9357143434349a983ae025a4d3c7950c851b2e03782aa8d67020c35986ca934b14242ad49a38392076c04b49a18e161eba3a5c6b70e95267e2398488933b0aac15481f10529266e3d687aa9333133c33145a98af2083412185950b52265e3b7877b8f721dea4cac01704b202f41a94993800e004411c41f583ea162a4c8c17502e601ac0aa81530d5b000c04186a90f4e1b12355c0030d5a1aaa4c7c70d131b1e4c3ba47258d761c924c5c7ad0e89262628a85250839261e00184090d561e8439b49858a421a3a385c6b50e15260e46988dd11b20f3c24344198832005a4c0c113097212a24bfc4f90a82156a4bec3591159) (q (ReplayFast.packedGroup 6 0x3f4075876c96f719ac4d54b798c7a16aa5bbc7370afa1aaa3c5c231065d17fe2ff84090f152dd623a84868d5f200c48c89d88a231abc2884b7383220dca5b8c84701d603f43cd4b6f86361e225aac57d16a92db649f89110ff627625b5c6930d2e183c3018b698cee2d1a5b3c74f09512d0e1da8b43075d2d962e283e496c7254400a800b00261e623cfc9390f3d244e33b86751046002c4894b618c161a3a57ccb5b15f12d7e579860f11f12d76308861916b12d6e305861516b3252400a800b0026005a57cc96b1282183c00a800b15f1150e308854296af2234305888896ab080c2ca4913904619d433b89128c2f03ac07e87968a87185c4b543c7878a0f1c32c44e38886111c2af418f88ea13d42a184e2831b06340c7869e96a7080c2be8485134d2d1e4328b4696a31efc39785a6969f1b9c3de4b4d845e0cda5a5c55309b52d260658330968f002c00a80130ead2d1633889a696870e643994b4183fe2c4259fc5450d352cf6086835296771cf408886b28f3f002c3cf4b39876a0ebc1cc8a86962f2c5c4b04af391de2bca59bc8e10b9e234a58bc473162d241e005890695ab082c56a4b35870a0e1c3584b338b2e1ddc3988b3187d60fe2597c5790b292cb61e783f90b2e2cae3b8872a96531d244c68596964f1a4c301860f0cee2c6a592c6150c0e2bd2591c671070226ea57ac8a115e92c861068594963f0d3c1a981a7163b02f40914b1b917a005400580130f112c6616481ef04b12c5e25f80d90a0a122258ac37f122d2c4e0088009020d2c4618a832e84c309841fc4b0f81a6038c4c34b0d8d362c2e4db84a496130f3c2cb4b0789ea140439e4b058b9e20b257ec45908aa2bf2581c5790b5529c61e78a709217002c4854b01929a1a5c301860f120a2bfe33b8692920b002c4824afd8a8615244ec46cf84f2160436742d785ae019c14e4afb91062234307891b8016246a57cc0130eb52bde45086970d26180c307867715eb0054009800b0f012bce00a801300161e1a578c97715df184434b4ae381fa03ac3c94a1f905616dc4164995863603ac19849238d261a5c33a86770c32002a48fc27d130d246e00980150e4d245e33889ba922700540098796921f2b4c2ad490b802a004c4684907802a004c3ae479f802a1e7a482c01500261e4a480c2770d5920fe41f88e491d312c441348b786be0d84407489b84f2293a43fc697075e0ed431882bf0742217e04382fe907f2784349481d8342031409247f58c9e12623f3c2eb05be2b8a141c31d0506086c12581fd0c8e0d4c1a781210736025c02c82eb04e51e9e074811f0f4e051451e8059012d1f461c887e307560b8454381210fa11f8e17483aa8fa30c741a683510c8a197c1bb828304b11f26184830b0d551ee621d843709391e8633e87a106f1014e02980b08f5b192c50f47a7864a11fc08e81630191057e509809702be0dd23d1c4eb0cfa1e8c191837c8f4b195c24e47a38cfa105c3d0832506f91e860b284168f3f004c3b646f18a8a2ad2352c3c10939086635286ab0de21cdc2fc82188f3b00344ca4017900a005a3cdc7f90f391e66405879a8f2f1f1c3cc479390121e5a3c4c7d90f251e1e3f087888f031f543c3476d8fea242a3b0c8010f011d763e4876c8eb71ff43b047578f9a1d72393c7d10eb513c63f58756889b19dc27843c3889a0f0a20ec7f108391c863f78726806700cc39043b78fca0eda1f7c44d07dd0fb622683ec8e7f1fc439f441d8fce107200ac0150839002e005841c8027004c20e40179236005a3cec90f002d1e6e49180168f33207400b4797923e005a3c9c8b7002d1e2647480168f0f226c00b4781922e005a3b6c83f002d1d8648980168ebb217c00b475b90fe005a3abc901002d1cfe48380168e4f241400b47218fc6005a20bc417002d0ede1db8016878b0f1400b440d881a005a1e0c3c1002d0f1e1e3801680071c8400146df8e421b7a204c76108111bd63d086f48daf1e8436b46e18f4e1b82354c7a70d51020e3d2808283db1c9c0f641978e4e065a05dc72701750076393801c8dff1c9c37f47058e4e1c12373c7a30dcd1cb63d1872c8dcb1eb437246d38f5a1b4a368c7ad0da11b363d686cc8d731eb435c46c38eda1b0a39dc76d0ead1cc63b68730885b1e4c216472f8f261e02377c7930e5d138e3dc84e28d9f1ee436746438f36190a376c79d0c851bae3cf86428dcf1e6432146e58f2e190a2f4c7890bd11b4e3c385e889c71d6c27146d18eba138a216c73f0859102639d840883db1bbc0f646cf8dd607b2366c6ed03d9065e37381968d8f1b940cb40bb8da602ea361c6d101751ae636780ba813f1b3404f40838d86020a358c6c70105007635c801c80071ac400143f3896e0fca563c03f158d2656009899494cb021c532473588921cd252ac4b515dd16161e3858494430c7451049b190ca26c2278c47d09e10f0e1e18a54947b0c7451e42478072091a08dc0370235189e2248626809f00d4027445d888611724dfc65d137d28ae18c8a2a87cb0f041f24063807a018a237c44b08dd11b6225846c88d7112c2354123807e048a092c03f02490966020825884af010412b4481878a12021f1c3c107c50f9e1e083e68c57114431541f5878e07d22c5c3c70b15154622785508a9f113c2a743ef87860fba1f6c3c307d918b6228862c80c3) (ReplayFast.packedGroup 6 0x15d424c849701f210bc5e683e69077260c1f581151162090c09588e508e612cc48788db03b2234c279850d173a15bc41d8045029a285c07281a90249234e1f583f111a5260e26a88db099e2364487c12b11ca0fc408a88b104860fac28188d391a62faa46ac99b0ea1234e2c6857917a616ac42cc72f0e91045632e8663095e23842e885cf0b8616dc42c88d311ba237c08a8817133213546008bc911b1045647085b711be19742e188dd0b9e234c2e888590cc612bc026811511b6131c46c83eb079e30841fc8b9113f5045632e8115112a23842e188dd0b6e237c2e785d110b2198c09588e50aa6049c2bc88d3062a0fac48784db0b561df43b88b9f11a9243e11e8b3d1819235643c8a43162208845e547dd8f5e1d1c5c541158fba233408a88d9119e0d9c40b48cf8cba26623eec8d70fba233c46a8b3910f1233e467887911ab04ac472866711c217442e185b710b2237460388de919f06b408a88d913ca131c46d812b11ca235c3ee87db10761424263890e8fb707440e18ac51809045647089e5095e120c09588e50fb6233c46a8bd5102e135c26a88d311b611cc28185c311ba260c3a187490e9e1dec377898d17be0f3c2bc83eb13da165c2a0809b0b4e16ac2fc85f5042e082415b811498471dcc3d78a529843032c06d8a4311292a862398503154127364e68686921f04ac4728667121e1eae3d58686934b06cc4d24c1f81962e4a60ec5f514a523464688764983702d408d4c198ed60fcc2434c1789e6142424c80f51075305636b811a98270b240d5839e982313cc3434c0f8eea1a2a600c5c311ba26646004c0d848622c411e83eb096e154c1b4889511c60c54095865d069e23941bf8ad3156a26dc2554c0b8a121b22604c65d14192f1e5e384aa980f15e45c245918dd6269c38887430f520cac24685910d11301654383ac959327145644c03844a0cba3a2c745090d2a461818a9097ef19b45fb4c01879e23625ffc47309492ff63378b3e97f70fdc2d3877b0e512fe6086814a97ef19bc4ec4bf581e60cc25f9c4a50c7a169a2c3c5870cb12fc607c849b004605225f7c5190931166631e859897db083c5974bdf8b6e237a587c4f50a022c3a5e4c3eb08e62f1456984a4978b15e45f74aff87d6169a485c6770a321a4a468c98b091104ae470812b11b6234440b84b90ba2170c2e785b710b2237446988df009a0fac48588d909b611cc1e789e507f222c4394874f1301242e46b8bc90c06183c5e28aff12152f562e88bde91a32fac5f088d1099e236426b88d3079e2f5442c8473095e0fac2bc8bed094a2fbe3a887550ee21bbc397859707f2097c2d54bed82562b4a5f4cbe90b4d2fae5e688dc97d31e0c3bf873b0f7a129431c8b3e91a3198c09586450c96279445888db17aa21641ad889506620cbc3498691019603dc07980fb01ce07fc2cf84f3087617cc46c88d111ba2eec29a822111a62f9e20d8b898b9e187253dca7b0d21281e5f28b89158a070c50383ac97cb074417a83b497c719d43484bd18a0a2f3e2398489094a20fe4c5875082572f3446e883f11b22f4426888d3179e04ac5f0c8df0b6e23825e8c66317a2196c46f8bcd11ba20fc46c88d302562f3e2f98bce97bf0da442c483f898e1a04290883e825715e423984b302560f3c2798bdd8b262f6e5088486825712cc1f584730af20f3c54b85930ede1ddc3a78731095212941fb83f90a7e114c095856b09aa205a5ecc19f0aa12f5e42c8bd58ba223825e9c4730906234c259898297a3173c4704bcf91ae1a4434b86770cea14944854bcd8b8623825e5c0ef020623425e4c6910d2e19d45e24a8b86322a2a5e2c8d70a322f125e3c73b0f051da6377876897830ccc54e831b06322f02487c8db095e243a5e2c52b12152f0e266849a97830f841e04bbf916219ac4654bbd95ea0d945a34bbb879e29b4508859a85f30b0c0fb829085cb0be41724b41968225e25dcc22513dd2ede1128b10976b00ac0834bb3862a0d3a519c31d14652d062db85d10b9e170c4ba8873126a25bc2bc8b4106c6232a5a0c3cf01b20da44578b410b2e28444fd4bb1862a2e4c4df835303de0e5c12c4baf8992195c5d6c52301ea12625d5c72f0e252ea601683e6974f147c22f857494b72b141a7835104aa296a5bfc5f716fd2e9623c847b130d2b4618f83210781118e088810f0d5904564ec87370a8e1aac08a8a5085e70bcc2318ad0973b15bc2ba853f08a612943a983fa970b2e7c2fd8b53931a1ec43424485897a140c34387af0ee61d1c3d483cf14da2e745c284870bf217d43208477090a1cf45a9821100052e8e4d08a2297430bc41da4b9f8bf62c825cec3cf0dbf164c31e84868bc30dcc05b837106e617840ae86df0e792e1623a84fb170a1a1a094c4b50a061a0c3d487af0f661d3c3a3876b02512e6e198833706360c6411882330e4d167618a865d0b6a2c4452182330b3a041c3ce8658973320d44ca87269707212c07e8b82972f20e407e8788972b03f427849fb896a27ea5c9c31506652e463778748971f0d8c1b588b2971b0c6c18c8792971712d44cf45e38bc6269a094c50308e6151454a84a70252156a5c4cac5075d2e1e3a387730b36164c0ff863d066e032c245418f82b2063a5c2c7af0e8e121a5c1c84b01d61d825c0c47709152dfe2bd8b208317062c0ca855a96fb))) (q (ReplayFast.packedGroup 6 0x1e32668c51d0d25333e3498691014a333628e8ccb8c062c6a664c6030d21331e0a68147007a069c3994cc58706230a661c57910ae2e1443b4cc18a1a11cc2598a8c994f19745354c8593f60d3c0fe82c5073d19fe1e38419082e19fa5b1c221045e1e62309c6130c0a2d8a5d8c05902892a2e3258bf48f4f19745d8445b801a1e9a210c00f15150a0e007828282cb00340b241938a06199c34387a9138a2cfc258874f08e615143d78747090e1ecc3b583f313760ae45288193089200dc2ad8557013a108422d459d8b961672096c4bb02590ee61dc8c8495fb111c57e4c4d89623132231c03708c52b662238ad8990712ec6414aa189622a82545c01115152e961de8ba48d5f251c3574a0998e628224c1c4b31305063e339818e8d9f0c44367479d800e1e720b2c67d02c92bb61758aec95f72d6c57d439389920e4a5becca710e12d760808b7c8c2f03cc30b4b5b8c122d725abc60716b5150e2a18b569237220c48d4905929a24121e1c04307850fbe02183ee997f07dc12c4cbd89ca154265dc3cf0c8a1a4434985f309e62f6c4f648598af211cc1f584b3079e16ac42c848a997312cc1f584730af20f3c2cb876f0eee1d3c398874b09520fe4245810d008a032c0a44cb7934e1dba65ac0f704520cca659c48b06530ca42cb4bf1899e001c32e864901f201545f88bdf024932c63bd8b02850f0a1c1be4c578c121a42356c0470d592eb6092814a8f430f4c10b8596872719245d6432587260df40f8829082cb05941928011000e106c3d08c5706f932be1908792995b03fc3c94cab81b60f3c2454ca987220c741a74aed844e2bb2653c369115903161c886790189275663989d487db010c1f64ca5863a09341cd834e818b0c7411d80c506a1328e2988696994321841b4889c993f22b41ae88c8993b0eb41d782e31799326e64c889306c6215264cc35d06d2215a64bc86b114e0d6c4614c938ba2324a64ac0d914e5324e463836111f128d651a89ba99231d3c2524b098af22c22647c4590abd323601787a4991715e45444c898af20e0c25b854513760fac3e087bf0e761cbc2558c87867e16aa642c3cd07a6261a641c579079e260c640cb370b2d31fe2a289bb0c721292096c3eb079e15e409685aa93f70d4c0d3834e825b1df43c1898b0e7627ec0968abc98fb199c34d46cd932e169a103c30d0af2091413c82070b561b343be4c7b89521bb639d86ec98cb10446324b378e761dda1a1cb3706851b7e34487af0e8e1dcc36f4c79842a0caa19ac47f066a31de10e82290789303e24d8499079213cc607859298eb126c24c843507cd31ce01f804106a52de62bc83cf0e8e1dcc5368597019607fc1994739863e1ce2097cb790951048e25f812e818b03140914c5d92be2a7e2e1896283430c741c88351069e09341258c5d05d20bd404b815f03422a7c1484c7183ce091a637c3850c4a1a72636c47311a306e428288d0940b0c645024b9781fa2e5a635cc650c3931a61c4891698cb106c29a4c4f81b2313a630c0d90a1a2a3262dc679062e0de25cbc229066d2a5641c8995065e0cc410e8b9682631514632412f8a8a11cc6308131025e316c54a4c67874e2732632c1bb18c1318e284880c98c312e4281855b0ec61d943a7898b14a204b45c54c4398861eea62fc7dd0d0d31765e683aa9493199c5244c5b907e294262cc499092e03bc1e04c4f8a1a313a62bc2c5052131561c883ac98a711cc06c850d18a317ec5474c458cce15146224c4f8cce2a3a468c8d10ab531362a2874f138a294419e89ba989723e41b388aa989319c44f146db8a0a278a099c6db0265311e463835d1155311628481b31399310e4cd8a2698830c341c4834291d323a425a84b912a523a647488248247068409143fd87fa16c261fc0f5099a127a61ec31f04a60d4a61dc06302950a2614481fc803f051c00f814a987330dc42d8367101d30de1b28369103130d6619885b06b2215a619c36518630d6c4594c2f90ce12c44344c2d90c20d944754c2b8a1a2e2a614c0e101ae2092613c545120f06e4421c6670a1227321aac843120d0d361aa834c97d30fac25b854517d218dc31e8b0c984b25343038615120929760cc8a5c9843253430786031209305e16282c903f930360498095074130161118a00980321dc105885695272a4c3414beb891618f42c94b778af62dda54cca99144d20ee27f883a94b7197c52d4be18242052a5efc14d033605225ebc2090d552f56107859a814b14c40524bd385560a943028294979b07445e648e3822a238a5e6c1c3012d2f2e0c0817d087a01da5e4c1cd07692eae5bc84a4973b18e43444115822a2f5a5c8c1d307692cf61f584aa966f2eac2d54b2b907e2e2a4f1c69f13c6156a569c5f50406261a4c1c11307d62af2095c4fb13b10456095811506c622c2095cb3702562f5a46ac59316560fda334c6690a82235434348d38c92126a41dc6690d0d1d4e3be898b090d04ae40b8be1022a22c4095835f119904ae1f8812b11ca260c41d88d911a6236c3a98c17121f19244cc47539076236448783f1130620ec46c88d311b60fac09588e515a6199c4cc84b70c92126c1e48753035a27323a9c14d028e011408683f90ea612aa469c25b03b2266432488d30a26243c0a6849b0046018c04380a90aa215ca487c115116203ec1ad889491a7) (q (ReplayFast.packedGroup 6 0xe8c4a689490826105420585d10b6e21945de835f117a022c22089508117024c4a480950116112c228863505fa0b6c3484441929225342e8886506be22f41b588230b9e249c4328667129a1974309894112061fb422088cf14d624e4242893c8c2725342e1894885230c5c5fa41fb8202290a0facb11176a290a049c093129907760ec87908127252404985c31281024e14881fb0be6252420a840b0b1a077430f86310b6e07d4309865d0cc60c542c6825b01262c44198802b047207bc1a981391639184e32e89450af2096c2098415081622845f6876f0c26238c39f8391177a23ba39fc31d0cf20dda309c671060e269c1b486631046133c239893883eb22f446b88bd03ea0d7c47741f5917a104c04983b5075a0d8c41189f9039a05a44f88c0c83bb0a444a4841316b6184c0ee85b7128907762f9857903ba192c32e88bd048607d42e7892706c60fac41185ab0efa1dc45f68b2f114207fc52341f58be624e40fa844f8af20fac51289ec83bb07740fac5cf124d077639f88ef184622842d286670b1a096c5a9893903ba24f40fa8c89117907d63f8841516220c5416d81f5045e08844e483c50cb10776049808b0896113c53584c70ad61e4429181dc96a727b41e78b530eee24f43988a6b104601342608b308e7f308c45085790826105420582f11742198c2e789270e7e24f45c88a6b098e0d54411893901b22a5a39fc6670126022c2a98b5312722664411873f03bd2d4e2818a89943a27b239fc10114860d8c45e42db8ca22c44117822106621e7439f429385b60ea2148c865199a25220fdc9490826025420a827503f62d6c57d8af905260a4417c81f1199a21942f98cc3128a25342e78927198e15e43b787790ef62d4c4778a95117a090c5444b538e0a083416a829a83f7252420a840b03f6187c2e1894c91af0d6c45041fb92a225240fd88d70be60a7c3068b53117a33344a0857910ca090c4a685cf124e331c3b7877b1511331e5f689ef11412d4e3338941199a219458888a116a62fb246bccd5129107ee13a8095082a235c14a829303f607c40fb8cc719ab330c4a24cc78c1a331c4a88307128219ac2f98ccd10ca0d6c5f688bd129a1dbc32e871b19ae0d3a666c5d11299331e19788a0998716dc4a64b2b8a62147400a4a559656295264ccbe514263272628c9fb194a025a619c2211621308e6118bec98370d6c4634c018cbe094c1a74ba386b623225b7c35b10dd0ace15b82b304c92c9e619889706be224a58ac8af15fb0d6c4394a958cba32a2315c4d50ad90b06160862a94af19e43484a3581b620ba4ebca5718351a2e20085bd07dd18be37889788c0b21a4460835f11e5180630c8609002917be1ad88a88ac30d8c46345279376230228dc69108761a4a28bc04b15450ff618b8330857310444eb41778a3214ac58d407380e6231a0afc54513c501ce46488bd02ee07443ec82b9142622c43388bcd059a0b141bf81d31182070c399815f0b6e231403985f3164e232c51a868480e719c434b86351196170c2e785d1118611b4661807305510ae60bb87d9117a070c39983ac82ef2e840bb82ad85f60ed20bbc7d9117a05dc4588a13075d05de0bb83b4851b0c1c63c4177917a1f64338817710ee057c16782f70e66215c1d781a3030601940128077087e328c465828d1186170c464428d8bf60834381417782be06040bb81a3075d05de3ec88bd0e660ed20afc7d9117a057c146889302ee149c0e985170e660bc417d8b15075d05de146889302be05b40bb8857066e08a41478a9482ef23046008667119205dc45f8c0111761f5c45a85c30b9e230c24288b8851f0c645b7428b8d3e0ae434d41778a46230428d828d11263004340815f09e61f6445e828f035a070c5e681d102ee1ccc156862905162efc19b83ad0662272416282c90caa192c32b83190f1200bc114849b07fa19442f843fd895e17743eb88b50be6181430088c30d16330c3d988c50ed627341fe856115fa22e2147c51b051a224c0af85ef17420ed419886550ca20c5c18c828f0c6218bc2f84b1583460cdc0be802700ed17be17383b4851b17bc1468c0102be13cc45f88c919a6215c34087d9117a173c2e188b911860f3c1b48815076a0ebc39982f1198e0e5443b84af177e17ec36f4add8bf60f3c36f45ef98022324333851705ee0bc42f7865b118a330c2e188c28bdf266464c88148a2f0ed4146cc010fb222f45e681c30e66074c460817703a213cc146828b1162288c3d489c5162a0eb2145ca1305160dd2146c5171801057e66688cb0a2e232420d841111963144449815f19aa21dc06584f30bde14cc07f80ed0f120a342e188b11342230a2f7c15f0bde17ac56e8c5119aa05ec3ec88bd076a0ebc17b8a13174622c228bc51b117e064c46085170a4e2c6a669c2f70769314666a887702f6032c2798c5096cb168c21a8b6482bf335443b817b019613cc0af8c5181fa040407980eb102a1e2466688c9119622fc3ec88bd076a0ebc3998395177e173c60288b9118611cc25d8c5082bf33543ec88bd19a60bdc17382fb02be22c45d18c01999a232a5d1c8931802032c2798ba3157126862fd8215134133662fd86670d11333628e8531199a2f8c58d451b8a5a146c58d4ccd887633324d0c66b157226843444cd786fe0dc266ac2f119a705ec1da478d8bd6) (ReplayFast.packedGroup 6 0x343a659cd35196635146a14b19937e2c645334d478af20f3c5ed85969a8b19745888a4301ce03dc09c8d450f35350e4b28d35996633ec6a1865d1a8e135c2578d350a8a11040c98975126a214435ac3eb0372141435a8d1c9a6b135c32e84af088234b447186710702151459187c10e76347469a8d4b83721b6a6a1ccb31a8635264ad80fb1485351e18a8331065e039c07b80fb02721db46a2c1ef14cd350e6598315095e1104427854508e60cc46a0c0cb11a134b618a8331065e04e453381ef1a5932ce67d84af1966225c47d88ed11ce1f7c42d88f311ee135c26788eb11e2151423988f907d612943a88b0f1a1f170c47a4cb39966343c4524cb399f612bc65988ad1152215426b84cf113a228c2a2847307d622ac25285c31a7f228c4538bc5879e2f12659ccfb095e0d94438886d09ae133c437886110ce151423983eb0b86129443587510af20f3c4c58771196534f642784cf108934ee4e884d89a730c741bb834f058632fa69bc28b0ab6155c0c6809d037d305660a8b349a6b212c1f58840806f00dc01d84aa9a6719143494d3187360d341618376995f00f465748ef91de068c0be4d2f845e1e6a696c31518e619e452180e701ee0f1a4cfc50501c2267a695c34f0caa0f0a693c1b7191d06be0d781b50d6134762a28bfe9a2b0c2c08d4cfd81ea33f2587c3cf0ee2262c1078b0e987b197c61e4b0f8b2e1ba4538857b0afa2c3a374c3cf0ee2262c3748a6c99f733ec18a865f095e34544b288fb1a3a213c0dc8d2713ce1514282855b0ec61d3c528810d14ce094c694cd1f0661349e67d8d151a4b0c5468d895b01f60cc2691c087033a0514690c02100c5347e07380f70f2534762208cfa9a37120c26c4d19832625ea68ac5b71a291d162a284730326214449a896f037214141e787450ab53456220896309ae24c426789591a2a290a68bc545122e26dc5284d158cbe0c5463984af01ce03dc09c8a67137e094c1bf83c70eba19942828545183226ea689c7750b3533ee6808cfa9a23213c2a28cf69a0316ec2df897699f7340467d4d0f86ca21a2686c6671981342e67a88489a13219c4198cf58a8a33d234dc28b0e6a1a6a683c5b712c5340668085b7115534066808d029a0b064c47e4c1988e61eec3e0898b0e763062681c5b711f134061b28cff8b6e21ba679c13d19e533f607280f10ed933ee45688fb19f30d944384cf7915a256c67ac47319cd05860b0817c99e7072c49e4b73843a08a43c945e196e61782678c333045231d2677c24f062a162410e8c8499c328141988ce1065d161e33a8586976b00445da4ced81de040c1e34ceb87f2026c0274ce980aa09ca673c0e111a133962958ccc80e301c40c34ccd801600546664ce388a60fda670c02b0f25337e0ea81c5012d33760a6849b19b7008c63a4cd79912213a66ac22d043e1e4a666c0130f2d331e0e5809695db03c4072879294832bb41758a410f25078604481e0998712c425b8928995b016c6564caf80b6025a656c1cb029932ae2798509093203d44274c9d93361b221e1c3c30b6132660768cac991314742988904834306840208ca898a314ac1f04c23849a025a1f0c013001600543cd43df87c20f7c20e8013002a0f02606c013002a002c3b04bcd8d26146c28c8904976b094c4ea4ba987ba127a5c8c01509e12d7e18f8cae96a723e43018b5e968700fc020834c96731f6c4d14b2d93da28445624b2b92be27b44b04af392a614a44224ad5821a2b1e11e837f0699095e0f78256958b13046554ac18a562bca543c5211105297623e8b4694b72b0c56a88528117022c5954a4781163262518c08b18a128960458ac08c03022c3004a1381162972505c08b1939068604581a0940f022c50347db81161f6a504c08b179927c60458a5a85cb022c17249a981162d0a4d1c08b1671002e045800a8027022c00949238116248a22dc08b08b525460458a868fcf022c3f3428381160a0a00ac08b00291f4604587d0929b022c56249498116282a4a2c08b158d25060458a30927b022c504473381161cca2c2c08b0b0924e604589a8924f022c4d149038116284a04bc08b012d23be0be818709d605aa46bc3c9093d22f62dd8976805b125c01684989143146429589049107125c24c8a29175121964c68592904716fc2de88608fe319d433b89048fdb00b4200460d8a86224430689788847156c211855e8f2314bc28c852b06a91cfe18e83528c2725cc228c5d112e1112e1e5848683bb08a40ee437987d61292192c32506f111060798a42882b11fc1e2440b88e6151446841dd81ee0cda049c1ef13a9022e4a6808b11de102c49e8093104613540ee409392922534228844b0126022c47785cf124e16dc4a2840b127a0fac2e888650c26250431a82f1110608342bc804d06c612ec45e8c09165a24e2205c949011623bc225809308a2253431a82f1110616dc4a285d110ca184c4a0841308162542209c57905f9102e2058949129a024c2e785530ba221944118363117a279426d86910d2e1944249833106d22282205c0930816254420986450d21104e4a689490b6e25142e789270ba2219430989411332198c49c84af05b5102e3098941129a2524228844b0126022c47785b7128a15e431a82f11106174443282fd8cce2e1216dc3cf08e615141f58bc50949025608684aa8117)))) (q (q (ReplayFast.packedGroup 6 0x1c1e5bc87668df312c44e342058f5202563a7809504091bce64584b707d62f1a317c03113ca18ba373c51915811b7607a852f0fea1a4a35fc5b312ed18be4b2862f11f51ad6211897f13b118be31788710d6a03ec32146b59486190a353c11f0f2519be2bc8b9e8c5f18bc065895b0a8a12c4239866d08822344427466d90e2190e1b288ac8c5f33e452188ac8bcf33dc427458b8dce1c7216fc47b016a12a20aec21b04e60b7c1758096806305740188cb3090317444b141e18e5e190a018c15d196633ec01881970a8a133c26b865d095e12045c981e1043a08a411589570ec211043a2811f109634b44df81b90a0a04541bf8c488903197418a8c73099e12bc07380f301ee04e44df8a1b06fe1db41e3875d0cca352a0f0c4cf172608ac2208185062a135c32e84af0e8a34b42e8811512d62c8c3de884d126214145bc403182ba133c26b865d196633ec25780310272286c0f0889711ee23ac478854507c60fac01b883c83c3133c25781e11152255c239854519ce212c07880e50ec1078626784d7095e07841f1c0f101ca0d162e88016806305746598031032d07860f081eb8ba225642a2847319ce2132018ccb319f6184c018815d099e32cc0c28545021a135c32e84af14a21d544da872f0f7a2c8c471831d03d60d3c11e85cb0ba225ac2bc85ab07d624c20f5c4af021a151452889b50f7a1d443b884d706fe26ec31b86650b9617444b5862f12620f3c4d98592806305746598031032f174447c403781c22f42018c15d099e19746598cfb095e00c4190835106fe00dc0cb88a912ae0d144254197806e1974190835106fe133c26b84af032e078644e88a3106e151435a4197899e12bc2e889590a8a34d442641858ba2256201bc65d06420d4c126800d032e09b40a240319966057432e8a1b099e33ec2578185006e015401888a912ae33d442540378f021db467a875c80630614659815d0cba0ce40a2803103c20d4418181150ce206b426784d7095e049c2e581eb0af2151459187bb0f821b9439d876b077a11cc01b84e3114624a403e884483c306740f0839e806332cc0a2818502ba197450d84cf19f612bc18e873f06a224f41bf80a100621e043b6875d068b151469a4031899e135c257826b0062172c2e883e3081e1044240858b0cb219e43a2895883d7229c6858954830b32cc0ae865d1436133c67d84af0cda04543388381030a22a43ff89151286255c3b0830708e6345c2a28b230032343c3e187bb0a0213d438f86e506e60dc42f381eb016e261a0c2c15d1966197433681151436133c26b84af030a01543b684f103832c8c1f587c10e7634720c2ccb302ba197450d866d022a350c2578145035a33cc0e0830318460e7c1a282bf0ba209cc00b83810ce2009c2a28b2313c61f0c279871f06e6053c0c2466d9a860c7451e8a3f073a31cc04b415d82ba259231cc21d04521e6a0cbcd43032d16be35486f3048d08164e2820482bb057447d42dd843a08a43c342b18326256a0aec15d196612bc69284cd0a8a11045218a050196039c07b875d18da1db20aec15d11f508163a7877b094a18e431e869f158e16aa0dec05501e2350c0a281978382025a0aeccb304b633ec2578d1b115a252c48e880712e6279c49983eb0a8a057408684ab0ea21d3c4da899b0ec61ef459188e302a2213c69d897b0cce294c3648ab518fa31bc21584f7070e06f20a8c3eb0a8a12ac4da87bd02a105764ad854519f625cc4f3893307d6202448e894b196612bc0ae897b0cce241c427816f0f861eec3e0871f13361cec52986c909561504252842b0c82064447183810bc1064607a8d43147a28fc1ce809682df03d42a28b23156a3514471415d92b633ec4b989e712660fac403891d129632cc2578339024e057469e807d009e238a03ec1b90a8a0fac338838116460c1c4f187c30f821efc28384f90e4a1c7c39d876b0e5e0ea41b984ab094a349c0a980b70c7a0642027c1b90a8a0fac403894b0672049c18e816f0f861f043df87250e221cc439d876b0e5e12ac2a084a51a4e156c21186410c7a11ec279804f07520e1c60a404f87d6201c48e894b04b60ce4093819100fa2fa4311804e8323046c36a86d90dc20dec31182b10b5d05be18e89770a8a0fac403891d1296096c19c812702a205bc1bf8387070a0d3411e81970db20dec69387630ef606420cbc3eb023611ec25287550e5e064658185c712d905be0dc854507d624744a583390d3e29343508c7f0c6e19b433786250eb21d543a787250e221bbc39787630752349c2ad842309e6013e20486a70e0e1be435f82dd0b56013c12380cb040a0caa027c3390b5608f41238353000219240278a8282a306e42a283eb09561d643a7876312fe349c2ad842302a20e1c0c841518e221c9434f8a4d0d420ea433686250812276439b8707032e054416e816f0656081410986aa83230e144ec8bf70c462cfa0aec545095e0ce4093816d13a2238c338838116460c1c3e187c10e3e1cec1b984ab0a8202dc0c8815d0dba046a0dec62313b206f46474d4586fe28fe6a18a3f18451a961e286a49a8701640e581449a3732cc51d8d1a98472d0c611834c9a6b14140dc89e30c72339a687c8df0ec201543388381028a06b44f14cb399f612bc659885b11e623dc47d84d7099e23ac478854511f211cc1f584a5178a) (q (ReplayFast.packedGroup 6 0x2c3a458c35f116126de0798146916300c445f88390a8a00c459389171196140c258866718ce22c248bc0f30662194466788c691632ad464e87ba8df3151437c46a1842226da329c22304661d82302c51918a113d61218c8a856722c401882b30c090fd61af88c0856713d425780310ca622cc42d88f1107a23ec26b88eb16f2225c0c5cbc70a8a14143ef88e711da30644fb891713761a843a1874d0e8e23343a786ff0ece0c5c68e8a510aae349c197818b08aa0fd40ff82b317ed2f1e1bf8389119a341418b867906620cbc1bb80e701ee07c43c34b799862216a4fbc4730a8a141460c8917119a267c24489f7112d194e27a84af0062194c42b886710660e0c28281b910e2342442a854511a311cc4f1867111a204544fbc0cb07f9194e27a803113ee135c257835f164e22fc41c88b90a8a1be43b187650e9e27144c58d1d16460fac08a88c5062e16d41988653118527de0188ad0939b00c446444f589ea22c62678b4e90cb088c458402980520f9a27ac03109ea1812280cd0712c113d60b684af0062049c5a784d7186a13d447687df116623c447588970a8a03cc28088fd0cce140c6268c190ec634da280c8eb10ca23c227ac031169e135c25789cd164e0d7c07988bf178e151445c88bf117622d40b683310606194418b8b79022a1b2c46186711646345c1e787c30f7a306438f8b870a0213d42f049cd90ae219c1c18cff10c227344fb887290cb265419883370ca20c5c18c88cd0f0e0e24119886511e92f1e0c988ca96f3231c5b3c60b0d212d3e0188b3f90e22b4647d8ac786be2322560c22f0ead2a0e34886930be613cc5ed8bd4948b07fc2cb4a3d8b3e1a424fbc86110de21b41f58d1d136a1ef44dd866513af1a4c28d86910a3a180c5a349cd8a8a140c60c86f090cb0f3c23985450d261a4427985f31832121c4dd87490c6e21924e3cc2112ed26de1ec8596920f22241e78880916308cc3c446cb87060e04458462f8466088c3c941eb821a2d9a0e5cc75005e126a027c55507ed00c601889e5009d054618a841502a20f8a027c8fb009e0c54317803103d6072c20ac05d00aa00f407d8333043a08ac20a8c74839718bc027831513ee072c4b241eb809e0c54317803102a20f8c0f54653819629ba1f1c0fb02920ccc65a803f043a31dc1e0849a83d700c4317804f12ca05440e5c1cb0a8a0c545b9895b0882213c19984731a81072e258895a82a3039c08f8148809f18bc0278151032d05be1f5812708e612cc1e78cb907f2082410b87290e561d3c4c58abd094a122c0ca80b513ad0546317804f0b7e12040a8862f009e05762e888aa82a318bc027865d0e7e00c42e5815100aa016402e815d0ba209b4138816f023e048409b809718ea32943298657190a0f120b7ca1b06a60c8400b415d809e18bc0a8805d02ba330c0f541518c5e013c0a885d50ba212dc498415182ba18bc027865d006205bc2ea85d103960434309825b109a24c44018919128e05420e5c149143603a40e0c0f9002d05be317804f03d60576027862f0062057402a805900ba0704661816e8383017402c80550cba1cfc2e580f50bce31d41368271023e194c32b83c5146232120b7c0310c5e013c32e873f02de04340908907012d05be32e8a1b07c6051c49e832106890576317804f02ba233c2ea8cc282bb013c467862f009e1754018862f009e197439f816f024204342e589b7012e072c0a684510a8a032c32e83e30d96092c39c815d0eb226d42e8837f111a1c443de896b042a07024dbc65d120f329408a83810a8a2c8c68b87c112ae1cec365ca51150505be32e814914360f8a027c96511f6013c3178031117a25ec4b9854502de213c365890682df05bc365c4b700f905be4bd816f021a064c4ad80f50a8a199c365864919561b244e687a9035a1d3c0a684ab00ba0fac49946cb92f605bc086819312b603d42a288090d96053402a805900ba2d7c499894107d60dfc25589b70de11b2e4bd816f024204342a288090396025c65288e316461f0439d84ab12ee0fac0c8c5d3126505be0c9895b1012179c0b781910c921eec4718cab1336288a2f3c0f50292051c6a18055127a195c568849a809f23ec31788bd009d0706526832a809f18bc0e088ad12e6213c2a285e7009e01f651d8932809f201c48e894b04b60ce409384b700fa054402788e283831b2c324862f00622a940e089c7115a25cc4ad857908e628f4404805d0c8a192c52283490f1b1a4c348878d1911271e66189731266256c2a283eb079e11cc04a8743090e13cc69945cd807a05220e0c62f0b9a00c43658649154a330c4b9896d138e0702552c0f515492a0e25583eb12512916322864b148a052c6988cc6947f03e43c945e792b612c42f346cb8c5e28ec3654a3d91c619c41838b4f16451b2e3178339024e22b43658a83147d1b2e3178a3d00621cfc36580310db91b2e4568cc312e624cc4ad81c119720c74652867912ee07fc10a8a4505ca223c04b86110d952a0e541894b123a201c4b9893311c6213c25b807c9507096c4a5891d100e25cc499884f096e0544027c10d009d28fe6618d108b9b17344b6473f807e0104046808f16861cfc1cf4a3d947a25b20e0c93312b607044714a3d8c5e27462e38976938f19e434986910a3a2d5a4d9c00b07c91d1618a865d137e0d3c086823d0de5) (ReplayFast.packedGroup 6 0x5d43c4806b00da019c0f18b350d5611dc0ab80b913b226bc2bd857f137a331264ecae307ea0e9c6788b1114860dfc1c08667196a27e40798c9d19ce28144194cf396e621c265accb5022933c61bf89f9062a199c1d2838111c62c440ff8cb50c5e25b451385fb0f6a1ebc3828773053619bc13a89730cbe0d442208a6099cf20cc114875c8e2f252c38b4b218af22c82663cb43128201640eb814c8e2f2d0c403887106da250438b809906f53276333850d0d0e1ed435d894b100e247418a8387070a0dfc0658d1f02ea05cc0f18c0100d601b40338973166a1acc355847702ae02e439e857f135d30be6538cb294fb197c53e4ae389060e0440b8383102a0dfc4f7882f062e19744df8a43069e02f40158c9d020d0fd66598ae3185e0e0c365887713de0ff4515822f07e930be6538cc695c70e0c40a8811185e2edc571880e998f331c5884ccf999e089410e82290e4d333e429822f04421d5a663c88f0442347c5214cb593f20c5c19880f3065e00ac065865d137e0d3c53081ef04d60b0c3ae8cc1197e16f42784c5f81b2317a659c08b196626dc4344cb381160e8c0cb836b104d323e2e188aa91d323a445645998b322142571c36b105d23a6647881282632b8c427408b8746120c0458131032e23a4418836b195721cc5f7c5d112f104c61d184830262022c0cb8bee993b290c58881ef0c2d323e1b58c6691d3022c68c459981fa1e6225fc3cf0b321a0a045c8e9011612fc1b58c7f890221a2628c115062a19e462d8c7f06ed2f4629a82c795ca10f456f82c7133923462e78962897f022c4b2440b8452087400b408b91d212fc5e8819708160d841b58c8714862c44015808b02da041c05e89bf06fe2342045c36106d6321c5218b110056314441989d710de03ac33b86750eae022c618cc310029321e649885698ff290c05f8c7e98a328142e88c51002d275e43789d7106531fe32e8b110e7e00ac0f883c698fb03ac07e801698ef03f43ab4c6d9066214c43789ff0c221a5c33b86750a622d1a628c0eb109931365028337066208a4112831b0e4d102e47484bf189a102c4274c4d97a223a46268361132a232418a8ce0989b31444384bd197a231446268c6782ba2152628c36b11d1102e06c840a989b2f444564c1597b6203a474c19717a2204c413882d182a30bc052880d11d22342052c0a5122631262988c318c1e1a5a617c37f0706205432e8315137e0d3c198832f017a07bc0158796984719e400686910d26146c14f86090f46004a60ac197105d2f460cb8bd110320c9c61c8c4b17ef174447d4bef832620c25e8c36717a2065c5efcc3917b7174441640a5814a1a4c348851d0c0633325e8c19706ce20ba5e0c0f3066d2eae1198336936f12044b24197832e031c24089b697030fac2bc86e518f61df46434b79940a07744e6c9f90f3507862bc81e0882b33244b14197882a031c0cb89cc88fb11f45f749cd882a23ea4bec64b0c9217545bc45a184562f021acc8ad06b2232220ac5a1018e27344be84cf0ba2175445583e30c9626621f1c0fb082a0f8c23f8b79866608ac6784b4f86b2231a2ccc7af0ee61d1c2cc84869583032c19b4a63915a089419b80f3109d278648b88ac8b43031c4db81850b42031c0cb89b68b4312c42d08383136e031c4f08a0513f2077453188d10eb9298e4fc8a05172e0d124f0c0c7136e174445589cd86b216824dbc8fb12fb031c48b897d0b41245e5028d1f066e0cc418d8b7281a7034c5c048d18a8a23423dfc5c3118d168601880c7139a149e2e888c682932f7c092814887eb039c3c442b3843a08a43c440c7818e23cc434803107e90abe3e087bf03171cec39786dc818f062c15780c70566149c5bc889701f6126c2d088f90cc6192c2e7886583960cca2d0c7e10b422f0236ec4b707d62eaa293c649055e0acc33142af91f6031e0c580c7006230d442a80fb10ae0abc5a782b310e60e0c37887bb1336199c34384f30932192433142d98f521a1a063c2af03160acc018835f164e232c07d80c710720b6459383fd0d950b66284866714c6149a063c0311196199c07d82910d96149c3e187bb0e4a266c0638877066e2fd4117828e818f0a44365866701f61f6416a8a270752230c0d68bc1136e21940638c1109310abe5a7818b056600c448b8857070630d442a80fb17a204542a2867116460c343e187c10e4a1c7c3b586dd106606e41d4837106e6054c157885314560cdc4e48ac0855f0abc0dc87cb10ba218c13e82d910de1ad425b85cf10c1245e5a7818b056600c41af8b2717a204543658917164620e43e181b90e4a0ea416a8877118e27844ff4bd181f60ff20b4c37702d20df25e3c4370c3926f62da88c486470c8c4de4ac7958e21c237cc5cf11d5062e5a786f910b600c44598bc716f2225c47888f90b9e23ac661818a978f2d3c37c82b3107a2de45e388968df32d3c01886f910ae2f4461a88550a8a219c1c18c2f11a314140dc88d097a32d3c37c883305662de442a8bc781e60cc4325866296f300c461a46f986be1be2458c99b18151be64588b4f00621be445f4169834605a237cc031056630d437c88928e0f19e418b833106ee0cbc07380f703e21e2237cc6f9118a16dc46346f98a0a231c331864b0b86173c46188b90e0e1be25a6c0f716991216242892e961f196c33149f7897a))) (q (q (ReplayFast.packedGroup 6 0x1a74637854b0a9a046c31186d50db21b5c370837b035e01a422b83cb0096026c396809e84c7182c2c2831501ee039c09c81410c5e27bc2d18b6507ca2abc22f8a6706a2304c2b84261862a03c4447887112da15e41e7820d0b2e1dbc3bb877b0e6232e425783eb04c2322a078ca2b1a5102e60f480b900fa02e40f489d10172096c33381e9064e014c19c805112da0db438c80f11356289c531888e81e3252c48e86670f521ebc4e28773156a1a744f686230bf2152c20440b980a2014c0f480f1017207de4bb85c5126502e602981e90cce02e44d581f68173014402981e90cce1ea43da87af138a1c943a38ab50d3a31bc311891d100e21c40fb850d036a02e2078c96d0cce32cc13380f11356289c499888f109e134c13140f18cce32cc3d487b50f5e27143928773156a1a74637862310e219bc499888f09a603c44278263839e03cc5e08147045e088435340f1900e247407881b50bf22b620dac1b5052503c6403891d0af2164c2ca83d504c603c41d4426792da199c65983f104ce26ac5138c11109e223c0e780f3178208bc1108ab30f26018c56642678f521ebc3bd877310e225b42bc83cf0b2e097464541f78882213a0f4cc2f00a505861118233002d04de23984b306f103c60da8ad880a7014c41740c983fe2b02029c3a300a62f7c409405397b6287c659865d0cc6134440f880f062a169441680530b86043441489bf06a60b2411e825910b207bc60f40b988e62b64259844a80a7173c33185c3103e12bc41483eb178a2af2028c3a3070602e40298051070202e4471837f063a0584617866d01920d3c1a686450cbe0434078897b12e604dc03e4163869a047c33688e30506058c1138792826f11cc25983eb157a1d444c589770f1a213c070848914de13cc5b0896c81e330bc45640c986fe0e044718c2f0cda2d0c659823d0496093c12683ef01e225cc4998137049e25cc1f584b31686093449c824b047a03243c98055028a043455e87550e5e2c0c095413781962164095c9d112d903c649c866d09a601745f0814d0296025c05e84670fda1e4a028c0b907060e8c0288053912630d429388c880a30e0405c88e306fe07a418e80510cda03c40ff8053069e0d3432f811f02561e4c141821f015104ae0ff866d044e08b4054c973111e25b451385fb0eea2cba029c0f1017207a4028838111c60dfc336831d16860e9c65981ef049a09a4133893901520514064834b0f262504013805308d225da078c0b903d201441c088e306fe19b42398643063a2d0c33383a7070e0e141c18cb301e205e4125824f049a24e40648793003201540a2814d021a0d2c25784d3128204dc04c891d100e252c4b98933166a0fac3e48abd18f61d442bf899b14a61a1c215812a82f319b4471831d16860d3c1a68647023e04840bc805500b21e4c144809682f319b413982e512ed058e1a68121023e19b447182830fce33a43c9413786fe1c5a064c31d1686047c1a881450c9201640648163012d03c633688e3063a2d0c1d180a9069e0d3432287ad024204e409a813706ee297c13982bb0fce0b9418080af0ae902a6065866d04962bb45a1866d049a24e4239831d0cce213c2868d0d0d0e2a3449987b5095e017435d814b17c205d408f8a61012e1b2c03282f905d6119c55f40518702238c18e837f168632cc32e84d500a20d441a7811f03de02a4015802102f20532054c419081a105c1a28bbc80a30dfc5a18383070232cc1d181150cba135418e8351069e043408f812101e2331c0bc814d07ea21540fb816d00a21d5c12982511a72025c33d867d015226c42a8862a80a30c7432e835109aa331c5a1834f023e05e40a6812100a107de1bf83a314c220cc16180e11a1a32bc61641799272073c1618a6081e30e0408a831d06fe19741a88121023e0d3c26a8b4309060acc078810b074a0c741a881350242047c1a78b430eae30040fb82511a720dd404b867b0cfa05e413d40f1826a032c34080f1004a298416180970ada17442e586cb05f20bac1558abf08c2186a2b6c2c3106632fc686882285670c7432e8351026a048408f834f09aa2d0c241825b06ca15b43c0810b180207dc1288d3906ea025c33d867d02f20aca2b6c0cb01e215b2365c41b0cf62b6a2b6c66706ca20dc660816f913a173c455405190ba1f2c02284d500ae0144616809704aa21b40b7886b0b8621ba1fac48306ca15b43c0825304a222a4657889d09660fd22b6c48300ae014444e80970966095445483f587d62af46478d3e874b174439c801684f709ec5de42b395ea09ee2a884610ad907a605c81618746204c61c815797b620ba05cc38306fe02e40ab86cb102a1c1c465415781720e041bf8cb3062a2c440ab8ca711c60c54198897b1a3e19e40f8837682af205c41883fd0cf2316c0158377017e07c43cb40b987ea0e941c18cb30cce2b8c64e86cb0fae22ec45a815710ae02e40ff822b0566230c05980e7144e17ec3da87030e0a019414d81e91072073c0b041e98cce0e1c1c2850d00d601b40338b350d5615f413d81e913b211d44d740b987060e9c46486cb062e02e419941578d96199c1c18cb307462b4414888390a1a1a1c3d7877302ae196c462866f0f7e33120abc3a314d62b4205cc66707061b2c14888390a1a1a1c3da86bb116a22ec3eb8387070a032c07b80e702e6) (ReplayFast.packedGroup 6 0x6be096809508c20d7c45f4151835e025609683a3012a07e423e895b10e20544264803088fb04b40fc80950746118426781510c1911860c2886683f3025460a882e812b04b42da809503f2256c4bd80fb0746065c264839f8a4211f43fa89770647308434741f9812a096c1d1860c812b04b42da8825105e20c404a8a1e8373040c0778796812b3024413865d10361f1418a83a3105a173c052881f0b86198c4068829095e06e42a283eb17d21d1404a86230c4a1ca43b1851708c206241988315020603bc2488b1f0f2e07e41648323073d16d612d812d074616d46a4860d994e031a1b6c65d06d916d62da8a1f105d16d609683a30b6a065c6538d488c0b15e42cb87750d0d16d609688250b6a20ba2f8c5c3105116d64168a430cce040c07787970b8620a46038c331021027e114809e8b3300ec01c85aa8b1711cc2c545858bf2164a2c1c36b06ce21522b6ccf3066d13f61d1837f0702314227bc87113c220ba271c4bd0dd10f2e18e83ca89a712c44cf448b896234721d3c65f074d118627186b488af12dc60c444b863e3212204c4f70cd10476006811c87eb0efc5bb4037896200da1f2c1a71a450f2e6398a30837b00140de43a7863e2ed21d2cb8f190d0e1e0ea8bb0870b1484302437b8b1a1832014c43900510a3e18a828e86db197c4b9434b8c22295a1a2c983118d0cee23983cf0cba15e4194817101961dbc5228b92865311cc537874302e30fac3a78ab102e10c2650889ec860312cc53742f9909a281463e8c4c85d708f442c42e588e6269a15ac6970cea0ad216ac61512350b0e33b8b568577004c0058b90856b19dc57d42b388e61114224844716190a4e1b1889285130d8c461427b90a203ac2cc4267932a333c1978337063231da0f5c3170f1504b609681eb1966098e028897683d70114096836b10e225dc2e3812d008a25dc1b588710b7607ac096804512ee24cc1b582478ba621c20f5c12d12e625ec022812d06c223241b388ad062a25b41b58871048e300c447412d808a0dac1b383a3025a21542e88c4a825b0e8c022836b06c2321c32e8cb30cc612bc26881eb0ba216fc2e583150cba049c4b8893112d60fac1e78579025a08f41a98b1f021a2e4c55e81ff190107ae65983a3008a0dac1b08c870cba198c26884af062a2d24430886f08e619742db85c310da21ac1f5812d14de08f43a181eb06a5094e1158b1083ef26544ea40519602149428a890518422f8a022c04500a207dc129411d927205340a38059023a025a129c8bd158d07de02885bf00a201142db81b4835f055c0d74051808a01440fb8253122e0d62129c1f700a201142e8825304c32d3c45542538ba201a42e889710b96174446384b31966174426a896b079e32e40ff866313de274c47180cb0ce20c343ca4247944e17ec3d7877313d907de0ab8051808a0e8c0d781e900a22cfa0f4cc35164e2152028c05103d2173c0da41e991720d7c430405183ee11cc25980510c8a094c333867103d204544f78cbb0d22167c123425380a2192c2598cb309aa06d42e18247079e32e40ff8333019621643ca825d0676215a123c8c306be21aa0fbc8c506be21b20f4c87306be232a0dac8c706be21ba0d7c8b71029014e02c814c808b014c680804481a301543c9404580a6011403e85d100d31754498404580a601140f488ad12e612cc1f580690966011445680530256014c12d80d10e861dbc0d740d18af20fac23983390ef627144d380d1160631bc18486d90dee091a034c1b50c6e1dec0348094836b1d0c3b7812b035f15e41e7832914dd05c63bd857916062a444d340d188e60ce43a78095134e2af42a68d1480a701140298c2f0cd901465358cb2808b0144029804501a232cc0b8865f14d624cc2dc897682e3329c4b9411b845e08843c940d181a20e8c18a80f112e6197c1278353023e2dcc52189ef19de347a078c5bf0c2503461f8831519660e8c0688ca712e6197c07883fd066618bc08f8a6702e20d42078c5830cbe0c540738d1f0c5e094c4f78c8481a332cc653897310e225b418a80f1111e083416a8441109e0f3c4a58807123a0fc41f684730966046c2cb8b7f0b3615dc31f86370bfa06bc1fe88e301a21d0c3a6871b138a1c94527869d0d3e06d415a8ad881a30f3c2cb8a71090e037c06884fd16ed06be259865f0196347c53782530e862b242d841719a4609541cf411b8ef21ddc392874b0752122c0b8848681731afc4b9404b8b8616d44b8404580a6014465981e90172012c02240b3940a13c204fc21d0f3101164bd807d126607dc18a80f1111e21c416a84d30b4a25b42bc820d12ee119404f80b307de0112059c66516021a4428a8c20813f20242b585730a4a145449c8905184218a433a8635057a0afc15d834f0c8e17c2022c46509a614fc34f87c30f761c9437f8771075206b451b85970a2a0f242a88401024206ac022834d047a0992034c6990b4d012e02581e9122e014a025c0b903d2014c028897b04c232cc4bb860b0b0a0fc424183a3009603dc07382630c5e168c5b283e5081e117c2b58575038e1542025c441109e0c54078888f10e20b544a58807123a0fc41fe833311c607fc31782330166047c0348671009501a61d186fb0e460ea40d68145008a018c1328089010e08f41cf834c80970fac259847306721d3c4e280950952)) (q (ReplayFast.packedGroup 6 0x1f0427987250e761dac577855f0846214c22c83a905a616dc43683eb17d215042558623167501460288c09068d0f0e1b18838874b19d433b86970c1e1e7a128c58304a219e409383a3062e0d1c32e8b1114861cfc58f81ef19d90946128812d06ce228a128c1270746094418b86790cba2c44521873f163e00ac0f783c7184608e21cec05d073a00a20bfc4c702fd0e7e434886f098e14844c288830c1e180c52e439d824e0d9c1a384fd11d10dbe08180ef0f25017602e802906de04b44ad836111920d9c456839b862a0e4e4e48ce087070d9c4564381842a02a21b7c05d035f06bc438408381061d0422e435f820603bc3cd4359897612e449542f986c6230202ec05d0b960be21a3c3a306c20e9217cc05d00520bb62e1828386d621ba128c251025a219a128c12d01290176014836700b9091e5b1889080bb01740d78caa80bb01740d7886b0ba225aa102c02d18b1073e2af876907f5017602e81af00520e8c649836110ad01760d7805d10c205462e8893080bb06bc02e802902a2302425d81cf040a319c18a85bf150a20ca102c8a903f6212a0e7c1cf0b7e309c43441cf984e25820a8c029024e30240e788e90976091c0a885d110660fac2a2820504cd091e437896305f20fac2a28205840a289a0e7c0290976073c61381e78ba221a20e7cc2712c5070608180ef002d06be1b5802882a322940fd884681a30cdc197831916b9017602e80458ba20112054c5fb153102561b188be80bb00a4028c12d06d6219a022c12d12b100a61d18151105e065c4bb805102a225dc01485c50052054404a89770152292c123402982a225dc0e085c702a202541ac805d11c60e040a8896d0382096c499897b12ee20bc04a88ad0746065c02284c91296201c48e8339005206bc2a6884e80bb054404a882f115a0e8c0cb8045015207fc0e0896d042a223c4bb82ed06b21324141817901a2093465282730c920172068c80901a105e60748a3e815302a40a8882f074625dc028819682c709441a6411d81f22ea2054c0a90382174c0a88976815302540a88045074620bc0e080a9109e0d64014c1970a46132407a849f14722ebc0e783931012179c663814d023e0d1c02a80590f260f2c225821f0052061a054c0a9038205444e840d192720474068814c8153054404a835902a220bc0228095115a0e8c0cb84c903820ce44b6817904b624cc4bd88091296201c48e81630152289c4bb888f035e0bb42a688e3073a0e6c1418939012e116c02c8469157e1e4c012814c8153054404a88ad03820ce44b6817904b624cc4bd8667100e24743d489c50d3a188405488e303ce09860d789768153054441780450746065c26481c112f620241ce839b1272025c22d8059029605341a4834701f229043c980a90b120f0a0b1c33902a225b40bc81c104b624cc4bd8667012a22b441783a3032e011426488091296201c48e835f144e1a1c4bb888f09e606bc2bc854d11c6058c1308283049a1dbc49c859708b60f243c980f9093d0d7e0a881c1067225b40bc825b126625ec3338095115a201c48e87a9138a1a74310826111c6079c4b9836d049e34aa130c09502a220bc4bd877b038225b4499836f063a29f44b980a9191608f40b1417983820d7c0a8882f070623241c088e306fe02541d18197008a1324404839f04c20e7c0bc834d045a1a9a1cfc24b043e05e21afc37f03820e0447181510706232418e882f14fa02544bd83a3032e0114264880901520a0c0b18261849a24e422d84910f2507060a880950cd900be01783c0808b0544022895a836b0c1c47141af8b7625ca0a8c1510b960d7a0aec3df092d05460ae8151036a0e8c0cb81af06be2fbc0bfc5210baa0e7c331415d86be17444b5809502a206d40ae835f0ba216fc4b883a30ba206bc13083a3032e174412d88031232251c333855309060ce432e85d50e7e24c40e0847d11c6079c52986c9183a17e4279854d109a14440e780f50bce137c24f8989005205fa2a6c66703ce1b242798a530bf2307451383070af220ec39b86f50a9a1dbc3d085a1041208645d2815515ce1baa2d0c76f0e122ae42cb80cb11ad153638d877b138a0dc46458c6f18e1079e18385790f521ebc38d877b138a269c3b98371191631bc23d87a103ce16ba23ec3a3032e070439f8ca51272116c23e8a27111a0a0c00b849180aa03e40a6447d87d615e433387a90f5e1dec4e287731916169c6378ab5047a188c2a6854b0796026435783cd0b0907061bf83810e72238418e8351198e047c0e0435f812a05441af81b488c32794463415d874605740cb439f8c921914441435f8746233c0f4415d82ba0e8c65381e8836b05440da812d06be22fc1ad846086bf0e8c6538196836b025409688a2835f13540cb4151812a30541b28812818f183c4894095825a0e8c0a880c712b603ec0cb84c9012a0e7c4bd409582a204b4063895b07460254464819709920e0c07d8809035e21c42d083a3032e132407d880910e20cd424c84f30cce25b402e814d0d0e06b42b387a90f6a2714392869d0752188416789770c6a16ec30985f30af2303a0d7c0c70746025456840c782a206bc06383a3032e0d7c4378999099e03ec4be405d80ba015463a40c784b605441d180c702a206bc0da835f899e03ec0fcc5c3141a173c325864910c906d612d80950369) (ReplayFast.packedGroup 6 0x218c42e8b470eae21842ee81e304da08f4142866d079a0f4c5d28494850b07fc1428a5a892b199c4d7442f81f20f9c24a8a29085e296425685a112de2124230895e8b432c542df85a106b620ca2dfc8a5113a215427a89c10de116861ad846110d112b64b0897508c2212a011cc750936001c011441d883a2562251c66f094317ec50e44618de222c43dd441d867e22ac43784cf07c70d6c23043438b9225aa19fc0fb13b626620c5c5450e26062c38a424981ea073466e421981f6051a0c2c41d030a133c2df825b0baa266446786470c9619245f885d10b96184c1f18c75100a231c4bc89311232251c401896b07d615e445580cb01ea03a43338305109a005c0f1824904da0cfc10c87850efa1c443b886e506561e840ff834303fa188c2fa82750da5086618286670af20fac12d85a70c46128423d8479077219b410a821704320d0c5d287730a1e2ada250c57907d6199c5c086e5096e1d4424084ad03b214fc2b784f3135d0d0e23d8479174a0ee42c2426d860a15e41f58c8b06861df43c1877f022e1dc437287310f7a1e84250847909461aa435186c10c460ee46754249847a0924136834319be2fe22c1cc8b132e2cba20ec41d030910a65a886a2883b16fc2ea84cf1332233c2e8864b0c9219145f885cb0c26231c498894710060f8c5438c7512d6220c2bc83eb1156258c06580e90a56146418284b70a8a005c5ac81e30bba0f04211869087830854336832b079a0f4c3848ba519210a7620e80150016004c1e083c5092d07a62fe829d0852166a0b4c64f0cee19d424e87b900160f9a027c8f90ba2183442d804f02d227940f4416983f227942d0404f91d6013c42d81f910320d8c45981691485151e2a38153095626d4363404f91f2170c47a8d0311ee216c44b858307d6083c25787df11da239c26784d511e223cc23983cf178a27dc6a384a50e56013a175c5790d9a2fb20b4c8f902d21be20cbc767008905a606588f907e20bac2e188f5032e05a447885d10b6e216c47b857909b60f3c0fc8897041e16d65948300832f0bac331865d032e197a0b4c8f902d2133c40c85830c362c4444b42eb91f218a447a82eb03f2174444b8c3503f2225c26a88cf0d3223c2175c62911ea032c47c88190b6a23c42c1861b112e19742db8315163e0bac47b45b58b6a23e22d0c5a110311a6647c85d110b6083c1b488190b6e32e447b467b879e19b64c7832a8cd307e432fc61b1031190e18c8a2c8c6f0674477462b86fe057a0ddc1ef0375186e45983631926216a2dac5d10b6907e630d88f101f6133c0cb81f911f1008e01181488c3718a40cb84d50c36198a314c5c311f1186e32588f50c3607fc19980cb11f21974459865b11ee17442e7885b11d6187e12188588c37196c47b84d5197223ac306c5cf11f118062a284aa8bd7146467244bf8bf612fa2e6c2c904e5160e5fb8c38835f0c5432e81af163d05a647c81690b062fdc42d4583912e2c9c61b88cf11f50a1e34b86930cee1802060c0bf01820a1a16ec40f08361872168c6790d2505a60ff82dd005603bc3c3822304420cb40f8816910f50ae60d982d082d323d4077878703c6216c080883d01f6206406587df11da239c2e688f303660ae40b488cd0b0623f4168c50905a105a640c88f302d2160c47e4169907a06cc28481690cfa0df40a781730d6e1ecc6054169907a14242fd81b302d2199434487b30ed6011215cc78703c6216c06587e109e6124c15c88cd0f4605a4332867911fa17ec34487af0ee62c8447b8b0f11f50ae62798819107a23cc0d9885b0fbe23b447382b905a21b9c47e42d18bf619ac34487b50d761c1416b8991053709dc168829a857323e415c85e78c062f8a2e6c8fb0b6b216c40c8a0d0cba16861b188b28b13103c20d861e8b071a5c349867716a50b7607782dc82d719e433b816a8abf00fc2e6454d83de07cc1a7452383ae337c0cb45118a322d1a27ec7590f0a2fca276ccb10e5112466648bcc88fb17ec22ec215165d116e10b8bd6889703f45cc442396b62bec301888c884327942e784da879713b42a843c781b230aa1d4c36910d10e765ab8af90c0625aa0d7c1af04b10e4e667832e84170854105895f0b9621a21c1c51b19961a42100c201047e1b3a1acc44706b10d9e180883f026d0d861a6831f04b10d662228bfe86230c4444d43478cee004a128c67b04a10bb617683f50b2e2b4c2c942878cf60a1a19ac013020d0bb627d8b74818f031c34b42d3801a00143cb426383de2c7a022c4b9137100a60bf802906d621c451d804483ef12d42398c4e8377197418a81f6835f197418a8b1f01220b2458e89be82ff01142ea804500520dac2e7886e81171754437405d8ce2054c2a48a4d06e501464e88870808b0114014838300ba011402889650116256c014836107260c54464405d808a06ba028c05d04c601160228029024e0d9c474404580a2172c02885d100520174028804502fe0d641ce8127074625ac4b1854503760a0c47186711646278c1a387bb09e61974210873f0ee2070419a8b93093a07fc1e485bf12e215e42cb4283940a07041fe417f8b9605fa022c04500a109462f5837c80a300a4176805082bb193c33a867702b901461ce805d00520944471805106d62182028c67100a20d64141836b10c61f2c42e88690376151459189e30f86))))) (q (q (q (ReplayFast.packedGroup 6 0x4244f48c090f3626ec31487c30f760b4c388871f13362ae41b8868506d207fc14c87cd13ea09ca084c0cb007a001401f800d09062a840848a170ff118a60078005001a064c2308cfd0eb9184e63987d88a5b1f64002828f18e50d5e3ec808f011a0214020800f000a00fc0068abb063a14b41ab83910b7f00a43c3452d8fb2114632e8808852b005414a41f1924e25441da4143828622a44b9845103e2258465388c50c260d6c43642f5855a0ebc17a890289df0b3431644519056050c454836912e6114443644a18a06288a242ccdf027a1b8a1cac45b0e6d0bbe1da83af05de240a0f8c971072a237c0a188a903e2212c18384a10c2621b4107835b06d213bc462882b12e624bc32e899912ae094607089ad14e907c64b9848512ea31240f882510d2512162968957072a237c335861310da12844a189150ffe13bc242452d8c2621b40a188a906b60da429688c486ef0bec0e88a0912060dda17dc3af076a0bec481452d86da14b2277c5cf12e50e562df8143115200a447b88010e660e54173861310da0ebc509819b144213ba2dfc1431152184c436802911ee3154277c35b11890946348851d04a112864b485c312e51256297860b0d2d050e0a18494864b022404881de828713bc462814312e20d8c43685d112e509463018c0c84530dfc13641f18cee19d460641e9862e0ff44f7839514be09441924143828625c20eec66309ae17620a1c80109de07c441589f9094207744b985bf12c208a4445886d041a0dfc12485cf030a24bc25e814312920734156884b11be141433884e315ba1d443b2897503d2198c325864506621a44065860d8be62eea0f4c80103e2252415688df0ce213bc462830d13f212840ee89730b7e25840e6884b0a0a06b411483cf097a250c3ff81410662194418c854508e61a4c28d876114a2156424385350032045c22a874309be0fd44d34143845227e40ee89730b9e24bc40084ef03e212842df8961111621b4106837f118a24541da82cf0e660bec1ca81a711be0c34338801f0a8a11cc0a18145019603cc180884b0e861d343a4818f0e3627144d38705131a0dc40f486a30af609dc39a414380c6050c55545bf83b213541da82bf0b42025c17f81ab0c6615ca2d0c087014e2eb20eeca0503ba1d82114c96913f2191a0f8c1f112ae0ebc40085a1045220ac1d68a25141607242df884a895b199c55042298b420ebc4008cdf05c612b4114821d13f21d82256c33701ee039c09f8a190ec112864fc8a2b094212b22d0c86d09de23142d08363105516861d7880119be25c41bbc2e7075907c627788c510022724329886d03e20cdc1988657063200bc24d83631056133c4b941f18ca621b44e483af0c52250c48a88010ffe032c081810101f61d84425882b03c60c646028a2b065e25a444581f106ee237c1d6860d12ea0ae42d089608c1b02ac30686930d22146c0ef85190122303430182fe8ca7272450287610452270a323c653180a12b2314c3af09de23143288331065e191431483ac8b4316844b846298c5209bc436462986c625cc41581410cc5183629086928bdf0ed41d78399144916fe4b08b17036614140cbc747032d16861d683af05ce249a15cc20d057113be4b985a1062a0cbc198802b0cba198c27785bf02da041c05e835304d62c622dfc65d0cc613bc18a8331065e212c5c189950125168618a832f066200ac32e89c901f6024c3b0405d871a0172296c999105513be32e8315065e0cc44fc802b02721d845028b18895b0cdc07b8760894308bc1108760892b00a447b44918ca22fd2217c0f5030d10a63b8899b14d10f6e29683db187d107602788fa834b13bc0d243a5860e2d121b0cb01092219d445042ad876a0eb40ea8902850b10a4351863d1615081e3388373149e054c0aa8900830b061420e8249040e170c4aa42078b9e24a443382ad114616dc4ab8207074a198c53589530a8a0a144ae86f1055e090c1da88bf028204f43d342858b9e24a42db8957075a0ed41b081c503aa050414289e914860cdc16688bf03fe18d412185f30b050e962db89570b9e24a4322865d117e13d43be877f0ee21ef41da81d912a61bc44ae89ff0d2222142f98b20840f0bec17389e9038a062404682f1110a0b3c43385cf125226a41d788bf1206069c46c8207003f007c61d42078ce2090c2bc820d0fe6242449b84af09aa254c0c5854507d613d46208429040e1e143c181170c4a1bfc39882650a2e1ab2156c867055a0e7e1ad88be855b19742db82ac86c30e9434942ad86c20754156436186c20b9c1cb83ac86c327a4090839906c20d42142c43108d909b662186f08493133c4cc88cf0b6e192432285c30b9e092401180f901f609b442b88c51072230c2bc82851196199c23088c103b22e9c1f3849709e60e0c5d08876870712845cf4285910614641c1426d8b6e09b42f7886c84db266432484cf0b6e19142e185cf0492233c011842f092e03a407c80cb0c96191c64b857904da1e0444e885507d613d43be87830ee21cec14285a1115e07645cf8ba110e90a160f1889f0fa614844ff852b0a32229443a8015096e08342ee86010a82045c1dc859684db15e4182826d0b4227fc295851906b61f2c431839f168e1d5c430885307d612dc2a285dd03c60f02136c4f3150e147c2898afd0cce0c142bc835b0f96) (q (ReplayFast.packedGroup 6 0x1a8417641e188e6078427a40c18d0a038a056cc5d005223cc093843d110e28ac22d80ad13de0cbc19b8385004a258c5d082f1064a2f4a056c96305f200a44798501087a221c1178385066228ac3cd80bf08b6049c5d082f1064a0eb40ce8097015a10841d080c108a20bcc31a83e1053e19f41be445b945605b44ca8d2f08b510f663f85010826038a1afc50d15b90be663f812705f2197418a89c906620cbc4ea81ef06bd0e1618c831b0f35038e071802911e5038e4b2850112ca259c07188a5070a13e44af8b7910d215642798699087a198c4cc81dd095e135c4a985a5125611cc443820d1a8d10f61c284f912be15e407188a512ca259c2ac86990c9619144ee83310d22146c4a98c65019612042f98a9714562e2449543858ab21a6407188a512ca259c413838513ca198c3258645065e1a4428d859f05f221a42e88a05180610f4635438592ca23441c284da882b06ac1d743858ab2259c20a83848ab315644b34093865e0cc40158993012608e234cc9670ab2259c298851d07c2105633a84148cc30a1c31cc1c50b0d17865888a43005600f44c9823903ea04d40a145a598ca1844178869114ae19dc5e844f981c622944fc8c050f362eac240c0e3114a03dc4e6443d93921e6c31c89c281c7038c4b243ef8cf231541c8823b075e0b8c2f042078622081a14ac6490cae18b40ea83970b490a1e2df83ad072e18b2096c5b30765038e0718953025a038c4b38953153e23cc240882709f2036c4af88f3079e13041d480f10af20a1c279848f0e9226341f785970be607fc10a8a57110e0ba4556869105560a9c33b8675087a0b1414a428785a2045418386970d2617cc33a89ed050e1de4443871118f1120624085598d2e1a4c33b867507c2183c4b14481890213e6468892a8903257c2798481110e19fc08a830708e60f3c25984870e861d341d287110af203c4434820f150619dc33a83e10a62211c070832a890311cc10a88d1125612cc6a38500850f0a1c49186970d261e6c30c834681c7038c32e88c109020d6c43440e39332209c1b48c7e81a7034c07183f488b70cdc197831916e10cf61f58abd166e27b2142c483021a0cf425784cf0996131c416893112c60444089810f118e19842e580f112d617644268579146623841f58947100624642a2838b050a1d3c3bd854106f216ac2d38641047a188c1a683530b660c5404c88ab0d621abc06b845b079a19b2142c3eb071619c40d989471006246438487290ec6012435884f90c460a141bf8351137e0c0c45580d708b60caa1c5c6710716189414244f989f2156422a86af08f215040ac86d10ea113e627c85070d5d01260248aa2867b198c32e88c702260cf432a412f8e9e1dec097467f85de0ab40e285ba800b23e400289628cbf03dc4fc8016801b1334006465b988e19564bb81851059194e295851916b107c61ae882c800b00140f845ef800a17ba17ac00505e91216002848485df00141774647800a2ce21bbc00506ed0bee00282fa8a470014291402f800a00ba156c0050559081600282048c770014352462d800a337a314c005148d187e0028a248c27001433f45e1800a284a2edc005141517660028a068baf00143ed45c1800a28221abc00506ad16fe00289a88b7b00144d145bb800a254220bc005082d10660028418878b00141e245b9800a1e8a206c005081916de00287d08b6700144a645b1800a25222d2c0051281161e00287328abf00144814097800a025a2a4c8b30a5b01cc41c418d8a9206342ad44ef8a1a0384277832b0e1e1c2c3a587af152513be31d8641151d13861b187968933198c14c827288a3169427741dd8b4a07720d7c5a5035d050e61e81428857161c0a143a7874e050a1f7c5a516550d5e4f8814285a716943ce425584aa050a127c24f02850a662d285d884e7196c0a142598b82050a0a4c5bd028504262dc8142811f169412c408d8b62050a042c5a507dd01062d285d6807f16ec0a1403d8b66050a007c5b7028500362d285da800b201440480410672023c0468085007a003408487cd000a27a400787d506c61f1c26780fb0291003e08487cd06b60102002c809000a16dc40040059012173c3f58005085604243e6861f0081001606581090f9a003c020827300521f8408487cd001a20240078005007a00fc50b855f0f3612bc1f5848b178a10aa139c36305a504262e8880880831f642288040808719144ff40419012010429687d50fb2003c46782d3100a17441b487cc808314b43ea800f00820b4c1b488090f9a174440240418fb200fc020810906ae003c00680050eda0d341bf83530ca219c4021803d1012279450b84d70f361fac2a289bb08ae13cc3494109801e003400285be80870d5c40580290fc214b43ea866b0fb2010c020803d001e001401f800d0c26195432b834d06fe202408482730eda11cc0c987f9142e279416984af09a2036c3f582990d3a18842d8814306522014215c5c30ff90a663dd898b158a0da43fe85cb0f9909ce3ec803f00820d341bf8357060e19ac01e87e50fde003c002800d18121e6c23089bb0a8a1d743e187bb0f8228bc38f899b0e760b4c1b986850d0e12e4270842b0bc213cc255849909961fac1f588010b6e2012084c7e10fb200fc020834d06fe0d5c3ea83070cd6023c0468085007a003c002800d0196) (ReplayFast.packedGroup 6 0x213c1ab81cd191201c2201c0b9115a2e8c02843df9946213a1e5c1ef011d0cee1f5848a85a7117c289423583b616ca05cc15d045618bc43889f9105e02e4109c363119102e652182d30171057633b86750b1a2be4004815d0cee19d432685a30d2e172421a89b282bb1fc43268677184a168c21a8696820b01ec18387110e3e0cac1b983710622084c0ac8155123d0036048885e801319dc33a86510c9a0f7c00481050b4600341978b24820b0414295859f0d2d041633a86770b3e00243228651001a2bd434b88a10662124c33140098cea19dc1ef864f0c9a171c11a85a30c2a1a340098015001612740ae8a79164a04140b68008846b171c2e58675045a087c135822b046a22840ae42358cea228433a867707be193c24e86450ca220bc3c980bd06a6327a0aec6750cee0f7c327849d01d2005a006c3cb046a0572004c6750cee0f7c3278791093a19342c68af90b4600ac00485c7043e21345ac80ed081900261e5800d024e25dc24a8008801b19d433b83df0c9e1e4424e8483001a00f441680f510990576241800d10e219d433b83df0c9e20bc5d188a102ba127409c814302f108d61b48870801319d433b83df0906193c32683270c16168c19d849d15de00ac00482348797120c2e185cb009600341cac36910dd0e164ad85c312b10036322800d0b862664416436591920d6c438400d8cea228433b86750c8a1a5c30a860b0f3e244c0ae899900190d6652182d303e90cee3f8852b12b50bce33085be856703ac07e8287005228ac3c34287805221ea03dc07b129509be0e4809684af119c0ed803080f70bcc4928257126e12cc12b893700f6253c33382b284af252c12b844904de24941438be904e50a1e1ac882104ae09bc49284b712960cec431828707090d664cc894a851b03ec267802303962e4a137c2f31295095e1b2894b08a2251c1ca889f13ca174443185cf04de266407d825684df22ec1b1882084af1924011408188be132428a407f898e1a5a03dc9471296170c4a5807b0aa624fc2bc82570f061cec03f89370b9e17444928863096e0a1c04088cf1041020645d855300f624fc2bc82570f061cec03f893712960d6444f8447088a129425584710226208426780fb0b9e008a03fc447088a12c45ff407b92960f2c01488ed0aa60d6444f807b1042116c4fc81d913ca198c01883b5075e192c32285a1057e18cc1978691087a09bc30482fe80f7154c20384050806020403f807b082a12bc1d48451124a24dc143828d10c6172c5b644158aa60d6444f8447088a198c325864506621a4c06584f3090224dc25a8bce879700a4476819f89a21a4c1e5819f0829134628084d1082a15422a9c385129510f6349851b0a0210f22a3c4810d250f864f581d90a250f061f083c0836306c42a3454f807216ba024c4c3009110be0e6842e830b049c0c24199833a0662291c0890a450476266811c8a73120457944d98aa613620efc55303bd14de2a985388a6b154c29a45338aa614ca26ec55309b911b62a9846c88d7154c23545298aa6153a292c5530a6d00c62b980308a4315c4018451f8ade00c228ac56b0061144e2ba803083af075c01841db83b600c20e3c1c7006107260e480308a03145401844fb8a2600c227cc565006107660ec803089b7159c01844d58ad200c2234c4690061119e233803088cb119401844d18ac600c222fc45f0061132628f8030898f149401844c58a5200c2246c4c900611206290803088b713540184451898e00c20e9c1d30061110e2628030887b0054009800b0e41108617b82ac87c30e544a543a989a200c21cac359070b003c4a3435992960d6445d835b07090d661ca8365127e15e44a5865d04ae1e0c39d8663119e12bc1ac8936872b252c4108369070b0cec431436586ca252a1bec67f11c50d962e18946867717444a342f38b9e251a146c449088a110c2bc83cf17f50a1e2238445088601341fd87290e9e1dec252863d04af111422485a682d700a420e40ad8cba186a055c16b012e02ac0c14011872a17fa004c01100120412018c9b710d2259405688a506b60da41b288c1104e23cc018828712c500c64b289b710d202b4452836511e600c41788962841718b4126875f0dc506660cd81991441053e183866b030e05f4279814f15d2288a018c031114a02b44b241e786da32a2029c1d500a5038e15e825681a707541ab403192ca0bcc0f388c1110e258c10588cf12a6038c2e1895f0bf6173c49584b309de211c23983cf12761fdc333803106ee236c183832501e221a45ea8add0ede1de43bb84fb0a160e94388874b01a60a32192c579196e2cba179c963104e25942e883a883cf258c4b2835b03cd03061e78794815b02b441380c1065e0cdc07b8384818302b4413833f12a62de443489f901c607fc06083850f362fd41988c051456211c065895f110e14342fd82f912560bcc0a442f9879e166c3bb87730e961ebc5ce848c818302b4413833f12a6038c07b8233045e0cc44af88870c960c5c2fd81150cd6198c25784d712560f3c5c387af01810bce056882701c6258c2e7892b05f2254c25982f31182170c4af866706750be618c8009133203ec26786490666088c63a42f392c6173c49580e30fee243449d82f30b86257a179c4b304860fac2bc84f5178a113c42c83cf0efa17e416f898b0ee2))) (q (q (ReplayFast.packedGroup 6 0x42095c12b0439087e0ed83b2843b25ec1b08976825701f4438807b03ae05e409583ad06fe0e4426a888f043e142410e421f91c6288c35e87a8843b191c427421b89723112095c12b115a15e41c0407d90e201f41cd895a80fb21c403d8b1119e6059c41784b500fa19144ca884f148602f405f834d04760dfc47186710aa615140d986da81cb12d4629407d82ce20bc4388b11096a08ac4b681ff02f20c541a9810d01ca01f2099c1b30266302a105c4c106bd075e4388a0300f5072e387870d0e9626345f5417984c221c2001cc8b0f061cec3be87710f0a1c441f58579042a0c1c22e87a1065617f42fb82df0796000c13c81ec82cf21c402c807a82b31854303801282a705640a983de82a311a42894135898e1404009411f879a17f446a40798ce611e463d405980f2175402c815082172ae41d2870880f301f402cc3f1041607fc212833904b60164086811f00f212bc085891d100e33cc1f588ad19aa25b42bc80e512b6123409a879303c6086c44780410a8a180437987510eaa1dc4377872f0b2a1e840eb85a70bee189420385d90842153c69e88e30616033c0aa86b8826b042c1058227111e006403c842503fe016408684af023e33544b680e512b6123412d8cf3115a0fac403891d090a048430f860112ee1d6438f85d908420ecc69e88e306fe16cc1838099040d042e02c811f04161744085822d043e005a085c05900f2174421284cf095e043410581ff12d62564072c3eb157a2cdc584407980b20fc410581ff084a039403c8295026a042c2e585d1039625ac65c89588217039403c8059026a0a540e681d9023e082c212825b19e6213c45683eb07e2151401b895b12ee171c0e540e584e2082a03cc0790b6611fa03cc20b029a00ac02c811f07e210940b3817901ca059c0bc814d0bb20164090861f041600ac08f83f10216089410e840d00f1042e105802b00b2047c467810a80f311ac03c8abe84d3106420b840d0a6e0a720bcc14d0ba21094105802b0196016408f810d03fe0ce412d891d100e12dc679879307d622b40f1821b043e1514300888f12da1d443aa85790de61dc439785950f42169c2ef862507820c2c2a74167829a016423f83490a76082c0158059023e0fc4212866301cb1e4c10f804080b31b8c3168059029603940b3853b12ed059e072820b0dc618b402c814507e21364249817901ea03a44bb821b043e286c507888f12da19141bf8399072209b4294816712f6113419140e5895e016426780e508b50166105826900b216cc1a640e58dc618b40a285d112b2197450d8425041600ac072884d0a0a032c1f58545179d039607280168acb24c44ac885912d5082e2f78563041511fe1d98be10c3d1096078826083af109c21283f6838f075c0e38096878b11fc1e2455b8af225aa29cc44308ca144a253c6790a721a4a0dfc47b022e129a04ec09d037e156a2b1c2e30c5913a61688a5709d20e7204ec09d0ab5144630185108abf180c2f5409f8cce19c441889f910e6027c4f788e4813b02742ab455983b20eca127ca2b049d154e2f784d50392187c1d6453b85ee13541d6452385e22f4c15282c50759093e4e4875d045e270a0f3c24f03cd0dd6316814c850314940e481db0b76157c04b828115ca0dd4275853a832b2b5c0ef4083832a0adc0414095812a2562165c04b148630140d741998b7e31540cc8586812b0b2c193809489ab16cc0ed85ee892b05540ac843488db0eb41d781c90c3d106e30e841b0a690aae15582a70142119e0ce846682bf0e240af4095812a256a1cfc1c903b6025a165c02911e101460288b668337003c04a85d110ce0e7c0cd85d1030a0dfc32e82cb0b0e0b9c0908351069a0c7c04742cb812a066c2e888670b862554107865d0b9e24a40c2837f076606b40ec85230c5a07346618545108a210c4ae89e5027a0d441a68651047a0b2c2c185f30c6a1a3c56f846c8337025424a8824825b11a426a812c812b173c2e8886703360eb41da837f030a209404a84d18b6627945a581da8337174443388a30b0e066c1d785bf06fe134445f419b8b6207140cd8825137e0252268c18506c6209224ac5d106d2219a233c2c5012d118e17783ad03b6157a1f6c3a907d911263c78626888f03ec0e5814d19b62a7221ec1d30b7d0e160aa82c3819a05ca111c4c909f62c6a0aec47309661222004c0510b9605741c28223087a08cc02882c3001219dc33a86450b86198c5ac840d00fe27e45a5438580120e1402885c310de111c33c8051022a170c161869702ba07fc33b867506d2112432284c71226116c3314449889221342988b5888930c1c202c0e10809111e6478050888b170c446417f82fe013a21ec5c900a3014403dc02911f5004603d8010840f01ec10342b980f60ae2176c07b05d910d603d8986810701ec04143f580f60fd20dfc07b037d0ee603d83b8882b01ec583440780f62e92201c07b08c50f7e03d89d8879701ec39e439780f61aca05cc07b0d89014602887f080e328d44ad4051817201445d180b9058601fc038805104b6057400486450ca20e5c086895b08e612c42a284a70ea2262c26983de817302e4456439786a60d441cb83ca80e302e445682c30fe201fc201800902ba07fc33c88e312b60c1c0388ca3109e1016195870f0e96134a038c6750ca2032c06d80e1105e) (ReplayFast.packedGroup 6 0x69416a818102d203d407685d90ba207c446340ed82d203d44e786770cea14bc34b832701da183c4898369168d03b60b480ed01fe273c33a852f043e1a5c30e829903fa10320c0c3f103020bd407a816885eb0c9c5be882e83030fc412d818100220b661938237993e20ba0c0c52f085e073407a8059030220741c3814500aa01dc21c8237093a193c34a42d587e20af615a8169020222aa15ac52f15ee04040b442378a5e10dc21f849f085e13720b4c52f043e1a5c0b489ce83fb14bc4e786970cea19dc00a860f087e1944326821f05a203c411b82b514fe00340fe82bd01550ad61da83ad182e170214ec6790012237214ac01111910696297816d03a6151c253864f0cea19dc0d2801500260a7400584510f250696297869708661ee421f852101da06940c142878c92081213ec56305e9016e07d805b06e909e61ee8103093509c62f285e284df1314349424d8a8e1a5c3278675178e125a11dc58505d908b60e983b4843f00243494167875e059c1d641d7997a144a0b3c1c90b0d04be4fc839281fb13442a6401b911a223c00d85d110a5006e143888d111e006c2e7888080372234447821f10ea003c0b3801b097203f444883eb06c621dc32e819903ae21e428481b30cd608b44df8bb3021a08f409782d8845b059c00d84b90c55075e4478875106a006c0938b110376075a0f9c101132a2a1406881f3005e1e9207ec88f02ce006c11d8889043e21d407e8835045a214c0788a05189a0934442825f0baa220212fcc950e92263458489ed03fe17cc53d424d9392040c393422d845a097c003801b01fa223c10f8875024e09bc0fa824c84df132c08183dd11a6198a12fc88f003608b412f84cb13ca093212fc88f043e21d400d8127047603f412d822d04be1a4c28d869102ce2f9c29a425f8ca21914198832f0cc6264c554422d910203f441a888f047622240b3801b111a003c11686910d2617cc2118519110a0c2464a422d84b6087c43a823b0036049c322822c81fb087c43a888f047622240b3899504de220412f80cb020203f4442872706320cbc0ff888d001e2c243bb874b14da13cc15a869284bf087c43a83310ca2097a137c271111d087e00d821f06d2214a126c36310ed08ee222888e840f002451e8b1082cf223c0b3804b111e059c1038853003609cc093836910ea08b61b1887701270c54049422b88a2198a0b3c167112208ac3488167112208ac33a867700fe246a115c5f3111e08b4228888508e60ea4440801b047621dc12688890af208ac54b424d82ce0dea11dc5f3111e08b4228888507522204257801b02260d8c19e88530b962222116c88f0036279443b823b0c8a044c12685f3045a22241378885096a0cf444082718b9e2232137c1670a8e2242116c167112208ec322824d045a09ae2808692849b059c34888908477198c447422d8c0e0b52115cb2d0196290c43a41d790ea20d42258a4282cf22340b388530ba2223a0b3c88d111e059c446888f050e006c00785cf03ae220443b84bb0cba279421e819908a220d443c88850cd6036419441d786c6006a0bcc45113c9006e0eb8179111e006c1158811043e00a443d8445110a0934258887710a608b4135800f0b9e08ea135c88511121514239826110f219c41868c690f76115c37288810af20522130c2d114ae10ec20d422d845a097e34986910a3a108a116c1cd075e0ed415f84b110a6191433c8a8115ae08b400782fe849b13cc28282d1106a073443f41d782f2223c11588851022087c42981d70cba198c26b84af045b22041f5888d0916170c5e2888882f3223c408845b045a2044447801b111a003c1158885043e214c12185cf02f222042f9844f0a85006e11588851122204410f8853111e223400d84af08b6135c281888108e6170c4448907090e1d0c3a4877b0dde003c1f58c8b1a8e097c575424b87d6090c23984870e861d243a7877b025e1bbc2a085ab022e0fdc1fc85810afe11540238434847711cc4408889120e1d4c27a401b911e006c116c9e510ed006e446888f112208ac4428811043e214c007824310fa1f3c2e788810b8612cc1f58889178a21642278cb9026e2af400d80b50bf217d4101854b086908ae408821f10a6223c4678877111a173c2e189990c920a341ad887482f3295c0bc8878844f1204441421f911e1744446420781e2223a0ebc00f111905e62e78881071200a443d8185096611cc338830d1702059e2e1888880cf01ac033814f861a081a095c87113922814679836f066d01f6311827d0bd21c7c527401180de21c4008826b162101be438816702f2075c03d801100fa20bc4bb85c7115a25b44ad824b049a14ec1b0897b0af2256c1c0888f0436213c2e08c9907560dfc2d9839100de053c471407d92ee01f44bd81930a7501f6456882f12ee036c1f788e300fa223c18385d30b8e24cc4b68579079e087203ecaad0c2216f413582aa8083087c13783b2802321c40bc81d700f601f4456812b12b6059c03883ad105e00444bb839111c60c1c2e385d312da24cc2bc83cf043a223c33685bd0c2207fc1554011915a0e44471830712f628ec49984c112ee171c02084f300210106499896d008215e41e7821d111e2bbc4bd80110a0614ea10ec2150cd900463358933100e24744b6857913420f3c2c886df0cda11d423b85f50bf2)) (q (ReplayFast.packedGroup 6 0x55e04a88a2823f09b446e40a5800220b400e86910d260a044ff80a50c620eb41da819d03d2065200ec6450039031e349851b0a6901f64f7826114ae0b441178619053e16e429a4067818e157c348401d905a19d400e88250bd6031a00ec82f0502047c406850500fa006c33c88170002205418683891226107c00488290ca21f1440d85d1101e08342e7881f097a0f3c0ab8bbb091e17dc3a1874d0e36019c03b80470039055e06580e10662204a08fc913189220b203ec679122619d441680038c320bc41638aee800320bc50f8157105e20b433185c30b9e20a415b881f0af2047c33c8913102e183c651880d0586204c1838001104a30a433d4001823e19e440b8913105a183c651880d105e055c33182c310260c1c2e18829083e19d43328651050215e42e7881f095e203c3e2881b0bd62bbc1f5854500360af423c8003047a08fc1a7800106fe17dc03e42c39226183c6518a43018e124c1ac411f905e00a440c882d13fe006c14081570cc6170c41485790b9e207c257880f0f8a206c5a580c507d615144e78817101a024c3388813060e0af423c8003047e047c00085f70c460baa000c001080d047e22a811e8003000406e83c0857b1bb4252426384c606ba15bc1ff15c22c4440942a18b660eb2140c82d0502031e063869285030a0430184c712261a42149c5d1101d0a062808280843b0c1c10e4281898e3332118c231003509fe515801a84af27ac12b415b88ca056a13cc743091109b64b788a7062e13a20b0c9f9180a058432f833684d30ff4471425d824620ba111c38904d907e623283e083b72c044bd41c78bfa1cd20c4c501098e24120bdcc0513f2347c317833682df07e440c405f89e606241118095159605ec292828102de07240ed839f09b613e408a85bb0cc60eb43258273058a0cbc3c583310ce22b940ff8225045e032c02f83e900ea1a2c15485f3038e20544148473061a0c920e3c1c706c6232c46182f91171071e430886b08e612d46a3417b9456074c4ca817b066e08bc0e34223831228ac14b8483067e272411185d700e60344667822f09c1088e0c4825d075a272419f8a2b052e09e408181b9092609a420c89e503b6088c2338a1506c6333a13cc9c914560cdc198822f0c96103420b85370455097619f85bb0392070c13f418994560a5c5d085bd076a0bbc1d78a650b7606ac0d18189067e272412e827f0992114411580310c961924237832f066209e466781b906c61e2213fc9c914560a5c13483370662333c117879706c60a3a134c103092609a212ec10104b9071e20684170a6506262de8189012a0ed417482ef174213cc10181c684bb0cdc150817c84070d8c43741ed822a03643ee8b7a838f232c2968bbf18bd06261d783b505de071c2928188838f16ec51589950c2e18dc150833683130bbc0828a65076a0ba41d785bb035606045d0882c8303116c0a5801f07fe00c20b7c9e509f216f20adc1c70061044603788ac821b0c341c48a4e80df22ac00788ab0ba221540c0881300de0434451845113ca0a4a086c8ab0ba2215464788a702220834086411182de323c45383cf0302204c26088ab0ba221540268579166504364558029112e006c1788181102605bc260806f0ba2215464788a7021a0364231889506c619c4449865d065104364558029112e006c178806f045a20da04cc4ed15d501be0c0881302de130c45585d110aa013464788a70af200a444b88990fa615141b183eb1126197403783790a821804320847b021a044404c8a33191622543c2878307161cc402483f9072e02e41e983cd07961aa413f820303d901be0c0816f07e222ac01488971026174442a8363112627945a584830cba0fac261804d191e229c2bc88990fa61d643a887550d761dc4377872f00920fe464585a707a60f3411e823f056e188c54a889504ba0bc42c38631003606244fd866f01720f7c32888af00de1aa4347883702b613cc0d982c284bb05bc0c088131156174442a8c8f114e1d543978c8b07d615e42d38621009a130c37783fb08a61d443b886350be6097459741c5835a0ecc1bf89ba830322ac2e88855191e229c0b781c50302133c25782db114509062de801a8133043444c823d047e09041a9834d06420c7c2d9878101320064201423b8a061a0a108c7ab0aad07f6178801a838b116c0c0c9e50301069604381c50352007a0c0c8931156003c01488970ba221540c088af034a0e2447181f194ae18c41564181914e00a444b816f09ea1df43b8866f0302006c1c4837c834b229c0b78029112e198c3228273115617444ff818510aa006c1068cb88303198c1398667115615e40b788990fa617440c28855079e12cc2398cb909ea2e04108877d061e262c3b8823a823b199c25e8503041a12fa082c3af076a2b5c0d382bf012d03fe1f58379095611e408883de81db11dc23a8434811719c438f810501ba01de338837306221252037c1810a5e01bc03b88ad150a03445c68101191901de03b86630c8a273a03bc4cb057901be0c080ff00ee01bc12d8c3706d20d6c17a80ed102a132c4f2406f864e022c03782d88117022c40f88eb10c20d742ec88b88117173c0454077830206940c080f50a5e03fc47d8933085e279c1ed811d195a01da0d2c4cf121e2a9207fc0ff0303256c47881698336256207fc3f1083a) (ReplayFast.packedGroup 6 0x230c3c480a1018615dc32c808d0bda0b0205ec32f03fe0a9c1f6809503a613e41cf822506160eb416482cd011a15dc3268693014221244b7850d03d902861e785b480d309fc18a865d048206bc0348b1e80fb048c017407992ee25e4024817f00f22134029807d011e20b40e68291075e0ed456b82bf0379023e4bb8079109a01f410188c680fb290c2208b11037631f203cc48312ee05fc024816d0a0a01e44b5807d038e231c18a8b11148619740ff80cb027207d45898093017a030c120835306a216c449e82c90142023c0a4842b126218340d841398cba290c4f280490272197c0ee8142838f120c4bb816d00f201f4470896b009221bc48c8203105a006c0e389311502191434882dd018d071e2a284b108e608341c4830d0ce214140f083cf09c6121c3dd87430e921a8c38d818f131a09c41b8859b04ee071a101c049040501e60b6848312ee01244378161043e002441680c709ce16742b0401b80f2006a14bc2b70035000e001801a80bf017c00d424d852e093216ec29705b90b1e163801a8617118c00d424f849e006a184c64700350bfe1a5801a85f3148c00d42ab8556006a006c29700190bc633f801a85df2d3400d4093852e024a175c2970bc107a614b81e885d3315c00d40438086006a171c2970b110b8614b899285ab190c00d411b8236006a0f5c1eb00350b2e5db801a858b27fc00d4165852e0592154caad00350a9e3c5801a8547248c00d42858b76006a141caef003509f6578801a847316dc00d422f94ca006a112c2e100350886151801a8413182400d41ef852e18720f3c2e90035079614b8238837b0a5c17f41b1933a006a0d1c2a90035068630c801a82ab0a9c00d41478c22006a091c221003503d6117801a81db089400d409b92b225e40c9800592ee05fc014809b118e25dc4f2845b062a19740248a43162200ac58f81ef002e06bc05e82cb04aa0d444c983990009026e4ac804910de026c1b1882c813725dc333804910de116c03c866300362a2c139884d0a1a128c041c16112d501e64fc8b4d1456005a034c255073d0126024897680a7016421182c2809305fc1d1804900d220b4029884d042e22ac50289f90cbe03d2034c0690b9625aa034c07911560124162884d01e2036424188030b1a15e403489790a1a03b42ea8931096a11cc5c5856506ce0fac1e787430e922a5c3a7877b0dde17e425485a70136020c1fb40ed80d225e4091804880d301e44558049058a213407880ed0e861d3c0a3825f00d1051e02480f10baa154c1a2893081db01e44558049058a213406c85d5060224c206bc0d709a501e62e5896b01da238c02480790baa24c426080db079e051c4bc850d091e1d243a3898d0f5e0d7410488c7003611f40f3414781b6035c53b82d081db012403c85d51262130406d89191006172c4b583cf011625e406b8300811719ac286848f0e9a1d1c38887af01da2ae203cc04901b60c9c42685d5188e18a447189310092172c078864712d6006c2bc83cf0439016633b8cd080930124471805904fa20b202cc04911c605a41418c470092238c0b4865d00b20fbc0d0882d12f2213410d822a809305a40d188c700b220b432e85d5126212ec142825b01e2172c11583eb12d618042a285790de60e2c3a887550ee21bbc39780490b4e188c03c8147115501e62bc83eb0ce2231c48c8803060e1e8463d807908f6153c0f28b2f0b2e022c213801b07be191c1c681b1109902ee1898155019a11ec05d87590951068e0b483890caa0ce46238147940a27240e080f588160cda02ac19308b5014e41681cd00a62f942ed8bc9128a015417181bc80ab07345f28bc90baa0ba430f8931034606ac5e580cb00aa12f40c9897901e20fac2a28bcf06ce13cc10f896a80ab116c018851f086211ba029c82d00b207340b4865501ea133c1bf8053028e05343f1881d00aa2f2a162c995140a2e5c00b42619772006a10bc8f9042e231c16a897709a61d0c3a7854516de17540788137126103b6076858f1395085e47c82d512ee09844b582170b921d0c498874f0676012a130c8f900b221bc107858d05aa25dc070848302da0b143a687111572238c33f801b04c212c44bc853d09dd0b564bb845b13ca25dc46382d512d6172c5b742d5918e116c0ec80e105aa2dbc2ea8931079e0c041b384b307d61d2429f86ef19c600c216ac2730cc50b1632e8a75150224c210bc977058a20b4269845b05a908261748c0b08c503b63a387af0e86082410b866b060e272c4d385f50bf203b206bc02911f20b144b589770e9226343a6871101ae0d74463839507de03c42ea88e312622ae44f681ff042a17cc00d89f5155a0aac2de42d593ca172c5b788c6858b25dc1b485cb10dd0ade00489f2811725dc0bf82151232200c2f985f70bf617f44bc8a5711c60c1c161884d056e1c440458ab90712038406b88c702d2233c41642c399461a4433a867716b10ade2f9897702fe17ec4bc8a5711c619c41838327056e09cc32e8579118e1bac23983890cb50ade2f9897702fe17ec4bc8a5711c60c1c10a82b710de198c25782c312620b140b484cf06d220b2162c7790e9a038453842c38752132c2028958856f1de43ac80f10cc617542578931161205a42288545050a2cf213ec27d05590a96152801a853f052c05e814c84db07640cacba10035)))) (q (q (ReplayFast.packedGroup 6 0x238c42080cb061a14144d3827880c3005c047800e807705fc22d81d900760ed2003c00700c60a7a011c02308b6173c0bf85d1001e00ec2ac837f030a03d42d980a5118622e442b806f011e018207ac02308b6173c0bf81d90ba200ec2ac80f501f311a407bc1d7006102962d988c31172029442b40f5810e069c00f403b83b2161c31981a50061008e007802302fe0bcc2e888568047008c08a8029009e07c4014804f01ea00ec011811505e2173c07b839101f103de07b88c281f328cc0908587076604f44f240f79172047446540f58052013c01181150b9e197446188b9013206141bf80e9875e18e415640398b620bea011c5cf0072192432e8671118622e43eb857907d612dc2a28099117e133c146802300de032c07c80e9060e083c336832b0f120af41e683d30e22078c203862309f9026625b82da807300e40bf803b9332066a01cc03b07d612f4014848b009e2f1401c403b8b9e22e401482f3009d00e617988c2806b00ec01a803901321fa2077c245047e215a073c74f01fd031e2bc859907d6322c2d3823f0bbe101a060c5c3015b174443540a5841e0232047c20d011b2c243bb87310ede1d3c1e783eb197212cc239813708b60fdc2aa8d4680bf0d7440f4043829217242ad40338ba2004200dc04910dd005e02f827f011e03dc073801709e2173c00d4017802e0254030805f011e039c13f80430c2e03dc3ae8505096200cc1db808d079e02940a0866313ca192c1398789049604ba052c08f01de065400d408f811a017c13f80430c2e005c04a80cb00c22034047879706360cbc0ff80a5103e29cc3a4898d1612287a052c0431609023e02f80ef0086005c04a80cb00c203d4197864b014a02b2046c043002e0184046864b0cc6023c41485c91695023e077808d0c96198c02f831b04fe03dc0a0875b032a0582046c04304fe017c19782a701ea20a4073875a8087018400b8043011a0252021c5cf00850236047809a80870184093801702de005c04a808d0b1a018409380ef04fe017c065864b065e2d2c07684990086065406081ad0a06031a046c1970c96197419782a711860d8c046419780c2049c00b816f9696198a0afc995172903be00b8095005201840b7805f056620f40d985050196031a068c5050366031e0cb8b8a815b12b4418405f866e03d4198831b05aa31343ab828f09c2017c16a833701ea2e6c198831b0eb6105c1478c4d0eae194418183fd11c6005c03080ad018e1a440e68221076902b63b687990cd6026c00785cf03c213c2046c23101da21aa02fc02905aa0cdc07a89df0f0d005e02f80e304fe272404680170ca60a8a046c043058a0a0c331865109260cc202fc061015a03d409181af02fe017c19f89c9011a18ec1028247082e103420c8797150a12bc3338355036614242a289e306fe07040fe83ac815b27bc241806111c62804056805f065e03444e4833f066e093c32b8103037206cc1028799051e12bc338850902bd02b65008029015a0c5433440ad82de02b4199810301de184a0d7c0f502460f120c0cc63106105764658363106102f61e1880c811b0c6c07a832d0c7501a61f58473079e15e424387430e9e1dec0b889a7157a322c1a08814808f0f3c12184f507d6113c42c877d01322f142fc82df13161dc402382ec80c305fc0348339011a198c325832f01da02f403081d905e20ebc08283b5045e04d614281ab030102f604686630c8a19240bf827f0a8e017c1024061811a01842e786630c960cc4197802b0c8a02f404d40c190622d0413d40bd81c61a4c28d826f0a020cd2030c17f011a198c325833101960cbc076806104e601a413f858d017a1264021805f02ba0304061c81f06c62182046c45108b60ea403481b1011a01a41d4845b036206bc13f893501c6030c27882a30a02131c00540c381c6116c2288995026a030a0d8c27f066e0cc407a831b09c2333a0d7c451000a01a40bf81fd0616238c186822d00c2003c2bc866708a2025422d83a908e602344d3881f10821d0c1e3406982fe09fc0d7868100be057404a80610136003c0ca81d900d2205429680d90182173c45c41af835e198c4f2864511961a4c28d80e30a022c6a0d7c4510752116c03488b9011a0cc419b80f5051d05761158451050d01a60bf8a43059601a2030c029009e09fc030833117360cdc18d80f50eb50186030809f8b9e0d0a030c061013e21ac05e806902870a2441440bd88b607640ca8498813f0a5c153864b0b8608ac04d408d8052013c25780950196023404f80bd00c201a4133883310d6050c42b804b10e6260c41f83c680c303b423681e7076a0e7c03085cc817b025406583010e861d3c05e814301e20b2c4c185268287038c13380c30a02131c5a340e38cea0ba2061c2a30d2e1a4c08381a104120d1a05ec0bd018302541808749131a27b4584809b0be607fc0fe81950556059a04fc281101e027c07680f10b960cbc41483030181023613f80950196096c034808d050220c440a8617101a14340ae87430e8e1dec3d780c3105207ac5bd88e2818713d405ec00f0135023612d806904fe023418b832d06c60a3c01282f9118d023604a80cb054e0cbc0ff808d017a09ca046c32f03fe0a9c04a80cb011a02f61b188c30af20282046c32f005607fc153825b04fe0fb404a80cb001e02f41da80e306c6) (q (ReplayFast.packedGroup 6 0x5a01dc0350046174440780010cce017c00785f107d611cc259881b0f8a0f3c2bc8047178a205455e865d065205c403480b50e861dbc28586a105d900d60008067043600ec037803506d2020201ac029009e003c00080350af200ec03783810612022a01dc029009e00ec0cd806109e607cc000806700c2142401a800f0cce01cc040c5d1106501ce603801680c3000401a80170bf600a4027803b0336003c03386670d061ebc3d987730ed62cbc33781ff13de238c03081ad0366020417b8833044607ec039408184520eca030c04500cd00ee0078001006a019c333805f0a0600ec03780170bf62a2201dc50301b629245364035801e017c01d80c1009a00a402785c312221fec00080670a8a2fa431286230102212403081fb006902061f584c30366269404081ce80770304011803a8103115422c80e70ec5019e014804f0046019c0cd822b0cba170c040814301810206014804f00ce066c02f83f1045611442e1802d099213ec27985d10cba003c0008081002e022a040c5790cce17ec2518cd910ae2d1c3e587a90f5e177425d83eb02261d3c3bd8773160612ac254859301de152c23d83b8805b1924553802d07ce103c22f808117b2144a045c5d11935019e02f84c10002199c014804f0046170c2e8806710d6050c21e847318c22122033c00f0ba2017c26080010052013c1e7808d06d2036c42e87cb011e07f4033830b1066022c471408f81b615e41e782150bf619b43208b2c811b017c1e7800f0ba2130400086670052013c03780170bf627b43b787770e9e1cc4105808d1066260c21e8072811b0134598405f8b9e023402f8023103e1744650405f8002008c40f805f0436210400b8995001e289c3d787730cde21845cb80b280bf00a4027805f03a605b4011843d19a6030c2a440678052013c0fe822c80bf210400086670046207c014804f001e017c228816900ce02362e1892c80cf00041e3874308e615e44d380e50052013c00b81fd061606d4037405f801e00042e889e510c2170c45c892d0826005c00ec35b00dd000600085cf003a22e401185d101850076033801d0b9e000449a800f0af2008c2c68029009e19742e8822b10c205a4062847311c6017c047806f041e042a02fc029009e007432e822b02d200042e785d110c2008c40f80d901b60292000c0230002174402f887313ca057202fc029009e000400780670b1a00742e780230502198c3248645044e05a426080ac8003019c00e8029009e008c2288169011a000402f80930502003c06c85d110ae0c0441f8982812720c443988cb01b20c043a1874f130603c202fc001195619740468029009e00742288169095e019c0118281001e031406c88e30ce20ca2000c0670046024c32e805f000220c202fc25b0b1a017a049c067011a00a4027801d08a205a401180930502003c1b480d90af201bc00b820d0141024e011815c811b00a4027801d00ce008c04c809302ba00a4027801d00ce024c011808d0501024e12d858d0046197405e828106d201bc0498016817b10f442840998052013c00e80990ba220cc2628b6a815b11cc65d409990a221cc0e98cd280cf170c03380ac803b00742e180ad003a170c033c0231052096c1b188c300bf023c030403b8b86050a00ec01d0076017c014804f03361744033852b16d5019e033867516d1019e34985110d21017e00e85d110e500ee00e8cab0ba2007401d805f00de120c2c6802316d613cc03389d701b2023c42b854514a9019e00b86510cea19dc3468331065e2d1c170802b1946041a02fc029009e017c17f82c501c6174433b8003168d017e00782150b9e120c0118b4b0ba2279442b8c8300bd00ee00e802305250076014804f004600ec418800f0b9e207c04c8825003a019a052c029009e2104011806f06c614b45888a430b7e03f40af403b807601861b4806e807700ec12d858d0046005c2e7836300c222e2047c01700460182046c3630a5900ee12d858d00460fc41b4806f002e00ec046808f056a018405e408f8052013c1f8802316960d8c4f2852c811b057442889e503f62d2a01dc36900de005c12d858d004600ec030c65d012500ee014804f06d2003c037801704b61634011815d04be066c01d86510c8a19d433b8331065e198c08184931862079201dc6910d26180c1b181768047170c0114035832605a2011c5d10b9e008c01d817f006a018447180a5011a24d44398389030a0264007408d819201bc04681fd076a073404740c98446005a052c96f0712064c0c2408f8712061425087af0e8e0d6c4308a751065023610a866b071206141ad850310c212f425f406182fe00e60748039055900d60bf8023024e00d4124837f071203a408a4035804605fc007803b02d2330c01a892d0ff6244443582430a8a0fac0c581370eaa1bbc39785170b5616b42c0857f0c4a0d6c0308c410232045c05c83970d5210541e8824a80c301bc00b8681022a0a7408f803785a207a452b403582fe05a4007803b004600d4037835b10c215141f5808d006e2b0c6364035801e05a401a88610a8a0d9c064808c806b005c0b4800f0af2330c01a8243041a018447f854508e6023c34986910a3613cc2f98603057616542d48bdd09be1dbc3bb862307b20f543a7874b037e122421a80cb0d9e0ff408a408f8ca2199433c84910662) (ReplayFast.packedGroup 6 0x256a079c369017d02ae079811d00521074035825b022202ac4bb40f3815a01aa034c06912b501ae0468029083a006c02c82f7002201ac11b40c9866e272406440af83ce01aa02fc0fd01e60cc41fe8337063207940108027028a02bc02f84eb1311023e047897a818b000410b8068813b1a4406d809d018903de07b8692823f1a44349809d084504764648001118d03c603f810301e2148421981ee823713241694119842e02fa082c0e71029040600b80b1105d03fe140883081e3040c34b40378cf200da053c0a71a41007e00f896c81cf090408080ff050a0a82015c3150055037e000848108a203c2043c1a302aa009c03a405588aa0152020c389029e0f5c043403188ca01fc0ec89eb013e00c406f8cbc8047008c02040e580ce0ed206fc1d9006213940d48219159d02060ec85b3073211a4040409f83b2059c1da82e7013e161a05ac00110e200041b5836311f60294464409f8356039407983e5066d01c64bd81f7017d000e084800280570cbc19882e100560412036c09f10e101562fe850700da0f342164003806a000a029c30505ee01fc000895b097a0f3c0a3805300aa01ac0384055828e08542f981cb060a0caa029c21504a1000e0018001007e21c2001c0c3000619dc01e807f0d02000412d805502ae12f4073811901be0364088891d100e25b4029882f00760f3c4648039016a08345c388e30e3a1c041c482d7029d039e340809d01cd046603f81570a0a01fc000896d0076083405a8bba80ab000402a406b81fa0ed2001c5e7000501561b480a3105d000e0008003120a02541938001007a1a0420f860f0a36046407a8a570ca2199406188e3007e014c43888c900aa0d8c05f4055800225b403f833100aa1d0c3a687490e361aec4c680cb007600044b68807123a0c9c03f812705e6347c27b88c903c62dfc186838900d606dc043400381860444000895b000200f44b68001120a000408d8003007e0bc417a411b80fe183c07a8a750e9a1c440708215157200ce4718039006602fa07ac0f50d2d04662798696822f23e403f88fc822b0fac25d83f8822713ec4fe410b94862c4418a865d04c5041e0b681de820b05b4083407582da01d202fc17d00bd040e262805e8203070c02f40ff83a2017a07ec1cd00bd03de297805e81d703ac02f40f381e6017a07ac53100bd014e000805281e3087c12640ef88220b1a021c001008502ee08780ba81d3000424c40e78002076a072c9eb02b5036e0008b00816703b405940038822000a069c5b1055500ce19380328193005c08d405180020142062c001184102c600b80b0818724cc00089308183201c0008802817f20bc000882c817b2474000891880d705cc0ba806b092902d62f985fb0d2225ea049c2f7012502ce0f382a4816309fc68f82ef0f6d02be0c3805e815b0d6c0884053822225ec029897b0bce322458040ab85e60bd2052c5bf046a059a051c35b05e62322050c1fb00bd027e5d1811080b7133402d409d8a3a017a03ec07d035e126a04ccb7f086901fe03f80978cee09aa049c1d9076901fe2f38001184201fc482403380020da417a8033193d02462bd85f70b29021e1b8837304ee054a041c00100f501ce080805e80b70c5402d835680b302344384055819603cc539805e80a700ec17585be809f0a2c224401d92ee001e014800111f201cc00e800700de085c02f804f12f20734024819300a6015404182f106120162041c0730052000447c800700de085c02f81cd00a6015402481bd057e0eba02ac029000223e400d83b30b66306a029c0730052000447c801d000e01bc10b805f009e25e40c98055039a021c07b80af0769013e0e680010092006c1618053075e0ed415f800d08e606f405180af009e12c404184d712620f3c541868d0306061c05f80aa8107029c4f2829f0b41013e22d84c50a25001e014800111f2012400e858d00e6120c00b809b0d0201e409c845b009e001a02cc3af020a04d200ec0010106007422d84d7095e01cc0148001024e01bc401893112d6085c02583eb0a8a017c245874f136a1d8c3de805912f2199c281828b031a027202cc001058601641ce401d813e0072027c1d9075e0ed40cf82bf001a095c04b401d80e6120c000801d0d02006c04d83e300dd007e000896a803b01cc000801f13ca231c000801b00f2007200fc029083a023c00089e50092001e331827303b2000414c8297003e0244092829f000e013c04480a715ae0102048c091034e0034020401f83b2007c0a580a70769023e0008978811b000400d408b83ce0ed2040ccbd006101ce0008069119e006c463833f003901a6000895880cf074c02f403b85fe00ea02fc05f109d016e044805a80c30dfc020405f80022132027ca5702ca0562023c239063a034a01dc1470d2200a433a800111f6000c3f8403580020d82016c20d0bf610a2011c0b10b65003e56b83b08003017c0118035005a12dc2a280010ba2203c3338029009e003c01d88150b8620a42bc82fd03fa0c244068c0b10861ea44e281c48077008c01a8001005a017c2e8880f17d2188c31283eb096e151440d87c50cce1a04014804f04860abc3788c69071e04541bb81810422115422c840907bd00b601a80230ba2203c000866700be0fc401d882504561144007865d102a170c414802d0af20d6c279806f0706))) (q (q (ReplayFast.packedGroup 6 0x444007801d174600861798976801f064c006c00d004201a2006c00d011a003c001800d002e01bc014841d00020d6c1b481190209003e003800d805210740018037001a00ac17a855305b1003601b8029083a000c3338033052a21c400881e7046e008c62680ed01960034018850d11c61a243d487b50e361aec086827501660554032843f004a05d403a81ad001d003601980370022003411b4033806e20bc1b18033119100de014841d0006076405881110482022c1b240338052107405289768063000c438803104c20442018c35d105d00ae088801712f6038c0c4827c804700a420e80030be603b40f382a901a60ed2010c16b0056001c0ec848d000625dc0fe80230042000c015848d006600c408840358bf20152019c0fb13f201f419b403186b60472017c041017d00ae01080030056044400b8101042600b600b8a4304fe0dba015c0f30041009e00b812a804715642d9808102a10086046807b00360084001826c80430234008882f0256327a00cc08d003a006412e895a803b02344bd801b000600ea00cc007056201640468019052a25ec00d8003005210740f380b10222007c0298283084203bc05782a90116075423380868033006c02c85d3018500364388a05006d000e00f8019003600cc0068003000a0124333897708a203a40218b8480330034333801f0bf6006427986890eea00b200cc003010600e400e8035018600cc000803112b600fc02c8363023a0c541b68127074e0dbc5c982e113aa09541cf823d03ca009c010802f009a007c106849f093a11c400c87790dfe0994167812d00450066006801d017a030401a80c3005600cc04180010062256c01c803f00b20d8c08e8127074e0dbc5c981e500320664471801f0bf6199c1068055173e2dfc5aa863f092a00b427f83f5019a043c36187b3144d00b600f8035018600cc0018083000200c44ad8039007e01640068b9f0c7e2dfc00e80bd018200ac1b1811d062a0db409383a706de2e4c17089d504aa08f40f280190332238c2fd8667041a01540268689005a1ea437e871b04ca01dc167806080ab143c1e68d130d1100e6006802b006a030c0608083003a199c00f8579007201641b1804d0cde128c08e876f0eee13fc0cc877b0e62238c10084bb07d6045457f80bb0c460ee201cc033000200c44ad825b025500d6084800d0006020c000803112b600cc2e980590886119400e81270cce007c2fd8681094613cc29c851503920e7c2c3855105c6044c31a836f163a188416685a902c60472018c01d024e0004006801f0bf61a04038802b8006020c00e80b505ee039200ec00301060004019882f03b20074015895b091a03ec10c814d023600c422386570666029c010855900c6069c07c4031806207e2015c0030066007404f8001001a016400f820d0cce17ec2868cd909461ebc3b9859b079e0424499401d8006024a006c0030052045c019808f00fe25dc00d8049000e037c05f802b000601fc024809700ce040c0728693001a19d42a880f0800700cc00f80bd0182000c05f801d12ee006c1068039036601542fd86670a1200d460584a311c61ed43d787b302920ff435d87730ed6030c065804d098602445aa859b02e604cc4bf80b70771015600180bf003a00cc4bb8049064e01e40ab8203023a290c08583a7038100e6019801d003e00e4340809b00e6290c1348223023900e6193808f00f2055c07b80730ca20cc201ac01f144e1ed438285fb041a0b5c3d787730d761ea44e2871b0a1206cc5aa805d070a0ae406a86a9053602e200ec01d006a000c10d80be806b000400180bf006600d401c895b00e6290c020c363023900e600e8667003e17ec0018129017d00d6019801d0cce007c2fd800100b204ac4ad823b0f5e1dcc01a803e806f04c44ef856c806b0004095895b003e17ec4f68190803b000c05f8033011e00d400e803704b600ae1b1802b023900de0478029083a0074000805900220bdc1da83ad006e06741d08089020d007606d8001013a19d466b4003803a00a420e8033003e000402a8003011e17ec33385090d0e1ea43d787b30e9e1dcc3b58039052a04741068b850946166c31e819312b6016c061854507e500e602a8003011e007c28486670d0e1ebc3b987b50e0a1ea438d85fb000200cc06080bd0072083416b859b153602440c9895b01f609a4020801e8073000401980390256256a02fcc6911c500e60018193011d000e02a8001018202f4014841d0066000c07e803905e6238c08e8389061a19c400f857900be0b943b7405f8ce2007c093832709ee15e41068b210d4202442fe858b00ed015600080330052107448b805e8067044405581110066096c17a8029083a25dc08880a30067004411b80c5022201ac0198295060a00a420e897700b2024c00f8667042a030405e8c0b0f521ed43d8871118f20374067825901860154054804f938a007c2bd857d07ea1514355804f17f90316019801f0af20e040884033822200cc055c121011900ce019809981fa023a019c08f00d6044401484830066023406280f28067044403580c1017a00a420e897700fe000c0558033003e15e4070821515720874384870d07aa0f6410083a5031e263423b80988157007c4bb807f022201ac10a8295060a1012035c11100d602ac090c369000e02fa07ec977006a) (ReplayFast.packedGroup 5 0x74007800b0046023a006c0130039002e006801d001e00840008011014214244f284af0cce02fc0d9800a80231a0404d801c801b0034008897a801b00740078017105e06cc00689330986199c284800b808a002c3b14013802a00a43cc827b0025003e00e800f0037001c001400f805e006c0078058803b007c003801c80430034061401f803a01bc000882d06d20232005c00b07d615143a7877b138a1b742558ad5137500760138021003a01b2008c01f12ed003600680108033002c00c810a802300444bb4027905e0444013823680530c6c0758330802f2c4452180eb002d00260048097138e1a42009c013066d009e19c8369052900960048546803b003c024400b803a002a001c17b0005008e103800280130024001401f80a2000a00ec04b000500661298002802f18bc0014015980a000a009c233000500462e28002801f171c001400d8b92000a005c977007a000e001800f001a242400880291216038c00a800b00250046006891d000e206c001801700de0094011400d801e01a4013800f013200ac00f8003003200b40888011041e007400686670a12302c30287a90f5e1ecc3a7877b0ee61dac5f685f9006224cc1e98545018e0fca018c0190056000c0b5802d022200441b4882f001a007460587b30ed61ed4388801f041e1424333860507921ea42bc80850a8a11841bf80310472238c55c83a5019611c45e14031801e279c00681ad0aba114c2008057027e04ec5af88d306a100ae0158027800e009c05f402b801e0264001816b003200b4088801d003e00441078027105e011c4718307001a302c3da87110656033c06e87af0ee61ea44e28671100e25dc0848933006a013c2ca83a50bea151423c869a804f0064001802d022200961b480108033003c012800312b6005c03788bf001a0d6c00c4025823a0094088802706b60232014c003034214ac34b4027804a04441ad800f01fa0094088801d12f60034605835d105e1ea44e2887100be05ac00181e7055900960018017119204041b1812a803b00740b5401380260eda011c003002e01bc45a8305103600341df83bd0776248433386e50ea2260200ec023004a0074008c08d002100761d18549000600740118029004e0d740884029804600960018025022201cc064402586d2007600e800301cd007605f80070006040400e80ad015e21c2011c00f00d1007646480071029003e007800d00060074000801700de25e4011800701ae02fa011c0e3023e19dc21180f516b10076011801d01b20344006401d8046000c007801d04b600945be8b111486048c0984025801e00741098023905e00a420e80030202)) (q (ReplayFast.packedGroup 1 0x1e000800d168225ea002c0010006003c0bc802512f50006001801d001e001c00081790009001e4bb8003014a003a001c00b000e002c001801c8017) (ReplayFast.packedGroup 0 0x2d6007400d8001000603fc007801d000a025400380190011))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h116 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3930,(R u1 Z6 1),(R u1 Z6 1)⟩,Z865,Z1866,Z2780⟩,⟨⟨(R u7 Z316 7),Z4005,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R Z2112 u107 107),Z3158⟩,⟨⟨Z485,Z4080,Z485,Z485⟩,Z1232,Z2340,Z3530⟩,⟨(R Z701 u94 94),(R u63 Z1557 63),(R u57 Z2503 57),Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,(R u37 Z1906 37),Z2806⟩,⟨⟨(R u71 Z362 71),Z4024,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1114,(R u43 Z2174 43),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,(R u121 Z1277 121),Z2367,Z3613⟩,⟨(R u71 Z742 71),(R Z1605 u127 127),(R u116 Z2583 116),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,Z1958,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z421 65),Z4043,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1165 71),Z2238,Z3352⟩,⟨⟨Z585,Z4121,Z585,Z585⟩,Z1355,(R u43 Z2383 43),Z3689⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),(R u116 Z2683 116),Z3885⟩⟩,⟨⟨⟨Z189,Z3987,Z189,Z189⟩,(R u28 Z978 28),Z2052,(R u116 Z3086 116)⟩,⟨⟨Z459,(R Z4061 u56 56),Z459,Z459⟩,Z1210,(R u37 Z2285 37),Z3456⟩,⟨⟨Z631,Z4148,Z631,Z631⟩,(R u28 Z1400 28),(R Z2461 u64 64),Z3756⟩,⟨Z808,Z1758,(R u37 Z2710 37),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3934 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,(R Z2140 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z490,Z4085,Z490,Z490⟩,(R u57 Z1244 57),Z2345,Z3563⟩,⟨Z705,(R u63 Z1566 63),(R u121 Z2529 121),Z3809⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,(R u37 Z1912 37),Z2836⟩,⟨⟨(R u71 Z367 71),Z4029,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1126 u94 94),(R (R u43 Z2194 43) u59 59),Z3319⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,(R u28 Z1302 28),Z2371,Z3652⟩,⟨(R u71 Z749 71),(R (R Z1630 u30 30) u64 64),(R (R Z2616 u52 52) u59 59),Z3873⟩⟩,⟨⟨⟨Z159,Z3974,Z159,Z159⟩,Z944,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121)⟩,⟨⟨Z436,(R Z4047 u60 60),Z436,Z436⟩,(R u71 Z1172 71),Z2262,Z3386⟩,⟨⟨(R Z596 u92 92),(R Z4125 u56 56),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1386,(R u63 Z2392 63),Z3712⟩,⟨Z794,Z1712,(R u116 Z2687 116),Z3898⟩⟩,⟨⟨⟨Z262,Z3992,Z262,Z262⟩,Z999,Z2057,(R u57 Z3111 57)⟩,⟨⟨Z470,Z4066,Z470,Z470⟩,Z1219,(R u101 Z2310 101),Z3469⟩,⟨⟨(R Z647 u69 69),Z4153,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u28 Z1408 28),Z2479,Z3761⟩,⟨(R u1 Z828 1),Z1763,Z2722,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z880,(R u101 Z1892 101),Z2794⟩,⟨⟨(R u71 Z330 71),Z4015,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),Z2147,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u43 Z500 43),Z4091,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u57 Z1253 57),Z2351,Z3570⟩,⟨(R u7 Z716 7),Z1580,Z2560,Z3823⟩⟩,⟨⟨⟨Z87,Z3958,Z87,Z87⟩,Z908,(R u101 Z1933 101),(R u116 Z2898 116)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,(R u7 Z1135 7),(R u43 Z2224 43),Z3327⟩,⟨⟨(R u28 Z558 28),(R Z4110 u56 56),(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2375,Z3658⟩,⟨Z762,(R (R Z1656 u94 94) u128 128),Z2646,Z3877⟩⟩,⟨⟨⟨Z178,Z3978,Z178,Z178⟩,Z954,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z447,Z4052,Z447,Z447⟩,Z1183,Z2266,Z3408⟩,⟨⟨Z600,Z4129,Z600,Z600⟩,(R Z1390 u92 92),(R (R Z2434 u107 107) u127 127),Z3718⟩,⟨Z798,Z1727,(R u116 Z2691 116),Z3902⟩⟩,⟨⟨⟨Z288,(R Z3996 u60 60),Z288,Z288⟩,(R u116 Z1012 116),Z2064,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z477,Z4070,Z477,Z477⟩,Z1223,Z2325,Z3488⟩,⟨⟨Z665,(R Z4158 u56 56),Z665,Z665⟩,(R Z1469 u30 30),(R Z2485 u128 128),Z3776⟩,⟨(R u65 Z843 65),Z1818,Z2748,Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,Z887,(R u101 Z1899 101),Z2799⟩,⟨⟨Z334,Z4020,Z334,Z334⟩,Z1083,(R Z2166 u122 122),(R u63 Z3225 63)⟩,⟨⟨(R u43 Z512 43),(R Z4095 u56 56),(R u43 Z512 43),(R u43 Z512 43)⟩,(R u121 Z1270 121),Z2361,Z3586⟩,⟨(R u71 Z733 71),Z1585,(R Z2566 u58 58),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z913,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z404 1),Z4038,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u7 Z1149 7),(R u43 Z2230 43),Z3338⟩,⟨⟨Z576,Z4115,Z576,Z576⟩,Z1341,Z2379,Z3666⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),(R u116 Z2679 116),Z3881⟩⟩,⟨⟨⟨Z184,Z3983,Z184,Z184⟩,Z966,Z2029,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z453,Z4056,Z453,Z453⟩,Z1196,(R Z2270 u107 107),Z3427⟩,⟨⟨Z609,(R Z4136 u56 56),Z609,Z609⟩,(R u28 Z1395 28),Z2457,Z3724⟩,⟨Z803,Z1732,(R u116 Z2696 116),Z3906⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4001,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1028,(R u57 (R u43 Z2076 43) 57),(R u121 Z3138 121)⟩,⟨⟨Z481,(R Z4075 u56 56),Z481,Z481⟩,Z1227,Z2333,Z3505⟩,⟨⟨Z685,(R Z4163 u56 56),Z685,Z685⟩,(R Z1496 u94 94),(R u57 Z2490 57),Z3783⟩,⟨(R u65 Z853 65),(R Z1842 u52 52),Z2770,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3931 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z868,(R u37 Z1873 37),Z2781⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4007,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z486,Z4082,Z486,Z486⟩,Z1235,Z2341,Z3531⟩,⟨(R Z702 u94 94),(R u63 Z1560 63),(R u121 Z2516 121),Z3791⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3950,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,(R u37 Z1907 37),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z363 71),Z4025,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1115,(R u43 Z2183 43),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R Z541 u107 107),Z4100,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1279 121),Z2368,Z3614⟩,⟨(R u71 Z745 71),Z1606,(R Z2592 u122 122),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u37 (R u7 Z1962 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z422 65),Z4044,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1167 71),Z2241,Z3382⟩,⟨⟨Z587,Z4122,Z587,Z587⟩,(R Z1367 u59 59),(R u63 Z2385 63),Z3707⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u116 Z2684 116),Z3886⟩⟩,⟨⟨⟨Z190,Z3988,Z190,Z190⟩,(R u28 Z981 28),Z2053,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z460,(R Z4062 u60 60),Z460,Z460⟩,Z1213,Z2299,Z3458⟩,⟨⟨Z637,(R Z4149 u56 56),Z637,Z637⟩,(R u28 Z1402 28),Z2465,Z3758⟩,⟨Z811,Z1759,(R u37 Z2712 37),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z875,(R u101 Z1889 101),Z2790⟩,⟨⟨(R u71 Z322 71),Z4012,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1064,(R Z2141 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,(R u57 Z1245 57),Z2346,Z3566⟩,⟨(R u7 Z710 7),(R u63 Z1568 63),Z2537,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,(R u37 Z1913 37),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z368 71),(R Z4030 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),(R (R u43 Z2195 43) u59 59),Z3321⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,(R (R Z1313 u30 30) u58 58),Z2372,Z3653⟩,⟨(R u71 Z751 71),(R (R Z1653 u92 92) u94 94),(R (R Z2618 u52 52) u59 59),Z3874⟩⟩,⟨⟨⟨Z160,Z3975,Z160,Z160⟩,Z945,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z440,Z4048,Z440,Z440⟩,(R u71 Z1174 71),Z2263,Z3390⟩,⟨⟨(R Z597 u92 92),(R Z4126 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1387,(R u63 (R u43 Z2394 43) 63),Z3713⟩,⟨Z795,Z1723,(R u116 Z2688 116),Z3899⟩⟩,⟨⟨⟨Z264,Z3993,Z264,Z264⟩,(R u116 Z1000 116),Z2058,(R u57 Z3112 57)⟩,⟨⟨Z472,Z4067,Z472,Z472⟩,Z1220,(R u101 Z2311 101),Z3477⟩,⟨⟨(R Z651 u69 69),(R Z4154 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1411 28),(R Z2482 u128 128),Z3762⟩,⟨(R u1 Z830 1),(R u43 Z1773 43),(R u101 Z2736 101),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z881,(R u101 Z1895 101),Z2795⟩,⟨⟨(R u71 Z331 71),Z4017,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1073 u69 69),Z2156,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u43 Z503 43),Z4092,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u57 Z1254 57),Z2356,Z3577⟩,⟨(R u7 Z722 7),Z1581,(R (R Z2562 u52 52) u58 58),Z3830⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z910,(R u101 Z1934 101),(R u116 Z2904 116)⟩,⟨⟨Z387,Z4035,Z387,Z387⟩,(R u7 Z1139 7),(R u43 Z2225 43),Z3328⟩,⟨⟨Z568,(R Z4111 u60 60),Z568,Z568⟩,(R (R Z1338 u92 92) u122 122),Z2376,Z3661⟩,⟨Z771,(R (R Z1657 u92 92) u128 128),(R u116 Z2674 116),Z3878⟩⟩,⟨⟨⟨Z179,Z3980,Z179,Z179⟩,Z958,Z2011,(R u121 Z2942 121)⟩,⟨⟨Z450,Z4053,Z450,Z450⟩,Z1184,Z2267,Z3410⟩,⟨⟨Z602,Z4133,Z602,Z602⟩,(R Z1391 u92 92),Z2435,Z3719⟩,⟨Z800,Z1728,(R u116 Z2692 116),Z3903⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,(R Z1017 u92 92),(R u57 (R u43 Z2067 43) 57),(R u57 Z3124 57)⟩,⟨⟨Z478,Z4072,Z478,Z478⟩,Z1224,Z2329,Z3500⟩,⟨⟨(R Z675 u30 30),(R Z4159 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1470 u30 30),(R Z2486 u128 128),Z3778⟩,⟨(R u65 Z845 65),Z1819,Z2753,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3946,(R u1 Z43 1),(R u1 Z43 1)⟩,Z891,(R u101 Z1901 101),Z2800⟩,⟨⟨(R u7 Z341 7),Z4021,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1098 u30 30),(R Z2167 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z514,(R Z4096 u56 56),Z514,Z514⟩,(R u121 Z1271 121),Z2362,Z3589⟩,⟨(R u71 Z736 71),Z1590,(R (R Z2567 u52 52) u58 58),Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z916,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z410,Z4039,Z410,Z410⟩,(R u71 Z1158 71),(R u43 Z2232 43),Z3339⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,(R u28 Z1343 28),Z2380,Z3668⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u116 Z2680 116),Z3882⟩⟩,⟨⟨⟨Z185,Z3984,Z185,Z185⟩,Z970,(R Z2034 u56 56),(R u121 Z3027 121)⟩,⟨⟨Z456,Z4058,Z456,Z456⟩,Z1199,(R Z2271 u107 107),Z3437⟩,⟨⟨Z618,(R Z4137 u60 60),Z618,Z618⟩,(R u28 Z1396 28),(R Z2458 u64 64),Z3733⟩,⟨Z804,Z1749,(R u116 Z2698 116),Z3907⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4002,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1030,(R u57 (R u43 Z2080 43) 57),(R u121 Z3149 121)⟩,⟨⟨Z482,(R Z4076 u60 60),Z482,Z482⟩,Z1228,Z2335,Z3508⟩,⟨⟨Z691,(R Z4165 u60 60),Z691,Z691⟩,(R Z1497 u94 94),(R u57 Z2493 57),Z3784⟩,⟨(R u65 Z854 65),(R Z1843 u52 52),Z2771,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3932 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,(R u37 Z1879 37),Z2783⟩,⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,Z2126,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z487,Z4083,Z487,Z487⟩,(R u57 Z1239 57),Z2342,Z3534⟩,⟨(R Z703 u94 94),(R u63 Z1562 63),(R u121 Z2519 121),Z3792⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3951,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,(R u37 Z1908 37),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z365 71),Z4027,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1123 u94 94),(R (R u43 Z2191 43) u59 59),Z3317⟩,⟨⟨(R Z545 u107 107),Z4103,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1280 121),Z2369,Z3619⟩,⟨(R u71 Z746 71),(R u28 Z1611 28),Z2594,Z3866⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,Z932,(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),Z4045,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1169 71),Z2260,Z3384⟩,⟨⟨(R Z593 u92 92),Z4123,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1378,(R u63 (R u43 Z2388 43) 63),Z3708⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R u116 Z2685 116),Z3895⟩⟩,⟨⟨⟨Z247,Z3989,Z247,Z247⟩,(R Z993 u52 52),Z2054,Z3105⟩,⟨⟨Z467,Z4063,Z467,Z467⟩,Z1215,(R u101 Z2304 101),Z3463⟩,⟨⟨Z644,(R Z4150 u60 60),Z644,Z644⟩,(R u28 Z1405 28),Z2474,Z3759⟩,⟨(R u1 Z814 1),Z1760,(R u37 Z2714 37),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,Z877,(R u101 Z1890 101),Z2792⟩,⟨⟨(R u71 Z327 71),(R Z4013 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R Z2142 u58 58),Z3192⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,(R u57 Z1248 57),Z2348,Z3568⟩,⟨(R u7 Z713 7),(R u63 Z1569 63),Z2541,Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3956 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1931,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z369 71),(R Z4031 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R (R u43 Z2196 43) u59 59),Z3322⟩,⟨⟨(R u28 Z549 28),Z4108,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1322,Z2373,Z3654⟩,⟨Z758,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2619 u52 52) u59 59),Z3875⟩⟩,⟨⟨⟨Z161,(R Z3976 u56 56),Z161,Z161⟩,Z948,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z441,Z4050,Z441,Z441⟩,(R u71 Z1175 71),Z2264,Z3394⟩,⟨⟨(R Z598 u92 92),(R Z4127 u60 60),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1388 u92 92),(R u63 (R u43 Z2401 43) 63),Z3715⟩,⟨Z796,Z1724,(R u116 Z2689 116),Z3900⟩⟩,⟨⟨⟨Z267,Z3994,Z267,Z267⟩,(R u116 Z1006 116),Z2059,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z473,Z4068,Z473,Z473⟩,Z1221,(R u101 Z2316 101),Z3479⟩,⟨⟨Z652,(R Z4155 u60 60),Z652,Z652⟩,(R (R u28 Z1418 28) u60 60),Z2483,Z3763⟩,⟨Z833,(R Z1813 u107 107),(R u101 Z2740 101),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,Z882,(R u101 Z1896 101),Z2796⟩,⟨⟨(R u71 Z332 71),Z4018,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1075 u69 69),Z2161,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u43 Z506 43),Z4093,(R u43 Z506 43),(R u43 Z506 43)⟩,(R u121 Z1265 121),Z2358,Z3578⟩,⟨(R u7 Z723 7),Z1582,(R (R Z2563 u52 52) u58 58),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z911,(R u101 Z1936 101),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4036,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1145 7),(R u43 Z2227 43),Z3333⟩,⟨⟨Z573,Z4112,Z573,Z573⟩,(R (R Z1339 u94 94) u122 122),Z2377,Z3663⟩,⟨Z772,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u116 Z2675 116),Z3879⟩⟩,⟨⟨⟨Z181,Z3981,Z181,Z181⟩,Z961,Z2022,(R u121 Z2943 121)⟩,⟨⟨Z451,Z4054,Z451,Z451⟩,Z1193,Z2268,Z3424⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R Z1392 u92 92),Z2437,Z3721⟩,⟨Z801,Z1729,(R u116 Z2693 116),Z3904⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3999,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R u57 Z2070 57),(R u121 Z3136 121)⟩,⟨⟨Z479,Z4073,Z479,Z479⟩,Z1225,Z2330,Z3501⟩,⟨⟨(R Z678 u30 30),Z4160,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1494 u94 94),(R Z2487 u128 128),Z3780⟩,⟨(R u65 Z847 65),Z1825,Z2758,Z3922⟩⟩⟩,⟨⟨⟨⟨Z61,Z3947,Z61,Z61⟩,Z892,(R u101 (R Z1904 u69 69) 101),Z2802⟩,⟨⟨(R u7 Z343 7),Z4022,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1102 u30 30),(R Z2168 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z520,(R Z4097 u60 60),Z520,Z520⟩,(R u121 Z1274 121),Z2365,Z3593⟩,⟨(R u71 Z739 71),Z1591,(R u116 Z2571 116),Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4040,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),Z2234,Z3341⟩,⟨⟨Z579,Z4119,Z579,Z579⟩,(R u28 Z1347 28),Z2381,Z3670⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),(R u116 Z2681 116),Z3883⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,(R u28 Z972 28),(R Z2035 u56 56),(R u121 Z3029 121)⟩,⟨⟨Z457,Z4059,Z457,Z457⟩,(R Z1205 u56 56),(R Z2274 u107 107),Z3443⟩,⟨⟨(R Z621 u5 5),Z4138,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1397 28),(R Z2459 u64 64),Z3735⟩,⟨Z805,Z1753,Z2700,Z3908⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4003,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1032,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z483,Z4077,Z483,Z483⟩,Z1229,Z2336,Z3509⟩,⟨(R Z699 u94 94),(R Z1498 u94 94),(R u57 Z2497 57),Z3786⟩,⟨Z859,(R u116 Z1852 116),Z2772,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3933 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,(R u37 Z1880 37),Z2784⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R Z2138 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z488,Z4084,Z488,Z488⟩,(R u57 Z1242 57),Z2344,Z3550⟩,⟨(R Z704 u94 94),(R u63 Z1563 63),(R u121 Z2525 121),Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z366 71),Z4028,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1124 u94 94),(R (R u43 Z2193 43) u59 59),Z3318⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,Z1288,Z2370,Z3620⟩,⟨(R u71 Z748 71),(R u28 Z1612 28),(R (R Z2615 u52 52) u59 59),Z3868⟩⟩,⟨⟨⟨Z157,Z3973,Z157,Z157⟩,Z938,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z428 65),(R Z4046 u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1171 71),Z2261,Z3385⟩,⟨⟨(R Z595 u92 92),(R Z4124 u56 56),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1384,(R u43 Z2389 43),Z3710⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R u116 Z2686 116),Z3896⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,Z997,Z2055,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z469,Z4065,Z469,Z469⟩,Z1217,(R u101 Z2307 101),Z3467⟩,⟨⟨(R Z646 u69 69),Z4151,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u28 Z1406 28),Z2476,Z3760⟩,⟨(R u1 Z823 1),Z1761,(R u37 Z2719 37),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,Z879,(R u101 Z1891 101),Z2793⟩,⟨⟨(R u71 Z328 71),(R Z4014 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),(R Z2143 u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u43 Z497 43),Z4090,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u57 Z1251 57),Z2349,Z3569⟩,⟨(R u7 Z714 7),(R u63 Z1572 63),Z2548,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3957 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,(R u101 Z1932 101),(R u116 Z2892 116)⟩,⟨⟨(R u71 Z370 71),Z4032,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),Z2223,Z3324⟩,⟨⟨(R u28 Z552 28),Z4109,(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2374,Z3656⟩,⟨Z761,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2620 u59 59),Z3876⟩⟩,⟨⟨⟨Z162,(R Z3977 u60 60),Z162,Z162⟩,Z952,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z446,Z4051,Z446,Z446⟩,Z1182,Z2265,Z3403⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,(R Z1389 u92 92),(R (R Z2433 u107 107) u127 127),Z3716⟩,⟨Z797,Z1726,(R u116 Z2690 116),Z3901⟩⟩,⟨⟨⟨Z287,(R Z3995 u56 56),Z287,Z287⟩,(R u116 Z1009 116),Z2060,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z476,Z4069,Z476,Z476⟩,Z1222,(R u101 Z2317 101),Z3486⟩,⟨⟨Z659,Z4156,Z659,Z659⟩,Z1447,(R Z2484 u128 128),Z3775⟩,⟨(R u65 Z840 65),(R Z1817 u107 107),(R u101 Z2742 101),Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,(R u101 Z1898 101),Z2797⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4019,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,(R Z2164 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u43 Z509 43),Z4094,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u121 Z1268 121),Z2359,Z3585⟩,⟨Z728,Z1584,(R (R Z2565 u52 52) u58 58),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z912,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z398 1),Z4037,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1148 7),(R u43 Z2228 43),Z3337⟩,⟨⟨Z574,Z4114,Z574,Z574⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2378,Z3665⟩,⟨Z773,Z1659,(R u116 Z2678 116),Z3880⟩⟩,⟨⟨⟨Z182,Z3982,Z182,Z182⟩,Z964,Z2024,(R u121 Z2944 121)⟩,⟨⟨Z452,Z4055,Z452,Z452⟩,Z1194,Z2269,Z3425⟩,⟨⟨Z606,Z4135,Z606,Z606⟩,Z1393,(R Z2456 u64 64),Z3722⟩,⟨Z802,Z1731,(R u116 Z2694 116),Z3905⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4000,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,Z1226,Z2332,Z3503⟩,⟨⟨Z682,(R (R Z4162 u56 56) u60 60),Z682,Z682⟩,(R Z1495 u94 94),Z2488,Z3782⟩,⟨(R u65 Z849 65),(R Z1839 u52 52),Z2760,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3948,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1905,Z2804⟩,⟨⟨Z360,Z4023,Z360,Z360⟩,Z1109,(R Z2169 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z522,(R Z4098 u60 60),Z522,Z522⟩,(R u121 Z1276 121),Z2366,Z3596⟩,⟨(R u71 Z740 71),(R Z1603 u127 127),(R u116 Z2580 116),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4041,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1163 71),Z2236,Z3351⟩,⟨⟨Z583,Z4120,Z583,Z583⟩,(R u28 Z1349 28),Z2382,Z3675⟩,⟨Z779,(R u37 (R u1 Z1678 1) 37),(R u116 Z2682 116),Z3884⟩⟩,⟨⟨⟨Z188,Z3986,Z188,Z188⟩,Z973,Z2051,(R u121 Z3040 121)⟩,⟨⟨Z458,Z4060,Z458,Z458⟩,Z1209,Z2276,Z3449⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,(R u28 Z1399 28),(R Z2460 u64 64),Z3746⟩,⟨Z806,Z1755,(R u37 Z2703 37),Z3909⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4004,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1041,(R u121 Z2100 121),(R Z3155 u127 127)⟩,⟨⟨Z484,Z4079,Z484,Z484⟩,Z1231,Z2339,Z3515⟩,⟨Z700,Z1553,(R u57 Z2499 57),Z3787⟩,⟨Z864,(R u116 Z1863 116),(R Z2776 u56 56),Z3929⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
