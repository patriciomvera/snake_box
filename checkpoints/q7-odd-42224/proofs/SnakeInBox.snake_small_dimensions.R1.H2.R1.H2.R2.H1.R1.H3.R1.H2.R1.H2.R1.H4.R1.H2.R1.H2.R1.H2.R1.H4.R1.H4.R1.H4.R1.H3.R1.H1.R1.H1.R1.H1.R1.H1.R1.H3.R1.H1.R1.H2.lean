import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2364930 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1597575) (lf 548869) (lf 548869)) (lf 29140078338083) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 385031) (lf 11543371820) (lf 385031) (lf 385031)) (lf 11068532859376786292748) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 7822122132367603810436) (lf 131954281152576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465886920854) (lf 53332555816989) (lf 3211535)) (node (node (lf 8117288054694580748428) (lf 17047486560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1441187619047669792) (lf 15504007331) (lf 3424597))) (node (node (node (lf 2483101701) (lf 16912449543) (lf 2483101701) (lf 2483101701)) (lf 15369412773) (lf 1925315) (lf 139104396091627)) (node (node (lf 10805715085) (lf 12080242740) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 121510599237829) (lf 17114816699)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 1126004372998013082) (lf 139103053766813) (lf 3490077)) (node (lf 12819095707) (lf 1728707) (lf 1062977070778040516) (lf 3424613))) (node (node (node (lf 319495) (lf 14362542104) (lf 319495) (lf 319495)) (lf 11208532105) (lf 15906480269) (lf 8855504637150434525356)) (node (node (lf 945840594210685075) (lf 1695926) (lf 945840594210685075) (lf 945840594210685075)) (lf 132503030849709) (lf 999917878962077846) (lf 140204578824415)) (node (node (lf 32437539397651) (lf 14228774996) (lf 32437539397651) (lf 32437539397651)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3506485)) (node (lf 53330676293649) (lf 125907571875973) (lf 1071984270166999206) (lf 3375481))) (node (node (node (lf 13490069641) (lf 13892812828) (lf 13490069641) (lf 13490069641)) (lf 32438613270563) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 99516071190675) (lf 123157785346106) (lf 99516071190675) (lf 99516071190675)) (lf 169328549208100) (lf 6241869851) (lf 3293443)) (node (node (lf 51129237069845) (lf 123159530176596) (lf 51129237069845) (lf 51129237069845)) (lf 140200686117039) (lf 1585320401323032608) (lf 3195205)) (node (lf 123708011454609) (lf 57729259970569) (lf 132506789388489) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 14227767303) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 8560262142083443753096) (lf 59930565189677)) (node (node (lf 1187975) (lf 123156845821996) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 100615582834835) (lf 1597519) (lf 100615582834835) (lf 100615582834835)) (lf 3825639449) (lf 53332555767837) (lf 3391763)) (node (node (lf 8117414157133615890572) (lf 17047519332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691421873) (lf 59930430971941) (lf 3490139))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 5436448781) (lf 139104127639725)) (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 990910679573217428) (lf 2072701)) (node (node (lf 10330428900450345598984) (lf 2080835) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139100906021045) (lf 139103322218701) (lf 3178789)) (node (lf 14966841503) (lf 55531042054213) (lf 1062975421309026468) (lf 3309929))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 15637733513) (lf 778319) (lf 1957999)) (node (node (lf 46731190509587) (lf 15302312036) (lf 46731190509587) (lf 46731190509587)) (lf 12953460909) (lf 119311441764505) (lf 140204511707358)) (node (node (lf 102815008792731) (lf 15034081376) (lf 102815008792731) (lf 102815008792731)) (lf 9298010295745849426076) (lf 140202833862875) (lf 3211583)) (node (lf 106113677910169) (lf 8412670172896167502018) (lf 1908841) (lf 3473785))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129204361732267) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 117110136283283) (lf 138550948364346) (lf 117110136283283) (lf 117110136283283)) (lf 1387139475112755220) (lf 14832853203) (lf 3449251)) (node (node (lf 10478164982626875817996) (lf 138552693194836) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 140200551866551) (lf 123710025113761) (lf 3342663)) (node (lf 8265006124671624741008) (lf 12101532530700077023240) (lf 7315742763) (lf 10470088732)))) (node (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (lf 15369281699) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 1433735) (lf 138550008840236) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 186923151433748) (lf 860217)) (node (node (lf 118209782161559) (lf 1753155) (lf 118209782161559) (lf 118209782161559)) (lf 172627486793754) (lf 68725718556749) (lf 3277079)) (node (node (lf 2080595991) (lf 138554572243056) (lf 2080595991) (lf 2080595991)) (lf 106115624304816) (lf 1603340847951945764) (lf 3408225))) (node (node (node (lf 10000375941) (lf 102264782405656) (lf 10000375941) (lf 10000375941)) (lf 15503515811) (lf 14027432133) (lf 139104396091597)) (node (node (lf 14027202705) (lf 138550545711156) (lf 14027202705) (lf 14027202705)) (lf 35737416622125) (lf 122610110881991) (lf 208915598770268)) (node (node (lf 119307280507029) (lf 14362935368) (lf 119307280507029) (lf 119307280507029)) (lf 106115557138605) (lf 121510330736797) (lf 3522861)) (node (lf 35736342749209) (lf 55531042021381) (lf 128108608643239) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 98966515908636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96768164659336) (lf 1827023) (lf 132507192090799)) (node (node (lf 46731190542357) (lf 2080950) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 120409073901723) (lf 1884367) (lf 120409073901723) (lf 120409073901723)) (lf 1432179320012783646) (lf 140202699612375) (lf 3375425)) (node (lf 106113677893785) (lf 1630279) (lf 7584161865) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 17046929436) (lf 112710479126669) (lf 112710479126669)) (lf 1053937981860438178) (lf 123709085524113) (lf 13577312605488510795824)) (node (node (lf 99516071190661) (lf 109964048269376) (lf 99516071190661) (lf 99516071190661)) (lf 12148048020) (lf 16846151899) (lf 3178761)) (node (node (lf 121506572230797) (lf 1884374) (lf 121506572230797) (lf 121506572230797)) (lf 140200551833759) (lf 1013431976714764448) (lf 3490121)) (node (lf 11208532131) (lf 110514274869385) (lf 16846266603) (lf 12080701492)))) (node (node (node (node (lf 1597603) (lf 1884167) (lf 1597603) (lf 1597603)) (lf 12148121765) (lf 1925325) (lf 59930162339885)) (node (node (lf 1140957193) (lf 105565196386356) (lf 1140957193) (lf 1140957193)) (lf 3288719403) (lf 121510599237843) (lf 16980599003)) (node (node (lf 6715326495144419672198) (lf 15301640259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855787295844155546) (lf 139103322218715) (lf 3490073)) (node (lf 10805829783) (lf 565315) (lf 130307497681093) (lf 3514795))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 14832738501) (lf 139104127590573)) (node (node (lf 1234000593027235859) (lf 1491011) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446929) (lf 122609976533143) (lf 139105000063164)) (node (node (lf 972861642219094152) (lf 131954818023496) (lf 972861642219094152) (lf 972861642219094152)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3375413)) (node (lf 35736342732817) (lf 125907840344261) (lf 131407143526599) (lf 3482023))) (node (node (node (lf 110511187370117) (lf 10469531676) (lf 110511187370117) (lf 110511187370117)) (lf 127555161342088) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 46731190509573) (lf 12482895930) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607889) (lf 1008925627905638600) (lf 3195139)) (node (node (lf 981886983952629915) (lf 16913129596) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200686117051) (lf 1843297) (lf 3506497)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 15638257893) (lf 3441021))) (node (node (node (lf 918828892453707908) (lf 105564659515436) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055131661) (lf 8265082710607389065360) (lf 132507192107185)) (node (node (lf 117108525670533) (lf 14362869824) (lf 117108525670533) (lf 117108525670533)) (lf 104465886920854) (lf 9224371956933029675162) (lf 3178765)) (node (node (lf 103914386137229) (lf 125359358771296) (lf 103914386137229) (lf 103914386137229)) (lf 1581121) (lf 15504023779) (lf 3293515)) (node (lf 15235080355) (lf 119311039013061) (lf 16040943787) (lf 12483354682))))) (node (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (lf 55528357404707) (lf 8560226109437932765320) (lf 62129722712165)) (node (node (lf 647199) (lf 13892943916) (lf 647199) (lf 647199)) (lf 11068532857727317475340) (lf 14698602707) (lf 1085498367919390896)) (node (node (lf 7822230220957683957892) (lf 138551351017536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465886920854) (lf 68725718605909) (lf 3244303)) (node (node (lf 8117414157133615939732) (lf 15436906596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1441187619047604256) (lf 15772442787) (lf 3473749))) (node (node (node (lf 4630585349) (lf 16912539772) (lf 4630585349) (lf 4630585349)) (lf 15369281669) (lf 1925339) (lf 132507057873069)) (node (node (lf 11879456909) (lf 13893009460) (lf 11879456909) (lf 11879456909)) (lf 11745452199) (lf 119311307415701) (lf 16846250171)) (node (node (lf 18143619751945) (lf 16107724912) (lf 18143619751945) (lf 18143619751945)) (lf 106115557187765) (lf 123709890928845) (lf 3522845)) (node (lf 14966579355) (lf 1859779) (lf 1062977070778040484) (lf 3457381))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 15637733541) (lf 8707854109071898083468) (lf 9298240007368015970476)) (node (node (lf 1220629) (lf 14228570196) (lf 1220629) (lf 1220629)) (lf 12953460911) (lf 999917328870719638) (lf 140204578824383)) (node (node (lf 50031738724379) (lf 1753167) (lf 50031738724379) (lf 50031738724379)) (lf 139100905906333) (lf 1826911) (lf 3522869)) (node (lf 88521357631641) (lf 125908377247941) (lf 1044962122311188646) (lf 3408249))) (node (node (node (lf 13490135177) (lf 116558702215196) (lf 13490135177) (lf 13490135177)) (lf 58827831877675) (lf 101553901350691461298487312) (lf 9372022478413690945710)) (node (node (lf 117108257235091) (lf 125356808634426) (lf 117108257235091) (lf 117108257235091)) (lf 169328549208084) (lf 6376087579) (lf 3326211)) (node (node (lf 51129237020685) (lf 125358553464916) (lf 51129237020685) (lf 51129237020685)) (lf 140200686117023) (lf 123710025212121) (lf 3227973)) (node (lf 7084274890716363292816) (lf 57729796874249) (lf 16175145189) (lf 10200743943)))) (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 10773348923200854310916) (lf 647245) (lf 68726792478765)) (node (node (lf 1302673) (lf 125355869110316) (lf 1302673) (lf 1302673)) (lf 130304812884109) (lf 1744981) (lf 2056403)) (node (node (lf 118207768879251) (lf 1695939) (lf 118207768879251) (lf 118207768879251)) (lf 4362543129) (lf 68725987057741) (lf 3162391)) (node (node (lf 1302559) (lf 16108011632) (lf 1302559) (lf 1302559)) (lf 106115691421857) (lf 57731139018789) (lf 3277151))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 6241755205) (lf 139104396091621)) (node (node (lf 14026940553) (lf 125356405981236) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 972894631594852500) (lf 208915598770268)) (node (node (lf 10330428900450345582600) (lf 2080963) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916399599773) (lf 123709890863261) (lf 3309863)) (node (lf 8191210140627843104918) (lf 46734143692805) (lf 1062977070777794724) (lf 3359083))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 11879620745) (lf 909391) (lf 1648379043718479918)) (node (node (lf 46732801122323) (lf 1884342) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 123709622509769) (lf 140204511707326)) (node (node (lf 102814874558611) (lf 15301640271) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 140202833862871) (lf 3277119)) (node (lf 123705863954585) (lf 7822338331541218279556) (lf 7584161893) (lf 3506553))) (node (node (node (lf 95117487743109) (lf 15436316700) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 123709085556881) (lf 62129454063665)) (node (node (lf 86321931657349) (lf 17047175226) (lf 86321931657349) (lf 86321931657349)) (lf 103915996881045) (lf 16846135515) (lf 3482023)) (node (node (lf 10478164982626875768844) (lf 17047388244) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 140200551866543) (lf 123709890961617) (lf 3408201)) (node (lf 1335331) (lf 12101532530700077006856) (lf 1630363545496281130) (lf 11543085063)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 1695949) (lf 68727060930605)) (node (node (lf 1433759) (lf 17047060524) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 186922681532436) (lf 25233784888)) (node (node (lf 100615985488019) (lf 1753283) (lf 100615985488019) (lf 100615985488019)) (lf 172627285327898) (lf 51132995575837) (lf 3375385)) (node (node (lf 4228112411) (lf 17047617648) (lf 4228112411) (lf 4228112411)) (lf 106115624304800) (lf 1603338648727093284) (lf 3440993))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 12282355879) (lf 14832771277) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 17047126068) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 122610110881943) (lf 208915598770268)) (node (node (lf 88520954912905) (lf 123158724870216) (lf 88520954912905) (lf 88520954912905)) (lf 106115557138589) (lf 139103053717661) (lf 3178801)) (node (lf 53330676293663) (lf 97926090784102505085681668) (lf 131407277777095) (lf 3408241))) (node (node (node (lf 9740205138888510980100) (lf 12215091228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127555161342116) (lf 1958095) (lf 140203907735783)) (node (node (lf 29138736029701) (lf 105565599039546) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 123709622493337) (lf 1148555359906676926)) (node (node (lf 120409073868947) (lf 16107044943) (lf 120409073868947) (lf 120409073868947)) (lf 106115691405495) (lf 140202699579551) (lf 3408193)) (node (lf 123705863938201) (lf 1468216364241534982) (lf 1621357445551784008) (lf 3375485))) (node (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064430763) (lf 132505178546321) (lf 13577312605488242360368)) (node (node (lf 117108257235077) (lf 12885549120) (lf 117108257235077) (lf 117108257235077)) (lf 103366241058964) (lf 14967070875) (lf 3211529)) (node (node (lf 121508719730843) (lf 16107880560) (lf 121508719730843) (lf 121508719730843)) (lf 7084410014100092207262) (lf 1013431976714698912) (lf 3162443)) (node (lf 11476967587) (lf 119311039013063) (lf 15906726059) (lf 1490951)))) (node (node (node (node (lf 873787397950718084) (lf 1884295) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185285) (lf 1794255) (lf 68726792233005)) (node (node (lf 3288473609) (lf 12080144436) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 119311307530437) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 15302418532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126004373065261226) (lf 123709890977949) (lf 3522841)) (node (lf 12819112095) (lf 581699) (lf 125909316706469) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 10201194520) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 15906480325) (lf 130307497500845)) (node (node (lf 10134659219) (lf 1597622) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126800) (lf 999917878962176198) (lf 139104999932092)) (node (node (lf 972865490711134344) (lf 138551887888456) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472861) (lf 9298167940976811344028) (lf 3391797)) (node (lf 53330676293661) (lf 112713432342661) (lf 131407143526567) (lf 3506545))) (node (node (node (lf 13490004101) (lf 13087506460) (lf 13490004101) (lf 13490004101)) (lf 127555161325704) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 13893058618) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497320592) (lf 1008925627905540248) (lf 3227907)) (node (node (lf 981886983952621714) (lf 2080847) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691372719) (lf 1585320401457348688) (lf 3522881)) (node (lf 106113677861009) (lf 8486466157489704943750) (lf 132506789404873) (lf 3473789))) (node (node (node (lf 253969) (lf 11543273516) (lf 253969) (lf 253969)) (lf 59926403964965) (lf 8855378520966094717072) (lf 132507057856721)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 12752183462) (lf 1810525) (lf 3195149)) (node (node (lf 121508719730837) (lf 15436873824) (lf 121508719730837) (lf 121508719730837)) (lf 35738356162593) (lf 15772459235) (lf 3342667)) (node (lf 15235113123) (lf 128107668906181) (lf 15772442795) (lf 12885426183))))) (node (node (node (node (node (lf 548883) (lf 1105999) (lf 548883) (lf 548883)) (lf 55528894275619) (lf 8560262138234951729288) (lf 68727060930667)) (node (node (lf 647215) (lf 116559775957036) (lf 647215) (lf 647215)) (lf 103915728511147) (lf 14430134419) (lf 1085498367650955440)) (node (node (lf 1237015) (lf 17047224384) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 53332555767885) (lf 3260687)) (node (node (lf 8117414157133615939724) (lf 131956697071716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11806208975238511067168) (lf 8634112179769926238370) (lf 3490133))) (node (node (node (lf 2483134469) (lf 2080775) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 1053962173398220994) (lf 139104127639781)) (node (node (lf 14026940557) (lf 116560312827956) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 121510330671253) (lf 16846119099)) (node (node (lf 84626873552489231146975240) (lf 16912449603) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 103916399665325) (lf 139103322218709) (lf 3359011)) (node (lf 12819095703) (lf 1613893) (lf 8707908163813707907236) (lf 3506533))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (lf 11879637129) (lf 663631) (lf 9298226494919463764140)) (node (node (lf 29138736029715) (lf 1753270) (lf 29138736029715) (lf 29138736029715)) (lf 16174686383) (lf 123709622509781) (lf 140204578693311)) (node (node (lf 10404368998033204142098) (lf 1753295) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7084401006900703232156) (lf 1576312102422429726) (lf 3359035)) (node (lf 106113677910173) (lf 117111747289221) (lf 1071984270166769830) (lf 3424633))) (node (node (node (lf 7379382255801213173892) (lf 14362574876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736874783114616866) (lf 123709085556937) (lf 1974385)) (node (node (lf 99516339626131) (lf 15436562490) (lf 99516339626131) (lf 99516339626131)) (lf 1387139475112755220) (lf 1558297154291458074) (lf 3350935)) (node (node (lf 10477894764999764770828) (lf 15436775508) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 105015911309487) (lf 123710025212113) (lf 3342661)) (node (lf 8264866511433774596240) (lf 12101532530700077023300) (lf 15638241481) (lf 10201653272)))) (node (node (node (node (lf 1335429) (lf 1753095) (lf 1335429) (lf 1335429)) (lf 11611185315) (lf 745551) (lf 68727060930661)) (node (node (lf 1433745) (lf 15436447788) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 51132995510293) (lf 1859795)) (node (node (lf 100615985504407) (lf 14227767363) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 53332555702301) (lf 3211543)) (node (node (lf 2214846491) (lf 16913318012) (lf 2214846491) (lf 2214846491)) (lf 106115557105825) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 161631296610310) (lf 5167947789) (lf 132507057823949)) (node (node (lf 11879587985) (lf 15436513332) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 990909030104334484) (lf 25502392428)) (node (node (lf 88520954929301) (lf 13422420040) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021037) (lf 139103322218653) (lf 3326247)) (node (lf 1318945) (lf 55530236715013) (lf 131407277777123) (lf 3309933))) (node (node (node (lf 1122313) (lf 17046896664) (lf 1122313) (lf 1122313)) (lf 15637815461) (lf 1712335) (lf 132507192090855)) (node (node (lf 15944596496389) (lf 16107618416) (lf 15944596496389) (lf 15944596496389)) (lf 16174686381) (lf 123709622509721) (lf 140204511576254)) (node (node (lf 120407060603027) (lf 15302516836) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244527) (lf 123710025162911) (lf 3326271)) (node (lf 123708011454623) (lf 8412634141899923931268) (lf 62129454227529) (lf 3539321))) (node (node (node (lf 112709673787525) (lf 131951865233436) (lf 112709673787525) (lf 112709673787525)) (lf 129205167038635) (lf 132505178579089) (lf 13577312605488510992464)) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (lf 12617949348) (lf 14832853147) (lf 3514795)) (node (node (lf 103914654638235) (lf 15034138720) (lf 103914654638235) (lf 103914654638235)) (lf 140200551866527) (lf 123709890896033) (lf 3424585)) (node (lf 2885984291) (lf 114912455614661) (lf 16040960235) (lf 11543830572)))) (node (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 1679555) (lf 68726792429645)) (node (node (lf 927837191354318982) (lf 12215287860) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 1531274456545656852) (lf 17114833147)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559979) (lf 68725718556701) (lf 3408153)) (node (node (lf 4228112407) (lf 17047715964) (lf 4228112407) (lf 4228112407)) (lf 106115624206496) (lf 1603340847750348836) (lf 3473761))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 15906513101) (lf 132507057627309)) (node (node (lf 1812111379) (lf 12483739706) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 720660063086346376) (lf 125357748158536) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472885) (lf 139103053652125) (lf 3309873)) (node (lf 35736342732825) (lf 97926681079912863791333380) (lf 131407277777063) (lf 3441009))) (node (node (node (lf 9731907717) (lf 102265050841116) (lf 9731907717) (lf 9731907717)) (lf 1044931881714614408) (lf 1712209) (lf 132507192058031)) (node (node (lf 46730922074117) (lf 13087752250) (lf 46730922074117) (lf 46730922074117)) (lf 16174817457) (lf 119311307448473) (lf 3162371)) (node (node (lf 837756402579759250) (lf 16107823216) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3440961)) (node (lf 106113677893777) (lf 127008023060679) (lf 132506789404901) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 12215222316) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064422562) (lf 132506252353681) (lf 13577312604388730732592)) (node (node (lf 117110136316053) (lf 13893107776) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 14698569883) (lf 3227913)) (node (node (lf 103914654638229) (lf 16913186940) (lf 103914654638229) (lf 103914654638229)) (lf 9371810785588751483038) (lf 1013431976446263456) (lf 3195211)) (node (lf 15235063971) (lf 128107132035271) (lf 16040943843) (lf 1491079)))) (node (node (node (node (lf 872488965) (lf 16107044871) (lf 872488965) (lf 872488965)) (lf 15369347237) (lf 1925327) (lf 110016382146554406048989228)) (node (node (lf 5435957257) (lf 13087703092) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 121510330785941) (lf 17114816747)) (node (node (lf 7896026205551489900678) (lf 1884227) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1126004373065261210) (lf 139103053766869) (lf 3195163)) (node (lf 14966595743) (lf 1614019) (lf 130307766132933) (lf 3375461))) (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 13758931085) (lf 139104127393965)) (node (node (lf 10403094675) (lf 13423263816) (lf 10403094675) (lf 10403094675)) (lf 11879702701) (lf 999917878962176150) (lf 1139548160517701820)) (node (node (lf 972865490711117960) (lf 17047289928) (lf 972865490711117960) (lf 972865490711117960)) (lf 103915996946589) (lf 9298167940976811278492) (lf 3424565)) (node (lf 35736342700049) (lf 125908377215173) (lf 127008828350631) (lf 3539313))) (node (node (node (lf 10268844169) (lf 109961632350236) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 46732801122309) (lf 116560715481146) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 1794139) (lf 3252619)) (node (node (lf 1286173) (lf 2080975) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 1585320401457348640) (lf 3547567)) (node (lf 123705863905425) (lf 1646665) (lf 16175145191) (lf 3506557))) (node (node (node (lf 647185) (lf 13087637548) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 14430150867) (lf 1085498367919587536)) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (lf 12752183446) (lf 53332555817045) (lf 3326221)) (node (node (lf 121508719730829) (lf 131956428636256) (lf 121508719730829) (lf 121508719730829)) (lf 11806208975238511067168) (lf 15369789603) (lf 3178833)) (node (lf 1017906985415508131) (lf 119310502109321) (lf 16846250155) (lf 12886007872))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695879) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 8560262142083443769480) (lf 68726792478821)) (node (node (lf 9961593105864873607174) (lf 14362705964) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304812916909) (lf 14698569875) (lf 1085497268139327664)) (node (node (lf 1252017190627065862) (lf 13423370312) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 4362543157) (lf 68725987057749) (lf 3326223)) (node (node (lf 8117414155484147122316) (lf 138553766936676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1441187618644951072) (lf 59930430971973) (lf 3539285))) (node (node (node (lf 4630683653) (lf 2080903) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 5436448837) (lf 130307900350637)) (node (node (lf 10805715081) (lf 14362771508) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 990910679573217476) (lf 9372081034554964132026)) (node (node (lf 10330428900450345598996) (lf 16913031292) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916399665309) (lf 123709890928797) (lf 3424547)) (node (lf 14966579351) (lf 55530505183301) (lf 1044961022799544484) (lf 3539301))) (node (node (node (lf 1237127) (lf 15436283928) (lf 1237127) (lf 1237127)) (lf 15637815463) (lf 647239) (lf 9298240007367613317292)) (node (node (lf 46730922074131) (lf 15033876576) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 119311441764553) (lf 140203773386943)) (node (node (lf 87421711769747) (lf 15033172047) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401632412) (lf 123710025195735) (lf 3391803)) (node (lf 123705863954589) (lf 125908377182341) (lf 1071983720075411622) (lf 3449251))) (node (node (node (lf 9887797112474236461060) (lf 123155772080156) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816082665643) (lf 132505178579145) (lf 62129722695729)) (node (node (lf 117108525670547) (lf 131953878499386) (lf 117108525670547) (lf 117108525670547)) (lf 169328347742228) (lf 14967087323) (lf 3416479)) (node (node (lf 10478164982626875818004) (lf 131955623329876) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015911309471) (lf 123710025212065) (lf 3227975)) (node (lf 8265006124671624773776) (lf 12101532526851584983048) (lf 16175145161) (lf 10469212167)))) (node (node (node (node (lf 1597573) (lf 1753223) (lf 1597573) (lf 1597573)) (lf 12148056227) (lf 876623) (lf 62129722662957)) (node (node (lf 1302663) (lf 131952938975276) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 186923151433796) (lf 16779067602)) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (lf 172627486793770) (lf 68725987057693) (lf 3227927)) (node (node (lf 4228128799) (lf 2080998) (lf 4228128799) (lf 4228128799)) (lf 869299194305052832) (lf 1603340847951945796) (lf 3342687))) (node (node (node (lf 13221568645) (lf 12215058456) (lf 13221568645) (lf 13221568645)) (lf 12282290339) (lf 7315628109) (lf 132507057823917)) (node (node (lf 14027071633) (lf 131953475846196) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 990910679573102740) (lf 25502392412)) (node (node (lf 84122774184073) (lf 116561655005256) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021021) (lf 139103053717709) (lf 3326251)) (node (lf 35736342749213) (lf 55531042086981) (lf 128108608643271) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 94568469331996) (lf 40133852274697) (lf 40133852274697)) (lf 15637717129) (lf 1695943) (lf 140203907735787)) (node (node (lf 29139004497941) (lf 16912924796) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 119311441666201) (lf 1148555359906676926)) (node (node (lf 120409073885339) (lf 1884239) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244511) (lf 140202833862815) (lf 3350935)) (node (lf 88521223381137) (lf 8412670172895966150788) (lf 7047258185) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 837765199746654370) (lf 132506252353737) (lf 13577312605488510992432)) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (lf 12617949332) (lf 14967070931) (lf 3547567)) (node (node (lf 103914386186381) (lf 15302574180) (lf 103914386186381) (lf 103914386186381)) (lf 140200551833775) (lf 1013431976714764496) (lf 3457353)) (node (lf 1306066984232058915) (lf 119310502125765) (lf 15906726115) (lf 12080021511)))) (node (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 1794253) (lf 68726792429613)) (node (node (lf 1187857) (lf 102266661453876) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 16980599019)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (lf 138001528627387) (lf 123709890978005) (lf 3424537)) (node (lf 6375858207) (lf 106115489988768) (lf 13134568226422339960868) (lf 3490145))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 15503646887) (lf 14027432077) (lf 139104127590605)) (node (node (lf 1812127763) (lf 12886392896) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 118211661586583) (lf 139105000063196)) (node (node (lf 972865490711134356) (lf 15436677192) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557073053) (lf 9298167940976811344076) (lf 3326257)) (node (lf 53328528777241) (lf 117111747322053) (lf 128108608413863) (lf 3457393))) (node (node (node (lf 10268778629) (lf 105563585773596) (lf 10268778629) (lf 10268778629)) (lf 127554490237064) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 16174686353) (lf 123709622395033) (lf 3187075)) (node (node (lf 981871590655615122) (lf 16912449615) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405471) (lf 9371954918371161129118) (lf 3473729)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 128108608659657) (lf 3416479))) (node (node (node (lf 774704907479523460) (lf 102266124582956) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 8855446076609906966728) (lf 132507192107217)) (node (node (lf 99516339626117) (lf 116561118134336) (lf 99516339626117) (lf 99516339626117)) (lf 105015642742935) (lf 16846119067) (lf 3326217)) (node (node (lf 121508719763613) (lf 2080982) (lf 121508719763613) (lf 121508719763613)) (lf 9371810785588483047582) (lf 1013430876934635680) (lf 3244363)) (node (lf 11476983971) (lf 119310502125705) (lf 16846282987) (lf 12482723847)))) (node (node (node (node (lf 1409359877) (lf 16107233392) (lf 1409359877) (lf 1409359877)) (lf 12148056197) (lf 1794243) (lf 132507057873125)) (node (node (lf 5436219409) (lf 109963242962996) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 117112149942421) (lf 17114816731)) (node (node (lf 7896026205551422750854) (lf 1884355) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126003273486385306) (lf 121510733455517) (lf 3391773)) (node (lf 10671579287) (lf 1630403) (lf 128108474179749) (lf 3391845))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 11879637157) (lf 15906611405) (lf 9298240007368016167084)) (node (node (lf 10403111059) (lf 1491023) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 1269787) (lf 14227767375) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 9298154428528259072156) (lf 3473717)) (node (lf 53330676293657) (lf 117111478853765) (lf 1071984270166999238) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 10469629980) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 86321931657363) (lf 14362820666) (lf 86321931657363) (lf 86321931657363)) (lf 31339638464533) (lf 6376104027) (lf 3260675)) (node (node (lf 18143888236565) (lf 14363033684) (lf 18143888236565) (lf 18143888236565)) (lf 140200686117047) (lf 1585320401457250336) (lf 3178821)) (node (lf 123708011454617) (lf 57729796874309) (lf 15638257865) (lf 3539325))) (node (node (node (lf 253959) (lf 109962706092076) (lf 253959) (lf 253959)) (lf 11068532859376786292772) (lf 14698586323) (lf 1085498367919587504)) (node (node (lf 6641530511650192507012) (lf 15436611648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282282134) (lf 68725987057755) (lf 3162383)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1441187619047669808) (lf 15772475619) (lf 3391829)) (node (lf 1351717) (lf 8560262142083443769540) (lf 9224444023324234498218) (lf 548871))))))
set_option maxRecDepth 524288 in
private def p2364930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba43ec86b0964315e42ec8b2096bf2cd41118b5e96bb0c2c5ae4b5f84ae168c2d3843b005e0f2a506c1cb14192d76468884d16b7044417f49c78d7e1ae434b89c696b315e41ea85d70b852d5e2ec825296ab1ab45a9c9ef06fd2d463cf8590969f2b2435c843915952d360df8a3f947e1ab259ec51d16792d2e21f85f308492d260ed82d307292d1e19182ec968b021c1a887050f621d2a5a1c9b50d592d061118256966f1a2c59b4b3f8786129a59ec47f09592cee19a86ba967315e41de85d70b4d2cde25386970d320f0c2124b3584460f1c2d34b338ca626b42df86c90a960f5a598c10f09792cbe3298685058e0d8c2a786d0965b19342bf85be9657151c594c48309752c9e0868094964b06b41c04b2388fe129a590c2110b452c7e1628094963b187c2bd85a0962f2c7458b886c963b1a4c2e485cb0ba221a4435885d0af221944298b1987aa08dc2e14b178d262c5c58c885c963703cc255405980b20efc2024b198b9221c4435886510a6194c1ea82370b892c5e34985c90b9e21a4435857910e2214c58ac653046e1702589c6890d952c464e78b1095431a545504b11876e129a163c2d9058e0252587c47301291dce05682a101291b5e36b877308212c361ed85df07ad2c2e3e387d8961306840aa4ac98d7e1aec310863115912c1e1ea8a990d1a170a04ec3e7013a0f92582c0d705c52c0e34985cf13112c062c98aff93ae0b8257ec657058a1a1257dc6af13de0e0a57cc7d915ef1f1c3c04aeb8dda1e1424a4ae185922b821b3c267012a05241b3831c84cf099c5754af589f612b2579c3bd0b412bc61ea84c295df15f42d147758eea1042576c22105e52b3e1a08ace95d70d9418d47218dda1c82574c3870ea61b9c573c77f09252b961b5836d01292b8e2a586cc95c308341284adf8d1612f256ec26b063d2b6e07783578a6611f4254435586aa0d5a56cc2bd01292b5e19786ba95ab0da417e4ad38d1a12a2568c0e505dd2b3e17782ed01ca26a2566c4650aed2b2e34b8ac98d321092563c533158b0cec35d4ac386c20d8c04a4ac184b207c412d4abf86a60bf255eca6f0e752aee509849295730b1412c4ab7843a096a55ac33914d52ace2bc85a0956318e42d1471f8fae1c7a557c5790b4d2ab631585a295570b343198686955315bc2bb819d03c52a9e10c82cd04b52a9621d84390d6d2a8e11b82569543194c3654a9f8d2a1ada51aca350e752a7607082f095371a841904a9987aa12fa54bc7c50dd21d541c34a358dce28d254ac6170d592a4e117801a95230cc41764a8f8f721f6a546c3bd0b4d2a2e11782fe94f729ec3d14a8986be1b2a543c01b073a0e7c202435786ae0252542c7a30f721e0a541c23306b60c02540c29f14ff066c04a4a7d858608cc12c4a7b85ce1bac39f47238dde1c8a53cc77f0fae1eca53bc2c3012929d63eb879e94e7096c12c81f1045529c610782ec94df1b9c3c8856094db11fc25447938ac21ba43c94a6b8d721afc34b89ce8e3b0f542e1470d8e1a1f4438e4a6981d22952533c33505dd299607082ee946f158451b877e94c7298c16482cd1201298e43c82d5111d2986164821904a1297e10e85e504a929764d9875294b71354071813894b327243e1490f921e006a52bc80b1282025252ac4810181294e3e387a091ab23543fc801a94a3134c07a84ae949f135c0ef813a949b179411082568e171f3c38541a38b061a3a0abc1a302ad292e04384110e021f443ba4a4985f60bfc0d2811a948f0e942554a458a4e12a2521c5330d75290629284a8947f27bc1c34a3d8aba28ee3ac87978f321e5a51cc55d0faa28de3eb8790946b1d4c1c34a3388fa12fa518c9ed0f6528be07482ee945b14240dd855c94570bb417780e9135128a63e387c4944f15e42ec85c0944b11f425e4a238a56146c2124a2185c6287e3778742943b11f425d4a1b8e7628663eb8714942f18043564a158d5e1f64374873d0f020b842c5848e942727e43a04a1181c612042544a0f8a2a1aba506c1dd0129282e02681289413021c02986ff0f9e1bc2503c0fb05e51c1e03782968dcb021c3728706940b143c2ae4a03840e0b82500c2cd04a527fe0e681e1012927f616a8252847b0d8c16a809500ba08f24e5c9cb092127ee4dc87d893f31bb43c249f7837e27ca4fac9ef070127ce1c089f18d5e27be3a989ed8fae1f524f5c22105e127a623a857293c30bfc4f0825093cf121c34749e583fe094a4f1c2210bc60b5c12d80ab0d0d278608489a893bf0e044eec7c513b71f1c3aa46dd800e021c36c87d10e011b6e00386dd0db527662c889d78e7e27563dc87a293a71f0c373873b05c5274624184c28eb71bbc3ad49cf8a3a14bc21249cd86be0da41a249cb8ea627263eb877e938f14642948424938b022c04683729387001c20886db0f7e1dda4e0c0c305e126fe29286b6937b0cd435c49bb884614fa11ec25904b607c411e49b98dd21cf24dbc47505ae1a12371c0070dca1b8a4dac7d50fae1f0a4d9c7d70e7526c6166867e8e67021c15d86ff0f9e1cca4d7c21905d926b634e869f084926ae0eb81c7012926a6107821f0035269e2ee89a5846e09624d1c3a9091d1086210801a9343148429a84248a1b11642868560933f0ef4253499d9306172c4c5499b9192172c4664999856e0dfa4cbc2ed05de0384078820f0035) (q (ReplayFast.packedGroup 6 0x1a6c34584ad01861e7c2e485cb0b9e264c49e86311592119c2218aab0d0e05e416a83448f3f1a540988b6f10991bae34a8131109a257434b892b048e25ac4e78acb0d161a2431b83c30b4229ac25685a90b92030c1758b6f116504c634a895d0d2e24ac123896b139e2b2c3758989078604c446846eb8d2a24ac4ae8acb048e25ac4e0890514f6224c57f893d0d2e273c4cb879f1166081c3758b7b12ed04c634584a7026212b253dc63d15691bae34582e10e7e1bac3d1859312ee0e9426484a693831a5434b892b12ba2b2c3cf88b315fe24f4220824712d6273c4cb83071382030c4e949c1904e24ac34584ad078a1a4c3e286e90eaa0e041a588d105f60bf45d58b728f3f1a54123896b0d16257434b892b139e03d44e044418d2a257434b892b048e25ac4e78acb035a1104426879f13022b3c43881bb120a29ec4598335163303d41774a7b8d2a11044268aff127a265c53d4aff8d2a091c4b584d5162129ee34a892b12ba2b2c123896b0d2e273c0d68441109a1e7c4c08b1901862b3c43881bb120a1a2c4688131094e10ec5358339112629ec59b898894f7081c53d8afe8263209c49580f301c6006c0988a8a95ff0e9421d843115fd2c6634a824712d611044268697125625744e7868b13812bfe2cb860f131e264c2ee8b74959f1a54495895d048e25ac34b89cf0882213434580ef138312a42648976935303ec17749978d2a091c4b5892b12ba2b2c2e7899707862622220c6950d2e1a6434d892b12ba2b2c123896b139e11044c081ad0dda26862628976888306b44ae892b036e06fc438890513420cec1c98441030a06840c480bd02b51cee39d874705c60b8406781ff040e2dda4cbc6951256257456586890b9217442e78993131218c42d046ed8d161bb23cfc68b09a61bb62bb8431094d11861a582fb11a1093e23080870efa1f3c37f424d8eb60e0a123c6951256257456586ed049a24f412782471311093e31b822115fd091e127869513522414126893d0dda209c495879f03fe2ea44268997055e23444e08acf10e206d41be82471631265e5d4824f0f3e07fc34a8997175a23425d7c7170dd21d545d04bad8d2a093449e86ed0916209c49582ff159e0bc412880bb00b604024cbc695132e23425d4c24f0f3e07fc34a89a9049a24f437688271256018c17880e101e2006c5d48251175708c44c74ba98d2a234434d8695045e0bfc17d810d053e0dd23cfc695049a24f43cf85c916311e7e34a824d127a1e7c4c985e716312e9611b82fa96332c644bb4b9f83762a5e54b86928f3f1a5437686930f861b9c3cf85910c1e224c4f0c33f135d26a634a88d10dda0cd434a82ef1256209c17689a9017627825aec22105d9093634a892b12ba2b2c12689890c6e2d743764b658baa168a5aec6890442168c2ec898e95cf116c2b04a378b262a1424949c193821bb2126c24d0dda1a54495895d104e263c4688977046e0bfc17d8115022e2d92127c6951256209c376824f120a0cd417782ed135202ec46889e185fe265e11b898e849f1bb434a882712560c2c42688d1049e0bc407880e10036263c4bb823116b9093e34a88271256265c567869b0d321a2c17589a902120bf406081a102b109361d486ed0d2a209c4958ae7173e0cd44828a370dce1f0c5d2824f049a090c5d3830b109a27844684ba78b921a4a5d2c3a915ce0bc43764a378dda172451b8ba383fe0bc23bbc77708212e860da8380973f2b9c17786ec95cf1a54376882712562b9c4d4824301760bfc4684ae78dda2b9c37387c305da17243768695066a24144c788d112ee08dc5ae869295cf030c5734b9784ba0c3a51bc79f0b25286651b8b968eff28643bf4b7791262ddc4384b9d837e049a5b5c0bf16d52e6e284849097330ea42494b978752125a4d0c9a106761afa5cac1bf07012e4e10e85a29723041417e4b8f8b962e361038b808ddb1bb434a89771632177c4c74b198d12263c58c88d095ff1a2457f4b85827e06b40c24aff8bca168a376c695131e1a543768aff11652e0e0ff82e496ef0d0c5bb4aff8d2a24f4495869712ba26844bb8b7b11a22e0c2e48aff0bb22e125c5c07503112e0e34a89771256257456588270d122e0c2e789890c6e168c11b82110446006c5c4c11505fd2e1e06b849297071a54495869712ba26844bb8b7b15fe2e0c5c2c98907522c04103889306861afa5c1c69512ee2dec34485a303fe2e061708b7f8e761b9c3e1869295ff1a54495895d1596180431b863d1312224c1d4820715fe163a376c69511661bb44384b7d82220bf25bdc69512ba209c49586990d160c2418388d1109a24140888a8305fe0bf411b835d012a076c02e813b099a133c2ab83d909851bb634a8977131e23443768309109a2de611b8b5a8ddb1a544c7897701b624ac4ae8acb0d120b8c4e9873b0e82172437386ed0f861e1424884930a120e944c08b790c6e16825bcc5c913122c0c2e5893d1326119c26583d507fd2dde03a8187052a04fc12e831296eb0b543434b738212006a588c6951256257456586970d162c42018c3bb0062110a5b8c22f05f52dbe18489d393a61a4a5b6c3c30b5109d615181f704e92dae0cf815a96d31a4c09387cb16cf1e6438c49db8782169a1bec2ff05f604141a5812706fa276c38b4b659352095c129829f015202525b1c73d16c3) (ReplayFast.packedGroup 6 0x114c22686848d9f0b541ca835f105d1a465f2853b03aa07140e887e5107a0b5404a8bd706c2195c3168537135a139c367438f849213ec354848b0a762f2c1c7869105aa20bc1af839502ee0e42348c4fb0d22205c4a68bd511911a46103861717b21acc2a0c7d90f8e1e843488590871f20cc47e82070c2e1acc3ec88b70f8e1e842c887fd11ea17242e788ff11e208dc0318259177a0b1404a837105f50926354848b04ee13ec2a082491202184c35987d90f8e1e841c788fd040e2f6a1c7c6130d661f643e38781091e23fc1d285790bb21682124c6a9091609dc2a08be509f62f2c12488490c261acc3ec87c70f021e841c7882f06be2f6c4228b510bb2211a5edc5cb0b212d463f2848f074a16ac108822300360bf408a88409617211c5e78838871f1f643e3878103fe081c16f88450b9216ac1d2848e84931aa424582770a8213ec12481ff071e2c2c1af8b510b5610e429b842308361a7c27386d3174a197c15082ab04a52c2e5858b518b920b7c3574b0b871e07fc2d583a517d9252658587c4871f081c0ff85b50d660b7c1c7899a85bf1f643e387810faa1f5c3e1869305be12421c7c9850b9226742e88237126a018c12b42499292122c124838e8b6b185c3098984871f16d427d86af0fbe1d743a182e701860e3a2dac4fb119a266c464861316c61acc5a882e70fb21f5c06187c70f661e845f0424989f625245ec86a9091614ec5f282490fea233430986b30faa1f643eb87c70f661e8446585790b6a0844111801b01be1a445f042498d52122c29d81d104ee15045f2835f17b616d42be82fd05f6011c0888109003603ac5f785ab04920744075813d0bca13625f7c02f17dd2f6e354848b17ca0bf417d8047021207c45ed4be5882a107c29b45b58d52122c13b85410b6a10e42d445b58d52122c13b85410a6e108c20d869f09ce168c2da8be497df0f0426c813c97db23343098beb8d662fa63ec8be78f8e1e042474be58bb2232a2dac35f05f61b4c15585b50cbd150621f8643084614da1c7c35f0d5214ec0e8838f0a8204445f1cba512e115065418301026a012411b805d12a202521c7c35f03a204341808541026a09140b9838e97c31aa429d81d1117623043fa88cd119623143098591119217642bc8bdd17be02541b1810f0a8204d40b98063071e22f4157845b0ce92f7e11a865d0b812f76169805d026a096c560810b17b7088c00d4bd9978a0b824a4cbcb11f625244214bd7812a195c33f86830bc210cc23c49499292204c5ea88c68a8306ac09b81350aa6018c26c453b8a82105c29d4bd586be2d245e9c2fb046602545e8c10d05f92d0602d8b40979f08dc5ac4bcd8af22ed25e5c0d717930c2417184fb01ae284a5e3c2e3178b1cf4585cb0b0d5d2f0e082854309792f062fc8270977f0834135828c977b0b5c030825897770dc41b7809505ae073c02e813505ee096236ac7cf0daa001a3b1c7bf0ec52ee60318258976f1f143e387b48deb1efc37a4bb58ca616fa5d9c5810d1d2dbe1828b6e94df29bc3ea4bb185c6284e5098490975b14cc5d5c4ad095e11f426d4ba98a1e1aba5bdc23706011dee3bd841096ef033c38c4b758bda1a125b9c6010d792dbe06b871982561c643cc8b378e820b8a588c0cf05c52bfe23e84c709512be628e84f8959f149c26884ae88bb11741f44a7f85fe0bf41548a7e9597016c49e4ac98b962ad63068b430d252a3e17c824105e129ee1a583028f27116c34987930f8929ae19982f4945707fc1284a1b8dd616424e7c32705d9271e03184049383141c24842e9860a0ba24d0c3a90b1d265e19e82ec8f47116c1f5479f89221e143cc87dd0d5d1cee082854309851c6e358871795f21242380c6ad146219d2167c22f14910afe16782bf01291bbe375858e8ddb1aac375ca8f0f45110630686ac878b1f1c38b41318b962dfc17240318d2a257434b892b048e25ac4e78031130204c44c489a1166d04c634a80311302257434b892b048e25ac4e7868b0262268425441318d2a091c4b580c30dd62c4409883c5127a22cc4268309132e274a1e2c69500622604098895d0d2e24ac123896b139e2b2c413869b0d161a2422089930c6211a44e3833506820cfc37584a709521bb455483c501d20bac04680ad003609cc343868303fa16d433146eb8d2a091c4b5803113422602220c6951256091c4b58827088228aa230c6ef0e35110e15b844288831a54098884d08820cd419f890511260adc2e5844386162a5a0bcc701010d01de50d812a80631a544ae86971256091c4b589cf15961a2c375898902f222cc23085c90b96173c4c9893d0c622b241db846706820cfc256844300621a1c16b807688c31a540bc88b31256091c4b5882708c228aa374c30b0dcf0adc5cf44618d2a209c495824712d605e4459868b12ba1a5c4e786e7095a03f4074801b026221342208335120a0c2c34987c50dd22eac3aa846107011b9e34a817911661bac098884d0882091c4b5892b12ba2b2c34b83b7087610c449e8a6b066a0d0419f890510e2224c1858b9f16060abc15b87c513261ba434386830eaa17741c08663055611820bcc6950dd62624098884d12ba1a5c495824712d6273c565869b11d60c240bc83b7087624f44cb879f01861cec37387c3160505e616e86950dd626244ae86971256091c4b589cf1596))) (q (q (ReplayFast.packedGroup 6 0x744145841300d60d72145c011008e00240228103026901ae1af86a90916074420986910a7613ec16e806b0516106c3ef875d0e86264c438893d01b6174416f82e6851701741ad835f08ea269c1cb8bbb0cc60a2c341429186122f1a0d5c17110ae036c5e48833083a125a0b8c47702e20b240d54269934a02520d5c33703b20e5a0b8c49704d205c411e81ab14c505c624b817104d30c2420e883282e305c448081ab892e13ec35787d50fae1f0c564869311fa174447f88f9179e23c20bec6a304da0c6a0b8c9ad08ee23d44778a23092e13ec311817102fa1abc3ef875d0e860b840ff82910bf217f4365890482e313ec5e288f511de288c31187fd05c60b8406b81ff10660a5c14781d300de05c413485f9012a04340d585650d0526b623b88f511de288c24b84fb06962f7448089ad065605f446986af0fa61f7c3f0875d0e8a1d0c18782e104ba07fc148862716672b2447e49ad869623d447787fd0a3613ec4d68601169624142b6806f051a07fc5994bdd869623d44778a2309f6188c4d6832b02fa1abc46987d30fbe1f843ae87450e860c3c170825d03fe0a424d6c8f511de13ec5fc88d30d5e1f4c3ef87e10eba1d143a1830f05c209740ff828e88ef11dc1648477066e122c35489ad06122f7460487e497bb11dc19b8bdd092d26b623b8497135a011c024882706be0c025eec3910d52122c19b8bf106ba07541cb4a158ca617124d6c497135a11da4ddc35f130126b64d68337072126b619b86a909162fc45f284fb06ba07540378bc717b2030c0ff817f052e0a342768b4a934b011c02482f88f03035c50982e488ef1aa42458bf1092e13ec3fe87810d5e1f543eb8791142a0c2441988ff046e11dc15e82cb012a043417f4477846e1aa433288fb0ffa241417d8be517e226ec27d836f0ada01bc0e78bbb08aa10cc2ad8537135a11dc2a184230d92197c2ef89a4942b13ec35787d50fae1f0c24586a9178e1a4c06b85c90ba223e447f883317ba23c23c0c90512021ff4354848b17e22f9424b823d09f61e04184883314c626ec4d388fe8f031abc3ec87c70f021f543eb87c317b21a4c0ff85c9142a123c47e83a50c5e16aa24bc23d092e21d2606c6a3158317b4365458b80ba04d224bc4fb092e30046064497958213ec24586a9116e074445e86af0fbe1f643ae87c70e861e04609885301b60b9c24b81ff05be162c1d285c90ba2303c4644c13866e0b241cb4bf9944609b4351829306562fe2607c5ab0c5e2332605c6530cfd2b0645b8c0b1826300427d8ac1181e07644294c1389161aa40e88ac0982319643654ac1918a234445d87f511822b02607c0db178d293e228844d0ae914fe35787d50fbe1f5c3ae87c30e862c5c06d82e2883713ec35744138826106c29f406b89ae0744238805f016601bc0358a4f027a02ec0814c0b9816300427d8c0d905e035c5e34c0b847a21d460588b68e0b1ec43824c0b85921aa4245853b066e1aa42458c0983a20e5a589c65316262ed2603c43f0a6d301627584ed06392fc6209841b0a6d09261248bf0980713ec5e34c01861220ba1e7c39d079d2ffe2ed86530d092b062658ac097fb159c0f089ff1586195c3684bfb809a101a56fc54b09962b7c3664bf982e20c7a5b0c10b09791f165b087c497ef087455745a5843a15e42d24bf591a2263c5bc897697e708cc17d4bf18d0a1a1c21f85ed08492fbe1a9834883a307440ef853a847b08f45e58be1131d2fb62e8893697c321344bb8b7911a12f7626783d517aa14dc5ebc4e909ce12ea5eac43908660ffa5b1c047008a293a1aec35d06b60252560c54b0aea10cc2388ac096672d8c1704b2f8092012c2e2483d8ca617542bc85c1176a01241cf844f165e11a459945638d161b22124c39d073e0ffa11ec249179609dc35482dd047a158c41b88330fca20f41af8bd50d9a1a844d682fb0a5608cc1a489ff07252f562b3854f072a242e1698a768ac710740ef835f16920e5416a82c316a215942b1890a96a31b4436684530bee0bec11b865e952708dc17f49bb80ba015c2b682fd05f60424549456d86de0dc404a456b88e215d220ec8f916f223fa11ec23d04922f2c20e882f116e09dc35482dd118a15ac2b689bb05a601745a48397027a0d640bd8348937710cc2b6844d137611ec1618063149e011c0878094883b2f2c417823d049209dc45b81df083a0b4c161890b0ac61fd446082770d520b7456183930da22d44295851b17aa197c2fb86cc97ab1b4432c8bd1917610925a8c3490d421b32485c57508a2153c04a8047008a04ea20ec6a905ba077c1ca839706b20d240be8bbb118226ea11ec249179609dc35482dd116e0b545a8882f03be0e541cb8359069214ac0be8bbb1376114c20e890b0d0608f43224bbb80ba02ca5a8c2d50d520b7422684750ada11a42b289bb106e1f94560c9ad15861b324ddc395072e0d641b08363069202540bd8b508d2310644dd438f8c3e0b162bd85a284932f2c24586a90a762f94124838f0d2220cc45b87fd11ea0b142f187fd11ea2f441b783711776025407580df00ba2b0400d4bd1974a23fa162c2d7058a0254367c37117a11a46354848b17ca14ec34886cf047b0b541cb817b02fa08f45a8c047008a04d211ec2d50bc61e841ca836306be0d8404a823d17ba01742bc8bb5027a02cc1f983d68f43) (ReplayFast.packedGroup 6 0x184628886110d55309622284490ab5308e222844b0cd930862bc85d70b45307e44087eb10f6292a40ac94b123220545254c1d899615c260dc4830d1d30660da8442982f0d7c1c9495986be0bea4a0c9590032003c00b87b68e5325043944c158c561ada609c6970d3223ba487c955121d303e477863112013026234857292ab18ac31b894d92aa006400780170035243e4c2894d0c620064007890e8fa31f4443c4c0383760e025fec0e501ee1ec201ec03f007a04a25fcc3350682215a5f8c33f0682213a5f7c76307692f963cb855e97bb0f4c2af4bd187420e8c3474bcb888a11242af442b892210ac2494bc983620d3c1c04bc58c721af25e0c22505e92ef6384873e9777180c2c84b9b89fa12425afc2ad0cc12d3e52e82e08e53003c39448f586821aea477c8f511dd28d652e837e90b7003c42d4923946a0b8a484c923097d1dae53a876a9147228c4844b4b8bda197a54dc2fb05fe0694526c0bb023528960df81b510cd24ae4608bd0924f272448d4923822e155c25d491f8f2e1eea48dc0d11735141627e85050ef5245e22a85728e0715e438187090cea19cc30086490b4216fc1d2891387a20f920fac1f50d1d21f6007887c91ab003c46a490f802e1dd2484c019002e003c3cc48ef8032005c00787a08fa31aec34c86bf0c7a18a447a88ef00321f42109c21305d9241e07b818891df1aec35f86970d3218f4007415b83120614072815a91ab005c00c876e91770f542df889d8d1a12ea393c7270ea521f600c801711a9216e00c80170ef11ca600c8728906f150c3664817856e19d2409c5a70b4610ec1e5480f8cb216fa405ca251189201e34584a890070acc3028a4a8e0f0cac38348018cb215fc2ff41d184d6074400c47fd8af61a3a3f6c36915351fa621f843b09591f961b486a106351f8602a80b28faf1a2c255415382a6107a394c0170f8d18561ce84ac84171b5436d87290eee185410547d1802e1e823e7c30716010d9e19583668037207c00d47b990261ee23dbc8230f6d1ec63f287b08f571fd43d547a18ffa1e823ccc7f10f311f1e405890e8f1b203c3c6478990361e223bcc7e90ef11dd640b87748ee3209c3b8476f8fda1dba3b6c8030ed91efe34c8a4c8ee7113c3b94425900e10923a7c8050e9d0e7e025839e87b7113c1ed43d7889e0f5a1ecc44f07b1010e223839b00851096400842480330064212400f801e109200bc0170849006e491801a8f73245c00d47b7924e006a3d8c83700351eae45d801a8f4323bc00d4799913a006a3c6c91300351e2648f801a8ef3216c00d47759236006a3b8c92b00351dbe43e801a8edb241c00d474f9212006a20fc41f00350e7e1cf801a87430e8400d4415882a006a1cec39d00350e8e1d1801a8e9b1d3c3a647378e9e1cda397c74f0e5d1cb63a7872c8dfb1d3c37e46f78e9e1bda208c78d0821001e3c680068dbf1ec436f470f8f7e1c3a3b3c7bf0ecd1d863e887748db31f4436c475d8fa21d8237dc7d10df5021e3e780868e631d7439846ff8f8e1bfa3a3c7c70ed902e63eb80b88e4f1f5c3a344e58f321392392c7990ee11c263dc87b68e071ee43b745eb8fc217aa0f7c7e103dd17ae3d585ea89cb1e2427244118ef210420f7c72503dd1bfe39381ee81731c2405c40878dfe021a370c703010d001e37080068dbf1b7c00342498f420922586c00f16bd1e4e2e8879295f30e745a74a09807a2822557c5e7177916962ec85a4949b11fc57c405989aa01623b9c39f1619192e18382e08a8b018c526422d8896192a020c04104590ed61cc83b487a711242a243b387320eca029c03d00a5014601e80508087010c1e94463888a118a083c03f020d11ee229877287970e741e54065808a0192226c44d08f511e622684788237011c08d411f808e047a08cc04702310476023811c8cbf114c32f455788a2155a244c3a109110f261ce83c8879b0e741e6466188a619822c2c3a30b091556228855487b70e7c1ed43d7873e0f5a1ecc39f07b111de1538bc085f30be423b8aae95b311c404a4aaf9446145406d879e950322f42e888cc9447214c438835f174a21aa4e3c54b0ae126b61af83948fab0f542df478587aa271a382c705010d1d162ec8aae8e8715e42d146d98db2001a39ec0d70a0e2ec2331c05504a114fe02e8ae08a77150c369447788ee0be224bc7e10e8911de19b8396883b02b4540441385962b621adc6890b810be616888330612035c17189d30e7a1d042e487c70f3223fc3ec87850d5a2e1c30083a50b0e169447e42df822a0bf2168c41d116d0b062a5846f099615ba148c2d10582025211ec26b06350746351831a83572d64478406b847a01ac0d581d11055091602b813a835708f424b806b10f206ac42780db0489074611e849700d621e40e8829110f2220c3f682d317a50a4644187ed05a60d720e8c1ab109e036c27d848b0d520b740e88291105507460e8839517de0e5a0d5c1ab179620aa122c309180506ae0b8848b0d5207441ca839302f61fb444186a90916074416982c3012a043409a824505f105c61af889280d7125c0b881ab059201aa145c11705f901ae03582df0d52122c29d84fb06b60a2c1ca856717e62d421adc06b05be1aa424584130a7613ec1ca828b134a2ff216fc35f09f60a2e42683090a7d01ae354848b03a20e5416e848b0d52)) (q (ReplayFast.packedGroup 6 0x34fc2bd8d558a62147c0074d53895612a41d284fb0ddb1bb42c74d51895612a421c83cc8093011c02482fe9a9f0d2c5b84d4d972e07f26a5c45b1a8d352607282f09a8f06dc2878a6e85b7094c67f82da9a8b08cc1b782fa9a87094c01682589a8317d43474d3f966a03e434684ac9a7b120405d84ac9a7718042d04d398c261ab2681c0bf1a0534de68b82fb04b201841ae4d358446096a621c1bb0a12310a699c20f043e1dc2694c0f71a5134c65d2898c9a33034468c4d2f924e1d4a696c69b06520c72695c8530682349a694c21f05e9349e4298ad105da0bbc1078c46955b08845564d2591f20adc4434d2391ee0adc4424d2191fe0adc446471b8c1a1c6a68fc3d50809347625484a701d20e7268dc7d91529344e689891a9a33145438d4d17808a012412c4d1581a2145430b871a9a272bdc3ec8ca89a230d8432b86ca9887310c2ae4d0f82261ec2686c45308a21b22685c09515860e540ce86cc9a1327b454a4d0786660bb2682c2b711991b764f68a0e86f7018412d41ed83820dec18781ed05321b72681c19f023529062628a409a03152434f86cc805f00bc1e74cff84a602a412b4cfd81b6033c41f4cfb8376143c51c4cf9860a0e0267bc579044608441cf85c287ef0fdc1eb4cf586d20d1a430c9b305c1216e430885a99e713ec5d84cf18bbe0f542e24cef854a0aa40fe4c1b8d3e306a2b1c44f08a2114c2b184c299db085c1764ceb884a005c00c83a1073e1e342a584c30976133408c4ce980323392243c487017a13e2673c017001e03fa672c017001e10945e846078c0e1ab2671c5cb13a5338616982c306ba0254086830091a704442648a3280ef01dc46988b511ca23ac5bfc35f1749286e2878309019e2f1a46bca1b15291fe634a8cc515420b1c1b08b0e8ebb19741b086ca80ef239403b88dd11ae0c1c2ef80db1762237c45a88eb0a120f5411b88e10b86132c2a5889c80ef235c47280770eba20c203bc07711ca235c2ef81ff060e033c0da8a5d070e0abc38c88b5009a08dc12a4077860e192c5bf864b13721d543a08b6711ae0c1c3fb88d90ff2338441881b507020e1c09380770536065404d8b4499c31d744724cdd821a04ea3aec4d511be1d7445a47f98b96239c47285c911ae236c3fc80c3019e20c426a806319ba22d266fc13d033204e266ec23704b204f409c8199163d336614d85610aba027c0cb86e091af235c2e788e519ba033c66c4cdd860e274a66dc381020a29ea66cc83119af237c5bc88b499ab17745da4cd3840a1b6a668c2070575333e2ea8ab2972707545c94ccd8c9a15fc3ea4c3d8c9a15fc2e04bff846e17442e58c3c9727071404a462f8af218bc5c94b0f97fe33145874ccb86be0e4c1c88ca108f533260d68b68979b17545e6475d87aa1d72663c54b0d91331632986c903521b2a661c5e70d0929be53786b29983182c3564cbf837e0e1a65ec1bf070e1d4c4f68ca8938327244e04cbb89fe142c3b04cb985c632943574cb783fe169a65ac54b097613043458485023206943664cb3837e32c6283855c995f03ec5224cad94ea163a36cc0c701aa1b62655c33d140d1dae2c7876b07c932a628386ae994f13fc35742e98d5e1ab421784ff0eed01de18280cf036a01dc1744ca5818613ec2544ca382f21b6406282e29943066417e4c658c261aca610c579184216840ff83a518c9181630286ac9007200c3564a3994721aba3c3c787143e2c1264fc1b71409310e6218790993b1e4464dc9ed0d5d26864f686ac8dd71ab437589a09933106c2544c9781ea0bc264ac4bf0976069c05d8118992728ec2af4c9188b6157a647c2b9070d31c61c28c710ce1323623e84a699170f44644c04d07d1321e02682af04a132162bf868e8f371474254424d849a1e6a52eca5d05c5320e307866e988727242484a1988b603440db8509143129de6418c4306ba071453b839099070754640c2d3072d31fe156865e950b163c542848e8eff06d4248877f024d247e284845b0376247a63ec33516b931ee23e868e95f318ac35c8af90d12168248fc561123e19d263ccc71070d31de2bc85c298eb00c460a4c738bc62ab2081c13b0272073c0814b6f837e2dba638c7090ead31be06887178a2a1c5c5074c6b85520aac36542a3854631aa010c0d3004204ac38a89b313920b940148b86804300840118c6498db052c18e4c6b83ee09c258fc2d7163d31a610c832505d9319e01a810098cb2aec1724bc396ce1e5c0938bc30ab9318e0cc811898c311bc2044c5f894e31762548c5b806e0f3262cc52308d215da56cc5710aee153c56c4c578a2e15242b84b278fae10e4403423b86ba0bec17e823b164d1d760888a328de70ecc3ae86f298ab0ef462885a698a7152c50e4c518d1a12aa518c6ad146219b24fdc6ad13f60b82627c33305dd313625886d09897140c5f486ae9893213c568876e987f21ac07b8c3e988f214c07b87aa988b04542428a9898870d741c949f78a0e27da620c93307aa25b261fc86b01ca1e2261ec8e316b2235a0c6c34f031a0e0261dc0f701ca1f1a0c6c18d062130e6327869d0d9130de07280f70e9d30d63f38859149530762a58c1c986704fc0c14c318b0208e42e047ad844e2a4230ec61d08221eb2617c1bd070d30b6436833d111d30ae433833d111130a61af82fc984f219c07280f70f71) (ReplayFast.packedGroup 6 0x37e60cb8c909bcb07fc6f24df78c9218045184a17942e16826fac14d09f137ce15b8cbe9be3194c2e04b9d960a26e43aa874116ce035c0df8b6f173a00841c081c1070e37be0ca829b14111a46025854b15c61b24348856c9bdb1a744a04deb8a5e23ba6f4c52518b5324e3428455192528863568d530fbe030c5104cb9936632e2649c1bf19260e026f3c56109be0f4a6f2c6010b45378e344821d0b46180431d85f10d5a36343ef84eb143e2c14171896b0186201a6f0c5fd03f93606293844f88fa1c3218cc44f06310a56227829483a3113c0e84d0b889e342a69bc44f1a6d242e227890a95f3113c57c43ad889e0eb2670c44f19c135f62278d7c99cf113c6734ceb889e33aa674c44f19d134fe2278d809a3f113c69f4a77889e29da587c44f161d2e4e2278b928ff3113c3fc423b889e08ea58fc44f163d003e227800e802f113c00b42bf889e0afa00cc44f00310d76227835c883b113c20e456d889e15b2572c44f15c92b0e2278ac297a7113c5e94269889e09a2148c44f052129fe2278a7e858f113c1634a0d889e28324ffc44f13fd0d9e2278366812b113c04a49ab889e26aa4ecc9d905c12efe2838bbe8777016c1dd8d1e99cb113c6028ce49bbf33345ab4ddd8c0e08141054ddb81ae0c145ce4dd9805612ba6ebc5d91b9d375625380370951316e25384a9154a316a6e9c8c91ba31e1c6c24dcf8af2333458682569b9b02ac058825897872dcc2c74b3797862cda6e5c011001203fa386c4c7133d051605b81450e1a041a5bbc1b516ed34ee1d28d3a969f2d3c1c34dc9910a2f144b14dc792de18e44434dc592d221bc298851f1281370e299851d0a5e216a484c5810d1a0f542638a99143a242402384e7199d0b963e189c90f9a287c06b8b8705ca32de1d28cb69b83277c3494d0d868234326dfc1bf0885323e1028ca2838307046474dbd843e2faa65cc9ed19712c961a58b24830f03dc039818684cb099418946dd8dba1f0a686c0ed05dd319e24083a097d703c417a4bbf875218345f54b6d82120bfa56ec4fb0305257619482ee92a306b42b9459f895a12a42cf803907f60f324a2c5071291230610c82f48ac703ec6274453866a0bb463382ee88a303b4627444f889e1144229895d12a223044a286d11a1a158c34482f70b8d104e15a8a4a87eb0c2c1bf431f8d1a130a18cc5350a42006214acd6b06ca0252144c45b0cd909ae4b180d71089074618f832b002609ac0e88319177e107410683f5052a05241444319865609ac0e8841306310c7e1958add04d6074400c8413063d0a2621f818483a32b74195807505120742209c14907eb004c2098bbe86ef0fd42e083da86ab085431d8b6c851309ac0098add065601d4037801906aa2b942c1831f0d4606841b3837719de0ab414485fe9b771a546dcc6b9087e1aea6dbc6bb0d6e18e41a24db58a3a14bc4954db38902039c6d184ac95bb0cac0a786a515b936c606384908f8b1f143494d2782ba349a6d4c52d048e1aea6d3c8c11b4e07543fa8da9158623426d7cad10f55080666082010db60ba26d6c685086a19fa6d5c3d9098536a66d387f5118207141638390936b26d454a4d1b9372346a6d3c2d5072d369610f87aa9acb185c6b2431f8d460c7a6d1c5310a3e24aa6d0c6a5029e0c726cfc5210d753676310892a9b37152c5b0c48516c136663828711020d365e6b582fb03fa0a941ba46a797a2108420f86a69aff1bdc3b44d798a9613342b84d5595a229c469487b69a1712a46aa8d5099ef00c428e86b6962318043198591040e224a348c08d0d211dfe068877e94830c24588487d88fa2902323c6a10d3a1a7c43e463f8c7e106432348038572200a610c5d718411a46025869099b334346854ad9979633621d3c399074d293e5278ad8999f1a346bf4c358baa18ba5a0c85f186929fe0248a7e961b2d045864ccd8bb233da167c013059d32861b88ca08cc70b2c33146798cf235e25b2c57916c930ee2ed8ccc97fb18ac667495581f630ea46dc0ed17f92356312895490031a74400480f8afe203a441c88311a921f646d887c87ef012c1fb477380961dca1edc04b07b50f6602583d882970cac0c4818300e6052c3b84d8d92ba003c6c64d958666362a57cc33515f11dfe28a877e87570eac3714a1381b6142450982e69b2703c46c8c21f05e1047e66f811e9b1f143c35943ad8a2e148c00c4209875a08242c94d8d92ba006400b87709b172b445388d290ee11a4632f83d908e215d42b781d70d21362611b8c769b0f0b4c1bd4d8581ae2e621a9c35305f5198e10d86629a6f34dc16982c31b012d062f28b409a6f08dc2ef8d369b0703e4073879898ef176463b4a7d94fa08cc1618d83005a094a524c04914910f5e02583d69b0702340328a7c9b030d74145809484af33fc032825686cb08cc1b282fa9aff129c254803701760e8a6bec33b14ed35ee18488949af30a1c2f686429aef160411885c09aeb0ca45384d738a0e1abc3ec8af713450b3e00a82ce95f70abc57d4d71890a04542614d6f8c0e0ba26b6c21f01fa0bc21d3c3a7075a270a6b5c2ff034a0bea6b4c0370795359e33f8685086a02bc23c4d6587521bb26b1c4890d1d35860d38a4c9abf214c19b88749abb146c27c4d5b89020bc46acc20f043e0e82537c50f037629ba6abc6d305ee130a69fcb35078e)))) (q (q (ReplayFast.packedGroup 6 0xe04254834b09621b4a115ce030d920b5c2a886850cfe36b40558633001e08ac12a47398bba194c59788c512ea08dc34a8aa10b8a33141b783d7163e2c3a387c20102421c3c23e8739131a25ec4c58695037e29dc1ec893717da1cec3498793152e030c06980cf018a1f3427d8d2110d61d6c49a8baa94ef131c59b899d13a6030c067835710d51ce623e820102421ce4463897f12fa08dc34a8a771266174434989d30f9a1f0c06180cf143e29d443382e10a662eb41d2890912f2081c2c78b73111129de23e84c707aa177c7028a990976170c40785510b02333c52cc52f1c5d1ce61008121037e1ce446788cd0d2a223c45e85d10f261a4c4e98a97088613ec3e680c301a6033c062887517561d6c429893586862f141d287110701223e23e84c707aa177c64a84a9101e36d239cc1bf04021ce452c8a5f13a62a5c34980c301a6033c06287cd0f961d6c50f84610f2e0e04170803d111e0a6c0df8bcb124a26444c3893b05720814651488f94be1a4c3e58797037e223c27d85330ac221b422d885c911f080434a8a5f0d261f0c53a812117560e94388898510da081c2c78b73111d1c4614d81bf0d261f2c3cb8bcb0f9a118401e87c314ea0ae449a81970e0a1e2c38883d3020e137c0948ae7141124d6648855f126a19a42c74a5f8e5e26142e7893894b308dc23e84c707aa177c7028a990b86203c2c08ccf13ca033c38c4739846e080409085d90af22d642e0865913ca306c06180cf1c561c645d5473786d20c0a397c5d10b9624d238cc48b1b863712387c201024223144b6897112ea25cc11b81bf0d2a1c3c1eb893118ee17443c9896f0d26274c54b84fb0f86030c0678d25175629d44328343074a2f0a387c1bf12e2177c38780c3019e2194299871912de172c39e8693110e1f0c1a18a750d7a180431e86290b1e38c41d28b3c8e3315e41de8af3167a189431b8e308e1f06fc4b888c5046e274c52e87190b9637cc65f804d12de221c1578a5e828b06fc17187190e721d044dc804f092e2d9c3aa87d9024e32fc1c086ad0d5e2ea40ca829b085e13fc5a28a4b028a17a418942bb8d3a193c3694265898e11f43ec8c98800706fc17187390e8226e424b8b670eaa1f6465f83810d5a1abc5d48d6f0c0e0a6c217861709fe1c3c3bd872f0e6e1d3415d807b01360d440928107028a000c1324a418d3e38ac2d349e585c61d044dc8b670eaa336c093473b85c61d045b38797024e1cec64849098af21a3a39ec207056e2d3a38ec32f06390b962e889d284032344100898f046e25dc4138d37127a2e241bc812105ca26546eb89891606173c56487cd171a264c5318a1f0bba155e4f282e085cb25dc413898f11a2080469b893d024208dc5c48dd71312173c58187cd143e0b945208a7710e108064c0820113121c744b58557127a2c0c52c8d848aaf263c48289810402262438e896b0e7a265412389091326177406b897711a208dc41383d519e2170c32a868d0b022e0c57883030a8606a462183750aae21c41978d9e9707045c58f8b1181ae041408a8ddb17a21c5402d89b317060952484c0d719c51c764c08201131225dc4c788d1046e2c4456489930bba31cc49e89090e3931ce100898912b624a44128b030b9e3832588c995006226041008989120a06fc4bb898f11a2386c49e8b030b9e1f343e187cb143e29d43cb82e50d761ae427d8b1115ce264a172c9d305c2033c10388710686224a100c977131e234411b85d90af22d6449e820112d61cf44ca803105ca1a4c2e8899318e63916666862f890a1a3a100c98f0af2234411b85d90b8224140df897712b624a4412847d0d1e00c42fb89951bc60c0c1a582ad070219843a98a5d0c5e26cc4f680d3018a224c10082e09bc725dc23e898f0af2234411b8c770bb22cd43478031132a17042fb84b5022a378c1cf8ccd03fa169c1538e2b0d4a09ca721cbab0ece0e94720c04307c938fe29184c5075a003c00b839f1439387634e8e1c9c7b148c29384c51c56339c2554e3b802e006a71cc4c51c56323271bc4c51c0a2b8c1b089ff138e315c3fe852319d138d629184d1159938ce4bb898f0af231ea65ac3d519692a2670f8a890a962b8c364835f119615e432c8c1b12552a26462897106be2a2468086591c61387e2948e1e9c63003c00b80190f1938be00b800f00321ee2716ce2d13192bd634987c313da1f3450f868b05c61abc0618af49c5b25ec50d886a9c570f1c1e18e29884a389e00b8019073938963298a889c47005c00c8e21801e1e2270fc637153d387632c8a889c3711f4484868e9c3315f43474e17878618ec2d54e158ca6331a708c46f1c2133ce6798c749c271a542a5847d098a149443e84bd1baa1aec2b880bb02ea03fa708c6530bb619f2707c95f10c60f5429a8521101e1ca2706c9d30f86034c0628e0b93da21846698d6e9c131a843474e0780321db25e3c70d095613ec0618bc693f7175c2bc8b3915e607fc30089fa981f24043108c0e96e70d0c5b94b37837e131c23e83bd0e1a12ac27d80c3166d3816023804b097d380e2b686cd0d96154c32b80949c03261c4b48dd11275332e6658a889bff240c39e88f693b3081c4ec4a438062290a3c3c9610f0e25846c28978973b25842968862860b0c14497892d173a24e26fec34b0d9937ee0ca8128944318345104ca39946) (q (ReplayFast.packedGroup 6 0x1a5411b800305ba23dc4af8a57037e02241c0875514521a4c2e483050ca630f461885c10af208aa0c6c003116e0084461414f84022a8411b814f01ae008447c890113a6172c2e881ab11f90086582874113f22e1c4dc87550f2e2d9c06b81bf16de376c4e9838700422f2c1c083e1013637ba0a7c23704022a8400188f7029e1484442830513a6033c431834303190c164b3895f0b960c12290c1bf0006259c4af84430e7a0c162e8896316b20c120c6c00311ba06fc4b3823704020634182852110c6033c4f2418d837e000c404890d127e080434a87930ba213ec4e9869308862a5c6e480d30f821f3415c82b3092e1d6c50f818d191e0b82290c15d0d2a177c70786ba829f06fc00182011542259c404893f046e1a5418689e5019e218c197871d0fca053c29083050ba21a4c54b87cd0f960ae4159875b0f2e0e046488589832e2d12290c95f046e1a542ef83d519e2383c2e1880f0cba1af42c087290c7a09c2174c5c916d109ee2908535125504c606b8255162207fc480813111f9000e100800304f6232c4bd835f05d2260c2c4898d1c5a2b244c582d507220cdc4468d1b140516262c488ca85d309ec4bd8003119625c410081210b122634716858d05d2262c16a89ad0bc6345c53e8b9285d309ec1008003119625ec2c4898d12e2163449b894f123a04845f6845b0d26274c3e187cb018627b439286af0c0a13ec72182e88b130d7c34a8ac710d6033c0db82e30e822d9c217cb91024d0d5e31285a884f7000c100827b16fe231a13dc27b00060804090858914362dfc429835711922b2446685dd0ca6369c2178d5f117a173c5c643578bb215e41ab88bd0c3a1a4c2e885fd919a0b543298c0b1b5a187c2fe869f125517f62fe86c88c3b1f343e18a1f13da0b846f286ac8b1309ec0018201024213fc2c488cf11921a54563888f10a622f406785cf13a517f62a88ce88b1308045bf800289ff11f42bc8b7f119e1a543474357877611f426383d5077a3254255427b80060804105cb7f1189001e5648974800708041ab800311e623b43fd88fb11fe23e445b847d077623c400388fd0b9e1a4c5c687cd0f86287c53a89ed0412274c17086ad0d5e181c062820509fe082a132cac91201001e11b85d90af224242e0869d0d3e194c71589010ba22bd2001c3570d52080413d88cb103225ec48e894f1c5a25c40df847d0c3a262c00183d9126e051406180d3018a17a44c185e31a3e001c3c4822f0afa08440fe85a70d1e306c2fe8e2a800f11f46b885430aa228e427d84ad09c238aa001c1bf0c3a25c44a7891d103216344c180030186034c0628265137228a41708693040a162400386df0db61ab45a687350f161f7c3ee875b0f2e0e0414d8ad919a213fc03d809f17b918764b8894f123a206456489830b1a24dc5f687108b1b11f426383bd178d09ee1ab820102421b8c36085dd0ca609ec46387f3117222fc50d8853085e22f40a280c301a603142f4858d119117a62e786931c161f0a2c6c6530bba11f42bc8bcd1a3e170411887ab09c2368c6d984a91c5612c434f8df489c31a743fe442f88fa131c61d83d50faa32546d18ad284f7080436086530bba19943718357046e0eec2e08c3d0b8a15e41e8827b126625e42e78693171a1f343e187cb1112287c4f68725059a0b8435681ff0b1a095402683e684f711f40df8a1b13ca030c13d842f0d261f343e1875b19720e0425a8a7a885f286c0df847d0b9e217468584b506060d2c67c875313da21842c486ac84f711f44a5891910d2342c25a87370606238c1a58cf90ea21d4c24b89b313da0c4418782e10d5a1abc270827b0bd210bc30e46c186ae1b0446387f3117222fc46681bf159223244fd88bd0ba21c463498793152e1f343e187cb0a1613fc3ad89ed0f2e200c6fc83808d83080437183bb046e11f41ab86c112fa24cc56485d112f21a4c2ec857918ee24243e185c10d8632e425a83028d830eec23e81bf0d82297c4e98693152e030c06980c50f9a1f0c3e5875b143e11844f6879707020b8401e86ad0d5e2f2c13e84fb09fe12b41d28711130a24846ee46c1846e11f42ec857918ee24242e0869d0d3e1b0c4f28e2b0606030c25a87d6877708dc23e84c7188a0f542ef8cf11c0a12ec2e1880f0aa21b042c08bd10776003a371c357040223144a1891112da08dc50d886507c625bc56489730006177432980c3187a17142e083d70d1a0fbc28f85311c610fbe25483ef09590f8e4fd83d718ed0d5e10082dd07c623fc47c88b7120611f411b869512120d5c48085dd0ca630f45978c3104550d5e1f188ff11f211f410089030d2a242447e88fb0ff623b42e589d30d26030c06980cf018a1f343e58857143e1c94299835705c212b42638205074a23c4371845b0ed23902387c6750cda1644157864903fe1714645825487c70804387873b131a232c4bd897113ae24dc1f18c75153e260c31985cf171a22321f1c1bf09f614cc43580cf16ee274c17183e31579275e23e8695098e179c59b8e051306380c16b806108e62aac2048687111a0e94300820705c224d64eb85948e7708042ee8653165e1cec46388cf0d2a2a843648cc50696150c58f8c928e77080439c847d0bba194c59782dd046e30c461e8cf10b8217143448579045625fc4c3893b037e173c34989e50f9a030c067875b0e32) (ReplayFast.packedGroup 6 0x33cc27d865f0c4a1ada0a7c5e3099611bc2b784fb092a1ac41d286010b56318412586868113000c04488d1030623144618b050e8227e45c383a5029e23246c288bd0996177c1ea8b2b101e0ffc232892a829f02240c188c3160a1d044fc8b87074a26e43ec85d90af2053c50b88ce829f02240c188c3116e1764582874113f22e1c1d289b90eaa23440a78bfd06962fdc466899910e909962658cb4831b1a5436441838112234416e8121000623142a58e13098a202c4678a1d07aa060c0c688c9159223340d5c65306b506362ec85791b9e00540914183918a152c2628a1d07aa22f4405847d046216dc2de81231192173c0c68692824711f459a87ab01761a3c60d8b270d3a24aa044c003046e02240c181ab024623dc47c80d7160a152c3a0820113f223c46c288fd144e194c1728900824708dc00182650a9608042c686530bd2048c52f826a824708dc2ec857918ee0f440918967160a1d044dc89f90fb22e1c69d86ac824717642fb85d10d26274c3e687c30f961d6c50f89ed0e4a0b8435681ff0c0216ac1d283e707ca048c33483868bef24bc5828741137227e43ec8b870d5a0e9430086130b4a21fa2f4c93b12d2264406b82e48b1b000c132854b0402289c1ad8e010b1a09ae13589d31592035c4b3435b8bba0d6a135c12104d6274a2c6c5c906b509964ba895f01ae2c144e98741137227e43ec8b870d5a0e94300858712de289c2d28653110e184c4b9422b8b8e1dcc2e041ab8306022400181ab11f2240c2a584c508fa12f450e822b0cb2194c2d985b912020c7c599422b91f208dc513858d11fa177413241ab846e000c0d5854b098a0eec23e84bd143a17a465c87c30bee196432985b30b7208ac18fc47d098a152c25e8115143a2cd4484831f073d17de00184c508fa32e43e18237174e16322f4c0030a96131423e84bd020a17a4171874116ce049c0d681b510de149c2b845e988fa131406180cf148a21ba2c6c4c508fa38142e08c310afe333c1f1c5171c7d06ae4ba83e312de06ac1eb8521959225cc1d6c5dd142906ae1f1896f09a206ac32c865312e611041d687df08fe287c71882e30a460edc06184ae8357177c26883e312de2cbc2e086890d1a0eb40d58972875b172c510435b86b6331a18fc69f075a38e20d5c46f198a26dc57e8094830702244ca818312d6035c58289d30e8226e42e489f90fb22e1c35683a50c02161c5598988830725dc11b800302420b74262847d030624f40d585d90af238cc6f185c10bee12f42a383059c7a38e20d5c97708fa2c0c0c6ccb90f85060e26288270bbe0f5458385c3165615fc2c08d8d0a46333a044c2370006022434a814f06960dc41b4836f031a06ac2a586c90ca608040c18b050e8227e45c383a513661f0c00182370a96080434a86c90ca608ac144c2370bb215e472285a68457297c34941838006156452b88dd11ee259c49785d10d26274c3e087cd0186033c24b875b173a218c188899903ae04fc44283430305080626585df07aa22742e141ab829e0d2c35488f90e72257c4b980d713a629742e585d1133225bc4988dc7184106360a7834b00061a54354812105ba384c29288f90e721aec4b9818d1262174434989d30f9a033c3ad886513320d0c443418d8d2a26fc30085250d7623e41a584d10bbe063432486c70ae215bc0d6845508e231c40f183431a49063629286950d9217042a4868d0afe129c5528e30829f000c34a8aa115c61b2c68089730c9219647188e1f12de172c0a289bf12be035c4e941458c0218f44438d25040e19bc5de82e0826319642bf85c6811300c44bb823700060224069896b01ae2c145d8874109f627e45c383a50d6e04c449e8d85131217642bc8c750c4a2d7c2e040d392ee209c0018525098a11f463d8c8d1baa24242c0839d188a316a044c977120a209c11b800305ba034c044896b01ae2c145d8874109f627e45c383a50d6e04c449e8d85131217642bc86370c4a169c6c68ccd0a8e120c27c814d1b6d04c626585df07aa33c41ff8b2b0bda11946c6408981120c0a069c977104e08dc0018303020a02244b580d7160a2ec43a084fb16ce049c0da8ad710e1022629284c508fa1a3c2c08cce80430da457140038402000c010808912ca232c4bd80d706be2dc40088bb10a0e14244c68d7d10d5031634a8cca802300440048788811300840018201024202244b688c7046e0d7c1808b89008e34dc4998dd70f0d022601080030402022446180d7176213ec2838509119e214c34a8ac4811300845bf82008043000c100802112f625b44638961046e035c04485dd0ca633c42e089330af21e1a044c97d13a6172c2e8897916b224ca010c0030112259401088fe811306340018201046e02246ff81bf004225a44af893f121a2024098892f028a034c06285e912c617642bc8c770b820f4432989670a420c1422d88850d262a5c10e87cb055e1c94644825482632d6467889630ca62b244b34089831a08dc100814f01122c1401087410e7e23e44fc8709035623c42ef83d519e204c42e186c7008e0c7a0d5cb87074a361447e85d90af22ff455985c11202180432485d1051104c60c6814f040215b40448b050e8227e45c383a5004223e434a82370bbe0f545ac8cf100c2170c20186530d8e1a342c080b10262130a044c201031a053c1b783710696))) (q (q (ReplayFast.packedGroup 6 0x232430782070b221e743d387a5092e287c3cb831105ce05840af856081631fec46285d909fe096c46181ff1425004605a87fb118a0ee44668003105e081445e88c7002208241a580b111910ee63fa86950ca617746628b1f1b5a1b8c6ce867e8413173c18386930f8629d410487cb0e4a1f343ad8003105e231422d83b88163231c34a85790bb21a4443a83bb119a194c05843bb860e174422d82b713321c0c3ab4011860e1fec4628003105e081445e8aa100222334464899b08b61a4c3e687c30f961d6c53a872504120ee61dc88c3075207041f543b9860e132423e8adb10a606ec4e98ca50f25081626783d500c6177c3c2880f080e10c449585511651004655088cd0af217643488875056e004445e85d108b62432008c5d9099e0f5403183b9101e004449540b58ff61a5410280b506be1d744d2871d0e8102d61028b79040a1aa43fd88f9101a250c488896d060e1ce44b98ba506960da41b788df077625bc2e584b1016a24c2258c237060e018c2ef8aa304b207fc1578a350c950eee11b85790bb21a4416d8ccd02122a4a102c7fb000608145bf8832840b000c11b884310821f8c41a883b0ff60c1c102834b06d220c41dd883f0962211436a85cf0b9620e4424865319e11b56183869313a61f043e680dd0196125c3ad8a1f06fe0e040c182e08963289c48c883c8777000c3fd820506d220c41a58307108621043f1883510761a5423e83bb121220e442285cf016b1a4c4e987c10f9a1f0c24b875b143e29d4188837f07020b8410480b5030508161838003046e210c42087e3106a1fec5508849096220fc48c88450b961a4c4e987cd0f960374065875b143e1c940e082e103fe081c102882b0daa1bc402889b110720ea43d149b1846e0f5467885df0cba170c2c089a50606045408b87b1012a016c1658254923315e42ec8b590d2220e441585d108b60adc486c6930e061f22258c0030ff62a844248307046e210c420869508fa0eec484883914be211434989d308b61f343e187cb01861d6c53a87250382082425883eb074a12b459e852f0bed0fae1f283eb008635fc02844b188fa196409886d307a212c452383e491db146449548e38006210c47187fb0d3e1a747158af491c720fc44ec507111f252434948618af2000c63d8840818b0d7c4d280c48bef003c00c85f6907b194c42448098d3a1a7c00c40b18c5602c23fdc00317c11f961e38b1a8f0f08dc67043b98bae0f541dc840480231a7c00847698d3a30422a9c71d072a1b342a9890a8e830e545bd810d12151cfe2bc85d917be17a239ec05700c6354239dc05702791cde71584aa8e6b1a846364537887214da38ec1db03920252051c0a303011c4646488bd177e230a386c6c9096216fa377c5dd13611b8e34f85510d9102c62bc85d517fa1f5433e867f154a02c423c46df83520dca360c23501291ac61a583808d23087455845f7802e1ec2069cca90a0e034a2f4c137027a043c02e80948b57334c37042e395760b8a2c6c1cf0129161e007801700321dd22b5c51f1c55151e34a854b031a1464294865919d112560078cea87ff1a54365435b8d160bf436284bc860b2c7c4d342e58cba08aa135c111099a152c26083d9097a11f434586911c0611bc0ee8574849728342b542498cfa08e6058867e84471814308877684171a7c71541ed8472170a0d9c0950ada0a2a06bc0490ada2f4a02fc05f01ad060e0d981ec829f017c04a40d7839e04f2069c7df0fb2287c57b82e1196e123a067c8c91186233c45e8065119902262ec8b0c80cb18341d485cd0dde1102001c309000500462a886cc8007000c0448065019e25c4465835f16e2004411140cf8112000c032812104162dfc13288bd019e230c5828741136627e43e18d85119220f446685d10d25033e0448065000604841058b7f01a6233c13288bd05ba11f40c180d710a6232406785cf15920b8c466814f05aa17743008c0a81a70484001808900ca082c5bf8265117a0b7434a8e131512374c46140658112000c090882711a2263c4bb82371a6e09244c4824b12d6131423e80d3132a2b244c985dd187a29f44ff806518b2151c6c640659a6e177453e89ff046e12f408b890b134e350c03280ab0ae9034e125896b11a2263c01880d284970224468898f024225dc4138d37049226246e8893c849308dc5c48d371bad088e6a28d3f13fe0b4c4d64183898a076429389c6829f152c262847d097a1cfc4dc89d50fb2163c35883a509f612bc4e380bb039a046206bce370d3a1a7c1824089800602244b8898f11fe053c4c1818312ca035c5828bb10e8226e427d89f90eaa1f646c28b87126e088c4c689d30b0e1ab2111c69515c62c9460e41838112232c001898f12e2152c262847d143a381425e83d9022e060c2f3846f163e15bc28b824883070224001898f12e2152c2628a1d07b20b740908e13131a053c4c1898b133a110430687df0fb2287c52982e30b1e030c06783a5159e21aa0a7c0891196000c4c789710a96048416e8183131a092c4b280d7160a274c3a089b90b9227e43ec8b870d5a0e9430085ab04460874108888d0f12184c6b8898b029e0f62125c4c508fa287425e83d9022a0ef46c085e50e1a12ac291851701fe339c2bd8b34830702244658003131e25c42a5812105ba1a54709818d15c625941b780d71762) (ReplayFast.packedGroup 6 0xf2c01c8b64816b0bc410f8d50816308dc2c0820f1b2d027634b8c84811316040f6402d805a00e4201405181d203f45e840079166000e001800712e2263c42388cb022201444bd854b099a130402583d904d601ae2a58111099a12f434584c10096063457182ad049615b2028c00712e2232c00188470222263c614800712e2232c0018847131e23fc183801112ca01444c1806b131602242678937075235cc2e782e31602263406d82070d2a21ac446863306861ae2044c00700d6262c028898312e2000c42388cb0022259447f898f02220c1c16e80b101862ec44e985090b9e21ac49b80df01d6018c08180d680d7001c028898312e2000c42388cb0022259447f898f02222b544728307129e247440c85cb0daa274c349834f069a037406587cd0eb6287c0e085ab05c1014600389710006211c465801112ca23fc4c7811115aa23944a7891d103201444c580890186036c435809d131a01ac05a409d82221a5431586b918ea05dc04e8134816304441ad8139013b011402e8e028113001c028898b12e2000c42388cb0022259447f83071762141c679898c80a3001c4b88003108e232c008896511fe263c0888ad511ca253c48e881900a2133c0444051800e25c40018847119600444b2898f02222b5447288ff060e253c48e881900a202265f686d500d70d2c17e405191fe018c2f281390276030c0d68923055e2adc69040118222132446983d900c6296c09c80f315161e22003c00305ba1fec0088007118a20bc3fa854b099a08146cd8089119a01441bc81df138e15d4219844d011a0b4c5a485e9072e0d6404e88c300d6151c467409d82f6149407983490f5608c429f4089899a152c32985dd1c2a06ac4db86d10d160aa4598809480a3001c45b83070ff62314001882f040a22f4008854b0fea19942e880510112230c067818d13a6197406d8a0d10a614b46bc4089800e014446488b70ff62314001882f040a0c1c00884cd08fa022456488ce81131a546f44051800e22dc3fd88c5000620bc10288bd0ba20c1c00887f50af217645ef8a0d00a2233c30e869280a3152c0c68e1f1af219644764007846e001c5ad87fb0022001c5bf82370356000c424800310660c1c11b8011000e1fec2a5820110721744028884501122b244254089860e000c11b8011000e1fec2a5820110720b7434a8e1315c620fc1a58369075220c434987cf0f821f343e189d3040e125c3ad89c9018633f441583110702123c4148343027e06b456e4051800620cc11b8011000e1fec2a5820110721744183883510760b7463b83d10112212c058883f13a61a4c06e87c30f9627b439286af091a140c1f3809d04461bd402840b1846e289c32c85d90af20c7a044c2370af2152c10086951c260a2470f80890795001e00887fb000621040588973000e0d7c5a480d68163194c2ee89b701ad001e47c83070006210411b8ba5069612c41eb8c7712de001c11b88f9000621045d2834b00221fec1b48cd709620f5c63b896f1262174418380b112be0ea44e986931602030c06d87c1040e219424b888703a614b41888343186502c63fd80110d2a08dc47c800310822e941a584b107ae31dc4b789310ba204c418384d30a4a26fc62d868d08fe08ac7188649028900463fd800305ba02c4462882f0fea081406981230022233432982d50bba302c6d68d670d0a1b8c495839508f202ac34e857f0c460d8412d8a730e1a00d42f4401181621fec4628003105e081445e81231192173c06988c70022233c388860d08b6132423e86ad14621c043ec87db0c920abc3a38a530e12163c5ed83a503fe081c43a815f02c216c42d78c5104a204bc25f416182c2060c2e38c8b04a1060e23e84c90fea08d42db871d097e17a408580f30f5505861188ae11916171a0afc4c90fea1c3c12d8231046a015c38e87ab01c617a2091c0d3016223143fd85d90bfa1fec0588003105e004446780d30fea17642bc8bdf0e3a231c4628205117a116c2e881231186141c2ec8579040a22f43fa86af0f3e1f64061874715ee1cfc24783a502be16fc3248a310c02184c2d2887482bf0f4425a83e9009a04d2091c0b10ff62314001882f040a22f42e888c708b6034c3fa85d90af22f7c38e8011119e132423e87e50bd2038c3d58231164237dc51340d38162231c3fd88c5000620bc10288bd0022233c45b8307030623242bc85d902be1a4c2e888cd01a6194c51382310bb215e446284c9024605842a8880a830702c445b83070022231c3fd88c5000620bc10288bd119e173c6b9869311861f0c264847d1971034e06988c282c3194c5138231099211f43f287ab01c6138439b415f860e1872058c7fb046e256411b80b116b608dc05880110ff6000c4258833060e057c4228ac91092194c2ee8cf10b8a2cbc2e088390d12173c34987cd02c215b450f82d70aad058636984b90605057e18380110006212c42187fb16b2289c41c86531092174434988e30f8621844f68ca9107d02d61838ca90a0e1f4c3ef8bb117b2125c3ad80dd01960dfc0c1838081631fec11b8959046e00444ba800310821fec47c8307174a0d2c25883d718ee14844b74011816a1fec4628003105e081445e88c70772233422d85d10fea1a543548011116e1d7438e855306960d8c1ac8ac3121622d402e839706720cec43a88530162)) (q (ReplayFast.packedGroup 6 0x7ac281812b09261ddc01183e117dd007e3a5801f070e1d4c3aa89ed078a1ab43578ca9007a1c44186834b03de140c51d874d06a206540f58126803f1d2c186834b056e0ad403f87d30fbe1f643ee84610e622bdc5148797007a2c5c5a28327032606540cb84e50252049c659801f0186031c36d85030082144430d848f085a1d82020c6db0636097405c860b04fa28ec4e186ff0e5a010205cc6db0636097437c85eb045a1ebc37d8aac80ff1abc0f78cc10e220c341a585110e9201fc0c98195017107be35086ad10e2185c4e740b98a22141c660871113e2140c18d84110ef6097439587a903d6049c5b487130e2a272435680b90926010430b827d03de0eac2e941eb8a22141c38880c701aa07aa36dc6a1154e21c20f5ccc104ee27c418d85030eee1b6c0f584770d5a185c3658871139f273c4c44503922a140c49446f98dae1be4556c0670ec127c6186832714ba21c457188668ec30c6c12e828303fe0bca3a4c351168a1d843a4474b861a2ab4185874b05361e763ce83868e970c2c3bf81950a2a026c4f883868137145406883510e96326c38a803d0256026c38249c193821e44658450395c62442272c50309c928d651a842b14952ab61928c6914e23124694884e91c7238c43a4aab90e2219c436886b1c2a2192553c32705dd1ffe310885a8ec31ffc3b04a7b8bce29ea544c8ad07aa229a53fcba512c929ee0318aa694ef2e944724a5d91be0c9c4324a5b877a179411085a718aa1a242be805085330a641874a59800622a252bc45517c9291e6ea84a7076e38a2522c68d0b022852521c9ed08810cae1928851065621ca192c327064a213a4aecd75141a25724e7c221139d28ee30d860b0ef51ff635187fc946b140c3cf4a2d864e281a510c62d0b41287e07e80e90f71286e2838a38942f2e944bd4a159baa3472509c0fd01d21e22506c0fd01d2006a46bc61711ad280e01c839c93ff18c46ce49fb800620b24f9c0fd01d21ec2289c21f0a2506460c880b7007d26664cc8bf093df0bf417682ef14e2269408a803517a117ee2fd81fb0b09279634d8329063634b44f282ed05de29c44d28035017a10824f2c9e105460c024efc4cb07b1093628481bb0499277638682f4936326c443944ed89da2252348c5d90d2126c62e485cb13610b8611b868916b608aa108c21105c11e0618487808f0b177c3c2461d8d2a2b1a14ac0490c3907de0248294829707440a54013802607da3c2c4cf0f090dde1bb83d693af1a5435d49d38bb22fda0c3c33d030d26e61998d268b17076c2c543558afa0d521dcc525077126ce19a8a70887b0cc44604033887a00ca4d8c8ab115a1a462bc8690932f017412842238652088a498cbff11c9248e0238117012906e615c81b9070d24660da80d1024d245e4c38bcf1275243615e80948e8717643a1458d908e163442248ed9712221a471cba51119234e15b8b531a7121861108996907b14ac5c5483580a604a240bc4fb122d202e31d862711451fee2f7858482ff05fc17847e58c0219f2381c1b10e051f8e00b800f1c0d16be29685ae8f9f03dc3c647a390d6089c19e82f519da30fa3cec9ef141d1e6e00787478a5606221e7caa5079d051e2f38b1f06f608cc12941138226051c060437b8bce2c7c1bd80948e8308bc129473f81ee1a9a39cc5290d6d04de02e813c825f0adc641410d89ae283409b813d021a04ba39bc6890b02364c5e84513841e1eda1d7c513075e123a388c5030d5d1c3e10f8778840b0ca4102470d8432083c10f876e88270ac42094703837a05e2380c21715dd1bd6185884a807f00fc6cc46d5890a045425e46bd94e2309c177464b843e083c00d461d9ad62c7c128448d81ca03dc00d43b1891a0ec4504812a8c2b28ec1c045fd8a6a18c435f45cd841e087c3d845b18c7a23ba2d7c69b15ad104e66084128b5714544f940cb982a032c5fe45a5846e0b6a2c9c63d0d79163611b8a268af704ac643838486af15ec1ab42e388fe1e6a022c0f5008a0b8c24080b48aaf011417140b585e2088405a455393be2c5a29bc5dd0a6d151e62e8c8c8a7f1734307845b102d14de2bc8aac8a43027c2b044ff94e229943e381c317d509361268ae684ab28ec516421b84360952106c21b041a1eaa276c32914e225746c980e10f5512c61078da481d7219c6138ad101d60bd224cc1bb0a1e27ca1f5c51d1c550fa608784c087cf188439443bb86820d0c43943b98a3a296206fc69b01be25721adc22705d900ce01983cc82ff07fc2c9407380e606240bf803b09da14da18fcd51007212aa18accc10d5e32ec0bc4303808a0a24171404580c6015c02280f505e2083c1108c671aa10b8e07a813905e2364c023820f1ab20e7425542e1845e2dc42be8d97062a07f2144c0e1021204e2135c5c904b5092e11b85d9199a2a8a111c32d10e5082628e8dea840b0c944484201822204e409b80a714fd07de1068251057a0b2c04a41ed841e087c3dc41cf841e087c3d041c3841e087c3e34183841e087c3c64161926e173c4c1415f81e20bc20a7c3a10c29051602e81cf026904fe0e1858c825f01140a741238c62228a081c30303ee0c6a079c5811b220e8a075c2250f71037e07080f117a103761a18a42819710e406540db8a3a14bc24c809d0d1e034e212800f0032005c1d140cf93ba1a4a065cbfd0c56) (ReplayFast.packedGroup 6 0x1ae460286211c6105261a5800100de009445a80010696122c467889506521b3436589d71b721544327827b0a71040e2a8864f19ca0c6429c40eb92fe0ca405ec6cd0d9636e42a8864f1c5d01be0128ae312ea229c4b988df065236e435c89d70c42010628c8e30804b1a5435088e8800300040038003000200943508041114222a444b834d069e06fc28386af0fba1e5c2b087d915ee36c451487df08c20c2c1128693013e1e7c247803f01aa0f7c5048128804b000c020800106960092020c0030081011e53c866e80830c2c000889b0fde2284020834b00de1a8444b834d069e02f402388af02ae02e2023c69f0d3a228c02388a6817b09b442840b98d26172c2e888ad1156227c5448d8880df00041a58ae3114d0106000801e804b0104454401f80062252002c943017900061a58185000a000434e869f0d12007c1a5802500de0d341a7830b159226943328ba516e20bf46a2810516d61dfc08187c313da181430887110d5e1ab427d86010c2625c408a80b90e1a003c2c3839d0b5102e60d98115012e10545a08187183d01be012801f03110096002830b00021a7434f868902920d341a78ac9125622fc45c87f3119200940ab88750d26089c31d85c90b45001600f834b00de02e4473897d069a0d3c4a28005119902e6037834b049e02e41a6834f01d502e6037801f0fee236405c424f8616000434488c7037e141c4a28ca90d26232c3ec87dd0b92194c57b8797091e15841ef88c50faa22f2037c0010696093c037827f04fa25ca13fc69d0d3e003c4048e3a84db1b74136427d934a0c2c5b882fd020a04543bf84150c9621b407b82f080df00041a5806f17c509b66378b1680df2694185854b0da2194c03781050efe01b62a586d10cae194c0378923022a045c34e869f16e22c7c71084750a961b44329806f020a011c20a870f00da0154178825b0fc2030c2e48cc883df191c2a580470da207bc42a424f919a0c2c000834b118a07ee34e869f1256152c02386d110a607be329877f020a01ba023c54b0da20654329804700dd0656234852b0da215cc32b89aa832726ac29589e880df152c3458adf1b5500061a58185069601bc0ca834d069e00043668543142e06fc50d40eb8cca00143e687c30eb627b438886af0a0e14444a38915141e20440c9888918562dc4075400586161a4c50b8ca9037e141c11287df0fb21f7451c846115ee1e5c224803d091e158421383df013e093a000c30b03f600040da81bd04da2b2408187c313da1c4435686050c222054309800482070c2c3498ba504fa24744a78819004900060fd830b00020e1c54b875313da31bc356826d0c2609f2000c00117c500165a08861183d00060fd830b0a961b4c324827f0f9a1f0c23089ed141e1c4435786ad0a2200f4000844500fa103c4a9885f020607bc60f40018f961c943e189ed0f9a118418582810572055c3338669010e0e6c000800507321bc401f83e510690a06388892110da104c6168b7105fa123408a89dc84ff0c2c3498c6f04da0adc13ecba511c61e8c4ce426d974a262a0fdcae30d96194c4b840b991c206fc1858225053607ec03d80b8844b0c2c65e41fb8a0e06fc1858b4519361d4c3c88521197d07be19e89ee832b007c0378189869629da037c34b00de06244624193861633042098c2f149506261a58ae282af0c2c3e687c30eb627b438886050c22292c4018c2e804b0c2c15b86130d5a1f7c3ad8387036a00920a4c01f116901be4638041837e141c41b8a38804b1ab43ec8af70fbe1cc40de87030df6019c14080410049019e13182610db228d200fc34b003e11240338947037e01bc42f80d1138101be033894712b61a84402840f081a102c042808300fa0c9c636831b00de307c11e807517a101be0df8bcb0f2227b428388050892270435980c30c2e0bcc4a581f304522f42033c95b0d42122c571806718de217a033c6a10d960c9c0338805064e3684636831d0636052415385f9012a26ac11e806f186e1e6c3a74103856e184c33880c793421eca03fc4f302ad01d607b8bc080e728a45d3401f8696007c0d681b5037e01fc19280750636031c1a5801f00fe06b40da81bf00ea122c0818075064a0c6c18e86a91b4231b40a48193047a09b40ca89a506ce01bc0f78c270f7206241128c0700e602a438341ef80ea0c946d08c6d063a052411e831b04da06544d2836700de07bc0fd422d81ee2f420fdc78d1c6203dc3a341ef80ea2b8a0f5cba50cbd06564638495188e20f20c9c889110e21d42a586d301360bea03fc34b00fe1a840c2407f803e06fc0da834b13e20d2c03f818591a2052e5d2898e80ff007c0df807e82072894571886480ff0d2c18d831d04ee04840a588c51a06040c03f414b86962b8c50b88c6817b24444068a4a810314440404075864a1a8435186a51302224c4388d8d03a214ac03a814b030a02f407b8770818f26044498871047a09b46d08c6d1b1a1dc42958075120d0106288804080cf1a846d08c6d0d960c6c244847703f61a3a012c28104fe0094033401f8616007a04dc5f90545007e00f879d003e0c3414d877f032a026a05ccca90fbe1f742308797007a162465840818c361aca03fc4770d950106216848e803f1d2c1a5801f01020a6c1c38a970ea61d544e489ed078a1ab43578ca90c36185c660871103de))))) (q (q (q (ReplayFast.packedGroup 6 0x27a412780710a3637b2033c2dd0002019c42c87e710be2c5c3e087cd0f86125c3ad89ed07020dfc0d881bd03e60204195885505321cca033c33d064e000403680a500e6234c033897280e70de4616887b11021fac1028ac90d26222c6a2888d0b9208842d2406780020294024848b11a620744a989211a8a06cc04b80670d5a18042da822105e203dc246822f0e0215f42f285a903fa0f2c20c827280db01240e8819500da25b46a281b3012e30ac0e88811128e245403386ad0c02185c4bc82210bc60bc43808c2680cf00043e987df0fb2125c3ad8af707020dfc5e4806680db012403680730ada152c36389b70bba25c2036cbe3009201b45714195864e07444708a5d0a9601cc0f786cc82b718b42f0867c80cf0ac43818067061d01d64678853064e065419e815b00ea23120cac1d1118d056e000887511a62332052c87711a6239a03ac54b000201d4052869f0d3a1b0c3fa892b04da093c30081ad029b27d435640a580ea152c1bc8cc70c9e195c3fa8373135606841278225125501d60fd8ae2807700ec6aa886e80e3095428d89e8807701d40e886bd000200ec42c87e710be2c5c3e687c30eb627b41c0837f036202044d7884e80770004245812102b606540f5836906de0dc413588d3009215b44d5803b00e21a7c34e89af110500ee2a586c906d20dbc1b8856d135601c41388ce90cbe120c28d822518362ecc60e8573029a15e41d180a501561c341e480f7007509c62fa868f090a1c341764071882e01c2135c2ef14e212320f5cae30d3a152c36881eb05560bea0adc12102b609ac039c04906de15b44d589e909f6146c12a86c30d5e1f6403989b684d7152c0cac2ef059e2b443e7415b934a34040ad86d1032a1b34327806d1c61056e2a58be280e314ac038815a84d30e041bf81b103e5081600087cd0f861d6c4f6837f179207ca0c5c727061d01d6467800113ee231c03a800103161a7c34e826b0d861b143fa885312560814356860104d209b61278469083a1a0a102c52b0fbe08143ad843712a20e02135c18b0d3a1a7c00088c50fea214c495854b032a09a64668ac911a623241ad8874840b1f4c3ef84970eb60c445c28380831701d4186800106f2048410288c511721fcc45f87f510a6152c36482ad06e626ac0c581a504ca1f343e1875b13da0dfc35781f309f6233460e8e150c9e093c1ec89d11255099634988cb1c2a0994540422589063572102cae3118901d603a86a1116901d603a88b483f310fc2b9407580ea07e20e8c00113ed01d61b5836d0002233c3fa8ae500ea27dc4634075918a214c3fa89ab0a961b241028649119a089443a81d100ea36ba12ac6c90c9e33a4127c52b1811089615b861306fe1d4c3ab89ed0e121acc40b8670840b26ac4f4851b0326193c24a41f9919e23140008ae30d9a231c2a181bf0c2a32c20f9c6110e22200a040c0810e22104a0e0c3411b15052e082891880030704000834b0295070600088d0831314a431e8a9e830f2a9431b8ab28003000c1858000830b1614347415781862da2081c6310a6a2a7a06ac4ef0d1d02f61a08da8807f07e400a8d6280030d2c000802597c62312000c001048e00941a7834d06962b8c05e88a10fde226c4548895037e040c05c87cd0f861f2c3ad8461139229d43cb81c11be61b9443989b10f1e061442883bb007e13ec27e8505178a0f4c4558c910c060ec42c7403f8f2615746d883d3007e03545cd41038696040c45740bd8696091c571834d017a061c0ab8a25068227ba0abc34b02ae061a06ac12901aa28220c3c665048e2b8c46388bf037e03ac42980d1030e21d40c288cb0d22266a0c2c0d1037e2e7c3498b6905721f340c887230309061e33282b708862ba4465899b074a08843a240eb82ba34aa05ec34b048e2b8c07581bf144a0d0405e40eb8696055c07540bd95c602f44be4157934a091c57182fd16e227bc082811517a20d0410f82f10186049c38a8b6713921f2c58b891b142d03ae4668aa1119501be437852b12fd00060008041919e0d2c69840258082000401288a700de225c1a5800111622b8c45486cd0a861544075832f0446214412a8df281d736ec35c8c0d114501060378001004a0d2c02088e911be2b8c47081bf116a24c44f0844310ed0106037800106960484075804112ea34b40a4cd0313c901060208001004a0d2c0c38001069625fc0df8149040a0c9c6f9886f0eaa03441e2842e82930c6c17e82ef05da045401a81f30f6d03ae0008025069603ac4ba832906360ffc6dd86bb0bf2301471840eb800200941a580eb0652055a075c001119d0106000802506962b8c4ba83291b721ae435d831b0be60102037c34b000201bc012814901d62644457897311ce061e19489ee830b14240b3415786361b343658db90d7615442fc818681d700041a5815701d623a455088e481d70004012834b01d6030c0688189116221441978da1030a1b2a0c4c18906521b343658db90d720c6c2a886570c9e0064319827083132a9c43740eb8696000407588b102072a8445640eb800200941a5848b01d6040c0df834b134a00041b282fd16e20a2c1348105022a1edc58f8b690a2601541354149829223320c3c01919c905261a580010292055a0c2c64f0bfa228a081c3290d9a1b2c35d8db90205055e0128975114e237c19489d71b72) (q (ReplayFast.packedGroup 6 0x7d62fa86c883d320240fa41b181f6120425681b1022a29540b982ee836314c428f801709021a7434785f50a4e0dc40d8408f811e044c1ce416d8d3a321209fc0fb0ac60bbc6a2804905e205b40bb813f1356356c10f820f095212b40a78a55022604540f484db015a029c1fd83b704b20bdc11b818516a2093c15d8016849f1a7c27c41858aaa13c42118184848306045b582fd05fe01242b6823f048202ca0e8c1f1149106ae0f882fa831f063c6fd4193974a08dc0b2856d17122abc1eb4157820a055a021c4c50086296c1ec40eb919e064c0108875118e231405888cd0006225423e80eb172a1d4c3aa89ed14521a4c3568ba90b921abc465861710a613ec32988c901f612b43718221071e38aa075c34b08fa000c44a80eb0ea61d544f68a290d262ea42e486af1196214c27d8653162603ec62684a881d70d2c0018895197e0abc07586930b92232c32987690dc636b449540eb997e0ac415a81bf117e1fcc45c87c30f9627b43cb81ab01d622d20d5c34b117e1fcc1868b45032e28144298327145a1cd42584193919e008446283790242064c0d58073024207441bc81ab03f334e40de41d182421f7c3ad81d10a4e07e20e8c4c50a9611f425e81d1035a06641c08119069602ec4038ae2835713142a5847d097a38140218caf0356052c1f1869d15c61b244e281a5055a02520a5c4c50a9611f425e81d10ade06640a541f98fbe1f643ad8a29162e06d468283868357152c3508ae30d921a3c1b585f50b72197a0c9c4c50a9611f425e8e05008630e41f181d1058215bc0cc83d908ea1b040d54021800200844af40eb97920c52010c0010172093c0008969110a01246a281b3004225840c986ad0c2603ac4b34021800225a46a2888506f2152c010896716a2348c309834b16a9064e00087df0eb62e541a58a7e81d718044f180ea804300041bc895f1a8a152c0d98c390042064c1a381f903860bb20fcc1150daa35c454989de8327075c0c981f913d100863508020849f0004461422d945e1c32112c4ab0ad612a2102c627058907ee0f9875283f3146c39441f393da2ea20f7c60d12c507ae2a887be83a313144e341c199fe243412941bd800622ba0d8c5550d9106563068d4a832338ac5104165846e0eb20a5c0af03c5052615b8a3e820f1a2452040eb92d2185c4b140d58d2a3052058c613016102e600188a481630adc5a64073800621ca021c4c518a500ee18e89ef02910006185803b000e00ec0218995000203540e08871036a0e04039898e808700ec003803b017221c4354882700020de406a8d8b067a0c9c449898f12ee02c45498ba5046e045c08a83751a66234c02186a7053e2b2c1284043807602e443880d51b161aa4494882712b60de40758043131103ae19382210422352439f82f081ab00ec468404383a200041d485cf0d26312c4a487cd0f861f2c288875b13da1c941c08607037a1ddc36b87670efa010c23183e4816f28f41c0407b88121dcc200403b861600ea036c55109de0b3c3fd868e807f2dc436687fb01a900ee01d81b5000200fc1c087551a5e0f144bd806d118d00fe01d80d1036a000401f83810ea61d5438f89c9078a28a4249842b123204ac34980230ba2172c1da875f0eca1c2c37b805300f6026408380b702c901ce3aa83c500db052c549403f80da01cc01f8973048e00ec068815d0a962b8c364837106d2262c32c80eb129a146424184f902aa35c42dc8c1a81d7091c571881f0ada152c70f852908d626142b7857309961074053893914be0ea451b8237145500fe039824700da00ec0ae848b020603ac0ca8aa10ca60dbc1b486c90a9233a4310857f03221ae435b8e110aca0f5c34185c7050a00fc1374195807605740368073048e25c4075c1030a9630e46748ae306d20dc40754073807602e44c881b112ea02e434f869d1282208c2a58073032906c601d80b9132225d401d80b91c2a26320cac0b9131903ae28c84831c2a152c16084f907b235c40aa406d918a00ec0758247036a0004090806d070103ae0da800101d506463108800820718c439c40eb8b56233a05cc1b5000216aa039c4690ca617746d686d10cfa10740fc403b8616000c039800101d622a40df8191007602e41c0403b832201cc07588a9037e214401d8001115e040c1c0875514521a4c45385c9115a194c37188a3046e30f2075c07310a200ec0008da90776064407588af056e0dfc05cc755145202e2075c52d153e1fc4075419180e62252075c1030c42228c2a4818d0cae19dc4d5857280e701cc0758001144a154a075c03b048e0d04075804905de2b44538822c81d703ac01d40bd9c5e18844be40a591aa243c3108984812f066c1b94073807602f40008b170f9a1d6c039886d13320dfc4d782b7109d01ce01d80bd0cca15641238aaa807700ec0398075800622c2039c03b00e600ec03a80a5000622843f7889b115e02e40008096814b020400188a7046e06aa04bc7cd0f861d6c4f682688103000c45640758076007a039c1d114b101c6001885080db1d54514826480cf0da417d403b807601d4033800110de0c9c474833d112225d40368991056e0dfc3aa8a290d2626342e885cb122d01b64118d4512ea06cc0458097163e01b44bf81bf12ae0e043a88755092e0f141878311131a097c0c88a0b134d01b641189ab0a96) (ReplayFast.packedGroup 6 0xbfc3ec84550486294c5f38591074a05840968402828b2a7447f898d0376143c0a2815f0f1105165b8814506962bea13cc0d700ba022c5ae8d93153a1e245b8813919e909be185803d807a126205fc05f04420864107821f0f1228bc240834715aa382405f85fb0fd9097e40d80c301ea0144423822f06160df2127c00102ea211a0e8c0ed0266083c10f878882970bb41778035145e052a0c4cd93041e1e220bac2ed05de299401a814b94e21e220a2c22f132e035a099c109028a035a096c4cf07b5042e242810b097d04362878c648207076c1cb40ff856e272c1c140dd81d202d2048c49d1ab501fe34e8d410d9501ee09680bb18c500ae1df83b71c4d002601880090056149426884a9095e0edc12f89bf0bda1b2c364854f0d7617cc1df848115a621f403d8b3b065201fc1b980910552053c10781fc80ff0dbc26884af077e12a424082f1009204340e8814e80f721f4025c003114d00ae2688525001212a44138d5b000d0026018810301ba052c003852509a226fc35d8175001203bc508802b068a01ec1368aa5159a119464681dd02661004204804b07b616cc57286ca80f701fc0ee812d15aa01ea03fc5f30aee15c4238807f0fda01ee56087f515c900ae29284d1137e077c71a826d0bda13440ef85250aee11c45b18ac30d95002629286bb09a201ec30e800904da06241b0838b1b96293a004c61d1c26149435d84d1154a2b3423284a7071a078424080ff001200ac66c84010eba0f6a0c4cac1137d01ee26889bf02ea01ec03941758a4a0624314826c819f093c43c407b89a214944df807b1132303c0d5883306122e3c47e8e1f077a0d5c136407b84ee384c29286bb137e01ec137882e80f709dc70985250d7626fc30084d1061609bc03d834502ea03e407385770ae238d422a854f04da18940678769133a09f44578985040e09e213ec2b70d262edc33a40cf8bda17cc2f7834b06e60244635842106ee04c44ce81fd03fe0c2c13c82b7019e0fd213ccb81115d01ee2d78e130a4a26fc268827906da0dac13e84a7090203fc004802b149e025403d84710add01ee268856900f509f61db849f04da17bc3474279937e149426886cd0d96153c2f6826d154a2b3423281e3011a029c5a584090b661002137c26f068a273456a8d610d9909be26881750aee38d4238826d0bda1b2c2b680030fe1052e06e8525006203d407d80fd01d209bc4df86bb16760cfc19482eb029609e43c684d10a4a052c4df827b03fa09f413685ed18d61b2c36481a9045e0dca13ecaa5159a119455480a7081210042db83da84f71a342c18a4684f3149426885f304e609b40468465155109c62c185f303f909be413852509a200c44bb847d131e29143474269995a1f0a06ec52509a211fc4cf8dd50846105c0818031137e1aec320833f065a0374003854918ae1efc24380ff03960552081c52509a200c44df81030c4209b413482e284db109400c800f002e0e741d084a684d3030c26880310a4a11bc4df86330c0215bc60a847f0a92129c4c48893074a09a44598207126a0b9a134c4d10a4a11bc2b78549006226fc41386bb0aee040c3108269033a03d419a82eb155202341bd426982ea097e1718ce884ab0a942ff40d18a2a1aac3ee80d115d5093e31485b0815302a420142419a26215a11fc2ef03560bb2116c47d1aa508962398684831b063463f8d0080770ca434d8369007506362a4818c84170bec557856c83f717746f841ab8356068a0f9c417084619020f4c69b0d7506c620b84230c8906ae07481ce8347000c44c41738b9e05be1848b80827308bc009409f8bba2c5201ec50f129204e413b830b03f632fc14d850f037e1a4c5d48cfb0fbe1f74224819708c21e5c01e8561013e19ac3994139861607ec65f829b0a1e06fc09c82b5175233ec3e987df0892065c24b84610e4600f43828b450f160f4c271831304f205a209fc1f30f8504e61a588e2823f08b4176411b898e2312089c4c91189041e47e8903152a21e2051c11f0271023e11a82e480bf03ec047804900be356c256405f809203ec178808f00be085c2cd8a030902041a02fc0fb05e20bbc024808f02e60edc02f8a031a8a04fc6ad81130952167c04a84c709aa0ff426883f9014608dc11f8185016605bc52a824f05ee005c15d8b5081470bfc12c8d030145017e1db804901f60bc400a81ab03e207a41b8856d05fe11f424d805f023505ce07d82f100720bbc193808f00660f3420b8431027e0902083c4ad09c2082c347408f811e03ec0248d5a811f14c428f84fb0ac603ec0ae8255011e138400b8ce90e32003c00c8225073e362412f85c90442041a047c0fb0a3e14c40b9826504da068c00a80170d3a0bc40d884a1011d068e13282690f12068c674426d81f63642134c69d10123882132c5c902da005c674800f0032161c344839f0b962ed413f417381f6158c27d851f0a6209540ae817302da005c6748719001e109400c86af073a1f643eb8a290d2638c418584c90f6105ce07d826505e2023e07d84ab135205cc298851f0a4e07a401c8049011e0e7400b8a550d3a0454347818503e9099629980fb0ac613ec28f853104aa128412f89410d3a1a3c2c182f10a2606c64d481730a4e03ec0898a55036204540c286cc84bf1abc3ec897114521324349830b108d0956477816d11fd))) (q (q (ReplayFast.packedGroup 6 0x100e07a803e809f013c22e401b94ca006a024c2770c7d00ae024802a832701240c9420b8092082a0e0c049038110060248a5a871f01241c743ff809228520a3c049028d0dee024837a87fb01246ad40f3809203ca06fc04901bd0d6e024835a87f7012438e43f9809217a2182c04906090fc60248cca80a3012402842e780920b9a1f2c0491ab10f8e0248d3e85bb012416e43e180922e4a151c049054508ee024823a87bf012458f41538092054a15fc049057d0e76024839c874701241d143db8092107a1ecc049150d0f560248420874301241d043d3809210521aec04906b90f3e024841c879701242b643bb80922b921dbc04915850a460248290876b012423d42c780920b1a04ac04901290ec6024890a83df07bc4b343ad898e12ea132c04917a1053e0a783ad0f6d053e02483a1082a107c1cf830b0ee2099418580030f3200043e687c30eb611844f6814f018625543bc81b50702049c1a5810505fa1eaa0a7c04900021f1c20d814e84cb1a4c3d5837704c90eb63b883ab80921a545e841e9865207a21cdc65706c21b42004ccd50011023e047800884cb099400443998e8600220c9c1930011027e04f800883f707ec004416d82da00220b2c1650011061e0c38008871f2914004438d965a00221c1c8bb00110df66bb800885c30b84004437b8e6e00221bbcd8900110dae348800886cf1d1400440cb819600221b2c5370011036e06d800881e703cc004424b8496002204ec09d00110d6e3c3800886af289c0044351974a00221a2c6ef00110c161828008865f2dec004432d8ed20022195cb7f00110c9670e8008826304c4004431b9212002218cce2500110c564e980088113022400443138f0a0022186ca93001108ae11580088603377c00442f79bae0022173cd3700110b96666800885bf30d400442dd961e0022162c7d500110b065898008857730ec00442b997fa0022155caa300110a9e662800885471fe40044299979a002211dc23b00110a56622800885133104004428598160022140c80f001109fe5d9800884f32ce4004425f96ae0022127cb590011091654c8008846b08d4004423184620022121c3d5001108de32a80088437197400441f58cb200220f8c64d001107462dc800883671604004418d846e00220c4c5dd001106162ec800882eb177c00441618bae00220afc5db0011052e2e38008828b1714004412d8b820022080c5c3001103fe2df800881ab194c00440c18b7a002205fc5ad001102ce2dd8008812315fc00440818af2002203fc9a7001101e62ea800880db187c33e404980921fd2035c0550435010e02b8d34807f11f401dc4c90951002604080091195004628a8d64801b03f417a400992e20044423803b12ca002400682ef189e0cd44358c6f13190036004800d187e00fc1768335131a00ec4b2801118de211a01fc00d001200d43c482df06be263a006c0110076002400a800d02020ccc538403b801200ec4c68335029500ee01d84c512f600242b1886b0a1e004442381b7098e0f6451c85431ae2263c1af8b711ada1e2201dc03b131e03f4074878900120d7c5b8403b88fa00242b1881b05de0bc425584a9066200e421c8079007604541078a0280770bf4519835d07120e2c1ec83ed07e202ca008c01112ca132407a820080230044266897b0012206c5be835d02221144435803b131a0cd40ba403b8a0e2ea43ec8af70922030c2c540118012206c5be835d03b6044417f8201048a030c07680e10f1221ac0f882ed066a1c5c4c6400991fe00244b28001108e263c008897b007625c408884cd0a96130403583d8807723fc00489650002211c4c7814511fe00244b28001108e263c01d836916fa25c201dc03f00760d1a01fc8ff0012093c4b2403b91fe00244b28001108e263c06b8d930432022c02e8a9d02721e22004c98f11fe206c02f886b0012351405f82ed05e2030c07e80f501d21e2442382cf045e06d40d980671ad600ec0308139068d002601f8983131e017c435801112f623fc40d852500121a5435d86b7126e0ca419f85cf111a01b402186210bde262c3478c19108e03d46ad40438086388a036c525087618c44c58c1914a2211a021c6950a92340423f8090807f263c008897b007e149434a8e1f01aa1adc312818d1c4500fe4c7805f002225ec40d89eb0442010c13c82cf142500ee423830b04ae17245b48693020a1f34180875b08c20d2c2bd401191fe156440d898f025a00c401d8d0d0022259406b8d930116017401f801501c22a74084828901be27ac17f8135079e090c057806d090a133c06083d902b213cc261406d87b6100c26c403f93c2223406b805d1b2634344358509037606243c482f116e208bc061834b052a03fc4c540118ab203d4178881b01ae00446ad89eb041e022c347818503ea161201dc031131e211c00081bf12ca017c43589e1111a00ec4c582b70dd2097c4f5899c8077263c0188847007600044b2805f037e0c2c03f86310c4218ac711847f007e01b4048c68f06e21efc2c2801502a901fe018898f10361adc67b84fb0a5e02447118c3900fe02de2a1834b016d04b647f898d025a211c000830b12ca00f402f886a825b04b4435814581da0744178412d931a23fc28780d700ba05140ff82210432083c10f80bf130622343c489650c2e042414486b314de) (ReplayFast.packedGroup 6 0x1034100892d00062284272834116820cd4479833f110206d41b289530ba2110a1b2c20100062284272833511e6000449f812112b61a5406a8365053e1b2435a86310c42106c23f855108f6133462d44e592b61a5400188a1081e10342058085010601f400284e509de24fc23e827f00a20bba277c8bf05da000441d82ef022200d40708a8b04c9139645f895b0d2a0fc44794423917e0c0c41d420184020a8e00188a0840305d415188f3084624fc000883b09ca0804267894289cb0a8c4798423127e000441d80e101e21d3c4a184db836608c40804201884624fc15188f3000220ec207840d08160214041807d000a080445f442392b6108c34a840f081a102c042808300fa001445f824308fa022450e828107fe0144273802b0955108e26389428547000c450840f081a102c042808300fa0a8c26d84ef12a6108c40a42a38006228419a84e500621aec224844509f6156c3ca87090d72180461182a289df172c151c9530546256a272c00311420cd427280310d7636e424e841a89cb000c45083350d2e1ae430086210c4a254c4a584db18461ecc53a8bdb03fe0bb2270c4210d75136e00188a1066a103c206840b010a020c03e85cb16ba20520c8c4170321042e267810a82b7119c0ad42e9883e0ba226cc4211739135e2ac84d883cb15640f241e78ab2079a269c5590a7913462ac8538899b156426d44798ab211e2265c5590aa902f62ba80bc898b15cc05e44c18ae202f225fc56f0179128e2bb80bc83bb077405e41e183c202f20e3c1c70179072e0e580bc839b073405e44a18a3602f224ec5190179126e28b80bc83bf077c05e4499898a02f224ac4cd0179124626580bc891b135c05e447588ea02f2237c46f017912262b380bc890f159405e44858a9a02f2241c54f017911ee2a480bc88ef152c05e446988d202f2239c523017911c629580bc88d714a405e446588ca02f2231c5270179074e0e980bc83af075c05e44578a5a02f2228c4d30179108629280bc83b3076405e441f89a202f220dc019002e003c3a742e98d161a5c34c841a8203090c080421d843a0e6215ec4570a16158208dc309060e20ca062c2cb057a025205ec0c5017901fe208807e817b210c21080bc81d7086454840bd817a046c07588fb017a000c54888a885330b241988390823f09dc198811e8513017406b40eb81d6031442141ed82220c32075c0bd01d6046e10c8a5881d703ac000896114b232ac05e40eb94b2289446380bd0432063418682f11ad6041406182e9038102f605e86a9000622a406288430512046c47d830b000225840f6898103f603ac1a3841e81d71aa402f80ea83db0314421811b11f60a6418580bd0d52260403380ea8237046c14c88c7000622a417f80bb051206240f689fc85330634463411b800622a414c886705e202f400188a90236258428a8889051208844bc861708a21f645f383a9126610dc4634299866629ac56881ec8237046c05e88890c2e25e43008289000622a42f187010531046e08d898088bb083c118818913f9046e08d828903f706cc11881fa885b083c1784299800622a4110845c8237000c4548a1f023625e41448981053225b446380d518520d7c25c86d08237000c454842d0fb2294c5d1800311520ff41448595074a12ac2c885cf126610dc08d4289800622a4144897d08c602f4564822112f1118e14481ff017a000c454897d1112184c11089790a821ab2144c0c510860a24210c30b118e23ec4dd8350851325f406280031152231c14485d10b9624cc4bc818d061a27ac6b5824f14990a2621080bd12fa2224309828912c214543e242898512000c454845d943e0bc2210c289000622a4613800305e222a2144c0bd000622a44be88890c26005414489330ba207b4210886708ba1a4c3e189ed085910862e88889018a210c0ae842111f608c446389bb05f50a261ee81750511117600188a9018a210c1858d0711f50a260d98231051204020edc3fd095104de0ed813688a31acc05e40c5818a231a022c4c9008903160c680c505fd113e541858b07f60d74547813488730594182806307ad10de0c68aaf06ba0d42204c4390866102216ec2d51a220b72217c0d50d9510b635680bc8857183468c442789460bc2212c1c9058d108e03c8af88217090c085441d899208020f5c0d50d9102f64638003115207ac05e81ed0773042418641eb800622a405e8a9d1b261ee44638a8b018b04444b640bd800622a44bf80bd13c2222205ec0bd03d625e42e580c511f6210c21080c511f6210c000896112fe000c4548341135107ae05e80c511f6210c0008961000622a44bf822112da07ac1dc844f1266174420e888908420d045034421944a110a20ec33f0c721afa0f5c003115208844bf86250731064e0c48144817b26044bf80031152064c53883410652031447d88430002258405e82cf118d02f64bf8695002a25f423e868f0b060ee435b8631017a07ac2a8841c8327231c00188a9018a23ec421800112c2287c4be8d910f72064c4c040c5818a231a20fca2f0f7207b400640c5800622a44bf8335018a260220ecb090d99106e1dc8a468603063418d8481060110560c482d50c4207c433f44138d2a0a7a1ddc307171d06be1a781af07010a7e06a81890d961b2433f824903520eec14f83cb06e510461a8805d06b9)) (q (ReplayFast.packedGroup 6 0x2d1c1778abf017634ca0a0c90511a22fd4206833508a60bbc08fc0bb061903ae482887111d6103c468811f13260b5407589770282080c23a81890d0d080e1ae8bf307c505060a088d117ea080c23a867b14fa0f8a101c14111a20e24468893d11261aa44c485cf002225ac1f8847d0932037405a8d3301fa1dc45b8822f0716128c23982710c89050621b88d0823f047c4498d390fb2294c3e984970c262344412838906a226241a585cb17b6080c4bb8311061e163c17381430282098c1b2893c823f047c3d6843d12d6262406185150e35103e218840f01d6224a218c99311a225dc0c68189171234cc4fe440f91a22fd442686131a9624f41738976881b0cd41f8440584420ef404085a687e328bc5388d33001a1dc20edc46303b50f9e11a8ab887c306346b5830485d7062417540e181c20424227434d88421ada152c40708621012125c30d0212092a142c3df0d0502e605c8021804202041528221030a0a142d3432583ae0252152c96b004208841cc808102c2169c21d895f0486306c1408728850b204c01b89ea83df0d3416041e58b4210c433e413388f607aa010c1ef02660794354828511ee0f844b582a5004220fa142c96b03ca04cc0f782d501aa1aa40c482851b5a191419288c287c30c2c41f88c312d60ede367830d022210e20f2c969006225ac4b4813303d6079419a895f0aa20f9c14f42eb812207c40c6812c83cb1a544eb81eb0d72139c1f341c3898210cc05e413382660d4446141338266259c4b181c311ee25ac0f2883f054b230c0c68b5b12bd07960f788850616079420780208387070c4b541fb85d6096a0e1c35f118504ce0e1813303f625ac1b183b7076207841cb41fb87220e4c0e683b08267070c4b388f703f604cc41f81ef061625ac0108031081904ce099896a83f7258c0f7888509b207962e58c18838713fc0f2413390c603b417a81c30266230a0f2c96712c6172c0f78885107e07944318dbf11ee25ac4618c1706be2fcc1f041e5907e259c4b185cb03de22140ae86e911ee25ac4618c1706be32841c880ad03c907be0fd860103de25a419f8444852f0f5c07f41ef83f618040f7828f11850a4e11b80d506e90a3e10c818d031228020f7c4f503dd07ee2238969052623dc0fd83f112cd07ee0fd896b01aa0d120cdc297051e02840cd429385920cc41c88397069607ec2238969066231a446e86ad0fa6125c14980a1076e25aa149cb970525066e0cd82a487e3230c10c818d1ad6031412f83f112c513d610c8398888f0cfc0fd844580621ae20fdc1fb13c225a20fdc1fb1186061411389af050e094e0c6825283f708640fd8a9111ed07ee0fd896312ce0fc64618ac90616257c0f6883e83f7230c223896b0d3e0fc447b844510c60cf446081fb12a90fc619883f0888b230c4b586ad0fbe1d6c2238219059a13d4185844489eb13d4222c83f0312111227ac69f007a2e8423d8dfc85230a4434144e5839a078404a43e78c620f9a26cc4ff107d119e0408221030a15145868812889311bc20344478c6a188c39442a5854a0252221c5e708851116144825a88370f7c342440f8682218a206c4d90d7501b60f8806c8817150c151c47d0545014e379805287930e3c63d43c1807e2844051401d803a10a403443a78c9203fa002c00513850d9600283a6858300145254213800a1dea100c0050dc905e60028178810f001404341ad800a1b82054c377031a2e241eb4085831a0d5a041c4f509ee1a3a03ec0ed010600bc07280f700fa1e82041c0ed005e03b400080f701ca1ec403ec33d042500be415800110f1001610089570782252c002895306ca1834063400592b6250c002844908d2035423b86e31872106a002c189005e0f044a581ad127e111c222800512b624b406a85cf07521f943b5402f889206241e081ad127e020c1e4802f00fa1a14042848d107600042724085880e090c4a14083887619f403ec0d512b500160af840f081a102c042808300fa256c00288bf01aa090c15d86e30582106c1e58467015236b21e0c8bf0782000c4508081035a24fc28588f3000220ec6c981850442204a285c00311420e260c2822116ba0d440c6838904a50f060d6893f078220ec00088f3081e10342058085010601f400282e7117d13be1108a9c8783250c127810b04620c4c1e0874e889308044ab81ad127e141c64e8c24835b06b4207840d08160214041807d000622844ad88bf00be2d041008957089233ec19588f28897131c1c7824305762f5c01543658402255c22584450c1a172c33641ad835a103c206840b010a020c03e836512b506b60d684ef0a06103c206840b010a020c03e895b000a30e406a86e30835141623e85468a0711a423984be89fb11d41db44ef8932250a272c2d511e506b60d689428847088413c43ad82c2020457941ad92b6254c0d688f3065622fa0d6c1ad12b50a8e12183ac835b0a8c24c8a1d084611f425e81ad1076044445f44238ba2090c49641ad893206b421184e509de3702278c4c1015e12fa277c2b7110208044ab849908fa103c206840b010a020c03e844b088a0d2c366869d0d3e28c420d860d08e620541aa83fe89cb112c2228c790ce506b60d681b50982118c42f44238616108a221c46f0d0d0d9623b80048403080441d88bf031a2d6c4a14201881e01f404280830816) (ReplayFast.packedGroup 6 0x3864506405f932606f402f816b1201017e0d988490002259c02f88cc83670d74466401b94e2006a0b6c64b05e905ae199826a82cf31a40174093812607241fc414b851a00ba02cc10b0486018c0ba838900b20f62075c39d0955035e01088a48197379c2af40c1867e00ba04fc02d105d015631681e4805b03ac4268841005a212406a805510961b8c0608839013e20fc23e816d0bee18c41f540c181aa1b8c34a815f05760a7c31885f6813f000c416884d0d2a21040b580c109160f7406588450752027c4d140c189f6142447a8828813f1e0c4ea858f0c020fc202ac02d1092213404f802d109221044268003105a1a240d98319106605ac02a854319f620a446d818d0295015602a883f109a210401688490d1205ac2838081108a030406b83a9041620e202ac02d1092210442680550d12059c0b5c47703d5059e001882d108200b4424884d00be01540d989f310521a2418c883319f6150c060814b971203ca095c15f05890156426802d013e2122023c227005d00b602a802d000620b4420884d01d60d441af883302ce212c34a812b18f61a3c41f8839031a0c344f085cd05ee12dc01782f1108a052c15b80c30c1e2e64324804682cf0d444268003105a210402a8167107e31ec361836910620d2c0c68085171221142e6844105e21f4c4f984971a99059e42683cb005a20e44208003105a06345c48167030a0194422405586a20c344208115109a0f2c001882d00aa030434486c9017e059e2e68cfe81831a3434480c10166355a02ac1b30d1200b441c8003105a21044268477031a256441981670f620bec208834b0b9a01546c8825111b601441578829049a20fa0b3c84102cb04541864161845205844ed412b8d2a18ba016c84d1082090c0c6838902ea10446e68b8919fe00b43d840eb908203ac42485cb0ba22c2c42240eb9082213406a80eb048620e42e7858c81d70594426409988fa12041a983d705ca03aa00ec1b716ce1c843cb812b02d6059c2ae85610132007421484e3083902260448281912a2294000840c811313642e488b30096225426d889f05462a2426385510502022414a88a300561e645ea8dd90549136e2e785d1115622bc040809e89b31a4c229c30b105a113e003889487d714bc54f42b9857231d41f580ca842b085401744498032003c00b839e888f0004422444583660e8a21ec8410002257a037c43d08d601ba21ec94108ae216a21cc6130cdd10de45585cf113d032e01880ca815302a40c682f684cb120c1324433800220b2091c621024510c66c18850883b1bf4109441187960bea207c39d0b4d0036538800c86730ce4017400d945e1c3c0068778881b001c41642a78ac2137c2af429f854e035414f43f1854e03540c4829f853e0ec433f4325838e0c9211cc23908f10f966008d7b10590f8e11a825087a71a2404886b91b7219021dfc23517710e9e1df80fd09550e6e23e84990951009e1d98027004604aa111c00304450d9607a830082e318042ce8599074e19b2017c87506a205c401742ab83121a12132c3b104c907461cd84e5098900be001802e80e71264646402f80e600bc44288731126017c0e8888b05560d1c1b486a113d62dc402842ab805e2214155887283a321e4039889107a620ac185802f110a21cc449805f109e00f41b2887f0b9e1a4c3e6875b174207441a382aa83a30d2c44986a1110e11f424c84771c121b4c0e884ba87a700bc442887301ea1074443417f8d16036a039c0730d2a224a06dc47d09020f9417880f5059e0142039c873005e221443c836510fe221c23e827f00e60c6c02884c901b6222c41584ad0b9e0c2c34983a50f8629d40bf436590f221cc017888506ca0f4c178870d031a23b21e9c82b01fa03a40a782cf071305d426d40eb8afa03aa155ca7105560bba1b2c87306b71354181402f800e00ba039c0730a5e147444182cb81221a3a039c27f07fe01ca155ca2f01fa1dba144c51d1645099627283948477160c6f0868e833f067c27c41ed810613e2071c5e701c5060e31b8625002d04c65f8886e81c7018c246844881af2fa4654408b800622aa003c1ed000d019e0718a54800f022c003818912e5001e00380d71a4a221c47c823b12de022c3b985c912ee06340988b6d1a8a0d44033827303060dec0254183869608ac32486c3025e1ef43ad837f060e229c6c9818303fa099206bc18d12ee2db414480d71ad6198c09c878c811725dc06b805d011608ec4b7800711f2063421c82ab16da09644b981830596229c1dd8886847708ec031824a84770f5c1bb413b80ba0252070c063091a04ea03fc4e70995001e0c6835b000e1044128400786b601fc0c6823b011a001c1a880e1041e087c5ad835f06c9001e1a8835f000d0d961ea83a30cc208aa1aec18d16b625ca0eec1dd039602521a9c48107410c8e20f846f09450c46228842114210c3e04085a28603018c26a813c85cf03a407e83d2854322544dc885284e3185c4ec40bb8176001a101c18d06a503ae2f28a8c802b063418d8085030a0c046b5848105420f7c06282e505b5002e005801501d20ffc256841f079902ee05d8d3311a206345c489768177234405d8bf5109a00044b582f101f621c4061830b036a03ac3aa8ba102830d2c1a840eb878a049c082830c817724146ca890511a205044ca80eb0646)))) (q (q (ReplayFast.packedGroup 6 0x9562978336832310640c8424b80060a02123c007003d0916183845282170c9c006408782160dec0954027810e1d7c0138268818b35ac0624129898e11f40af82a3048609142a181050abe04a422a8bfa848311dc05d405989aa01620a5c05f04ca052a11cc2390cf908de11b82a90289085e2be82171519089628f800c83d70aec1328275029506662398b3e82df12fc232826d0e51058e56488b081b3126c53640c982de2262002c3a90b2e1e9c3d2873113f2124c1d7848f01b203240b1828304c2098c002411d846207f203dc19900f60e6c08e41df83ba12541fc41d18ca20952004c0090175048e210845104d900263328695044a00240f58203048e2cec0e8848308f60b1c4878123049605bc04f81df135a27fa0b7c20702dd0746123800903a213f4120424b8c621a54332890f0b9e0b743f1424783d618c4112849d0032003c00b83aa83d71a541f840098012104a071c019001e005c06d839f01c5002631882250d2a07ac23d8019001e005c1d1839f001109063688677153d08ae24e846b11dd089634a864f0d9218843278a9f0c42120c243828483ef03ec0064133826602ea0ecc3131189033e3e8846b093a304c06786b883a7074c00640ef81de00320b6c16d0019054e26781528153001c054409986ee06140c6808106362cd404c41c988c600320b8ccdd0189059e0ec800c8263179c112408f874a1f2438487cb0e4a244c0b8407189321b52006ca23001901be1678014807b131c13d83fe801b0034038401581ea03a407e814f13e50036429803d10c60034098832910de01bc047886d03120d440c6831703ee00545578cff10d221740ff85cf11ad04c601e8863001a01bc047886d03120864354885306a2063418682eb07c206941498719025a05141c784b507ed023e436828f10a501be01e886310ae059c434808f0c1a01bc0d986ad0fb20bc451480f5162e0c2c414406f811e1aa401e8863001a08640378852811f059c434808f10ae00f4431800d10de04c4194860f056e214c1a8818d069607243aa87b507ea19bc016864901ea2db45ad80f30455072618681a5007a218c42b8a531452014458b869506160dd401682ad05c1059e01e886302ce21bc018801510a5059e110803d10c60614187800d0d52059c143825f031a214a0b3c221030a020401e88630b4e0c3c21d8665001a086414f89eb093e1ff2047c03d10c617242e585d110d2101442e406f807a218c006832910de059c3098351062e34e400a87d910d2294c2e58050807b01bc437803d011e20a45118240811f001c429403d90a621c40478665000e20a4000803d10ad054e0ba80630712042c1ec408f811e215c000882910da21c41db8852811f21b40c482d510e203546d6808f06be214a0a8c0f10e75023e217832d0d3e216a037c06f10a60724438406b82a2054c062806b012901be429806f000621445fc8001000e20a2037c06f1446215a037c2470d72091c43883eb000220a435486bb1b7201bc36486cd03ea216c27488530796063413f805d16da1de4125827305c901be245887106f2139c268806f08ee120c2f6832d012208ac047818d06e50fae0f589d70d7236e427387fe87a70ab40ee43b9884e169a1b5c00711890d1641c8001125d036e00c834480a3036c13f859100a22e8a1aec5cb051e006a1aac8b70693230c1a3c001105d09060008240867f0cfc4b14345802e003c0a787b0868703d44f9433f888e23f203eca0f00fa215a13bc43b087e129a017c80b005d07ce13b81f2867b09dc1e94291852200ba19bc593005d0a3e147802e8337066c01740c5818a00ba14cc299005d087610e802e862b0c54017406b80d600ba198c345005d06c613b81b0827304e4017410784ee041a195c8c1005d0c664d7802e838307040174205840a00ba04dc27701350c0e53d802e85f30dac017420d841a00ba009c013005d0bde70b802e85bf0b7c017423d847a00ba172c663005d0b6e1aa802e859b278401742c984ee0b6a15fc2bf005d0b1617c802e82fb05f4017426784ce00ba15dca61005d0a9613b8a72853f09dc3214287850e00ba14bc629005d0a56313802e851b09dc322427384ee1902135c343005d0996164802e84bb09dc139424d8c7600ba113c63d005d086613b8346841709dc1a442038c6600ba0f2c2cd005d06ce10c802e82db0cdc017416b867a00ba02fc331005d006e00d81e502d626440d988490036017c43683790006000418581b5115e259c466835118d205b41a58317005e00542da814c82d7006c0b581e59202080c466416b836605ac42441c986d20d420c5c44d017905ae00d8003000222bc4ae89668037006c466832b132501ce33c8296807b0d7c6a2826516a1006e480801b02d6233402f886d00e62124185803d1322264c00188af0d2a036c347818b01fa03a4222418b800622bc178864b061a04544b94073800622bc07a82f10772192a00dc901000622bc039801b109200044b3816d94e228bc506816c803736f400d407380e605ae4b38901000206cc42440739202000c457805f10da239c0b5884900e6086446682f101fa03a4506822f088a07f412e8d4f0616062c5d0416b800622bc2288303119901ce466805f068e048400188af0842264c34a8a9f01b61a3c2f7816b0c821fa421d8a0d00e60b3a0b5c0db13d6) (q (ReplayFast.packedGroup 6 0x78a13ac1ab03e20da211cc60d0f89072e018824106d213041e982ba82e720cc0b988f082fb0b9435d41118096044400f40e388de02f4251829504be0c1c06980e303e20a420b6c2870129057e1a5833a8263057c0988dad077d059e1088bf309c9056606984be82230444077415585aa062405b412583fa05f2084c16d02ce0a1415f8396811713040e58154807b00f40454103858e040a082c4c501a61a0a05bc0d50d0a36b423a83be807b00f447e88c9014b08441a8406783c23202026c1f3064900f6464833f12de042442280b705e6013423e8067048209d4137898700621a3c01e80a50e5e3062052c031014a1ada033c2f3021221140da8067016e041457f839b04de261c01881250d26049e3e6875b06c5049601883a914bd041623e82f302122114033804d01860054082849904de261c018827e820b11f40da84bd020a049c1e28755070e0e0415b834b024a09bc4c38031057504964c282bb0a0608e2084c0b7080625ba033c0b705e60de415c88c901ea35b40bf835b05e212b41e68125082e042403381a102b20bf205bc0b7093611cc2c3823912de11f416540b785e60de40dd83cb108a0ae413789870a3a14bc2c388c9006213ec0bf868f0bea02da1e5c007119106860fe82fc82b306840ac42f386f20f2c46482f1024a06345c4896e8433062410c4125843e083c3ba40c585020bea04dc09b05f501361bc81b3009a05ac1e582f2809b06cc1ec837911920bc406180f5002a211415c822f036a0314128804d05fe2dc4082834b175e04920e0c1b305e200541178d6b03810f66464833f86f2001c19f43cb81da07dc19f43bf81aa0c9c01c839e876f001c46743af892a0a541f443ab81da0bd201ec47d00790ea606a82d6874f0a541d8404981a6012205bc2a9016e0b5a1d1c6ad0c1a2332065c89f08b6032a187c081061e0a7c0fa81ab074303fc1b483d6873f0354154438f84220e521bdc3bf07f50dde601837f00120adc00d437594e200521b8c20f0e810db62528d6881a7035406941198d16076c0d580170892090425d84c3092a0a8c0d282890422046206bc00306da035a1b7c93b130e25a42e7836d87522a121b4c24105ad03ae24d845101ea003c00c8017074203aa1b1c6b105750d86000802c8673059c16e8396864f0a14141809485c3091445b413381ba20ba069c0d30be2062416b82a9090e06a420d40d3831210fc01c813301a600d601c813300690ae6422830b11f90a9637a890284a70624129428981b623ba11cc1db0356161a03cc211057500e634481db035600d622480fe800b001406a803105ae00d427386ba806b035401882a9050a0b1c1418095006a10540078449002e111419340058312001201ac63108da1a0a002c03101aa0aa419a82e106720a141638283012a04c403c823b0cfe36b434286010c4202ac67484dd054a096c0ff8039006a2cf400180d7113e225c3f7889b115610dc00241a787da0fcc144419f834e067a0c3caaf012901e60048031057218ac03c818703e208e2097c5cb025d0d7e52187c2822b000c47c8899116e11f41868d6d022a1e840e7827f00260bc2032c06511f90d6606a819281df11f424c8241097900fe077803e868302d40fe82a8817702d40fe80ba84ef11f413b850484130274104433b8c920aa2149c29305ad047e1768a71006a047c3d0433781ee03943d0433381da05ac177432d898213c40e3809483af075c17484c486530f7c6614327831203fa0cec46f0646179c25f819d04be0f7c5ba802a8433035433e415d82ba08620f3c15d03cd0c960ae84d08417057426941e382ba078a0c0c15d041505660ae815882ab05740aa400d830200320b5c16b001909ae135800c838f071c00641d783ae003218bc45700190c1e238800c85d3128400641c5838a00320bbc177001903e607c800c81ef03dc006417b82f600320eac1d500190b9e299800c85cb0d0400642e18676003216ec3330019039e073800c81cb039400640ed81da003216dc531001902ee36980ba85af1b2405d42bb8d9a02ea154c6cb01750a8e36880ba852b120c05d41f583ea02ea149c65b01750a1e1b680ba850b0d8c05d428386c202ea140c36f017509ee1b880ba84eb154405d421b843602ea11dc359017508461af80ba81ab035405d41fd86d202ea0edc69f017506ae34e80ba816b1a8405d40b1861602c2029c3fd0169008e011805280171204005414b8366052a0cdc2d7026105860408160832b0b54221406d80f201b207ec18907cd03ee1e7819a81bb0c2c45b4013847e1a2c34481ab01ea03ec07480fd0f4222dc167822f16e2076c11d81fd1ad633bc18b880904ba004c06e82db11e2065447e41db8d1208bc5b883171b2d0656419800d0d2a1a844818219032a06664808117851e22da06ec47d0932045c0ed80b501ba09d407e87a10332202410841db847e0ba41d38013100e2c9c17881db093606cc47786a30431004e11f8689035603a43d0822f16e208ec0fe8cef062e097404a8061002509d624c847d022e08fc34480b501ba06ac07e87a1045e2dc411d8cef062e09d41ba809508e611dc278421185a2046c44c88b7080203744f580fd047e08443d042758d1623bc2758c5e84db0b9c3f44263864a0032130c6490a7602ea12fc47b0175045e08b848509790936126829501b5) (ReplayFast.packedGroup 6 0x9ca010c0e90079006600580a5119e002c00c8167071e0b54012801a8033002c01080190016009427280330315009601e860d0b9600640058395055e09941d882950546192406384388033002c00c802182aa006a00cc019009200f430b806f00160c9c0f082110476172c0338181118a009424a84910932008468c8011107101260058155009101de03b8896809301bc005832703c2084401e801b0b961834462806700be009424a83e50006058a012c4f1038602f427d84550d661f6c384866d0c92046416b401980de002c19381e1050a0ec41418211007a01ec03e801b004a11d408284c503ae07c427d83070092072400787290032005c0ca8d650ed901f61d885cb118a019c19c807d07ca09c40b1407d892a077c0bd832c80f70424005406f80160844019c241118900ae1c98391039a0ed2012c5c9016d004e0d581f50551003624c824101de01ec260400b807a002c009800d0012006c2e58025005600cc60c809e8067002400d83bb062211442ab844e805700c41a680c1052e089c122802b013e000c06d81b504be049c044402b80620d34113829704ea01f2012c009003600c4270826b05ca0adc1dd844f013e02243e687c90eb61c241fa815f025d0036009800b019e000c01288b1119e035c062800d036a00ac0ae81fd06a100ae18581210366070403782f10b92055c077400d81ae05fc6b681c903ee034c0858263095a107c01983cd001a105c5b5830c804b002c067830b024200f40098025036a00ac30b80c9033e038e46281410299032630b8149003500ae090802b0192006c0cf812103662314037c06f05e103261858ac88057000c090802b0036067c453402b80060d7c0444025819e0484009800b0392038c07581f70736009400d802b07ae05c4462402b83ee072420f8323005612bc4038ad304c607c406481d105510096185803d056e34243a9837f06960092075c0e30016000c01e89b50111038e0058003007a004c04580e10c021834148801a81c32d0c04440d786ea0bba069c1c903ee12a2067c09f00260444009845101ea0ff439e84a9027a03ac0ee848903560a4a03ec12304be01f43df40c9883e034c0ce408b82d607dc1954013801602e4000809f000e004c00580b90002027c01888c5000613b404580e08027002c05c8001002600b41a34013802602e41db803d01360dac123849504822d8400388bd0962033a04dc6170b9e1baa038c0d50555004e00580b90002004c0168348802700f400583b700e2001c24a82410172026c00d81e50192004c28a88bd0b9e035c30082908027090424a81d30666004c26082450b9e13ec44740c988de056422140138036001c00988bc8137001c05c85cb0c1a032404d851501ad0326120849516c2001c10688bd019e007a04dc333003d01c61b5843c8027074c24680e2801722dc168801302e6122c0388031001210841a681f30016090424c836902de09da005c03d0012006c2e58421106603246b6817f059e09b400587a080e305cc09c88b70026026c1208071034635b411f87a102ba07f45b8409b82e604e445b82d10026000c44c823f013605720b9c139116e0b44009803d017205cc4818031001223e4120836905760ab413d8095000622640be86b70bda09cc0c68435171213140e780a7079e09420bec03d00260b4409c80b902e6240c01888f906d207d411541739a2a20ca04dc09b1a06068209cc13903920b444198013007a05cc018800902fa006c2e580c882e704e40e482d1106605cc184889903ee0e6c47c418b84360a8a0b9c03d002604e40e488b705a206944808173113207dc6b6817f095212b420f83cd08d210ec10c41738392081c0c58172827304e4018831702fa068a0c9c27b051504e605c81c71202240c45b8013007a23e4120819311e2179c2378491027212fa0c9c2410c2e173c06b818d061a0d4406a84fb032612d4140832c838f240c1688833116e004c332806511e20694184889911f2090424886d5039e05d40c6835105020b220d2c03d0b96004c083c6930f8627b4083416f8bda05ba0c5c0d5064611bc0e383288273004c1748307009223bc0f8867c81d3172c00d40e1801200c4120849503960da415d846b055a025c4e2818a819f0904031848d02ea054c121838304b605441d783b4811709041b482bb055a025c1b981a501c1004e0098903019e068a03ec42108a20c44045401380fa068c0d98139192e04cc6b682f102fe03a400984450d1d04e609c807d007a0b445648901033e23e209cc1a3036601f40fb82f0818b08cc062407d8272068c03e890105a20a3c099407d807a02e403e842b03330b444194171831a0d6209cc0031132066405c807d0a2a00f42e58238818709fc05c407d817200f41438171036605ac17a83ab01860cdc099822f05f60bfc54d8d6b00fa0a0449181390fb2018457b8b9911e105c614380b911320b8408d81d302e2298c162429181aa0cc20b8c06511e20b14246806302e10a1e14381179202045c0d14287817200f42e5827f834605ac34987c313da01f417740c18062030427040d983b606ac06d402b883e036406d802b08e612ba13ac0b504461382116c22d118903ae23980ea83c709ec04a409b816a0d040fe809b0641033e06080ce833f0904077847d0932140c13a828903b6126c0cf84c109e2))) (q (q (ReplayFast.packedGroup 6 0x2c01e8019003a005c01380330045009e1f08351018a09ec09d4023807a002c00c8015002e008c05c80f507fa22f446785cf0226354a011c00100161424245803d003a006400a801706de026c03340178062062406a839f06fa0b5c06f81a907be01c46d6847900ba00fc4e24015801600f4000801d002a172c374809f002a0064000801d001600f4031801702ea008c05c80f506ca0d6c26a805919be0f0420480a300fe079c10580ad03b6279c12c80b305ad005e0318019002a000400e800b007a05d401180b901ea0d6c26a805907fa0b8c1e084090146027400b40238b96183c2848a85074a001c0ec401580160064000801b004600a42f38027017203541be8015005a25d41378840805300a400c40338c2e0eda014c0630036035403240238036008c01380b90062179c06a839f06fa0b5c0cd8015035202540168329046e069c265402789160182011c03100460f7c06a839f03520b5a011c0630062179c12c80d5031a008c1cf80fd0065008e05a80d5073e03f40cd816c8033000400e800b007a009c00d8023048e006403a4027848a172c373402380620914000801d0036000c04487cd0eb6012c1bb4001808a0004001889905ca22dc08f82ee800300a4022802305ca035c05c8001013d008e0058029007a011400e82450496122c026801b0042183c1dd82b7105a1fbc0df808904fa1f343e4845b08be11643ad84610e120e14097829d004e063c0118268804f1f342308026809b09140188003105a06fc04487cd0eb60e04025c34b073d00a601482d0807f0e7c13d83048053011401f82e5005100fe022824b05ce00fc0254045803a002c01e804d0036016c022804f10960a94035893b00a6233a035c1bf0b9e1a4c3e6875b00820e02027c6170032013c03581f701aa00b403780778266014e1f08351018a014a037c09f037e038a035c0b900c30d841aa405380c2078a027c04f03ee01ac41c88bd1ada0bc4029820f099a05940a7406b8b9e34243e1869300d30c2c04f404f8172026c1a2402d88fa131c095844b0955006600f8019005901161db803d003a013400d824701da01a405c83fd009e00f400e804d0036091c0348045017101a604d806701aa021c1b54067800e22f2032c08707c2231202dc04d00360074005803d0006226402d81f7116e0bc406281cf031a0d646b58b89030e0f5a02dc9030c2e02e428386b30fb22bdc52988b7018a016c2e783e1031a23c40308d6b0129016e05c88b70a0e16444d188f903fe23c40c98146809b00f400e800b0b96013402d80651b7e212a032c0b1013d016e01e85cb003a240c001889900b60454083405b8172019447888b711f206340ba838902022e2419b80f2809b002c00e803d05a20eec227804d01da0ff4022804f86ca1354254817716310116022836a809b0edc05c85cb0c1e026c28386ed000e012646283a5062622f2014c0ed05dd0076024801d0036080c148401d809a0124005803d009e0b3402d85cb037600c4122824b0916000c4fd87ef1136225404487cd0f861f2c3e4875b0e4629d43cb87090a1a019c1118a9703720e0403b82b306960d3c0d6817904021d8c37d801d0c06163c5dd80290766116c64882610cd9019e018824b000606ec04487cb0f2e14343e18a750f9a1c8c3ad89fb11361fbc24582450b9609540338077180606bc54b81b9053606b40bc82010ec61bec3c7801d0c06163c5dd802907660f74065401d842614040a1801d02d20334034406783fa049411e8267063a0a242798083017602fc059806a80b70b34123404f809a0124166826b0062092c17386ba809b012400182cd11310126001804f1162012400d828f119d0126026800b009e012400188b102421bd40d98001017206fc01e85cb0d261f343ad88cf05e200546a78380809f012402680010172002c001803d00b6006c137808b112a006613780010172000c090818901aa0bac0c6812d06fa05143468019009e227c03383ee809f0f4400180890f961e5c39287c313da1f343ad889b0fde0c2c0df83dd0b9e0af402783d700de225c1c08607194e2f240f7406f83fa02ec25c832e80cf0b6c11280da80b70124005803d009a000405c80030c1a09bc04580e0809b01341db884a809b0124005803d009a016c03785c900f2173c2e4801b0006113c0e0806680df016c0378245013e06cc64b4079800620bc0e0882c80df01e40378003011620b2037c0790666091a02dc01b0172092c02d889d0b9e0d74037405b8366079403d807d026620e40a385e704f60dc412d82fd00b6343a03ec303051e22f203dc1b30a0e07944d1825315ee20bc3ec8ba9066501e609f869280df20bc033c30311790136024800b007a027c2e5860d000601342298333000e0dac03380b901ea132411640678c1a0dac0038bbf14de22f422a824300c605d42678406809b172c33286930f8627b400383a28093045c481803d033201242e5811515690126005803d017201246898003113201341ae88b6809b000c44c801b01860a3c06e4049807a000c215889902d60c62019c6df05ad00ae6dc86b9009a1aea00cc0e701f2053a005c00b003200c4015804909ca0e2c019404980160064018804900f20e9c1c7404980560cd400f402b80ce0c9c015403384360aa2015c031072600ac15184890d75009635c8db90bda) (ReplayFast.packedGroup 6 0x10ec005804b009a08c41ce8059006e010c17681df00e5002e0008017003e0d540068047007e0064012843b003a002c0328d8700260a7a00ec03f01aa062400e846f005a013c01a4013864e004a00ec01d007e03540288038803b00fc06a83a0803710cc44c4017803e005c00d8047007e00640128001009601341188d930739006e0008354802f007c015801f000200fc0238019001a005c0128601074a00a416e88c3119e034441740158436005200bc001007e012c0268019046a08c401283fb073a054402c80f10086015c26b83b1021e04d2006c019008100060068000802300c40084001918a000401f803118f5005611a8044801b003400040118042009c674400d8062017a000c003001a004400b801500b6014c01e817500c201640d98353000209b42f8829e802b006c02d803f03120074031801500c201241a982890002020c1ed84eb1a7a29a200ec01d00460092000c31b00010196187800080c706440004061842e000202fc0990001017617c800080b702a4000405982c2000202ac1830001014e1d6800080a30154000404f80da0002026c4ef0001012e23380008087010c0004049963a0002023c185000101161ab800080830e64000403f8102000201ec279000100ee127800080670d9c000402f93d60002016c15b000100ae63e800080532d7400040278c4a0002012c5a70001008e1148000804318dc000401d878e000200cc221000100561de8000802300344588017000e226404487c313da00440fc800101aa0212008c001113202040088019049a0872008c899105a09bc0088014802f0294006401180020ef41d68279005e085423f8225002212b2006c895001a005c00dc00101ea02040c28b35044213bc216840e802f000421180010102061459a822104ae08c41a182f0802b000444c808905be005c0de400d801a22c409080148033076c12f849b08fe07b200ac0010102061459a82210b4e09e412b83c305e20ee4118849f06da0ffa006c015112a007401180250002108c0908081030a088401085a707ae0f0c00c815d00360db4006402584de22da011c1210002011c0408185166a0c5417b82050512076c23f89e71c320e7200ec001011607dc00e81c908460e6c1eb8021800202040c282210732169c07f83c301aa07d414f401d800203740908081030a08841cc85a70c020f0c45b806f01b231ea00dcaed000100660008081016a31ea00ac0150cca0a8400c801f001600042118081030a08842d383c3061d006600088950016184c6a584231179005e000889f043a0c542e8845b011d0056000801b010206140c882a101aa0efc16c8249016e1a1430084551a8d00460fb8430800b11342624001800a008c000800b8366099402f8299072e08ec19380fb0142029c0a585f303d5001601e8005002e006c3078015000202940058011003204343ee8797003a00844178d4b1179008641788c51186102c64f401d9a3220ba00cc0a5119d005e011800108ba03540c482d5026219fc6d68685051a0efc01c80ab071a024412d83d7043e18bc1ea4011802a000401180a5007a001400580110036008430783b70a1e006400b88c301ea0ff446284c9063e1cf4049813d07620f8c1fd4017804a005c4af84cf00c605d400e813c804b03d4078815312bd00665df80490dd9005e0ba830107f60b0c1bd40118046000406a818905aa00446d68685077e02bc05581fb003100560118017000100160118001001600c44de8b3b066a001421f833d004a09cc15482d7050a01fc00a8c7b0055008e00080a5003d007666f83b106f50066000800b0312035416a80711b5a04c433f839508f200e40d882850b1604dc16b84b30995005e16e801705a60ec419381c50725005e16e8391072e075419340159366299c07280f707a900460088391084a0e4a008c28502060c9a000c00b007a00740008015003223c400882d11066286405c80230f8629d44f68017021a240a011c5cf022a1a4a00bc03105a2009c44c8833143202e430785cf00a222da008c00b002a0064478803d0b9e000400e801b002e000c44c81890046240c30b850f0d6600443ec80b914a622dc2c8818d1ada07fc12b4023803603540c48031073e0b5c0d483df00e219fc6d684790156303c04683e109ce07a41b94019802a000400e800b007a00642e58023120604343ec8a2905a220cc6898693022a02e2011c03105a2008c05c8027113223e423e84c704120f22013c11b171d008e168883302ea172c3328509004622640138133031a031416481cf171223e2013c693124e1f0a011c2070f01006601e801500020074005801b002e20cc0db80770032240c30b850f0d66344c3ef87dd017211843cb812911f1006600d80d500620e7c0cd82d70352025414088b6802f0b4400ac001003a002c01e8019002a005c2e586e9013e0adc2e5860f0376001c45e853f123e1eec05c879701ea2b9c1fe88c509f600ea00bc0150016000400e81bb007a006c00b8023004e173c0c480d50052180430c86170c12208449282a50d262e7c3e687cb055e0ac415a875b0f2e1a0460184550abe0a9c0cb82c0805301a42e786930f9a1f0c3ad89ed1806363c0204027927609bc41c40238036005c0348031001600040dd801d01aa0e7c16b834b0a8606a41bb83df0eb2295c0384017802a)) (q (ReplayFast.packedGroup 2 0x16c017803b1535000600280070012000405c8003003500260528005802e002c00f802b001200c401f805d003200340198021004e0054008825d002600741ce8059001e127412f82bb138a025c002401d8062279c02a4013803200fc08e401183d21274008400b803e005c000803f008e00640068015004a) (ReplayFast.packedGroup 0 0xa001c0008005031a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2364930 : (runProg 6 (evenMask 217) (s2364930,get4 s2364930 0) p2364930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h59 h60 h64 h84 h89 h92 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2364930 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3914,(R u1 Z7 1),(R u1 Z7 1)⟩,Z869,Z1866,Z2753⟩,⟨⟨(R u7 Z312 7),Z4006,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1100 u30 30),(R u121 Z2100 121),Z2908⟩,⟨⟨Z488,Z4075,Z488,Z488⟩,(R (R Z1392 u92 92) u123 123),Z2333,Z3384⟩,⟨⟨Z700,(R Z4152 u63 63),Z700,Z700⟩,(R (R Z1629 u30 30) u64 64),(R u121 Z2529 121),Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z905 84),(R u101 Z1899 101),Z2781⟩,⟨⟨(R u71 Z362 71),Z4023,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),Z2154,(R u121 Z3144 121)⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,(R Z1499 u89 89),Z2365,Z3456⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3952 u43 43),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z999 84),(R u101 Z1941 101),Z2802⟩,⟨⟨(R Z436 u89 89),(R Z4040 u27 27),(R Z436 u89 89),(R Z436 u89 89)⟩,Z1212,(R Z2221 u123 123),Z3251⟩,⟨⟨Z605,Z4115,Z605,Z605⟩,Z1545,Z2381,Z3569⟩,⟨Z778,Z1754,(R Z2642 u123 123),Z3858⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3970,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1028,Z2034,Z2856⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,(R (R (R Z1310 u25 25) u30 30) u58 58),(R u37 Z2285 37),Z3325⟩,⟨⟨Z659,Z4133,Z659,Z659⟩,Z1588,(R (R Z2461 u44 44) u64 64),Z3633⟩,⟨Z804,Z1834,Z2685,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3921,(R u65 Z19 65),(R u65 Z19 65)⟩,Z884,Z1870,Z2760⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,Z2112,(R u121 Z2939 121)⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,(R u60 Z1410 60),Z2342,Z3403⟩,⟨⟨Z704,(R Z4157 u63 63),Z704,Z704⟩,Z1634,Z2554,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z910,(R u37 Z1909 37),Z2788⟩,⟨⟨(R u71 Z366 71),Z4027,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),(R Z2166 u122 122),Z3158⟩,⟨⟨(R Z571 u44 44),(R Z4101 u63 63),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1533,Z2369,Z3488⟩,⟨(R u71 Z751 71),Z1726,(R Z2592 u122 122),Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1006 84),(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨Z447,(R Z4044 u27 27),Z447,Z447⟩,(R u84 Z1219 84),Z2253,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z628,Z4119,Z628,Z628⟩,Z1551,Z2411,Z3608⟩,⟨Z790,Z1759,Z2647,Z3862⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3974,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1053,Z2051,Z2875⟩,⟨⟨Z476,Z4063,Z476,Z476⟩,(R (R Z1314 u30 30) u58 58),(R u101 Z2307 101),Z3333⟩,⟨⟨(R Z676 u30 30),Z4138,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1592,Z2470,Z3651⟩,⟨Z809,(R Z1843 u44 44),(R u37 Z2710 37),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z894 84),(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨(R u71 Z328 71),Z4015,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u60 (R u59 Z3061 59) 60)⟩,⟨⟨Z529,(R Z4087 u43 43),Z529,Z529⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2346,Z3427⟩,⟨⟨(R u7 Z716 7),Z4163,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1654 u92 92) u128 128),(R (R Z2563 u49 49) u58 58),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3944,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z947 84),(R u101 Z1932 101),Z2793⟩,⟨⟨(R u71 Z370 71),Z4032,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1184,Z2201,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z576,(R Z4106 u43 43),Z576,Z576⟩,Z1537,Z2373,Z3534⟩,⟨Z764,Z1732,Z2624,Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3962,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1999 71) 101),Z2836⟩,⟨⟨Z453,(R (R Z4049 u27 27) u63 63),Z453,Z453⟩,Z1224,Z2260,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z641,(R Z4123 u51 51),Z641,Z641⟩,(R (R Z1579 u27 27) u63 63),Z2420,Z3614⟩,⟨Z796,Z1765,(R u60 Z2664 60),Z3868⟩⟩,⟨⟨⟨Z288,(R Z3979 u63 63),Z288,Z288⟩,(R Z1072 u69 69),Z2055,(R Z2883 u64 64)⟩,⟨⟨Z480,Z4067,Z480,Z480⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2316 101),Z3351⟩,⟨⟨Z687,(R (R Z4142 u43 43) u51 51),Z687,Z687⟩,Z1598,(R Z2484 u128 128),Z3658⟩,⟨(R u65 Z840 65),Z1848,(R u101 Z2734 101),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3929 u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z901 84),(R u101 Z1892 101),Z2772⟩,⟨⟨(R u7 Z335 7),Z4019,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1132 7),Z2144,(R u121 Z3137 121)⟩,⟨⟨Z540,Z4091,Z540,Z540⟩,(R Z1494 u89 89),Z2358,Z3437⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),Z2573,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,(R u101 Z1936 101),Z2797⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z4036 u27 27),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1202,Z2214,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z596 u92 92),Z4110,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1541,Z2377,Z3563⟩,⟨Z772,Z1750,Z2632,Z3830⟩⟩,⟨⟨⟨Z182,Z3966,Z182,Z182⟩,(R (R u84 Z1021 84) u92 92),Z2025,Z2843⟩,⟨⟨Z458,Z4054,Z458,Z458⟩,Z1228,(R Z2270 u124 124),Z3319⟩,⟨⟨(R Z649 u69 69),Z4129,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1583,Z2435,Z3618⟩,⟨Z800,Z1814,(R u84 Z2677 84),Z3876⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4002,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1079,Z2059,Z2889⟩,⟨⟨Z484,(R Z4071 u43 43),Z484,Z484⟩,(R (R Z1388 u89 89) u92 92),Z2325,Z3372⟩,⟨⟨Z695,Z4147,Z695,Z695⟩,Z1606,(R u121 Z2516 121),Z3668⟩,⟨(R u65 Z853 65),Z1855,(R u101 Z2742 101),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3916,(R u1 Z15 1),(R u1 Z15 1)⟩,Z871,Z1867,Z2754⟩,⟨⟨(R u7 Z315 7),Z4007,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1101 u30 30),(R u121 Z2102 121),(R Z2909 u128 128)⟩,⟨⟨Z491,Z4077,Z491,Z491⟩,(R (R Z1393 u89 89) u123 123),Z2335,Z3385⟩,⟨⟨Z701,(R Z4153 u51 51),Z701,Z701⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2532 121),Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z906 84),(R u101 Z1901 101),Z2783⟩,⟨⟨(R u71 Z363 71),Z4024,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1167 71),Z2158,(R u121 Z3149 121)⟩,⟨⟨Z557,Z4096,Z557,Z557⟩,Z1527,Z2366,Z3458⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1000 84),Z1957,Z2803⟩,⟨⟨Z440,(R Z4041 u27 27),Z440,Z440⟩,(R u84 Z1213 84),(R Z2222 u123 123),Z3252⟩,⟨⟨Z609,(R Z4116 u43 43),Z609,Z609⟩,Z1546,Z2382,Z3570⟩,⟨Z785,Z1755,(R Z2644 u123 123),Z3859⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3971,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1032,Z2035,Z2858⟩,⟨⟨Z470,Z4059,Z470,Z470⟩,(R (R (R Z1311 u25 25) u30 30) u58 58),(R u37 Z2291 37),Z3327⟩,⟨⟨Z670,Z4134,Z670,Z670⟩,Z1589,Z2462,Z3635⟩,⟨Z805,Z1837,(R u84 Z2686 84),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3922,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z887 u20 20),(R u37 Z1873 37),Z2762⟩,⟨⟨(R u71 Z320 71),Z4011,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1122,Z2117,(R u121 Z2940 121)⟩,⟨⟨Z523,Z4084,Z523,Z523⟩,(R u60 Z1413 60),Z2343,Z3422⟩,⟨⟨Z705,(R Z4158 u51 51),Z705,Z705⟩,Z1635,Z2557,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z915,(R u37 Z1910 37),Z2790⟩,⟨⟨(R u71 Z367 71),Z4028,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R Z2167 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z572 u44 44),(R Z4102 u63 63),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1534,Z2370,Z3505⟩,⟨Z754,Z1727,(R Z2593 u122 122),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1008 84),(R u37 (R u7 Z1974 7) 37),(R (R Z2831 u51 51) u63 63)⟩,⟨⟨Z450,(R (R Z4045 u27 27) u51 51),Z450,Z450⟩,(R u84 Z1220 84),Z2254,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z631,Z4120,Z631,Z631⟩,Z1553,Z2414,Z3610⟩,⟨Z791,Z1760,(R u60 Z2658 60),Z3863⟩⟩,⟨⟨⟨Z285,(R Z3975 u51 51),Z285,Z285⟩,Z1054,Z2052,Z2878⟩,⟨⟨Z477,(R Z4064 u63 63),Z477,Z477⟩,Z1331,(R u101 Z2310 101),Z3335⟩,⟨⟨(R Z678 u30 30),(R Z4139 u63 63),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1594,Z2472,Z3653⟩,⟨Z811,(R Z1844 u44 44),(R (R Z2722 u49 49) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,(R u101 Z1889 101),Z2768⟩,⟨⟨(R u71 Z330 71),(R Z4016 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z531,(R Z4088 u43 43),Z531,Z531⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2347,Z3432⟩,⟨⟨(R u7 Z719 7),(R Z4164 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1655 u92 92) u128 128),(R (R Z2565 u49 49) u58 58),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z948 84),(R u101 Z1933 101),Z2794⟩,⟨⟨Z386,(R Z4033 u63 63),Z386,Z386⟩,Z1191,Z2203,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z583,Z4107,Z583,Z583⟩,Z1538,Z2374,Z3545⟩,⟨Z768,Z1734,Z2626,Z3827⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3963 u27 27),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z2000 71) 101),Z2837⟩,⟨⟨Z454,Z4050,Z454,Z454⟩,(R u84 Z1225 84),Z2262,(R Z3263 u123 123)⟩,⟨⟨Z644,Z4124,Z644,Z644⟩,Z1580,Z2427,Z3615⟩,⟨Z797,(R (R Z1791 u43 43) u51 51),(R (R Z2670 u20 20) u51 51),Z3873⟩⟩,⟨⟨⟨Z290,Z3999,Z290,Z290⟩,(R Z1073 u69 69),Z2056,(R Z2884 u64 64)⟩,⟨⟨Z481,Z4068,Z481,Z481⟩,(R (R Z1339 u89 89) u122 122),(R u101 Z2317 101),Z3352⟩,⟨⟨Z688,(R Z4143 u43 43),Z688,Z688⟩,Z1600,(R Z2485 u128 128),Z3661⟩,⟨(R u65 Z843 65),Z1849,(R u101 Z2736 101),(R Z3905 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3930 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z902 84),(R u101 Z1895 101),Z2773⟩,⟨⟨(R u7 Z340 7),Z4020,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2145,(R u121 Z3138 121)⟩,⟨⟨Z541,Z4092,Z541,Z541⟩,(R Z1495 u89 89),Z2359,Z3439⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),Z2577,Z3764⟩⟩,⟨⟨⟨Z87,Z3949,Z87,Z87⟩,Z961,(R u101 Z1937 101),Z2798⟩,⟨⟨(R u65 Z415 65),(R Z4037 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1205 u20 20),(R Z2217 u123 123),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z597 u92 92),Z4112,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1542,Z2378,Z3564⟩,⟨Z774,Z1751,Z2633,Z3831⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3967,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1022 84) u92 92),Z2028,Z2847⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1232,(R Z2274 u124 124),Z3321⟩,⟨⟨(R Z651 u69 69),(R Z4130 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1584,(R (R Z2456 u44 44) u64 64),Z3619⟩,⟨Z801,Z1817,Z2679,Z3877⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4003,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1083,Z2060,Z2897⟩,⟨⟨Z485,Z4072,Z485,Z485⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2329,Z3373⟩,⟨⟨Z697,(R Z4148 u51 51),Z697,Z697⟩,Z1614,(R u121 Z2519 121),Z3670⟩,⟨(R u65 Z856 65),Z1858,(R u101 Z2745 101),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3919,(R u1 Z16 1),(R u1 Z16 1)⟩,Z873,Z1868,Z2755⟩,⟨⟨(R u7 Z316 7),Z4008,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1104,(R u121 Z2106 121),(R Z2910 u128 128)⟩,⟨⟨Z493,(R Z4078 u63 63),Z493,Z493⟩,Z1406,Z2340,Z3386⟩,⟨⟨Z702,Z4154,Z702,Z702⟩,(R Z1631 u64 64),Z2537,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3937 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,Z907,(R u101 (R Z1904 u69 69) 101),Z2784⟩,⟨⟨(R u71 Z364 71),Z4025,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),Z2161,(R u121 Z3150 121)⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,Z1531,Z2367,Z3477⟩,⟨(R u71 Z748 71),Z1712,Z2590,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3954,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1962 7) 37),Z2804⟩,⟨⟨Z443,(R (R Z4042 u27 27) u43 43),Z443,Z443⟩,(R u84 Z1215 84),Z2250,Z3253⟩,⟨⟨(R Z621 u5 5),(R Z4117 u43 43),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1547,(R (R Z2408 u43 43) u63 63),Z3589⟩,⟨Z787,Z1756,(R Z2645 u123 123),Z3860⟩⟩,⟨⟨⟨Z189,(R Z3972 u43 43),Z189,Z189⟩,(R Z1046 u5 5),Z2048,Z2859⟩,⟨⟨Z472,(R Z4060 u51 51),Z472,Z472⟩,(R (R Z1312 u25 25) u58 58),(R (R Z2299 u41 41) u61 61),Z3328⟩,⟨⟨(R Z673 u30 30),(R Z4135 u51 51),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1590,Z2463,Z3641⟩,⟨Z806,(R Z1839 u44 44),(R u84 Z2689 84),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3923 u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z891 84),(R u37 Z1879 37),Z2764⟩,⟨⟨(R u71 Z321 71),(R Z4012 u51 51),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,Z2135,(R u121 Z2942 121)⟩,⟨⟨Z525,Z4085,Z525,Z525⟩,Z1447,Z2344,Z3424⟩,⟨⟨(R u7 Z707 7),(R Z4160 u51 51),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1646,Z2560,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z942 u20 20) u27 27) u51 51),(R u37 Z1912 37),Z2791⟩,⟨⟨(R u71 Z368 71),(R Z4029 u51 51),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),(R Z2168 u122 122),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z573,Z4103,Z573,Z573⟩,Z1535,Z2371,Z3506⟩,⟨Z758,Z1728,Z2621,Z3816⟩⟩,⟨⟨⟨Z141,(R Z3959 u63 63),Z141,Z141⟩,(R u84 Z1009 84),(R u101 (R u71 Z1988 71) 101),Z2833⟩,⟨⟨Z451,(R Z4046 u27 27),Z451,Z451⟩,(R u84 Z1221 84),Z2256,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z632,Z4121,Z632,Z632⟩,Z1555,Z2415,Z3612⟩,⟨Z794,Z1761,Z2659,Z3864⟩⟩,⟨⟨⟨Z286,Z3976,Z286,Z286⟩,Z1058,Z2053,(R Z2880 u64 64)⟩,⟨⟨Z478,Z4065,Z478,Z478⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2311 101),Z3337⟩,⟨⟨Z681,(R Z4140 u43 43),Z681,Z681⟩,Z1595,Z2476,Z3654⟩,⟨(R u1 Z817 1),Z1845,(R u101 Z2729 101),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,(R u101 Z1890 101),Z2770⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4017 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,(R (R Z2142 u41 41) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z535,Z4089,Z535,Z535⟩,Z1475,Z2348,Z3433⟩,⟨⟨(R u7 Z722 7),(R Z4167 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1657 u92 92) u128 128),(R (R Z2566 u49 49) u58 58),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z950 84),(R u101 Z1934 101),Z2795⟩,⟨⟨(R u1 Z392 1),(R Z4034 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,Z2205,Z3204⟩,⟨⟨(R Z593 u92 92),Z4108,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1539,Z2375,Z3550⟩,⟨Z770,Z1735,Z2627,Z3828⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3964,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1019 84),Z2011,Z2839⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,(R u84 Z1226 84),Z2264,Z3317⟩,⟨⟨(R Z646 u69 69),Z4125,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1581,Z2430,Z3616⟩,⟨Z798,Z1799,Z2674,Z3874⟩⟩,⟨⟨⟨Z293,(R Z4000 u27 27),Z293,Z293⟩,(R Z1075 u69 69),Z2057,(R Z2885 u64 64)⟩,⟨⟨Z482,Z4069,Z482,Z482⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2320 101),Z3353⟩,⟨⟨Z690,(R Z4145 u43 43),Z690,Z690⟩,Z1603,(R Z2486 u128 128),Z3663⟩,⟨(R u65 Z847 65),Z1850,(R u101 Z2738 101),(R Z3906 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z903 84),(R u101 Z1896 101),Z2776⟩,⟨⟨(R u7 Z341 7),Z4021,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),Z2150,(R u121 Z3142 121)⟩,⟨⟨Z544,(R Z4093 u51 51),Z544,Z544⟩,(R Z1496 u89 89),Z2361,Z3443⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),Z2579,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,(R u101 Z1938 101),Z2799⟩,⟨⟨(R u65 Z418 65),(R Z4038 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1209 84),(R Z2219 u123 123),(R Z3209 u122 122)⟩,⟨⟨(R Z598 u92 92),(R Z4113 u63 63),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1543,Z2379,Z3566⟩,⟨Z775,Z1752,Z2636,Z3832⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3968,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,Z2029,Z2850⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,Z1288,Z2276,Z3322⟩,⟨⟨Z652,(R Z4131 u63 63),Z652,Z652⟩,Z1585,(R (R Z2458 u44 44) u64 64),Z3620⟩,⟨Z802,Z1818,(R u84 Z2680 84),Z3878⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4004,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,(R u121 Z2093 121),(R Z2906 u128 128)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2330,Z3380⟩,⟨⟨Z698,Z4149,Z698,Z698⟩,(R Z1627 u30 30),(R u121 Z2523 121),Z3689⟩,⟨(R Z859 u89 89),Z1859,(R u101 Z2746 101),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1869,Z2758⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4009 u43 43),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1117,(R u121 Z2109 121),(R Z2911 u128 128)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4080,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u60 Z1407 60),Z2341,Z3390⟩,⟨⟨Z703,Z4156,Z703,Z703⟩,(R (R Z1632 u30 30) u64 64),Z2553,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3938 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,(R u37 Z1906 37),Z2786⟩,⟨⟨(R u71 Z365 71),(R Z4026 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),(R Z2164 u122 122),Z3155⟩,⟨⟨(R Z569 u44 44),Z4100,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1532,Z2368,Z3481⟩,⟨(R u71 Z749 71),Z1724,(R Z2591 u122 122),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3955 u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1003 84),(R u37 (R u7 Z1971 7) 37),Z2805⟩,⟨⟨Z444,(R Z4043 u27 27),Z444,Z444⟩,Z1217,Z2251,Z3257⟩,⟨⟨Z626,Z4118,Z626,Z626⟩,Z1550,Z2409,Z3591⟩,⟨Z788,Z1758,(R Z2646 u123 123),Z3861⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3973,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1051,Z2049,Z2872⟩,⟨⟨Z473,Z4061,Z473,Z473⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u101 Z2304 101),Z3331⟩,⟨⟨(R Z675 u30 30),Z4136,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1591,Z2465,Z3645⟩,⟨Z808,(R Z1842 u44 44),(R u84 Z2692 84),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3924 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z892 84),(R u37 Z1880 37),Z2766⟩,⟨⟨(R u71 Z327 71),Z4013,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1124,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z526,Z4086,Z526,Z526⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2345,Z3425⟩,⟨⟨(R u7 Z713 7),(R (R Z4161 u51 51) u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1653 u92 92),(R (R Z2562 u49 49) u58 58),Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3943 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z945 84),(R u37 Z1913 37),Z2792⟩,⟨⟨(R u71 Z369 71),Z4030,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R Z2169 u122 122),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z574,Z4105,Z574,Z574⟩,Z1536,Z2372,Z3525⟩,⟨Z761,Z1729,Z2623,Z3820⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R u84 Z1012 84),(R u101 (R u71 Z1997 71) 101),Z2834⟩,⟨⟨Z452,(R Z4048 u27 27),Z452,Z452⟩,Z1222,Z2258,(R Z3261 u128 128)⟩,⟨⟨Z635,(R Z4122 u51 51),Z635,Z635⟩,Z1556,Z2418,Z3613⟩,⟨Z795,Z1763,(R u60 Z2661 60),Z3866⟩⟩,⟨⟨⟨Z287,Z3978,Z287,Z287⟩,(R Z1070 u69 69),Z2054,(R Z2881 u64 64)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u101 Z2313 101),Z3339⟩,⟨⟨Z686,(R Z4141 u43 43),Z686,Z686⟩,Z1597,(R Z2482 u128 128),Z3656⟩,⟨(R (R Z833 u25 25) u49 49),Z1846,(R u101 Z2732 101),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,(R u101 Z1891 101),Z2771⟩,⟨⟨Z334,Z4018,Z334,Z334⟩,Z1128,(R (R Z2143 u44 44) u58 58),(R u121 Z3136 121)⟩,⟨⟨Z538,Z4090,Z538,Z538⟩,Z1477,Z2356,Z3434⟩,⟨(R u7 Z725 7),(R (R Z1658 u92 92) u128 128),(R Z2567 u58 58),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z952 84),(R u101 Z1935 101),Z2796⟩,⟨⟨(R u1 Z398 1),(R Z4035 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1197,Z2211,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z595 u92 92),(R Z4109 u51 51),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1540,Z2376,Z3551⟩,⟨Z771,Z1749,Z2630,Z3829⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3965,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1020 84) u92 92),Z2022,Z2841⟩,⟨⟨Z456,Z4053,Z456,Z456⟩,(R u84 Z1227 84),Z2267,Z3318⟩,⟨⟨(R Z647 u69 69),Z4128,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1582,Z2432,Z3617⟩,⟨Z799,Z1813,Z2676,Z3875⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4001,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1076,Z2058,Z2888⟩,⟨⟨Z483,Z4070,Z483,Z483⟩,Z1384,(R u101 Z2322 101),Z3359⟩,⟨⟨Z694,(R (R Z4146 u43 43) u63 63),Z694,Z694⟩,Z1604,(R Z2487 u128 128),Z3665⟩,⟨(R u65 Z849 65),Z1853,(R u101 Z2740 101),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3932,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z904 84),(R u101 Z1898 101),Z2780⟩,⟨⟨(R u7 Z344 7),Z4022,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2152,(R u121 Z3143 121)⟩,⟨⟨Z545,(R Z4094 u51 51),Z545,Z545⟩,(R Z1498 u89 89),Z2362,Z3452⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2583,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z997 84),(R u101 Z1939 101),Z2801⟩,⟨⟨(R u65 Z424 65),(R Z4039 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,(R Z2220 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,Z1544,Z2380,Z3568⟩,⟨Z777,Z1753,(R Z2641 u123 123),Z3854⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,Z1025,Z2031,Z2855⟩,⟨⟨Z467,(R Z4057 u43 43),Z467,Z467⟩,Z1302,(R u37 Z2278 37),Z3323⟩,⟨⟨Z653,(R Z4132 u43 43),Z653,Z653⟩,Z1586,(R (R Z2460 u44 44) u64 64),Z3632⟩,⟨Z803,Z1830,(R u84 Z2683 84),Z3879⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4005,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1098 u30 30),(R u121 Z2096 121),(R Z2907 u128 128)⟩,⟨⟨Z487,(R Z4074 u51 51),Z487,Z487⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2332,Z3382⟩,⟨⟨Z699,Z4151,Z699,Z699⟩,(R (R Z1628 u30 30) u64 64),(R u121 Z2525 121),Z3708⟩,⟨Z864,Z1865,Z2748,Z3911⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2364930 ok2364930)
