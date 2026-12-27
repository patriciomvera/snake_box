import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1723561 : Store4 := (node (node (node (node (node (lf 286725) (lf 12953526453) (lf 8523833403) (lf 286725)) (node (lf 1253401) (lf 140200551833759) (lf 3178801) (lf 1253401)) (node (lf 55528088969251) (lf 6241869851) (lf 3539325) (lf 55528088969251)) (node (lf 8707709976289488486540) (lf 15638257833) (lf 138553766936676) (lf 8707709976289488486540))) (node (node (lf 40133852274697) (lf 106115557187757) (lf 17114710238) (lf 40133852274697)) (node (lf 6375612447) (lf 55530236715013) (lf 3375425) (lf 6375612447)) (node (lf 99517413531813) (lf 139103053652125) (lf 100066027552796) (lf 99517413531813)) (node (lf 35737416605737) (lf 59930565189677) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 82209907429036952849055752) (lf 139100905971885) (lf 3547567) (lf 82209907429036952849055752)) (node (lf 53330676293663) (lf 181426532859980) (lf 3342667) (lf 53330676293663)) (node (lf 10847144907794660253730) (lf 1013430876934635680) (lf 100067101294636) (lf 10847144907794660253730)) (node (lf 3557187603) (lf 139104127590573) (lf 3557187603) (lf 3557187603))) (node (node (lf 29139004465157) (lf 69823216705567) (lf 3424537) (lf 29139004465157)) (node (lf 123705863938193) (lf 14027399313) (lf 3285391) (lf 123705863938193)) (node (lf 8560118009301034107016) (lf 13208364209916567371846) (lf 138550679928886) (lf 8560118009301034107016)) (node (lf 34638307581975) (lf 130857454665904) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 1409359877) (lf 12953526425) (lf 208915598770268) (lf 1409359877)) (node (lf 7969714099905612644488) (lf 175926223028272) (lf 3473717) (lf 7969714099905612644488)) (node (lf 24741763391493) (lf 68725718605853) (lf 3441023) (lf 24741763391493)) (node (lf 4228243499) (lf 1908937) (lf 4228243499) (lf 4228243499))) (node (node (lf 110511187435657) (lf 103916399665309) (lf 3162371) (lf 110511187435657)) (node (lf 10805829783) (lf 15369543813) (lf 3506497) (lf 10805829783)) (node (lf 125905424130181) (lf 140202833862815) (lf 125354795368476) (lf 125905424130181)) (node (lf 106114751783085) (lf 68726792233005) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 14026940553) (lf 1564735) (lf 3244301) (lf 14026940553)) (node (lf 53330676293661) (lf 7315628109) (lf 3490145) (lf 53330676293661)) (node (lf 1035923583082487970) (lf 7181492323) (lf 125355869110316) (lf 1035923583082487970)) (node (lf 1387137825643986964) (lf 69826438291503) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 12147957909) (lf 140200686117051) (lf 3326235) (lf 12147957909)) (node (lf 8264866511433774596240) (lf 1777861) (lf 3359091) (lf 8264866511433774596240)) (node (lf 129204361732267) (lf 130857454854342) (lf 125357211287616) (lf 129204361732267)) (node (lf 1396149973036613654) (lf 811059) (lf 1396149973036613654) (lf 1396149973036613654)))) (node (node (node (lf 11074117765) (lf 11585104751532957909018) (lf 139104060407996) (lf 11074117765)) (node (lf 102815008792731) (lf 106115691389105) (lf 3408183) (lf 102815008792731)) (node (lf 55528088969221) (lf 12839366271999406604316) (lf 109961363914776) (lf 55528088969221)) (node (lf 11745452199) (lf 7315742763) (lf 11745452199) (lf 11745452199))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 3252619) (lf 95118293082253)) (node (lf 12819095707) (lf 1884359) (lf 3162439) (lf 12819095707)) (node (lf 8412490009117514285188) (lf 53332690051153) (lf 109962437656616) (lf 8412490009117514285188)) (node (lf 106114751766673) (lf 15906726061) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1543675923) (lf 69823350956091) (lf 3244303) (lf 1543675923)) (node (lf 87046200935750735069642768) (lf 13758931085) (lf 3457381) (lf 87046200935750735069642768)) (node (lf 10920688686960707141640) (lf 13134568226422340206628) (lf 1474612) (lf 10920688686960707141640)) (node (lf 169328347742228) (lf 17114718439) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 12147925125) (lf 140200686117039) (lf 3375401) (lf 12147925125)) (node (lf 2886000675) (lf 53332287234073) (lf 3187075) (lf 2886000675)) (node (lf 1417261) (lf 57731273498697) (lf 126457259802696) (lf 1417261)) (node (lf 101167352037526) (lf 1769656) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1122313) (lf 855787295844155546) (lf 1720444884832075870) (lf 1122313)) (node (lf 88521223397517) (lf 869299194036617376) (lf 3359035) (lf 88521223397517)) (node (lf 88255274378863047984037892) (lf 139103322218653) (lf 139648178307096) (lf 88255274378863047984037892)) (node (lf 16040452263) (lf 16040943787) (lf 16040452263) (lf 16040452263))) (node (node (lf 1433745) (lf 106115557073053) (lf 3350935) (lf 1433745)) (node (lf 14966841503) (lf 57729259986953) (lf 3195211) (lf 14966841503)) (node (lf 56628003282983) (lf 12986944727638820388896) (lf 126455112319016) (lf 56628003282983)) (node (lf 12953460881) (lf 15906676909) (lf 12953460881) (lf 12953460881))) (node (node (lf 29138736029715) (lf 69823350956079) (lf 3457297) (lf 29138736029715)) (node (lf 123705863954585) (lf 53331750363153) (lf 3539303) (lf 123705863954585)) (node (lf 10920940892388331913224) (lf 129757943210148) (lf 109963377180726) (lf 10920940892388331913224)) (node (lf 103366442524820) (lf 16040927409) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 1252017190694215698) (lf 140200551866551) (lf 3522857) (lf 1252017190694215698)) (node (lf 93469629776035) (lf 15101272265) (lf 3416479) (lf 93469629776035)) (node (lf 11068532859376786243596) (lf 15638257893) (lf 1884262) (lf 11068532859376786243596)) (node (lf 12416639157) (lf 8523849851) (lf 12416639157) (lf 12416639157))))) (node (node (node (node (lf 141839281831940) (lf 12416622761) (lf 1711436586065690716) (lf 141839281831940)) (node (lf 10330573015638421454868) (lf 9371810785588483047582) (lf 3375413) (lf 10330573015638421454868)) (node (lf 29140078338083) (lf 6376087579) (lf 3359103) (lf 29140078338083)) (node (lf 8707709976289488437388) (lf 1908965) (lf 139653278580836) (lf 8707709976289488437388))) (node (node (lf 40134926016521) (lf 106115557187741) (lf 17114710206) (lf 40134926016521)) (node (lf 2080595991) (lf 1459208065542299652) (lf 3408193) (lf 2080595991)) (node (lf 95119098552453) (lf 1826911) (lf 109961632350236) (lf 95119098552453)) (node (lf 35737416605713) (lf 68726792478765) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 10805715085) (lf 139100905971869) (lf 3383707) (lf 10805715085)) (node (lf 35736342732825) (lf 1917132) (lf 3277149) (lf 35736342732825)) (node (lf 100616656707747) (lf 6913040483) (lf 109962706092076) (lf 100616656707747)) (node (lf 3959873587) (lf 139104127393965) (lf 3959873587) (lf 3959873587))) (node (node (lf 10182728842672787832836) (lf 96114251522628260181950494) (lf 3490073) (lf 10182728842672787832836)) (node (lf 123708011454621) (lf 15101206673) (lf 3309935) (lf 123708011454621)) (node (lf 10994736874783114616866) (lf 13208364209916567371814) (lf 139650191573046) (lf 10994736874783114616866)) (node (lf 1396149973036711974) (lf 129757943038128) (lf 1396149973036711974) (lf 1396149973036711974)))) (node (node (node (lf 2483101701) (lf 12416524441) (lf 16980476124) (lf 2483101701)) (node (lf 7969822190145161560200) (lf 175926223028256) (lf 3506485) (lf 7969822190145161560200)) (node (lf 55528357437477) (lf 68725987057741) (lf 3539327) (lf 55528357437477)) (node (lf 7449468971) (lf 1908905) (lf 7449468971) (lf 7449468971))) (node (node (lf 756688309946753156) (lf 139100906021045) (lf 3187075) (lf 756688309946753156)) (node (lf 12819112095) (lf 1026932878649892996) (lf 3522881) (lf 12819112095)) (node (lf 99517413499013) (lf 15034212510) (lf 138548935098396) (lf 99517413499013)) (node (lf 11879702701) (lf 13429720636300764741676) (lf 11879702701) (lf 11879702701))) (node (node (lf 11879587985) (lf 35738356244535) (lf 3326221) (lf 11879587985)) (node (lf 35736342700049) (lf 7315496973) (lf 3514795) (lf 35736342700049)) (node (lf 1035927981531652258) (lf 6913024035) (lf 126455380754476) (lf 1035927981531652258)) (node (lf 169328347856932) (lf 1648378493627318318) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 99516339626117) (lf 106115691372719) (lf 3178785) (lf 99516339626117)) (node (lf 8265006124671624741008) (lf 1777813) (lf 3539315) (lf 8265006124671624741008)) (node (lf 102815948431523) (lf 127558852591782) (lf 1638472) (lf 102815948431523)) (node (lf 105015777091735) (lf 203417839222834) (lf 105015777091735) (lf 105015777091735)))) (node (node (node (lf 13221601413) (lf 105015911211163) (lf 139104060407996) (lf 13221601413)) (node (lf 10604478619) (lf 869299194305118384) (lf 3424567) (lf 10604478619)) (node (lf 29140078338053) (lf 15101305037) (lf 1245208) (lf 29140078338053)) (node (lf 12819226795) (lf 7449960491) (lf 12819226795) (lf 12819226795))) (node (node (lf 95118293049477) (lf 106115557138605) (lf 3285391) (lf 95118293049477)) (node (lf 14966579355) (lf 1646665) (lf 3342663) (lf 14966579355)) (node (lf 1368103) (lf 53332690051105) (lf 1376296) (lf 1368103)) (node (lf 12953460909) (lf 139104127639725) (lf 12953460909) (lf 12953460909))) (node (node (lf 1812111379) (lf 35738356211759) (lf 3260687) (lf 1812111379)) (node (lf 88521357631641) (lf 15906611405) (lf 3539301) (lf 88521357631641)) (node (lf 10920940892388331929636) (lf 13134550210374361710628) (lf 123157382692916) (lf 10920940892388331929636)) (node (lf 103916265447589) (lf 17114718383) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 1237015) (lf 140200686117023) (lf 3408169) (lf 1237015)) (node (lf 11208532131) (lf 1843417) (lf 3219847) (lf 11208532131)) (node (lf 26941055131685) (lf 57731273498665) (lf 138551887888456) (lf 26941055131685)) (node (lf 104465886920854) (lf 15571026104) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 22541666164741) (lf 103366643761306) (lf 1720444884832075838) (lf 22541666164741)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 3391803) (lf 8117288054694580748428)) (node (lf 99517145063587) (lf 16980353229) (lf 92369446043676) (lf 99517145063587)) (node (lf 16040583343) (lf 130857723322538) (lf 16040583343) (lf 16040583343))) (node (node (lf 1433759) (lf 139101174472877) (lf 3416479) (lf 1433759)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 3244363) (lf 1318945)) (node (lf 56628540153895) (lf 1013431976714764496) (lf 138549740404776) (lf 56628540153895)) (node (lf 3691421747) (lf 16980484301) (lf 3691421747) (lf 3691421747))) (node (node (lf 29139004465171) (lf 69823350956063) (lf 3178773) (lf 29139004465171)) (node (lf 123708011454623) (lf 15101206733) (lf 3309933) (lf 123708011454623)) (node (lf 97318121824421) (lf 127558718357668) (lf 1490998) (lf 97318121824421)) (node (lf 101167217803412) (lf 15906709713) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 1252030385236402194) (lf 140200551866543) (lf 3195179) (lf 1252030385236402194)) (node (lf 1351717) (lf 15101272217) (lf 3441021) (lf 1351717)) (node (lf 97318390292645) (lf 15638257893) (lf 2064508) (lf 97318390292645)) (node (lf 12953526455) (lf 8389615723) (lf 12953526455) (lf 12953526455))))) (node (node (node (node (lf 1327236) (lf 12416622745) (lf 208915598884972) (lf 1327236)) (node (lf 10330573015638421454856) (lf 1581121) (lf 3391797) (lf 10330573015638421454856)) (node (lf 55528894275619) (lf 1810525) (lf 3383707) (lf 55528894275619)) (node (lf 4228259887) (lf 15638241481) (lf 138553901154406) (lf 4228259887))) (node (node (lf 40134926082057) (lf 139101174472891) (lf 17114579134) (lf 40134926082057)) (node (lf 4228112407) (lf 15369609413) (lf 3440961) (lf 4228112407)) (node (lf 99517145063557) (lf 69825498701915) (lf 1277980) (lf 99517145063557)) (node (lf 35737416572945) (lf 68726792429645) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 10805715081) (lf 139100905906333) (lf 3227913) (lf 10805715081)) (node (lf 53328528777241) (lf 6241787981) (lf 3318163) (lf 53328528777241)) (node (lf 127005875314855) (lf 7181475939) (lf 1409068) (lf 127005875314855)) (node (lf 3691405347) (lf 1957999) (lf 3691405347) (lf 3691405347))) (node (node (lf 99516339658901) (lf 106115691405487) (lf 3522841) (lf 99516339658901)) (node (lf 123705863905425) (lf 1008921229187940496) (lf 3342703) (lf 123705863905425)) (node (lf 10994736881380318601250) (lf 13208337187768711561254) (lf 1523770) (lf 10994736881380318601250)) (node (lf 1396149973036711958) (lf 1007715) (lf 1396149973036711958) (lf 1396149973036711958)))) (node (node (node (lf 2483200005) (lf 7084382990303170461848) (lf 16980476092) (lf 2483200005)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 3522869) (lf 32437673631771)) (node (lf 29139809902597) (lf 68725987057693) (lf 92369177608216) (lf 29139809902597)) (node (lf 7449468967) (lf 15638012073) (lf 7449468967) (lf 7449468967))) (node (node (lf 9887797112474236461060) (lf 103916399599773) (lf 3195139) (lf 9887797112474236461060)) (node (lf 14966595743) (lf 21878079559) (lf 3547567) (lf 14966595743)) (node (lf 125906229502117) (lf 17047478430) (lf 94569274638376) (lf 125906229502117)) (node (lf 12953460911) (lf 15906726117) (lf 12953460911) (lf 12953460911))) (node (node (lf 14027202705) (lf 35738356244527) (lf 3162383) (lf 14027202705)) (node (lf 53330676293657) (lf 14027432133) (lf 3391845) (lf 53330676293657)) (node (lf 1384489) (lf 1876069) (lf 138550008840236) (lf 1384489)) (node (lf 169328347856916) (lf 1648386740300103726) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 10537312389) (lf 106115691372703) (lf 3178789) (lf 10537312389)) (node (lf 2617548835) (lf 120960776175764) (lf 3252619) (lf 2617548835)) (node (lf 129205167038635) (lf 1071984270166769830) (lf 123158724870216) (lf 129205167038635)) (node (lf 104465954168998) (lf 1900760) (lf 104465954168998) (lf 104465954168998)))) (node (node (node (lf 11074183301) (lf 104466222637226) (lf 2089087) (lf 11074183301)) (node (lf 12483543195) (lf 869299194305118368) (lf 3473719) (lf 12483543195)) (node (lf 55528894341157) (lf 16980386013) (lf 125354526933016) (lf 55528894341157)) (node (lf 16040452267) (lf 16040960235) (lf 16040452267) (lf 16040452267))) (node (node (lf 112711552966797) (lf 106115557138589) (lf 3293443) (lf 112711552966797)) (node (lf 12819095703) (lf 44535120453701) (lf 3457353) (lf 12819095703)) (node (lf 30239321546787) (lf 12986944728738600517664) (lf 123156577386536) (lf 30239321546787)) (node (lf 11879686289) (lf 16980484325) (lf 11879686289) (lf 11879686289))) (node (node (lf 1812127763) (lf 35738356211743) (lf 3293455) (lf 1812127763)) (node (lf 106113677910173) (lf 8707854109071898083468) (lf 3359079) (lf 106113677910173)) (node (lf 10920940888539839889416) (lf 13134568226422339960868) (lf 125356405981236) (lf 10920940888539839889416)) (node (lf 846777897163456660) (lf 1144045712696983726) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 30238247673875) (lf 105015911309487) (lf 3424553) (lf 30238247673875)) (node (lf 11476967587) (lf 1777865) (lf 3375485) (lf 11476967587)) (node (lf 11068262641749675245580) (lf 57731273269289) (lf 1835104) (lf 11068262641749675245580)) (node (lf 106115288719541) (lf 15571026104) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 40133852209157) (lf 104466155389082) (lf 1720444884831944766) (lf 40133852209157)) (node (lf 8117414157133615939724) (lf 1613893) (lf 3277119) (lf 8117414157133615939724)) (node (lf 99517413499043) (lf 14832738461) (lf 94568469331996) (lf 99517413499043)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033))) (node (node (lf 11678236816) (lf 139101174472861) (lf 3449251) (lf 11678236816)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 3260747) (lf 35736342749213)) (node (lf 56628540137507) (lf 1013431976714764448) (lf 139649252048936) (lf 56628540137507)) (node (lf 3959857203) (lf 16980484269) (lf 3959857203) (lf 3959857203))) (node (node (lf 29139004497941) (lf 69823216705591) (lf 3277079) (lf 29139004497941)) (node (lf 88521223381137) (lf 14027432081) (lf 3162479) (lf 88521223381137)) (node (lf 92919941079177) (lf 1062977070777794724) (lf 125356540198966) (lf 92919941079177)) (node (lf 103366241058964) (lf 130857723297968) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 10604445847) (lf 140200551866527) (lf 3309867) (lf 10604445847)) (node (lf 24741763391523) (lf 14564270233) (lf 3473789) (lf 24741763391523)) (node (lf 130303739076749) (lf 1908967) (lf 2080894) (lf 130303739076749)) (node (lf 12416639145) (lf 8389615707) (lf 12416639145) (lf 12416639145))))) (node (node (node (node (lf 872488965) (lf 12953526441) (lf 208915598884956) (lf 872488965)) (node (lf 10330573015638421438472) (lf 1441187619047604256) (lf 3424565) (lf 10330573015638421438472)) (node (lf 29140078370853) (lf 68725987057755) (lf 3408255) (lf 29140078370853)) (node (lf 7449485359) (lf 15638241449) (lf 139654889193596) (lf 7449485359))) (node (node (lf 9740205143287027277828) (lf 103916399665325) (lf 140203706269886) (lf 9740205143287027277828)) (node (lf 6375596055) (lf 13758931077) (lf 3473729) (lf 6375596055)) (node (lf 125906229469349) (lf 69825498701855) (lf 123155772080156) (lf 125906229469349)) (node (lf 11215841098488869093392) (lf 68726792429613) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 11879456905) (lf 9298023808194401632412) (lf 3178765) (lf 11879456905)) (node (lf 35736342732817) (lf 7315497029) (lf 3408225) (lf 35736342732817)) (node (lf 819750800968704162) (lf 6778806307) (lf 123156845821996) (lf 819750800968704162)) (node (lf 3691405331) (lf 69826438324327) (lf 3691405331) (lf 3691405331))) (node (node (lf 10537345173) (lf 106115691405471) (lf 3244315) (lf 10537345173)) (node (lf 123708011454609) (lf 1810649) (lf 3482023) (lf 123708011454609)) (node (lf 102816082665643) (lf 13208364209366475784230) (lf 1572928) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 1007667) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 13221568645) (lf 11585104751532957909034) (lf 16980345020) (lf 13221568645)) (node (lf 10404368998033204142098) (lf 175926222913568) (lf 3359031) (lf 10404368998033204142098)) (node (lf 55528894308389) (lf 68725718491165) (lf 100065759117336) (lf 55528894308389)) (node (lf 12819243183) (lf 7449976939) (lf 12819243183) (lf 12819243183))) (node (node (lf 9887797121271134789636) (lf 139100906021037) (lf 3227907) (lf 9887797121271134789636)) (node (lf 10671579287) (lf 1638599) (lf 3178821) (lf 10671579287)) (node (lf 125906229436549) (lf 1843297) (lf 98967321215016) (lf 125906229436549)) (node (lf 11879686313) (lf 16980484331) (lf 11879686313) (lf 11879686313))) (node (node (lf 7674638256168252833928) (lf 35738356244511) (lf 3211535) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 15906513101) (lf 3424613) (lf 53330676293649)) (node (lf 26940786663461) (lf 13134568226422340206660) (lf 109963242962996) (lf 26940786663461)) (node (lf 1387137825643986964) (lf 17114718443) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 12147990677) (lf 140200686117047) (lf 3326247) (lf 12147990677)) (node (lf 2885984291) (lf 1777753) (lf 3449251) (lf 2885984291)) (node (lf 1053937981860438178) (lf 1908841) (lf 125357748158536) (lf 1053937981860438178)) (node (lf 104465954168982) (lf 1900728) (lf 104465954168982) (lf 104465954168982)))) (node (node (node (lf 13221798021) (lf 104466222637210) (lf 69826438225983) (lf 13221798021)) (node (lf 1286173) (lf 869299194305052832) (lf 3522871) (lf 1286173)) (node (lf 55528894275589) (lf 15101304989) (lf 138548666662936) (lf 55528894275589)) (node (lf 12819226791) (lf 15906726059) (lf 12819226791) (lf 12819226791))) (node (node (lf 148437157003280) (lf 139101174472885) (lf 3326211) (lf 148437157003280)) (node (lf 14966579351) (lf 40136939708425) (lf 3162443) (lf 14966579351)) (node (lf 30239724216359) (lf 12986944728738332016672) (lf 125355600674856) (lf 30239724216359)) (node (lf 12953460905) (lf 15906676941) (lf 12953460905) (lf 12953460905))) (node (node (lf 1220629) (lf 69823350956087) (lf 3326223) (lf 1220629)) (node (lf 123705863954589) (lf 53331750395977) (lf 3457383) (lf 123705863954589)) (node (lf 10920940892388331929608) (lf 129757943210180) (lf 102266795671606) (lf 10920940892388331929608)) (node (lf 103366442524836) (lf 16040960233) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 30238650343447) (lf 105015911309471) (lf 3457321) (lf 30238650343447)) (node (lf 11476983971) (lf 1777817) (lf 3391869) (lf 11476983971)) (node (lf 11068532859376786292772) (lf 57731139051561) (lf 1867876) (lf 11068532859376786292772)) (node (lf 101717107974313) (lf 15571026104) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 22541666230281) (lf 106115557187765) (lf 140203773386943) (lf 22541666230281)) (node (lf 8117414157133615890572) (lf 55530505183301) (lf 3350935) (lf 8117414157133615890572)) (node (lf 125906229436579) (lf 16980353181) (lf 98966515908636) (lf 125906229436579)) (node (lf 35737416622121) (lf 68726792478821) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 3288473609) (lf 103915996946589) (lf 3482023) (lf 3288473609)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 3293515) (lf 35736342749209)) (node (lf 56628540203047) (lf 1013431976714698912) (lf 98967589650476) (lf 56628540203047)) (node (lf 3557187619) (lf 15906480301) (lf 3557187619) (lf 3557187619))) (node (node (lf 29138736029701) (lf 69823216705583) (lf 3408153) (lf 29138736029701)) (node (lf 106113677893777) (lf 15101206729) (lf 3211631) (lf 106113677893777)) (node (lf 8560118009301034123400) (lf 1892455) (lf 126456051843126) (lf 8560118009301034123400)) (node (lf 1499191) (lf 130857723101360) (lf 1499191) (lf 1499191))) (node (node (lf 12215107735) (lf 140200551833775) (lf 3457325) (lf 12215107735)) (node (lf 29139809902627) (lf 6376104027) (lf 3506557) (lf 29139809902627)) (node (lf 6936768500368374268044) (lf 15638257865) (lf 126459138850916) (lf 6936768500368374268044)) (node (lf 12416639129) (lf 8389615675) (lf 12416639129) (lf 12416639129))))))
set_option maxRecDepth 65536 in
private def p1723561 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78a2c4c1250009 0x162e09d836307d2 0x16222c6c0f50009 0x35c01e45898236) (w 0x84c0c0458f81c2 0x13e42424591845a 0xc21c84368b27 0x16561ff8404886f)) (q (w 0x102a21ec43d090d 0x13b425d4597862a 0x166600182c1085e 0x732255c4410955) (w 0x6f40e5459b8376 0x167e27384d08b3b 0x10c421745a18912 0x113a218c003085f))) (q (q (w 0xc01b842d09e6 0x169627784a48b47 0x123a2d3c38b07dd 0x16a6250848f8a0a) (w 0x68409d828703c6 0x135628284d48b57 0x122d6c20307dd 0xcfa2d7c12b023a)) (q (w 0xbdc1f8433f85c6 0x13da2d9c1ff0b63 0x16de25185b589f2 0x6f40e645b98516) (w 0x16b61c585ac8b77 0xa2a2dec43d09f5 0x43c0e545bf819a 0x170e10285b08b83)))) (q (q (q (w 0xd622e2c3b906b1 0x17122e3c3b9025a 0x81c2d345c58706 0x172e08a81ca8b93) (w 0x115a2e6c1070395 0x60a21cc0370872 0x8a40ee44578062 0x174603781dc8b9f)) (q (w 0x110e22184e907d5 0x13a624284f908bd 0x12246c4410919 0x1282097c11f025e) (w 0x13bc24945d38a0a 0x140a2eac5090927 0x110424b45d78a0a 0x106c2e98502892f))) (q (q (w 0x174e09681d68a07 0x131a2ecc4a3051d 0x131e19a84f709f2 0xa3a264c4cb0991) (w 0xc7c20744f78b6e 0x17761c183ec8bb7 0x1f22efc2e906b5 0x2d60f681f1016a)) (q (w 0xb0422784f30971 0x2cc04945e1806e 0x179624784708bc7 0xfb22d5c24b0b55) (w 0x7e41f845e786f6 0x133e27784ce8bd3 0xe3617a838d07ed 0x128a23dc4f308f5))))) (q (q (q (q (w 0xa1c0e485eb8b26 0xf0411d840c8393 0xf061de840c850f 0xec416145ed8476) (w 0x46e08d81d68bdf 0x11fa266c4f90999 0x10fc244447f89ce 0x17ce055803c8be3)) (q (w 0x99c01e45f5831e 0x17e613784228bef 0x13f20e7c1bb039d 0x3cc00245fb89ce) (w 0x17fe13781ee8bfb 0x1012300c3ff080d 0x1762301c3f9074e 0x16240ed443b8876))) (q (q (w 0x74421d84848b13 0x12161e884228877 0x104a2ecc28103dd 0x4740ee4413877a) (w 0xb0a303c2410c0b 0x8ec2074609875e 0x57c07981608477 0x9c4139803c82c3)) (q (w 0x18362eb84f48c17 0x103a307c3bb0c11 0x103a308c31f047a 0xe241f643198632) (w 0x5e41c881648c27 0x9e40f7416582ea 0xc7c118840e82f3 0x17de13285f68c2b)))) (q (q (q (w 0x9f613d827d0079 0xb0a093c12703b5 0x9d410a43c38786 0x185e25c82c084eb) (w 0x85a13ac16704e9 0xf413bc09104ee 0xf9c203461984ea 0x187612e81e48c37)) (q (w 0xd4c30fc5a10395 0x1072310c3e507ce 0x1004107462387ce 0x189e27784fa8c4b) (w 0xb02314c3f90809 0xf2215c42b096e 0x13d20d6c1b9035a 0x95c14441b9891e))) (q (q (w 0x18ae1da840a896f 0x4a609482a906b5 0x116a1adc2370819 0xc031842909e2) (w 0x114c270849c80c7 0x1012131c03704c6 0xfba22dc0cd09ee 0xdd40aa449d8706)) (q (w 0x4ec0a9462d8276 0xf94202462f86e6 0x4ec0f1463186a2 0x18d62d284608c67) (w 0x252231c4cb08c5 0xd40c144cb815e 0xb0421984bc8c6f 0x4240ac44338986)))))) (q (q (q (q (q (w 0x7fc17d83f08213 0x3140128086897b 0x18e626684728987 0xb0231dc0c30515) (w 0x169423a44bb8976 0x55a31ec28d0b4b 0x92c09d86330bca 0xde41ac463f8386)) (q (w 0x11d6277847486b3 0x16aa320c5a502b1 0x10fc23b45ab8386 0xdfe1bf83ec887f) (w 0x16c2321c06f03b1 0x8242d846458416 0x16c627480868413 0x1192227c44f006d))) (q (q (w 0x13bc23044418882 0x119617884c288c3 0x100c261c5fb09a1 0x6c40d4803c89a3) (w 0x50e0a180b48353 0x75a23bc5f108ed 0x43c0e744ef847e 0x1dc03a85a2839f)) (q (w 0x17c60dd81ca8b47 0xd2e1a4834b0b31 0x17ca261c4c306a1 0x17ce0f881ef032e) (w 0x7322fdc20707ed 0xd42274c08709d2 0xd0c1b9862f0c72 0x21431a828e8c73)))) (q (q (q (w 0x19260fc81ee8c8f 0x7721aec3b906b9 0x16a4145464b844e 0x130626082c08c9b) (w 0xfda327c30d080d 0x80c0ea43f78716 0x194e1dd840a8ca3 0x111232ac3d106d1)) (q (w 0x10a4001444589da 0xfe420e442989e2 0x5be1cc816e89db 0xe662438627080d) (w 0x121e13f82810079 0x189e08a81070a6d 0x9ae136826b0079 0xf7a1ccc3f90731))) (q (q (w 0x6ec3194657877e 0x196e08785488cb3 0x101a229c4e108a5 0x13c423544e187f2) (w 0xf72235c037089a 0x43c28a465d87a2 0xf3c211465f8a1a 0x12e427984de8cc3)) (q (w 0x119a25cc2c10796 0x10be0478003085e 0xf2233c16b0429 0x17d20d5c1b50356) (w 0x141424c404b8096 0x137e09d81548933 0x10c2216c42d0005 0x14160e081bf021a))))) (q (q (q (q (w 0xd8a229c453006d 0x9bc14c45f58686 0x5be0ca816e84df 0xa0cac1c30c39) (w 0x114401b4003886a 0x11362268036886b 0x10201bc455006d 0x12fc160404188b2)) (q (w 0xfae27583ea8583 0x135a228c4e70969 0x139c020445589ce 0x116627c849a8083) (w 0x12c223cc4ad08f1 0x13c426e449b89e2 0x1136278844c895b 0x185a216c4f30859))) (q (q (w 0x131400144b189e6 0xde26280368007 0x112a160c4c50581 0x127c234444b893e) (w 0x11be24f846e88d3 0xb0a24fc22d0c31 0xe9408c44b582da 0x10a4218846d0976)) (q (w 0x10a60dd81e28233 0x14a2236c1bb03c9 0x10c225fc51b021e 0x872262c1bf0382) (w 0x164c248421d84f2 0x1fe057807e89af 0xfb226ec10b02b1 0x18d404344e786fa)))) (q (q (q (w 0x13c60d0828889d7 0x58a279c37d07dd 0xe1c9800308fa 0x58e01b84e30795) (w 0x11f625185930b99 0xb5c19283270bc1 0x7e40eb42d785b2 0x15dc085854485b3)) (q (w 0x334061852689f3 0x186608583508c2f 0x18761a1837306a1 0x198e12c825b0869) (w 0x1222332c1070875 0x11dc0ac466788aa 0x196e083865a88ef 0xa6c14a826d0351))) (q (q (w 0xf14211426d83f6 0x94431d46698492 0x19ae2f581ca8c77 0x1922130c2610839) (w 0xc9c130466d8492 0x93414442618802 0x7d40ec4327833e 0x19be12884f083eb)) (q (w 0x12ea338c0c90515 0xecc1614673898a 0x19d61da85488767 0x19de00d811102b1) (w 0x54a33cc0cb0869 0x42207ec0fd026a 0x6e07e84310036 0x84207ec11f0009))))))) (q (q (q (q (q (q (w 0x10cc18840a38146 0x149c11f85468213 0x694065828e823f 0xeac16084da8623) (w 0xeae0e186328583 0xa22219c1a50bc1 0x108226dc19f04b2 0x61c25c467b879e)) (q (w 0xa6c0d8860a830f 0xd1430c4295852a 0x6c60d88456868b 0xa5222bc1f903b5) (w 0x11a426042958466 0x83c1088391011e 0x51a02ac21100aa 0xe9c30c408f8332))) (q (q (w 0x4cc07d8150828f 0x1cc02b81f108ae 0x5460fc8085010e 0x1012234c5bd0395) (w 0xe9c25cc59f09fa 0x8e414b4619828e 0xf141b0467d8366 0xa5610082948cff)) (q (w 0x195a27bc4f70811 0x10b20dac1b505ba 0xd1216ec1c5038e 0x2ec19e43458742) (w 0x6ec12b81e48743 0xa3c00584ea8caf 0x108a005c05f0876 0xa2a275c1970332)))) (q (q (q (w 0x1a0e12a86818182 0x1a162ab83ff0ac1 0xa3a343c3b50819 0xc5420746418c82) (w 0x49e10181268d13 0x1032345c2f507d9 0xbcc1f8468d8c1e 0x1a4622184828d1f)) (q (w 0x6ec0f184d70395 0xcb226bc10f0276 0xbcc1f640ad815a 0x1a1e11e86868d27) (w 0xdfa34ac0cd051d 0x6ec2e0437f85ea 0x1a5e2f581cc8b83 0x1a6621180b90655))) (q (q (w 0x119230ec10f0c39 0xba41ab469b80ba 0x1a2a1dac3b50d3b 0x33c147469f8712) (w 0x1a8e15084c48d43 0x16fa352c2450821 0x6a414946978d2e 0x18a412b85b88d4f)) (q (w 0x1aae331828a8d53 0xdb2306c60d0c51 0x18d4042436d8702 0x175c27646ad8516) (w 0x131e26384068d5f 0x14160e885050399 0x1ac612c825b0bc1 0x43c1aa86210971))))) (q (q (q (q (w 0x18861c383ee86ab 0x37c06a826b0d4d 0x1a9e1a1861884d7 0x7322fcc3d90bf1) (w 0x10d421684c500b2 0x17c26246b3889e 0x1ade0e881cb0d6b 0x7422d3c1fd0b4d)) (q (w 0x17406185b18b62 0x1a860d286a08d73 0x178235dc37d07e5 0xa3c3418253019e) (w 0xadc1b246bd8512 0x13b235fc13b0c5a 0x1424199c4070666 0xfe424884930b6a))) (q (q (w 0x175c27d83328927 0x53c0e58483087a 0xfe40dd849303c6 0x78c0a781ca8667) (w 0xb2418384ba829f 0x101a249c407080a 0xc14176450987fa 0x48609084ee8d83)) (q (w 0x123424b814f0511 0xb020a7c1bb0956 0x173416483c705fe 0x101c20d84ed0b82) (w 0x14042858593080a 0x6ec214814f0922 0xb0609d825707f2 0x168c22782dd03cd)))) (q (q (q (w 0x55c0888101034a 0x94c24b847902aa 0x8fc2e842dd84aa 0x1b0e1be865489df) (w 0x12c6183830b0961 0xbcc362c38b07d9 0x17ee1c585fa8d8f 0xff42f083a9034d)) (q (w 0x1204203840907f6 0xe8c20246c9889a 0x13040d386cb87f6 0x120436483070616) (w 0x94c12a8439089a 0x11360ce815e834f 0xf21bcc3790ca9 0x6bc31b448181aa))) (q (q (w 0x120606f84808c6f 0x1b260e583e906a5 0x142202dc05b0399 0x130c30145098612) (w 0xfec1cf84048d9b 0x64c0cb80f887f7 0x94178808681f3 0x1b3e00b80048327)) (q (w 0x131a368c3f90c9d 0xbf405a46d3861a 0xfcc0a2836b055e 0x7404341458702) (w 0x2bc03e42fd80be 0x64e0668192815f 0x108a1c0c39507a9 0xe9426043f387a6)))))) (q (q (q (q (q (w 0x8d40fa46d5873e 0x496092865083eb 0x492328c22903b1 0xf2420d412580d6) (w 0x1c400243c984b2 0xa4c13884808daf 0x9e421142718536 0x14a403580048db3)) (q (w 0xf8c1c083e080d7 0x1b6e11f86428703 0xb0a36ec3fb0925 0xdc41a846df8636) (w 0x45c1a946e18686 0x193421446e38542 0x1b9623c81528c9b 0x19d2373c0f70291))) (q (q (w 0x8e40d84675877a 0x5160fe81448363 0x9aa31bc3bf0c6d 0xdd435f426b8472) (w 0x188610186208d7f 0x1ba617d820b07ed 0x4440d2819f0b45 0x7a43168157038a)) (q (w 0x9424b84790c66 0x199c1b241c58276 0xdcc1a1813b039e 0x115435f835283d3) (w 0x124424a84cd087e 0xd0c0dd813b03ce 0xb740e24455821e 0x13720e2c13b004a)))) (q (q (q (w 0x188c31942dd86ee 0x34623580d089bb 0x10c21d6c3ad0585 0xa2a07fc10d01fe) (w 0x1ad436e446b8a06 0x164c2da81d10396 0xe9418385e08ccf 0xfe41fd8629080e)) (q (w 0x1afe18584088d6b 0x1abe2df86af0941 0x1ee229845d00f5 0x17ba375c12b0009) (w 0xdc27146ed877e 0x138e0198182806f 0x1bbe21e84fb0c05 0xf72376c6ed0301))) (q (q (w 0x862167c3e1059e 0x9a410a421984ca 0x18603084c484cb 0x164c2da861b0399) (w 0x1bc612e81e2839b 0xb4e20682d3081d 0x1bce14485eb0b81 0x10ee02e80c30875)) (q (w 0x15a237ac4db0d69 0x15542ae857f0582 0x47608e84ee8def 0x3e40cd817d0735) (w 0x86c058849f0506 0xc416185f704fa 0xd60b5822d006a 0xd40b5822d0dd9))))) (q (q (q (q (w 0x5ac116821a806b 0x3e405881aa81f3 0xd61168467006a 0x22404581eb00fd) (w 0x12c0c7803d008e 0x13ec318407f8162 0x226244843d0b3e 0x166a07cc6390a1d)) (q (w 0x80c08d417d8bd6 0xa242db86028237 0x43c30f861c831f 0x18742d0859c83d7) (w 0x8040eb4283821e 0x12e625c861c88cf 0x13be25b85b70c51 0x78a2d0c61f06a1))) (q (q (w 0x12e22dbc1bb04ae 0x43c0aa44b987f2 0x13be0d084ee8c07 0x1bc20fac06f03e9) (w 0x48c271461d8386 0x33e067843889c7 0x1a522e7c06f0b9d 0x4b4325461f8342)) (q (w 0x9c22284348c63 0x111611581d8804f 0x742378c24b0ce1 0x3c01546f9820e) (w 0xae02c80fe801f 0xfc237dc0f30169 0x90c2ed46fd840a 0x18603081d08dff)))) (q (q (q (w 0x11320c1c19d0305 0x924042828d0032 0x12ac0f881ed00e6 0x94414540198882) (w 0xcd41628336851b 0xcde1cc81ca858b 0x136024804d02bd 0xc7c36f816d0a39)) (q (w 0x1b415382ec8733 0xa9615282c280db 0x15c2153c2450bb5 0x9b2226c37706e6) (w 0x1cc042426b84d6 0xde42bc426d8882 0x2240e54379855e 0x1b618e806c8113))) (q (q (w 0x7ca220c3cf0585 0xcac213470184f2 0xa406e808a884f 0x22e117840c8053) (w 0x101206ec0dd0079 0x28c02a44c38986 0x16742f5866e80ab 0x68433240a3820e)) (q (w 0xe9c1f480888ccb 0x41c1bb86198c32 0x3fc03081ca8e07 0x2f4063843480c3) (w 0x1c160d28662817b 0x1b4a031c05100c5 0x6842a346d38192 0x8540c881488e0f)))))))) (q (q (q (q (q (q (q (w 0x3dc10a470983e6 0x91420941f383e6 0x7ce0f987088827 0xa2414581a501a1) (w 0x6460c886e681a3 0x372348c6910b39 0x1b442a640d381a6 0x104c2a240dd8a3a)) (q (w 0xdcc0a34413863e 0x19bc2a241478686 0x73618681cc8a9b 0x2f41458705051d) (w 0x70402d40bd89b6 0x123425580bd00c2 0x18628086d080b7 0x149207ec2a901f9))) (q (q (w 0x16c03042a980b6 0x7422c2c58500c3 0x188c0e546e78bd6 0x128425185d70b26) (w 0x8bc29f46238516 0x160403085288e0b 0x1c2e09782d88e13 0x15e42bb86a70a89)) (q (w 0x15ec1fc857b0a66 0xf9c1f285a08e1b 0xffc0de869087cb 0x12c6258844e8b43) (w 0x1a4612b82510aad 0x137624785d709b9 0xdac1b480f3011d 0xdae23e84f0811f)))) (q (q (q (w 0x1382009c0130555 0x304067447d8b72 0x11161028444819f 0x18720bec17d0515) (w 0x4ec2fa45b98276 0x19410286508beb 0x90c122853e80cb 0x194628184f0848b)) (q (w 0x91612283c10a7d 0x100430e85d50839 0x1c3e10286ba8bab 0x11f2049c0b10125) (w 0xf02058c0c9061a 0x16cc2ad447d845e 0x854049821a8e23 0x5b41e184108127))) (q (q (w 0xe6611780930732 0x6ec12b836b0825 0xf0e273857886d7 0x1494064864d0276) (w 0xbdc388836b04ae 0x1544034844486d7 0x123c250854c8823 0xf0c209c1c30c66)) (q (w 0x181c37581d4888b 0x154403482050482 0x1594348855b088a 0xbdc2d9836b0822) (w 0x75612083c080d3 0xa2a034c0690a65 0x15ec199c2890666 0x166c086806286d7))))) (q (q (q (q (w 0x4d4031c1bb0396 0x123c2c986570b6e 0x156c1b584a10946 0x25c03485b30102) (w 0x85403684b486d7 0xf0601a822d000a 0xdac208c2570ab5 0x184290436b8b66)) (q (w 0xccc29540618ac2 0xee41ac43338ce2 0x37407d80630b0a 0x19642e681cb0e12) (w 0x195c2db85c1026a 0x128c24785930b6a 0x6ec04083330942 0x16cc034836b00c2))) (q (q (w 0x16cc1b5806104ae 0x1b04201406180d2 0x16440bf839d002e 0xb0c0b6821b00fe) (w 0xf04002806d0066 0x18e01a822d00ce 0x152a033c0650aa1 0x95c209853f0e1e)) (q (w 0x154410286da80db 0x13c4033856500da 0x1842d9855b04ae 0x1aec2bc406785ee) (w 0x1942b281c30c66 0x12842478551040a 0x16cc2ad825700ce 0x1492030c06105ee)))) (q (q (q (w 0x156c12b857b0162 0x14cc03485b300c2 0x1960b5809280c3 0x19142ba80610acd) (w 0x19e37785ca80c3 0x1aa2034c35f0561 0x1842be406d874e 0x131402c869680c3)) (q (w 0xcc4020407f8232 0x1b2c1c7802f0832 0x16d427084930616 0x128c253845b0bae) (w 0xc440d2801f0942 0x744224866300be 0x7e1fc80cd0d6e 0x762017c1f903b1))) (q (q (w 0x68416e40418406 0xb6400a858c81bb 0x4940024015805e 0x5410a411b8236) (w 0x174a00ac5650456 0x1d42174125844e 0x5fe065844e826b 0xf5210dc0fb08ad)) (q (w 0xac61f083e3075e 0x8a401a806b005d 0x1c2a017c5290a92 0x49428e806b8452) (w 0x284068402f805e 0x55a050c4db0516 0x3c40a040d1804a 0x28427640f1841e)))))) (q (q (q (q (q (w 0x13d428085d70956 0x50605f86788143 0x15120abc12b0c95 0x10dc36a43338b8e) (w 0xe941cf818686d7 0x13ec2678352830f 0xfe419b840707d2 0x156c1608578875f)) (q (w 0x22c16983b28827 0x29c0b1408b8a7e 0x1bcc20e841b034a 0x123c2db813704ae) (w 0xb0a053c5c10906 0x85420682d3072e 0x18ea09bc2490d22 0x2fc0bf41638c6a))) (q (q (w 0x1514090852482ff 0x22e382808a8243 0x1c12121c2430631 0xb4400942d38456) (w 0xb4611a86428027 0x17d218cc37508a9 0x9742ea439786e6 0x106608a86188767)) (q (w 0x14720e2c3770389 0x1872118c231045e 0x3c60e1840101e2 0x5612482510029) (w 0x3c41e5846f09c9 0x189420d818d0726 0x123c24c85d70c3a 0xdcc35340f18386)))) (q (q (q (w 0xf2e25e8060831b 0x63a217c2f30bd1 0x1a3c030418f8342 0x11162898415050a) (w 0x11561d282ff0bc1 0x1bd222dc2050a25 0x12ac2da86a10d06 0x1112237c50b0a0e)) (q (w 0x2a403e444588b6 0xfec1d2867288b7 0xfac1a886e30a12 0xfe402d84d30a02) (w 0xbec030435186ee 0xfec053846c87d7 0x120c280850b091e 0xfe412b85c1029e))) (q (q (w 0x18e0508062814f 0x43c1e083510a41 0x1482050c6910492 0xcbc050835100c6) (w 0xfe420a828500c2 0x1a7c2ac4063821e 0x15042d0856500c6 0x105414285b307d6)) (q (w 0x634160810f0a26 0x1544299834307f2 0x29c2af4063888a 0x18c27385b30a72) (w 0x154420a828507d6 0x1bda031c4450a26 0x14dc142835f097a 0x284273857e8143))))) (q (q (q (q (w 0xa1403083eb00c6 0x1ba42228513082a 0x144c20a828500c2 0x105414283ca80c7) (w 0x53e30785968143 0xd4612b818d8ac2 0x1841a884d70319 0x14ea0c6c285082a)) (q (w 0x184050818d029e 0x144c2a88415050a 0xf0a050c063088a 0x636142841507d6) (w 0x6321a8c5eb0be1 0x182050c5130142 0x28420a82850dd2 0x53c2c040a18a26))) (q (q (w 0x1054142806100c6 0x1772030c5130142 0x18420a828507d6 0x31c32040618a26) (w 0x10cc28485e10046 0xc24187850107f6 0xddc12c825b00b6 0x15940b1808680c7)) (q (w 0xb6422b822700ae 0x1b32050c0610186 0xc940c340c7874e 0x1abc35486410836) (w 0x95c06683f908de 0x1d4192836a82c7 0x33435686af0d52 0xe941aa407584ae)))) (q (q (q (w 0x1aaa0c3c377053e 0x12ac1e4831102fe 0x140421684310bae 0x6fc0e082a109ea) (w 0xfe419b83af09c2 0x29a0bfc377021e 0xe9435840a78582 0x1b840c6c3fb0a12)) (q (w 0x69422f84cd0b6a 0x30c32080850d5a 0x154214fc02506e6 0xa8617983f103f2) (w 0xb06039866d0161 0xa7e14f85510aea 0xa7c16cc2f10ae9 0x14940fc86da853f))) (q (q (w 0x190a184c5510e1a 0x154c293811f03f2 0x53414f8308823f 0xa842b5837306be) (w 0x1544050870c853f 0x9407d835f029a 0xc241b9806105b2 0xdcc1af814d0542)) (q (w 0x1012050c061053e 0x69422f85b5031a 0xfe43568647010a 0x2842b5418d8186) (w 0x18b42d2828a8143 0x942ad829f84ae 0x71c21842a18186 0x142424784bb03c6))))))) (q (q (q (q (q (q (w 0x14041d2839f0942 0x71409d86a90516 0x444061855b04ae 0x1152150c2a10202) (w 0x1b841fd84070792 0x142c05f80cb09ba 0xa7c23884d30a02 0x156c12b862d038a)) (q (w 0x18fa05fc02507f2 0x15941ce80330306 0x14043258405000a 0x1bc11f811d01f6) (w 0x156c29280bf038a 0x53415085510e1a 0x941fc837306be 0xce050856b00c2))) (q (q (w 0xb642ba82c10319 0x15440fc868f004a 0xa2c2d281548143 0x19240f882490266) (w 0xbcc27340cb83f2 0x28605080608307 0x15942a28251031d 0x7e43218229047e)) (q (w 0x28605085510a4a 0x58e2ad81630ae9 0x4042ad80750ae9 0x60c16c81630222) (w 0x2841bb80250af2 0xce2b5803300c2 0x1d621785a70a5d 0x2c4099841706c5)))) (q (q (q (w 0x14041c584d50032 0x1b44369853309ea 0xd0c1fc81f90aea 0x18416c80c306e2) (w 0x1bc10d40198aa2 0x14cc0908525018e 0x15441b8834303f2 0x14ca00cc0750032)) (q (w 0xcc00c8579028a 0x80c2a840198ad6 0x1d6179853307ee 0x156c2ba82570161) (w 0x151411f80408143 0x156c292806d00de 0x1b611486428083 0x104058c0cd0ae9))) (q (q (w 0x14cc2a880610142 0x6600c803300ea 0x127c196858f067d 0x15da019c27704ea) (w 0x68432040198032 0x6600c857a8083 0x43c2bc806302fd 0x15141e0852480c7)) (q (w 0x9241fc870300c6 0xbcc12885650306 0x1b9c145406380c2 0x188a03ac0c300ba) (w 0x9dc17f832d0742 0xe7c2b28109045a 0xc5c1a184b90b42 0x1514292857902fe))))) (q (q (q (q (w 0x61c179832f082a 0x43c03a83f90e06 0x64031818300c2 0x140428486b080c7) (w 0x16e21d805b034a 0x159402d83c10a45 0x43c030824904a2 0xfe422684190a86)) (q (w 0x15c425c839f074a 0x1594116803280b7 0x1d429183170b42 0x10641a1854300b6) (w 0x18c0c1844d0ae2 0xfe4030841505e6 0x1ad2019c019021e 0x96c087801f0b7a))) (q (q (w 0x33432081a504b2 0xb6435c83770aea 0x16e0308025021e 0x15d42df86670945) (w 0xfe4030805b00c7 0x64019856b021e 0x131425280bc8067 0xcc2bb405b88c2)) (q (w 0x2860c184128067 0x58a053c0a70ab1 0x2841bb8025017e 0xcc2bb810f014e) (w 0x14ca019c01900c2 0x29e01980a18b4e 0x1fa031c3f900c5 0x16d431486dd07f6)))) (q (q (q (w 0x16fc35784a3064a 0x45c08a83f90aea 0x1b1c299407f820a 0x104403f8062817b) (w 0x6403080a7017a 0x1ea00cc5770066 0x64c042831100b2 0x122c21e8463094a)) (q (w 0xce17880cd004a 0x5f200cc0190af5 0x16fa031c0c300ba 0x16a03dc25706a2) (w 0x1ae42748087021a 0x141202dc0c300ba 0x1fe35b80ff00b2 0x149a017c1f9005d))) (q (q (w 0x1772035c55300d6 0x6a042c01905e6 0xbfc2b584bb06ea 0x13bc0e3861b0592) (w 0x128c2da8633078e 0x128424784a508ea 0x6e12b81a1096e 0x16d42b686d10a45)) (q (w 0xa3c32384a3004a 0x151c0d080878c2e 0x7e4324812500e6 0x1922053c5530a6a) (w 0x1544280802504da 0x2f636885330ad6 0x21c03986490aa1 0x92405e80a6810f)))))) (q (q (q (q (q (w 0x68404340a78c2e 0x29c28f851b005e 0xbe12482ef069a 0x1544036c1f900d9) (w 0x542017c02f010f 0x940fc81250e0e 0xb5a05ec56d0aa6 0x15e42b5838f0792)) (q (w 0x13b418684090672 0x2fe1fc85d70836 0x132405f80bd0a69 0x12a42da846108ea) (w 0xa2c25084a3094a 0xbbc30b8525017b 0x11aa05fc087005e 0x149207fc3f90186))) (q (q (w 0xbc07f8087810e 0x2fc1bd8369078a 0x9402d402f855e 0x2fe2b6853500b7) (w 0x1b4429982a90a01 0x151205fc097017e 0x3ec08381018b8a 0x77c2b58033003e)) (q (w 0x2fc2ba825904b6 0xce177801f8a66 0x106c03f83c70925 0x128c2eb85930b6a) (w 0x15d42df85790942 0x1fc0a040bf87f2 0x12ac24684db0516 0xda41e2841b0a16)))) (q (q (q (w 0xcc29980bf06f6 0xbe15783f9005e 0xce1bd808f0bbd 0x13542c5801b0665) (w 0x16fc35784a1091e 0xe0c2b5857906ea 0x104400dc55b0aa2 0xcc299802f0aea)) (q (w 0x14ca03fc2af005e 0xbc019807f0826 0x3ec065402f855e 0x15c356845700e6) (w 0x15440c98375004a 0x129423085790ad6 0x2fc2ba80cd0b7e 0x194408f405784a2))) (q (q (w 0x140c2df407384a2 0x502039c25100e6 0xa2c2dd859d0056 0x142c255848d09b6) (w 0xf1407f80730836 0xfe402b837b06d2 0xae2998251055e 0x123c2ad83ab0af1)) (q (w 0x9442ba85bf0942 0x106c1ce860c80af 0xda404783c506b2 0xac299805706f6) (w 0xabc017856504a2 0xfe400c806105de 0x29c05e402f810a 0x1ac16c806d0186))))) (q (q (q (q (w 0x29a035c56d0aa6 0x15aa036c087012e 0x2f4043407385b2 0x1ac066807300da) (w 0x1ac00f80be80d7 0x7e2f3853300e6 0x1044299801b0ae9 0x179c2088533017e)) (q (w 0x1cc015401b803e 0x14cc2f38056803f 0xbc00d8565003e 0x6e042801900c2) (w 0x1200fc3b706ad 0x7f404081430252 0xe3c249402b870e 0x3b420d80590862))) (q (q (w 0x175c2da8697001a 0x6ec03d86a90c9a 0x16fc2ad84a10946 0xbe20880cd07f2) (w 0x15d401786210aa1 0x184042801b0056 0x10200cc57b0032 0x454063401b8216)) (q (w 0xea41d184c08057 0x4da020c307005f 0x149200ac0150456 0x13e40d0843b0c2a) (w 0x15e0b885330aa2 0x15541bb80250035 0x5402b401b8a5e 0x15d4117868880af)))) (q (q (q (w 0xe6428e406b8a8a 0x14b202dc2f100b6 0x1854035805b08fa 0x11f42a1405b8116) (w 0x5600a805700b6 0x95c00a85a70ab5 0x1774173862a802b 0x9442b2801500af)) (q (w 0x1a3200ac0610032 0x6c169405b8456 0x148c08780748037 0x1ae298854f0ade) (w 0x8c200dc01b0d19 0x1d423a852901ba 0x8bc145865b094a 0x14cc30a868d004a))) (q (q (w 0x53c30a86170036 0x1742d8401b80b6 0x185400d806a80db 0x18f416e401b80b6) (w 0x18242cb405b8342 0x1074191833b05b6 0xc5417984a10bae 0x30c035c4010516)) (q (w 0x151203ac2430a4a 0x185c0ea857700b6 0x1d429986ff004a 0x91428f405b8ad6) (w 0x1ee25f859c80eb 0x1a9203fc10f0b39 0x1ec03f85490cea 0x12ac246866f00ea))))))))) (q (q (q (q (q (q (q (q (w 0xcf4191841d0a16 0xc5403580bb0186 0x1ae02d840105e6 0x43c1bb847700fd) (w 0x164c03f857680eb 0x1ee2a8828d0946 0x154c15380a30a8d 0x1ac03d80cd0c2e)) (q (w 0x6c2b2853300b6 0x6e00a801900c2 0x6a02dc05d0a49 0x16b400dc01900ae) (w 0x1ae363801a80af 0x156c2a880630a49 0x2162d3861500f7 0x4d2043c5930be1))) (q (q (w 0x19340788195027a 0x98420e82fd0606 0x175c23082110ab6 0x1284252848f0932) (w 0x25c2ba80cd0b7e 0x15ac2a881bd00f6 0x15942d3840100e6 0x64030806b010a)) (q (w 0x15c00d814d002a 0x661c2868a802b 0x192200ac69f0029 0x2d401d819700fa) (w 0xd4002401b83f2 0x4fc09e85a280af 0x14ca030c1e303ca 0x1b94269406b8b5a)))) (q (q (q (w 0x1ce1b981470216 0xd9c1b182b90559 0xeec190840a80f7 0x1ee259807a810b) (w 0x522045c27903d9 0x74030401b8036 0x21430440618042 0x6f42ab40858816)) (q (w 0x9f41f9408f8376 0x8a408d40a3807a 0x2f63498574814f 0x1ac10640bf8716) (w 0x20405f85350d1e 0x5cc10740c7850a 0x17c408986b28197 0x3fe2f8810301e3))) (q (q (w 0x3fa082c0bf0a65 0x94c0d181a70b7a 0xc2c27b40ff84aa 0x124c1fe802f0b32) (w 0x44c02c8431086e 0x17c42cd86cb0206 0x1a5425185930b6a 0x5bc2134109819a)) (q (w 0x85c2e880f50122 0x92c2b28229042a 0x29c29940918492 0x14cc0378126814f) (w 0xe9c2d68536821b 0x15941ff810d080a 0xa2c25185b5014e 0x2461978091019a))))) (q (q (q (q (w 0x24604885ad0a75 0x24604885ad0a59 0x29e2a880ff0211 0x42409f81a301e1) (w 0x17c403b83790206 0x1a7c2a8846d0c9a 0x128424784a30b26 0x15da078c0cd0516)) (q (w 0x3c42a881bb0b96 0x29c14584a30b26 0x31c048857b019a 0x17c2048c55b0a8a) (w 0xc7c04240a7822a 0x15e41e8836c810b 0x167c21486e10266 0x29c2418489091e))) (q (q (w 0xabc2bb856b022a 0x2160428090818f 0x24625d83fd0925 0x21629985a70109) (w 0x129408480ff0ce1 0x3c602e859b087a 0x154207fc0850a49 0x3fc2ad85ad01e2)) (q (w 0x3c62bd8545017e 0x3fe1c383b507d9 0xf142bc834700f5 0x108c24285a30872) (w 0x1dc124825303c2 0xe7432e857880ef 0x7240638061033a 0x74010808300ee)))) (q (q (q (w 0x13a424784d508c6 0x29c08a84830916 0x15dc2b581bb00ba 0xfb417780c30aa2) (w 0xe2c1f682f501fe 0x14942a285ad0ab6 0x7629980f1010a 0x18630085bd0b75)) (q (w 0x7200fc2a5003d 0x46200ec5330b4e 0xe44029830100be 0x1674300840501de) (w 0x16d410782110b76 0x128425184990b26 0x14e0de83ff0516 0x138a03bc5ad0aa1))) (q (q (w 0x48c0d786370bde 0x15e00e822d00ae 0x13ec03181a7051d 0x15d42b58021094a) (w 0x13a421e85250af6 0x16c30b81bb0b36 0xbd4177855b00ee 0x8602b86c505e6)) (q (w 0x15ec058824b00a5 0x1b1c010856502e2 0x169c2ad8077003a 0x173c03286d68043) (w 0x14e113812d0c62 0x19ea010c0210a65 0xc6c16183cf0d32 0x841de840b0b2e)))))) (q (q (q (q (q (w 0xdc1e6401d803a 0xde08781588043 0x13a02bc0f303d9 0x3cc098815b02ba) (w 0x74c0f781f1090e 0x26c04f84cb047e 0x18e2fe81f0809f 0x19603781f70b11)) (q (w 0x1de01c86c30291 0x1dc07580a90be5 0x1940fa81f9016a 0x1ee17385e880ef) (w 0x20e1fd86cb0a91 0x7c4174802900f9 0x15c0798281090e 0x4c40fc806f03b6))) (q (q (w 0x5c0ec823f071a 0xa603781f903b6 0x2a403e827f01a5 0x194098806300ae) (w 0x4c15582cd009e 0x8fc114807b0052 0x7e40ed801703b2 0x1bc0ed80fd00de)) (q (w 0x176404a401383f2 0xbdc03b809b015e 0x4417682290d1e 0x16240ec823f0262) (w 0x76c03d8013025e 0xbd4157806f03f2 0x1bc03d801305da 0x3cc17b80b48023)))) (q (q (q (w 0x76c00982ed0022 0x46037807b03f2 0x72009c24b0755 0x62c20d4017829a) (w 0x2d2014c25f041e 0x1c0200dc1f90036 0xa3a027c21d0322 0x59c10c40578192)) (q (w 0x172a031c22d0902 0xadc1a94065837a 0x43c1a181e90c5a 0x12242cf843f06ee) (w 0xb841c04077839e 0x85a023c0470072 0x9f405184250166 0x1f61ba80d080f7))) (q (q (w 0x130a042c3d10db1 0x22604483e507d2 0x1d204ac6110a51 0xab41b04075804a) (w 0x12bc24d84ad079a 0x54c16381390546 0x7ac1a983450cee 0x4540de834306e6)) (q (w 0x167c21f848309aa 0x68403a80650912 0x1d605c832c80cb 0x106c02880ed0005) (w 0x9740ca861d0c4a 0x1342001c029001a 0x6e43004029874e 0xa40a3409b8cb2))))) (q (q (q (q (w 0x101c02084048053 0x8b4031809c8083 0x27e307840a813b 0x1b2051c2370d19) (w 0x602053c2f1004a 0x120403181670132 0x21e043847280c7 0x9aa04cc225081d)) (q (w 0x12c430040a983f6 0xf52058c24f049a 0x9426f40b38336 0x31e1be85788187) (w 0x522064c35f0295 0x179c2bc40d186be 0x3ae32a857881a7 0x15e2076c6c30af1))) (q (q (w 0x13cc2bc40ef86fe 0x3f61af81f281e3 0x15e207fc35f0561 0xd7c00d40338066) (w 0x13e1af804e8037 0x11a042c0850af1 0xd7c059404786be 0x5ac01a80928167)) (q (w 0x61401f8026806b 0x1964052862f0c06 0x9e09d81bb03ce 0x5ba01fc6df013d) (w 0xa4c21180f502f6 0x87c233826904ca 0x24e10083ff0aca 0x29623984cd028d)))) (q (q (q (w 0x3d610e80af02f1 0x123c24c85d70005 0x1804030833709ea 0x55a001c1bd07fe) (w 0x43c036407180e2 0x3be07782ae80db 0x3aa081c2f90ae9 0x38c2ba40eb81de)) (q (w 0x3be179857481c7 0x15d2084c2fb0ae9 0x3842ba410d862a 0x44618b857481c3) (w 0x15d2089c3130ae9 0xca42ba411785b6 0x46e16f85748233 0x15d208fc2e30ae9))) (q (q (w 0x3642ba40db81b6 0x35e06b857481b3 0x15d2073c0e70ae9 0xd042ba40e581ca) (w 0x48e19d85748243 0xcaa092c33d0ae9 0xcbc1724127865e 0x3a619780e88253)) (q (w 0x103a061c3750185 0x46c1f1412d821a 0x45c08981228263 0x4d608981208267) (w 0x34209bc61d0ac9 0x42437e40f381e6 0x4f6100849c8273 0x70c06185e503c5))))))) (q (q (q (q (q (q (w 0x8e4054413f8276 0xafc023800e8153 0xf7a007c11b057a 0x182c14940478356) (w 0x36e06d80e70352 0x9c2073c24f0d01 0x99c14b411b846a 0x17dc10a40d581aa)) (q (w 0xbe01786be8283 0x92c00985a909e1 0x386070803c8287 0xf3c33d8119008d) (w 0x4c61c48130828b 0x27a0a4c10d0815 0x3bc1e1409f821a 0x45608a80888297))) (q (q (w 0x43409080ad0245 0xe9c08a40ad81de 0x1b243518090822b 0x164c26685b50396) (w 0x102a044c089073e 0x43405683ed07b6 0xda048c0ef0b0e 0xf2011c023034a)) (q (w 0x2ca01bc0e501b2 0x2b61f083e3072a 0x135a015c3710055 0x2e409340b38cd2) (w 0x9bc2fc83ee8173 0x31e06380ea81b3 0x3f2019c03301a5 0x340aa40d384f2)))) (q (q (q (w 0x2e4211400d8012 0x108c13981268173 0x8f42b340eb8842 0x7ac2b740fd8bb6) (w 0x35c07041238a62 0xf3c05c867a81af 0x15a404a85808173 0x38607783f0812b)) (q (w 0x5120a7c1ab0dd9 0x68403941458762 0x48408982c280e7 0x54e110854482a3) (w 0x3720aac31b0ca5 0x6cc2a240a5814a 0x12ac12485be81bb 0x101c1918501084a))) (q (q (w 0x55e06683ff098e 0x15120adc0ef0bb9 0x10fc1ae807d0196 0x124424a80fb08b2) (w 0x70c12e85b9027e 0x1432065c13b0802 0x584064413f803a 0x13401c80490193)) (q (w 0xf8416780498252 0x59436580b0809b 0x122421e847f09f6 0x4004800703a2) (w 0xff401786bc8003 0x1b2c05882630082 0xa2414780c1019e 0x72c21e84fb002a))))) (q (q (q (q (w 0x10d423d8001098a 0x1a841448107089e 0x60d0828f0182 0x11a421583fd0081) (w 0x1124223844b098a 0x1c16583a3005a 0x41c23f817502ee 0xc1c1858598800f)) (q (w 0x704016c1bf0c36 0x1b2c37c81cb0012 0x62400384fd0912 0x1a841448057020e) (w 0x152000c0010342 0x18042ca81950616 0x123c0dd83f904ba 0x10f427d84830932))) (q (q (w 0xe2ce8003060e 0x97414982210ac9 0x542b440078492 0x88414b40098b06) (w 0x59c0a0402f8366 0x1512020c0df0902 0x6d42a240558772 0x3060ea854480af)) (q (w 0xee01c803b01d1 0x6a067c2410a89 0x34200dc1d70df6 0x1b6407a819901ee) (w 0x34013408b8116 0x123424b8479039e 0x4ec1cb810f09b2 0x15ec0a38576801b)))) (q (q (q (w 0x29e06280a6804f 0x1512068c2330a89 0x8b42a240df847e 0x3de11c854481eb) (w 0x1512094c12b0a89 0xefc2a2412b844e 0x5761d885448283 0x15120b0c171048d)) (q (w 0x5a42a2416382da 0xc6018854482cb 0x15120b3c23b0a89 0xa542a241698362) (w 0x5b633e854482d7 0x151208ec11d0a89 0x17b42a2405380a6 0x5ce302854482df))) (q (q (w 0x1512041c1710105 0x18c2a2409d813a 0xd601a854480c7 0x1512038c0710a89) (w 0x5142a240a98152 0x11e0238544828b 0x151206dc0db0a89 0x16bc2a2414f829e)) (q (w 0x1e003854482e3 0x1512017c02f0a89 0xa1c2a240418082 0xbb436781dc82eb) (w 0x37c088806f023a 0xd4002411d81de 0x8042b3403580e2 0x5de00a857c80e3)))))) (q (q (q (q (q (w 0x5aa038c0e100e2 0x1c410080d101b6 0x120b5c56701b7 0x160b981dd0252) (w 0xd8c1e280570585 0x7141a1814509b2 0x15ac2bb813b023e 0x1ac03d85130ab6)) (q (w 0x7e4029861306de 0x3bc1f680e1040a 0x14e0a5816b00e2 0x8202bc0ef0c25) (w 0x83c1088393011a 0xd8c22c81a5033e 0xd0c248863f09b2 0x92c0098025038a))) (q (q (w 0x15ac2bb813b0386 0x1ac289855b0a4a 0xdbc10281f900ae 0xffc20a80ef07da) (w 0x14c2b285dd0043 0x47407780e10296 0x4b42bd816b00e2 0x159c0ad802080a7)) (q (w 0x14c06f812b0aca 0x15ec03880e101b6 0x3bc1e18053019e 0xd609580348043) (w 0x4c2b086850c9d 0x1284251848f0b6a 0x1494378855a8027 0x159409f85250026)))) (q (q (q (w 0x13ac07981da8027 0x7e42f480b505d6 0x1bc00240538b86 0x4c010400581be) (w 0x16b401a8053000a 0x5dc06080c70b86 0x159c0688466800b 0xa62002c171000a)) (q (w 0x116c06c4013815a 0x14ca010c1fb0bfe 0x3240af40358b92 0x11cc2c985c080a7) (w 0x43c10485130186 0xacc157803501da 0x204010855a80af 0x84287406f80ae))) (q (q (w 0x86104806f00ae 0x8402bc49d0aed 0xe0c330801e80df 0xa4433085770586) (w 0xf7200fc06f0042 0x842bb8383075a 0xd5a037c441003e 0x1bc1db83e3059a)) (q (w 0x8400f85770706 0x24c1868028803f 0x1ac002857b0a4a 0x7c2a8820101e2) (w 0x4f42bb835b01c2 0x7c2a882010236 0x154410083ef07b2 0x3ac08f4021803e))))) (q (q (q (q (w 0x9cc30581ad07be 0x382010c0210846 0xfbc01083d701d6 0x15ac00f85510402) (w 0xe9c06e401f8d3e 0xe740a485728043 0x4ec085863900e6 0x7e42ee85590ade)) (q (w 0x68406380e101de 0x16b400f85670a62 0x27c2bd406b800a 0xe9c01280f880df) (w 0x17742bb810b014a 0x4fc0d080c701de 0x16b40fc801f0ace 0x1bc0708139000a))) (q (q (w 0x2fc286406b80d6 0x1c609982c280df 0x47c1cd81650079 0x14ca03dc14502ba) (w 0x159c00e806f0416 0x32037c0e1003e 0x1572006c3730166 0xb0c0f581410b56)) (q (w 0xf7c2b2808f073a 0xdc025819b04f6 0x7c2b381510176 0x7fc037806b0aa2) (w 0x4241e185dd01c2 0x12c08b82c28097 0x4641e7807a8097 0x1582025c04b0cf6)))) (q (q (q (w 0x7ac1ce83a70292 0xa4086856080f7 0x39408f8121060a 0x1ec1f3808f04fa) (w 0x15442bb84d70096 0x177407081ff00d6 0x92403781090786 0xb0c08b81348053)) (q (w 0x42421183d3006e 0x144a014c0290cc2 0x134c24681d100b6 0x10c16a829d06a6) (w 0x44c1a1812101ae 0x43c16183ed07ae 0x1544037802906e6 0xf4c01e811f00d6))) (q (q (w 0x198421184250232 0x85c05780d2806f 0xde0778036807b 0x3bc021c5dd0aed) (w 0x107c0384037806e 0xa0c1ce8145008e 0x1594243811f01de 0x534106828104f2)) (q (w 0xa40a5803701c2 0x7c035855100de 0x27c1d38516808f 0x1054141804700ca) (w 0x9e42b285510ace 0xa4106814b006e 0x1ac00f806f029a 0x3bc2ee857701c2)))))))) (q (q (q (q (q (q (w 0x1740e640298d3e 0x11e26b8576806f 0xfe01f80b90051 0x68403e813b0ab5) (w 0x15ac30f84a508ea 0x117c34d856a8097 0x12c0028551006e 0x31c09f85250af6)) (q (w 0x7c2b38513002e 0xde01f869f0052 0x156c04484730185 0x15ac2bb8187021e) (w 0x83424e83ef06de 0x5c09f857b0aa2 0x159c014803f0d3e 0x4bc2bb404b803e))) (q (q (w 0x187c25184cd028e 0x15ec02580050b9e 0x159c00b80c7027e 0xdc01f8029003e) (w 0x15434e40178a26 0x6fc1838598806f 0x17343658335058a 0x1642c985b50992)) (q (w 0x199400584a30952 0xdc0d0857b0c3e 0x7e4177801d0aa2 0xfc24e85dd0706) (w 0x5c13c84250646 0x7c2b38513019a 0x20c016400b8052 0x1642c985b50b9a)))) (q (q (q (w 0x187c33284a300be 0x22a00ec0cd003a 0x742bd402d83f2 0x3d401e401d8aa2) (w 0x2dc027403d84f2 0x7401e81270bc6 0x1094289800b005a 0x5c2d38279010a)) (q (w 0xfc014801f0ace 0xd2c08785a08017 0xc1c02f80590aee 0x940ab84e90616) (w 0x3342a881bd05e2 0xc44058828a802f 0x199c21e84a309f6 0x48c087807f073e))) (q (q (w 0xffc06681bd0ade 0x15442b2857b002e 0x4fc00580c70d3e 0xa400f85670b4e) (w 0xe0c01b4017807e 0x187a00bc0170bba 0xa400b81070cd6 0x4fc0058565037a)) (q (w 0x169c00f85670aa2 0x12940008158802f 0x72c244843d087e 0x110a000c1070342) (w 0xc2c18384c10692 0xc9c35086010872 0x10f425284fb01ce 0x761ff81bd0906))))) (q (q (q (q (w 0x167407d81010cbd 0x145c1ba8001003a 0x6f409f80170a22 0xfc34f80290aa2) (w 0x2c2b2801f0ace 0x6a000c5a7018e 0x140fc801102c2 0x7c2d380c70002)) (q (w 0x156a000c00b007e 0x14063813f0286 0x159400f85670b5a 0x144a005c0010016) (w 0x3b400580010096 0x14ca000c69f055e 0x8a005c0010c8a 0xe5c22984d908f2))) (q (q (w 0x108c03c83c508ba 0x135c124825304aa 0x159c18c807700a2 0xfb41b78081003e) (w 0x154400582f70786 0x16cc2ad80010b86 0x34298400b8002 0x20434f800b0ab2)) (q (w 0xbdc1e185b30c8a 0x10c00085c30aa2 0x15f4000c00105ee 0x159c006c0150017) (w 0x149200bc2090023 0x43c2bd80fd014e 0x28c2bd401b801a 0x342b3801b0aa2)))) (q (q (q (w 0xfbc1c4856a8037 0x5c289801b003b 0x4c01d80fe8037 0xbd430881550092) (w 0xe2c2fd81b70b4e 0x159c07880170002 0x15ec2998013801a 0x127429b401b8036)) (q (w 0x8e08380a6803f 0x5bc20682370aa2 0x127428a80950ade 0x342b380170c1e) (w 0xbd400d8013003e 0xfd41c185768027 0x1602009c01b0026 0x3bc00d8013093a))) (q (q (w 0x19fc026401387e2 0xad41c581b70b4e 0xbc415983390a66 0xd0c00e837101c2) (w 0x342b3805701e2 0xa6c11a85248037 0x6dc168851a803f 0x6c05d80c5003e)) (q (w 0x133c2648147069e 0x13d427d84ff09aa 0x2c07083f90806 0x3c41a1801d06e2) (w 0x141d3800d0ace 0x149200dc01300ae 0x4c070801b061a 0x6e006856705a2)))))) (q (q (q (q (q (w 0x11c299838b0099 0xa4c00384810336 0x2a407b855b0536 0xac06e834d0566) (w 0xd0c070801b0aa2 0x74009800b00ae 0x1e006856701e2 0x11401c838b00a5)) (q (w 0x1c14980ab01d2 0xac06e829b002e 0xd0c070801b0aa2 0x74009800b00ae) (w 0x14cc006856701e2 0x1b4292401f8142 0xa6c05d801f004a 0x154401580dd05e2))) (q (q (w 0x15c1a180e10036 0x3c400e80130016 0x7e003800d0ace 0x182003c0070a49) (w 0x1594003830d00ba 0x1544015801f02a6 0x15c07883430036 0x4c006856701c2)) (q (w 0x5c289800b003a 0x2e081800e800f 0x180c1a982b70a21 0x10fc2cf813106ca) (w 0x120c244839d09aa 0x4ec0dd85c103d6 0x154408781fb0a1e 0xf0c1b983430402)))) (q (q (q (w 0x159c103850d01de 0x1c0008519002a 0x145c0f58021002e 0x6ec103850d013e) (w 0x8042a881fb0a1e 0x428c80150ace 0x5c07783c3000e 0x342ee8514801b)) (q (w 0x2a006c01701de 0x15da005c0170002 0x56c05e836f022a 0x14f409d8072801f) (w 0x159c00480150ac6 0x3c2a881f90402 0x56c05f80070002 0x43404c40098296))) (q (q (w 0x1334013857d026e 0x30c2388473091e 0x189c00680010276 0x56c00382010aa2) (w 0x156c082814b017e 0x3e2b5800703f6 0xe24005c0690015 0x3e05f814b001e)) (q (w 0x3c2b380150121 0x5b2004c0010012 0x3e071812500ea 0x149402e80770ab5) (w 0x7ec000800f0027 0x3407780070022 0x2400285510296 0x3c0888012801f))))) (q (q (q (q (w 0x142a8800d0aee 0x440fd814b0012 0x2fc299856b000e 0x2c0a5400582b6) (w 0x1605f80050712 0xa5a004c1bb0ab5 0x5a406e85f700c6 0x2e11180fb020e)) (q (w 0x122c23184650ad5 0x5c289805d039e 0x8042a88035000a 0x7ec2ad8577000e) (w 0x36292869f000e 0x15ea007c0170a25 0x117c0ba85b50da2 0x15ac2be869b0046))) (q (q (w 0x15440028001001e 0x1c00c80350402 0xaea006c525001a 0xa7404d833108a2) (w 0x32c12e83b3092a 0x941788565026e 0x15ec01983750276 0xabc0068687000a)) (q (w 0x7ec10085510706 0x81c00c856b006a 0x154005400f800e 0x21c061400b820e) (w 0x15ac019800f0016 0xd4100855103f6 0x81c00c82af001a 0x144c000857d000e)))) (q (q (w 0x1c0fd855b002e 0xa1407e857a8017 0x19c2bb400f801a 0x15440058009001e) (w 0x2600381fb0402 0x84c161831d0139 0x17dc018814f02c6 0x159402080d5005e)) (q (w 0xd42bb810f0006 0x1544005855b012e 0x37400381fb0402 0x14006800901ee) (w 0xc7c0b340038af6 0x15f400680090006 0x110002 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1723561 : (runProg 5 (evenMask 217) (s1723561,get4 s1723561 0) p1723561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h43 h56 h58 h59 h60 h64 h73 h105 h107 h109 h120 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s1723561 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z1433 124),(R u57 Z3118 57),(R u1 Z6 1)⟩,⟨Z546,Z1598,Z3545,Z546⟩,⟨Z868,(R u37 Z2285 37),Z3879,Z868⟩,⟨Z1126,(R u124 Z2682 124),Z4156,Z1126⟩⟩,⟨⟨Z159,Z1528,(R (R (R Z3258 u123 123) u125 125) u128 128),Z159⟩,⟨(R u7 Z714 7),Z1728,Z3614,(R u7 Z714 7)⟩,⟨Z901,Z2375,Z3963,Z901⟩,⟨Z1193,Z2760,Z1193,Z1193⟩⟩,⟨⟨Z360,Z1544,Z3339,Z360⟩,⟨Z768,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3670,Z768⟩,⟨(R Z940 u3 3),(R Z2487 u128 128),Z4000,(R Z940 u3 3)⟩,⟨(R u57 Z1245 57),Z2797,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z457,Z1569,Z3434,Z457⟩,⟨Z799,(R u120 Z2056 120),Z3823,Z799⟩,⟨Z1022,(R Z2615 u59 59),Z4048,Z1022⟩,⟨Z1358,(R (R u120 Z2910 120) u128 128),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z1439 124),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u1 Z37 1)⟩,⟨Z594,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3568,Z594⟩,⟨Z876,Z2339,Z3883,Z876⟩,⟨(R u7 Z1143 7),(R u124 (R u120 Z2690 120) 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩,⟨⟨Z185,Z1532,Z3317,Z185⟩,⟨(R u71 Z736 71),(R u106 Z1758 106),Z3618,(R u71 Z736 71)⟩,⟨Z906,Z2418,Z3974,Z906⟩,⟨Z1210,Z2773,Z1210,Z1210⟩⟩,⟨⟨(R u71 Z367 71),Z1553,Z3375,(R u71 Z367 71)⟩,⟨Z774,(R u37 Z1913 37),Z3762,Z774⟩,⟨(R Z966 u67 67),(R u57 Z2499 57),Z4011,(R Z966 u67 67)⟩,⟨(R (R Z1309 u28 28) u30 30),Z2824,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩⟩,⟨⟨(R u106 Z482 106),Z1583,Z3449,(R u106 Z482 106)⟩,⟨Z806,(R u106 (R u105 Z2145 105) 106),Z3833,Z806⟩,⟨Z1053,(R (R Z2641 u113 113) u123 123),Z4073,Z1053⟩,⟨(R (R Z1366 u28 28) u59 59),(R u57 Z2927 57),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1470 u30 30),(R (R Z3209 u122 122) u125 125),(R u65 Z67 65)⟩,⟨Z628,Z1637,Z3574,Z628⟩,⟨Z880,(R Z2351 u42 42),Z3948,Z880⟩,⟨(R u71 Z1167 71),(R u37 Z2710 37),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z287,Z1536,Z3322,Z287⟩,⟨(R u71 Z745 71),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3642,(R u71 Z745 71)⟩,⟨Z913,Z2437,Z3987,Z913⟩,⟨Z1222,(R u120 Z2783 120),Z1222,Z1222⟩⟩,⟨⟨(R u1 Z389 1),Z1557,Z3385,(R u1 Z389 1)⟩,⟨Z780,(R u101 Z1938 101),Z3780,Z780⟩,⟨(R Z991 u28 28),(R Z2563 u58 58),(R (R Z4026 u43 43) u107 107),(R Z991 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u120 Z2837 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u106 Z486 106),Z1588,Z3508,(R u106 Z486 106)⟩,⟨(R u1 Z823 1),Z2241,Z3866,(R u1 Z823 1)⟩,⟨Z1076,Z2650,Z4109,Z1076⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z141,(R Z1497 u125 125),(R (R Z3232 u59 59) u64 64),Z141⟩,⟨Z680,(R Z1657 u128 128),Z3589,Z680⟩,⟨Z887,Z2371,Z3959,Z887⟩,⟨(R u71 Z1174 71),(R u101 Z2742 101),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1540,Z3328,(R u71 Z321 71)⟩,⟨(R u71 Z751 71),Z1828,Z3663,(R u71 Z751 71)⟩,⟨Z924,(R Z2461 u64 64),Z3994,Z924⟩,⟨(R u120 Z1228 120),(R u120 Z2792 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z443,Z1562,Z3395,Z443⟩,⟨Z791,Z2029,Z3792,Z791⟩,⟨(R Z996 u28 28),(R (R Z2589 u113 113) u122 122),Z4038,(R Z996 u28 28)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u120 Z2892 120),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z1592,Z3515,(R (R Z515 u3 3) u43 43)⟩,⟨(R (R Z859 u89 89) u113 113),(R u124 Z2266 124),Z3875,(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1102 u30 30),(R u120 Z2674 120),(R (R Z4142 u43 43) u107 107),(R Z1102 u30 30)⟩,⟨(R u124 Z1424 124),(R u57 Z3106 57),(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u124 Z1435 124),(R (R Z3179 u58 58) u64 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z569 u28 28),Z1604,Z3563,(R Z569 u28 28)⟩,⟨Z869,(R u37 Z2291 37),Z3880,Z869⟩,⟨Z1128,(R u124 (R u120 Z2684 120) 124),Z4157,Z1128⟩⟩,⟨⟨Z160,Z1529,(R (R (R Z3259 u123 123) u125 125) u128 128),Z160⟩,⟨(R u7 Z716 7),(R (R Z1734 u33 33) u42 42),Z3615,(R u7 Z716 7)⟩,⟨Z902,Z2382,Z3968,Z902⟩,⟨Z1196,Z2762,Z1196,Z1196⟩⟩,⟨⟨(R u71 Z362 71),Z1545,Z3341,(R u71 Z362 71)⟩,⟨Z770,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3746,Z770⟩,⟨Z945,(R u57 Z2490 57),Z4005,Z945⟩,⟨(R u57 Z1248 57),Z2799,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R Z462 u42 42),Z1579,Z3437,(R Z462 u42 42)⟩,⟨Z800,(R u120 Z2057 120),Z3824,Z800⟩,⟨(R Z1046 u5 5),(R Z2616 u59 59),Z4049,(R Z1046 u5 5)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R u120 Z2911 120) u128 128),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z1440 124),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z38 1)⟩,⟨Z598,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3569,Z598⟩,⟨Z877,Z2343,Z3886,Z877⟩,⟨(R u7 Z1145 7),(R u124 (R u120 Z2691 120) 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R Z188 u67 67),Z1533,Z3318,(R Z188 u67 67)⟩,⟨(R u71 Z739 71),(R Z1761 u97 97),Z3619,(R u71 Z739 71)⟩,⟨Z907,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3978,Z907⟩,⟨(R u120 Z1212 120),(R Z2776 u56 56),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 Z368 71),Z1554,Z3380,(R u71 Z368 71)⟩,⟨Z775,(R u37 Z1915 37),Z3763,Z775⟩,⟨(R Z969 u67 67),(R u57 Z2503 57),Z4012,(R Z969 u67 67)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2829 u39 39) u56 56),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z483,Z1584,Z3469,Z483⟩,⟨Z809,(R u106 (R u105 Z2147 105) 106),Z3841,Z809⟩,⟨Z1054,(R (R Z2644 u113 113) u123 123),(R (R Z4106 u43 43) u107 107),Z1054⟩,⟨Z1373,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z1373,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1487,(R (R Z3210 u122 122) u128 128),(R u65 Z68 65)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z1654 u128 128),Z3575,(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨Z881,(R u106 Z2366 106),(R (R Z3952 u43 43) u107 107),Z881⟩,⟨(R u71 Z1169 71),(R u37 Z2716 37),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z290,Z1537,Z3324,Z290⟩,⟨(R u71 Z746 71),Z1818,Z3651,(R u71 Z746 71)⟩,⟨Z917,Z2439,(R (R Z3991 u43 43) u107 107),Z917⟩,⟨(R u120 Z1223 120),Z2788,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u1 Z392 1),Z1558,Z3386,(R u1 Z392 1)⟩,⟨Z785,(R u101 Z1939 101),Z3783,Z785⟩,⟨(R Z992 u28 28),(R Z2565 u58 58),Z4027,(R Z992 u28 28)⟩,⟨Z1325,(R u120 Z2841 120),Z1325,Z1325⟩⟩,⟨⟨Z493,Z1589,Z3509,Z493⟩,⟨(R u65 Z840 65),(R u124 (R u106 Z2261 106) 124),Z3868,(R u65 Z840 65)⟩,⟨Z1077,Z2651,Z4112,Z1077⟩,⟨(R (R Z1393 u89 89) u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1498 u89 89) u125 125),(R (R Z3233 u59 59) u64 64),Z155⟩,⟨Z700,(R Z1658 u128 128),Z3591,Z700⟩,⟨Z892,(R u106 Z2372 106),Z3960,Z892⟩,⟨(R u71 Z1175 71),(R (R Z2748 u113 113) u125 125),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1541,Z3331,(R u71 Z330 71)⟩,⟨Z758,Z1844,Z3665,Z758⟩,⟨Z926,(R Z2482 u128 128),Z3997,Z926⟩,⟨(R u57 Z1239 57),(R u120 Z2793 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z446,Z1563,Z3412,Z446⟩,⟨Z794,(R u120 Z2051 120),Z3816,Z794⟩,⟨Z997,(R (R Z2591 u113 113) u122 122),(R (R Z4042 u43 43) u107 107),Z997⟩,⟨(R (R Z1338 u89 89) u122 122),(R u120 Z2897 120),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z1594,Z3519,(R (R Z519 u3 3) u43 43)⟩,⟨Z864,(R u124 Z2268 124),Z3876,Z864⟩,⟨Z1103,(R u124 Z2675 124),(R (R Z4145 u43 43) u107 107),Z1103⟩,⟨(R u124 Z1427 124),(R u57 Z3110 57),(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u124 Z1436 124),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R Z571 u28 28),Z1606,Z3564,(R Z571 u28 28)⟩,⟨Z873,Z2329,Z3881,Z873⟩,⟨(R u7 Z1137 7),(R u124 Z2687 124),Z4160,(R u7 Z1137 7)⟩⟩,⟨⟨Z161,Z1530,(R (R (R Z3260 u123 123) u125 125) u128 128),Z161⟩,⟨(R u7 Z722 7),(R u106 Z1755 106),Z3616,(R u7 Z722 7)⟩,⟨Z904,Z2385,(R (R Z3972 u43 43) u107 107),Z904⟩,⟨Z1199,Z2770,Z1199,Z1199⟩⟩,⟨⟨(R u71 Z365 71),Z1546,Z3353,(R u71 Z365 71)⟩,⟨Z771,(R u37 Z1907 37),Z3756,Z771⟩,⟨Z952,(R u57 Z2493 57),(R (R Z4009 u43 43) u107 107),Z952⟩,⟨(R u57 Z1250 57),Z2806,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨Z478,Z1581,Z3439,Z478⟩,⟨Z802,(R Z2059 u103 103),Z3825,Z802⟩,⟨(R Z1049 u5 5),(R Z2618 u59 59),(R (R Z4057 u43 43) u107 107),(R Z1049 u5 5)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u57 Z2923 57),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1441,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z43 1)⟩,⟨Z602,(R (R Z1631 u28 28) u64 64),Z3570,Z602⟩,⟨Z878,Z2345,Z3940,Z878⟩,⟨(R u7 Z1148 7),(R u124 Z2693 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R Z269 u5 5),Z1534,Z3319,(R Z269 u5 5)⟩,⟨(R u71 Z740 71),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z3620,(R u71 Z740 71)⟩,⟨Z908,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3980,Z908⟩,⟨(R u120 Z1217 120),(R u120 Z2780 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z370 71),Z1555,Z3382,(R u71 Z370 71)⟩,⟨Z777,(R u101 Z1932 101),Z3776,Z777⟩,⟨Z970,Z2541,Z4015,Z970⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2830 u39 39) u56 56),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u106 Z484 106),Z1585,Z3488,(R u106 Z484 106)⟩,⟨(R u1 Z814 1),(R (R u106 Z2169 106) u122 122),Z3854,(R u1 Z814 1)⟩,⟨Z1058,(R Z2645 u123 123),Z4107,Z1058⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1495 u89 89) u125 125),Z3211,(R u65 Z69 65)⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R Z1655 u128 128),Z3577,(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨Z882,(R u106 Z2367 106),Z3954,Z882⟩,⟨(R u71 Z1171 71),(R u101 Z2729 101),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z293,Z1538,Z3325,Z293⟩,⟨(R u71 Z748 71),Z1819,Z3656,(R u71 Z748 71)⟩,⟨Z919,(R Z2458 u64 64),Z3992,Z919⟩,⟨(R u120 Z1224 120),(R u120 Z2790 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u1 Z398 1),Z1559,Z3388,(R u1 Z398 1)⟩,⟨Z787,Z1957,Z3784,Z787⟩,⟨(R Z994 u28 28),(R Z2567 u58 58),Z4028,(R Z994 u28 28)⟩,⟨(R Z1335 u89 89),(R Z2858 u103 103),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨Z496,Z1590,Z3510,Z496⟩,⟨(R u65 Z843 65),(R u124 (R u106 Z2263 106) 124),Z3873,(R u65 Z843 65)⟩,⟨(R Z1097 u30 30),Z2657,(R (R Z4140 u43 43) u107 107),(R Z1097 u30 30)⟩,⟨Z1421,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z1421,Z1421⟩⟩⟩,⟨⟨⟨Z156,(R (R Z1499 u89 89) u125 125),(R (R Z3234 u59 59) u64 64),Z156⟩,⟨Z702,Z1712,Z3610,Z702⟩,⟨Z895,(R u106 Z2373 106),Z3961,Z895⟩,⟨Z1182,Z2753,Z1182,Z1182⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1542,Z3333,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z761,Z1865,Z3666,Z761⟩,⟨Z932,(R Z2484 u128 128),Z3998,Z932⟩,⟨(R u57 Z1242 57),(R u120 Z2794 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z452,Z1566,Z3427,Z452⟩,⟨Z795,(R u120 Z2053 120),Z3818,Z795⟩,⟨Z999,(R Z2593 u122 122),Z4044,Z999⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R u120 Z2907 120) u128 128),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z1595,Z3524,(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z865,(R u124 Z2269 124),Z3877,Z865⟩,⟨Z1121,(R u124 (R u120 Z2678 120) 124),(R (R Z4146 u43 43) u107 107),Z1121⟩,⟨(R u124 Z1429 124),(R u57 Z3111 57),(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u124 Z1438 124),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u1 Z36 1)⟩,⟨(R Z572 u28 28),(R (R Z1627 u28 28) u30 30),Z3566,(R Z572 u28 28)⟩,⟨Z875,Z2332,Z3882,Z875⟩,⟨(R u7 Z1139 7),(R u124 Z2688 124),Z4167,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z163 u3 3),Z1531,(R (R Z3263 u123 123) u125 125),(R Z163 u3 3)⟩,⟨(R u7 Z723 7),(R u106 Z1756 106),Z3617,(R u7 Z723 7)⟩,⟨Z905,Z2392,Z3973,Z905⟩,⟨(R Z1205 u56 56),Z2771,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z1550,Z3372,(R u71 Z366 71)⟩,⟨Z772,(R u37 Z1911 37),Z3759,Z772⟩,⟨(R Z964 u67 67),(R u57 Z2497 57),Z4010,(R Z964 u67 67)⟩,⟨(R u57 Z1251 57),Z2817,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u106 Z479 106),Z1582,Z3445,(R u106 Z479 106)⟩,⟨Z804,(R u106 (R u105 Z2144 105) 106),Z3830,Z804⟩,⟨Z1051,(R Z2620 u59 59),(R (R Z4071 u43 43) u107 107),Z1051⟩,⟨(R (R Z1365 u28 28) u59 59),(R u57 Z2925 57),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1469 u30 30),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z65 65)⟩,⟨(R Z621 u5 5),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3572,(R Z621 u5 5)⟩,⟨Z879,Z2349,Z3943,Z879⟩,⟨(R u71 Z1163 71),(R u37 Z2703 37),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R Z272 u5 5),Z1535,Z3321,(R Z272 u5 5)⟩,⟨(R u71 Z742 71),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3632,(R u71 Z742 71)⟩,⟨Z910,Z2435,Z3981,Z910⟩,⟨(R u120 Z1221 120),(R u120 Z2781 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z386,Z1556,Z3384,Z386⟩,⟨Z778,(R u101 Z1934 101),Z3778,Z778⟩,⟨Z971,(R Z2562 u58 58),Z4022,Z971⟩,⟨(R (R Z1312 u28 28) u58 58),(R u120 Z2834 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u106 Z485 106),Z1586,Z3506,(R u106 Z485 106)⟩,⟨(R u1 Z817 1),Z2223,Z3861,(R u1 Z817 1)⟩,⟨(R Z1072 u69 69),Z2647,Z4108,(R Z1072 u69 69)⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1496 u89 89) u125 125),Z3231,(R u65 Z71 65)⟩,⟨Z652,(R Z1656 u128 128),Z3579,Z652⟩,⟨Z884,(R u106 Z2368 106),Z3958,Z884⟩,⟨(R u71 Z1172 71),(R u101 Z2736 101),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1539,Z3327,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z749 71),Z1822,Z3661,(R u71 Z749 71)⟩,⟨Z922,(R Z2460 u64 64),Z3993,Z922⟩,⟨(R u120 Z1226 120),(R u120 Z2791 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z440,Z1560,Z3390,Z440⟩,⟨Z788,Z2022,Z3789,Z788⟩,⟨(R Z995 u28 28),(R (R Z2588 u113 113) u122 122),Z4034,(R Z995 u28 28)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u120 Z2886 120),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z499,Z1591,Z3512,Z499⟩,⟨(R u65 Z849 65),(R u124 (R u106 Z2265 106) 124),Z3874,(R u65 Z849 65)⟩,⟨(R Z1098 u30 30),Z2663,(R (R Z4141 u43 43) u107 107),(R Z1098 u30 30)⟩,⟨Z1422,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z1422,Z1422⟩⟩⟩,⟨⟨⟨Z158,Z1527,Z3257,Z158⟩,⟨Z704,Z1724,Z3613,Z704⟩,⟨Z899,(R u106 Z2374 106),Z3962,Z899⟩,⟨Z1187,Z2758,Z1187,Z1187⟩⟩,⟨⟨(R u7 Z340 7),Z1543,Z3335,(R u7 Z340 7)⟩,⟨Z764,Z1869,Z3668,Z764⟩,⟨Z935,(R Z2485 u128 128),Z3999,Z935⟩,⟨(R u57 Z1244 57),(R u120 Z2795 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z454,Z1568,Z3433,Z454⟩,⟨Z798,(R u120 Z2054 120),Z3820,Z798⟩,⟨Z1021,Z2594,Z4045,Z1021⟩,⟨Z1341,(R (R u120 Z2909 120) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1597,Z3531,(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨Z866,(R u37 Z2278 37),Z3878,Z866⟩,⟨Z1123,(R u124 Z2681 124),Z4153,Z1123⟩,⟨(R u124 Z1430 124),(R u57 Z3112 57),(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1723561 ok1723561)
